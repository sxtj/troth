//! Runs functions on sample inputs in the Lean semantics. It finds real counterexamples for functions that
//! can't be proved, and counts how many inputs satisfy `requires` and how many runs return.

use crate::checker::{Checker, Outcome, Run};
use troth_core::source::{self, Prog};
use troth_core::{Int, Ty};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Samples {
    /// Inputs whose run needs too large an array, or too large a range in a contract, don't count.
    pub ran: usize,
    /// How many inputs satisfied `requires`.
    pub admitted: usize,
    /// How many admitted runs were still going when the fuel ran out.
    pub unfinished: usize,
    /// The first admitted input that faulted or broke `ensures`.
    pub counterexample: Option<(Vec<Value>, Outcome)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Int(Int),
    Arr(Vec<Int>),
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{n}"),
            Value::Arr(xs) => {
                write!(f, "(arr")?;
                xs.iter().try_for_each(|x| write!(f, " {x}"))?;
                write!(f, ")")
            }
        }
    }
}

/// `count` inputs for every function, the same ones each time. One if it has no parameters: every run would be the same.
pub fn sample(tree: &Prog, checker: &Checker, count: usize, fuel: u64) -> Result<Vec<Samples>, String> {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let inputs: Vec<(usize, Vec<Value>)> = (0..tree.len())
        .flat_map(|f| {
            let same = tree[f].params.iter().all(|t| t.leaves().is_empty());
            std::iter::repeat_n(f, if same { count.min(1) } else { count })
        })
        .map(|f| {
            let params = &tree[f].params;
            let mut args = rng.args(params.iter().flat_map(leaves));
            let mut values = args.iter_mut();
            params.iter().for_each(|t| settle(t, true, &mut values));
            (f, args)
        })
        .collect();
    let calls: Vec<(usize, String)> = inputs
        .iter()
        .map(|(f, args)| (*f, args.iter().map(Value::to_string).collect::<Vec<_>>().join(" ")))
        .collect();
    let mut out = vec![Samples::default(); tree.len()];
    for ((f, args), run) in inputs.into_iter().zip(checker.run(tree, &calls, fuel)?) {
        let Run { req, outcome } = run.ok_or("a sample input doesn't have the parameters' types")?;
        let s = &mut out[f];
        if outcome == Outcome::Limit {
            continue;
        }
        s.ran += 1;
        if !req {
            continue;
        }
        s.admitted += 1;
        match outcome {
            Outcome::Done(_, true) => {}
            Outcome::Fuel => s.unfinished += 1,
            bad => _ = s.counterexample.get_or_insert((args, bad)),
        }
    }
    Ok(out)
}

/// As `Ty::leaves`, and whether it is an array that has to be as long as the one before: another field of the same structs.
fn leaves(ty: &source::Ty) -> Vec<(Ty, bool)> {
    match ty {
        source::Ty::Rows(_) => ty.leaves().into_iter().enumerate().map(|(i, t)| (t, i > 0)).collect(),
        source::Ty::Pair(a, b) => [leaves(a), leaves(b)].concat(),
        source::Ty::Sum(a, b) => [vec![(Ty::Int(0, 1), false)], leaves(a), leaves(b)].concat(),
        _ => ty.leaves().into_iter().map(|t| (t, false)).collect(),
    }
}

/// Empties what isn't there: the other side of every sum, and everything if the value itself isn't.
fn settle<'a>(ty: &source::Ty, is_there: bool, values: &mut impl Iterator<Item = &'a mut Value>) {
    let mut next = || {
        let v = values.next().expect("one for each leaf");
        if !is_there {
            *v = if let Value::Arr(_) = v { Value::Arr(vec![]) } else { Value::Int(0) };
        }
        v
    };
    match ty {
        source::Ty::Unit => {}
        source::Ty::Int(..) | source::Ty::Arr(..) => _ = next(),
        source::Ty::Rows(elem) => {
            // One array for each integer of an element.
            let mut columns: Vec<&mut Value> = elem.leaves().iter().map(|_| next()).collect();
            let len = columns.first_mut().map_or(0, |c| numbers(c).len());
            for i in 0..len {
                let mut row: Vec<Value> = columns.iter_mut().map(|c| Value::Int(numbers(c)[i])).collect();
                settle(elem, true, &mut row.iter_mut());
                for (column, v) in columns.iter_mut().zip(row) {
                    if let Value::Int(n) = v {
                        numbers(column)[i] = n;
                    }
                }
            }
        }
        source::Ty::Pair(a, b) => {
            settle(a, is_there, values);
            settle(b, is_there, values);
        }
        source::Ty::Sum(a, b) => {
            let left = *next() == Value::Int(0);
            settle(a, is_there && left, values);
            settle(b, is_there && !left, values);
        }
    }
}

fn numbers(v: &mut Value) -> &mut Vec<i128> {
    let Value::Arr(xs) = v else { unreachable!("a column") };
    xs
}

/// xorshift64.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % n
    }

    /// Mostly small numbers and limits, and often a number that relates to an earlier argument.
    fn args(&mut self, types: impl Iterator<Item = (Ty, bool)>) -> Vec<Value> {
        let mut seen: Vec<Int> = vec![];
        let mut out: Vec<Value> = vec![];
        for (ty, same_length) in types {
            match ty {
                Ty::Int(lo, hi) => {
                    let n = self.int(lo, hi, &seen);
                    seen.push(n);
                    out.push(Value::Int(n));
                }
                Ty::Arr(lo, hi) => {
                    let len = match out.last() {
                        Some(Value::Arr(xs)) if same_length => xs.len(),
                        _ => self.below(6),
                    };
                    let mut xs: Vec<Int> = (0..len).map(|_| self.int(lo, hi, &seen)).collect();
                    if self.below(2) == 0 {
                        xs.sort();
                    }
                    seen.push(len as Int);
                    seen.extend(&xs);
                    out.push(Value::Arr(xs));
                }
            }
        }
        out
    }

    fn int(&mut self, lo: Int, hi: Int, seen: &[Int]) -> Int {
        let n = match self.below(16) {
            0 => lo,
            1 => hi,
            2 => hi / 2 + self.below(3) as Int,
            3..=7 if !seen.is_empty() => seen[self.below(seen.len())] + self.below(3) as Int - 1,
            _ => self.below(9) as Int - 3,
        };
        n.clamp(lo, hi)
    }
}
