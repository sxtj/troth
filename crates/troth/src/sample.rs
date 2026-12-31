//! Runs functions on sample inputs in the Lean semantics. It finds real counterexamples for functions that
//! can't be proved, and counts how many inputs satisfy `requires` and how many runs return.
//!
//! The first inputs are made up. A sorted list with a matching length never comes up that way, so the program also runs in
//! `interp.rs`, and what its functions return and pass to each other become inputs. Only `trothck` says whether they
//! satisfy `requires`, and what happens then.

use crate::checker::{Checker, Outcome, Run};
use crate::interp::{self, Value, core_text};
use crate::types::{Program, Ty};
use crate::{Compiled, on_big_stack};
use std::sync::Arc;
use troth_core::source::Prog;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Samples {
    /// Inputs whose run needs too large an array, or too large a range in a contract, don't count.
    pub ran: usize,
    /// How many inputs satisfied `requires`.
    pub admitted: usize,
    /// How many admitted runs were still going when the fuel ran out.
    pub unfinished: usize,
    /// The first admitted input that faulted or broke `ensures`, as `trothck` reads it.
    pub counterexample: Option<(String, Outcome)>,
}

/// Inputs for one function, as `trothck` reads them. Those from `fit` on don't satisfy `requires`, if `interp.rs` is right.
pub struct Inputs {
    pub all: Vec<String>,
    pub fit: usize,
}

/// How often each function runs on what other runs returned: so many times in each round.
const ROUNDS: usize = 3;
const TRIES: usize = 100;
/// For each of these runs.
const FUEL: u64 = 5000;
/// The most inputs of a function that come from runs, and the most values of one type to make inputs from.
const FOUND: usize = 100;
const VALUES: usize = 50;
/// The most numbers in one of them.
const LARGEST: usize = 5000;
/// The most text of inputs from runs for one function, and about how much text goes to `trothck` at once.
const TEXT: usize = 500_000;
const AT_ONCE: usize = 4_000_000;

/// `count` inputs for every function, or one if it has no parameters.
pub fn sample(c: &Compiled, checker: &Checker, count: usize, fuel: u64) -> Result<Vec<Samples>, String> {
    let inputs = inputs(c, count);
    run(&c.tree, &inputs.iter().map(|i| &i.all[..]).collect::<Vec<_>>(), checker, fuel)
}

/// Runs function `f` of `tree` on `inputs[f]`.
pub fn run(tree: &Prog, inputs: &[&[String]], checker: &Checker, fuel: u64) -> Result<Vec<Samples>, String> {
    let calls = inputs.iter().enumerate().flat_map(|(f, i)| i.iter().map(move |args| (f, &args[..])));
    let calls: Vec<(usize, &str)> = calls.collect();
    let mut out = vec![Samples::default(); tree.len()];
    let mut left = &calls[..];
    while !left.is_empty() {
        // All the results of a part are in memory at once.
        let mut size = 0;
        let fits = |(_, args): &&(usize, &str)| {
            size += args.len();
            size <= AT_ONCE
        };
        let (part, rest) = left.split_at(left.iter().take_while(fits).count().max(1));
        left = rest;
        for ((f, args), run) in part.iter().zip(checker.run(tree, part, fuel)?) {
            let Run { req, outcome } = run.ok_or("a sample input doesn't have the parameters' types")?;
            let s = &mut out[*f];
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
                bad => _ = s.counterexample.get_or_insert((args.to_string(), bad)),
            }
        }
    }
    Ok(out)
}

/// The same ones each time.
pub fn inputs(c: &Compiled, count: usize) -> Vec<Inputs> {
    on_big_stack(|| {
        let mut s = Search {
            p: &c.program,
            rng: Rng(0x9e37_79b9_7f4a_7c15),
            found: c.tree.iter().map(|_| Pick::default()).collect(),
            values: vec![],
        };
        // Without anything in the parameters, every run would be the same.
        let varies = |f: &usize| c.tree[*f].params.iter().any(|t| !t.leaves().is_empty());
        let made_up: Vec<Vec<Vec<Value>>> = (0..c.tree.len())
            .map(|f| (0..if varies(&f) { count } else { count.min(1) }).map(|_| s.args(f)).collect())
            .collect();
        let mut out = vec![];
        for (f, inputs) in made_up.into_iter().enumerate() {
            let texts = inputs.into_iter().map(|args| (s.text(f, &args), s.run(f, args)));
            out.push(texts.partition::<Vec<_>, _>(|(_, fits)| *fits));
        }
        for _ in 0..ROUNDS {
            for f in (0..c.tree.len()).filter(varies) {
                for _ in 0..TRIES {
                    let args = s.args(f);
                    if s.run(f, args.clone()) {
                        s.call(f, &args);
                    }
                }
            }
        }
        let texts = |xs: Vec<(String, bool)>| xs.into_iter().map(|x| x.0);
        out.into_iter()
            .zip(s.found)
            .map(|((fit, other), found)| {
                // They replace inputs that don't fit, which show nothing.
                let count = fit.len() + other.len();
                let mut room = TEXT;
                let small = |text: &String| {
                    let fits = text.len() <= room;
                    room -= if fits { text.len() } else { 0 };
                    fits
                };
                let mut all: Vec<String> =
                    texts(fit).chain(found.items.into_iter().filter(small)).take(count).collect();
                let fit = all.len();
                all.extend(texts(other).take(count - fit));
                Inputs { all, fit }
            })
            .collect()
    })
}

struct Search<'a> {
    p: &'a Program,
    rng: Rng,
    /// Inputs from runs, for each function.
    found: Vec<Pick<String>>,
    /// Values from runs. No integers and booleans, which are easy to make up.
    values: Vec<(Ty, Pick<Value>)>,
}

/// Some of the items that were offered, each with the same chance, and none twice.
struct Pick<T> {
    items: Vec<T>,
    offered: usize,
}

impl<T> Default for Pick<T> {
    fn default() -> Self {
        Pick { items: vec![], offered: 0 }
    }
}

impl<T: PartialEq> Pick<T> {
    fn offer(&mut self, most: usize, rng: &mut Rng, item: impl FnOnce() -> Option<T>) {
        self.offered += 1;
        let i = if self.items.len() < most { self.items.len() } else { rng.below(self.offered) };
        if i >= most {
            return;
        }
        let Some(item) = item() else { return };
        if self.items.contains(&item) {
        } else if i == self.items.len() {
            self.items.push(item);
        } else {
            self.items[i] = item;
        }
    }
}

impl Search<'_> {
    fn text(&self, f: usize, args: &[Value]) -> String {
        core_text(self.p, args.iter().zip(self.p.fns[f].vars.iter().map(|v| &v.ty)))
    }

    /// Runs `f` and keeps what comes up. False if `requires` isn't true.
    fn run(&mut self, f: usize, args: Vec<Value>) -> bool {
        let Some(trace) = interp::trace(self.p, f, args, FUEL) else { return false };
        let f = &self.p.fns[f];
        let types = std::iter::once(&f.ret).chain(f.vars[f.vals..f.params].iter().map(|v| &v.ty));
        trace.end.iter().zip(types).for_each(|(v, ty)| self.keep(v, ty));
        trace.calls.iter().for_each(|(f, args)| self.call(*f, args));
        true
    }

    fn call(&mut self, f: usize, args: &[Value]) {
        let (p, vars) = (self.p, &self.p.fns[f].vars);
        args.iter().zip(vars).for_each(|(v, x)| self.keep(v, &x.ty));
        let text = || {
            let small = args.iter().map(size).sum::<usize>() <= LARGEST;
            small.then(|| core_text(p, args.iter().zip(vars.iter().map(|v| &v.ty))))
        };
        self.found[f].offer(FOUND, &mut self.rng, text);
    }

    /// With the values in it, but only one element of an array.
    fn keep(&mut self, v: &Value, ty: &Ty) {
        if !is_made_of_parts(ty) {
            return;
        }
        let i = self.values.iter().position(|(t, _)| t == ty).unwrap_or(self.values.len());
        if i == self.values.len() {
            self.values.push((ty.clone(), Pick::default()));
        }
        self.values[i].1.offer(VALUES, &mut self.rng, || (size(v) <= LARGEST).then(|| v.clone()));
        let p = self.p;
        match (v, ty) {
            (Value::Arr(xs), Ty::Arr(elem)) if !xs.is_empty() && is_made_of_parts(elem) => {
                let i = self.rng.below(xs.len());
                self.keep(&xs[i], elem);
            }
            (Value::Tuple(xs), Ty::Struct(s)) => {
                xs.iter().zip(&p.structs[*s].fields).for_each(|(x, field)| self.keep(x, &field.1));
            }
            (Value::Tuple(xs), Ty::Tuple(tys)) => xs.iter().zip(tys).for_each(|(x, ty)| self.keep(x, ty)),
            (Value::Variant(i, _, xs), Ty::Enum(e)) => {
                xs.iter().zip(&p.enums[*e].variants[*i].1).for_each(|(x, ty)| self.keep(x, ty));
            }
            _ => {}
        }
    }

    /// Mostly small numbers and limits, and often a number that relates to an earlier argument.
    fn args(&mut self, f: usize) -> Vec<Value> {
        let (f, mut seen) = (&self.p.fns[f], vec![]);
        f.vars[..f.params].iter().map(|v| self.value(&v.ty, &mut seen)).collect()
    }

    fn value(&mut self, ty: &Ty, seen: &mut Vec<i128>) -> Value {
        // Nothing was kept before the first run.
        if let Some((_, known)) = self.values.iter().find(|(t, known)| t == ty && !known.items.is_empty())
            && self.rng.below(4) > 0
        {
            let v = known.items[self.rng.below(known.items.len())].clone();
            numbers(&v, seen);
            return v;
        }
        match ty {
            Ty::Int(lo, hi) => {
                let n = self.rng.int(*lo, *hi, seen);
                seen.push(n);
                Value::Int(n)
            }
            Ty::Bool => {
                let n = self.rng.int(0, 1, seen);
                seen.push(n);
                Value::Bool(n == 1)
            }
            Ty::Arr(elem) => {
                let len = self.rng.below(6);
                let mut xs: Vec<Value> = (0..len).map(|_| self.value(elem, &mut seen.clone())).collect();
                if self.rng.below(2) == 0 {
                    xs.sort();
                }
                let v = Value::Arr(Arc::new(xs));
                numbers(&v, seen);
                v
            }
            Ty::Struct(s) => {
                let fields = &self.p.structs[*s].fields;
                Value::Tuple(fields.iter().map(|f| self.value(&f.1, seen)).collect())
            }
            Ty::Tuple(tys) => Value::Tuple(tys.iter().map(|t| self.value(t, seen)).collect()),
            Ty::Enum(e) => {
                let variants = &self.p.enums[*e].variants;
                let i = self.rng.below(variants.len());
                let fields = variants[i].1.iter().map(|t| self.value(t, seen)).collect();
                interp::variant(self.p, *e, i, fields)
            }
            Ty::Math => unreachable!("only in specifications"),
        }
    }
}

fn is_made_of_parts(ty: &Ty) -> bool {
    !matches!(ty, Ty::Int(..) | Ty::Bool) && *ty != Ty::Tuple(vec![])
}

fn size(v: &Value) -> usize {
    match v {
        Value::Int(_) | Value::Bool(_) => 1,
        Value::Arr(vs) => vs.iter().map(size).sum(),
        Value::Tuple(vs) | Value::Variant(_, _, vs) => vs.iter().map(size).sum(),
    }
}

/// Adds the lengths and integers in `v`.
fn numbers(v: &Value, seen: &mut Vec<i128>) {
    match v {
        Value::Int(n) => seen.push(*n),
        Value::Bool(b) => seen.push(*b as i128),
        Value::Arr(vs) => {
            seen.push(vs.len() as i128);
            vs.iter().for_each(|v| numbers(v, seen));
        }
        Value::Tuple(vs) | Value::Variant(_, _, vs) => vs.iter().for_each(|v| numbers(v, seen)),
    }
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

    fn int(&mut self, lo: i128, hi: i128, seen: &[i128]) -> i128 {
        let n = match self.below(16) {
            0 => lo,
            1 => hi,
            2 => hi / 2 + self.below(3) as i128,
            3..=7 if !seen.is_empty() => seen[self.below(seen.len())] + self.below(3) as i128 - 1,
            _ => self.below(9) as i128 - 3,
        };
        n.clamp(lo, hi)
    }
}
