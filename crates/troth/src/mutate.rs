//! Mutation tests of contracts: small defects in an implementation, and whether its contract notices them.
//!
//! A mutant is *killed* only if a run shows that it breaks the contract, and it *survives* only if the
//! checker accepts it. Everything else is unknown: a failed proof says nothing about the contract.

use crate::Compiled;
use crate::checker::{Checker, Outcome};
use crate::sample::{Value, sample};
use crate::verify::{self, Status};
use troth_core::{AExp, BExp, Cmp, Fn, Form, Label, Op, Prog, Stmt, Ty};
use troth_prover::Limits;

pub enum Fate {
    Killed(Vec<Value>, Outcome),
    Survived,
    Unknown,
}

pub struct Mutant {
    /// Index of the function that was changed.
    pub func: usize,
    pub label: Label,
    pub change: String,
    pub fate: Fate,
}

const SAMPLES: usize = 300;
const FUEL: u64 = 3000;
/// Less than for a proof, because most of the mutants that aren't killed have no proof.
const LIMITS: Limits = Limits { steps: 1_000_000 };

/// Mutants of every function that has `ensures`.
pub fn mutate(compiled: &Compiled, checker: &Checker) -> Result<Vec<Mutant>, String> {
    let core = &compiled.core;
    let mut all: Vec<(usize, Label, String, Fn)> = vec![];
    for (i, f) in core.iter().enumerate().filter(|(_, f)| f.ens != Form::Lit(true)) {
        for (label, change, body) in stmt(&f.body).into_iter().chain(zero(f)) {
            all.push((i, label, change, Fn { name: format!("{}-{}", f.name, all.len()), body, ..f.clone() }));
        }
    }
    let bad = checker.ill_typed(&with_mutants(core, &all))?;
    let mut n = core.len();
    all.retain(|_| {
        n += 1;
        !bad.contains(&(n - 1))
    });
    let runs = sample(&with_mutants(core, &all), checker, SAMPLES, FUEL)?;
    let mut fates: Vec<Option<Fate>> = runs
        .into_iter()
        .skip(core.len())
        .map(|s| s.counterexample.map(|(args, outcome)| Fate::Killed(args, outcome)))
        .collect();
    let open: Vec<_> =
        all.iter().zip(&fates).filter(|(_, fate)| fate.is_none()).map(|(m, _)| m.clone()).collect();
    let report = verify::prove(&with_mutants(core, &open), checker, &LIMITS)?;
    let mut status = report.status[core.len()..].iter();
    for fate in fates.iter_mut().filter(|fate| fate.is_none()) {
        *fate = Some(if status.next() == Some(&Status::Proved) { Fate::Survived } else { Fate::Unknown });
    }
    let mutants = all.into_iter().zip(fates);
    Ok(mutants
        .map(|((func, label, change, _), fate)| Mutant { func, label, change, fate: fate.unwrap() })
        .collect())
}

/// The program with its mutants after it, where a recursive mutant calls itself.
fn with_mutants(core: &Prog, mutants: &[(usize, Label, String, Fn)]) -> Prog {
    let mut out = core.clone();
    for (old, _, _, f) in mutants {
        let new = out.len() as u32;
        let mut f = f.clone();
        redirect(&mut f.body, *old as u32, new);
        out.push(f);
    }
    out
}

fn redirect(s: &mut Stmt, old: u32, new: u32) {
    match s {
        Stmt::Call(_, _, f, _) if *f == old => *f = new,
        Stmt::Seq(a, b) | Stmt::Ite(_, _, a, b) => {
            redirect(a, old, new);
            redirect(b, old, new);
        }
        Stmt::While(.., s) => redirect(s, old, new),
        _ => {}
    }
}

type Changes<T> = Vec<(String, T)>;

/// A body that returns zeros at once.
fn zero(f: &Fn) -> Option<(Label, String, Stmt)> {
    let ints = f.rets.iter().all(|(_, t)| matches!(t, Ty::Int(..))) && !f.rets.is_empty();
    ints.then(|| {
        (first_label(&f.body), "return zeros at once".into(), Stmt::Ret(0, vec![AExp::Lit(0); f.rets.len()]))
    })
}

fn first_label(s: &Stmt) -> Label {
    match s {
        Stmt::Skip => 0,
        Stmt::Seq(a, b) => {
            if **a == Stmt::Skip {
                first_label(b)
            } else {
                first_label(a)
            }
        }
        Stmt::Assign(l, ..)
        | Stmt::AssignB(l, ..)
        | Stmt::Store(l, ..)
        | Stmt::Fill(l, ..)
        | Stmt::Ite(l, ..)
        | Stmt::While(l, ..) => *l,
        Stmt::Assert(l, _) | Stmt::Prove(l, _) | Stmt::Call(l, ..) | Stmt::Ret(l, _) => *l,
    }
}

/// Every statement that differs from `s` by one change. Assertions and annotations stay as they are.
fn stmt(s: &Stmt) -> Vec<(Label, String, Stmt)> {
    let at = |l: Label, changes: Changes<Stmt>| {
        changes.into_iter().map(move |(d, s)| (l, d, s)).collect::<Vec<_>>()
    };
    let inside = |s: &Stmt, wrap: &dyn std::ops::Fn(Box<Stmt>) -> Stmt| {
        stmt(s).into_iter().map(|(l, d, s)| (l, d, wrap(Box::new(s)))).collect::<Vec<_>>()
    };
    let gone = |l: Label, what: &str| vec![(l, format!("remove this {what}"), Stmt::Skip)];
    match s {
        Stmt::Skip | Stmt::Assert(..) | Stmt::Prove(..) => vec![],
        Stmt::Assign(l, x, e) => {
            [gone(*l, "assignment"), at(*l, map(aexp(e), |e| Stmt::Assign(*l, *x, e)))].concat()
        }
        Stmt::AssignB(l, x, b) => at(*l, map(bexp(b), |b| Stmt::AssignB(*l, *x, b))),
        Stmt::Store(l, a, i, e) => [
            gone(*l, "store"),
            at(*l, map(aexp(i), |i| Stmt::Store(*l, *a, i, e.clone()))),
            at(*l, map(aexp(e), |e| Stmt::Store(*l, *a, i.clone(), e))),
        ]
        .concat(),
        Stmt::Fill(l, a, e, n) => [
            at(*l, map(aexp(e), |e| Stmt::Fill(*l, *a, e, n.clone()))),
            at(*l, map(aexp(n), |n| Stmt::Fill(*l, *a, e.clone(), n))),
        ]
        .concat(),
        Stmt::Seq(a, b) => {
            [inside(a, &|a| Stmt::Seq(a, b.clone())), inside(b, &|b| Stmt::Seq(a.clone(), b))].concat()
        }
        Stmt::Ite(l, b, s, t) => [
            at(*l, map(bexp(b), |b| Stmt::Ite(*l, b, s.clone(), t.clone()))),
            inside(s, &|s| Stmt::Ite(*l, b.clone(), s, t.clone())),
            inside(t, &|t| Stmt::Ite(*l, b.clone(), s.clone(), t)),
        ]
        .concat(),
        Stmt::While(l, b, inv, dec, s) => [
            at(*l, map(bexp(b), |b| Stmt::While(*l, b, inv.clone(), dec.clone(), s.clone()))),
            inside(s, &|s| Stmt::While(*l, b.clone(), inv.clone(), dec.clone(), s)),
        ]
        .concat(),
        Stmt::Call(l, xs, f, args) => at(*l, map(one_of(args), |args| Stmt::Call(*l, xs.clone(), *f, args))),
        Stmt::Ret(l, es) => at(*l, map(one_of(es), |es| Stmt::Ret(*l, es))),
    }
}

fn map<A, B>(changes: Changes<A>, f: impl std::ops::Fn(A) -> B) -> Changes<B> {
    changes.into_iter().map(|(d, a)| (d, f(a))).collect()
}

fn one_of(es: &[AExp]) -> Changes<Vec<AExp>> {
    let change = |i: usize| {
        map(aexp(&es[i]), move |e| {
            let mut es = es.to_vec();
            es[i] = e;
            es
        })
    };
    (0..es.len()).flat_map(change).collect()
}

fn aexp(e: &AExp) -> Changes<AExp> {
    let sub = |e: &AExp, wrap: &dyn std::ops::Fn(Box<AExp>) -> AExp| map(aexp(e), |e| wrap(Box::new(e)));
    match e {
        AExp::Var(_) => vec![],
        AExp::Lit(n) => [n - 1, n + 1].map(|m| (format!("{n} becomes {m}"), AExp::Lit(m))).into(),
        AExp::Bin(op, lo, hi, a, b) => {
            let (name, other, new) = match op {
                Op::Add => ("+", Op::Sub, "-"),
                Op::Sub => ("-", Op::Add, "+"),
                Op::Mul => ("*", Op::Add, "+"),
                Op::Div => ("/", Op::Mod, "%"),
                Op::Mod => ("%", Op::Div, "/"),
            };
            let swapped = AExp::Bin(other, *lo, *hi, a.clone(), b.clone());
            let mut out = vec![
                (format!("`{name}` becomes `{new}`"), swapped),
                (format!("drop the right side of `{name}`"), (**a).clone()),
            ];
            out.extend(sub(a, &|a| AExp::Bin(*op, *lo, *hi, a, b.clone())));
            out.extend(sub(b, &|b| AExp::Bin(*op, *lo, *hi, a.clone(), b)));
            out
        }
        AExp::Cast(lo, hi, e) => sub(e, &|e| AExp::Cast(*lo, *hi, e)),
        AExp::Len(a) => sub(a, &AExp::Len),
        AExp::Idx(a, i) => sub(i, &|i| AExp::Idx(a.clone(), i)),
    }
}

fn bexp(b: &BExp) -> Changes<BExp> {
    let mut out = vec![("negate this condition".into(), BExp::Not(Box::new(b.clone())))];
    let both = |a: &BExp,
                b: &BExp,
                join: fn(Box<BExp>, Box<BExp>) -> BExp,
                other: fn(Box<BExp>, Box<BExp>) -> BExp| {
        let (l, r) = (Box::new(a.clone()), Box::new(b.clone()));
        let mut out: Changes<BExp> = vec![
            ("swap `&&` and `||`".into(), other(l.clone(), r.clone())),
            ("drop the right side of the condition".into(), a.clone()),
            ("drop the left side of the condition".into(), b.clone()),
        ];
        out.extend(map(bexp(a), |a| join(Box::new(a), r.clone())));
        out.extend(map(bexp(b), |b| join(l.clone(), Box::new(b))));
        out
    };
    match b {
        BExp::Lit(_) | BExp::Var(_) => {}
        BExp::Cmp(c, x, y) => {
            match c {
                Cmp::Le => out.push(("`<=` becomes `<`".into(), BExp::Cmp(Cmp::Lt, x.clone(), y.clone()))),
                Cmp::Lt => out.push(("`<` becomes `<=`".into(), BExp::Cmp(Cmp::Le, x.clone(), y.clone()))),
                Cmp::Eq => out.push(("`==` becomes `<=`".into(), BExp::Cmp(Cmp::Le, x.clone(), y.clone()))),
            }
            out.extend(map(aexp(x), |x| BExp::Cmp(*c, x, y.clone())));
            out.extend(map(aexp(y), |y| BExp::Cmp(*c, x.clone(), y)));
        }
        BExp::Not(b) => out = map(bexp(b), |b| BExp::Not(Box::new(b))),
        BExp::And(a, b) => out.extend(both(a, b, BExp::And, BExp::Or)),
        BExp::Or(a, b) => out.extend(both(a, b, BExp::Or, BExp::And)),
    }
    out
}
