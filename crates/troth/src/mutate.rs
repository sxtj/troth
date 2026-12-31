//! Mutation tests of contracts: small defects in an implementation, and whether its contract notices them.
//!
//! A mutant is *killed* only if a run shows that it breaks the contract, and it *survives* only if the
//! checker accepts it. Everything else is unknown: a failed proof says nothing about the contract.

use crate::Compiled;
use crate::checker::{Checker, Outcome};
use crate::sample;
use crate::verify::{self, Status};
use troth_core::source::{Exp, Fn, Place, Prim, Prog, Ty};
use troth_core::{Cmp, Label, Op};
use troth_prover::Limits;

pub enum Fate {
    Killed(String, Outcome),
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

/// Mutants of every function that has `ensures`, is proved, and has a `requires` that something may satisfy.
pub fn mutate(compiled: &Compiled, checker: &Checker) -> Result<Vec<Mutant>, String> {
    let tree = &compiled.tree;
    let status = verify::prove(tree, checker, &Limits::default())?.status;
    let vacuous = verify::vacuous(tree, checker, &Limits::default())?;
    let mut all: Vec<(usize, Label, String, Fn)> = vec![];
    for (i, f) in tree.iter().enumerate() {
        if compiled.program.fns[i].ensures.is_empty() || status[i] != Status::Proved || vacuous[i] {
            continue;
        }
        let vars = compiled.program.fns[i].vars.len();
        let (nothing, muts) = (f.ret.leaves().is_empty(), f.vals < f.params.len());
        let change = if nothing { "return at once" } else { "return zeros at once" };
        let zeros = zero(&f.ret).filter(|_| muts || !nothing);
        let zeros = zeros.map(|e| (first_label(&f.body).unwrap_or(0), change.into(), e));
        for (label, change, body) in changes(&f.body, 0, vars).into_iter().chain(zeros) {
            all.push((i, label, change, Fn { name: format!("{}-{}", f.name, all.len()), body, ..f.clone() }));
        }
    }
    let bad = checker.ill_typed(&with_mutants(tree, &all))?;
    let mut n = tree.len();
    all.retain(|_| {
        n += 1;
        !bad.contains(&(n - 1))
    });
    let inputs = sample::inputs(compiled, SAMPLES);
    // The mutants have the same `requires`, and the program itself needn't run again.
    let of_mutants = all.iter().map(|m| &inputs[m.0].all[..inputs[m.0].fit]);
    let calls: Vec<&[String]> = tree.iter().map(|_| &[][..]).chain(of_mutants).collect();
    let runs = sample::run(&with_mutants(tree, &all), &calls, checker, FUEL)?;
    let mut fates: Vec<Option<Fate>> = runs
        .into_iter()
        .skip(tree.len())
        .map(|s| s.counterexample.map(|(args, outcome)| Fate::Killed(args, outcome)))
        .collect();
    let open: Vec<_> =
        all.iter().zip(&fates).filter(|(_, fate)| fate.is_none()).map(|(m, _)| m.clone()).collect();
    let report = verify::prove(&with_mutants(tree, &open), checker, &LIMITS)?;
    let mut status = report.status[tree.len()..].iter();
    for fate in fates.iter_mut().filter(|fate| fate.is_none()) {
        *fate = Some(if status.next() == Some(&Status::Proved) { Fate::Survived } else { Fate::Unknown });
    }
    let mutants = all.into_iter().zip(fates);
    Ok(mutants
        .map(|((func, label, change, _), fate)| Mutant { func, label, change, fate: fate.unwrap() })
        .collect())
}

/// The program with its mutants after it, where a recursive mutant calls itself.
fn with_mutants(tree: &Prog, mutants: &[(usize, Label, String, Fn)]) -> Prog {
    let mut out = tree.clone();
    for (old, _, _, f) in mutants {
        let new = out.len();
        let mut f = f.clone();
        f.body.renumber(&|g| if g == *old { new } else { g });
        out.push(f);
    }
    out
}

/// A value made of zeros, if there is one.
fn zero(t: &Ty) -> Option<Exp> {
    match t {
        Ty::Unit => Some(Exp::Unit),
        Ty::Int(..) => Some(Exp::Lit(0)),
        Ty::Arr(..) | Ty::Rows(_) => None,
        Ty::Pair(a, b) => Some(Exp::Pair(zero(a)?.into(), zero(b)?.into())),
        Ty::Sum(a, b) => Some(Exp::Inl((**b).clone(), zero(a)?.into())),
    }
}

/// Every expression that differs from `e` by one change, with the position of the change. `label` is the position of
/// the code around `e`, and `vars` the number of variables in the source. Assertions and annotations stay as they are.
fn changes(e: &Exp, label: Label, vars: usize) -> Vec<(Label, String, Exp)> {
    if let Exp::Assert(_) = e {
        return vec![];
    }
    let label = if let Exp::At(l, _) = e { *l } else { label };
    let mut out: Vec<_> = here(e, vars).into_iter().map(|(change, e)| (label, change, e)).collect();
    for (i, part) in e.parts().into_iter().enumerate() {
        for (label, change, new) in changes(part, label, vars) {
            let mut e = e.clone();
            *e.parts_mut()[i] = new;
            out.push((label, change, e));
        }
    }
    out
}

/// Changes of `e` itself, not of its parts.
fn here(e: &Exp, vars: usize) -> Vec<(String, Exp)> {
    let negated = |c: &Exp| Exp::Prim(Prim::Not, c.clone().into());
    let negate = "negate this condition".to_string();
    match e {
        Exp::Lit(n) => [n - 1, n + 1].map(|m| (format!("{n} becomes {m}"), Exp::Lit(m))).into(),
        // Nobody wrote this one.
        Exp::Assign(Place::Var(x), _) if *x >= vars => vec![],
        Exp::Assign(..) => vec![("remove this assignment".into(), Exp::Unit)],
        Exp::Store(..) | Exp::StoreRow(..) => vec![("remove this store".into(), Exp::Unit)],
        // It is ill-typed, and left out, if something needs the result.
        Exp::Call(_, _, p) if *p != Place::Unit => vec![("remove this call".into(), Exp::Unit)],
        Exp::Prim(Prim::Bin(op, lo, hi), a) => {
            let (name, other, new) = match op {
                Op::Add => ("+", Op::Sub, "-"),
                Op::Sub => ("-", Op::Add, "+"),
                Op::Mul => ("*", Op::Add, "+"),
                Op::Div => ("/", Op::Mod, "%"),
                Op::Mod => ("%", Op::Div, "/"),
            };
            let swapped = Exp::Prim(Prim::Bin(other, *lo, *hi), a.clone());
            let mut out = vec![(format!("`{name}` becomes `{new}`"), swapped)];
            if let Exp::Pair(left, _) = &**a {
                out.push((format!("drop the right side of `{name}`"), (**left).clone()));
            }
            out
        }
        Exp::Prim(Prim::Cmp(c), a) => {
            let (name, other, new) = match c {
                Cmp::Le => ("<=", Cmp::Lt, "<"),
                Cmp::Lt => ("<", Cmp::Le, "<="),
                Cmp::Eq => ("==", Cmp::Le, "<="),
            };
            let swapped = Exp::Prim(Prim::Cmp(other), a.clone());
            vec![(negate, negated(e)), (format!("`{name}` becomes `{new}`"), swapped)]
        }
        Exp::And(a, b) | Exp::Or(a, b) => {
            let (a, b) = (a.clone(), b.clone());
            let swapped = if let Exp::And(..) = e {
                Exp::Or(a.clone(), b.clone())
            } else {
                Exp::And(a.clone(), b.clone())
            };
            vec![
                (negate, negated(e)),
                ("swap `&&` and `||`".into(), swapped),
                ("drop the right side of the condition".into(), *a),
                ("drop the left side of the condition".into(), *b),
            ]
        }
        // Other conditions are negated above.
        Exp::Ite(t, c, a, b) if is_value(c) => {
            vec![(negate, Exp::Ite(t.clone(), negated(c).into(), a.clone(), b.clone()))]
        }
        Exp::Loop(c, inv, dec, body) if is_value(c) => {
            vec![(negate, Exp::Loop(negated(c).into(), inv.clone(), dec.clone(), body.clone()))]
        }
        _ => vec![],
    }
}

/// Whether a condition is just a variable, a call and the like.
fn is_value(c: &Exp) -> bool {
    match c {
        Exp::At(_, c) => is_value(c),
        _ => !matches!(c, Exp::Prim(Prim::Cmp(_) | Prim::Not, _) | Exp::And(..) | Exp::Or(..) | Exp::Lit(_)),
    }
}

fn first_label(e: &Exp) -> Option<Label> {
    match e {
        // Not a `prove`, which `tree.rs` also adds for `requires`.
        Exp::Seq(a, b) if matches!(&**a, Exp::At(_, p) if matches!(**p, Exp::Prove(_))) => first_label(b),
        Exp::Seq(a, _) => first_label(a),
        Exp::At(l, a) if !matches!(**a, Exp::Seq(..)) => Some(*l),
        // All of the function, if there is nothing else in it.
        Exp::At(l, a) => first_label(a).or(Some(*l)),
        _ => e.parts().first().and_then(|a| first_label(a)),
    }
}
