//! Leaves out what a verified program computes for its proofs only: a call of a lemma does nothing, and the copy of an array that it
//! gets isn't read either. Not proved, only tested, like all of native code.
//!
//! In a program that `trothck` has accepted, no statement faults, and a function with a measure returns. So a statement can go if
//! nobody needs what it changes, and a call only if the function has a measure.

use std::collections::{HashMap, HashSet};
use troth_core::Var;
use troth_core::sexpr::Sexpr;

/// Changes a core program. What is no statement stays, for the printer to report.
pub fn leave_out(program: &mut Sexpr) {
    let Sexpr::List(fns) = program else { return };
    let total: Vec<bool> = fns.iter().skip(1).map(is_total).collect();
    for f in fns {
        let Sexpr::List(parts) = f else { continue };
        let Some(body) = parts.last_mut() else { continue };
        let mut found = Found { total: &total, needed: vec![], sources: HashMap::new() };
        found.look(body);
        let needed = found.needed();
        shorten(body, &total, &needed);
    }
}

/// `(fn name params locals rets req ens (dec rank measure) body)`
fn is_total(f: &Sexpr) -> bool {
    matches!(f.node(), Ok(("fn", [.., dec, _])) if matches!(dec.node(), Ok(("dec", _))))
}

/// The variables that a statement changes, unless it has another effect: it can end the function, or run forever.
fn changes<'a>(s: &'a Sexpr, total: &[bool]) -> Option<&'a [Sexpr]> {
    match s.node().ok()? {
        ("assign" | "assignb" | "store" | "fill", [_, x, ..]) => Some(std::slice::from_ref(x)),
        ("call", [_, xs, f, _]) if total.get(f.num::<usize>().ok()?) == Some(&true) => xs.list().ok(),
        _ => None,
    }
}

/// Doesn't follow the order of statements, so a variable that is needed once is needed everywhere.
struct Found<'a> {
    total: &'a [bool],
    needed: Vec<Var>,
    /// What a variable is made of.
    sources: HashMap<Var, Vec<Var>>,
}

impl Found<'_> {
    fn look(&mut self, s: &Sexpr) {
        let Ok((kind, parts)) = s.node() else { return };
        if let Some(xs) = changes(s, self.total) {
            let mut read = vec![];
            // Also the variables that it changes, which does no harm.
            parts[1..].iter().for_each(|e| reads(e, &mut read));
            for x in xs.iter().filter_map(|x| x.num().ok()) {
                self.sources.entry(x).or_default().extend(&read);
            }
            return;
        }
        match (kind, parts) {
            ("seq", [s, t]) => {
                self.look(s);
                self.look(t);
            }
            ("ite", [_, b, s, t]) => {
                reads(b, &mut self.needed);
                self.look(s);
                self.look(t);
            }
            // The invariant and the measure don't run.
            ("while", [_, b, .., body]) => {
                reads(b, &mut self.needed);
                self.look(body);
            }
            ("skip" | "prove", _) => {}
            _ => parts.iter().for_each(|e| reads(e, &mut self.needed)),
        }
    }

    fn needed(self) -> HashSet<Var> {
        let (mut next, mut out) = (self.needed, HashSet::new());
        while let Some(x) = next.pop() {
            if out.insert(x) {
                next.extend(self.sources.get(&x).into_iter().flatten());
            }
        }
        out
    }
}

/// Adds the variables that an expression reads.
fn reads(e: &Sexpr, out: &mut Vec<Var>) {
    match e.node() {
        Ok(("var", [x])) => out.extend(x.num::<Var>()),
        _ => e.list().into_iter().flatten().for_each(|e| reads(e, out)),
    }
}

fn shorten(s: &mut Sexpr, total: &[bool], needed: &HashSet<Var>) {
    let is_needed = |x: &Sexpr| x.num().map_or(true, |x: Var| needed.contains(&x));
    if changes(s, total).is_some_and(|xs| !xs.iter().any(is_needed)) {
        *s = Sexpr::List(vec![Sexpr::Atom("skip".into())]);
    } else if let Sexpr::List(parts) = s {
        let kind = parts.first().and_then(|k| k.atom().ok());
        // shortcut: an `if` that only calls lemmas still looks at its condition, and what that reads is needed.
        let inner = match (kind, parts.len()) {
            (Some("seq"), 3) => 1..3,
            (Some("ite"), 5) => 3..5,
            (Some("while"), n) => n - 1..n,
            _ => 0..0,
        };
        parts[inner].iter_mut().for_each(|s| shorten(s, total, needed));
    }
}
