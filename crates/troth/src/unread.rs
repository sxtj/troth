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
        let mut found = Found { total: &total, needed: vec![], reads: vec![], changed: HashMap::new() };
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
    /// What each statement reads that is only there for the variables that it changes, and for each variable the numbers of these statements.
    reads: Vec<Vec<Var>>,
    changed: HashMap<Var, Vec<usize>>,
}

impl Found<'_> {
    /// Returns the variables that a statement changes if it does nothing else.
    fn look(&mut self, s: &Sexpr) -> Option<Vec<Var>> {
        let (kind, parts) = s.node().ok()?;
        if let Some(xs) = changes(s, self.total) {
            let xs: Vec<Var> = xs.iter().filter_map(|x| x.num().ok()).collect();
            // Also the variables that it changes, which does no harm.
            self.only_for(&xs, &parts[1..]);
            return Some(xs);
        }
        match (kind, parts) {
            ("skip" | "prove", _) => Some(vec![]),
            ("seq", [s, t]) => self.both(s, t),
            ("ite", [_, b, s, t]) => {
                let xs = self.both(s, t);
                match &xs {
                    Some(xs) => self.only_for(xs, std::slice::from_ref(b)),
                    None => reads(b, &mut self.needed),
                }
                xs
            }
            // The invariant and the measure don't run.
            ("while", [_, b, .., body]) => {
                reads(b, &mut self.needed);
                self.look(body);
                None
            }
            _ => {
                parts.iter().for_each(|e| reads(e, &mut self.needed));
                None
            }
        }
    }

    fn both(&mut self, s: &Sexpr, t: &Sexpr) -> Option<Vec<Var>> {
        let (xs, ys) = (self.look(s), self.look(t));
        let (mut xs, mut ys) = (xs?, ys?);
        // Long programs are nested to the right.
        if xs.len() < ys.len() {
            std::mem::swap(&mut xs, &mut ys);
        }
        xs.append(&mut ys);
        Some(xs)
    }

    fn only_for(&mut self, xs: &[Var], read: &[Sexpr]) {
        let mut found = vec![];
        read.iter().for_each(|e| reads(e, &mut found));
        for x in xs {
            self.changed.entry(*x).or_default().push(self.reads.len());
        }
        self.reads.push(found);
    }

    fn needed(mut self) -> HashSet<Var> {
        let mut out = HashSet::new();
        while let Some(x) = self.needed.pop() {
            if out.insert(x) {
                for i in self.changed.get(&x).into_iter().flatten() {
                    self.needed.append(&mut self.reads[*i]);
                }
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

/// Whether a statement does nothing.
fn is_nothing(s: &Sexpr) -> bool {
    match s.node() {
        Ok(("skip" | "prove", _)) => true,
        Ok(("seq", parts)) => parts.iter().all(is_nothing),
        _ => false,
    }
}

fn shorten(s: &mut Sexpr, total: &[bool], needed: &HashSet<Var>) {
    let is_needed = |x: &Sexpr| x.num().map_or(true, |x: Var| needed.contains(&x));
    let skip = || Sexpr::List(vec![Sexpr::Atom("skip".into())]);
    if changes(s, total).is_some_and(|xs| !xs.iter().any(is_needed)) {
        *s = skip();
    } else if let Sexpr::List(parts) = s {
        let kind = parts.first().and_then(|k| k.atom().ok());
        // shortcut: a loop that only calls lemmas stays, and what its condition reads is needed.
        let inner = match (kind, parts.len()) {
            (Some("seq"), 3) => 1..3,
            (Some("ite"), 5) => 3..5,
            (Some("while"), n) => n - 1..n,
            _ => 0..0,
        };
        let is_if = inner == (3..5);
        parts[inner].iter_mut().for_each(|s| shorten(s, total, needed));
        if is_if && parts[3..].iter().all(is_nothing) {
            *s = skip();
        }
    }
}
