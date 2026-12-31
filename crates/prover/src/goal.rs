//! Takes the goal apart, and proves each part from the facts that may have to do with it.
//!
//! At one place in a program, much is known that has nothing to do with the goal. The search tries every quantified fact at every
//! index, so it can give up on a goal that follows from two of a hundred hypotheses.

use crate::checker::{disjuncts, parts, skolemize, subterms, terms};
use crate::same::is_link;
use crate::search;
use std::collections::{HashMap, HashSet};
use troth_core::*;

/// A goal isn't taken into more parts than this.
const MAX_PARTS: u32 = 200;

pub struct Goals {
    /// How much each search may work, and all of them together.
    each: u64,
    all: u64,
    parts: u32,
}

impl Goals {
    pub fn new(steps: u64) -> Goals {
        Goals { each: steps / 10, all: steps, parts: 0 }
    }

    /// A refutation of the context, whose last formula is the negated goal. Variables from `fresh` on are free. The arrays in
    /// `about` are those that the goal has assumed something about.
    pub fn refute(
        &mut self,
        context: &mut Vec<Form>,
        mut about: HashSet<Var>,
        mut fresh: u64,
    ) -> Option<Cert> {
        let mut path: Vec<Box<dyn FnOnce(Box<Cert>) -> Cert>> = vec![];
        let cert = loop {
            let last = context.len() - 1;
            let i = last as u32;
            let goal = &context[last];
            let is_and = matches!(goal, Form::Not(p) if matches!(**p, Form::And(..)));
            let new = parts(goal);
            if !new.is_empty() {
                path.push(Box::new(move |c| Cert::Expand(i, c)));
                new[..new.len() - 1].iter().filter(|p| !is_quantified(p)).for_each(|p| arrays(p, &mut about));
                context.extend(new);
            } else if let Some(new) = Var::try_from(fresh).ok().and_then(|y| skolemize(goal, &Term::Var(y))) {
                path.push(Box::new(move |c| Cert::Skolem(i, c)));
                fresh += 1;
                context.extend(new);
            } else if let Some((p, q)) = disjuncts(goal).filter(|_| is_and && self.parts < MAX_PARTS) {
                self.parts += 1;
                context[last] = Form::Lit(true);
                context.push(p);
                let first = self.refute(context, about.clone(), fresh)?;
                path.push(Box::new(move |c| Cert::Cases(i, Box::new(first), c)));
                context.truncate(last + 1);
                context.push(q);
            } else {
                break self.refute_part(context, about, fresh)?;
            }
            // Its parts say the same.
            context[last] = Form::Lit(true);
        };
        Some(path.into_iter().rev().fold(cert, |c, step| step(Box::new(c))))
    }

    /// Tries it without quantified facts about arrays that the goal isn't about, and then with more and more of them.
    fn refute_part(&mut self, context: &[Form], mut about: HashSet<Var>, fresh: u64) -> Option<Cert> {
        arrays(context.last()?, &mut about);
        let facts: Vec<_> = context
            .iter()
            .map(|p| {
                let mut found = HashSet::new();
                arrays(p, &mut found);
                (p, found)
            })
            .collect();
        let mut linked: HashMap<Var, Vec<&HashSet<Var>>> = HashMap::new();
        for (_, found) in facts.iter().filter(|(p, _)| is_link(p)) {
            found.iter().for_each(|x| linked.entry(*x).or_default().push(found));
        }
        let mut new: Vec<Var> = about.iter().copied().collect();
        while let Some(x) = new.pop() {
            let found = linked.remove(&x).into_iter().flatten().flatten();
            new.extend(found.filter(|y| about.insert(**y)));
        }
        let others = |(p, found): &(&Form, HashSet<Var>)| match () {
            () if !is_quantified(p) => 0,
            () if is_index(p) => usize::MAX,
            () => found.difference(&about).count(),
        };
        let others: Vec<_> = facts.iter().map(others).collect();
        // This and the copies below are work too.
        self.all = self.all.saturating_sub(context.len() as u64);
        let mut left_out = None;
        for most in [0, 1, 2, 4] {
            let count = others.iter().filter(|n| **n > most).count();
            if left_out.replace(count) == Some(count) {
                continue;
            }
            // They become `true`, so that the others keep their numbers.
            let fact = |(p, n): (&Form, &usize)| if *n > most { Form::Lit(true) } else { p.clone() };
            let facts = context.iter().zip(&others).map(fact).collect();
            let (found, used) = search::refute(facts, fresh, self.each.min(self.all), false);
            self.all = self.all.saturating_sub(used);
            if let Ok(cert) = found {
                return Some(cert);
            }
        }
        None
    }
}

pub fn is_quantified(p: &Form) -> bool {
    match p {
        Form::All(..) => true,
        Form::Not(p) => is_quantified(p),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => is_quantified(p) || is_quantified(q),
        _ => false,
    }
}

/// Whether this only says that something is inside of arrays. For every index in a contract there is a fact like this.
fn is_index(p: &Form) -> bool {
    match p {
        Form::All(_, _, p) | Form::Imp(_, p) | Form::Or(_, p) => is_index(p),
        Form::And(p, q) => is_index(p) && is_index(q),
        Form::Cmp(Cmp::Le, a, _) => *a == Term::Lit(0),
        Form::Cmp(Cmp::Lt, _, b) => matches!(b, Term::Len(_)),
        _ => false,
    }
}

/// The variables that are arrays.
fn arrays(p: &Form, out: &mut HashSet<Var>) {
    fn array(a: &Term, out: &mut HashSet<Var>) {
        if let Term::Var(x) = a {
            out.insert(*x);
        }
    }
    fn in_term(t: &Term, out: &mut HashSet<Var>) {
        if let Term::Len(a) | Term::Sel(a, _) | Term::Upd(a, ..) = t {
            array(a, out);
        }
        subterms(t, &mut |s| in_term(s, out));
    }
    match p {
        Form::Not(p) | Form::All(_, _, p) => arrays(p, out),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => {
            arrays(p, out);
            arrays(q, out);
        }
        Form::AEq(a, b) => {
            array(a, out);
            array(b, out);
        }
        Form::Perm(a, b) => a.iter().chain(b).for_each(|a| array(a, out)),
        _ => {}
    }
    terms(p, &mut |t| in_term(t, out));
}
