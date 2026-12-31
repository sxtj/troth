//! Proves a claim about an element from the same claim about others.
//!
//! A loop that appends an element, or looks at the next one, keeps what holds for all of them. To prove that, the claim about the old
//! elements is needed, and the one about the new element, and then only that both speak about the same values. So two claims are
//! taken apart side by side, and the search only sees single comparisons.

use crate::checker::{disjuncts, instance, parts, skolemize};
use crate::goal::is_quantified;
use crate::search;
use std::hash::{DefaultHasher, Hash, Hasher};
use troth_core::*;

struct Same {
    context: Vec<Form>,
    /// Whether the search gets to see a formula.
    seen: Vec<bool>,
    /// What the claim is about.
    element: Term,
    claim: u64,
    /// How much one comparison, and all of them together, may work.
    each: u64,
    steps: u64,
    /// Whether the last call of `with` has tried all of its facts in vain.
    over: bool,
}

/// A refutation of the context, if its last formula is the negation of a claim about all elements. Variables from `fresh` on are free.
pub fn refute(mut context: Vec<Form>, fresh: u64, steps: u64) -> Option<Cert> {
    let last = context.len().checked_sub(1)?;
    let x = Term::Var(Var::try_from(fresh).ok()?);
    // What was made from it says the same.
    let goal = std::mem::replace(&mut context[last], Form::Lit(true));
    let new = parts(&goal);
    if !new.is_empty() {
        context.extend(new);
        return Some(Cert::Expand(last as u32, Box::new(refute(context, fresh, steps)?)));
    }
    context.extend(skolemize(&goal, &x)?);
    Some(Cert::Skolem(last as u32, Box::new(refute_one(context, x, fresh + 1, steps)?)))
}

/// The same for a claim about `element`.
fn refute_one(context: Vec<Form>, element: Term, fresh: u64, steps: u64) -> Option<Cert> {
    let last = context.len() - 1;
    // There is nothing to take apart, and many facts look like it.
    if is_atom(&context[last]) {
        return None;
    }
    let claim = shape(&context[last], &mut |_| {});
    let seen = context.iter().map(|p| is_atom(p) || is_link(p)).collect();
    let mut same = Same { context, seen, element, claim, each: steps / 20, steps, over: false };
    let facts = (0..last).filter(|i| same.has_claim(&same.context[*i]));
    // Those about many elements say for which.
    let (many, one): (Vec<_>, Vec<_>) = facts.partition(|i| is_quantified(&same.context[*i]));
    if many.is_empty() { None } else { same.with(&[many, one].concat(), last, fresh) }
}

impl Same {
    fn has_claim(&self, p: &Form) -> bool {
        let mut found = false;
        shape(p, &mut |s| found |= s == self.claim);
        found
    }

    fn push(&mut self, p: Form, seen: bool) -> usize {
        self.context.push(p);
        self.seen.push(seen);
        self.context.len() - 1
    }

    /// Runs `f` with what it adds, and takes that away again.
    fn within(&mut self, f: impl FnOnce(&mut Self) -> Option<Cert>) -> Option<Box<Cert>> {
        let before = self.context.len();
        self.steps = self.steps.saturating_sub(before as u64);
        if self.steps == 0 {
            return None;
        }
        let cert = f(self);
        self.context.truncate(before);
        self.seen.truncate(before);
        cert.map(Box::new)
    }

    /// Refutes formula `not`, the negated claim, with one of these facts.
    fn with(&mut self, facts: &[usize], not: usize, fresh: u64) -> Option<Cert> {
        for (n, i) in facts.iter().enumerate() {
            self.over = false;
            if let Some(cert) = self.within(|s| s.with_one(*i, &facts[n + 1..], not, fresh)) {
                return Some(*cert);
            }
            // The other facts were tried already, and more was known then.
            if self.over {
                break;
            }
        }
        self.over = true;
        None
    }

    /// The same where a fact doesn't say anything because `unless` holds. That can be impossible. Otherwise the next facts are needed.
    fn without(&mut self, unless: Form, facts: &[usize], not: usize, fresh: u64) -> Option<Box<Cert>> {
        self.within(|s| {
            s.push(unless, true);
            let before = s.seen.clone();
            s.seen.iter_mut().zip(&s.context).for_each(|(seen, p)| *seen |= is_small(p));
            let cert = s.search(not, not, fresh);
            s.seen = before;
            cert.or_else(|| s.with(facts, not, fresh))
        })
    }

    fn with_one(&mut self, i: usize, others: &[usize], not: usize, fresh: u64) -> Option<Cert> {
        let p = self.context[i].clone();
        if shape(&p, &mut |_| {}) == self.claim {
            return self.pair(i, not, fresh);
        }
        if let Some(Form::Imp(inside, then)) = instance(&p, &self.element) {
            let holds = self.within(|s| {
                let k = s.push((*inside).clone(), true);
                let j = s.push(Form::Imp(inside.clone(), then.clone()), false);
                let outside = Box::new(Cert::Contra(j as u32 + 1, k as u32));
                let l = s.push(*then, false);
                let rest = s.within(|s| s.with_one(l, others, not, fresh))?;
                let cases = Box::new(Cert::Cases(j as u32, outside, rest));
                Some(Cert::Inst(i as u32, s.element.clone(), cases))
            })?;
            let fails = self.without(Form::Not(inside.clone()), others, not, fresh)?;
            return Some(Cert::Split(*inside, holds, fails));
        }
        if let Form::Imp(..) = p {
            let (unless, then) = disjuncts(&p)?;
            // A premise about many elements is a claim of its own.
            if !self.has_claim(&then) || is_quantified(&unless) {
                return None;
            }
            // First what fails quickly if this fact is about something else.
            let holds = self.within(|s| {
                let j = s.push(then, false);
                s.with_one(j, others, not, fresh)
            })?;
            let fails = self.without(unless, others, not, fresh)?;
            return Some(Cert::Cases(i as u32, fails, holds));
        }
        // Everything that this says at once, because it can also be needed to show that the claim applies.
        let mut todo = vec![i];
        let (mut path, mut claims) = (vec![], vec![]);
        while let Some(i) = todo.pop() {
            let p = &self.context[i];
            let is_claim = shape(p, &mut |_| {}) == self.claim;
            let new = if is_claim || is_atom(p) { vec![] } else { parts(p) };
            if new.is_empty() {
                claims.extend(self.has_claim(p).then_some(i));
                continue;
            }
            path.push(i);
            let first = self.context.len();
            for p in new {
                let seen = is_atom(&p);
                self.push(p, seen);
            }
            todo.extend((first..self.context.len()).rev());
        }
        if path.is_empty() {
            return None;
        }
        claims.extend(others);
        let rest = *self.within(|s| s.with(&claims, not, fresh))?;
        Some(path.into_iter().rev().fold(rest, |c, i| Cert::Expand(i as u32, Box::new(c))))
    }

    /// Refutes formulas `i` and `j`, where one is the negation of the other except for some terms.
    fn pair(&mut self, i: usize, j: usize, fresh: u64) -> Option<Cert> {
        let (p, q) = (self.context[i].clone(), self.context[j].clone());
        for (i, p, j, q) in [(i, &p, j, &q), (j, &q, i, &p)] {
            if matches!(q, Form::Not(q) if **q == *p) {
                return Some(Cert::Contra(j as u32, i as u32));
            }
        }
        for (i, p, j, q) in [(i, &p, j, &q), (j, &q, i, &p)] {
            let new = parts(p);
            let first = self.context.len();
            if let [one] = &new[..] {
                self.push(one.clone(), is_atom(one));
                let rest = self.within(|s| s.pair(first, j, fresh))?;
                return Some(Cert::Expand(i as u32, rest));
            }
            if let ([a, b], Some((c, d))) = (&new[..], disjuncts(q)) {
                for p in [a, b] {
                    self.push(p.clone(), is_atom(p));
                }
                let mut side = |k, q: Form| {
                    self.within(|s| {
                        let seen = is_atom(&q);
                        let j = s.push(q, seen);
                        s.pair(k, j, fresh)
                    })
                };
                let (left, right) = (side(first, c)?, side(first + 1, d)?);
                return Some(Cert::Expand(i as u32, Box::new(Cert::Cases(j as u32, left, right))));
            }
            let x = Term::Var(Var::try_from(fresh).ok()?);
            if let (Some(new), Some(all)) = (skolemize(p, &x), instance(q, &x)) {
                for p in new {
                    let seen = is_atom(&p);
                    self.push(p, seen);
                }
                let not = self.context.len() - 1;
                let (unless, then) = disjuncts(&all)?;
                let k = self.push(all, false);
                let outside = self.within(|s| {
                    let k = s.push(unless, true);
                    s.search(k, k, fresh + 1)
                })?;
                let inside = self.within(|s| {
                    let seen = is_atom(&then);
                    let k = s.push(then, seen);
                    s.pair(k, not, fresh + 1)
                })?;
                let cases = Box::new(Cert::Cases(k as u32, outside, inside));
                return Some(Cert::Skolem(i as u32, Box::new(Cert::Inst(j as u32, x, cases))));
            }
        }
        self.search(i, j, fresh)
    }

    /// Refutes formulas `i` and `j` with everything that is simple.
    fn search(&mut self, i: usize, j: usize, fresh: u64) -> Option<Cert> {
        let fact = |(k, p): (usize, &Form)| {
            if self.seen[k] || k == i || k == j { p.clone() } else { Form::Lit(true) }
        };
        let facts = self.context.iter().enumerate().map(fact).collect();
        let (found, used) = search::refute(facts, fresh, self.each.min(self.steps), false);
        self.steps = self.steps.saturating_sub(used);
        found.ok()
    }
}

/// Equal for formulas that differ only in their terms, except for numbers that something is compared with. `each` gets it for every part,
/// where a negation counts as what it negates.
fn shape(p: &Form, each: &mut impl FnMut(u64)) -> u64 {
    let mut h = DefaultHasher::new();
    std::mem::discriminant(p).hash(&mut h);
    match p {
        Form::Lit(b) => b.hash(&mut h),
        Form::Not(p) => return shape(p, each),
        Form::Cmp(cmp, a, b) => {
            std::mem::discriminant(cmp).hash(&mut h);
            for t in [a, b] {
                if let Term::Lit(n) = t { Some(n) } else { None }.hash(&mut h);
            }
        }
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => {
            shape(p, each).hash(&mut h);
            shape(q, each).hash(&mut h);
        }
        Form::All(_, _, p) => shape(p, each).hash(&mut h),
        Form::AEq(..) | Form::Perm(..) | Form::HasTy(..) => {}
    }
    let found = h.finish();
    each(found);
    found
}

/// Whether there are no cases in it.
fn is_atom(p: &Form) -> bool {
    match p {
        Form::Not(p) => {
            !matches!(**p, Form::And(..) | Form::Or(..) | Form::Imp(..) | Form::All(..)) && is_atom(p)
        }
        Form::And(p, q) => is_atom(p) && is_atom(q),
        Form::Or(..) | Form::Imp(..) | Form::All(..) => false,
        _ => true,
    }
}

/// Whether it has at most four comparisons, and none about many elements.
fn is_small(p: &Form) -> bool {
    fn size(p: &Form) -> usize {
        match p {
            Form::Not(p) => size(p),
            Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => size(p).saturating_add(size(q)),
            Form::All(..) => usize::MAX,
            _ => 1,
        }
    }
    size(p) <= 4
}

/// Whether this says that arrays have equal elements: `forall k in a..b: x[k] == y[k]`. If the elements are structs, it says so for each field.
pub fn is_link(p: &Form) -> bool {
    fn is_equal(p: &Form) -> bool {
        match p {
            // The last field is followed by `true`.
            Form::And(p, q) => is_equal(p) && (**q == Form::Lit(true) || is_equal(q)),
            Form::Cmp(Cmp::Eq, Term::Sel(_, i), Term::Sel(_, j)) => i == j,
            _ => false,
        }
    }
    matches!(p, Form::All(_, _, p) if is_equal(p))
}
