//! Untrusted certificate search.
//!
//! `prove` looks for a certificate that `trothck` accepts. Nothing here is trusted: a bug can lose a
//! proof, but it can't make a wrong obligation pass the checker.

mod checker;
mod goal;
mod same;
mod search;
mod simplex;

use checker::Verdict;
pub use checker::check;
use goal::Goals;
use std::collections::HashSet;
use troth_core::{Cert, Form, Int, Ob, Term};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Proved(Cert),
    /// `model` gives values to variables, lengths and elements in a branch that stayed open. It is a
    /// candidate for a counterexample: the obligation may still be valid.
    Failed {
        model: Option<Vec<(Term, Int)>>,
        reason: Reason,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// A branch stayed open and there was nothing left to try. Comes with a model, unless `check`
    /// rejected the certificate that was found, which is a bug in the search.
    Saturated,
    /// Out of steps, or a formula or the search is nested too deep.
    Timeout,
    /// A number didn't fit in `i128`.
    Overflow,
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Counts work, not time, so that the outcome is the same on every machine.
    pub steps: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { steps: 100_000_000 }
    }
}

pub fn prove(ob: &Ob, limits: &Limits) -> Outcome {
    // Before anything that recurses, such as `clone`.
    if !ob.hyps.iter().chain([&ob.goal]).all(|p| checker::fits(p, checker::MAX_DEPTH - 1)) {
        return Outcome::Failed { model: None, reason: Reason::Timeout };
    }
    // The checker counts them in everything that is known.
    let mut fresh = 0;
    for p in ob.hyps.iter().chain([&ob.goal]) {
        checker::terms(p, &mut |t| fresh = fresh.max(checker::above_vars(t)));
    }
    let context: Vec<_> = ob.hyps.iter().cloned().chain([Form::Not(Box::new(ob.goal.clone()))]).collect();
    let judge = |cert| match checker::verdict(ob, &cert) {
        Verdict::Accepted => Outcome::Proved(cert),
        Verdict::Rejected => Outcome::Failed { model: None, reason: Reason::Saturated },
        Verdict::Overflow => Outcome::Failed { model: None, reason: Reason::Overflow },
    };
    // Many instances of quantified facts make many linear forms. Without those of closed branches the search gets further, but
    // it finds other models, and misses some proofs about products.
    let quantified = context.iter().any(goal::is_quantified);
    // Many goals follow from what the search sees in its first steps. With many facts, a million steps take seconds.
    if quantified && let Ok(cert) = search::refute(context.clone(), fresh, limits.steps / 1000, false).0 {
        return judge(cert);
    }
    if quantified
        && let Some(cert) = same::refute(context.clone(), fresh, limits.steps / 10)
        && let proved @ Outcome::Proved(_) = judge(cert)
    {
        return proved;
    }
    // Most others follow from all that is known, or the search has soon seen everything.
    let many = match search::refute(context.clone(), fresh, limits.steps / 100, !quantified).0 {
        Ok(cert) => return judge(cert),
        Err((reason @ Reason::Saturated, model)) if !quantified => return Outcome::Failed { model, reason },
        Err((reason, _)) => quantified && reason != Reason::Saturated,
    };
    if many
        && let Some(cert) = Goals::new(limits.steps).refute(&mut context.clone(), HashSet::new(), fresh)
        && let proved @ Outcome::Proved(_) = judge(cert)
    {
        return proved;
    }
    let (reason, model) = match search::refute(context.clone(), fresh, limits.steps, true).0 {
        Ok(cert) => return judge(cert),
        Err(e) => e,
    };
    if many
        && reason != Reason::Saturated
        && let Ok(cert) = search::refute(context, fresh, limits.steps, false).0
    {
        return judge(cert);
    }
    Outcome::Failed { model, reason }
}
