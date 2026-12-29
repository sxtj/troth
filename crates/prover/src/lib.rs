//! Untrusted certificate search.
//!
//! `prove` looks for a certificate that `trothck` accepts. Nothing here is trusted: a bug can lose a
//! proof, but it can't make a wrong obligation pass the checker.

mod checker;
mod search;
mod simplex;

use checker::Verdict;
pub use checker::check;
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
    let mut context = ob.hyps.clone();
    context.push(Form::Not(Box::new(ob.goal.clone())));
    let cert = match search::refute(context, limits) {
        Ok(cert) => cert,
        Err((reason, model)) => return Outcome::Failed { model, reason },
    };
    match checker::verdict(ob, &cert) {
        Verdict::Accepted => Outcome::Proved(cert),
        Verdict::Rejected => Outcome::Failed { model: None, reason: Reason::Saturated },
        Verdict::Overflow => Outcome::Failed { model: None, reason: Reason::Overflow },
    }
}
