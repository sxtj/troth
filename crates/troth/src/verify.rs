//! `troth prove`: obligations from the checker, certificates from the search, verdicts from the checker.

use crate::checker::{Checker, Verdict};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use troth_core::source::{Exp, Fn, Prog, Spec, Ty};
use troth_core::{Cert, Ob};
use troth_prover::{Limits, Outcome, Reason};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// `trothck` accepted a program that has this function and everything that it calls.
    Proved,
    /// Its own obligations hold, but it calls a function that isn't proved.
    Conditional,
    Failed,
}

pub struct Checked {
    pub ob: Ob,
    pub verdict: Verdict,
    /// Why the search found no certificate.
    pub reason: Option<Reason>,
}

pub struct Report {
    pub obs: Vec<Checked>,
    /// One per function of the program.
    pub status: Vec<Status>,
    /// The checker's decision about the whole program.
    pub accepted: bool,
    pub certs: Vec<Option<Cert>>,
}

pub fn prove(tree: &Prog, checker: &Checker, limits: &Limits) -> Result<Report, String> {
    if tree.is_empty() {
        return Err("the program has no functions".into());
    }
    let obs = checker.obligations(tree)?;
    let (certs, reasons): (Vec<_>, Vec<_>) = search(&obs, limits)
        .into_iter()
        .map(|o| match o {
            Outcome::Proved(cert) => (Some(cert), None),
            Outcome::Failed { reason, .. } => (None, Some(reason)),
        })
        .unzip();
    let (verdicts, accepted) = checker.check(tree, &certs)?;
    if verdicts.len() != obs.len() {
        return Err(format!("trothck: {} verdicts for {} obligations", verdicts.len(), obs.len()));
    }
    let status = status(tree, &obs, &verdicts);
    if accepted != status.iter().all(|s| *s == Status::Proved) {
        return Err("trothck's decision doesn't agree with its verdicts".into());
    }
    if !accepted {
        // The theorem is about whole programs, so check the proved functions as a program of their own.
        let (part, part_certs) = proved_part(tree, &obs, &certs, &status);
        if !checker.check(&part, &part_certs)?.1 {
            return Err("trothck rejects the proved functions on their own".into());
        }
    }
    let obs = obs
        .into_iter()
        .zip(verdicts)
        .zip(reasons)
        .map(|((ob, verdict), reason)| Checked { ob, verdict, reason })
        .collect();
    Ok(Report { obs, status, accepted, certs })
}

/// For every function, whether `requires` can't be satisfied, so that its contract says nothing. Only for a
/// warning, so the checker doesn't see it.
pub fn vacuous(tree: &Prog, checker: &Checker, limits: &Limits) -> Result<Vec<bool>, String> {
    // Asks for a proof of a contradiction in a function that has nothing but the same `requires`.
    let probe = |f: &Fn| Fn {
        locals: vec![],
        ret: Ty::Unit,
        ens: Spec::Lit(1),
        dec: None,
        body: Exp::Prove(Spec::Lit(0)),
        ..f.clone()
    };
    let obs = checker.obligations(&tree.iter().map(probe).collect())?;
    let mut proved = vec![false; tree.len()];
    for (ob, outcome) in obs.iter().zip(search(&obs, limits)) {
        proved[ob.func as usize] |= ob.kind == "prove" && matches!(outcome, Outcome::Proved(_));
    }
    Ok(proved)
}

/// Results are in the order of `obs`, whatever order the threads finish in.
fn search(obs: &[Ob], limits: &Limits) -> Vec<Outcome> {
    let next = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(obs.len());
    let (send, receive) = mpsc::channel();
    let mut out: Vec<Option<Outcome>> = vec![None; obs.len()];
    std::thread::scope(|s| {
        for _ in 0..threads {
            let (next, send) = (&next, send.clone());
            let work = move || {
                while let Some((i, ob)) = {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    obs.get(i).map(|ob| (i, ob))
                } {
                    send.send((i, troth_prover::prove(ob, limits))).expect("the receiver lives longer");
                }
            };
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, work)
                .expect("can't start a thread");
        }
        drop(send);
        for (i, outcome) in receive {
            out[i] = Some(outcome);
        }
    });
    out.into_iter().map(|o| o.expect("every obligation was searched")).collect()
}

fn status(tree: &Prog, obs: &[Ob], verdicts: &[Verdict]) -> Vec<Status> {
    let mut own = vec![true; tree.len()];
    for (ob, v) in obs.iter().zip(verdicts) {
        own[ob.func as usize] &= *v == Verdict::Ok;
    }
    // Take away functions that call one that isn't proved, until nothing changes.
    let mut proved = own.clone();
    loop {
        let next: Vec<bool> = (0..tree.len())
            .map(|i| proved[i] && tree[i].body.callees().iter().all(|&g| proved.get(g) == Some(&true)))
            .collect();
        if next == proved {
            break;
        }
        proved = next;
    }
    let status = |(own, proved)| match (own, proved) {
        (_, true) => Status::Proved,
        (true, false) => Status::Conditional,
        (false, false) => Status::Failed,
    };
    own.into_iter().zip(proved).map(status).collect()
}

/// The proved functions, which only call each other, with their certificates.
fn proved_part(
    tree: &Prog,
    obs: &[Ob],
    certs: &[Option<Cert>],
    status: &[Status],
) -> (Prog, Vec<Option<Cert>>) {
    let kept: Vec<usize> = (0..tree.len()).filter(|i| status[*i] == Status::Proved).collect();
    let new_index = |f| kept.iter().position(|i| *i == f).expect("callees are proved");
    let mut part: Prog = kept.iter().map(|i| tree[*i].clone()).collect();
    part.iter_mut().for_each(|f| f.body.renumber(&new_index));
    let certs = obs.iter().zip(certs).filter(|(ob, _)| status[ob.func as usize] == Status::Proved);
    (part, certs.map(|(_, c)| c.clone()).collect())
}
