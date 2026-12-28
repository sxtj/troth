//! `troth prove`: obligations from the checker, certificates from the search, verdicts from the checker.

use crate::checker::{Checker, Verdict};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use troth_core::{Cert, Form, Ob, Prog, Stmt, Term};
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
    /// One per function of the core program.
    pub status: Vec<Status>,
    /// The checker's decision about the whole program.
    pub accepted: bool,
    pub certs: Vec<Option<Cert>>,
}

pub fn prove(core: &Prog, checker: &Checker, limits: &Limits) -> Result<Report, String> {
    if core.is_empty() {
        return Err("the program has no functions".into());
    }
    let obs = checker.obligations(core)?;
    let (certs, reasons): (Vec<_>, Vec<_>) = search(&obs, limits)
        .into_iter()
        .map(|o| match o {
            Outcome::Proved(cert) => (Some(cert), None),
            Outcome::Failed { reason, .. } => (None, Some(reason)),
        })
        .unzip();
    let (verdicts, accepted) = checker.check(core, &certs)?;
    if verdicts.len() != obs.len() {
        return Err(format!("trothck: {} verdicts for {} obligations", verdicts.len(), obs.len()));
    }
    let status = status(core, &obs, &verdicts);
    if accepted != status.iter().all(|s| *s == Status::Proved) {
        return Err("trothck's decision doesn't agree with its verdicts".into());
    }
    if !accepted {
        // The theorem is about whole programs, so check the proved functions as a program of their own.
        let (part, part_certs) = proved_part(core, &obs, &certs, &status);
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
pub fn vacuous(core: &Prog, limits: &Limits) -> Vec<bool> {
    let obs: Vec<Ob> = core.iter().map(contradiction).collect();
    search(&obs, limits).iter().map(|o| matches!(o, Outcome::Proved(_))).collect()
}

fn contradiction(f: &troth_core::Fn) -> Ob {
    let types = f.params.iter().map(|(x, t)| Form::HasTy(Term::Var(*x), *t));
    let hyps = types.chain([f.req.clone()]).collect();
    Ob { func: 0, label: 0, kind: "vacuous".into(), hyps, goal: Form::Lit(false), vars: vec![] }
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

fn status(core: &Prog, obs: &[Ob], verdicts: &[Verdict]) -> Vec<Status> {
    let mut own = vec![true; core.len()];
    for (ob, v) in obs.iter().zip(verdicts) {
        own[ob.func as usize] &= *v == Verdict::Ok;
    }
    // Take away functions that call one that isn't proved, until nothing changes.
    let mut proved = own.clone();
    loop {
        let next: Vec<bool> = (0..core.len())
            .map(|i| proved[i] && callees(&core[i].body).iter().all(|&g| proved.get(g) == Some(&true)))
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
    core: &Prog,
    obs: &[Ob],
    certs: &[Option<Cert>],
    status: &[Status],
) -> (Prog, Vec<Option<Cert>>) {
    let kept: Vec<usize> = (0..core.len()).filter(|i| status[*i] == Status::Proved).collect();
    let new_index = |f: u32| kept.iter().position(|i| *i == f as usize).expect("callees are proved") as u32;
    let mut part: Prog = kept.iter().map(|i| core[*i].clone()).collect();
    part.iter_mut().for_each(|f| renumber(&mut f.body, &new_index));
    let certs = obs.iter().zip(certs).filter(|(ob, _)| status[ob.func as usize] == Status::Proved);
    (part, certs.map(|(_, c)| c.clone()).collect())
}

/// Replaces the function index of every call.
pub fn renumber(s: &mut Stmt, new_index: &dyn Fn(u32) -> u32) {
    match s {
        Stmt::Call(_, _, f, _) => *f = new_index(*f),
        Stmt::Seq(a, b) | Stmt::Ite(_, _, a, b) => {
            renumber(a, new_index);
            renumber(b, new_index);
        }
        Stmt::While(.., s) => renumber(s, new_index),
        _ => {}
    }
}

fn callees(s: &Stmt) -> Vec<usize> {
    match s {
        Stmt::Call(_, _, f, _) => vec![*f as usize],
        Stmt::Seq(a, b) | Stmt::Ite(_, _, a, b) => [callees(a), callees(b)].concat(),
        Stmt::While(.., s) => callees(s),
        _ => vec![],
    }
}
