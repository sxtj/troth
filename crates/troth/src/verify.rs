//! `troth prove`: obligations from the checker, certificates from the search, verdicts from the checker.

use crate::checker::{Checker, Obligations, Shared, Verdict};
use std::sync::{Mutex, PoisonError};
use troth_core::source::{Exp, Fn, Prog, Spec, Ty};
use troth_core::{Cert, Form, Ob};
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
    /// Without `hyps`, `goal` and `vars` if it is proved.
    pub ob: Ob,
    pub id: String,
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
    let vcgen = checker.vcgen(tree)?;
    let searched = search(&vcgen, |shared| {
        let id = shared.id.clone();
        let ob = shared.ob();
        let (cert, reason) = match troth_prover::prove(&ob, limits) {
            Outcome::Proved(cert) => (Some(cert), None),
            Outcome::Failed { reason, .. } => (None, Some(reason)),
        };
        // What is known at every place takes many times as much memory as the rest.
        let ob = Ob { hyps: vec![], goal: Form::Lit(true), vars: vec![], ..ob };
        (Checked { ob, id, verdict: Verdict::Missing, reason }, cert)
    })?;
    let (mut obs, certs): (Vec<_>, Vec<_>) = searched.into_iter().unzip();
    let (verdicts, accepted) = checker.check(tree, &certs)?;
    if verdicts.len() != obs.len() {
        return Err(format!("trothck: {} verdicts for {} obligations", verdicts.len(), obs.len()));
    }
    for (c, (about, verdict)) in obs.iter_mut().zip(verdicts) {
        // `vcgen` and `check` make the obligations independently of each other, and messages come from the first.
        let ob = format!("{} {} {}", c.ob.func, c.ob.label, c.ob.kind);
        if about != ob {
            return Err(format!("trothck: a verdict about `{about}` for the obligation `{ob}`"));
        }
        c.verdict = verdict;
    }
    let status = status(tree, &obs);
    if accepted != status.iter().all(|s| *s == Status::Proved) {
        return Err("trothck's decision doesn't agree with its verdicts".into());
    }
    if !accepted {
        // The theorem is about whole programs, so check the proved functions as a program of their own.
        let (part, part_certs) = proved_part(tree, &obs, &certs, &status);
        if !checker.check(&part, &part_certs)?.1 {
            return Err("trothck rejects the proved functions on their own".into());
        }
        // For the report.
        for (c, ob) in obs.iter_mut().zip(vcgen.iter()?).filter(|(c, _)| c.verdict != Verdict::Ok) {
            c.ob = ob?.ob();
        }
    }
    Ok(Report { obs, status, accepted, certs })
}

/// For every function, whether `requires` can't be satisfied, so that its contract says nothing. Only for a
/// warning, so the checker doesn't see it, and with a tenth of the steps, because nearly every function has no contradiction to find.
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
    let vcgen = checker.vcgen(&tree.iter().map(probe).collect())?;
    let limits = Limits { steps: limits.steps / 10 };
    let mut proved = vec![false; tree.len()];
    let is_proved = |ob: &Ob| matches!(troth_prover::prove(ob, &limits), Outcome::Proved(_));
    let contradicts = |ob: Ob| (ob.func as usize, ob.kind == "prove" && is_proved(&ob));
    for (f, contradiction) in search(&vcgen, |shared| contradicts(shared.ob()))? {
        proved[f] |= contradiction;
    }
    Ok(proved)
}

/// Applies `each` to every obligation, with only one for each thread in memory. The results are in the order of the obligations,
/// whatever order the threads finish in.
fn search<T: Send>(obs: &Obligations, each: impl std::ops::Fn(Shared) -> T + Sync) -> Result<Vec<T>, String> {
    let obs = Mutex::new(obs.iter()?.enumerate());
    let work = || {
        let next = || obs.lock().unwrap_or_else(PoisonError::into_inner).next();
        let mut out = vec![];
        while let Some((i, ob)) = next() {
            out.push((i, each(ob?)));
        }
        Ok(out)
    };
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut out: Vec<(usize, T)> = std::thread::scope(|s| {
        let start = |_| {
            let thread = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, work);
            thread.expect("can't start a thread")
        };
        let threads: Vec<_> = (0..threads).map(start).collect();
        let found = threads.into_iter().map(|t| t.join().expect("the search doesn't panic"));
        found.collect::<Result<Vec<_>, String>>().map(|all| all.into_iter().flatten().collect())
    })?;
    out.sort_unstable_by_key(|(i, _)| *i);
    Ok(out.into_iter().map(|(_, x)| x).collect())
}

fn status(tree: &Prog, obs: &[Checked]) -> Vec<Status> {
    let mut own = vec![true; tree.len()];
    for c in obs {
        own[c.ob.func as usize] &= c.verdict == Verdict::Ok;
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
    obs: &[Checked],
    certs: &[Option<Cert>],
    status: &[Status],
) -> (Prog, Vec<Option<Cert>>) {
    let kept: Vec<usize> = (0..tree.len()).filter(|i| status[*i] == Status::Proved).collect();
    let new_index = |f| kept.iter().position(|i| *i == f).expect("callees are proved");
    let mut part: Prog = kept.iter().map(|i| tree[*i].clone()).collect();
    part.iter_mut().for_each(|f| f.body.renumber(&new_index));
    let certs = obs.iter().zip(certs).filter(|(c, _)| status[c.ob.func as usize] == Status::Proved);
    (part, certs.map(|(_, c)| c.clone()).collect())
}
