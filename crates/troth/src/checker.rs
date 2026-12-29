//! Talks to `trothck`, the checker that is proved sound in Lean.

use crate::limits::{self, Limits, Watched};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::mpsc;
use std::time::Instant;
use troth_core::sexpr::{self, Sexpr};
use troth_core::source::{self, Prog};
use troth_core::{Cert, Ob};

pub struct Checker {
    pub path: PathBuf,
    /// `trothck` is stopped when it exceeds these.
    pub limits: Limits,
}

fn read_all(mut pipe: impl Read) -> std::io::Result<Vec<u8>> {
    let mut out = vec![];
    pipe.read_to_end(&mut out).map(|_| out)
}

/// A directory for one exchange with the checker, removed when dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Result<Scratch, String> {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = PathBuf::from(format!("{}-{n}", limits::scratch_prefix().display()));
            match std::fs::create_dir(&dir) {
                Ok(()) => return Ok(Scratch(dir)),
                // Left by an earlier process with this number, or somebody else has prepared it.
                Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("can't create {}: {e}", dir.display())),
            }
        }
    }
    fn file(&self, name: &str, text: &str) -> Result<PathBuf, String> {
        let path = self.0.join(name);
        std::fs::write(&path, text).map_err(|e| format!("can't write {}: {e}", path.display()))?;
        Ok(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Ok,
    Missing,
    Rejected,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Results, and whether `ensures` holds of them.
    Done(String, bool),
    Fault(String),
    Fuel,
    /// An array or a quantifier's range was too large to run. `req` is false then.
    Limit,
}

/// The outcome of one run, and whether the arguments satisfy `requires`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub req: bool,
    pub outcome: Outcome,
}

/// Says how `trothck` ended too, because it prints nothing if it was killed.
fn no_answer(command: &str, out: &Output) -> String {
    format!("trothck {command} ended with {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim())
}

impl Checker {
    /// `$TROTHCK`, then next to this program, then the build directory of this repository.
    pub fn find() -> Result<Checker, String> {
        let limits = Limits::from_env()?;
        if let Some(path) = std::env::var_os("TROTHCK") {
            // A full path, so that the program that runs is the one whose hash goes into the evidence.
            let path = std::fs::canonicalize(&path)
                .map_err(|e| format!("can't find trothck at {}: {e}", Path::new(&path).display()))?;
            return Ok(Checker { path, limits });
        }
        let beside = std::env::current_exe().ok().map(|p| p.with_file_name("trothck"));
        let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/.lake/build/bin/trothck");
        beside
            .into_iter()
            .chain([built])
            .find(|p| p.is_file())
            .map(|path| Checker { path, limits })
            .ok_or("can't find trothck; build it with `lake build` in formal/, or set TROTHCK".into())
    }

    fn call(&self, command: &str, files: &[&Path], input: &str) -> Result<Output, String> {
        let fail = |e: std::io::Error| format!("can't run {}: {e}", self.path.display());
        let mut trothck = Command::new(&self.path);
        trothck.arg(command).args(files);
        trothck.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let (mut child, watched) = Watched::spawn(&mut trothck).map_err(fail)?;
        let start = Instant::now();
        let mut stdin = child.stdin.take().unwrap();
        let (stdout, stderr) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
        let (send, done) = mpsc::channel();
        // One thread for each pipe, so that neither side blocks on a full one.
        std::thread::scope(|s| {
            s.spawn(move || stdin.write_all(input.as_bytes()));
            s.spawn(move || send.send(read_all(stdout)));
            let stderr = s.spawn(move || read_all(stderr));
            let stdout = loop {
                match done.recv_timeout(limits::INTERVAL) {
                    Ok(stdout) => break stdout.map_err(fail)?,
                    Err(_) => {
                        let Limits { memory, time } = self.limits;
                        let why = if limits::memory(child.id()) > memory {
                            format!("used more than {} MB", memory >> 20)
                        } else if start.elapsed() > time {
                            format!("ran for more than {} s", time.as_secs())
                        } else {
                            continue;
                        };
                        child.kill().and_then(|()| child.wait()).map_err(fail)?;
                        return Err(format!("trothck {command} was stopped, because it {why}"));
                    }
                }
            };
            let stderr = stderr.join().expect("doesn't panic").map_err(fail)?;
            let status = child.wait().map_err(fail)?;
            drop(watched);
            Ok(Output { status, stdout, stderr })
        })
    }

    /// The output, and whether the verdict is positive.
    fn text(&self, command: &str, files: &[&Path], input: &str) -> Result<(String, bool), String> {
        let out = self.call(command, files, input)?;
        // 0 is success and 1 a negative verdict. Anything else means there is no answer.
        if !matches!(out.status.code(), Some(0 | 1)) {
            return Err(no_answer(command, &out));
        }
        Ok((String::from_utf8(out.stdout).map_err(|e| e.to_string())?, out.status.success()))
    }

    fn lines(&self, command: &str, files: &[&Path], input: &str) -> Result<(Vec<Sexpr>, bool), String> {
        let (text, ok) = self.text(command, files, input)?;
        Ok((sexpr::parse(&text)?, ok))
    }

    /// The functions that `trothck` can't lower to core, or that don't type check there.
    pub fn ill_typed(&self, tree: &Prog) -> Result<Vec<usize>, String> {
        let dir = Scratch::new()?;
        let (lines, ok) = self.lines("types", &[&dir.file("tree", &source::program(tree))?], "")?;
        let bad = lines
            .iter()
            .map(|line| match line.node()? {
                ("ill-typed", [i, _]) => i.num(),
                _ => Err(format!("bad result {line}")),
            })
            .collect::<Result<Vec<_>, _>>()?;
        if ok == bad.is_empty() { Ok(bad) } else { Err("trothck types: the exit code doesn't match".into()) }
    }

    pub fn well_typed(&self, tree: &Prog) -> Result<bool, String> {
        Ok(self.ill_typed(tree)?.is_empty())
    }

    /// The core program, as text.
    pub fn core(&self, tree: &Prog) -> Result<String, String> {
        let dir = Scratch::new()?;
        let out = self.call("core", &[&dir.file("tree", &source::program(tree))?], "")?;
        if !out.status.success() {
            return Err(no_answer("core", &out));
        }
        String::from_utf8(out.stdout).map_err(|e| e.to_string())
    }

    pub fn obligations(&self, tree: &Prog) -> Result<Vec<Ob>, String> {
        let dir = Scratch::new()?;
        let (text, _) = self.text("vcgen", &[&dir.file("tree", &source::program(tree))?], "")?;
        // One at a time, because the text can be large, and what `parse` makes of it takes many times as much.
        let read = |line: &str| match &sexpr::parse(line)?[..] {
            [ob] => Ob::read(ob),
            _ => Err(format!("bad obligation {line}")),
        };
        text.lines().map(read).collect()
    }

    /// A verdict per obligation, and whether the checker accepts the program as a whole.
    pub fn check(&self, tree: &Prog, certs: &[Option<Cert>]) -> Result<(Vec<Verdict>, bool), String> {
        let dir = Scratch::new()?;
        let tree = dir.file("tree", &source::program(tree))?;
        let certs = dir.file("certs", &certs_text(certs))?;
        let (lines, accepted) = self.lines("check", &[&tree, &certs], "")?;
        let verdicts = lines
            .iter()
            .map(|line| match line.node()? {
                ("verdict", [.., v]) => match v.atom()? {
                    "ok" => Ok(Verdict::Ok),
                    "missing" => Ok(Verdict::Missing),
                    "rejected" => Ok(Verdict::Rejected),
                    _ => Err(format!("bad verdict {line}")),
                },
                _ => Err(format!("bad verdict {line}")),
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok((verdicts, accepted))
    }

    /// Runs functions in the Lean semantics, once per argument list.
    pub fn run(&self, tree: &Prog, calls: &[(usize, String)], fuel: u64) -> Result<Vec<Option<Run>>, String> {
        let dir = Scratch::new()?;
        let input: String = calls.iter().map(|(f, args)| format!("(run {f} {fuel} ({args}))\n")).collect();
        let (lines, _) = self.lines("run", &[&dir.file("tree", &source::program(tree))?], &input)?;
        if lines.len() != calls.len() {
            return Err(format!("trothck run: {} results for {} calls", lines.len(), calls.len()));
        }
        lines.iter().map(read_run).collect()
    }
}

/// `None` if the arguments were ill-typed.
fn read_run(line: &Sexpr) -> Result<Option<Run>, String> {
    let flag = |s: &Sexpr| Ok::<bool, String>(s.node()?.1.first().ok_or("empty flag")?.atom()? == "true");
    Ok(Some(match line.node()? {
        ("done", [results, req, ens]) => {
            let text = results.list()?.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ");
            Run { req: flag(req)?, outcome: Outcome::Done(text, flag(ens)?) }
        }
        ("fault", [name, req]) => Run { req: flag(req)?, outcome: Outcome::Fault(name.atom()?.into()) },
        ("fuel", [req]) => Run { req: flag(req)?, outcome: Outcome::Fuel },
        ("limit", []) => Run { req: false, outcome: Outcome::Limit },
        ("ill-typed", []) => return Ok(None),
        _ => return Err(format!("bad result {line}")),
    }))
}

pub fn certs_text(certs: &[Option<Cert>]) -> String {
    let items: String =
        certs.iter().map(|c| c.as_ref().map_or("none\n".into(), |c| format!("{c}\n"))).collect();
    format!("(certs\n{items})\n")
}
