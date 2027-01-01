//! Talks to `trothck`, the checker that is proved sound in Lean.

use crate::cache::Fact;
use crate::limits::{self, Limits};
use crate::sha256::Sha256;
use crate::step::CHUNK;
use std::fs::File;
use std::io::{self, BufRead, BufReader, ErrorKind, Read, Write};
use std::os::fd::AsFd;
use std::path::{Path, PathBuf};
use std::process::{ChildStdin, ChildStdout, Command, Output};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;
use troth_core::sexpr::{self, Sexpr};
use troth_core::source::{self, Prog};
use troth_core::{Cert, Form, Ob};

pub struct Checker {
    pub path: PathBuf,
    /// `trothck` is stopped when it exceeds these.
    pub limits: Limits,
}

/// A directory for one exchange with another program, removed when dropped.
pub(crate) struct Scratch(PathBuf);

impl Scratch {
    pub(crate) fn new() -> Result<Scratch, String> {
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
    pub(crate) fn file(&self, name: &str, text: &str) -> Result<PathBuf, String> {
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

/// What `trothck vcgen --short` printed, with one obligation on each line. All that is known at each place would be larger than
/// everything else, so a line only has what the one before it doesn't have.
pub struct Obligations {
    path: PathBuf,
    /// How many the program has.
    functions: usize,
    _dir: Scratch,
}

impl Obligations {
    pub fn iter(&self) -> Result<impl Iterator<Item = Result<Shared, String>>, String> {
        let fail = |e: io::Error| format!("can't read {}: {e}", self.path.display());
        let file = File::open(&self.path).map_err(fail)?;
        let (mut lines, mut known, mut failed) = (BufReader::new(file).lines(), vec![], false);
        Ok(std::iter::from_fn(move || {
            // The lines after one that can't be read count on what it has, so they would only hide the error.
            if failed {
                return None;
            }
            let ob = lines.next()?.map_err(fail).and_then(|line| match read_ob(&line, &mut known)? {
                ob if ob.ob.func as usize >= self.functions => {
                    Err(format!("no function {}: {line}", ob.ob.func))
                }
                ob => Ok(ob),
            });
            failed = ob.is_err();
            Some(ob)
        }))
    }
}

/// An obligation that shares what is known with others.
pub struct Shared {
    /// Without `hyps`.
    ob: Ob,
    hyps: Vec<Arc<Form>>,
    /// What is known, and then the goal. For `cache.rs`.
    pub(crate) facts: Vec<Arc<Fact>>,
    /// Depends only on the formulas, so edits elsewhere don't change it.
    pub id: String,
}

impl Shared {
    pub fn ob(self) -> Ob {
        Ob { hyps: self.hyps.iter().map(|p| (**p).clone()).collect(), ..self.ob }
    }
}

/// What a line of `trothck vcgen --short` knows, or its goal, and the hash of the text up to there.
struct Known(Arc<Form>, Arc<Fact>, Sha256);

/// `known` is what the line before knew, and its goal.
fn read_ob(line: &str, known: &mut Vec<Known>) -> Result<Shared, String> {
    let bad = || format!("bad obligation {line}");
    let mut parsed = sexpr::parse(line)?;
    let [Sexpr::List(parts)] = &mut parsed[..] else { return Err(bad()) };
    let Some(Sexpr::List(hyps)) = parts.get_mut(4) else { return Err(bad()) };
    if hyps.len() < 2 || hyps[0].atom() != Ok("same") {
        return Err(bad());
    }
    let same: usize = hyps[1].num()?;
    hyps.drain(..2);
    let mut ob = Ob::read(&parsed[0])?;
    if same > known.len() {
        return Err(bad());
    }
    known.truncate(same);
    let mut add = |p: Form| {
        let mut hash = known.last().map_or(Sha256::default(), |k| k.2.clone());
        let text = format!("{p}\n");
        hash.add(text.as_bytes());
        known.push(Known(Arc::new(p), Arc::new(Fact::new(&text)), hash));
    };
    std::mem::take(&mut ob.hyps).into_iter().for_each(&mut add);
    add(ob.goal.clone());
    let (hash, hyps) = (&known[known.len() - 1].2, &known[..known.len() - 1]);
    let facts = known.iter().map(|k| k.1.clone()).collect();
    let id = format!("{}-{}", ob.kind, &hash.clone().hex()[..12]);
    Ok(Shared { hyps: hyps.iter().map(|k| k.0.clone()).collect(), facts, id, ob })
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
        limits::run(
            Command::new(&self.path).arg(command).args(files),
            &format!("trothck {command}"),
            input,
            self.limits,
        )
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

    pub fn vcgen(&self, tree: &Prog) -> Result<Obligations, String> {
        let dir = Scratch::new()?;
        let functions = tree.len();
        let tree = dir.file("tree", &source::program(tree))?;
        let path = dir.file("obligations", "")?;
        let mut file = File::create(&path).map_err(|e| format!("can't write {}: {e}", path.display()))?;
        let most = self.limits.memory;
        let save = move |trothck: ChildStdout| match io::copy(&mut trothck.take(most + 1), &mut file)? {
            n if n > most => Err(io::Error::other(format!("printed more than {} MB", most >> 20))),
            _ => Ok(vec![]),
        };
        let mut command = Command::new(&self.path);
        let out = limits::connect(
            command.args(["vcgen", "--short"]).arg(tree),
            "trothck vcgen",
            drop,
            save,
            self.limits,
        )?;
        if !out.status.success() {
            return Err(no_answer("vcgen", &out));
        }
        Ok(Obligations { path, functions, _dir: dir })
    }

    /// All of them at once.
    pub fn obligations(&self, tree: &Prog) -> Result<Vec<Ob>, String> {
        self.vcgen(tree)?.iter()?.map(|ob| Ok(ob?.ob())).collect()
    }

    /// A verdict per obligation, with the function, the label and the kind that it is about, and whether the checker accepts the program as
    /// a whole.
    pub fn check(
        &self,
        tree: &Prog,
        certs: &[Option<Cert>],
    ) -> Result<(Vec<(String, Verdict)>, bool), String> {
        let dir = Scratch::new()?;
        let tree = dir.file("tree", &source::program(tree))?;
        let certs = dir.file("certs", &certs_text(certs))?;
        let (lines, accepted) = self.lines("check", &[&tree, &certs], "")?;
        let verdicts = lines
            .iter()
            .map(|line| match line.node()? {
                ("verdict", [func, label, kind, v]) => {
                    let verdict = match v.atom()? {
                        "ok" => Verdict::Ok,
                        "missing" => Verdict::Missing,
                        "rejected" => Verdict::Rejected,
                        _ => return Err(format!("bad verdict {line}")),
                    };
                    Ok((format!("{func} {label} {kind}"), verdict))
                }
                _ => Err(format!("bad verdict {line}")),
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok((verdicts, accepted))
    }

    /// Runs `start`, and then `step` on the input of this process until it ends. `trothck` checks the program again before it
    /// starts. An error in the first `Result` means that something went wrong, and in the second that `requires` was false.
    pub fn serve(&self, tree: &Prog, certs: &[Option<Cert>]) -> Result<Result<(), String>, String> {
        let dir = Scratch::new()?;
        let tree = dir.file("tree", &source::program(tree))?;
        let certs = dir.file("certs", &certs_text(certs))?;
        // A server has no limit on time.
        let limits = Limits { time: Duration::MAX, ..self.limits };
        let mut command = Command::new(&self.path);
        let out = limits::connect(
            command.arg("serve").args([tree, certs]),
            "trothck serve",
            send,
            receive,
            limits,
        )?;
        match out.status.code() {
            Some(0) => Ok(Ok(())),
            Some(1) => Ok(Err(String::from_utf8_lossy(&out.stderr).trim().into())),
            _ => Err(no_answer("serve", &out)),
        }
    }

    /// Runs functions in the Lean semantics, once per argument list.
    pub fn run(
        &self,
        tree: &Prog,
        calls: &[(usize, impl AsRef<str>)],
        fuel: u64,
    ) -> Result<Vec<Option<Run>>, String> {
        let dir = Scratch::new()?;
        let input: String =
            calls.iter().map(|(f, args)| format!("(run {f} {fuel} ({}))\n", args.as_ref())).collect();
        let (lines, _) = self.lines("run", &[&dir.file("tree", &source::program(tree))?], &input)?;
        if lines.len() != calls.len() {
            return Err(format!("trothck run: {} results for {} calls", lines.len(), calls.len()));
        }
        lines.iter().map(read_run).collect()
    }
}

/// Passes on what there is to read as soon as it is there: the number of bytes on a line, and then the bytes. If reading
/// fails, `trothck` misses the empty chunk at the end.
fn send(mut trothck: ChildStdin) {
    // `io::stdin` hides the error if it can't be used at all, and so does `io::stdout` below. Files don't.
    let mut stdin = match io::stdin().as_fd().try_clone_to_owned() {
        Ok(fd) => File::from(fd),
        Err(e) => return eprintln!("can't read the input: {e}"),
    };
    let mut chunk = [0; CHUNK];
    loop {
        let n = match stdin.read(&mut chunk) {
            Ok(n) => n,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return eprintln!("can't read the input: {e}"),
        };
        let frame = [format!("{n}\n").as_bytes(), &chunk[..n]].concat();
        if trothck.write_all(&frame).is_err() || n == 0 {
            return;
        }
    }
}

/// Writes what `step` returns as soon as it is there.
fn receive(mut trothck: ChildStdout) -> io::Result<Vec<u8>> {
    let mut chunk = [0; 1 << 16];
    let mut out = File::from(io::stdout().as_fd().try_clone_to_owned()?);
    loop {
        match trothck.read(&mut chunk)? {
            0 => return Ok(vec![]),
            n => out
                .write_all(&chunk[..n])
                .map_err(|e| io::Error::new(e.kind(), format!("can't write the output: {e}")))?,
        }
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
