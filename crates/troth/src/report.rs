//! What `troth prove` reports: text for people, JSON for tools, and evidence that can be checked again.

use crate::Compiled;
use crate::approved::Approved;
use crate::checker::{Checker, Outcome, Verdict, certs_text};
use crate::diag::{Diag, Sources, Span, json_place, quote, render};
use crate::sample::Samples;
use crate::sha256;
use crate::tree::{self, INDEX, halves};
use crate::types::{self, Program};
use crate::verify::{Checked, Report, Status};
use std::collections::BTreeSet;
use std::ops::Range;
use std::path::Path;
use troth_core::sexpr::{self, Sexpr};
use troth_core::source::{Exp, Prog};
use troth_core::{Cmp, Form, Label, Ob, Op, Term, Ty, Var, source};
use troth_prover::Reason;

pub struct Proof<'a> {
    pub sources: &'a Sources,
    pub compiled: &'a Compiled,
    /// With it, `report` is about `approved.tree`, whose last functions aren't in `compiled`.
    pub approved: Option<Approved<'a>>,
    pub report: Report,
    pub samples: Vec<Samples>,
    pub vacuous: Vec<bool>,
}

/// Unproved obligations show this many hypotheses in the text report. JSON has all.
const SHOWN: usize = 12;

impl Proof<'_> {
    /// What `trothck` checked.
    fn tree(&self) -> &Prog {
        self.approved.as_ref().map_or(&self.compiled.tree, |a| &a.tree)
    }

    /// Where function `i` of `tree` comes from: the approved file if it does, the program, and the number of the function there.
    fn origin(&self, i: usize) -> (Option<&Approved<'_>>, &Compiled, usize) {
        match (&self.approved, i.checked_sub(self.compiled.tree.len())) {
            (Some(a), Some(i)) => (Some(a), &a.compiled, i),
            _ => (None, self.compiled, i),
        }
    }

    /// A function that was accepted but fails on a sample. That would be a bug in troth itself.
    pub fn contradiction(&self) -> Option<&str> {
        let bad =
            |i: &usize| self.report.status[*i] == Status::Proved && self.samples[*i].counterexample.is_some();
        (0..self.samples.len()).find(bad).map(|i| self.compiled.tree[i].name.as_str())
    }

    pub fn text(&self) -> String {
        let mut out = String::new();
        for c in self.report.obs.iter().filter(|c| c.verdict != Verdict::Ok) {
            out += &self.unproved(c);
        }
        let width = self.compiled.tree.iter().map(|f| f.name.len()).max().unwrap_or(0);
        for (i, f) in self.compiled.tree.iter().enumerate() {
            let s = &self.samples[i];
            out += &self.line(i, &f.name, width);
            out += &format!("  {}/{} samples satisfy `requires`", s.admitted, s.ran);
            if s.unfinished > 0 {
                out += &format!(", {} didn't finish", s.unfinished);
            }
            out += "\n";
            if self.vacuous[i] {
                out += "    warning: nothing satisfies `requires`, so this contract says nothing\n";
            } else if s.admitted == 0 && s.ran > 0 {
                out += "    warning: no sample satisfies `requires`. If nothing does, this contract says nothing\n";
            } else if s.unfinished == s.admitted && self.termination(i) == "partial" && s.ran > 0 {
                out += "    warning: no sample finished. If the function never returns, its contract says nothing\n";
            }
            if let Some((args, outcome)) = &s.counterexample {
                out += &format!("    counterexample: {}: {}\n", self.args(i, args), self.outcome(i, outcome));
            }
        }
        if let Some(a) = &self.approved {
            out += &format!("the contracts in {}, SHA-256 {}:\n", a.file, sha256::hex(a.src.as_bytes()));
            for (i, f) in a.compiled.tree.iter().enumerate() {
                out += &(self.line(self.compiled.tree.len() + i, &f.name, width) + "\n");
            }
            let others = a.others(&self.compiled.program);
            if !others.is_empty() {
                out += &format!("not in {}: {}\n", a.file, others.join(", "));
            }
        }
        let ok = self.report.obs.iter().filter(|c| c.verdict == Verdict::Ok).count();
        let verdict = if self.report.accepted { "verified" } else { "NOT verified" };
        let what = match &self.sources.files[..] {
            [(file, _)] => file.clone(),
            // A line for each, because a name can have anything in it but the end of a line.
            files => {
                files.iter().for_each(|(file, _)| out += &format!("file {file}\n"));
                format!("{} files", files.len())
            }
        };
        out + &format!("{what}: {verdict}, trothck accepted {ok} of {} obligations\n", self.report.obs.len())
    }

    fn line(&self, i: usize, name: &str, width: usize) -> String {
        let (own, ok) = self.count(i);
        let status = status_name(self.report.status[i]);
        format!("{name:width$}  {status:11}  {:7}  {ok}/{own} obligations", self.termination(i))
    }

    /// Whether the function is proved to return.
    fn termination(&self, i: usize) -> &'static str {
        match (self.report.status[i], self.tree()[i].dec.is_some()) {
            (Status::Proved, true) => "total",
            (Status::Proved, false) => "partial",
            _ => "unknown",
        }
    }

    /// Obligations of a function, and how many of them hold.
    fn count(&self, i: usize) -> (usize, usize) {
        let own = self.report.obs.iter().filter(|c| c.ob.func as usize == i);
        (own.clone().count(), own.filter(|c| c.verdict == Verdict::Ok).count())
    }

    /// The code and the message if it isn't proved.
    fn kind(&self, c: &Checked) -> (&'static str, &'static str) {
        let (_, compiled, f) = self.origin(c.ob.func as usize);
        let span = span(compiled, c);
        let requires = &compiled.program.fns[f].requires;
        // `tree.rs` adds these to the body.
        if c.ob.kind == "prove" && requires.iter().any(|r| r.span == span) {
            return ("bounds", "an index in this `requires` might be out of bounds");
        }
        if c.ob.kind == "assert" && is_call(&compiled.tree[f].body, c.ob.label) {
            return ("mut-overlap", "two `&mut` arguments might be the same element of an array");
        }
        if lengths(&self.show(c), &c.ob.goal).is_some() {
            return ("array-lengths", "the fields of an array of structs might not be equally long");
        }
        match c.ob.kind.as_str() {
            "precondition" if c.ob.func as usize >= self.compiled.tree.len() => {
                ("approved-requires", "can't show that the new `requires` follows from this contract")
            }
            "postcondition" if c.ob.func as usize >= self.compiled.tree.len() => {
                ("approved-ensures", "can't show that this follows from the new contract")
            }
            other => kind(other),
        }
    }

    fn unproved(&self, c: &Checked) -> String {
        let (approved, compiled, f) = self.origin(c.ob.func as usize);
        let (code, message) = self.kind(c);
        let d = Diag { code, message: format!("{message} ({})", reason(c)), span: span(compiled, c) };
        let mut out = approved.map_or_else(|| self.sources.render(&d), |a| render(a.file, a.src, &d));
        let show = self.show(c);
        out += &format!("    to prove: {}\n", show.form(&c.ob.goal, 0));
        if let Some(array) = lengths(&show, &c.ob.goal) {
            out += &format!(
                "    note: Troth keeps each field of `{array}` in an array of its own, and added this claim about their lengths. \
                 If this function has many branches, splitting it up helps\n"
            );
        }
        let claims = ["prove", "inv-entry", "inv-step", "postcondition"].contains(&c.ob.kind.as_str());
        if claims && compiled.indexed[f] && is_index(&c.ob.goal) {
            out += "    note: if this is about an index in the contract, that must not be out of bounds\n";
        }
        let known: Vec<_> = related(&c.ob);
        let shown = &known[known.len().saturating_sub(SHOWN)..];
        let hidden = c.ob.hyps.len() - shown.len();
        if hidden > 0 {
            out += &format!("    known: ({hidden} more with --json)\n");
        }
        for h in shown {
            out += &format!("    known: {}\n", show.form(h, 0));
        }
        out
    }

    fn show<'a>(&'a self, c: &'a Checked) -> Show<'a> {
        let (_, compiled, f) = self.origin(c.ob.func as usize);
        let params = compiled.tree[f].params.iter().map(|t| t.leaves().len()).sum();
        Show { names: &compiled.names[f], params, now: &c.ob.vars }
    }

    /// Sample arguments with their names, in source notation.
    fn args(&self, i: usize, args: &str) -> String {
        let p = &self.compiled.program;
        let (f, args) = (&p.fns[i], read_values(args));
        let mut parts = args.iter();
        let show = |v: &types::Var| format!("{} = {}", v.name, value(p, &v.ty, &mut parts));
        let params: Vec<String> = f.vars[..f.params].iter().map(show).collect();
        f.order.iter().map(|&x| params[x].as_str()).collect::<Vec<_>>().join(", ")
    }

    fn outcome(&self, i: usize, o: &Outcome) -> String {
        match o {
            Outcome::Done(results, ok) => {
                let p = &self.compiled.program;
                let results = read_values(results);
                let (f, mut parts) = (&p.fns[i], results.iter());
                let mut out = format!("returns {}", value(p, &f.ret, &mut parts));
                for v in &f.vars[f.vals..f.params] {
                    out += &format!(", final({}) = {}", v.name, value(p, &v.ty, &mut parts));
                }
                out + if *ok { "" } else { ", which breaks `ensures`" }
            }
            Outcome::Fault(name) => format!("fault: {name}"),
            Outcome::Fuel => "doesn't finish within the limit".into(),
            Outcome::Limit => "is too large to run".into(),
        }
    }

    pub fn json(&self) -> String {
        let functions = (0..self.compiled.tree.len()).map(|i| {
            let s = &self.samples[i];
            let counterexample = s.counterexample.as_ref().map_or("null".into(), |(args, outcome)| {
                format!("{{\"arguments\":{},\"outcome\":{}}}", quote(&self.args(i, args)), quote(&self.outcome(i, outcome)))
            });
            format!(
                "{{\"name\":{},\"status\":{},\"termination\":{},\"vacuous\":{},\"samples\":{{\"ran\":{},\"admitted\":{},\"unfinished\":{}}},\"counterexample\":{counterexample},\"obligations\":{}}}",
                quote(&self.compiled.tree[i].name),
                quote(status_name(self.report.status[i])),
                quote(self.termination(i)),
                self.vacuous[i],
                s.ran,
                s.admitted,
                s.unfinished,
                self.obligations(i),
            )
        });
        let approved = self.approved.as_ref().map_or(String::new(), |a| {
            let functions = a.compiled.tree.iter().enumerate().map(|(i, f)| {
                let i = self.compiled.tree.len() + i;
                format!(
                    "{{\"name\":{},\"status\":{},\"termination\":{},\"obligations\":{}}}",
                    quote(&f.name),
                    quote(status_name(self.report.status[i])),
                    quote(self.termination(i)),
                    self.obligations(i)
                )
            });
            format!(
                ",\"approved\":{{\"file\":{},\"sha256\":{},\"functions\":{},\"not_in_file\":{}}}",
                quote(a.file),
                quote(&sha256::hex(a.src.as_bytes())),
                array(functions),
                strings(&a.others(&self.compiled.program))
            )
        });
        let status = if self.report.accepted { "verified" } else { "unproved" };
        format!(
            "{{\"schema\":1,\"status\":{},{},\"functions\":{}{approved}}}",
            quote(status),
            match &self.sources.files[..] {
                [(file, _)] => format!("\"file\":{}", quote(file)),
                files => format!("\"files\":{}", array(files.iter().map(|(file, _)| quote(file)))),
            },
            array(functions)
        )
    }

    fn obligations(&self, i: usize) -> String {
        array(self.report.obs.iter().filter(|c| c.ob.func as usize == i).map(|c| self.obligation(c)))
    }

    fn obligation(&self, c: &Checked) -> String {
        let (approved, compiled, _) = self.origin(c.ob.func as usize);
        let span = span(compiled, c);
        let several = self.sources.files.len() > 1;
        let of_approved = |a: &Approved| json_place(Some(a.file).filter(|_| several), a.src, span);
        let mut out = format!(
            "{{\"id\":{},\"kind\":{},{},\"proved\":{}",
            quote(&c.id),
            quote(self.kind(c).0),
            approved.map_or_else(|| self.sources.json_place(span), of_approved),
            c.verdict == Verdict::Ok
        );
        if c.verdict != Verdict::Ok {
            let show = self.show(c);
            let hyps = array(c.ob.hyps.iter().map(|h| quote(&show.form(h, 0))));
            out += &format!(
                ",\"reason\":{},\"goal\":{},\"hypotheses\":{hyps}",
                quote(reason(c)),
                quote(&show.form(&c.ob.goal, 0))
            );
        }
        out + "}"
    }

    /// Writes what `trothck check program.tree program.certs` needs to repeat the verdict, and a manifest.
    /// Only for an accepted program.
    pub fn write_evidence(&self, dir: &Path, checker: &Checker) -> Result<(), String> {
        let tree = source::program(self.tree());
        let certs = certs_text(&self.report.certs);
        let binary = std::fs::read(&checker.path)
            .map_err(|e| format!("can't read {}: {e}", checker.path.display()))?;
        let manifest = self.manifest(&tree, &certs, &sha256::hex(&binary));
        std::fs::create_dir_all(dir).map_err(|e| format!("can't create {}: {e}", dir.display()))?;
        // The manifest comes last, so a folder that has one is complete.
        for (name, text) in EVIDENCE.iter().zip([tree, certs, manifest]) {
            let path = dir.join(name);
            std::fs::write(&path, text).map_err(|e| format!("can't write {}: {e}", path.display()))?;
        }
        Ok(())
    }

    fn manifest(&self, tree: &str, certs: &str, checker: &str) -> String {
        let property = |i: usize, property: &str, evidence: &str| {
            format!(
                "{{\"function\":{},\"property\":{},\"evidence\":{}}}",
                quote(&self.compiled.tree[i].name),
                quote(property),
                quote(evidence)
            )
        };
        let properties = (0..self.compiled.tree.len()).flat_map(|i| {
            let contract = "ProvenByCheckedCertificate";
            let returns = if self.compiled.is_total(i) { contract } else { "Unknown" };
            [
                property(i, "if `requires` holds, no run faults", contract),
                property(i, "if `requires` holds and the function returns, `ensures` holds", contract),
                property(i, "if `requires` holds, the function returns", returns),
            ]
        });
        let approved = self.approved.as_ref().map_or(String::new(), |a| {
            let added = &self.tree()[self.compiled.tree.len()..];
            let functions = a.compiled.tree.iter().zip(added).map(|(f, added)| {
                format!(
                    "{{\"function\":{},\"added\":{},\"has_to_return\":{}}}",
                    quote(&f.name),
                    quote(&added.name),
                    added.dec.is_some()
                )
            });
            format!(
                "\"approved\":{{\"file\":{},\"sha256\":{},\"who_wrote_it\":\"Unknown\",\"functions\":{},\"not_in_file\":{},\"in_the_certificates\":{},\"only_checked_by_the_front_end\":{}}},\n",
                quote(a.file),
                quote(&sha256::hex(a.src.as_bytes())),
                array(functions),
                strings(&a.others(&self.compiled.program)),
                strings(&["that each added function meets the contract that it has in the tree, and returns if it has a measure there"]),
                strings(&[
                    "that each function of the file is in the program",
                    "that no type in the file has changed, and none of a parameter or a result",
                    "that a function has to return, unless the file says `partial`",
                    "that an added function has the contract from the file, and only calls the function"
                ])
            )
        });
        let source = |(file, part): &(String, Range<usize>)| {
            let hash = sha256::hex(self.sources.text[part.clone()].as_bytes());
            format!("{{\"file\":{},\"sha256\":{}}}", quote(file), quote(&hash))
        };
        let sources: Vec<String> = self.sources.files.iter().map(source).collect();
        // Their contracts say nothing, because nothing satisfies `requires`.
        let fns = self.compiled.tree.iter().zip(&self.vacuous);
        let vacuous: Vec<&str> = fns.filter(|(_, v)| **v).map(|(f, _)| f.name.as_str()).collect();
        seal(format!(
            "{MANIFEST_START}{}\",\n{},\n\"tree_sha256\":{},\n\"certificates_sha256\":{},\n\"checker_sha256\":{},\n\"subject\":\"the source tree, as defined by formal/Troth/Source.lean\",\n\"properties\":{},\n{approved}\"text_to_tree\":\"Tested\",\n\"native_code\":\"none\",\n\"runtime_checks\":\"all kept\",\n\"solvers\":[],\n\"vacuous\":{},\n\"axioms\":{},\n\"trusted\":{},\n\"not_covered\":{}",
            env!("CARGO_PKG_VERSION"),
            match &sources[..] {
                [source] => format!("\"source\":{source}"),
                _ => format!("\"sources\":[{}]", sources.join(",\n")),
            },
            quote(&sha256::hex(tree.as_bytes())),
            quote(&sha256::hex(certs.as_bytes())),
            quote(checker),
            array(properties),
            strings(&vacuous),
            strings(&["propext", "Classical.choice", "Quot.sound"]),
            strings(&[
                "Lean kernel, compiler and runtime",
                "trothck's reader and exit code",
                "troth's front end, from the text to the tree",
                "operating system and hardware"
            ]),
            strings(&[
                "running out of memory or stack",
                "running time",
                "that a `partial` function returns",
                "contracts that no run comes to, for example after a loop that never ends",
                "that a measure goes down as `decreases` says, apart from termination itself",
                "whether the contracts say what was meant"
            ]),
        ))
    }
}

const EVIDENCE: [&str; 3] = ["program.tree", "program.certs", "manifest.json"];
const MANIFEST_START: &str = "{\"schema\":2,\n\"tool\":\"troth ";

/// Ends a manifest with a hash of everything before it, so that `clear_evidence` knows it again.
fn seal(body: String) -> String {
    let hash = sha256::hex(body.as_bytes());
    body + &format!("{SEAL}{hash}\"}}\n")
}

const SEAL: &str = ",\n\"sha256_of_the_above\":\"";

/// Deletes earlier evidence, so that it can't be mistaken for that of a program that isn't accepted now.
/// Fails if a file is in the way that isn't exactly what `write_evidence` wrote.
pub fn clear_evidence(dir: &Path) -> Result<(), String> {
    let mut found = vec![];
    for name in EVIDENCE {
        let path = dir.join(name);
        match std::fs::symlink_metadata(&path) {
            Ok(_) => found.push((name, path)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("can't look for {}: {e}", path.display())),
        }
    }
    let manifest = std::fs::read_to_string(dir.join(EVIDENCE[2])).unwrap_or_default();
    let sealed = manifest.starts_with(MANIFEST_START)
        && manifest.rsplit_once(SEAL).is_some_and(|(body, _)| seal(body.into()) == manifest);
    for (name, path) in &found {
        let key = if *name == EVIDENCE[0] { "tree" } else { "certificates" };
        let ours = sealed
            && (*name == EVIDENCE[2]
                || std::fs::read(path).is_ok_and(|text| {
                    manifest.contains(&format!("\"{key}_sha256\":\"{}\"", sha256::hex(&text)))
                }));
        if !ours {
            return Err(format!(
                "{} isn't evidence from troth, was changed, or is left from an interrupted run. Move it away",
                path.display()
            ));
        }
    }
    // The manifest goes last, so that an interrupted run can be finished.
    found.iter().try_for_each(|(_, path)| {
        std::fs::remove_file(path).map_err(|e| format!("can't delete {}: {e}", path.display()))
    })
}

fn array(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}

fn strings(items: &[&str]) -> String {
    array(items.iter().map(|s| quote(s)))
}

/// The hypotheses without types and conditional facts of variables that have nothing to do with the goal. An `if` or
/// `match` adds many of these, about every variable that it may change.
fn related(ob: &Ob) -> Vec<&Form> {
    let vars = |p: &Form| -> BTreeSet<Var> {
        let claim = std::iter::successors(Some(p), |p| if let Form::Imp(_, q) = p { Some(q) } else { None });
        let text = claim.last().expect("at least the formula itself").to_string();
        let number = |s: &str| s.split(')').next().and_then(|n| n.parse().ok());
        text.split("(var ").skip(1).filter_map(number).collect()
    };
    // Not under a condition here, so that the condition of a goal counts too.
    let mut goal = vars(&Form::And(Box::new(ob.goal.clone()), Box::new(Form::Lit(true))));
    let hyps: Vec<_> = ob.hyps.iter().map(|p| (p, vars(p))).collect();
    loop {
        let before = goal.len();
        for (_, vars) in &hyps {
            if !vars.is_disjoint(&goal) {
                goal.extend(vars);
            }
        }
        if goal.len() == before {
            let keep = |(p, vars): &&(&Form, _)| {
                !matches!(p, Form::Imp(..) | Form::HasTy(..)) || !goal.is_disjoint(vars)
            };
            return hyps.iter().filter(keep).map(|(p, _)| *p).collect();
        }
    }
}

/// Whether this says that something is an index of an array, or a part of that.
fn is_index(p: &Form) -> bool {
    match p {
        Form::Imp(_, q) | Form::Or(_, q) | Form::All(_, _, q) => is_index(q),
        Form::And(p, q) => is_index(p) && is_index(q),
        // A side without an index.
        Form::Lit(true) => true,
        Form::Cmp(Cmp::Lt, _, n) => matches!(n, Term::Len(_)),
        Form::Cmp(Cmp::Le, n, _) => *n == Term::Lit(0),
        _ => false,
    }
}

fn status_name(s: Status) -> &'static str {
    match s {
        Status::Proved => "proved",
        Status::Conditional => "conditional",
        Status::Failed => "unproved",
    }
}

/// The start of the file for a label that doesn't exist, which only a broken `trothck` prints.
fn span(compiled: &Compiled, c: &Checked) -> Span {
    compiled.spans.get(c.ob.label as usize).copied().unwrap_or_default()
}

fn reason(c: &Checked) -> &'static str {
    match c.reason {
        Some(Reason::Saturated) => "no proof found",
        Some(Reason::Timeout) => "gave up after too much work",
        Some(Reason::Overflow) => "a number was too large for the search",
        None => "the checker rejected the certificate",
    }
}

/// Whether the code at `label` is a call.
fn is_call(e: &Exp, label: Label) -> bool {
    matches!(e, Exp::At(l, a) if *l == label && matches!(**a, Exp::Call(..)))
        || e.parts().into_iter().any(|e| is_call(e, label))
}

fn kind(kind: &str) -> (&'static str, &'static str) {
    match kind {
        "overflow" => ("overflow", "the result might not fit its type"),
        "div-zero" => ("div-zero", "the divisor might be zero"),
        "bounds" => ("bounds", "the index might be out of bounds"),
        "assert" => ("assert", "the assertion might fail"),
        "prove" => ("prove", "can't prove this"),
        "inv-entry" => ("inv-entry", "the invariant might not hold when the loop starts"),
        "inv-step" => ("inv-step", "the body might not keep the invariant"),
        "precondition" => ("precondition", "the called function's `requires` might not hold"),
        "postcondition" => ("postcondition", "`ensures` might not hold here"),
        "no-return" => ("no-return", "the end might be reached without a result"),
        "decreases" => ("decreases", "the measure might be negative or not decrease"),
        _ => ("obligation", "can't prove an obligation"),
    }
}

/// Part of a value, as `trothck` prints it.
#[derive(PartialEq)]
enum Value {
    Int(i128),
    Arr(Vec<i128>),
}

fn read_values(text: &str) -> Vec<Value> {
    let number = |s: &Sexpr| s.num().expect("a number");
    let values = sexpr::parse(text).expect("values");
    let one = |s: &Sexpr| match s.list() {
        Ok(items) => Value::Arr(items[1..].iter().map(number).collect()),
        Err(_) => Value::Int(number(s)),
    };
    values.iter().map(one).collect()
}

/// A value in source notation. Takes what core has for it from `parts`.
fn value(p: &Program, ty: &types::Ty, parts: &mut dyn Iterator<Item = &Value>) -> String {
    let is_bool = |ty: &types::Ty| *ty == types::Ty::Bool;
    let one = |n: &i128, is_bool: bool| if is_bool { (*n == 1).to_string() } else { n.to_string() };
    match ty {
        types::Ty::Struct(s) => {
            let s = &p.structs[*s];
            let fields: Vec<_> =
                s.fields.iter().map(|(f, t)| format!("{f}: {}", value(p, t, parts))).collect();
            format!("{} {{ {} }}", s.name, fields.join(", "))
        }
        types::Ty::Tuple(tys) => values(p, tys, parts),
        types::Ty::Enum(e) => variant(p, *e, 0..p.enums[*e].variants.len(), parts),
        types::Ty::Arr(elem)
            if matches!(**elem, types::Ty::Struct(_) | types::Ty::Tuple(_) | types::Ty::Enum(_)) =>
        {
            let columns = tree::ty(p, elem).leaves().len();
            let columns: Vec<&[i128]> = parts.take(columns).map(numbers).collect();
            let element = |k: usize| {
                let row: Vec<Value> = columns.iter().map(|xs| Value::Int(xs[k])).collect();
                value(p, elem, &mut row.iter())
            };
            format!("[{}]", (0..columns[0].len()).map(element).collect::<Vec<_>>().join(", "))
        }
        ty => match (parts.next().expect("one for each part"), ty) {
            (Value::Arr(xs), types::Ty::Arr(elem)) => {
                format!("[{}]", xs.iter().map(|x| one(x, is_bool(elem))).collect::<Vec<_>>().join(", "))
            }
            (Value::Int(n), ty) => one(n, is_bool(ty)),
            _ => unreachable!("type checked"),
        },
    }
}

fn numbers(v: &Value) -> &[i128] {
    match v {
        Value::Arr(xs) => xs,
        Value::Int(_) => unreachable!("type checked"),
    }
}

fn values(p: &Program, tys: &[types::Ty], parts: &mut dyn Iterator<Item = &Value>) -> String {
    format!("({})", tys.iter().map(|t| value(p, t, parts)).collect::<Vec<_>>().join(", "))
}

/// Of a value that is one of these variants of enum `e`.
fn variant(p: &Program, e: usize, variants: Range<usize>, parts: &mut dyn Iterator<Item = &Value>) -> String {
    if variants.len() == 1 {
        let (name, tys) = &p.enums[e].variants[variants.start];
        let fields = if tys.is_empty() { String::new() } else { values(p, tys, parts) };
        return format!("{}::{name}{fields}", p.enums[e].name);
    }
    let is_left = parts.next() == Some(&Value::Int(0));
    // Both sides are there.
    let [a, b] = halves(variants).map(|half| variant(p, e, half, parts));
    if is_left { a } else { b }
}

/// The array of structs whose fields are equally long according to `p`. Only Troth makes such a claim: a program has no name for one field.
fn lengths(show: &Show, p: &Form) -> Option<String> {
    match p {
        Form::Cmp(Cmp::Eq, Term::Len(a), Term::Len(b)) => {
            let [a, b] = [a, b].map(|a| show.term(a, 0));
            let array = |a: &str| a.split_once("[]").map(|(array, _)| array.to_string());
            array(&a).filter(|_| a != b && array(&a) == array(&b))
        }
        _ => None,
    }
}

/// Prints logic in source notation. `?7` is a value that no variable has any more, such as a variable's value
/// before the last assignment.
struct Show<'a> {
    names: &'a [String],
    /// How many core variables have the parameters on entry. They come first and never change.
    params: usize,
    /// Program variables, and the logical variables with their current values.
    now: &'a [(Var, Var)],
}

impl Show<'_> {
    fn bound(&self, level: u32) -> String {
        let free = |c: &char| !self.names.iter().any(|n| n.len() == 1 && n.starts_with(*c));
        ('i'..='z').filter(free).nth(level as usize).map_or(format!("bound{level}"), String::from)
    }

    fn term(&self, t: &Term, depth: u32) -> String {
        let go = |t: &Term| self.term(t, depth);
        let operand = |t: &Term| if matches!(t, Term::Bin(..)) { format!("({})", go(t)) } else { go(t) };
        match t {
            Term::Lit(n) => n.to_string(),
            Term::Var(x) => {
                // Temporaries have no name.
                let names =
                    self.now.iter().filter(|(_, n)| n == x).filter_map(|(y, _)| self.names.get(*y as usize));
                // Where the function returns, `x` and `final(x)` are the same.
                let last = names.clone().find(|name| name.starts_with("final("));
                let param = self.names[..self.params].get(*x as usize);
                let written = names.clone().find(|name| !name.starts_with(INDEX));
                last.or(written).or(param).or(names.clone().next()).cloned().unwrap_or(format!("?{x}"))
            }
            Term::BVar(n) => depth.checked_sub(n + 1).map_or("?".into(), |level| self.bound(level)),
            Term::Bin(op, a, b) => {
                let op = match op {
                    Op::Add => "+",
                    Op::Sub => "-",
                    Op::Mul => "*",
                    Op::Div => "/",
                    Op::Mod => "%",
                };
                format!("{} {op} {}", operand(a), operand(b))
            }
            // The fields `x` of the structs in `a` are `a[].x`, and `a[i].x` is one of them. For enums, there is also `a[] is A`.
            Term::Len(a) => format!("{}.len()", go(a).split("[]").next().expect("has a first part")),
            Term::Sel(a, i) if matches!(**a, Term::Var(_)) && go(a).contains("[]") => {
                go(a).replacen("[]", &format!("[{}]", go(i)), 1)
            }
            Term::Sel(a, i) => format!("{}[{}]", go(a), go(i)),
            Term::Upd(a, i, v) => format!("{}{{[{}] = {}}}", go(a), go(i), go(v)),
        }
    }

    /// The array of structs that has these fields, if all of them are variables.
    fn table(&self, columns: &[Term], depth: u32) -> String {
        let all: Vec<String> = columns.iter().map(|a| self.term(a, depth)).collect();
        if let [a] = &all[..]
            && !a.contains("[]")
        {
            return a.clone();
        }
        let array = all.first().and_then(|a| a.split_once("[]")).map_or("", |(array, _)| array);
        let field = |(a, name): (&Term, &String)| {
            matches!(a, Term::Var(_)) && name.split_once("[]").is_some_and(|(of, _)| of == array)
        };
        if columns.iter().zip(&all).all(field) { array.into() } else { format!("({})", all.join(", ")) }
    }

    fn form(&self, p: &Form, depth: u32) -> String {
        let term = |t: &Term| self.term(t, depth);
        let part = |p: &Form| match p {
            Form::And(..) | Form::Or(..) | Form::Imp(..) | Form::All(..) | Form::Not(..) => {
                format!("({})", self.form(p, depth))
            }
            _ => self.form(p, depth),
        };
        // The name of a tag says what 0 stands for, such as `s is Circle`.
        let tag = |p: &Form| match p {
            Form::Cmp(Cmp::Eq, a, Term::Lit(0)) => Some(term(a)).filter(|name| name.contains(" is ")),
            _ => None,
        };
        match p {
            p if tag(p).is_some() => tag(p).expect("just checked"),
            // Otherwise this would look like `a.len() == a.len()`.
            Form::Cmp(Cmp::Eq, Term::Len(a), Term::Len(b)) if lengths(self, p).is_some() => {
                let [a, b] = [a, b]
                    .map(|t| term(t))
                    .map(|name| if name.contains(" is ") { format!("({name})") } else { name });
                format!("{a}.len() == {b}.len()")
            }
            Form::Lit(b) => b.to_string(),
            Form::Cmp(c, a, b) => {
                let c = match c {
                    Cmp::Le => "<=",
                    Cmp::Lt => "<",
                    Cmp::Eq => "==",
                };
                format!("{} {c} {}", term(a), term(b))
            }
            Form::AEq(a, b) => format!("{} == {}", term(a), term(b)),
            Form::Perm(a, b) => format!("permutation({}, {})", self.table(a, depth), self.table(b, depth)),
            Form::HasTy(t, Ty::Int(lo, hi)) => format!("{}: {}", term(t), range(*lo, *hi)),
            Form::HasTy(t, Ty::Arr(lo, hi)) => format!("{}: [{}]", term(t), range(*lo, *hi)),
            Form::Not(p) => match &**p {
                p if tag(p).is_some() => tag(p).expect("just checked").replace(" is ", " isn't "),
                Form::Cmp(Cmp::Le, a, b) => format!("{} < {}", term(b), term(a)),
                Form::Cmp(Cmp::Lt, a, b) => format!("{} <= {}", term(b), term(a)),
                Form::Cmp(Cmp::Eq, a, b) | Form::AEq(a, b) => format!("{} != {}", term(a), term(b)),
                p => format!("!{}", part(p)),
            },
            // Every struct and tuple ends like this.
            Form::And(p, q) if **q == Form::Lit(true) => self.form(p, depth),
            Form::And(p, q) => format!("{} && {}", part(p), part(q)),
            Form::Or(p, q) => format!("{} || {}", part(p), part(q)),
            Form::Imp(p, q) => format!("{} ==> {}", part(p), part(q)),
            Form::All(lo, hi, p) => {
                format!(
                    "forall {} in {}..{}: {}",
                    self.bound(depth),
                    term(lo),
                    term(hi),
                    self.form(p, depth + 1)
                )
            }
        }
    }
}

fn range(lo: i128, hi: i128) -> String {
    let signed = [8, 16, 32, 64].map(|w| (format!("i{w}"), -(1i128 << (w - 1)), (1i128 << (w - 1)) - 1));
    let unsigned = [8, 16, 32, 64].map(|w| (format!("u{w}"), 0, (1i128 << w) - 1));
    let known = signed.into_iter().chain(unsigned).chain([("bool".into(), 0, 1)]);
    known.into_iter().find(|k| (k.1, k.2) == (lo, hi)).map_or(format!("{lo}..={hi}"), |k| k.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// It takes a function with over a hundred branches to see one of these fail.
    #[test]
    fn claims_about_equal_lengths_are_recognized() {
        let names =
            ["s.orders[].key", "s.orders[].id", "t[].key", "b", "c", "e[] is A", "e[].B.0"].map(String::from);
        let show = Show { names: &names, params: names.len(), now: &[] };
        let len = |x| Term::Len(Term::Var(x).into());
        let same = |a, b| Form::Cmp(Cmp::Eq, len(a), len(b));
        assert_eq!(lengths(&show, &same(1, 0)), Some("s.orders".into()));
        assert_eq!(show.form(&same(1, 0), 0), "s.orders[].id.len() == s.orders[].key.len()");
        assert_eq!(lengths(&show, &same(6, 5)), Some("e".into()));
        assert_eq!(show.form(&same(6, 5), 0), "e[].B.0.len() == (e[] is A).len()");
        // These can be written in a program.
        for (a, b, text) in [
            (0, 0, "s.orders.len() == s.orders.len()"),
            (0, 2, "s.orders.len() == t.len()"),
            (3, 4, "b.len() == c.len()"),
            (0, 3, "s.orders.len() == b.len()"),
            (5, 0, "e.len() == s.orders.len()"),
        ] {
            assert_eq!(lengths(&show, &same(a, b)), None);
            assert_eq!(show.form(&same(a, b), 0), text);
        }
    }
}
