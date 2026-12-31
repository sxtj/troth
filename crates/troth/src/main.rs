use std::path::Path;
use std::process::ExitCode;
use troth::Compiled;
use troth::approved::{self, Approved};
use troth::checker::Checker;
use troth::diag::{Diag, Span, json, line_col, no_answer_json, render};
use troth::interp::{MAX_ARRAY, Outcome, parse_args, run};
use troth::lexer::misleads;
use troth::limits::{self, Limits};
use troth::mutate::{self, Fate};
use troth::native;
use troth::report::{self, Proof};
use troth::sample::sample;
use troth::step;
use troth::verify;

const USAGE: &str = "usage: troth check FILE [--json]
       troth tree FILE
       troth core FILE
       troth run FILE [FUNCTION] [ARGUMENT..]
       troth prove FILE [--json] [--evidence DIRECTORY] [--approved CONTRACTS]
       troth contracts FILE FUNCTION..
       troth mutate FILE
       troth serve FILE [--partial]
       troth build FILE PROGRAM [--no-copies]
environment: TROTH_MEMORY_MB and TROTH_SECONDS limit troth and trothck, TROTHCK is the path of trothck";

/// Steps before `troth run` gives up.
const FUEL: u64 = 100_000_000;

/// Sample runs per function in `troth prove`.
const SAMPLES: usize = 300;
const SAMPLE_FUEL: u64 = 10_000;

/// Exit codes: 0 is success, 1 a program that was rejected or that failed, 2 a usage error.
fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match Limits::from_env() {
        Ok(limits) => limits::watch_self(limits, |message| _ = usage(message)),
        Err(e) => return usage(&e),
    }
    if args.contains(&"--approved") && args[0] != "prove" {
        return usage("only `troth prove` compares a program with `--approved`");
    }
    let result = match args[..] {
        ["check", file] => load(file).map(|_| println!("{file}: ok")),
        ["check", file, "--json"] | ["check", "--json", file] => check_json(file),
        ["tree", file] => load(file).map(|(_, c)| print!("{}", troth_core::source::program(&c.tree))),
        ["core", file] => core(file),
        ["run", file, ref rest @ ..] => run_function(file, rest),
        ["prove", file, ref options @ ..] => match Options::read(options) {
            Some(options) => prove(file, options),
            None => Err(usage(USAGE)),
        },
        ["contracts", file, ref functions @ ..] if !functions.is_empty() => contracts(file, functions),
        ["mutate", file] => mutate(file),
        ["serve", file] => serve(file, false),
        ["serve", file, "--partial"] | ["serve", "--partial", file] => serve(file, true),
        ["build", file, out, "--no-copies"] | ["build", "--no-copies", file, out] => build(file, out, true),
        ["build", file, out] if ![file, out].contains(&"--no-copies") => build(file, out, false),
        _ => Err(usage(USAGE)),
    };
    result.map_or_else(|code| code, |()| ExitCode::SUCCESS)
}

fn usage(message: &str) -> ExitCode {
    eprintln!("{message}");
    let args: Vec<String> = std::env::args().skip(1).collect();
    if matches!(args.first().map(|a| &a[..]), Some("check" | "prove")) && args.iter().any(|a| a == "--json") {
        println!("{}", no_answer_json(message));
    }
    ExitCode::from(2)
}

fn read(file: &str) -> Result<String, ExitCode> {
    // Messages start with the name, which must not look like a message itself.
    if file.contains(misleads) {
        return Err(usage(&format!("the file name {file:?} has control characters")));
    }
    std::fs::read_to_string(file).map_err(|e| usage(&format!("can't read {file}: {e}")))
}

/// Compiles a file, or prints why it can't be.
fn load(file: &str) -> Result<(String, Compiled), ExitCode> {
    let src = read(file)?;
    match troth::compile(&src) {
        Ok(compiled) => Ok((src, compiled)),
        Err(diags) => {
            diags.iter().for_each(|d| eprint!("{}", render(file, &src, d)));
            Err(ExitCode::from(1))
        }
    }
}

fn check_json(file: &str) -> Result<(), ExitCode> {
    let src = read(file)?;
    let diags = troth::compile(&src).err().unwrap_or_default();
    let ok = diags.is_empty();
    println!("{}", json(if ok { "ok" } else { "rejected" }, None, &src, &diags));
    if ok { Ok(()) } else { Err(ExitCode::from(1)) }
}

/// Prints what `trothck` lowers a program to.
fn core(file: &str) -> Result<(), ExitCode> {
    let (_, compiled) = load(file)?;
    let core = Checker::find().and_then(|checker| checker.core(&compiled.tree));
    core.map(|text| print!("{text}")).map_err(|e| usage(&format!("{file}: {e}")))
}

/// Of `troth prove`.
#[derive(Default)]
struct Options<'a> {
    as_json: bool,
    evidence: Option<&'a str>,
    approved: Option<&'a str>,
}

impl<'a> Options<'a> {
    /// In any order, each at most once. A value can't look like an option, or a forgotten one would hide the next option.
    fn read(args: &[&'a str]) -> Option<Options<'a>> {
        let mut options = Options::default();
        let mut args = args.iter().copied();
        while let Some(option) = args.next() {
            let mut value = || args.next().filter(|v| !v.starts_with("--"));
            let twice = match option {
                "--json" => std::mem::replace(&mut options.as_json, true),
                "--evidence" => options.evidence.replace(value()?).is_some(),
                "--approved" => options.approved.replace(value()?).is_some(),
                _ => return None,
            };
            if twice {
                return None;
            }
        }
        Some(options)
    }
}

/// Prints an approved file with these functions.
fn contracts(file: &str, functions: &[&str]) -> Result<(), ExitCode> {
    let (src, compiled) = load(file)?;
    if let Some(name) = functions.iter().find(|name| compiled.program.fns.iter().all(|f| f.name != **name)) {
        return Err(usage(&format!("{file} has no function `{name}`")));
    }
    print!("{}", approved::contracts(&src, &compiled, functions));
    Ok(())
}

/// Succeeds only if `trothck` accepts the whole program, together with the functions for the approved file.
fn prove(file: &str, Options { as_json, evidence, approved }: Options) -> Result<(), ExitCode> {
    let contracts = approved.map(read).transpose()?;
    if let Some(dir) = evidence {
        if dir.contains(misleads) {
            return Err(usage(&format!("the folder name {dir:?} has control characters")));
        }
        read(file)?;
        Checker::find().map_err(|e| usage(&format!("{file}: not verified: {e}")))?;
        report::clear_evidence(Path::new(dir)).map_err(|e| usage(&e))?;
    }
    if as_json {
        // Prints compile errors as JSON too.
        let src = read(file)?;
        if let Err(diags) = troth::compile(&src) {
            println!("{}", json("rejected", None, &src, &diags));
            return Err(ExitCode::from(1));
        }
    }
    let (src, compiled) = load(file)?;
    let approved = approved.zip(contracts.as_deref()).map(|(file, contracts)| {
        Approved::new(file, contracts, &compiled).map_err(|diags| {
            if as_json {
                println!("{}", json("rejected", Some(file), contracts, &diags));
            } else {
                diags.iter().for_each(|d| eprint!("{}", render(file, contracts, d)));
            }
            ExitCode::from(1)
        })
    });
    let proof = judge(file, &src, &compiled, approved.transpose()?)?;
    if let Some(dir) = evidence.filter(|_| proof.report.accepted) {
        let checker = Checker::find().map_err(|e| usage(&e))?;
        proof.write_evidence(Path::new(dir), &checker).map_err(|e| usage(&e))?;
    }
    if as_json {
        println!("{}", proof.json())
    } else {
        print!("{}", proof.text())
    }
    if proof.report.accepted { Ok(()) } else { Err(ExitCode::from(1)) }
}

/// Tries to prove a program. The caller has to look at `report.accepted`.
fn judge<'a>(
    file: &'a str,
    src: &'a str,
    compiled: &'a Compiled,
    mut approved: Option<Approved<'a>>,
) -> Result<Proof<'a>, ExitCode> {
    // Without an answer from the checker, nothing counts as proved.
    let unchecked = |e: String| usage(&format!("{file}: not verified: {e}"));
    let checker = Checker::find().map_err(unchecked)?;
    let limits = Default::default();
    let tree = approved.as_ref().map_or(&compiled.tree, |a| &a.tree);
    let mut report = verify::prove(tree, &checker, &limits).map_err(unchecked)?;
    if let Some(approved) = &mut approved {
        approved.locate(&mut report, &checker);
    }
    let samples = sample(compiled, &checker, SAMPLES, SAMPLE_FUEL).map_err(unchecked)?;
    let vacuous = verify::vacuous(&compiled.tree, &checker, &limits).map_err(unchecked)?;
    let proof = Proof { file, src, compiled, approved, report, samples, vacuous };
    if let Some(f) = proof.contradiction() {
        return Err(unchecked(format!("`{f}` was accepted but fails on a sample. This is a bug in troth")));
    }
    Ok(proof)
}

/// Runs `start` and `step` on the input of this process, if `trothck` accepts all of the source.
fn serve(file: &str, partial: bool) -> Result<(), ExitCode> {
    let (src, compiled) = load(file)?;
    let rejected = |d: &Diag| {
        eprint!("{}", render(file, &src, d));
        ExitCode::from(1)
    };
    let Some((start, step)) = step::find(&compiled.program).map_err(|d| rejected(&d))? else {
        return Err(usage(&format!("{file} has no functions `start` and `step`")));
    };
    if let Some(f) = [start, step].into_iter().find(|f| !partial && !compiled.is_total(*f)) {
        let message = "this may never return. Prove it with `decreases`, or allow it with `--partial`";
        let span = compiled.program.fns[f].span;
        return Err(rejected(&Diag { code: "step-partial", message: message.into(), span }));
    }
    let proof = judge(file, &src, &compiled, None)?;
    if !proof.report.accepted {
        // The output belongs to the program.
        eprint!("{}", proof.text());
        return Err(ExitCode::from(1));
    }
    let served = Checker::find().and_then(|checker| checker.serve(&compiled.tree, &proof.report.certs));
    served.map_err(|e| usage(&format!("{file}: {e}")))?.map_err(|e| {
        eprintln!("{file}: stopped: {e}");
        ExitCode::from(1)
    })
}

/// Makes a native program that runs `main`, or `start` and `step`, if `trothck` accepts all of the source. With `no_copies` also only if
/// it copies no array.
fn build(file: &str, out: &str, no_copies: bool) -> Result<(), ExitCode> {
    if out.contains(misleads) {
        return Err(usage(&format!("the file name {out:?} has control characters")));
    }
    let (src, compiled) = load(file)?;
    let same = |a: &str, b: &str| {
        std::fs::canonicalize(a).is_ok_and(|a| std::fs::canonicalize(b).is_ok_and(|b| a == b))
    };
    let is_source = Path::new(out).extension().is_some_and(|e| e.eq_ignore_ascii_case("troth"));
    if same(file, out) || is_source {
        return Err(usage(&format!("{out} is a source file, and would be lost")));
    }
    let entry = match native::entry(&compiled.program) {
        Ok(Some(entry)) => entry,
        Ok(None) => return Err(usage(&format!("{file} has no function `main`, or `start` and `step`"))),
        Err(d) => {
            eprint!("{}", render(file, &src, &d));
            return Err(ExitCode::from(1));
        }
    };
    let proof = judge(file, &src, &compiled, None)?;
    print!("{}", proof.text());
    if !proof.report.accepted {
        return Err(ExitCode::from(1));
    }
    let failed = |e: String| usage(&format!("{file}: not built: {e}"));
    let checker = Checker::find().map_err(failed)?;
    if let native::Entry::Loop(start, step) = entry
        && let [start_requires, step_requires] = [start, step].map(|f| {
            let clauses = &compiled.program.fns[f].requires;
            Some(Span { start: clauses.first()?.span.start, end: clauses.last()?.span.end })
        })
        && let Some(span) = step_requires.or(start_requires)
    {
        // Nothing in a native program looks at `requires`.
        let linked = step::linked(&compiled.tree, start, step);
        if !verify::prove(&linked, &checker, &Default::default()).map_err(failed)?.accepted {
            let message = "couldn't prove this for every call. What `start` and `step` ensure has to imply it, for any input";
            eprint!("{}", render(file, &src, &Diag { code: "step-requires", message: message.into(), span }));
            return Err(ExitCode::from(1));
        }
    }
    let (text, copies) = native::rust(&compiled, entry, &checker).map_err(failed)?;
    for d in &copies {
        if no_copies {
            eprint!("{}", render(file, &src, d));
        } else {
            let (line, col) = line_col(&src, d.span.start);
            eprintln!("{file}:{line}:{col}: note: {}", d.message);
        }
    }
    if no_copies && !copies.is_empty() {
        return Err(ExitCode::from(1));
    }
    let version = native::compile(&text, &["-O"], checker.limits, Path::new(out)).map_err(failed)?;
    println!("{out}: built with {version}. That it does the same as the source is tested, not proved");
    Ok(())
}

/// Lists the defects that the contracts of a program don't notice.
fn mutate(file: &str) -> Result<(), ExitCode> {
    let (src, compiled) = load(file)?;
    let fail = |e: String| usage(&format!("{file}: {e}"));
    let mutants = mutate::mutate(&compiled, &Checker::find().map_err(fail)?).map_err(fail)?;
    for (i, f) in compiled.tree.iter().enumerate() {
        let own: Vec<_> = mutants.iter().filter(|m| m.func == i).collect();
        if own.is_empty() {
            let why = if compiled.program.fns[i].ensures.is_empty() {
                "no `ensures`"
            } else {
                "no proof, a contract that says nothing, or nothing to change"
            };
            println!("{}: skipped, it has {why}", f.name);
            continue;
        }
        let count = |is: fn(&Fate) -> bool| own.iter().filter(|m| is(&m.fate)).count();
        println!(
            "{}: {} mutants, {} killed by a run, {} still meet the contract, {} unknown",
            f.name,
            own.len(),
            count(|f| matches!(f, Fate::Killed(..))),
            count(|f| matches!(f, Fate::Survived)),
            count(|f| matches!(f, Fate::Unknown))
        );
        for m in own.iter().filter(|m| !matches!(m.fate, Fate::Killed(..))) {
            let (line, col) = line_col(&src, compiled.spans[m.label as usize].start);
            let fate = if matches!(m.fate, Fate::Survived) { "survives" } else { "unknown" };
            println!("  {fate}: {file}:{line}:{col}: {}", m.change);
        }
    }
    Ok(())
}

fn run_function(file: &str, args: &[&str]) -> Result<(), ExitCode> {
    let (src, compiled) = load(file)?;
    let program = &compiled.program;
    let is_name = |a: &str| a.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
    let (name, args) = match args {
        [first, rest @ ..] if is_name(first) && !["true", "false"].contains(first) => (*first, rest),
        args => ("main", args),
    };
    let Some(f) = program.fns.iter().position(|f| f.name == name) else {
        return Err(usage(&format!("{file} has no function `{name}`")));
    };
    let function = &program.fns[f];
    let values = parse_args(function, args).map_err(|e| usage(&e))?;
    let result = run(program, f, values, FUEL, false);
    if result.requires_outside {
        eprintln!(
            "note: `requires` has an index out of bounds for these arguments, which `troth prove` doesn't accept"
        );
    }
    if result.requires == Ok(false) {
        eprintln!("note: these arguments don't satisfy `requires`");
    } else if result.requires.is_err() {
        eprintln!("note: couldn't check `requires` within the limits of the interpreter");
    } else if result.ensures == Some(Ok(false)) {
        eprintln!("note: `ensures` doesn't hold for this result, or has an index out of bounds");
    } else if matches!(result.ensures, Some(Err(_))) {
        eprintln!("note: couldn't check `ensures` within the limits of the interpreter");
    }
    match result.outcome {
        Outcome::Done(value, finals) => {
            println!("{value}");
            for (v, value) in function.vars[function.vals..].iter().zip(finals) {
                println!("final({}) = {value}", v.name);
            }
            return Ok(());
        }
        Outcome::Fault(fault, span) => {
            let (line, col) = line_col(&src, span.start);
            eprintln!("{file}:{line}:{col}: fault: {fault}");
        }
        Outcome::Limit => eprintln!(
            "`{name}` creates an array with more than {MAX_ARRAY} elements, which `troth run` can't do"
        ),
        Outcome::Fuel => eprintln!("`{name}` didn't finish within the limits of the interpreter"),
    }
    Err(ExitCode::from(1))
}
