use std::path::Path;
use std::process::ExitCode;
use troth::Compiled;
use troth::checker::Checker;
use troth::diag::{json, line_col, render};
use troth::interp::{MAX_ARRAY, Outcome, parse_args, run};
use troth::lexer::misleads;
use troth::limits::{self, Limits};
use troth::mutate::{self, Fate};
use troth::native;
use troth::report::{self, Proof};
use troth::sample::sample;
use troth::verify;

const USAGE: &str = "usage: troth check FILE [--json]
       troth tree FILE
       troth core FILE
       troth run FILE [FUNCTION] [ARGUMENT..]
       troth prove FILE [--json] [--evidence DIRECTORY]
       troth mutate FILE
       troth build FILE PROGRAM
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
        Ok(limits) => limits::watch_self(limits),
        Err(e) => return usage(&e),
    }
    let result = match args[..] {
        ["check", file] => load(file).map(|_| println!("{file}: ok")),
        ["check", file, "--json"] | ["check", "--json", file] => check_json(file),
        ["tree", file] => load(file).map(|(_, c)| print!("{}", troth_core::source::program(&c.tree))),
        ["core", file] => core(file),
        ["run", file, ref rest @ ..] => run_function(file, rest),
        ["prove", file] => prove(file, false, None),
        ["prove", file, "--json"] => prove(file, true, None),
        ["prove", file, "--evidence", dir] => prove(file, false, Some(dir)),
        ["prove", file, "--json", "--evidence", dir] => prove(file, true, Some(dir)),
        ["mutate", file] => mutate(file),
        ["build", file, out] => build(file, out),
        _ => Err(usage(USAGE)),
    };
    result.map_or_else(|code| code, |()| ExitCode::SUCCESS)
}

fn usage(message: &str) -> ExitCode {
    eprintln!("{message}");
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
    println!("{}", json(if ok { "ok" } else { "rejected" }, &src, &diags));
    if ok { Ok(()) } else { Err(ExitCode::from(1)) }
}

/// Prints what `trothck` lowers a program to.
fn core(file: &str) -> Result<(), ExitCode> {
    let (_, compiled) = load(file)?;
    let core = Checker::find().and_then(|checker| checker.core(&compiled.tree));
    core.map(|text| print!("{text}")).map_err(|e| usage(&format!("{file}: {e}")))
}

/// Succeeds only if `trothck` accepts the whole program.
fn prove(file: &str, as_json: bool, evidence: Option<&str>) -> Result<(), ExitCode> {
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
            println!("{}", json("rejected", &src, &diags));
            return Err(ExitCode::from(1));
        }
    }
    let (src, compiled) = load(file)?;
    judge(file, &src, &compiled, as_json, evidence)
}

fn judge(
    file: &str,
    src: &str,
    compiled: &Compiled,
    as_json: bool,
    evidence: Option<&str>,
) -> Result<(), ExitCode> {
    // Without an answer from the checker, nothing counts as proved.
    let unchecked = |e: String| usage(&format!("{file}: not verified: {e}"));
    let checker = Checker::find().map_err(unchecked)?;
    let limits = Default::default();
    let report = verify::prove(&compiled.tree, &checker, &limits).map_err(unchecked)?;
    let samples = sample(&compiled.tree, &checker, SAMPLES, SAMPLE_FUEL).map_err(unchecked)?;
    let vacuous = verify::vacuous(&compiled.tree, &checker, &limits).map_err(unchecked)?;
    let proof = Proof { file, src, compiled, report, samples, vacuous };
    if let Some(f) = proof.contradiction() {
        return Err(unchecked(format!("`{f}` was accepted but fails on a sample. This is a bug in troth")));
    }
    if let Some(dir) = evidence.filter(|_| proof.report.accepted) {
        proof.write_evidence(Path::new(dir), &checker).map_err(|e| usage(&e))?;
    }
    if as_json {
        println!("{}", proof.json())
    } else {
        print!("{}", proof.text())
    }
    if proof.report.accepted { Ok(()) } else { Err(ExitCode::from(1)) }
}

/// Makes a native program that runs `main`, if `trothck` accepts all of the source.
fn build(file: &str, out: &str) -> Result<(), ExitCode> {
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
    let main = match native::entry(&compiled.program) {
        Ok(Some(main)) => main,
        Ok(None) => return Err(usage(&format!("{file} has no function `main`"))),
        Err(d) => {
            eprint!("{}", render(file, &src, &d));
            return Err(ExitCode::from(1));
        }
    };
    judge(file, &src, &compiled, false, None)?;
    let built = Checker::find().and_then(|checker| native::build(&compiled, main, &checker, Path::new(out)));
    let version = built.map_err(|e| usage(&format!("{file}: not built: {e}")))?;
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
    if result.requires == Ok(false) {
        eprintln!("note: these arguments don't satisfy `requires`");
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
