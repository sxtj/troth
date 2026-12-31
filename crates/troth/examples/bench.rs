//! Times each step of `troth prove` and measures memory and sizes. Run the whole of it under `tools/limit.py`:
//!
//!     cargo build --release -p troth --bin troth --example bench
//!     python3 tools/limit.py --seconds 180 4 target/release/examples/bench [OPTION..] FILE..
//!
//! Options: `--rounds N` for programs that take under 50 ms (others get fewer), `--seconds S` and `--gb G` for one
//! round of one program, `--json FILE` to append one line of JSON for the run and one per program.
//!
//! Every round of a program is a process of its own (`bench --one`), under a `limit.py` inside the outer one, so that a
//! program that runs out of time, memory or stack costs one row. BENCHMARKS.md says what the columns mean.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use troth::checker::{Checker, Verdict, certs_text};
use troth::diag::quote;
use troth_core::source;
use troth_prover::{Outcome, Reason, prove};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "--one") {
        return one(&args[1], Path::new(&args[2]), args[3] == "first");
    }
    let (mut rounds, mut seconds, mut gb, mut json) = (15, "30".to_string(), "2".to_string(), None);
    let mut files = vec![];
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        let mut value = || args.next().unwrap_or_else(|| usage(&format!("{a} needs a value")));
        match a.as_str() {
            "--rounds" => rounds = value().parse().unwrap_or_else(|_| usage("--rounds needs a number")),
            "--seconds" => seconds = value(),
            "--gb" => gb = value(),
            "--json" => json = Some(value()),
            _ if a.starts_with('-') => usage(&format!("unknown option {a}")),
            _ => files.push(a),
        }
    }
    if files.is_empty() {
        usage("no files")
    }
    let checker = Checker::find().unwrap_or_else(|e| usage(&e));
    let dir = std::env::temp_dir().join(format!("troth-bench-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap_or_else(|e| usage(&format!("can't create {}: {e}", dir.display())));

    let header = run_record(&checker, rounds, &seconds, &gb);
    append(&json, &header);
    println!("{header}\n");
    println!(
        "Times in ms: median (min-max). Peak memory in MB: vcgen / search / check.\n\n\
         | Program | Lines | Outcome | Obligations | Front end | Lower | vcgen | Search | Check | `troth prove` \
         | Obligations, B | Tree, B | Certificates, B | Peak | Rounds |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"
    );
    for file in &files {
        let name = Path::new(file).file_stem().map_or(file.clone(), |s| s.to_string_lossy().into_owned());
        let results = measure(file, &dir, rounds, &seconds, &gb);
        let record = Record { name, results };
        append(&json, &record.json());
        println!("{}", record.row());
    }
    append(&json, &format!("{{\"end\":{{\"load\":{}}}}}", quote(&load())));
    let _ = std::fs::remove_dir_all(&dir);
}

fn usage(message: &str) -> ! {
    eprintln!("bench: {message}\nusage: bench [--rounds N] [--seconds S] [--gb G] [--json FILE] FILE..");
    std::process::exit(2)
}

fn append(file: &Option<String>, line: &str) {
    use std::io::Write;
    let Some(file) = file else { return };
    let out = std::fs::OpenOptions::new().create(true).append(true).open(file);
    out.and_then(|mut f| writeln!(f, "{line}"))
        .unwrap_or_else(|e| usage(&format!("can't write {file}: {e}")));
}

/// The first line of the output of a command, or all of it with `all`.
fn output(command: &str, args: &[&str]) -> String {
    let out = Command::new(command).args(args).current_dir(format!("{ROOT}/formal")).output();
    out.map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).unwrap_or_default()
}

fn load() -> String {
    output("sysctl", &["-n", "vm.loadavg"])
}

/// What the numbers were measured with.
fn run_record(checker: &Checker, rounds: usize, seconds: &str, gb: &str) -> String {
    let dirty = output("git", &["status", "--porcelain", "--", "..", ":!../benchmarks/results"]);
    let trothck = std::fs::read(&checker.path).map(|b| troth::sha256::hex(&b)).unwrap_or_default();
    let memory: u64 = output("sysctl", &["-n", "hw.memsize"]).parse().unwrap_or(0);
    let fields = [
        ("commit", quote(&output("git", &["rev-parse", "HEAD"]))),
        ("dirty", quote(&dirty)),
        ("trothck_sha256", quote(&trothck)),
        ("rustc", quote(&output("rustc", &["--version"]))),
        ("lean", quote(&output("lean", &["--version"]))),
        ("os", quote(&format!("{} {}", output("uname", &["-sr"]), output("sw_vers", &["-productVersion"])))),
        ("cpu", quote(&output("sysctl", &["-n", "machdep.cpu.brand_string"]))),
        ("cores", std::thread::available_parallelism().map_or(1, |n| n.get()).to_string()),
        ("memory_gb", (memory >> 30).to_string()),
        ("date", quote(&output("date", &["-u", "+%Y-%m-%dT%H:%M:%SZ"]))),
        ("load", quote(&load())),
        ("rounds", rounds.to_string()),
        ("seconds_limit", seconds.to_string()),
        ("gb_limit", gb.to_string()),
        ("seeds", "null".to_string()),
    ];
    let fields: Vec<String> = fields.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    format!("{{\"run\":{{{}}}}}", fields.join(","))
}

/// What the rounds of one program reported: for every key its values, already as JSON.
#[derive(Default)]
struct Results(Vec<(String, Vec<String>)>);

impl Results {
    fn add(&mut self, key: &str, value: &str) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some((_, values)) => values.push(value.into()),
            None => self.0.push((key.into(), vec![value.into()])),
        }
    }
    fn set(&mut self, key: &str, value: String) {
        self.0.retain(|(k, _)| k != key);
        self.0.push((key.into(), vec![value]));
    }
    fn get(&self, key: &str) -> Option<&str> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, v)| v[0].as_str())
    }
    /// Median, minimum and maximum.
    fn spread(&self, key: &str) -> Option<[f64; 3]> {
        let (_, values) = self.0.iter().find(|(k, _)| k == key)?;
        let mut t: Vec<f64> = values.iter().filter_map(|v| v.parse().ok()).collect();
        t.sort_by(f64::total_cmp);
        let n = t.len();
        (n > 0).then(|| [(t[(n - 1) / 2] + t[n / 2]) / 2.0, t[0], t[n - 1]])
    }
}

fn measure(file: &str, dir: &Path, rounds: usize, seconds: &str, gb: &str) -> Results {
    let mut all = Results::default();
    let log = dir.join("log");
    let exe = std::env::current_exe().expect("this program has a path");
    let (mut done, mut wanted) = (0, 1);
    while done < wanted {
        let _ = std::fs::remove_file(&log);
        let out = Command::new("python3")
            .arg(format!("{ROOT}/tools/limit.py"))
            .args(["--seconds", seconds, "--log"])
            .arg(&log)
            .arg(gb)
            .arg(&exe)
            .args(["--one", file])
            .arg(dir)
            .arg(if done == 0 { "first" } else { "again" })
            .env("TMPDIR", dir)
            .output();
        let out = match out {
            Ok(out) => out,
            Err(e) => {
                all.set("outcome", quote("error"));
                all.set("detail", quote(&format!("can't run limit.py: {e}")));
                return all;
            }
        };
        let mut round = Results::default();
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            if let Some((key, value)) = line.split_once('\t') {
                round.set(key, value.into());
            }
        }
        let log = std::fs::read_to_string(&log).unwrap_or_default();
        let field = |name: &str| {
            let rest = log.split_once(&format!("\"{name}\": "))?.1;
            Some(rest.split([',', '}']).next()?.trim_matches('"').to_string())
        };
        let at = round.get("at").unwrap_or("\"start\"").trim_matches('"').to_string();
        let stopped = match (field("reason").as_deref(), field("code").as_deref()) {
            (Some("exit"), Some("0")) => None,
            (Some("exit"), _) => Some(("error", String::from_utf8_lossy(&out.stderr).trim().to_string())),
            (Some("time"), _) => Some(("time", String::new())),
            // Also `pressure` and `swap`.
            (Some(_), _) => Some(("memory", String::new())),
            (None, _) => Some(("error", String::from_utf8_lossy(&out.stderr).trim().to_string())),
        };
        if let Some((why, message)) = stopped {
            // A program that `trothck` has already decided about keeps the answer: only what came after was stopped.
            if round.get("outcome").is_some() {
                round.set("prove_stopped", quote(why));
            } else {
                let message: String =
                    message.chars().rev().take(300).collect::<Vec<_>>().into_iter().rev().collect();
                round.set("outcome", quote(why));
                round.set("detail", quote(format!("{at} {message}").trim()));
            }
        }
        if let (0, Some(peak)) = (done, field("peak_mb")) {
            round.set("worker_peak_mb", peak);
        }
        let repeat = matches!(round.get("outcome"), Some("\"verified\"" | "\"unproved\""))
            && round.get("prove_stopped").is_none();
        for (key, values) in &round.0 {
            all.add(key, &values[0]);
        }
        done += 1;
        if done == 1 {
            let total: f64 = ["front_ms", "vcgen_ms", "search_ms", "check_ms"]
                .iter()
                .filter_map(|k| all.spread(k).map(|s| s[0]))
                .sum();
            wanted = if total < 50.0 {
                rounds
            } else if total < 3000.0 {
                rounds.min(3)
            } else {
                1
            };
        }
        if !repeat {
            // Later rounds that fail where the first didn't are reported, not repeated.
            for key in ["outcome", "detail"] {
                if let Some(v) = round.get(key) {
                    all.set(key, v.into());
                }
            }
            break;
        }
    }
    all.set("rounds", done.to_string());
    all
}

struct Record {
    name: String,
    results: Results,
}

impl Record {
    fn json(&self) -> String {
        let mut fields = vec![format!("\"program\":{}", quote(&self.name))];
        for (key, values) in &self.results.0 {
            if key == "at" {
                continue;
            }
            match self.results.spread(key).filter(|_| key.ends_with("_ms")) {
                Some([median, min, max]) => {
                    fields.push(format!(
                        "\"{key}\":{{\"median\":{median:.2},\"min\":{min:.2},\"max\":{max:.2}}}"
                    ));
                }
                None => fields.push(format!("\"{key}\":{}", values[0])),
            }
        }
        format!("{{{}}}", fields.join(","))
    }

    fn row(&self) -> String {
        let r = &self.results;
        let get = |k: &str| r.get(k).map_or("-".to_string(), |v| v.trim_matches('"').to_string());
        let time =
            |k: &str| r.spread(k).map_or("-".to_string(), |[m, lo, hi]| format!("{m:.1} ({lo:.1}-{hi:.1})"));
        let mut outcome = get("outcome");
        match outcome.as_str() {
            "unproved" => {
                let count = |k: &str, what: &str| match r.get(k) {
                    Some("0") | None => String::new(),
                    Some(n) => format!(", {n} {what}"),
                };
                let why = count("no_proof", "no proof")
                    + &count("gave_up", "gave up")
                    + &count("overflow", "overflow");
                outcome = format!("unproved:{}", why.trim_start_matches(','));
            }
            "rejected" | "error" => outcome = format!("{outcome}: {}", get("detail").replace('|', "/")),
            "time" | "memory" => outcome = format!("stopped for {outcome} in {}", get("detail")),
            _ => {}
        }
        let mut prove = time("prove_ms");
        if r.get("prove_stopped").is_some() {
            prove = format!("stopped for {}", get("prove_stopped"));
        }
        format!(
            "| {} | {} | {outcome} | {} | {} | {} | {} | {} | {} | {prove} | {} | {} | {} | {} / {} / {} | {} |",
            self.name,
            get("lines"),
            get("obligations"),
            time("front_ms"),
            time("lower_ms"),
            time("vcgen_ms"),
            time("search_ms"),
            time("check_ms"),
            get("obligation_bytes"),
            get("tree_bytes"),
            get("certificate_bytes"),
            get("vcgen_peak_mb"),
            get("search_peak_mb"),
            get("check_peak_mb"),
            get("rounds"),
        )
    }
}

/// Printed at once, so that a process that is stopped has still reported the steps that it finished.
fn say(key: &str, value: impl std::fmt::Display) {
    println!("{key}\t{value}");
}

fn timed<T>(step: &str, f: impl FnOnce() -> T) -> T {
    say("at", quote(step));
    let start = Instant::now();
    let value = f();
    say(&format!("{step}_ms"), format!("{:.3}", start.elapsed().as_secs_f64() * 1000.0));
    value
}

/// Runs `trothck` once more under `time`, and returns the bytes that it printed and its peak memory in MB.
/// macOS only: `time -l` reports there.
fn peak(dir: &Path, checker: &Checker, command: &str, files: &[&Path]) -> Option<(usize, u64)> {
    let report = dir.join("time");
    let out = Command::new("/usr/bin/time")
        .args(["-l", "-o"])
        .arg(&report)
        .arg(&checker.path)
        .arg(command)
        .args(files)
        .output()
        .ok()?;
    let report = std::fs::read_to_string(report).ok()?;
    let bytes = report
        .lines()
        .filter(|l| l.ends_with("maximum resident set size") || l.ends_with("peak memory footprint"))
        .filter_map(|l| l.split_whitespace().next()?.parse::<u64>().ok())
        .max()?;
    Some((out.stdout.len(), bytes.div_ceil(1 << 20)))
}

/// The peak memory of this process in MB. macOS only.
fn own_peak() -> Option<u64> {
    let pid = std::process::id().to_string();
    let text = output("footprint", &["-f", "bytes", "--noCategories", "-p", &pid]);
    let bytes: u64 = text
        .lines()
        .find_map(|l| l.trim().strip_prefix("phys_footprint_peak: ")?.split(' ').next()?.parse().ok())?;
    Some(bytes.div_ceil(1 << 20))
}

/// One round of one program. `first` also measures what doesn't change from round to round.
fn one(file: &str, dir: &Path, first: bool) {
    let fail = |detail: String| {
        say("outcome", quote("error"));
        say("detail", quote(&detail));
    };
    let src = match std::fs::read_to_string(file) {
        Ok(src) => src,
        Err(e) => return fail(format!("can't read {file}: {e}")),
    };
    say("lines", src.lines().count());
    let checker = match Checker::find() {
        Ok(c) => c,
        Err(e) => return fail(e),
    };

    let compiled = timed("front", || troth::compile(&src).map(|c| (source::program(&c.tree), c)));
    let (text, compiled) = match compiled {
        Ok(c) => c,
        Err(diags) => {
            say("outcome", quote("rejected"));
            return say("detail", quote(diags.first().map_or("no diagnostic", |d| d.code)));
        }
    };
    let (tree_file, certs_file) = (dir.join("tree"), dir.join("certs"));
    say("tree_bytes", text.len());
    if let Err(e) = std::fs::write(&tree_file, &text) {
        return fail(e.to_string());
    }
    match timed("lower", || checker.core(&compiled.tree)) {
        Ok(core) => say("core_bytes", core.len()),
        Err(e) => return fail(e),
    }
    let obs = match timed("vcgen", || checker.obligations(&compiled.tree)) {
        Ok(obs) => obs,
        Err(e) => return fail(e),
    };
    say("obligations", obs.len());
    if first && let Some((bytes, mb)) = peak(dir, &checker, "vcgen", &[&tree_file]) {
        say("obligation_bytes", bytes);
        say("vcgen_peak_mb", mb);
    }

    // One thread, with the stack that `troth prove` gives its search threads.
    let outcomes = timed("search", || {
        std::thread::scope(|s| {
            let search = || obs.iter().map(|ob| prove(ob, &Default::default())).collect::<Vec<_>>();
            let thread = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, search);
            thread.expect("can't start a thread").join()
        })
    });
    let Ok(outcomes) = outcomes else { return fail("the search panicked".into()) };
    let (mut certs, mut failed, mut counts) = (vec![], None, [0; 3]);
    for (ob, outcome) in obs.iter().zip(outcomes) {
        certs.push(match outcome {
            Outcome::Proved(cert) => Some(cert),
            Outcome::Failed { reason, .. } => {
                counts[match reason {
                    Reason::Saturated => 0,
                    Reason::Timeout => 1,
                    Reason::Overflow => 2,
                }] += 1;
                failed.get_or_insert(format!("{} {reason:?}", ob.kind));
                None
            }
        });
    }
    for (key, n) in ["no_proof", "gave_up", "overflow"].iter().zip(counts) {
        say(key, n);
    }
    let certs_written = certs_text(&certs);
    say("certificate_bytes", certs_written.len());
    if first {
        if let Some(mb) = own_peak() {
            say("search_peak_mb", mb);
        }
        if let Err(e) = std::fs::write(&certs_file, &certs_written) {
            return fail(e.to_string());
        }
    }

    let (verdicts, accepted) = match timed("check", || checker.check(&compiled.tree, &certs)) {
        Ok(c) => c,
        Err(e) => return fail(e),
    };
    if verdicts.iter().any(|(_, v)| *v == Verdict::Rejected) || accepted != failed.is_none() {
        return fail("trothck and the search disagree".into());
    }
    say("outcome", quote(if accepted { "verified" } else { "unproved" }));
    if let Some(failed) = failed {
        say("detail", quote(&failed));
    }
    if first && let Some((_, mb)) = peak(dir, &checker, "check", &[&tree_file, &certs_file]) {
        say("check_peak_mb", mb);
    }

    // The command that a user runs: all cores, sample runs and the check for contracts that say nothing.
    // shortcut: this process still holds the obligations, so the memory of a round is that of both. To measure `troth
    // prove` alone, run it under `tools/limit.py --log`; do that here when its memory should be in the results.
    let troth =
        std::env::current_exe().ok().and_then(|p| Some(PathBuf::from(p.parent()?.parent()?).join("troth")));
    let Some(troth) = troth.filter(|p| p.is_file()) else { return };
    let status = timed("prove", || {
        let mut prove = Command::new(troth);
        prove.args(["prove", file]).env("TROTHCK", &checker.path);
        prove.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).status()
    });
    if status.ok().and_then(|s| s.code()) != Some(if accepted { 0 } else { 1 }) {
        say("prove_disagrees", "true");
    }
}
