//! What obligations cost, for programs with n branches. Copy this to crates/troth/examples/ and run
//! `TROTHCK=.. measure SHAPE N..`, one line of a table for each N, and an error exit after a slow one.
//! `lean` in the last columns: the same obligations without equations about variables that nothing else mentions.

use std::collections::HashSet;
use std::process::Command;
use std::time::Instant;
use troth::checker::{Checker, certs_text};
use troth_core::*;
use troth_prover::{Outcome, prove};

fn program(shape: &str, n: usize) -> String {
    let ints = "fn f(mut x: i64, y: i64) -> i64\n    requires { -1000 <= x, x <= 1000 }\n{\n";
    let many = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let variants = many(&|i| format!("V{i}(i64), "));
    match shape {
        // BENCHMARKS.md has this one.
        "row" => format!("{ints}{}    x\n}}\n", "    if x > y { x = x - 1; } else { x = x + 1; }\n".repeat(n)),
        "row-one-side" => format!("{ints}{}    x\n}}\n", "    if x > y { x = x - 1; }\n".repeat(n)),
        // Each `if` changes a variable of its own, and the end needs all of them.
        "row-own" => {
            let lets = many(&|i| format!("    let mut v{i} = 0; if x > {i} {{ v{i} = 1; }}\n"));
            let sum = many(&|i| format!(" + v{i}"));
            format!("{}{lets}    0{sum}\n}}\n", ints.replace("{ -1000 <= x, x <= 1000 }", &format!("{{ x < 1000 }} ensures {{ 0 <= result, result <= {n} }}")))
        }
        "nested" => {
            let open = many(&|i| format!("if x > {i} {{ x = x - 1; "));
            format!("{ints}    {open}{}\n    x\n}}\n", "} ".repeat(n))
        }
        "nested-after" => {
            let open = many(&|i| format!("if x > {i} {{ "));
            format!("{ints}    {open}x = x - 1; {}\n    x\n}}\n", "x = x + 1; } ".repeat(n))
        }
        "else-if" => {
            let arms = many(&|i| format!("if x == {i} {{ r = {i}; }} else "));
            format!("{}    let mut r = 0;\n    {arms}{{ r = 1; }}\n    r\n}}\n", ints.replace("requires { -1000 <= x, x <= 1000 }", &format!("ensures {{ 0 <= result, result <= {n} }}")))
        }
        "match" => {
            let arms = many(&|i| format!("E::V{i}(v) => {{ if v > {i} {{ {i} }} else {{ 0 }} }}, "));
            format!("enum E {{ {variants} }}\nfn f(e: E) -> i64 ensures {{ 0 <= result, result <= {n} }} {{\n    match e {{ {arms} }}\n}}\n")
        }
        "match-plain" => {
            let arms = many(&|i| format!("E::V{i}(v) => v, "));
            let spec = many(&|i| format!("E::V{i}(v) => v, "));
            format!("enum E {{ {variants} }}\nspec fn g(e: E) -> i64 {{ match e {{ {spec} }} }}\nfn f(e: E) -> i64 ensures {{ result == g(e) }} {{\n    match e {{ {arms} }}\n}}\n")
        }
        // n matches in a row on an enum with three variants.
        "matches" => {
            let one = "    x = x + match e { E::A => 0, E::B(v) => { if v > 0 { 1 } else { 0 } }, E::C(_, on) => { if on { 1 } else { 0 } } };\n".repeat(n);
            format!("enum E {{ A, B(i64), C(i64, bool) }}\n{}{one}    x\n}}\n", ints.replace("y: i64", "e: E"))
        }
        // Every variant has an array, and the arms change an array of the function.
        "match-array" => {
            let variants = many(&|i| format!("V{i}([i64]), "));
            let arms = many(&|i| format!("E::V{i}(a) => {{ if a.len() > {i} {{ m[0] = a[{i}]; }} }} "));
            format!("enum E {{ {variants} }}\nfn f(e: E) -> [i64] ensures {{ result.len() == 2, result[1] == 5 }} {{\n    let mut m = [4, 5];\n    match e {{ {arms} }}\n    m\n}}\n")
        }
        // Each arm changes the enum that is matched.
        "machine" => {
            let arms = many(&|i| format!("E::V{i}(v) => {{ s = E::V{}(v / 2); }} ", (i + 1) % n));
            format!("enum E {{ {variants} }}\nfn f(mut s: E) -> E ensures {{ result != old(s) || {n} == 1 }} {{\n    match s {{ {arms} }}\n    s\n}}\n")
        }
        "mul" => format!("fn f(x: i64) -> i64 requires {{ -9 <= x, x <= 9 }} {{ let mut y = x; {} y * y }}\n", "if y < 0 { y = 0 - y; } ".repeat(n)),
        _ => panic!("{shape}?"),
    }
}

fn uses(p: &Form, plus: bool, out: &mut HashSet<Var>) {
    fn term(t: &Term, out: &mut HashSet<Var>) {
        match t {
            Term::Var(x) => drop(out.insert(*x)),
            Term::Lit(_) | Term::BVar(_) => {}
            Term::Len(a) => term(a, out),
            Term::Bin(_, a, b) | Term::Sel(a, b) => [a, b].iter().for_each(|t| term(t, out)),
            Term::Upd(a, b, c) => [a, b, c].iter().for_each(|t| term(t, out)),
        }
    }
    match p {
        Form::Lit(_) => {}
        Form::HasTy(Term::Var(_), _) if plus => {}
        Form::Cmp(Cmp::Eq, Term::Var(_), b) | Form::AEq(Term::Var(_), b) if plus => term(b, out),
        Form::Cmp(_, a, b) | Form::AEq(a, b) | Form::Perm(a, b) => [a, b].iter().for_each(|t| term(t, out)),
        Form::HasTy(a, _) => term(a, out),
        Form::Not(p) => uses(p, false, out),
        Form::And(p, q) => [p, q].iter().for_each(|p| uses(p, plus, out)),
        Form::Or(p, q) => [p, q].iter().for_each(|p| uses(p, false, out)),
        Form::Imp(p, q) => {
            uses(p, false, out);
            uses(q, plus, out)
        }
        Form::All(a, b, p) => {
            [a, b].iter().for_each(|t| term(t, out));
            uses(p, false, out)
        }
    }
}

fn strip(p: &Form, live: &HashSet<Var>) -> Option<Form> {
    match p {
        Form::HasTy(Term::Var(x), _) | Form::Cmp(Cmp::Eq, Term::Var(x), _) | Form::AEq(Term::Var(x), _)
            if !live.contains(x) => None,
        Form::And(p, q) => match (strip(p, live), strip(q, live)) {
            (Some(p), Some(q)) => Some(Form::And(Box::new(p), Box::new(q))),
            (p, q) => p.or(q),
        },
        Form::Imp(c, q) => Some(Form::Imp(c.clone(), Box::new(strip(q, live)?))),
        p => Some(p.clone()),
    }
}

/// Without definitions of variables that nothing else mentions. Only takes hypotheses away.
fn lean(ob: &Ob) -> Ob {
    let mut ob = ob.clone();
    loop {
        let mut live = HashSet::new();
        ob.hyps.iter().for_each(|p| uses(p, true, &mut live));
        uses(&ob.goal, false, &mut live);
        let hyps: Vec<_> = ob.hyps.iter().filter_map(|p| strip(p, &live)).collect();
        if hyps == ob.hyps {
            return ob;
        }
        ob.hyps = hyps;
    }
}

fn atoms(p: &Form) -> usize {
    match p {
        Form::Not(p) => atoms(p),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => atoms(p) + atoms(q),
        Form::All(_, _, p) => 1 + atoms(p),
        _ => 1,
    }
}

fn search(obs: &[Ob]) -> (f64, usize, Vec<Option<Cert>>) {
    let start = Instant::now();
    let certs: Vec<_> = obs
        .iter()
        .map(|ob| match prove(ob, &Default::default()) {
            Outcome::Proved(cert) => Some(cert),
            Outcome::Failed { .. } => None,
        })
        .collect();
    (start.elapsed().as_secs_f64() * 1e3, certs.iter().filter(|c| c.is_none()).count(), certs)
}

fn main() {
    let checker = Checker::find().expect("trothck");
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args[0] == "print" {
        return print!("{}", program(&args[1], args[2].parse().unwrap()));
    }
    for n in &args[1..] {
        let src = program(&args[0], n.parse().expect("a number"));
        let tree = troth::compile(&src).unwrap_or_else(|d| panic!("{src}\n{d:?}")).tree;
        let file = std::env::temp_dir().join(format!("measure-{}", std::process::id()));
        std::fs::write(&file, source::program(&tree)).unwrap();
        let start = Instant::now();
        let bytes = Command::new(&checker.path).arg("vcgen").arg(&file).output().unwrap().stdout.len();
        let vcgen = start.elapsed().as_secs_f64() * 1e3;
        std::fs::remove_file(&file).unwrap();
        let obs = match checker.obligations(&tree) {
            Ok(obs) => obs,
            Err(e) => return println!("| {} | {n} | {e} |", args[0]),
        };
        let (time, open, certs) = search(&obs);
        let start = Instant::now();
        checker.check(&tree, &certs).unwrap();
        let check = start.elapsed().as_secs_f64() * 1e3;
        let leaner: Vec<_> = obs.iter().map(lean).collect();
        let (time2, open2, certs2) = search(&leaner);
        let size = |obs: &[Ob]| obs.iter().map(|ob| ob.hyps.iter().map(atoms).sum::<usize>()).max().unwrap_or(0);
        println!(
            "| {} | {n} | {} | {} | {} | {vcgen:.0} | {time:.1} | {open} | {} | {check:.0} | {} | {time2:.1} | {open2} | {} |",
            args[0], obs.len(), bytes / 1024, size(&obs), certs_text(&certs).len() / 1024, size(&leaner), certs_text(&certs2).len() / 1024
        );
        if vcgen + time + check > 10_000.0 {
            return;
        }
    }
}
