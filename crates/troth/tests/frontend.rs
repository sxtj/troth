//! The programs in `frontend/`, as native ones, against the Rust that the compiler uses. `proofs.rs` proves their contracts, which don't
//! mention it.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use troth::checker::Checker;
use troth::lexer::{Tok, lex};
use troth::limits::{self, Limits};
use troth::native;

/// Reads a text in each line, as numbers, and prints what `main` of the lexer returns.
const MAIN: &str = r#"
fn show(v: &Val) -> String {
    match v {
        Val::Int(n) => n.to_string(),
        Val::Arr(ns) => ns.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(","),
    }
}

fn main() {
    on_stack(256 << 20, || {
        for line in std::io::stdin().lines() {
            let text = line.unwrap().split(' ').filter(|n| *n != "").map(|n| n.parse().unwrap()).collect();
            let out = p0::call(0, &[Val::Arr(text)]).unwrap_or_else(|e| panic!("{e}"));
            println!("{}", out.iter().map(show).collect::<Vec<_>>().join(";"));
        }
    }).unwrap();
}
"#;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The numbers that a program gives names to.
fn constants(src: &str) -> HashMap<String, u64> {
    let consts = src.split("const ").skip(1).filter_map(|c| c.split_once(';')?.0.split_once(": u8 = "));
    consts.map(|(name, n)| (name.to_string(), n.parse().unwrap())).collect()
}

/// Kind, start and end of each token but white space and comments, or an error and its position.
type Tokens = Result<Vec<(u64, u64, u64)>, (u64, u64)>;

fn rust(src: &str, named: &HashMap<String, u64>) -> Tokens {
    let toks = lex(src).map_err(|d| {
        let name = match d.code {
            "control-character" => "CONTROL",
            "unexpected-character" => "UNEXPECTED",
            "bad-byte" => "BAD_BYTE",
            "bad-number" => "BAD_NUMBER",
            "literal-out-of-range" => "TOO_LARGE",
            code => panic!("{code}"),
        };
        (named[name], d.span.start as u64)
    })?;
    let kind = |t: &Tok, text: &str| match t {
        Tok::Int(_) if text.starts_with('b') => named["BYTE"],
        Tok::Int(n) if n.to_string() == text => named["PLAIN"],
        Tok::Int(_) => named["NUMBER"],
        Tok::Name(name) => named[if name == "len" { "LEN" } else { "NAME" }],
        Tok::Sym("==>") => named["IMPLIES"],
        Tok::Sym("=>") => named["ARROW"],
        Tok::Sym(s) => match *s.as_bytes() {
            [c] => c.into(),
            [c, _] if c.is_ascii_punctuation() => 128 + u64::from(c),
            _ => named[&s.to_uppercase()],
        },
        Tok::Eof => unreachable!(),
    };
    let toks = &toks[..toks.len() - 1];
    Ok(toks.iter().map(|(t, s)| (kind(t, &src[s.start..s.end]), s.start as u64, s.end as u64)).collect())
}

fn troth(line: &str, named: &HashMap<String, u64>) -> Tokens {
    // Kinds, starts, ends, count, upto, error, at.
    let parts: Vec<Vec<u64>> =
        line.split(';').map(|p| p.split(',').filter_map(|n| n.parse().ok()).collect()).collect();
    if parts[5][0] != 0 {
        return Err((parts[5][0], parts[6][0]));
    }
    let all = (0..parts[3][0] as usize).map(|i| (parts[0][i], parts[1][i], parts[2][i]));
    Ok(all.filter(|t| t.0 != named["SPACE"] && t.0 != named["COMMENT"]).collect())
}

/// Every program in the repository, and random ones.
fn texts(programs: u64) -> Vec<String> {
    let mut texts = vec![];
    for dir in
        ["examples", "examples/loops", "frontend", "tests/run", "tests/negative", "research/models/frontend"]
    {
        let paths = std::fs::read_dir(root().join(dir)).unwrap().map(|entry| entry.unwrap().path());
        let mut paths: Vec<_> = paths.filter(|p| p.extension().is_some_and(|e| e == "troth")).collect();
        paths.sort();
        texts.extend(paths.iter().map(|p| std::fs::read_to_string(p).unwrap()));
    }
    texts.extend((0..programs).map(|seed| troth::r#gen::generate(seed).0));
    texts
}

/// `text` with one part of it replaced, for many different `n`.
fn changed(text: &str, n: usize) -> String {
    const PARTS: [&str; 34] = [
        "",
        " ",
        "\"",
        "#",
        "$",
        "=",
        ">",
        "/",
        ".",
        "|",
        "&",
        "~",
        "0",
        "a",
        "_",
        "\\",
        "'",
        "b'",
        "b'\\n'",
        "b'x'",
        "b'''",
        "0x",
        "0xfF_",
        "007",
        "1a",
        "\u{7}",
        "\r",
        "\r\n",
        "\u{85}",
        "\u{2028}",
        "\u{202e}",
        "\u{a0}",
        "170141183460469231731687303715884105728",
        "0x_7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff",
    ];
    let mut at = n * 7919 % (text.len() + 1);
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    let after = text[at..].chars().next().map_or(at, |c| at + c.len_utf8() * (n % 2));
    text[..at].to_string() + PARTS[n % PARTS.len()] + &text[after..]
}

/// Each program also with small changes. More with `PROGRAMS`.
#[test]
fn agree() {
    let programs: u64 = std::env::var("PROGRAMS").map_or(100, |n| n.parse().unwrap());
    let texts = texts(programs);
    let several = |(i, text): (usize, &String)| {
        let all = (0..11).map(|j| changed(text, i * 11 + j));
        std::iter::once(text.clone()).chain(all).collect::<Vec<_>>()
    };
    let texts: Vec<String> = texts.iter().enumerate().flat_map(several).collect();

    let src = std::fs::read_to_string(root().join("frontend/lexer.troth")).unwrap();
    let named = constants(&src);
    let c = troth::compile(&src).unwrap();
    let main = c.program.fns.iter().position(|f| f.name == "main").unwrap();
    let core = Checker::find().unwrap().core(&c.tree).unwrap();
    // `proofs.rs` verifies it.
    let part = native::functions(&core, &[main], true).unwrap();
    let limits = Limits { memory: 2 << 30, time: Duration::from_secs(120) };
    let exe = std::env::temp_dir().join(format!("troth-frontend-{}", std::process::id()));
    let program = native::program(&[part], MAIN);
    native::compile(&program, &["-O"], limits, &exe).unwrap();
    let line = |t: &String| t.bytes().map(|b| b.to_string()).collect::<Vec<_>>().join(" ") + "\n";
    let out =
        limits::run(&mut Command::new(&exe), "native", &texts.iter().map(line).collect::<String>(), limits);
    std::fs::remove_file(&exe).unwrap();
    let out = out.unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.lines().count(), texts.len());

    let mut errors: HashMap<u64, usize> = HashMap::new();
    for (text, line) in texts.iter().zip(out.lines()) {
        let want = rust(text, &named);
        assert_eq!(troth(line, &named), want, "{text}");
        *errors.entry(want.err().map_or(0, |e| e.0)).or_default() += 1;
    }
    println!("{} texts. For each error, 0 for none: {errors:?}", texts.len());
    assert!((0..6).all(|e| errors[&e] > 20), "{errors:?}");
}
