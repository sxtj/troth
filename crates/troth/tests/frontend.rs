//! The lexer in Troth, `examples/lexer.troth`, as a native program against the one in Rust. `proofs.rs` proves its contract, which
//! doesn't mention the other one.

use std::path::Path;
use std::process::Command;
use troth::checker::Checker;
use troth::lexer::{Tok, lex};
use troth::native;

/// Kind, start and end of each token but white space and comments, or the position of the first character that starts none.
type Tokens = Result<Vec<(u64, u64, u64)>, u64>;

/// `None` if the text has an error or a byte literal, which the lexer in Troth doesn't know.
fn rust(src: &str) -> Option<Tokens> {
    if src.contains("b'") {
        return None;
    }
    let toks = match lex(src) {
        Ok(toks) => toks,
        Err(d) if d.code == "unexpected-character" => return Some(Err(d.span.start as u64)),
        Err(_) => return None,
    };
    let kind = |t: &Tok| match t {
        Tok::Int(_) => 3,
        Tok::Name(_) => 4,
        Tok::Sym("==>") => 254,
        Tok::Sym("=>") => 253,
        Tok::Sym(s) => match *s.as_bytes() {
            [c] if c != b'_' => c.into(),
            [c, _] if c.is_ascii_punctuation() => 128 + u64::from(c),
            _ => 4,
        },
        Tok::Eof => unreachable!(),
    };
    let toks = &toks[..toks.len() - 1];
    Some(Ok(toks.iter().map(|(t, s)| (kind(t), s.start as u64, s.end as u64)).collect()))
}

fn troth(exe: &Path, src: &str) -> Tokens {
    let out = Command::new(exe).arg(format!("{:?}", src.as_bytes()).replace(' ', "")).output().unwrap();
    assert!(out.status.success(), "{src:?}: {}", String::from_utf8_lossy(&out.stderr));
    // `([kind, ..], [start, ..], [end, ..], count, upto)`
    let text = String::from_utf8(out.stdout).unwrap();
    let numbers = |s: &str| -> Vec<u64> {
        s.split(|c: char| !c.is_ascii_digit()).filter(|n| !n.is_empty()).map(|n| n.parse().unwrap()).collect()
    };
    let parts: Vec<Vec<u64>> = text.split(']').map(numbers).collect();
    let [kinds, starts, ends, rest] = &parts[..] else { panic!("{text}") };
    if rest[1] < src.len() as u64 {
        return Err(rest[1]);
    }
    let all = (0..rest[0] as usize).map(|i| (kinds[i], starts[i], ends[i]));
    Ok(all.filter(|t| t.0 > 2).collect())
}

/// Every program in the repository, and random ones, each also with one byte changed. More with `PROGRAMS`.
#[test]
fn agrees_with_the_one_in_rust() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut texts = vec![];
    for dir in ["examples", "examples/loops", "tests/run", "tests/negative", "research/models/frontend"] {
        let paths = std::fs::read_dir(root.join(dir)).unwrap().map(|entry| entry.unwrap().path());
        let mut paths: Vec<_> = paths.filter(|p| p.extension().is_some_and(|e| e == "troth")).collect();
        paths.sort();
        texts.extend(paths.iter().map(|p| std::fs::read_to_string(p).unwrap()));
    }
    let programs: u64 = std::env::var("PROGRAMS").map_or(100, |n| n.parse().unwrap());
    texts.extend((0..programs).map(|seed| troth::r#gen::generate(seed).0));
    let exe = std::env::temp_dir().join(format!("troth-lexer-{}", std::process::id()));
    let c = troth::compile(&std::fs::read_to_string(root.join("examples/lexer.troth")).unwrap()).unwrap();
    let entry = native::entry(&c.program).unwrap().unwrap();
    native::build(&c, entry, &Checker::find().unwrap(), &exe).unwrap();

    let (mut tokens, mut errors) = (0, 0);
    for (i, text) in texts.iter().enumerate() {
        let mut changed = text.clone().into_bytes();
        let at = i * 7919 % changed.len();
        changed[at] = b" \"#$=>/.|&~0a_\\"[i % 15];
        for text in [Some(text.clone()), String::from_utf8(changed).ok()].into_iter().flatten() {
            let Some(want) = rust(&text) else { continue };
            assert_eq!(troth(&exe, &text), want, "{text}");
            match want {
                Ok(_) => tokens += 1,
                Err(_) => errors += 1,
            }
        }
    }
    std::fs::remove_file(&exe).unwrap();
    println!("{tokens} texts with the same tokens, and {errors} with an error at the same place");
    assert!(tokens > 500 && errors > 100);
}
