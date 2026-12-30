//! EXPERIMENT. Compares the lexer in Troth with the one in Rust: `frontend-compare LEXER SEEDS FILE..`, where LEXER is what
//! `troth build lexer.troth LEXER` made. Takes the files, random programs for so many seeds, and each of them with one byte changed.

use std::process::Command;
use troth::lexer::{Tok, lex};

/// Kind, start and end of each token but blanks, or the position of the first character that starts none.
type Tokens = Result<Vec<(u64, u64, u64)>, u64>;

/// `None` if the text has an error that the lexer in Troth doesn't know.
fn rust(src: &str) -> Option<Tokens> {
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
        Tok::Eof => 0,
    };
    let toks = toks.iter().filter(|t| t.0 != Tok::Eof);
    Some(Ok(toks.map(|(t, s)| (kind(t), s.start as u64, s.end as u64)).collect()))
}

fn troth(lexer: &str, src: &str) -> Tokens {
    let out = Command::new(lexer).arg(format!("{:?}", src.as_bytes()).replace(' ', "")).output().expect("can't run the lexer");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let numbers = |s: &str| -> Vec<u64> { s.split(|c: char| !c.is_ascii_digit()).filter_map(|n| n.parse().ok()).collect() };
    if let Some(at) = text.strip_prefix("Lexed::Unexpected") {
        return Err(numbers(at)[0]);
    }
    let parts: Vec<Vec<u64>> = text.split(']').map(numbers).collect();
    let count = parts[3][0] as usize;
    let all = (0..count).map(|i| (parts[0][i], parts[1][i], parts[2][i]));
    Ok(all.filter(|t| t.0 > 2).collect())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut texts: Vec<(String, String)> =
        args[2..].iter().filter_map(|f| Some((f.clone(), std::fs::read_to_string(f).ok()?))).collect();
    texts.extend((0..args[1].parse().unwrap()).map(|seed| (format!("seed {seed}"), troth::r#gen::generate(seed).0)));
    let (mut same, mut errors, mut skipped, mut different) = (0, 0, 0, 0);
    for (i, (name, text)) in texts.iter().enumerate() {
        let mut changed = text.clone().into_bytes();
        let at = i * 7919 % changed.len().max(1);
        if at < changed.len() {
            changed[at] = b" \"#$=>/.|&~0a_\\"[i % 15];
        }
        for text in [Some(text.clone()), String::from_utf8(changed).ok()].into_iter().flatten() {
            match rust(&text) {
                None => skipped += 1,
                Some(want) if want == troth(&args[0], &text) => (same, errors) = (same + 1, errors + want.is_err() as u32),
                Some(_) => {
                    different += 1;
                    println!("different: {name}");
                }
            }
        }
    }
    println!("{same} the same, {errors} of them errors, {different} different, {skipped} with errors that aren't compared");
}
