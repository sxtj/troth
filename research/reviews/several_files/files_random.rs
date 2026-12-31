//! Random cuts and foreign names, for programs in several files. Belongs into `crates/troth/tests/`.
//!
//! 1. Text that is cut anywhere, also in the middle of a word or a comment: the files parse exactly if each one parses alone, and the first
//!    error is the one that the file has alone.
//! 2. A file that defines a name that another file uses for something else, such as a variable: that is an error, or nothing changes.
//!
//! With `TROTH_DUMP=DIRECTORY`, writes the generated programs there for `cut.py`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use troth::diag::{Diag, Sources, Span};
use troth::lexer::{Tok, lex};
use troth::{compile, compile_files, parser};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

fn programs(dirs: &[&str], generated: u64) -> Vec<String> {
    let top = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<PathBuf> = vec![];
    for dir in dirs {
        paths.extend(std::fs::read_dir(top.join(dir)).unwrap().map(|e| e.unwrap().path()));
    }
    paths.retain(|p| p.extension().is_some_and(|e| e == "troth"));
    paths.sort();
    let texts = paths.into_iter().map(|p| std::fs::read_to_string(p).unwrap());
    texts.chain((0..generated).map(|seed| troth::r#gen::generate(seed).0)).collect()
}

fn sources(texts: &[&str]) -> Sources {
    Sources::new(texts.iter().enumerate().map(|(i, t)| (i.to_string(), t.to_string())).collect())
}

#[test]
fn cut_anywhere() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let (mut cuts, mut parsed, mut joined) = (0, 0, 0);
    for src in programs(&["tests/run", "tests/negative", "examples", "examples/loops"], 300) {
        let rounds = if src.len() > 20_000 { 10 } else { 40 };
        let items: Vec<usize> =
            parser::parse(&src).map_or(vec![], |f| f.items.iter().map(|s| s.start).collect());
        for round in 0..rounds {
            // Every second time only between two items, if there are any.
            let mut place = || match items.len() {
                n if n > 0 && round % 2 == 0 => items[rng.below(n)],
                _ => rng.below(src.len() + 1),
            };
            let count = 1 + round / 2 % 4;
            let mut at: Vec<usize> = (0..count).map(|_| place()).collect();
            at.iter_mut().for_each(|p| {
                while !src.is_char_boundary(*p) {
                    *p -= 1;
                }
            });
            at.extend([0, src.len()]);
            at.sort();
            let texts: Vec<&str> = at.windows(2).map(|w| &src[w[0]..w[1]]).collect();
            let all = sources(&texts);
            let alone: Vec<_> = texts.iter().map(|t| parser::parse(t)).collect();
            cuts += 1;
            match (parser::parse_files(&all), alone.iter().position(|r| r.is_err())) {
                (Ok(file), None) => {
                    parsed += 1;
                    let items: usize = alone.iter().map(|r| r.as_ref().unwrap().items.len()).sum();
                    assert_eq!(file.items.len(), items);
                }
                (Err(d), Some(k)) => {
                    joined += parser::parse(&src).is_ok() as usize;
                    let (name, text, span) = all.at(d.span);
                    assert_eq!((name, text), (&k.to_string()[..], texts[k]));
                    assert_eq!(Diag { span, ..d.clone() }, *alone[k].as_ref().err().unwrap());
                }
                (all, one) => panic!("{} {one:?}: {texts:?}", all.is_ok()),
            }
        }
    }
    println!("{cuts} cuts, {parsed} parsed, {joined} are errors though the text in one piece is none");
    assert!(cuts > 20_000 && parsed > 5000 && joined > 10_000);
}

#[test]
fn foreign_names() {
    let (mut tried, mut refused, mut same) = (0, 0, 0);
    for src in programs(&["tests/run", "examples"], 150) {
        let whole = compile(&src).ok().unwrap();
        let words: BTreeSet<String> = lex(&src)
            .unwrap()
            .into_iter()
            .filter_map(|(t, _)| if let Tok::Name(n) = t { Some(n) } else { None })
            .collect();
        for w in words {
            for (extra, is_fn) in [
                (format!("const {w}: u8 = 1;"), false),
                (format!("struct {w} {{ q: u8 }}"), false),
                (format!("enum {w} {{ Q }}"), false),
                (format!("spec fn {w}() -> bool {{ true }}"), false),
                (format!("fn {w}() {{ }}"), true),
            ] {
                for first in [false, true] {
                    if first && is_fn {
                        // All functions get another number.
                        continue;
                    }
                    tried += 1;
                    let texts: [&str; 2] = if first { [&extra, &src] } else { [&src, &extra] };
                    let all = sources(&texts);
                    match compile_files(&all) {
                        Err(diags) => {
                            refused += 1;
                            for d in diags {
                                let (_, text, span) = all.at(d.span);
                                assert_eq!(&text[span.start..span.end], w, "{d:?}");
                            }
                        }
                        Ok(c) => {
                            same += 1;
                            let n = whole.tree.len();
                            assert!(
                                c.tree[..n] == whole.tree && c.names[..n] == whole.names,
                                "{extra}\n{src}"
                            );
                            assert_eq!(c.tree.len(), n + is_fn as usize);
                            let moved = if first { extra.len() + 1 } else { 0 };
                            for (a, b) in c.spans.iter().zip(&whole.spans) {
                                assert_eq!(*a, Span { start: b.start + moved, end: b.end + moved });
                            }
                        }
                    }
                }
            }
        }
    }
    println!("{tried} foreign names, {refused} refused, {same} change nothing");
    assert!(refused > 1000 && same > 1000);
}

#[test]
fn dump() {
    let Some(dir) = std::env::var_os("TROTH_DUMP") else { return };
    for seed in 0..400u64 {
        std::fs::write(Path::new(&dir).join(format!("gen{seed}.troth")), troth::r#gen::generate(seed).0)
            .unwrap();
    }
}
