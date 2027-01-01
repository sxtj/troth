//! Changes the lines of a real cache at random, in ways that keep most of them readable, and proves programs with it. What is proved without
//! a cache has to be proved with it. What isn't, and now is, gets printed.
//!
//!     fuzz SECONDS SEED FILE PROGRAM..     FILE is for the cache. Each program is also tried with one operator changed

use std::collections::BTreeMap;
use std::time::{Duration, Instant};
use troth::cache::Cache;
use troth::checker::Checker;
use troth::verify::prove_again;

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % n.max(1)
    }
    fn pick<'a, T>(&mut self, all: &'a [T]) -> &'a T {
        &all[self.below(all.len())]
    }
}

/// Where the list that starts at `i` ends.
fn end(text: &str, i: usize) -> usize {
    let mut depth = 0;
    for (j, c) in text[i..].char_indices() {
        depth += (c == '(') as i32 - (c == ')') as i32;
        if depth == 0 {
            return i + j + 1;
        }
    }
    text.len()
}

fn part(text: &str, r: &mut Random) -> Option<(usize, usize)> {
    let starts: Vec<usize> = text.match_indices('(').map(|(i, _)| i).collect();
    (!starts.is_empty()).then(|| *r.pick(&starts)).map(|i| (i, end(text, i)))
}

/// Changes one number in the text.
fn number(text: &str, r: &mut Random) -> String {
    let digits = |c: char| c.is_ascii_digit();
    let starts: Vec<usize> = text.match_indices(digits).map(|(i, _)| i).filter(|i| *i == 0 || !text[..*i].ends_with(digits)).collect();
    if starts.is_empty() {
        return text.into();
    }
    let i = *r.pick(&starts);
    let n = text[i..].find(|c| !digits(c)).map_or(text.len(), |n| i + n);
    let old: u128 = text[i..n].parse().unwrap_or(0);
    let new = match r.below(6) {
        0 => old + 1,
        1 => old.saturating_sub(1),
        2 => 0,
        3 => u32::MAX as u128,
        4 => i128::MAX as u128,
        _ => r.below(200) as u128,
    };
    format!("{}{new}{}", &text[..i], &text[n..])
}

fn change(lines: &mut Vec<String>, r: &mut Random) {
    const HEADS: [&str; 34] = [
        "lin", "contra", "expand", "cases", "split", "inst", "skolem", "elem", "lem", "selupd", "div", "congsel", "congarr", "mulmono",
        "mulcong", "aeqrefl", "divvar", "selout", "aeqtrans", "aeqext", "permeq", "permtrans", "permlen", "permswap", "permindex", "cols",
        "var", "bvar", "add", "mul", "le", "eq", "all", "not",
    ];
    let (i, j) = (r.below(lines.len()), r.below(lines.len()));
    let split = |l: &str| l.rsplit_once(';').map_or((l.to_string(), String::new()), |(a, b)| (a.into(), b.into()));
    let ((head, cert), (other_head, other_cert)) = (split(&lines[i]), split(&lines[j]));
    let mut facts: Vec<String> = head.split(';').map(String::from).collect();
    lines[i] = match r.below(12) {
        0 => format!("{head};{other_cert}"),
        1 => format!("{};{cert}", number(&head, r)),
        2 | 3 => format!("{head};{}", number(&cert, r)),
        4 | 5 => match (part(&cert, r), part(&other_cert, r)) {
            (Some((a, b)), Some((c, d))) => format!("{head};{}{}{}", &cert[..a], &other_cert[c..d], &cert[b..]),
            _ => return,
        },
        6 => match part(&cert, r) {
            Some((a, _)) => {
                let rest = &cert[a + 1..];
                let n = rest.find([' ', ')']).unwrap_or(0);
                format!("{head};{}({}{}", &cert[..a], r.pick(&HEADS), &rest[n..])
            }
            None => return,
        },
        7 if facts.len() > 2 => {
            let k = 2 + r.below(facts.len() - 2);
            facts.remove(k);
            format!("{};{cert}", facts.join(";"))
        }
        8 if facts.len() > 3 => {
            let (a, b) = (2 + r.below(facts.len() - 2), 2 + r.below(facts.len() - 2));
            facts.swap(a, b);
            format!("{};{cert}", facts.join(";"))
        }
        9 => {
            let more: Vec<&str> = other_head.split(';').skip(2).collect();
            if more.is_empty() {
                return;
            }
            format!("{head};{};{cert}", r.pick(&more))
        }
        // A `split` with a wrong or a right claim, or a useless step, around it.
        10 => format!("{head};(split (le {} {}) {cert} {cert})", r.below(3), r.below(3)),
        _ => format!("{head};(lem (div (var {}) {}) {cert})", r.below(20), r.below(5)),
    };
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let end = Instant::now() + Duration::from_secs(args[0].parse().unwrap());
    let mut r = Random(args[1].parse().unwrap());
    let checker = Checker::find().unwrap();
    let mut programs = vec![];
    for file in &args[3..] {
        let src = std::fs::read_to_string(file).unwrap();
        let mut versions = vec![src.clone()];
        for (from, to) in [(" <= ", " < "), (" < ", " <= "), (" + 1", " + 2"), (" == ", " != "), (" - 1", " - 2"), (" > ", " >= ")] {
            let all: Vec<usize> = src.match_indices(from).map(|(i, _)| i).collect();
            versions.extend(all.iter().map(|i| format!("{}{to}{}", &src[..*i], &src[i + from.len()..])));
        }
        for text in versions {
            let Ok(c) = troth::compile(&text) else { continue };
            let mut cache = Cache::default();
            let start = Instant::now();
            let Ok(report) = prove_again(&c.tree, &checker, &Default::default(), &mut cache) else { continue };
            if start.elapsed() < Duration::from_millis(60) {
                programs.push((file, c, report.accepted));
            }
        }
    }
    let right = programs.iter().filter(|p| p.2).count();
    println!("{right} programs that are proved, {} that aren't", programs.len() - right);
    let path = std::path::PathBuf::from(&args[2]);
    _ = std::fs::remove_file(&path);
    // What is known about the right programs.
    for (_, c, accepted) in &programs {
        if *accepted {
            prove_again(&c.tree, &checker, &Default::default(), &mut Cache::open(path.clone()).unwrap()).unwrap();
        }
    }
    let text = std::fs::read_to_string(&path).unwrap();
    let lines: Vec<String> = text.lines().skip(1).map(String::from).collect();
    let (mut runs, mut wrong, mut more, mut reused, mut all) = (BTreeMap::new(), 0, 0, 0, 0);
    while Instant::now() < end {
        let mut changed = lines.clone();
        for _ in 0..[lines.len() / 20, lines.len(), lines.len() * 4][r.below(3)] {
            change(&mut changed, &mut r);
        }
        let new = format!("troth cache 1\n{}\n", changed.join("\n"));
        for _ in 0..8 {
            std::fs::write(&path, &new).unwrap();
            let proved = r.below(2) == 0;
            let (file, c, accepted) = loop {
                let p = r.pick(&programs);
                if p.2 == proved {
                    break p;
                }
            };
            let report = prove_again(&c.tree, &checker, &Default::default(), &mut Cache::open(path.clone()).unwrap());
            let now = report.as_ref().is_ok_and(|r| r.accepted);
            *runs.entry((*accepted, now)).or_insert(0) += 1;
            if let Ok(r) = &report {
                (reused, all) = (reused + r.reused, all + r.obs.len());
            }
            if *accepted && !now {
                wrong += 1;
                std::fs::write(path.with_extension(format!("bad{wrong}")), &new).unwrap();
                println!("NOT PROVED ANY MORE: {file}: {:?}", report.map(|r| r.accepted));
            } else if !accepted && now {
                more += 1;
                println!("proved only with the cache: {file}");
            }
        }
    }
    println!("(proved without, proved with): runs {runs:?}; {reused} of {all} certificates from the cache; {wrong} lost, {more} more");
}
