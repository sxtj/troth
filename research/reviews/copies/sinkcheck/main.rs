//! Runs core before and after `sink.rs`, without `rustc`: all small function bodies, then random larger ones.
//!
//!     cargo run --release -- exact N        all bodies of N statements from a small set, on three arrays
//!     cargo run --release -- random FIRST COUNT
//!     cargo run --release -- print         a core program from standard input, as `troth build` prints it: after `unread.rs` and `sink.rs`
//!
//! From the repository, with this folder at research/reviews/copies/sinkcheck. The evaluator is written from Semantics.lean. A body
//! starts with any arrays in its variables, not with empty ones, which is more than a function can do. Compared are how it ends, the results of a
//! `ret`, which are all variables, and at the end of the body all variables. It also checks that no statement is lost, made twice or gets another label or place in
//! the tree, except assignments `x = y` of arrays, and that nothing but these moves.

/// What `sink.rs` needs from `native.rs`, word for word.
mod native {
    use troth_core::sexpr::Sexpr;
    use troth_core::{Ty, Var};
    type Read<T> = Result<T, String>;
    pub(crate) fn declared(s: &Sexpr) -> Read<Vec<(Var, Ty)>> {
        let one = |v: &Sexpr| match v.list()? {
            [x, ty] => Ok((x.num()?, Ty::read(ty)?)),
            _ => Err(format!("bad variable {v}")),
        };
        s.node()?.1.iter().map(one).collect()
    }
}
#[path = "../../../../crates/troth/src/sink.rs"]
mod sink;
#[path = "../../../../crates/troth/src/unread.rs"]
mod unread;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use troth_core::sexpr::{self, Sexpr};

// Arrays are 1 to N, integers 10 to 12, `ROUNDS` counts rounds of all loops.
const ARRAYS: usize = 4;
type Arr = [u32; 2];

#[derive(Clone, PartialEq, Eq, Debug)]
struct State {
    a: [Arr; ARRAYS + 1],
    n: [u32; 3],
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum End {
    Falls(State),
    Returns(Vec<Vec<u32>>),
    Fault(&'static str),
    Long,
}

/// A statement that is quick to run.
enum S {
    Skip,
    Seq(Vec<S>),
    Move(usize, usize),
    Num(usize, E),
    Store(usize, E, E),
    Fill(usize, E),
    Assert(B),
    Call(Vec<usize>, usize, Vec<usize>),
    Ret(Vec<usize>),
    Ite(B, Box<S>, Box<S>),
    While(B, Box<S>),
}
enum E {
    N(u32),
    V(usize),
    Idx(usize, Box<E>),
    Add(Box<E>, Box<E>),
}
enum B {
    Eq(E, E),
    Lt(E, E),
    And(Box<B>, Box<B>),
}

fn e(s: &Sexpr) -> E {
    match s.node() {
        Err(_) => E::N(s.num().unwrap()),
        Ok(("var", [x])) => E::V(x.num::<usize>().unwrap() - 10),
        Ok(("idx", [a, i])) => E::Idx(var(a), Box::new(e(i))),
        Ok(("add", [_, _, a, b])) => E::Add(Box::new(e(a)), Box::new(e(b))),
        _ => panic!("{s}"),
    }
}
fn var(s: &Sexpr) -> usize {
    match s.node() {
        Ok(("var", [x])) => x.num().unwrap(),
        _ => panic!("{s}"),
    }
}
fn b(s: &Sexpr) -> B {
    match s.node().unwrap() {
        ("eq", [x, y]) => B::Eq(e(x), e(y)),
        ("lt", [x, y]) => B::Lt(e(x), e(y)),
        ("and", [x, y]) => B::And(Box::new(b(x)), Box::new(b(y))),
        _ => panic!("{s}"),
    }
}
fn read(s: &Sexpr) -> S {
    match s.node().unwrap() {
        ("skip", []) | ("prove", _) => S::Skip,
        ("seq", [s, t]) => {
            let mut out = vec![];
            for s in [s, t] {
                match read(s) {
                    S::Skip => {}
                    S::Seq(more) => out.extend(more),
                    s => out.push(s),
                }
            }
            S::Seq(out)
        }
        ("assign", [_, x, y]) => {
            let x: usize = x.num().unwrap();
            if x < 10 { S::Move(x, var(y)) } else { S::Num(x - 10, e(y)) }
        }
        ("store", [_, a, i, v]) => S::Store(a.num().unwrap(), e(i), e(v)),
        ("fill", [_, a, v, _]) => S::Fill(a.num().unwrap(), e(v)),
        ("assert", [_, c]) => S::Assert(b(c)),
        ("call", [_, xs, f, es]) => S::Call(
            xs.list().unwrap().iter().map(|x| x.num().unwrap()).collect(),
            f.num().unwrap(),
            es.list().unwrap().iter().map(var).collect(),
        ),
        ("ret", [_, es]) => S::Ret(es.list().unwrap().iter().map(var).collect()),
        ("ite", [_, c, s, t]) => S::Ite(b(c), Box::new(read(s)), Box::new(read(t))),
        ("while", [_, c, _, .., s]) => S::While(b(c), Box::new(read(s))),
        _ => panic!("{s}"),
    }
}

fn num(x: &E, s: &State) -> Result<u32, End> {
    Ok(match x {
        E::N(n) => *n,
        E::V(x) => s.n[*x],
        E::Idx(a, i) => *s.a[*a].get(num(i, s)? as usize).ok_or(End::Fault("bounds"))?,
        E::Add(x, y) => num(x, s)?.wrapping_add(num(y, s)?),
    })
}
fn cond(x: &B, s: &State) -> Result<bool, End> {
    Ok(match x {
        B::Eq(x, y) => num(x, s)? == num(y, s)?,
        B::Lt(x, y) => num(x, s)? < num(y, s)?,
        B::And(x, y) => cond(x, s)? && cond(y, s)?,
    })
}
fn get(xs: &[usize], s: &State) -> Vec<Vec<u32>> {
    xs.iter().map(|x| if *x < 10 { s.a[*x].to_vec() } else { vec![s.n[*x - 10]] }).collect()
}
fn run(t: &S, s: &mut State, rounds: &mut u32) -> Result<(), End> {
    match t {
        S::Skip => {}
        S::Seq(all) => all.iter().try_for_each(|t| run(t, s, rounds))?,
        S::Move(x, y) => s.a[*x] = s.a[*y],
        S::Num(x, v) => s.n[*x] = num(v, s)?,
        S::Store(a, i, v) => {
            let (i, v) = (num(i, s)?, num(v, s)?);
            *s.a[*a].get_mut(i as usize).ok_or(End::Fault("bounds"))? = v;
        }
        S::Fill(a, v) => s.a[*a] = [num(v, s)?; 2],
        S::Assert(c) => {
            if !cond(c, s)? {
                return Err(End::Fault("assert"));
            }
        }
        S::Call(xs, f, es) => {
            let all = get(es, s);
            // Each function mixes its arguments, so that each result shows all of them and their order.
            let mix = all.iter().flatten().fold(*f as u32 + 7, |h, n| h.wrapping_mul(1_000_003) ^ n);
            for (i, x) in xs.iter().enumerate() {
                let n = mix.wrapping_mul(2 * i as u32 + 3) >> 3;
                if *x < 10 { s.a[*x] = [n, n ^ 5] } else { s.n[*x - 10] = n }
            }
        }
        S::Ret(es) => return Err(End::Returns(get(es, s))),
        S::Ite(c, x, y) => run(if cond(c, s)? { x } else { y }, s, rounds)?,
        S::While(c, body) => {
            while cond(c, s)? {
                if *rounds == 0 {
                    return Err(End::Long);
                }
                *rounds -= 1;
                run(body, s, rounds)?;
            }
        }
    }
    Ok(())
}
fn outcome(t: &S, start: &State) -> End {
    let (mut s, mut rounds) = (start.clone(), 40);
    run(t, &mut s, &mut rounds).err().unwrap_or(End::Falls(s))
}

/// The statements with their place in the tree, without moves of arrays: (path of blocks, label, kind and target).
fn shape(s: &Sexpr, path: &str, out: &mut Vec<String>, moves: &mut Vec<String>) {
    match s.node().unwrap() {
        ("seq", [a, b]) => {
            shape(a, path, out, moves);
            shape(b, path, out, moves);
        }
        ("skip", _) => {}
        ("ite", [l, _, a, b]) => {
            out.push(format!("{path} ite {l}"));
            shape(a, &format!("{path}/{l}t"), out, moves);
            shape(b, &format!("{path}/{l}e"), out, moves);
        }
        ("while", [l, .., b]) => {
            out.push(format!("{path} while {l}"));
            shape(b, &format!("{path}/{l}w"), out, moves);
        }
        // Without what it reads, which can be `y` where it was `x`. A wrong one shows in the values.
        ("assign", [l, x, _]) if x.num::<usize>().unwrap() < 10 => moves.push(format!("{path} {l} {x}")),
        (kind @ ("assign" | "store" | "fill" | "call"), [l, x, ..]) => out.push(format!("{path} {kind} {l} {x}")),
        // These read `y` where they read `x` before.
        (kind @ ("ret" | "prove" | "assert"), [l, _]) => out.push(format!("{path} {kind} {l}")),
        (kind, rest) => out.push(format!("{path} {kind} {rest:?}")),
    }
}

/// The simple statements in order, to see whether anything changed.
fn flat(s: &Sexpr, out: &mut Vec<String>) {
    match s.node().unwrap() {
        ("seq", parts) => parts.iter().for_each(|s| flat(s, out)),
        ("skip", _) => {}
        ("ite", [_, _, a, b]) => {
            out.push("if".into());
            flat(a, out);
            out.push("else".into());
            flat(b, out);
        }
        ("while", [.., b]) => {
            out.push("while".into());
            flat(b, out);
        }
        _ => out.push(s.to_string()),
    }
}

/// `body` as the body of a function whose locals are these arrays and integers.
fn sunk(body: Sexpr) -> Sexpr {
    let atom = |a: &str| Sexpr::Atom(a.into());
    let mut locals = String::from("(locals");
    (1..=ARRAYS).for_each(|x| locals += &format!(" ({x} (arr 0 9))"));
    (10..13).for_each(|x| locals += &format!(" ({x} (int 0 9))"));
    let locals = sexpr::parse(&(locals + ")")).unwrap().remove(0);
    let list = |k: &str| Sexpr::List(vec![atom(k)]);
    let f = Sexpr::List(vec![
        atom("fn"), atom("f"), list("params"), locals, list("rets"), atom("true"), atom("true"), body,
    ]);
    let mut program = Sexpr::List(vec![atom("program"), f]);
    sink::sink(&mut program);
    let Sexpr::List(mut fns) = program else { unreachable!() };
    let Sexpr::List(mut parts) = fns.pop().unwrap() else { unreachable!() };
    parts.pop().unwrap()
}

#[derive(Default)]
struct Counts {
    bodies: usize,
    changed: usize,
    runs: usize,
    dropped: usize,
    wrong: usize,
    ends: BTreeMap<String, usize>,
}

fn check(body: Sexpr, starts: &[State], counts: &mut Counts) {
    let old = read(&body);
    let mut was = (vec![], vec![]);
    shape(&body, "", &mut was.0, &mut was.1);
    let (text, before) = (body.to_string(), body.clone());
    let after = sunk(body);
    let after_text = after.to_string();
    let mut is = (vec![], vec![]);
    shape(&after, "", &mut is.0, &mut is.1);
    counts.bodies += 1;
    let (mut one, mut two) = (vec![], vec![]);
    flat(&before, &mut one);
    flat(&after, &mut two);
    counts.changed += (one != two) as usize;
    let mut fail = |what: &str| {
        counts.wrong += 1;
        if counts.wrong <= 5 {
            println!("WRONG ({what})\n  {text}\n  {after_text}");
        }
    };
    if was.0 != is.0 {
        fail("other statements changed");
    }
    // Moves stay in their block, and each is there once at most.
    let mut left: HashMap<&String, usize> = HashMap::new();
    was.1.iter().for_each(|m| *left.entry(m).or_default() += 1);
    for m in &is.1 {
        match left.get_mut(m) {
            Some(n) if *n > 0 => *n -= 1,
            _ => fail("a move from nowhere"),
        }
    }
    counts.dropped += was.1.len() - is.1.len().min(was.1.len());
    let new = read(&after);
    for start in starts {
        let (x, y) = (outcome(&old, start), outcome(&new, start));
        counts.runs += 1;
        let kind = match &x {
            End::Falls(_) => "falls through",
            End::Returns(_) => "returns",
            End::Fault(f) => f,
            End::Long => "long",
        };
        *counts.ends.entry(kind.into()).or_default() += 1;
        if x != y {
            fail(&format!("{start:?}: {x:?} and then {y:?}"));
        }
    }
}

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 16) as usize % n
    }
    fn array(&mut self) -> usize {
        1 + self.below(ARRAYS)
    }
    fn int(&mut self) -> usize {
        10 + self.below(3)
    }
    fn num(&mut self, d: usize) -> String {
        match self.below(if d == 0 { 5 } else { 7 }) {
            0 => format!("{}", self.below(4)),
            1 => format!("(var {})", self.int()),
            2..5 => format!("(idx (var {}) {})", self.array(), if self.below(40) == 0 { 2 } else { self.below(2) }),
            5 => format!("(idx (var {}) {})", self.array(), self.below(2)),
            _ => format!("(add 0 9 {} {})", self.num(d - 1), self.num(d - 1)),
        }
    }
    fn cond(&mut self) -> String {
        match self.below(4) {
            0 => format!("(and {} {})", self.cond(), self.cond()),
            1 => format!("(eq {} {})", self.num(0), self.num(0)),
            _ => format!("(lt {} {})", self.num(1), self.num(1)),
        }
    }
    fn stmt(&mut self, d: usize, l: &mut usize, moves: usize) -> String {
        *l += 1;
        let me = *l;
        let few = |r: &mut Random| r.below(100) < moves;
        if few(self) {
            return format!("(assign {me} {} (var {}))", self.array(), self.array());
        }
        match self.below(if d == 0 { 14 } else { 20 }) {
            0..3 => format!("(store {me} {} {} {})", self.array(), self.below(2), self.num(1)),
            3 => format!("(fill {me} {} {} 2)", self.array(), self.num(1)),
            4..6 => format!("(assign {me} {} {})", self.int(), self.num(1)),
            6..10 => {
                let xs: BTreeSet<usize> =
                    (0..self.below(4)).map(|_| if self.below(4) == 0 { self.int() } else { self.array() }).collect();
                let xs: Vec<_> = xs.iter().map(|x| x.to_string()).collect();
                let es: Vec<_> = (0..self.below(4)).map(|_| format!("(var {})", self.array())).collect();
                format!("(call {me} ({}) {} ({}))", xs.join(" "), self.below(3), es.join(" "))
            }
            10 => format!("(prove {me} (eq (var {}) (var {})))", self.array(), self.array()),
            11 => format!("(assert {me} {})", self.cond()),
            12 if self.below(3) == 0 => {
                let some = 1 + self.below(3);
                let es: Vec<_> = (0..some).map(|_| format!("(var {})", self.array())).collect();
                format!("(ret {me} ({}))", es.join(" "))
            }
            12 | 13 => "(skip)".into(),
            14..18 => {
                let c = self.cond();
                format!("(ite {me} {c} {} {})", self.block(d - 1, l, moves), self.block(d - 1, l, moves))
            }
            _ => {
                // Most of these end.
                let (c, i) = (self.cond(), self.int());
                let step = format!("(assign {me} {i} (add 0 9 1 (var {i})))");
                let body = self.block(d - 1, l, moves);
                let body = if self.below(2) == 0 { format!("(seq {body} {step})") } else { body };
                format!("(while {me} {c} (eq (var {}) 0) {body})", self.array())
            }
        }
    }
    fn block(&mut self, d: usize, l: &mut usize, moves: usize) -> String {
        let mut s = self.stmt(d, l, moves);
        for _ in 0..self.below(if d == 0 { 5 } else { 7 }) {
            // As the lowering nests them: any way.
            s = format!("(seq {s} {})", self.stmt(d, l, moves));
            if self.below(4) == 0 {
                s = format!("(seq {} {s})", self.stmt(d, l, moves));
            }
        }
        s
    }
}

fn starts() -> Vec<State> {
    let one = |k: u32| State {
        a: std::array::from_fn(|i| [(i as u32 * 7 + k) % 5, (i as u32 * 3 + k) % 4]),
        n: [k % 3, k % 2, 1],
    };
    let mut all: Vec<_> = [0, 1, 4].map(one).into();
    all.push(State { a: std::array::from_fn(|i| [i as u32 * 100 + 1, i as u32 * 100 + 2]), n: [3, 1000, 0] });
    all.push(State { a: [[2, 1]; ARRAYS + 1], n: [0, 2, 1] });
    all
}

/// All single statements on arrays 1 to 3, where `@` is for the label. `size` statements are inside of each compound one.
fn all(size: usize, memo: &mut HashMap<usize, Vec<String>>) -> Vec<String> {
    if let Some(found) = memo.get(&size) {
        return found.clone();
    }
    let mut out = vec![];
    if size == 1 {
        for x in 1..=3 {
            out.push(format!("(fill @ {x} 6 2)"));
            for y in 1..=3 {
                if x != y {
                    out.push(format!("(assign @ {x} (var {y}))"));
                }
                out.push(format!("(store @ {x} 0 (add 0 9 (idx (var {y}) 0) 8))"));
                out.push(format!("(call @ ({x}) 1 ((var {y})))"));
            }
            out.push(format!("(call @ ({x} {}) 2 ((var {}) (var {x})))", x % 3 + 1, x % 3 + 1));
            out.push(format!("(assign @ 10 (idx (var {x}) 0))"));
            out.push(format!("(ret @ ((var {x})))"));
        }
    } else {
        // A compound statement counts as one.
        let inner = blocks(size - 1, memo);
        for body in &inner {
            for x in 1..=3 {
                out.push(format!("(ite @ (lt (idx (var {x}) 0) 3) {body} (skip))"));
                out.push(format!("(while @ (lt (idx (var {x}) 0) 3) true {body})"));
            }
            out.push(format!("(ite @ (lt (var 11) 1) {body} (skip))"));
            out.push(format!("(while @ (lt (var 11) 3) true (seq {body} (assign @ 11 (add 0 9 1 (var 11)))))"));
        }
        for left in 1..size - 1 {
            for s in blocks(left, memo) {
                for t in blocks(size - 1 - left, memo) {
                    out.push(format!("(ite @ (lt (var 11) 1) {s} {t})"));
                }
            }
        }
    }
    memo.insert(size, out.clone());
    out
}
fn blocks(size: usize, memo: &mut HashMap<usize, Vec<String>>) -> Vec<String> {
    let mut out = all(size, memo);
    for first in 1..size {
        let rest = blocks(size - first, memo);
        for s in all(first, memo) {
            out.extend(rest.iter().map(|t| format!("(seq {s} {t})")));
        }
    }
    out
}

fn labelled(s: &str) -> Sexpr {
    let (mut out, mut n) = (String::new(), 0);
    for (i, part) in s.split('@').enumerate() {
        if i > 0 {
            n += 1;
            out += &n.to_string();
        }
        out += part;
    }
    sexpr::parse(&out).unwrap().remove(0)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "print" {
        let mut text = String::new();
        std::io::Read::read_to_string(&mut std::io::stdin(), &mut text).unwrap();
        let mut program = sexpr::parse(&text).unwrap().remove(0);
        unread::leave_out(&mut program);
        sink::sink(&mut program);
        println!("{program}");
        return;
    }
    let number = |i: usize| args[i].parse::<usize>().unwrap();
    let starts = starts();
    let mut counts = Counts::default();
    if args[1] == "exact" {
        let mut memo = HashMap::new();
        for size in 1..=number(2) {
            // The last level isn't kept, it is large.
            let first = |s: &String, counts: &mut Counts| check(labelled(s), &starts, counts);
            all(size, &mut memo).iter().for_each(|s| first(s, &mut counts));
            for n in 1..size {
                let rest = blocks(size - n, &mut memo);
                for s in all(n, &mut memo) {
                    rest.iter().for_each(|t| first(&format!("(seq {s} {t})"), &mut counts));
                }
            }
        }
    } else {
        for seed in number(2)..number(2) + number(3) {
            let mut r = Random(seed as u64);
            let (d, moves) = (r.below(4), [20, 40, 60][r.below(3)]);
            let body = r.block(d, &mut 0, moves);
            check(sexpr::parse(&body).unwrap().remove(0), &starts, &mut counts);
        }
    }
    println!(
        "{} bodies, {} changed, {} moves dropped, {} runs {:?}, {} WRONG",
        counts.bodies, counts.changed, counts.dropped, counts.runs, counts.ends, counts.wrong
    );
    std::process::exit((counts.wrong > 0) as i32);
}
