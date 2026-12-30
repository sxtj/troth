//! Prints core programs as Rust and compiles them. Nothing here is proved, only tested: `tests/native.rs` compares native
//! programs with `trothck run`. All checks of core stay in the program.

use crate::Compiled;
use crate::checker::{Checker, Scratch};
use crate::diag::{Res, err};
use crate::limits;
use crate::step;
use crate::tree::halves;
use crate::types::{self, Program};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::fs::File;
use std::ops::Range;
use std::path::Path;
use std::process::Command;
use troth_core::sexpr::{self, Sexpr};
use troth_core::{Cmp, Int, MAX_LEN, Op, Ty, Var};

const RUNTIME: &str = include_str!("native_runtime.rs");

type Read<T> = Result<T, String>;

macro_rules! ints {
    ($($t:ident)*) => { [$((stringify!($t), $t::MIN as Int, $t::MAX as Int)),*] };
}

/// The first of these types that has room for all ranges.
fn first_with_room(types: &[(&'static str, Int, Int)], ranges: &[(Int, Int)]) -> Read<&'static str> {
    let fits = |t: &&(_, Int, Int)| ranges.iter().all(|(lo, hi)| t.1 <= *lo && *hi <= t.2);
    types.iter().find(fits).map(|t| t.0).ok_or(format!("no type for the ranges {ranges:?}"))
}

/// The type to compute in, see `Word` in the runtime.
fn word(ranges: &[(Int, Int)]) -> Read<&'static str> {
    first_with_room(&ints!(i64 u64 i128), ranges)
}

/// The type of the elements of an array.
fn item(lo: Int, hi: Int) -> Read<&'static str> {
    first_with_room(&ints!(u8 i8 u16 i16 u32 i32 u64 i64 i128), &[(lo, hi)])
}

fn rust_type(t: Ty) -> Read<String> {
    match t {
        Ty::Int(lo, hi) => Ok(word(&[(lo, hi)])?.into()),
        Ty::Arr(lo, hi) => Ok(format!("Arr<{}>", item(lo, hi)?)),
    }
}

/// An integer expression, the Rust type that it has, and the range that it is in.
struct Num {
    text: String,
    ty: &'static str,
    range: (Int, Int),
}

impl Num {
    /// In a type that has room for the range.
    fn to(&self, ty: &str) -> String {
        if self.ty == ty { self.text.clone() } else { format!("({} as {ty})", self.text) }
    }

    /// In the type for values from `lo` to `hi`, which have to include the range.
    fn within(&self, (lo, hi): (Int, Int), ty: &str) -> Read<String> {
        if self.range.0 < lo || hi < self.range.1 {
            return Err(format!("{:?} isn't in {lo}..={hi}", self.range));
        }
        Ok(self.to(ty))
    }
}

struct Fun<'a> {
    params: Vec<(Var, Ty)>,
    locals: Vec<(Var, Ty)>,
    rets: Vec<Ty>,
    body: &'a Sexpr,
    /// Arrays that are references to an argument, because the function only looks at them.
    refs: HashSet<Var>,
}

impl Fun<'_> {
    fn rust_type(&self, (x, ty): (Var, Ty)) -> Read<String> {
        match ty {
            Ty::Arr(lo, hi) if self.refs.contains(&x) => Ok(format!("&'a [{}]", item(lo, hi)?)),
            _ => rust_type(ty),
        }
    }
}

/// What a function does with its arrays.
#[derive(Default)]
struct Uses {
    /// Changed, made here or returned.
    owned: HashSet<Var>,
    /// `x = y`
    same: Vec<(Var, Var)>,
    /// An argument: the variable, the function, and which parameter.
    passed: Vec<(Var, usize, usize)>,
    calls: bool,
}

impl Uses {
    fn add(&mut self, s: &Sexpr) -> Read<()> {
        let var = |e: &Sexpr| match e.node() {
            Ok(("var", [x])) => x.num::<Var>().ok(),
            _ => None,
        };
        match s.node()? {
            ("assign", [_, x, e]) => self.same.extend(var(e).map(|y| x.num().map(|x| (x, y))).transpose()?),
            ("store" | "fill", [_, a, ..]) => _ = self.owned.insert(a.num()?),
            ("call", [_, xs, f, args]) => {
                self.calls = true;
                for x in xs.list()? {
                    self.owned.insert(x.num()?);
                }
                let f = f.num()?;
                self.passed
                    .extend(args.list()?.iter().enumerate().filter_map(|(i, e)| Some((var(e)?, f, i))));
            }
            ("ret", [_, es]) => self.owned.extend(es.list()?.iter().filter_map(var)),
            ("seq", [s, t]) | ("ite", [_, _, s, t]) => {
                self.add(s)?;
                self.add(t)?;
            }
            ("while", [.., body]) => self.add(body)?,
            _ => {}
        }
        Ok(())
    }
}

/// Finds `refs`: first all parameters with arrays, and then fewer until every function agrees with those that it calls.
/// `x = y` gives both the same type. A parameter that is changed in the end is owned from the start, so the caller can move
/// the array.
fn borrow(fns: &mut [Fun], uses: &mut [Uses]) {
    let arrays = |f: &Fun| f.params.iter().filter(|p| matches!(p.1, Ty::Arr(..))).map(|p| p.0).collect();
    fns.iter_mut().for_each(|f| f.refs = arrays(f));
    loop {
        let mut again = false;
        for i in 0..fns.len() {
            let u = &mut uses[i];
            let kept = |f: usize, i: usize| {
                fns.get(f).is_some_and(|f| f.params.get(i).is_some_and(|p| f.refs.contains(&p.0)))
            };
            u.owned.extend(u.passed.iter().filter(|(_, f, i)| !kept(*f, *i)).map(|p| p.0));
            spread(&u.same, &mut u.owned);
            let mut refs: HashSet<Var> = arrays(&fns[i]);
            refs.retain(|x| !u.owned.contains(x));
            spread(&u.same, &mut refs);
            again |= refs != fns[i].refs;
            fns[i].refs = refs;
        }
        if !again {
            return;
        }
    }
}

/// Adds what is equal to a variable of the set.
fn spread(same: &[(Var, Var)], set: &mut HashSet<Var>) {
    let mut len = usize::MAX;
    while len != set.len() {
        len = set.len();
        for (x, y) in same {
            if set.contains(x) || set.contains(y) {
                set.extend([x, y]);
            }
        }
    }
}

/// Prints one function. It goes through the statements from the last to the first, to know which arrays are still read
/// later. An array that isn't is moved and not copied, so changing it afterwards is cheap. If this went wrong,
/// `rustc` would refuse the program, because it doesn't allow to use a value after a move.
struct Printer<'a> {
    fns: &'a [Fun<'a>],
    this: &'a Fun<'a>,
    types: HashMap<Var, Ty>,
    live: HashSet<Var>,
}

impl Printer<'_> {
    fn var(&self, x: &Sexpr) -> Read<(Var, Ty)> {
        let x = x.num()?;
        self.types.get(&x).map(|t| (x, *t)).ok_or(format!("variable {x} isn't declared"))
    }

    /// An array that is only looked at, with the range of its elements.
    fn array(&mut self, x: &Sexpr) -> Read<(Var, (Int, Int))> {
        let (x, Ty::Arr(lo, hi)) = self.var(x)? else { return Err(format!("{x} isn't an array")) };
        self.live.insert(x);
        Ok((x, (lo, hi)))
    }

    fn array_exp(&mut self, e: &Sexpr) -> Read<(Var, (Int, Int))> {
        match e.node()? {
            ("var", [x]) => self.array(x),
            _ => Err(format!("{e} isn't an array")),
        }
    }

    fn num(&mut self, e: &Sexpr) -> Read<Num> {
        if let Sexpr::Atom(_) = e {
            let n: Int = e.num()?;
            let ty = word(&[(n, n)])?;
            return Ok(Num { text: format!("{n}{ty}"), ty, range: (n, n) });
        }
        Ok(match e.node()? {
            ("var", [x]) => match self.var(x)? {
                (x, Ty::Int(lo, hi)) => {
                    Num { text: format!("v{x}"), ty: word(&[(lo, hi)])?, range: (lo, hi) }
                }
                _ => return Err(format!("{e} isn't an integer")),
            },
            ("cast", [lo, hi, a]) => {
                let (a, range) = (self.num(a)?, (lo.num()?, hi.num()?));
                let ty = word(&[a.range, range])?;
                Num { text: format!("fit({}, {lo}, {hi})?", a.to(ty)), ty, range }
            }
            ("len", [a]) => {
                let (a, _) = self.array_exp(a)?;
                Num { text: format!("(v{a}.len() as i64)"), ty: "i64", range: (0, MAX_LEN) }
            }
            ("idx", [a, i]) => {
                let (i, (a, range)) = (self.num(i)?, self.array_exp(a)?);
                let ty = word(&[range])?;
                Num { text: format!("(v{a}.at({})? as {ty})", i.text), ty, range }
            }
            (op, [lo, hi, a, b]) if Op::ALL.iter().any(|o| o.1 == op) => {
                let op = if op == "mod" { "rem" } else { op };
                let (a, b, range) = (self.num(a)?, self.num(b)?, (lo.num()?, hi.num()?));
                let ty = word(&[a.range, b.range, range])?;
                Num { text: format!("{op}({}, {}, {lo}, {hi})?", a.to(ty), b.to(ty)), ty, range }
            }
            _ => return Err(format!("bad expression {e}")),
        })
    }

    fn cond(&mut self, b: &Sexpr) -> Read<String> {
        if let Sexpr::Atom(a) = b {
            return a.parse::<bool>().map(|b| b.to_string()).map_err(|_| format!("bad condition {b}"));
        }
        Ok(match b.node()? {
            ("var", _) => format!("({} != 0)", self.num(b)?.text),
            ("not", [a]) => format!("!{}", self.cond(a)?),
            ("and", [a, b]) => format!("({} && {})", self.cond(a)?, self.cond(b)?),
            ("or", [a, b]) => format!("({} || {})", self.cond(a)?, self.cond(b)?),
            (op, [a, b]) if Cmp::ALL.iter().any(|c| c.1 == op) => {
                let (a, b) = (self.num(a)?, self.num(b)?);
                let ty = word(&[a.range, b.range])?;
                let op = ["<=", "<", "=="][Cmp::ALL.iter().position(|c| c.1 == op).expect("just found")];
                format!("({} {op} {})", a.to(ty), b.to(ty))
            }
            _ => return Err(format!("bad condition {b}")),
        })
    }

    /// A value for a variable, parameter or result of type `want`. `borrowed` if only a reference to an array is needed.
    fn value(&mut self, e: &Sexpr, want: Ty, borrowed: bool) -> Read<String> {
        match (want, e) {
            (Ty::Int(lo, hi), e) => self.num(e)?.within((lo, hi), word(&[(lo, hi)])?),
            (Ty::Arr(lo, hi), e) => {
                let ("var", [x]) = e.node()? else { return Err(format!("{e} isn't an array")) };
                let (x, ty) = self.var(x)?;
                if ty != Ty::Arr(lo, hi) {
                    return Err(format!("{e} has another type"));
                }
                let last = self.live.insert(x);
                Ok(match (borrowed, self.this.refs.contains(&x)) {
                    (true, true) => format!("v{x}"),
                    (true, false) => format!("&v{x}"),
                    (false, false) if last => format!("v{x}"),
                    (false, _) => format!("v{x}.copy()?"),
                })
            }
        }
    }

    /// `(a, b, )`, for types and whether a reference is enough. The last one is evaluated last, so it is the first that may
    /// take an array, unless there is a reference to it.
    fn values(&mut self, es: &[Sexpr], tys: &[(Ty, bool)]) -> Read<String> {
        if es.len() != tys.len() {
            return Err(format!("{} values for {}", es.len(), tys.len()));
        }
        let borrowed = es.iter().zip(tys).filter(|(_, ty)| ty.1);
        borrowed.for_each(|(e, _)| reads(e, &mut self.live));
        let values = es.iter().zip(tys).rev().map(|(e, ty)| self.value(e, ty.0, ty.1));
        let values = values.collect::<Read<Vec<_>>>()?;
        Ok(tuple(values.into_iter().rev()))
    }

    fn block(&mut self, s: &Sexpr) -> Read<String> {
        let mut lines = vec![];
        self.stmt(s, &mut lines)?;
        Ok(lines.into_iter().rev().collect())
    }

    /// Adds lines in reverse.
    fn stmt(&mut self, s: &Sexpr, lines: &mut Vec<String>) -> Read<()> {
        lines.push(match s.node()? {
            ("skip", []) | ("prove", [_, _]) => return Ok(()),
            ("seq", [s, t]) => {
                self.stmt(t, lines)?;
                return self.stmt(s, lines);
            }
            ("assign", [_, x, e]) => {
                let (x, ty) = self.var(x)?;
                self.live.remove(&x);
                format!("v{x} = {};\n", self.value(e, ty, self.this.refs.contains(&x))?)
            }
            ("assignb", [_, x, b]) => {
                let (x, ty) = self.var(x)?;
                format!("v{x} = {} as {};\n", self.cond(b)?, rust_type(ty)?)
            }
            ("store", [_, a, i, e]) => {
                let (a, range) = self.array(a)?;
                let e = self.num(e)?.within(range, item(range.0, range.1)?)?;
                format!("v{a}.put({}, {e})?;\n", self.num(i)?.text)
            }
            ("fill", [_, a, e, n]) => {
                let (a, range) = self.array(a)?;
                self.live.remove(&a);
                let e = self.num(e)?.within(range, item(range.0, range.1)?)?;
                format!("v{a} = Arr::fill({e}, {})?;\n", self.num(n)?.text)
            }
            ("ite", [_, b, s, t]) => {
                let after = self.live.clone();
                let t = self.block(t)?;
                let before_t = std::mem::replace(&mut self.live, after);
                let s = self.block(s)?;
                self.live.extend(before_t);
                format!("if {} {{\n{s}}} else {{\n{t}}}\n", self.cond(b)?)
            }
            ("while", [_, b, _, .., body]) => {
                needs(s, &mut self.live);
                let head = self.live.clone();
                let body = self.block(body)?;
                self.live = head;
                format!("while {} {{\n{body}}}\n", self.cond(b)?)
            }
            ("assert", [_, b]) => format!("if !{} {{ return Err(Stop::Assert); }}\n", self.cond(b)?),
            ("call", [_, xs, f, args]) => {
                let f: usize = f.num()?;
                let sig = self.fns.get(f).ok_or("a call of no function")?;
                let tys: Vec<_> = sig.params.iter().map(|p| (p.1, sig.refs.contains(&p.0))).collect();
                let xs = xs.list()?.iter().map(|x| self.var(x)).collect::<Read<Vec<_>>>()?;
                if xs.len() != sig.rets.len() {
                    return Err(format!("{} variables for {} results", xs.len(), sig.rets.len()));
                }
                let mut text = String::new();
                for (i, ((x, want), ty)) in xs.iter().zip(&sig.rets).enumerate() {
                    self.live.remove(x);
                    let value = match (*want, *ty) {
                        (Ty::Int(lo, hi), Ty::Int(l, h)) => {
                            let r = Num { text: format!("r{i}"), ty: word(&[(l, h)])?, range: (l, h) };
                            r.within((lo, hi), word(&[(lo, hi)])?)?
                        }
                        (a, b) if a == b => format!("r{i}"),
                        _ => return Err("a result has another type".into()),
                    };
                    writeln!(text, "v{x} = {value};").unwrap();
                }
                let results = tuple((0..xs.len()).map(|i| format!("r{i}")));
                format!("let {results} = f{f}{}?;\n{text}", self.values(args.list()?, &tys)?)
            }
            ("ret", [_, es]) => {
                self.live.clear();
                let tys: Vec<_> = self.this.rets.iter().map(|ty| (*ty, false)).collect();
                format!("return Ok({});\n", self.values(es.list()?, &tys)?)
            }
            _ => return Err(format!("bad statement {s}")),
        });
        Ok(())
    }
}

/// `(a, b, )`, which is a tuple also if there is only one, and the arguments of a function.
fn tuple(items: impl Iterator<Item = String>) -> String {
    format!("({})", items.map(|i| i + ", ").collect::<String>())
}

/// Adds the variables that an expression reads.
fn reads(e: &Sexpr, out: &mut HashSet<Var>) {
    match e.node() {
        Ok(("var", [x])) => out.extend(x.num::<Var>()),
        _ => e.list().into_iter().flatten().for_each(|e| reads(e, out)),
    }
}

/// From the variables that are read after a statement to those that are read from its start on.
fn needs(s: &Sexpr, live: &mut HashSet<Var>) {
    let forget = |x: &Sexpr, live: &mut HashSet<Var>| x.num().is_ok_and(|x: Var| live.remove(&x));
    match s.node() {
        Ok(("seq", [s, t])) => {
            needs(t, live);
            needs(s, live);
        }
        Ok(("assign" | "assignb" | "fill", [_, x, es @ ..])) => {
            forget(x, live);
            es.iter().for_each(|e| reads(e, live));
        }
        // It keeps the other elements.
        Ok(("store", [_, x, es @ ..])) => {
            live.extend(x.num::<Var>());
            es.iter().for_each(|e| reads(e, live));
        }
        Ok(("ite", [_, b, s, t])) => {
            let mut other = live.clone();
            needs(s, live);
            needs(t, &mut other);
            live.extend(other);
            reads(b, live);
        }
        Ok(("while", [_, b, _, .., body])) => {
            // What the next round needs is what this one does, except for what it assigns first.
            let mut round = HashSet::new();
            needs(body, &mut round);
            live.extend(round);
            reads(b, live);
        }
        Ok(("assert", [_, b])) => reads(b, live),
        Ok(("call", [_, xs, _, args])) => {
            xs.list().into_iter().flatten().for_each(|x| {
                forget(x, live);
            });
            reads(args, live);
        }
        Ok(("ret", [_, es])) => {
            live.clear();
            reads(es, live);
        }
        // `skip` and `prove`. The printer reports what is no statement.
        _ => {}
    }
}

/// `(kind (x ty)*)`
fn declared(s: &Sexpr) -> Read<Vec<(Var, Ty)>> {
    let one = |v: &Sexpr| match v.list()? {
        [x, ty] => Ok((x.num()?, Ty::read(ty)?)),
        _ => Err(format!("bad variable {v}")),
    };
    s.node()?.1.iter().map(one).collect()
}

/// The functions of a core program in Rust, `f0` and so on, and `call(i, arguments)`, which calls function `entries[i]`.
/// It takes for granted that `core` type checks, as `trothck core` makes sure.
pub fn functions(core: &str, entries: &[usize]) -> Read<String> {
    print(core, |funs| calls(funs, entries))
}

/// The functions, and what `rest` makes of them.
fn print(core: &str, rest: impl FnOnce(&[Fun]) -> Read<String> + Send) -> Read<String> {
    crate::on_big_stack(|| {
        let program = sexpr::parse(core)?;
        let [program] = &program[..] else { return Err("expected one program".into()) };
        let ("program", fns) = program.node()? else { return Err("expected a program".into()) };
        let (mut funs, mut uses) = (vec![], vec![]);
        for f in fns {
            // The contract and the measure don't matter.
            let ("fn", [_, params, locals, rets, .., body]) = f.node()? else {
                return Err("bad function".into());
            };
            let rets = declared(rets)?.into_iter().map(|v| v.1).collect();
            let (params, locals) = (declared(params)?, declared(locals)?);
            funs.push(Fun { params, locals, rets, body, refs: HashSet::new() });
            uses.push(Uses::default());
            uses.last_mut().expect("just added").add(body)?;
        }
        borrow(&mut funs, &mut uses);
        let mut out = String::new();
        for (i, (f, uses)) in funs.iter().zip(&uses).enumerate() {
            let types = f.params.iter().chain(&f.locals).copied().collect();
            let body = Printer { fns: &funs, this: f, types, live: HashSet::new() }.block(f.body)?;
            let declare = |v: &(Var, Ty)| Ok(format!("mut v{}: {}", v.0, f.rust_type(*v)?));
            let params = tuple(f.params.iter().map(declare).collect::<Read<Vec<_>>>()?.into_iter());
            let rets = tuple(f.rets.iter().map(|t| rust_type(*t)).collect::<Read<Vec<_>>>()?.into_iter());
            let enter = if uses.calls { "enter()?;\n" } else { "" };
            write!(out, "fn f{i}<'a>{params} -> Run<{rets}> {{\n{enter}").unwrap();
            for v in &f.locals {
                writeln!(out, "let {} = Default::default();", declare(v)?).unwrap();
            }
            writeln!(out, "{body}Err(Stop::NoReturn)\n}}").unwrap();
        }
        Ok(out + &rest(&funs)?)
    })
}

fn calls(funs: &[Fun], entries: &[usize]) -> Read<String> {
    let mut out = String::from("pub fn call(f: usize, a: &[Val]) -> Run<Vec<Val>> {\nmatch f {\n");
    for (i, &f) in entries.iter().enumerate() {
        let sig = funs.get(f).ok_or("no such function")?;
        let arg = |(i, (x, ty)): (usize, &(Var, Ty))| match *ty {
            Ty::Int(..) => Ok(format!("a[{i}].int() as {}", rust_type(*ty)?)),
            Ty::Arr(lo, hi) => {
                let and = if sig.refs.contains(x) { "&" } else { "" };
                Ok(format!("{and}a[{i}].arr::<{}>()?", item(lo, hi)?))
            }
        };
        let args = tuple(sig.params.iter().enumerate().map(arg).collect::<Read<Vec<_>>>()?.into_iter());
        let result = |(i, ty): (usize, &Ty)| match ty {
            Ty::Int(..) => format!("Val::Int(r.{i} as i128), "),
            Ty::Arr(..) => format!("Val::of(&r.{i})?, "),
        };
        let results: String = sig.rets.iter().enumerate().map(result).collect();
        writeln!(out, "{i} => {{ let r = f{f}{args}?; Ok(vec![{results}]) }}").unwrap();
    }
    Ok(out + "_ => panic!(\"no such function\"),\n}\n}\n")
}

/// `serve`, which passes the state from `start` to `step` and from one `step` to the next, until the input ends.
fn serve(funs: &[Fun], start: usize, step: usize) -> Read<String> {
    let (first, next) = (&funs[start], &funs[step]);
    let types: Vec<Ty> = next.params.iter().map(|p| p.1).collect();
    let bytes = Ty::Arr(0, 255);
    let state = first.rets.len();
    if types != next.rets || types != [&first.rets[..], &[bytes]].concat() {
        return Err("`start` and `step` don't fit together".into());
    }
    let names = |name: &str| tuple((0..=state).map(|i| format!("{name}{i}")));
    let args = tuple(next.params.iter().enumerate().map(|(i, (x, _))| {
        let and = if next.refs.contains(x) { "&" } else { "" };
        format!("{and}s{i}")
    }));
    let start = format!("let {} = f{start}()?;\n", tuple((0..state).map(|i| format!("mut s{i}"))));
    let keep: String = (0..state).map(|i| format!("s{i} = r{i};\n")).collect();
    Ok(format!(
        "pub fn serve() -> Run<std::io::Result<()>> {{\n{start}loop {{\n\
         let s{state} = match read()? {{ Ok(chunk) => chunk, Err(e) => return Ok(Err(e)) }};\n\
         let end = s{state}.is_empty();\nlet {} = f{step}{args}?;\n{keep}\
         if let Err(e) = write(&r{state}) {{ return Ok(Err(e)); }}\nif end {{ return Ok(Ok(())); }}\n}}\n}}\n",
        names("r")
    ))
}

/// A whole Rust program: the runtime, `parts` as modules, and what comes after them.
pub fn program(parts: &[String], rest: &str) -> String {
    let mut out =
        String::from("#![forbid(unsafe_code)]\n#![allow(warnings)]\nmod runtime {\n") + RUNTIME + "}\n";
    for (i, part) in parts.iter().enumerate() {
        writeln!(out, "mod p{i} {{\nuse super::runtime::*;\n{part}}}").unwrap();
    }
    out + "use runtime::*;\n" + rest
}

/// What a native program does.
#[derive(Clone, Copy)]
pub enum Entry {
    /// Calls this function with the arguments of the command line.
    Main(usize),
    /// `start` and `step`, see [`crate::step`].
    Loop(usize, usize),
}

/// `main`, or `start` and `step`, or why a native program can't start with them. `None` if there is neither.
pub fn entry(p: &Program) -> Res<Option<Entry>> {
    let Some(i) = p.fns.iter().position(|f| f.name == "main") else {
        return Ok(step::find(p)?.map(|(start, step)| Entry::Loop(start, step)));
    };
    let f = &p.fns[i];
    if let Some(clause) = f.requires.first() {
        let message = "a native program can't check what `main` requires. Leave this out, and use an `if`";
        return err("native-requires", clause.span, message);
    }
    Ok(Some(Entry::Main(i)))
}

/// Adds Rust that writes a value to `out`, from its parts in core, `r[next]` and so on. Names only get into strings.
fn show(p: &Program, ty: &types::Ty, next: &mut usize, rust: &mut String) {
    let is_bool = match ty {
        types::Ty::Tuple(tys) => return show_all(p, "", tys, next, rust),
        types::Ty::Struct(s) => {
            let tys: Vec<_> = p.structs[*s].fields.iter().map(|f| f.1.clone()).collect();
            return show_all(p, "", &tys, next, rust);
        }
        types::Ty::Enum(e) => return show_variant(p, *e, 0..p.enums[*e].variants.len(), next, rust),
        types::Ty::Arr(t) => **t == types::Ty::Bool,
        t => *t == types::Ty::Bool,
    };
    writeln!(rust, "r[{next}].show({is_bool}, out)?;").unwrap();
    *next += 1;
}

fn say(text: &str, rust: &mut String) {
    writeln!(rust, "out.write_all({text:?}.as_bytes())?;").unwrap();
}

fn show_all(p: &Program, name: &str, tys: &[types::Ty], next: &mut usize, rust: &mut String) {
    say(&format!("{name}("), rust);
    for (i, ty) in tys.iter().enumerate() {
        if i > 0 {
            say(", ", rust);
        }
        show(p, ty, next, rust);
    }
    say(")", rust);
}

/// The parts of a value that is one of these variants of enum `e`: which half, and then both halves.
fn show_variant(p: &Program, e: usize, variants: Range<usize>, next: &mut usize, rust: &mut String) {
    if variants.len() == 1 {
        let (name, tys) = &p.enums[e].variants[variants.start];
        let name = format!("{}::{name}", p.enums[e].name);
        return if tys.is_empty() { say(&name, rust) } else { show_all(p, &name, tys, next, rust) };
    }
    let [a, b] = halves(variants);
    writeln!(rust, "if r[{next}].int() == 0 {{").unwrap();
    *next += 1;
    show_variant(p, e, a, next, rust);
    rust.push_str("} else {\n");
    show_variant(p, e, b, next, rust);
    rust.push_str("}\n");
}

/// The Rust text of a whole program.
fn text(p: &Program, entry: Entry, core: &str) -> Read<String> {
    let main = match entry {
        Entry::Main(main) => main,
        Entry::Loop(start, step) => {
            let part = print(core, |funs| serve(funs, start, step))?;
            let start = "fn main() -> std::process::ExitCode {\nstart(&[], |_| p0::serve())\n}\n";
            return Ok(program(&[part], start));
        }
    };
    let f = &p.fns[main];
    let param = |v: &types::Var| {
        let (one, is_array) = if let types::Ty::Arr(t) = &v.ty { (&**t, true) } else { (&v.ty, false) };
        let (lo, hi) = if let types::Ty::Int(lo, hi) = one { (*lo, *hi) } else { (0, 1) };
        let is_bool = *one == types::Ty::Bool;
        format!("Param {{ lo: {lo}, hi: {hi}, is_bool: {is_bool}, is_array: {is_array} }}, ")
    };
    let params: String = f.vars[..f.params].iter().map(param).collect();
    let mut lines = String::new();
    show(p, &f.ret, &mut 0, &mut lines);
    let start = format!(
        "fn show(r: &[Val], out: &mut dyn std::io::Write) -> std::io::Result<()> {{\n{lines}Ok(())\n}}\n\
         fn main() -> std::process::ExitCode {{\nstart(&[{params}], |a| Ok(print(&p0::call(0, a)?, show)))\n}}\n"
    );
    Ok(program(&[functions(core, &[main])?], &start))
}

/// Moves a finished program to `to`, which is replaced in one step or left as it was.
fn place(from: &Path, to: &Path) -> Read<()> {
    let fail = |e: std::io::Error| format!("can't write {}: {e}", to.display());
    let mut name = std::ffi::OsString::from(format!(".troth-{}-", std::process::id()));
    name.push(to.file_name().ok_or(format!("{} isn't the name of a file", to.display()))?);
    // A file can be replaced in one step only from the same disk.
    let near = to.with_file_name(name);
    let mut file = File::options().write(true).create_new(true).open(&near).map_err(fail)?;
    let mut write = || {
        std::io::copy(&mut File::open(from)?, &mut file)?;
        std::fs::set_permissions(&near, std::fs::metadata(from)?.permissions())?;
        std::fs::rename(&near, to)
    };
    write().map_err(|e| {
        let _ = std::fs::remove_file(&near);
        fail(e)
    })
}

/// Compiles Rust text, and returns the version of `rustc`.
pub fn compile(text: &str, options: &[&str], limits: limits::Limits, out: &Path) -> Read<String> {
    let run = |command: &mut Command| {
        let done = limits::run(command, "rustc", "", limits)?;
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).trim().to_string();
        if !done.status.success() {
            return Err(format!("rustc ended with {}: {}", done.status, text(&done.stderr)));
        }
        Ok(text(&done.stdout))
    };
    let version = run(Command::new("rustc").arg("--version"))?;
    let sysroot = run(Command::new("rustc").args(["--print", "sysroot"]))?;
    let dir = Scratch::new()?;
    let file = dir.file("main.rs", text)?;
    let folder = file.parent().expect("it is in a folder");
    let made = folder.join("program");
    let mut rustc = Command::new("rustc");
    rustc
        .args(["--edition", "2024", "--crate-name", "program"])
        .args(options)
        .arg("-o")
        .arg(&made)
        .arg(&file);
    // Otherwise the program contains names of folders of this computer, which can be private.
    rustc.arg("-Cstrip=symbols").arg(format!("--remap-path-prefix={}=", folder.display()));
    rustc.arg(format!("--remap-path-prefix={sysroot}=rust"));
    run(&mut rustc)?;
    place(&made, out)?;
    Ok(version)
}

/// Compiles a program that `trothck` has accepted. Returns the version of `rustc`.
pub fn build(compiled: &Compiled, entry: Entry, checker: &Checker, out: &Path) -> Read<String> {
    let core = checker.core(&compiled.tree)?;
    compile(&text(&compiled.program, entry, &core)?, &["-O"], checker.limits, out)
}
