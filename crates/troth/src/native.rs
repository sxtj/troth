//! Prints core programs as Rust and compiles them. Nothing here is proved, only tested: `tests/native.rs` compares native
//! programs with `trothck run`. All checks of core stay in the program.

use crate::Compiled;
use crate::checker::{Checker, Scratch};
use crate::diag::{Res, err};
use crate::limits;
use crate::tree::halves;
use crate::types::{self, Program};
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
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

struct Sig {
    params: Vec<(Var, Ty)>,
    rets: Vec<Ty>,
}

/// Prints one function. It goes through the statements from the last to the first, to know which arrays are still read
/// later. An array that isn't is moved and not copied, so changing it afterwards is cheap. If this went wrong,
/// `rustc` would refuse the program, because it doesn't allow to use a value after a move.
struct Printer<'a> {
    fns: &'a [Sig],
    rets: &'a [Ty],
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

    /// A value for a variable, parameter or result of type `want`.
    fn value(&mut self, e: &Sexpr, want: Ty) -> Read<String> {
        match (want, e) {
            (Ty::Int(lo, hi), e) => self.num(e)?.within((lo, hi), word(&[(lo, hi)])?),
            (Ty::Arr(lo, hi), e) => {
                let ("var", [x]) = e.node()? else { return Err(format!("{e} isn't an array")) };
                let (x, ty) = self.var(x)?;
                if ty != Ty::Arr(lo, hi) {
                    return Err(format!("{e} has another type"));
                }
                Ok(if self.live.insert(x) { format!("v{x}") } else { format!("v{x}.clone()") })
            }
        }
    }

    /// `(a, b, )`. The last one is evaluated last, so it is the first that may take an array.
    fn values(&mut self, es: &[Sexpr], tys: &[Ty]) -> Read<String> {
        if es.len() != tys.len() {
            return Err(format!("{} values for {}", es.len(), tys.len()));
        }
        let values = es.iter().zip(tys).rev().map(|(e, ty)| self.value(e, *ty)).collect::<Read<Vec<_>>>()?;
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
                format!("v{x} = {};\n", self.value(e, ty)?)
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
                // More than needed, but then once through the body is enough.
                reads(b, &mut self.live);
                reads(body, &mut self.live);
                let head = self.live.clone();
                let body = self.block(body)?;
                self.live = head;
                format!("while {} {{\n{body}}}\n", self.cond(b)?)
            }
            ("assert", [_, b]) => format!("if !{} {{ return Err(Stop::Assert); }}\n", self.cond(b)?),
            ("call", [_, xs, f, args]) => {
                let f: usize = f.num()?;
                let sig = self.fns.get(f).ok_or("a call of no function")?;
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
                let tys: Vec<Ty> = sig.params.iter().map(|p| p.1).collect();
                let results = tuple((0..xs.len()).map(|i| format!("r{i}")));
                format!("let {results} = f{f}{}?;\n{text}", self.values(args.list()?, &tys)?)
            }
            ("ret", [_, es]) => {
                self.live.clear();
                format!("return Ok({});\n", self.values(es.list()?, self.rets)?)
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

/// Adds the variables that some code reads, without what is only for proofs.
fn reads(s: &Sexpr, out: &mut HashSet<Var>) {
    match s.node() {
        Ok(("prove", _)) => {}
        Ok(("while", [_, b, _, .., body])) => {
            reads(b, out);
            reads(body, out);
        }
        // A store keeps the other elements.
        Ok(("var", [x]) | ("store", [_, x, ..])) if x.num::<Var>().is_ok() => {
            out.extend(x.num::<Var>());
            s.list().into_iter().flatten().skip(1).for_each(|s| reads(s, out));
        }
        _ => s.list().into_iter().flatten().for_each(|s| reads(s, out)),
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
    crate::on_big_stack(|| {
        let program = sexpr::parse(core)?;
        let [program] = &program[..] else { return Err("expected one program".into()) };
        let ("program", fns) = program.node()? else { return Err("expected a program".into()) };
        let mut parts = vec![];
        for f in fns {
            // The contract and the measure don't matter.
            let ("fn", [_, params, locals, rets, .., body]) = f.node()? else {
                return Err("bad function".into());
            };
            let rets = declared(rets)?.into_iter().map(|v| v.1).collect();
            parts.push((Sig { params: declared(params)?, rets }, declared(locals)?, body));
        }
        let sigs: Vec<Sig> = parts.iter().map(|p| Sig { params: p.0.params.clone(), rets: p.0.rets.clone() }).collect();
        let mut out = String::new();
        for (i, (sig, locals, body)) in parts.into_iter().enumerate() {
            let types = sig.params.iter().chain(&locals).copied().collect();
            let body = Printer { fns: &sigs, rets: &sig.rets, types, live: HashSet::new() }.block(body)?;
            let declare = |(x, ty): &(Var, Ty)| Ok(format!("mut v{x}: {}", rust_type(*ty)?));
            let params = tuple(sig.params.iter().map(declare).collect::<Read<Vec<_>>>()?.into_iter());
            let rets = tuple(sig.rets.iter().map(|t| rust_type(*t)).collect::<Read<Vec<_>>>()?.into_iter());
            writeln!(out, "fn f{i}{params} -> Run<{rets}> {{\nenter()?;").unwrap();
            for v in &locals {
                writeln!(out, "let {} = Default::default();", declare(v)?).unwrap();
            }
            writeln!(out, "{body}Err(Stop::NoReturn)\n}}").unwrap();
        }
        out += "pub fn call(f: usize, a: &[Val]) -> Run<Vec<Val>> {\nmatch f {\n";
        for (i, &f) in entries.iter().enumerate() {
            let sig = sigs.get(f).ok_or("no such function")?;
            let arg = |(i, (_, ty)): (usize, &(Var, Ty))| match ty {
                Ty::Int(..) => Ok(format!("a[{i}].int() as {}", rust_type(*ty)?)),
                Ty::Arr(..) => Ok(format!("a[{i}].arr()?")),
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
    })
}

/// A whole Rust program: the runtime, `parts` as modules, and what comes after them.
pub fn program(parts: &[String], rest: &str) -> String {
    let mut out = String::from("#![forbid(unsafe_code)]\n#![allow(warnings)]\nmod runtime {\n") + RUNTIME + "}\n";
    for (i, part) in parts.iter().enumerate() {
        writeln!(out, "mod p{i} {{\nuse super::runtime::*;\n{part}}}").unwrap();
    }
    out + "use runtime::*;\n" + rest
}

/// The position of `main`, or why a native program can't start with it. `None` if there is none.
pub fn entry(p: &Program) -> Res<Option<usize>> {
    let Some(i) = p.fns.iter().position(|f| f.name == "main") else { return Ok(None) };
    let f = &p.fns[i];
    if let Some(clause) = f.requires.first() {
        let message = "a native program can't check what `main` requires. Check it in `main`, and leave this out";
        return err("native-requires", clause.span, message);
    }
    let simple = |t: &types::Ty| match t {
        types::Ty::Arr(t) => matches!(**t, types::Ty::Int(..) | types::Ty::Bool),
        t => matches!(t, types::Ty::Int(..) | types::Ty::Bool),
    };
    if let Some(v) = f.vars[..f.params].iter().find(|v| !simple(&v.ty)) {
        let message = format!("a native program can't read `{}`, only integers, booleans and arrays of them", v.name);
        return err("native-parameter", f.span, message);
    }
    Ok(Some(i))
}

/// Rust that makes the text of a value from its parts in core, `r[next]` and so on. Names only get into strings.
fn show(p: &Program, ty: &types::Ty, next: &mut usize) -> String {
    let is_bool = match ty {
        types::Ty::Tuple(tys) => return show_all(p, "", tys, next),
        types::Ty::Struct(s) => {
            let tys: Vec<_> = p.structs[*s].fields.iter().map(|f| f.1.clone()).collect();
            return show_all(p, "", &tys, next);
        }
        types::Ty::Enum(e) => return show_variant(p, *e, 0..p.enums[*e].variants.len(), next),
        types::Ty::Arr(t) => **t == types::Ty::Bool,
        t => *t == types::Ty::Bool,
    };
    *next += 1;
    format!("r[{}].show({is_bool})", *next - 1)
}

fn show_all(p: &Program, name: &str, tys: &[types::Ty], next: &mut usize) -> String {
    let parts: String = tys.iter().map(|t| show(p, t, next) + ", ").collect();
    format!("format!(\"{{}}({{}})\", {name:?}, [{parts}].join(\", \"))")
}

/// The parts of a value that is one of these variants of enum `e`: which half, and then both halves.
fn show_variant(p: &Program, e: usize, variants: Range<usize>, next: &mut usize) -> String {
    if variants.len() == 1 {
        let (name, tys) = &p.enums[e].variants[variants.start];
        let name = format!("{}::{name}", p.enums[e].name);
        return if tys.is_empty() { format!("{name:?}.to_string()") } else { show_all(p, &name, tys, next) };
    }
    let half = *next;
    *next += 1;
    let [a, b] = halves(variants).map(|half| show_variant(p, e, half, next));
    format!("if r[{half}].int() == 0 {{ {a} }} else {{ {b} }}")
}

/// The Rust text of a program that runs function `main` with the arguments of the command line.
fn text(p: &Program, main: usize, core: &str) -> Read<String> {
    let f = &p.fns[main];
    let mut next = 0;
    let mut lines = vec![show(p, &f.ret, &mut next)];
    for v in &f.vars[f.vals..f.params] {
        lines.push(format!("format!(\"final({{}}) = {{}}\", {:?}, {})", v.name, show(p, &v.ty, &mut next)));
    }
    let param = |v: &types::Var| {
        let (one, is_array) = if let types::Ty::Arr(t) = &v.ty { (&**t, true) } else { (&v.ty, false) };
        let (lo, hi) = if let types::Ty::Int(lo, hi) = one { (*lo, *hi) } else { (0, 1) };
        let is_bool = *one == types::Ty::Bool;
        format!("Param {{ lo: {lo}, hi: {hi}, is_bool: {is_bool}, is_array: {is_array} }}, ")
    };
    let params: String = f.vars[..f.params].iter().map(param).collect();
    let start = format!(
        "fn show(r: &[Val]) -> String {{\n[{}].join(\"\\n\")\n}}\nfn main() -> std::process::ExitCode {{\nstart(&[{params}], &{:?}, p0::call, show)\n}}\n",
        lines.join(",\n"),
        f.order
    );
    Ok(program(&[functions(core, &[main])?], &start))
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
    let dir = Scratch::new()?;
    let file = dir.file("main.rs", text)?;
    let mut rustc = Command::new("rustc");
    rustc.args(["--edition", "2024", "--crate-name", "program"]).args(options).arg("-o").arg(out).arg(&file);
    // Otherwise the messages of the program name a folder of this computer.
    rustc.arg(format!("--remap-path-prefix={}=", file.parent().expect("it is in a folder").display()));
    run(&mut rustc)?;
    Ok(version)
}

/// Compiles a program that `trothck` has accepted. Returns the version of `rustc`.
pub fn build(compiled: &Compiled, main: usize, checker: &Checker, out: &Path) -> Read<String> {
    let core = checker.core(&compiled.tree)?;
    compile(&text(&compiled.program, main, &core)?, &["-O"], checker.limits, out)
}
