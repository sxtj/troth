//! Prints core programs as Rust and compiles them. Nothing here is proved, only tested: `tests/native.rs` compares native
//! programs with `trothck run`. All checks of core stay in the program.

use crate::Compiled;
use crate::checker::{Checker, Scratch};
use crate::diag::{Diag, Res, err};
use crate::limits;
use crate::sink;
use crate::step;
use crate::tree::halves;
use crate::types::{self, Program};
use crate::unread;
use std::collections::{BTreeSet, HashMap, HashSet};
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

/// `shared` is only for arrays, see `Fun`.
fn rust_type(t: Ty, shared: bool) -> Read<String> {
    match t {
        Ty::Int(lo, hi) => Ok(word(&[(lo, hi)])?.into()),
        Ty::Arr(lo, hi) => Ok(format!("{}<{}>", array_type(shared), item(lo, hi)?)),
    }
}

fn array_type(shared: bool) -> &'static str {
    if shared { "Shared" } else { "Arr" }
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
    calls: Vec<usize>,
    /// The same number as another function if each of them can call the other one in the end.
    circle: usize,
    /// Arrays that are references to an argument, because the function only looks at them.
    refs: HashSet<Var>,
    /// Arrays that may have several owners, until one of them changes it. The others have one, which is faster.
    shared: HashSet<Var>,
    shared_rets: Vec<bool>,
}

impl Fun<'_> {
    fn arrays(&self) -> impl Iterator<Item = Var> {
        self.params.iter().chain(&self.locals).filter(|v| matches!(v.1, Ty::Arr(..))).map(|v| v.0)
    }

    fn rust_type(&self, (x, ty): (Var, Ty)) -> Read<String> {
        match ty {
            Ty::Arr(lo, hi) if self.refs.contains(&x) => Ok(format!("&'a [{}]", item(lo, hi)?)),
            _ => rust_type(ty, self.shared.contains(&x)),
        }
    }

    /// How to pass an `Arr` that nobody else needs to parameter `x`.
    fn argument(&self, x: Var, a: String) -> String {
        match (self.refs.contains(&x), self.shared.contains(&x)) {
            (true, _) => format!("&{a}"),
            (_, true) => format!("Shared::from({a})"),
            _ => a,
        }
    }

    /// The types of the results.
    fn results(&self) -> Read<Vec<String>> {
        self.rets.iter().zip(&self.shared_rets).map(|(ty, shared)| rust_type(*ty, *shared)).collect()
    }
}

/// Where an array can be: in a variable of a function, or in one of its results.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Slot {
    Var(usize, Var),
    Ret(usize, usize),
}

/// Slots that get the same type, because an array goes from one to the other. Each has the next one of its group, and the last one
/// stands for the group.
#[derive(Default)]
struct Groups(HashMap<Slot, Slot>);

impl Groups {
    fn of(&mut self, mut x: Slot) -> Slot {
        while let Some(&y) = self.0.get(&x) {
            // Half as far the next time.
            if let Some(&z) = self.0.get(&y) {
                self.0.insert(x, z);
            }
            x = y;
        }
        x
    }

    fn join(&mut self, x: Slot, y: Slot) {
        let (x, y) = (self.of(x), self.of(y));
        if x != y {
            self.0.insert(x, y);
        }
    }
}

/// What a program does with its arrays.
#[derive(Default)]
struct Uses {
    /// Changed, made in the function or returned.
    owned: Vec<Slot>,
    /// `x = y`
    same: Vec<(Slot, Slot)>,
    /// An argument and its parameter.
    passed: Vec<(Slot, Slot)>,
    /// A result and the variable for it, in the function or in one that calls it.
    returned: Vec<(Slot, Slot)>,
}

impl Uses {
    /// Adds a statement of function `f`. Integers don't matter, but they are here too.
    fn add(&mut self, fns: &[Fun], f: usize, s: &Sexpr) -> Read<()> {
        let slot = |x: &Sexpr| Ok::<_, String>(Slot::Var(f, x.num()?));
        let var = |e: &Sexpr| match e.node() {
            Ok(("var", [x])) => slot(x).ok(),
            _ => None,
        };
        match s.node()? {
            ("assign", [_, x, e]) => {
                if let Some(y) = var(e) {
                    self.same.push((slot(x)?, y));
                }
            }
            ("store" | "fill", [_, a, ..]) => self.owned.push(slot(a)?),
            ("call", [_, xs, g, args]) => {
                let g = g.num()?;
                for (i, x) in xs.list()?.iter().enumerate() {
                    self.owned.push(slot(x)?);
                    self.returned.push((Slot::Ret(g, i), slot(x)?));
                }
                let params = &fns.get(g).ok_or("a call of no function")?.params;
                let args = args.list()?.iter().zip(params);
                self.passed.extend(args.filter_map(|(e, p)| Some((var(e)?, Slot::Var(g, p.0)))));
            }
            ("ret", [_, es]) => {
                for (i, x) in es.list()?.iter().enumerate().filter_map(|(i, e)| Some((i, var(e)?))) {
                    self.owned.push(x);
                    self.returned.push((Slot::Ret(f, i), x));
                }
            }
            ("seq", [s, t]) | ("ite", [_, _, s, t]) => {
                self.add(fns, f, s)?;
                self.add(fns, f, t)?;
            }
            ("while", [.., body]) => self.add(fns, f, body)?,
            _ => {}
        }
        Ok(())
    }
}

/// Finds `refs`: arrays that are neither changed nor returned, here or where they are passed to. `x = y` gives both the same type.
/// A parameter that is changed in the end is owned from the start, so the caller can move the array. So are the ones in `given`, and
/// where a function passes them on, as in `onward`.
fn borrow(fns: &mut [Fun], uses: &Uses, given: &HashSet<Slot>, onward: &HashSet<(Slot, Slot)>) {
    let mut groups = Groups::default();
    uses.same.iter().for_each(|(x, y)| groups.join(*x, *y));
    // From an array that is owned to others that have to be.
    let mut others: HashMap<Slot, Vec<Slot>> = HashMap::new();
    for (arg, param) in &uses.passed {
        others.entry(groups.of(*param)).or_default().push(groups.of(*arg));
    }
    for (arg, param) in onward {
        others.entry(groups.of(*arg)).or_default().push(groups.of(*param));
    }
    let mut owned = HashSet::new();
    let mut next: Vec<Slot> = uses.owned.iter().chain(given).map(|x| groups.of(*x)).collect();
    while let Some(x) = next.pop() {
        if owned.insert(x) {
            next.extend(others.get(&x).into_iter().flatten());
        }
    }
    for (i, f) in fns.iter_mut().enumerate() {
        f.refs = f.arrays().filter(|x| !owned.contains(&groups.of(Slot::Var(i, *x)))).collect();
    }
}

/// Finds `shared`: every array that can end in the same place as one that is copied. `uses` without what is only borrowed.
fn share(fns: &mut [Fun], uses: &Uses, copied: &HashSet<Slot>) {
    let mut groups = Groups::default();
    let is_ref = |x: &Slot| matches!(x, Slot::Var(f, x) if fns[*f].refs.contains(x));
    for (x, y) in uses.same.iter().chain(&uses.passed).chain(&uses.returned).filter(|(_, y)| !is_ref(y)) {
        groups.join(*x, *y);
    }
    let copied: HashSet<Slot> = copied.iter().map(|x| groups.of(*x)).collect();
    for (i, f) in fns.iter_mut().enumerate() {
        f.shared = f.arrays().filter(|x| copied.contains(&groups.of(Slot::Var(i, *x)))).collect();
        f.shared_rets = (0..f.rets.len()).map(|r| copied.contains(&groups.of(Slot::Ret(i, r)))).collect();
    }
}

/// An array that is copied: where it is, the label of the statement, and why it isn't moved.
struct Copied {
    from: Slot,
    label: usize,
    why: &'static str,
}

/// Prints one function. It goes through the statements from the last to the first, to know which arrays are still read
/// later. An array that isn't is moved and not copied, or dropped as soon as nobody needs it. So it takes no more memory, and
/// changing another owner of it is cheap. If this went wrong, `rustc` would refuse the program, because it doesn't allow to use a
/// value after a move.
struct Printer<'a> {
    fns: &'a [Fun<'a>],
    index: usize,
    this: &'a Fun<'a>,
    types: HashMap<Var, Ty>,
    live: HashSet<Var>,
    /// Arrays among those in `live` that nobody reads later. They are only changed, or returned.
    kept: HashSet<Var>,
    /// Arrays that this statement looks at, and none after it.
    last: BTreeSet<Var>,
    /// The label of this statement, and why it would have to copy each array that it reads.
    label: usize,
    why: HashMap<Var, &'static str>,
    copied: Vec<Copied>,
    /// Whether something that takes memory or changes an array comes after this statement. Without that, dropping one early is no use,
    /// and `rustc` takes long for it.
    works: bool,
    /// Parameters that borrow an array, although the function should let go of it before it returns.
    lent: Vec<Slot>,
    /// The same if the array were owned, which is borrowed here too: where it is, and the parameter.
    onward: Vec<(Slot, Slot)>,
}

impl Printer<'_> {
    fn var(&self, x: &Sexpr) -> Read<(Var, Ty)> {
        let x = x.num()?;
        self.types.get(&x).map(|t| (x, *t)).ok_or(format!("variable {x} isn't declared"))
    }

    /// An array that is only looked at, with the range of its elements.
    fn array(&mut self, x: &Sexpr) -> Read<(Var, (Int, Int))> {
        let (x, Ty::Arr(lo, hi)) = self.var(x)? else { return Err(format!("{x} isn't an array")) };
        if self.live.insert(x) {
            self.last.insert(x);
        }
        self.kept.remove(&x);
        Ok((x, (lo, hi)))
    }

    /// Finds `why` for what a statement reads, before it counts as read.
    fn reasons(&mut self, es: &[Sexpr]) {
        let mut xs = HashSet::new();
        es.iter().for_each(|e| reads(e, &mut xs));
        let why = |x: &Var| match (self.live.contains(x), self.kept.contains(x)) {
            (false, _) => "it is needed twice here",
            (true, true) => "it is changed or returned later",
            (true, false) => "it is read again later",
        };
        self.why = xs.into_iter().map(|x| (x, why(&x))).collect();
    }

    /// Lets go of the arrays among these variables that the function owns.
    fn drops(&self, xs: impl IntoIterator<Item = Var>) -> String {
        if !self.works {
            return String::new();
        }
        let is_array = |x: &Var| matches!(self.types.get(x), Some(Ty::Arr(..)));
        let xs: BTreeSet<Var> =
            xs.into_iter().filter(|x| is_array(x) && !self.this.refs.contains(x)).collect();
        xs.iter().map(|x| format!("drop(v{x});\n")).collect()
    }

    /// The same for the ones that nobody looks at after this statement.
    fn drop_last(&mut self) -> String {
        let last = std::mem::take(&mut self.last);
        self.drops(last)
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
                self.kept.remove(&x);
                Ok(match (borrowed, self.this.refs.contains(&x)) {
                    (true, true) => format!("v{x}"),
                    (true, false) => format!("&v{x}"),
                    (false, false) if last => format!("v{x}"),
                    (false, false) => {
                        let why = self.why.get(&x).ok_or(format!("nobody said why {e} is copied"))?;
                        self.copied.push(Copied { from: Slot::Var(self.index, x), label: self.label, why });
                        format!("v{x}.clone()")
                    }
                    (false, true) => return Err(format!("{e} is only borrowed")),
                })
            }
        }
    }

    /// `(a, b, )`, for types and whether a reference is enough, what comes before it, and what comes after its use. The last one is
    /// evaluated last, so it is the first that may take an array, unless there is a reference to it. All integers come first if one of
    /// them reads an array that is taken before it, as in `(a, a.len())`, or one that nobody needs any more after that.
    fn values(&mut self, es: &[Sexpr], tys: &[(Ty, bool)], is_call: bool) -> Read<[String; 3]> {
        if es.len() != tys.len() {
            return Err(format!("{} values for {}", es.len(), tys.len()));
        }
        self.reasons(es);
        let all = || es.iter().zip(tys).enumerate();
        for (_, (e, _)) in all().filter(|(_, (_, ty))| ty.1) {
            self.array_exp(e)?;
        }
        let after = self.drop_last();
        self.works |= is_call;
        let (mut taken, mut read) = (HashSet::new(), HashSet::new());
        let mut first = false;
        for (_, (e, ty)) in all() {
            match ty {
                (Ty::Int(..), _) => {
                    let mut now = HashSet::new();
                    reads(e, &mut now);
                    first |= !taken.is_disjoint(&now);
                    read.extend(now);
                }
                (_, borrowed) if !borrowed => reads(e, &mut taken),
                _ => {}
            }
        }
        read.retain(|x| !self.live.contains(x) && !taken.contains(x));
        first |= !self.drops(read).is_empty();
        let is_first = |ty: &(Ty, bool)| first && matches!(ty.0, Ty::Int(..));
        let mut values = vec![];
        for (i, (e, ty)) in all().rev() {
            values.push(if is_first(ty) { format!("n{i}") } else { self.value(e, ty.0, ty.1)? });
        }
        let mut before = vec![];
        for (i, (e, ty)) in all().rev().filter(|(_, (_, ty))| is_first(ty)) {
            before.push(format!("let n{i} = {};\n", self.value(e, ty.0, ty.1)?));
        }
        let before = before.into_iter().rev().collect::<String>() + &self.drop_last();
        Ok([before, tuple(values.into_iter().rev()), after])
    }

    fn block(&mut self, s: &Sexpr) -> Read<String> {
        let mut lines = vec![];
        self.stmt(s, &mut lines)?;
        Ok(lines.into_iter().rev().collect())
    }

    /// A block that needs the variables in `live` at its start, where there are the ones in `before`.
    fn start(&self, before: &HashSet<Var>, live: &HashSet<Var>, block: &str) -> String {
        self.drops(before.difference(live).copied()) + block
    }

    /// Adds lines in reverse.
    fn stmt(&mut self, s: &Sexpr, lines: &mut Vec<String>) -> Read<()> {
        if let ("assign" | "call" | "ret", [label, ..]) = s.node()? {
            self.label = label.num()?;
        }
        lines.push(match s.node()? {
            ("skip", []) | ("prove", [_, _]) => return Ok(()),
            ("seq", [s, t]) => {
                self.stmt(t, lines)?;
                return self.stmt(s, lines);
            }
            ("assign", [_, x, e]) => {
                let (x, ty) = self.var(x)?;
                if !self.live.remove(&x) && matches!(ty, Ty::Arr(..)) {
                    // Only a proof needs it, and a copy would cost something.
                    return Ok(());
                }
                self.reasons(std::slice::from_ref(e));
                let value = self.value(e, ty, self.this.refs.contains(&x))?;
                format!("v{x} = {value};\n{}", self.drop_last())
            }
            ("assignb", [_, x, b]) => {
                let (x, ty) = self.var(x)?;
                format!("v{x} = {} as {};\n{}", self.cond(b)?, rust_type(ty, false)?, self.drop_last())
            }
            ("store", [_, a, i, e]) => {
                let (a, Ty::Arr(lo, hi)) = self.var(a)? else { return Err(format!("{a} isn't an array")) };
                let range = (lo, hi);
                // The other elements stay, but this doesn't read them.
                if self.live.insert(a) {
                    self.last.insert(a);
                    self.kept.insert(a);
                }
                let after = self.drop_last();
                self.works = true;
                let e = self.num(e)?.within(range, item(range.0, range.1)?)?;
                let i = self.num(i)?.text;
                // Before the store, because one of them may share its elements with `a`.
                match self.drop_last() {
                    none if none.is_empty() => format!("v{a}.put({i}, {e})?;\n{after}"),
                    drops => format!("let (i, e) = ({i}, {e});\n{drops}v{a}.put(i, e)?;\n{after}"),
                }
            }
            ("fill", [_, a, e, n]) => {
                let (a, Ty::Arr(lo, hi)) = self.var(a)? else { return Err(format!("{a} isn't an array")) };
                let after = if self.live.remove(&a) { String::new() } else { self.drops([a]) };
                self.works = true;
                let e = self.num(e)?.within((lo, hi), item(lo, hi)?)?;
                let of = array_type(self.this.shared.contains(&a));
                let n = self.num(n)?.text;
                // It can be `a` itself.
                let drops = self.drop_last();
                format!("let (e, n) = ({e}, {n});\n{drops}v{a} = {of}::fill(e, n)?;\n{after}")
            }
            ("ite", [_, b, s, t]) => {
                let after = (self.live.clone(), self.kept.clone(), self.works);
                let mut branches = vec![];
                let mut starts = vec![];
                for s in [s, t] {
                    (self.live, self.kept, self.works) = after.clone();
                    branches.push((self.block(s)?, self.live.clone(), self.works));
                    starts.push((self.live.clone(), self.kept.clone()));
                }
                self.live.extend(&branches[0].1);
                self.kept = kept(&starts);
                let b = self.cond(b)?;
                // Both branches drop what only the condition looks at.
                self.last.clear();
                let mut texts = vec![];
                for (text, live, works) in &branches {
                    self.works = *works;
                    texts.push(self.start(&self.live, live, text));
                }
                self.works = branches.iter().any(|b| b.2);
                format!("if {b} {{\n{}}} else {{\n{}}}\n", texts[0], texts[1])
            }
            ("while", [_, b, _, .., body]) => {
                let after = self.live.clone();
                let kept_after = std::mem::take(&mut self.kept);
                needs(s, &mut self.live);
                let head = self.live.clone();
                let drops = self.drops(head.difference(&after).copied());
                self.works |= works(body);
                // What the loop reads, the next round reads again. What it only changes, nobody reads.
                let mut read = HashSet::new();
                looks(body, &mut read);
                reads(b, &mut read);
                let only = |x: &&Var| !read.contains(x) && (!after.contains(x) || kept_after.contains(x));
                self.kept = head.iter().filter(only).copied().collect();
                let body = self.block(body)?;
                let body = self.start(&head, &self.live, &body);
                let start = std::mem::replace(&mut self.live, head);
                self.kept = kept(&[(after, kept_after), (start, std::mem::take(&mut self.kept))]);
                format!("while {} {{\n{body}}}\n{drops}", self.cond(b)?)
            }
            ("assert", [_, b]) => {
                format!("if !{} {{ return Err(Stop::Assert); }}\n{}", self.cond(b)?, self.drop_last())
            }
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
                    if !self.live.remove(x) && matches!(want, Ty::Arr(..)) {
                        if self.works {
                            writeln!(text, "drop(r{i});").unwrap();
                        }
                        continue;
                    }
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
                let args = args.list()?;
                // The function only looks at these, and nobody reads them later. It should get them if it can call this one again, because
                // each level would keep one, or if it changes an array that may be the same.
                let mut arrays = vec![];
                for ((e, ty), p) in args.iter().zip(&tys).zip(&sig.params) {
                    if let Ty::Arr(..) = ty.0 {
                        let ("var", [x]) = e.node()? else { return Err(format!("{e} isn't an array")) };
                        arrays.push((self.var(x)?.0, p.0, ty.1));
                    }
                }
                let shared = |x: &Var| self.this.shared.contains(x);
                let changes = arrays.iter().any(|(x, _, borrowed)| !borrowed && shared(x));
                for (x, p, _) in arrays.iter().filter(|a| a.2 && !self.live.contains(&a.0)) {
                    let (is_ref, circle) = (self.this.refs.contains(x), sig.circle == self.this.circle);
                    if is_ref && (circle || changes) {
                        self.onward.push((Slot::Var(self.index, *x), Slot::Var(f, *p)));
                    }
                    if !is_ref && (circle || changes && shared(x)) {
                        self.lent.push(Slot::Var(f, *p));
                    }
                }
                let [before, args, after] = self.values(args, &tys, true)?;
                format!("{before}let {results} = f{f}{args}?;\n{after}{text}")
            }
            ("ret", [_, es]) => {
                self.live.clear();
                self.works = false;
                let tys: Vec<_> = self.this.rets.iter().map(|ty| (*ty, false)).collect();
                let es = es.list()?;
                let [before, results, _] = self.values(es, &tys, false)?;
                let var = |e: &Sexpr| if let ("var", [x]) = e.node().ok()? { x.num().ok() } else { None };
                self.kept = es.iter().filter_map(var).collect();
                format!("{before}return Ok({results});\n")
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

/// From the arrays in `live` and `kept` on two ways to those in `kept` before both.
fn kept(ways: &[(HashSet<Var>, HashSet<Var>)]) -> HashSet<Var> {
    let everywhere = |x: &&Var| ways.iter().all(|(live, kept)| !live.contains(x) || kept.contains(x));
    ways.iter().flat_map(|way| &way.1).filter(everywhere).copied().collect()
}

/// Adds the variables that an expression reads.
fn reads(e: &Sexpr, out: &mut HashSet<Var>) {
    match e.node() {
        Ok(("var", [x])) => out.extend(x.num::<Var>()),
        _ => e.list().into_iter().flatten().for_each(|e| reads(e, out)),
    }
}

/// Adds the variables that a statement reads, except those that it only returns. Proofs don't run.
fn looks(s: &Sexpr, out: &mut HashSet<Var>) {
    match s.node() {
        Ok(("prove", _)) => {}
        Ok(("ret", [_, es])) => {
            let es = es.list().into_iter().flatten().filter(|e| !matches!(e.node(), Ok(("var", _))));
            es.for_each(|e| reads(e, out));
        }
        Ok(("while", [_, b, _, .., body])) => {
            reads(b, out);
            looks(body, out);
        }
        Ok(("seq" | "ite", parts)) => parts.iter().for_each(|s| looks(s, out)),
        _ => reads(s, out),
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
pub(crate) fn declared(s: &Sexpr) -> Read<Vec<(Var, Ty)>> {
    let one = |v: &Sexpr| match v.list()? {
        [x, ty] => Ok((x.num()?, Ty::read(ty)?)),
        _ => Err(format!("bad variable {v}")),
    };
    s.node()?.1.iter().map(one).collect()
}

/// All functions in Rust.
#[derive(Default)]
struct Bodies {
    text: String,
    /// See [`Printer`].
    copied: Vec<Copied>,
    lent: Vec<Slot>,
    onward: Vec<(Slot, Slot)>,
}

fn bodies(funs: &[Fun]) -> Read<Bodies> {
    let mut out = Bodies::default();
    for (i, f) in funs.iter().enumerate() {
        let types = f.params.iter().chain(&f.locals).copied().collect();
        let mut printer = Printer {
            fns: funs,
            index: i,
            this: f,
            types,
            live: HashSet::new(),
            kept: HashSet::new(),
            last: BTreeSet::new(),
            label: 0,
            why: HashMap::new(),
            works: false,
            copied: vec![],
            lent: vec![],
            onward: vec![],
        };
        let body = printer.block(f.body)?;
        let body = printer.start(&f.params.iter().map(|p| p.0).collect(), &printer.live, &body);
        out.copied.append(&mut printer.copied);
        out.lent.append(&mut printer.lent);
        out.onward.append(&mut printer.onward);
        let declare = |v: &(Var, Ty)| Ok(format!("mut v{}: {}", v.0, f.rust_type(*v)?));
        let params = tuple(f.params.iter().map(declare).collect::<Read<Vec<_>>>()?.into_iter());
        let rets = tuple(f.results()?.into_iter());
        let enter = if f.calls.is_empty() { "" } else { "enter()?;\n" };
        write!(out.text, "fn f{i}<'a>{params} -> Run<{rets}> {{\n{enter}").unwrap();
        for v in &f.locals {
            writeln!(out.text, "let {} = Default::default();", declare(v)?).unwrap();
        }
        writeln!(out.text, "{body}Err(Stop::NoReturn)\n}}").unwrap();
    }
    Ok(out)
}

/// Adds the functions that a statement calls.
fn calls(s: &Sexpr, out: &mut Vec<usize>) {
    match s.node() {
        Ok(("call", [_, _, f, _])) => out.extend(f.num::<usize>()),
        Ok(("seq" | "ite" | "while", parts)) => parts.iter().for_each(|s| calls(s, out)),
        _ => {}
    }
}

/// Whether a statement can take memory or change an array.
fn works(s: &Sexpr) -> bool {
    match s.node() {
        Ok(("call" | "fill" | "store", _)) => true,
        Ok(("seq" | "ite" | "while", parts)) => parts.iter().any(works),
        _ => false,
    }
}

/// Finds `circle`: goes back from each function to its callers, and starts with those that others don't lead to.
fn circles(funs: &mut [Fun]) {
    fn visit(i: usize, next: &[Vec<usize>], seen: &mut [bool], out: &mut Vec<usize>) {
        if seen.get(i).is_some_and(|seen| !seen) {
            seen[i] = true;
            next[i].iter().for_each(|j| visit(*j, next, seen, out));
            out.push(i);
        }
    }
    let calls: Vec<_> = funs.iter().map(|f| f.calls.clone()).collect();
    let mut callers = vec![vec![]; funs.len()];
    for (i, f) in calls.iter().enumerate() {
        f.iter().for_each(|j| callers.get_mut(*j).into_iter().for_each(|c| c.push(i)));
    }
    let (mut seen, mut order) = (vec![false; funs.len()], vec![]);
    (0..funs.len()).for_each(|i| visit(i, &calls, &mut seen, &mut order));
    seen.fill(false);
    for i in order.into_iter().rev() {
        let mut found = vec![];
        visit(i, &callers, &mut seen, &mut found);
        found.into_iter().for_each(|j| funs[j].circle = i);
    }
}

/// The labels of the statements that copy an array, and why each does. One can copy several.
pub type Copies = Vec<(usize, &'static str)>;

/// The functions of a core program in Rust, `f0` and so on, and `call(i, arguments)`, which calls function `entries[i]`.
/// It takes for granted that `core` type checks, as `trothck core` makes sure. Only if it is `verified`, what is there for proofs can be left out.
pub fn functions(core: &str, entries: &[usize], verified: bool) -> Read<String> {
    Ok(functions_and_copies(core, entries, verified)?.0)
}

/// The same, with what it copies.
pub fn functions_and_copies(core: &str, entries: &[usize], verified: bool) -> Read<(String, Copies)> {
    print(core, entries, false, verified, |funs| by_number(funs, entries))
}

/// The functions that `entries` need, and what `rest` makes of them. `entries` are `start` and `step` if there is a loop around them.
fn print(
    core: &str,
    entries: &[usize],
    in_loop: bool,
    verified: bool,
    rest: impl FnOnce(&[Fun]) -> Read<String> + Send,
) -> Read<(String, Copies)> {
    crate::on_big_stack(|| {
        let mut program = sexpr::parse(core)?;
        if verified {
            program.iter_mut().for_each(unread::leave_out);
        }
        program.iter_mut().for_each(sink::sink);
        let [program] = &program[..] else { return Err("expected one program".into()) };
        let ("program", fns) = program.node()? else { return Err("expected a program".into()) };
        let mut funs = vec![];
        for f in fns {
            // The contract and the measure don't matter.
            let ("fn", [_, params, locals, rets, .., body]) = f.node()? else {
                return Err("bad function".into());
            };
            let rets: Vec<_> = declared(rets)?.into_iter().map(|v| v.1).collect();
            let mut called = vec![];
            calls(body, &mut called);
            funs.push(Fun {
                params: declared(params)?,
                locals: declared(locals)?,
                shared_rets: vec![false; rets.len()],
                rets,
                body,
                calls: called,
                circle: 0,
                refs: HashSet::new(),
                shared: HashSet::new(),
            });
        }
        let (mut reached, mut next) = (HashSet::new(), entries.to_vec());
        while let Some(i) = next.pop() {
            if reached.insert(i) {
                next.extend(&funs.get(i).ok_or("a call of no function")?.calls);
            }
        }
        // What nobody calls doesn't copy anything, and what it would do with an array doesn't matter for the others.
        let nothing = Sexpr::List(vec![Sexpr::Atom("skip".into())]);
        for (_, f) in funs.iter_mut().enumerate().filter(|(i, _)| !reached.contains(i)) {
            (f.body, f.calls) = (&nothing, vec![]);
        }
        let mut uses = Uses::default();
        for i in 0..funs.len() {
            uses.add(&funs, i, funs[i].body)?;
        }
        if let (true, &[start, step]) = (in_loop, entries) {
            // `serve` below. The input is made there, so it can have any type.
            for i in 0..funs[start].rets.len() {
                uses.returned.push((Slot::Ret(start, i), Slot::Ret(step, i)));
                uses.passed.push((Slot::Ret(step, i), Slot::Var(step, funs[step].params[i].0)));
            }
        }
        circles(&mut funs);
        // Each round can find more arrays that are copied, and more parameters that should get theirs.
        let (mut copied, mut given, mut onward, mut rounds) =
            (HashSet::new(), HashSet::new(), HashSet::new(), 0);
        let out = loop {
            borrow(&mut funs, &uses, &given, &onward);
            share(&mut funs, &uses, &copied);
            let mut found = bodies(&funs)?;
            let before = (copied.len(), given.len());
            copied.extend(found.copied.iter().map(|c| c.from));
            onward.extend(found.onward.drain(..));
            // shortcut: a program in which this goes on for longer keeps some arrays until a call returns. Raise it if a real one does.
            if rounds < 8 {
                given.extend(found.lent.drain(..));
            }
            rounds += 1;
            if before == (copied.len(), given.len()) {
                break found;
            }
        };
        let copies = out.copied.iter().map(|c| (c.label, c.why)).collect();
        Ok((out.text + &rest(&funs)?, copies))
    })
}

/// `call(i, arguments)`, which calls function `entries[i]`.
fn by_number(funs: &[Fun], entries: &[usize]) -> Read<String> {
    let mut out = String::from("pub fn call(f: usize, a: &[Val]) -> Run<Vec<Val>> {\nmatch f {\n");
    for (i, &f) in entries.iter().enumerate() {
        let sig = funs.get(f).ok_or("no such function")?;
        let arg = |(i, (x, ty)): (usize, &(Var, Ty))| match *ty {
            Ty::Int(..) => Ok(format!("a[{i}].int() as {}", rust_type(*ty, false)?)),
            Ty::Arr(lo, hi) => Ok(sig.argument(*x, format!("a[{i}].arr::<{}>()?", item(lo, hi)?))),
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
    let args = tuple(next.params.iter().enumerate().map(|(i, (x, _))| match next.refs.contains(x) {
        false if i < state => format!("s{i}"),
        _ => next.argument(*x, format!("s{i}")),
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

/// Adds Rust that writes a value to `out`, from its parts in core, `r[next]` and so on. `at` is what comes after that: `.at(i)` for
/// element `i` of an array of structs. Names only get into strings.
fn show(p: &Program, ty: &types::Ty, at: &str, next: &mut usize, rust: &mut String) {
    let is_bool = match ty {
        types::Ty::Tuple(tys) => return show_all(p, "", tys, at, next, rust),
        types::Ty::Struct(s) => {
            let tys: Vec<_> = p.structs[*s].fields.iter().map(|f| f.1.clone()).collect();
            return show_all(p, "", &tys, at, next, rust);
        }
        types::Ty::Enum(e) => return show_variant(p, *e, 0..p.enums[*e].variants.len(), at, next, rust),
        types::Ty::Arr(t)
            if matches!(**t, types::Ty::Struct(_) | types::Ty::Tuple(_) | types::Ty::Enum(_)) =>
        {
            say("[", rust);
            writeln!(rust, "for i in 0..r[{next}].ints().len() {{\nif i > 0 {{").unwrap();
            say(", ", rust);
            rust.push_str("}\n");
            show(p, t, ".at(i)", next, rust);
            rust.push_str("}\n");
            return say("]", rust);
        }
        types::Ty::Arr(t) => **t == types::Ty::Bool,
        t => *t == types::Ty::Bool,
    };
    writeln!(rust, "r[{next}]{at}.show({is_bool}, out)?;").unwrap();
    *next += 1;
}

fn say(text: &str, rust: &mut String) {
    writeln!(rust, "out.write_all({text:?}.as_bytes())?;").unwrap();
}

fn show_all(p: &Program, name: &str, tys: &[types::Ty], at: &str, next: &mut usize, rust: &mut String) {
    say(&format!("{name}("), rust);
    for (i, ty) in tys.iter().enumerate() {
        if i > 0 {
            say(", ", rust);
        }
        show(p, ty, at, next, rust);
    }
    say(")", rust);
}

/// The parts of a value that is one of these variants of enum `e`: which half, and then both halves.
fn show_variant(
    p: &Program,
    e: usize,
    variants: Range<usize>,
    at: &str,
    next: &mut usize,
    rust: &mut String,
) {
    if variants.len() == 1 {
        let (name, tys) = &p.enums[e].variants[variants.start];
        let name = format!("{}::{name}", p.enums[e].name);
        return if tys.is_empty() { say(&name, rust) } else { show_all(p, &name, tys, at, next, rust) };
    }
    let [a, b] = halves(variants);
    writeln!(rust, "if r[{next}]{at}.int() == 0 {{").unwrap();
    *next += 1;
    show_variant(p, e, a, at, next, rust);
    rust.push_str("} else {\n");
    show_variant(p, e, b, at, next, rust);
    rust.push_str("}\n");
}

/// The Rust text of a whole program that is verified, and what it copies.
fn text(p: &Program, entry: Entry, core: &str) -> Read<(String, Copies)> {
    let main = match entry {
        Entry::Main(main) => main,
        Entry::Loop(start, step) => {
            let (part, copies) = print(core, &[start, step], true, true, |funs| serve(funs, start, step))?;
            let start = "fn main() -> std::process::ExitCode {\nstart(&[], |_| p0::serve())\n}\n";
            return Ok((program(&[part], start), copies));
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
    show(p, &f.ret, "", &mut 0, &mut lines);
    let start = format!(
        "fn show(r: &[Val], out: &mut dyn std::io::Write) -> std::io::Result<()> {{\n{lines}Ok(())\n}}\n\
         fn main() -> std::process::ExitCode {{\nstart(&[{params}], |a| Ok(print(&p0::call(0, a)?, show)))\n}}\n"
    );
    let (part, copies) = functions_and_copies(core, &[main], true)?;
    Ok((program(&[part], &start), copies))
}

/// Moves a finished program to `to`, which is replaced in one step or left as it was.
fn place(from: &Path, to: &Path) -> Read<()> {
    // If this process opens the program to write it, a child that another thread starts just then can hold it open, and Linux doesn't run a
    // program that somebody can write ("Text file busy"). To another disk it has to be copied. The tests don't do that, and `troth build`
    // doesn't run the program.
    if std::fs::rename(from, to).is_ok() {
        return Ok(());
    }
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

/// The Rust text for a program that `trothck` has accepted, and each place in the source where it copies an array, in order.
pub fn rust(compiled: &Compiled, entry: Entry, checker: &Checker) -> Read<(String, Vec<Diag>)> {
    let (text, copies) = text(&compiled.program, entry, &checker.core(&compiled.tree)?)?;
    let diag = |(label, why): (usize, _)| {
        let span = *compiled.spans.get(label).ok_or(format!("trothck core: there is no place {label}"))?;
        Ok(Diag { code: "array-copied", message: format!("this copies an array, because {why}"), span })
    };
    let mut places: Vec<Diag> = copies.into_iter().map(diag).collect::<Read<_>>()?;
    places.sort_by_key(|d| d.span.start);
    places.dedup_by_key(|d| d.span.start);
    Ok((text, places))
}
