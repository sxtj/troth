//! Reference interpreter for the typed surface tree. It shares nothing with `tree.rs`, on purpose:
//! comparing this with what `trothck` makes of the source tree is how the front end and the definitions are tested.
//! It passes `&mut` arguments by reference, while the source tree copies them in and out.

use crate::ast::BinOp;
use crate::diag::Span;
use crate::lexer::{Tok, lex};
use crate::types::{Arg, Arm, Block, Do, Expr, Fn, Kind, Place, Program, Stmt, Ty};
use std::fmt::{self, Display};
use std::sync::Arc;

/// Limit on nested calls and expressions together. More is reported as `Fuel`.
const MAX_DEPTH: usize = 20_000;

/// Limit on the length of an array that a program creates. `trothck run` has the same one.
pub const MAX_ARRAY: usize = 10_000;

const MAX_CALLS: usize = 1000;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    Int(i128),
    Bool(bool),
    Arr(Arc<Vec<Value>>),
    /// A tuple, or the fields of a struct.
    Tuple(Vec<Value>),
    /// The number of a variant, its name and its fields.
    Variant(usize, String, Vec<Value>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Overflow,
    DivZero,
    Bounds,
    Assert,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The result, and the final values of the `&mut` parameters.
    Done(Value, Vec<Value>),
    Fault(Fault, Span),
    Fuel,
    /// The program creates an array with more than `MAX_ARRAY` elements.
    Limit,
}

/// Why a specification has no value here. Both are limits of this interpreter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecErr {
    /// An integer left the range of `i128`.
    Overflow,
    Fuel,
}

pub struct Run {
    pub outcome: Outcome,
    pub requires: Result<bool, SpecErr>,
    /// Whether it has an index outside of its array, for these arguments.
    pub requires_outside: bool,
    /// `None` if the function didn't return.
    pub ensures: Option<Result<bool, SpecErr>>,
    /// Specifications that were false or had an index outside of its array, in any function, if the run was asked to
    /// check them.
    pub violations: Vec<Span>,
    /// How many calls with `&mut` arguments returned, how many of them had an element of an array there, and how many one of
    /// an array of structs, or a part of one.
    pub borrows: usize,
    pub elements: usize,
    pub rows: usize,
}

impl Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let join = |vs: &[Value]| vs.iter().map(Value::to_string).collect::<Vec<_>>().join(", ");
        match self {
            Value::Int(n) => write!(f, "{n}"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Arr(vs) => write!(f, "[{}]", join(vs)),
            Value::Tuple(vs) => write!(f, "({})", join(vs)),
            Value::Variant(_, name, vs) if vs.is_empty() => f.write_str(name),
            Value::Variant(_, name, vs) => write!(f, "{name}({})", join(vs)),
        }
    }
}

impl Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Fault::Overflow => "overflow",
            Fault::DivZero => "div-zero",
            Fault::Bounds => "bounds",
            Fault::Assert => "assert",
        })
    }
}

/// The values as the lowered program sees them, in the format of `trothck run`.
pub fn core_text<'a>(p: &Program, values: impl IntoIterator<Item = (&'a Value, &'a Ty)>) -> String {
    let mut out = vec![];
    values.into_iter().for_each(|(v, ty)| core_values(p, Some(v), ty, &mut out));
    out.join(" ")
}

/// `None` is what stands for the fields of a variant that the value isn't: zeros and empty arrays.
fn core_values(p: &Program, v: Option<&Value>, ty: &Ty, out: &mut Vec<String>) {
    let mut fields = |vs: Option<&Vec<Value>>, tys: &mut dyn Iterator<Item = &Ty>| {
        tys.enumerate().for_each(|(i, ty)| core_values(p, vs.map(|vs| &vs[i]), ty, out));
    };
    match (ty, v) {
        (Ty::Tuple(tys), Some(Value::Tuple(vs))) => fields(Some(vs), &mut tys.iter()),
        (Ty::Tuple(tys), _) => fields(None, &mut tys.iter()),
        (Ty::Struct(s), Some(Value::Tuple(vs))) => {
            fields(Some(vs), &mut p.structs[*s].fields.iter().map(|f| &f.1))
        }
        (Ty::Struct(s), _) => fields(None, &mut p.structs[*s].fields.iter().map(|f| &f.1)),
        (Ty::Enum(e), v) => {
            let v = if let Some(Value::Variant(i, _, vs)) = v { Some((*i, vs)) } else { None };
            core_variants(p, v, &p.enums[*e].variants, out);
        }
        (Ty::Arr(elem), v) if matches!(**elem, Ty::Struct(_) | Ty::Tuple(_) | Ty::Enum(_)) => {
            // One array for each integer of an element, and none has an element if there is no value.
            let texts = |v| {
                let mut one = vec![];
                core_values(p, v, elem, &mut one);
                one
            };
            let mut columns = vec![String::from("(arr"); texts(None).len()];
            if let Some(Value::Arr(vs)) = v {
                for v in vs.iter() {
                    columns.iter_mut().zip(texts(Some(v))).for_each(|(c, one)| *c += &format!(" {one}"));
                }
            }
            out.extend(columns.into_iter().map(|c| c + ")"));
        }
        (Ty::Arr(_), Some(Value::Arr(vs))) => {
            let items = vs.iter().map(|v| format!(" {}", scalar_text(v))).collect::<String>();
            out.push(format!("(arr{items})"));
        }
        (Ty::Arr(_), _) => out.push("(arr)".into()),
        (_, v) => out.push(v.map_or("0".into(), scalar_text)),
    }
}

/// One of `variants`, with its position and fields: whether it is in the second half, and then both halves.
fn core_variants(
    p: &Program,
    v: Option<(usize, &Vec<Value>)>,
    variants: &[(String, Vec<Ty>)],
    out: &mut Vec<String>,
) {
    if let [(_, tys)] = variants {
        for (i, ty) in tys.iter().enumerate() {
            core_values(p, v.map(|v| &v.1[i]), ty, out);
        }
        return;
    }
    let half = variants.len() / 2;
    let second = v.is_some_and(|v| v.0 >= half);
    out.push((second as u8).to_string());
    core_variants(p, v.filter(|_| !second), &variants[..half], out);
    core_variants(p, v.filter(|_| second).map(|v| (v.0 - half, v.1)), &variants[half..], out);
}

fn scalar_text(v: &Value) -> String {
    if let Value::Bool(b) = v { (*b as u8).to_string() } else { v.to_string() }
}

/// Reads a literal of type `ty`: an integer, a boolean or an array such as `[1,2]`.
pub fn parse_value(text: &str, ty: &Ty) -> Result<Value, String> {
    let bad = || format!("`{text}` isn't a valid argument here");
    let toks: Vec<Tok> = lex(text).map_err(|_| bad())?.into_iter().map(|t| t.0).collect();
    let scalar = |toks: &[Tok], ty: &Ty| {
        let value = match (toks, ty) {
            ([Tok::Int(n)], Ty::Int(..)) => Value::Int(*n),
            ([Tok::Sym("-"), Tok::Int(n)], Ty::Int(..)) => Value::Int(-n),
            ([Tok::Sym(b @ ("true" | "false"))], Ty::Bool) => Value::Bool(*b == "true"),
            _ => return Err(bad()),
        };
        match (&value, ty) {
            (Value::Int(n), Ty::Int(lo, hi)) if !(lo..=hi).contains(&n) => {
                Err(format!("`{n}` isn't between {lo} and {hi}"))
            }
            _ => Ok(value),
        }
    };
    let one = if let Ty::Arr(elem) = ty { elem } else { ty };
    match (&toks[..toks.len() - 1], ty) {
        _ if matches!(one, Ty::Struct(_) | Ty::Enum(_) | Ty::Tuple(_)) => {
            Err("struct, enum and tuple arguments aren't supported".into())
        }
        ([Tok::Sym("["), Tok::Sym("]")], Ty::Arr(_)) => Ok(Value::Arr(Arc::default())),
        ([Tok::Sym("["), items @ .., Tok::Sym("]")], Ty::Arr(elem)) => {
            let items = items.split(|t| *t == Tok::Sym(","));
            Ok(Value::Arr(Arc::new(items.map(|i| scalar(i, elem)).collect::<Result<_, _>>()?)))
        }
        (toks, ty) => scalar(toks, ty),
    }
}

/// Reads the arguments for a call of `f`, in the order of the source, and returns them in the order of its variables.
pub fn parse_args(f: &Fn, args: &[&str]) -> Result<Vec<Value>, String> {
    if args.len() != f.params {
        return Err(format!("`{}` takes {} arguments, not {}", f.name, f.params, args.len()));
    }
    let mut values = vec![unit(); f.params];
    for (text, &x) in args.iter().zip(&f.order) {
        values[x] = parse_value(text, &f.vars[x].ty)?;
    }
    Ok(values)
}

/// Runs function `f`. `args` must have the types of its parameters, the `&mut` ones last. Every step costs one `fuel`, and
/// creating, copying or comparing an array costs its length, which also bounds the memory.
pub fn run(p: &Program, f: usize, args: Vec<Value>, fuel: u64, check_specs: bool) -> Run {
    crate::on_big_stack(|| {
        let f = &p.fns[f];
        let (mut m, frame) = Machine::new(p, f, args, fuel, check_specs);
        let requires = m.all(&f.requires, frame, false);
        let requires_outside = m.outside;
        if requires == Ok(true) {
            // They are true, so this is about their indices.
            m.check(&f.requires, frame);
        }
        // Contracts of the outermost call have their own budget.
        m.fuel = fuel;
        let (outcome, ensures) = match m.body(f, frame) {
            Ok(v) => {
                m.fuel = fuel;
                let ensures = m.all(&f.ensures, frame, true);
                (Outcome::Done(v, m.finals(f)), Some(ensures))
            }
            Err(Stop::Fault(fault, span)) => (Outcome::Fault(fault, span), None),
            Err(Stop::Limit) => (Outcome::Limit, None),
            Err(Stop::Fuel | Stop::Return(_)) => (Outcome::Fuel, None),
        };
        Run {
            outcome,
            requires,
            requires_outside,
            ensures,
            violations: m.violations,
            borrows: m.borrows,
            elements: m.elements,
            rows: m.rows,
        }
    })
}

/// What `sample.rs` learns from a run.
pub struct Trace {
    /// Functions that were called, with their arguments.
    pub calls: Vec<(usize, Vec<Value>)>,
    /// If it returned, the result and the final values of the `&mut` parameters.
    pub end: Vec<Value>,
}

/// As `run`, on the stack of the caller. `None` if `requires` is false.
pub fn trace(p: &Program, f: usize, args: Vec<Value>, fuel: u64) -> Option<Trace> {
    let f = &p.fns[f];
    let (mut m, frame) = Machine::new(p, f, args, fuel, false);
    if m.all(&f.requires, frame, false) == Ok(false) {
        return None;
    }
    m.calls = Some(vec![]);
    let end = m.body(f, frame).map_or(vec![], |v| [vec![v], m.finals(f)].concat());
    Some(Trace { calls: m.calls.unwrap_or_default(), end })
}

/// A value of enum `e`.
pub fn variant(p: &Program, e: usize, i: usize, fields: Vec<Value>) -> Value {
    let e = &p.enums[e];
    Value::Variant(i, format!("{}::{}", e.name, e.variants[i].0), fields)
}

enum Stop {
    Fault(Fault, Span),
    Fuel,
    Limit,
    Return(Value),
}

/// Where data is: in a variable of the call that owns it, at the end of a path of fields. One of them can be an index.
#[derive(Clone)]
struct Addr {
    frame: usize,
    var: usize,
    path: Vec<usize>,
}

impl Addr {
    /// Whether one is the other, or in it.
    fn overlaps(&self, other: &Addr) -> bool {
        let n = self.path.len().min(other.path.len());
        (self.frame, self.var, &self.path[..n]) == (other.frame, other.var, &other.path[..n])
    }
}

#[derive(Clone)]
enum Var {
    Own(Value),
    /// A `&mut` parameter. The data belongs to a call further out, never to another reference.
    Ref(Addr),
}

struct Frame {
    vars: Vec<Var>,
    /// Arguments, for `old`.
    entry: Vec<Value>,
    result: Value,
}

impl Frame {
    /// For a new variable.
    fn set(&mut self, var: usize, v: Value) {
        if self.vars.len() <= var {
            self.vars.resize(var + 1, Var::Own(unit()));
        }
        self.vars[var] = Var::Own(v);
    }
}

struct Machine<'a> {
    p: &'a Program,
    /// The calls that are running, the outermost first.
    frames: Vec<Frame>,
    fuel: u64,
    depth: usize,
    check_specs: bool,
    /// Whether a specification had an index outside of its array since `all` started.
    outside: bool,
    violations: Vec<Span>,
    borrows: usize,
    elements: usize,
    rows: usize,
    /// The first `MAX_CALLS` calls, if somebody wants to know.
    calls: Option<Vec<(usize, Vec<Value>)>>,
}

/// The frame of the variables that the `&mut` parameters of the outermost call refer to.
const OUTSIDE: usize = 0;

fn unit() -> Value {
    Value::Tuple(vec![])
}

fn int(v: Value) -> i128 {
    let Value::Int(n) = v else { unreachable!("type checked") };
    n
}

fn truth(v: Value) -> bool {
    let Value::Bool(b) = v else { unreachable!("type checked") };
    b
}

fn array(v: Value) -> Arc<Vec<Value>> {
    let Value::Arr(vs) = v else { unreachable!("type checked") };
    vs
}

fn component(v: Value, i: usize) -> Value {
    let Value::Tuple(mut vs) = v else { unreachable!("type checked") };
    vs.swap_remove(i)
}

/// The number of array elements in `v`.
fn elements(v: &Value) -> usize {
    match v {
        Value::Arr(vs) => vs.len(),
        Value::Tuple(vs) | Value::Variant(_, _, vs) => vs.iter().map(elements).sum(),
        _ => 0,
    }
}

fn compare(op: BinOp, a: &Value, b: &Value) -> bool {
    match (op, a, b) {
        (BinOp::Eq, a, b) => a == b,
        (BinOp::Ne, a, b) => a != b,
        (BinOp::Lt, Value::Int(a), Value::Int(b)) => a < b,
        (BinOp::Le, Value::Int(a), Value::Int(b)) => a <= b,
        (BinOp::Gt, Value::Int(a), Value::Int(b)) => a > b,
        (BinOp::Ge, Value::Int(a), Value::Int(b)) => a >= b,
        (BinOp::Perm, Value::Arr(a), Value::Arr(b)) => {
            let sorted = |vs: &[Value]| {
                let mut vs = vs.to_vec();
                vs.sort_unstable();
                vs
            };
            a.len() == b.len() && sorted(a) == sorted(b)
        }
        _ => unreachable!("type checked"),
    }
}

/// `None` if the result isn't an `i128`. The divisor isn't zero.
fn arith(op: BinOp, a: i128, b: i128) -> Option<i128> {
    match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        BinOp::Rem => a.checked_rem(b),
        _ => unreachable!("not arithmetic"),
    }
}

/// The arm for a value, after giving its variables their values.
fn enter<'a>(arms: &'a [Arm], v: Value, fr: &mut Frame) -> &'a Block {
    let Value::Variant(i, _, fields) = v else { unreachable!("type checked") };
    let arm = arms.iter().find(|a| a.variant.is_none_or(|v| v == i)).expect("type checked");
    // There are none in a `_` arm.
    arm.vars.iter().zip(fields).for_each(|(x, v)| fr.set(*x, v));
    &arm.body
}

impl<'a> Machine<'a> {
    /// Ready to run the body of `f` in the frame that it returns.
    fn new(p: &'a Program, f: &Fn, mut args: Vec<Value>, fuel: u64, check_specs: bool) -> (Self, usize) {
        let mut m = Machine {
            p,
            fuel,
            depth: 0,
            check_specs,
            violations: vec![],
            borrows: 0,
            elements: 0,
            rows: 0,
            calls: None,
            frames: vec![],
            outside: false,
        };
        m.frame(args.split_off(f.vals), vec![]);
        let refs = (0..f.params - f.vals).map(|var| Addr { frame: OUTSIDE, var, path: vec![] });
        let frame = m.frame(args, refs.collect());
        (m, frame)
    }

    /// The final values of the `&mut` parameters of the outermost call.
    fn finals(&mut self, f: &Fn) -> Vec<Value> {
        (0..f.params - f.vals).map(|var| self.load(OUTSIDE, var)).collect()
    }

    /// Starts a call and returns its number.
    fn frame(&mut self, args: Vec<Value>, refs: Vec<Addr>) -> usize {
        let mut entry = args.clone();
        for a in &refs {
            entry.push(self.at(a).clone());
        }
        let vars = args.into_iter().map(Var::Own).chain(refs.into_iter().map(Var::Ref)).collect();
        self.frames.push(Frame { vars, entry, result: unit() });
        self.frames.len() - 1
    }

    fn at(&mut self, a: &Addr) -> &mut Value {
        let Var::Own(v) = &mut self.frames[a.frame].vars[a.var] else { unreachable!("see `Var::Ref`") };
        a.path.iter().fold(v, |v, &i| match v {
            Value::Tuple(vs) => &mut vs[i],
            Value::Arr(vs) => &mut Arc::make_mut(vs)[i],
            _ => unreachable!("type checked"),
        })
    }

    /// Without the index of the place.
    fn address(&self, place: &Place, fr: usize) -> Addr {
        let mut a = match &self.frames[fr].vars[place.var] {
            Var::Own(_) => Addr { frame: fr, var: place.var, path: vec![] },
            Var::Ref(a) => a.clone(),
        };
        a.path.extend(&place.path);
        a
    }

    fn load(&mut self, fr: usize, var: usize) -> Value {
        match &self.frames[fr].vars[var] {
            Var::Own(v) => v.clone(),
            Var::Ref(a) => {
                let a = a.clone();
                self.at(&a).clone()
            }
        }
    }

    /// What an index outside of an array gives in a specification: 0 in every place, and the first variant of an enum.
    fn zero(&self, ty: &Ty) -> Value {
        match ty {
            Ty::Bool => Value::Bool(false),
            Ty::Struct(s) => {
                Value::Tuple(self.p.structs[*s].fields.iter().map(|f| self.zero(&f.1)).collect())
            }
            Ty::Tuple(tys) => Value::Tuple(tys.iter().map(|t| self.zero(t)).collect()),
            Ty::Enum(e) => {
                let fields = &self.p.enums[*e].variants[0].1;
                self.variant(ty, 0, fields.iter().map(|t| self.zero(t)).collect())
            }
            _ => Value::Int(0),
        }
    }

    fn variant(&self, ty: &Ty, i: usize, fields: Vec<Value>) -> Value {
        let Ty::Enum(e) = ty else { unreachable!("type checked") };
        variant(self.p, *e, i, fields)
    }

    fn step(&mut self) -> bool {
        self.depth < MAX_DEPTH && self.pay(1)
    }

    fn pay(&mut self, cost: usize) -> bool {
        let ok = self.fuel >= cost as u64;
        self.fuel = self.fuel.saturating_sub(cost as u64);
        ok
    }

    fn body(&mut self, f: &Fn, frame: usize) -> Result<Value, Stop> {
        let v = match self.block(&f.body, frame) {
            Ok(v) | Err(Stop::Return(v)) => v,
            Err(stop) => return Err(stop),
        };
        self.frames[frame].result = v.clone();
        Ok(v)
    }

    fn block(&mut self, b: &Block, fr: usize) -> Result<Value, Stop> {
        for s in &b.stmts {
            self.stmt(s, fr)?;
        }
        b.tail.as_ref().map_or(Ok(unit()), |e| self.eval(e, fr))
    }

    fn stmt(&mut self, s: &Stmt, fr: usize) -> Result<(), Stop> {
        if !self.step() {
            return Err(Stop::Fuel);
        }
        match &s.kind {
            Do::Let(vars, init) => {
                let v = self.eval(init, fr)?;
                match (&vars[..], v) {
                    ([x], v) => self.frames[fr].set(*x, v),
                    (xs, Value::Tuple(vs)) => {
                        xs.iter().zip(vs).for_each(|(x, v)| self.frames[fr].set(*x, v));
                    }
                    _ => unreachable!("type checked"),
                }
            }
            Do::Assign(place, e) => self.assign(place, e, fr, s.span)?,
            Do::Expr(e) => {
                self.eval(e, fr)?;
            }
            Do::While { cond, invariants, body, .. } => loop {
                self.check(invariants, fr);
                if !truth(self.eval(cond, fr)?) {
                    break;
                }
                self.block(body, fr)?;
            },
            Do::Return(e) => {
                let v = e.as_ref().map_or(Ok(unit()), |e| self.eval(e, fr))?;
                return Err(Stop::Return(v));
            }
            Do::Assert(e) => {
                if !truth(self.eval(e, fr)?) {
                    return Err(Stop::Fault(Fault::Assert, s.span));
                }
            }
            Do::Prove(e) => self.check(std::slice::from_ref(e), fr),
        }
        Ok(())
    }

    fn assign(&mut self, place: &Place, e: &Expr, fr: usize, span: Span) -> Result<(), Stop> {
        let index = place.index.as_ref().map(|i| self.eval(i, fr)).transpose()?.map(int);
        let v = self.eval(e, fr)?;
        let a = self.address(place, fr);
        let mut a = if let Some(i) = index { self.element(a, i, span)? } else { a };
        a.path.extend(&place.part);
        *self.at(&a) = v;
        Ok(())
    }

    /// An element of the array at `a`. If the array has other owners, it gets a copy of its own, which `at` doesn't pay for.
    fn element(&mut self, mut a: Addr, i: i128, span: Span) -> Result<Addr, Stop> {
        let Value::Arr(vs) = self.at(&a) else { unreachable!("type checked") };
        let i = usize::try_from(i).ok().filter(|i| *i < vs.len());
        let i = i.ok_or(Stop::Fault(Fault::Bounds, span))?;
        let copied = if Arc::strong_count(vs) > 1 { vs.len() } else { 0 };
        if !self.pay(copied) {
            return Err(Stop::Fuel);
        }
        let Value::Arr(vs) = self.at(&a) else { unreachable!("type checked") };
        Arc::make_mut(vs);
        a.path.push(i);
        Ok(a)
    }

    /// The arguments by value and the places of a call. Places are found after all arguments are evaluated.
    fn args(&mut self, args: &[Arg], fr: usize, span: Span) -> Result<(Vec<Value>, Vec<Addr>), Stop> {
        let (mut values, mut places, mut refs) = (vec![], vec![], vec![]);
        for arg in args {
            match arg {
                Arg::Value(e) => values.push(self.eval(e, fr)?),
                Arg::Place(p) => {
                    let index = p.index.as_ref().map(|i| self.eval(i, fr)).transpose()?;
                    places.push((p, index.map(int)));
                }
            }
        }
        for (p, index) in places {
            let a = self.address(p, fr);
            let mut a = if let Some(i) = index { self.element(a, i, span)? } else { a };
            a.path.extend(&p.part);
            refs.push(a);
        }
        // What overlaps for any index is refused before the program runs.
        if (1..refs.len()).any(|i| refs[..i].iter().any(|a| a.overlaps(&refs[i]))) {
            return Err(Stop::Fault(Fault::Assert, span));
        }
        Ok((values, refs))
    }

    fn eval(&mut self, e: &Expr, fr: usize) -> Result<Value, Stop> {
        if !self.step() {
            return Err(Stop::Fuel);
        }
        self.depth += 1;
        let v = self.eval_kind(e, fr);
        self.depth -= 1;
        v
    }

    fn eval_all(&mut self, es: &[Expr], fr: usize) -> Result<Vec<Value>, Stop> {
        es.iter().map(|e| self.eval(e, fr)).collect()
    }

    fn eval_kind(&mut self, e: &Expr, fr: usize) -> Result<Value, Stop> {
        let fault = |f| Err(Stop::Fault(f, e.span));
        let fit = |n: Option<i128>| match (n, &e.ty) {
            (Some(n), Ty::Int(lo, hi)) if (lo..=hi).contains(&&n) => Ok(Value::Int(n)),
            _ => fault(Fault::Overflow),
        };
        Ok(match &e.kind {
            Kind::Int(n) => Value::Int(*n),
            Kind::Bool(b) => Value::Bool(*b),
            Kind::Var(v) => self.load(fr, *v),
            Kind::Neg(a) => fit(int(self.eval(a, fr)?).checked_neg())?,
            Kind::Not(a) => Value::Bool(!truth(self.eval(a, fr)?)),
            Kind::Bin(BinOp::And, a, b) => Value::Bool(truth(self.eval(a, fr)?) && truth(self.eval(b, fr)?)),
            Kind::Bin(BinOp::Or, a, b) => Value::Bool(truth(self.eval(a, fr)?) || truth(self.eval(b, fr)?)),
            Kind::Bin(op, a, b) => {
                let x = self.eval(a, fr)?;
                let y = self.eval(b, fr)?;
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => fit(arith(*op, int(x), int(y)))?,
                    BinOp::Div | BinOp::Rem => {
                        let (x, y) = (int(x), int(y));
                        if y == 0 {
                            return fault(Fault::DivZero);
                        }
                        // A remainder also faults if the quotient doesn't fit.
                        fit(arith(BinOp::Div, x, y))?;
                        fit(arith(*op, x, y))?
                    }
                    _ => Value::Bool(compare(*op, &x, &y)),
                }
            }
            Kind::Cast(a) => fit(Some(int(self.eval(a, fr)?)))?,
            Kind::Field(a, i) => component(self.eval(a, fr)?, *i),
            Kind::Index(a, i) => {
                let vs = array(self.eval(a, fr)?);
                let i = int(self.eval(i, fr)?);
                match usize::try_from(i).ok().and_then(|i| vs.get(i)) {
                    Some(v) => v.clone(),
                    None => return fault(Fault::Bounds),
                }
            }
            Kind::Len(a) => Value::Int(array(self.eval(a, fr)?).len() as i128),
            Kind::Call(f, args) => {
                let (values, refs) = self.args(args, fr, e.span)?;
                let callee = self.frame(values, refs);
                if let Some(calls) = self.calls.as_mut().filter(|calls| calls.len() < MAX_CALLS) {
                    calls.push((*f, self.frames[callee].entry.clone()));
                }
                let f = &self.p.fns[*f];
                self.check(&f.requires, callee);
                let v = self.body(f, callee)?;
                self.check(&f.ensures, callee);
                self.frames.pop();
                let mut places =
                    args.iter().filter_map(|a| if let Arg::Place(p) = a { Some(p) } else { None });
                self.elements += places.clone().any(|p| p.index.is_some()) as usize;
                let is_row = |(p, x): (&Place, &crate::types::Var)| {
                    p.index.is_some() && !(p.part.is_empty() && matches!(x.ty, Ty::Bool | Ty::Int(..)))
                };
                self.rows += places.clone().zip(&f.vars[f.vals..]).any(is_row) as usize;
                self.borrows += places.next().is_some() as usize;
                v
            }
            Kind::Tuple(es) => Value::Tuple(self.eval_all(es, fr)?),
            Kind::Array(es) if es.len() > MAX_ARRAY => return Err(Stop::Limit),
            Kind::Array(es) => Value::Arr(Arc::new(self.eval_all(es, fr)?)),
            Kind::Fill(x, n) => {
                let x = self.eval(x, fr)?;
                let n = int(self.eval(n, fr)?);
                if !(0..=i64::MAX as i128).contains(&n) {
                    return fault(Fault::Overflow);
                }
                let n = usize::try_from(n).ok().filter(|n| *n <= MAX_ARRAY).ok_or(Stop::Limit)?;
                if !self.pay(n) {
                    return Err(Stop::Fuel);
                }
                Value::Arr(Arc::new(vec![x; n]))
            }
            Kind::Struct(fields) => {
                let mut vs = vec![unit(); fields.len()];
                for (i, e) in fields {
                    vs[*i] = self.eval(e, fr)?;
                }
                Value::Tuple(vs)
            }
            Kind::Variant(i, fields) => {
                let fields = self.eval_all(fields, fr)?;
                self.variant(&e.ty, *i, fields)
            }
            Kind::Match(value, arms) => {
                let v = self.eval(value, fr)?;
                let body = enter(arms, v, &mut self.frames[fr]);
                self.block(body, fr)?
            }
            Kind::If(c, a, b) => {
                if truth(self.eval(c, fr)?) {
                    self.block(a, fr)?
                } else {
                    b.as_ref().map_or(Ok(unit()), |b| self.block(b, fr))?
                }
            }
            Kind::Old(_) | Kind::Final(_) | Kind::Result | Kind::SpecCall(..) | Kind::Quant { .. } => {
                unreachable!("only in specifications")
            }
        })
    }

    /// Records the clauses that are false or have an index outside of its array, if the run was asked to check them.
    fn check(&mut self, clauses: &[Expr], fr: usize) {
        if self.check_specs {
            for c in clauses {
                if self.all(std::slice::from_ref(c), fr, true) == Ok(false) {
                    self.violations.push(c.span);
                }
            }
        }
    }

    /// Whether all are true, and, if `inside`, have no index outside of its array.
    fn all(&mut self, clauses: &[Expr], fr: usize, inside: bool) -> Result<bool, SpecErr> {
        self.outside = false;
        for c in clauses {
            if !truth(self.spec(c, fr)?) || inside && self.outside {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn spec(&mut self, e: &Expr, fr: usize) -> Result<Value, SpecErr> {
        if !self.step() {
            return Err(SpecErr::Fuel);
        }
        self.depth += 1;
        let v = self.spec_kind(e, fr);
        self.depth -= 1;
        v
    }

    fn spec_kind(&mut self, e: &Expr, fr: usize) -> Result<Value, SpecErr> {
        let fit = |n: Option<i128>| n.map(Value::Int).ok_or(SpecErr::Overflow);
        Ok(match &e.kind {
            Kind::Int(n) => Value::Int(*n),
            Kind::Bool(b) => Value::Bool(*b),
            Kind::Var(v) | Kind::Final(v) => self.load(fr, *v),
            Kind::Old(v) => self.frames[fr].entry[*v].clone(),
            Kind::Result => self.frames[fr].result.clone(),
            Kind::Neg(a) => fit(int(self.spec(a, fr)?).checked_neg())?,
            Kind::Not(a) => Value::Bool(!truth(self.spec(a, fr)?)),
            Kind::Bin(op, a, b) => {
                let x = self.spec(a, fr)?;
                match (op, &x) {
                    (BinOp::And, Value::Bool(false)) => return Ok(x),
                    (BinOp::Or, Value::Bool(true)) => return Ok(x),
                    (BinOp::Imp, Value::Bool(false)) => return Ok(Value::Bool(true)),
                    _ => {}
                }
                let y = self.spec(b, fr)?;
                match op {
                    BinOp::And | BinOp::Or | BinOp::Imp => y,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                        fit(arith(*op, int(x), int(y)))?
                    }
                    _ if !self.pay(elements(&x)) => return Err(SpecErr::Fuel),
                    _ => Value::Bool(compare(*op, &x, &y)),
                }
            }
            Kind::Field(a, i) => component(self.spec(a, fr)?, *i),
            Kind::Index(a, i) => {
                let vs = array(self.spec(a, fr)?);
                let i = int(self.spec(i, fr)?);
                let element = usize::try_from(i).ok().and_then(|i| vs.get(i).cloned());
                self.outside |= element.is_none();
                element.unwrap_or_else(|| self.zero(&e.ty))
            }
            Kind::Len(a) => Value::Int(array(self.spec(a, fr)?).len() as i128),
            Kind::SpecCall(f, args) => {
                let args: Vec<Value> = args.iter().map(|a| self.spec(a, fr)).collect::<Result<_, _>>()?;
                let callee = self.frame(args, vec![]);
                let v = self.spec(&self.p.specs[*f].body, callee);
                self.frames.pop();
                v?
            }
            Kind::Tuple(es) => Value::Tuple(es.iter().map(|e| self.spec(e, fr)).collect::<Result<_, _>>()?),
            Kind::Struct(fields) => {
                let mut vs = vec![unit(); fields.len()];
                for (i, e) in fields {
                    vs[*i] = self.spec(e, fr)?;
                }
                Value::Tuple(vs)
            }
            Kind::Variant(i, fields) => {
                let fields = fields.iter().map(|e| self.spec(e, fr)).collect::<Result<_, _>>()?;
                self.variant(&e.ty, *i, fields)
            }
            Kind::Match(value, arms) => {
                let v = self.spec(value, fr)?;
                let body = enter(arms, v, &mut self.frames[fr]);
                self.spec(body.tail.as_ref().expect("type checked"), fr)?
            }
            Kind::If(c, a, b) => {
                let taken = if truth(self.spec(c, fr)?) { Some(a) } else { b.as_ref() };
                self.spec(taken.and_then(|b| b.tail.as_ref()).expect("type checked"), fr)?
            }
            Kind::Quant { forall, var, lo, hi, body } => {
                let (lo, hi) = (int(self.spec(lo, fr)?), int(self.spec(hi, fr)?));
                let mut value = *forall;
                // Goes on after the value is certain, because an index may be outside later.
                for k in lo..hi {
                    self.frames[fr].set(*var, Value::Int(k));
                    if truth(self.spec(body, fr)?) != *forall {
                        value = !forall;
                    }
                }
                Value::Bool(value)
            }
            Kind::Cast(_) | Kind::Call(..) | Kind::Array(_) | Kind::Fill(..) => {
                unreachable!("only in code")
            }
        })
    }
}
