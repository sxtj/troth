//! Reference interpreter for the typed surface tree. It shares nothing with `tree.rs`, on purpose:
//! comparing this with what `trothck` makes of the source tree is how the front end and the definitions are tested.

use crate::ast::BinOp;
use crate::diag::Span;
use crate::lexer::{Tok, lex};
use crate::types::{Arm, Block, Do, Expr, Fn, Kind, Place, Program, Stmt, Ty};
use std::fmt::{self, Display};
use std::sync::Arc;

/// Limit on nested calls and expressions together. More is reported as `Fuel`.
const MAX_DEPTH: usize = 20_000;

/// Limit on the length of an array that a program creates. `trothck run` has the same one.
pub const MAX_ARRAY: usize = 10_000;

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
    Done(Value),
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
    /// `None` if the function didn't return.
    pub ensures: Option<Result<bool, SpecErr>>,
    /// Specifications that were false, in any function, if the run was asked to check them.
    pub violations: Vec<Span>,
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
    match (&toks[..toks.len() - 1], ty) {
        (_, Ty::Struct(_) | Ty::Enum(_) | Ty::Tuple(_)) => {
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

/// Runs function `f`. `args` must have the types of its parameters. Every step costs one `fuel`, and
/// creating, copying or comparing an array costs its length, which also bounds the memory.
pub fn run(p: &Program, f: usize, args: Vec<Value>, fuel: u64, check_specs: bool) -> Run {
    crate::on_big_stack(|| {
        let mut m = Machine { p, fuel, depth: 0, check_specs, violations: vec![] };
        let f = &p.fns[f];
        let mut frame = Frame::new(args);
        let requires = m.all(&f.requires, &mut frame);
        let (outcome, ensures) = match m.body(f, &mut frame) {
            Ok(v) => {
                // Contracts of the outermost call have their own budget.
                m.fuel = fuel;
                let ensures = m.all(&f.ensures, &mut frame);
                (Outcome::Done(v), Some(ensures))
            }
            Err(Stop::Fault(fault, span)) => (Outcome::Fault(fault, span), None),
            Err(Stop::Limit) => (Outcome::Limit, None),
            Err(Stop::Fuel | Stop::Return(_)) => (Outcome::Fuel, None),
        };
        Run { outcome, requires, ensures, violations: m.violations }
    })
}

enum Stop {
    Fault(Fault, Span),
    Fuel,
    Limit,
    Return(Value),
}

struct Frame {
    vars: Vec<Value>,
    /// Arguments, for `old`.
    entry: Vec<Value>,
    result: Value,
}

impl Frame {
    fn new(args: Vec<Value>) -> Frame {
        Frame { vars: args.clone(), entry: args, result: unit() }
    }

    fn set(&mut self, var: usize, v: Value) {
        if self.vars.len() <= var {
            self.vars.resize(var + 1, unit());
        }
        self.vars[var] = v;
    }
}

struct Machine<'a> {
    p: &'a Program,
    fuel: u64,
    depth: usize,
    check_specs: bool,
    violations: Vec<Span>,
}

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

impl Machine<'_> {
    fn variant(&self, ty: &Ty, i: usize, fields: Vec<Value>) -> Value {
        let Ty::Enum(e) = ty else { unreachable!("type checked") };
        let e = &self.p.enums[*e];
        Value::Variant(i, format!("{}::{}", e.name, e.variants[i].0), fields)
    }

    fn step(&mut self) -> bool {
        self.depth < MAX_DEPTH && self.pay(1)
    }

    fn pay(&mut self, cost: usize) -> bool {
        let ok = self.fuel >= cost as u64;
        self.fuel = self.fuel.saturating_sub(cost as u64);
        ok
    }

    fn body(&mut self, f: &Fn, frame: &mut Frame) -> Result<Value, Stop> {
        let v = match self.block(&f.body, frame) {
            Ok(v) | Err(Stop::Return(v)) => v,
            Err(stop) => return Err(stop),
        };
        frame.result = v.clone();
        Ok(v)
    }

    fn block(&mut self, b: &Block, fr: &mut Frame) -> Result<Value, Stop> {
        for s in &b.stmts {
            self.stmt(s, fr)?;
        }
        b.tail.as_ref().map_or(Ok(unit()), |e| self.eval(e, fr))
    }

    fn stmt(&mut self, s: &Stmt, fr: &mut Frame) -> Result<(), Stop> {
        if !self.step() {
            return Err(Stop::Fuel);
        }
        match &s.kind {
            Do::Let(vars, init) => {
                let v = self.eval(init, fr)?;
                match (&vars[..], v) {
                    ([x], v) => fr.set(*x, v),
                    (xs, Value::Tuple(vs)) => xs.iter().zip(vs).for_each(|(x, v)| fr.set(*x, v)),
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

    fn assign(&mut self, place: &Place, e: &Expr, fr: &mut Frame, span: Span) -> Result<(), Stop> {
        let index = place.index.as_ref().map(|i| self.eval(i, fr)).transpose()?.map(int);
        let v = self.eval(e, fr)?;
        let mut target = &mut fr.vars[place.var];
        for &i in &place.path {
            let Value::Tuple(vs) = target else { unreachable!("type checked") };
            target = &mut vs[i];
        }
        if let Some(i) = index {
            let Value::Arr(vs) = target else { unreachable!("type checked") };
            let i = usize::try_from(i).ok().filter(|i| *i < vs.len());
            let i = i.ok_or(Stop::Fault(Fault::Bounds, span))?;
            if Arc::strong_count(vs) > 1 && !self.pay(vs.len()) {
                return Err(Stop::Fuel);
            }
            target = &mut Arc::make_mut(vs)[i];
        }
        *target = v;
        Ok(())
    }

    fn eval(&mut self, e: &Expr, fr: &mut Frame) -> Result<Value, Stop> {
        if !self.step() {
            return Err(Stop::Fuel);
        }
        self.depth += 1;
        let v = self.eval_kind(e, fr);
        self.depth -= 1;
        v
    }

    fn eval_all(&mut self, es: &[Expr], fr: &mut Frame) -> Result<Vec<Value>, Stop> {
        es.iter().map(|e| self.eval(e, fr)).collect()
    }

    fn eval_kind(&mut self, e: &Expr, fr: &mut Frame) -> Result<Value, Stop> {
        let fault = |f| Err(Stop::Fault(f, e.span));
        let fit = |n: Option<i128>| match (n, &e.ty) {
            (Some(n), Ty::Int(lo, hi)) if (lo..=hi).contains(&&n) => Ok(Value::Int(n)),
            _ => fault(Fault::Overflow),
        };
        Ok(match &e.kind {
            Kind::Int(n) => Value::Int(*n),
            Kind::Bool(b) => Value::Bool(*b),
            Kind::Var(v) => fr.vars[*v].clone(),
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
                let args = self.eval_all(args, fr)?;
                let f = &self.p.fns[*f];
                let mut callee = Frame::new(args);
                self.check(&f.requires, &mut callee);
                let v = self.body(f, &mut callee)?;
                self.check(&f.ensures, &mut callee);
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
                let body = enter(arms, v, fr);
                self.block(body, fr)?
            }
            Kind::If(c, a, b) => {
                if truth(self.eval(c, fr)?) {
                    self.block(a, fr)?
                } else {
                    b.as_ref().map_or(Ok(unit()), |b| self.block(b, fr))?
                }
            }
            Kind::Old(_) | Kind::Result | Kind::SpecCall(..) | Kind::Quant { .. } => {
                unreachable!("only in specifications")
            }
        })
    }

    /// Records the clauses that are false, if the run was asked to check them.
    fn check(&mut self, clauses: &[Expr], fr: &mut Frame) {
        if self.check_specs {
            for c in clauses {
                if self.spec(c, fr) == Ok(Value::Bool(false)) {
                    self.violations.push(c.span);
                }
            }
        }
    }

    fn all(&mut self, clauses: &[Expr], fr: &mut Frame) -> Result<bool, SpecErr> {
        for c in clauses {
            if !truth(self.spec(c, fr)?) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn spec(&mut self, e: &Expr, fr: &mut Frame) -> Result<Value, SpecErr> {
        if !self.step() {
            return Err(SpecErr::Fuel);
        }
        self.depth += 1;
        let v = self.spec_kind(e, fr);
        self.depth -= 1;
        v
    }

    fn spec_kind(&mut self, e: &Expr, fr: &mut Frame) -> Result<Value, SpecErr> {
        let fit = |n: Option<i128>| n.map(Value::Int).ok_or(SpecErr::Overflow);
        Ok(match &e.kind {
            Kind::Int(n) => Value::Int(*n),
            Kind::Bool(b) => Value::Bool(*b),
            Kind::Var(v) => fr.vars[*v].clone(),
            Kind::Old(v) => fr.entry[*v].clone(),
            Kind::Result => fr.result.clone(),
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
                let outside = if e.ty == Ty::Bool { Value::Bool(false) } else { Value::Int(0) };
                usize::try_from(i).ok().and_then(|i| vs.get(i).cloned()).unwrap_or(outside)
            }
            Kind::Len(a) => Value::Int(array(self.spec(a, fr)?).len() as i128),
            Kind::SpecCall(f, args) => {
                let args: Vec<Value> = args.iter().map(|a| self.spec(a, fr)).collect::<Result<_, _>>()?;
                self.spec(&self.p.specs[*f].body, &mut Frame::new(args))?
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
                let body = enter(arms, v, fr);
                self.spec(body.tail.as_ref().expect("type checked"), fr)?
            }
            Kind::If(c, a, b) => {
                let taken = if truth(self.spec(c, fr)?) { Some(a) } else { b.as_ref() };
                self.spec(taken.and_then(|b| b.tail.as_ref()).expect("type checked"), fr)?
            }
            Kind::Quant { forall, var, lo, hi, body } => {
                let (lo, hi) = (int(self.spec(lo, fr)?), int(self.spec(hi, fr)?));
                for k in lo..hi {
                    fr.set(*var, Value::Int(k));
                    if truth(self.spec(body, fr)?) != *forall {
                        return Ok(Value::Bool(!forall));
                    }
                }
                Value::Bool(*forall)
            }
            Kind::Cast(_) | Kind::Call(..) | Kind::Array(_) | Kind::Fill(..) => {
                unreachable!("only in code")
            }
        })
    }
}
