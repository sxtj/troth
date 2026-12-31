//! Typed program to source tree, which `trothck` lowers and checks. This pass is trusted: the theorems are about
//! the tree. It only spells out what the types already decided, and it refuses what the checker can't handle.

use crate::ast::BinOp;
use crate::diag::{Res, Span, err};
use crate::types::{self, Arg, Arm, Block, Do, Expr, Kind, Program, VarId};
use std::ops::Range;
use troth_core::source::{Exp, Fn, Place, Prim, Prog, Spec, Ty};
use troth_core::{Cmp, Op};

/// Limits on the formulas of a program after `trothck` has expanded spec functions and moved `if` out of terms.
const MAX_FORM_NODES: usize = 1_000_000;
const MAX_FORM_DEPTH: usize = 1000;
/// Limit on the expressions of a program and the types that they carry, where the body of a `_` arm counts as often as
/// it is in the tree.
const MAX_EXPS: usize = 1_000_000;
/// Limit on the core variables of a function. `trothck` looks them up in a list.
const MAX_VARS: usize = 10_000;

/// The name of a variable that holds the index of a `&mut` argument starts with this. Its text in the source follows.
pub(crate) const INDEX: &str = "index(";

const BOOL: Ty = Ty::Int(0, 1);
const UNIT: types::Ty = types::Ty::Tuple(vec![]);

pub struct Tree {
    pub prog: Prog,
    /// The source position of every label.
    pub spans: Vec<Span>,
    /// What every core variable of every function is in the source, see `names`.
    pub names: Vec<Vec<String>>,
    /// Whether the contracts of a function have indices, about which it has to prove more than it says.
    pub indexed: Vec<bool>,
}

pub fn tree(p: &Program, src: &str) -> Res<Tree> {
    let mut m = Maker {
        p,
        src,
        spans: vec![],
        names: vec![],
        vars: vec![],
        hidden: vec![],
        exps: 0,
        visited: 0,
        nodes: 0,
        plain: vec![false; p.specs.len()],
        indexed: vec![],
    };
    let mut prog = p.fns.iter().map(|f| m.function(f)).collect::<Res<Prog>>()?;
    if let Some(f) = set_ranks(&mut prog) {
        let f = &p.fns[f];
        let message = format!(
            "this can't show that `{}` returns, because a loop or recursion in it or in what it calls has no `decreases`",
            f.name
        );
        return err("unchecked-measure", f.decreases.as_ref().map_or(f.span, |e| e.span), message);
    }
    Ok(Tree { prog, spans: m.spans, names: m.names, indexed: m.indexed })
}

struct Maker<'a> {
    p: &'a Program,
    /// Only for names in messages.
    src: &'a str,
    spans: Vec<Span>,
    names: Vec<Vec<String>>,
    /// The types of the variables of the current function. The ones that aren't in the source come last, and `hidden`
    /// says what is in them.
    vars: Vec<Ty>,
    hidden: Vec<String>,
    /// How many expressions of code were looked at, and how many parts their types have.
    exps: usize,
    /// How many expressions of specifications were looked at, and how many nodes their formulas have.
    visited: usize,
    nodes: usize,
    /// The spec functions that are known to have no index.
    plain: Vec<bool>,
    /// As in `Tree`. The last one is for the current function.
    indexed: Vec<bool>,
}

/// The names in a specification: of the enclosing function, or of the spec function that is being expanded.
#[derive(Default)]
struct Frame {
    /// The variables of the enclosing quantifiers, the innermost last.
    bound: Vec<VarId>,
    /// The tuples that a call or the arms of `match` around this bind, the innermost last, with at least the size of
    /// each component. None if they have no names.
    args: Vec<Vec<(VarId, Size)>>,
}

/// Translates an expression of a specification: to its value (`spec`), or to the condition that every index in it is
/// inside of its array (`inside`).
type Translate<'p> = fn(&mut Maker<'p>, &Expr, &mut Frame) -> Res<(Spec, Size)>;

/// At least the size of what `Spec.lower` makes of a specification.
#[derive(Clone, Copy)]
struct Size {
    /// Of all cases together, without their conditions.
    nodes: usize,
    /// Of the largest case.
    largest: usize,
    depth: usize,
    /// How many values it has under different conditions. Terms have no `if`, so every formula around one is
    /// repeated for each of them.
    cases: usize,
    /// The nodes in the conditions of one case.
    guard: usize,
    /// How many integers it consists of, if all have the same size, as in an element of an array of structs. Otherwise 0.
    integers: usize,
}

impl Size {
    /// An operation on every combination of the cases of its operands.
    fn join(parts: &[Size]) -> Size {
        let cases = parts.iter().fold(1usize, |n, p| n.saturating_mul(p.cases));
        let nodes =
            parts.iter().fold(cases, |n, p| n.saturating_add(p.nodes.saturating_mul(cases / p.cases)));
        let largest = parts.iter().fold(1usize, |n, p| n.saturating_add(p.largest));
        let guard = parts.iter().fold(0usize, |n, p| n.saturating_add(p.guard));
        let depth = 1 + parts.iter().map(|p| p.depth).max().unwrap_or(0);
        Size { nodes, largest, depth, cases, guard, integers: 0 }
    }

    /// One or the other, under the condition `k`.
    fn either(k: Size, a: Size, b: Size) -> Size {
        Size {
            nodes: a.nodes.saturating_add(b.nodes),
            largest: a.largest.max(b.largest),
            depth: 1 + k.depth.max(a.depth).max(b.depth),
            cases: a.cases.saturating_add(b.cases),
            guard: k.form().nodes.saturating_add(a.guard.max(b.guard)),
            integers: if a.integers == b.integers { a.integers } else { 0 },
        }
    }

    /// With this value for what it binds. It is expanded once for every case of the value.
    fn with(self, value: Size) -> Size {
        Size {
            nodes: self.nodes.saturating_mul(value.cases).saturating_add(value.nodes),
            largest: self.largest.max(value.largest),
            depth: self.depth.max(value.depth),
            cases: self.cases.saturating_mul(value.cases),
            guard: self.guard.saturating_add(value.guard),
            integers: self.integers,
        }
    }

    /// As a formula, which has every case under its conditions.
    fn form(self) -> Size {
        let nodes = self.nodes.saturating_add(self.cases.saturating_mul(self.guard));
        Size { nodes, largest: nodes, cases: 1, guard: 0, ..self }
    }

    /// Any one of its cases.
    fn case(self) -> Size {
        Size { nodes: self.largest, cases: 1, guard: 0, ..self }
    }

    /// `n` integers of the `of` equally large ones of this.
    fn part(self, n: usize, of: usize) -> Size {
        let part = |nodes: usize| nodes.div_ceil(of.max(1)).saturating_mul(n);
        Size { nodes: part(self.nodes), largest: part(self.largest), integers: n, ..self }
    }
}

/// Component `i` of a tuple.
fn component<T>(tuple: T, i: usize, fst: fn(Box<T>) -> T, snd: fn(Box<T>) -> T) -> T {
    fst((0..i).fold(tuple, |t, _| snd(t.into())).into())
}

fn tuple<T>(items: Vec<T>, unit: T, pair: fn(Box<T>, Box<T>) -> T) -> T {
    items.into_iter().rfold(unit, |rest, item| pair(item.into(), rest.into()))
}

/// Joins items in order into a tree of logarithmic height, since trees are traversed recursively.
fn balanced<T>(mut items: Vec<T>, join: fn(Box<T>, Box<T>) -> T) -> Option<T> {
    while items.len() > 1 {
        let mut rest = items.into_iter();
        items = vec![];
        while let Some(a) = rest.next() {
            items.push(match rest.next() {
                Some(b) => join(a.into(), b.into()),
                None => a,
            });
        }
    }
    items.pop()
}

/// Splits the variants of an enum, or some of them, into the two sides of a sum.
pub(crate) fn halves(variants: Range<usize>) -> [Range<usize>; 2] {
    let half = variants.start + variants.len() / 2;
    [variants.start..half, half..variants.end]
}

/// The type of a value that is one of these variants of enum `e`.
fn sum(p: &Program, e: usize, variants: Range<usize>) -> Ty {
    if variants.len() == 1 {
        return tuple(
            p.enums[e].variants[variants.start].1.iter().map(|t| ty(p, t)).collect(),
            Ty::Unit,
            Ty::Pair,
        );
    }
    let [a, b] = halves(variants).map(|half| sum(p, e, half).into());
    Ty::Sum(a, b)
}

/// The fields of variant `i` of enum `e` as a value that is one of `variants`.
fn inject<T>(
    p: &Program,
    (e, i): (usize, usize),
    variants: Range<usize>,
    fields: T,
    side: &dyn std::ops::Fn(bool, Ty, Box<T>) -> T,
) -> T {
    if variants.len() == 1 {
        return fields;
    }
    let [a, b] = halves(variants);
    let is_left = a.contains(&i);
    let (own, other) = if is_left { (a, b) } else { (b, a) };
    side(is_left, sum(p, e, other), inject(p, (e, i), own, fields, side).into())
}

/// The arm for all of these variants, or `None` if there are several.
fn arm(arms: &[Arm], variants: Range<usize>) -> Option<&Arm> {
    let find = |i| arms.iter().position(|a| a.variant.is_none_or(|v| v == i)).expect("type checked");
    let first = find(variants.start);
    variants.skip(1).all(|i| find(i) == first).then(|| &arms[first])
}

/// At least the size of what a value of this type becomes, also when it is compared.
fn weight(t: &Ty) -> usize {
    match t {
        Ty::Unit => 0,
        Ty::Int(..) | Ty::Arr(..) => 1,
        Ty::Pair(a, b) => weight(a) + weight(b),
        Ty::Rows(t) => weight(t),
        // The tag is in many places, see `LVal.same`.
        Ty::Sum(a, b) => 7 + weight(a) + weight(b),
    }
}

fn arith(op: BinOp) -> Option<Op> {
    Some(match op {
        BinOp::Add => Op::Add,
        BinOp::Sub => Op::Sub,
        BinOp::Mul => Op::Mul,
        BinOp::Div => Op::Div,
        BinOp::Rem => Op::Mod,
        _ => return None,
    })
}

/// A block in a specification has no statements.
fn value_of(b: &Block) -> &Expr {
    b.tail.as_deref().expect("type checked")
}

const TRUE: (Spec, Size) =
    (Spec::Lit(1), Size { nodes: 1, largest: 1, depth: 1, cases: 1, guard: 0, integers: 0 });

fn both((p, n): (Spec, Size), (q, m): (Spec, Size)) -> (Spec, Size) {
    match (&p, &q) {
        (Spec::Lit(1), _) => (q, m),
        (_, Spec::Lit(1)) => (p, n),
        // The same index again, for example in two calls of a spec function.
        _ if p == q => (p, n),
        _ => (Spec::And(p.into(), q.into()), Size::join(&[n.form(), m.form()])),
    }
}

/// Whether a `match` has the condition `true` in every arm. With one variant, there is a `unit` on the right.
fn trivial(p: &Spec) -> bool {
    match p {
        Spec::Lit(1) | Spec::Unit => true,
        Spec::Case(_, p, q) => trivial(p) && trivial(q),
        _ => false,
    }
}

fn not(p: Spec) -> Spec {
    Spec::Not(p.into())
}

/// The number of integers in an element of an array, or in a part of it, in a specification.
fn integers(p: &Program, t: &types::Ty) -> usize {
    match t {
        types::Ty::Math => 1,
        types::Ty::Tuple(ts) => ts.iter().map(|t| integers(p, t)).sum(),
        t => weight(&ty(p, t)),
    }
}

/// From the element of an array to the part of it that the place means.
fn way(place: &types::Place) -> Vec<bool> {
    // Component `i` is the first part of what is left after `i` components.
    place.part.iter().flat_map(|&i| std::iter::repeat_n(true, i).chain([false])).collect()
}

/// Without the index, and what comes after it.
fn part_of(place: &types::Place) -> Place {
    place.path.iter().fold(Place::Var(place.var), |to, &i| component(to, i, Place::Fst, Place::Snd))
}

/// The bounds of an integer, or of the elements of an array.
fn range(ty: &types::Ty) -> (i128, i128) {
    match ty {
        types::Ty::Int(lo, hi) => (*lo, *hi),
        types::Ty::Arr(elem) => range(elem),
        types::Ty::Bool => (0, 1),
        _ => unreachable!("type checked"),
    }
}

pub fn ty(p: &Program, t: &types::Ty) -> Ty {
    match t {
        types::Ty::Bool => BOOL,
        types::Ty::Int(lo, hi) => Ty::Int(*lo, *hi),
        types::Ty::Arr(elem) => match ty(p, elem) {
            Ty::Int(lo, hi) => Ty::Arr(lo, hi),
            elem => Ty::Rows(elem.into()),
        },
        types::Ty::Struct(s) => {
            tuple(p.structs[*s].fields.iter().map(|f| ty(p, &f.1)).collect(), Ty::Unit, Ty::Pair)
        }
        types::Ty::Enum(e) => sum(p, *e, 0..p.enums[*e].variants.len()),
        types::Ty::Tuple(ts) => tuple(ts.iter().map(|t| ty(p, t)).collect(), Ty::Unit, Ty::Pair),
        // The variable of a quantifier has a number like any other, but no value.
        types::Ty::Math => Ty::Unit,
    }
}

/// Adds what every core variable of a value is in the source, such as `p.x` or `result.0`. In an array of structs `a`, all
/// fields `x` together are `a[].x`. The first field of a `Circle`
/// in the enum `s` is `s.Circle.0`, and its tag is `s is Circle`, which stands for 0.
fn names(p: &Program, t: &types::Ty, name: String, out: &mut Vec<String>) {
    match t {
        types::Ty::Struct(s) => {
            p.structs[*s].fields.iter().for_each(|(field, t)| names(p, t, format!("{name}.{field}"), out));
        }
        types::Ty::Enum(e) => variant_names(p, *e, 0..p.enums[*e].variants.len(), &name, out),
        types::Ty::Tuple(ts) => {
            ts.iter().enumerate().for_each(|(i, t)| names(p, t, format!("{name}.{i}"), out));
        }
        types::Ty::Math => {}
        types::Ty::Arr(elem)
            if matches!(**elem, types::Ty::Struct(_) | types::Ty::Tuple(_) | types::Ty::Enum(_)) =>
        {
            names(p, elem, format!("{name}[]"), out);
        }
        _ => out.push(name),
    }
}

fn variant_names(p: &Program, e: usize, variants: Range<usize>, name: &str, out: &mut Vec<String>) {
    let all = &p.enums[e].variants;
    if variants.len() == 1 {
        let (variant, fields) = &all[variants.start];
        return names(p, &types::Ty::Tuple(fields.clone()), format!("{name}.{variant}"), out);
    }
    let [a, b] = halves(variants);
    let left: Vec<&str> = all[a.clone()].iter().map(|v| v.0.as_str()).collect();
    out.push(format!("{name} is {}", left.join(" or ")));
    [a, b].into_iter().for_each(|half| variant_names(p, e, half, name, out));
}

/// What an expression without statements is in core. Follows `Exp.code` in Lower.lean.
#[derive(PartialEq)]
enum Code {
    /// Can't fault.
    Simple,
    Value,
    Condition,
}

/// `None` if the expression needs statements.
fn code(e: &Exp) -> Option<Code> {
    let value = |e: &Exp| code(e).filter(|c| *c != Code::Condition);
    match e {
        Exp::Unit | Exp::Lit(_) | Exp::Var(_) => Some(Code::Simple),
        Exp::Pair(a, b) => match (value(a)?, value(b)?) {
            (Code::Simple, Code::Simple) => Some(Code::Simple),
            _ => Some(Code::Value),
        },
        // All parts of an element have the same bounds check, so leaving some of them out loses no fault.
        Exp::Fst(a) | Exp::Snd(a) if is_row(a) => value(a),
        Exp::Fst(a) | Exp::Snd(a) | Exp::Prim(Prim::Pick(_), a) => code(a).filter(|c| *c == Code::Simple),
        Exp::Prim(Prim::Fill(..) | Prim::FillRows(_) | Prim::Collect(..) | Prim::CollectRows(_), _) => None,
        Exp::Prim(Prim::Not, a) => code(a).map(|_| Code::Condition),
        Exp::Prim(Prim::Cmp(_), a) => value(a).map(|_| Code::Condition),
        Exp::Prim(_, a) => value(a).map(|_| Code::Value),
        Exp::And(a, b) | Exp::Or(a, b) => code(a).and(code(b)).map(|_| Code::Condition),
        Exp::At(_, a) => code(a),
        _ => None,
    }
}

/// Whether this reads an element of an array of structs, or a part of one. As `Exp.ofRow`.
fn is_row(e: &Exp) -> bool {
    match e {
        Exp::Prim(p, _) => *p == Prim::Row,
        Exp::Fst(a) | Exp::Snd(a) | Exp::At(_, a) => is_row(a),
        _ => false,
    }
}

impl<'p> Maker<'p> {
    fn function(&mut self, f: &types::Fn) -> Res<Fn> {
        let p = self.p;
        self.indexed.push(false);
        self.vars = f.vars.iter().map(|v| ty(p, &v.ty)).collect();
        let body = self.block(&f.body, &f.ret)?;
        // In the order of `Fn.lower`: parameters on entry, results, final values, then all variables.
        let mut all = vec![];
        for v in &f.vars[..f.params] {
            // The parameter behind a `mut a` or `a: &mut T`.
            let name = if v.mutable { format!("old({})", v.name) } else { v.name.clone() };
            names(p, &v.ty, name, &mut all);
        }
        names(p, &f.ret, "result".into(), &mut all);
        f.vars[f.vals..f.params].iter().for_each(|v| names(p, &v.ty, format!("final({})", v.name), &mut all));
        f.vars.iter().for_each(|v| names(p, &v.ty, v.name.clone(), &mut all));
        all.append(&mut self.hidden);
        if all.len() > MAX_VARS {
            let message = format!(
                "the variables of `{}` have more than {MAX_VARS} parts, with those that a `match` needs for what is left",
                f.name
            );
            return err("program-too-large", f.span, message);
        }
        self.names.push(all);
        let req = self.clauses(&f.requires, Self::spec)?;
        // The indices in `requires`, where a function may assume all of it.
        let mut body = self.at(f.span, body);
        for c in f.requires.iter().rev() {
            let (p, size) = self.inside(c, &mut Frame::default())?;
            if p != Spec::Lit(1) {
                *self.indexed.last_mut().expect("the current function") = true;
                self.count(c.span, size)?;
                body = Exp::Seq(self.at(c.span, Exp::Prove(p)).into(), body.into());
            }
        }
        let locals = self.vars.split_off(f.params);
        Ok(Fn {
            name: f.name.clone(),
            params: std::mem::take(&mut self.vars),
            vals: f.vals,
            locals,
            ret: ty(self.p, &f.ret),
            req,
            ens: self.clauses(&f.ensures, Self::claim)?,
            // `set_ranks` completes this.
            dec: f.decreases.as_ref().map(|e| self.measure(e)).transpose()?.map(|d| (0, d)),
            body,
        })
    }

    fn spend(&mut self, n: usize, span: Span) -> Res<()> {
        self.exps += n;
        if self.exps > MAX_EXPS {
            let message = format!(
                "more than {MAX_EXPS} expressions and parts of their types, with a copy of the body of `_` for each part of the enum that it takes"
            );
            return err("program-too-large", span, message);
        }
        Ok(())
    }

    /// The type that an expression carries in the tree.
    fn carried(&mut self, t: Ty, span: Span) -> Res<Ty> {
        self.spend(1 + t.leaves().len(), span)?;
        Ok(t)
    }

    /// Unless it has a position already.
    fn at(&mut self, span: Span, e: Exp) -> Exp {
        if matches!(e, Exp::At(..)) {
            return e;
        }
        self.spans.push(span);
        Exp::At((self.spans.len() - 1) as u32, e.into())
    }

    // Code

    /// `want` is the type of the block where it stands, which matters if it always returns.
    fn block(&mut self, b: &Block, want: &types::Ty) -> Res<Exp> {
        let mut out = vec![];
        for s in &b.stmts {
            if s.returns() {
                // It is the last one, see `unreachable-code`.
                out.push(self.stmt(s, want)?);
                return Ok(balanced(out, Exp::Seq).expect("not empty"));
            }
            out.push(self.stmt(s, &UNIT)?);
        }
        out.push(match &b.tail {
            Some(e) => {
                let value = self.exp(e, want)?;
                self.at(e.span, value)
            }
            None => Exp::Unit,
        });
        Ok(balanced(out, Exp::Seq).expect("not empty"))
    }

    /// `want` is the type of the block that ends here, if the statement always returns.
    fn stmt(&mut self, s: &types::Stmt, want: &types::Ty) -> Res<Exp> {
        let (span, e) = match &s.kind {
            Do::Let(vars, init) => {
                let place = match vars[..] {
                    [x] => Place::Var(x),
                    _ => tuple(vars.iter().map(|x| Place::Var(*x)).collect(), Place::Unit, Place::Pair),
                };
                (init.span, Exp::Assign(place, self.value(init)?.into()))
            }
            Do::Assign(place, e) => {
                let to = part_of(place);
                match &place.index {
                    Some(i) => {
                        let is_struct = !matches!(ty(self.p, &e.ty), Ty::Int(..));
                        let (i, e) = (self.value(i)?, self.value(e)?);
                        let pair = Exp::Pair(i.into(), e.into()).into();
                        let store = if is_struct || !place.part.is_empty() {
                            Exp::StoreRow(to, way(place), pair)
                        } else {
                            Exp::Store(to, pair)
                        };
                        (s.span, store)
                    }
                    None => (e.span, Exp::Assign(to, self.value(e)?.into())),
                }
            }
            Do::Expr(e) => (e.span, self.exp(e, if s.returns() { want } else { &e.ty })?),
            Do::While { cond, invariants, decreases, body } => {
                let c = self.value(cond)?;
                if code(&c).is_none() {
                    let message = "this condition is too complex for a loop; compute it in the body";
                    return err("complex-loop-condition", cond.span, message);
                }
                let inv = self.clauses(invariants, Self::claim)?;
                let measure = decreases.as_ref().map(|e| self.measure(e)).transpose()?;
                (s.span, Exp::Loop(c.into(), inv, measure, self.block(body, &UNIT)?.into()))
            }
            Do::Return(e) => {
                let e = e.as_ref().map_or(Ok(Exp::Unit), |e| self.value(e))?;
                (s.span, Exp::Ret(self.carried(ty(self.p, want), s.span)?, e.into()))
            }
            Do::Assert(e) => (s.span, Exp::Assert(self.value(e)?.into())),
            Do::Prove(e) => (s.span, Exp::Prove(self.clauses(std::slice::from_ref(e), Self::claim)?)),
        };
        Ok(self.at(span, e))
    }

    fn value(&mut self, e: &Expr) -> Res<Exp> {
        self.exp(e, &e.ty)
    }

    fn values<'e>(&mut self, es: impl IntoIterator<Item = &'e Expr>) -> Res<Exp> {
        let es = es.into_iter().map(|e| self.value(e)).collect::<Res<_>>()?;
        Ok(tuple(es, Exp::Unit, Exp::Pair))
    }

    /// `want` is as in `block`. It only differs from `e.ty` if `e` always returns.
    fn exp(&mut self, e: &Expr, want: &types::Ty) -> Res<Exp> {
        let prim = |p: Prim, a: Exp| Exp::Prim(p, a.into());
        let pair = |a: Exp, b: Exp| Exp::Pair(a.into(), b.into());
        self.spend(1, e.span)?;
        let raw = match &e.kind {
            Kind::Int(n) => return Ok(Exp::Lit(*n)),
            Kind::Bool(b) => return Ok(Exp::Lit(*b as i128)),
            Kind::Var(x) => return Ok(Exp::Var(*x)),
            Kind::Len(a) => return Ok(prim(Prim::Len, self.value(a)?)),
            Kind::Not(a) => return Ok(prim(Prim::Not, self.value(a)?)),
            Kind::Field(a, i) => return Ok(component(self.value(a)?, *i, Exp::Fst, Exp::Snd)),
            Kind::Tuple(es) => return self.values(es),
            Kind::Struct(fields) => {
                let all = self.values(fields.iter().map(|f| &f.1))?;
                if fields.is_sorted_by_key(|f| f.0) {
                    return Ok(all);
                }
                let position = |i| fields.iter().position(|f| f.0 == i).expect("every field has a value");
                return Ok(prim(Prim::Pick((0..fields.len()).map(position).collect()), all));
            }
            Kind::Variant(i, fields) => {
                let fields = self.values(fields)?;
                self.carried(ty(self.p, &e.ty), e.span)?;
                let side = |left, t, a| if left { Exp::Inl(t, a) } else { Exp::Inr(t, a) };
                return Ok(self.variant(&e.ty, *i, fields, &side));
            }
            Kind::Bin(op, a, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                if let Some(op) = arith(*op) {
                    let (lo, hi) = range(&e.ty);
                    prim(Prim::Bin(op, lo, hi), pair(a, b))
                } else {
                    let cmp = |c, a, b| prim(Prim::Cmp(c), pair(a, b));
                    // `a` is always evaluated before `b`.
                    return Ok(match op {
                        BinOp::And => Exp::And(a.into(), b.into()),
                        BinOp::Or => Exp::Or(a.into(), b.into()),
                        BinOp::Eq => cmp(Cmp::Eq, a, b),
                        BinOp::Ne => prim(Prim::Not, cmp(Cmp::Eq, a, b)),
                        BinOp::Lt => cmp(Cmp::Lt, a, b),
                        BinOp::Le => cmp(Cmp::Le, a, b),
                        BinOp::Gt => prim(Prim::Not, cmp(Cmp::Le, a, b)),
                        BinOp::Ge => prim(Prim::Not, cmp(Cmp::Lt, a, b)),
                        _ => unreachable!("type checked"),
                    });
                }
            }
            Kind::Neg(a) => {
                let (lo, hi) = range(&e.ty);
                prim(Prim::Bin(Op::Sub, lo, hi), pair(Exp::Lit(0), self.value(a)?))
            }
            Kind::Cast(a) => {
                let (lo, hi) = range(&e.ty);
                prim(Prim::Cast(lo, hi), self.value(a)?)
            }
            Kind::Index(a, i) => {
                let read = if matches!(ty(self.p, &a.ty), Ty::Rows(_)) { Prim::Row } else { Prim::Idx };
                prim(read, pair(self.value(a)?, self.value(i)?))
            }
            Kind::Array(es) => {
                let elem = self.carried(ty(self.p, &es[0].ty), e.span)?;
                // Each integer becomes a variable.
                types::few(es.len() * elem.leaves().len(), e.span)?;
                let collect = match elem {
                    Ty::Int(lo, hi) => Prim::Collect(lo, hi),
                    t => Prim::CollectRows(t),
                };
                prim(collect, self.values(es)?)
            }
            Kind::Fill(x, n) => {
                let fill = match self.carried(ty(self.p, &x.ty), e.span)? {
                    Ty::Int(lo, hi) => Prim::Fill(lo, hi),
                    t => Prim::FillRows(t),
                };
                prim(fill, pair(self.value(x)?, self.value(n)?))
            }
            Kind::Call(f, args) => self.call(*f, args)?,
            Kind::If(c, a, b) => {
                let test = self.value(c)?;
                let test = self.at(c.span, test);
                let a = self.block(a, want)?;
                let b = b.as_ref().map_or(Ok(Exp::Unit), |b| self.block(b, want))?;
                Exp::Ite(self.carried(ty(self.p, want), e.span)?, test.into(), a.into(), b.into())
            }
            Kind::Match(value, arms) => {
                let x = self.value(value)?;
                let x = self.at(value.span, x);
                let (id, all) = self.variants(&value.ty);
                if arm(arms, all.clone()).is_some() {
                    let (place, body) = self.side(value, id, arms, all, want)?;
                    let assign = self.at(value.span, Exp::Assign(place, x.into()));
                    Exp::Seq(assign.into(), body.into())
                } else {
                    self.choose(value, x, id, arms, all, want)?
                }
            }
            Kind::Old(_) | Kind::Final(_) | Kind::Result | Kind::SpecCall(..) | Kind::Quant { .. } => {
                unreachable!("only in specifications")
            }
        };
        Ok(self.at(e.span, raw))
    }

    /// An index is put in a new variable when it is its turn: between the arguments by value.
    fn call(&mut self, f: usize, args: &[Arg]) -> Res<Exp> {
        // The values, and the assignments of indices, which are marked.
        let (mut parts, mut places) = (vec![], vec![]);
        for arg in args {
            match arg {
                Arg::Value(e) => parts.push((false, self.value(e)?)),
                Arg::Place(place) => places.push(match &place.index {
                    None => part_of(place),
                    Some(i) => {
                        let value = self.value(i)?;
                        let x = self.vars.len();
                        self.vars.push(ty(self.p, &i.ty));
                        let text = self.src[i.span.start..i.span.end].split_whitespace().collect::<Vec<_>>();
                        let mut text: String = text.join(" ");
                        if let Some((end, _)) = text.char_indices().nth(40) {
                            text.replace_range(end.., "..");
                        }
                        self.hidden.push(format!("{INDEX}{text})"));
                        let assign = Exp::Assign(Place::Var(x), value.into());
                        parts.push((true, self.at(i.span, assign)));
                        Place::Elem(part_of(place).into(), x, way(place))
                    }
                }),
            }
        }
        let values = parts.into_iter().rfold(Exp::Unit, |rest, (index, e)| {
            if index { Exp::Seq(e.into(), rest.into()) } else { Exp::Pair(e.into(), rest.into()) }
        });
        Ok(Exp::Call(f, values.into(), tuple(places, Place::Unit, Place::Pair)))
    }

    /// The number of an enum, and those of its variants.
    fn variants(&self, t: &types::Ty) -> (usize, Range<usize>) {
        let types::Ty::Enum(e) = t else { unreachable!("type checked") };
        (*e, 0..self.p.enums[*e].variants.len())
    }

    fn variant<T>(
        &self,
        t: &types::Ty,
        i: usize,
        fields: T,
        side: &dyn std::ops::Fn(bool, Ty, Box<T>) -> T,
    ) -> T {
        let (e, all) = self.variants(t);
        inject(self.p, (e, i), all, fields, side)
    }

    /// The part of a `match` on `of` for these variants, which have several arms. `x` is one of them.
    fn choose(
        &mut self,
        of: &Expr,
        x: Exp,
        e: usize,
        arms: &[Arm],
        variants: Range<usize>,
        want: &types::Ty,
    ) -> Res<Exp> {
        let [a, b] = halves(variants);
        let (p, a) = self.side(of, e, arms, a, want)?;
        let (q, b) = self.side(of, e, arms, b, want)?;
        Ok(Exp::Case(self.carried(ty(self.p, want), of.span)?, x.into(), p, q, a.into(), b.into()))
    }

    /// The part for these variants, and where it wants the value.
    fn side(
        &mut self,
        of: &Expr,
        e: usize,
        arms: &[Arm],
        variants: Range<usize>,
        want: &types::Ty,
    ) -> Res<(Place, Exp)> {
        let whole = arm(arms, variants.clone());
        if let Some(Arm { variant: Some(_), vars, body }) = whole {
            let place = tuple(vars.iter().map(|x| Place::Var(*x)).collect(), Place::Unit, Place::Pair);
            return Ok((place, self.block(body, want)?));
        }
        let t = self.carried(sum(self.p, e, variants.clone()), of.span)?;
        let x = self.vars.len();
        let place = if t == Ty::Unit {
            Place::Unit
        } else {
            self.vars.push(t);
            variant_names(self.p, e, variants.clone(), "match", &mut self.hidden);
            Place::Var(x)
        };
        let body = if let Some(arm) = whole {
            self.block(&arm.body, want)?
        } else {
            let x = self.at(of.span, Exp::Var(x));
            let rest = self.choose(of, x, e, arms, variants, want)?;
            self.at(of.span, rest)
        };
        Ok((place, body))
    }

    // Specifications

    fn clauses(&mut self, clauses: &[Expr], translate: Translate<'p>) -> Res<Spec> {
        let mut out = vec![];
        for e in clauses {
            let (p, size) = translate(self, e, &mut Frame::default())?;
            self.count(e.span, size)?;
            out.push(p);
        }
        Ok(balanced(out, Spec::And).unwrap_or(Spec::Lit(1)))
    }

    /// A clause that has to be proved: it is true, and no index in it is outside of its array, where it would be 0.
    fn claim(&mut self, e: &Expr, frame: &mut Frame) -> Res<(Spec, Size)> {
        // First what has a limit.
        let claim = self.spec(e, frame)?;
        let inside = self.inside(e, frame)?;
        *self.indexed.last_mut().expect("the current function") |= inside.0 != Spec::Lit(1);
        Ok(both(inside, claim))
    }

    fn measure(&mut self, e: &Expr) -> Res<Spec> {
        let (d, size) = self.spec(e, &mut Frame::default())?;
        if size.cases > 1 {
            return err("if-in-measure", e.span, "a measure can't contain `if` or `match`");
        }
        Ok(d)
    }

    fn count(&mut self, span: Span, size: Size) -> Res<()> {
        self.nodes = self.nodes.saturating_add(size.form().nodes);
        self.limit(span, size)
    }

    fn limit(&self, span: Span, size: Size) -> Res<()> {
        if self.visited.max(self.nodes).max(size.nodes) > MAX_FORM_NODES || size.depth > MAX_FORM_DEPTH {
            let message = "this specification is too large after expanding the functions it uses";
            return err("spec-too-large", span, message);
        }
        Ok(())
    }

    fn spec(&mut self, e: &Expr, frame: &mut Frame) -> Res<(Spec, Size)> {
        self.visited += 1;
        let leaf = |p: Spec| {
            let nodes = weight(&ty(self.p, &e.ty)) + 1;
            Ok((p, Size { nodes, largest: nodes, depth: 1, cases: 1, guard: 0, integers: 0 }))
        };
        let (p, size) = match &e.kind {
            Kind::Int(n) => return leaf(Spec::Lit(*n)),
            Kind::Bool(b) => return leaf(Spec::Lit(*b as i128)),
            Kind::Old(x) => return leaf(Spec::Old(*x)),
            Kind::Final(x) => return leaf(Spec::Var(*x)),
            Kind::Result => return leaf(Spec::Result),
            Kind::Var(x) => {
                if let Some(level) = frame.bound.iter().position(|b| b == x) {
                    return leaf(Spec::Bound(frame.bound.len() - level - 1));
                }
                let mut binders = frame.args.iter().rev().enumerate();
                let found = binders.find_map(|(k, vars)| {
                    let i = vars.iter().position(|v| v.0 == *x)?;
                    Some((component(Spec::Arg(k), i, Spec::Fst, Spec::Snd), vars[i].1))
                });
                match found {
                    None => return leaf(Spec::Var(*x)),
                    Some(found) => found,
                }
            }
            Kind::Neg(a) => {
                let (a, n) = self.spec(a, frame)?;
                (Spec::Bin(Op::Sub, Spec::Lit(0).into(), a.into()), Size::join(&[n]))
            }
            Kind::Not(a) => {
                let (a, n) = self.spec(a, frame)?;
                (not(a), Size::join(&[n.form()]))
            }
            Kind::Len(from) => {
                let (a, n) = self.spec(from, frame)?;
                (Spec::Len(a.into()), self.length(from, n))
            }
            Kind::Field(from, i) => {
                let (a, mut n) = self.spec(from, frame)?;
                if n.depth == 1 {
                    // Only this field of a variable.
                    n.nodes = weight(&ty(self.p, &e.ty)) + 1;
                    n.largest = n.nodes;
                } else if n.integers > 0 {
                    n = n.part(integers(self.p, &e.ty), n.integers);
                }
                (component(a, *i, Spec::Fst, Spec::Snd), n)
            }
            Kind::Index(a, i) => {
                let elem = ty(self.p, &a.ty);
                let ((a, n), (i, m)) = (self.spec(a, frame)?, self.spec(i, frame)?);
                let (a, i) = (a.into(), i.into());
                if let Ty::Rows(elem) = elem {
                    // One term for each column.
                    let columns = weight(&elem);
                    // The type is in the tree too, once for each read.
                    self.visited += columns;
                    let one = Size::join(&[n.part(1, columns), m]);
                    (Spec::Row(*elem, a, i), one.part(columns, 1))
                } else {
                    (Spec::Idx(a, i), Size::join(&[n, m]))
                }
            }
            Kind::Bin(op, a, b) => {
                let ((x, n), (y, m)) = (self.spec(a, frame)?, self.spec(b, frame)?);
                let (x, y) = (x.into(), y.into());
                let (terms, forms) = (Size::join(&[n, m]), Size::join(&[n.form(), m.form()]));
                // `p == q` becomes `(p ==> q) && (q ==> p)`.
                let [nodes, largest] = [terms.nodes, terms.largest].map(|n| n.saturating_mul(2));
                let twice = Size { nodes, largest, ..terms };
                match op {
                    BinOp::Eq => (Spec::Same(x, y), twice),
                    BinOp::Ne => (not(Spec::Same(x, y)), twice.form()),
                    BinOp::Lt => (Spec::Cmp(Cmp::Lt, x, y), terms),
                    BinOp::Le => (Spec::Cmp(Cmp::Le, x, y), terms),
                    BinOp::Gt => (Spec::Cmp(Cmp::Lt, y, x), terms),
                    BinOp::Ge => (Spec::Cmp(Cmp::Le, y, x), terms),
                    BinOp::Perm => (Spec::Perm(x, y), terms),
                    BinOp::And => (Spec::And(x, y), forms),
                    BinOp::Or => (Spec::Or(x, y), forms),
                    BinOp::Imp => (Spec::Imp(x, y), forms),
                    _ => (Spec::Bin(arith(*op).expect("the only ones left"), x, y), terms),
                }
            }
            Kind::Tuple(es) => self.specs(es, frame)?,
            Kind::Struct(fields) => {
                let mut fields: Vec<_> = fields.iter().collect();
                fields.sort_by_key(|f| f.0);
                self.specs(fields.into_iter().map(|f| &f.1), frame)?
            }
            Kind::Variant(i, fields) => {
                let (fields, size) = self.specs(fields, frame)?;
                let side = |left, _, a| if left { Spec::Inl(a) } else { Spec::Inr(a) };
                (self.variant(&e.ty, *i, fields, &side), size)
            }
            Kind::If(c, a, Some(b)) => {
                let (c, k) = self.spec(c, frame)?;
                let ((a, n), (b, m)) = (self.spec(value_of(a), frame)?, self.spec(value_of(b), frame)?);
                (Spec::Ite(c.into(), a.into(), b.into()), Size::either(k, n, m))
            }
            Kind::Match(value, arms) => self.spec_match(value, arms, frame, Self::spec)?,
            Kind::Quant { forall, var, lo, hi, body } => {
                let ((lo, n), (hi, m)) = (self.spec(lo, frame)?, self.spec(hi, frame)?);
                frame.bound.push(*var);
                let inner = self.spec(body, frame);
                frame.bound.pop();
                let (p, k) = inner?;
                let size = Size::join(&[n, m, k.form()]);
                if *forall {
                    (Spec::All(lo.into(), hi.into(), p.into()), size)
                } else {
                    (not(Spec::All(lo.into(), hi.into(), not(p).into())), size.form())
                }
            }
            Kind::SpecCall(f, args) => self.spec_call(*f, args, frame, Self::spec)?,
            Kind::If(_, _, None) | Kind::Cast(_) | Kind::Call(..) | Kind::Array(_) | Kind::Fill(..) => {
                unreachable!("not in specifications")
            }
        };
        self.limit(e.span, size)?;
        Ok((p, size))
    }

    /// Of the length of `a`, which has size `n`. An array of structs has the length of its first column.
    fn length(&self, a: &Expr, n: Size) -> Size {
        let n = if let Ty::Rows(elem) = ty(self.p, &a.ty) { n.part(1, weight(&elem)) } else { n };
        Size::join(&[n])
    }

    /// The condition that every index in `e` is inside of its array. `&&`, `||`, `==>`, `if` and `match` look only at the
    /// parts that they need, from left to right. A quantifier looks at every value of its variable.
    /// It looks at an expression as often as `spec`, which counts.
    fn inside(&mut self, e: &Expr, frame: &mut Frame) -> Res<(Spec, Size)> {
        if let Kind::Bin(op @ (BinOp::And | BinOp::Or), ..) = &e.kind {
            return self.inside_chain(e, *op, frame);
        }
        let mut out = TRUE;
        // First what is evaluated in any case.
        let always: &[&Expr] = match &e.kind {
            Kind::Neg(a) | Kind::Not(a) | Kind::Len(a) | Kind::Field(a, _) => &[a],
            Kind::Bin(BinOp::Imp, a, _) => &[a],
            Kind::Bin(_, a, b) | Kind::Index(a, b) => &[a, b],
            Kind::Tuple(es) | Kind::Variant(_, es) | Kind::SpecCall(_, es) => &es.iter().collect::<Vec<_>>(),
            Kind::Struct(fields) => &fields.iter().map(|f| &f.1).collect::<Vec<_>>(),
            Kind::If(a, ..) | Kind::Match(a, _) => &[a],
            Kind::Quant { lo, hi, .. } => &[lo, hi],
            Kind::Int(_) | Kind::Bool(_) | Kind::Var(_) | Kind::Old(_) | Kind::Final(_) | Kind::Result => &[],
            Kind::Cast(_) | Kind::Call(..) | Kind::Array(_) | Kind::Fill(..) => {
                unreachable!("not in specifications")
            }
        };
        for a in always {
            out = both(out, self.inside(a, frame)?);
        }
        let rest = match &e.kind {
            Kind::Index(from, i) => {
                let ((a, n), (i, m)) = (self.spec(from, frame)?, self.spec(i, frame)?);
                let above = Spec::Cmp(Cmp::Le, Spec::Lit(0).into(), i.clone().into());
                let below = Spec::Cmp(Cmp::Lt, i.into(), Spec::Len(a.into()).into());
                both((above, Size::join(&[TRUE.1, m])), (below, Size::join(&[m, self.length(from, n)])))
            }
            Kind::Bin(BinOp::Imp, a, b) => {
                let rest = self.inside(b, frame)?;
                self.unless(a, false, rest, frame)?
            }
            Kind::If(c, a, Some(b)) => {
                let ((a, n), (b, m)) = (self.inside(value_of(a), frame)?, self.inside(value_of(b), frame)?);
                if (&a, &b) == (&Spec::Lit(1), &Spec::Lit(1)) {
                    TRUE
                } else {
                    let (c, k) = self.spec(c, frame)?;
                    (Spec::Ite(c.into(), a.into(), b.into()), Size::either(k, n, m))
                }
            }
            Kind::Match(value, arms) => {
                let (p, n) = self.spec_match(value, arms, frame, Self::inside)?;
                if trivial(&p) { TRUE } else { (p, n) }
            }
            Kind::Quant { var, lo, hi, body, .. } => {
                frame.bound.push(*var);
                let inner = self.inside(body, frame);
                frame.bound.pop();
                let (p, k) = inner?;
                if p == Spec::Lit(1) {
                    TRUE
                } else {
                    let ((lo, n), (hi, m)) = (self.spec(lo, frame)?, self.spec(hi, frame)?);
                    (Spec::All(lo.into(), hi.into(), p.into()), Size::join(&[n, m, k.form()]))
                }
            }
            Kind::SpecCall(f, _) if self.plain[*f] => TRUE,
            Kind::SpecCall(f, args) => match self.spec_call(*f, args, frame, Self::inside)? {
                (Spec::App(p, _), _) if *p == Spec::Lit(1) => {
                    self.plain[*f] = true;
                    TRUE
                }
                call => call,
            },
            _ => TRUE,
        };
        let (p, size) = both(out, rest);
        self.limit(e.span, size)?;
        Ok((p, size))
    }

    /// As `inside`, for `a && b && c` or `a || b || c`. What `c` needs is inside of what `b` needs, so that nothing is
    /// there more than twice.
    fn inside_chain(&mut self, e: &Expr, op: BinOp, frame: &mut Frame) -> Res<(Spec, Size)> {
        let (mut first, mut parts) = (e, vec![]);
        while let Kind::Bin(o, a, b) = &first.kind
            && *o == op
        {
            parts.push(&**b);
            first = a;
        }
        parts.push(first);
        let mut out = TRUE;
        // From right to left.
        for part in parts {
            let rest = self.unless(part, op == BinOp::Or, out, frame)?;
            out = both(self.inside(part, frame)?, rest);
            self.limit(e.span, out.1)?;
        }
        Ok(out)
    }

    /// `rest`, unless `e` has this value.
    fn unless(&mut self, e: &Expr, value: bool, rest: (Spec, Size), frame: &mut Frame) -> Res<(Spec, Size)> {
        let (q, m) = rest;
        if q == Spec::Lit(1) {
            return Ok(TRUE);
        }
        let (p, n) = self.spec(e, frame)?;
        let join = if value { Spec::Or } else { Spec::Imp };
        Ok((join(p.into(), q.into()), Size::join(&[n.form(), m.form()])))
    }

    /// With what `translate` makes of the body of `f`.
    fn spec_call(
        &mut self,
        f: usize,
        args: &[Expr],
        frame: &mut Frame,
        translate: Translate<'p>,
    ) -> Res<(Spec, Size)> {
        let args: Vec<(Spec, Size)> = args.iter().map(|a| self.spec(a, frame)).collect::<Res<_>>()?;
        let (items, sizes): (Vec<Spec>, Vec<Size>) = args.into_iter().unzip();
        let all = Size::join(&sizes);
        let args = sizes.into_iter().map(Size::case).enumerate().collect();
        let mut inner = Frame { bound: vec![], args: vec![args] };
        let (body, n) = translate(self, &self.p.specs[f].body, &mut inner)?;
        Ok((Spec::App(body.into(), tuple(items, Spec::Unit, Spec::Pair).into()), n.with(all)))
    }

    /// With what `translate` makes of the arms.
    fn spec_match(
        &mut self,
        value: &Expr,
        arms: &[Arm],
        frame: &mut Frame,
        translate: Translate<'p>,
    ) -> Res<(Spec, Size)> {
        let (x, n) = self.spec(value, frame)?;
        let (_, all) = self.variants(&value.ty);
        let field = n.case();
        let (p, m) = if arm(arms, all.clone()).is_some() {
            // Only binds the fields.
            let (p, m) = self.spec_side(field, arms, all, frame, translate)?;
            (Spec::Case(Spec::Inl(x.into()).into(), p.into(), Spec::Unit.into()), m)
        } else {
            self.spec_choose(x, field, arms, all, frame, translate)?
        };
        Ok((p, m.with(n)))
    }

    /// As `choose`. `field` is the size of every field.
    fn spec_choose(
        &mut self,
        x: Spec,
        field: Size,
        arms: &[Arm],
        variants: Range<usize>,
        frame: &mut Frame,
        translate: Translate<'p>,
    ) -> Res<(Spec, Size)> {
        let [a, b] = halves(variants);
        let (p, n) = self.spec_side(field, arms, a, frame, translate)?;
        let (q, m) = self.spec_side(field, arms, b, frame, translate)?;
        // Compares the tag with 0.
        let tag = Size { nodes: 3, largest: 3, depth: 2, cases: 1, guard: 0, integers: 0 };
        Ok((Spec::Case(x.into(), p.into(), q.into()), Size::either(tag, n, m)))
    }

    fn spec_side(
        &mut self,
        field: Size,
        arms: &[Arm],
        variants: Range<usize>,
        frame: &mut Frame,
        translate: Translate<'p>,
    ) -> Res<(Spec, Size)> {
        let whole = arm(arms, variants.clone());
        frame.args.push(whole.map_or(vec![], |a| a.vars.iter().map(|x| (*x, field)).collect()));
        let out = match whole {
            Some(arm) => translate(self, value_of(&arm.body), frame),
            None => self.spec_choose(Spec::Arg(0), field, arms, variants, frame, translate),
        };
        frame.args.pop();
        out
    }

    fn specs<'e>(&mut self, es: impl IntoIterator<Item = &'e Expr>, frame: &mut Frame) -> Res<(Spec, Size)> {
        let all: Vec<(Spec, Size)> = es.into_iter().map(|e| self.spec(e, frame)).collect::<Res<_>>()?;
        let (items, sizes): (Vec<Spec>, Vec<Size>) = all.into_iter().unzip();
        Ok((tuple(items, Spec::Unit, Spec::Pair), Size::join(&sizes)))
    }
}

// Termination

/// Gives every total function its rank. Returns a function that has a measure but isn't total, if there is one,
/// because that measure would never be checked. Not trusted: the checker proves that a function with a
/// measure returns.
fn set_ranks(prog: &mut Prog) -> Option<usize> {
    let calls: Vec<Vec<usize>> = prog.iter().map(|f| f.body.callees()).collect();
    let mut callers = vec![vec![]; prog.len()];
    for (i, callees) in calls.iter().enumerate() {
        callees.iter().for_each(|&callee| callers[callee].push(i));
    }
    let mut total: Vec<bool> = prog.iter().map(|f| measured(&f.body)).collect();
    // Kosaraju's algorithm: the strongly connected components, callers first.
    let finished = trees(&calls, 0..prog.len()).concat();
    let components = trees(&callers, finished.into_iter().rev());
    let mut component_of = vec![0; prog.len()];
    for (i, component) in components.iter().enumerate() {
        component.iter().for_each(|&f| component_of[f] = i);
    }
    let mut unchecked = None;
    for (rank, component) in components.iter().rev().enumerate() {
        let inside = |f: usize| component_of[f] == component_of[component[0]];
        let recursive = component.iter().any(|&f| calls[f].iter().any(|&g| inside(g)));
        let ok = component.iter().all(|&f| {
            let callees_ok = calls[f].iter().all(|&g| inside(g) || total[g]);
            total[f] && callees_ok && (!recursive || prog[f].dec.is_some())
        });
        for &f in component {
            total[f] = ok;
            if !ok && prog[f].dec.is_some() {
                unchecked = Some(f);
            }
            let measure = prog[f].dec.take().map_or(Spec::Lit(0), |d| d.1);
            prog[f].dec = ok.then_some((rank as u32, measure));
        }
    }
    unchecked
}

/// Whether every loop has a measure.
fn measured(e: &Exp) -> bool {
    !matches!(e, Exp::Loop(_, _, None, _)) && e.parts().into_iter().all(measured)
}

/// Depth-first trees of a graph from `roots`, each in postorder.
fn trees(edges: &[Vec<usize>], roots: impl Iterator<Item = usize>) -> Vec<Vec<usize>> {
    let mut seen = vec![false; edges.len()];
    let mut trees = vec![];
    for root in roots {
        let (mut tree, mut stack) = (vec![], vec![(root, 0)]);
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        while let Some((node, next)) = stack.last_mut() {
            match edges[*node].get(*next) {
                Some(&to) => {
                    *next += 1;
                    if !std::mem::replace(&mut seen[to], true) {
                        stack.push((to, 0));
                    }
                }
                None => {
                    tree.push(*node);
                    stack.pop();
                }
            }
        }
        trees.push(tree);
    }
    trees
}
