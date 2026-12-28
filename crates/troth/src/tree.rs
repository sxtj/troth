//! Typed program to source tree, which `trothck` lowers and checks. This pass is trusted: the theorems are about
//! the tree. It only spells out what the types already decided, and it refuses what the checker can't handle.

use crate::ast::BinOp;
use crate::diag::{Res, Span, err};
use crate::types::{self, Block, Do, Expr, Kind, Program, VarId};
use troth_core::source::{Exp, Fn, Place, Prim, Prog, Spec, Ty};
use troth_core::{Cmp, Op};

/// Limits on the formulas of a program after `trothck` has expanded spec functions and moved `if` out of terms.
const MAX_FORM_NODES: usize = 1_000_000;
const MAX_FORM_DEPTH: usize = 1000;

/// Limit on the elements of an array literal and on the arguments of a call. They are a nested tuple in the tree, so
/// everything that walks it recurses once for each of them.
const MAX_ITEMS: usize = 1000;

const BOOL: Ty = Ty::Int(0, 1);
const UNIT: types::Ty = types::Ty::Tuple(vec![]);

pub struct Tree {
    pub prog: Prog,
    /// The source position of every label.
    pub spans: Vec<Span>,
    /// What every core variable of every function is in the source, see `names`.
    pub names: Vec<Vec<String>>,
}

pub fn tree(p: &Program) -> Res<Tree> {
    let mut m = Maker { p, spans: vec![], visited: 0, nodes: 0 };
    let mut prog = p.fns.iter().map(|f| m.function(f)).collect::<Res<Prog>>()?;
    if let Some(f) = set_ranks(&mut prog) {
        let f = &p.fns[f];
        let message = format!(
            "this can't show that `{}` returns, because a loop or recursion in it or in what it calls has no `decreases`",
            f.name
        );
        return err("unchecked-measure", f.decreases.as_ref().map_or(f.span, |e| e.span), message);
    }
    Ok(Tree { prog, spans: m.spans, names: p.fns.iter().map(|f| names(p, f)).collect() })
}

struct Maker<'a> {
    p: &'a Program,
    spans: Vec<Span>,
    /// How many expressions of specifications were looked at, and how many nodes their formulas have.
    visited: usize,
    nodes: usize,
}

/// The names in a specification: of the enclosing function, or of the spec function that is being expanded.
#[derive(Default)]
struct Frame {
    /// The variables of the enclosing quantifiers, the innermost last.
    bound: Vec<VarId>,
    /// Inside a spec function, the sizes of its arguments.
    args: Option<Vec<Size>>,
}

/// At least the size of what `Spec.lower` makes of a specification.
#[derive(Clone, Copy)]
struct Size {
    /// Of all cases together, without their conditions.
    nodes: usize,
    depth: usize,
    /// How many values it has under different conditions. Terms have no `if`, so every formula around one is
    /// repeated for each of them.
    cases: usize,
    /// The nodes in the conditions of one case.
    guard: usize,
}

impl Size {
    /// An operation on every combination of the cases of its operands.
    fn join(parts: &[Size]) -> Size {
        let cases = parts.iter().fold(1usize, |n, p| n.saturating_mul(p.cases));
        let nodes =
            parts.iter().fold(cases, |n, p| n.saturating_add(p.nodes.saturating_mul(cases / p.cases)));
        let guard = parts.iter().fold(0usize, |n, p| n.saturating_add(p.guard));
        Size { nodes, depth: 1 + parts.iter().map(|p| p.depth).max().unwrap_or(0), cases, guard }
    }

    /// As a formula, which has every case under its conditions.
    fn form(self) -> Size {
        let nodes = self.nodes.saturating_add(self.cases.saturating_mul(self.guard));
        Size { nodes, cases: 1, guard: 0, ..self }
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

fn few(items: usize, span: Span) -> Res<()> {
    if items > MAX_ITEMS {
        return err("list-too-long", span, format!("more than {MAX_ITEMS} elements or arguments"));
    }
    Ok(())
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

fn not(p: Spec) -> Spec {
    Spec::Not(p.into())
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

fn ty(p: &Program, t: &types::Ty) -> Ty {
    match t {
        types::Ty::Bool => BOOL,
        types::Ty::Int(lo, hi) => Ty::Int(*lo, *hi),
        types::Ty::Arr(_) => {
            let (lo, hi) = range(t);
            Ty::Arr(lo, hi)
        }
        types::Ty::Struct(s) => {
            tuple(p.structs[*s].fields.iter().map(|f| ty(p, &f.1)).collect(), Ty::Unit, Ty::Pair)
        }
        types::Ty::Tuple(ts) => tuple(ts.iter().map(|t| ty(p, t)).collect(), Ty::Unit, Ty::Pair),
        // The variable of a quantifier has a number like any other, but no value.
        types::Ty::Math => Ty::Unit,
    }
}

/// `names(..)[x]` is what core variable `x` is in the source, such as `p.x`, `old(a)` for the parameter behind a
/// `mut a`, or `result.0`. The order is that of `Fn.lower`: parameters on entry, results, then all variables. The
/// ones after that are temporary. Only for messages.
fn names(p: &Program, f: &types::Fn) -> Vec<String> {
    fn add(p: &Program, t: &types::Ty, name: String, out: &mut Vec<String>) {
        match t {
            types::Ty::Struct(s) => {
                p.structs[*s].fields.iter().for_each(|(field, t)| add(p, t, format!("{name}.{field}"), out));
            }
            types::Ty::Tuple(ts) => {
                ts.iter().enumerate().for_each(|(i, t)| add(p, t, format!("{name}.{i}"), out));
            }
            types::Ty::Math => {}
            _ => out.push(name),
        }
    }
    let mut out = vec![];
    for v in &f.vars[..f.params] {
        let name = if v.mutable { format!("old({})", v.name) } else { v.name.clone() };
        add(p, &v.ty, name, &mut out);
    }
    add(p, &f.ret, "result".into(), &mut out);
    f.vars.iter().for_each(|v| add(p, &v.ty, v.name.clone(), &mut out));
    out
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
        Exp::Fst(a) | Exp::Snd(a) | Exp::Prim(Prim::Pick(_), a) => code(a).filter(|c| *c == Code::Simple),
        Exp::Prim(Prim::Fill(..) | Prim::Collect(..), _) => None,
        Exp::Prim(Prim::Not, a) => code(a).map(|_| Code::Condition),
        Exp::Prim(Prim::Cmp(_), a) => value(a).map(|_| Code::Condition),
        Exp::Prim(_, a) => value(a).map(|_| Code::Value),
        Exp::And(a, b) | Exp::Or(a, b) => code(a).and(code(b)).map(|_| Code::Condition),
        Exp::At(_, a) => code(a),
        _ => None,
    }
}

impl Maker<'_> {
    fn function(&mut self, f: &types::Fn) -> Res<Fn> {
        let tys = |vars: &[types::Var]| vars.iter().map(|v| ty(self.p, &v.ty)).collect();
        let (params, locals) = (tys(&f.vars[..f.params]), tys(&f.vars[f.params..]));
        let body = self.block(&f.body, &f.ret)?;
        Ok(Fn {
            name: f.name.clone(),
            params,
            locals,
            ret: ty(self.p, &f.ret),
            req: self.clauses(&f.requires)?,
            ens: self.clauses(&f.ensures)?,
            // `set_ranks` completes this.
            dec: f.decreases.as_ref().map(|e| self.measure(e)).transpose()?.map(|d| (0, d)),
            body: self.at(f.span, body),
        })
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
                // Nothing after it runs.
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
                let mut to = Place::Var(place.var);
                for &i in &place.path {
                    to = component(to, i, Place::Fst, Place::Snd);
                }
                match &place.index {
                    Some(i) => {
                        let (i, e) = (self.value(i)?, self.value(e)?);
                        (s.span, Exp::Store(to, Exp::Pair(i.into(), e.into()).into()))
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
                let inv = self.clauses(invariants)?;
                let measure = decreases.as_ref().map(|e| self.measure(e)).transpose()?;
                (s.span, Exp::Loop(c.into(), inv, measure, self.block(body, &UNIT)?.into()))
            }
            Do::Return(e) => {
                let e = e.as_ref().map_or(Ok(Exp::Unit), |e| self.value(e))?;
                (s.span, Exp::Ret(ty(self.p, want), e.into()))
            }
            Do::Assert(e) => (s.span, Exp::Assert(self.value(e)?.into())),
            Do::Prove(e) => (s.span, Exp::Prove(self.clauses(std::slice::from_ref(e))?)),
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
            Kind::Index(a, i) => prim(Prim::Idx, pair(self.value(a)?, self.value(i)?)),
            Kind::Array(es) => {
                few(es.len(), e.span)?;
                let (lo, hi) = range(&e.ty);
                prim(Prim::Collect(lo, hi), self.values(es)?)
            }
            Kind::Fill(x, n) => {
                let (lo, hi) = range(&e.ty);
                prim(Prim::Fill(lo, hi), pair(self.value(x)?, self.value(n)?))
            }
            Kind::Call(f, args) => {
                few(args.len(), e.span)?;
                Exp::Call(*f, self.values(args)?.into())
            }
            Kind::If(c, a, b) => {
                let test = self.value(c)?;
                let test = self.at(c.span, test);
                let a = self.block(a, want)?;
                let b = b.as_ref().map_or(Ok(Exp::Unit), |b| self.block(b, want))?;
                Exp::Ite(ty(self.p, want), test.into(), a.into(), b.into())
            }
            Kind::Old(_) | Kind::Result | Kind::SpecCall(..) | Kind::Quant { .. } => {
                unreachable!("only in specifications")
            }
        };
        Ok(self.at(e.span, raw))
    }

    // Specifications

    fn clauses(&mut self, clauses: &[Expr]) -> Res<Spec> {
        let mut out = vec![];
        for e in clauses {
            let (p, size) = self.spec(e, &mut Frame::default())?;
            self.nodes = self.nodes.saturating_add(size.form().nodes);
            self.limit(e.span, size)?;
            out.push(p);
        }
        Ok(balanced(out, Spec::And).unwrap_or(Spec::Lit(1)))
    }

    fn measure(&mut self, e: &Expr) -> Res<Spec> {
        let (d, size) = self.spec(e, &mut Frame::default())?;
        if size.cases > 1 {
            return err("if-in-measure", e.span, "a measure can't contain `if`");
        }
        Ok(d)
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
            let nodes = ty(self.p, &e.ty).leaves().len() + 1;
            Ok((p, Size { nodes, depth: 1, cases: 1, guard: 0 }))
        };
        let (p, size) = match &e.kind {
            Kind::Int(n) => return leaf(Spec::Lit(*n)),
            Kind::Bool(b) => return leaf(Spec::Lit(*b as i128)),
            Kind::Old(x) => return leaf(Spec::Old(*x)),
            Kind::Result => return leaf(Spec::Result),
            Kind::Var(x) => {
                if let Some(level) = frame.bound.iter().position(|b| b == x) {
                    return leaf(Spec::Bound(frame.bound.len() - level - 1));
                }
                match &frame.args {
                    None => return leaf(Spec::Var(*x)),
                    Some(args) => (component(Spec::Arg, *x, Spec::Fst, Spec::Snd), args[*x]),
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
            Kind::Len(a) => {
                let (a, n) = self.spec(a, frame)?;
                (Spec::Len(a.into()), Size::join(&[n]))
            }
            Kind::Field(a, i) => {
                let (a, n) = self.spec(a, frame)?;
                (component(a, *i, Spec::Fst, Spec::Snd), n)
            }
            Kind::Index(a, i) => {
                let ((a, n), (i, m)) = (self.spec(a, frame)?, self.spec(i, frame)?);
                (Spec::Idx(a.into(), i.into()), Size::join(&[n, m]))
            }
            Kind::Bin(op, a, b) => {
                let ((x, n), (y, m)) = (self.spec(a, frame)?, self.spec(b, frame)?);
                let (x, y) = (x.into(), y.into());
                let (terms, forms) = (Size::join(&[n, m]), Size::join(&[n.form(), m.form()]));
                // `p == q` becomes `(p ==> q) && (q ==> p)`.
                let twice = Size { nodes: terms.nodes.saturating_mul(2), ..terms };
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
            Kind::If(c, a, Some(b)) => {
                // A block in a specification has no statements.
                let [a, b] = [a, b].map(|b| b.tail.as_deref().expect("type checked"));
                let (c, k) = self.spec(c, frame)?;
                let ((a, n), (b, m)) = (self.spec(a, frame)?, self.spec(b, frame)?);
                let size = Size {
                    nodes: n.nodes.saturating_add(m.nodes),
                    depth: 1 + k.depth.max(n.depth).max(m.depth),
                    cases: n.cases.saturating_add(m.cases),
                    guard: k.form().nodes.saturating_add(n.guard.max(m.guard)),
                };
                (Spec::Ite(c.into(), a.into(), b.into()), size)
            }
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
            Kind::SpecCall(f, args) => {
                let mut sizes = vec![];
                let mut items = vec![];
                for a in args {
                    let (a, n) = self.spec(a, frame)?;
                    items.push(a);
                    sizes.push(n);
                }
                // The body is expanded once for every combination of the cases of the arguments.
                let all = Size::join(&sizes);
                let args = Some(sizes.into_iter().map(|n| Size { cases: 1, guard: 0, ..n }).collect());
                let (body, n) = self.spec(&self.p.specs[*f].body, &mut Frame { bound: vec![], args })?;
                let size = Size {
                    nodes: n.nodes.saturating_mul(all.cases).saturating_add(all.nodes),
                    depth: n.depth.max(all.depth),
                    cases: n.cases.saturating_mul(all.cases),
                    guard: n.guard.saturating_add(all.guard),
                };
                (Spec::App(body.into(), tuple(items, Spec::Unit, Spec::Pair).into()), size)
            }
            Kind::If(_, _, None) | Kind::Cast(_) | Kind::Call(..) | Kind::Array(_) | Kind::Fill(..) => {
                unreachable!("not in specifications")
            }
        };
        self.limit(e.span, size)?;
        Ok((p, size))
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
