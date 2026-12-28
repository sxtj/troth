//! Typed tree to Troth Core. This pass is trusted: the theorems are about its output.
//!
//! Structs and tuples become one core variable per scalar or array inside them, their *leaves*.
//! A lowered expression is *pending*: it hasn't been evaluated yet, and may fault when it is. Calls,
//! `if` and boolean values become statements, so anything pending has to be evaluated before them.

use crate::ast::BinOp;
use crate::diag::{Res, Span, err};
use crate::types::{self, Block, Do, Expr, Kind, Place, Program, VarId};
use std::ops::Range;
use troth_core::{AExp, BExp, Cmp, Fn, Form, MAX_LEN, Op, Prog, Stmt, Term, Ty, Var};

/// Limits on the formulas of a program after expanding spec functions.
const MAX_FORM_NODES: usize = 1_000_000;
const MAX_FORM_DEPTH: usize = 1000;

const BOOL: Ty = Ty::Int(0, 1);

/// The core program, the span of every label, and the name of every variable of every function.
pub fn lower(p: &Program) -> Res<(Prog, Vec<Span>, Vec<Vec<String>>)> {
    let mut l = Lower {
        p,
        spans: vec![],
        out: vec![],
        types: vec![],
        names: vec![],
        stable: vec![],
        vars: vec![],
        entry: vec![],
        rets: vec![],
        form_nodes: 0,
        form_depth: 0,
        path: vec![],
        path_pos: 0,
        guards: vec![],
    };
    let (mut core, mut names) = (vec![], vec![]);
    for f in &p.fns {
        core.push(l.function(f)?);
        names.push(std::mem::take(&mut l.names));
    }
    if let Some(f) = set_ranks(&mut core) {
        let f = &p.fns[f];
        let message = format!(
            "this can't show that `{}` returns, because a loop or recursion in it or in what it calls has no `decreases`",
            f.name
        );
        return err("unchecked-measure", f.decreases.as_ref().map_or(f.span, |e| e.span), message);
    }
    Ok((core, l.spans, names))
}

struct Lower<'a> {
    p: &'a Program,
    /// Indexed by label.
    spans: Vec<Span>,
    /// Statements of the block being lowered.
    out: Vec<Stmt>,
    /// Type and source name of every core variable of the function, and whether nothing can change it
    /// between an expression that reads it and the statement that the expression ends up in.
    types: Vec<Ty>,
    names: Vec<String>,
    stable: Vec<bool>,
    /// Core variables of each surface variable, now and on entry.
    vars: Vec<Vec<Var>>,
    entry: Vec<Vec<Var>>,
    rets: Vec<Var>,
    form_nodes: usize,
    form_depth: usize,
    /// See `cases`.
    path: Vec<bool>,
    path_pos: usize,
    guards: Vec<Form>,
}

/// Where the variables of a specification come from.
enum Scope<'s> {
    /// The enclosing function.
    Fn,
    /// Inside an expanded spec function, whose parameters stand for `args`.
    Call { args: &'s [Expr], caller: &'s Scope<'s> },
    /// `level` quantifiers enclose the one that binds `var`.
    Quant { var: VarId, level: u32, outer: &'s Scope<'s> },
}

enum Leaf {
    Term(Term),
    Form(Form),
}

/// A tree of logarithmic height, since core trees are traversed recursively.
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

fn seq(stmts: Vec<Stmt>) -> Stmt {
    balanced(stmts, Stmt::Seq).unwrap_or(Stmt::Skip)
}

fn conj(forms: Vec<Form>) -> Form {
    balanced(forms, Form::And).unwrap_or(Form::Lit(true))
}

fn not(p: Form) -> Form {
    Form::Not(p.into())
}

fn imp(p: Form, q: Form) -> Form {
    Form::Imp(p.into(), q.into())
}

fn arith(op: BinOp) -> Op {
    match op {
        BinOp::Add => Op::Add,
        BinOp::Sub => Op::Sub,
        BinOp::Mul => Op::Mul,
        BinOp::Div => Op::Div,
        BinOp::Rem => Op::Mod,
        _ => unreachable!("not arithmetic"),
    }
}

/// Boolean operators and comparisons, which are conditions in core.
fn is_logic(e: &Expr) -> bool {
    e.ty == types::Ty::Bool && matches!(e.kind, Kind::Not(_) | Kind::Bin(..))
}

fn nonzero(t: Term) -> Leaf {
    Leaf::Form(not(Form::Cmp(Cmp::Eq, t, Term::Lit(0))))
}

/// The value of a block in a specification, which has no statements.
fn tail(b: &Block) -> &Expr {
    b.tail.as_ref().expect("type checked")
}

impl Lower<'_> {
    fn function(&mut self, f: &types::Fn) -> Res<Fn> {
        self.types.clear();
        self.stable.clear();
        self.vars.clear();
        for v in &f.vars[..f.params] {
            let name = if v.mutable { format!("old({})", v.name) } else { v.name.clone() };
            let vars = self.fresh(&v.ty, true, &name);
            self.vars.push(vars);
        }
        self.entry = self.vars.clone();
        let params = self.types.len();
        self.rets = self.fresh(&f.ret, true, "result");
        let first_local = self.types.len();
        let req = self.clauses(&f.requires)?;
        let ens = self.clauses(&f.ensures)?;
        let measure = f.decreases.as_ref().map(|e| self.measure(e)).transpose()?;
        for v in &f.vars[f.params..] {
            let quantified = v.ty == types::Ty::Math;
            let vars = if quantified { vec![] } else { self.fresh(&v.ty, !v.mutable, &v.name) };
            self.vars.push(vars);
        }
        for (v, var) in f.vars[..f.params].iter().enumerate().filter(|(_, var)| var.mutable) {
            let copy = self.fresh(&var.ty, false, &var.name);
            for (x, param) in copy.iter().zip(self.entry[v].clone()) {
                let label = self.label(f.span);
                self.out.push(Stmt::Assign(label, *x, AExp::Var(param)));
            }
            self.vars[v] = copy;
        }
        if self.stmts(&f.body)? {
            let (vals, span) = match &f.body.tail {
                Some(e) => (self.vals(e)?, e.span),
                None => (vec![], f.span),
            };
            if f.body.ty.is_some() {
                let label = self.label(span);
                self.out.push(Stmt::Ret(label, vals));
            }
        }
        let typed = |r: Range<usize>| r.map(|x| (x as Var, self.types[x])).collect();
        Ok(Fn {
            name: f.name.clone(),
            params: typed(0..params),
            rets: typed(params..first_local),
            locals: typed(first_local..self.types.len()),
            req,
            ens,
            // `set_ranks` completes this.
            dec: measure.map(|t| (0, t)),
            body: seq(std::mem::take(&mut self.out)),
        })
    }

    fn label(&mut self, span: Span) -> u32 {
        self.spans.push(span);
        (self.spans.len() - 1) as u32
    }

    /// The name and type of every leaf of a value called `name`.
    fn flatten(&self, ty: &types::Ty, name: String, out: &mut Vec<(String, Ty)>) {
        let leaf = match ty {
            types::Ty::Bool => BOOL,
            types::Ty::Int(lo, hi) => Ty::Int(*lo, *hi),
            types::Ty::Arr(elem) => match **elem {
                types::Ty::Int(lo, hi) => Ty::Arr(lo, hi),
                _ => Ty::Arr(0, 1),
            },
            types::Ty::Struct(s) => {
                for (field, ty) in &self.p.structs[*s].fields {
                    self.flatten(ty, format!("{name}.{field}"), out);
                }
                return;
            }
            types::Ty::Tuple(tys) => {
                for (i, ty) in tys.iter().enumerate() {
                    self.flatten(ty, format!("{name}.{i}"), out);
                }
                return;
            }
            // Only counted: no core variable has this type.
            types::Ty::Math => Ty::Int(0, 0),
        };
        out.push((name, leaf));
    }

    fn leaf_types(&self, ty: &types::Ty) -> Vec<Ty> {
        let mut leaves = vec![];
        self.flatten(ty, String::new(), &mut leaves);
        leaves.into_iter().map(|l| l.1).collect()
    }

    /// New core variables for a value of type `ty`.
    fn fresh(&mut self, ty: &types::Ty, stable: bool, name: &str) -> Vec<Var> {
        let mut leaves = vec![];
        self.flatten(ty, name.into(), &mut leaves);
        leaves.into_iter().map(|(name, ty)| self.fresh_leaf(ty, stable, name)).collect()
    }

    fn fresh_leaf(&mut self, ty: Ty, stable: bool, name: String) -> Var {
        self.types.push(ty);
        self.names.push(name);
        self.stable.push(stable);
        (self.types.len() - 1) as Var
    }

    fn temporary(&mut self, ty: &types::Ty) -> Vec<Var> {
        self.fresh(ty, true, &format!("tmp{}", self.types.len()))
    }

    /// The leaves of component `i` among the leaves of a value of type `ty`.
    fn component(&self, ty: &types::Ty, i: usize) -> (Range<usize>, types::Ty) {
        let tys: Vec<&types::Ty> = match ty {
            types::Ty::Struct(s) => self.p.structs[*s].fields.iter().map(|f| &f.1).collect(),
            types::Ty::Tuple(tys) => tys.iter().collect(),
            _ => unreachable!("type checked"),
        };
        let start = tys[..i].iter().map(|t| self.leaf_types(t).len()).sum();
        (start..start + self.leaf_types(tys[i]).len(), tys[i].clone())
    }

    // Statements

    fn capture<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<(T, Vec<Stmt>)> {
        let outer = std::mem::take(&mut self.out);
        let result = f(self)?;
        Ok((result, std::mem::replace(&mut self.out, outer)))
    }

    /// Lowers the statements of a block. Returns whether its end can be reached.
    fn stmts(&mut self, b: &Block) -> Res<bool> {
        for s in &b.stmts {
            self.stmt(s)?;
            if s.returns() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Lowers a block and assigns its value to `dest`.
    fn block(&mut self, b: &Block, dest: &[Var]) -> Res<()> {
        if self.stmts(b)?
            && let Some(e) = &b.tail
        {
            if b.ty.is_some() {
                self.assign(dest, e)?;
            } else {
                self.vals(e)?;
            }
        }
        Ok(())
    }

    fn stmt(&mut self, s: &types::Stmt) -> Res<()> {
        let stmt = match &s.kind {
            Do::Let(vars, init) => {
                let dest: Vec<Var> = vars.iter().flat_map(|v| self.vars[*v].clone()).collect();
                return self.assign(&dest, init);
            }
            Do::Assign(place, e) => return self.assign_place(place, e, s.span),
            Do::Expr(e) => {
                for mut v in self.vals(e)? {
                    self.force(&mut v, e.span);
                }
                return Ok(());
            }
            Do::While { cond, invariants, decreases, body } => {
                let (c, before) = self.capture(|l| l.cond(cond))?;
                if !before.is_empty() {
                    let message = "this condition is too complex for a loop; compute it in the body";
                    return err("complex-loop-condition", cond.span, message);
                }
                let inv = self.clauses(invariants)?;
                let measure = decreases.as_ref().map(|e| self.measure(e)).transpose()?;
                let ((), body) = self.capture(|l| l.block(body, &[]))?;
                Stmt::While(self.label(s.span), c, inv, measure, seq(body).into())
            }
            Do::Return(e) => {
                let vals = e.as_ref().map_or(Ok(vec![]), |e| self.vals(e))?;
                Stmt::Ret(self.label(s.span), vals)
            }
            Do::Assert(e) => {
                let c = self.cond(e)?;
                Stmt::Assert(self.label(s.span), c)
            }
            Do::Prove(e) => {
                let p = self.form(e, &Scope::Fn, 0)?;
                Stmt::Prove(self.label(s.span), p)
            }
        };
        self.out.push(stmt);
        Ok(())
    }

    /// Assigns to variables that don't occur in `e`, or to a single variable.
    fn assign(&mut self, dest: &[Var], e: &Expr) -> Res<()> {
        if is_logic(e) {
            let c = self.cond(e)?;
            let label = self.label(e.span);
            self.out.push(Stmt::AssignB(label, dest[0], c));
            return Ok(());
        }
        for (x, v) in dest.iter().zip(self.vals(e)?) {
            let label = self.label(e.span);
            self.out.push(Stmt::Assign(label, *x, v));
        }
        Ok(())
    }

    fn assign_place(&mut self, place: &Place, e: &Expr, span: Span) -> Res<()> {
        let mut dest = self.vars[place.var].clone();
        let mut ty = place.var_ty.clone();
        for &i in &place.path {
            let (leaves, inner) = self.component(&ty, i);
            dest = dest[leaves].to_vec();
            ty = inner;
        }
        if let Some(index) = &place.index {
            let (i, v) = self.two(index, e)?;
            let label = self.label(span);
            self.out.push(Stmt::Store(label, dest[0], i, v));
            return Ok(());
        }
        if dest.len() == 1 {
            return self.assign(&dest, e);
        }
        // The value may mention the variables that are assigned, as in `p = (p.1, p.0)`.
        let mut vals = self.vals(e)?;
        vals.iter_mut().for_each(|v| self.spill(v, e.span));
        for (x, v) in dest.into_iter().zip(vals) {
            let label = self.label(span);
            self.out.push(Stmt::Assign(label, x, v));
        }
        Ok(())
    }

    // Expressions

    fn type_of(&self, e: &AExp) -> Ty {
        match e {
            AExp::Lit(n) => Ty::Int(*n, *n),
            AExp::Var(x) => self.types[*x as usize],
            AExp::Bin(_, lo, hi, ..) | AExp::Cast(lo, hi, _) => Ty::Int(*lo, *hi),
            AExp::Len(_) => Ty::Int(0, MAX_LEN),
            AExp::Idx(a, _) => match self.type_of(a) {
                Ty::Arr(lo, hi) | Ty::Int(lo, hi) => Ty::Int(lo, hi),
            },
        }
    }

    /// Evaluates `e` now, so that its faults happen here.
    fn force(&mut self, e: &mut AExp, span: Span) {
        if !matches!(e, AExp::Var(_) | AExp::Lit(_)) {
            self.save(e, span);
        }
    }

    /// Evaluates `e` now, and protects its value from later assignments.
    fn spill(&mut self, e: &mut AExp, span: Span) {
        match e {
            AExp::Lit(_) => {}
            AExp::Var(x) if self.stable[*x as usize] => {}
            _ => self.save(e, span),
        }
    }

    fn save(&mut self, e: &mut AExp, span: Span) {
        let name = format!("tmp{}", self.types.len());
        let t = self.fresh_leaf(self.type_of(e), true, name);
        let label = self.label(span);
        self.out.push(Stmt::Assign(label, t, std::mem::replace(e, AExp::Var(t))));
    }

    /// Lowers expressions that are evaluated from left to right.
    fn operands<'e>(&mut self, es: impl IntoIterator<Item = &'e Expr>) -> Res<Vec<Vec<AExp>>> {
        let mut done: Vec<(Vec<AExp>, Span)> = vec![];
        for e in es {
            let (vals, stmts) = self.capture(|l| l.vals(e))?;
            if !stmts.is_empty() {
                for (earlier, span) in &mut done {
                    earlier.iter_mut().for_each(|v| self.spill(v, *span));
                }
                self.out.extend(stmts);
            }
            done.push((vals, e.span));
        }
        Ok(done.into_iter().map(|d| d.0).collect())
    }

    /// Two operands with one leaf each.
    fn two(&mut self, a: &Expr, b: &Expr) -> Res<(AExp, AExp)> {
        let mut vals = self.operands([a, b])?.concat();
        let b = vals.remove(1);
        Ok((vals.remove(0), b))
    }

    fn one(&mut self, e: &Expr) -> Res<Box<AExp>> {
        Ok(self.vals(e)?.remove(0).into())
    }

    /// The leaves of `e`, pending. They must be evaluated in this order.
    fn vals(&mut self, e: &Expr) -> Res<Vec<AExp>> {
        let (lo, hi) = match e.ty {
            types::Ty::Int(lo, hi) => (lo, hi),
            _ => (0, 1),
        };
        if is_logic(e) {
            let c = self.cond(e)?;
            let t = self.temporary(&types::Ty::Bool)[0];
            let label = self.label(e.span);
            self.out.push(Stmt::AssignB(label, t, c));
            return Ok(vec![AExp::Var(t)]);
        }
        Ok(match &e.kind {
            Kind::Int(n) => vec![AExp::Lit(*n)],
            Kind::Bool(b) => vec![AExp::Lit(*b as i128)],
            Kind::Var(v) => self.vars[*v].iter().map(|x| AExp::Var(*x)).collect(),
            Kind::Neg(a) => vec![AExp::Bin(Op::Sub, lo, hi, AExp::Lit(0).into(), self.one(a)?)],
            Kind::Bin(op, a, b) => {
                let (a, b) = self.two(a, b)?;
                vec![AExp::Bin(arith(*op), lo, hi, a.into(), b.into())]
            }
            Kind::Cast(a) => vec![AExp::Cast(lo, hi, self.one(a)?)],
            Kind::Len(a) => vec![AExp::Len(self.one(a)?)],
            Kind::Index(a, i) => {
                let (a, i) = self.two(a, i)?;
                vec![AExp::Idx(a.into(), i.into())]
            }
            Kind::Field(a, i) => {
                let mut vals = self.vals(a)?;
                vals.iter_mut().for_each(|v| self.force(v, a.span));
                vals[self.component(&a.ty, *i).0].to_vec()
            }
            Kind::Tuple(es) => self.operands(es)?.concat(),
            Kind::Array(es) => {
                // Nothing else reads `t` yet, so every element can be stored as soon as it is evaluated.
                let t = self.temporary(&e.ty)[0];
                for (i, x) in es.iter().enumerate() {
                    let v = *self.one(x)?;
                    let label = self.label(x.span);
                    self.out.push(match i {
                        0 => Stmt::Fill(label, t, v, AExp::Lit(es.len() as i128)),
                        _ => Stmt::Store(label, t, AExp::Lit(i as i128), v),
                    });
                }
                vec![AExp::Var(t)]
            }
            Kind::Fill(x, n) => {
                let (x, mut n) = self.two(x, n)?;
                if !matches!(self.type_of(&n), Ty::Int(0.., ..=MAX_LEN)) {
                    n = AExp::Cast(0, MAX_LEN, n.into());
                }
                let t = self.temporary(&e.ty)[0];
                let label = self.label(e.span);
                self.out.push(Stmt::Fill(label, t, x, n));
                vec![AExp::Var(t)]
            }
            Kind::Struct(fields) => {
                let mut vals = self.operands(fields.iter().map(|f| &f.1))?;
                if !fields.is_sorted_by_key(|f| f.0) {
                    // The leaves are about to change order.
                    vals.iter_mut().flatten().for_each(|v| self.force(v, e.span));
                }
                let mut order: Vec<_> = fields.iter().map(|f| f.0).zip(vals).collect();
                order.sort_by_key(|f| f.0);
                order.into_iter().flat_map(|f| f.1).collect()
            }
            Kind::Call(f, args) => {
                let args = self.operands(args)?.concat();
                let dest = self.temporary(&e.ty);
                let label = self.label(e.span);
                self.out.push(Stmt::Call(label, dest.clone(), *f as u32, args));
                dest.into_iter().map(AExp::Var).collect()
            }
            Kind::If(c, a, b) => {
                let cond = self.cond(c)?;
                let label = self.label(c.span);
                let dest = self.temporary(&e.ty);
                let ((), then) = self.capture(|l| l.block(a, &dest))?;
                let ((), other) = self.capture(|l| b.as_ref().map_or(Ok(()), |b| l.block(b, &dest)))?;
                self.out.push(Stmt::Ite(label, cond, seq(then).into(), seq(other).into()));
                dest.into_iter().map(AExp::Var).collect()
            }
            Kind::Not(_) => unreachable!("is logic"),
            Kind::Old(_) | Kind::Result | Kind::SpecCall(..) | Kind::Quant { .. } => {
                unreachable!("only in specifications")
            }
        })
    }

    /// A boolean expression as a condition, pending.
    fn cond(&mut self, e: &Expr) -> Res<BExp> {
        Ok(match &e.kind {
            Kind::Bool(b) => BExp::Lit(*b),
            Kind::Not(a) => BExp::Not(self.cond(a)?.into()),
            Kind::Bin(op @ (BinOp::And | BinOp::Or), a, b) => {
                let is_and = *op == BinOp::And;
                let x = self.cond(a)?;
                let (y, mut rest) = self.capture(|l| l.cond(b))?;
                if rest.is_empty() {
                    let join = if is_and { BExp::And } else { BExp::Or };
                    return Ok(join(x.into(), y.into()));
                }
                // `rest` may only run if `a` doesn't decide the result.
                let t = self.temporary(&types::Ty::Bool)[0];
                let label = self.label(a.span);
                self.out.push(Stmt::AssignB(label, t, x));
                rest.push(Stmt::AssignB(self.label(b.span), t, y));
                let (rest, skip) = (seq(rest).into(), Stmt::Skip.into());
                let (then, other) = if is_and { (rest, skip) } else { (skip, rest) };
                let label = self.label(e.span);
                self.out.push(Stmt::Ite(label, BExp::Var(t), then, other));
                BExp::Var(t)
            }
            Kind::Bin(op, a, b) => {
                let (x, y) = self.two(a, b)?;
                // Written so that `x` is always evaluated before `y`.
                match op {
                    BinOp::Eq => BExp::Cmp(Cmp::Eq, x, y),
                    BinOp::Ne => BExp::Not(BExp::Cmp(Cmp::Eq, x, y).into()),
                    BinOp::Lt => BExp::Cmp(Cmp::Lt, x, y),
                    BinOp::Le => BExp::Cmp(Cmp::Le, x, y),
                    BinOp::Gt => BExp::Not(BExp::Cmp(Cmp::Le, x, y).into()),
                    BinOp::Ge => BExp::Not(BExp::Cmp(Cmp::Lt, x, y).into()),
                    _ => unreachable!("type checked"),
                }
            }
            _ => match *self.one(e)? {
                AExp::Var(x) => BExp::Var(x),
                v => BExp::Not(BExp::Cmp(Cmp::Eq, v, AExp::Lit(0)).into()),
            },
        })
    }

    // Specifications

    fn clauses(&mut self, clauses: &[Expr]) -> Res<Form> {
        Ok(conj(clauses.iter().map(|e| self.form(e, &Scope::Fn, 0)).collect::<Res<_>>()?))
    }

    fn measure(&mut self, e: &Expr) -> Res<Term> {
        let t = self.term(e, &Scope::Fn, 0)?;
        self.path_pos = 0;
        self.path.clear();
        if !std::mem::take(&mut self.guards).is_empty() {
            return err("if-in-measure", e.span, "a measure can't contain `if`");
        }
        Ok(t)
    }

    /// Accounts for `nodes` more nodes in the formulas of the program.
    fn charge(&mut self, nodes: usize, span: Span) -> Res<()> {
        self.form_nodes += nodes;
        if self.form_nodes > MAX_FORM_NODES || self.form_depth > MAX_FORM_DEPTH {
            let message = "this specification is too large after expanding the functions it uses";
            return err("spec-too-large", span, message);
        }
        Ok(())
    }

    fn deeper<T>(&mut self, span: Span, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        self.form_depth += 1;
        self.charge(1, span)?;
        let result = f(self)?;
        self.form_depth -= 1;
        Ok(result)
    }

    /// Lowers an atomic formula. Terms have no conditional, so an `if` inside a term is moved out:
    /// `atom` is lowered once for every combination of branches, each under its conditions.
    fn cases(&mut self, mut atom: impl FnMut(&mut Self) -> Res<Form>) -> Res<Form> {
        let path = std::mem::take(&mut self.path);
        let guards = std::mem::take(&mut self.guards);
        let path_pos = self.path_pos;
        let mut cases = vec![];
        loop {
            self.path_pos = 0;
            let p = atom(self)?;
            cases.push(self.guards.drain(..).rev().fold(p, |p, guard| imp(guard, p)));
            // Next, take the `else` of the last `if` whose `else` hasn't been taken.
            while self.path.last() == Some(&false) {
                self.path.pop();
            }
            match self.path.last_mut() {
                Some(then) => *then = false,
                None => break,
            }
        }
        (self.path, self.guards, self.path_pos) = (path, guards, path_pos);
        Ok(conj(cases))
    }

    /// `binders` is the number of enclosing quantifiers.
    fn form(&mut self, e: &Expr, sc: &Scope, binders: u32) -> Res<Form> {
        self.deeper(e.span, |l| {
            Ok(match &e.kind {
                Kind::Bool(b) => Form::Lit(*b),
                Kind::Not(a) => not(l.form(a, sc, binders)?),
                Kind::Bin(op @ (BinOp::And | BinOp::Or | BinOp::Imp), a, b) => {
                    let (p, q) = (l.form(a, sc, binders)?.into(), l.form(b, sc, binders)?.into());
                    match op {
                        BinOp::And => Form::And(p, q),
                        BinOp::Or => Form::Or(p, q),
                        _ => Form::Imp(p, q),
                    }
                }
                Kind::Bin(op, a, b) => l.cases(|l| l.comparison(*op, a, b, sc, binders))?,
                Kind::If(c, a, Some(b)) => {
                    let then = imp(l.form(c, sc, binders)?, l.form(tail(a), sc, binders)?);
                    let other = imp(not(l.form(c, sc, binders)?), l.form(tail(b), sc, binders)?);
                    Form::And(then.into(), other.into())
                }
                Kind::Quant { forall, var, lo, hi, body } => l.cases(|l| {
                    let (lo, hi) = (l.term(lo, sc, binders)?, l.term(hi, sc, binders)?);
                    let inner = Scope::Quant { var: *var, level: binders, outer: sc };
                    let p = l.form(body, &inner, binders + 1)?;
                    Ok(if *forall {
                        Form::All(lo, hi, p.into())
                    } else {
                        not(Form::All(lo, hi, not(p).into()))
                    })
                })?,
                _ => l.cases(|l| match l.leaves(e, sc, binders)?.remove(0) {
                    Leaf::Form(p) => Ok(p),
                    Leaf::Term(_) => unreachable!("type checked"),
                })?,
            })
        })
    }

    fn comparison(&mut self, op: BinOp, a: &Expr, b: &Expr, sc: &Scope, binders: u32) -> Res<Form> {
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            let (x, y) = (self.term(a, sc, binders)?, self.term(b, sc, binders)?);
            return Ok(match op {
                BinOp::Lt => Form::Cmp(Cmp::Lt, x, y),
                BinOp::Le => Form::Cmp(Cmp::Le, x, y),
                BinOp::Gt => Form::Cmp(Cmp::Lt, y, x),
                BinOp::Ge => Form::Cmp(Cmp::Le, y, x),
                BinOp::Perm => Form::Perm(x, y),
                _ => unreachable!("type checked"),
            });
        }
        let xs = self.leaves(a, sc, binders)?;
        let ys = self.leaves(b, sc, binders)?;
        let mut equal = vec![];
        for ((x, y), ty) in xs.into_iter().zip(ys).zip(self.leaf_types(&a.ty)) {
            match (x, y) {
                (Leaf::Term(x), Leaf::Term(y)) if matches!(ty, Ty::Arr(..)) => {
                    equal.push(Form::AEq(x, y));
                }
                (Leaf::Term(x), Leaf::Term(y)) => equal.push(Form::Cmp(Cmp::Eq, x, y)),
                (Leaf::Form(p), Leaf::Form(q)) => {
                    // Nested equalities double in size every time.
                    self.charge(size(&p) + size(&q), a.span)?;
                    equal.push(imp(p.clone(), q.clone()));
                    equal.push(imp(q, p));
                }
                _ => unreachable!("type checked"),
            }
        }
        let equal = conj(equal);
        Ok(if op == BinOp::Eq { equal } else { not(equal) })
    }

    fn term(&mut self, e: &Expr, sc: &Scope, binders: u32) -> Res<Term> {
        match self.leaves(e, sc, binders)?.remove(0) {
            Leaf::Term(t) => Ok(t),
            Leaf::Form(_) => unreachable!("type checked"),
        }
    }

    fn variables(&self, vars: &[Var]) -> Vec<Leaf> {
        let leaf = |x: &Var| match self.types[*x as usize] {
            // Only `bool` has this range.
            BOOL => nonzero(Term::Var(*x)),
            _ => Leaf::Term(Term::Var(*x)),
        };
        vars.iter().map(leaf).collect()
    }

    fn leaves(&mut self, e: &Expr, sc: &Scope, binders: u32) -> Res<Vec<Leaf>> {
        self.deeper(e.span, |l| {
            let term = match &e.kind {
                Kind::Var(v) => {
                    let mut at = sc;
                    loop {
                        at = match at {
                            Scope::Fn => return Ok(l.variables(&l.vars[*v])),
                            Scope::Call { args, caller } => {
                                return l.leaves(&args[*v], caller, binders);
                            }
                            Scope::Quant { var, level, .. } if var == v => {
                                break Term::BVar(binders - level - 1);
                            }
                            Scope::Quant { outer, .. } => outer,
                        };
                    }
                }
                Kind::Old(v) => return Ok(l.variables(&l.entry[*v])),
                Kind::Result => return Ok(l.variables(&l.rets)),
                Kind::Tuple(es) => {
                    let leaves: Res<Vec<_>> = es.iter().map(|e| l.leaves(e, sc, binders)).collect();
                    return Ok(leaves?.into_iter().flatten().collect());
                }
                Kind::Struct(fields) => {
                    let mut fields: Vec<_> = fields.iter().collect();
                    fields.sort_by_key(|f| f.0);
                    let leaves: Res<Vec<_>> = fields.iter().map(|f| l.leaves(&f.1, sc, binders)).collect();
                    return Ok(leaves?.into_iter().flatten().collect());
                }
                Kind::Field(a, i) => {
                    let leaves = l.leaves(a, sc, binders)?;
                    let range = l.component(&a.ty, *i).0;
                    return Ok(leaves.into_iter().skip(range.start).take(range.len()).collect());
                }
                Kind::SpecCall(f, args) => {
                    let body = &l.p.specs[*f].body;
                    return l.leaves(body, &Scope::Call { args, caller: sc }, binders);
                }
                Kind::Index(a, i) => {
                    let (a, i) = (l.term(a, sc, binders)?, l.term(i, sc, binders)?);
                    let elem = Term::Sel(a.into(), i.into());
                    if e.ty == types::Ty::Bool {
                        return Ok(vec![nonzero(elem)]);
                    }
                    elem
                }
                _ if e.ty == types::Ty::Bool => {
                    return Ok(vec![Leaf::Form(l.form(e, sc, binders)?)]);
                }
                Kind::If(c, a, Some(b)) => {
                    if l.path_pos == l.path.len() {
                        l.path.push(true);
                    }
                    let then = l.path[l.path_pos];
                    l.path_pos += 1;
                    let c = l.form(c, sc, binders)?;
                    l.guards.push(if then { c } else { not(c) });
                    return l.leaves(tail(if then { a } else { b }), sc, binders);
                }
                Kind::Int(n) => Term::Lit(*n),
                Kind::Neg(a) => Term::Bin(Op::Sub, Term::Lit(0).into(), l.term(a, sc, binders)?.into()),
                Kind::Bin(op, a, b) => {
                    let (a, b) = (l.term(a, sc, binders)?, l.term(b, sc, binders)?);
                    Term::Bin(arith(*op), a.into(), b.into())
                }
                Kind::Len(a) => Term::Len(l.term(a, sc, binders)?.into()),
                _ => unreachable!("type checked"),
            };
            Ok(vec![Leaf::Term(term)])
        })
    }
}

fn size(p: &Form) -> usize {
    fn term(t: &Term) -> usize {
        1 + match t {
            Term::Lit(_) | Term::Var(_) | Term::BVar(_) => 0,
            Term::Len(a) => term(a),
            Term::Bin(_, a, b) | Term::Sel(a, b) => term(a) + term(b),
            Term::Upd(a, b, c) => term(a) + term(b) + term(c),
        }
    }
    1 + match p {
        Form::Lit(_) => 0,
        Form::Cmp(_, a, b) | Form::AEq(a, b) | Form::Perm(a, b) => term(a) + term(b),
        Form::HasTy(t, _) => term(t),
        Form::Not(p) => size(p),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => size(p) + size(q),
        Form::All(a, b, p) => term(a) + term(b) + size(p),
    }
}

// Termination

/// Gives every total function its rank. Returns a function that has a measure but isn't total, if there is one,
/// because that measure would never be checked. Not trusted: the checker proves that a function with a
/// measure returns.
fn set_ranks(core: &mut Prog) -> Option<usize> {
    let mut calls = vec![vec![]; core.len()];
    let mut callers = vec![vec![]; core.len()];
    let mut total: Vec<bool> = vec![];
    for (i, f) in core.iter().enumerate() {
        total.push(scan(&f.body, &mut calls[i]));
        calls[i].iter().for_each(|&callee| callers[callee].push(i));
    }
    // Kosaraju's algorithm: the strongly connected components, callers first.
    let finished = trees(&calls, 0..core.len()).concat();
    let components = trees(&callers, finished.into_iter().rev());
    let mut component_of = vec![0; core.len()];
    for (i, component) in components.iter().enumerate() {
        component.iter().for_each(|&f| component_of[f] = i);
    }
    let mut unchecked = None;
    for (rank, component) in components.iter().rev().enumerate() {
        let inside = |f: usize| component_of[f] == component_of[component[0]];
        let recursive = component.iter().any(|&f| calls[f].iter().any(|&g| inside(g)));
        let ok = component.iter().all(|&f| {
            let callees_ok = calls[f].iter().all(|&g| inside(g) || total[g]);
            total[f] && callees_ok && (!recursive || core[f].dec.is_some())
        });
        for &f in component {
            total[f] = ok;
            if !ok && core[f].dec.is_some() {
                unchecked = Some(f);
            }
            let measure = core[f].dec.take().map_or(Term::Lit(0), |d| d.1);
            core[f].dec = ok.then_some((rank as u32, measure));
        }
    }
    unchecked
}

/// Collects the functions that `s` calls. Returns whether every loop in it has a measure.
fn scan(s: &Stmt, calls: &mut Vec<usize>) -> bool {
    match s {
        Stmt::Seq(a, b) | Stmt::Ite(_, _, a, b) => {
            let first = scan(a, calls);
            scan(b, calls) && first
        }
        Stmt::While(_, _, _, measure, body) => scan(body, calls) && measure.is_some(),
        Stmt::Call(_, _, f, _) => {
            calls.push(*f as usize);
            true
        }
        _ => true,
    }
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
