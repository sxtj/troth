//! Type checking. Produces a typed tree in which every variable of a function has its own number.

use crate::ast::{self, BinOp, ExprKind as A, Ident, StmtKind, TypeKind};
use crate::diag::{Diag, Res, Span, err};
use std::collections::HashMap;

/// Limit on the number of parts of a type, counting nested structs, enums and tuples.
const MAX_PARTS: usize = 256;
/// Limit on the elements of an array literal and the parameters of a function. They are a nested tuple in the tree, so
/// everything that walks it recurses once for each of them.
const MAX_ITEMS: usize = 200;
/// Limit on the elements of arrays among the `&mut` arguments of a call. Every two of one array have to be compared.
const MAX_ELEMENTS: usize = 32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    /// Every integer type has its own inclusive range.
    Int(i128, i128),
    /// The unbounded integers of specifications.
    Math,
    Arr(Box<Ty>),
    Struct(usize),
    Enum(usize),
    Tuple(Vec<Ty>),
}

pub(crate) const INTS: [(&str, Ty); 8] = [
    ("i8", Ty::Int(i8::MIN as i128, i8::MAX as i128)),
    ("i16", Ty::Int(i16::MIN as i128, i16::MAX as i128)),
    ("i32", Ty::Int(i32::MIN as i128, i32::MAX as i128)),
    ("i64", I64),
    ("u8", Ty::Int(0, u8::MAX as i128)),
    ("u16", Ty::Int(0, u16::MAX as i128)),
    ("u32", Ty::Int(0, u32::MAX as i128)),
    ("u64", U64),
];
const I64: Ty = Ty::Int(i64::MIN as i128, i64::MAX as i128);
const U64: Ty = Ty::Int(0, u64::MAX as i128);
const UNIT: Ty = Ty::Tuple(vec![]);

/// Variables are numbered per function: first the parameters by value, then the `&mut` ones, then all others.
pub type VarId = usize;

#[derive(Clone, Debug)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
    pub mutable: bool,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: Kind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Kind {
    Int(i128),
    Bool(bool),
    Var(VarId),
    /// The value of a parameter on entry.
    Old(VarId),
    /// The value of a `&mut` parameter when the function returns.
    Final(VarId),
    Result,
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    Cast(Box<Expr>),
    /// Component of a tuple or struct.
    Field(Box<Expr>, usize),
    Index(Box<Expr>, Box<Expr>),
    Len(Box<Expr>),
    /// The function, and the arguments in the order of the source.
    Call(usize, Vec<Arg>),
    SpecCall(usize, Vec<Expr>),
    Tuple(Vec<Expr>),
    /// At least one element.
    Array(Vec<Expr>),
    /// Element and length.
    Fill(Box<Expr>, Box<Expr>),
    /// Field positions and values, in the order they were written.
    Struct(Vec<(usize, Expr)>),
    /// The number of the variant, and its fields.
    Variant(usize, Vec<Expr>),
    If(Box<Expr>, Box<Block>, Option<Box<Block>>),
    /// The first arm that takes the variant counts. There is one for every variant.
    Match(Box<Expr>, Vec<Arm>),
    Quant {
        forall: bool,
        var: VarId,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

#[derive(Clone, Debug)]
pub enum Arg {
    Value(Expr),
    /// For a `&mut` parameter. An index is evaluated in its turn, and everything else about the place after all arguments.
    Place(Place),
}

#[derive(Clone, Debug)]
pub struct Arm {
    /// `None` takes every variant.
    pub variant: Option<usize>,
    /// One for each field of the variant.
    pub vars: Vec<VarId>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    /// `None` if the block has no value because it always returns.
    pub ty: Option<Ty>,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: Do,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Do {
    /// Several variables take the components of a tuple.
    Let(Vec<VarId>, Expr),
    Assign(Place, Expr),
    Expr(Expr),
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Block,
    },
    Return(Option<Expr>),
    Assert(Expr),
    Prove(Expr),
}

/// `var.path[index].part`.
#[derive(Clone, Debug)]
pub struct Place {
    pub var: VarId,
    pub var_ty: Ty,
    pub path: Vec<usize>,
    pub index: Option<Expr>,
    /// The path in an element that is a struct. Empty for the whole element, and without an index.
    pub part: Vec<usize>,
}

impl Stmt {
    /// Whether every path through the statement returns.
    pub fn returns(&self) -> bool {
        match &self.kind {
            Do::Return(_) => true,
            Do::Expr(e) => e.returns(),
            _ => false,
        }
    }

    /// Whether nothing after the statement can run. Also if it only needs the value of something that always returns.
    fn leaves(&self) -> bool {
        match &self.kind {
            Do::Return(_) => true,
            Do::Let(_, e) | Do::Expr(e) | Do::Assert(e) => e.leaves(),
            Do::Assign(place, e) => place.leaves() || e.leaves(),
            Do::While { cond, .. } => cond.leaves(),
            Do::Prove(_) => false,
        }
    }
}

impl Place {
    fn leaves(&self) -> bool {
        self.index.as_ref().is_some_and(Expr::leaves)
    }
}

impl Expr {
    fn returns(&self) -> bool {
        match &self.kind {
            Kind::If(_, a, Some(b)) => a.ty.is_none() && b.ty.is_none(),
            Kind::Match(_, arms) => arms.iter().all(|a| a.body.ty.is_none()),
            _ => false,
        }
    }

    /// Whether evaluating this always returns from the function, on the way or at the end.
    fn leaves(&self) -> bool {
        let block = |b: &Block| {
            b.ty.is_none()
                || b.stmts.last().is_some_and(Stmt::leaves)
                || b.tail.as_ref().is_some_and(|e| e.leaves())
        };
        match &self.kind {
            Kind::Neg(a) | Kind::Not(a) | Kind::Cast(a) | Kind::Field(a, _) | Kind::Len(a) => a.leaves(),
            Kind::Bin(BinOp::And | BinOp::Or, a, _) => a.leaves(),
            Kind::Bin(_, a, b) | Kind::Index(a, b) | Kind::Fill(a, b) => a.leaves() || b.leaves(),
            Kind::Call(_, args) => args.iter().any(|a| match a {
                Arg::Value(e) => e.leaves(),
                Arg::Place(p) => p.leaves(),
            }),
            Kind::Tuple(es) | Kind::Array(es) | Kind::Variant(_, es) => es.iter().any(Expr::leaves),
            Kind::Struct(fields) => fields.iter().any(|f| f.1.leaves()),
            Kind::If(c, a, b) => c.leaves() || b.as_ref().is_some_and(|b| block(a) && block(b)),
            Kind::Match(e, arms) => e.leaves() || arms.iter().all(|a| block(&a.body)),
            Kind::Int(_) | Kind::Bool(_) | Kind::Var(_) => false,
            Kind::Old(_) | Kind::Final(_) | Kind::Result | Kind::SpecCall(..) | Kind::Quant { .. } => false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Struct {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
}

#[derive(Clone, Debug)]
pub struct Enum {
    pub name: String,
    /// Each with the types of its fields.
    pub variants: Vec<(String, Vec<Ty>)>,
}

#[derive(Clone, Debug)]
pub struct Fn {
    pub name: String,
    pub span: Span,
    /// The first variables are parameters.
    pub params: usize,
    /// So many of them are by value. The rest are `&mut`.
    pub vals: usize,
    /// The parameters in the order of the source.
    pub order: Vec<VarId>,
    pub vars: Vec<Var>,
    pub ret: Ty,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct SpecFn {
    pub name: String,
    pub params: usize,
    pub vars: Vec<Var>,
    pub body: Expr,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub fns: Vec<Fn>,
    pub specs: Vec<SpecFn>,
}

#[derive(Clone, Copy)]
enum Item {
    Struct(usize),
    Enum(usize),
    Fn(usize),
    Spec(usize),
    Const(usize),
}

struct Sig {
    /// In the order of the source. The flag is `&mut`.
    params: Vec<(bool, Ty)>,
    ret: Ty,
}

#[derive(Default)]
struct Env {
    items: HashMap<String, Item>,
    structs: Vec<Struct>,
    enums: Vec<Enum>,
    /// Parts of each struct type, and then of each enum.
    parts: Vec<usize>,
    fns: Vec<Sig>,
    specs: Vec<Sig>,
    /// Types and values.
    consts: Vec<(Ty, Kind)>,
}

pub fn check(file: &ast::File) -> Result<Program, Vec<Diag>> {
    let env = Env::new(file)?;
    let mut diags = vec![];
    let mut keep = |r: Res<_>| r.map_err(|d| diags.push(d)).ok();
    let fns: Vec<Fn> =
        file.fns.iter().zip(&env.fns).filter_map(|(f, sig)| keep(function(&env, f, sig))).collect();
    let mut keep = |r: Res<_>| r.map_err(|d| diags.push(d)).ok();
    let (specs, uses): (Vec<SpecFn>, Vec<Vec<usize>>) =
        file.specs.iter().zip(&env.specs).filter_map(|(f, sig)| keep(spec_fn(&env, f, sig))).unzip();
    if diags.is_empty()
        && let Err(i) = order(&uses)
    {
        let name = &file.specs[i].name;
        let message = format!("`{}` uses itself; a `spec fn` can't be recursive", name.name);
        diags.push(Diag { code: "recursive-spec-fn", message, span: name.span });
    }
    diags.sort_by_key(|d| d.span.start);
    if diags.is_empty() {
        Ok(Program { structs: env.structs, enums: env.enums, fns, specs })
    } else {
        Err(diags)
    }
}

/// Orders items after the items they use, or finds one that uses itself.
fn order(uses: &[Vec<usize>]) -> Result<Vec<usize>, usize> {
    let mut waiting: Vec<usize> = uses.iter().map(Vec::len).collect();
    let mut users = vec![vec![]; uses.len()];
    for (i, used) in uses.iter().enumerate() {
        used.iter().for_each(|&u| users[u].push(i));
    }
    let mut done: Vec<usize> = (0..uses.len()).filter(|&i| waiting[i] == 0).collect();
    let mut next = 0;
    while next < done.len() {
        for &i in &users[done[next]] {
            waiting[i] -= 1;
            if waiting[i] == 0 {
                done.push(i);
            }
        }
        next += 1;
    }
    let Some(mut at) = waiting.iter().position(|&n| n > 0) else {
        return Ok(done);
    };
    // Every item that is left uses another one that is left, so following them ends in a cycle.
    for _ in 0..uses.len() {
        at = uses[at].iter().copied().find(|&u| waiting[u] > 0).unwrap_or(at);
    }
    Err(at)
}

pub(crate) fn few(items: usize, span: Span) -> Res<()> {
    if items > MAX_ITEMS {
        return err(
            "list-too-long",
            span,
            format!("more than {MAX_ITEMS} parameters, or integers in a list of elements"),
        );
    }
    Ok(())
}

fn unique<'a>(names: impl Iterator<Item = &'a Ident>) -> Res<()> {
    let mut seen = std::collections::HashSet::new();
    for n in names {
        if !seen.insert(&n.name) {
            return err("duplicate-name", n.span, format!("`{}` is defined twice", n.name));
        }
    }
    Ok(())
}

/// The structs that a type contains directly, and the enums, whose numbers start after the `structs` structs.
fn types_in(ty: &Ty, structs: usize, out: &mut Vec<usize>) {
    match ty {
        Ty::Struct(s) => out.push(*s),
        Ty::Enum(e) => out.push(structs + e),
        Ty::Tuple(tys) => tys.iter().for_each(|t| types_in(t, structs, out)),
        Ty::Arr(elem) => types_in(elem, structs, out),
        _ => {}
    }
}

/// The type of a value of type `ty` in a specification.
fn in_spec(ty: &Ty) -> Ty {
    match ty {
        Ty::Int(..) => Ty::Math,
        Ty::Tuple(tys) => Ty::Tuple(tys.iter().map(in_spec).collect()),
        other => other.clone(),
    }
}

impl Env {
    fn new(file: &ast::File) -> Result<Env, Vec<Diag>> {
        let mut env = Env::default();
        let mut diags = vec![];
        let structs = file.structs.iter().enumerate().map(|(i, s)| (&s.name, Item::Struct(i)));
        let enums = file.enums.iter().enumerate().map(|(i, e)| (&e.name, Item::Enum(i)));
        let fns = file.fns.iter().enumerate().map(|(i, f)| (&f.name, Item::Fn(i)));
        let specs = file.specs.iter().enumerate().map(|(i, f)| (&f.name, Item::Spec(i)));
        let consts = file.consts.iter().enumerate().map(|(i, c)| (&c.name, Item::Const(i)));
        for (name, item) in structs.chain(enums).chain(fns).chain(specs).chain(consts) {
            let builtin = name.name == "bool" || INTS.iter().any(|(n, _)| *n == name.name);
            if builtin || env.items.insert(name.name.clone(), item).is_some() {
                let message = format!("`{}` is already defined", name.name);
                diags.push(Diag { code: "duplicate-name", message, span: name.span });
            }
        }
        if diags.is_empty()
            && let Err(d) = env.signatures(file)
        {
            diags.push(d);
        }
        if diags.is_empty() { Ok(env) } else { Err(diags) }
    }

    fn signatures(&mut self, file: &ast::File) -> Res<()> {
        let (mut uses, structs) = (vec![], file.structs.len());
        for s in &file.structs {
            unique(s.fields.iter().map(|f| &f.0))?;
            let mut used = vec![];
            let tys = self.field_types(s.fields.iter().map(|f| &f.1), structs, &mut used)?;
            let fields = s.fields.iter().map(|f| f.0.name.clone()).zip(tys).collect();
            self.structs.push(Struct { name: s.name.name.clone(), fields });
            uses.push(used);
        }
        for e in &file.enums {
            unique(e.variants.iter().map(|v| &v.0))?;
            if e.variants.is_empty() {
                return err("empty-enum", e.name.span, format!("`{}` needs a variant", e.name.name));
            }
            let (mut variants, mut used) = (vec![], vec![]);
            for (name, tys) in &e.variants {
                variants.push((name.name.clone(), self.field_types(tys, structs, &mut used)?));
            }
            self.enums.push(Enum { name: e.name.name.clone(), variants });
            uses.push(used);
        }
        let names: Vec<_> =
            file.structs.iter().map(|s| &s.name).chain(file.enums.iter().map(|e| &e.name)).collect();
        let order = order(&uses).or_else(|i| {
            let code = if i < structs { "recursive-struct" } else { "recursive-enum" };
            err(code, names[i].span, format!("`{}` contains itself", names[i].name))
        })?;
        self.parts = vec![0; uses.len()];
        for i in order {
            let ty = if i < structs { Ty::Struct(i) } else { Ty::Enum(i - structs) };
            self.parts[i] = if i < structs {
                self.parts_of(self.structs[i].fields.iter().map(|f| &f.1))
            } else {
                // This also counts the tags, of which there are fewer than variants.
                let variants = self.enums[i - structs].variants.iter();
                variants.fold(1, |n, v| n.saturating_add(self.parts_of(&v.1)))
            };
            self.sized(&ty, names[i].span)?;
        }
        // An element can have the type of a struct that is defined later.
        let fields = file.structs.iter().flat_map(|s| s.fields.iter().map(|f| &f.1));
        let variants = file.enums.iter().flat_map(|e| e.variants.iter().flat_map(|v| &v.1));
        fields.chain(variants).try_for_each(|t| self.elements(t))?;
        for c in &file.consts {
            let ty = self.ty(&c.ty)?;
            if !matches!(ty, Ty::Int(..) | Ty::Bool) {
                return err("const-type", c.ty.span, "a constant must be an integer or a boolean");
            }
            let sig = Sig { params: vec![], ret: ty.clone() };
            let value = checker(self, &[], &sig, Mode::Code)?.check(&c.value, &ty)?.kind;
            self.consts.push((ty, value));
        }
        for f in &file.fns {
            few(f.params.len(), f.name.span)?;
            let params = self.params(&f.params)?;
            if f.name.name == "main"
                && let Some(i) = params.iter().position(|(by_ref, t)| {
                    let one = if let Ty::Arr(elem) = t { elem } else { t };
                    *by_ref || !matches!(one, Ty::Bool | Ty::Int(..))
                })
            {
                let message =
                    "`main` takes the values of integers, booleans and arrays of them, from the command line";
                return err("main-params", f.params[i].ty.span, message);
            }
            let ret = f.ret.as_ref().map_or(Ok(UNIT), |t| self.ty(t))?;
            self.fns.push(Sig { params, ret });
        }
        for f in &file.specs {
            few(f.params.len(), f.name.span)?;
            let params = self.params(&f.params)?;
            self.specs.push(Sig { params, ret: self.ty(&f.ret)? });
        }
        Ok(())
    }

    /// The type and the value.
    fn constant(&self, name: &str) -> Option<&(Ty, Kind)> {
        if let Some(Item::Const(i)) = self.items.get(name) { self.consts.get(*i) } else { None }
    }

    /// A variable with the name of a constant would give it another meaning.
    fn not_const(&self, name: &Ident) -> Res<()> {
        if self.constant(&name.name).is_some() {
            return err("shadowed-const", name.span, format!("`{}` is the name of a constant", name.name));
        }
        Ok(())
    }

    fn params(&self, params: &[ast::Param]) -> Res<Vec<(bool, Ty)>> {
        params.iter().map(|p| Ok((p.by_ref, self.ty(&p.ty)?))).collect()
    }

    /// Types of fields. Adds the structs and enums among them to `used`.
    fn field_types<'t>(
        &self,
        tys: impl IntoIterator<Item = &'t ast::Type>,
        structs: usize,
        used: &mut Vec<usize>,
    ) -> Res<Vec<Ty>> {
        let mut out = vec![];
        for t in tys {
            let ty = self.unsized_ty(t)?;
            if ty == UNIT {
                return err("unit-field", t.span, "a field can't have type `()`");
            }
            types_in(&ty, structs, used);
            out.push(ty);
        }
        Ok(out)
    }

    fn parts(&self, ty: &Ty) -> usize {
        match ty {
            Ty::Struct(s) => self.parts[*s],
            Ty::Enum(e) => self.parts[self.structs.len() + e],
            Ty::Tuple(tys) => self.parts_of(tys),
            Ty::Arr(elem) => self.parts(elem),
            _ => 1,
        }
    }

    /// Of a tuple.
    fn parts_of<'t>(&self, tys: impl IntoIterator<Item = &'t Ty>) -> usize {
        tys.into_iter().fold(1, |n, t| n.saturating_add(self.parts(t)))
    }

    fn sized(&self, ty: &Ty, span: Span) -> Res<()> {
        if self.parts(ty) > MAX_PARTS {
            return err("type-too-large", span, format!("a type with more than {MAX_PARTS} parts"));
        }
        Ok(())
    }

    fn ty(&self, t: &ast::Type) -> Res<Ty> {
        let ty = self.unsized_ty(t)?;
        self.sized(&ty, t.span)?;
        self.elements(t)?;
        Ok(ty)
    }

    /// How many integers and booleans there are in a value, or `None` if there is an array in it. An enum also has those
    /// that say which variant it is.
    fn scalars(&self, ty: &Ty) -> Option<usize> {
        match ty {
            Ty::Bool | Ty::Int(..) | Ty::Math => Some(1),
            Ty::Struct(s) => self.structs[*s].fields.iter().map(|f| self.scalars(&f.1)).sum(),
            Ty::Tuple(tys) => tys.iter().map(|t| self.scalars(t)).sum(),
            Ty::Enum(e) => {
                let variants = &self.enums[*e].variants;
                let fields =
                    variants.iter().flat_map(|v| &v.1).map(|t| self.scalars(t)).sum::<Option<usize>>()?;
                Some(fields + variants.len() - 1)
            }
            Ty::Arr(_) => None,
        }
    }

    /// Whether an array can have elements of this type.
    fn element(&self, ty: &Ty, span: Span) -> Res<()> {
        let message = match self.scalars(ty) {
            Some(0) => format!("{} has no integer or boolean, so an array can't hold it", self.show(ty)),
            None => "an array can't hold values with an array in them".into(),
            _ => return Ok(()),
        };
        err("array-element", span, message)
    }

    /// Checks the elements of the arrays in a type, when all structs are known.
    fn elements(&self, t: &ast::Type) -> Res<()> {
        match &t.kind {
            TypeKind::Name(_) => Ok(()),
            TypeKind::Array(elem) => self.element(&self.unsized_ty(elem)?, elem.span),
            TypeKind::Tuple(tys) => tys.iter().try_for_each(|t| self.elements(t)),
        }
    }

    fn unsized_ty(&self, t: &ast::Type) -> Res<Ty> {
        Ok(match &t.kind {
            TypeKind::Name(name) if name == "bool" => Ty::Bool,
            TypeKind::Name(name) => {
                if let Some((_, ty)) = INTS.iter().find(|(n, _)| n == name) {
                    ty.clone()
                } else if let Some(Item::Struct(s)) = self.items.get(name) {
                    Ty::Struct(*s)
                } else if let Some(Item::Enum(e)) = self.items.get(name) {
                    Ty::Enum(*e)
                } else {
                    return err("undefined-type", t.span, format!("there is no type `{name}`"));
                }
            }
            TypeKind::Array(elem) => Ty::Arr(self.unsized_ty(elem)?.into()),
            // Parentheses around one type only group.
            TypeKind::Tuple(tys) if tys.len() == 1 => self.unsized_ty(&tys[0])?,
            TypeKind::Tuple(tys) => Ty::Tuple(tys.iter().map(|t| self.unsized_ty(t)).collect::<Res<_>>()?),
        })
    }

    fn show(&self, ty: &Ty) -> String {
        match ty {
            Ty::Bool => "bool".into(),
            Ty::Int(..) => INTS.iter().find(|(_, t)| t == ty).map_or("int", |(n, _)| n).into(),
            Ty::Math => "integer".into(),
            Ty::Arr(t) => format!("[{}]", self.show(t)),
            Ty::Struct(s) => self.structs[*s].name.clone(),
            Ty::Enum(e) => self.enums[*e].name.clone(),
            Ty::Tuple(tys) => {
                format!("({})", tys.iter().map(|t| self.show(t)).collect::<Vec<_>>().join(", "))
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Code,
    Requires,
    Ensures,
    /// `decreases` of a function.
    Measure,
    /// `invariant` and `prove`, and `decreases` of a loop.
    Ghost,
    SpecFn,
}

struct Checker<'a> {
    env: &'a Env,
    mode: Mode,
    vars: Vec<Var>,
    /// Visible variables, innermost last.
    scope: Vec<VarId>,
    params: usize,
    /// How many of them are by value.
    vals: usize,
    has_ensures: bool,
    ret: Ty,
    /// The error for a call here, if calls aren't allowed.
    no_call: Option<&'static str>,
    /// Spec functions that were called.
    uses: Vec<usize>,
}

fn checker<'a>(env: &'a Env, params: &[ast::Param], sig: &Sig, mode: Mode) -> Res<Checker<'a>> {
    unique(params.iter().map(|p| &p.name))?;
    params.iter().try_for_each(|p| env.not_const(&p.name))?;
    let (refs, vals): (Vec<_>, Vec<_>) = params.iter().zip(&sig.params).partition(|(p, _)| p.by_ref);
    let vars = vals.iter().chain(&refs).map(|(p, (by_ref, ty))| Var {
        name: p.name.name.clone(),
        ty: ty.clone(),
        mutable: p.mutable || *by_ref,
    });
    Ok(Checker {
        env,
        mode,
        vars: vars.collect(),
        scope: (0..params.len()).collect(),
        params: params.len(),
        vals: vals.len(),
        has_ensures: false,
        ret: sig.ret.clone(),
        no_call: None,
        uses: vec![],
    })
}

fn function(env: &Env, f: &ast::Fn, sig: &Sig) -> Res<Fn> {
    let mut c = checker(env, &f.params, sig, Mode::Requires)?;
    let requires = c.clauses(&f.requires)?;
    c.mode = Mode::Ensures;
    let ensures = c.clauses(&f.ensures)?;
    c.mode = Mode::Measure;
    let decreases = c.measure(f.decreases.as_ref())?;
    c.mode = Mode::Code;
    c.has_ensures = !ensures.is_empty();
    let body = c.block(&f.body, Some(&sig.ret))?;
    if body.ty == Some(UNIT) && sig.ret != UNIT {
        let message = format!("`{}` can end without returning a value", f.name.name);
        return err("missing-return", f.name.span, message);
    }
    c.expect_block(&body, &f.body, &sig.ret)?;
    let number = |p: &ast::Param| c.vars[..c.params].iter().position(|v| v.name == p.name.name);
    Ok(Fn {
        order: f.params.iter().filter_map(number).collect(),
        name: f.name.name.clone(),
        span: f.name.span,
        params: c.params,
        vals: c.vals,
        vars: c.vars,
        ret: sig.ret.clone(),
        requires,
        ensures,
        decreases,
        body,
    })
}

fn spec_fn(env: &Env, f: &ast::SpecFn, sig: &Sig) -> Res<(SpecFn, Vec<usize>)> {
    let mut c = checker(env, &f.params, sig, Mode::SpecFn)?;
    let body = c.check(&f.body, &in_spec(&sig.ret))?;
    Ok((SpecFn { name: f.name.name.clone(), params: c.params, vars: c.vars, body }, c.uses))
}

fn is_arith(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
}

/// Whether the type of `e` depends on its context, because it is made of literals.
fn flexible(e: &ast::Expr) -> bool {
    let tail = |b: &ast::Block| b.tail.as_ref().is_none_or(|e| flexible(e));
    match &e.kind {
        A::Int(_) => true,
        A::Neg(a) => flexible(a),
        A::Bin(op, a, b) => is_arith(*op) && flexible(a) && flexible(b),
        A::Tuple(es) => es.iter().any(flexible),
        A::If(_, a, Some(b)) => tail(a) && tail(b),
        A::Match(_, arms) => arms.iter().all(|a| tail(&a.body)),
        _ => false,
    }
}

/// The variant `name` has `want` fields.
fn fields(name: &Ident, found: usize, want: usize, span: Span) -> Res<()> {
    if found != want {
        let message = format!("`{}` has {want} fields, not {found}", name.name);
        return err("wrong-arg-count", span, message);
    }
    Ok(())
}

impl Checker<'_> {
    fn lookup(&self, name: &str) -> Option<VarId> {
        self.scope.iter().rev().copied().find(|&v| self.vars[v].name == name)
    }

    fn declare(&mut self, name: &Ident, ty: Ty, mutable: bool) -> VarId {
        self.vars.push(Var { name: name.name.clone(), ty, mutable });
        self.scope.push(self.vars.len() - 1);
        self.vars.len() - 1
    }

    /// Whether a new variable of a function can have this name.
    fn may_shadow(&self, name: &Ident) -> Res<()> {
        if self.has_ensures && self.vars[..self.params].iter().any(|p| p.name == name.name) {
            let message = format!("`{}` would shadow a parameter, in a function with `ensures`", name.name);
            return err("shadowed-param", name.span, message);
        }
        self.env.not_const(name)
    }

    /// Whether a new variable of a specification can have this name. `code` is the error if not.
    fn is_new(&self, name: &Ident, code: &'static str) -> Res<()> {
        if self.lookup(&name.name).is_some() || self.env.items.contains_key(&name.name) {
            let message = format!("`{}` is already the name of something else", name.name);
            return err(code, name.span, message);
        }
        Ok(())
    }

    fn clauses(&mut self, clauses: &[ast::Expr]) -> Res<Vec<Expr>> {
        clauses.iter().map(|e| self.check(e, &Ty::Bool)).collect()
    }

    fn measure(&mut self, measure: Option<&ast::Expr>) -> Res<Option<Expr>> {
        measure.map(|e| self.check(e, &Ty::Math)).transpose()
    }

    fn ghost<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        self.mode = Mode::Ghost;
        let checked = f(self);
        self.mode = Mode::Code;
        checked
    }

    fn without_calls<T>(&mut self, code: &'static str, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let outer = self.no_call.replace(code);
        let checked = f(self);
        self.no_call = outer;
        checked
    }

    fn mismatch<T>(&self, span: Span, want: &Ty, found: &Ty) -> Res<T> {
        let message = format!("expected {}, found {}", self.env.show(want), self.env.show(found));
        err("type-mismatch", span, message)
    }

    fn block(&mut self, b: &ast::Block, want: Option<&Ty>) -> Res<Block> {
        let visible = self.scope.len();
        if self.mode != Mode::Code
            && let Some(s) = b.stmts.first()
        {
            return err("statement-in-spec", s.span, "a specification can't contain statements");
        }
        let mut stmts: Vec<Stmt> = vec![];
        let runs = |stmts: &[Stmt], span| match stmts.last() {
            Some(s) if s.leaves() => {
                err("unreachable-code", span, "this never runs, because the code before it returns")
            }
            _ => Ok(()),
        };
        for s in &b.stmts {
            runs(&stmts, s.span)?;
            stmts.push(self.stmt(s)?);
        }
        b.tail.as_ref().map_or(Ok(()), |e| runs(&stmts, e.span))?;
        let tail = b.tail.as_ref().map(|e| self.expr(e, want)).transpose()?.map(Box::new);
        self.scope.truncate(visible);
        let ty = match &tail {
            Some(e) => (!e.returns()).then(|| e.ty.clone()),
            None => (!stmts.last().is_some_and(Stmt::returns)).then_some(UNIT),
        };
        Ok(Block { stmts, tail, ty })
    }

    /// `block`, checked from `b`, has type `want` or always returns.
    fn expect_block(&self, block: &Block, b: &ast::Block, want: &Ty) -> Res<()> {
        match &block.ty {
            Some(ty) if ty != want => self.mismatch(b.tail.as_ref().map_or(b.span, |e| e.span), want, ty),
            _ => Ok(()),
        }
    }

    fn stmt(&mut self, s: &ast::Stmt) -> Res<Stmt> {
        let kind = match &s.kind {
            StmtKind::Let(names, ty, init) => {
                let init = match ty {
                    Some(t) => self.check(init, &self.env.ty(t)?)?,
                    None => self.expr(init, None)?,
                };
                unique(names.iter().map(|n| &n.1))?;
                let tys = match &init.ty {
                    ty if names.len() == 1 => vec![ty.clone()],
                    Ty::Tuple(tys) if tys.len() == names.len() => tys.clone(),
                    ty => {
                        let (n, ty) = (names.len(), self.env.show(ty));
                        let message = format!("a pattern with {n} names can't take a value of type {ty}");
                        return err("type-mismatch", s.span, message);
                    }
                };
                let mut vars = vec![];
                for ((mutable, name), ty) in names.iter().zip(tys) {
                    self.may_shadow(name)?;
                    vars.push(self.declare(name, ty, *mutable));
                }
                Do::Let(vars, init)
            }
            StmtKind::Assign(place, value) => {
                let (to, ty) = self.place(place)?;
                if to.index.is_some() && self.env.scalars(&ty) == Some(0) {
                    let message = format!("{} has no integer or boolean to store", self.env.show(&ty));
                    return err("array-element", place.span, message);
                }
                Do::Assign(to, self.check(value, &ty)?)
            }
            StmtKind::Expr(e) => Do::Expr(self.expr(e, None)?),
            StmtKind::Branch(e) => Do::Expr(self.check(e, &UNIT)?),
            StmtKind::While { cond, invariants, decreases, body } => {
                let cond = self.without_calls("call-in-loop-condition", |c| c.check(cond, &Ty::Bool))?;
                let invariants = self.ghost(|c| c.clauses(invariants))?;
                let decreases = self.ghost(|c| c.measure(decreases.as_ref()))?;
                let block = self.block(body, Some(&UNIT))?;
                self.expect_block(&block, body, &UNIT)?;
                Do::While { cond, invariants, decreases, body: block }
            }
            StmtKind::Return(Some(e)) => Do::Return(Some(self.check(e, &self.ret.clone())?)),
            StmtKind::Return(None) if self.ret != UNIT => {
                return self.mismatch(s.span, &self.ret, &UNIT);
            }
            StmtKind::Return(None) => Do::Return(None),
            StmtKind::Assert(e) => Do::Assert(self.check(e, &Ty::Bool)?),
            StmtKind::Prove(e) => Do::Prove(self.ghost(|c| c.check(e, &Ty::Bool))?),
        };
        Ok(Stmt { kind, span: s.span })
    }

    fn place(&mut self, e: &ast::Expr) -> Res<(Place, Ty)> {
        match &e.kind {
            A::Name(name) => {
                let var = self.variable(name, e.span)?;
                if !self.vars[var].mutable {
                    let message = format!("`{name}` isn't declared `mut`");
                    return err("assign-immutable", e.span, message);
                }
                let ty = self.vars[var].ty.clone();
                Ok((Place { var, var_ty: ty.clone(), path: vec![], index: None, part: vec![] }, ty))
            }
            A::Field(base, name) => {
                let (mut place, ty) = self.place(base)?;
                let (i, ty) = self.field(&ty, name)?;
                if place.index.is_some() { &mut place.part } else { &mut place.path }.push(i);
                Ok((place, ty))
            }
            A::Index(base, index) => {
                let (mut place, ty) = self.place(base)?;
                let (index, elem) = self.index(&ty, base.span, index)?;
                place.index = Some(index);
                Ok((place, elem))
            }
            _ => err("bad-place", e.span, "this can't be assigned to"),
        }
    }

    /// The place of an argument `&mut p` for a parameter of type `want`, after the arguments in `others`.
    fn borrow(&mut self, p: &ast::Expr, want: &Ty, others: &[Arg]) -> Res<Place> {
        let (place, ty) = self.place(p).map_err(|d| match d.code {
            "assign-immutable" | "bad-place" => Diag { code: "mut-place", ..d },
            _ => d,
        })?;
        if place.index.is_some() && self.env.scalars(&ty) == Some(0) {
            let message =
                format!("{} has no integer or boolean, so there is nothing to change", self.env.show(&ty));
            return err("mut-place", p.span, message);
        }
        if ty != *want {
            let (want, found) = (self.env.show(want), self.env.show(&ty));
            let message =
                format!("a `&mut {want}` parameter needs a place of exactly this type, not {found}");
            return err("mut-type", p.span, message);
        }
        // One is the other, or a part of it. That two elements of an array are different can depend on the values, but
        // `a[i].x` and `a[j].y` never overlap.
        let inside = |a: &[usize], b: &[usize]| a.iter().zip(b).all(|(a, b)| a == b);
        let overlaps = |q: &&Place| {
            q.var == place.var
                && inside(&q.path, &place.path)
                && match (&q.index, &place.index) {
                    (Some(i), Some(j)) => {
                        inside(&q.part, &place.part)
                            && matches!((&i.kind, &j.kind), (Kind::Int(i), Kind::Int(j)) if i == j)
                    }
                    _ => true,
                }
        };
        let mut others = others.iter().filter_map(|a| if let Arg::Place(q) = a { Some(q) } else { None });
        if let Some(q) = others.find(overlaps) {
            let message = format!(
                "this overlaps another `&mut` argument of this call, also in `{}`",
                self.vars[q.var].name
            );
            return err("mut-overlap", p.span, message);
        }
        Ok(place)
    }

    /// Whether this is a `&mut` parameter.
    fn is_ref(&self, v: VarId) -> bool {
        (self.vals..self.params).contains(&v)
    }

    fn variable(&self, name: &str, span: Span) -> Res<VarId> {
        let undefined = || err("undefined-name", span, format!("there is no variable `{name}`"));
        self.lookup(name).map_or_else(undefined, Ok)
    }

    fn field(&self, ty: &Ty, name: &Ident) -> Res<(usize, Ty)> {
        if let Ty::Struct(s) = ty {
            let fields = &self.env.structs[*s].fields;
            if let Some(i) = fields.iter().position(|f| f.0 == name.name) {
                return Ok((i, fields[i].1.clone()));
            }
        }
        let message = format!("{} has no field `{}`", self.env.show(ty), name.name);
        err("no-such-field", name.span, message)
    }

    /// Checks an index into an array of type `ty`, and returns the type of the element.
    fn index(&mut self, ty: &Ty, span: Span, index: &ast::Expr) -> Res<(Expr, Ty)> {
        let Ty::Arr(elem) = ty else {
            return err("not-an-array", span, format!("expected an array, found {}", self.env.show(ty)));
        };
        let index = self.expr(index, None)?;
        self.expect_int(&index)?;
        Ok((index, (**elem).clone()))
    }

    fn expect_int(&self, e: &Expr) -> Res<()> {
        if matches!(e.ty, Ty::Int(..) | Ty::Math) {
            return Ok(());
        }
        let message = format!("expected an integer, found {}", self.env.show(&e.ty));
        err("type-mismatch", e.span, message)
    }

    fn check(&mut self, e: &ast::Expr, want: &Ty) -> Res<Expr> {
        let x = self.expr(e, Some(want))?;
        if x.ty != *want {
            return self.mismatch(e.span, want, &x.ty);
        }
        Ok(x)
    }

    /// Two operands of the same type. A literal takes its type from the other operand.
    fn pair(&mut self, a: &ast::Expr, b: &ast::Expr, want: Option<&Ty>) -> Res<(Expr, Expr)> {
        if want.is_none() && flexible(a) && !flexible(b) {
            let y = self.expr(b, None)?;
            Ok((self.check(a, &y.ty)?, y))
        } else {
            let x = self.expr(a, want)?;
            let y = self.check(b, &x.ty)?;
            Ok((x, y))
        }
    }

    /// An element of a new array. `want` is the type of the array that the context expects.
    fn element(&mut self, e: &ast::Expr, want: Option<&Ty>) -> Res<Expr> {
        let want = want.and_then(|t| if let Ty::Arr(elem) = t { Some(&**elem) } else { None });
        let x = self.expr(e, want)?;
        self.env.element(&x.ty, e.span)?;
        Ok(x)
    }

    /// `want` is the type that the context expects. It only guides literals; `check` enforces it.
    fn expr(&mut self, e: &ast::Expr, want: Option<&Ty>) -> Res<Expr> {
        let spec = self.mode != Mode::Code;
        let math = |ty: &Ty| if spec { in_spec(ty) } else { ty.clone() };
        let want_int = want.filter(|t| matches!(t, Ty::Int(..)));
        let (kind, ty) = match &e.kind {
            A::Int(n) => {
                let ty = if spec { Ty::Math } else { want_int.cloned().unwrap_or(I64) };
                if let Ty::Int(lo, hi) = ty
                    && !(lo..=hi).contains(n)
                {
                    let message = format!("`{n}` doesn't fit in {}", self.env.show(&ty));
                    return err("literal-out-of-range", e.span, message);
                }
                (Kind::Int(*n), ty)
            }
            A::Bool(b) => (Kind::Bool(*b), Ty::Bool),
            A::Name(name) if self.env.constant(name).is_some() => {
                let (ty, value) = self.env.constant(name).expect("just found");
                (value.clone(), math(ty))
            }
            A::Name(name) => {
                let v = self.variable(name, e.span)?;
                if self.mode == Mode::Ensures && self.is_ref(v) {
                    let message = format!(
                        "write `final({name})` for the final value, or `old({name})` for the one on entry"
                    );
                    return err("bare-final", e.span, message);
                }
                if matches!(self.mode, Mode::Ensures | Mode::Measure) && self.vars[v].mutable {
                    let message = format!("write `old({name})` for the value of this parameter on entry");
                    return err("bare-mut-param", e.span, message);
                }
                (Kind::Var(v), math(&self.vars[v].ty))
            }
            A::Result => {
                if self.mode != Mode::Ensures || self.ret == UNIT {
                    let message = "`result` is only defined in `ensures`, if the function has a result";
                    return err("result-not-allowed", e.span, message);
                }
                (Kind::Result, math(&self.ret))
            }
            A::Old(name) => {
                if matches!(self.mode, Mode::Code | Mode::Requires | Mode::SpecFn) {
                    let message = "`old` is only defined in `ensures`, `decreases`, `invariant` and `prove`";
                    return err("old-not-allowed", e.span, message);
                }
                let v = self.variable(&name.name, name.span)?;
                if v >= self.params || !self.vars[v].mutable {
                    let message =
                        format!("`{}` doesn't refer to a `mut` or `&mut` parameter here", name.name);
                    return err("old-not-mut-param", name.span, message);
                }
                (Kind::Old(v), math(&self.vars[v].ty))
            }
            A::Final(name) => {
                if self.mode != Mode::Ensures {
                    return err("final-not-allowed", e.span, "`final` is only defined in `ensures`");
                }
                let v = self.variable(&name.name, name.span)?;
                if !self.is_ref(v) {
                    let message = format!("`{}` isn't a `&mut` parameter", name.name);
                    return err("final-not-mut-param", name.span, message);
                }
                (Kind::Final(v), math(&self.vars[v].ty))
            }
            A::Borrow(_) => {
                let message = "`&mut` is only allowed before an argument for a `&mut` parameter";
                return err("mut-position", e.span, message);
            }
            A::Neg(a) => {
                let x = self.expr(a, want_int)?;
                self.expect_int(&x)?;
                let ty = x.ty.clone();
                (Kind::Neg(x.into()), ty)
            }
            A::Not(a) => (Kind::Not(self.check(a, &Ty::Bool)?.into()), Ty::Bool),
            A::Bin(op, a, b) => {
                let (x, y, ty) = self.bin(*op, a, b, want_int, e.span)?;
                (Kind::Bin(*op, x.into(), y.into()), ty)
            }
            A::As(a, t) => {
                if spec {
                    let message = "integers are unbounded in specifications, so `as` isn't needed";
                    return err("cast-in-spec", e.span, message);
                }
                let (x, ty) = (self.expr(a, None)?, self.env.ty(t)?);
                if !matches!((&x.ty, &ty), (Ty::Int(..), Ty::Int(..))) {
                    let (from, to) = (self.env.show(&x.ty), self.env.show(&ty));
                    return err("bad-cast", e.span, format!("can't convert {from} to {to}"));
                }
                (Kind::Cast(x.into()), ty)
            }
            A::Field(a, name) => {
                let x = self.expr(a, None)?;
                let (i, ty) = self.field(&x.ty, name)?;
                (Kind::Field(x.into(), i), math(&ty))
            }
            A::TupleField(a, i) => {
                let x = self.expr(a, None)?;
                let ty = match &x.ty {
                    Ty::Tuple(tys) if *i < tys.len() => tys[*i].clone(),
                    ty => {
                        let message = format!("{} has no field `{i}`", self.env.show(ty));
                        return err("no-such-field", e.span, message);
                    }
                };
                (Kind::Field(x.into(), *i), ty)
            }
            A::Index(a, i) => {
                let x = self.expr(a, None)?;
                let (i, elem) = self.index(&x.ty, a.span, i)?;
                (Kind::Index(x.into(), i.into()), math(&elem))
            }
            A::Len(a) => {
                let x = self.expr(a, None)?;
                if !matches!(x.ty, Ty::Arr(_)) {
                    let message = format!("expected an array, found {}", self.env.show(&x.ty));
                    return err("not-an-array", a.span, message);
                }
                (Kind::Len(x.into()), math(&U64))
            }
            A::Call(name, args) => self.call(name, args, e.span)?,
            A::Tuple(es) => {
                let wants = match want {
                    Some(Ty::Tuple(tys)) if tys.len() == es.len() => tys.iter().map(Some).collect(),
                    _ => vec![None; es.len()],
                };
                let xs: Vec<Expr> = es.iter().zip(wants).map(|(e, w)| self.expr(e, w)).collect::<Res<_>>()?;
                let ty = Ty::Tuple(xs.iter().map(|x| x.ty.clone()).collect());
                self.env.sized(&ty, e.span)?;
                (Kind::Tuple(xs), ty)
            }
            A::Array(_) | A::Fill(..) if spec => {
                let message =
                    "a specification can't create an array; compare its length and elements instead";
                return err("array-in-spec", e.span, message);
            }
            A::Array(es) => {
                // As in `pair`, literals take their type from the others.
                let first = es.iter().position(|e| !flexible(e)).unwrap_or(0);
                let x = self.element(&es[first], want)?;
                let ty = x.ty.clone();
                let mut xs: Vec<Expr> = es[..first].iter().map(|e| self.check(e, &ty)).collect::<Res<_>>()?;
                xs.push(x);
                for e in &es[first + 1..] {
                    xs.push(self.check(e, &ty)?);
                }
                (Kind::Array(xs), Ty::Arr(ty.into()))
            }
            A::Fill(elem, len) => {
                let (x, n) = (self.element(elem, want)?, self.expr(len, None)?);
                self.expect_int(&n)?;
                let ty = Ty::Arr(x.ty.clone().into());
                (Kind::Fill(x.into(), n.into()), ty)
            }
            A::Struct(name, fields) => {
                let Some(Item::Struct(s)) = self.env.items.get(&name.name) else {
                    let message = format!("there is no struct `{}`", name.name);
                    return err("undefined-type", name.span, message);
                };
                unique(fields.iter().map(|f| &f.0))?;
                let mut xs = vec![];
                for (field, value) in fields {
                    let (i, ty) = self.field(&Ty::Struct(*s), field)?;
                    xs.push((i, self.check(value, &math(&ty))?));
                }
                let all = &self.env.structs[*s].fields;
                if let Some(i) = (0..all.len()).find(|i| xs.iter().all(|x| x.0 != *i)) {
                    let message = format!("the field `{}` is missing", all[i].0);
                    return err("missing-field", e.span, message);
                }
                (Kind::Struct(xs), Ty::Struct(*s))
            }
            A::Variant(of, name, args) => {
                let (id, i) = self.variant(of, name)?;
                let tys = &self.env.enums[id].variants[i].1;
                fields(name, args.len(), tys.len(), e.span)?;
                let args = args.iter().zip(tys).map(|(a, ty)| self.check(a, &math(ty)));
                (Kind::Variant(i, args.collect::<Res<_>>()?), Ty::Enum(id))
            }
            A::If(cond, then, other) => self.if_expr(cond, then, other.as_ref(), want, e.span)?,
            A::Match(value, arms) => self.match_expr(value, arms, want, e.span)?,
            A::Quant { forall, var, lo, hi, body } => {
                if !spec {
                    return err("spec-only", e.span, "quantifiers are only allowed in specifications");
                }
                let (lo, hi) = (self.check(lo, &Ty::Math)?, self.check(hi, &Ty::Math)?);
                self.is_new(var, "quantifier-shadows")?;
                let v = self.declare(var, Ty::Math, false);
                let body = self.check(body, &Ty::Bool)?;
                self.scope.pop();
                let (lo, hi, body) = (lo.into(), hi.into(), body.into());
                (Kind::Quant { forall: *forall, var: v, lo, hi, body }, Ty::Bool)
            }
        };
        Ok(Expr { kind, ty, span: e.span })
    }

    fn bin(
        &mut self,
        op: BinOp,
        a: &ast::Expr,
        b: &ast::Expr,
        want_int: Option<&Ty>,
        span: Span,
    ) -> Res<(Expr, Expr, Ty)> {
        let spec = self.mode != Mode::Code;
        match op {
            BinOp::Imp if !spec => err("spec-only", span, "`==>` is only allowed in specifications"),
            BinOp::And | BinOp::Or | BinOp::Imp => {
                let x = self.check(a, &Ty::Bool)?;
                let y = self.without_calls("call-in-short-circuit", |c| c.check(b, &Ty::Bool))?;
                Ok((x, y, Ty::Bool))
            }
            BinOp::Eq | BinOp::Ne => {
                let (x, y) = self.pair(a, b, None)?;
                if !spec && !matches!(x.ty, Ty::Bool | Ty::Int(..)) {
                    let message = format!("{} can only be compared in specifications", self.env.show(&x.ty));
                    return err("spec-only", span, message);
                }
                Ok((x, y, Ty::Bool))
            }
            BinOp::Perm if !spec => err("spec-only", span, "`permutation` is only allowed in specifications"),
            BinOp::Perm => {
                let (x, y) = self.pair(a, b, None)?;
                if !matches!(x.ty, Ty::Arr(_)) {
                    let message = format!("expected an array, found {}", self.env.show(&x.ty));
                    return err("not-an-array", x.span, message);
                }
                if !matches!(&x.ty, Ty::Arr(elem) if matches!(**elem, Ty::Bool | Ty::Int(..))) {
                    let message = "`permutation` only works for arrays of integers or booleans";
                    return err("permutation-element", span, message);
                }
                Ok((x, y, Ty::Bool))
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (x, y) = self.pair(a, b, None)?;
                self.expect_int(&x)?;
                Ok((x, y, Ty::Bool))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let (x, y) = self.pair(a, b, want_int)?;
                self.expect_int(&x)?;
                if spec && matches!(op, BinOp::Div | BinOp::Rem) && !matches!(y.kind, Kind::Int(1..)) {
                    let message = "in a specification, the divisor must be a literal above zero";
                    return err("spec-division", y.span, message);
                }
                let ty = x.ty.clone();
                Ok((x, y, ty))
            }
        }
    }

    fn call(&mut self, name: &Ident, args: &[ast::Expr], span: Span) -> Res<(Kind, Ty)> {
        let spec = self.mode != Mode::Code;
        let env = self.env;
        let (sig, id) = match env.items.get(&name.name) {
            Some(Item::Fn(f)) if !spec => (&env.fns[*f], *f),
            Some(Item::Spec(f)) if spec => (&env.specs[*f], *f),
            Some(Item::Fn(_)) => {
                let message = format!("`{}` is executable, so a specification can't call it", name.name);
                return err("fn-in-spec", span, message);
            }
            Some(Item::Spec(_)) => {
                let message = format!("`{}` is a `spec fn`, so code can't call it", name.name);
                return err("spec-fn-in-code", span, message);
            }
            _ => {
                let message = format!("there is no function `{}`", name.name);
                return err("undefined-function", name.span, message);
            }
        };
        if !spec && let Some(code) = self.no_call {
            let message = "a call isn't allowed in a loop condition, or on the right of `&&` and `||`";
            return err(code, span, message);
        }
        if args.len() != sig.params.len() {
            let message = format!("`{}` takes {} arguments, not {}", name.name, sig.params.len(), args.len());
            return err("wrong-arg-count", span, message);
        }
        let (mut xs, mut all) = (vec![], vec![]);
        for (arg, (by_ref, ty)) in args.iter().zip(&sig.params) {
            match &arg.kind {
                A::Borrow(p) if *by_ref => all.push(Arg::Place(self.borrow(p, ty, &all)?)),
                _ if *by_ref => {
                    let message =
                        format!("`{}` may change this argument, so it must be `&mut` and a place", name.name);
                    return err("mut-missing", arg.span, message);
                }
                _ if spec => xs.push(self.check(arg, &in_spec(ty))?),
                _ => all.push(Arg::Value(self.check(arg, ty)?)),
            }
        }
        if all.iter().filter(|a| matches!(a, Arg::Place(p) if p.index.is_some())).count() > MAX_ELEMENTS {
            let message =
                format!("more than {MAX_ELEMENTS} elements of arrays as `&mut` arguments of one call");
            return err("list-too-long", span, message);
        }
        if spec {
            self.uses.push(id);
            Ok((Kind::SpecCall(id, xs), in_spec(&sig.ret)))
        } else {
            Ok((Kind::Call(id, all), sig.ret.clone()))
        }
    }

    fn if_expr(
        &mut self,
        cond: &ast::Expr,
        then: &ast::Block,
        other: Option<&ast::Block>,
        want: Option<&Ty>,
        span: Span,
    ) -> Res<(Kind, Ty)> {
        let cond = self.check(cond, &Ty::Bool)?.into();
        let Some(other) = other else {
            if self.mode != Mode::Code {
                return err("missing-else", span, "in a specification, `if` needs an `else`");
            }
            let a = self.block(then, Some(&UNIT))?;
            self.expect_block(&a, then, &UNIT)?;
            return Ok((Kind::If(cond, a.into(), None), UNIT));
        };
        let a = self.block(then, want)?;
        let b = self.block(other, want.or(a.ty.as_ref()))?;
        let ty = match (&a.ty, &b.ty) {
            (Some(ty), _) => {
                self.expect_block(&b, other, ty)?;
                ty.clone()
            }
            (None, Some(ty)) => ty.clone(),
            (None, None) => want.cloned().unwrap_or(UNIT),
        };
        Ok((Kind::If(cond, a.into(), Some(b.into())), ty))
    }

    /// The enum and the number of the variant.
    fn variant(&self, of: &Ident, name: &Ident) -> Res<(usize, usize)> {
        let Some(Item::Enum(e)) = self.env.items.get(&of.name) else {
            return err("undefined-type", of.span, format!("there is no enum `{}`", of.name));
        };
        let i = self.env.enums[*e].variants.iter().position(|v| v.0 == name.name);
        let missing =
            || err("no-such-variant", name.span, format!("`{}` has no variant `{}`", of.name, name.name));
        i.map_or_else(missing, |i| Ok((*e, i)))
    }

    fn match_expr(
        &mut self,
        value: &ast::Expr,
        arms: &[ast::Arm],
        want: Option<&Ty>,
        span: Span,
    ) -> Res<(Kind, Ty)> {
        let env = self.env;
        let x = self.expr(value, None)?;
        let Ty::Enum(id) = x.ty else {
            let message = format!("expected an enum, found {}", env.show(&x.ty));
            return err("not-an-enum", value.span, message);
        };
        let variants = &env.enums[id].variants;
        let mut seen = vec![false; variants.len()];
        // Of the arms so far that don't always return.
        let mut ty: Option<Ty> = None;
        let mut out = vec![];
        for arm in arms {
            let visible = self.scope.len();
            let mut vars = vec![];
            let mut variant = None;
            let unreachable = if let Some(p) = &arm.pattern {
                let (of, i) = self.variant(&p.of, &p.variant)?;
                if of != id {
                    return self.mismatch(p.of.span, &Ty::Enum(id), &Ty::Enum(of));
                }
                fields(&p.variant, p.names.len(), variants[i].1.len(), arm.span)?;
                vars = self.pattern(&p.names, &variants[i].1)?;
                variant = Some(i);
                std::mem::replace(&mut seen[i], true)
            } else {
                let all = seen.iter().all(|s| *s);
                seen.fill(true);
                all
            };
            if unreachable {
                return err(
                    "unreachable-arm",
                    arm.span,
                    "the arms before take everything that this one does",
                );
            }
            let body = self.block(&arm.body, want.or(ty.as_ref()))?;
            self.scope.truncate(visible);
            if let Some(ty) = &ty {
                self.expect_block(&body, &arm.body, ty)?;
            } else {
                ty = body.ty.clone();
            }
            out.push(Arm { variant, vars, body });
        }
        if let Some(i) = seen.iter().position(|s| !s) {
            let message = format!("there is no arm for `{}::{}`", env.enums[id].name, variants[i].0);
            return err("missing-arm", span, message);
        }
        Ok((Kind::Match(x.into(), out), ty.or(want.cloned()).unwrap_or(UNIT)))
    }

    /// Declares the variables of a pattern for fields of the types `tys`.
    fn pattern(&mut self, names: &[(bool, Ident)], tys: &[Ty]) -> Res<Vec<VarId>> {
        let spec = self.mode != Mode::Code;
        let named = || names.iter().filter(|n| n.1.name != "_");
        unique(named().map(|n| &n.1))?;
        for (mutable, name) in named() {
            // It looks like a pattern for that variant, but would take every value.
            if self.env.enums.iter().any(|e| e.variants.iter().any(|v| v.0 == name.name)) {
                let message =
                    format!("`{}` is a variant, so a variable in a pattern can't have this name", name.name);
                return err("variant-as-name", name.span, message);
            }
            if !spec {
                self.may_shadow(name)?;
            } else if *mutable {
                return err("mut-in-spec", name.span, "nothing can be assigned in a specification");
            } else {
                self.is_new(name, "pattern-shadows")?;
            }
        }
        let tys = tys.iter().map(|ty| if spec { in_spec(ty) } else { ty.clone() });
        Ok(names.iter().zip(tys).map(|((mutable, name), ty)| self.declare(name, ty, *mutable)).collect())
    }
}
