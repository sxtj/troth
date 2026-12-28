//! Untyped syntax tree. Specifications and code share the expression type; `types` tells them apart.

use crate::diag::Span;

#[derive(Clone, Debug)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    Name(String),
    Array(Box<Type>),
    Tuple(Vec<Type>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Imp,
    /// `permutation(a, b)`
    Perm,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i128),
    Bool(bool),
    Name(String),
    Result,
    Old(Ident),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    As(Box<Expr>, Type),
    Field(Box<Expr>, Ident),
    TupleField(Box<Expr>, usize),
    Index(Box<Expr>, Box<Expr>),
    Len(Box<Expr>),
    Call(Ident, Vec<Expr>),
    Tuple(Vec<Expr>),
    /// `[a, b]`, with at least one element.
    Array(Vec<Expr>),
    /// `[element; length]`
    Fill(Box<Expr>, Box<Expr>),
    Struct(Ident, Vec<(Ident, Expr)>),
    If(Box<Expr>, Block, Option<Block>),
    Quant {
        forall: bool,
        var: Ident,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    /// One name, or a tuple pattern with at least two. The flag is `mut`.
    Let(Vec<(bool, Ident)>, Option<Type>, Expr),
    Assign(Expr, Expr),
    /// The value is discarded.
    Expr(Expr),
    /// An `if` in statement position, whose blocks have no value.
    If(Expr),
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

#[derive(Clone, Debug)]
pub struct Param {
    pub mutable: bool,
    pub name: Ident,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub struct Fn {
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Option<Type>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct SpecFn {
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Type,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub struct Struct {
    pub name: Ident,
    pub fields: Vec<(Ident, Type)>,
}

#[derive(Clone, Debug, Default)]
pub struct File {
    pub structs: Vec<Struct>,
    pub fns: Vec<Fn>,
    pub specs: Vec<SpecFn>,
}
