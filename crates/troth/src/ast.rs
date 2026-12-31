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
    Final(Ident),
    /// `&mut a.b`
    Borrow(Box<Expr>),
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
    /// `Enum::Variant(a, b)`
    Variant(Ident, Ident, Vec<Expr>),
    If(Box<Expr>, Block, Option<Block>),
    Match(Box<Expr>, Vec<Arm>),
    Quant {
        forall: bool,
        var: Ident,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

#[derive(Clone, Debug)]
pub struct Arm {
    /// `None` is `_`, which takes every variant that is left.
    pub pattern: Option<Pattern>,
    /// Of the pattern.
    pub span: Span,
    pub body: Block,
}

/// `Enum::Variant(a, mut b, _)`
#[derive(Clone, Debug)]
pub struct Pattern {
    pub of: Ident,
    pub variant: Ident,
    /// The flag is `mut`, and the name can be `_`.
    pub names: Vec<(bool, Ident)>,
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
    /// An `if` or `match` in statement position, whose blocks have no value.
    Branch(Expr),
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
    /// `&mut` before the type.
    pub by_ref: bool,
    pub name: Ident,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub struct Fn {
    /// `partial` in front of it, which only an approved file can have.
    pub partial: bool,
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Option<Type>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    /// In an approved file, a call of the function itself.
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

#[derive(Clone, Debug)]
pub struct Enum {
    pub name: Ident,
    pub variants: Vec<(Ident, Vec<Type>)>,
}

/// `const NAME: TYPE = VALUE;`, where the value is a literal.
#[derive(Clone, Debug)]
pub struct Const {
    pub name: Ident,
    pub ty: Type,
    pub value: Expr,
}

#[derive(Clone, Debug, Default)]
pub struct File {
    pub consts: Vec<Const>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub fns: Vec<Fn>,
    pub specs: Vec<SpecFn>,
    /// Every item in the order of the source, functions up to the end of `ensures`.
    pub items: Vec<Span>,
}
