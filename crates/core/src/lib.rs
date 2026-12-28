//! Troth Core: the abstract syntax shared with the Lean checker, and its S-expression form.
//!
//! `formal/Troth/Syntax.lean` is normative. `docs/specification/CORE.md` defines the text format.

pub mod sexpr;

pub type Var = u32;
/// Every literal in a program fits in `i128`; the Lean side is unbounded.
pub type Int = i128;

pub const MAX_LEN: Int = i64::MAX as Int;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int(Int, Int),
    Arr(Int, Int),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Cmp {
    Le,
    Lt,
    Eq,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AExp {
    Lit(Int),
    Var(Var),
    Bin(Op, Int, Int, Box<AExp>, Box<AExp>),
    Cast(Int, Int, Box<AExp>),
    Len(Box<AExp>),
    Idx(Box<AExp>, Box<AExp>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BExp {
    Lit(bool),
    Var(Var),
    Cmp(Cmp, AExp, AExp),
    Not(Box<BExp>),
    And(Box<BExp>, Box<BExp>),
    Or(Box<BExp>, Box<BExp>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Term {
    Lit(Int),
    Var(Var),
    BVar(u32),
    Bin(Op, Box<Term>, Box<Term>),
    Len(Box<Term>),
    Sel(Box<Term>, Box<Term>),
    Upd(Box<Term>, Box<Term>, Box<Term>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    Lit(bool),
    Cmp(Cmp, Term, Term),
    AEq(Term, Term),
    /// One array is a rearrangement of the other.
    Perm(Term, Term),
    HasTy(Term, Ty),
    Not(Box<Form>),
    And(Box<Form>, Box<Form>),
    Or(Box<Form>, Box<Form>),
    Imp(Box<Form>, Box<Form>),
    All(Term, Term, Box<Form>),
}

pub type Label = u32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Skip,
    Assign(Label, Var, AExp),
    AssignB(Label, Var, BExp),
    Store(Label, Var, AExp, AExp),
    /// The variable becomes a new array: element, then length.
    Fill(Label, Var, AExp, AExp),
    Seq(Box<Stmt>, Box<Stmt>),
    Ite(Label, BExp, Box<Stmt>, Box<Stmt>),
    /// Condition, invariant, measure, body.
    While(Label, BExp, Form, Option<Term>, Box<Stmt>),
    Assert(Label, BExp),
    Prove(Label, Form),
    Call(Label, Vec<Var>, u32, Vec<AExp>),
    Ret(Label, Vec<AExp>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fn {
    pub name: String,
    pub params: Vec<(Var, Ty)>,
    pub locals: Vec<(Var, Ty)>,
    pub rets: Vec<(Var, Ty)>,
    pub req: Form,
    pub ens: Form,
    /// Rank and measure, if the function claims to return.
    pub dec: Option<(u32, Term)>,
    pub body: Stmt,
}

pub type Prog = Vec<Fn>;

/// One proof obligation, as printed by `trothck vcgen`: `hyps` entail `goal`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ob {
    pub func: u32,
    pub label: Label,
    pub kind: String,
    pub hyps: Vec<Form>,
    pub goal: Form,
    /// `(x, n)` if program variable `x` now has the value of logical variable `n`. Only for messages.
    pub vars: Vec<(Var, Var)>,
}

/// A valid formula that a certificate may add to the context. See CORE.md for the statements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lemma {
    SelUpd(Term, Term, Term, Term),
    Div(Term, Int),
    CongSel(Term, Term, Term),
    CongArr(Term, Term, Term),
    MulMono(Term, Term, Term),
    AEqRefl(Term),
    DivVar(Term, Term),
    SelOut(Term, Term),
    AEqTrans(Term, Term, Term),
    AEqExt(Term, Term),
    PermEq(Term, Term),
    PermTrans(Term, Term, Term),
    PermLen(Term, Term),
    PermSwap(Term, Term, Term),
}

/// A refutation of a context, which starts as `hyps ++ [not goal]`. Indices refer to positions in
/// the context, and every rule that adds formulas appends them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cert {
    Lin(Vec<(u32, Int)>),
    Contra(u32, u32),
    Expand(u32, Box<Cert>),
    Cases(u32, Box<Cert>, Box<Cert>),
    Split(Form, Box<Cert>, Box<Cert>),
    Inst(u32, Term, Box<Cert>),
    Skolem(u32, Box<Cert>),
    Elem(u32, Term, Box<Cert>),
    Lem(Lemma, Box<Cert>),
}
