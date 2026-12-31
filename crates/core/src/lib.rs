//! What is exchanged with the Lean checker: source trees, obligations and certificates.
//!
//! The logic is that of Troth Core. `formal/Troth/Syntax.lean` is normative, and
//! `docs/specification/CORE.md` defines the text format.

pub mod sexpr;
pub mod source;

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

/// The columns, which are arrays. The first one says how many rows there are.
pub type Table = Vec<Term>;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    Lit(bool),
    Cmp(Cmp, Term, Term),
    AEq(Term, Term),
    /// One table is a rearrangement of the rows of the other. An array is a table with one column.
    Perm(Table, Table),
    HasTy(Term, Ty),
    Not(Box<Form>),
    And(Box<Form>, Box<Form>),
    Or(Box<Form>, Box<Form>),
    Imp(Box<Form>, Box<Form>),
    All(Term, Term, Box<Form>),
}

pub type Label = u32;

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
    MulCong(Term, Term, Term),
    AEqRefl(Term),
    DivVar(Term, Term),
    SelOut(Term, Term),
    AEqTrans(Term, Term, Term),
    AEqExt(Term, Term),
    PermEq(Table, Table),
    PermTrans(Table, Table, Table),
    PermLen(Table, Table),
    PermSwap(Table, Term, Term),
    PermIndex(Table, Table, Term),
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
