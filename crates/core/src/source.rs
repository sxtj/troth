//! Source trees: what a program means, before `trothck` lowers it to core. `formal/Troth/Source.lean` is
//! normative, and `docs/specification/SOURCE.md` defines the text format.

use crate::{Cmp, Int, Op};
use std::fmt::{self, Display, Formatter};

/// Structs and tuples are nested pairs that end in `Unit`. An enum is a tree of sums, with the tuple of the fields of
/// one variant at each leaf. A `bool` is an integer from 0 to 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Unit,
    Int(Int, Int),
    Arr(Int, Int),
    Pair(Box<Ty>, Box<Ty>),
    Sum(Box<Ty>, Box<Ty>),
    /// An array of structs or tuples that are made of integers.
    Rows(Box<Ty>),
}

/// An operation on one value. Two operands are a pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Prim {
    Bin(Op, Int, Int),
    Cast(Int, Int),
    Cmp(Cmp),
    Not,
    Len,
    Idx,
    Fill(Int, Int),
    Collect(Int, Int),
    Pick(Vec<usize>),
    /// An element of an array of structs.
    Row,
    /// An array of structs of this type.
    FillRows(Ty),
    CollectRows(Ty),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Place {
    Unit,
    Var(usize),
    Fst(Box<Place>),
    Snd(Box<Place>),
    Pair(Box<Place>, Box<Place>),
    /// The element of an array whose index is in this variable, or the part of it at the end of this path, where `true` is
    /// the second part of a pair. Only in a call.
    Elem(Box<Place>, usize, Vec<bool>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Spec {
    Unit,
    Lit(Int),
    Var(usize),
    Old(usize),
    Result,
    Bound(usize),
    Arg(usize),
    Pair(Box<Spec>, Box<Spec>),
    Fst(Box<Spec>),
    Snd(Box<Spec>),
    Inl(Box<Spec>),
    Inr(Box<Spec>),
    Case(Box<Spec>, Box<Spec>, Box<Spec>),
    Bin(Op, Box<Spec>, Box<Spec>),
    Len(Box<Spec>),
    Idx(Box<Spec>, Box<Spec>),
    /// With the type of the element.
    Row(Ty, Box<Spec>, Box<Spec>),
    Cmp(Cmp, Box<Spec>, Box<Spec>),
    Same(Box<Spec>, Box<Spec>),
    Perm(Box<Spec>, Box<Spec>),
    Not(Box<Spec>),
    And(Box<Spec>, Box<Spec>),
    Or(Box<Spec>, Box<Spec>),
    Imp(Box<Spec>, Box<Spec>),
    Ite(Box<Spec>, Box<Spec>, Box<Spec>),
    All(Box<Spec>, Box<Spec>, Box<Spec>),
    App(Box<Spec>, Box<Spec>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exp {
    Unit,
    Lit(Int),
    Var(usize),
    Pair(Box<Exp>, Box<Exp>),
    Fst(Box<Exp>),
    Snd(Box<Exp>),
    /// With the type of the other side.
    Inl(Ty, Box<Exp>),
    Inr(Ty, Box<Exp>),
    /// The type of the result, the sum, where to put what is inside, and what to do then.
    Case(Ty, Box<Exp>, Place, Place, Box<Exp>, Box<Exp>),
    Prim(Prim, Box<Exp>),
    And(Box<Exp>, Box<Exp>),
    Or(Box<Exp>, Box<Exp>),
    Ite(Ty, Box<Exp>, Box<Exp>, Box<Exp>),
    Seq(Box<Exp>, Box<Exp>),
    Assign(Place, Box<Exp>),
    Store(Place, Box<Exp>),
    /// Into a part of an element of an array of structs. On the way to it, `false` is `fst` and `true` is `snd`.
    StoreRow(Place, Vec<bool>, Box<Exp>),
    /// Condition, invariant, measure, body.
    Loop(Box<Exp>, Spec, Option<Spec>, Box<Exp>),
    Ret(Ty, Box<Exp>),
    Assert(Box<Exp>),
    Prove(Spec),
    /// The function, the arguments by value, and the places for the `&mut` parameters.
    Call(usize, Box<Exp>, Place),
    At(u32, Box<Exp>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fn {
    pub name: String,
    /// First those by value, then the `&mut` ones.
    pub params: Vec<Ty>,
    /// The number of parameters by value.
    pub vals: usize,
    pub locals: Vec<Ty>,
    pub ret: Ty,
    pub req: Spec,
    pub ens: Spec,
    /// Rank and measure, if the function claims to return.
    pub dec: Option<(u32, Spec)>,
    pub body: Exp,
}

pub type Prog = Vec<Fn>;

impl Ty {
    /// The integers and arrays in a value, in order. Each becomes a variable in core. A sum has a tag, which is 0 for a
    /// left value, and both sides.
    pub fn leaves(&self) -> Vec<crate::Ty> {
        match self {
            Ty::Unit => vec![],
            Ty::Int(lo, hi) => vec![crate::Ty::Int(*lo, *hi)],
            Ty::Arr(lo, hi) => vec![crate::Ty::Arr(*lo, *hi)],
            Ty::Pair(a, b) => [a.leaves(), b.leaves()].concat(),
            Ty::Sum(a, b) => [vec![crate::Ty::Int(0, 1)], a.leaves(), b.leaves()].concat(),
            // A column for each integer of an element.
            Ty::Rows(t) => {
                let column = |t| match t {
                    crate::Ty::Int(lo, hi) | crate::Ty::Arr(lo, hi) => crate::Ty::Arr(lo, hi),
                };
                t.leaves().into_iter().map(column).collect()
            }
        }
    }
}

impl Exp {
    /// The expressions directly inside this one, in the order they are evaluated.
    pub fn parts(&self) -> Vec<&Exp> {
        match self {
            Exp::Unit | Exp::Lit(_) | Exp::Var(_) | Exp::Prove(_) => vec![],
            Exp::Fst(a) | Exp::Snd(a) | Exp::Prim(_, a) | Exp::Assign(_, a) | Exp::Store(_, a) => vec![a],
            Exp::Ret(_, a) | Exp::Assert(a) | Exp::Call(_, a, _) | Exp::At(_, a) | Exp::StoreRow(_, _, a) => {
                vec![a]
            }
            Exp::Inl(_, a) | Exp::Inr(_, a) => vec![a],
            Exp::Pair(a, b) | Exp::And(a, b) | Exp::Or(a, b) | Exp::Seq(a, b) => vec![a, b],
            Exp::Loop(a, _, _, b) => vec![a, b],
            Exp::Ite(_, a, b, c) | Exp::Case(_, a, _, _, b, c) => vec![a, b, c],
        }
    }

    pub fn parts_mut(&mut self) -> Vec<&mut Exp> {
        match self {
            Exp::Unit | Exp::Lit(_) | Exp::Var(_) | Exp::Prove(_) => vec![],
            Exp::Fst(a) | Exp::Snd(a) | Exp::Prim(_, a) | Exp::Assign(_, a) | Exp::Store(_, a) => vec![a],
            Exp::Ret(_, a) | Exp::Assert(a) | Exp::Call(_, a, _) | Exp::At(_, a) | Exp::StoreRow(_, _, a) => {
                vec![a]
            }
            Exp::Inl(_, a) | Exp::Inr(_, a) => vec![a],
            Exp::Pair(a, b) | Exp::And(a, b) | Exp::Or(a, b) | Exp::Seq(a, b) => vec![a, b],
            Exp::Loop(a, _, _, b) => vec![a, b],
            Exp::Ite(_, a, b, c) | Exp::Case(_, a, _, _, b, c) => vec![a, b, c],
        }
    }

    /// The functions that this calls.
    pub fn callees(&self) -> Vec<usize> {
        let mut out: Vec<usize> = self.parts().into_iter().flat_map(Exp::callees).collect();
        if let Exp::Call(f, ..) = self {
            out.push(*f);
        }
        out
    }

    /// Replaces the function index of every call.
    pub fn renumber(&mut self, new_index: &dyn std::ops::Fn(usize) -> usize) {
        if let Exp::Call(f, ..) = self {
            *f = new_index(*f);
        }
        self.parts_mut().into_iter().for_each(|e| e.renumber(new_index));
    }
}

/// `(head part..)`
fn node(f: &mut Formatter, head: &dyn Display, parts: &[&dyn Display]) -> fmt::Result {
    write!(f, "({head}")?;
    parts.iter().try_for_each(|p| write!(f, " {p}"))?;
    f.write_str(")")
}

/// A path in pairs: 0 for the first part, 1 for the second.
fn sides(way: &[bool]) -> String {
    format!("({})", words(&way.iter().map(|&snd| snd as usize).collect::<Vec<_>>()))
}

impl Display for Ty {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Ty::Unit => f.write_str("unit"),
            Ty::Int(lo, hi) => node(f, &"int", &[lo, hi]),
            Ty::Arr(lo, hi) => node(f, &"arr", &[lo, hi]),
            Ty::Pair(a, b) => node(f, &"pair", &[a, b]),
            Ty::Sum(a, b) => node(f, &"sum", &[a, b]),
            Ty::Rows(t) => node(f, &"rows", &[t]),
        }
    }
}

impl Display for Place {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Place::Unit => f.write_str("unit"),
            Place::Var(x) => node(f, &"var", &[x]),
            Place::Fst(p) => node(f, &"fst", &[p]),
            Place::Snd(p) => node(f, &"snd", &[p]),
            Place::Pair(p, q) => node(f, &"pair", &[p, q]),
            Place::Elem(p, i, way) if way.is_empty() => node(f, &"elem", &[p, i]),
            Place::Elem(p, i, way) => node(f, &"elem", &[p, i, &sides(way)]),
        }
    }
}

impl Display for Spec {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Spec::Unit => f.write_str("unit"),
            Spec::Lit(n) => write!(f, "{n}"),
            Spec::Var(x) => node(f, &"var", &[x]),
            Spec::Old(x) => node(f, &"old", &[x]),
            Spec::Result => f.write_str("result"),
            Spec::Bound(i) => node(f, &"bound", &[i]),
            Spec::Arg(i) => node(f, &"arg", &[i]),
            Spec::Pair(a, b) => node(f, &"pair", &[a, b]),
            Spec::Fst(a) => node(f, &"fst", &[a]),
            Spec::Snd(a) => node(f, &"snd", &[a]),
            Spec::Inl(a) => node(f, &"inl", &[a]),
            Spec::Inr(a) => node(f, &"inr", &[a]),
            Spec::Case(a, p, q) => node(f, &"case", &[a, p, q]),
            Spec::Bin(op, a, b) => node(f, op, &[a, b]),
            Spec::Len(a) => node(f, &"len", &[a]),
            Spec::Idx(a, i) => node(f, &"idx", &[a, i]),
            Spec::Row(t, a, i) => node(f, &"row", &[t, a, i]),
            Spec::Cmp(c, a, b) => node(f, c, &[a, b]),
            Spec::Same(a, b) => node(f, &"same", &[a, b]),
            Spec::Perm(a, b) => node(f, &"perm", &[a, b]),
            Spec::Not(p) => node(f, &"not", &[p]),
            Spec::And(p, q) => node(f, &"and", &[p, q]),
            Spec::Or(p, q) => node(f, &"or", &[p, q]),
            Spec::Imp(p, q) => node(f, &"imp", &[p, q]),
            Spec::Ite(c, a, b) => node(f, &"ite", &[c, a, b]),
            Spec::All(lo, hi, p) => node(f, &"all", &[lo, hi, p]),
            Spec::App(g, a) => node(f, &"app", &[g, a]),
        }
    }
}

impl Display for Exp {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Exp::Unit => f.write_str("unit"),
            Exp::Lit(n) => write!(f, "{n}"),
            Exp::Var(x) => node(f, &"var", &[x]),
            Exp::Pair(a, b) => node(f, &"pair", &[a, b]),
            Exp::Fst(a) => node(f, &"fst", &[a]),
            Exp::Snd(a) => node(f, &"snd", &[a]),
            Exp::Inl(t, a) => node(f, &"inl", &[t, a]),
            Exp::Inr(t, a) => node(f, &"inr", &[t, a]),
            Exp::Case(t, e, p, q, a, b) => write!(f, "(case {t} {e} {p} {q}\n{a}\n{b})"),
            Exp::Prim(p, a) => match p {
                Prim::Bin(op, lo, hi) => node(f, op, &[lo, hi, a]),
                Prim::Cast(lo, hi) => node(f, &"cast", &[lo, hi, a]),
                Prim::Cmp(c) => node(f, c, &[a]),
                Prim::Not => node(f, &"not", &[a]),
                Prim::Len => node(f, &"len", &[a]),
                Prim::Idx => node(f, &"idx", &[a]),
                Prim::Fill(lo, hi) => node(f, &"fill", &[lo, hi, a]),
                Prim::Collect(lo, hi) => node(f, &"collect", &[lo, hi, a]),
                Prim::Pick(is) => node(f, &"pick", &[&format!("({})", words(is)), a]),
                Prim::Row => node(f, &"row", &[a]),
                Prim::FillRows(t) => node(f, &"fillrows", &[t, a]),
                Prim::CollectRows(t) => node(f, &"collectrows", &[t, a]),
            },
            Exp::And(a, b) => node(f, &"and", &[a, b]),
            Exp::Or(a, b) => node(f, &"or", &[a, b]),
            Exp::Ite(t, c, a, b) => write!(f, "(ite {t} {c}\n{a}\n{b})"),
            Exp::Seq(a, b) => write!(f, "(seq {a}\n{b})"),
            Exp::Assign(p, a) => node(f, &"assign", &[p, a]),
            Exp::Store(p, a) => node(f, &"store", &[p, a]),
            Exp::StoreRow(p, way, a) => node(f, &"storerow", &[p, &sides(way), a]),
            Exp::Loop(c, inv, None, a) => write!(f, "(loop {c}\n{inv}\n{a})"),
            Exp::Loop(c, inv, Some(d), a) => write!(f, "(loop {c}\n{inv}\n(dec {d})\n{a})"),
            Exp::Ret(t, a) => node(f, &"ret", &[t, a]),
            Exp::Assert(c) => node(f, &"assert", &[c]),
            Exp::Prove(p) => node(f, &"prove", &[p]),
            Exp::Call(g, a, p) => node(f, &"call", &[g, a, p]),
            Exp::At(l, a) => node(f, &"at", &[l, a]),
        }
    }
}

impl Display for Fn {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "(fn {}", self.name)?;
        let (vals, muts) = self.params.split_at(self.vals);
        for (head, tys) in [("params", vals), ("muts", muts), ("locals", &self.locals)] {
            write!(f, "\n({head}")?;
            tys.iter().try_for_each(|t| write!(f, " {t}"))?;
            f.write_str(")")?;
        }
        write!(f, "\n(ret {})\n(req {})\n(ens {})\n", self.ret, self.req, self.ens)?;
        if let Some((rank, d)) = &self.dec {
            writeln!(f, "(dec {rank} {d})")?;
        }
        write!(f, "{})", self.body)
    }
}

fn words(items: &[usize]) -> String {
    items.iter().map(usize::to_string).collect::<Vec<_>>().join(" ")
}

pub fn program(p: &Prog) -> String {
    let fns: String = p.iter().map(|f| format!("\n{f}")).collect();
    format!("(program{fns})\n")
}
