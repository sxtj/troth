//! Text format shared with `trothck`. See `docs/specification/CORE.md`.

use crate::*;
use std::fmt::{self, Display, Write};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sexpr {
    Atom(String),
    List(Vec<Sexpr>),
}

/// Reads every S-expression in `text`.
pub fn parse(text: &str) -> Result<Vec<Sexpr>, String> {
    let mut stack: Vec<Vec<Sexpr>> = vec![vec![]];
    let mut atom = String::new();
    for c in text.chars().chain([' ']) {
        if !atom.is_empty() && (c.is_whitespace() || c == '(' || c == ')') {
            stack.last_mut().unwrap().push(Sexpr::Atom(std::mem::take(&mut atom)));
        }
        match c {
            '(' => stack.push(vec![]),
            ')' => {
                let done = stack.pop().unwrap();
                stack.last_mut().ok_or("unmatched )")?.push(Sexpr::List(done));
            }
            c if c.is_whitespace() => {}
            c => atom.push(c),
        }
    }
    if stack.len() != 1 {
        return Err("unclosed (".into());
    }
    Ok(stack.pop().unwrap())
}

type Read<T> = Result<T, String>;

impl Sexpr {
    pub fn atom(&self) -> Read<&str> {
        match self {
            Sexpr::Atom(a) => Ok(a),
            Sexpr::List(_) => Err(format!("expected an atom, found {self}")),
        }
    }
    pub fn list(&self) -> Read<&[Sexpr]> {
        match self {
            Sexpr::List(l) => Ok(l),
            Sexpr::Atom(_) => Err(format!("expected a list, found {self}")),
        }
    }
    /// Splits `(head rest..)`.
    pub fn node(&self) -> Read<(&str, &[Sexpr])> {
        let (head, rest) = self.list()?.split_first().ok_or("empty list")?;
        Ok((head.atom()?, rest))
    }
    pub fn num<T: std::str::FromStr>(&self) -> Read<T> {
        self.atom()?.parse().map_err(|_| format!("bad number {self}"))
    }
}

impl Display for Sexpr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Sexpr::Atom(a) => f.write_str(a),
            Sexpr::List(l) => write!(f, "({})", join(l)),
        }
    }
}

fn join<T: Display>(items: &[T]) -> String {
    let mut out = String::new();
    for (i, x) in items.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        write!(out, "{x}").unwrap();
    }
    out
}

impl Op {
    pub const ALL: [(Op, &str); 5] =
        [(Op::Add, "add"), (Op::Sub, "sub"), (Op::Mul, "mul"), (Op::Div, "div"), (Op::Mod, "mod")];
}

impl Display for Op {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(Op::ALL[*self as usize].1)
    }
}

impl Cmp {
    pub const ALL: [(Cmp, &str); 3] = [(Cmp::Le, "le"), (Cmp::Lt, "lt"), (Cmp::Eq, "eq")];
}

impl Display for Cmp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(Cmp::ALL[*self as usize].1)
    }
}

impl Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Ty::Int(lo, hi) => write!(f, "(int {lo} {hi})"),
            Ty::Arr(lo, hi) => write!(f, "(arr {lo} {hi})"),
        }
    }
}

impl Display for AExp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            AExp::Lit(n) => write!(f, "{n}"),
            AExp::Var(x) => write!(f, "(var {x})"),
            AExp::Bin(op, lo, hi, a, b) => write!(f, "({op} {lo} {hi} {a} {b})"),
            AExp::Cast(lo, hi, a) => write!(f, "(cast {lo} {hi} {a})"),
            AExp::Len(a) => write!(f, "(len {a})"),
            AExp::Idx(a, i) => write!(f, "(idx {a} {i})"),
        }
    }
}

impl Display for BExp {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            BExp::Lit(b) => write!(f, "{b}"),
            BExp::Var(x) => write!(f, "(var {x})"),
            BExp::Cmp(c, a, b) => write!(f, "({c} {a} {b})"),
            BExp::Not(a) => write!(f, "(not {a})"),
            BExp::And(a, b) => write!(f, "(and {a} {b})"),
            BExp::Or(a, b) => write!(f, "(or {a} {b})"),
        }
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Term::Lit(n) => write!(f, "{n}"),
            Term::Var(x) => write!(f, "(var {x})"),
            Term::BVar(i) => write!(f, "(bvar {i})"),
            Term::Bin(op, a, b) => write!(f, "({op} {a} {b})"),
            Term::Len(a) => write!(f, "(len {a})"),
            Term::Sel(a, i) => write!(f, "(sel {a} {i})"),
            Term::Upd(a, i, v) => write!(f, "(upd {a} {i} {v})"),
        }
    }
}

impl Display for Form {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Form::Lit(b) => write!(f, "{b}"),
            Form::Cmp(c, a, b) => write!(f, "({c} {a} {b})"),
            Form::AEq(a, b) => write!(f, "(aeq {a} {b})"),
            Form::Perm(a, b) => write!(f, "(perm {a} {b})"),
            Form::HasTy(t, ty) => write!(f, "(hasty {t} {ty})"),
            Form::Not(p) => write!(f, "(not {p})"),
            Form::And(p, q) => write!(f, "(and {p} {q})"),
            Form::Or(p, q) => write!(f, "(or {p} {q})"),
            Form::Imp(p, q) => write!(f, "(imp {p} {q})"),
            Form::All(lo, hi, p) => write!(f, "(all {lo} {hi} {p})"),
        }
    }
}

impl Display for Stmt {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Stmt::Skip => write!(f, "(skip)"),
            Stmt::Assign(l, x, e) => write!(f, "(assign {l} {x} {e})"),
            Stmt::AssignB(l, x, b) => write!(f, "(assignb {l} {x} {b})"),
            Stmt::Store(l, a, i, e) => write!(f, "(store {l} {a} {i} {e})"),
            Stmt::Fill(l, a, e, n) => write!(f, "(fill {l} {a} {e} {n})"),
            Stmt::Seq(s, t) => write!(f, "(seq {s}\n{t})"),
            Stmt::Ite(l, b, s, t) => write!(f, "(ite {l} {b}\n{s}\n{t})"),
            Stmt::While(l, b, inv, None, s) => write!(f, "(while {l} {b}\n{inv}\n{s})"),
            Stmt::While(l, b, inv, Some(t), s) => {
                write!(f, "(while {l} {b}\n{inv}\n(dec {t})\n{s})")
            }
            Stmt::Assert(l, b) => write!(f, "(assert {l} {b})"),
            Stmt::Prove(l, p) => write!(f, "(prove {l} {p})"),
            Stmt::Call(l, xs, func, args) => write!(f, "(call {l} ({}) {func} ({}))", join(xs), join(args)),
            Stmt::Ret(l, es) => write!(f, "(ret {l} ({}))", join(es)),
        }
    }
}

fn typed(vars: &[(Var, Ty)]) -> String {
    join(&vars.iter().map(|(x, ty)| format!("({x} {ty})")).collect::<Vec<_>>())
}

impl Display for Fn {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "(fn {}\n(params {})\n(locals {})\n(rets {})\n(req {})\n(ens {})\n{}{})",
            self.name,
            typed(&self.params),
            typed(&self.locals),
            typed(&self.rets),
            self.req,
            self.ens,
            self.dec.as_ref().map_or(String::new(), |(rank, t)| format!("(dec {rank} {t})\n")),
            self.body
        )
    }
}

impl Display for Lemma {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Lemma::SelUpd(a, i, v, j) => write!(f, "(selupd {a} {i} {v} {j})"),
            Lemma::Div(a, d) => write!(f, "(div {a} {d})"),
            Lemma::CongSel(a, i, j) => write!(f, "(congsel {a} {i} {j})"),
            Lemma::CongArr(a, b, i) => write!(f, "(congarr {a} {b} {i})"),
            Lemma::MulMono(a, b, c) => write!(f, "(mulmono {a} {b} {c})"),
            Lemma::AEqRefl(a) => write!(f, "(aeqrefl {a})"),
            Lemma::DivVar(a, d) => write!(f, "(divvar {a} {d})"),
            Lemma::SelOut(a, i) => write!(f, "(selout {a} {i})"),
            Lemma::AEqTrans(a, b, c) => write!(f, "(aeqtrans {a} {b} {c})"),
            Lemma::AEqExt(a, b) => write!(f, "(aeqext {a} {b})"),
            Lemma::PermEq(a, b) => write!(f, "(permeq {a} {b})"),
            Lemma::PermTrans(a, b, c) => write!(f, "(permtrans {a} {b} {c})"),
            Lemma::PermLen(a, b) => write!(f, "(permlen {a} {b})"),
            Lemma::PermSwap(a, i, j) => write!(f, "(permswap {a} {i} {j})"),
        }
    }
}

impl Display for Cert {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Cert::Lin(cs) => {
                write!(f, "(lin")?;
                cs.iter().try_for_each(|(i, c)| write!(f, " ({i} {c})"))?;
                write!(f, ")")
            }
            Cert::Contra(i, j) => write!(f, "(contra {i} {j})"),
            Cert::Expand(i, c) => write!(f, "(expand {i} {c})"),
            Cert::Cases(i, c, d) => write!(f, "(cases {i} {c} {d})"),
            Cert::Split(p, c, d) => write!(f, "(split {p} {c} {d})"),
            Cert::Inst(i, t, c) => write!(f, "(inst {i} {t} {c})"),
            Cert::Skolem(i, c) => write!(f, "(skolem {i} {c})"),
            Cert::Elem(i, t, c) => write!(f, "(elem {i} {t} {c})"),
            Cert::Lem(l, c) => write!(f, "(lem {l} {c})"),
        }
    }
}

pub fn program(p: &Prog) -> String {
    format!("(program {})\n", join(p))
}

impl Ty {
    pub fn read(s: &Sexpr) -> Read<Ty> {
        match s.node()? {
            ("int", [lo, hi]) => Ok(Ty::Int(lo.num()?, hi.num()?)),
            ("arr", [lo, hi]) => Ok(Ty::Arr(lo.num()?, hi.num()?)),
            _ => Err(format!("bad type {s}")),
        }
    }
}

impl Term {
    pub fn read(s: &Sexpr) -> Read<Term> {
        let sub = |s: &Sexpr| Term::read(s).map(Box::new);
        if s.atom().is_ok() {
            return Ok(Term::Lit(s.num()?));
        }
        let (head, rest) = s.node()?;
        Ok(match (head, rest) {
            ("var", [x]) => Term::Var(x.num()?),
            ("bvar", [i]) => Term::BVar(i.num()?),
            ("len", [a]) => Term::Len(sub(a)?),
            ("sel", [a, i]) => Term::Sel(sub(a)?, sub(i)?),
            ("upd", [a, i, v]) => Term::Upd(sub(a)?, sub(i)?, sub(v)?),
            (op, [a, b]) => {
                let op = Op::ALL.iter().find(|(_, n)| *n == op).ok_or(format!("bad term {s}"))?.0;
                Term::Bin(op, sub(a)?, sub(b)?)
            }
            _ => return Err(format!("bad term {s}")),
        })
    }
}

impl Form {
    pub fn read(s: &Sexpr) -> Read<Form> {
        let sub = |s: &Sexpr| Form::read(s).map(Box::new);
        if let Ok(a) = s.atom() {
            return a.parse().map(Form::Lit).map_err(|_| format!("bad formula {s}"));
        }
        let (head, rest) = s.node()?;
        Ok(match (head, rest) {
            ("aeq", [a, b]) => Form::AEq(Term::read(a)?, Term::read(b)?),
            ("perm", [a, b]) => Form::Perm(Term::read(a)?, Term::read(b)?),
            ("hasty", [t, ty]) => Form::HasTy(Term::read(t)?, Ty::read(ty)?),
            ("not", [p]) => Form::Not(sub(p)?),
            ("and", [p, q]) => Form::And(sub(p)?, sub(q)?),
            ("or", [p, q]) => Form::Or(sub(p)?, sub(q)?),
            ("imp", [p, q]) => Form::Imp(sub(p)?, sub(q)?),
            ("all", [lo, hi, p]) => Form::All(Term::read(lo)?, Term::read(hi)?, sub(p)?),
            (c, [a, b]) => {
                let c = Cmp::ALL.iter().find(|(_, n)| *n == c).ok_or(format!("bad formula {s}"))?.0;
                Form::Cmp(c, Term::read(a)?, Term::read(b)?)
            }
            _ => return Err(format!("bad formula {s}")),
        })
    }
}

fn pair(s: &Sexpr) -> Read<(Var, Var)> {
    match s.list()? {
        [x, n] => Ok((x.num()?, n.num()?)),
        _ => Err(format!("bad pair {s}")),
    }
}

impl Ob {
    /// Reads `(ob FN LABEL KIND (HYPS..) GOAL (VARS..))`.
    pub fn read(s: &Sexpr) -> Read<Ob> {
        match s.node()? {
            ("ob", [func, label, kind, hyps, goal, vars]) => Ok(Ob {
                func: func.num()?,
                label: label.num()?,
                kind: kind.atom()?.into(),
                hyps: hyps.list()?.iter().map(Form::read).collect::<Read<_>>()?,
                goal: Form::read(goal)?,
                vars: vars.list()?.iter().map(pair).collect::<Read<_>>()?,
            }),
            _ => Err(format!("bad obligation {s}")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn obligations_round_trip() {
        let hyp = "(all 0 (len (var 1)) (le (sel (var 1) (bvar 0)) (add (var 2) -5)))";
        let text = format!(
            "(ob 0 7 bounds ({hyp} (hasty (var 1) (arr 0 255))) (not (aeq (var 1) (upd (var 1) 0 1))) ((1 9)))"
        );
        let ob = Ob::read(&parse(&text).unwrap()[0]).unwrap();
        assert_eq!(ob.hyps[0].to_string(), hyp);
        assert_eq!((ob.label, ob.kind.as_str(), ob.hyps.len()), (7, "bounds", 2));
        assert_eq!(ob.vars, [(1, 9)]);
        assert_eq!(ob.goal.to_string(), "(not (aeq (var 1) (upd (var 1) 0 1)))");
        assert!(parse("(a").is_err() && parse("a)").is_err());
    }
}
