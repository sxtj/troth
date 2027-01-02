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

/// A table with one column is written like that array.
struct Cols<'a>(&'a [Term]);

impl Display for Cols<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if let [a] = self.0 {
            return write!(f, "{a}");
        }
        write!(f, "(cols")?;
        self.0.iter().try_for_each(|a| write!(f, " {a}"))?;
        write!(f, ")")
    }
}

impl Display for Form {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Form::Lit(b) => write!(f, "{b}"),
            Form::Cmp(c, a, b) => write!(f, "({c} {a} {b})"),
            Form::AEq(a, b) => write!(f, "(aeq {a} {b})"),
            Form::Perm(a, b) => write!(f, "(perm {} {})", Cols(a), Cols(b)),
            Form::HasTy(t, ty) => write!(f, "(hasty {t} {ty})"),
            Form::Not(p) => write!(f, "(not {p})"),
            Form::And(p, q) => write!(f, "(and {p} {q})"),
            Form::Or(p, q) => write!(f, "(or {p} {q})"),
            Form::Imp(p, q) => write!(f, "(imp {p} {q})"),
            Form::All(lo, hi, p) => write!(f, "(all {lo} {hi} {p})"),
        }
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
            Lemma::MulCong(a, b, c) => write!(f, "(mulcong {a} {b} {c})"),
            Lemma::AEqRefl(a) => write!(f, "(aeqrefl {a})"),
            Lemma::DivVar(a, d) => write!(f, "(divvar {a} {d})"),
            Lemma::SelOut(a, i) => write!(f, "(selout {a} {i})"),
            Lemma::AEqTrans(a, b, c) => write!(f, "(aeqtrans {a} {b} {c})"),
            Lemma::AEqExt(a, b) => write!(f, "(aeqext {a} {b})"),
            Lemma::PermEq(a, b) => write!(f, "(permeq {} {})", Cols(a), Cols(b)),
            Lemma::PermTrans(a, b, c) => write!(f, "(permtrans {} {} {})", Cols(a), Cols(b), Cols(c)),
            Lemma::PermLen(a, b) => write!(f, "(permlen {} {})", Cols(a), Cols(b)),
            Lemma::PermSwap(a, i, j) => write!(f, "(permswap {} {i} {j})", Cols(a)),
            Lemma::PermIndex(a, b, p) => write!(f, "(permindex {} {} {p})", Cols(a), Cols(b)),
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
        if matches!(s, Sexpr::Atom(_)) {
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
                let op = Op::ALL.iter().find(|(_, n)| *n == op).ok_or_else(|| format!("bad term {s}"))?.0;
                Term::Bin(op, sub(a)?, sub(b)?)
            }
            _ => return Err(format!("bad term {s}")),
        })
    }
}

fn table(s: &Sexpr) -> Read<Table> {
    match s.node() {
        Ok(("cols", columns)) => columns.iter().map(Term::read).collect(),
        _ => Ok(vec![Term::read(s)?]),
    }
}

impl Form {
    pub fn read(s: &Sexpr) -> Read<Form> {
        let sub = |s: &Sexpr| Form::read(s).map(Box::new);
        if let Sexpr::Atom(a) = s {
            return a.parse().map(Form::Lit).map_err(|_| format!("bad formula {s}"));
        }
        let (head, rest) = s.node()?;
        Ok(match (head, rest) {
            ("aeq", [a, b]) => Form::AEq(Term::read(a)?, Term::read(b)?),
            ("perm", [a, b]) => Form::Perm(table(a)?, table(b)?),
            ("hasty", [t, ty]) => Form::HasTy(Term::read(t)?, Ty::read(ty)?),
            ("not", [p]) => Form::Not(sub(p)?),
            ("and", [p, q]) => Form::And(sub(p)?, sub(q)?),
            ("or", [p, q]) => Form::Or(sub(p)?, sub(q)?),
            ("imp", [p, q]) => Form::Imp(sub(p)?, sub(q)?),
            ("all", [lo, hi, p]) => Form::All(Term::read(lo)?, Term::read(hi)?, sub(p)?),
            (c, [a, b]) => {
                let c = Cmp::ALL.iter().find(|(_, n)| *n == c).ok_or_else(|| format!("bad formula {s}"))?.0;
                Form::Cmp(c, Term::read(a)?, Term::read(b)?)
            }
            _ => return Err(format!("bad formula {s}")),
        })
    }
}

impl Lemma {
    pub fn read(s: &Sexpr) -> Read<Lemma> {
        let term = Term::read;
        Ok(match s.node()? {
            ("selupd", [a, i, v, j]) => Lemma::SelUpd(term(a)?, term(i)?, term(v)?, term(j)?),
            ("div", [a, d]) => Lemma::Div(term(a)?, d.num()?),
            ("congsel", [a, i, j]) => Lemma::CongSel(term(a)?, term(i)?, term(j)?),
            ("congarr", [a, b, i]) => Lemma::CongArr(term(a)?, term(b)?, term(i)?),
            ("mulmono", [a, b, c]) => Lemma::MulMono(term(a)?, term(b)?, term(c)?),
            ("mulcong", [a, b, c]) => Lemma::MulCong(term(a)?, term(b)?, term(c)?),
            ("aeqrefl", [a]) => Lemma::AEqRefl(term(a)?),
            ("divvar", [a, d]) => Lemma::DivVar(term(a)?, term(d)?),
            ("selout", [a, i]) => Lemma::SelOut(term(a)?, term(i)?),
            ("aeqtrans", [a, b, c]) => Lemma::AEqTrans(term(a)?, term(b)?, term(c)?),
            ("aeqext", [a, b]) => Lemma::AEqExt(term(a)?, term(b)?),
            ("permeq", [a, b]) => Lemma::PermEq(table(a)?, table(b)?),
            ("permtrans", [a, b, c]) => Lemma::PermTrans(table(a)?, table(b)?, table(c)?),
            ("permlen", [a, b]) => Lemma::PermLen(table(a)?, table(b)?),
            ("permswap", [a, i, j]) => Lemma::PermSwap(table(a)?, term(i)?, term(j)?),
            ("permindex", [a, b, p]) => Lemma::PermIndex(table(a)?, table(b)?, term(p)?),
            _ => return Err(format!("bad lemma {s}")),
        })
    }
}

impl Cert {
    /// Recurses as deep as the certificate is nested.
    pub fn read(s: &Sexpr) -> Read<Cert> {
        let sub = |s: &Sexpr| Cert::read(s).map(Box::new);
        Ok(match s.node()? {
            ("lin", sum) => Cert::Lin(sum.iter().map(pair).collect::<Read<_>>()?),
            ("contra", [i, j]) => Cert::Contra(i.num()?, j.num()?),
            ("expand", [i, c]) => Cert::Expand(i.num()?, sub(c)?),
            ("cases", [i, c, d]) => Cert::Cases(i.num()?, sub(c)?, sub(d)?),
            ("split", [p, c, d]) => Cert::Split(Form::read(p)?, sub(c)?, sub(d)?),
            ("inst", [i, t, c]) => Cert::Inst(i.num()?, Term::read(t)?, sub(c)?),
            ("skolem", [i, c]) => Cert::Skolem(i.num()?, sub(c)?),
            ("elem", [i, t, c]) => Cert::Elem(i.num()?, Term::read(t)?, sub(c)?),
            ("lem", [l, c]) => Cert::Lem(Lemma::read(l)?, sub(c)?),
            _ => return Err(format!("bad certificate {s}")),
        })
    }
}

fn pair<A: std::str::FromStr, B: std::str::FromStr>(s: &Sexpr) -> Read<(A, B)> {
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

    #[test]
    fn certificates_round_trip() {
        let lemmas = "(selupd (var 0) 1 2 3) (div (var 1) -7) (congsel (var 0) 1 2) (congarr (var 0) (var 1) 2) (mulmono 1 2 3) \
            (mulcong 1 2 3) (aeqrefl (var 0)) (divvar 1 2) (selout (var 0) 1) (aeqtrans (var 0) (var 1) (var 2)) (aeqext (var 0) (var 1)) \
            (permeq (var 0) (var 1)) (permtrans (cols (var 0) (var 1)) (cols (var 2) (var 3)) (cols (var 4) (var 5))) \
            (permlen (cols) (var 1)) (permswap (var 0) 1 2) (permindex (var 0) (cols (var 1) (var 2)) (var 3))";
        let last = "(cases 1 (split (lt 1 2) (contra 3 4) (lin (1 -5) (2 6))) (expand 2 (inst 3 (var 9) (skolem 4 (elem 5 7 (lin))))))";
        let wrap = |c: String, l: &Sexpr| format!("(lem {l} {c})");
        let text = parse(lemmas).unwrap().iter().fold(last.to_string(), wrap);
        assert_eq!(Cert::read(&parse(&text).unwrap()[0]).unwrap().to_string(), text);
        for bad in [
            "(lin 1)",
            "(lin (-1 1))",
            "(contra 1)",
            "(lem (div 1 (var 0)) (lin))",
            "(lem (nothing 1) (lin))",
            "lin",
            "()",
        ] {
            assert!(Cert::read(&parse(bad).unwrap()[0]).is_err(), "{bad}");
        }
    }
}
