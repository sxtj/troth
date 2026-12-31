//! The certificate rules of CORE.md, and a checker that replays a certificate with them.
//!
//! The search imports the rules from here, so that the formulas it expects are the ones the checker
//! appends. Nothing here depends on the search. This checker is a self-check: only the Lean checker's
//! verdict is trusted.

use std::collections::BTreeMap;
use troth_core::*;

/// Terms and formulas nested deeper than this are refused, because most operations on them recurse.
pub const MAX_DEPTH: u32 = 1000;
const MAX_BRANCH_DEPTH: u32 = 1000;

pub fn not(p: Form) -> Form {
    Form::Not(Box::new(p))
}
pub fn and(p: Form, q: Form) -> Form {
    Form::And(Box::new(p), Box::new(q))
}
fn imp(p: Form, q: Form) -> Form {
    Form::Imp(Box::new(p), Box::new(q))
}
fn cmp(c: Cmp, a: &Term, b: &Term) -> Form {
    Form::Cmp(c, a.clone(), b.clone())
}
pub fn le(a: &Term, b: &Term) -> Form {
    cmp(Cmp::Le, a, b)
}
pub fn lt(a: &Term, b: &Term) -> Form {
    cmp(Cmp::Lt, a, b)
}
fn eq(a: &Term, b: &Term) -> Form {
    cmp(Cmp::Eq, a, b)
}
pub fn bin(op: Op, a: Term, b: Term) -> Term {
    Term::Bin(op, Box::new(a), Box::new(b))
}
pub fn len(a: &Term) -> Term {
    Term::Len(Box::new(a.clone()))
}
pub fn sel(a: &Term, i: &Term) -> Term {
    Term::Sel(Box::new(a.clone()), Box::new(i.clone()))
}

/// Calls `f` on every direct subterm.
pub fn subterms<'a>(t: &'a Term, f: &mut dyn FnMut(&'a Term)) {
    match t {
        Term::Lit(_) | Term::Var(_) | Term::BVar(_) => {}
        Term::Len(a) => f(a),
        Term::Bin(_, a, b) | Term::Sel(a, b) => {
            f(a);
            f(b);
        }
        Term::Upd(a, i, v) => {
            f(a);
            f(i);
            f(v);
        }
    }
}

fn term_fits(t: &Term, budget: u32) -> bool {
    let mut ok = budget > 0;
    if ok {
        subterms(t, &mut |s| ok = ok && term_fits(s, budget - 1));
    }
    ok
}

/// Whether the formula is nested at most `budget` deep.
pub fn fits(p: &Form, budget: u32) -> bool {
    let Some(rest) = budget.checked_sub(1) else {
        return false;
    };
    match p {
        Form::Lit(_) => true,
        Form::HasTy(t, _) => term_fits(t, rest),
        Form::Cmp(_, a, b) | Form::AEq(a, b) => term_fits(a, rest) && term_fits(b, rest),
        Form::Perm(a, b) => a.iter().chain(b).all(|t| term_fits(t, rest)),
        Form::Not(p) => fits(p, rest),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => fits(p, rest) && fits(q, rest),
        Form::All(lo, hi, p) => term_fits(lo, rest) && term_fits(hi, rest) && fits(p, rest),
    }
}

/// Calls `f` on every outermost term of the formula.
pub fn terms<'a>(p: &'a Form, f: &mut dyn FnMut(&'a Term)) {
    match p {
        Form::Lit(_) => {}
        Form::HasTy(t, _) => f(t),
        Form::Cmp(_, a, b) | Form::AEq(a, b) => {
            f(a);
            f(b);
        }
        Form::Perm(a, b) => a.iter().chain(b).for_each(f),
        Form::Not(p) => terms(p, f),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => {
            terms(p, f);
            terms(q, f);
        }
        Form::All(lo, hi, p) => {
            f(lo);
            f(hi);
            terms(p, f);
        }
    }
}

pub fn has_bvar(t: &Term) -> bool {
    let mut found = matches!(t, Term::BVar(_));
    subterms(t, &mut |s| found = found || has_bvar(s));
    found
}

/// The least number above every variable of the term.
pub fn above_vars(t: &Term) -> u64 {
    let mut n = if let Term::Var(x) = t { u64::from(*x) + 1 } else { 0 };
    subterms(t, &mut |s| n = n.max(above_vars(s)));
    n
}

/// Replaces `(bvar d)`, the outermost bound variable, by `by`, which has no `bvar`.
fn subst_term(t: &Term, d: u32, by: &Term) -> Term {
    let sub = |s: &Term| Box::new(subst_term(s, d, by));
    match t {
        Term::BVar(i) if *i == d => by.clone(),
        Term::Lit(_) | Term::Var(_) | Term::BVar(_) => t.clone(),
        Term::Bin(op, a, b) => Term::Bin(*op, sub(a), sub(b)),
        Term::Len(a) => Term::Len(sub(a)),
        Term::Sel(a, i) => Term::Sel(sub(a), sub(i)),
        Term::Upd(a, i, v) => Term::Upd(sub(a), sub(i), sub(v)),
    }
}

fn subst(p: &Form, d: u32, by: &Term) -> Form {
    let term = |t: &Term| subst_term(t, d, by);
    let sub = |p: &Form| Box::new(subst(p, d, by));
    match p {
        Form::Lit(b) => Form::Lit(*b),
        Form::Cmp(c, a, b) => Form::Cmp(*c, term(a), term(b)),
        Form::AEq(a, b) => Form::AEq(term(a), term(b)),
        Form::Perm(a, b) => Form::Perm(a.iter().map(term).collect(), b.iter().map(term).collect()),
        Form::HasTy(t, ty) => Form::HasTy(term(t), *ty),
        Form::Not(p) => Form::Not(sub(p)),
        Form::And(p, q) => Form::And(sub(p), sub(q)),
        Form::Or(p, q) => Form::Or(sub(p), sub(q)),
        Form::Imp(p, q) => Form::Imp(sub(p), sub(q)),
        Form::All(lo, hi, p) => Form::All(term(lo), term(hi), Box::new(subst(p, d + 1, by))),
    }
}

/// What `expand` appends.
pub fn parts(p: &Form) -> Vec<Form> {
    match p {
        Form::And(p, q) => vec![(**p).clone(), (**q).clone()],
        Form::HasTy(t, Ty::Int(lo, hi)) => vec![le(&Term::Lit(*lo), t), le(t, &Term::Lit(*hi))],
        Form::HasTy(a, Ty::Arr(..)) => {
            vec![le(&Term::Lit(0), &len(a)), le(&len(a), &Term::Lit(MAX_LEN))]
        }
        Form::Not(p) => match &**p {
            Form::Or(p, q) => vec![not((**p).clone()), not((**q).clone())],
            Form::Imp(p, q) => vec![(**p).clone(), not((**q).clone())],
            Form::Not(p) => vec![(**p).clone()],
            _ => vec![],
        },
        _ => vec![],
    }
}

/// The two cases of a formula that `cases` accepts.
pub fn disjuncts(p: &Form) -> Option<(Form, Form)> {
    Some(match p {
        Form::Or(p, q) => ((**p).clone(), (**q).clone()),
        Form::Imp(p, q) => (not((**p).clone()), (**q).clone()),
        Form::Not(p) => match &**p {
            Form::And(p, q) => (not((**p).clone()), not((**q).clone())),
            Form::Cmp(Cmp::Eq, a, b) => (lt(a, b), lt(b, a)),
            _ => return None,
        },
        _ => return None,
    })
}

/// Whether the term has no `bvar` from `d` on, and none that is used as an array.
fn term_scoped(t: &Term, d: u32) -> bool {
    let mut ok = match t {
        Term::BVar(i) => *i < d,
        Term::Len(a) | Term::Sel(a, _) | Term::Upd(a, ..) => !matches!(**a, Term::BVar(_)),
        _ => true,
    };
    subterms(t, &mut |s| ok = ok && term_scoped(s, d));
    ok
}

fn scoped(p: &Form, d: u32) -> bool {
    let array = |a: &Term| !matches!(a, Term::BVar(_)) && term_scoped(a, d);
    match p {
        Form::Lit(_) => true,
        Form::HasTy(t, _) => array(t),
        Form::Cmp(_, a, b) => term_scoped(a, d) && term_scoped(b, d),
        Form::AEq(a, b) => array(a) && array(b),
        Form::Perm(a, b) => a.iter().chain(b).all(array),
        Form::Not(p) => scoped(p, d),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => scoped(p, d) && scoped(q, d),
        Form::All(lo, hi, p) => term_scoped(lo, d) && term_scoped(hi, d) && scoped(p, d + 1),
    }
}

/// What `inst` appends. Fails if the body has a `bvar` from outside, or one that is used as an array.
pub fn instance(p: &Form, t: &Term) -> Option<Form> {
    let Form::All(lo, hi, p) = p else { return None };
    scoped(p, 1).then(|| imp(and(le(lo, t), lt(t, hi)), subst(p, 0, t)))
}

/// What `skolem` appends. Fails like `instance`.
pub fn skolemize(p: &Form, y: &Term) -> Option<Vec<Form>> {
    let Form::Not(p) = p else { return None };
    let Form::All(lo, hi, p) = &**p else {
        return None;
    };
    scoped(p, 1).then(|| vec![le(lo, y), lt(y, hi), not(subst(p, 0, y))])
}

/// What `elem` appends.
pub fn element(p: &Form, i: &Term) -> Option<Form> {
    let Form::HasTy(a, Ty::Arr(lo, hi)) = p else {
        return None;
    };
    let x = sel(a, i);
    let inside = and(le(&Term::Lit(0), i), lt(i, &len(a)));
    Some(imp(inside, and(le(&Term::Lit(*lo), &x), le(&x, &Term::Lit(*hi)))))
}

/// The array after the elements at `i` and `j` were exchanged.
pub fn swap(a: &Term, i: &Term, j: &Term) -> Term {
    let upd = |a: Term, i: &Term, v| Term::Upd(Box::new(a), Box::new(i.clone()), Box::new(v));
    upd(upd(a.clone(), i, sel(a, j)), j, sel(a, i))
}

/// What `lem` appends.
pub fn statement(l: &Lemma) -> Option<Form> {
    let zero = Term::Lit(0);
    Some(match l {
        Lemma::SelUpd(a, i, v, j) => {
            let x = sel(&Term::Upd(Box::new(a.clone()), Box::new(i.clone()), Box::new(v.clone())), j);
            let hit = and(eq(i, j), and(le(&zero, i), lt(i, &len(a))));
            and(imp(hit, eq(&x, v)), imp(not(eq(i, j)), eq(&x, &sel(a, j))))
        }
        Lemma::Div(a, d) if *d > 0 => {
            let d = Term::Lit(*d);
            let (q, r) = (bin(Op::Div, a.clone(), d.clone()), bin(Op::Mod, a.clone(), d.clone()));
            let sum = bin(Op::Add, bin(Op::Mul, d.clone(), q), r.clone());
            let pos = imp(le(&zero, a), and(le(&zero, &r), lt(&r, &d)));
            let neg = imp(lt(a, &zero), and(lt(&bin(Op::Sub, zero.clone(), d), &r), le(&r, &zero)));
            and(eq(a, &sum), and(pos, neg))
        }
        Lemma::Div(..) => return None,
        Lemma::CongSel(a, i, j) => imp(eq(i, j), eq(&sel(a, i), &sel(a, j))),
        Lemma::CongArr(a, b, i) => {
            imp(Form::AEq(a.clone(), b.clone()), and(eq(&sel(a, i), &sel(b, i)), eq(&len(a), &len(b))))
        }
        Lemma::MulMono(a, b, c) => {
            let times_c = |t: &Term| bin(Op::Mul, t.clone(), c.clone());
            imp(and(le(a, b), le(&zero, c)), le(&times_c(a), &times_c(b)))
        }
        Lemma::MulCong(a, b, c) => {
            let times_c = |t: &Term| bin(Op::Mul, t.clone(), c.clone());
            imp(eq(a, b), eq(&times_c(a), &times_c(b)))
        }
        Lemma::AEqRefl(a) => Form::AEq(a.clone(), a.clone()),
        Lemma::DivVar(a, d) => {
            let (q, r) = (bin(Op::Div, a.clone(), d.clone()), bin(Op::Mod, a.clone(), d.clone()));
            let minus_d = bin(Op::Sub, zero.clone(), d.clone());
            let sum = bin(Op::Add, bin(Op::Mul, d.clone(), q), r.clone());
            let sign = and(imp(le(&zero, a), le(&zero, &r)), imp(le(a, &zero), le(&r, &zero)));
            let pos = imp(lt(&zero, d), and(lt(&minus_d, &r), lt(&r, d)));
            let neg = imp(lt(d, &zero), and(lt(d, &r), lt(&r, &minus_d)));
            imp(not(eq(d, &zero)), and(eq(a, &sum), and(sign, and(pos, neg))))
        }
        Lemma::SelOut(a, i) => {
            let outside = Form::Or(Box::new(lt(i, &zero)), Box::new(le(&len(a), i)));
            imp(outside, eq(&sel(a, i), &zero))
        }
        Lemma::AEqTrans(a, b, c) => {
            let same = |a: &Term, b: &Term| Form::AEq(a.clone(), b.clone());
            imp(and(same(a, b), same(c, b)), same(a, c))
        }
        Lemma::AEqExt(a, b) if has_bvar(a) || has_bvar(b) => return None,
        Lemma::AEqExt(a, b) => {
            let i = Term::BVar(0);
            let same = Form::All(zero, len(a), Box::new(eq(&sel(a, &i), &sel(b, &i))));
            imp(and(eq(&len(a), &len(b)), same), Form::AEq(a.clone(), b.clone()))
        }
        Lemma::PermEq(a, b) if a.len() == b.len() => {
            let equal = a.iter().zip(b).map(|(a, b)| Form::AEq(a.clone(), b.clone()));
            imp(equal.reduce(and)?, Form::Perm(a.clone(), b.clone()))
        }
        Lemma::PermTrans(a, b, c) => {
            let same = |a: &Table, b: &Table| Form::Perm(a.clone(), b.clone());
            imp(and(same(a, b), same(c, b)), same(a, c))
        }
        Lemma::PermLen(a, b) => imp(Form::Perm(a.clone(), b.clone()), eq(&len(a.first()?), &len(b.first()?))),
        // Every column has to have both rows.
        Lemma::PermSwap(a, i, j) => {
            let (first, rest) = a.split_first()?;
            let inside = |i: &Term| and(le(&zero, i), lt(i, &len(first)));
            let also = rest.iter().map(|a| and(lt(i, &len(a)), lt(j, &len(a))));
            let swapped = a.iter().map(|a| swap(a, i, j)).collect();
            imp(also.fold(and(inside(i), inside(j)), and), Form::Perm(swapped, a.clone()))
        }
        // Row `k` of `a` is row `p[k]` of `b`, and no row is taken twice.
        Lemma::PermIndex(a, b, p) if a.len() == b.len() && !lemma_args(l).into_iter().any(has_bvar) => {
            let (n, k) = (len(a.first()?), Term::BVar(0));
            let i = sel(p, &k);
            let row = a.iter().zip(b).map(|(a, b)| eq(&sel(a, &k), &sel(b, &i)));
            let row = row.fold(and(le(&zero, &i), lt(&i, &len(b.first()?))), and);
            let twice = Form::All(zero.clone(), k, Box::new(not(eq(&i, &sel(p, &Term::BVar(1))))));
            let all = |p| Form::All(zero.clone(), n.clone(), Box::new(p));
            let rows = and(all(row), all(twice));
            imp(and(eq(&n, &len(b.first()?)), rows), Form::Perm(a.clone(), b.clone()))
        }
        Lemma::PermEq(..) | Lemma::PermIndex(..) => return None,
    })
}

/// Products with more terms than this aren't multiplied out. Such a product is never equal to one that
/// was multiplied out. In Lean it can be, if the factors happen to be in order, so `check` can reject
/// what `trothck` accepts there.
const MAX_PRODUCT: usize = 64;

/// An atom of a linear expression. `Len(a)` stands for the term `(len a)`, where `a` is not an `upd`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom<'a> {
    Len(&'a Term),
    Term(&'a Term),
    /// At least two factors, sorted, none of which is a product.
    Product(Vec<Atom<'a>>),
}

impl<'a> Atom<'a> {
    fn factors(&self, out: &mut Vec<Atom<'a>>) {
        match self {
            Atom::Product(factors) => out.extend(factors.iter().cloned()),
            // A product that wasn't multiplied out. Its factors stay as written.
            Atom::Term(Term::Bin(Op::Mul, a, b)) => {
                Atom::Term(a).factors(out);
                Atom::Term(b).factors(out);
            }
            Atom::Term(Term::Len(a)) if !matches!(**a, Term::Upd(..)) => out.push(Atom::Len(a)),
            _ => out.push(self.clone()),
        }
    }

    fn times(&self, other: &Atom<'a>) -> Atom<'a> {
        let mut factors = vec![];
        self.factors(&mut factors);
        other.factors(&mut factors);
        factors.sort_unstable();
        Atom::Product(factors)
    }

    pub fn has_bvar(&self) -> bool {
        match self {
            Atom::Len(t) | Atom::Term(t) => has_bvar(t),
            Atom::Product(factors) => factors.iter().any(Atom::has_bvar),
        }
    }

    pub fn term(&self) -> Term {
        match self {
            Atom::Len(a) => len(a),
            Atom::Term(t) => (*t).clone(),
            Atom::Product(factors) => product(&factors.iter().map(Atom::term).collect::<Vec<_>>()),
        }
    }

    /// Whether the linearization of `term()` is the atom again. A factor of a product that wasn't
    /// multiplied out can be a sum.
    pub fn is_stable(&self) -> bool {
        let Atom::Product(factors) = self else { return true };
        factors.iter().all(|f| match f {
            Atom::Term(Term::Lit(_) | Term::Len(_)) => false,
            Atom::Term(Term::Bin(op, ..)) => matches!(op, Op::Div | Op::Mod),
            _ => true,
        })
    }

    fn size(&self) -> usize {
        if let Atom::Product(factors) = self { factors.len() } else { 1 }
    }
}

/// Halves the list, so that a product of many factors isn't a deep term.
pub fn product(factors: &[Term]) -> Term {
    match factors {
        [] => Term::Lit(1),
        [t] => t.clone(),
        _ => {
            let (a, b) = factors.split_at(factors.len() / 2);
            bin(Op::Mul, product(a), product(b))
        }
    }
}

/// `c` plus the atoms times their coefficients, none of which is 0.
#[derive(Default)]
pub struct Lin<'a> {
    pub c: Int,
    pub atoms: BTreeMap<Atom<'a>, Int>,
    /// How many factors were written so far, as a measure of time.
    pub work: usize,
}

impl<'a> Lin<'a> {
    /// Adds `k * t`. `None` means that a number doesn't fit in `Int`.
    pub fn add(&mut self, t: &'a Term, k: Int) -> Option<()> {
        match t {
            Term::Lit(n) => self.c = self.c.checked_add(n.checked_mul(k)?)?,
            Term::Bin(Op::Add, a, b) => {
                self.add(a, k)?;
                self.add(b, k)?;
            }
            Term::Bin(Op::Sub, a, b) => {
                self.add(a, k)?;
                self.add(b, k.checked_neg()?)?;
            }
            Term::Bin(Op::Mul, a, b) => {
                let (mut x, mut y) = (Lin::default(), Lin::default());
                x.add(a, 1)?;
                y.add(b, 1)?;
                self.work = self.work.saturating_add(x.work).saturating_add(y.work);
                if x.atoms.is_empty() {
                    self.add_lin(&y, k.checked_mul(x.c)?)?;
                } else if y.atoms.is_empty() {
                    self.add_lin(&x, k.checked_mul(y.c)?)?;
                } else if x.atoms.len() * y.atoms.len() <= MAX_PRODUCT {
                    self.add_product(&x, &y, k)?;
                } else {
                    self.add_atom(Atom::Term(t), k)?;
                }
            }
            Term::Len(a) => {
                let mut a = &**a;
                while let Term::Upd(b, ..) = a {
                    a = b;
                }
                self.add_atom(Atom::Len(a), k)?;
            }
            _ => self.add_atom(Atom::Term(t), k)?,
        }
        Some(())
    }

    fn add_atom(&mut self, atom: Atom<'a>, k: Int) -> Option<()> {
        self.work = self.work.saturating_add(atom.size());
        let sum = self.atoms.get(&atom).unwrap_or(&0).checked_add(k)?;
        if sum == 0 {
            self.atoms.remove(&atom);
        } else {
            self.atoms.insert(atom, sum);
        }
        Some(())
    }

    pub fn add_lin(&mut self, other: &Lin<'a>, k: Int) -> Option<()> {
        self.c = self.c.checked_add(other.c.checked_mul(k)?)?;
        other.atoms.iter().try_for_each(|(atom, n)| self.add_atom(atom.clone(), n.checked_mul(k)?))
    }

    /// Adds `k * x * y`.
    pub fn add_product(&mut self, x: &Lin<'a>, y: &Lin<'a>, k: Int) -> Option<()> {
        self.add_lin(y, k.checked_mul(x.c)?)?;
        for (a, m) in &x.atoms {
            let k = k.checked_mul(*m)?;
            self.add_atom(a.clone(), k.checked_mul(y.c)?)?;
            for (b, n) in &y.atoms {
                self.add_atom(a.times(b), k.checked_mul(*n)?)?;
            }
        }
        Some(())
    }
}

pub enum Constraint<'a> {
    /// The expression is at least 0, or exactly 0 if the flag is set.
    Linear(Lin<'a>, bool),
    Overflow,
    /// Not a formula that `lin` accepts.
    Other,
}

/// `big - small - gap` is at least 0 if the formula holds, and exactly 0 if the flag is set.
pub struct Sides<'a> {
    pub big: &'a Term,
    pub small: &'a Term,
    pub gap: Int,
    pub is_eq: bool,
}

pub fn sides(p: &Form) -> Option<Sides<'_>> {
    let (p, positive) = match p {
        Form::Not(p) => (&**p, false),
        p => (p, true),
    };
    let (big, small, gap) = match (p, positive) {
        (Form::Cmp(Cmp::Le | Cmp::Eq, a, b), true) => (b, a, 0),
        (Form::Cmp(Cmp::Lt, a, b), true) => (b, a, 1),
        (Form::Cmp(Cmp::Le, a, b), false) => (a, b, 1),
        (Form::Cmp(Cmp::Lt, a, b), false) => (a, b, 0),
        _ => return None,
    };
    Some(Sides { big, small, gap, is_eq: matches!(p, Form::Cmp(Cmp::Eq, ..)) })
}

/// The constraint that `lin` reads from a formula.
pub fn constraint(p: &Form) -> Constraint<'_> {
    if *p == Form::Lit(false) || matches!(p, Form::Not(p) if **p == Form::Lit(true)) {
        return Constraint::Linear(Lin { c: -1, ..Lin::default() }, false);
    }
    let Some(Sides { big, small, gap, is_eq }) = sides(p) else {
        return Constraint::Other;
    };
    let mut e = Lin { c: -gap, ..Lin::default() };
    match e.add(big, 1).and_then(|()| e.add(small, -1)) {
        Some(()) => Constraint::Linear(e, is_eq),
        None => Constraint::Overflow,
    }
}

struct Context {
    facts: Vec<Form>,
    /// The number `skolem` uses next.
    fresh: u64,
    /// A sum was rejected only because it doesn't fit in `Int`.
    overflow: bool,
}

impl Context {
    fn push(&mut self, p: Form) -> Option<()> {
        if !fits(&p, MAX_DEPTH) {
            return None;
        }
        terms(&p, &mut |t| self.fresh = self.fresh.max(above_vars(t)));
        self.facts.push(p);
        Some(())
    }

    fn get(&self, i: u32) -> Option<&Form> {
        self.facts.get(i as usize)
    }

    fn contradictory(&mut self, sum: &[(u32, Int)]) -> Option<bool> {
        let mut total = Lin::default();
        for &(i, k) in sum {
            let fits = match constraint(self.facts.get(i as usize)?) {
                Constraint::Other => return None,
                Constraint::Linear(_, false) if k < 0 => return None,
                Constraint::Linear(e, _) => total.add_lin(&e, k).is_some(),
                Constraint::Overflow => false,
            };
            if !fits {
                self.overflow = true;
                return None;
            }
        }
        Some(total.atoms.is_empty() && total.c < 0)
    }

    /// `None` and `Some(false)` both mean that the certificate is rejected.
    fn refuted(&mut self, mut cert: &Cert, branches: u32) -> Option<bool> {
        loop {
            cert = match cert {
                Cert::Lin(sum) => return self.contradictory(sum),
                Cert::Contra(n, m) => {
                    let Form::Not(p) = self.get(*n)? else {
                        return None;
                    };
                    return Some(**p == *self.get(*m)?);
                }
                Cert::Expand(n, c) => {
                    parts(self.get(*n)?).into_iter().try_for_each(|p| self.push(p))?;
                    c
                }
                Cert::Cases(n, c, d) => {
                    let (p, q) = disjuncts(self.get(*n)?)?;
                    self.branch(p, c, branches)?;
                    self.push(q)?;
                    d
                }
                Cert::Split(p, c, d) => {
                    if !fits(p, MAX_DEPTH) {
                        return None;
                    }
                    self.branch(p.clone(), c, branches)?;
                    self.push(not(p.clone()))?;
                    d
                }
                Cert::Inst(n, t, c) => {
                    if !term_fits(t, MAX_DEPTH) || has_bvar(t) {
                        return None;
                    }
                    let p = instance(self.get(*n)?, t)?;
                    self.push(p)?;
                    c
                }
                Cert::Skolem(n, c) => {
                    let y = Term::Var(self.fresh.try_into().ok()?);
                    skolemize(self.get(*n)?, &y)?.into_iter().try_for_each(|p| self.push(p))?;
                    c
                }
                Cert::Elem(n, t, c) => {
                    if !term_fits(t, MAX_DEPTH) {
                        return None;
                    }
                    let p = element(self.get(*n)?, t)?;
                    self.push(p)?;
                    c
                }
                Cert::Lem(l, c) => {
                    if !lemma_args(l).iter().all(|t| term_fits(t, MAX_DEPTH)) {
                        return None;
                    }
                    self.push(statement(l)?)?;
                    c
                }
            }
        }
    }

    /// Checks the first branch, and undoes it.
    fn branch(&mut self, p: Form, cert: &Cert, branches: u32) -> Option<()> {
        let (n, fresh) = (self.facts.len(), self.fresh);
        self.push(p)?;
        let ok = self.refuted(cert, branches.checked_sub(1)?)?;
        self.facts.truncate(n);
        self.fresh = fresh;
        ok.then_some(())
    }
}

pub fn lemma_args(l: &Lemma) -> Vec<&Term> {
    match l {
        Lemma::SelUpd(a, i, v, j) => vec![a, i, v, j],
        Lemma::CongSel(a, b, c) | Lemma::CongArr(a, b, c) => vec![a, b, c],
        Lemma::MulMono(a, b, c) | Lemma::MulCong(a, b, c) => vec![a, b, c],
        Lemma::Div(a, _) | Lemma::AEqRefl(a) => vec![a],
        Lemma::DivVar(a, b) | Lemma::SelOut(a, b) | Lemma::AEqExt(a, b) => vec![a, b],
        Lemma::AEqTrans(a, b, c) => vec![a, b, c],
        Lemma::PermEq(a, b) | Lemma::PermLen(a, b) => a.iter().chain(b).collect(),
        Lemma::PermTrans(a, b, c) => a.iter().chain(b).chain(c).collect(),
        Lemma::PermSwap(a, i, j) => a.iter().chain([i, j]).collect(),
        Lemma::PermIndex(a, b, p) => a.iter().chain(b).chain([p]).collect(),
    }
}

pub enum Verdict {
    Accepted,
    Rejected,
    /// This checker can't tell, because a number doesn't fit in `Int`.
    Overflow,
}

pub fn verdict(ob: &Ob, cert: &Cert) -> Verdict {
    let mut cx = Context { facts: vec![], fresh: 0, overflow: false };
    if !fits(&ob.goal, MAX_DEPTH) || !ob.hyps.iter().all(|p| fits(p, MAX_DEPTH)) {
        return Verdict::Rejected;
    }
    let mut start = ob.hyps.iter().cloned().chain([not(ob.goal.clone())]);
    let start = start.try_for_each(|p| cx.push(p));
    match start.and_then(|()| cx.refuted(cert, MAX_BRANCH_DEPTH)) {
        Some(true) => Verdict::Accepted,
        _ if cx.overflow => Verdict::Overflow,
        _ => Verdict::Rejected,
    }
}

/// Whether `cert` refutes the hypotheses and the negated goal.
pub fn check(ob: &Ob, cert: &Cert) -> bool {
    matches!(verdict(ob, cert), Verdict::Accepted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use troth_core::sexpr::parse;

    fn term(text: &str) -> Term {
        Term::read(&parse(text).unwrap()[0]).unwrap()
    }
    fn form(text: &str) -> Form {
        Form::read(&parse(text).unwrap()[0]).unwrap()
    }

    fn upd(a: &Term, i: &Term) -> Term {
        Term::Upd(Box::new(a.clone()), Box::new(i.clone()), Box::new(Term::Lit(0)))
    }

    /// The statements as CORE.md writes them.
    #[test]
    fn lemmas_are_as_specified() {
        let [a, b, i, j] = ["(var 0)", "(var 1)", "(var 2)", "(var 3)"].map(term);
        for (lemma, text) in [
            (
                Lemma::SelUpd(a.clone(), i.clone(), Term::Lit(9), j.clone()),
                "(and (imp (and (eq (var 2) (var 3)) (and (le 0 (var 2)) (lt (var 2) (len (var 0)))))
                    (eq (sel (upd (var 0) (var 2) 9) (var 3)) 9)) (imp (not (eq (var 2) (var 3)))
                    (eq (sel (upd (var 0) (var 2) 9) (var 3)) (sel (var 0) (var 3)))))",
            ),
            (
                Lemma::Div(i.clone(), 7),
                "(and (eq (var 2) (add (mul 7 (div (var 2) 7)) (mod (var 2) 7)))
                    (and (imp (le 0 (var 2)) (and (le 0 (mod (var 2) 7)) (lt (mod (var 2) 7) 7)))
                    (imp (lt (var 2) 0) (and (lt (sub 0 7) (mod (var 2) 7)) (le (mod (var 2) 7) 0)))))",
            ),
            (
                Lemma::CongSel(a.clone(), i.clone(), j.clone()),
                "(imp (eq (var 2) (var 3)) (eq (sel (var 0) (var 2)) (sel (var 0) (var 3))))",
            ),
            (
                Lemma::CongArr(a.clone(), b.clone(), i.clone()),
                "(imp (aeq (var 0) (var 1)) (and (eq (sel (var 0) (var 2)) (sel (var 1) (var 2)))
                    (eq (len (var 0)) (len (var 1)))))",
            ),
            (
                Lemma::MulMono(i.clone(), j.clone(), Term::Lit(4)),
                "(imp (and (le (var 2) (var 3)) (le 0 4)) (le (mul (var 2) 4) (mul (var 3) 4)))",
            ),
            (Lemma::AEqRefl(a.clone()), "(aeq (var 0) (var 0))"),
            (Lemma::PermEq(vec![a.clone()], vec![b.clone()]), "(imp (aeq (var 0) (var 1)) (perm (var 0) (var 1)))"),
            (
                Lemma::PermTrans(vec![a.clone()], vec![b.clone()], vec![term("(var 4)")]),
                "(imp (and (perm (var 0) (var 1)) (perm (var 4) (var 1))) (perm (var 0) (var 4)))",
            ),
            (
                Lemma::PermLen(vec![a.clone()], vec![b.clone()]),
                "(imp (perm (var 0) (var 1)) (eq (len (var 0)) (len (var 1))))",
            ),
            (
                Lemma::PermSwap(vec![a.clone()], i.clone(), j.clone()),
                "(imp (and (and (le 0 (var 2)) (lt (var 2) (len (var 0))))
                    (and (le 0 (var 3)) (lt (var 3) (len (var 0))))) (perm (upd (upd (var 0) (var 2)
                    (sel (var 0) (var 3))) (var 3) (sel (var 0) (var 2))) (var 0)))",
            ),
            (
                Lemma::PermEq(vec![a.clone(), b.clone()], vec![b.clone(), a.clone()]),
                "(imp (and (aeq (var 0) (var 1)) (aeq (var 1) (var 0)))
                    (perm (cols (var 0) (var 1)) (cols (var 1) (var 0))))",
            ),
            (
                Lemma::PermLen(vec![a.clone(), b.clone()], vec![b.clone()]),
                "(imp (perm (cols (var 0) (var 1)) (var 1)) (eq (len (var 0)) (len (var 1))))",
            ),
            // Both columns have to have both rows.
            (
                Lemma::PermSwap(vec![a.clone(), b.clone()], i.clone(), j.clone()),
                "(imp (and (and (and (le 0 (var 2)) (lt (var 2) (len (var 0))))
                    (and (le 0 (var 3)) (lt (var 3) (len (var 0)))))
                    (and (lt (var 2) (len (var 1))) (lt (var 3) (len (var 1)))))
                    (perm (cols (upd (upd (var 0) (var 2) (sel (var 0) (var 3))) (var 3) (sel (var 0) (var 2)))
                    (upd (upd (var 1) (var 2) (sel (var 1) (var 3))) (var 3) (sel (var 1) (var 2))))
                    (cols (var 0) (var 1))))",
            ),
            // Only the first columns say how many rows there are.
            (
                Lemma::PermIndex(vec![a.clone()], vec![b.clone()], i.clone()),
                "(imp (and (eq (len (var 0)) (len (var 1))) (and (all 0 (len (var 0))
                    (and (and (le 0 (sel (var 2) (bvar 0))) (lt (sel (var 2) (bvar 0)) (len (var 1))))
                    (eq (sel (var 0) (bvar 0)) (sel (var 1) (sel (var 2) (bvar 0))))))
                    (all 0 (len (var 0)) (all 0 (bvar 0) (not (eq (sel (var 2) (bvar 0)) (sel (var 2) (bvar 1))))))))
                    (perm (var 0) (var 1)))",
            ),
            (
                Lemma::PermIndex(vec![a.clone(), j.clone()], vec![b.clone(), a.clone()], i.clone()),
                "(imp (and (eq (len (var 0)) (len (var 1))) (and (all 0 (len (var 0))
                    (and (and (and (le 0 (sel (var 2) (bvar 0))) (lt (sel (var 2) (bvar 0)) (len (var 1))))
                    (eq (sel (var 0) (bvar 0)) (sel (var 1) (sel (var 2) (bvar 0)))))
                    (eq (sel (var 3) (bvar 0)) (sel (var 0) (sel (var 2) (bvar 0))))))
                    (all 0 (len (var 0)) (all 0 (bvar 0) (not (eq (sel (var 2) (bvar 0)) (sel (var 2) (bvar 1))))))))
                    (perm (cols (var 0) (var 3)) (cols (var 1) (var 0))))",
            ),
        ] {
            assert_eq!(statement(&lemma), Some(form(text)));
        }
        assert_eq!(statement(&Lemma::Div(i.clone(), 0)), None);
        // Tables without columns, or with different numbers of them.
        assert_eq!(statement(&Lemma::PermEq(vec![], vec![])), None);
        assert_eq!(statement(&Lemma::PermEq(vec![a.clone(), b.clone()], vec![a.clone()])), None);
        assert_eq!(statement(&Lemma::PermEq(vec![a.clone()], vec![a.clone(), b.clone()])), None);
        assert_eq!(statement(&Lemma::PermLen(vec![a.clone()], vec![])), None);
        assert_eq!(statement(&Lemma::PermSwap(vec![], i.clone(), j.clone())), None);
        let index = |a: &[&Term], b: &[&Term], p: &Term| {
            let table = |a: &[&Term]| a.iter().map(|&a| a.clone()).collect();
            statement(&Lemma::PermIndex(table(a), table(b), p.clone()))
        };
        assert!(index(&[&a, &b], &[&b, &a], &i).is_some());
        for (a, b) in [(&[][..], &[][..]), (&[&a, &b], &[&b]), (&[&a], &[&b, &a]), (&[&a], &[]), (&[], &[&a])]
        {
            assert_eq!(index(a, b, &i), None);
        }
        // They end up below a quantifier, where a free index would become a bound one.
        let open = upd(&a, &Term::BVar(0));
        assert_eq!(index(&[&a], &[&b], &open), None);
        assert_eq!(index(&[&a, &open], &[&b, &a], &i), None);
        assert_eq!(index(&[&a, &b], &[&b, &open], &i), None);
    }

    #[test]
    fn bodies_must_be_scoped() {
        let y = Term::Var(4);
        let body = |p: &str| instance(&form(&format!("(all 0 5 {p})")), &y);
        let expected = "(imp (and (le 0 (var 4)) (lt (var 4) 5)) (all (var 4) 9 (lt (bvar 0) (var 4))))";
        assert_eq!(body("(all (bvar 0) 9 (lt (bvar 0) (bvar 1)))"), Some(form(expected)));
        assert_eq!(body("(lt (bvar 1) 0)"), None);
        assert_eq!(body("(lt (sel (bvar 0) 0) 0)"), None);
    }

    #[test]
    fn deep_certificates_are_refused() {
        let ob =
            Ob { func: 0, label: 0, kind: String::new(), hyps: vec![], goal: Form::Lit(true), vars: vec![] };
        // The negated goal is `(not true)`.
        let close = || Box::new(Cert::Lin(vec![(0, 1)]));
        let long = (0..3000).fold(close(), |c, _| Box::new(Cert::Expand(0, c)));
        assert!(check(&ob, &long));
        let splits = |n| (0..n).fold(close(), |c, _| Box::new(Cert::Split(Form::Lit(true), c, close())));
        assert!(check(&ob, &splits(MAX_BRANCH_DEPTH)));
        assert!(!check(&ob, &splits(MAX_BRANCH_DEPTH + 1)));
    }
}
