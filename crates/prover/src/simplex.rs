//! Incremental linear arithmetic over the rationals: the general simplex of Dutertre and de Moura.
//!
//! Every linear form that is constrained gets a variable. Constraints are bounds on variables, so
//! undoing one is cheap, and a conflict between bounds gives the multipliers for `lin`. All numbers
//! are checked `i128`; an overflow ends the search.

use crate::Reason;
use std::cmp::Ordering;
use std::collections::HashMap;
use troth_core::Int;

fn gcd(a: Int, b: Int) -> u128 {
    let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
    while b != 0 {
        (a, b) = match (u64::try_from(a), u64::try_from(b)) {
            (Ok(x), Ok(y)) => (u128::from(y), u128::from(x % y)),
            _ => (b, a % b),
        };
    }
    a
}

/// A reduced fraction with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rat {
    pub n: Int,
    pub d: Int,
}

type Res<T> = Result<T, Reason>;

fn fit<T>(x: Option<T>) -> Res<T> {
    x.ok_or(Reason::Overflow)
}

impl Rat {
    pub const ZERO: Rat = Rat { n: 0, d: 1 };

    pub fn new(n: Int, d: Int) -> Res<Rat> {
        let g = fit(Int::try_from(gcd(n, d)).ok())?;
        let (n, d) = (n / g, d / g);
        if d < 0 { Ok(Rat { n: fit(n.checked_neg())?, d: fit(d.checked_neg())? }) } else { Ok(Rat { n, d }) }
    }
    pub fn int(n: Int) -> Rat {
        Rat { n, d: 1 }
    }
    pub fn is_int(self) -> bool {
        self.d == 1
    }
    pub fn floor(self) -> Int {
        self.n.div_euclid(self.d)
    }
    /// `self + a * b`
    pub fn add_mul(self, a: Rat, b: Rat) -> Res<Rat> {
        if a.n == 0 || b.n == 0 {
            return Ok(self);
        }
        if a.d == 1 && b.d == 1 && self.d == 1 {
            return Ok(Rat::int(fit(a.n.checked_mul(b.n).and_then(|p| p.checked_add(self.n)))?));
        }
        let p = a.mul(b)?;
        // Fractions of one row mostly have the same denominator, so the smallest common one keeps numbers small.
        let g = gcd(self.d, p.d) as Int;
        let (u, v) = (p.d / g, self.d / g);
        let sum = || self.n.checked_mul(u)?.checked_add(p.n.checked_mul(v)?);
        Rat::new(fit(sum())?, fit(self.d.checked_mul(u))?)
    }
    pub fn mul(self, o: Rat) -> Res<Rat> {
        // Reduced first, so that only a result that is too large overflows. A denominator is above 0, and so is `g`.
        let (g, h) = (gcd(self.n, o.d) as Int, gcd(o.n, self.d) as Int);
        let n = (self.n / g).checked_mul(o.n / h);
        Ok(Rat { n: fit(n)?, d: fit((self.d / h).checked_mul(o.d / g))? })
    }
    pub fn div(self, o: Rat) -> Res<Rat> {
        self.mul(Rat::new(o.d, o.n)?)
    }
    pub fn sub(self, o: Rat) -> Res<Rat> {
        self.add_mul(Rat::int(-1), o)
    }
    pub fn cmp(self, o: Rat) -> Res<Ordering> {
        if self.d == o.d {
            return Ok(self.n.cmp(&o.n));
        }
        Ok(fit(self.n.checked_mul(o.d))?.cmp(&fit(o.n.checked_mul(self.d))?))
    }
}

/// `x >= at` or `x <= at`, because the constraint of `fact` is `coef * x + c`.
#[derive(Clone, Copy, Debug)]
pub struct Bound {
    pub at: Rat,
    fact: u32,
    coef: Int,
}

/// An integer combination of atoms, sorted by atom.
pub type Sum = Vec<(usize, Int)>;
/// Facts and multipliers that `lin` accepts.
pub type Farkas = Vec<(u32, Int)>;

struct Column {
    value: Rat,
    /// Lower and upper bound.
    bounds: [Option<Bound>; 2],
    row: Option<usize>,
    /// The linear form that this variable stands for. An atom stands for itself.
    form: Sum,
}

struct Row {
    basic: usize,
    /// `basic` as a combination of variables without a row, sorted.
    cols: Vec<(usize, Rat)>,
}

#[derive(Default)]
pub struct Simplex {
    columns: Vec<Column>,
    rows: Vec<Row>,
    forms: HashMap<Sum, usize>,
    /// Replaced bounds: variable, side, old bound.
    trail: Vec<(usize, usize, Option<Bound>)>,
    work: u64,
    limit: u64,
    keep: bool,
}

/// A feasible assignment and the bounds it satisfies.
pub struct Snapshot {
    values: Vec<Rat>,
    trail: usize,
}

fn coefficient(cols: &[(usize, Rat)], x: usize) -> Option<Rat> {
    cols.binary_search_by_key(&x, |c| c.0).ok().map(|i| cols[i].1)
}

/// `a + k * b`, without column `skip` of `a`.
fn combine(a: &[(usize, Rat)], k: Rat, b: &[(usize, Rat)], skip: Option<usize>) -> Res<Vec<(usize, Rat)>> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut b = b.iter().peekable();
    for &(x, n) in a.iter().filter(|c| Some(c.0) != skip) {
        while let Some(&&(y, m)) = b.peek().filter(|c| c.0 < x) {
            out.push((y, k.mul(m)?));
            b.next();
        }
        let sum = match b.next_if(|c| c.0 == x) {
            Some(&(_, m)) => n.add_mul(k, m)?,
            None => n,
        };
        if sum != Rat::ZERO {
            out.push((x, sum));
        }
    }
    for &(y, m) in b {
        out.push((y, k.mul(m)?));
    }
    Ok(out)
}

impl Simplex {
    pub fn new(limit: u64, keep: bool) -> Simplex {
        Simplex { limit, keep, ..Simplex::default() }
    }

    pub fn tick(&mut self, n: usize) -> Res<()> {
        self.work = self.work.saturating_add(n as u64);
        if self.work > self.limit { Err(Reason::Timeout) } else { Ok(()) }
    }

    pub fn work(&self) -> u64 {
        self.work
    }

    pub fn new_atom(&mut self) -> usize {
        let x = self.columns.len();
        self.columns.push(Column { value: Rat::ZERO, bounds: [None; 2], row: None, form: vec![(x, 1)] });
        x
    }

    /// The variable for a form with at least one atom, coprime coefficients and a positive first one.
    fn variable(&mut self, form: &Sum) -> Res<usize> {
        if let [(x, 1)] = form[..] {
            return Ok(x);
        }
        if let Some(&x) = self.forms.get(form) {
            return Ok(x);
        }
        let mut cols = vec![];
        for &(y, k) in form {
            let k = Rat::int(k);
            cols = match self.columns[y].row {
                Some(r) => combine(&cols, k, &self.rows[r].cols, None)?,
                None => combine(&cols, k, &[(y, Rat::int(1))], None)?,
            };
        }
        self.tick(cols.len())?;
        let x = self.columns.len();
        let value = self.eval(form)?;
        self.columns.push(Column {
            value,
            bounds: [None; 2],
            row: Some(self.rows.len()),
            form: form.clone(),
        });
        self.rows.push(Row { basic: x, cols });
        self.forms.insert(form.clone(), x);
        Ok(x)
    }

    fn eval(&self, form: &Sum) -> Res<Rat> {
        form.iter().try_fold(Rat::ZERO, |sum, &(x, k)| sum.add_mul(Rat::int(k), self.columns[x].value))
    }

    pub fn value(&self, x: usize) -> Rat {
        self.columns[x].value
    }
    /// Lower and upper bound of an atom, rounded down, with the facts they come from.
    pub fn bounds(&self, x: usize) -> [Option<(Int, u32)>; 2] {
        self.columns[x].bounds.map(|b| b.map(|b| (b.at.floor(), b.fact)))
    }

    /// Asserts `form + c >= 0`, or `= 0`. Returns multipliers if it contradicts another bound.
    pub fn assert(&mut self, fact: u32, form: &Sum, c: Int, is_eq: bool) -> Res<Option<Farkas>> {
        let Some(&(_, first)) = form.first() else {
            let k = if is_eq && c > 0 { -1 } else { 1 };
            return Ok((c < 0 || is_eq && c != 0).then(|| vec![(fact, k)]));
        };
        let g = fit(Int::try_from(form.iter().fold(0, |g, c| gcd(g as Int, c.1))).ok())?;
        let coef = if first < 0 { -g } else { g };
        let primitive = form.iter().map(|&(x, k)| Some((x, k.checked_div(coef)?)));
        let x = self.variable(&fit(primitive.collect())?)?;
        let bound = Bound { at: Rat::new(fit(c.checked_neg())?, coef)?, fact, coef };
        for side in 0..2 {
            if (is_eq || (coef > 0) == (side == 0))
                && let Some(conflict) = self.bound(x, side, bound)?
            {
                return Ok(Some(conflict));
            }
        }
        Ok(None)
    }

    fn bound(&mut self, x: usize, side: usize, b: Bound) -> Res<Option<Farkas>> {
        // `past(p, q)`: `p` is a strictly stronger bound than `q` on this side.
        let past =
            |p: Rat, q: Rat| Ok(p.cmp(q)? == if side == 0 { Ordering::Greater } else { Ordering::Less });
        let column = &self.columns[x];
        if let Some(old) = column.bounds[side]
            && !past(b.at, old.at)?
        {
            return Ok(None);
        }
        if let Some(other) = column.bounds[1 - side]
            && past(b.at, other.at)?
        {
            let one = Rat::int(1);
            return farkas(&[(b, side, one), (other, 1 - side, one)]).map(Some);
        }
        self.trail.push((x, side, column.bounds[side]));
        let shift = column.row.is_none() && past(b.at, column.value)?;
        self.columns[x].bounds[side] = Some(b);
        if shift {
            self.shift(x, b.at)?;
        }
        Ok(None)
    }

    /// Gives a variable without a row a new value, or changes nothing if a number would be too large.
    fn shift(&mut self, x: usize, to: Rat) -> Res<()> {
        let by = to.sub(self.columns[x].value)?;
        self.tick(self.rows.len())?;
        let mut new = vec![(x, to)];
        for row in &self.rows {
            if let Some(k) = coefficient(&row.cols, x) {
                new.push((row.basic, self.columns[row.basic].value.add_mul(k, by)?));
            }
        }
        new.into_iter().for_each(|(x, value)| self.columns[x].value = value);
        Ok(())
    }

    /// The side on which the value of `x` violates its bound.
    fn violation(&self, x: usize) -> Res<Option<usize>> {
        let Column { value, bounds, .. } = &self.columns[x];
        for (side, wrong) in [(0, Ordering::Less), (1, Ordering::Greater)] {
            if let Some(b) = bounds[side]
                && value.cmp(b.at)? == wrong
            {
                return Ok(Some(side));
            }
        }
        Ok(None)
    }

    /// Finds an assignment within all bounds, or multipliers that show that there is none.
    pub fn check(&mut self) -> Res<Option<Farkas>> {
        loop {
            self.tick(self.rows.len())?;
            // Bland's rule: always the least variable, which guarantees termination.
            let mut leaving: Option<(usize, usize, usize)> = None;
            for (r, row) in self.rows.iter().enumerate() {
                if leaving.is_none_or(|l| row.basic < l.0)
                    && let Some(side) = self.violation(row.basic)?
                {
                    leaving = Some((row.basic, side, r));
                }
            }
            let Some((x, side, r)) = leaving else {
                return Ok(None);
            };
            // `x` must move up if `side` is 0. A column that helps is limited by the bound on `s`.
            let limiting = |k: Rat| if (k.n > 0) == (side == 0) { 1 } else { 0 };
            let mut entering = None;
            for &(y, k) in &self.rows[r].cols {
                let Column { value, bounds, .. } = &self.columns[y];
                if bounds[limiting(k)].is_none_or(|b| b.at != *value) {
                    entering = Some((y, k));
                    break;
                }
            }
            let target = fit(self.columns[x].bounds[side])?;
            let Some((y, k)) = entering else {
                let mut used = vec![(target, side, Rat::int(1))];
                for &(y, k) in &self.rows[r].cols {
                    let s = limiting(k);
                    used.push((
                        fit(self.columns[y].bounds[s])?,
                        s,
                        Rat { n: fit(k.n.checked_abs())?, d: k.d },
                    ));
                }
                return farkas(&used).map(Some);
            };
            let by = target.at.sub(self.columns[x].value)?.div(k)?;
            let to = self.columns[y].value.add_mul(by, Rat::int(1))?;
            self.shift(y, to)?;
            self.pivot(r, y, k)?;
        }
    }

    /// Swaps the basic variable of row `r` with `y`, whose coefficient there is `k`.
    fn pivot(&mut self, r: usize, y: usize, k: Rat) -> Res<()> {
        let x = self.rows[r].basic;
        let inverse = Rat::int(1).div(k)?;
        let scale = Rat::int(-1).div(k)?;
        let cols = combine(&[], scale, &self.rows[r].cols, None)?;
        let cols: Vec<_> = cols.into_iter().filter(|c| c.0 != y).collect();
        let cols = combine(&cols, inverse, &[(x, Rat::int(1))], None)?;
        let mut work = 0;
        for (i, row) in self.rows.iter_mut().enumerate() {
            if i != r
                && let Some(m) = coefficient(&row.cols, y)
            {
                row.cols = combine(&row.cols, m, &cols, Some(y))?;
                work += row.cols.len();
            }
        }
        self.rows[r] = Row { basic: y, cols };
        self.columns[x].row = None;
        self.columns[y].row = Some(r);
        self.tick(work)
    }

    pub fn snapshot(&self) -> Snapshot {
        Snapshot { values: self.columns.iter().map(|c| c.value).collect(), trail: self.trail.len() }
    }

    /// Restores the bounds and the values. Variables that were added since then are gone, because each makes everything slower,
    /// or stay without bounds if `keep`.
    pub fn restore(&mut self, to: &Snapshot) -> Res<()> {
        while self.trail.len() > to.trail {
            if let Some((x, side, old)) = self.trail.pop() {
                self.columns[x].bounds[side] = old;
            }
        }
        if self.keep {
            for x in 0..self.columns.len() {
                self.columns[x].value = match to.values.get(x) {
                    Some(&v) => v,
                    None if self.is_atom(x) => Rat::ZERO,
                    None => self.eval(&self.columns[x].form)?,
                };
            }
            return Ok(());
        }
        for x in to.values.len()..self.columns.len() {
            if !self.is_atom(x) {
                self.drop_form(x)?;
            }
        }
        // No row has one of the new atoms any more, because the older forms don't.
        self.columns.truncate(to.values.len());
        self.columns.iter_mut().zip(&to.values).for_each(|(c, v)| c.value = *v);
        Ok(())
    }

    /// Drops the row of a variable that has no bounds.
    fn drop_form(&mut self, x: usize) -> Res<()> {
        self.forms.remove(&self.columns[x].form);
        if self.columns[x].row.is_none() {
            self.tick(self.rows.len())?;
            let has = |(r, row): (usize, &Row)| Some((row.cols.len(), r, coefficient(&row.cols, x)?));
            let shortest = self.rows.iter().enumerate().filter_map(has).min_by_key(|c| c.0);
            // Its form has atoms, so it depends on the variables of some row.
            let (_, r, k) = fit(shortest)?;
            self.pivot(r, x, k)?;
        }
        if let Some(r) = self.columns[x].row {
            self.rows.swap_remove(r);
            if let Some(moved) = self.rows.get(r) {
                self.columns[moved.basic].row = Some(r);
            }
        }
        Ok(())
    }

    pub fn variables(&self) -> usize {
        self.columns.len()
    }

    fn is_atom(&self, x: usize) -> bool {
        self.columns[x].form[..] == [(x, 1)]
    }

    /// Like `check`, but also moves columns to integers where their bounds allow it.
    pub fn check_rounded(&mut self) -> Res<Option<Farkas>> {
        if let Some(conflict) = self.check()? {
            return Ok(Some(conflict));
        }
        let mut moved = false;
        for x in 0..self.columns.len() {
            let Column { value, bounds: [lower, upper], row, .. } = &self.columns[x];
            if row.is_some() || value.is_int() {
                continue;
            }
            for to in [value.floor(), value.floor() + 1].map(Rat::int) {
                let above = |b: &Bound| Ok::<_, Reason>(to.cmp(b.at)? != Ordering::Less);
                let below = |b: &Bound| Ok::<_, Reason>(to.cmp(b.at)? != Ordering::Greater);
                if lower.as_ref().map_or(Ok(true), above)? && upper.as_ref().map_or(Ok(true), below)? {
                    match self.shift(x, to) {
                        // It stays a fraction, which is no error here.
                        Err(Reason::Overflow) => {}
                        result => {
                            result?;
                            moved = true;
                        }
                    }
                    break;
                }
            }
        }
        if moved { self.check() } else { Ok(None) }
    }

    /// Sums of atoms whose value is a fraction but should be an integer, with the value rounded down.
    /// `relevant` tells which atoms are in the context, because old ones stay in the tableau.
    pub fn fractional(&self, relevant: impl Fn(usize) -> bool) -> Res<Vec<(Sum, Int)>> {
        let mut out = vec![];
        // After `check_rounded` this is a fractional bound, so one side of the split contradicts it, unless moving it overflowed.
        for c in self.columns.iter().filter(|c| c.row.is_none() && !c.value.is_int()) {
            out.push((c.form.clone(), c.value.floor()));
        }
        if !out.is_empty() {
            return Ok(out);
        }
        for (x, c) in self.columns.iter().enumerate() {
            if let Some(r) = c.row
                && self.is_atom(x)
                && !c.value.is_int()
                && relevant(x)
            {
                let cut = self.cut(x, r)?;
                let usable = cut.0.iter().all(|c| relevant(c.0));
                out.push(if usable { cut } else { (c.form.clone(), c.value.floor()) });
            }
        }
        Ok(out)
    }

    /// The split behind the Gomory cut for row `r`: subtract an integer multiple of every column,
    /// rounded so that moving away from the bounds helps the least.
    fn cut(&self, x: usize, r: usize) -> Res<(Sum, Int)> {
        let f0 = self.columns[x].value.sub(Rat::int(self.columns[x].value.floor()))?;
        let mut sum = self.columns[x].form.clone();
        let mut value = self.columns[x].value;
        for &(y, k) in &self.rows[r].cols {
            let Column { value: v, bounds: [lower, upper], form, .. } = &self.columns[y];
            let at = |b: &Option<Bound>| b.is_some_and(|b| b.at == *v);
            let f = k.sub(Rat::int(k.floor()))?;
            let round_up = !k.is_int()
                && if at(lower) {
                    f0.add_mul(Rat::int(1), f)?.cmp(Rat::int(1))? == Ordering::Greater
                } else {
                    f.cmp(f0)? != Ordering::Less
                };
            let times = if at(lower) && at(upper) { 0 } else { k.floor() + Int::from(round_up) };
            for &(z, m) in form {
                let m = fit(m.checked_mul(times).and_then(Int::checked_neg))?;
                match sum.binary_search_by_key(&z, |c| c.0) {
                    Ok(i) => sum[i].1 = fit(sum[i].1.checked_add(m))?,
                    Err(i) => sum.insert(i, (z, m)),
                }
            }
            value = value.add_mul(Rat::int(fit(times.checked_neg())?), *v)?;
        }
        sum.retain(|c| c.1 != 0);
        Ok((sum, value.floor()))
    }
}

/// Turns the bounds in a conflict, with their sides and positive weights, into integer multipliers.
fn farkas(used: &[(Bound, usize, Rat)]) -> Res<Farkas> {
    let mut sums: Vec<(u32, Rat)> = vec![];
    for (b, side, weight) in used {
        let sign = if *side == 0 { 1 } else { -1 };
        let k = weight.div(Rat::int(fit(b.coef.checked_mul(sign))?))?;
        match sums.iter_mut().find(|s| s.0 == b.fact) {
            Some(s) => s.1 = s.1.add_mul(k, Rat::int(1))?,
            None => sums.push((b.fact, k)),
        }
    }
    let mut scale = 1;
    for (_, k) in &sums {
        let g = gcd(scale, k.d) as Int;
        scale = fit((k.d / g).checked_mul(scale))?;
    }
    sums.retain(|s| s.1 != Rat::ZERO);
    sums.iter().map(|(fact, k)| Ok((*fact, fit(k.n.checked_mul(scale / k.d))?))).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multipliers_cancel_the_atoms() {
        let mut lp = Simplex::new(1000, false);
        let [x, y] = [lp.new_atom(), lp.new_atom()];
        // x - 2y >= 0, 3y - 4 >= 0 and 2 - x >= 0
        let rows: [(Sum, Int); 3] = [(vec![(x, 1), (y, -2)], 0), (vec![(y, 3)], -4), (vec![(x, -1)], 2)];
        for (fact, (form, c)) in rows.iter().enumerate() {
            assert_eq!(lp.assert(fact as u32, form, *c, false), Ok(None));
        }
        let conflict = lp.check().unwrap().unwrap();
        let total = |f: &dyn Fn(&(Sum, Int)) -> Int| -> Int {
            conflict.iter().map(|(fact, k)| k * f(&rows[*fact as usize])).sum()
        };
        let atom = |x: usize| move |r: &(Sum, Int)| r.0.iter().filter(|c| c.0 == x).map(|c| c.1).sum();
        assert_eq!((total(&atom(x)), total(&atom(y))), (0, 0));
        assert!(total(&|r| r.1) < 0 && conflict.iter().all(|c| c.1 > 0));
    }

    #[test]
    fn numbers_that_do_not_fit_are_reported() {
        let big = Rat::int(Int::MAX);
        assert_eq!(big.mul(Rat::int(2)), Err(Reason::Overflow));
        assert_eq!(big.add_mul(big, Rat::int(1)), Err(Reason::Overflow));
        assert_eq!(Rat::new(Int::MIN, -1), Err(Reason::Overflow));
        assert_eq!(Rat::new(6, -4), Ok(Rat { n: -3, d: 2 }));
        assert_eq!(Rat { n: -3, d: 2 }.floor(), -2);
    }
}
