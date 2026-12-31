//! A refutation tableau that is guided by models of the linear facts.
//!
//! Facts are only appended, as in the checker. When the linear facts have a model, the search looks
//! for something that the model gets wrong: a disjunction, a lemma, an instance of a quantifier or
//! integrality. What the model satisfies is left alone. Case splits come last, after every
//! disjunction that has a side which is refuted at once. The model can't judge `perm`, so a proof of
//! that is looked for when there is nothing else to correct.
//!
//! Every closed branch knows the facts it used. If it didn't use the fact that the split added, it
//! closes the branch above too, and the other side is never searched. Unused steps are dropped, so
//! `emit` numbers the remaining facts and skolem variables again.

use crate::Reason;
use crate::checker::*;
use crate::simplex::{Farkas, Rat, Simplex, Snapshot, Sum};
use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use troth_core::*;

type Res<T> = Result<T, Reason>;
type Model = Vec<(Term, Int)>;

/// Products of more factors than this get no lemmas.
const MAX_FACTORS: usize = 8;

/// How deep the search looks into nested disjunctions for a side that is refuted at once.
const LOOKAHEAD: u32 = 20;
/// Instances of instances, and instances for the terms in them, up to this many times.
const MAX_GENERATION: u32 = 5;
/// The generation of indices that are only tried after everything else.
const LATE: u32 = 2;
const SMALL_RANGE: Int = 16;
/// Larger bounds are useless in a product, and could overflow when they are multiplied.
const LARGE: u128 = 1 << 62;
/// How often a bound of one factor is derived on a path. Two factors can improve each other's bounds by 1 for ever, but a
/// proof can also need one more for each time that a range is halved, and `LARGE` can be halved 62 times.
const MAX_DERIVED: usize = 64;
const MAX_BRANCH_DEPTH: u32 = 200;
/// How many facts may suggest that arrays are equal or rearranged, and be wrong, before the search stops guessing.
const MAX_WRONG: usize = 4;
/// Bounds the recursion when a certificate is built and dropped. A clause with 190 calls of a function with 26 parts needs 12,500.
const MAX_FACTS: usize = 20000;

#[derive(Clone)]
enum Rule {
    Expand(u32),
    /// The variable is the one that this step introduces.
    Skolem(u32, Var),
    Inst(u32, Term),
    Elem(u32, Term),
    Lem(Lemma),
    Cases(u32),
    Split(Form),
}

/// A certificate, with fact and variable numbers as they were during the search.
enum Node {
    Lin(Farkas),
    Contra(u32, u32),
    /// `rule` appended `n` facts from `at`.
    Step {
        rule: Rule,
        at: u32,
        n: u32,
        next: Box<Node>,
    },
    /// Each side has one more fact, `at`.
    Branch {
        rule: Rule,
        at: u32,
        sides: Box<[Node; 2]>,
    },
}

struct Proof {
    node: Node,
    used: BTreeSet<u32>,
}

struct Step {
    rule: Rule,
    at: u32,
    n: u32,
    /// The facts that `rule` depends on.
    deps: Vec<u32>,
    /// For a split: the side that is closed already, and whether that is the second one.
    closed: Option<(usize, Proof)>,
}

struct Fact {
    form: Rc<Form>,
    generation: u32,
    /// Already in the context.
    duplicate: bool,
}

#[derive(Clone)]
struct Ground {
    term: Rc<Term>,
    generation: u32,
    /// Its atom.
    atom: usize,
}

struct Mark {
    facts: usize,
    steps: usize,
    ground: usize,
    skolems: usize,
    resolved: usize,
    bounded: Option<usize>,
    derived: usize,
    lp: Snapshot,
}

enum Unit {
    Closed(Proof),
    Added,
    Open,
}

pub struct Search {
    facts: Vec<Fact>,
    /// How many facts have been processed.
    done: usize,
    steps: Vec<Step>,
    /// Position of each fact, negated ones (without the `not`) in the second map.
    known: [HashMap<Form, u32>; 2],
    /// Terms without `bvar` that lemmas and instances may be about.
    ground: Vec<Ground>,
    /// The atoms of `ground`.
    present: HashSet<usize>,
    /// Variables from `first_skolem` on, as the fact that introduced them.
    skolems: Vec<u32>,
    first_skolem: u64,
    /// Disjunctions that have been split on this path.
    resolved: Vec<u32>,
    lp: Simplex,
    atoms: HashMap<Term, usize>,
    lens: HashMap<Term, usize>,
    /// Products that are multiplied out, by `Atom::term`.
    products: HashMap<Term, usize>,
    names: BTreeMap<usize, Term>,
    /// Whether to look for what the factors of products are, which finds some proofs and loses others.
    factors: bool,
    /// How many facts without a lemma there were when no factor had a better bound.
    bounded: Option<usize>,
    /// The factors that got a derived bound on this path, and whether it is an upper one.
    derived: Vec<(usize, bool)>,
    /// A fact was ignored because its numbers are too large.
    overflow: bool,
    model: Option<Model>,
    /// See `refute`.
    keep: bool,
}

/// Finds a certificate for a context, or says why not, with a candidate model if a branch is open. Variables from `fresh` on are free.
/// Linear forms of closed branches stay if `keep`, and only equal arrays are taken for the same. Otherwise also those that have equal elements,
/// which finds more proofs, but tries far more where many calls leave an array as it is. Also says how many steps it took, at most twice the limit.
pub fn refute(
    context: Vec<Form>,
    fresh: u64,
    limit: u64,
    keep: bool,
) -> (Result<Cert, (Reason, Option<Model>)>, u64) {
    let first = attempt(context.clone(), fresh, limit, keep, false);
    let mut used = first.used;
    let result = match first.result {
        // Looking for bounds of factors finds some proofs and loses others.
        Err(e) if first.products => {
            let second = attempt(context, fresh, limit, keep, true);
            used += second.used;
            second.result.map_err(|(reason, _)| if reason == Reason::Timeout { (reason, e.1) } else { e })
        }
        result => result,
    };
    (result, used)
}

struct Attempt {
    result: Result<Cert, (Reason, Option<Model>)>,
    /// Whether there were products.
    products: bool,
    used: u64,
}

fn attempt(context: Vec<Form>, fresh: u64, limit: u64, keep: bool, factors: bool) -> Attempt {
    let mut search = Search {
        facts: vec![],
        done: 0,
        steps: vec![],
        known: Default::default(),
        ground: vec![],
        present: HashSet::new(),
        skolems: vec![],
        first_skolem: fresh,
        resolved: vec![],
        lp: Simplex::new(limit, keep),
        atoms: HashMap::new(),
        lens: HashMap::new(),
        products: HashMap::new(),
        names: BTreeMap::new(),
        factors,
        bounded: None,
        derived: vec![],
        overflow: false,
        model: None,
        keep,
    };
    let n = context.len() as u32;
    let proof = context.into_iter().try_for_each(|p| search.push(p, 0)).and_then(|()| search.solve(1, 0));
    let result = match proof {
        Ok(p) => {
            let mut emit = Emit { facts: (0..n).collect(), vars: BTreeMap::new() };
            Ok(emit.cert(p.node, n, search.first_skolem))
        }
        Err(reason) => Err((reason, search.model)),
    };
    Attempt { result, products: !search.products.is_empty(), used: search.lp.work() }
}

fn is_disjunction(p: &Form) -> bool {
    match p {
        Form::Or(..) | Form::Imp(..) => true,
        Form::Not(p) => matches!(**p, Form::And(..) | Form::Cmp(Cmp::Eq, ..)),
        _ => false,
    }
}

/// The number of literals.
fn weight(p: &Form) -> usize {
    match p {
        Form::Not(p) | Form::All(_, _, p) => weight(p),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => weight(p) + weight(q),
        _ => 1,
    }
}

fn variables(t: &Term, out: &mut HashSet<Var>) {
    if let Term::Var(x) = t {
        out.insert(*x);
    }
    subterms(t, &mut |s| variables(s, out));
}

fn split(p: &Form, generation: u32) -> (Rule, [Form; 2], u32) {
    (Rule::Split(p.clone()), [p.clone(), not(p.clone())], generation)
}

fn leaf(node: Node) -> Proof {
    let used = match &node {
        Node::Lin(sum) => sum.iter().map(|s| s.0).collect(),
        Node::Contra(n, m) => [*n, *m].into(),
        _ => BTreeSet::new(),
    };
    Proof { node, used }
}

impl Search {
    // ---- The context ----

    fn push(&mut self, form: Form, generation: u32) -> Res<()> {
        if self.facts.len() >= MAX_FACTS || !fits(&form, MAX_DEPTH) {
            return Err(Reason::Timeout);
        }
        self.facts.push(Fact { form: Rc::new(form), generation, duplicate: false });
        Ok(())
    }

    fn step(&mut self, rule: Rule, new: Vec<Form>, generation: u32) -> Res<()> {
        self.record(rule, new.len() as u32, None);
        new.into_iter().try_for_each(|p| self.push(p, generation))
    }

    fn record(&mut self, rule: Rule, n: u32, closed: Option<(usize, Proof)>) {
        let mut deps = vec![];
        let mut vars = |t: &Term| self.skolem_facts(t, &mut deps);
        match &rule {
            Rule::Expand(i) | Rule::Skolem(i, _) | Rule::Cases(i) => deps.push(*i),
            Rule::Inst(i, t) | Rule::Elem(i, t) => {
                vars(t);
                deps.push(*i);
            }
            Rule::Lem(l) => lemma_args(l).into_iter().for_each(vars),
            Rule::Split(p) => terms(p, &mut vars),
        }
        self.steps.push(Step { rule, at: self.facts.len() as u32, n, deps, closed });
    }

    fn skolem_facts(&self, t: &Term, out: &mut Vec<u32>) {
        if let Term::Var(x) = t
            && let Some(i) = u64::from(*x).checked_sub(self.first_skolem)
        {
            out.extend(self.skolems.get(i as usize));
        }
        subterms(t, &mut |s| self.skolem_facts(s, out));
    }

    fn mark(&self) -> Mark {
        Mark {
            facts: self.facts.len(),
            steps: self.steps.len(),
            ground: self.ground.len(),
            skolems: self.skolems.len(),
            resolved: self.resolved.len(),
            bounded: self.bounded,
            derived: self.derived.len(),
            lp: self.lp.snapshot(),
        }
    }

    fn undo(&mut self, mark: &Mark) -> Res<()> {
        for (i, fact) in self.facts.iter().enumerate().skip(mark.facts) {
            let (side, key) = signed(&fact.form);
            if self.known[side].get(key) == Some(&(i as u32)) {
                self.known[side].remove(key);
            }
        }
        for t in self.ground.drain(mark.ground..) {
            self.present.remove(&t.atom);
        }
        self.facts.truncate(mark.facts);
        self.done = mark.facts;
        self.steps.truncate(mark.steps);
        self.skolems.truncate(mark.skolems);
        self.resolved.truncate(mark.resolved);
        self.bounded = mark.bounded;
        self.derived.truncate(mark.derived);
        self.lp.tick(self.names.len())?;
        self.lp.restore(&mark.lp)?;
        for (x, t) in self.names.split_off(&self.lp.variables()) {
            if let Term::Len(a) = &t {
                self.lens.remove(&**a);
            }
            for map in [&mut self.atoms, &mut self.products] {
                if map.get(&t) == Some(&x) {
                    map.remove(&t);
                }
            }
        }
        Ok(())
    }

    /// Wraps the steps since `base` around a proof, except those it doesn't use.
    fn finish(&mut self, mut p: Proof, base: usize) -> Proof {
        for Step { rule, at, n, deps, closed } in self.steps.drain(base..).rev() {
            if (at..at + n).filter(|i| p.used.remove(i)).count() == 0 {
                continue;
            }
            p.used.extend(deps);
            p.node = match closed {
                None => Node::Step { rule, at, n, next: Box::new(p.node) },
                Some((side, other)) => {
                    p.used.extend(other.used.into_iter().filter(|i| *i != at));
                    let sides = if side == 0 { [other.node, p.node] } else { [p.node, other.node] };
                    Node::Branch { rule, at, sides: Box::new(sides) }
                }
            };
        }
        p
    }

    // ---- Facts ----

    /// Takes in one fact: its ground terms, its linear constraint or its parts.
    fn process(&mut self, id: usize) -> Res<Option<Proof>> {
        let Fact { form, generation, .. } = &self.facts[id];
        let (form, generation, i) = (Rc::clone(form), *generation, id as u32);
        let (side, key) = signed(&form);
        // `true` says nothing, and may stand for a fact that was left out.
        if *form == Form::Lit(true) || self.known[side].contains_key(key) {
            self.facts[id].duplicate = true;
            return Ok(None);
        }
        if let Some(&j) = self.known[1 - side].get(key) {
            return Ok(Some(leaf(if side == 1 { Node::Contra(i, j) } else { Node::Contra(j, i) })));
        }
        self.known[side].insert(key.clone(), i);
        let mut nodes = 1;
        terms(&form, &mut |t| {
            self.collect(t, generation, &mut nodes);
        });
        self.lp.tick(nodes)?;
        match (constraint(&form), &*form) {
            (Constraint::Linear(e, is_eq), _) => {
                self.lp.tick(e.work)?;
                let sum = self.sum(&e);
                let conflict = self.lp.assert(i, &sum, e.c, is_eq)?;
                return Ok(conflict.map(|f| leaf(Node::Lin(f))));
            }
            (Constraint::Overflow, _) => self.overflow = true,
            (Constraint::Other, Form::Not(p)) if matches!(&**p, Form::AEq(a, b) if a == b) => {
                self.step(Rule::Lem(aeq_refl(p)), vec![(**p).clone()], generation)?;
            }
            (Constraint::Other, Form::Not(p)) if matches!(**p, Form::All(..)) => {
                let fresh = self.first_skolem + self.skolems.len() as u64;
                let Ok(y) = Var::try_from(fresh) else {
                    self.overflow = true;
                    return Ok(None);
                };
                if let Some(new) = skolemize(&form, &Term::Var(y)) {
                    self.skolems.push(self.facts.len() as u32);
                    self.step(Rule::Skolem(i, y), new, generation)?;
                }
            }
            (Constraint::Other, _) => {
                let new = parts(&form);
                if !new.is_empty() {
                    self.step(Rule::Expand(i), new, generation)?;
                }
            }
        }
        Ok(None)
    }

    /// Records the interesting terms without `bvar`. Returns whether `t` is without one.
    fn collect(&mut self, t: &Term, generation: u32, nodes: &mut usize) -> bool {
        *nodes += 1;
        let mut ground = !matches!(t, Term::BVar(_));
        subterms(t, &mut |s| ground &= self.collect(s, generation, nodes));
        let interesting = matches!(t, Term::Sel(..) | Term::Upd(..) | Term::Bin(Op::Div | Op::Mod, ..));
        if ground && matches!(t, Term::Bin(Op::Mul, ..)) {
            self.collect_products(t, generation);
        } else if ground && interesting {
            self.collect_atom(&Atom::Term(t), generation);
        }
        ground
    }

    fn collect_atom(&mut self, atom: &Atom, generation: u32) {
        let x = self.atom(atom);
        if self.present.insert(x) {
            self.ground.push(Ground { term: Rc::new(self.names[&x].clone()), generation, atom: x });
        }
    }

    /// Records the products that are left when `t` is multiplied out.
    fn collect_products(&mut self, t: &Term, generation: u32) {
        let mut e = Lin::default();
        // Out of steps, the caller finds out.
        if self.lp.tick(0).is_err() || e.add(t, 1).is_none() || self.lp.tick(e.work).is_err() {
            return;
        }
        for atom in e.atoms.keys() {
            if matches!(atom, Atom::Product(_) | Atom::Term(Term::Bin(Op::Mul, ..))) && atom.is_stable() {
                self.collect_atom(atom, generation);
            }
        }
    }

    fn sum(&mut self, e: &Lin) -> Sum {
        let mut sum: Sum = e.atoms.iter().map(|(atom, k)| (self.atom(atom), *k)).collect();
        sum.sort_unstable();
        sum
    }

    fn known_atom(&self, atom: &Atom) -> Option<usize> {
        match atom {
            Atom::Len(a) => self.lens.get(*a).copied(),
            Atom::Term(t) => self.atoms.get(*t).copied(),
            Atom::Product(_) => self.products.get(&atom.term()).copied(),
        }
    }

    fn atom(&mut self, atom: &Atom) -> usize {
        if let Some(x) = self.known_atom(atom) {
            return x;
        }
        let x = self.lp.new_atom();
        match atom {
            Atom::Len(a) => self.lens.insert((*a).clone(), x),
            Atom::Term(t) => self.atoms.insert((*t).clone(), x),
            Atom::Product(_) => self.products.insert(atom.term(), x),
        };
        self.names.insert(x, atom.term());
        x
    }

    // ---- The model ----

    /// The value of a term in the model. A variable without constraints is 0, but a new `sel` or
    /// product is unknown, because there may be lemmas about it.
    fn value(&mut self, t: &Term) -> Res<Option<Rat>> {
        let mut e = Lin::default();
        if e.add(t, 1).is_none() {
            return Ok(None);
        }
        self.lp.tick(1 + e.work)?;
        let mut total = Rat::int(e.c);
        for (atom, k) in &e.atoms {
            let x = self.known_atom(atom);
            if !matches!(atom, Atom::Len(_) | Atom::Term(Term::Var(_)))
                && x.is_none_or(|x| !self.present.contains(&x))
            {
                return Ok(None);
            }
            if let Some(x) = x {
                total = total.add_mul(Rat::int(*k), self.lp.value(x))?;
            }
        }
        Ok(Some(total))
    }

    fn compare(&mut self, a: &Term, b: &Term) -> Res<Option<Ordering>> {
        match (self.value(a)?, self.value(b)?) {
            (Some(x), Some(y)) => x.cmp(y).map(Some),
            _ => Ok(None),
        }
    }

    /// Whether the model satisfies the formula, if that is known.
    fn eval(&mut self, p: &Form) -> Res<Option<bool>> {
        Ok(match p {
            Form::Lit(b) => Some(*b),
            Form::Cmp(c, a, b) => self.compare(a, b)?.map(|o| match c {
                Cmp::Le => o != Ordering::Greater,
                Cmp::Lt => o == Ordering::Less,
                Cmp::Eq => o == Ordering::Equal,
            }),
            Form::HasTy(t, Ty::Int(lo, hi)) => {
                let above = self.compare(t, &Term::Lit(*lo))?.map(|o| o != Ordering::Less);
                let below = self.compare(t, &Term::Lit(*hi))?.map(|o| o != Ordering::Greater);
                above.zip(below).map(|(a, b)| a && b)
            }
            Form::AEq(a, b) if a == b => Some(true),
            Form::AEq(..) | Form::Perm(..) | Form::HasTy(..) => self.literally(p),
            Form::All(lo, hi, _) => match self.literally(p) {
                None if matches!(self.compare(lo, hi)?, Some(Ordering::Equal | Ordering::Greater)) => {
                    Some(true)
                }
                known => known,
            },
            Form::Not(p) => self.eval(p)?.map(|b| !b),
            Form::And(p, q) => match self.eval(p)? {
                Some(false) => Some(false),
                Some(true) => self.eval(q)?,
                None => self.eval(q)?.filter(|b| !b),
            },
            Form::Or(p, q) => self.either(p, true, q)?,
            Form::Imp(p, q) => self.either(p, false, q)?,
        })
    }

    /// `p == sign || q`
    fn either(&mut self, p: &Form, sign: bool, q: &Form) -> Res<Option<bool>> {
        Ok(match self.eval(p)? {
            Some(b) if b == sign => Some(true),
            Some(_) => self.eval(q)?,
            None => self.eval(q)?.filter(|b| *b),
        })
    }

    fn literally(&self, p: &Form) -> Option<bool> {
        if let Form::Not(q) = p
            && let Form::Not(p) = &**q
        {
            return self.literally(p);
        }
        let (side, key) = signed(p);
        if self.known[side].contains_key(key) {
            return Some(true);
        }
        self.known[1 - side].contains_key(key).then_some(false)
    }

    fn is_open(&mut self, id: usize) -> Res<bool> {
        let fact = &self.facts[id];
        if fact.duplicate || !is_disjunction(&fact.form) || self.resolved.contains(&(id as u32)) {
            return Ok(false);
        }
        let form = Rc::clone(&fact.form);
        // The model can miss that a condition is false. If it is true, what follows may be needed for a product, about
        // which the model says nothing.
        if let Form::Imp(p, _) = &*form
            && let Some(holds) = self.literally(p)
            && (!holds || !self.products.is_empty())
        {
            return Ok(holds);
        }
        Ok(self.eval(&form)? != Some(true))
    }

    // ---- Propagation ----

    /// Processes new facts, and splits every disjunction from `from` on that has a side which is
    /// refuted at once. Returns a proof if the context is contradictory.
    fn settle(&mut self, from: usize, depth: u32) -> Res<Option<Proof>> {
        let (mut next, mut idle) = (from, 0);
        loop {
            while self.done < self.facts.len() {
                self.done += 1;
                if let Some(p) = self.process(self.done - 1)? {
                    return Ok(Some(p));
                }
            }
            if let Some(f) = self.lp.check_rounded()? {
                return Ok(Some(leaf(Node::Lin(f))));
            }
            loop {
                if depth == 0 || idle >= self.facts.len() - from {
                    return Ok(None);
                }
                let id = next;
                next = if id + 1 < self.facts.len() { id + 1 } else { from };
                idle += 1;
                if self.is_open(id)? {
                    match self.unit(id, depth)? {
                        Unit::Closed(p) => return Ok(Some(p)),
                        Unit::Added => break,
                        Unit::Open => {}
                    }
                }
            }
            idle = 0;
        }
    }

    /// Splits fact `id` if one of its sides is refuted at once.
    fn unit(&mut self, id: usize, depth: u32) -> Res<Unit> {
        let Some((p, q)) = disjuncts(&self.facts[id].form) else {
            return Ok(Unit::Open);
        };
        // The smaller side first, so that a large one isn't searched twice.
        let order = if weight(&p) <= weight(&q) { [0, 1] } else { [1, 0] };
        let generation = self.facts[id].generation;
        let unit = self.one_sided(Rule::Cases(id as u32), [p, q], order, generation, depth)?;
        if matches!(unit, Unit::Added) {
            self.resolved.push(id as u32);
        }
        Ok(unit)
    }

    fn one_sided(
        &mut self,
        rule: Rule,
        sides: [Form; 2],
        order: [usize; 2],
        generation: u32,
        depth: u32,
    ) -> Res<Unit> {
        for side in order {
            let mark = self.mark();
            self.push(sides[side].clone(), generation)?;
            let proof = self.settle(mark.facts, depth - 1)?.map(|p| self.finish(p, mark.steps));
            self.undo(&mark)?;
            if let Some(proof) = proof {
                if !proof.used.contains(&(mark.facts as u32)) {
                    return Ok(Unit::Closed(proof));
                }
                self.record(rule, 1, Some((side, proof)));
                let [p, q] = sides;
                self.push(if side == 0 { q } else { p }, generation)?;
                return Ok(Unit::Added);
            }
        }
        Ok(Unit::Open)
    }

    // ---- The search ----

    /// Refutes the context, with instances up to generation `level` before any case split.
    fn solve(&mut self, mut level: u32, depth: u32) -> Res<Proof> {
        if depth > MAX_BRANCH_DEPTH {
            return Err(Reason::Timeout);
        }
        let base = self.steps.len();
        let proof = loop {
            if let Some(p) = self.settle(0, LOOKAHEAD)? {
                break p;
            }
            let mut cut = None;
            match self.cut(&mut cut)? {
                Unit::Closed(p) => break p,
                Unit::Added => continue,
                Unit::Open => {}
            }
            if self.add_lemmas(level)? || self.instantiate(level)? {
                continue;
            }
            if self.bound_joins()? {
                continue;
            }
            let choice = self.choose()?;
            let certain = choice.is_some_and(|id| self.facts[id].generation == 0);
            let guided = self.factors && !certain;
            if guided && self.bound_factors()? {
                continue;
            }
            // Not before the instances and products of `LATE`, because it takes a case for every path through a row of `if`s.
            let factor = if guided && level >= LATE { self.undecided_factor()? } else { None };
            let (rule, [p, q], generation) = if let Some(c) = factor {
                split(&c, 0)
            } else if let Some(id) = choice {
                let Fact { form, generation, .. } = &self.facts[id];
                let (form, generation) = (Rc::clone(form), *generation);
                match &*form {
                    // Both sides settle every fact with this condition, such as the others from the same `if`.
                    Form::Imp(p, _) if self.literally(p).is_none() => split(p, generation),
                    form => {
                        let Some((p, q)) = disjuncts(form) else {
                            continue;
                        };
                        self.resolved.push(id as u32);
                        (Rule::Cases(id as u32), [p, q], generation)
                    }
                }
            } else if self.connect()? {
                continue;
            } else if let Some(p) = cut {
                split(&p, MAX_GENERATION)
            } else if level < MAX_GENERATION {
                level += 1;
                continue;
            } else {
                self.model = Some(self.candidate());
                return Err(if self.overflow { Reason::Overflow } else { Reason::Saturated });
            };
            let mark = self.mark();
            self.push(p, generation)?;
            let first = self.solve(level, depth + 1)?;
            self.undo(&mark)?;
            if !first.used.contains(&(mark.facts as u32)) {
                break first;
            }
            self.record(rule, 1, Some((0, first)));
            self.push(q, generation)?;
        };
        Ok(self.finish(proof, base))
    }

    /// `(imp c (eq x a))` followed by `(imp (not c) (eq x b))` says that `x` is one of two values, as after an
    /// `if`. Compares it with both, where the model gets that wrong, so that a claim about many such steps
    /// doesn't need a case for every path through them. Of arrays, only the lengths are compared.
    fn bound_joins(&mut self) -> Res<bool> {
        for id in 1..self.facts.len() {
            let [first, second] = [id - 1, id].map(|i| Rc::clone(&self.facts[i].form));
            let (Form::Imp(c, p), Form::Imp(d, q)) = (&*first, &*second) else { continue };
            if !matches!(&**d, Form::Not(d) if d == c) || self.literally(c).is_some() {
                continue;
            }
            let (x, sides, lemmas) = match (&**p, &**q) {
                (Form::Cmp(Cmp::Eq, x, a), Form::Cmp(Cmp::Eq, y, b)) if x == y => {
                    (x.clone(), [a.clone(), b.clone()], [None, None])
                }
                (Form::AEq(x, a), Form::AEq(y, b)) if x == y => {
                    let lemma = |a: &Term| Some(Lemma::CongArr(x.clone(), a.clone(), Term::Lit(0)));
                    (len(x), [len(a), len(b)], [lemma(a), lemma(b)])
                }
                _ => continue,
            };
            let generation = self.facts[id].generation;
            for bound in sides.iter().flat_map(|to| [le(&x, to), le(to, &x)]) {
                if self.eval(&bound)? == Some(true) || self.literally(&bound).is_some() {
                    continue;
                }
                let mark = self.mark();
                self.push(not(bound.clone()), generation)?;
                let proof = self.refute_join(id, c, &lemmas)?.map(|p| self.finish(p, mark.steps));
                self.undo(&mark)?;
                if let Some(proof) = proof {
                    self.record(Rule::Split(bound.clone()), 1, Some((1, proof)));
                    self.push(bound, generation)?;
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Refutes the context by a split on `c`, with nothing about it but the facts `id - 1` and `id`.
    fn refute_join(&mut self, id: usize, c: &Form, lemmas: &[Option<Lemma>; 2]) -> Res<Option<Proof>> {
        // Before the mark, because `undo` takes everything before it for processed.
        if let Some(p) = self.settle(0, 0)? {
            return Ok(Some(p));
        }
        let mark = self.mark();
        self.push(c.clone(), 0)?;
        let first = self.refute_side(id - 1, &lemmas[0])?.map(|p| self.finish(p, mark.steps));
        self.undo(&mark)?;
        let Some(first) = first else { return Ok(None) };
        self.record(Rule::Split(c.clone()), 1, Some((0, first)));
        self.push(not(c.clone()), 0)?;
        self.refute_side(id, &lemmas[1])
    }

    fn refute_side(&mut self, id: usize, lemma: &Option<Lemma>) -> Res<Option<Proof>> {
        let from = self.facts.len();
        if let Some(p) = self.settle(from, 0)? {
            return Ok(Some(p));
        }
        match self.unit(id, 1)? {
            Unit::Closed(p) => return Ok(Some(p)),
            Unit::Added => {}
            Unit::Open => return Ok(None),
        }
        if let Some(lemma) = lemma {
            self.lemma(lemma.clone(), 0)?;
        }
        self.settle(from, 1)
    }

    /// The disjunction to split. Of similar ones the last, which is the nearest to the goal.
    fn choose(&mut self) -> Res<Option<usize>> {
        let mut best = None;
        for id in 0..self.facts.len() {
            if self.is_open(id)? {
                let cost = (self.facts[id].generation, weight(&self.facts[id].form), Reverse(id));
                best = best.min(Some(cost)).or(Some(cost));
            }
        }
        Ok(best.map(|b| b.2.0))
    }

    /// The condition of a fact about a variable in a product, if it isn't known whether it holds. The lemmas about products
    /// need the bounds and equations of their factors, also those that the model satisfies by chance.
    fn undecided_factor(&mut self) -> Res<Option<Form>> {
        let mut factors = HashSet::new();
        for Ground { term, .. } in &self.ground {
            if let Term::Bin(Op::Mul | Op::Div | Op::Mod, ..) = &**term {
                variables(term, &mut factors);
            }
        }
        loop {
            let known = factors.len();
            for id in (0..self.facts.len()).rev() {
                let Fact { form, generation, duplicate } = &self.facts[id];
                let (condition, p) = match &**form {
                    Form::Imp(c, p) => (Some(c), &**p),
                    p => (None, p),
                };
                if *generation > 0
                    || *duplicate
                    || condition.is_some_and(|c| self.literally(c) == Some(false))
                {
                    continue;
                }
                self.lp.tick(weight(p))?;
                let mut found = HashSet::new();
                terms(p, &mut |t| variables(t, &mut found));
                if found.is_disjoint(&factors) {
                    continue;
                }
                if let Some(c) = condition
                    && self.literally(c).is_none()
                {
                    return Ok(Some((**c).clone()));
                }
                // The factor is defined by other variables.
                if let Form::Cmp(Cmp::Eq, Term::Var(x), _) = p
                    && factors.contains(x)
                {
                    factors.extend(found);
                }
            }
            if factors.len() == known {
                return Ok(None);
            }
        }
    }

    /// Adds a bound of a factor that follows from several facts together, because the lemmas about products only use
    /// facts that are bounds.
    fn bound_factors(&mut self) -> Res<bool> {
        let certain = self.facts.iter().filter(|f| f.generation == 0).count();
        if self.bounded == Some(certain) {
            return Ok(false);
        }
        for n in 0..self.ground.len() {
            let Ground { term, generation, .. } = self.ground[n].clone();
            if !matches!(*term, Term::Bin(Op::Mul, ..)) {
                continue;
            }
            for (u, _) in splits(&term) {
                let mut e = Lin::default();
                if e.add(&u, 1).is_none() || e.atoms.len() != 1 {
                    continue;
                }
                let Some((atom, 1)) = e.atoms.first_key_value() else { continue };
                let Some(x) = self.known_atom(atom) else { continue };
                if let Term::Bin(Op::Div | Op::Mod, a, d) = &u {
                    // Also if the model satisfies it, because the bound may need it.
                    let lemma = division(a, d);
                    if let Some(form) = statement(&lemma).filter(|p| !self.known[0].contains_key(p)) {
                        self.step(Rule::Lem(lemma), vec![form], generation)?;
                        return Ok(true);
                    }
                }
                for upper in [false, true] {
                    if self.derived.iter().filter(|d| **d == (x, upper)).count() >= MAX_DERIVED {
                        continue;
                    }
                    let Some(bound) = self.derived_bound(x, &u, upper)? else { continue };
                    let mark = self.mark();
                    self.push(not(bound.clone()), generation)?;
                    let proof = self.settle_bound(&u, mark.facts)?.map(|p| self.finish(p, mark.steps));
                    self.undo(&mark)?;
                    if let Some(proof) = proof {
                        self.derived.push((x, upper));
                        self.record(Rule::Split(bound.clone()), 1, Some((1, proof)));
                        self.push(bound, generation)?;
                        return Ok(true);
                    }
                }
            }
        }
        self.bounded = Some(certain);
        Ok(false)
    }

    /// Refutes the assumption `from` about the factor `u` by linear facts. What is known about a quotient stands in
    /// implications, so these are used too.
    fn settle_bound(&mut self, u: &Term, from: usize) -> Res<Option<Proof>> {
        if matches!(u, Term::Bin(Op::Div | Op::Mod, ..)) { self.settle(0, 1) } else { self.settle(from, 0) }
    }

    /// A bound of `u`, the atom `x`, that is better than the one that a fact gives. If the linear facts contradict `u >= b`,
    /// the multipliers that show it also show a bound below `b`.
    fn derived_bound(&mut self, x: usize, u: &Term, upper: bool) -> Res<Option<Form>> {
        let direct = self.lp.bounds(x)[usize::from(upper)].map(|b| b.0).filter(|b| b.unsigned_abs() <= LARGE);
        let bound = |n: Int, above: bool| if above { le(u, &Term::Lit(n)) } else { le(&Term::Lit(n), u) };
        let at = direct.unwrap_or(if upper { LARGE as Int } else { -(LARGE as Int) });
        let mark = self.mark();
        self.push(bound(at, !upper), 0)?;
        let proof = self.settle_bound(u, mark.facts)?;
        let mut sums = Some((0 as Int, 0 as Int));
        if let Some(Proof { node: Node::Lin(multipliers), .. }) = &proof {
            for (id, k) in multipliers {
                let c = match constraint(&self.facts[*id as usize].form) {
                    Constraint::Linear(e, _) => e.c,
                    _ => return Err(Reason::Overflow),
                };
                sums = sums.and_then(|(others, ours)| {
                    if *id as usize == mark.facts {
                        Some((others, *k))
                    } else {
                        Some((others.checked_add(c.checked_mul(*k)?)?, ours))
                    }
                });
            }
        }
        self.undo(&mark)?;
        // `others + ours * u >= 0`, or with `-u` for an upper bound.
        Ok(sums.filter(|(_, ours)| *ours > 0).map(|(others, ours)| {
            let n = others.div_euclid(ours);
            bound(if upper { n } else { -n }, upper)
        }))
    }

    /// Splits on a sum that has a fractional value, if one side is refuted at once. Otherwise leaves
    /// a formula to split on in `branch`.
    fn cut(&mut self, branch: &mut Option<Form>) -> Res<Unit> {
        for (sum, floor) in self.lp.fractional(|x| self.relevant(x))? {
            let p = le(&self.term(&sum), &Term::Lit(floor));
            let sides = [p.clone(), not(p.clone())];
            let unit = self.one_sided(Rule::Split(p.clone()), sides, [0, 1], MAX_GENERATION, 1)?;
            if !matches!(unit, Unit::Open) {
                return Ok(unit);
            }
            branch.get_or_insert(p);
        }
        Ok(Unit::Open)
    }

    /// Whether an atom occurs in the context, not only in a branch that is closed.
    fn relevant(&self, x: usize) -> bool {
        let t = &self.names[&x];
        above_vars(t) <= self.first_skolem + self.skolems.len() as u64
            && (matches!(t, Term::Var(_) | Term::Len(_)) || self.present.contains(&x))
    }

    fn term(&self, sum: &Sum) -> Term {
        linear_term(sum.iter().map(|(x, k)| (self.names[x].clone(), *k)), 0)
    }

    /// The model, for the variables of the obligation.
    fn candidate(&self) -> Model {
        let ours = self.names.iter().filter(|(x, t)| {
            matches!(t, Term::Var(_) | Term::Len(_) | Term::Sel(..))
                && self.relevant(**x)
                && above_vars(t) <= self.first_skolem
        });
        ours.map(|(x, t)| (t.clone(), self.lp.value(*x).floor())).collect()
    }

    // ---- Lemmas and instances ----

    /// Appends the formula unless the model satisfies it.
    fn propose(&mut self, rule: Rule, form: Option<Form>, generation: u32) -> Res<bool> {
        let Some(form) = form else { return Ok(false) };
        if self.eval(&form)? == Some(true) || self.known[0].contains_key(&form) {
            return Ok(false);
        }
        self.step(rule, vec![form], generation)?;
        Ok(true)
    }

    fn lemma(&mut self, lemma: Lemma, generation: u32) -> Res<bool> {
        let form = statement(&lemma);
        self.propose(Rule::Lem(lemma), form, generation)
    }

    /// Appends the lemmas about terms in the context that the model violates.
    fn add_lemmas(&mut self, level: u32) -> Res<bool> {
        let mut added = false;
        let ground = self.ground.clone();
        let facts: Vec<_> = self.facts.iter().map(|f| Rc::clone(&f.form)).collect();
        for (n, Ground { term, generation: g, .. }) in ground.iter().enumerate() {
            let g = *g;
            match &**term {
                Term::Sel(a, i) => {
                    if let Term::Upd(b, j, v) = &**a {
                        let args = [b, j, v, i].map(|t| (**t).clone());
                        let [b, j, v, i] = args;
                        added |= self.lemma(Lemma::SelUpd(b, j, v, i), g)?;
                    }
                    added |= self.lemma(Lemma::SelOut((**a).clone(), (**i).clone()), g)?;
                    for (id, fact) in facts.iter().enumerate() {
                        match &**fact {
                            Form::HasTy(b, Ty::Arr(..)) if *b == **a => {
                                let rule = Rule::Elem(id as u32, (**i).clone());
                                added |= self.propose(rule, element(fact, i), g)?;
                            }
                            Form::AEq(b, c) if *b == **a || *c == **a => {
                                added |=
                                    self.lemma(Lemma::CongArr(b.clone(), c.clone(), (**i).clone()), g)?;
                            }
                            _ => {}
                        }
                    }
                    for Ground { term, generation: h, .. } in &ground[..n] {
                        if let Term::Sel(b, j) = &**term
                            && a == b
                            && self.compare(i, j)? == Some(Ordering::Equal)
                        {
                            let lemma = Lemma::CongSel((**a).clone(), (**i).clone(), (**j).clone());
                            added |= self.lemma(lemma, g.max(*h))?;
                        }
                    }
                }
                Term::Bin(Op::Div | Op::Mod, a, d) => {
                    added |= self.lemma(division(a, d), g)?;
                }
                Term::Bin(Op::Mul, ..) => added |= self.multiply(term, &ground[..n], &facts, g, level)?,
                _ => {}
            }
        }
        for (id, fact) in facts.iter().enumerate() {
            let lemma = match signed(fact) {
                (0, Form::AEq(a, b)) => Lemma::CongArr(a.clone(), b.clone(), Term::Lit(0)),
                (1, Form::AEq(a, b)) => Lemma::AEqExt(a.clone(), b.clone()),
                (0, Form::Perm(a, b)) => Lemma::PermLen(a.clone(), b.clone()),
                _ => continue,
            };
            added |= self.lemma(lemma, self.facts[id].generation)?;
        }
        Ok(added)
    }

    /// Multiplies inequalities about `u` by `v` or `-v`, for every way to read the product `t` as `u * v`.
    /// Later also if that leads to new products, but only for the terms and facts of the obligation.
    fn multiply(&mut self, t: &Term, before: &[Ground], facts: &[Rc<Form>], g: u32, level: u32) -> Res<bool> {
        let mut added = false;
        for (u, v) in splits(t) {
            let mut e = Lin::default();
            if e.add(&u, 1).is_none() {
                continue;
            }
            // Pairs of terms, of which the first may be at most the second.
            let mut pairs = vec![];
            let mut others = vec![Term::Lit(0)];
            if e.atoms.len() == 1
                && let Some((atom, 1)) = e.atoms.first_key_value()
                && let Some(x) = self.known_atom(atom)
            {
                for (b, fact) in self.lp.bounds(x).into_iter().flatten() {
                    // Not the bounds that come from splitting such a lemma, which would never end.
                    if self.facts[fact as usize].generation <= g && b.unsigned_abs() <= LARGE {
                        others.push(Term::Lit(b));
                    }
                }
                for (id, fact) in facts.iter().enumerate() {
                    let Some(Sides { big, small, gap, is_eq }) = sides(fact) else { continue };
                    if self.facts[id].generation > g {
                        continue;
                    }
                    let Constraint::Linear(f, _) = constraint(fact) else { continue };
                    // An equation may replace the factor by what it is equal to.
                    let new = usize::from((is_eq && self.factors || level >= LATE) && g == 0);
                    if f.atoms.len() > 1
                        && f.c.unsigned_abs() <= LARGE
                        && f.atoms.contains_key(atom)
                        && self.missing_products(&f, &v)? <= new
                    {
                        if is_eq {
                            let lemma = Lemma::MulCong(big.clone(), small.clone(), v.clone());
                            added |= self.lemma(lemma, g + 1)?;
                            continue;
                        }
                        let small = if gap == 0 { small.clone() } else { plus(small, gap) };
                        pairs.push((small, big.clone()));
                    }
                }
            }
            self.lp.tick(10 * before.len())?;
            for Ground { term, .. } in before {
                for (w, _) in splits(term).into_iter().filter(|(_, x)| *x == v) {
                    pairs.push((plus(&u, 1), w.clone()));
                    pairs.push((plus(&w, 1), u.clone()));
                    others.push(w);
                }
            }
            for b in others {
                pairs.push((u.clone(), b.clone()));
                pairs.push((b, u.clone()));
            }
            let minus_v = bin(Op::Sub, Term::Lit(0), v.clone());
            for (a, b) in pairs {
                for c in [&v, &minus_v] {
                    added |= self.lemma(Lemma::MulMono(a.clone(), b.clone(), c.clone()), g + 1)?;
                }
            }
        }
        Ok(added)
    }

    /// How many products in `e * v` the context doesn't have.
    fn missing_products(&mut self, e: &Lin, v: &Term) -> Res<usize> {
        let (mut product, mut factor) = (Lin::default(), Lin::default());
        if factor.add(v, 1).is_none() || product.add_product(e, &factor, 1).is_none() {
            return Ok(usize::MAX);
        }
        self.lp.tick(product.work)?;
        let products = product.atoms.keys().filter(|atom| matches!(atom, Atom::Product(_)));
        let present = |atom| self.known_atom(atom).is_some_and(|x| self.present.contains(&x));
        Ok(products.filter(|atom| !present(atom)).count())
    }

    /// Looks for a proof of each `perm` that is said to be false.
    fn connect(&mut self) -> Res<bool> {
        let mut added = false;
        let facts: Vec<_> = self.facts.iter().map(|f| Rc::clone(&f.form)).collect();
        for (id, fact) in facts.iter().enumerate() {
            if let (1, Form::Perm(x, y)) = signed(fact) {
                for lemma in self.rearrange(x, y, &facts)? {
                    let elements = matches!(lemma, Lemma::AEqExt(..));
                    let new = self.lemma(lemma, self.facts[id].generation)?;
                    added |= new;
                    // One column after the other: each proof would look at the lemmas about all of them.
                    if new && elements {
                        break;
                    }
                }
            }
        }
        Ok(added)
    }

    /// Lemmas for `(perm x y)`, if there is a way from `x` to `y` by known facts, swaps and writes
    /// that change nothing. The model says which writes are of that kind.
    fn rearrange(&mut self, x: &Table, y: &Table, facts: &[Rc<Form>]) -> Res<Vec<Lemma>> {
        // Pairs `(a, b)`, and the lemmas that lead to `(perm a b)`.
        let mut steps: Vec<(Table, Table, Vec<Lemma>)> = vec![];
        let mut tables = vec![x.clone(), y.clone()];
        let mut equal: Vec<(&Term, &Term)> = vec![];
        for fact in facts {
            let (a, b, lemmas) = match &**fact {
                Form::Perm(a, b) => (a.clone(), b.clone(), vec![]),
                Form::AEq(a, b) if x.len() == 1 => {
                    let (a, b) = (vec![a.clone()], vec![b.clone()]);
                    (a.clone(), b.clone(), vec![Lemma::PermEq(a, b)])
                }
                Form::AEq(a, b) => {
                    equal.extend([(a, b), (b, a)]);
                    continue;
                }
                _ => continue,
            };
            tables.extend([a.clone(), b.clone()]);
            steps.push((a, b, lemmas));
        }
        let mut n = 0;
        while let Some(t) = tables.get(n).cloned() {
            self.lp.tick(10 + n * t.len())?;
            n += 1;
            if tables[..n - 1].contains(&t) {
                continue;
            }
            // Equalities of columns make a table if there is one for each. The first one of a column belongs to the first ones of
            // the others, as in `b == a`, and so on.
            if t.len() > 1 {
                self.lp.tick(equal.len() * t.len())?;
                let others = |a: &Term| equal.iter().filter(|e| e.0 == a).map(|e| e.1).collect::<Vec<_>>();
                let others: Vec<Vec<&Term>> = t.iter().map(others).collect();
                for k in 0..others.iter().map(Vec::len).max().unwrap_or(0) {
                    let other = t.iter().zip(&others).map(|(a, bs)| (*bs.get(k).unwrap_or(&a)).clone());
                    let other: Table = other.collect();
                    let mut lemmas = vec![];
                    for (a, b) in t.iter().zip(&other) {
                        let known = |f: &Rc<Form>| matches!(&**f, Form::AEq(c, d) if c == a && d == b);
                        if a == b {
                            lemmas.push(Lemma::AEqRefl(a.clone()));
                        } else if !facts.iter().any(known) {
                            // The fact has the sides the other way around.
                            let turned = Lemma::AEqTrans(a.clone(), a.clone(), b.clone());
                            lemmas.extend([Lemma::AEqRefl(a.clone()), turned]);
                        }
                    }
                    lemmas.push(Lemma::PermEq(t.clone(), other.clone()));
                    steps.push((t.clone(), other.clone(), lemmas));
                    tables.push(other);
                }
            }
            // Without the last write to a column, if it changes nothing.
            let mut before = t.clone();
            for a in &mut before {
                if let Term::Upd(b, j, w) = &*a
                    && (!self.inside(j, b)? || self.may_equal(w, &sel(b, j))?)
                {
                    *a = (**b).clone();
                }
            }
            if before != t {
                steps.push((t.clone(), before.clone(), same(&t, &before)));
                tables.push(before);
            }
            if let Some((a, i, j)) = self.swapped(&t)? {
                let after: Table = a.iter().map(|a| swap(a, &i, &j)).collect();
                if after != t {
                    steps.push((t.clone(), after.clone(), same(&t, &after)));
                }
                steps.push((after, a.clone(), vec![Lemma::PermSwap(a.clone(), i, j)]));
                tables.push(a);
            }
        }
        let mut seen = HashSet::new();
        tables.retain(|t| seen.insert(t.clone()));
        // Breadth first from `y`: the tables that were reached, the one before each, and the step. Without a way, again with guesses.
        let mut guesses = [true, false].into_iter();
        let (reached, mut n) = loop {
            let mut reached = vec![(y, 0, 0)];
            let mut n = 0;
            while n < reached.len() && reached[n].0 != x {
                self.lp.tick(steps.len())?;
                for (k, (a, b, _)) in steps.iter().enumerate() {
                    for (from, to) in [(a, b), (b, a)] {
                        if from == reached[n].0 && !reached.iter().any(|r| r.0 == to) {
                            reached.push((to, n, k));
                        }
                    }
                }
                n += 1;
            }
            if n < reached.len() {
                break (reached, n);
            }
            let Some(exact) = guesses.next() else { return Ok(vec![]) };
            steps.extend(self.guess(&tables, facts, exact)?);
        };
        let mut way = vec![];
        while n != 0 {
            let (to, before, k) = reached[n];
            way.push((reached[before].0, to, &steps[k]));
            n = before;
        }
        let refl = |a: &Table| same(a, a);
        let trans = |a: &Table, b: &Table, c: &Table| Lemma::PermTrans(a.clone(), b.clone(), c.clone());
        let mut lemmas = vec![];
        if way.is_empty() {
            lemmas.extend(refl(x));
        }
        let last = way.len();
        for (n, (from, to, (a, _, step))) in way.into_iter().rev().enumerate() {
            lemmas.extend(step.iter().cloned());
            // Two steps are joined by the table on the right of both.
            let left = if n == 0 && last > 1 { from } else { to };
            let right = if left == from { to } else { from };
            if a != left {
                lemmas.extend(refl(left));
                lemmas.push(trans(left, left, right));
            }
            if n > 0 {
                lemmas.push(if n + 1 == last { trans(to, from, y) } else { trans(y, from, to) });
            }
        }
        Ok(lemmas)
    }

    /// Steps between two of these tables that need a proof about all elements. A known fact about all elements suggests each one, and
    /// says that those of one array are in another one, at the same index or at one that a third array has. Unless `exact`, a table can
    /// also come from such arrays by writes.
    fn guess(
        &mut self,
        tables: &[Table],
        facts: &[Rc<Form>],
        exact: bool,
    ) -> Res<Vec<(Table, Table, Vec<Lemma>)>> {
        let mut found = vec![];
        for fact in facts {
            if let Form::All(_, _, p) = &**fact {
                sources(p, &mut found);
            }
        }
        let mut seen = HashSet::new();
        found.retain(|f| seen.insert(*f));
        // An array that says where all fields of an element come from goes before one that says it of a single field.
        let mut fields = HashMap::new();
        found.iter().filter_map(|f| f.2).for_each(|p| *fields.entry(p).or_insert(0) += 1);
        found.sort_by_key(|f| Reverse(f.2.map_or(1, |p| fields[p])));
        let (mut steps, mut tried, mut wrong) = (vec![], HashSet::new(), 0);
        let is = |t: &Term, a: &Term| if exact { t == a } else { root(t) == root(a) };
        for (a, b, p) in found {
            let mut fails = false;
            for (x, y) in tables.iter().flat_map(|x| tables.iter().map(move |y| (x, y))) {
                self.lp.tick(x.len())?;
                if x.len() != y.len()
                    || x == y
                    || !x.iter().zip(y).any(|(c, d)| is(c, a) && is(d, b))
                    || !self.may_equal(&len(&x[0]), &len(&y[0]))?
                    || !tried.insert((x, y, p))
                {
                    continue;
                }
                let lemmas = match p {
                    Some(p) => vec![Lemma::PermIndex(x.clone(), y.clone(), p.clone())],
                    None => same(x, y),
                };
                // On this branch, a lemma whose condition doesn't hold is known, and what it is for isn't.
                let known = |p: &Form| self.known[0].contains_key(p);
                let failed = |l| match statement(l) {
                    Some(p @ Form::Imp(..)) if known(&p) => matches!(p, Form::Imp(_, q) if !known(&q)),
                    _ => false,
                };
                if lemmas.iter().any(failed) {
                    fails = true;
                } else {
                    steps.push((x.clone(), y.clone(), lemmas));
                }
            }
            // Not each table, because a struct has one for each part of a write.
            wrong += fails as usize;
            if wrong == MAX_WRONG {
                break;
            }
        }
        Ok(steps)
    }

    /// The table, and `i` and `j`, if the last two writes to each of its columns exchanged the rows `i` and `j`, in the model.
    fn swapped(&mut self, t: &Table) -> Res<Option<(Table, Term, Term)>> {
        let mut rows = None;
        let mut before = vec![];
        for t in t {
            let Term::Upd(b, j, w) = t else { return Ok(None) };
            let Term::Upd(a, i, v) = &**b else { return Ok(None) };
            let (i0, j0) = rows.get_or_insert_with(|| ((**i).clone(), (**j).clone())).clone();
            if !(self.may_equal(i, &i0)?
                && self.may_equal(j, &j0)?
                && self.inside(i, a)?
                && self.inside(j, a)?
                && self.may_equal(v, &sel(a, j))?
                && self.may_equal(w, &sel(a, i))?)
            {
                return Ok(None);
            }
            before.push((**a).clone());
        }
        Ok(rows.map(|(i, j)| (before, i, j)))
    }

    fn may_equal(&mut self, a: &Term, b: &Term) -> Res<bool> {
        Ok(self.compare(a, b)?.is_none_or(|o| o == Ordering::Equal))
    }

    /// Whether the model allows `i` to be a position in `a`.
    fn inside(&mut self, i: &Term, a: &Term) -> Res<bool> {
        let inside = and(le(&Term::Lit(0), i), lt(i, &len(a)));
        Ok(self.eval(&inside)? != Some(false))
    }

    /// Appends instances up to generation `level` that the model doesn't satisfy.
    fn instantiate(&mut self, level: u32) -> Res<bool> {
        let facts: Vec<_> =
            self.facts.iter().map(|f| (Rc::clone(&f.form), f.generation, f.duplicate)).collect();
        let classes = Classes::new(facts.iter().map(|f| &*f.0), !self.keep);
        let indices: Vec<(Term, Term, u32)> = self
            .ground
            .iter()
            .filter_map(|t| match &*t.term {
                Term::Sel(a, i) | Term::Upd(a, i, _) => {
                    Some((classes.of(a).clone(), (**i).clone(), t.generation))
                }
                _ => None,
            })
            .collect();
        let mut added = false;
        for (id, (form, generation, duplicate)) in facts.iter().enumerate() {
            let Form::All(lo, hi, body) = &**form else {
                continue;
            };
            if *duplicate || *generation >= level {
                continue;
            }
            let mut found = vec![];
            triggers(body, 0, &mut found);
            // Reads of the array are a better guide than the ends of the range.
            let reads = found.iter().any(|t| matches!(t, Trigger::Index(..)));
            let end = u32::from(reads);
            let last = bin(Op::Sub, hi.clone(), Term::Lit(1));
            let mut candidates = vec![(lo.clone(), end), (last, end)];
            for trigger in &found {
                match trigger {
                    Trigger::Value(t) => candidates.push((t.clone(), end)),
                    Trigger::Index(a, offset) => {
                        let a = classes.of(a);
                        let same = indices.iter().filter(|(b, _, g)| a == b && *g < level);
                        candidates.extend(same.map(|(_, i, g)| (offset.solve(i), *g)));
                    }
                }
            }
            // Without reads, finally try every index, if the model says that there are few.
            if !reads
                && let (Some(from), Some(to)) = (self.value(lo)?, self.value(hi)?)
                && let Some(width) = to.floor().checked_sub(from.floor())
                && width <= SMALL_RANGE
            {
                candidates.extend((0..width).map(|k| (Term::Lit(from.floor() + k), LATE)));
            }
            let mut seen = BTreeSet::new();
            for (t, g) in candidates {
                let mut e = Lin::default();
                if g < level && e.add(&t, 1).is_some() && seen.insert((self.sum(&e), e.c)) {
                    let form = instance(form, &t);
                    added |= self.propose(Rule::Inst(id as u32, t), form, g.max(*generation) + 1)?;
                }
            }
        }
        Ok(added)
    }
}

/// Splits off one `not`: 1 and the formula under it, or 0 and the formula.
fn signed(p: &Form) -> (usize, &Form) {
    match p {
        Form::Not(p) => (1, p),
        p => (0, p),
    }
}

fn division(a: &Term, d: &Term) -> Lemma {
    match d {
        Term::Lit(d) if *d > 0 => Lemma::Div(a.clone(), *d),
        _ => Lemma::DivVar(a.clone(), d.clone()),
    }
}

fn aeq_refl(p: &Form) -> Lemma {
    match p {
        Form::AEq(a, _) => Lemma::AEqRefl(a.clone()),
        _ => Lemma::AEqRefl(Term::Lit(0)),
    }
}

/// The sum of the terms times their coefficients, plus `c`.
fn linear_term(sum: impl Iterator<Item = (Term, Int)>, c: Int) -> Term {
    let scaled = |(t, k)| {
        if k == 1 { t } else { bin(Op::Mul, Term::Lit(k), t) }
    };
    let constant = (c != 0).then_some(Term::Lit(c));
    sum.map(scaled).chain(constant).reduce(|a, b| bin(Op::Add, a, b)).unwrap_or(Term::Lit(0))
}

fn plus(t: &Term, k: Int) -> Term {
    bin(Op::Add, t.clone(), Term::Lit(k))
}

/// Every way to split one factor off a product: the rest and the factor. None if there are many factors.
fn splits(t: &Term) -> Vec<(Term, Term)> {
    fn factors(t: &Term, out: &mut Vec<Term>) {
        if let Term::Bin(Op::Mul, a, b) = t {
            factors(a, out);
            factors(b, out);
        } else {
            out.push(t.clone());
        }
    }
    let mut all = vec![];
    factors(t, &mut all);
    let mut found = vec![];
    for (n, v) in all.iter().enumerate() {
        if (2..=MAX_FACTORS).contains(&all.len()) && !all[..n].contains(v) {
            found.push((product(&[&all[..n], &all[n + 1..]].concat()), v.clone()));
        }
    }
    found
}

// ---- Instances ----

/// The index `k + rest`, or `rest - k` if `minus`, where `k` is the bound variable.
#[derive(PartialEq)]
struct Offset {
    minus: bool,
    rest: Option<Term>,
}

impl Offset {
    /// The `k` for which the index is `i`.
    fn solve(&self, i: &Term) -> Term {
        match (&self.rest, self.minus) {
            (None, false) => i.clone(),
            (Some(r), false) => bin(Op::Sub, i.clone(), r.clone()),
            (r, true) => bin(Op::Sub, r.clone().unwrap_or(Term::Lit(0)), i.clone()),
        }
    }

    /// Reads a linear expression in `(bvar d)` without other bound variables.
    fn read(e: &Lin, d: u32) -> Option<Offset> {
        let bound = Term::BVar(d);
        let minus = match e.atoms.get(&Atom::Term(&bound))? {
            1 => false,
            -1 => true,
            _ => return None,
        };
        let mut rest = vec![];
        for (atom, k) in &e.atoms {
            match atom {
                Atom::Term(t) if **t == bound => {}
                _ if atom.has_bvar() => return None,
                _ => rest.push((atom.term(), *k)),
            }
        }
        let rest = (!rest.is_empty() || e.c != 0).then(|| linear_term(rest.into_iter(), e.c));
        Some(Offset { minus, rest })
    }
}

/// Lemmas for `(perm a b)`, if each column of `a` has the elements of the same one of `b`.
fn same(a: &Table, b: &Table) -> Vec<Lemma> {
    let columns = a
        .iter()
        .zip(b)
        .map(|(a, b)| if a == b { Lemma::AEqRefl(a.clone()) } else { Lemma::AEqExt(a.clone(), b.clone()) });
    columns.chain([Lemma::PermEq(a.clone(), b.clone())]).collect()
}

/// `(a, b, p)` for `a[i] == b[p[i]]` in the body of a `forall` with the index `i`, and `(a, b, None)` for `a[i] == b[i]`.
fn sources<'a>(p: &'a Form, out: &mut Vec<(&'a Term, &'a Term, Option<&'a Term>)>) {
    match p {
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => {
            sources(p, out);
            sources(q, out);
        }
        Form::Cmp(Cmp::Eq, Term::Sel(a, i), Term::Sel(b, j))
            if !has_bvar(a) && !has_bvar(b) && root(a) != root(b) =>
        {
            let index = Term::BVar(0);
            match (&**i, &**j) {
                (i, j) if *i == index && *j == index => out.push((a, b, None)),
                (i, Term::Sel(p, k)) if *i == index && **k == index && !has_bvar(p) => {
                    out.push((a, b, Some(p)))
                }
                (Term::Sel(p, k), j) if *j == index && **k == index && !has_bvar(p) => {
                    out.push((b, a, Some(p)))
                }
                _ => {}
            }
        }
        _ => {}
    }
}

enum Trigger {
    /// Interesting for any index at which the array is read.
    Index(Term, Offset),
    /// Where a comparison in the body changes.
    Value(Term),
}

fn triggers(p: &Form, d: u32, out: &mut Vec<Trigger>) {
    match p {
        Form::Not(p) => triggers(p, d, out),
        Form::And(p, q) | Form::Or(p, q) | Form::Imp(p, q) => {
            triggers(p, d, out);
            triggers(q, d, out);
        }
        Form::All(lo, hi, p) => {
            index_triggers(lo, d, out);
            index_triggers(hi, d, out);
            triggers(p, d + 1, out);
        }
        Form::Lit(_) => {}
        Form::HasTy(t, _) => index_triggers(t, d, out),
        Form::Perm(a, b) => a.iter().chain(b).for_each(|a| index_triggers(a, d, out)),
        Form::Cmp(_, a, b) | Form::AEq(a, b) => {
            index_triggers(a, d, out);
            index_triggers(b, d, out);
            let mut e = Lin::default();
            if e.add(a, 1).and_then(|()| e.add(b, -1)).is_some()
                && let Some(offset) = Offset::read(&e, d)
            {
                let zero = offset.solve(&Term::Lit(0));
                out.push(Trigger::Value(bin(Op::Add, zero.clone(), Term::Lit(1))));
                out.push(Trigger::Value(bin(Op::Sub, zero.clone(), Term::Lit(1))));
                out.push(Trigger::Value(zero));
            }
        }
    }
}

fn index_triggers(t: &Term, d: u32, out: &mut Vec<Trigger>) {
    if let Term::Sel(a, i) = t
        && !has_bvar(a)
    {
        let mut e = Lin::default();
        if e.add(i, 1).is_some()
            && let Some(offset) = Offset::read(&e, d)
            && !out.iter().any(|t| matches!(t, Trigger::Index(b, o) if *b == **a && *o == offset))
        {
            out.push(Trigger::Index((**a).clone(), offset));
        }
    }
    subterms(t, &mut |s| index_triggers(s, d, out));
}

/// Arrays that may have elements in common: `upd` keeps the class, and `aeq` joins two.
struct Classes<'a>(Vec<Vec<&'a Term>>);

fn root(mut a: &Term) -> &Term {
    while let Term::Upd(b, ..) = a {
        a = b;
    }
    a
}

impl<'a> Classes<'a> {
    /// With `links`, arrays that a fact about all elements says to be equal are joined too.
    fn new(facts: impl Iterator<Item = &'a Form>, links: bool) -> Self {
        let mut classes: Vec<Vec<&Term>> = vec![];
        for fact in facts {
            let same = match fact {
                Form::AEq(a, b) => Some((a, b)),
                // `forall k in x..y: a[k] == b[k]`
                Form::All(_, _, p) if links => match &**p {
                    Form::Cmp(Cmp::Eq, Term::Sel(a, i), Term::Sel(b, j)) if i == j => Some((&**a, &**b)),
                    _ => None,
                },
                _ => None,
            };
            if let Some((a, b)) = same {
                let pair = [root(a), root(b)];
                let (joined, mut rest): (Vec<_>, Vec<_>) =
                    classes.into_iter().partition(|c| c.iter().any(|t| pair.contains(t)));
                rest.push(joined.into_iter().flatten().chain(pair).collect());
                classes = rest;
            }
        }
        Classes(classes)
    }

    fn of<'b>(&'b self, a: &'b Term) -> &'b Term {
        let a = root(a);
        self.0.iter().find(|c| c.contains(&a)).map_or(a, |c| c[0])
    }
}

// ---- Certificates ----

/// Numbers facts and skolem variables as the checker will, now that unused steps are gone.
struct Emit {
    /// New position of each fact on the current path.
    facts: Vec<u32>,
    vars: BTreeMap<Var, Var>,
}

impl Emit {
    fn cert(&mut self, mut node: Node, mut n: u32, mut fresh: u64) -> Cert {
        let mut path = vec![];
        let mut cert = loop {
            match node {
                Node::Lin(sum) => {
                    break Cert::Lin(sum.iter().map(|(i, k)| (self.facts[*i as usize], *k)).collect());
                }
                Node::Contra(i, j) => {
                    break Cert::Contra(self.facts[i as usize], self.facts[j as usize]);
                }
                Node::Step { rule, at, n: new, next } => {
                    let rule = self.rename(rule, fresh);
                    if let Rule::Skolem(..) = rule {
                        fresh += 1;
                    }
                    for i in 0..new {
                        self.place(at + i, n + i);
                    }
                    n += new;
                    path.push((rule, None));
                    node = *next;
                }
                Node::Branch { rule, at, sides } => {
                    let rule = self.rename(rule, fresh);
                    self.place(at, n);
                    n += 1;
                    let [first, second] = *sides;
                    path.push((rule, Some(self.cert(first, n, fresh))));
                    node = second;
                }
            }
        };
        for (rule, first) in path.into_iter().rev() {
            let next = Box::new(cert);
            cert = match (rule, first) {
                (Rule::Cases(i), Some(first)) => Cert::Cases(i, Box::new(first), next),
                (Rule::Split(p), Some(first)) => Cert::Split(p, Box::new(first), next),
                (Rule::Expand(i) | Rule::Cases(i), _) => Cert::Expand(i, next),
                (Rule::Skolem(i, _), _) => Cert::Skolem(i, next),
                (Rule::Inst(i, t), _) => Cert::Inst(i, t, next),
                (Rule::Elem(i, t), _) => Cert::Elem(i, t, next),
                (Rule::Lem(l), _) => Cert::Lem(l, next),
                (Rule::Split(_), None) => *next,
            };
        }
        cert
    }

    fn place(&mut self, old: u32, new: u32) {
        let old = old as usize;
        if self.facts.len() <= old {
            self.facts.resize(old + 1, 0);
        }
        self.facts[old] = new;
    }

    fn rename(&mut self, rule: Rule, fresh: u64) -> Rule {
        let fact = |i: u32| self.facts[i as usize];
        let term = |t: &Term| rename_term(t, &self.vars);
        let table = |a: Table| -> Table { a.iter().map(term).collect() };
        match rule {
            Rule::Expand(i) => Rule::Expand(fact(i)),
            Rule::Cases(i) => Rule::Cases(fact(i)),
            Rule::Skolem(i, y) => {
                let i = fact(i);
                // Fits, because it is at most `y`.
                self.vars.insert(y, fresh as Var);
                Rule::Skolem(i, fresh as Var)
            }
            Rule::Inst(i, t) => Rule::Inst(fact(i), term(&t)),
            Rule::Elem(i, t) => Rule::Elem(fact(i), term(&t)),
            Rule::Split(p) => Rule::Split(rename_form(&p, &self.vars)),
            Rule::Lem(l) => Rule::Lem(match l {
                Lemma::SelUpd(a, i, v, j) => Lemma::SelUpd(term(&a), term(&i), term(&v), term(&j)),
                Lemma::Div(a, d) => Lemma::Div(term(&a), d),
                Lemma::CongSel(a, i, j) => Lemma::CongSel(term(&a), term(&i), term(&j)),
                Lemma::CongArr(a, b, i) => Lemma::CongArr(term(&a), term(&b), term(&i)),
                Lemma::MulMono(a, b, c) => Lemma::MulMono(term(&a), term(&b), term(&c)),
                Lemma::MulCong(a, b, c) => Lemma::MulCong(term(&a), term(&b), term(&c)),
                Lemma::AEqRefl(a) => Lemma::AEqRefl(term(&a)),
                Lemma::DivVar(a, d) => Lemma::DivVar(term(&a), term(&d)),
                Lemma::SelOut(a, i) => Lemma::SelOut(term(&a), term(&i)),
                Lemma::AEqTrans(a, b, c) => Lemma::AEqTrans(term(&a), term(&b), term(&c)),
                Lemma::AEqExt(a, b) => Lemma::AEqExt(term(&a), term(&b)),
                Lemma::PermEq(a, b) => Lemma::PermEq(table(a), table(b)),
                Lemma::PermTrans(a, b, c) => Lemma::PermTrans(table(a), table(b), table(c)),
                Lemma::PermLen(a, b) => Lemma::PermLen(table(a), table(b)),
                Lemma::PermSwap(a, i, j) => Lemma::PermSwap(table(a), term(&i), term(&j)),
                Lemma::PermIndex(a, b, p) => Lemma::PermIndex(table(a), table(b), term(&p)),
            }),
        }
    }
}

fn rename_form(p: &Form, vars: &BTreeMap<Var, Var>) -> Form {
    let term = |t: &Term| rename_term(t, vars);
    let sub = |p: &Form| Box::new(rename_form(p, vars));
    match p {
        Form::Lit(_) => p.clone(),
        Form::Cmp(c, a, b) => Form::Cmp(*c, term(a), term(b)),
        Form::AEq(a, b) => Form::AEq(term(a), term(b)),
        Form::Perm(a, b) => Form::Perm(a.iter().map(term).collect(), b.iter().map(term).collect()),
        Form::HasTy(t, ty) => Form::HasTy(term(t), *ty),
        Form::Not(p) => Form::Not(sub(p)),
        Form::And(p, q) => Form::And(sub(p), sub(q)),
        Form::Or(p, q) => Form::Or(sub(p), sub(q)),
        Form::Imp(p, q) => Form::Imp(sub(p), sub(q)),
        Form::All(lo, hi, p) => Form::All(term(lo), term(hi), sub(p)),
    }
}

fn rename_term(t: &Term, vars: &BTreeMap<Var, Var>) -> Term {
    let sub = |s: &Term| Box::new(rename_term(s, vars));
    match t {
        Term::Var(x) => Term::Var(*vars.get(x).unwrap_or(x)),
        Term::Lit(_) | Term::BVar(_) => t.clone(),
        Term::Bin(op, a, b) => Term::Bin(*op, sub(a), sub(b)),
        Term::Len(a) => Term::Len(sub(a)),
        Term::Sel(a, i) => Term::Sel(sub(a), sub(i)),
        Term::Upd(a, i, v) => Term::Upd(sub(a), sub(i), sub(v)),
    }
}
