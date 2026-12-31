//! Random well-typed programs, for comparing the interpreter with the Lean semantics.
//!
//! They favour what is easy to lower wrongly: operands that fault next to calls, `if` blocks and `&mut` arguments that
//! change variables which were already read, and assignments that read what they overwrite.
//! Arrays are tiny or too large to exist. In between, Lean would spend too long on the contracts.
//! Contracts are only there to be evaluated. They are often false.

use crate::interp::Value;
use crate::types::{INTS, Ty};
use std::sync::Arc;

const U64: Ty = Ty::Int(0, u64::MAX as i128);

/// Used by contracts, if an `[i64]` is in scope. The bound variable has to survive expansion.
const PRELUDE: &str = "spec fn below(a: [i64], n: i64) -> bool { forall q in 0..a.len(): a[q] < n + q }
spec fn pick(c: bool, x: i64, y: i64) -> i64 { if c { x } else { y - 1 } }
";

/// The source, and calls to its functions with arguments of the right types, those for `&mut` parameters last.
pub fn generate(seed: u64) -> (String, Vec<(String, Vec<Value>)>) {
    let mut g = Gen { state: seed, ..Gen::default() };
    let mut src = String::from(PRELUDE);
    for _ in 0..g.below(5) {
        if g.chance(50) {
            let e = g.enums.len();
            let mut variants: Vec<Vec<Ty>> = vec![];
            // An array can hold it.
            let flat = g.chance(50);
            for _ in 0..1 + g.below(7) {
                // Many fields have simple types, so that the enum doesn't get too large.
                let n = g.below(5);
                let depth = (n < 3) as usize;
                // Fields of the same type can be mixed up. It takes three to see in which direction.
                let ty = |g: &mut Gen| if flat { g.flat_ty(depth) } else { g.ty(depth) };
                let same = if g.chance(50) { Some(ty(&mut g)) } else { None };
                variants.push((0..n).map(|_| same.clone().unwrap_or_else(|| ty(&mut g))).collect());
            }
            let all: Vec<_> = variants.iter().enumerate().collect();
            let text = g.list(&all, |g, (i, tys)| {
                if tys.is_empty() {
                    format!("A{i}")
                } else {
                    format!("A{i}({})", g.list(tys, |_, t| show(t)))
                }
            });
            src += &format!("enum E{e} {{ {text} }}\n");
            g.enums.push(variants);
            continue;
        }
        let s = g.structs.len();
        let mut fields: Vec<(String, Ty)> = vec![];
        // An array can hold these.
        let flat = g.chance(50);
        for i in 0..1 + g.below(3) {
            // Fields of the same type can be swapped.
            let ty = match &fields[..] {
                [first, ..] if i > 0 && g.chance(60) => first.1.clone(),
                _ if flat => g.flat_ty(1),
                _ => g.ty(2),
            };
            fields.push((format!("m{i}"), ty));
        }
        let text = g.list(&fields, |_, (name, ty)| format!("{name}: {}", show(ty)));
        src += &format!("struct S{s} {{ {text} }}\n");
        g.structs.push(fields);
    }
    for e in 0..g.enums.len() {
        let var = |name: &str, ty| Var { name: name.into(), ty, mutable: false };
        let vars = [var("e", Ty::Enum(e)), var("n", INTS[3].1.clone())];
        src += &format!("spec fn weigh{e}(e: E{e}, n: i64) -> i64 {{ {} }}\n", g.choice(&vars, 1, Gen::term));
    }
    g.specs_ready = true;
    let mut calls = vec![];
    for f in 0..2 + g.below(3) {
        src += &g.function(f);
        for _ in 0..3 {
            let mut params = g.fns[f].0.clone();
            params.sort_by_key(|p| p.0);
            let params: Vec<Ty> = params.into_iter().map(|p| p.1).collect();
            let mut args: Vec<Value> = params.iter().map(|t| g.value(t)).collect();
            for i in 1..args.len() {
                // Otherwise `permutation` would hardly ever hold for different arrays.
                if params[i] == params[i - 1]
                    && let Value::Arr(vs) = &args[i - 1]
                    && g.chance(60)
                {
                    args[i] = Value::Arr(Arc::new(vs.iter().rev().cloned().collect()));
                }
            }
            calls.push((format!("f{f}"), args));
        }
    }
    (src, calls)
}

#[derive(Clone)]
struct Var {
    name: String,
    ty: Ty,
    mutable: bool,
}

#[derive(Default)]
struct Gen {
    state: u64,
    structs: Vec<Vec<(String, Ty)>>,
    /// The fields of the variants of each.
    enums: Vec<Vec<Vec<Ty>>>,
    /// Parameters and result of the functions so far. The flag is `&mut`.
    fns: Vec<(Vec<(bool, Ty)>, Ty)>,
    vars: Vec<Var>,
    /// Places that the code around is about to change. They are used more often.
    hot: Vec<String>,
    ret: Option<Ty>,
    names: usize,
    /// Expressions left before only leaves are used.
    budget: usize,
    no_call: bool,
    /// Whether the `weigh` functions exist.
    specs_ready: bool,
    /// What makes the indices in the terms of the current comparison stay inside of their arrays.
    guards: Vec<String>,
    /// In a loop condition, which has to be a pure expression.
    pure: bool,
}

fn is_scalar(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int(..))
}

/// Whether this is an array of structs, enums or tuples.
fn holds_rows(array: &Var) -> bool {
    matches!(&array.ty, Ty::Arr(elem) if !is_scalar(elem))
}

fn show(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "bool".into(),
        Ty::Arr(elem) => format!("[{}]", show(elem)),
        Ty::Struct(s) => format!("S{s}"),
        Ty::Enum(e) => format!("E{e}"),
        Ty::Tuple(tys) => format!("({})", tys.iter().map(show).collect::<Vec<_>>().join(", ")),
        ty => INTS.iter().find(|i| i.1 == *ty).expect("an integer type").0.into(),
    }
}

/// Whether neither place is a part of the other.
fn apart(a: &str, b: &str) -> bool {
    let (a, b) = (format!("{a}."), format!("{b}."));
    !a.starts_with(&b) && !b.starts_with(&a)
}

impl Gen {
    /// SplitMix64.
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.state ^ (self.state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn pick<T: Clone>(&mut self, items: &[T]) -> Option<T> {
        (!items.is_empty()).then(|| items[self.below(items.len())].clone())
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in 1..items.len() {
            items.swap(i, self.below(i + 1));
        }
    }

    fn list<T>(&mut self, items: &[T], mut show: impl FnMut(&mut Self, &T) -> String) -> String {
        items.iter().map(|i| show(self, i)).collect::<Vec<_>>().join(", ")
    }

    // Types and values

    fn int_ty(&mut self) -> Ty {
        INTS[self.below(8)].1.clone()
    }

    fn scalar_ty(&mut self) -> Ty {
        if self.chance(25) { Ty::Bool } else { self.int_ty() }
    }

    fn ty(&mut self, depth: usize) -> Ty {
        match self.below(10) {
            0 | 1 => Ty::Arr(Ty::Int(i64::MIN.into(), i64::MAX.into()).into()),
            2 if self.chance(50) => Ty::Arr(self.scalar_ty().into()),
            2 => Ty::Arr(self.row_ty().into()),
            3 | 4 if depth > 0 && !self.structs.is_empty() => Ty::Struct(self.below(self.structs.len())),
            6 if depth > 0 && !self.enums.is_empty() => Ty::Enum(self.below(self.enums.len())),
            5 if depth > 0 => Ty::Tuple((0..2 + self.below(2)).map(|_| self.ty(depth - 1)).collect()),
            _ => self.scalar_ty(),
        }
    }

    /// A type without arrays in it.
    fn flat_ty(&mut self, depth: usize) -> Ty {
        if depth == 0 || self.chance(60) { self.scalar_ty() } else { self.row_ty() }
    }

    /// A struct, enum or tuple that an array can hold.
    fn row_ty(&mut self) -> Ty {
        let named = (0..self.structs.len()).map(Ty::Struct).chain((0..self.enums.len()).map(Ty::Enum));
        let named: Vec<Ty> = named.filter(|t| self.is_flat(t) && self.has_scalar(t)).collect();
        match self.pick(&named) {
            Some(ty) if self.chance(80) => ty,
            _ => Ty::Tuple((0..2 + self.below(2)).map(|_| self.scalar_ty()).collect()),
        }
    }

    fn is_flat(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Arr(_) => false,
            Ty::Enum(e) => self.enums[*e].iter().flatten().all(|t| self.is_flat(t)),
            ty => self.components(ty).iter().all(|c| self.is_flat(&c.1)),
        }
    }

    /// An enum with one variant and no fields has none.
    fn has_scalar(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Enum(e) => {
                let variants = &self.enums[*e];
                variants.len() > 1 || variants[0].iter().any(|t| self.has_scalar(t))
            }
            ty => is_scalar(ty) || self.components(ty).iter().any(|c| self.has_scalar(&c.1)),
        }
    }

    /// An array, and an element of it or a part of one, for which `ok` is true. The name of the part goes on after the array and
    /// the index. Nothing in it is mutable if the array isn't.
    fn part(&mut self, ok: impl Fn(&Var, &Var) -> bool) -> Option<(Var, Var)> {
        let mut all = vec![];
        for array in self.paths() {
            if let Ty::Arr(elem) = &array.ty {
                let mut parts = vec![];
                let whole = Var { name: String::new(), ty: (**elem).clone(), mutable: array.mutable };
                self.paths_in(&whole, &mut parts);
                // It has nothing to store.
                parts.iter_mut().for_each(|part| part.mutable &= self.has_scalar(&part.ty));
                parts.retain(|part| ok(&array, part));
                all.extend(parts.into_iter().map(|part| (array.clone(), part)));
            }
        }
        let is_hot = |a: &Var| self.hot.iter().any(|h| !apart(h, &a.name));
        let hot: Vec<(Var, Var)> = all.iter().filter(|p| is_hot(&p.0)).cloned().collect();
        if !hot.is_empty() && self.chance(50) { self.pick(&hot) } else { self.pick(&all) }
    }

    fn components(&self, ty: &Ty) -> Vec<(String, Ty)> {
        match ty {
            Ty::Struct(s) => self.structs[*s].clone(),
            Ty::Tuple(tys) => tys.iter().enumerate().map(|(i, t)| (i.to_string(), t.clone())).collect(),
            _ => vec![],
        }
    }

    fn number(&mut self, lo: i128, hi: i128) -> i128 {
        let n = match self.below(20) {
            0 => lo,
            1 => hi,
            2 => lo + 1,
            3 => hi - 1,
            4 | 5 => -1,
            _ => self.below(5) as i128,
        };
        if (lo..=hi).contains(&n) { n } else { 1 }
    }

    fn value(&mut self, ty: &Ty) -> Value {
        match ty {
            Ty::Int(lo, hi) => Value::Int(self.number(*lo, *hi)),
            Ty::Arr(elem) => {
                let len = self.below(6);
                Value::Arr(Arc::new((0..len).map(|_| self.value(elem)).collect()))
            }
            Ty::Struct(_) | Ty::Tuple(_) => {
                Value::Tuple(self.components(ty).iter().map(|c| self.value(&c.1)).collect())
            }
            Ty::Enum(e) => {
                let i = self.below(self.enums[*e].len());
                let tys = self.enums[*e][i].clone();
                Value::Variant(i, format!("E{e}::A{i}"), tys.iter().map(|t| self.value(t)).collect())
            }
            _ => Value::Bool(self.chance(50)),
        }
    }

    // Expressions

    /// `v` and every field inside it, with whether it can be assigned.
    fn paths_in(&self, v: &Var, out: &mut Vec<Var>) {
        out.push(v.clone());
        for (field, ty) in self.components(&v.ty) {
            let mutable = v.mutable && matches!(v.ty, Ty::Struct(_));
            self.paths_in(&Var { name: format!("{}.{field}", v.name), ty, mutable }, out);
        }
    }

    fn paths(&self) -> Vec<Var> {
        let mut out = vec![];
        for (i, v) in self.vars.iter().enumerate() {
            if self.vars[i + 1..].iter().all(|w| w.name != v.name) {
                self.paths_in(v, &mut out);
            }
        }
        out
    }

    fn path(&mut self, ok: impl Fn(&Var) -> bool) -> Option<Var> {
        let paths: Vec<Var> = self.paths().into_iter().filter(ok).collect();
        let hot = |p: &&Var| self.hot.iter().any(|h| !apart(h, &p.name));
        let hot: Vec<Var> = paths.iter().filter(hot).cloned().collect();
        if !hot.is_empty() && self.chance(50) { self.pick(&hot) } else { self.pick(&paths) }
    }

    fn call(&mut self, want: &Ty) -> Option<String> {
        if self.no_call || self.pure {
            return None;
        }
        let fns: Vec<usize> = (0..self.fns.len()).filter(|f| *want == self.fns[*f].1).collect();
        let f = self.pick(&fns)?;
        self.call_of(f)
    }

    /// `None` if there is no place for a `&mut` parameter.
    fn call_of(&mut self, f: usize) -> Option<String> {
        let (params, ret) = self.fns[f].clone();
        // An index follows if there is a second name, and then this part of the element.
        let mut places: Vec<(String, Option<String>)> = vec![];
        // A place with the type of the result.
        let mut like = None;
        for (_, ty) in params.iter().filter(|p| p.0) {
            let free = |p: &Var| p.mutable && places.iter().all(|q| apart(&q.0, &p.name));
            let another = |p: &Var| places.iter().any(|q| q.0 == p.name && q.1.is_some());
            let fits = |part: &Var| part.mutable && part.ty == *ty;
            let element = match self.part(|a, part| another(a) && fits(part)) {
                Some(p) if self.chance(60) => Some(p),
                _ if self.chance(60) => self.part(|a, part| (free(a) || another(a)) && fits(part)),
                _ => None,
            };
            if let Some((array, part)) = element {
                places.push((array.name, Some(part.name)));
                continue;
            }
            let p = self.path(|p| p.ty == *ty && free(p))?;
            if *ty == ret {
                like = Some(p.name.clone());
            }
            places.push((p.name, None));
        }
        let hot = places.iter().map(|p| p.0.clone()).collect();
        let outer = std::mem::replace(&mut self.hot, hot);
        let mut places = places.into_iter();
        // Arrays, indices and parts of the elements so far.
        let mut taken: Vec<(String, String, String)> = vec![];
        let args = self.list(&params, |g, (by_ref, t)| {
            if *by_ref {
                let (place, element) = places.next().expect("one for each");
                let Some(part) = element else {
                    return format!("&mut {place}");
                };
                let before = taken.iter().find(|t| t.0 == place).map(|t| t.1.clone());
                let index = before.filter(|_| g.chance(30)).unwrap_or_else(|| g.index());
                // The same literal twice is an error, unless the parts are apart.
                let twice = taken.iter().any(|t| t.0 == place && t.1 == index && !apart(&t.2, &part));
                let cast = if index.parse::<u8>().is_ok() && twice { " as u8" } else { "" };
                let text = format!("&mut {place}[{index}{cast}]{part}");
                taken.push((place, index, part));
                return text;
            }
            // Another call, which often changes the same places.
            g.budget = g.budget.saturating_sub(1);
            let inner = if g.budget > 0 && g.chance(40) { g.call(t) } else { None };
            inner.unwrap_or_else(|| g.expr(t))
        });
        self.hot = outer;
        Some(match like {
            // The left side is read before the call changes it.
            Some(p) if matches!(ret, Ty::Int(..)) && self.chance(30) => format!("({p} - f{f}({args}))"),
            _ => format!("f{f}({args})"),
        })
    }

    /// A call as a statement, after new variables for `&mut` parameters, at least for those that have no place yet.
    fn call_stmt(&mut self) -> String {
        if self.fns.is_empty() || self.no_call || self.pure {
            return String::new();
        }
        let f = self.below(self.fns.len());
        let mut text = String::new();
        for (_, ty) in self.fns[f].0.clone().into_iter().filter(|p| p.0) {
            if matches!(ty, Ty::Int(..) | Ty::Bool) && self.chance(40) {
                // For elements, of which the literals among the indices exist.
                let (items, name) = (self.list(&[(); 3], |g, _| g.rigid(&ty)), self.fresh());
                let ty = Ty::Arr(ty.into());
                text += &format!("let mut {name}: {} = [{items}];\n", show(&ty));
                self.vars.push(Var { name, ty, mutable: true });
                continue;
            }
            // Often a field.
            let around: Vec<Ty> = (0..self.structs.len())
                .filter(|s| self.structs[*s].iter().any(|field| field.1 == ty))
                .map(Ty::Struct)
                .collect();
            let around = if self.chance(60) { self.pick(&around) } else { None };
            let elem = around.clone().unwrap_or(ty.clone());
            if self.is_flat(&elem) && !is_scalar(&elem) && self.has_scalar(&ty) && self.chance(60) {
                let (items, name) = (self.list(&[(); 3], |g, _| g.rigid(&elem)), self.fresh());
                let ty = Ty::Arr(elem.into());
                text += &format!("let mut {name}: {} = [{items}];\n", show(&ty));
                self.vars.push(Var { name, ty, mutable: true });
            } else if self.chance(20) || self.path(|p| p.mutable && p.ty == ty).is_none() {
                let ty = around.unwrap_or(ty);
                let (init, name) = (self.expr(&ty), self.fresh());
                text += &format!("let mut {name}: {} = {init};\n", show(&ty));
                self.vars.push(Var { name, ty, mutable: true });
            }
        }
        text + &self.call_of(f).map_or(String::new(), |call| call + ";\n")
    }

    fn if_expr(&mut self, value: impl Fn(&mut Self) -> String) -> String {
        let cond = self.expr(&Ty::Bool);
        let (then, other) = (self.block(1, &value), self.block(1, &value));
        format!("(if {cond} {then} else {other})")
    }

    /// A `match` on `of`, of the type `E{e}`, in which `body` makes what follows each `=>`. It gets the variables of
    /// the pattern.
    fn arms(
        &mut self,
        of: &str,
        e: usize,
        spec: bool,
        mut body: impl FnMut(&mut Self, Vec<Var>) -> String,
    ) -> String {
        let mut left: Vec<usize> = (0..self.enums[e].len()).collect();
        let mut text = format!("match {of} {{");
        while !left.is_empty() {
            if self.chance(25) {
                return format!("{text} _ => {} }}", body(self, vec![]));
            }
            let i = left.swap_remove(self.below(left.len()));
            let mut vars = vec![];
            let names = self.list(&self.enums[e][i].clone(), |g, ty| {
                if g.chance(15) {
                    return "_".into();
                }
                g.names += 1;
                let name = format!("x{}", g.names);
                let mutable = !spec && g.chance(40);
                vars.push(Var { name: name.clone(), ty: ty.clone(), mutable });
                format!("{}{name}", if mutable { "mut " } else { "" })
            });
            let names = if self.enums[e][i].is_empty() { names } else { format!("({names})") };
            text += &format!(" E{e}::A{i}{names} => {}", body(self, vars));
        }
        text + " }"
    }

    /// With a block for every arm that has up to `stmts` statements.
    fn match_expr(&mut self, stmts: usize, value: impl Fn(&mut Self) -> String) -> Option<String> {
        if self.enums.is_empty() {
            return None;
        }
        let e = self.below(self.enums.len());
        let of = self.expr(&Ty::Enum(e));
        Some(self.arms(&of, e, false, |g, vars| {
            let visible = g.vars.len();
            g.vars.extend(vars);
            let block = g.block(stmts, &value);
            g.vars.truncate(visible);
            block
        }))
    }

    /// A `match` in a specification, or a condition.
    fn choice(
        &mut self,
        vars: &[Var],
        depth: usize,
        value: fn(&mut Self, &[Var], usize) -> String,
    ) -> String {
        let enums: Vec<_> = vars.iter().filter(|p| matches!(p.ty, Ty::Enum(_))).collect();
        if let Some(v) = self.pick(&enums)
            && let Ty::Enum(e) = v.ty
            && self.chance(70)
        {
            let guards = self.guards.len();
            let text =
                self.arms(&v.name, e, true, |g, new| format!("{},", value(g, &[vars, &new].concat(), depth)));
            // They may use variables of the arms.
            self.guards.truncate(guards);
            return format!("({text})");
        }
        let c = self.formula(vars, depth);
        format!("(if {c} {{ {} }} else {{ {} }})", value(self, vars, depth), value(self, vars, depth))
    }

    fn index(&mut self) -> String {
        if self.chance(70) {
            return self.below(3).to_string();
        }
        let ty = self.int_ty();
        self.rigid(&ty)
    }

    /// A new array, which has its type without help from the context.
    fn array(&mut self, elem: &Ty) -> String {
        self.budget = self.budget.saturating_sub(1);
        // Two faults show which part is evaluated first.
        let faults = self.chance(5);
        let first = if faults { self.fault(elem) } else { self.rigid(elem) };
        if self.chance(if is_scalar(elem) { 50 } else { 30 }) {
            let rest: String = (0..self.below(4)).map(|_| format!(", {}", self.expr(elem))).collect();
            return format!("[{first}{rest}]");
        }
        let len = match self.below(40) {
            0 => "-1".into(),
            1 => "100001".into(),
            2 => "9223372036854775807".into(),
            3..=6 => {
                let ty = self.int_ty();
                format!("{} % 4", self.rigid(&ty))
            }
            7..=12 if self.budget > 0 => self.if_expr(|g| g.below(4).to_string()),
            _ if faults => self.fault(&U64),
            _ => self.below(6).to_string(),
        };
        format!("[{first}; {len}]")
    }

    /// An expression of type `ty`, where the context asks for `ty`.
    fn expr(&mut self, ty: &Ty) -> String {
        self.budget = self.budget.saturating_sub(1);
        if self.budget == 0 || self.chance(25) {
            return self.leaf(ty);
        }
        match self.below(10) {
            0 | 1 => {
                if let Some(call) = self.call(ty) {
                    return call;
                }
            }
            2 | 3 if !self.pure => return self.if_expr(|g| g.expr(ty)),
            7 if !self.pure => {
                if let Some(text) = self.match_expr(1, |g| g.expr(ty)) {
                    return format!("({text})");
                }
            }
            4 | 5 if !self.pure && self.chance(40) => {
                // An element is dropped, but not its index check.
                if let Some((a, part)) = self.part(|a, p| holds_rows(a) && p.ty == *ty)
                    && let Some((b, other)) = self.part(|a, _| holds_rows(a))
                {
                    let value = format!("{}[{}]", a.name, self.index());
                    let other = format!("{}[{}]{}", b.name, self.index(), other.name);
                    return match self.below(4) {
                        0 => format!("({value}{}, {other}).0", part.name),
                        1 => format!("({other}, {value}{}).1", part.name),
                        2 => format!("({value}, {other}).0{}", part.name),
                        _ => format!("({other}, {value}).1{}", part.name),
                    };
                }
            }
            4 if !self.pure => {
                // The other component is dropped, but it still has to be evaluated.
                let other = self.int_ty();
                let (other, value) = (self.rigid(&other), self.rigid(ty));
                return format!("({other}, {value}).1");
            }
            5 | 6 => {
                if self.chance(50)
                    && let Some((a, part)) = self.part(|a, p| holds_rows(a) && p.ty == *ty)
                {
                    return format!("{}[{}]{}", a.name, self.index(), part.name);
                }
                if let Some(a) = self.path(|p| p.ty == Ty::Arr(ty.clone().into())) {
                    return format!("{}[{}]", a.name, self.index());
                }
                let can_hold = self.is_flat(ty) && self.has_scalar(ty);
                if !self.pure && can_hold {
                    return format!("{}[{}]", self.array(ty), self.index());
                }
            }
            _ => {}
        }
        match ty {
            Ty::Bool => self.condition(),
            Ty::Int(lo, _) => match self.below(12) {
                0 if *lo < 0 => format!("-({})", self.expr(ty)),
                1 | 2 => {
                    let from = self.int_ty();
                    format!("({} as {})", self.rigid(&from), show(ty))
                }
                n => {
                    let op = ["+", "+", "-", "-", "*", "/", "%"][n % 7];
                    format!("({} {op} {})", self.expr(ty), self.expr(ty))
                }
            },
            _ => self.leaf(ty),
        }
    }

    fn condition(&mut self) -> String {
        match self.below(8) {
            0 => format!("!{}", self.expr(&Ty::Bool)),
            n @ (1 | 2) => {
                let left = self.expr(&Ty::Bool);
                let outer = std::mem::replace(&mut self.no_call, true);
                let right = self.expr(&Ty::Bool);
                self.no_call = outer;
                format!("({left} {} {right})", ["&&", "||"][n - 1])
            }
            3 if !self.pure => {
                format!("({} == {})", self.expr(&Ty::Bool), self.expr(&Ty::Bool))
            }
            _ => {
                let ty = self.int_ty();
                let op = ["==", "!=", "<", "<=", ">", ">="][self.below(6)];
                if self.chance(10) {
                    return format!("({} {op} {})", self.fault(&ty), self.fault(&ty));
                }
                format!("({} {op} {})", self.rigid(&ty), self.expr(&ty))
            }
        }
    }

    /// Faults, one way or another. Two of these in one expression show which is evaluated first.
    fn fault(&mut self, ty: &Ty) -> String {
        let Ty::Int(lo, _) = ty else {
            return self.rigid(ty);
        };
        let min = format!("({lo} as {})", show(ty));
        match self.path(|p| p.ty == Ty::Arr(ty.clone().into())) {
            Some(a) if self.chance(50) => format!("{}[9]", a.name),
            _ => format!("({min} {} {min})", ["/", "- 1 +"][self.below(2)]),
        }
    }

    fn leaf(&mut self, ty: &Ty) -> String {
        let common = if matches!(ty, Ty::Struct(_) | Ty::Enum(_) | Ty::Tuple(_)) { 40 } else { 70 };
        if self.chance(common)
            && let Some(p) = self.path(|p| p.ty == *ty)
        {
            return p.name;
        }
        if *ty == U64
            && let Some(p) = self.path(|p| matches!(p.ty, Ty::Arr(_)))
        {
            return format!("{}.len()", p.name);
        }
        match ty {
            Ty::Int(lo, hi) => self.number(*lo, *hi).to_string(),
            Ty::Bool => self.chance(50).to_string(),
            Ty::Struct(s) => {
                let mut fields = self.components(ty);
                self.shuffle(&mut fields);
                let faults = self.chance(15);
                let fields = self.list(&fields, |g, (f, t)| {
                    format!("{f}: {}", if faults { g.fault(t) } else { g.expr(t) })
                });
                format!("(S{s} {{ {fields} }})")
            }
            Ty::Enum(e) => {
                let i = self.below(self.enums[*e].len());
                let tys = self.enums[*e][i].clone();
                if tys.is_empty() {
                    return format!("E{e}::A{i}");
                }
                let faults = self.chance(15);
                let fields = self.list(&tys, |g, t| if faults { g.fault(t) } else { g.expr(t) });
                format!("E{e}::A{i}({fields})")
            }
            Ty::Tuple(tys) => format!("({})", self.list(tys, |g, t| g.expr(t))),
            Ty::Arr(elem) => self.array(elem),
            Ty::Math => unreachable!("only in specifications"),
        }
    }

    /// An expression that has type `ty` without help from the context.
    fn rigid(&mut self, ty: &Ty) -> String {
        match ty {
            Ty::Int(lo, hi) => {
                if self.chance(60)
                    && let Some(p) = self.path(|p| p.ty == *ty)
                {
                    return p.name;
                }
                if self.budget > 0
                    && self.chance(30)
                    && let Some(call) = self.call(ty)
                {
                    return call;
                }
                // The literal itself is an `i64`.
                let n = self.number(*lo, *hi).min(i64::MAX.into());
                let literal = format!("({n} as {})", show(ty));
                if self.budget > 0 && self.chance(40) {
                    self.budget -= 1;
                    let op = ["+", "-", "*", "/", "%"][self.below(5)];
                    return format!("({literal} {op} {})", self.expr(ty));
                }
                literal
            }
            Ty::Tuple(tys) => format!("({})", self.list(tys, |g, t| g.rigid(t))),
            _ => self.expr(ty),
        }
    }

    // Statements

    fn fresh(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    /// A block with up to `stmts` statements and the value that `value` makes inside it.
    fn block(&mut self, stmts: usize, value: impl Fn(&mut Self) -> String) -> String {
        let visible = self.vars.len();
        let mut text = String::from("{\n");
        for _ in 0..self.below(stmts + 1) {
            text += &self.stmt();
        }
        text += &value(self);
        self.vars.truncate(visible);
        text + " }"
    }

    fn stmt(&mut self) -> String {
        self.budget = self.budget.saturating_sub(1);
        let unit = |_: &mut Self| String::new();
        match self.below(if self.budget == 0 { 7 } else { 20 }) {
            0 | 1 => {
                // Sometimes shadows a local of the same type.
                let ty = self.ty(2);
                let init = self.expr(&ty);
                let locals: Vec<Var> =
                    self.vars.iter().filter(|v| v.name.starts_with('v') && v.ty == ty).cloned().collect();
                let shadowed = if self.chance(20) { self.pick(&locals) } else { None };
                let name = shadowed.map_or_else(|| self.fresh(), |v| v.name);
                let mutable = self.chance(70);
                let text =
                    format!("let {}{name}: {} = {init};\n", if mutable { "mut " } else { "" }, show(&ty));
                self.vars.push(Var { name, ty, mutable });
                text
            }
            2..=4 => {
                if self.chance(40)
                    && let Some((a, part)) = self.part(|a, p| holds_rows(a) && p.mutable)
                {
                    let outer = std::mem::replace(&mut self.hot, vec![a.name.clone()]);
                    let (index, value) = (self.index(), self.expr(&part.ty));
                    self.hot = outer;
                    return format!("{}[{index}]{} = {value};\n", a.name, part.name);
                }
                let Some(p) = self.path(|p| p.mutable) else {
                    return String::new();
                };
                let outer = std::mem::replace(&mut self.hot, vec![p.name.clone()]);
                let (index, ty) = match &p.ty {
                    Ty::Arr(elem) if self.chance(80) => (format!("[{}]", self.index()), &**elem),
                    ty => (String::new(), ty),
                };
                let call = if self.chance(30) { self.call(ty) } else { None };
                let value = call.unwrap_or_else(|| self.expr(ty));
                self.hot = outer;
                format!("{}{index} = {value};\n", p.name)
            }
            5 => {
                let ty = self.ty(2);
                format!("{};\n", self.rigid(&ty))
            }
            6 => {
                let mut tys = vec![self.scalar_ty(), self.ty(2)];
                // Names of the same type can be mixed up.
                tys.resize(2 + self.below(3), tys[0].clone());
                let init = self.rigid(&Ty::Tuple(tys.clone()));
                let names = self.list(&tys, |g, ty| {
                    let (name, mutable) = (g.fresh(), g.chance(50));
                    g.vars.push(Var { name: name.clone(), ty: ty.clone(), mutable });
                    format!("{}{name}", if mutable { "mut " } else { "" })
                });
                format!("let ({names}) = {init};\n")
            }
            7 | 8 => {
                let cond = self.expr(&Ty::Bool);
                let then = self.block(2, unit);
                let other = match self.below(3) {
                    0 => String::new(),
                    1 => format!(" else {}", self.block(2, unit)),
                    _ => {
                        let cond = self.expr(&Ty::Bool);
                        format!(" else if {cond} {}", self.block(2, unit))
                    }
                };
                format!("if {cond} {then}{other}\n")
            }
            9 | 10 => {
                // Not named like a local, because shadowing it would break the loop.
                let i = self.fresh().replace('v', "i");
                let ty = self.int_ty();
                let limit = 1 + self.below(4);
                // Usually hidden from random assignments, so that most loops end.
                let mutable = self.chance(10);
                self.vars.push(Var { name: i.clone(), ty: ty.clone(), mutable });
                self.pure = true;
                let extra =
                    if self.chance(30) { format!(" && {}", self.expr(&Ty::Bool)) } else { String::new() };
                let measure =
                    if self.chance(50) { format!(" decreases {limit} - {i}") } else { String::new() };
                self.pure = false;
                let step = i.clone();
                let body = self.block(2, move |_| format!("{step} = {step} + 1;"));
                format!(
                    "let mut {i}: {} = 0;\nwhile {i} < {limit}{extra} invariant {{ {i} <= {limit} }}{measure} {body}\n",
                    show(&ty)
                )
            }
            11 if self.chance(40) => {
                let cond = self.expr(&Ty::Bool);
                let ret = self.ret.clone().expect("inside a function");
                format!("if {cond} {{ return {}; }}\n", self.expr(&ret))
            }
            11 | 18 | 19 => self.call_stmt(),
            12 if self.chance(30) => format!("assert {};\n", self.expr(&Ty::Bool)),
            12 => {
                let vars: Vec<Var> = self.paths();
                format!("prove {};\n", self.formula(&vars, 2))
            }
            16 | 17 => self.match_expr(2, unit).map_or(String::new(), |text| text + "\n"),
            _ => {
                // Swaps two variables or fields of the same type through a tuple or struct.
                let Some(p) = self.path(|p| p.mutable && matches!(p.ty, Ty::Struct(_))) else {
                    return String::new();
                };
                let (Ty::Struct(s), mut fields) = (&p.ty, self.components(&p.ty)) else {
                    return String::new();
                };
                let own = fields.clone();
                self.shuffle(&mut fields);
                let fields = self.list(&fields, |g, (f, ty)| {
                    let same: Vec<_> = own.iter().filter(|o| o.1 == *ty).collect();
                    let from = g.pick(&same).expect("contains the field itself");
                    format!("{f}: {}.{}", p.name, from.0)
                });
                format!("{} = S{s} {{ {fields} }};\n", p.name)
            }
        }
    }

    // Specifications

    /// An integer term over `vars`. Products only have one variable, to stay within `i128`.
    fn term(&mut self, vars: &[Var], depth: usize) -> String {
        let paths: Vec<&Var> = vars.iter().collect();
        let ints: Vec<_> = paths.iter().filter(|p| matches!(p.ty, Ty::Int(..))).collect();
        let arrays: Vec<_> = paths.iter().filter(|p| matches!(p.ty, Ty::Arr(_))).collect();
        let small = self.below(5);
        if depth == 0 {
            return self.pick(&ints).map_or(small.to_string(), |p| p.name.clone());
        }
        match self.below(9) {
            0 => small.to_string(),
            1 => match self.pick(&arrays) {
                Some(a) => format!("{}.len()", a.name),
                None => small.to_string(),
            },
            2 | 3 => match self.pick(&arrays) {
                Some(a) => {
                    let Ty::Arr(elem) = &a.ty else { unreachable!("just filtered") };
                    let whole = Var { name: String::new(), ty: (**elem).clone(), mutable: false };
                    let mut parts = vec![];
                    self.paths_in(&whole, &mut parts);
                    parts.retain(|p| matches!(p.ty, Ty::Int(..)));
                    match self.pick(&parts) {
                        Some(part) => format!("{}{}", self.element(vars, a, depth), part.name),
                        None => format!("-{small}"),
                    }
                }
                None => format!("-{small}"),
            },
            4 => format!("({} - {})", self.term(vars, depth - 1), self.term(vars, depth - 1)),
            5 => {
                let op = ["*", "/", "%"][self.below(3)];
                format!("({} {op} {})", self.term(vars, depth - 1), small + 1)
            }
            6 if self.chance(50) => {
                let c = self.formula(vars, depth - 1);
                format!("pick({c}, {}, {})", self.term(vars, depth - 1), self.term(vars, depth - 1))
            }
            6 => self.choice(vars, depth - 1, Self::term),
            7 if self.specs_ready => {
                let enums: Vec<_> = paths.iter().filter(|p| matches!(p.ty, Ty::Enum(_))).collect();
                match self.pick(&enums).map(|p| (&p.name, &p.ty)) {
                    Some((name, Ty::Enum(e))) => format!("weigh{e}({name}, {})", self.term(vars, depth - 1)),
                    _ => small.to_string(),
                }
            }
            _ => self.pick(&ints).map_or(small.to_string(), |p| p.name.clone()),
        }
    }

    /// An element of an array, usually with a guard for its index.
    fn element(&mut self, vars: &[Var], a: &Var, depth: usize) -> String {
        let i = self.term(vars, depth - 1);
        if self.chance(80) {
            self.guards.push(format!("0 <= {i} && {i} < {}.len()", a.name));
        }
        format!("{}[{i}]", a.name)
    }

    fn formula(&mut self, vars: &[Var], depth: usize) -> String {
        if depth > 0 {
            match self.below(12) {
                10 => return self.choice(vars, depth - 1, Self::formula),
                11 => {
                    // With a new value, if its fields are easy to make.
                    let enums: Vec<_> = vars.iter().filter(|p| matches!(p.ty, Ty::Enum(_))).collect();
                    if let Some(a) = self.pick(&enums)
                        && let Ty::Enum(e) = a.ty
                    {
                        let i = self.below(self.enums[e].len());
                        let tys = self.enums[e][i].clone();
                        if tys.iter().all(|t| matches!(t, Ty::Bool | Ty::Int(..))) {
                            let fields = self.list(&tys, |g, t| {
                                if *t == Ty::Bool { g.formula(vars, 0) } else { g.term(vars, 0) }
                            });
                            let fields = if tys.is_empty() { fields } else { format!("({fields})") };
                            return format!("({} == E{e}::A{i}{fields})", a.name);
                        }
                    }
                }
                n @ 0..=2 => {
                    let op = ["&&", "||", "==>"][n];
                    return format!(
                        "({} {op} {})",
                        self.formula(vars, depth - 1),
                        self.formula(vars, depth - 1)
                    );
                }
                3 => return format!("!{}", self.formula(vars, depth - 1)),
                n @ (4 | 5) => {
                    let quantifier = ["forall", "exists"][n - 4];
                    self.names += 1;
                    let k = format!("k{}", self.names);
                    let arrays: Vec<_> = vars.iter().filter(|p| matches!(p.ty, Ty::Arr(_))).collect();
                    let hi = self.pick(&arrays).map_or("3".into(), |a| format!("{}.len()", a.name));
                    let mut inner = vars.to_vec();
                    inner.push(Var { name: k.clone(), ty: U64, mutable: false });
                    return format!("({quantifier} {k} in 0..{hi}: {})", self.formula(&inner, depth - 1));
                }
                6 => {
                    // Whole values, including structs, tuples, arrays and booleans.
                    if let Some(a) = self.pick(vars) {
                        let same: Vec<_> = vars.iter().filter(|b| b.ty == a.ty).collect();
                        let b = self.pick(&same).expect("contains `a`");
                        return format!("({} {} {})", a.name, ["==", "!="][self.below(2)], b.name);
                    }
                }
                8 => {
                    // Two structs in arrays, or one of them somewhere else.
                    let rows = |p: &&Var| matches!(&p.ty, Ty::Arr(elem) if !is_scalar(elem));
                    let arrays: Vec<_> = vars.iter().filter(rows).collect();
                    if let Some(a) = self.pick(&arrays)
                        && let Ty::Arr(elem) = &a.ty
                    {
                        let same: Vec<_> = vars.iter().filter(|b| b.ty == a.ty || b.ty == **elem).collect();
                        let b = self.pick(&same).expect("contains `a`");
                        let op = ["==", "!="][self.below(2)];
                        return self.guarded(|g| {
                            let left = g.element(vars, a, depth);
                            let right = if b.ty == a.ty { g.element(vars, b, depth) } else { b.name.clone() };
                            format!("({left} {op} {right})")
                        });
                    }
                }
                9 => {
                    let arrays: Vec<_> =
                        vars.iter().filter(|p| matches!(&p.ty, Ty::Arr(t) if is_scalar(t))).collect();
                    if let Some(a) = self.pick(&arrays) {
                        // Preferably another one.
                        let same: Vec<_> =
                            arrays.iter().filter(|b| b.ty == a.ty && b.name != a.name).collect();
                        let b = self.pick(&same).map_or(a, |b| b);
                        return format!("permutation({}, {})", a.name, b.name);
                    }
                }
                7 => {
                    let i64s = Ty::Arr(INTS[3].1.clone().into());
                    let arrays: Vec<_> = vars.iter().filter(|p| p.ty == i64s).collect();
                    if let Some(a) = self.pick(&arrays) {
                        return self.guarded(|g| format!("below({}, {})", a.name, g.term(vars, depth - 1)));
                    }
                }
                _ => {}
            }
        }
        let bools: Vec<_> = vars.iter().filter(|p| p.ty == Ty::Bool).collect();
        if self.chance(30)
            && let Some(p) = self.pick(&bools)
        {
            return p.name.clone();
        }
        let op = ["==", "!=", "<", "<=", ">", ">="][self.below(6)];
        self.guarded(|g| format!("({} {op} {})", g.term(vars, depth), g.term(vars, depth)))
    }

    fn guarded(&mut self, formula: impl FnOnce(&mut Self) -> String) -> String {
        let outer = std::mem::take(&mut self.guards);
        let text = formula(self);
        let guards = std::mem::replace(&mut self.guards, outer);
        if guards.is_empty() {
            return text;
        }
        format!("({} {} {text})", guards.join(" && "), ["&&", "==>"][self.below(2)])
    }

    fn function(&mut self, f: usize) -> String {
        self.vars.clear();
        let mut refs = vec![];
        for i in 0..1 + self.below(4) {
            let by_ref = self.chance(40);
            let ty = match self.below(10) {
                // Often the same types, so that calls find places.
                0..=3 if by_ref => INTS[3].1.clone(),
                4 | 5 if by_ref => Ty::Arr(INTS[3].1.clone().into()),
                6 | 7 if by_ref => self.row_ty(),
                _ => self.ty(2),
            };
            refs.push(by_ref);
            let mutable = by_ref || self.chance(40);
            self.vars.push(Var { name: format!("p{i}"), ty, mutable });
        }
        let params: Vec<(bool, Var)> = refs.into_iter().zip(self.vars.clone()).collect();
        // Often fits a place that the function changes, for `x = f(&mut x)`.
        let changed: Vec<Ty> = params.iter().filter(|p| p.0).map(|p| p.1.ty.clone()).collect();
        let ret = if self.chance(40) { self.pick(&changed) } else { None }.unwrap_or_else(|| self.ty(2));
        self.ret = Some(ret.clone());

        let before = self.paths();
        let requires = self.formula(&before, 2);
        let mut after = vec![];
        let result = Var { name: "result".into(), ty: ret.clone(), mutable: false };
        self.paths_in(&result, &mut after);
        for (by_ref, p) in &params {
            if *by_ref {
                self.paths_in(&Var { name: format!("final({})", p.name), ..p.clone() }, &mut after);
            }
            let name = if p.mutable { format!("old({})", p.name) } else { p.name.clone() };
            self.paths_in(&Var { name, ..p.clone() }, &mut after);
        }
        let ensures = self.formula(&after, 3);

        // Long ones mostly fault. A call returns more often if the function is short, and is reached if it comes first.
        let short = self.chance(40);
        self.budget = if short { 6 } else { 25 + self.below(40) };
        let mut body = String::new();
        if !params[0].0 && matches!(params[0].1.ty, Ty::Int(..)) && self.chance(30) {
            // Recursion that ends, on the first parameter.
            let rest =
                params[1..].iter().map(|(r, p)| format!(", {}{}", if *r { "&mut " } else { "" }, p.name));
            let rest: String = rest.collect();
            let name = self.fresh();
            body += &format!(
                "if p0 > 0 && p0 < 4 {{ let {name} = f{f}(p0 - 1{rest}); if {} {{ return {name}; }} }}\n",
                self.leaf(&Ty::Bool)
            );
        }
        if self.chance(50) {
            body += &self.call_stmt();
        }
        for _ in 0..1 + self.below(if short { 2 } else { 6 }) {
            body += &self.stmt();
        }
        body += &self.expr(&ret);
        let text = self.list(&params, |_, (by_ref, p)| {
            let (before, after) =
                if *by_ref { ("", "&mut ") } else { (if p.mutable { "mut " } else { "" }, "") };
            format!("{before}{}: {after}{}", p.name, show(&p.ty))
        });
        let ret_text = show(&ret);
        self.fns.push((params.into_iter().map(|(by_ref, p)| (by_ref, p.ty)).collect(), ret));
        format!(
            "fn f{f}({text}) -> {ret_text}\nrequires {{ {requires} }}\nensures {{ {ensures} }}\n{{\n{body}\n}}\n"
        )
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn programs_compile() {
        for seed in 0..500 {
            let (src, calls) = super::generate(seed);
            if let Err(diags) = crate::compile(&src) {
                panic!("seed {seed}:\n{src}\n{}", crate::diag::render("gen", &src, &diags[0]));
            }
            assert!(!calls.is_empty());
        }
    }
}
