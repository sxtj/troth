//! Assigns arrays to other variables as late as possible, and reads the first one until then. The lowering turns `f(a, g(a))` into
//! `x = a; n = g(a); r = f(x, n)`, because an argument has the value from before a later argument changes something. If `g` doesn't
//! change `a`, then `n = g(a); r = f(a, n)` is the same, and nobody has to copy `a`. Not proved, only tested, like all of native code:
//! `rustc` notices a wrong move, but not if `x` and `a` are different.

use crate::native::{declared, reads};
use std::collections::{HashMap, HashSet};
use troth_core::sexpr::Sexpr;
use troth_core::{Ty, Var};

/// `x = y`, which is still to be done. Nothing has changed `x` or `y` since its old place.
struct Late {
    x: Var,
    y: Var,
    assign: Sexpr,
}

/// Changes a core program. What is no statement stays, for the printer to report.
pub fn sink(program: &mut Sexpr) {
    let Sexpr::List(fns) = program else { return };
    for f in fns {
        // The body has no use for the parameters, except to copy them at the start.
        let Ok(("fn", [_, _, locals, ..])) = f.node() else { continue };
        let types = declared(locals).unwrap_or_default().into_iter().collect();
        if let Sexpr::List(parts) = f
            && let Some(body) = parts.last_mut()
        {
            block(body, &types);
        }
    }
}

/// Returns whether it always ends the function.
fn block(s: &mut Sexpr, types: &HashMap<Var, Ty>) -> bool {
    let mut late = vec![];
    let ends = stmt(s, types, &mut late);
    // Otherwise nobody needs them.
    if !ends {
        let first = std::mem::replace(s, seq(vec![]));
        *s = seq(std::iter::once(first).chain(late.into_iter().map(|l| l.assign)).collect());
    }
    ends
}

/// Returns the same. `late` is what was assigned before this statement in the block.
fn stmt(s: &mut Sexpr, types: &HashMap<Var, Ty>, late: &mut Vec<Late>) -> bool {
    let inner = match s.node() {
        Ok(("seq", [_, _])) => {
            let Sexpr::List(parts) = s else { unreachable!("it has parts") };
            return parts[1..].iter_mut().fold(false, |ends, s| stmt(s, types, late) || ends);
        }
        Ok(("ite", [_, _, _, _])) => 3..5,
        Ok(("while", parts)) => parts.len()..parts.len() + 1,
        _ => 0..0,
    };
    let (mut changed, mut needed) = (HashSet::new(), HashSet::new());
    changes(s, &mut changed);
    if !inner.is_empty() {
        looks(s, &mut needed);
    }
    let (mut now, mut rest) = (vec![], vec![]);
    // The last one first, because it can read an earlier one.
    for l in late.drain(..).rev() {
        if changed.contains(&l.x) || changed.contains(&l.y) || needed.contains(&l.x) {
            needed.insert(l.y);
            now.push(l.assign);
        } else {
            rest.push(l);
        }
    }
    now.reverse();
    late.extend(rest.into_iter().rev());

    let assigned = match s.node() {
        Ok(("assign", [_, x, e])) => match (x.num::<Var>(), e.node()) {
            (Ok(x), Ok(("var", [y]))) => y.num::<Var>().ok().map(|y| (x, y)),
            _ => None,
        },
        _ => None,
    };
    let is_array = |x: &Var| matches!(types.get(x), Some(Ty::Arr(..)));
    let assigned = assigned.filter(|(x, y)| is_array(x) && types.get(x) == types.get(y));
    let mut ends = false;
    if let Some((x, y)) = assigned {
        late.push(Late { x, y, assign: std::mem::replace(s, seq(vec![])) });
    } else if inner.is_empty() {
        rename(s, late);
        ends = matches!(s.node(), Ok(("ret", _)));
    } else if let Sexpr::List(parts) = s {
        let blocks: Vec<bool> = parts[inner].iter_mut().map(|s| block(s, types)).collect();
        ends = blocks == [true, true];
    }
    if !now.is_empty() {
        now.push(std::mem::replace(s, seq(vec![])));
        *s = seq(now);
    }
    ends
}

fn seq(all: Vec<Sexpr>) -> Sexpr {
    let atom = |a: &str| Sexpr::Atom(a.into());
    let both = |t, s| Sexpr::List(vec![atom("seq"), s, t]);
    all.into_iter().rev().reduce(both).unwrap_or_else(|| Sexpr::List(vec![atom("skip")]))
}

/// Reads what the variables will get, for those that are late.
fn rename(e: &mut Sexpr, late: &[Late]) {
    let Sexpr::List(parts) = e else { return };
    if let [Sexpr::Atom(kind), x] = &mut parts[..]
        && kind == "var"
    {
        if let Ok(old) = x.num::<Var>() {
            // An earlier one can have what a later one gets.
            let new = late.iter().rev().fold(old, |x, l| if l.x == x { l.y } else { x });
            *x = Sexpr::Atom(new.to_string());
        }
        return;
    }
    parts.iter_mut().for_each(|e| rename(e, late));
}

/// Adds the variables that a statement changes.
fn changes(s: &Sexpr, out: &mut HashSet<Var>) {
    match s.node() {
        Ok(("assign" | "assignb" | "store" | "fill", [_, x, ..])) => out.extend(x.num::<Var>()),
        Ok(("call", [_, xs, ..])) => {
            out.extend(xs.list().into_iter().flatten().filter_map(|x| x.num::<Var>().ok()))
        }
        Ok(("seq" | "ite" | "while", parts)) => parts.iter().for_each(|s| changes(s, out)),
        _ => {}
    }
}

/// Adds the variables that a statement reads. Proofs don't run.
fn looks(s: &Sexpr, out: &mut HashSet<Var>) {
    match s.node() {
        Ok(("prove", _)) => {}
        Ok(("while", [_, b, _, .., body])) => {
            reads(b, out);
            looks(body, out);
        }
        Ok(("seq" | "ite", parts)) => parts.iter().for_each(|s| looks(s, out)),
        _ => reads(s, out),
    }
}
