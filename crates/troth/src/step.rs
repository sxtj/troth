//! Programs that run in a loop. `start() -> S` gives the first state, and `step(s: S, input: [u8]) -> (S, [u8])` gets what
//! was read, and returns the next state and what to write. An empty input is the end, and comes once.

use crate::diag::{Res, err};
use crate::types::{Program, Ty};
use troth_core::source::{self, Exp, Fn, Place, Prog, Spec};

/// The most that `troth serve` gives to one call. Arrays are lists in `trothck`, so much larger ones are slow.
pub const CHUNK: usize = 1024;

/// The positions of `start` and `step`. `None` if one of them is missing.
pub fn find(p: &Program) -> Res<Option<(usize, usize)>> {
    let find = |name: &str| p.fns.iter().position(|f| f.name == name);
    let (Some(start), Some(step)) = (find("start"), find("step")) else { return Ok(None) };
    let (first, next) = (&p.fns[start], &p.fns[step]);
    let bytes = Ty::Arr(Ty::Int(0, 255).into());
    let types: Vec<&Ty> = next.vars[..next.params].iter().map(|v| &v.ty).collect();
    if first.params > 0 {
        return err(
            "step-shape",
            first.span,
            "`start` can't have parameters, because it makes the first state",
        );
    }
    if next.vals != 2
        || types != [&first.ret, &bytes]
        || next.ret != Ty::Tuple(vec![first.ret.clone(), bytes.clone()])
    {
        let message =
            "`step` has to be `fn step(s: S, input: [u8]) -> (S, [u8])`, where `S` is what `start` returns";
        return err("step-shape", next.span, message);
    }
    Ok(Some((start, step)))
}

/// The program with two more functions, which call `step` after `start` and after `step`, with any input. If `trothck` accepts
/// it, every call of the loop satisfies `requires`, because each state comes from the call before.
pub fn linked(tree: &Prog, start: usize, step: usize) -> Prog {
    let f = &tree[step];
    let (state, bytes) = (f.params[0].clone(), f.params[1].clone());
    let call = |s: Exp, input: usize| {
        let args = Exp::Pair(s.into(), Exp::Pair(Exp::Var(input).into(), Exp::Unit.into()).into());
        Exp::Call(step, args.into(), Place::Unit)
    };
    let link = |name: &str, params: Vec<source::Ty>, locals, req, body| Fn {
        name: name.into(),
        vals: params.len(),
        params,
        locals,
        ret: f.ret.clone(),
        req,
        ens: Spec::Lit(1),
        dec: None,
        body,
    };
    let first = Exp::Call(start, Exp::Unit.into(), Place::Unit);
    let next = Exp::Seq(
        Exp::Assign(Place::Var(3), call(Exp::Var(0), 1).into()).into(),
        call(Exp::Fst(Exp::Var(3).into()), 2).into(),
    );
    let links = [
        link("start_step", vec![bytes.clone()], vec![], Spec::Lit(1), call(first, 0)),
        link("step_step", vec![state, bytes.clone(), bytes], vec![f.ret.clone()], f.req.clone(), next),
    ];
    tree.iter().cloned().chain(links).collect()
}
