#!/usr/bin/env python3
"""Plants one mistake about arrays of structs at a time in copies of the repository, and says which test or proof notices it first.

    python3 tools/limit.py --seconds 600 6 python3 research/reviews/arrays_of_structs/planted.py DIR [NAME..]

The author of the change wrote this, not a reviewer. It runs like `research/reviews/elements/planted.py`, which it uses. Exit code 1 if nothing notices a mistake.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../elements"))
import planted

SRC, SOURCE, LOWER = "crates/troth/src/", "formal/Troth/Source.lean", "formal/Troth/Lower.lean"
REQ = "req := conj ((tupleTy f.params).evens (List.range' 0 n)) (← f.req.form f.scope)"
planted.BUGS = {
    # A wrong or missing claim about lengths.
    "req-too-much": ("`requires` in core also claims that an array is as long as the one after it, which nobody has to prove for a function that nobody calls",
        (LOWER, "  | .rows _, x :: xs => xs.map fun y => .cmp .eq (.len (.var y)) (.len (.var x))", "  | .rows t, x :: xs => ((x + t.width) :: xs).map fun y => .cmp .eq (.len (.var y)) (.len (.var x))")),
    "req-false": ("`requires` in core is false for a function with parameters", (LOWER, REQ, "req := conj ((tupleTy f.params).evens (List.range' 0 n)) (.and (← f.req.form f.scope) (.lit f.params.isEmpty))")),
    "req-wrong-place": ("`requires` in core speaks about the variables after the right ones", (LOWER, REQ, REQ.replace("range' 0 n", "range' 1 n"))),
    "req-missing": ("`requires` in core doesn't say that columns are equally long", (LOWER, REQ, "req := ← f.req.form f.scope")),
    "ens-missing": ("`ensures` in core doesn't say it", (LOWER, "ens := conj ((Ty.pair f.ret (tupleTy f.refs)).evens (List.range' n f.rets.length)) (← f.ens.form (f.scopeAfter n))", "ens := ← f.ens.form (f.scopeAfter n)")),
    "loop-missing": ("an invariant doesn't say it", (LOWER, "(conj (C.evensOf body s) (← inv.form C.scope))", "(← inv.form C.scope)")),
    "keep-inside": ("a claim also about variables that are declared in a branch", (LOWER, "if e.sets x < n then ps else []", "if e.sets x ≤ n then ps else []")),
    "keep-copies": ("the same, only if the body of `_` is there twice", (LOWER, "e.sets x + max (p.sets x + a.sets x) (q.sets x + b.sets x)", "e.sets x + ((p.sets x + a.sets x) + (q.sets x + b.sets x))")),
    "keep-params": ("no claim about a parameter that a branch assigns", (LOWER, "if x < f.params.length then 1 else 0", "0")),
    "keep-none": ("no claims after branches", (LOWER, "  match C.evensOf e s ++ t.evens xs with", "  match ([] : List Form) with")),
    # The lowering.
    "low-way-swapped": ("a store goes to the other part of a pair", (LOWER, "  | .pair a _, false :: w, xs => a.way w (xs.take a.width)\n  | .pair a b, true :: w, xs", "  | .pair a _, true :: w, xs => a.way w (xs.take a.width)\n  | .pair a b, false :: w, xs")),
    "low-store-one": ("only the first column is stored", (LOWER, "(Stmt.store l x (.var i) (.var y)).then <$> storeAll l i xs ys", "some (Stmt.store l x (.var i) (.var y))")),
    "low-equal-first": ("two arrays are equal if their first columns are", (LOWER, "(sameColumns as bs).map (.and (.aeq a b))", "(sameColumns as bs).map fun _ => .aeq a b")),
    "low-any-row": ("`(a[i], b[i]).0` loses the check of `b[i]`, as in the first prototype", (LOWER, "      if es.all AExp.simple || a.ofRow && s.width != 0 then some (.vals (es.take s.width))", "      if es.all AExp.simple || s.width != 0 then some (.vals (es.take s.width))")),
    "low-fill-reverse": ("a fill puts the integers of the struct into the columns in the reverse order", (LOWER, "fillAll l n xs (ys.take e.width)", "fillAll l n xs (ys.take e.width).reverse")),
    # The semantics.
    "sem-no-bounds": ("a store outside of an array of structs does nothing", (SOURCE, "      | some x => .ok .unit (p.write env (.rows (xs.set i.toNat (Elem.put e.elem way x))))\n      | none => .fault .bounds", "      | some x => .ok .unit (p.write env (.rows (xs.set i.toNat (Elem.put e.elem way x))))\n      | none => .ok .unit env")),
    "sem-whole": ("a store to a field forgets the way", (SOURCE, "(Elem.put e.elem way x)", "(Elem.put e.elem [] x)")),
    "reader-side": ("`trothck` reads the way of a store the wrong way round", ("formal/Main.lean", '  | .atom "0" => return false\n  | .atom "1" => return true', '  | .atom "0" => return true\n  | .atom "1" => return false')),
    # The tree.
    "tree-way": ("a store to field `i` goes to the field before", (SRC + "tree.rs", "std::iter::repeat_n(true, i).chain([false])", "std::iter::repeat_n(true, i.saturating_sub(1)).chain([false])")),
    "tree-outer-way": ("only the first step of `a[i].x.y = e` counts", (SRC + "tree.rs", "place.part.iter().flat_map(way)", "place.part.iter().take(1).flat_map(way)")),
    "tree-any-row": ("the same as low-any-row, in the tree, so that a condition gets through that `trothck` refuses", (SRC + "tree.rs", "Exp::Fst(a) | Exp::Snd(a) if is_row(a) => value(a),", "Exp::Fst(a) | Exp::Snd(a) => value(a),")),
    "tree-size": ("an element in a contract counts as one term", (SRC + "tree.rs", "        types::Ty::Tuple(ts) => ts.iter().map(|t| integers(p, t)).sum(),\n        t => weight(&ty(p, t)),", "        _ => 1,")),
    # Types.
    "types-enum": ("an enum in an element counts as an integer", (SRC + "types.rs", "            Ty::Arr(_) | Ty::Enum(_) => None,\n        }\n    }\n\n    /// Whether an array", "            Ty::Enum(_) => Some(1),\n            Ty::Arr(_) => None,\n        }\n    }\n\n    /// Whether an array")),
    "types-empty": ("an element without an integer is fine", (SRC + "types.rs", "            Some(0) => format!(\"{} has no integer", "            Some(0) if false => format!(\"{} has no integer")),
    "types-store-empty": ("a store of nothing is fine", (SRC + "types.rs", "to.index.is_some() && self.env.scalars(&ty) == Some(0)", "false")),
    "types-permutation": ("`permutation` takes arrays of structs", (SRC + "types.rs", "if !matches!(&x.ty, Ty::Arr(elem) if matches!(**elem, Ty::Bool | Ty::Int(..))) {", "if !matches!(&x.ty, Ty::Arr(_)) {")),
    "types-mut": ("`&mut a[i]` takes a struct", (SRC + "types.rs", "if place.index.is_some() && (!place.part.is_empty() || !matches!(ty, Ty::Bool | Ty::Int(..))) {", "if place.index.is_some() && !place.part.is_empty() {")),
    # The interpreter, native code, samples and messages.
    "run-field": ("a store to a field replaces the first one", (SRC + "interp.rs", "a.path.extend(&place.part);", "a.path.extend(place.part.iter().map(|_| 0));")),
    "run-zero": ("outside of an array, a contract sees `true` in a struct", (SRC + "interp.rs", "            Ty::Bool => Value::Bool(false),\n            Ty::Struct(s) => {", "            Ty::Bool => Value::Bool(true),\n            Ty::Struct(s) => {")),
    "native-show": ("a native program prints the elements in the reverse order", (SRC + "native_runtime.rs", "Val::Int(self.ints()[i])", "Val::Int(self.ints()[self.ints().len() - 1 - i])")),
    "sample-lengths": ("samples have columns of different lengths, which no run has", (SRC + "sample.rs", "Some(Value::Arr(xs)) if same_length => xs.len(),", "Some(Value::Arr(xs)) if same_length => (xs.len() + 1) % 6,")),
    "says-columns": ("a counterexample has the fields in the reverse order", (SRC + "report.rs", "columns.iter().map(|xs| Value::Int(xs[k])).collect();", "columns.iter().rev().map(|xs| Value::Int(xs[k])).collect();")),
    "says-field": ("a message shows `a[].x[i]`", (SRC + "report.rs", "matches!(**a, Term::Var(_)) && go(a).contains(\"[].\")", "false")),
}
# The large ones one after the other, because of their memory.
planted.TESTS = [["corpus", "checker", "differential"], ["hostile"], ["native"], ["claims"], ["proofs"], ["serve"]]

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
