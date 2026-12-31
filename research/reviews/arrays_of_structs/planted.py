#!/usr/bin/env python3
"""Plants one mistake about arrays of structs at a time in copies of the repository, and says which test or proof notices it first.

    python3 tools/limit.py --seconds 600 6 python3 research/reviews/arrays_of_structs/planted.py DIR [NAME..]

The author of the change wrote this, not a reviewer. It runs like `research/reviews/elements/planted.py`, which it uses. Exit code 1 if nothing notices a mistake.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../elements"))
import planted

SRC, CHECKER, SOURCE, LOWER = "crates/troth/src/", "crates/prover/src/checker.rs", "formal/Troth/Source.lean", "formal/Troth/Lower.lean"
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
    "low-store-one": ("only the first column is stored", (LOWER, "(Stmt.store l x i (.var y)).then <$> storeAll l i xs ys", "some (Stmt.store l x i (.var y))")),
    "low-equal-first": ("two arrays are equal if their first columns are", (LOWER, "(sameColumns as bs).map (.and (.aeq a b))", "(sameColumns as bs).map fun _ => .aeq a b")),
    "low-any-row": ("`(a[i], b[i]).0` loses the check of `b[i]`, as in the first prototype", (LOWER, "      if es.all AExp.simple || a.ofRow && s.width != 0 then some (.vals (es.take s.width))", "      if es.all AExp.simple || s.width != 0 then some (.vals (es.take s.width))")),
    "low-fill-reverse": ("a fill puts the integers of the struct into the columns in the reverse order", (LOWER, "fillAll l (.cast 0 maxLen (.var n)) xs (ys.take e.width)", "fillAll l (.cast 0 maxLen (.var n)) xs (ys.take e.width).reverse")),
    # The semantics.
    "sem-no-bounds": ("a store outside of an array of structs does nothing", (SOURCE, "      | some x => .ok .unit (p.write env (.rows (xs.set i.toNat (Elem.put e.elem way x))))\n      | none => .fault .bounds", "      | some x => .ok .unit (p.write env (.rows (xs.set i.toNat (Elem.put e.elem way x))))\n      | none => .ok .unit env")),
    "sem-whole": ("a store to a field forgets the way", (SOURCE, "(Elem.put e.elem way x)", "(Elem.put e.elem [] x)")),
    "reader-side": ("`trothck` reads the way of a store the wrong way round", ("formal/Main.lean", '  | .atom "0" => return false\n  | .atom "1" => return true', '  | .atom "0" => return true\n  | .atom "1" => return false')),
    # The tree.
    "tree-way": ("a store to field `i` goes to the field before", (SRC + "tree.rs", "std::iter::repeat_n(true, i).chain([false])", "std::iter::repeat_n(true, i.saturating_sub(1)).chain([false])")),
    "tree-outer-way": ("only the first step of `a[i].x.y = e` counts", (SRC + "tree.rs", "place.part.iter().flat_map(|&i|", "place.part.iter().take(1).flat_map(|&i|")),
    "tree-any-row": ("the same as low-any-row, in the tree, so that a condition gets through that `trothck` refuses", (SRC + "tree.rs", "Exp::Fst(a) | Exp::Snd(a) if is_row(a) => value(a),", "Exp::Fst(a) | Exp::Snd(a) => value(a),")),
    "tree-size": ("an element in a contract counts as one term", (SRC + "tree.rs", "        types::Ty::Tuple(ts) => ts.iter().map(|t| integers(p, t)).sum(),\n        t => weight(&ty(p, t)),", "        _ => 1,")),
    # Types.
    "types-empty": ("an element without an integer is fine", (SRC + "types.rs", "            Some(0) => format!(\"{} has no integer", "            Some(0) if false => format!(\"{} has no integer")),
    "types-store-empty": ("a store of nothing is fine", (SRC + "types.rs", "to.index.is_some() && self.env.scalars(&ty) == Some(0)", "false")),
    # The interpreter, native code, samples and messages.
    "run-field": ("a store to a field replaces the first one", (SRC + "interp.rs", "a.path.extend(&place.part);", "a.path.extend(place.part.iter().map(|_| 0));")),
    "run-zero": ("outside of an array, a contract sees `true` in a struct", (SRC + "interp.rs", "            Ty::Bool => Value::Bool(false),\n            Ty::Struct(s) => {", "            Ty::Bool => Value::Bool(true),\n            Ty::Struct(s) => {")),
    "native-show": ("a native program prints the elements in the reverse order", (SRC + "native_runtime.rs", "Val::Int(self.ints()[i])", "Val::Int(self.ints()[self.ints().len() - 1 - i])")),
    "sample-lengths": ("samples have columns of different lengths, which no run has", (SRC + "sample.rs", "Some(Value::Arr(xs)) if same_length => xs.len(),", "Some(Value::Arr(xs)) if same_length => (xs.len() + 1) % 6,")),
    "says-columns": ("a counterexample has the fields in the reverse order", (SRC + "report.rs", "columns.iter().map(|xs| Value::Int(xs[k])).collect();", "columns.iter().rev().map(|xs| Value::Int(xs[k])).collect();")),
    "says-field": ("a message shows `a[].x[i]`", (SRC + "report.rs", "matches!(**a, Term::Var(_)) && go(a).contains(\"[]\")", "false")),
    # Enums in elements, literals, elements and their parts as `&mut` arguments, and `permutation`. First the semantics.
    "sem-zero": ("outside of an array, a contract sees the last variant of an enum", (SOURCE, "  | .sum a _ => .inl a.zero", "  | .sum _ b => .inr b.zero")),
    "sem-put-whole": ("a call stores a part of an element as the whole element", (SOURCE, "(v.elem.put way x)", "(v.elem.put [] x)")),
    "sem-clash-parts": ("the indices of different parts have to differ too", (SOURCE, "if p == q && (s.isPrefixOf t || t.isPrefixOf s) then", "if p == q then")),
    "sem-clash-same": ("an element and its own part may have the same index", (SOURCE, "if p == q && (s.isPrefixOf t || t.isPrefixOf s) then", "if p == q && s == t then")),
    "sem-clash-one-way": ("the same, only if the part comes first", (SOURCE, "if p == q && (s.isPrefixOf t || t.isPrefixOf s) then", "if p == q && s.isPrefixOf t then")),
    "sem-perm-length": ("arrays of structs are permutations if they are equally long", (SOURCE, "decide (xs.Perm ys)", "decide (xs.length = ys.length)")),
    # The lowering.
    "low-literal-length": ("a literal of structs is too short by one", (LOWER, "fillAll l (.lit (b.count + 1))", "fillAll l (.lit b.count)")),
    "low-literal-index": ("all elements of a literal go to the same place", (LOWER, "storeRows l xs (i + 1) b", "storeRows l xs i b")),
    "low-tag": ("the first variant has 1 in the column that says which it is", (LOWER, "| .sum a b, t :: ts => .sum (.cmp .eq t (.lit 0))", "| .sum a b, t :: ts => .sum (.cmp .eq t (.lit 1))")),
    "low-zeroed": ("payloads in columns that can't be 0", (LOWER, "| .rows t => t.row && t.zeroed", "| .rows t => t.row")),
    "low-case-early": ("a `match` on an element reads the payload after the parts are bound", (LOWER, "operandIn C e (e.lower C l) (e.faults C) m", "operandIn C e (e.lower C l) false m")),
    "low-part-nothing": ("a part without an integer is an argument, and nothing checks its index", (LOWER, "if t.row && distinct ys then", "if distinct ys then")),
    "low-perm-first": ("a permutation is about the first columns", (LOWER, "some (.perm cs ds)", "some (.perm (cs.take 1) (ds.take 1))")),
    "low-perm-types": ("a permutation of two different structs", (LOWER, "if t.like u then some (.perm cs ds) else none", "some (.perm cs ds)")),
    # The checker.
    "check-swap-first": ("a swap of rows only has to be inside of the first column", ("formal/Troth/Check.lean", "(as.map fun a => .and (.cmp .lt i (.len a)) (.cmp .lt j (.len a))))", "[])")),
    "check-equal-first": ("tables are permutations if the first columns are equal", ("formal/Troth/Check.lean", "(.ands (.aeq a b) (List.zipWith .aeq as bs))", "(.aeq a b)")),
    "check-equal-number": ("tables with different numbers of columns", ("formal/Troth/Check.lean", "    if as.length = bs.length then\n", "    if as.length ≤ bs.length then\n")),
    "prover-swap-first": ("the same as check-swap-first, in the checker of the prover", (CHECKER, "imp(also.fold(and(inside(i), inside(j)), and), ", "drop(also);\n            imp(and(inside(i), inside(j)), ")),
    "prover-equal-number": ("the same as check-equal-number", (CHECKER, "Lemma::PermEq(a, b) if a.len() == b.len() => {", "Lemma::PermEq(a, b) if a.len() <= b.len() => {")),
    # The tree, types, interpreter and messages.
    "tree-call-way": ("`&mut a[i].x` means the whole element", (SRC + "tree.rs", "Place::Elem(part_of(place).into(), x, way(place))", "Place::Elem(part_of(place).into(), x, vec![])")),
    "tree-literal-size": ("an element of a literal counts as one, whatever its size", (SRC + "tree.rs", "types::few(es.len() * elem.leaves().len(), e.span)?;", "types::few(es.len(), e.span)?;")),
    "types-payload-array": ("an enum with an array in it can be an element", (SRC + "types.rs", "map(|t| self.scalars(t)).sum::<Option<usize>>()?;", "map(|t| self.scalars(t).unwrap_or(1)).sum::<usize>();")),
    "types-part-nothing": ("a part without an integer is fine", (SRC + "types.rs", "if place.index.is_some() && self.env.scalars(&ty) == Some(0) {", "if false {")),
    "types-parts": ("different parts of one element are refused", (SRC + "types.rs", "inside(&q.part, &place.part)\n                            && ", "")),
    "run-part": ("a call gets the whole element instead of its part", (SRC + "interp.rs", "            a.path.extend(&p.part);\n", "")),
    "run-same-part": ("only the same part twice is a fault", (SRC + "interp.rs", "refs[..i].iter().any(|a| a.overlaps(&refs[i]))", "refs[..i].iter().any(|a| (a.frame, a.var, &a.path) == (refs[i].frame, refs[i].var, &refs[i].path))")),
    "run-zero-variant": ("outside of an array, a contract sees the last variant", (SRC + "interp.rs", "let fields = &self.p.enums[*e].variants[0].1;\n                self.variant(ty, 0, ", "let last = self.p.enums[*e].variants.len() - 1;\n                let fields = &self.p.enums[*e].variants[last].1;\n                self.variant(ty, last, ")),
    "run-permutation": ("equally long arrays are permutations", (SRC + "interp.rs", "a.len() == b.len() && sorted(a) == sorted(b)", "a.len() == b.len() && (true || sorted(a) == sorted(b))")),
    "run-permutation-fields": ("structs count as equal in a permutation if their first fields are", (SRC + "interp.rs", "                let mut vs = vs.to_vec();\n", "                let first = |v: &Value| if let Value::Tuple(xs) = v { xs[0].clone() } else { v.clone() };\n                let mut vs: Vec<_> = vs.iter().map(first).collect();\n")),
    "says-table": ("a message about a permutation names the array, although one of its columns was changed", (SRC + "report.rs", "if columns.iter().zip(&all).all(field) {", "if columns.iter().zip(&all).any(field) {")),
}
# The large ones one after the other, because of their memory.
planted.TESTS = [["corpus", "checker", "differential"], ["hostile"], ["native"], ["claims"], ["proofs"], ["serve"]]


def noticed(root, formal, others=planted.noticed):
    """The tests of the prover take long, so they only run if it was changed."""
    here, there = (open(f"{r}/{CHECKER}").read() for r in (planted.ROOT, root))
    if here == there:
        return others(root, formal)
    command = "cargo test --release -q -p troth-prover -- lemmas_are_as_specified obligations forged_certificates_prove tables"
    p = planted.sh(root, *command.split())
    return planted.re.findall(r"^(\S+) --- FAILED", p.stdout, planted.re.M) or ["doesn't build: " + p.stdout[-1500:]] * (p.returncode != 0)


planted.noticed = noticed

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
