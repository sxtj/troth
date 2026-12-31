#!/usr/bin/env python3
"""Source trees written by hand, given to `trothck types` and, where it accepts them, `trothck run`, next to what SOURCE.md says about them."""
import os, sys
from compare import TROTHCK, WORK, sh
B, P = "(int 0 255)", "(pair (int 0 255) (pair (int -9 9) unit))"
R = f"(rows {P})"
A = "(arr 1 2 3) (arr 4 5 6)"  # [(1, 4), (2, 5), (3, 6)]


def fn(body, params="", ret=B, locals="", req="1", ens="1", muts="", rest=""):
    return f"(fn f (params {params}) (muts {muts}) (locals {locals}) (ret {ret}) (req {req}) (ens {ens}) {rest}{body})"


T = [
    # name, functions, arguments of a run of function 0, expected: "refused" or the answer
    ("rows of unit", fn("1", "(rows unit)"), "", "refused"),
    ("rows of nothing in a pair", fn("1", "(rows (pair unit unit))"), "", "refused"),
    ("rows of arr", fn("1", "(rows (arr 0 1))"), "", "refused"),
    ("rows of sum", fn("1", f"(rows (sum {B} {B}))"), "", "refused"),
    ("rows of rows", fn("1", f"(rows {R})"), "", "refused"),
    ("rows of pair with arr", fn("1", f"(rows (pair {B} (arr 0 1)))"), "", "refused"),
    ("rows of a plain int", fn("(row (pair (var 0) 1))", "(rows (int 0 255))"), "(arr 7 8)", "(done (8) (req true) (ens true))"),
    ("bad rows in a sum", fn("1", f"(sum (rows unit) {B})"), "", "refused"),
    ("bad rows in a local", fn("1", locals="(rows unit)"), "", "refused"),
    ("bad rows as result", fn("(fillrows unit (pair unit 3))", ret="(rows unit)"), "", "refused"),
    ("fill of nothing", fn("(len (fillrows unit (pair unit 3)))"), "", "refused"),
    ("fill of nothing in a pair", fn("(len (fillrows (pair unit unit) (pair (pair unit unit) 3)))"), "", "refused"),
    ("fill with a type of another shape", fn(f"(len (fillrows {P} (pair 3 3)))"), "", "refused"),
    ("fill with a value outside of the range", fn(f"(fillrows {P} (pair (pair 3 (pair 70 unit)) 2))", ret=R), "", "refused"),
    ("fill", fn(f"(fillrows {P} (pair (pair 3 (pair 7 unit)) 2))", ret=R), "", "(done ((arr 3 3) (arr 7 7)) (req true) (ens true))"),
    ("fill, -1", fn(f"(fillrows {P} (pair (pair 3 (pair 7 unit)) -1))", ret=R), "", "(fault overflow (req true))"),
    ("read", fn("(fst (row (pair (var 0) 1)))", R), A, "(done (2) (req true) (ens true))"),
    ("read second", fn("(fst (snd (row (pair (var 0) 1))))", R), A, "(done (5) (req true) (ens true))"),
    ("read too far", fn("(fst (row (pair (var 0) 3)))", R), A, "(fault bounds (req true))"),
    ("read before", fn("(fst (row (pair (var 0) -1)))", R), A, "(fault bounds (req true))"),
    ("read the end of the tuple", fn("(seq (snd (snd (row (pair (var 0) 3)))) 1)", R), A, "(fault bounds (req true))"),
    ("the end of the tuple in a loop condition", fn("(seq (loop (seq (snd (snd (row (pair (var 0) 3)))) 0) 1 unit) 1)", R), A, "refused"),
    ("idx on rows", fn("(idx (pair (var 0) 1))", R), A, "refused"),
    ("row on arr", fn("(row (pair (var 0) 1))", "(arr 0 255)"), "(arr 1 2)", "refused"),
    ("perm on rows", fn("1", R, ens="(perm (var 0) (var 0))"), A, "refused"),
    ("collect of structs", fn("(len (collect 0 255 (pair (row (pair (var 0) 1)) unit)))", R), A, "refused"),
    ("store on rows", fn("(seq (store (var 0) (pair 1 3)) 1)", R), A, "refused"),
    ("storerow on arr", fn("(seq (storerow (var 0) () (pair 1 3)) 1)", "(arr 0 255)"), "(arr 1 2)", "refused"),
    ("storerow whole", fn("(seq (storerow (var 0) () (pair 1 (pair 9 (pair 8 unit)))) (var 0))", R, R), A, "(done ((arr 1 9 3) (arr 4 8 6)) (req true) (ens true))"),
    ("storerow way 0", fn("(seq (storerow (var 0) (0) (pair 1 9)) (var 0))", R, R), A, "(done ((arr 1 9 3) (arr 4 5 6)) (req true) (ens true))"),
    ("storerow way 1", fn("(seq (storerow (var 0) (1) (pair 1 (pair 9 unit))) (var 0))", R, R), A, "(done ((arr 1 2 3) (arr 4 9 6)) (req true) (ens true))"),
    ("storerow way 1 0", fn("(seq (storerow (var 0) (1 0) (pair 1 9)) (var 0))", R, R), A, "(done ((arr 1 2 3) (arr 4 9 6)) (req true) (ens true))"),
    ("storerow way 1 1, which is unit", fn("(seq (storerow (var 0) (1 1) (pair 1 unit)) (var 0))", R, R), A, "refused"),
    ("storerow way 0 0, into an integer", fn("(seq (storerow (var 0) (0 0) (pair 1 9)) (var 0))", R, R), A, "refused"),
    ("storerow way 2", fn("(seq (storerow (var 0) (2) (pair 1 9)) (var 0))", R, R), A, "refused"),
    ("storerow value outside of the range", fn("(seq (storerow (var 0) (1 0) (pair 1 100)) (var 0))", R, R), A, "refused"),
    ("storerow value of another shape", fn("(seq (storerow (var 0) (0) (pair 1 (pair 1 unit))) (var 0))", R, R), A, "refused"),
    ("storerow into pair of places", fn("(seq (storerow (pair (var 0) (var 0)) (0) (pair 1 1)) (var 0))", R, R), A, "refused"),
    ("elem of rows", fn(f"(seq (call 1 unit (pair (elem (var 0) 1) unit)) (var 0))", R, R, "(int 0 9)") + " " + fn("1", muts=B), A, "refused"),
    ("elem of rows as a struct", fn(f"(seq (call 1 unit (pair (elem (var 0) 1) unit)) (var 0))", R, R, "(int 0 9)") + " " + fn("1", muts=P), A, "refused"),
    ("spec row, right type", fn("1", R, ens=f"(eq (fst (snd (row {P} (var 0) 1))) 5)"), A, "(done (1) (req true) (ens true))"),
    ("spec row, out of bounds is 0", fn("1", R, ens=f"(and (eq (fst (snd (row {P} (var 0) 3))) 0) (eq (fst (row {P} (var 0) -1)) 0))"), A, "(done (1) (req true) (ens true))"),
    ("spec row, other ranges", fn("1", R, ens="(eq (fst (snd (row (pair (int 7 7) (pair (int 0 0) unit)) (var 0) 1))) 5)"), A, "(done (1) (req true) (ens true))"),
    ("spec row, another shape", fn("1", R, ens="(eq (fst (row (pair (int 0 1) unit) (var 0) 1)) 2)"), A, "refused"),
    ("spec row, swapped shape", fn("1", f"(rows (pair {B} (pair (pair {B} unit) unit)))", ens=f"(eq (fst (row (pair (pair {B} unit) (pair {B} unit)) (var 0) 1)) 2)"), A, "refused"),
    ("spec idx on rows", fn("1", R, ens="(eq (idx (var 0) 1) 2)"), A, "refused"),
    ("spec row on arr", fn("1", "(arr 0 9)", ens=f"(eq (row {B} (var 0) 1) 2)"), "(arr 1 2)", "refused"),
    ("same", fn("1", R + " " + R, ens="(same (var 0) (var 1))"), A + " (arr 1 2 3) (arr 4 5 7)", "(done (1) (req true) (ens false))"),
    ("same 2", fn("1", R + " " + R, ens="(same (var 0) (var 1))"), A + " " + A, "(done (1) (req true) (ens true))"),
    ("same with arr", fn("1", R + " (arr 0 9)", ens="(same (var 0) (var 1))"), A + " (arr 1 2 3)", "refused"),
    ("same with other shapes", fn("1", R + f" (rows (pair {B} (pair {B} (pair {B} unit))))", ens="(same (var 0) (var 1))"), A + " (arr) (arr) (arr)", "refused"),
    ("ite with a bad type", fn(f"(seq (ite (rows unit) 1 (fillrows unit (pair unit 1)) (fillrows unit (pair unit 2))) 1)"), "", "refused"),
    ("ite with rows of a sum", fn(f"(ite (rows (sum unit unit)) 1 (ret (rows (sum unit unit)) 1) 2)"), "", "refused"),
    ("ret typed as bad rows", fn(f"(seq (ite (rows unit) 1 (ret (rows unit) 1) (ret (rows unit) 2)) 3)"), "", "any"),
    ("inl with bad rows", fn(f"(case {B} (inl (rows unit) 4) (var 0) (var 1) (var 0) 3)", locals=f"{B} {R}"), "", "refused"),
    ("inl with rows", fn(f"(case {B} (inl {R} 4) (var 0) (var 1) (var 0) 3)", locals=f"{B} {R}"), "", "(done (4) (req true) (ens true))"),
    ("inl with rows of arr", fn(f"(seq (inl (rows (arr 0 1)) 4) 3)"), "", "any"),
    ("columns of different lengths", fn("1", R), "(arr 1 2) (arr 1)", "?"),
    ("assign with other ranges", fn("(seq (assign (var 1) (var 0)) 1)", R, locals=f"(rows (pair (int 0 9) (pair (int -9 9) unit)))"), A, "refused"),
    ("assign to wider ranges", fn("(seq (assign (var 1) (var 0)) 1)", R, locals=f"(rows (pair (int 0 999) (pair (int -9 9) unit)))"), A, "(done (1) (req true) (ens true))"),
    ("(a[1], b[1]).0 with a short b", fn("(fst (fst (pair (row (pair (var 0) 2)) (row (pair (var 1) 2)))))", R + " " + R), A + " (arr 1) (arr 1)", "(fault bounds (req true))"),
    ("(a[1], b[1]) under at", fn("(at 3 (fst (at 4 (fst (at 5 (pair (row (pair (var 0) 2)) (row (pair (var 1) 2))))))))", R + " " + R), A + " (arr 1) (arr 1)", "(fault bounds (req true))"),
    ("types with 0 left out", fn("1", "(rows (pair (int 5 9) unit))"), "(arr 5)", "refused or fine"),
]
TREE = os.path.join(WORK, "t.tree")
bad = 0
for name, fs, args, want in T:
    open(TREE, "w").write(f"(program {fs})")
    t = sh(TROTHCK, "types", TREE)
    if t.returncode: got = "refused" + (f" [{t.returncode} {t.stderr.strip()[:90]}]" if t.returncode != 1 else "")
    else: got = sh(TROTHCK, "run", TREE, input=f"(run 0 1000 ({args}))\n")
    if not isinstance(got, str): got = got.stdout.strip() or got.stderr.strip()
    ok = got.split(" [")[0] == want
    bad += not ok
    print("ok " if ok else "LOOK", name, "|", got, "" if ok else f"| expected {want}")
print(len(T), "trees,", bad, "to look at")
