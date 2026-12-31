#!/usr/bin/env python3
"""Source trees written by hand, given to `trothck types` and, where it accepts them, `trothck run`, next to what SOURCE.md says about them."""
import os, sys
from compare import TROTHCK, WORK, sh
B, P = "(int 0 255)", "(pair (int 0 255) (pair (int -9 9) unit))"
R = f"(rows {P})"
LEN = "(int 0 9223372036854775807)"
A = "(arr 1 2 3) (arr 4 5 6)"  # [(1, 4), (2, 5), (3, 6)]


def fn(body, params="", ret=B, locals="", req="1", ens="1", muts="", rest=""):
    return f"(fn f (params {params}) (muts {muts}) (locals {locals}) (ret {ret}) (req {req}) (ens {ens}) {rest}{body})"


T = [
    # name, functions, arguments of a run of function 0, expected: "refused" or the answer
    ("rows of unit", fn("1", "(rows unit)"), "", "refused"),
    ("rows of nothing in a pair", fn("1", "(rows (pair unit unit))"), "", "refused"),
    ("rows of arr", fn("1", "(rows (arr 0 1))"), "", "refused"),
    ("rows of sum", fn("(len (var 0))", f"(rows (sum {B} {B}))", LEN), "(arr 0 1) (arr 7 0) (arr 0 8)", "(done (2) (req true) (ens true))"),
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
    ("perm on rows", fn("1", R, ens="(perm (var 0) (var 0))"), A, "(done (1) (req true) (ens true))"),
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
    ("elem of rows as an integer", fn(f"(seq (call 1 unit (pair (elem (var 0) 1) unit)) (var 0))", R, R, "(int 0 9)") + " " + fn("1", muts=B), A, "refused"),
    ("elem of rows as a struct", fn(f"(seq (call 1 unit (pair (elem (var 0) 1) unit)) (var 0))", R, R, "(int 0 9)") + " " + fn("1", muts=P), A, "(done ((arr 1 2 3) (arr 4 5 6)) (req true) (ens true))"),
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
    ("rows of a sum of nothing", fn("(len (var 0))", "(rows (sum unit unit))", LEN), "(arr 0 1 1)", "(done (3) (req true) (ens true))"),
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
# Enums in elements, literals, elements and parts as arguments, permutations.
U = f"(sum {B} {P})"  # columns: tag, B, first of P, second of P
RU = f"(rows {U})"
AU = "(arr 0 1 1) (arr 7 0 0) (arr 0 8 9) (arr 0 -1 -2)"  # [inl 7, inr (8, -1), inr (9, -2)]
SET = lambda t, v: fn(f"(seq (assign (var 0) {v}) 1)", muts=t)
X, Y, I = "(0)", "(1 0)", "(int 0 9)"


def call(places, tys, body="1", params=f"{R}", locals=f"{I} {I}", ret=R, before="(seq (assign (var 1) 0) (assign (var 2) 1))"):
    """`before`, then a call of function 1 with these places, and then the array."""
    ps = "unit"
    for p in reversed(places): ps = f"(pair {p} {ps})"
    return fn(f"(seq {before} (seq (call 1 unit {ps}) (var 0)))", params, ret, locals) + " " + fn(body, muts=tys)


def swap(t): return f"(seq (assign (var 2) (var 0)) (seq (assign (var 0) (var 1)) (seq (assign (var 1) (var 2)) 1)))"


def called(places, t, **k):
    text = call(places, f"{t} {t}", swap(t), **k)
    i = text.rindex("(locals )")
    return text[:i] + f"(locals {t})" + text[i + 9:]


def perm(t, u, args, ens="(perm (var 0) (var 1))"): return fn("1", f"{t} {u}", ens=ens), args


T += [
    # A payload in a column of an element can't exclude 0, on either side, also deeper.
    ("a payload without 0 on the right", fn("1", f"(rows (sum {B} (int 5 9)))"), "", "refused"),
    ("a payload without 0 on the left", fn("1", f"(rows (sum (int -9 -1) {B}))"), "", "refused"),
    ("a payload without 0 in a local", fn("1", locals=f"(rows (pair {B} (sum unit (pair (int 1 1) unit))))"), "", "refused"),
    ("a payload without 0 in a fill", fn(f"(len (fillrows (sum (int 5 9) {B}) (pair (inl {B} 5) 2)))", ret=LEN), "", "refused"),
    ("a payload without 0 in a literal", fn(f"(len (collectrows (sum (int 5 9) {B}) (pair (inl {B} 5) unit)))", ret=LEN), "", "refused"),
    ("read a sum", fn(f"(case {B} (row (pair (var 0) 1)) (var 1) (var 2) (var 1) (fst (var 2)))", RU, locals=f"{B} {P}"), AU, "(done (8) (req true) (ens true))"),
    ("read a sum too far", fn(f"(case {B} (row (pair (var 0) 3)) (var 1) (var 2) 1 2)", RU, locals=f"{B} {P}"), AU, "(fault bounds (req true))"),
    ("read a sum, wrong side types", fn(f"(case {B} (row (pair (var 0) 1)) (var 2) (var 1) 1 2)", RU, locals=f"{B} {P}"), AU, "refused"),
    ("store a sum clears the other side", fn(f"(seq (storerow (var 0) () (pair 1 (inl {P} 5))) (var 0))", RU, RU), AU, "(done ((arr 0 0 1) (arr 7 5 0) (arr 0 0 9) (arr 0 0 -2)) (req true) (ens true))"),
    ("a way into a sum", fn(f"(seq (storerow (var 0) (0) (pair 1 5)) (var 0))", RU, RU), AU, "refused"),
    ("outside of an array is a left value", fn("1", RU, ens=f"(case (row {U} (var 0) 3) (eq (arg 0) 0) 0)"), AU, "(done (1) (req true) (ens true))"),
    ("same sums", fn("1", RU, ens=f"(same (row {U} (var 0) 0) (inl 7))"), AU, "(done (1) (req true) (ens true))"),
    ("same sums, other side", fn("1", RU, ens=f"(same (row {U} (var 0) 0) (inr (pair 0 (pair 0 unit))))"), AU, "(done (1) (req true) (ens false))"),
    # Literals.
    ("literal", fn(f"(collectrows {P} (pair (pair 1 (pair 2 unit)) (pair (pair 3 (pair 4 unit)) unit)))", ret=R), "", "(done ((arr 1 3) (arr 2 4)) (req true) (ens true))"),
    ("literal of a sum", fn(f"(collectrows {U} (pair (inr {B} (pair 3 (pair 4 unit))) (pair (inl {P} 6) unit)))", ret=RU), "", "(done ((arr 1 0) (arr 0 6) (arr 3 0) (arr 4 0)) (req true) (ens true))"),
    ("literal of nothing", fn(f"(collectrows {P} unit)", ret=R), "", "refused"),
    ("literal of units", fn(f"(collectrows unit (pair unit unit))", ret="(rows unit)"), "", "refused"),
    ("literal of two types", fn(f"(collectrows {P} (pair (pair 1 (pair 2 unit)) (pair 3 unit)))", ret=R), "", "refused"),
    ("literal of no tuple", fn(f"(collectrows {P} 3)", ret=R), "", "refused"),
    ("literal with an open end", fn(f"(collectrows {P} (pair (pair 1 (pair 2 unit)) 3))", ret=R), "", "refused"),
    ("literal outside of the range", fn(f"(collectrows {P} (pair (pair 1 (pair 10 unit)) unit))", ret=R), "", "refused"),
    ("literal of arrays", fn(f"(len (collectrows (arr 0 9) (pair (collect 0 9 (pair 1 unit)) unit)))"), "", "refused"),
    ("literal of integers as rows", fn(f"(len (collectrows {B} (pair 1 (pair 2 unit))))", ret=LEN), "", "(done (2) (req true) (ens true))"),
    ("literal with itself", fn(f"(seq (assign (var 0) (collectrows {P} (pair (row (pair (var 0) 2)) (pair (row (pair (var 0) 0)) unit)))) (var 0))", R, R), A, "(done ((arr 3 1) (arr 6 4)) (req true) (ens true))"),
    # Elements and parts as arguments. Variables 1 and 2 are the indices 0 and 1.
    ("swap elements", called(["(elem (var 0) 1)", "(elem (var 0) 2)"], P), A, "(done ((arr 2 1 3) (arr 5 4 6)) (req true) (ens true))"),
    ("swap elements with ()", called(["(elem (var 0) 1 ())", "(elem (var 0) 2 ())"], P), A, "(done ((arr 2 1 3) (arr 5 4 6)) (req true) (ens true))"),
    ("swap an element with itself", called(["(elem (var 0) 1)", "(elem (var 0) 1)"], P), A, "(fault assert (req true))"),
    ("swap a field", called([f"(elem (var 0) 1 {X})", f"(elem (var 0) 2 {X})"], B), A, "(done ((arr 2 1 3) (arr 4 5 6)) (req true) (ens true))"),
    ("the same field twice", called([f"(elem (var 0) 1 {X})", f"(elem (var 0) 1 {X})"], B), A, "(fault assert (req true))"),
    ("rest of the tuple", called([f"(elem (var 0) 1 (1))", f"(elem (var 0) 2 (1))"], "(pair (int -9 9) unit)"), A, "(done ((arr 1 2 3) (arr 5 4 6)) (req true) (ens true))"),
    ("the end of the tuple", call([f"(elem (var 0) 1 (1 1))"], "unit"), A, "refused"),
    ("a way too long", call([f"(elem (var 0) 1 (0 0))"], B), A, "refused"),
    ("a field with another range", call([f"(elem (var 0) 1 {X})"], "(int 0 256)"), A, "refused"),
    ("a field and its whole", call([f"(elem (var 0) 1)", f"(elem (var 0) 1 {X})"], f"{P} {B}"), A, "(fault assert (req true))"),
    ("a field and its whole, the other way", call([f"(elem (var 0) 1 {X})", f"(elem (var 0) 1)"], f"{B} {P}"), A, "(fault assert (req true))"),
    ("a field and another element", call([f"(elem (var 0) 1 {X})", f"(elem (var 0) 2)"], f"{B} {P}", "(seq (assign (var 0) 9) (seq (assign (var 1) (pair 7 (pair 8 unit))) 1))"), A, "(done ((arr 9 7 3) (arr 4 8 6)) (req true) (ens true))"),
    ("two fields of one element", call([f"(elem (var 0) 1 {X})", f"(elem (var 0) 1 {Y})"], f"{B} (int -9 9)", "(seq (assign (var 0) 9) (seq (assign (var 1) 8) 1))"), A, "(done ((arr 9 2 3) (arr 8 5 6)) (req true) (ens true))"),
    ("a tail and a field in it", call([f"(elem (var 0) 1 (1))", f"(elem (var 0) 1 {Y})"], f"(pair (int -9 9) unit) (int -9 9)"), A, "(fault assert (req true))"),
    ("an element and its array", call([f"(elem (var 0) 1 {X})", f"(var 0)"], f"{B} {R}"), A, "refused"),
    ("the array and its element", call([f"(var 0)", f"(elem (var 0) 1 {X})"], f"{R} {B}"), A, "refused"),
    ("an element and its index", call([f"(elem (var 0) 1 {X})", f"(var 1)"], f"{B} {I}"), A, "refused"),
    ("the index and its element", call([f"(var 1)", f"(elem (var 0) 1 {X})"], f"{I} {B}"), A, "refused"),
    ("an element of an element", call([f"(elem (elem (var 0) 1) 2)"], B), A, "refused"),
    ("fst of an element", call([f"(fst (elem (var 0) 1))"], B), A, "refused"),
    ("assign to an element", fn(f"(seq (assign (elem (var 0) 1 {X}) 3) (var 0))", R, R, I), A, "refused"),
    ("case into an element", fn(f"(seq (case unit (inl unit 3) (elem (var 0) 1 {X}) unit unit unit) (var 0))", R, R, I), A, "refused"),
    ("a field outside", call([f"(elem (var 0) 1 {X})"], B, before="(assign (var 1) 3)"), A, "(fault bounds (req true))"),
    ("bounds before assert", call([f"(elem (var 0) 1 {X})"] * 2 + [f"(elem (var 0) 2 {X})"], f"{B} {B} {B}", before="(seq (assign (var 1) 0) (assign (var 2) 3))"), A, "(fault bounds (req true))"),
    ("a sum element", call(["(elem (var 0) 1)"], U, f"(seq (assign (var 0) (inr {B} (pair 1 (pair 2 unit)))) 1)", params=RU, ret=RU), AU, "(done ((arr 1 1 1) (arr 0 0 0) (arr 1 8 9) (arr 2 -1 -2)) (req true) (ens true))"),
    ("into a sum element", call(["(elem (var 0) 1 (0))"], B, params=RU, ret=RU), AU, "refused"),
    ("a way on integers", call(["(elem (var 0) 1 (0))"], B, params="(arr 0 255)", ret="(arr 0 255)"), "(arr 1 2)", "refused"),
    ("the way () on integers", call(["(elem (var 0) 1 ())"], B, "(seq (assign (var 0) 9) 1)", params="(arr 0 255)", ret="(arr 0 255)"), "(arr 1 2)", "(done ((arr 9 2)) (req true) (ens true))"),
    ("a way with 2", call(["(elem (var 0) 1 (2))"], B), A, "refused"),
    ("a way without a list", call(["(elem (var 0) 1 0)"], B), A, "refused"),
    # Permutations.
    ("perm, rows turned around", *perm(R, R, "(arr 1 2 3) (arr 4 5 6) (arr 3 2 1) (arr 6 5 4)"), "(done (1) (req true) (ens true))"),
    ("perm, only the columns", *perm(R, R, "(arr 1 2) (arr 1 2) (arr 1 2) (arr 2 1)"), "(done (1) (req true) (ens false))"),
    ("perm, not equally often", *perm(R, R, "(arr 1 1 2) (arr 1 1 2) (arr 1 2 2) (arr 1 2 2)"), "(done (1) (req true) (ens false))"),
    ("perm, a shorter one", *perm(R, R, "(arr 1 1) (arr 1 1) (arr 1) (arr 1)"), "(done (1) (req true) (ens false))"),
    ("perm, empty", *perm(R, R, "(arr) (arr) (arr) (arr)"), "(done (1) (req true) (ens true))"),
    ("perm, sums with 0 on both sides", *perm(RU, RU, "(arr 0 1) (arr 0 0) (arr 0 0) (arr 0 0) (arr 1 0) (arr 0 0) (arr 0 0) (arr 0 0)"), "(done (1) (req true) (ens true))"),
    ("perm, sums that differ in the tag", *perm(RU, RU, "(arr 0 1) (arr 0 0) (arr 0 0) (arr 0 0) (arr 1 1) (arr 0 0) (arr 0 0) (arr 0 0)"), "(done (1) (req true) (ens false))"),
    ("perm, other ranges", *perm(R, f"(rows (pair (int 0 9) (pair (int 0 9) unit)))", "(arr 1 2) (arr 3 4) (arr 2 1) (arr 4 3)"), "(done (1) (req true) (ens true))"),
    ("perm, another shape", *perm(R, f"(rows (pair (pair {B} unit) (pair {B} unit)))", "(arr 1) (arr 1) (arr 1) (arr 1)"), "refused"),
    ("perm, more columns", *perm(R, f"(rows (pair {B} (pair {B} (pair {B} unit))))", "(arr) (arr) (arr) (arr) (arr)"), "refused"),
    ("perm, rows and integers", *perm(R, "(arr 0 9)", "(arr 1) (arr 1) (arr 1)"), "refused"),
    ("perm, rows of one integer and integers", *perm(f"(rows (pair {B} unit))", "(arr 0 9)", "(arr 1) (arr 1)"), "refused"),
    ("perm of an element", *perm(R, R, "(arr) (arr) (arr) (arr)", f"(perm (row {P} (var 0) 1) (var 1))"), "refused"),
    ("perm of tuples of arrays", *perm(R, R, "(arr) (arr) (arr) (arr)", f"(perm (pair (var 0) unit) (pair (var 1) unit))"), "refused"),
    ("perm under a case", fn("1", f"(sum {R} {R}) {R}", ens="(case (var 0) (perm (arg 0) (var 1)) (not (perm (arg 0) (var 1))))"), "0 (arr 1) (arr 2) (arr) (arr) (arr 1) (arr 2)", "(done (1) (req true) (ens true))"),
    ("perm of an ite", fn("1", f"{R} {R}", ens="(perm (ite 0 (var 0) (var 1)) (var 1))"), "(arr 1) (arr 2) (arr 3) (arr 4)", "(done (1) (req true) (ens true))"),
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
