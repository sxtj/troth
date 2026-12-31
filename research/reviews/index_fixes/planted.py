#!/usr/bin/env python3
"""Plants mistakes in how tree.rs makes the conditions, and reports whether oracle.py and hand.py notice.

    python3 tools/limit.py --seconds 115 4 python3 -u research/reviews/index_fixes/planted.py COPY FIRST LAST

COPY is a copy of the repository with ../indices/interp.rs in crates/troth/examples/. Its tree.rs is changed and put back. FIRST and LAST choose
some of the mistakes, so that one job stays short: `0 8`, `8 16` and `16 24` are all.
OLD and TROTHCK as for oracle.py.
"""
import os, subprocess, sys

COPY, FIRST, LAST = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
HERE = os.path.dirname(os.path.abspath(__file__))
SAME = "        _ if p == q => (p, n),\n"
BUGS = [
    ("nothing", "", ""),
    ("arguments of a plain call", "            Kind::Tuple(es) | Kind::Variant", "            Kind::SpecCall(f, _) if self.plain[*f] => &[],\n            Kind::Tuple(es) | Kind::Variant"),
    ("every function is plain after a call", "                call => call,\n", "                call => {\n                    self.plain[*f] = true;\n                    call\n                }\n"),
    ("|| for ==> and back", "let join = if value { Spec::Or }", "let join = if !value { Spec::Or }"),
    ("|| as &&", "self.unless(part, op == BinOp::Or,", "self.unless(part, op == BinOp::Perm,"),
    ("&& as ||", "self.unless(part, op == BinOp::Or,", "self.unless(part, op != BinOp::Perm,"),
    ("a chain of both", "            && *o == op\n", "            && (*o == op || *o == BinOp::Or)\n"),
    ("the last part of a chain", "let mut out = TRUE;\n        // From right", "let mut out = TRUE;\n        parts.remove(0);\n        // From right"),
    ("a part hides what comes after it", "out = both(self.inside(part, frame)?, rest);", "out = self.inside(part, frame)?;\n            if out.0 == Spec::Lit(1) {\n                out = rest;\n            }"),
    ("the guarded one of two", SAME, SAME + "        (_, Spec::Imp(_, r) | Spec::Or(_, r)) if **r == p => (q, m),\n"),
    ("the guarded one of two in a chain", SAME, SAME + "        (_, Spec::Imp(_, r) | Spec::Or(_, r)) if matches!(&**r, Spec::And(r, _) if **r == p) => (q, m),\n"),
    ("the same index of another array", SAME, SAME + "        (Spec::And(a, _), Spec::And(b, _)) if a == b && matches!(**a, Spec::Cmp(..)) => (p, n),\n"),
    ("the same array, another index", SAME, SAME + "        (Spec::And(_, a), Spec::And(_, b)) if matches!((&**a, &**b), (Spec::Cmp(_, _, a), Spec::Cmp(_, _, b)) if a == b) => (p, n),\n"),
    ("elements that aren't integers", "            Kind::Index(from, i) => {\n", "            Kind::Index(from, _) if matches!(ty(self.p, &from.ty), Ty::Rows(_)) => TRUE,\n            Kind::Index(from, i) => {\n"),
    ("the range of a quantifier", "Kind::Quant { lo, hi, .. } => &[lo, hi],", "Kind::Quant { .. } => &[],"),
    ("the value of a match", "Kind::If(a, ..) | Kind::Match(a, _) => &[a],", "Kind::If(a, ..) => &[a],\n            Kind::Match(..) => &[],"),
    ("the condition of an if", "Kind::If(a, ..) | Kind::Match(a, _) => &[a],", "Kind::Match(a, _) => &[a],\n            Kind::If(..) => &[],"),
    ("one trivial arm is enough", "=> trivial(p) && trivial(q),", "=> trivial(p) || trivial(q),"),
    ("an index in an index", "Kind::Bin(_, a, b) | Kind::Index(a, b) => &[a, b],", "Kind::Bin(_, a, b) => &[a, b],\n            Kind::Index(a, _) => &[a],"),
    ("not", "Kind::Neg(a) | Kind::Not(a) | Kind::Len(a)", "Kind::Not(_) => &[],\n            Kind::Neg(a) | Kind::Len(a)"),
    ("0 <= i", "let above = Spec::Cmp(Cmp::Le, Spec::Lit(0).into(), i.clone().into());", "let above = Spec::Lit(1);"),
    ("i <= length", "let below = Spec::Cmp(Cmp::Lt, i.into()", "let below = Spec::Cmp(Cmp::Le, i.into()"),
    ("requires", "            if p != Spec::Lit(1) {\n                *self", "            if false && p != Spec::Lit(1) {\n                *self"),
    ("invariant", "self.clauses(invariants, Self::claim)?", "self.clauses(invariants, Self::spec)?"),
]
env = {**os.environ, "TROTH": f"{COPY}/target/release/troth", "INTERP": f"{COPY}/target/release/examples/interp"}
path = f"{COPY}/crates/troth/src/tree.rs"
text = open(path).read()
for name, old, new in BUGS[FIRST:LAST]:
    assert not old or text.count(old) == 1, (name, text.count(old))
    try:
        open(path, "w").write(text.replace(old, new) if old else text)
        built = subprocess.run(["cargo", "build", "--release", "--bins", "--examples"], cwd=COPY, capture_output=True, text=True)
        assert built.returncode == 0, built.stderr
        ran = subprocess.run([sys.executable, f"{HERE}/oracle.py", "run", "0", "60"], env=env, capture_output=True, text=True)
        said = [l for l in ran.stdout.splitlines() if "programs with a disagreement" in l]
        print(f"{name:40} programs with a disagreement: {said[0].rsplit(' ', 1)[-1] if said else ran.stderr[-300:]} of 60", flush=True)
    finally:
        open(path, "w").write(text)
