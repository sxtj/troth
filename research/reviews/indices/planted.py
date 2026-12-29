#!/usr/bin/env python3
"""Plants bugs in tree.rs and interp.rs, and reports whether oracle.py notices.

    python3 tools/limit.py --seconds 400 4 python3 research/reviews/indices/planted.py COPY [NAME..]

COPY is a copy of the repository with interp.rs of this folder in crates/troth/examples/. Its files are changed and put back.
OLD and TROTHCK as for oracle.py.
"""
import os, subprocess, sys

COPY = sys.argv[1]
HERE = os.path.dirname(os.path.abspath(__file__))
TREE, INTERP = "tree.rs", "interp.rs"
BUGS = [
    ("nothing", TREE, "", ""),
    ("|| as ==>", TREE, "let join = if *op == BinOp::Or { Spec::Or } else { Spec::Imp };", "let join = Spec::Imp;"),
    ("==> as ||", TREE, "let join = if *op == BinOp::Or { Spec::Or } else { Spec::Imp };",
     "let join = if *op != BinOp::And { Spec::Or } else { Spec::Imp };"),
    ("one trivial arm is enough", TREE, "Spec::Case(_, p, q) => trivial(p) && trivial(q),", "Spec::Case(_, p, q) => trivial(p) || trivial(q),"),
    ("no lo..hi", TREE, "Kind::Quant { lo, hi, .. } => &[lo, hi],", "Kind::Quant { .. } => &[],"),
    ("no lo", TREE, "Kind::Quant { lo, hi, .. } => &[lo, hi],", "Kind::Quant { hi, .. } => &[hi],"),
    ("no value of match", TREE, "Kind::If(a, ..) | Kind::Match(a, _) => &[a],", "Kind::If(a, ..) => &[a],\n            Kind::Match(..) => &[],"),
    ("no arguments", TREE, "Kind::Tuple(es) | Kind::Variant(_, es) | Kind::SpecCall(_, es) => &es.iter().collect::<Vec<_>>(),",
     "Kind::SpecCall(..) => &[],\n            Kind::Tuple(es) | Kind::Variant(_, es) => &es.iter().collect::<Vec<_>>(),"),
    ("no body of spec fn", TREE, "(Spec::App(p, _), _) if *p == Spec::Lit(1) => TRUE,", "(Spec::App(..), _) => TRUE,"),
    ("no lower bound", TREE, "let above = Spec::Cmp(Cmp::Le, Spec::Lit(0).into(), i.clone().into());", "let above = Spec::Lit(1);"),
    ("<= length", TREE, "let below = Spec::Cmp(Cmp::Lt, i.into()", "let below = Spec::Cmp(Cmp::Le, i.into()"),
    ("no index in an index", TREE, "Kind::Bin(_, a, b) | Kind::Index(a, b) => &[a, b],", "Kind::Bin(_, a, b) => &[a, b],\n            Kind::Index(a, _) => &[a],"),
    ("a level too many under all", TREE, "(Spec::All(lo.into(), hi.into(), p.into()), Size::join(&[n, m, k.form()]))",
     "(Spec::All(lo.into(), hi.into(), Spec::All(Spec::Lit(0).into(), Spec::Lit(1).into(), p.into()).into()), Size::join(&[n, m, k.form()]))"),
    ("a level too few in arms", TREE, "None => self.spec_choose(Spec::Arg(0), field, arms, variants, frame, translate),",
     "None => { let top = frame.args.pop(); let out = self.spec_choose(Spec::Arg(0), field, arms, variants, frame, translate); frame.args.extend(top); out }"),
    ("requires has no prove", TREE, "if p != Spec::Lit(1) {\n                self.count", "if false && p != Spec::Lit(1) {\n                self.count"),
    ("invariant without condition", TREE, "self.clauses(invariants, Self::claim)?", "self.clauses(invariants, Self::spec)?"),
    ("quantifier stops early", INTERP, "value = !forall;", "return Ok(Value::Bool(!forall));"),
    ("stale flag", INTERP, "self.outside = false;\n            if", "if"),
]
env = {**os.environ, "TROTH": f"{COPY}/target/release/troth", "INTERP": f"{COPY}/target/release/examples/interp"}
for name, file, old, new in (b for b in BUGS if not sys.argv[2:] or b[0] in sys.argv[2:]):
    path = f"{COPY}/crates/troth/src/{file}"
    text = open(path).read()
    assert not old or text.count(old) == 1, name
    try:
        open(path, "w").write(text.replace(old, new) if old else text)
        built = subprocess.run(["cargo", "build", "--release", "--bins", "--examples"], cwd=COPY, capture_output=True, text=True)
        assert built.returncode == 0, built.stderr
        out = {m: subprocess.run([sys.executable, f"{HERE}/oracle.py", m, "0", n], env=env, capture_output=True, text=True)
               for m, n in (("run", "150"), ("prove", "40"))}
    finally:
        open(path, "w").write(text)
    said = {m: o.stdout.strip().rsplit(" ", 1)[-1] if o.returncode in (0, 1) and o.stdout else o.stderr[-300:] for m, o in out.items()}
    print(f"{name:32} programs with a disagreement: run {said['run']} of 150, prove {said['prove']} of 40", flush=True)
