#!/usr/bin/env python3
"""Plants one bug at a time and says which tests or proofs notice.

    python3 tools/limit.py --seconds 600 6 python3 research/reviews/mut/planted.py [--oracle] [NAME..]

Without names, all of them. `--oracle` also runs pairs.py and oracle.py, which aren't part of `cargo test`. Needs a clean
`crates/` and `formal/`. If it is killed, a bug may be left in the files: `git checkout crates formal`, and build
again. Exit code 1 if nothing notices a bug, or if a test fails without any.
"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
SRC = "crates/troth/src/"

# name: what it does, then (file, old text, new text)..
BUGS = {
    # In what the interpreter and the tree share, so that comparing them can't show it.
    "places-reversed": ("the places of a call are in the opposite order",
        (SRC + "types.rs", "A::Borrow(p) if *by_ref => places.push(self.borrow(p, ty, &places)?)", "A::Borrow(p) if *by_ref => places.insert(0, self.borrow(p, ty, &places)?)")),
    "values-reversed": ("the arguments by value are reversed in a call that has places",
        (SRC + "types.rs", "            Ok((Kind::Call(id, xs, places), sig.ret.clone()))", "            if !places.is_empty() { xs.reverse(); }\n            Ok((Kind::Call(id, xs, places), sig.ret.clone()))")),
    "refs-reversed": ("the `&mut` parameters of a function are in the opposite order",
        (SRC + "types.rs", "vals.iter().chain(&refs).map(", "vals.iter().chain(refs.iter().rev()).map(")),
    "final-first": ("`final(x)` is always the first `&mut` parameter, if the types agree",
        (SRC + "types.rs", "(Kind::Final(v), math(&self.vars[v].ty))", "(Kind::Final(if self.vars[v].ty == self.vars[self.vals].ty { self.vals } else { v }), math(&self.vars[v].ty))")),
    "outer-variable": ("`&mut x` takes the outermost `x`, if the types agree",
        (SRC + "types.rs", "        if place.index.is_some() {\n            let message = \"an element", "        let (mut place, ty) = (place, ty);\n        let name = self.vars[place.var].name.clone();\n        if let Some(o) = self.scope.iter().copied().find(|&v| self.vars[v].name == name) && self.vars[o].ty == self.vars[place.var].ty && self.vars[o].mutable { place.var = o; }\n        if place.index.is_some() {\n            let message = \"an element")),
    "first-like-field": ("`&mut s.y` takes the first field with the type of `y`",
        (SRC + "types.rs", "        // One is the other, or a part of it.", "        let mut place = place;\n        if let [i] = place.path[..] && let Ty::Struct(s) = &place.var_ty { let fs = &self.env.structs[*s].fields; place.path = vec![fs.iter().position(|f| f.1 == fs[i].1).unwrap()]; }\n        // One is the other, or a part of it.")),
    "old-in-prove": ("`old(x)` of a `&mut` parameter is the current value in `prove` and invariants",
        (SRC + "types.rs", "(Kind::Old(v), math(&self.vars[v].ty))", "(if self.mode == Mode::Ghost && self.is_ref(v) { Kind::Var(v) } else { Kind::Old(v) }, math(&self.vars[v].ty))")),
    "old-is-final": ("`old(x)` is the final value in `ensures` if the function has a result",
        (SRC + "types.rs", "(Kind::Old(v), math(&self.vars[v].ty))", "(if self.mode == Mode::Ensures && self.is_ref(v) && self.ret != UNIT { Kind::Final(v) } else { Kind::Old(v) }, math(&self.vars[v].ty))")),
    "old-first": ("`old(x)` is always the first `&mut` parameter, if the types agree",
        (SRC + "types.rs", "(Kind::Old(v), math(&self.vars[v].ty))", "(Kind::Old(if self.is_ref(v) && self.vars[v].ty == self.vars[self.vals].ty { self.vals } else { v }), math(&self.vars[v].ty))")),
    "unit-ensures": ("`ensures` is lost if the function has no result",
        (SRC + "tree.rs", "ens: self.clauses(&f.ensures)?,", "ens: self.clauses(if f.ret == UNIT { &[] } else { &f.ensures })?,")),
    "arguments-order": ("`troth run` takes the arguments in the order of the variables",
        (SRC + "types.rs", "order: f.params.iter().filter_map(number).collect(),", "order: (0..f.params.iter().filter_map(number).count()).collect(),")),
    # What is refused.
    "overlap-neighbour": ("a place is compared only with the one before it",
        (SRC + "types.rs", "others.iter().find(overlaps)", "others.last().filter(overlaps)")),
    "overlap-by-value": ("places in a `mut` parameter may overlap",
        (SRC + "types.rs", "|q: &&Place| q.var == place.var &&", "|q: &&Place| q.var == place.var && !(q.var < self.vals) &&")),
    "array-type": ("the elements of an array for a `&mut` parameter may have any type",
        (SRC + "types.rs", "        if ty != *want {\n            let (want, found) = (self.env.show(want), self.env.show(&ty));\n            let message =\n                format!(\"a `&mut", "        if ty != *want && !matches!((&ty, want), (Ty::Arr(_), Ty::Arr(_))) {\n            let (want, found) = (self.env.show(want), self.env.show(&ty));\n            let message =\n                format!(\"a `&mut")),
    "shadowed-ref": ("a local variable may hide a `&mut` parameter in a function with `ensures`",
        (SRC + "types.rs", "self.vars[..self.params].iter().any(|p| p.name == name.name)", "self.vars[..self.vals].iter().any(|p| p.name == name.name)")),
    "short-circuit": ("a call with `&mut` may stand on the right of `&&`",
        (SRC + "types.rs", "if !spec && let Some(code) = self.no_call {", "if !spec && let Some(code) = self.no_call && !(code == \"call-in-short-circuit\" && args.iter().any(|a| matches!(a.kind, A::Borrow(_)))) {")),
    # Between the typed program and the tree, or the tree and its text.
    "last-step": ("the tree drops the last step of a place that is three deep",
        (SRC + "tree.rs", "place.path.iter().fold(", "place.path.iter().take(if place.path.len() > 2 { 2 } else { 9 }).fold(")),
    "invariant-old": ("`old(x)` is the current value in the invariant of a loop",
        (SRC + "tree.rs", "Kind::Old(x) => return leaf(Spec::Old(*x)),", "Kind::Old(x) => return leaf(if LOOP.load(std::sync::atomic::Ordering::SeqCst) { Spec::Var(*x) } else { Spec::Old(*x) }),"),
        (SRC + "tree.rs", "let inv = self.clauses(invariants)?;", "LOOP.store(true, std::sync::atomic::Ordering::SeqCst); let inv = self.clauses(invariants); LOOP.store(false, std::sync::atomic::Ordering::SeqCst); let inv = inv?;"),
        (SRC + "tree.rs", "const BOOL: Ty", "static LOOP: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);\nconst BOOL: Ty")),
    "callees": ("a call with places isn't among the calls of a function",
        ("crates/core/src/source.rs", "        if let Exp::Call(f, ..) = self {\n            out.push(*f);", "        if let Exp::Call(f, _, Place::Unit) = self {\n            out.push(*f);")),
    "renumber": ("a call with places keeps its number in the program of the proved functions",
        ("crates/core/src/source.rs", "        if let Exp::Call(f, ..) = self {\n            *f = new_index(*f);", "        if let Exp::Call(f, _, Place::Unit) = self {\n            *f = new_index(*f);")),
    "too-many-parts": ("the limit on variables doesn't count final values",
        (SRC + "tree.rs", "if all.len() > MAX_VARS {", "if all.iter().filter(|n| !n.starts_with(\"final(\")).count() > MAX_VARS {")),
    # The interpreter.
    "reborrow": ("a place in a `&mut` parameter that is itself a field loses the way to it",
        (SRC + "interp.rs", "            Var::Ref(a) => a.clone(),\n        };\n        a.path.extend(&place.path);", "            Var::Ref(a) => a.clone(),\n        };\n        if !place.path.is_empty() { a.path.clear(); }\n        a.path.extend(&place.path);")),
    # The reader and the checker.
    "reader-vals": ("`trothck` takes the `&mut` parameters for the ones by value if there are as many",
        ("formal/Main.lean", "params := ← (ps ++ ms).mapM readSrcTy", "params := ← (if ps.length == ms.length then ms ++ ps else ps ++ ms).mapM readSrcTy")),
    "places-first": ("the semantics reads the places before it evaluates the arguments",
        ("formal/Troth/Source.lean", "    match call f (v.comps ++ (p.read env).comps) with", "    match call f (v.comps ++ (p.read env₀).comps) with"),
        ("formal/Troth/Source.lean", "  | .call f a p, env => (a.run call holds n env).andThen", "  | .call f a p, env₀ => (a.run call holds n env₀).andThen")),
    "values-last": ("the lowering passes the places first",
        ("formal/Troth/Lower.lean", "f (es ++ ys.map .var)), m)", "f (ys.map .var ++ es)), m)")),
    "ensures-offset": ("the lowered `ensures` takes the parts of the result for the final values",
        ("formal/Troth/Lower.lean", "valsFrom (n + f.ret.width) f.refs", "valsFrom n f.refs")),
    "final-is-entry": ("semantics and lowering agree that `final(x)` is the value on entry",
        ("formal/Troth/Source.lean", "f.ens.holds { vars := args.take f.vals ++ outs, old", "f.ens.holds { vars := args, old"),
        ("formal/Troth/Source.lean", "(f.ens.eval { vars := args.take f.vals ++ outs, old", "(f.ens.eval { vars := args, old"),
        ("formal/Troth/Lower.lean", "vars := (valsFrom 0 f.params).take f.vals ++ valsFrom (n + f.ret.width) f.refs", "vars := valsFrom 0 f.params")),
    "outs-untyped": ("an audit doesn't look at the types of the final values",
        ("formal/Troth/Source.lean", "v.hasTy f.ret && argsFit outs f.refs &&", "v.hasTy f.ret &&")),
    "twice-assigned": ("core lets a call assign one variable twice",
        ("formal/Troth/Typing.lean", "(match Γ.get x with | some u => t.sub u | none => false) && !xs.contains x && retsFit Γ xs ts", "(match Γ.get x with | some u => t.sub u | none => false) && retsFit Γ xs ts")),
}


def sh(*command, folder=ROOT):
    return subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")


def noticed(formal, oracle):
    """What fails. A list with nothing in it if nothing does."""
    if formal and (b := sh("lake", "build", folder=f"{ROOT}/formal")).returncode:
        errors = re.findall(r"^error: (\S+?\.lean:\d+)", b.stdout, re.M)
        return ["proofs: " + ", ".join(dict.fromkeys(errors))]
    b = sh("cargo", "test", "-q", "-p", "troth", "--no-run", "--message-format=json")
    if b.returncode:
        sys.exit("doesn't build: " + sh("cargo", "build", "-q", "-p", "troth").stdout[-1500:])
    found = [json.loads(l) for l in b.stdout.splitlines() if l.startswith("{")]
    exes = [(m["target"]["name"], m["executable"]) for m in found if m.get("executable") and m["profile"]["test"]]

    def run(exe):
        p = sh(exe[1], folder=f"{ROOT}/crates/troth")
        names = re.findall(r"^test (\S+) \.\.\. FAILED", p.stdout, re.M)
        return [f"{exe[0]}::{n}" for n in names] or ([f"{exe[0]} stopped"] if p.returncode else [])

    with ThreadPoolExecutor(4) as pool:
        out = sum(pool.map(run, exes), [])
    if oracle:
        assert sh("cargo", "build", "-q", "--release", "-p", "troth").returncode == 0
        here = "research/reviews/mut/"
        for what in (["pairs.py"], ["oracle.py", "run", "0", "150"], ["oracle.py", "prove", "0", "80"]):
            if sh(sys.executable, here + what[0], *what[1:]).returncode:
                out.append("(" + " ".join(what[:2]) + ")")
    return out


def main(args):
    oracle = "--oracle" in args
    names = [a for a in args if a != "--oracle"]
    if sh("git", "diff", "--quiet", "HEAD", "--", "crates", "formal").returncode:
        sys.exit("commit or take back the changes to crates/ and formal/ first")
    bad = False
    for name in names or BUGS:
        what, *changes = BUGS[name]
        before = {f: open(f"{ROOT}/{f}").read() for f, _, _ in changes}
        after = dict(before)
        for f, old, new in changes:
            assert after[f].count(old) == 1, (name, after[f].count(old), old)
            after[f] = after[f].replace(old, new)
        formal = any(f.startswith("formal/") for f in before)
        try:
            for f, text in after.items():
                open(f"{ROOT}/{f}", "w").write(text)
            found = noticed(formal, oracle)
        finally:
            for f, text in before.items():
                open(f"{ROOT}/{f}", "w").write(text)
            if formal:
                assert sh("lake", "build", folder=f"{ROOT}/formal").returncode == 0
        bad |= all(f.startswith("(") for f in found)
        print(f"{name}: {what}\n    {', '.join(found) or 'NOT NOTICED'}", flush=True)
    clean = noticed(False, oracle)
    print("without a bug:", ", ".join(clean) or "all pass")
    return bad or bool(clean)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
