#!/usr/bin/env python3
"""Plants one bug at a time in copies of the repository, and says which test or proof notices it first.

    python3 tools/limit.py --seconds 300 6 python3 research/reviews/elements/planted.py DIR [NAME..]

The author of the change wrote this, not the reviewer. DIR is where the copies go. Three run side by side, and are used again
the next time. Without names, all bugs. Run a few at a time, because each takes half a minute. Exit code 1 if nothing notices a bug.
"""
import json, os, queue, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
SRC, SOURCE, LOWER = "crates/troth/src/", "formal/Troth/Source.lean", "formal/Troth/Lower.lean"
OVERLAPS = "                    (Some(i), Some(j)) => {\n                        matches!((&i.kind, &j.kind), (Kind::Int(i), Kind::Int(j)) if i == j)\n                    }\n"
BOUNDS, ASSERT = "  else if !p.parts.all (·.inside env) then some .bounds\n", "  else if (clashes p.parts).any fun (i, j) => (env.get i).toInt == (env.get j).toInt then some .assert\n"
IN_ARGS = "            refs.push(if let Some(i) = index { self.element(a, i, span)? } else { a });"

# name: what it does, then (file, old text, new text)..
BUGS = {
    # The semantics alone.
    "sem-assert-first": ("equal indices count before one that doesn't exist", (SOURCE, BOUNDS + ASSERT, ASSERT + BOUNDS)),
    "sem-no-bounds": ("an element that doesn't exist is no fault", (SOURCE, BOUNDS, "")),
    "sem-no-clash": ("equal indices are no fault, here and in the lowering", (SOURCE, "if p == q then some (i, j) else none", "none")),
    "sem-clash-any": ("indices of different arrays have to differ too", (SOURCE, "if p == q then some (i, j) else none", "some (i, j)")),
    "sem-clash-next": ("only neighbours are compared", (SOURCE, "  | p :: ps => ps.filterMap (fun q", "  | p :: ps => (ps.take 1).filterMap (fun q")),
    "sem-own-array": ("an array and its own element are apart", (SOURCE, "  | .elem p i, q | q, .elem p i => p.meets q || (Place.var i).meets q", "  | .elem _ i, q | q, .elem _ i => (Place.var i).meets q")),
    "sem-own-index": ("an element and its index are apart", (SOURCE, "  | .elem p i, q | q, .elem p i => p.meets q || (Place.var i).meets q", "  | .elem p _, q | q, .elem p _ => p.meets q")),
    "sem-one-way": ("a place overlaps only with its parts, not with what it is a part of", (SOURCE, "(s.isPrefixOf t || t.isPrefixOf s)", "s.isPrefixOf t")),
    "sem-next": ("`apart` compares only neighbours", (SOURCE, "ps.all (!p.overlap ·)", "(ps.take 1).all (!p.overlap ·)")),
    # The lowering alone.
    "low-no-assert": ("the `assert` isn't printed", (LOWER, "((differ C l (clashes p.parts)).then call)", "call")),
    "low-assert-first": ("the `assert` comes before the bounds", (LOWER, "((takeOut l us).then ((differ C l (clashes p.parts)).then call))", "((differ C l (clashes p.parts)).then ((takeOut l us).then call))")),
    "low-no-store": ("elements aren't stored back", (LOWER, "(es ++ ys.map .var)).then (putBack l us)", "(es ++ ys.map .var))")),
    "low-operand": ("a fault of an argument comes after the bounds", (LOWER, "← arguments C a (a.lower C l) p m", "← operand C a (a.lower C l) m")),
    "low-no-apart": ("overlapping places are left to core", (LOWER, "fd.ret.like t && apart p.parts &&", "fd.ret.like t &&")),
    "low-no-all": ("the checks after `apart` are gone", (LOWER, " &&\n          us.all (fun u => !ys.contains u.arr && !ys.contains u.idx) &&\n          (us.isEmpty || es.all (·.before m.next)) then", " then")),
    # The semantics and the lowering together.
    "both-assert-first": ("both have the `assert` before the bounds", (SOURCE, BOUNDS + ASSERT, ASSERT + BOUNDS),
        (LOWER, "((takeOut l us).then ((differ C l (clashes p.parts)).then call))", "((differ C l (clashes p.parts)).then ((takeOut l us).then call))")),
    "reader-index": ("`trothck` reads an element as the one before it in the list of variables", ("formal/Main.lean", "return .elem (← readPlace p) (← nat i)", "return .elem (← readPlace p) ((← nat i) - 1)")),
    # The tree.
    "tree-index-last": ("indices are evaluated after the arguments by value", (SRC + "tree.rs", "        let values = parts.into_iter()", "        parts.sort_by_key(|p| p.0);\n        let values = parts.into_iter()")),
    "tree-index-first": ("indices are evaluated before the arguments by value", (SRC + "tree.rs", "        let values = parts.into_iter()", "        parts.sort_by_key(|p| !p.0);\n        let values = parts.into_iter()")),
    "tree-shared-index": ("all indices of one type share a variable",
        (SRC + "tree.rs", "                        self.vars.push(ty(self.p, &i.ty));\n", "                        let t = ty(self.p, &i.ty);\n                        let shared = parts.iter().any(|p: &(bool, Exp)| matches!(&p.1, Exp::At(_, a) if matches!(&**a, Exp::Assign(Place::Var(y), _) if y + 1 == x))) && self.vars[x - 1] == t;\n                        let x = if shared { x - 1 } else { self.vars.push(t); x };\n"),
        (SRC + "tree.rs", "let assign = Exp::Assign(", "if shared { self.hidden.pop(); }\n                        let assign = Exp::Assign(")),
    "tree-index-type": ("the variable of an index is always `u64`", (SRC + "tree.rs", "self.vars.push(ty(self.p, &i.ty));", "self.vars.push(Ty::Int(0, u64::MAX as i128));")),
    "tree-index-name": ("all indices have the same name", (SRC + "tree.rs", 'self.hidden.push(format!("{INDEX}{text})"));', 'self.hidden.push(format!("{INDEX})"));')),
    "tree-position": ("an index has no position of its own", (SRC + "tree.rs", "parts.push((true, self.at(i.span, assign)));", "parts.push((true, assign));")),
    # In what the interpreter and the tree share.
    "types-places-first": ("places come before the arguments by value", (SRC + "types.rs", "            Ok((Kind::Call(id, all), sig.ret.clone()))", "            all.sort_by_key(|a| matches!(a, Arg::Value(_)));\n            Ok((Kind::Call(id, all), sig.ret.clone()))")),
    "types-values-first": ("the arguments by value come before the places", (SRC + "types.rs", "            Ok((Kind::Call(id, all), sig.ret.clone()))", "            all.sort_by_key(|a| matches!(a, Arg::Place(_)));\n            Ok((Kind::Call(id, all), sig.ret.clone()))")),
    "types-outer-array": ("`&mut a[i]` takes the outermost `a`, if the types agree", (SRC + "types.rs", "        // One is the other, or a part of it. That", "        let mut place = place;\n        let name = &self.vars[place.var].name;\n        if place.index.is_some() && let Some(o) = self.scope.iter().copied().find(|&v| self.vars[v].name == *name) && self.vars[o].ty == self.vars[place.var].ty && self.vars[o].mutable { place.var = o; }\n        // One is the other, or a part of it. That")),
    "types-own-array": ("an array and its own element may be in one call", (SRC + "types.rs", OVERLAPS + "                    _ => true,", OVERLAPS + "                    (None, None) => true,\n                    _ => false,")),
    "types-own-array-after": ("the same, if the array comes first", (SRC + "types.rs", OVERLAPS + "                    _ => true,", OVERLAPS + "                    (None, Some(_)) => false,\n                    _ => true,")),
    "types-same-literal": ("equal literals are left to the proof", (SRC + "types.rs", OVERLAPS, "                    (Some(_), Some(_)) => false,\n")),
    "types-any-literal": ("two literals are never different", (SRC + "types.rs", "(Kind::Int(i), Kind::Int(j)) if i == j)", "(Kind::Int(_), Kind::Int(_)))")),
    "types-same-variable": ("the same variable twice is an error, as if indices couldn't change in between", (SRC + "types.rs", "(Kind::Int(i), Kind::Int(j)) if i == j)", "(Kind::Int(i), Kind::Int(j)) if i == j) || matches!((&i.kind, &j.kind), (Kind::Var(i), Kind::Var(j)) if i == j)")),
    "types-element-type": ("an element of any type fits", (SRC + "types.rs", "        if ty != *want {\n            let (want, found) = (self.env.show(want), self.env.show(&ty));\n            let message =\n                format!(\"a `&mut", "        if ty != *want && place.index.is_none() {\n            let (want, found) = (self.env.show(want), self.env.show(&ty));\n            let message =\n                format!(\"a `&mut")),
    "types-leaves": ("code after an index that returns counts as reachable", (SRC + "types.rs", "                Arg::Place(p) => p.leaves(),", "                Arg::Place(_) => false,")),
    "types-no-limit": ("any number of elements", (SRC + "types.rs", "const MAX_ELEMENTS: usize = 32;", "const MAX_ELEMENTS: usize = 200;")),
    # The interpreter.
    "run-assert-first": ("equal indices count before one that doesn't exist", (SRC + "interp.rs", "        for (p, index) in places {", "        for (i, (p, x)) in places.iter().enumerate() {\n            if x.is_some() && places[..i].iter().any(|(q, y)| p.var == q.var && p.path == q.path && x == y) { return Err(Stop::Fault(Fault::Assert, span)); }\n        }\n        for (p, index) in places {")),
    "run-no-clash": ("equal indices are no fault", (SRC + "interp.rs", "if (1..refs.len()).any(|i| refs[..i].contains(&refs[i])) {", "if false {")),
    "run-early": ("an index is checked before the arguments after it are evaluated", (SRC + "interp.rs", "                    places.push((p, index.map(int)));", "                    if let Some(i) = index.clone().map(int) { let a = self.address(p, fr); self.element(a, i, span)?; }\n                    places.push((p, index.map(int)));")),
    # Messages and mutants.
    "says-assert": ("the message is the one of an `assert`", (SRC + "report.rs", "c.ob.kind == \"assert\" && is_call(", "false && is_call(")),
    "says-overlap": ("every `assert` gets the message about elements", (SRC + "report.rs", "matches!(e, Exp::At(l, a) if *l == label && matches!(**a, Exp::Call(..)))", "matches!(e, Exp::At(l, _) if *l == label)")),
    "says-index": ("the hidden variable is named and not the one of the source", (SRC + "report.rs", "names.clone().find(|name| !name.starts_with(INDEX))", "names.clone().next()")),
    "mutates-hidden": ("a mutant doesn't assign the hidden index", (SRC + "mutate.rs", "Exp::Assign(Place::Var(x), _) if *x >= vars => vec![],", "Exp::Assign(Place::Var(x), _) if *x >= usize::MAX - vars => vec![],")),
}
TESTS = [["corpus", "checker", "differential"], ["claims", "proofs", "hostile"]]


def sh(folder, *command):
    return subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")


def restore(copy):
    """Files that differ get the time of now, because cargo compares times."""
    parts = [f"{ROOT}/{d}" for d in ("crates", "formal", "tests", "examples")]
    subprocess.run(["rsync", "-rc", "--delete", "--exclude", ".lake", *parts, copy], check=True)


def noticed(root, formal):
    """What fails first. An empty list if nothing does."""
    if formal and (b := sh(f"{root}/formal", "lake", "build")).returncode:
        return ["proofs: " + ", ".join(dict.fromkeys(re.findall(r"^error: (\S+?\.lean:\d+)", b.stdout, re.M)))]
    # Only `audit.sh` looks at this file.
    if formal and (b := sh(f"{root}/formal", "lake", "env", "lean", "Statements.lean")).returncode:
        return ["audit: " + ", ".join(dict.fromkeys(re.findall(r"^(Statements\.lean:\d+)", b.stdout, re.M)))]
    b = sh(root, "cargo", "test", "-q", "-p", "troth", "--no-run", "--message-format=json")
    if b.returncode:
        return ["doesn't build: " + sh(root, "cargo", "build", "-q", "-p", "troth").stdout[-1500:]]
    found = [json.loads(l) for l in b.stdout.splitlines() if l.startswith("{")]
    exes = {m["target"]["name"]: m["executable"] for m in found if m.get("executable") and m["profile"]["test"]}

    def run(name):
        p = sh(f"{root}/crates/troth", exes[name])
        names = re.findall(r"^test (\S+) \.\.\. FAILED", p.stdout, re.M)
        return [f"{name}::{n}" for n in names] or ([f"{name} stopped"] if p.returncode else [])

    for group in TESTS:
        with ThreadPoolExecutor(3) as pool:
            if out := sum(pool.map(run, group), []):
                return out
    return []


def main(folder, *names):
    names = names or list(BUGS)
    for name in names:
        for f, old, new in BUGS[name][1:]:
            n = open(f"{ROOT}/{f}").read().count(old)
            assert n == 1, (name, n, old)
    copies = queue.Queue()
    for i in range(min(3, len(names))):
        copy = os.path.join(os.path.abspath(folder), f"copy{i}")
        if not os.path.exists(copy):
            subprocess.run(["cp", "-Rc", ROOT, copy], check=True)
            os.remove(f"{copy}/.git")
            # What is built there still looks for `trothck` and the examples in the original.
            shutil.rmtree(f"{copy}/target", ignore_errors=True)
        restore(copy)
        # A run that was stopped can have left a `trothck` with a bug.
        assert sh(f"{copy}/formal", "lake", "build").returncode == 0
        copies.put(copy)

    def plant(name):
        what, *changes = BUGS[name]
        copy = copies.get()
        for f in {f for f, _, _ in changes}:
            text = open(f"{ROOT}/{f}").read()
            for g, old, new in changes:
                text = text.replace(old, new) if g == f else text
            open(f"{copy}/{f}", "w").write(text)
        found = noticed(copy, any(f.startswith("formal/") for f, _, _ in changes))
        restore(copy)
        if any(f.startswith("formal/") for f, _, _ in changes):
            assert sh(f"{copy}/formal", "lake", "build").returncode == 0
        copies.put(copy)
        print(f"{name}: {what}\n    {', '.join(found) or 'NOT NOTICED'}", flush=True)
        return not found or "doesn't build" in found[0]

    with ThreadPoolExecutor(3) as pool:
        return any(list(pool.map(plant, names)))


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
