#!/usr/bin/env python3
"""Plants one bug at a time in the definitions of formal/Troth/SymExec.lean and asks who notices.

    mutants.py SCRATCH [NAME..]      from the root of the repository, after `lake build` and `cargo build --release`

For each bug, in a copy of formal/ in SCRATCH:
  proof     does SymExec.lean still build with its real proofs? The first error is printed.
  output    does the text of the obligations of examples/, tests/run and fuzzed programs change at all?
  tests     which tests fail with a `trothck` whose proofs are cut (`sorry`), so that it builds in spite of the bug?
  fuzz      false claims that the cut `trothck` accepts, and true ones that it loses (fuzz.py).
The cut copies never leave SCRATCH.
"""
import glob, hashlib, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(f"{HERE}/../../..")
FILE = "Troth/SymExec.lean"
# Name, text, text with the bug. The text must occur exactly once.
JOIN_EQS = "[.imp c (d.2.same (j.look d.1) (s.look d.1)), .imp (.not c) (d.2.same (j.look d.1) (t.look d.1))]"
OTHER = "{ st1.assume [.not r.1] with next := max st1.next (rs.2.elim 0 (·.next)) }"
BUGS = {
    # Should be unsound.
    "facts-without-condition": ("under c (learned s)", "learned s"),
    "swapped-conditions": (JOIN_EQS, JOIN_EQS.replace(".imp c", ".imp X").replace(".imp (.not c)", ".imp c").replace("X", "(.not c)")),
    "both-values-from-first": (JOIN_EQS, JOIN_EQS.replace("t.look", "s.look")),
    "keeps-differing-variable": ("(names Γ).reverse.filter", "((names Γ).reverse.drop 1).filter"),
    "first-side-only": ("| some s1, some t1 => some (st1.join F.env B r.1 s1 t1)", "| some s1, some _ => some s1"),
    "stops-if-second-returns": ("| some s1, none => some s1", "| some _, none => none"),
    "same-condition-twice": (OTHER, OTHER.replace(".not r.1", "r.1")),
    "else-not-checked": ("st.hyps r.2 ++ rs.1 ++ rt.1", "st.hyps r.2 ++ rs.1"),
    "condition-not-checked": ("obsOf l st.vars st.hyps r.2 ++ rs.1", "rs.1"),
    "join-reuses-names": (".havoc (max (s.fresh B) (t.fresh B)) differ", ".havoc B differ"),
    "join-forgets-next": ("next := max s.next t.next", "next := s.next"),
    "join-reuses-names-and-next": None,
    "join-shares-names": None,
    "wrong-type-of-joined": ("let differ := withTys Γ (", "let differ := (·.map fun d => (d.1, match d.2 with | .int _ _ => Ty.int 0 1 | t => t)) <| withTys Γ ("),
    "loop-measure-not-fresh": ("{ st4 with next := max st4.next t0.bound }", "st4"),
    "loop-exits-with-condition": ("some (st3.assume [.not r.1])", "some (st3.assume [r.1])"),
    "loop-keeps-changed": ("(dedup s.mods)", "((dedup s.mods).drop 1)"),
    "prove-not-checked": ('let cs := clauses "prove" (p.subst st.look)\n    (obsOf l st.vars st.hyps cs,', 'let cs := clauses "prove" (p.subst st.look)\n    ([],'),
    # Should only lose proofs, or nothing.
    "other-side-reuses-names": (OTHER, "(st1.assume [.not r.1])"),
    "no-reserve": ("(st.assumes r.2).reserve B r.1", "st.assumes r.2"),
    "drops-one-more": ("(st.hyps.length + 1)", "(st.hyps.length + 2)"),
    "drops-one-less": ("(st.hyps.length + 1)", "st.hyps.length"),
    "forgets-facts-of-else": (" ++ under (.not c) (learned t)", ""),
    "forgets-value-of-else": (JOIN_EQS, "[.imp c (d.2.same (j.look d.1) (s.look d.1))]"),
    "forgets-arrays": ("  | .arr _ _ => .aeq", "  | .arr _ _ => fun _ _ => .lit true"),
    "pairs-lose-second": ("p :: q :: ps => .and p q :: pairs ps", "p :: _ :: ps => p :: pairs ps"),
    "pairs-lose-odd": ("  | ps => ps\n\n/-- `ps` under", "  | _ => []\n\n/-- `ps` under"),
    "no-pairs": ("Nat.repeat pairs 8 ps", "Nat.repeat pairs 0 ps"),
    "forgets-checks-of-condition": ("(st.assumes r.2).reserve B r.1", "st.reserve B r.1"),
    "both-return-goes-on": ("| none, r => r)", "| none, none => some st1\n      | none, r => r)"),
    "loop-forgets-invariant": ("let st2 := st1.assume (inv.subst st1.look).conjs", "let st2 := st1"),
    "join-order": ("(names Γ).reverse.filter", "(names Γ).filter"),
    # Only messages.
    "wrong-label": ("(obsOf l st.vars st.hyps r.2 ++ rs.1", "(obsOf (l + 1) st.vars st.hyps r.2 ++ rs.1"),
    "wrong-kind": ('clauses "inv-entry"', 'clauses "inv-step"'),
    "old-names-in-messages": ('let cs := clauses "prove" (p.subst st.look)\n    (obsOf l st.vars', 'let cs := clauses "prove" (p.subst st.look)\n    (obsOf l []'),
}
# The two before change nothing or only numbers, because `Sym.fresh` looks at the hypotheses too.
BUGS["join-shares-names"] = [BUGS["join-reuses-names"], BUGS["join-forgets-next"], ("let n := st.fresh B\n    ({", "let n := max B st.next\n    ({")]
BUGS["join-reuses-names-and-next"] = [BUGS["join-reuses-names"], ("next := max s.next t.next", "next := 0")]
CUT = ["obsOf_sound", "pairs_eval", "under_eval", "Ty.same_eval", "Rel.reserve", "join_sound", "havoc_sound", "walk_sound", "Fn.obs_sound", "bindT_spec"]


def cut(text):
    for name in CUT:
        start = text.index(f"\ntheorem {name} ")
        end = text.index("\n\n", start)
        body = min(i for i in (text.find(k, start, end) for k in (" := by\n", " :=\n", "\n  | ")) if i > 0)
        text = text[:body] + " := by sorry" + text[end:]
    return text


def plant(text, name):
    if name == "none": return text
    # Only in the definitions. The proofs repeat some of their text.
    defs, sep, proofs = text.partition("/-! ## Soundness -/")
    for old, new in BUGS[name] if isinstance(BUGS[name], list) else [BUGS[name]]:
        assert defs.count(old) == 1, (name, defs.count(old))
        defs = defs.replace(old, new)
    return defs + sep + proofs


def lake(folder, *target):
    return subprocess.run(["lake", "build", *target], cwd=folder, capture_output=True, text=True)


def build(name, scratch):
    out = {"name": name}
    for kind in ("real", "cut"):
        folder = f"{scratch}/{name}-{kind}"
        shutil.rmtree(folder, ignore_errors=True)
        subprocess.run(["cp", "-Rc", f"{ROOT}/formal", folder], check=True)
        text = plant(open(f"{ROOT}/formal/{FILE}").read(), name)
        open(f"{folder}/{FILE}", "w").write(cut(text) if kind == "cut" else text)
        p = lake(folder, "Troth.SymExec") if kind == "real" else lake(folder)
        errors = [l for l in (p.stdout + p.stderr).splitlines() if "error" in l and FILE in l]
        if kind == "real":
            out["proof"] = "builds" if p.returncode == 0 else "fails"
            # The declaration around each error.
            lines, where = text.splitlines(), []
            for e in errors:
                n = int(re.search(r"SymExec\.lean:(\d+)", e).group(1))
                d = next((l.split()[1] for l in reversed(lines[:n]) if l.startswith(("theorem", "def"))), "?")
                if d not in where: where.append(d)
            out["where"] = where
        elif p.returncode: out["cut"] = (p.stdout + p.stderr)[-600:]
    return out


def judge(out, scratch, tests, corpus):
    checker = f"{scratch}/{out['name']}-cut/.lake/build/bin/trothck"
    if "cut" in out: return out
    env = os.environ | {"TROTHCK": checker, "TROTH_MEMORY_MB": "1000", "TROTH_SECONDS": "20"}
    digest = hashlib.sha256()
    for tree in corpus: digest.update(subprocess.run([checker, "vcgen", tree], capture_output=True, env=env).stdout)
    out["output"] = digest.hexdigest()[:8]

    def test(job):
        exe, folder = job
        try: p = subprocess.run([exe], cwd=folder, capture_output=True, text=True, env=env, timeout=60)
        except subprocess.TimeoutExpired: return ["timeout " + os.path.basename(exe)]
        return re.findall(r"^test (\S+) \.\.\. FAILED", p.stdout, re.M)
    with ThreadPoolExecutor(3) as pool: out["tests"] = sorted(sum(pool.map(test, tests), []))
    tool = f"{ROOT}/target/release/troth"
    good = f"{ROOT}/formal/.lake/build/bin/trothck"
    p = subprocess.run([sys.executable, f"{HERE}/fuzz.py", f"{scratch}/fuzz", "7", "150", f"bug={tool}:{checker}", f"good={tool}:{good}"],
                       capture_output=True, text=True, env=os.environ | {"SHRINK": "0"})
    out["fuzz"] = " / ".join(l for l in p.stdout.splitlines() if l.startswith(("bug:", "good:", "lost"))) or p.stderr[-300:]
    return out


def main():
    scratch, *names = sys.argv[1:]
    scratch = os.path.abspath(scratch)
    os.makedirs(scratch, exist_ok=True)
    built = subprocess.run(["cargo", "test", "--release", "--no-run", "--message-format=json"], cwd=ROOT, capture_output=True, text=True)
    tests = []
    for line in built.stdout.splitlines():
        m = json.loads(line)
        if m.get("executable") and m["profile"]["test"]: tests.append((m["executable"], os.path.dirname(m["manifest_path"])))
    corpus = []
    for f in sorted(glob.glob(f"{ROOT}/examples/*.troth") + glob.glob(f"{ROOT}/tests/run/*.troth")) + [f"{HERE}/one_if.troth"]:
        tree = f"{scratch}/{os.path.basename(f)}.tree"
        open(tree, "wb").write(subprocess.run([f"{ROOT}/target/release/troth", "tree", f], capture_output=True).stdout)
        corpus.append(tree)
    names = names or ["none", *BUGS]
    with ThreadPoolExecutor(3) as pool: built = list(pool.map(lambda n: build(n, scratch), names))
    for out in built:
        start = time.time()
        print(json.dumps(judge(out, scratch, tests, corpus) | {"seconds": round(time.time() - start, 1)}), flush=True)
        for kind in ("real", "cut"): shutil.rmtree(f"{scratch}/{out['name']}-{kind}", ignore_errors=True)


main()
