#!/usr/bin/env python3
"""compare.py FROM TO: my evaluator against `troth run` and `trothck run`, on random programs: values, final values, faults, requires, ensures."""
import collections, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import oracle

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
WORK = os.path.join(ROOT, "target/work")
os.makedirs(WORK, exist_ok=True)
TROTH, TROTHCK = ROOT + "/target/release/troth", ROOT + "/formal/.lake/build/bin/trothck"
ENV = {**os.environ, "TROTHCK": TROTHCK, "TROTH_MEMORY_MB": "1500", "TROTH_SECONDS": "60"}
count = collections.Counter()
OK_REFUSALS = {"spec-too-large", "program-too-large", "type-too-large", "list-too-long"}


def sh(*cmd, input=None):
    return subprocess.run(cmd, input=input, capture_output=True, text=True, env=ENV)


def one(seed, dir):
    out = []
    g, calls = oracle.program(seed)
    w, src = g.w, g.w.text(random.Random(seed))
    path = f"{dir}/{seed}.troth"
    open(path, "w").write(src)
    tree = sh(TROTH, "tree", path)
    if tree.returncode:
        codes = set(re.findall(r"error\[([a-z-]+)\]", tree.stderr))
        count["refused " + ",".join(sorted(codes))] += 1
        return [] if codes and codes <= OK_REFUSALS else [f"seed {seed}: refused {tree.stderr[:600]}"]
    open(path + ".tree", "w").write(tree.stdout)
    index = {f.name: i for i, f in enumerate(w.fns)}
    wanted, lines, used = [], [], set()
    for f, args, t in calls:
        try: o = w.outcome(f, args)
        except oracle.TooLong:
            count["too long for me"] += 1
            continue
        wanted.append((f, args, t, o))
        used |= w.used
        for u in w.used: count["calls with " + u] += 1
        text = [x for v, a in sorted(zip(f.params, args), key=lambda p: p[0].kind == "ref") for x in w.core(a, v.ty)]
        lines.append(f"(run {index[f.name]} 100000 ({' '.join(text)}))\n")
    lean = sh(TROTHCK, "run", path + ".tree", input="".join(lines))
    got = lean.stdout.splitlines()
    if lean.returncode or len(got) != len(lines): return [f"seed {seed}: trothck run: {lean.returncode} {lean.stderr[:300]}"]
    b = lambda x: "true" if x else "false"
    for (f, args, t, o), line in zip(wanted, got):
        refs = [v for v in f.params if v.kind == "ref"]
        ours = sh(TROTH, "run", path, t.name)
        if o[0] == "done":
            count["done"] += 1
            vals = w.core(o[1], f.ret) + [x for v, a in zip(refs, o[2]) for x in w.core(a, v.ty)]
            want = f"(done ({' '.join(vals)}) (req {b(o[3])}) (ens {b(o[4])}))"
            count["ensures " + b(o[4])] += 1
            count["requires " + b(o[3])] += 1
            if f is t: text, note = w.show(o[1], f.ret), not o[4]
            else: text, note = "(" + ", ".join([w.show(o[1], f.ret), "true"] + [w.show(a, v.ty) for v, a in zip(refs, o[2])]) + ")", False
            if ours.returncode or ours.stdout.strip() != text or ("note: `ensures` doesn't" in ours.stderr) != note:
                out.append(f"seed {seed} {f.name} {t.name}: I say {text} note={note}, troth run says {ours.stdout.strip()} {ours.stderr.strip()[:300]}")
        else:
            count["fault " + o[1]] += 1
            want = f"(fault {o[1]} (req {b(o[2])}))"
            if ours.returncode != 1 or not ours.stderr.strip().endswith("fault: " + o[1]):
                out.append(f"seed {seed} {f.name} {t.name}: I say {o[1]}, troth run says {ours.stdout.strip()} {ours.stderr.strip()[:300]}")
        if line == "(limit)": count["limit in trothck"] += 1
        elif line != want: out.append(f"seed {seed} {f.name}: I say {want}, trothck run says {line}")
    if "(row (pair" in tree.stdout: count["programs with reads"] += 1
    if "(storerow" in tree.stdout: count["programs with stores"] += 1
    for u in used: count["programs with " + u] += 1
    count["programs"] += 1
    if not out:
        os.remove(path); os.remove(path + ".tree")
    return out


if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    dir = tempfile.mkdtemp(prefix="cmp", dir=WORK)
    bad = 0

    def safe(s):
        try: return one(s, dir)
        except Exception as e: return [f"seed {s}: {type(e).__name__} {e}"]
    with ThreadPoolExecutor(6) as pool:
        for r in pool.map(safe, range(a, b)):
            for l in r:
                bad += 1
                if bad <= int(os.environ.get("SHOW", 12)): print(l[:900])
    print(dict(count), "bad", bad, dir)
