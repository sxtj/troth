#!/usr/bin/env python3
"""Usage: python3 programs.py TROTH TROTHCK COUNT SEED [SECONDS]

Random programs that move elements to other places, right ones and wrong ones, for elements of several types. Each function claims a
`permutation`. Every function that verifies is run by `trothck run` on random inputs, and its claim is judged here, from the values, not
by the checker. A function that verifies and has a wrong result is printed, and the exit code is 1.
"""
import json, os, random, re, subprocess, sys, tempfile, time
from collections import Counter

troth, ck, count, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
end = time.time() + (float(sys.argv[5]) if len(sys.argv) > 5 else 1e9)
R = random.Random(seed)
DECLS = "struct P { x: i64, y: i64 }\nstruct Q { ok: bool, n: u8, in: (i64, bool) }\nenum C { A, B, D }\nenum O { No, Yes(i64) }\n".replace("in:", "r:")
# The type, a value that isn't in the array, and a condition on an element.
TYPES = [("i64", "7", "E < 1"), ("u8", "7", "E < 1"), ("bool", "true", "E"), ("(i64, i64)", "(1, 2)", "E.0 < E.1"), ("P", "P { x: 1, y: 2 }", "E.x < 1"),
         ("Q", "Q { ok: true, n: 1, r: (1, false) }", "E.ok"), ("(bool, P)", "(true, P { x: 0, y: 1 })", "E.0"), ("C", "C::B", "match E { C::A => true, _ => false }"),
         ("O", "O::Yes(1)", "match E { O::No => true, O::Yes(n) => n < 1 }")]

MERGE = """fn NAME(a: [T], mid: u64) -> [T]
    requires { mid <= a.len(), a.len() > 0 }
    ensures { permutation(result, a) }
{
    let mut b: [T] = [FILL; a.len()];
    let mut p: [u64] = [0; a.len()];
    let mut i: u64 = 0;
    let mut j = mid;
    let mut k: u64 = 0;
    while k < a.len()
        invariant {
            i <= mid, mid <= j, j <= a.len(), k == i + (j - mid), b.len() == a.len(), p.len() == a.len(),
            forall t in 0..k: p[t] < i || mid <= p[t] && p[t] < j,
            forall t in 0..k: b[t] == a[p[t]],
            forall t in 0..k: forall s in 0..t: p[s] != p[t],
        }
        decreases a.len() - k
    {
        if i < mid && (j == a.len() || COND(a[i])) {
            b[k] = a[i];
            p[k] = i;
            i = i + 1;
        } else {
            b[k] = a[j];
            p[k] = j;
            j = j + 1;
        }
        k = k + 1;
    }
    b
}"""
ENDS = """fn NAME(a: [T], x: u64) -> [T]
    requires { x <= a.len() }
    ensures { permutation(result, a) }
{
    let mut b = a;
    let mut p: [u64] = [0; a.len()];
    let mut lo: u64 = 0;
    let mut hi = a.len();
    let mut i: u64 = 0;
    while i < a.len()
        invariant {
            lo <= hi, hi <= a.len(), lo + (a.len() - hi) == i, b.len() == a.len(), p.len() == a.len(),
            forall k in 0..a.len(): k < lo || hi <= k ==> p[k] < i,
            forall k in 0..a.len(): k < lo || hi <= k ==> b[k] == a[p[k]],
            forall k in 0..a.len(): forall l in 0..k: (k < lo || hi <= k) && (l < lo || hi <= l) ==> p[l] != p[k],
        }
        decreases a.len() - i
    {
        if COND(a[i]) {
            b[lo] = a[i];
            p[lo] = i;
            lo = lo + 1;
        } else {
            hi = hi - 1;
            b[hi] = a[i];
            p[hi] = i;
        }
        i = i + 1;
    }
    b
}"""
ROTATE = """fn NAME(a: [T], r: u64) -> [T]
    requires { r <= a.len() }
    ensures { permutation(result, a) }
{
    let mut b = a;
    let mut p: [u64] = [0; a.len()];
    let mut i: u64 = 0;
    while i < a.len()
        invariant {
            i <= a.len(), b.len() == a.len(), p.len() == a.len(),
            forall t in 0..i: p[t] == (if t < a.len() - r { t + r } else { t - (a.len() - r) }),
            forall t in 0..i: b[t] == a[p[t]],
        }
        decreases a.len() - i
    {
        let from = if i < a.len() - r { i + r } else { i - (a.len() - r) };
        b[i] = a[from];
        p[i] = from;
        i = i + 1;
    }
    b
}"""
REVERSE = """fn NAME(a: [T], x: u64) -> [T]
    ensures { permutation(result, a) }
{
    let mut b = a;
    let mut p: [u64] = [0; a.len()];
    let mut i: u64 = 0;
    while i < a.len()
        invariant {
            i <= a.len(), b.len() == a.len(), p.len() == a.len(),
            forall t in 0..i: p[t] == a.len() - 1 - t,
            forall t in 0..i: b[t] == a[a.len() - 1 - t],
        }
        decreases a.len() - i
    {
        b[i] = a[a.len() - 1 - i];
        p[i] = a.len() - 1 - i;
        i = i + 1;
    }
    prove forall t in 0..a.len(): b[t] == a[p[t]];
    b
}"""
SHIFT = """fn NAME(c: [T], x: u64) -> [T]
    requires { x < c.len() }
    ensures { permutation(result, c) }
{
    let mut a = c;
    let e = a[x];
    let mut j = x;
    let mut g = a;
    while j > 0
        invariant {
            j <= x, x < a.len(), a.len() == c.len(), g.len() == a.len(), permutation(g, c),
            g[j] == e,
            forall k in 0..a.len(): k != j ==> g[k] == a[k],
        }
        decreases j
    {
        a[j] = a[j - 1];
        g[j] = g[j - 1];
        g[j - 1] = e;
        j = j - 1;
    }
    a[j] = e;
    a
}"""
GIVEN = """fn NAME(a: [T], b: [T], p: [I]) -> [T]
    requires {
        b.len() == a.len(),
        p.len() == b.len(),
        forall i in 0..b.len(): 0 <= p[i],
        forall i in 0..b.len(): p[i] < a.len(),
        forall i in 0..b.len(): 0 <= p[i] && p[i] < a.len() ==> b[i] == a[p[i]],
        forall i in 0..b.len(): forall j in 0..i: p[j] != p[i],
    }
    ensures { permutation(result, a) }
{
    b
}"""
SHAPES = [MERGE, ENDS, ROTATE, REVERSE, SHIFT, GIVEN]


def change(src):
    """One small change, of code or of what is claimed, but not of the `ensures`."""
    head, body = src.split("\n", 1)
    lines = body.split("\n")
    where = [n for n, l in enumerate(lines) if "ensures" not in l and re.search(r"[a-z]", l)]
    for _ in range(50):
        n = R.choice(where)
        l = lines[n]
        kind = R.randrange(6)
        if kind == 0 and l.rstrip().endswith((";", ",")) and "let" not in l:
            new = ""
        elif kind == 1 and (m := R.choice([*re.finditer(r"\b\d+\b", l)] or [None])):
            new = l[:m.start()] + str(max(0, int(m[0]) + R.choice([-1, 1]))) + l[m.end():]
        elif kind == 2 and (m := R.choice([*re.finditer(r" (<|<=|==|!=|&&|\|\||\+|-) ", l)] or [None])):
            to = R.choice([o for o in {"<": ["<=", "!="], "<=": ["<", "=="], "==": ["<=", "!="], "!=": ["==", "<"], "&&": ["||"], "||": ["&&"], "+": ["-"], "-": ["+"]}[m[1]]])
            new = l[:m.start(1)] + to + l[m.end(1):]
        elif kind == 3 and (m := R.choice([*re.finditer(r"\b[ijklrtsx]\b|\bmid\b|\blo\b|\bhi\b", l)] or [None])):
            new = l[:m.start()] + R.choice(["i", "j", "k", "t", "s", "0", "mid", "lo", "hi", "x"]) + l[m.end():]
        elif kind == 4 and (m := R.choice([*re.finditer(r"\b[abpg]\b(?=[\[.])", l)] or [None])):
            new = l[:m.start()] + R.choice("abpg") + l[m.end():]
        elif kind == 5 and n + 1 < len(lines) and l.endswith(";") and lines[n + 1].endswith(";"):
            lines[n], lines[n + 1] = lines[n + 1], l
            return head + "\n" + "\n".join(lines)
        else:
            continue
        if new != l:
            lines[n] = new
            return head + "\n" + "\n".join(lines)
    return src


def make(name):
    shape, (ty, fill, cond) = R.choice(SHAPES), R.choice(TYPES)
    src = shape
    edits = R.choice([0, 1, 1, 1, 2])
    for _ in range(edits):
        src = change(src)
    if R.random() < .3 and edits == 0 and shape is not GIVEN:
        src = src.replace("] = a[", "] = b[", 1)
    src = src.replace("COND(a[i])", "(" + cond.replace("E", "a[i]") + ")") if "match" not in cond else src.replace("COND(a[i])", "i % 2 == 0")
    src = re.sub(r"\bT\b", ty, src).replace("FILL", fill).replace("[I]", R.choice(["[u64]", "[i64]"])).replace("NAME", name)
    return src, edits, SHAPES.index(shape), ty


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, TROTHCK=ck), **kw)


def parse(s):
    out, stack = [], []
    for w in s.replace("(", " ( ").replace(")", " ) ").split():
        if w == "(":
            stack.append(out)
            out = []
        elif w == ")":
            stack[-1].append(out)
            out = stack.pop()
        else:
            out.append(w)
    return out


def params(core, name):
    m = re.search(r"\(fn " + name + r"\s*\(params(.*?)\)\s*\(locals", core, re.S)
    return [(t[1][0], int(t[1][1]), int(t[1][2])) for t in parse(m[1] + ")"[:0])]


stats = Counter()
wrong = []
with tempfile.TemporaryDirectory() as d:
    file, tree = os.path.join(d, "f.troth"), os.path.join(d, "f.tree")
    n = 0
    while n < count and time.time() < end:
        batch = []
        while len(batch) < 12:
            n += 1
            src, edits, shape, ty = make(f"f{n}")
            open(file, "w").write(DECLS + src)
            if run([troth, "check", file]).returncode:
                stats["don't compile"] += 1
                continue
            batch.append((f"f{n}", src, edits, shape, ty))
        open(file, "w").write(DECLS + "\n".join(b[1] for b in batch) + "\n")
        out = run([troth, "prove", file, "--json"])
        try:
            report = {f["name"]: f["obligations"] for f in json.loads(out.stdout)["functions"]}
        except Exception:
            print("NO ANSWER", out.returncode, out.stdout[-300:], out.stderr[-300:])
            stats["no answer"] += 1
            continue
        core = run([troth, "core", file]).stdout
        open(tree, "w").write(run([troth, "tree", file]).stdout)
        for k, (name, src, edits, shape, ty) in enumerate(batch):
            ok = all(o["proved"] for o in report[name])
            stats[f"shape {shape} {'as it was' if edits == 0 else 'changed'} {'verified' if ok else 'refused'}"] += 1
            stats[f"{'verified' if ok else 'refused'} {ty}"] += 1
            tys = params(core, name)
            arrays = [t for t in tys if t[0] == "arr"]
            # The columns of `a` come first. `GIVEN` has as many for `b`, and then `p`.
            cols = (len(arrays) - 1) // 2 if shape == 5 else len(arrays)
            lines, inputs = [], []
            for _ in range(150 if ok else 0):
                size = R.randint(0, 5)
                pick = lambda t: R.randint(max(t[1], -1), min(t[2], 2))
                if shape == 5:
                    q = R.sample(range(size), size)
                    if q and R.random() < .3:
                        q[R.randrange(size)] = R.randint(0, size)
                    A = [[pick(t) for _ in range(size)] for t in arrays[:cols]]
                    if size and R.random() < .2:
                        size = R.randint(1, size + 1)
                    B = [[(c[i] if i < len(c) else 0) for i in q] for c in A]
                    vals = A + B + [q + [R.randint(0, 3)] * R.choice([0, 0, 1])]
                else:
                    vals = [[pick(t) for _ in range(size)] if t[0] == "arr" else R.randint(0, size) for t in tys]
                inputs.append(vals)
                text = " ".join("(arr" + "".join(f" {x}" for x in v) + ")" if isinstance(v, list) else str(v) for v in vals)
                lines.append(f"(run {k} 100000 ({text}))")
            if not lines:
                continue
            got = run([ck, "run", tree], input="\n".join(lines) + "\n").stdout.splitlines()
            assert len(got) == len(lines), (got[-1:], src)
            for vals, line in zip(inputs, got):
                g = parse(line)[0]
                req = g[-2 if g[0] == "done" else -1]
                if g[0] in ("ill-typed", "limit") or req != ["req", "true"]:
                    stats["runs without `requires`"] += 1
                    continue
                stats["runs"] += 1
                good = g[0] == "done"
                if good:
                    res = [[int(x) for x in c[1:]] for c in g[1]]
                    rows = lambda cs: Counter(zip(*cs))
                    assert len(res) == cols and len({len(c) for c in res}) == 1
                    good = rows(res) == rows(vals[:cols])
                    assert good == (g[-1] == ["ens", "true"]), ("the two evaluators differ", line, vals)
                if not good:
                    wrong.append((src, vals, line))
                    break
for k in sorted(stats):
    print(f"{stats[k]:7}  {k}")
for src, vals, line in wrong[:5]:
    print("WRONG RESULT OF A VERIFIED FUNCTION\n", src, "\n", vals, "\n", line)
print(f"{n} programs, {len(wrong)} verified ones with a wrong result")
sys.exit(bool(wrong))
