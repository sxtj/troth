#!/usr/bin/env python3
"""What the proof can't see of an approved file: types, parameters, whether a function returns, and which function is which.

    TROTHCK=PATH python3 shapes.py TROTH types|returns DIR [--seed N] [--seconds N] [--jobs N]

`types`: random structs, enums and signatures, and a program in which some of them have changed. `returns`: random functions that
call each other, with and without measures, in another order in both files, and whose results say which one it was. For both, this script
works out what the answer has to be, with every error code and the function or type that it is about. For accepted ones, it also reads the tree in the evidence.
Exit code 1 if an answer is another one. DIR gets those pairs. Run it through tools/limit.py.
"""
import argparse, collections, itertools, json, multiprocessing, os, random, re, shutil, subprocess, sys, time

BASE = ["u64", "i64", "u8", "i8", "bool"]


# Types: a name, ("arr", t) or ("tuple", [t..]). Definitions: name -> ("struct" or "enum", [(field or variant, type or [types])..]).

def show(t):
    return t if isinstance(t, str) else f"[{show(t[1])}]" if t[0] == "arr" else f"({', '.join(map(show, t[1]))})"


def flat(t, defs):
    """Whether an array can hold it."""
    if isinstance(t, str):
        if t in BASE:
            return True
        return all(flat(u, defs) for _, us in defs[t][1] for u in (us if isinstance(us, list) else [us]))
    return t[0] == "tuple" and all(flat(u, defs) for u in t[1])


def ty(r, names, defs, d=2):
    x = r.random()
    if x < 0.45 or not names and x < 0.7:
        return r.choice(BASE)
    if x < 0.7:
        return r.choice(names)
    if d == 0:
        return "u64"
    if x < 0.85:
        elem = ty(r, names, defs, d - 1)
        return ("arr", elem) if flat(elem, defs) else elem
    return ("tuple", [ty(r, names, defs, d - 1) for _ in range(r.randint(2, 3))])


def definitions(r):
    defs = {}
    for name in r.sample(["A", "B", "C", "D", "integer", "partial", "Fn"], r.randint(1, 5)):
        names = list(defs)
        # Two of the same shape are hard to tell apart.
        if defs and r.random() < 0.35:
            kind, parts = defs[r.choice(names)]
            defs[name] = (kind, [(f, list(t) if isinstance(t, list) else t) for f, t in parts])
        elif r.random() < 0.55:
            defs[name] = ("struct", [(f, ty(r, names, defs)) for f in r.sample(["x", "y", "z", "A", "len"], r.randint(1, 4))])
        else:
            defs[name] = ("enum", [(v, [ty(r, names, defs, 1) for _ in range(r.choice([0, 0, 1, 1, 2]))]) for v in r.sample(["P", "Q", "R", "S"], r.randint(1, 4))])
    return defs


def text(name, d):
    if d[0] == "struct":
        return f"struct {name} {{ {', '.join(f'{f}: {show(t)}' for f, t in d[1])} }}\n"
    return f"enum {name} {{ {', '.join(v + (f'({chr(44).join(map(show, ts))})' if ts else '') for v, ts in d[1])} }}\n"


def swap(xs, r):
    xs = list(xs)
    if len(xs) > 1:
        i, j = r.sample(range(len(xs)), 2)
        xs[i], xs[j] = xs[j], xs[i]
    return xs


def change_type(t, r, names):
    """Another type at a random place in it."""
    if isinstance(t, tuple) and r.random() < 0.7:
        if t[0] == "arr":
            return ("arr", change_type(t[1], r, names)) if r.random() < 0.6 else t[1]
        i = r.randrange(len(t[1]))
        x = r.random()
        if x < 0.4:
            return ("tuple", swap(t[1], r))
        if x < 0.6 and len(t[1]) == 3:
            return ("tuple", [("tuple", t[1][:2]), t[1][2]]) if r.random() < 0.5 else ("tuple", [t[1][0], ("tuple", t[1][1:])])
        if x < 0.7 and isinstance(t[1][i], tuple) and t[1][i][0] == "tuple":
            return ("tuple", t[1][:i] + t[1][i][1] + t[1][i + 1 :])
        return ("tuple", t[1][:i] + [change_type(t[1][i], r, names)] + t[1][i + 1 :])
    return r.choice(BASE + names * 2 + ([("arr", t)] if t in BASE else []))


def renamed(t, a, b):
    """With `a` and `b` for each other."""
    if isinstance(t, str):
        return b if t == a else a if t == b else t
    return ("arr", renamed(t[1], a, b)) if t[0] == "arr" else ("tuple", [renamed(u, a, b) for u in t[1]])


def change(defs, fns, r):
    defs, fns = dict(defs), {f: (list(ps), ret) for f, (ps, ret) in fns.items()}
    names = list(defs)
    x = r.random()
    if x < 0.6:
        name = r.choice(names)
        kind, parts = defs[name]
        parts = list(parts)
        i = r.randrange(len(parts))
        f, t = parts[i]
        y = r.random()
        if y < 0.3:
            parts = swap(parts, r)
        elif y < 0.4:
            parts[i] = (f + "2", t)
        elif y < 0.5 and len(parts) > 1:
            del parts[i]
        elif y < 0.6:
            parts.insert(i, ("new", "u64" if kind == "struct" else []))
        elif kind == "struct":
            parts[i] = (f, change_type(t, r, names[: names.index(name)]))
        elif t:
            j = r.randrange(len(t))
            parts[i] = (f, r.choice([swap(t, r), t[:j] + [change_type(t[j], r, names[: names.index(name)])] + t[j + 1 :], t[:j] + t[j + 1 :]]))
        defs[name] = (kind, parts)
    elif x < 0.7 and len(names) > 1:
        # The two change their names. In functions too, or only in the definitions.
        a, b = r.sample(names, 2)
        both = r.random() < 0.5
        new = {}
        for n, (kind, parts) in defs.items():
            new[renamed(n, a, b)] = (kind, [(f, [renamed(u, a, b) for u in t] if isinstance(t, list) else renamed(t, a, b)) for f, t in parts])
        defs = new
        if both:
            fns = {f: ([(k, renamed(t, a, b)) for k, t in ps], renamed(ret, a, b) if ret else ret) for f, (ps, ret) in fns.items()}
    else:
        f = r.choice(list(fns))
        ps, ret = fns[f]
        y = r.random()
        if y < 0.3:
            ps = swap(ps, r)
        elif y < 0.45 and ps:
            i = r.randrange(len(ps))
            ps[i] = ("" if ps[i][0] else "&mut ", ps[i][1])
        elif y < 0.65 and ps:
            i = r.randrange(len(ps))
            ps[i] = (ps[i][0], change_type(ps[i][1], r, names))
        elif y < 0.75:
            ps = ps + [("", "u64")] if r.random() < 0.5 or not ps else ps[:-1]
        elif y < 0.95:
            ret = r.choice([None, change_type(ret, r, names) if ret else "u64"])
        else:
            fns["other"] = fns.pop(f)
            return defs, fns
        fns[f] = (ps, ret)
    return defs, fns


def mentioned(t, defs, out):
    if isinstance(t, str):
        if t in defs and t not in out:
            out.add(t)
            for _, us in defs[t][1]:
                for u in us if isinstance(us, list) else [us]:
                    mentioned(u, defs, out)
    else:
        for u in [t[1]] if t[0] == "arr" else t[1]:
            mentioned(u, defs, out)
    return out


def head(f, sig):
    ps, ret = sig
    return f"fn {f}({', '.join(f'p{i}: {k}{show(t)}' for i, (k, t) in enumerate(ps))})" + (f" -> {show(ret)}" if ret else "")


def troth(args, folder):
    p = subprocess.run([TROTH, *args], cwd=folder, capture_output=True, text=True, timeout=120)
    return p.returncode, p.stdout, p.stderr


def types(r):
    defs = definitions(r)
    fns = {}
    for f in ["f", "g", "h"][: r.randint(1, 3)]:
        ps = [(r.choice(["", "", "&mut "]), ty(r, list(defs), defs)) for _ in range(r.randint(0, 3))]
        fns[f] = (ps, ty(r, list(defs), defs) if r.random() < 0.7 else None)
    new_defs, new_fns = defs, fns
    for _ in range(r.choice([0, 1, 1, 1, 1, 2])):
        new_defs, new_fns = change(new_defs, new_fns, r)
    lines = [text(n, d) for n, d in new_defs.items()]
    # They call themselves, so that all types will do.
    lines += [f"{head(f, s)} {{ {f}({', '.join(('&mut ' if k else '') + f'p{i}' for i, (k, _) in enumerate(s[0]))}) }}\n" for f, s in new_fns.items()]
    r.shuffle(lines)
    # The approved file has what it needs, and maybe more.
    needed = set()
    for ps, ret in fns.values():
        for t in [t for _, t in ps] + ([ret] if ret else []):
            mentioned(t, defs, needed)
    kept = [n for n in defs if n in needed or r.random() < 0.5]
    for n in list(kept):
        kept += [m for m in mentioned(n, defs, set()) if m not in kept]
    approved = [text(n, defs[n]) for n in kept] + [f"partial {head(f, s)};\n" for f, s in fns.items()]
    r.shuffle(approved)
    want = [("approved-type", n) for n in kept if new_defs.get(n) != defs[n]]
    for f, (ps, ret) in fns.items():
        if f not in new_fns:
            want.append(("approved-missing", f))
        elif new_fns[f] != (ps, ret):
            want.append(("approved-type", f))
    return "".join(lines), "".join(approved), sorted(want), {f: True for f in fns}


def returns(r):
    n = r.choice([1, 2, 3, 5, 8, 12, 30])
    loops = [r.choices(["", "+", "-"], [8, 3, 1])[0] for _ in range(n)]
    calls = [sorted({r.randrange(n) for _ in range(r.choice([0, 0, 1, 1, 2]))}) for _ in range(n)]
    reach = [set(c) for c in calls]
    for _ in range(n):
        for i in range(n):
            reach[i] = reach[i].union(*[reach[j] for j in reach[i]])
    cyclic = [i in reach[i] for i in range(n)]
    measure = [cyclic[i] and r.random() < 0.85 for i in range(n)]
    while True:
        # It may never return if it can get to a loop without a measure, or to a cycle in which somebody has none.
        broken = [loops[i] == "-" or cyclic[i] and not measure[i] for i in range(n)]
        endless = [broken[i] or any(broken[j] for j in reach[i]) for i in range(n)]
        # A measure of a function that isn't total is an error.
        if not any(m and e for m, e in zip(measure, endless)):
            break
        measure = [m and not e for m, e in zip(measure, endless)]
    ids = list(range(n))
    r.shuffle(ids)
    funcs = []
    for i in range(n):
        body = {"": "", "+": " let mut i: u64 = 0; while i < n decreases n - i { i = i + 1; }", "-": " let mut i: u64 = 0; while i < n { i = i + 1; }"}[loops[i]]
        body += "".join(f" if n > 0 {{ f{j}(n - 1); }}" for j in calls[i])
        funcs.append(f"fn f{i}(n: u64) -> u64 ensures {{ result == {ids[i]} }}{' decreases n' if measure[i] else ''} {{{body} {ids[i]} }}\n")
    chosen = r.sample(range(n), r.randint(1, n))
    # What was approved is sometimes wrong, about the result or about returning.
    careful = r.random() < 0.6
    partial = {i: endless[i] if careful else r.random() < 0.4 for i in chosen}
    wrong = {i for i in chosen if r.random() < (0.02 if careful else 0.1)}
    approved = [f"{'partial ' if partial[i] else ''}fn f{i}(n: u64) -> u64 ensures {{ result == {ids[i] + (i in wrong) * r.choice([-1, 1, n])} }};\n" for i in chosen]
    r.shuffle(funcs)
    want = [("approved-partial", f"f{i}") for i in chosen if endless[i] and not partial[i]] or [("approved-ensures", f"f{i}") for i in wrong]
    return "".join(funcs), "".join(approved), sorted(want), {f"f{i}": p for i, p in partial.items()}


def sexpr(s):
    stack = [[]]
    for tok in re.findall(r"[()]|[^\s()]+", s):
        if tok == "(":
            stack.append([])
        elif tok == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(tok)
    return stack[0][0]


def read_tree(s):
    """The functions of a tree: name, and its parts by their names, with the body as the last one."""
    out = []
    for f in sexpr(s)[1:]:
        parts = {p[0]: p[1:] for p in f[2:-1]}
        out.append((f[1], parts, f[-1]))
    return out


def tuple_of(xs, unit="unit"):
    out = unit
    for x in reversed(xs):
        out = ["pair", x, out]
    return out


def audit(evidence, plain, partial):
    """What is wrong with the added functions, by looking at the tree itself. `partial` has the approved functions."""
    fns, own = read_tree(evidence), read_tree(plain)
    if fns[: len(own)] != own:
        return "the program in the tree is another one"
    added = fns[len(own) :]
    if sorted(n for n, _, _ in added) != sorted(f + "'" for f in partial):
        return f"the added functions are {[n for n, _, _ in added]}"
    names = [n for n, _, _ in own]
    for name, parts, body in added:
        i = names.index(name[:-1])
        vals, muts = len(parts["params"]), len(parts["muts"])
        # Checks of indices in `requires` may come first.
        while body[0] == "at" or body[0] == "seq":
            if body[0] == "seq":
                first = body[1]
                if first[0] != "at" or first[2][0] != "prove":
                    return f"{name}: something comes before the call: {first}"
            body = body[2]
        # `locals` can have places for the names that the contract binds. The call uses none of them.
        call = ["call", str(i), tuple_of([["var", str(x)] for x in range(vals)]), tuple_of([["var", str(vals + x)] for x in range(muts)])]
        if body != call:
            return f"{name}: the body is {body} and not {call}"
        for part in ("params", "muts", "ret"):
            if parts[part] != own[i][1][part]:
                return f"{name}: another `{part}`"
        if ("dec" in parts) == partial[name[:-1]]:
            return f"{name}: the measure doesn't agree with `partial`"
        if "dec" in parts and any("dec" in p and int(p["dec"][0]) >= int(parts["dec"][0]) for _, p, _ in own):
            return f"{name}: its rank isn't above all others"
    return None


def one(job):
    mode, seed, folder = job
    r = random.Random(f"{mode}{seed}")
    new, approved, want, partial = {"types": types, "returns": returns}[mode](r)
    base = os.path.join(folder, f"{mode}{seed}")
    open(base + ".new", "w").write(new)
    open(base + ".approved", "w").write(approved)
    json_too = r.random() < 0.5
    code, out, err = troth(["prove", base + ".new", "--approved", base + ".approved", "--evidence", base + ".ev"] + ["--json"] * json_too, folder)
    source = open(base + ".approved").read().split("\n")
    if json_too:
        got = json.loads(out) if out else {}
        found = [(d["code"], d["line"], d["col"], d["message"]) for d in got.get("diagnostics", [])]
        about_new = "file" not in got and "diagnostics" in got
        for f in got.get("approved", {}).get("functions", []):
            found += [(o["kind"], o["line"], o["col"], "") for o in f["obligations"] if not o["proved"]]
    else:
        about_new = f"{base}.new:" in err
        found = [(c, int(l), int(k), m) for l, k, c, m in re.findall(re.escape(base) + r"\.approved:(\d+):(\d+): error\[(.*?)\]: (.*)", out + err)]

    def subject(line, col):
        """The item that a message points into, by the text of the approved file. Every item is on a line of its own."""
        return re.match(r"(?:partial )?(?:fn|struct|enum) (\w+)", source[line - 1]).group(1)

    got_errors = [] if about_new else sorted((c, subject(l, k)) for c, l, k, _ in found)
    bad = None
    if any(c == "array-element" for c, _ in got_errors):
        # `types` can make an array of something that no array can hold.
        kind = "the approved file has an error of its own"
        if code != 1:
            bad = f"exit code {code}"
    elif about_new:
        kind = "the new program has an error of its own"
        if code != 1:
            bad = f"exit code {code}"
        if mode == "returns":
            bad = "it should have none: " + (out + err)[:300]
    else:
        kind = "accepted" if not want else "refused: " + ", ".join(sorted({c for c, _ in want}))
        if code != (1 if want else 0):
            bad = f"exit code {code}, but the errors are {want}: {(out + err)[:400]}"
        elif got_errors != want:
            bad = f"errors {got_errors}, and not {want}"
        elif (code == 0) != os.path.exists(base + ".ev"):
            bad = "evidence"
        elif code == 0:
            tree = open(f"{base}.ev/program.tree").read()
            bad = audit(tree, troth(["tree", base + ".new"], folder)[1], partial)
            check = subprocess.run([os.environ["TROTHCK"], "check", f"{base}.ev/program.tree", f"{base}.ev/program.certs"], capture_output=True)
            if check.returncode:
                bad = f"trothck alone: {check.returncode}"
    shutil.rmtree(base + ".ev", ignore_errors=True)
    if not bad:
        os.remove(base + ".new"), os.remove(base + ".approved")
    return kind, bad and f"{base}: {bad}"


def main():
    global TROTH
    a = argparse.ArgumentParser()
    a.add_argument("troth"), a.add_argument("mode"), a.add_argument("dir")
    a.add_argument("--seed", type=int, default=0), a.add_argument("--seconds", type=float, default=60), a.add_argument("--jobs", type=int, default=6)
    a = a.parse_args()
    TROTH, folder = os.path.abspath(a.troth), os.path.abspath(a.dir)
    os.makedirs(folder, exist_ok=True)
    end, count, bad = time.time() + a.seconds, collections.Counter(), []
    seeds = ((a.mode, s, folder) for s in itertools.count(a.seed))
    with multiprocessing.get_context("fork").Pool(a.jobs) as pool:
        while time.time() < end:
            for kind, b in pool.imap_unordered(one, itertools.islice(seeds, 16 * a.jobs)):
                count[kind] += 1
                bad += [b] if b else []
    print(f"{a.mode}: from seed {a.seed}, {sum(count.values())} pairs")
    for kind, n in sorted(count.items(), key=lambda x: -x[1]):
        print(f"{n:7} {kind}")
    print(f"{len(bad):7} DIFFERENT", *[b[:700] for b in bad[:25]], sep="\n")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
