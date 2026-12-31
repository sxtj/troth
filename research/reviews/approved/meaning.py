#!/usr/bin/env python3
"""Whether the words in an approved file mean what they mean in a program, also the wrong ones.

    TROTHCK=PATH python3 meaning.py TROTH DIR [--seed N] [--seconds N] [--jobs N]

Makes a random program and an approved file with the same items in the same lines, and changes the same words in both. If the program has
errors outside of the functions' bodies, the approved file needs the same ones: code, place and message. If it has none, it has to keep the
approved file, and the added functions need the contracts that its own functions have in the source tree.
Exit code 1 if anything differs. Run it through tools/limit.py.
"""
import argparse, collections, json, multiprocessing, os, random, re, subprocess, sys, time
import pairs, shapes
from lang import dummy

WORDS = ["old(", "final(", "result", ")", "(", "{", "}", ",", ";", "x", "a", "LOW", "HIGH", "below", "-1", "300", "true", "fn", "spec", "const", "struct", "u8", "i64", "bool", "int", "&mut", "mut", "partial",
         "requires", "ensures", "decreases", "invariant", "->", "==", "/", "%", "&&", "==>", "[0]", ".len()", ".p", ".0", " as u8", "forall", "exists", "permutation", "match", "if", "while", "f0(", "S", "E", "E::A", "_", ":", "..", "b'a'", "0x1F"]


NAMES = ["x", "a", "b", "s", "LOW", "HIGH", "below", "good", "size", "make", "old", "final", "result", "true", "false", "300", "0", "1", "u8", "i64", "bool", "S", "E", "A", "B", "p", "q", "ok", "f0", "len", "k_1", "k_2", "int"]


def one(job):
    seed, troth, folder = job
    r = random.Random(f"meaning{seed}")
    w = pairs.world(r, False)
    fns = []
    for i in range(r.randint(1, 3)):
        f = pairs.signature(r, i, False)
        pairs.contract(f, w, r)
        fns.append(f)
    # Each item is some lines that both files have, and one that only the program has.
    items = [(text, "", "") for text in pairs.items(w)]
    for f in fns:
        items.append((f.head(w), f"{{ while true {{ }} {dummy(f.ret, w) if f.ret else ''} }}", ";"))
    r.shuffle(items)
    good = "\n".join(a + "\n" + b for a, b, _ in items) + "\n"
    changes = r.choice([0, 1, 1, 1, 1, 2, 3])
    for _ in range(changes):
        i = r.randrange(len(items)) if r.random() < 0.4 else r.choice([i for i, x in enumerate(items) if x[2]])
        toks = re.findall(r"\s+|\w+|[^\w\s]", items[i][0])
        k = r.randrange(len(toks))
        x = r.random()
        if seed % 4:
            # Still a program for the parser, most of the time.
            at = [i for i, t in enumerate(toks) if re.fullmatch(r"\w+|[<>+%-]", t) and t not in ("fn", "spec", "struct", "enum", "const", "requires", "ensures")]
            k, x = r.choice(at), 1
            toks[k] = r.choice([toks[r.choice(at)], r.choice(NAMES)]) if toks[k][0].isalnum() else r.choice("+-*<>/%")
        if x < 0.25:
            toks[k] = " " * len(toks[k])
        elif x < 0.6:
            toks[k] = f" {r.choice(WORDS)} "
        elif x < 0.75:
            toks[k] += f" {r.choice(WORDS)} "
        elif x < 0.85:
            toks[k] = f"{toks[k]} {toks[k]}"
        elif x < 1:
            j = r.randrange(len(toks))
            toks[k], toks[j] = toks[j], toks[k]
        items[i] = ("".join(toks), *items[i][1:])
    program = "\n".join((" \n" if c else "") + a + "\n" + b for a, b, c in items) + "\n"
    approved = "\n".join(("partial\n" if c else "") + a + "\n" + c for a, _, c in items) + "\n"
    # The lines with bodies.
    line, bodies = 1, set()
    for a, b, c in items:
        line += a.count("\n") + 1 + bool(c)
        if c:
            bodies.add(line)
        line += 1
    base = os.path.join(folder, f"meaning{seed}")
    for name, text in ((".program", program), (".approved", approved), (".good", good)):
        open(base + name, "w").write(text)

    def run(*args):
        p = subprocess.run([troth, *args], capture_output=True, text=True, timeout=300)
        return p.returncode, p.stdout, p.stderr

    def found(text):
        return [(d["code"], d["line"], d["col"], d["end_line"], d["end_col"], d["message"]) for d in json.loads(text).get("diagnostics", [])]

    code, out, err = run("check", base + ".program", "--json")
    kind, bad = None, None
    if code == 0:
        kind = "changed, and compiles" if changes else "unchanged"
        code, out, err = run("prove", base + ".program", "--approved", base + ".approved", "--json", "--evidence", base + ".ev")
        got = json.loads(out)
        if code:
            bad = f"exit code {code}: {out[:600]}"
        else:
            tree, own = open(base + ".ev/program.tree").read(), run("tree", base + ".program")[1]
            fns = {n: p for n, p, _ in shapes.read_tree(own)}
            bad = shapes.audit(tree, own, {n: True for n in fns})
            for name, p, _ in shapes.read_tree(tree)[len(fns):]:
                if (p["req"], p["ens"]) != (fns[name[:-1]]["req"], fns[name[:-1]]["ens"]):
                    bad = f"{name} has another contract"
    else:
        want = found(out)
        code, out, err = run("prove", base + ".good", "--approved", base + ".approved", "--json")
        got = [] if not out else found(out)
        outside = [d for d in want if d[1] not in bodies]
        kind = "refused: " + outside[0][0] if outside else "only a body is wrong"
        got = [d for d in got if d[1] not in bodies]
        # Where a body begins in a program, the approved file has a `;`. So a wrong `{` or `partial` can be an error earlier.
        if outside and outside != got and outside[0][0] == got[0][0] == "syntax" and got[0][1:3] <= outside[0][1:3]:
            kind = "refused: syntax" + (", earlier" if got[0][1:3] < outside[0][1:3] else "")
            got = outside
        if outside and (outside != got or code != 1 or json.loads(out).get("file") != base + ".approved"):
            bad = f"{outside} and {got}, exit code {code}"
    subprocess.run(["rm", "-rf", base + ".ev"])
    if not bad:
        for name in (".program", ".approved", ".good"):
            os.remove(base + name)
    return kind, f"meaning{seed}: {kind}: {bad}" if bad else None


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("troth"), a.add_argument("dir")
    a.add_argument("--seed", type=int, default=0), a.add_argument("--seconds", type=float, default=30), a.add_argument("--jobs", type=int, default=6)
    a = a.parse_args()
    os.makedirs(a.dir, exist_ok=True)
    end, seed, kinds, bad = time.time() + a.seconds, a.seed, collections.Counter(), []
    with multiprocessing.Pool(a.jobs) as pool:
        while time.time() < end:
            for kind, b in pool.imap_unordered(one, [(s, os.path.abspath(a.troth), a.dir) for s in range(seed, seed + 16 * a.jobs)]):
                kinds[kind] += 1
                bad += [b] if b else []
            seed += 16 * a.jobs
    print(f"meaning: seeds {a.seed} to {seed - 1}, {len(bad)} DIFFERENT")
    print("\n".join(f"{n:7} {k}" for k, n in kinds.most_common()))
    print("\n".join(b[:900] for b in bad[:25]))
    sys.exit(bool(bad))
