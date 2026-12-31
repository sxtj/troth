#!/usr/bin/env python3
"""Whether every program keeps its own contracts, as `troth contracts` prints them.

    TROTHCK=PATH python3 roundtrip.py TROTH DIR FILE..

For each file: all functions together, in the order of the program, and one alone. The printed file has to be readable, every added function has to be
proved (also if the program isn't, because its contract follows from itself), and the evidence has to have the contracts of the program for them.
DIR gets what was printed. Exit code 1 if anything is wrong. Run it through tools/limit.py.
"""
import concurrent.futures, json, os, random, shutil, subprocess, sys
import shapes

TROTH, folder, *files = sys.argv[1:]
os.makedirs(folder, exist_ok=True)


def run(*args):
    p = subprocess.run([TROTH, *args], capture_output=True, text=True, timeout=500)
    return p.returncode, p.stdout, p.stderr


def one(job):
    i, file = job
    bad, count = [], {"approved": 0, "programs that verify": 0}
    code, tree, _ = run("tree", file)
    if code:
        return [], count
    own = shapes.read_tree(tree)
    names = [n for n, _, _ in own]
    verifies = run("prove", file)[0] == 0
    count["programs that verify"] += verifies
    for which, some in (("all", names), ("one", [random.Random(file).choice(names)])):
        path, ev = os.path.join(folder, f"{i}.{which}"), os.path.join(folder, f"{i}.{which}.ev")
        code, text, err = run("contracts", file, *some)
        if code:
            bad.append(f"{file}: contracts: {err[:300]}")
            continue
        open(path, "w").write(text)
        shutil.rmtree(ev, ignore_errors=True)
        code, out, err = run("prove", file, "--approved", path, "--json", "--evidence", ev)
        got = json.loads(out) if out else {"status": err}
        if "approved" not in got:
            bad.append(f"{file}: {which}: {(out + err)[:400]}")
            continue
        for f in got["approved"]["functions"]:
            count["approved"] += 1
            for o in f["obligations"]:
                # An index in `requires` that can be outside is an error in the program too.
                if not o["proved"] and (verifies or o["kind"] != "bounds"):
                    bad.append(f"{file}: {f['name']}: {json.dumps(o)[:400]}")
        if (code == 0) != verifies:
            bad.append(f"{file}: {which}: exit code {code}, and alone {'0' if verifies else 'not 0'}")
        if code == 0:
            new = open(f"{ev}/program.tree").read()
            partial = {f"{n}": "dec" not in p for n, p, _ in own if n in some}
            if wrong := shapes.audit(new, tree, partial):
                bad.append(f"{file}: {wrong}")
            for name, parts, _ in shapes.read_tree(new)[len(own):]:
                mine = own[names.index(name[:-1])][1]
                if (parts["req"], parts["ens"]) != (mine["req"], mine["ens"]):
                    bad.append(f"{file}: {name} has another contract")
        shutil.rmtree(ev, ignore_errors=True)
    return bad, count


with concurrent.futures.ThreadPoolExecutor(6) as pool:
    results = list(pool.map(one, enumerate(files)))
bad = [b for r in results for b in r[0]]
print(f"{len(files)} files, {sum(r[1]['programs that verify'] for r in results)} of them verify, {sum(r[1]['approved'] for r in results)} approved functions, {len(bad)} WRONG")
print("\n".join(b[:600] for b in bad[:40]))
sys.exit(bool(bad))
