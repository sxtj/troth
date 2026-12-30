#!/usr/bin/env python3
"""Whether programs without elements of arrays as `&mut` arguments have the same tree, core and verdict as before.

    OLD=FOLDER python3 tools/limit.py --seconds 100 4 python3 research/reviews/elements/same.py FIRST LAST

FOLDER is a built copy of the repository before the change (a95ecd3). Compares `troth tree`, `troth core` and `troth prove
--json` on all examples and runs of the old version, and tree and core of the random programs of ../mut/oracle.py.
"""
import glob, importlib.util, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True  # Such files have local paths in them.
ROOT, OLD = os.path.dirname(os.path.dirname(os.path.dirname(HERE))), os.environ["OLD"]
spec = importlib.util.spec_from_file_location("mut_oracle", os.path.join(HERE, "../mut/oracle.py"))
oracle = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oracle)


def out(root, path, *args):
    env = {**os.environ, "TROTHCK": f"{root}/formal/.lake/build/bin/trothck"}
    r = subprocess.run([f"{root}/target/release/troth", args[0], path, *args[1:]], capture_output=True, text=True, env=env, timeout=90)
    return r.returncode, r.stdout, r.stderr


def compare(name, path, commands):
    return [f"{name}: {c[0]}" for c in commands if out(ROOT, path, *c) != out(OLD, path, *c)], out(OLD, path, "core")[0] == 0


def program(seed):
    with tempfile.NamedTemporaryFile("w", suffix=".troth") as f:
        f.write(oracle.Gen(seed).program().text())
        f.flush()
        return compare(f"seed {seed}", f.name, [("tree",), ("core",)])


files = sorted(glob.glob(f"{OLD}/examples/*.troth") + glob.glob(f"{OLD}/tests/run/*.troth"))
with ThreadPoolExecutor(4) as pool:
    done = list(pool.map(lambda p: compare(os.path.basename(p), p, [("tree",), ("core",), ("prove", "--json")]), files))
    done += pool.map(program, range(int(sys.argv[1]), int(sys.argv[2])))
bad = [b for bs, _ in done for b in bs]
print(*bad[:20], sep="\n")
print(f"{len(files)} files and {len(done) - len(files)} random programs, {sum(ok for _, ok in done)} with core, {len(bad)} differences")
sys.exit(bool(bad))
