#!/usr/bin/env python3
"""Which bugs in `sink.rs` does `sinkcheck` see? Those of ../native/planted.py and of planted.py here.

    python3 tools/limit.py --seconds 280 5 python3 research/reviews/copies/sinkplant.py DIR [BODIES]

A bug that only copies more, or gives a copy another place in the source, can't be seen by values. `sinkcheck` sees labels, too.
Works in the repository, in the folder research/reviews/copies.
"""
import importlib.util, os, re, shutil, subprocess, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
folder, bodies = os.path.abspath(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else "60000"
bugs = {}
for name in ("../native/planted.py", "planted.py"):
    spec = importlib.util.spec_from_file_location("p", os.path.join(HERE, name))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    bugs |= {k: v for k, v in m.planted.BUGS.items() if any(f == "crates/troth/src/sink.rs" for f, _, _ in v[1:])}
for d in ("crates/core", "crates/troth/src", "research/reviews/copies/sinkcheck"):
    shutil.copytree(f"{ROOT}/{d}", f"{folder}/{d}", dirs_exist_ok=True)
shutil.copy(f"{ROOT}/Cargo.toml", folder)
# So that `crates/core` finds its workspace.
text = open(f"{folder}/Cargo.toml").read()
open(f"{folder}/Cargo.toml", "w").write(re.sub(r"members = .*", 'members = ["crates/core"]', text))
source = open(f"{ROOT}/crates/troth/src/sink.rs").read()
for name, (what, *changes) in [("none", ("no bug",))] + list(bugs.items()):
    text = source
    for f, old, new in changes:
        assert text.count(old) == 1, name
        text = text.replace(old, new)
    open(f"{folder}/crates/troth/src/sink.rs", "w").write(text)
    d = f"{folder}/research/reviews/copies/sinkcheck"
    b = subprocess.run(["cargo", "build", "-q", "--release", "--target-dir", f"{folder}/target"], cwd=d, capture_output=True, text=True)
    if b.returncode:
        print(name, "doesn't build", b.stderr[-1500:])
        continue
    r = subprocess.run([f"{folder}/target/release/sinkcheck", "random", "0", bodies], capture_output=True, text=True)
    wrong = re.search(r"(\d+) WRONG", r.stdout)
    print(f"{name}: {what}: {wrong[1] + ' wrong' if wrong else 'stopped ' + r.stderr[-300:]}", flush=True)
