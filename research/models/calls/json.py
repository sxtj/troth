#!/usr/bin/env python3
"""The same as check.py for examples/json, and for the two wrong programs that ../../reviews/json/two_steps.py makes.

    python3 tools/limit.py --seconds 300 5 python3 research/models/calls/json.py TROTH CACHE [NAME..]

CACHE is a file for TROTH_CACHE, because a proof takes 25 seconds without.
"""
import os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
troth, cache, *only = sys.argv[1:]
FILES = "grammar tokens parse minify exact".split()
RUN = (HERE / "json_run.troth").read_text()
program, made = RUN.split("// What the front end would make of the claims.")
# For the wrong ones, `only_json_` is left out. It is true for them, and with it they have more formulas than the limit for a program, which would be another reason to refuse them.
every = program + made[made.index("fn every_json_("):]
# As with `--approved`: the claims mean the grammar in their own file, and not the one in the program.
grammar = (ROOT / "examples/json/grammar.troth").read_text()
names = "|".join(re.findall(r"spec fn (\w+)", grammar))
own = lambda t: re.sub(rf"\b({names})\(", r"\1_own(", t)
copy = "".join(own(f) + "\n" for f in re.findall(r"^spec fn .*?^\}$|^spec fn [^\n]*\}$", grammar, re.M | re.S))
CASES = {"right": (RUN, None), "own grammar": (program + own(made) + copy, None), "two_steps": (every, [1]), "one_length": (every, [4321, 2])}
# What is written for the JSON text `1`, `11` and so on.
SHOW = "fn show(n: u64) -> [u8] requires { n > 0 } ensures { result.len() == n + 1, result[0] == b'1' } { let text: [u8] = [b'1'; n]; let (s, out) = step(read_(text, [0, n]).0, [0; 0]); out }"
failed = 0
with tempfile.TemporaryDirectory() as folder:
    subprocess.run([sys.executable, ROOT / "research/reviews/json/two_steps.py", folder], check=True)
    for name, (run, digits) in CASES.items():
        if only and name not in only:
            continue
        files = [(pathlib.Path(folder) / name if digits else ROOT / "examples/json") / f"{f}.troth" for f in FILES]
        before, mark, _ = files[4].read_text().partition("\n// The two claims, ")
        assert mark
        files[4:] = [pathlib.Path(folder) / "exact.troth", pathlib.Path(folder) / "run.troth", HERE / "generated.troth", HERE / "read.troth"]
        files[4].write_text(before)
        files[5].write_text(run)
        p = subprocess.run([troth, "prove", *files], capture_output=True, text=True, env={**os.environ, "TROTH_CACHE": cache})
        out = (p.stdout + p.stderr).replace(folder, "").strip().split("\n")
        print(f"## {name}: exit code {p.returncode}, {out[-1][-90:]}", *dict.fromkeys(l for l in out if "error" in l or l.startswith(("only_json", "every_json", "read_ "))), sep="\n    ", flush=True)
        ok = p.returncode == 0 if digits is None else p.returncode == 1 and "obligations" in out[-1]
        if digits:
            files[5].write_text(run + SHOW)
            for n in digits:
                r = subprocess.run([troth, "run", *files, "show", str(n)], capture_output=True, text=True)
                print(f"    {n} times the digit 1:", (r.stdout + r.stderr)[:150].replace("\n", " "))
                ok &= ("`ensures` doesn't hold" in r.stdout + r.stderr) == (n == digits[0])
        print("    as expected" if ok else "    NOT AS EXPECTED", flush=True)
        failed += not ok
sys.exit(failed > 0)
