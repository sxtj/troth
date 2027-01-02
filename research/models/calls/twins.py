#!/usr/bin/env python3
"""Whether code could call the `spec fn`s of a program: makes a function with the same body for each one that has no quantifier, and whose `ensures` says that both are the same.

    python3 tools/limit.py --seconds 120 4 python3 research/models/calls/twins.py TROTH FILE..

Prints which of them verify as they are, and the others with the kinds of the obligations that fail. Those would need a `requires`, or other types.
"""
import collections, re, subprocess, sys, tempfile

troth, *files = sys.argv[1:]
source = "\n".join(open(f).read() for f in files)
# A brace in a byte literal isn't one.
code = re.sub(r"b'([{}])'", lambda m: f"0x{ord(m[1]):x}", re.sub(r"//.*", "", source))
specs = {}
for m in re.finditer(r"\bspec fn (\w+)\(([^)]*)\) -> ([^{]+?)\s*\{", code):
    depth, end = 1, m.end()
    while depth:
        depth += {"{": 1, "}": -1}.get(code[end], 0)
        end += 1
    specs[m[1]] = (m[2], m[3], code[m.end():end - 1])
plain = {n for n, (_, _, body) in specs.items() if not re.search(r"\b(forall|permutation)\b|==>", body)}
twin = lambda body: re.sub(r"\b(\w+)\(", lambda m: f"{m[1]}_(" if m[1] in plain else m[0], body)
first, count, refused = source.count("\n") + 2, len(plain), {}
while True:
    # A twin can only call twins.
    while bad := {n for n in plain if any(re.search(rf"\b{c}\(", specs[n][2]) for c in specs.keys() - plain)}:
        plain -= bad
    names, added = [n for n in specs if n in plain], ""
    for n in names:
        params, result, body = specs[n]
        args = ", ".join(p.split(":")[0].strip() for p in params.split(",") if p.strip())
        added += f"fn {n}_({params}) -> {result} ensures {{ result == {n}({args}) }} {{ {' '.join(twin(body).split())} }}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".troth") as file:
        file.write(source + "\n" + added)
        file.flush()
        p = subprocess.run([troth, "prove", file.name], capture_output=True, text=True)
    failed = collections.defaultdict(collections.Counter)
    for line, kind in re.findall(r":(\d+):\d+: error\[([\w-]+)\]", p.stdout + p.stderr):
        failed[names[int(line) - first]][kind] += 1
    # The compiler refused these, and nothing was proved yet. Again without them.
    if "obligations" in p.stdout + p.stderr or not failed:
        break
    refused |= failed
    plain -= failed.keys()
print(f"{len(specs)} `spec fn`s, {count} without a quantifier. Exit code {p.returncode}: {len(names) - len(failed)} twins verify as they are")
for why, which in ("refused by the compiler", refused), ("not proved", failed):
    for n, kinds in which.items():
        print(f"  {n}, {why}: {dict(kinds)}")
