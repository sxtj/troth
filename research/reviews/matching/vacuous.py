"""Puts `prove 1 > 2;` at each place of each function of matching.troth where a statement can stand. Every one has to be refused: if one is accepted,
what is known there contradicts itself, or nothing gets there.

    python3 tools/limit.py --seconds 590 4 python3 research/reviews/matching/vacuous.py
"""
import pathlib, re, subprocess

LINES = pathlib.Path("examples/loops/matching.troth").read_text().split("\n")
PATH = pathlib.Path("target/work/vacuous.troth")

# After which lines, for each function. Each is one try, and functions don't see each other's bodies.
places, name, body = {}, None, False
for i, line in enumerate(LINES):
    if m := re.match(r"fn (\w+)", line):
        name, body = m[1], False
    if line == "{" and name:
        body = True
    if line == "}":
        name, body = None, False
    if body and re.search(r"([;{}])$", line) and "invariant" not in line and "decreases" not in line and "match " not in line and "=>" not in line:
        places.setdefault(name, []).append(i)

done, skipped, accepted = 0, 0, []
for n in range(max(map(len, places.values()))):
    chosen = {p[n] for p in places.values() if len(p) > n}
    while True:
        text, at = [], {}
        for i, line in enumerate(LINES):
            text.append(line)
            if i in chosen:
                text.append("prove 1 > 2;")
                at[len(text)] = i
        PATH.write_text("\n".join(text))
        run = subprocess.run(["target/release/troth", "prove", str(PATH)], capture_output=True, text=True)
        found = [(int(m[1]), m[2]) for m in re.finditer(r"troth:(\d+):\d+: error\[([\w-]+)\]", run.stdout + run.stderr)]
        # No statement can stand there.
        wrong = {at.get(line, at.get(line - 1)) for line, code in found if code in ("syntax", "unreachable-code")} - {None}
        if not wrong:
            break
        skipped += len(wrong)
        chosen -= wrong
    refused = {at[line] for line, _ in found if line in at}
    done += len(chosen)
    accepted += [LINES[i] for i in sorted(chosen - refused)]
print(f"{done} places, {skipped} left out because no statement can stand there, accepted at {len(accepted)}: {accepted}")
