"""How many clauses in contracts only say that an array has a certain length? From the root of the repository:

    python3 research/models/sums/clauses.py
"""
import glob
import re


def clauses(src):
    """(keyword, clause) for each clause, by brackets and commas alone."""
    src = re.sub(r"//.*", "", src)
    for m in re.finditer(r"\b(invariant|ensures|requires)\s*\{", src):
        braces, others, clause = 1, 0, ""
        for c in src[m.end():]:
            braces += (c == "{") - (c == "}")
            others += (c in "([") - (c in ")]")
            if braces == 0 or (c == "," and braces == 1 and others == 0):
                if clause.strip():
                    yield m[1], clause.strip()
                clause = ""
            else:
                clause += c
            if braces == 0:
                break


total = [0, 0]
for folder in ["examples", "examples/loops", "benchmarks/programs", "frontend"]:
    for file in sorted(glob.glob(f"{folder}/*.troth")):
        found = [c for _, c in clauses(open(file).read())]
        lengths = [c for c in found if re.fullmatch(r"(final\()?[\w.]+\)?\.len\(\) == [^=&|]+", c)]
        total = [total[0] + len(lengths), total[1] + len(found)]
        print(f"{file:40} {len(lengths):3} of {len(found):3}")
print(f"{total[0]} of {total[1]}")
