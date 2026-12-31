"""Which functions are the same except for names, types and comments? They are what modules or generics would save. From the root of the repository:

    python3 research/models/modules/twins.py [FILE..]
"""
import collections
import glob
import re
import sys

KEYWORDS = set("""fn spec let mut if else while return ensures requires invariant decreases forall exists in match prove assert old final
result permutation len true false as""".split())
FOLDERS = ["examples", "examples/loops", "benchmarks/programs", "frontend"]


def functions(src):
    """(name, text) for each function, which starts at the beginning of a line and ends with a brace that closes the last one."""
    src = re.sub(r"//.*", "", src)
    for m in re.finditer(r"^(?:spec )?fn (\w+)", src, re.M):
        depth, i = 0, m.end()
        while True:
            depth += (src[i] == "{") - (src[i] == "}")
            i += 1
            if depth == 0 and src[i - 1] == "}" and not re.match(r"\s*(\{|requires|ensures|decreases)", src[i:]):
                break
        yield m[1], src[m.end():i]


def shape(text):
    names = {}
    word = lambda m: m[0] if m[0] in KEYWORDS else names.setdefault(m[0], f"n{len(names)}")
    return re.sub(r"\b[A-Za-z_]\w*\b", word, " ".join(text.split()))


files = sys.argv[1:] or [f for folder in FOLDERS for f in sorted(glob.glob(f"{folder}/*.troth"))]
found = collections.defaultdict(list)
for file in files:
    for name, text in functions(open(file).read()):
        found[shape(text)].append(f"{file}:{name} ({len(text)} bytes)")
print(sum(map(len, found.values())), "functions in", len(files), "files")
for twins in found.values():
    if len(twins) > 1:
        print("  " + ", ".join(twins))
