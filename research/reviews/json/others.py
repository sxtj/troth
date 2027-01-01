"""The program against tests and a parser that others wrote: JSONTestSuite, and Python's `json`.

    python3 others.py PROGRAM SUITE [COUNT]      the native program, the folder with JSONTestSuite, and how many random texts

A text that is accepted has to mean the same to Python afterwards, numbers as text and all members of an object in order. Written again, it has to stay as it is.
"""
import collections, json, os, random, subprocess, sys
import compare, rfc

program, suite = sys.argv[1:3]
count = int(sys.argv[3]) if len(sys.argv) > 3 else 20000


def answer(text):
    p = subprocess.run([program], input=text, capture_output=True)
    assert p.returncode == 0 and not p.stderr and p.stdout.endswith(b"\n"), (text[:80], p)
    if p.stdout.startswith(b"not JSON: byte "):
        assert int(p.stdout[15:]) <= len(text)
        return None
    return p.stdout[:-1]


def number(text):
    return "number", text


def read(text):
    """What Python reads, or None. Without the three constants that it adds, and only UTF-8."""
    try:
        return [json.loads(text.decode("utf-8"), parse_constant=compare.no, parse_int=number, parse_float=number, object_pairs_hook=lambda members: ("object", members))]
    except ValueError:
        return None


def check(text):
    """Whether it was accepted. Complains if Python disagrees, or the output is another text."""
    out = answer(text)
    try:
        python = read(text)
        if (python is None) != (out is None):
            print("PYTHON DISAGREES", text[:80], out and out[:80])
        elif out is not None and read(out) != python:
            print("ANOTHER MEANING", text[:80], out[:80])
    except RecursionError:
        print("  too deep for Python:", text[:20], "and so on,", len(text), "bytes")
    if out is not None and (answer(out) != out or len(out) > len(text)):
        print("NOT THE SAME AGAIN", text[:80], out[:80])
    return out is not None


kinds = collections.Counter()
folder = os.path.join(suite, "test_parsing")
for name in sorted(os.listdir(folder)):
    text = open(os.path.join(folder, name), "rb").read()
    accepted = check(text)
    kinds[name[0], accepted] += 1
    if name[0] != "i" and accepted != (name[0] == "y"):
        print("DIFFERENT", name, text[:80])
    if name[0] == "i":
        print("  accepted" if accepted else "  refused ", name)
    if len(text) < 1000 and rfc.is_json(text) != accepted:
        print("THE RULES OF THE RFC DISAGREE", name)
for kind, what in ("y", "has to be accepted"), ("n", "has to be refused"), ("i", "left open"):
    print(f"{what}: {kinds[kind, True]} accepted, {kinds[kind, False]} refused")
folder = os.path.join(suite, "test_transform")
for name in sorted(os.listdir(folder)):
    print("  accepted" if check(open(os.path.join(folder, name), "rb").read()) else "  refused ", "test_transform/" + name)

seen = collections.Counter(check(text) for text in compare.damaged(random.Random(7), count, 2000))
print("random texts with up to two damages:", seen[True], "accepted,", seen[False], "refused")
