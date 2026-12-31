"""Does spec.py mean what grammar.troth means? Tries is_json in both, on right `j`s and on `j`s with one or two changed fields.

    python3 translation.py TROTH GRAMMAR [COUNT]      the program `troth`, the file grammar.troth, and how many tries
"""
import collections, os, random, subprocess, sys
import compare, spec

troth, grammar = sys.argv[1:3]
count = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
make = os.path.join(os.path.dirname(os.path.abspath(__file__)), "claims", "make.troth")
rng = random.Random(3)
WHOLE = [b'{"a":[1,2.50,"\\n\\u00e9"]}', b" [true , null,{}] ", b'{"\xc3\xa9":-1e+5,"":[[]]}', b'"\xf0\x9f\x98\x80\xed\x9f\xbf"', b"-0.10E-1", b'"\\\\n"', b"false"]


def changed(text, j):
    tokens, count, sizes, text = [list(t) for t in j.tokens], j.count, list(j.sizes), list(text)
    for _ in range(rng.choice([0, 1, 1, 1, 2])):
        r = rng.randrange(12)
        if r < 6:
            t, f = rng.choice(tokens), rng.randrange(7)
            t[f] = rng.choice(spec.KINDS) if f == 0 else not t[f] if f == 6 else spec.NONE if rng.randrange(9) == 0 else max(0, t[f] % 1000 + rng.choice([-2, -1, 1, 2]))
        elif r < 8:
            sizes[rng.randrange(len(sizes))] = rng.randrange(8)
        elif r == 8:
            text[rng.randrange(len(text))] = rng.choice([*b'"\\[]{},:0 1e.-u', rng.randrange(256)])
        elif r == 9:
            tokens.append(rng.choice([list(j.tokens[j.count]), [rng.randrange(256)] * 7]))
        elif r == 10:
            count = max(0, count + rng.choice([-1, 1]))
        else:
            tokens.append(list(j.tokens[j.count]))
            count += 1
    return spec.Array(text), spec.Json(spec.Tokens(spec.Token(*t) for t in tokens), count, spec.Array(sizes))


readable = [(t, next(spec.readings(t))) for t in WHOLE] + [(t, js[0]) for t in compare.damaged(rng, 400, 40) if (js := list(spec.readings(t)))]
seen = collections.Counter()
for _ in range(count):
    text, j = changed(*rng.choice(readable))
    spec.outside.clear()
    here = spec.is_json(text, j) and not spec.outside
    lists = ["[" + ",".join(map(str, x)) + "]" if x else "[0; 0]" for x in (text, j.sizes, [f for t in j.tokens for f in map(int, t)])]
    p = subprocess.run([troth, "run", grammar, make, "make", *lists, str(j.count)], capture_output=True, text=True)
    assert p.returncode == 0 and "couldn't" not in p.stderr, p.stderr
    there = "doesn't hold" not in p.stderr
    assert here == there, (bytes(text), j, here, p.stderr)
    seen[here] += 1
print("the same in both:", seen[True], "times true,", seen[False], "times false")
