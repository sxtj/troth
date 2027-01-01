"""Compares the rules of the RFC (rfc.py) with the specification (spec.py), and says how many `j`s a text has.

    python3 compare.py           everything but the mutants, in less than two minutes
    python3 compare.py mutants   weakens the specification in one place at a time. Every change has to be noticed

"All" texts of a group are all sequences of its units up to a length. Python's own `json` is a third opinion, on what is UTF-8.
"""
import collections, itertools, json, random, sys, time
import rfc, spec

EDGES = bytes.fromhex("7f 80 8f 90 9f a0 bf c0 c1 c2 df e0 e1 ec ed ee ef f0 f1 f3 f4 f5 ff 22")
BASES = [b' {"\\n" : [1, -2.5e+3 ,null], "\xc3\xa9\\u00aF":true} ', b'[[],{},[{"":[]}],"\xf0\x9f\x98\x80"]', b"-0", b" null ", b'"\xe2\x82\xac"']


def every(units, most, before=b"", after=b""):
    for n in range(most + 1):
        for x in itertools.product(units, repeat=n):
            yield before + b"".join(x) + after


def split(s): return [bytes([b]) for b in s]


def damaged(rng, count, longest):
    def value(depth):
        r = rng.randrange(8 if depth else 5)
        if r < 5:
            return rng.choice([b"0", b"-1.50", b"12e-3", b"1E+09", b"true", b"false", b"null", b'""', b'"\\ud834\\uDD1E"', b'"a\\\\b\\"c"', '"é€😀"'.encode(), b'" [,] "'])
        n = rng.randrange(4)
        parts = [value(depth - 1) if r < 7 else gap(b'"' + rng.choice([b"", b"k", b"\\n"]) + b'"') + b":" + gap(value(depth - 1)) for _ in range(n)]
        return (b"[" if r < 7 else b"{") + b",".join(map(gap, parts)) + (b"]" if r < 7 else b"}")

    def gap(x): return rng.choice([b"", b"", b" ", b"\n\t"]) + x + rng.choice([b"", b"", b" ", b"\r\n"])

    for _ in range(count):
        t = bytearray(gap(value(4))[:longest])
        for _ in range(rng.randrange(3)):
            k = rng.randrange(len(t) + 1)
            t[k : k + rng.randrange(3)] = rng.choice([b"", b",", b'"', b"\\", b"]", b"}", b"[", b"{", b":", b"0", b" ", b"e", b".", b"-", bytes([rng.randrange(256)])])
        yield bytes(t)


def groups(small=0):
    """`small` takes that much off the lengths."""
    yield "brackets, commas, colons, strings, numbers", every([b"[", b"]", b"{", b"}", b",", b":", b"1", b'""'], 5 - small)
    yield "inside an object", every([b'""', b":", b",", b"1", b"{}"], 6 - small, b"{", b"}")
    yield "numbers", every(split(b"01-+.eE"), 5 - small)
    yield "strings", every(split(b'"\\un0/a\x1f'), 5 - small, b'"', b'"')
    yield "strings that may not end", every(split(b'"\\u0a '), 6 - small)
    yield "four hexadecimal digits", (b'"\\u' + bytes(x) + b'"' for x in itertools.product(b'/09:@AFG`afg"', repeat=4 - small))
    yield "UTF-8, up to three bytes at the edges", every(split(EDGES), 3 - small, b'"', b'"')
    yield "UTF-8, four bytes at the edges", (b'"' + bytes(x) + b'"' for x in itertools.product(b"\xe0\xed\xef\xf0\xf1\xf2\xf3\xf4\xf5\xf8\xff", *[b"\x22\x7f\x80\x8f\x90\x9f\xa0\xbf\xc0"] * 3))
    if not small:
        yield "all pairs of bytes in a string", (b'"' + bytes(x) + b'"' for x in itertools.product(range(256), repeat=2))
    yield "words", every(split(b"nultrefas"), 5 - small)
    yield "white space", every([b" ", b"\t", b"\n", b"\r", b"\v", b"\f", b"\0", b"\xc2\xa0", b"\xef\xbb\xbf", b"1", b"true", b"[", b"]", b","], 4 - small)
    yield "one byte of a text replaced, put in or left out", itertools.chain(
        (t[:k] + bytes([b]) + t[k + 1 :] for t in BASES for k in range(len(t) + 1) for b in range(256)),
        (t[:k] + bytes([b]) + t[k:] for t in BASES for k in range(len(t) + 1) for b in b' \t\r\n\0\v,:[]{}"\\0e.-+\x80\xc3'), (t[:k] + t[k + 1 :] for t in BASES for k in range(len(t))))
    yield "random texts with up to two damages", damaged(random.Random(1), 10000 if not small else 2000, 300)


def no(x): raise ValueError(x)


def python(text):
    try:
        json.loads(text.decode("utf-8"), parse_constant=no, parse_int=str)
        return True
    except ValueError:
        return False


def minified(text, j): return b"".join(text[t.from_ : t.to] for t in j.tokens)


def shape(j): return [(t.kind, t.open, t.to - t.from_) for t in j.tokens]


def compare():
    total = collections.Counter()
    for name, texts in groups():
        start, n, yes = time.time(), 0, 0
        for text in texts:
            n += 1
            a, js = rfc.is_json(text), list(spec.readings(text))
            if a != bool(js):
                print("DIFFERENT", text, "RFC", a, "specification", bool(js))
            if a != python(text):
                print("Python's json differs", text, "RFC", a)
            if len(js) > 1:
                print("TWO READINGS", text, js)
            if js:
                yes += 1
                out = minified(text, js[0])
                again = list(spec.readings(out))
                if not rfc.is_json(out) or shape(again[0]) != shape(js[0]) or minified(out, again[0]) != out or b"\n" in out or out[:2] == b"no":
                    print("THE OUTPUT IS ANOTHER TEXT", text, out)
        total.update(texts=n, json=yes)
        print(f"{n:8} texts, {yes:6} of them JSON, {time.time() - start:5.1f} s: {name}", flush=True)
    print(dict(total))


def rule_and_neighbours(most):
    """All sequences of up to `most` tokens that the rules `value`, `object`, `member` and `array` make, and all that fits() and opens() allow."""
    made = {n: set() for n in range(most + 1)}
    made[1] = {"1", '"'}
    lists = {}  # (member or value, n) -> `x *( , x )` with n tokens
    for n in range(1, most + 1):
        if n > 1:
            made[n] = {"[" + x + "]" for x in lists.get(("value", n - 2), {""} if n == 2 else ())} | {"{" + x + "}" for x in lists.get(("member", n - 2), {""} if n == 2 else ())}
        one = {"value": made[n], "member": {'":' + v for v in made[n - 2]} if n > 2 else set()}
        for what in one:
            size = {"value": lambda k: made[k], "member": lambda k: {'":' + v for v in made[k - 2]} if k > 2 else set()}[what]
            lists[what, n] = one[what] | {x + "," + y for k in range(1, n - 1) for x in size(k) for y in lists[what, n - k - 1]}
    allowed, sign = collections.defaultdict(list), {spec.NUMBER: "1", spec.STRING: '"'}
    stack = [((), spec.NONE)]
    while stack:
        t, open_ = stack.pop()
        for kind, name in [*((kind, False) for kind in spec.KINDS), (spec.STRING, True)]:
            now = spec.Tokens((*t, spec.Token(kind, 0, 0, open_, 0, 0, name)))
            i = len(t)
            if kind == spec.WORD or not spec.fits(now, i):
                continue
            if kind == spec.END:
                allowed[i].append("".join(sign.get(x.kind) or chr(x.kind) for x in t))
            elif len(now) <= most:
                stack.append((now, i if kind in b"[{" else now[open_].open if kind in b"]}" else open_))
    for n in range(1, most + 1):
        assert len(allowed[n]) == len(set(allowed[n])) and set(allowed[n]) == made[n], n
    print("sequences of up to", most, "tokens, the same by the rules and by the neighbours:", sum(map(len, made.values())))


def one_level():
    """One pair of brackets, for any length: the automaton of the rule, and the neighbours, whose state is the last symbol. Walks through all pairs of states."""
    V, S = "value", "string"
    array = {0: {"[": 1}, 1: {V: 2, "]": 9}, 2: {",": 3, "]": 9}, 3: {V: 2}, 9: {}}
    object_ = {0: {"{": 1}, 1: {S: 2, "}": 9}, 2: {":": 3}, 3: {V: 4}, 4: {",": 5, "}": 9}, 5: {S: 2}, 9: {}}
    for rule, first, near, kinds in (array, "[", spec.in_array, {V: spec.NUMBER}), (object_, "{", spec.in_object, {V: spec.NUMBER, S: spec.STRING}):
        token = lambda x: spec.Token(kinds.get(x) or ord(x), 0, 0, 0, 0, 0, x == S)
        seen, todo = set(), [(1, first)]
        while todo:
            state, last = pair = todo.pop()
            if pair in seen or state == 9:
                continue
            seen.add(pair)
            nexts = {x for x in [*kinds, *"[]{}:,"] if x not in "[{" and near(token(last), token(x))}
            assert nexts == set(rule[state]), (pair, nexts)
            todo += [(rule[state][x], x) for x in nexts]
    print("one pair of brackets, any length: the rule and the neighbours are the same")


def all_values(text):
    """Every `j` with at most len(text) + 2 tokens, with all values of all fields that are read, and one more on each side."""
    n, text = len(text), spec.Array(text)
    stack = [((), None)]
    while stack:
        t, _ = stack.pop()
        i = len(t)
        for kind, name in itertools.product([*spec.KINDS, 1], (False, True)):
            for from_, to, open_ in itertools.product(range(n + 2), range(n + 2), [*range(i + 2), spec.NONE]):
                for int_, frac in itertools.product(range(n + 2), repeat=2) if kind == spec.NUMBER else [(0, 0)]:
                    x = spec.Token(kind, from_, to, open_, int_, frac, name)
                    sizes = [0] * n
                    if kind == spec.STRING and from_ + 2 <= to <= n:
                        sizes[from_ + 1 : to - 1] = spec.some_sizes(text, from_ + 1, to - 1) or [0] * (to - from_ - 2)
                    now = spec.Tokens((*t, x))
                    if not (spec.is_token(text, spec.Array(sizes), x) and spec.fits(now, i)):
                        continue
                    if i == 0 and not (spec.spaces(text, 0, from_) and open_ == spec.NONE):
                        continue
                    if i and not (t[i - 1].to <= from_ and spec.spaces(text, t[i - 1].to, from_) and spec.opens(now, i - 1)):
                        continue
                    if kind == spec.END:
                        yield now
                    if i < n + 1:
                        stack.append((now, None))


def tiny():
    n = more = 0
    rng = random.Random(2)
    units = split(b'[]{},:1"-.0 ')
    texts = [*every(units, 2), *(b"".join(rng.choices(units, k=3)) for _ in range(150)), b'{"":1}', b"[1]", b"[,]", b"1.0", b'[""]']
    for text in texts:
        found = list(all_values(text))
        ends = {tuple(x for i, x in enumerate(t) if i == 0 or t[i - 1].kind != spec.END) for t in found}
        assert ends == {tuple(j.tokens) for j in spec.readings(text)}, text
        assert len(ends) <= 1
        more += len(found) > len(ends)
        n += 1
    print(n, "tiny texts with all values of all fields: the search leaves out nothing but further ENDs, which", more, "texts have")
    bodies = [*every(split(b'\\nu0"a\xc3\xa9'), 3), b"\\u0041", b"\\u004", b"\\\\nn", b"\\\"\\n"]
    odd = []
    for body in bodies:
        text = spec.Array(b'"' + body + b'"')
        m = len(body)
        found = [s for s in itertools.product(range(8), repeat=m) if spec.is_string(text, spec.Array((0, *s, 0)), 0, m + 2)] if m < 6 else [
            s for s in itertools.product((0, 1, 2, 6), repeat=m) if spec.is_string(text, spec.Array((0, *s, 0)), 0, m + 2)]
        assert bool(found) == (spec.some_sizes(text, 1, m + 1) is not None), body
        odd += [(body, found)] if len(found) > 1 else []
    print(len(bodies), "strings with all sizes: the search is right.", len(odd), "of them have several `sizes`, such as", min(odd, key=lambda x: len(x[0])))


MUTANTS = [
    ("implies(a == 0xED, lambda: b <= 0x9F)", "True"), ("implies(a == 0xE0, lambda: 0xA0 <= b)", "True"),
    ("implies(a == 0xF0, lambda: 0x90 <= b)", "True"), ("implies(a == 0xF4, lambda: b <= 0x8F)", "True"), ("0xC2 <= text", "0xC0 <= text"), ("text[from_] <= 0xF4", "text[from_] <= 0xF5"),
    ("text[from_] <= 0x7F", "text[from_] < 0x7F"), ("0x20 <= text[from_]", "0x1F <= text[from_]"), ("and is_hex(text[from_ + 5])", ""), ('b <= ord("f")', 'b <= ord("g")'),
    ("/bfnrt", "bfnrt"), ("/bfnrt", "/bfnrtu"),
    (' and implies(text[from_] == ord("0"), lambda: to == from_ + 1)', ""), ('digits(text, from_ + 1, to)\n\n', 'True\n\n'), (' or text[from_] == ord("E")', ""),
    (' or text[from_ + 1] == ord("+")', ""), ("or b == 0x0D", ""), ("or b == 0x0A or", "or b == 0x0A or b == 0x0B or"), ('begins_value(b) if a.kind == ord(",")', '(begins_value(b) or b.kind == ord("]")) if a.kind == ord(",")'),
    ('b.name if a.kind == ord(",")', '(b.name or b.kind == ord("}")) if a.kind == ord(",")'), ('(b.kind == ord(",") or b.kind == ord("]"))', '(b.kind == ord(",") or b.kind == ord("]") or begins_value(b))'),
    ("else begins_value(b) if a.kind == ord(\":\")", "else (begins_value(b) or b.kind == ord(',')) if a.kind == ord(\":\")"), ("begins_value(t[i]) if i == 0 else t[i].kind == END", "begins_value(t[i]) or i > 0 and t[i].kind == END"),
    ("b.name or b.kind == ord(\"}\")", "b.kind == STRING or b.kind == ord(\"}\")"), ("implies(t.kind == END, lambda: t.from_ == len(text))", "True"), (" and not t.name", ""),
    ('text[from_ + 3] == ord("l")\n', 'True\n'),
]


def mutants():
    texts = [(t, rfc.is_json(t)) for _, g in groups(1) for t in g]
    source = open(spec.__file__).read()
    for old, new in MUTANTS:
        assert source.count(old) >= 1, old
        m = type(sys)("mutant")
        exec(source.replace(old, new, 1), m.__dict__)
        for text, right in texts:
            try:
                found = any(True for _ in m.readings(text))
            except AssertionError:
                found = None
            if found != right:
                break
        else:
            text = "NOT NOTICED"
        print(f"{old.strip()[:60]!r} -> {new.strip()[:70]!r}: {text}")
    print(len(MUTANTS), "mutants,", len(texts), "texts at most for each")


if __name__ == "__main__":
    if sys.argv[1:] == ["mutants"]:
        mutants()
    else:
        one_level()
        rule_and_neighbours(16)
        tiny()
        compare()
