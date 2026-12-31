"""Is a text JSON? Straight from the ABNF of RFC 8259 and RFC 3629, which stands below as it stands there, without comments.

    python3 rfc.py < TEXT      prints True or False

A small ABNF reader makes a matcher of each rule. A matcher gives the set of all places where the rule can end, so no choice is made for the grammar.
RFC 3629 is applied to the bytes, and gives code points. RFC 8259 is applied to these, since `unescaped` speaks of code points up to 10FFFF.
"""
import re, sys

UTF8 = """
UTF8-octets = *( UTF8-char )
UTF8-char = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
UTF8-1 = %x00-7F
UTF8-2 = %xC2-DF UTF8-tail
UTF8-3 = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) / %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
UTF8-4 = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) / %xF4 %x80-8F 2( UTF8-tail )
UTF8-tail = %x80-BF
"""
JSON = """
JSON-text = ws value ws
begin-array = ws %x5B ws
begin-object = ws %x7B ws
end-array = ws %x5D ws
end-object = ws %x7D ws
name-separator = ws %x3A ws
value-separator = ws %x2C ws
ws = *( %x20 / %x09 / %x0A / %x0D )
value = false / null / true / object / array / number / string
false = %x66.61.6c.73.65
null = %x6e.75.6c.6c
true = %x74.72.75.65
object = begin-object [ member *( value-separator member ) ] end-object
member = string name-separator value
array = begin-array [ value *( value-separator value ) ] end-array
number = [ minus ] int [ frac ] [ exp ]
decimal-point = %x2E
digit1-9 = %x31-39
e = %x65 / %x45
exp = e [ minus / plus ] 1*DIGIT
frac = decimal-point 1*DIGIT
int = zero / ( digit1-9 *DIGIT )
minus = %x2D
plus = %x2B
zero = %x30
string = quotation-mark *char quotation-mark
char = unescaped / escape ( %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 / %x75 4HEXDIG )
escape = %x5C
quotation-mark = %x22
unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
DIGIT = %x30-39
HEXDIG = DIGIT / %x41-46 / %x61-66
"""  # The last two are from RFC 5234, where "A" to "F" in quotation marks are also the small letters.


def grammar(source):
    """name -> matcher(s, i) -> set of ends"""
    rules, memo, last = {}, {}, [None]

    def rule(name):
        def match(s, i):
            if last[0] is not s:
                memo.clear()
                last[0] = s
            key = name, i
            if key not in memo:
                memo[key] = rules[name](s, i)
            return memo[key]
        return match

    def alternation(w):
        parts = [concatenation(w)]
        while w and w[0] == "/":
            w.pop(0)
            parts.append(concatenation(w))
        return parts[0] if len(parts) == 1 else lambda s, i: set().union(*(p(s, i) for p in parts))

    def concatenation(w):
        parts = []
        while w and w[0] not in "/)]":
            parts.append(repetition(w))

        def match(s, i):
            ends = {i}
            for p in parts:
                ends = {k for e in ends for k in p(s, e)}
                if not ends:
                    break
            return ends
        return match

    def repetition(w):
        m = re.fullmatch(r"(\d*)(\*?)", w[0])
        if not m:
            return element(w)
        w.pop(0)
        least = int(m[1] or 0)
        most = None if m[2] else least
        p = element(w)

        def match(s, i):
            now, ends, n = {i}, set(), 0
            while now:
                if n >= least:
                    ends |= now
                if n == most:
                    break
                now = {k for e in now for k in p(s, e)} - (ends if n >= least else set())
                n += 1
            return ends
        return match

    def element(w):
        x = w.pop(0)
        if x in "([":
            p = alternation(w)
            assert w.pop(0) == {"(": ")", "[": "]"}[x]
            return p if x == "(" else lambda s, i: p(s, i) | {i}
        if not x.startswith("%x"):
            return rule(x)
        if "-" in x:
            lo, hi = (int(h, 16) for h in x[2:].split("-"))
            return lambda s, i: {i + 1} if i < len(s) and lo <= s[i] <= hi else set()
        word = [int(h, 16) for h in x[2:].split(".")]
        return lambda s, i: {i + len(word)} if list(s[i : i + len(word)]) == word else set()

    for line in source.strip().splitlines():
        name, body = line.split(" = ")
        w = re.findall(r"%x[0-9A-Fa-f.-]+|\d*\*|\d+(?=[A-Z(])|[A-Za-z][A-Za-z0-9-]*|[()\[\]/]", body)
        assert "".join(w) == body.replace(" ", ""), line
        rules[name] = alternation(w)
        assert not w
    assert all(n in rules for n in re.findall(r"(?<![%\w-])[A-Za-z][\w-]*", source))
    return {n: rule(n) for n in rules}


utf8, json = grammar(UTF8), grammar(JSON)


def code_points(data):
    """The code points of the bytes, or None if they aren't UTF-8 by RFC 3629."""
    if len(data) not in utf8["UTF8-octets"](data, 0):
        return None
    out = []
    for b in data:
        if b < 0x80:
            out.append(b)
        elif b >= 0xC0:
            out.append(b & (0x1F if b < 0xE0 else 0x0F if b < 0xF0 else 0x07))
        else:
            out[-1] = out[-1] << 6 | b & 0x3F
    return tuple(out)


def is_json(data, rule="JSON-text"):
    points = code_points(bytes(data))
    return points is not None and len(points) in json[rule](points, 0)


if __name__ == "__main__":
    print(is_json(sys.stdin.buffer.read()))
