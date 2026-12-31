"""grammar.troth in Python, one function for each `spec fn` with the same name and the parts in the same order, and a search for a `j`.

    python3 spec.py < TEXT     prints a `j` for which is_json(text, j) holds, or None

An index out of bounds gives 0, as in Troth, and is noted in `outside`, because a contract that depends on one can't be proved.
"""
import sys
from collections import namedtuple

Token = namedtuple("Token", "kind from_ to open int frac name", defaults=(False,))
Json = namedtuple("Json", "tokens count sizes")
outside = []


class Array(tuple):
    zero = 0

    def __getitem__(self, i):
        if 0 <= i < len(self):
            return tuple.__getitem__(self, i)
        outside.append(i)
        return self.zero


class Tokens(Array):
    zero = Token(0, 0, 0, 0, 0, 0)


END, WORD, NUMBER, STRING, NONE = 0, ord("a"), ord("0"), ord('"'), 0xFFFF_FFFF_FFFF_FFFF
KINDS = [END, WORD, NUMBER, STRING, *b"[]{}:,"]


def implies(a, b): return not a or b()


def is_space(b): return b == 0x20 or b == 0x09 or b == 0x0A or b == 0x0D
def spaces(text, from_, to): return all(is_space(text[k]) for k in range(from_, to))
def is_symbol(b): return b in b"[{]}:,"
def begins_value(t): return t.kind == WORD or t.kind == ord("{") or t.kind == ord("[") or t.kind == NUMBER or t.kind == STRING and not t.name


def is_word(text, from_, to):
    return (to == from_ + 4 and text[from_] == ord("n") and text[from_ + 1] == ord("u") and text[from_ + 2] == ord("l") and text[from_ + 3] == ord("l")
            or to == from_ + 4 and text[from_] == ord("t") and text[from_ + 1] == ord("r") and text[from_ + 2] == ord("u") and text[from_ + 3] == ord("e")
            or to == from_ + 5 and text[from_] == ord("f") and text[from_ + 1] == ord("a") and text[from_ + 2] == ord("l") and text[from_ + 3] == ord("s") and text[from_ + 4] == ord("e"))


def is_digit(b): return ord("0") <= b and b <= ord("9")
def digits(text, from_, to): return from_ < to and all(is_digit(text[k]) for k in range(from_, to))
def is_int(text, from_, to): return digits(text, from_, to) and implies(text[from_] == ord("0"), lambda: to == from_ + 1)
def is_frac(text, from_, to): return from_ < to and text[from_] == ord(".") and digits(text, from_ + 1, to)


def is_exp(text, from_, to):
    return (from_ + 1 < to and (text[from_] == ord("e") or text[from_] == ord("E"))
            and (digits(text, from_ + 2, to) if text[from_ + 1] == ord("-") or text[from_ + 1] == ord("+") else digits(text, from_ + 1, to)))


def is_number(text, t):
    return (t.from_ < t.int and t.int <= t.frac and t.frac <= t.to
            and (is_int(text, t.from_ + 1, t.int) if text[t.from_] == ord("-") else is_int(text, t.from_, t.int))
            and (t.int == t.frac or is_frac(text, t.int, t.frac)) and (t.frac == t.to or is_exp(text, t.frac, t.to)))


def is_hex(b): return is_digit(b) or ord("a") <= b and b <= ord("f") or ord("A") <= b and b <= ord("F")
def is_escaped(b): return b in b'"\\/bfnrt'
def is_tail(b): return 0x80 <= b and b <= 0xBF


def is_second(a, b):
    return (is_tail(b) and implies(a == 0xE0, lambda: 0xA0 <= b) and implies(a == 0xED, lambda: b <= 0x9F)
            and implies(a == 0xF0, lambda: 0x90 <= b) and implies(a == 0xF4, lambda: b <= 0x8F))


def is_char(text, from_, to):
    return (to == from_ + 1 and 0x20 <= text[from_] and text[from_] <= 0x7F and text[from_] != ord('"') and text[from_] != ord("\\")
            or to == from_ + 2 and text[from_] == ord("\\") and is_escaped(text[from_ + 1])
            or to == from_ + 6 and text[from_] == ord("\\") and text[from_ + 1] == ord("u") and is_hex(text[from_ + 2]) and is_hex(text[from_ + 3]) and is_hex(text[from_ + 4]) and is_hex(text[from_ + 5])
            or to == from_ + 2 and 0xC2 <= text[from_] and text[from_] <= 0xDF and is_tail(text[from_ + 1])
            or to == from_ + 3 and 0xE0 <= text[from_] and text[from_] <= 0xEF and is_second(text[from_], text[from_ + 1]) and is_tail(text[from_ + 2])
            or to == from_ + 4 and 0xF0 <= text[from_] and text[from_] <= 0xF4 and is_second(text[from_], text[from_ + 1]) and is_tail(text[from_ + 2]) and is_tail(text[from_ + 3]))


def chars(text, sizes, from_, to):
    return (from_ <= to and implies(from_ < to, lambda: sizes[from_] > 0)
            and all(implies(sizes[k] > 0, lambda: k + sizes[k] <= to and is_char(text, k, k + sizes[k]) and implies(k + sizes[k] < to, lambda: sizes[k + sizes[k]] > 0))
                    for k in range(from_, to)))


def is_string(text, sizes, from_, to):
    return from_ + 2 <= to and text[from_] == ord('"') and chars(text, sizes, from_ + 1, to - 1) and text[to - 1] == ord('"')


def is_kind(kind): return kind == END or is_symbol(kind) or kind == WORD or kind == NUMBER or kind == STRING


def is_token(text, sizes, t):
    return (is_kind(t.kind) and implies(t.name, lambda: t.kind == STRING) and t.from_ <= t.to and t.to <= len(text)
            and implies(t.kind == END, lambda: t.from_ == len(text))
            and implies(is_symbol(t.kind), lambda: t.to == t.from_ + 1 and text[t.from_] == t.kind)
            and implies(t.kind == WORD, lambda: is_word(text, t.from_, t.to))
            and implies(t.kind == NUMBER, lambda: is_number(text, t))
            and implies(t.kind == STRING, lambda: is_string(text, sizes, t.from_, t.to)))


def in_array(a, b):
    return (begins_value(b) or b.kind == ord("]")) if a.kind == ord("[") else begins_value(b) if a.kind == ord(",") else (b.kind == ord(",") or b.kind == ord("]"))


def in_object(a, b):
    return ((b.name or b.kind == ord("}")) if a.kind == ord("{")
            else b.name if a.kind == ord(",")
            else b.kind == ord(":") if a.name
            else begins_value(b) if a.kind == ord(":")
            else (b.kind == ord(",") or b.kind == ord("}")))


def fits(t, i):
    return ((begins_value(t[i]) if i == 0 else t[i].kind == END) if t[i].open == NONE
            else t[i].open < i and (in_array(t[i - 1], t[i]) if t[t[i].open].kind == ord("[")
                                    else t[t[i].open].kind == ord("{") and in_object(t[i - 1], t[i])))


def opens(t, i):
    return (t[i + 1].open == i if t[i].kind == ord("[") or t[i].kind == ord("{")
            else t[i].open < i and t[i + 1].open == t[t[i].open].open if t[i].kind == ord("]") or t[i].kind == ord("}")
            else t[i + 1].open == t[i].open)


def is_json(text, j):
    return (len(j.sizes) == len(text) and j.count < len(j.tokens)
            and all(is_token(text, j.sizes, j.tokens[i]) and fits(j.tokens, i) for i in range(0, j.count + 1))
            and spaces(text, 0, j.tokens[0].from_) and j.tokens[0].open == NONE
            and all(j.tokens[i].to <= j.tokens[i + 1].from_ and spaces(text, j.tokens[i].to, j.tokens[i + 1].from_) and opens(j.tokens, i) for i in range(0, j.count))
            and j.tokens[j.count].kind == END)


# From here on, nothing is in grammar.troth.


def some_sizes(text, from_, to):
    """The sizes from `from_` to `to` that chars() needs, or None. No byte starts two characters, which compare.py checks against all sizes."""
    good = {to: None}
    for k in range(to - 1, from_ - 1, -1):
        for n in range(1, to - k + 1):
            if n <= 6 and k + n in good and is_char(text, k, k + n):
                good[k] = n
    if from_ not in good:
        return None
    sizes, k = [0] * (to - from_), from_
    while k < to:
        sizes[k - from_] = good[k]
        k += good[k]
    return sizes


def tokens_at(text, from_, open_):
    """All tokens that start there, with their sizes. is_number is taken apart into the parts that say something about `int`, `frac` and `to`."""
    n = len(text)
    for kind in KINDS:
        if kind == STRING:
            if from_ < n and text[from_] == ord('"'):
                for to in range(from_ + 2, n + 1):
                    sizes = text[to - 1] == ord('"') and some_sizes(text, from_ + 1, to - 1)
                    if sizes is not None and sizes is not False:
                        for name in (False, True):
                            yield Token(kind, from_, to, open_, 0, 0, name), [0, *sizes, 0]
        elif kind == NUMBER:
            start = from_ + 1 if from_ < n and text[from_] == ord("-") else from_
            for int_ in range(start + 1, n + 1):
                if is_int(text, start, int_):
                    for frac in range(int_, n + 1):
                        if frac == int_ or is_frac(text, int_, frac):
                            for to in range(frac, n + 1):
                                if to == frac or is_exp(text, frac, to):
                                    yield Token(kind, from_, to, open_, int_, frac), [0] * (to - from_)
        else:
            for to in range(from_, min(from_ + 5, n) + 1):
                t = Token(kind, from_, to, open_, 0, 0)
                if is_token(text, (), t):
                    yield t, [0] * (to - from_)


def readings(text):
    """All `j`s, up to `int` and `frac` of what is no number, `sizes` where no character starts, and what follows the first END. Each goes through is_json."""
    text = Array(text)
    memo, stack = {}, [((), ())]
    while stack:
        tokens, sizes = stack.pop()
        i = len(tokens)
        if i and tokens[i - 1].kind == END:
            j = Json(Tokens(tokens), i - 1, Array(sizes))
            outside.clear()
            assert is_json(text, j) and not outside, (bytes(text), j, outside)
            yield j
            continue
        if i == 0:
            open_ = NONE
        else:  # what opens() demands
            t = tokens[i - 1]
            open_ = i - 1 if t.kind in b"[{" else tokens[t.open].open if t.kind in b"]}" and t.open < i else t.open
        from_ = len(sizes)
        while True:
            if from_ not in memo:
                memo[from_] = list(tokens_at(text, from_, 0))
            for t, s in memo[from_]:
                now = Tokens((*tokens, t._replace(open=open_)))
                if fits(now, i):
                    stack.append((now, (*sizes, *[0] * (from_ - len(sizes)), *s)))
            if from_ < len(text) and is_space(text[from_]):
                from_ += 1
            else:
                break


if __name__ == "__main__":
    print(next(readings(sys.stdin.buffer.read()), None))
