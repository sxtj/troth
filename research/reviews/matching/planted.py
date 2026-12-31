"""Plants mistakes in matching.troth. For each: does `troth prove` still accept it, and does test `matching` in serve.rs notice it?

    python3 tools/limit.py --seconds 590 4 python3 research/reviews/matching/planted.py TEST_BINARY [NAME..]

TEST_BINARY is target/debug/deps/serve-*, from `cargo test -p troth --test serve --no-run`. The contracts of `order`, `cancel`, `apply`, `step` and
`start`, and all `spec fn`s, stay as they are. Writes to target/work, and changes the example only while the test runs.
"""
import os, pathlib, subprocess, sys

FILE = pathlib.Path("examples/loops/matching.troth")
WORK = pathlib.Path("target/work")
TROTH = "target/release/troth"
SOURCE = FILE.read_text()

ORDER = "Done::New(id, order(&mut b, &mut t, l.kind == b'B', l.a, l.b))"
READ = "    if l.ends { l.kind = WRONG; }\n"
SPACE = "    if x == b' ' && (l.spaces == 0"
BYTE = "l.kind = if x == b'B' || x == b'S' || x == b'C' { x } else { WRONG };"
STEP = "    let mut i: u64 = 0;\n    while i < input.len()\n"
CANCEL = "return Done::Cancelled(cancel(&mut b, l.a));"
FIELDS = ("struct Line { kind: u8, ", "struct Line { many: u8, kind: u8, ")
EMPTY = ("Line { kind: 0, ", "Line { many: 0, kind: 0, ")

PLANTS = {
    # `order` and `cancel` themselves.
    "keeps-one-less": [("Rest::Waits(insert(&mut own, Order { key: key, id: id, qty: left }, low, high))", "Rest::Waits(insert(&mut own, Order { key: key, id: id, qty: if left > 1 { left - 1 } else { left } }, low, high))")],
    "worse-price-waits": [("Rest::Waits(insert(&mut own, Order { key: key, id: id, qty: left }, low, high))", "Rest::Waits(insert(&mut own, Order { key: low, id: id, qty: left }, low, high))")],
    "refuses-at-99": [("if own.len == PLACES { return Rest::Refused; }", "if own.len >= PLACES - 1 { return Rest::Refused; }")],
    "refuses-silently": [("if own.len == PLACES { return Rest::Refused; }", "if own.len == PLACES { return Rest::Nothing; }")],
    "same-number-twice": [("    b.next = id + 1;\n    if buys", "    b.next = id;\n    if buys")],
    "number-of-another": [("    b.next = id + 1;\n    if buys {", "    b.next = id + 1;\n    let id = if id > 1 { id - 1 } else { id };\n    if buys {")],
    "trade-of-nothing": [("    if left == 0 || s.len == 0 { return; }", "    if s.len == 0 { return; }")],
    "says-less": [("Trade { id: o.id, key: o.key, qty: o.qty }", "Trade { id: o.id, key: o.key, qty: 1 }")],
    "wrong-partner": [("Trade { id: o.id, key: o.key, qty: left }", "Trade { id: s.orders[0].id, key: o.key, qty: left }")],
    "own-price": [("Trade { id: o.id, key: o.key, qty: left }", "Trade { id: o.id, key: -key, qty: left }")],
    "stops-after-one": [("while s.len > 0 && s.orders", "while s.len > 0 && t.count == 0 && s.orders")],
    "cancels-its-neighbour": [("remove(&mut b.buy, p, next, 1, LARGEST);", "remove(&mut b.buy, if p > 0 { p - 1 } else { p }, next, 1, LARGEST);")],
    "cancel-empties-other": [("remove(&mut b.buy, p, next, 1, LARGEST);", "remove(&mut b.buy, p, next, 1, LARGEST);\n        b.sell.len = 0;")],
    "last-come-first": [
        ("s.orders[p - 1].key >= x.key\n        invariant { p <= n, forall k in p..n: s.orders[k].key >= x.key }", "s.orders[p - 1].key > x.key\n        invariant { p <= n, forall k in p..n: s.orders[k].key > x.key }"),
    ],
    "says-wrong-rest": [("        let qty = b.sell.orders[p].qty;\n", "        let qty = b.sell.orders[0].qty;\n")],
    "empties-arrays-behind": [("    s.len = s.len - 1;\n}", "    s.len = s.len - 1;\n    s.orders[s.len].id = 7;\n    s.orders[s.len].qty = -7;\n}")],
    # `apply`, `write`, `step`, `start`: the program around them.
    "apply-drops-orders": [(ORDER, "if l.a > 0 { b.next = b.next + 1; return Done::Nothing; }\n    " + ORDER)],
    "apply-cancel-empties": [(CANCEL, "let gone = cancel(&mut b, l.a); b.buy.len = 0; b.sell.len = 0; return Done::Cancelled(gone);")],
    "apply-cancels-another": [(ORDER, "let rest = order(&mut b, &mut t, l.kind == b'B', l.a, l.b);\n    let gone = cancel(&mut b, 1);\n    Done::New(id, rest)")],
    "apply-other-side": [(ORDER, ORDER.replace("b'B'", "b'S'"))],
    "apply-one-each": [(ORDER, ORDER.replace("l.b", "1"))],
    "apply-swaps": [(ORDER, ORDER.replace("l.a, l.b", "l.b, l.a"))],
    "write-invents-trades": [("put_trade(&mut o, x.id, ", "put_trade(&mut o, 1, ")],
    "write-hides-trades": [("                put_trade(&mut o, x.id, if x.key < 0 { -x.key } else { x.key }, x.qty);\n", "")],
    "start-at-5": [("sell: nobody(), next: 1 }", "sell: nobody(), next: 5 }")],
    "read-refuses-all": [("    l\n}\n\n/// Writes what", "    l.kind = WRONG;\n    l\n}\n\n/// Writes what")],
    "step-new-book": [("            s.line = no_line();\n", "            s.line = no_line();\n            s.book = Book { buy: nobody(), sell: nobody(), next: 1 };\n")],
    "step-empties-book": [("            s.line = no_line();\n", "            s.line = no_line();\n            s.book.buy.len = 0;\n            s.book.sell.len = 0;\n")],
    "step-new-book-late": [("    (s, resized(o, o.len))", "    if s.book.next > 1000000 { s = start(); }\n    (s, resized(o, o.len))")],
    # Text that the first version of the test didn't have.
    "piece-without-end": [
        (STEP, "    let mut ends = false;\n" + STEP),
        ("            s.line = no_line();\n", "            s.line = no_line();\n            ends = true;\n"),
        ("    (s, resized(o, o.len))", "    if !ends { s.line = no_line(); }\n    (s, resized(o, o.len))"),
    ],
    "return-lost-at-cut": [(STEP, "    s.line.ends = false;\n" + STEP)],
    "longest-20000": [("const LONGEST: u64 = 1000000000;", "const LONGEST: u64 = 20000;")],
    "largest-quantity": [("    if n > LARGEST {", "    if n > LARGEST || l.spaces == 2 && n == LARGEST {")],
    "long-line": [FIELDS, EMPTY, (READ, READ + "    if l.many < 60 { l.many = l.many + 1; } else { l.kind = WRONG; }\n")],
    "zeros-in-quantity": [(SPACE, "    if l.spaces == 2 && l.b == 0 && x == b'0' && l.kind != WRONG { l.b = 0; l.a = 0; return l; }\n" + SPACE)],
    "zeros-in-cancel": [(SPACE, "    if l.kind == b'C' && l.spaces == 1 && l.a == 0 && x == b'0' { l.kind = WRONG; return l; }\n" + SPACE)],
    "no-numbers-left": [("    if l.kind != b'B' && l.kind != b'S' || l.a == 0", "    if b.next > LARGEST { return Done::Cancelled(Gone::Nowhere); }\n    if l.kind != b'B' && l.kind != b'S' || l.a == 0")],
    "small-s": [(BYTE, "l.kind = if x == b's' { b'S' } else { if x == b'B' || x == b'S' || x == b'C' { x } else { WRONG } };")],
    "two-returns": [(READ, "    if l.ends && (x != b'\\r' || l.kind == 0) { l.kind = WRONG; }\n")],
    "two-spaces": [(SPACE, "    if x == b' ' && l.spaces == 2 && l.b == 0 { return l; }\n" + SPACE)],
    "tab": [(SPACE, "    if x == 9 && l.spaces == 1 && l.a > 0 && l.kind != b'C' { l.spaces = 2; return l; }\n" + SPACE)],
    "bytes-from-128": [("    if x < b'0' || x > b'9' ||", "    if x < b'0' || x > b'9' && x < 128 ||")],
    "nul-line": [(BYTE, "l.kind = if x == b'B' || x == b'S' || x == b'C' || x == 0 { x } else { WRONG };")],
    # The test should notice these.
    "forgets-the-line": [(STEP, "    s.line = no_line();\n" + STEP)],
    "return-then-cut": [(STEP, "    if s.line.ends && input.len() > 0 { s.line.kind = WRONG; }\n" + STEP)],
    "price-and-quantity": [("if x.key < 0 { -x.key } else { x.key }, x.qty);", "x.qty, if x.key < 0 { -x.key } else { x.key });")],
    "minus": [("        put(&mut o, b'0' + digits[i]);", "        put(&mut o, b'0' + digits[i] % 9);")],
    "f-is-r": [("put_line(&mut o, b'F', ", "put_line(&mut o, b'R', ")],
    "zero-price": [("|| l.a == 0 || l.b == 0 ||", "|| l.b == 0 ||")],
    "end-is-a-line": [("    (s, resized(o, o.len))", "    if input.len() == 0 && s.line.kind != 0 { let done = apply(&mut s.book, &mut t, s.line); write(&mut o, t, done); }\n    (s, resized(o, o.len))")],
}


def planted(changes):
    text = SOURCE
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def main():
    test, names = sys.argv[1], sys.argv[2:] or list(PLANTS)
    WORK.mkdir(parents=True, exist_ok=True)
    clean = {k: v for k, v in os.environ.items() if k != "TROTHCK"}
    for name in names:
        text = planted(PLANTS[name])
        path = WORK / f"{name}.troth"
        path.write_text(text)
        done = subprocess.run([TROTH, "prove", str(path)], capture_output=True, text=True, env=clean)
        last = (done.stdout.strip().splitlines() or done.stderr.strip().splitlines())[-1].split(": ", 1)[-1]
        errors = [l.split("error", 1)[1][:90] for l in (done.stdout + done.stderr).splitlines() if ": error" in l]
        noticed = "-"
        if done.returncode == 0:
            FILE.write_text(text)
            try:
                run = subprocess.run([test, "--exact", "matching"], capture_output=True, text=True, env=clean, timeout=60)
                noticed = "no" if run.returncode == 0 else "YES: " + next((l for l in run.stdout.splitlines() if "seed" in l or "after" in l or "left ==" in l), "?")[:70]
            except subprocess.TimeoutExpired:
                noticed = "YES, but it hangs"
            finally:
                FILE.write_text(SOURCE)
        print(f"{name:22} {last:60} test notices: {noticed}", *errors[:3], sep="\n    ", flush=True)


main()
