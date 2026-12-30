"""More usual shapes for the storage of arrays: shapes2.py DIR writes them, for both.py. Each should take some 10 ms for n = 200,000."""
import sys
H = """struct S { items: [i64], len: u64 }
struct Two { cur: [i64], last: [i64] }
fn get(a: [i64], i: u64) -> i64 { if i < a.len() { a[i] } else { 0 } }
fn put(a: &mut [i64], i: u64, x: i64) { if i < a.len() { a[i] = x; } }
fn set(mut a: [i64], i: u64, x: i64) -> [i64] { if i < a.len() { a[i] = x; } a }
fn push(mut s: S, x: i64) -> S { if s.len < s.items.len() { s.items[s.len] = x; if s.len < 1000000 { s.len = s.len + 1; } } s }
fn move_on(from: [i64], to: &mut [i64], i: u64) { put(&mut to, i, get(from, i)); }
fn max2(a: [i64], b: [i64], i: u64) -> i64 { if get(a, i) < get(b, i) { get(b, i) } else { get(a, i) } }
fn swap2(t: &mut Two) { let x = t.cur; t.cur = t.last; t.last = x; }
fn maybe(a: [i64], i: u64) -> ([i64], bool) { if i % 2 == 0 { (set(a, i, 1), true) } else { (a, false) } }
"""
def loop(before, body, end="a.len()"):
    return H + f"fn main(n: u64) -> u64 {{ if n > 1000000 {{ return 0; }} let mut a = [1; n]; {before} let mut i: u64 = 0; let mut x: i64 = 0; while i < n decreases n - i {{ {body} i = i + 1; }} {end} }}\n"
P = {
 "push": loop("let mut s = S { items: a, len: 0 };", "s = push(s, x);", "s.items.len()"),
 "buffers": loop("let mut b = a;", "move_on(a, &mut b, i); let t = a; a = b; b = t;"),
 "buffers-struct": loop("let mut t = Two { cur: a, last: a };", "t.cur[i % 2] = x; swap2(&mut t);".replace("t.cur[i % 2] = x;", "if t.cur.len() > 2 { t.cur[i % 2] = x; }"), "t.cur.len()"),
 "buffers-args": loop("let mut b = [0; n];", "move_on(a, &mut b, i); move_on(b, &mut a, i);"),
 "tuple-maybe": loop("", "let (b, c) = maybe(a, i); a = b; if c { x = 1; }"),
 "old-read-later": loop("", "let was = a; put(&mut a, i, 2); x = get(was, 0);"),  # needs a copy
 "old-one-number": loop("", "let was = get(a, i); put(&mut a, i, 2); x = was;"),
 "both-read": loop("let b = a;", "x = max2(a, b, i); x = max2(b, a, i);"),
 "nested": loop("let mut k: u64 = 0;", "k = 0; while k < 3 decreases 3 - k { put(&mut a, i, x); let b = a; x = get(b, k); k = k + 1; }"),
 "branch-copy": loop("let b = a;", "if i == 0 { a = b; } put(&mut a, i, 3);"),
 "branch-give": loop("let mut s = S { items: a, len: 0 };", "if i % 2 == 0 { s = push(s, 1); } else { let q = s; x = get(q.items, i); s = push(q, x); }", "s.len"),
 "match-state": H + """enum St { Empty, Full([i64], u64) }
fn next(s: St, n: u64) -> St { if n > 1000000 { return s; } match s { St::Empty => { St::Full([0; n], 0) } St::Full(mut a, i) => { if i < a.len() { a[i] = 1; } St::Full(a, if i < 1000000 { i + 1 } else { 0 }) } } }
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } let mut s = St::Empty; let mut i: u64 = 0; while i < n decreases n - i { s = next(s, n); i = i + 1; } match s { St::Empty => { 0 } St::Full(a, i) => { a.len() } } }
""",
 "rec-table": H + """fn fill(input: [i64], table: &mut [i64], d: u64) -> i64 decreases d { if d == 0 { return get(input, 0); } let r = fill(input, &mut table, d - 1); put(&mut table, d, r); get(table, d - 1) }
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } let a = [1; n]; let mut t = [0; n]; let x = fill(a, &mut t, n); t.len() }
""",
 "rec-search": H + """fn find(a: [i64], lo: u64, hi: u64) -> u64 decreases hi - lo { if lo >= hi || hi > 1000000 { return lo; } let m = lo + (hi - lo) / 2; if m >= lo && m < hi && get(a, m) < 5 { find(a, m + 1, hi) } else if m < hi && m >= lo { find(a, lo, m) } else { lo } }
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } let mut a = [1; n]; let mut i: u64 = 0; let mut r: u64 = 0; while i < n decreases n - i { r = find(a, 0, n); put(&mut a, r, 1); i = i + 1; } a.len() }
""",
 "rec-build": H + """fn build(mut a: [i64], d: u64) -> [i64] decreases d { if d == 0 { return a; } if d < a.len() { a[d] = 1; } let b = build(a, d - 1); set(b, d, 2) }
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } let a = build([0; n], n); a.len() }
""",
}
for k, t in P.items(): open(f"{sys.argv[1]}/{k}.troth", "w").write(t)
