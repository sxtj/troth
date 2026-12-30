#!/usr/bin/env python3
"""Verified programs in which native code copies or keeps an array that nobody needs, and how long they take. `stages-between` is partial.

    python3 tools/limit.py --seconds 170 4 python3 research/reviews/arrays/shapes.py TROTH [NAME..]

TROTH is the compiler, so that two versions can be compared. If TROTHCK is set, it is used for both.
"""
import os, subprocess, sys, tempfile, time

HELP = """fn get(a: [i64], i: u64) -> i64 { if i < a.len() { a[i] } else { 0 } }
fn half(i: u64) -> u64 { i / 2 }
fn add(sum: &mut i64, a: [i64], i: u64) { if i < a.len() && sum < 1000 && a[i] < 1000 { sum = a[i]; } }
fn rare(mut a: [i64], c: bool) -> u64 { if c && a.len() > 0 { a[0] = 1; } a.len() }
fn first(a: [i64], c: bool) -> i64 { let mut b = a; if c { b = [0; 3]; } if b.len() > 0 { b[0] } else { 0 } }
fn put(mut a: [i64], i: u64) -> ([i64], u64) { if i < a.len() { a[i] = 1; } (a, a.len()) }
fn set(mut a: [i64], i: u64) -> [i64] { if i < a.len() { a[i] = 1; } a }
fn step(was: [i64], a: &mut [i64], i: u64) { let x = get(was, i); if i < a.len() { a[i] = x; } }
enum E { None, Some([i64]) }
struct S { items: [i64], k: u64 }
"""
LOOP = """fn main(n: u64) -> u64 {{
    if n > 1000000 {{ return 0; }}
    let mut a = [1; n]; {before} let mut i: u64 = 0; let mut x: i64 = 0; let mut k: u64 = 0;
    while i < n decreases n - i {{ {body} i = i + 1; }}
    a.len()
}}
"""
# What is before the loop, and what is in it.
SHAPES = {
    "call": ("", "x = get(a, half(i));"),
    "call-let": ("", "let j = half(i); x = get(a, j);"),
    "if": ("", "x = get(a, if i > 5 { i - 5 } else { 0 });"),
    "element": ("let mut s = [0; 9];", "if s.len() == 9 { add(&mut s[i % 9], a, i); }"),
    "element-let": ("let mut s = [0; 9];", "if s.len() == 9 { let mut t = s[i % 9]; add(&mut t, a, i); s[i % 9] = t; }"),
    "match": ("let e = E::Some(a);", "match e { E::None => { } E::Some(b) => { if i < b.len() { x = b[i]; } } }"),
    "struct": ("let s = S { items: a, k: 1 };", "let t = s; k = t.k;"),
    "either": ("let b = a;", "let c = if x > 0 { a } else { b }; if i < c.len() { x = c[i]; }"),
    "rare": ("", "k = rare(a, false);"),
    "first": ("", "x = first(a, false);"),
    "set": ("", "a = set(a, a.len() / 2);"),
    "both": ("", "let was = a; step(was, &mut a, i);"),
    "release": ("let c = [0; 1];", "let mut b = a; if i < b.len() { x = b[i]; } b = c; if i < a.len() { a[i] = 1; }"),
    "length": ("", "let (b, m) = put(a, i); a = b; k = m;"),
}
# Recursion: each level keeps an array that it reads afterwards, a copy of what it got, or the array that it passes on.
DEEP = {
    "depth": """fn f(mut a: [i64], d: u64) -> u64 decreases d {
    if d == 0 { if a.len() > 0 { a[0] = 1; } return a.len(); }
    let r = f(a, d - 1);
    if r < a.len() { r } else { a.len() }
}
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } f([0; n], 1000) }
""",
    "snapshot": """fn f(a: &mut [i64], d: u64) -> u64 decreases d {
    let before = a;
    if d == 0 { if a.len() > 0 { a[0] = 1; } return 0; }
    let r = f(&mut a, d - 1);
    if r < before.len() { r } else { 0 }
}
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } let mut a = [0; n]; f(&mut a, 1000) }
""",
    "stages": """fn next(a: [i64]) -> [i64] { let mut b = [1; a.len()]; if a.len() > 0 { b[0] = a[0] / 2; } b }
fn run(state: [i64], steps: u64) -> u64 decreases steps {
    if steps == 0 { return state.len(); }
    let s = next(state);
    run(s, steps - 1)
}
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } run([1; n], 1000) }
""",
}
# The same as `both` and `stages`, with functions in between that pass the arrays on, and functions that each make an array for the next one.
BETWEEN = 12
DEEP["both-between"] = HELP + "".join(
    f"fn g{i}(was: [i64], a: &mut [i64], i: u64) {{ {f'g{i + 1}' if i + 1 < BETWEEN else 'step'}(was, &mut a, i); }}\n" for i in range(BETWEEN)
) + LOOP.format(before="", body="let was = a; g0(was, &mut a, i);")
DEEP["stages-between"] = DEEP["stages"].replace("run(s, steps - 1)", "g0(s, steps - 1)").replace(" decreases steps", "") + "".join(
    f"fn g{i}(s: [i64], steps: u64) -> u64 {{ {f'g{i + 1}' if i + 1 < BETWEEN else 'run'}(s, steps) }}\n" for i in range(BETWEEN))
DEEP["pipeline"] = DEEP["stages"].split("\n")[0] + "\n" + "".join(
    f"fn g{i}(a: [i64]) -> u64 {{ let b = next(a); {f'g{i + 1}(b)' if i + 1 < BETWEEN else 'b.len()'} }}\n" for i in range(BETWEEN)
) + "fn main(n: u64) -> u64 { if n > 1000000 { return 0; } g0([1; n]) }\n"

if __name__ == "__main__":
    troth, *names = sys.argv[1:]
    with tempfile.TemporaryDirectory() as d:
        for name in names or [*SHAPES, *DEEP]:
            before, body = SHAPES.get(name, ("", ""))
            with open(f"{d}/a", "w") as f: f.write(DEEP.get(name) or HELP + LOOP.format(before=before, body=body))
            built = subprocess.run([troth, "build", f"{d}/a", f"{d}/p"], capture_output=True, text=True)
            assert built.returncode == 0, (name, built.stdout, built.stderr)
            row = []
            subprocess.run([f"{d}/p", "1"], capture_output=True)  # macOS looks at a new program first
            for n in (100_000, 200_000):
                start = time.time()
                # The most memory of all children so far would be too much, so `time` starts it.
                run = subprocess.run(["/usr/bin/time", "-l" if sys.platform == "darwin" else "-v", f"{d}/p", str(n)], capture_output=True, text=True)
                took = time.time() - start
                peak = next(int(w) for l in run.stderr.lower().splitlines() if "maximum resident" in l for w in l.split() if w.isdigit())
                row.append(f"{took:5.2f} s {peak / (10**6 if sys.platform == 'darwin' else 10**3):6.0f} MB, exit code {run.returncode}")
            print(f"{name:12}", " | ".join(row), flush=True)
