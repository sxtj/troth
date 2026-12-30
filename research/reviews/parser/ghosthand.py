"""Programs in which an `if` or `match` only does things for proofs, by hand: verified, built, run, and compared with `troth run`. ghosthand.py TROTH"""
import os, subprocess, sys, tempfile, time
T = sys.argv[1]
L = "fn lemma(x: i64) ensures { x <= x } { }\nfn some(a: [i64]) { }\nfn bump(p: &mut i64) -> bool requires { p < 1000 } ensures { final(p) == old(p) + 1 } { p = p + 1; p > 3 }\n"
P = {
 "condition-with-effect": (L + "fn main(n: u8) -> i64 { let mut x: i64 = n as i64; if bump(&mut x) { lemma(x); } if bump(&mut x) { } else { prove x > 0; } x }", ["0", "7"]),
 "effect-in-element": (L + "fn main(n: u8) -> [i64] { let mut a: [i64] = [n as i64; 3]; if bump(&mut a[1]) { some(a); } a }", ["0", "7"]),
 "nested": (L + "fn main(n: u8) -> i64 { let mut x: i64 = n as i64; if n > 3 { if n > 5 { lemma(x); } else if n > 4 { prove n == 5; } else { if bump(&mut x) { lemma(1); } } } x }", ["3", "4", "5", "6"]),
 "return-in-one": (L + "fn main(n: u8) -> i64 { if n > 3 { lemma(1); } else if n > 2 { return 9; } else { lemma(2); } 1 }", ["2", "3", "4"]),
 "match": (L + "enum E { A, B(i64), C([i64]) }\nfn make(n: u8) -> E { if n == 0 { E::A } else if n == 1 { E::B(5) } else { E::C([1; n]) } }\nfn main(n: u8) -> i64 { let e = make(n); match e { E::A => { }, E::B(x) => { lemma(x); } E::C(a) => { some(a); prove a.len() >= 0; } } match e { E::A => 1, E::B(x) => x, E::C(a) => 7 } }", ["0", "1", "3"]),
 "match-of-call": (L + "enum E { A, B(i64) }\nfn make(p: &mut i64) -> E requires { p < 1000 } ensures { final(p) == old(p) + 1 } { p = p + 1; if p == 1 { E::A } else { E::B(5) } }\nfn main(n: u8) -> i64 { let mut x: i64 = n as i64; match make(&mut x) { E::A => { }, E::B(y) => { lemma(y); } } x }", ["0", "1"]),
 "value-of-if": (L + "fn main(n: u8) -> i64 { let y = if n > 3 { lemma(1); 4 } else { prove n <= 3; 5 }; y }", ["3", "4"]),
 "unit-tail": (L + "fn g(n: u8) { if n > 3 { lemma(1) } else { lemma(2) } }\nfn main(n: u8) -> i64 { let u: () = if n > 1 { }; g(n); 3 }", ["3"]),
 "loop-of-nothing": (L + "fn main(n: u8) -> u64 { let mut i: u64 = 0; while i < 10 invariant { i <= 11 } decreases 11 - i { if i > 5 { lemma(1); } if n > 3 { i = i + 1; } else { i = i + 2; } } i }", ["3", "4"]),
 "only-read-by-lemma-if": (L + "fn main(n: u8) -> i64 { let mut k: i64 = 0; let mut a: [i64] = [1; 5]; a[2] = n as i64; k = a[2]; if k > 3 { lemma(k); } else { k = 7; } if k == 7 { some(a); } 1 }", ["3", "4"]),
 "needed-late": (L + "fn main(n: u8) -> i64 { let mut k: i64 = 0; let mut j: i64 = 0; if n > 3 { j = 5; } if j > 2 { k = 8; } if k > 3 { lemma(j); } k }", ["3", "4"]),
 "partial-in-branch": (L + "fn spin(n: u8) -> u8 { let mut k = n; while k > 9 { k = k - 1; } k }\nfn main(n: u8) -> i64 { if n > 3 { let z = spin(n); } 2 }", ["3", "40"]),
 "assert-in-branch": (L + "fn main(n: u8) -> i64 { if n > 3 { assert n > 2; } 2 }", ["3", "4"]),
 "recursive-lemma": (L + "fn down(n: u64) decreases n { if n > 0 { down(n - 1); } }\nfn main(n: u8) -> i64 { if n > 3 { down(200); down(n as u64); } 2 }", ["3", "200"]),
 "shadow": (L + "fn main(n: u8) -> i64 { let x: i64 = 1; if n > 3 { let x: i64 = 2; lemma(x); } let x = x + 1; if x > 1 { let x = x * 2; lemma(x); } x }", ["3", "4"]),
 "tuple-result-dropped": (L + "fn two(n: u8) -> (i64, [i64]) { (1, [n as i64; 2]) }\nfn main(n: u8) -> i64 { if n > 3 { let (a, b) = two(n); if a == 1 { some(b); } } let (c, d) = two(n); c }", ["3", "4"]),
 "lemma-in-lemma": (L + "fn outer(a: [i64]) { if a.len() > 2 { some(a); if a[1] > 0 { lemma(a[1]); } } }\nfn main(n: u8) -> u64 { let a: [i64] = [1; n]; outer(a); a.len() }", ["0", "9"]),
}
# Sizes. `if`s in each other as deep as allowed, each with something for proofs, and a long function.
P["deep-if"] = (L + "fn main(n: u8) -> i64 { " + "".join(f"if n > {i} {{ lemma({i}); " for i in range(95)) + "}" * 95 + " 4 }", ["3", "200"])
P["else-ifs"] = (L + "fn main(n: u8) -> i64 { let mut k: i64 = 0; " + " else ".join(f"if n == {i} {{ lemma({i}); let v{i} = {i}; }}" for i in range(190)) + " if n == 3 { k = 1; } k }", ["3", "4"])
P["long"] = (L + "fn main(n: u8) -> i64 { " + "".join(f"if n > {i % 200} {{ lemma({i}); }} " for i in range(1500)) + " 4 }", ["3"])
bad = 0
with tempfile.TemporaryDirectory() as d:
    for name, (src, args) in P.items():
        f, exe = f"{d}/{name}.troth", f"{d}/{name}"; open(f, "w").write(src); t = time.time()
        b = subprocess.run([T, "build", f, exe], capture_output=True, text=True); t = time.time() - t
        if b.returncode: bad += 1; print(name, "NOT BUILT", b.returncode, (b.stdout + b.stderr)[-400:]); continue
        for a in args:
            want = subprocess.run([T, "run", f, "main", a], capture_output=True, text=True); got = subprocess.run([exe, a], capture_output=True, text=True, timeout=10)
            if (want.stdout, want.returncode) != (got.stdout, got.returncode): bad += 1; print("DIFFERENT", name, a, want.stdout + want.stderr, got.stdout + got.stderr)
        if t > 3: print(name, "built in", round(t, 1), "s")
print(len(P), "programs,", bad, "problems")
