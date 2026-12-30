"""looks.py K M > FILE: K calls that change nothing, with M reads after each, and a step that only needs the last call."""
import sys
K, M = int(sys.argv[1]), int(sys.argv[2])
print("""fn look(a: &mut [i64]) ensures { final(a).len() == old(a).len(), forall k in 0..old(a).len(): final(a)[k] == old(a)[k] } { }
fn main(n: u64) -> i64 {
    if n < 1000 || n > 100000 { return 0; }
    let mut a = [1; n]; let mut s: i64 = 0;""")
i = 0
for _ in range(K):
    print("    look(&mut a);", " ".join(f"if a[{i + j}] < 0 {{ return 1; }}" for j in range(M))); i += M
print(f"    let before = a; look(&mut a);\n    prove a[{i}] == before[{i}];\n    a[0]\n}}")
