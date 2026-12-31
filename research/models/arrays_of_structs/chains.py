"""As branches.py, but with a real array of structs, so that the lowering adds the claims about lengths. With `claim`, `ensures` says that the length stays, and
with `length`, there is a `prove` of that after each chain.

    python3 chains.py K [claim] [length] > chains.troth && troth prove chains.troth
"""
import sys
k = int(sys.argv[1]); length = "length" in sys.argv; claim = "claim" in sys.argv
F = ["f0", "f1", "f2", "f3"]
print("struct Row { " + ", ".join(f"{f}: i64" for f in F) + " }")
ens = "ensures { final(a).len() == old(a).len() }" if claim else ""
print(f"fn f(a: &mut [Row], x: i64, i: u64)\n    requires {{ i < a.len() }}\n    {ens}\n{{")
for j in range(k):
    arms = " else ".join(f"if x == {10 * j + n} {{ a[i].{f} = x; }}" for n, f in enumerate(F))
    print(f"    {arms} else {{ a[i] = Row {{ f0: 0, f1: 0, f2: 0, f3: 0 }}; }}")
    if length: print("    prove a.len() == old(a).len();")
print("}")
