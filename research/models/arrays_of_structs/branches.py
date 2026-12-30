"""Prints a function with K `else if` chains in a row on an array of structs with four fields, lowered by hand. Each arm stores to another field, so
the equal lengths have to be found across all of them. With `lengths`, there is a `prove` of them after each chain, as the lowering would add it. With `both`,
also one that the length is still the old one, which a programmer can write.

    python3 branches.py K [lengths|both] > branches.troth && troth prove branches.troth
"""
import sys

k = int(sys.argv[1])
what = sys.argv[2] if len(sys.argv) > 2 else ""
hint = "    prove even(a);\n" * (what != "") + "    prove a.f0.len() == old(a).f0.len();\n" * (what == "both")
F = ["f0", "f1", "f2", "f3"]
print("struct Rows { " + ", ".join(f"{f}: [i64]" for f in F) + " }")
print("spec fn even(a: Rows) -> bool { " + " && ".join(f"a.{f}.len() == a.f0.len()" for f in F[1:]) + " }")
print("""fn f(a: &mut Rows, x: i64, i: u64)
    requires { even(a), i < a.f0.len() }
    ensures { even(final(a)), final(a).f0.len() == old(a).f0.len() }
{""")
for j in range(k):
    arms = " else ".join(f"if x == {10 * j + n} {{ a.{f}[i] = x; }}" for n, f in enumerate(F))
    print(f"    {arms} else {{ a.f0[i] = 0; a.f1[i] = 0; a.f2[i] = 0; a.f3[i] = 0; }}\n{hint}", end="")
print("}")
