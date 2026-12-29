#!/usr/bin/env python3
"""Rows of n `if`s that change a factor of a product, before a claim that has nothing to do with the product.

    rows.py OUT N.. -- NAME=TROTH:TROTHCK..     prints seconds for each, with * if not verified
"""
import os, subprocess, sys, time

FORMS = {
    # The permutation is only looked for when there is nothing left to split.
    "perm": ("mut a: [i64], ", "-> [i64] requires { a.len() >= 2 } ensures { permutation(result, old(a)) }",
             "let q = s * x; let t = a[0]; a[0] = a[1]; a[1] = t; a"),
    # An instance of an instance.
    "nested": ("a: [i64], ", "requires { a.len() == 3, forall i in 0..3: forall j in i..3: a[i] <= a[j] }",
               "let q = s * x; prove a[0] <= a[2];"),
    "none": ("", "", "let q = s * x; prove x <= 10;"),
    "false": ("", "", "let q = s * x; prove x <= 9;"),
    "bound": ("", "", "let q = s * x; prove q <= 10 * N;"),
}


def source(form, n):
    params, contract, end = FORMS[form]
    bs = ", ".join(f"b{i}: bool" for i in range(n))
    contract = contract.replace("requires {", "requires { 0 <= x, x <= 10, ") if "requires" in contract else "requires { 0 <= x, x <= 10 } " + contract
    ifs = "".join(f"if b{i} {{ s = s + 1; }} " for i in range(n))
    return f"fn f({params}x: i64, {bs}) {contract} {{ let mut s: i64 = 0; {ifs}{end.replace('N', str(n))} }}\n"


if __name__ == "__main__":
    out, *args = sys.argv[1:]
    k = args.index("--")
    os.makedirs(out, exist_ok=True)
    for form in FORMS:
        for n in map(int, args[:k]):
            path = f"{out}/{form}{n}.troth"
            open(path, "w").write(source(form, n))
            row = []
            for tool in args[k + 1:]:
                name, cmd = tool.split("=")
                troth, checker = cmd.split(":")
                start = time.time()
                p = subprocess.run([troth, "prove", path], capture_output=True, text=True, env=os.environ | {"TROTHCK": checker, "TROTH_SECONDS": "60"})
                row.append(f"{name} {time.time() - start:6.2f}{' ' if p.returncode == 0 else '*'}")
                if p.returncode not in (0, 1): row.append(p.stderr[:200])
            print(f"{form:7} {n:3}", *row, flush=True)
