"""Programs with many branches that store to arrays of structs: many.py DIR."""
import sys
d = sys.argv[1]
def w(name, text): open(f"{d}/{name}.troth", "w").write(text + "\n")
def fields(n): return "struct P { " + ", ".join(f"f{i}: i64" for i in range(n)) + " }\n"
for nf, ks in ((4, (40, 80, 120, 160)), (8, (20, 40, 80)), (16, (10, 20, 40)), (2, (120, 200))):
    for k in ks:
        w(f"ifs_{nf}f_{k}", fields(nf) + "fn f(mut a: [P], x: i64) requires { a.len() > 0 } {\n" + "\n".join(f"    if x == {i} {{ a[0].f{i % nf} = {i}; }}" for i in range(k)) + "\n}")
        w(f"chain_{nf}f_{k}", fields(nf) + "fn f(mut a: [P], x: i64) requires { a.len() > 0 } {\n    " + " else ".join(f"if x == {i} {{ a[0].f{i % nf} = {i}; }}" for i in range(k)) + "\n}")
for k in (4, 8, 12, 16, 24):  # chains of 5 in a row, as in the design
    w(f"rows_of_chains_{k}", fields(4) + "fn f(mut a: [P], x: i64) requires { a.len() > 0 } {\n" + "\n".join("    " + " else ".join(f"if x == {i * 5 + j} {{ a[0].f{j % 4} = {i}; }}" for j in range(5)) for i in range(k)) + "\n}")
for k in (2, 4, 8, 16):  # the same with integers in arrays of their own
    w(f"whole_{k}", fields(4) + "fn f(mut a: [P], mut b: [P], x: i64) requires { a.len() > 0, b.len() > 0 } {\n" + "\n".join(f"    if x == {i} {{ a = b; }} else {{ b = a; }}" for i in range(k)) + "\n}")
