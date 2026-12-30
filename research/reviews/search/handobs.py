"""Obligations at the ends of what the prover takes. handobs.py DIR: one file for each, because some take long."""
import sys
def ob(hyps, goal): return f"(ob 0 0 hand ({' '.join(hyps)}) {goal} ())\n"
def nest(f, n, x):
    for i in range(n): x = f(x, i)
    return x
v = lambda i: f"(var {i})"
# a goal that the first search can't do in a hundredth of the steps: pigeons in holes
def pigeons(n, base):
    x = lambda i, j: f"(eq {v(base + i)} {j})"
    hyps = [nest(lambda p, j: f"(or {p} {x(i, j + 1)})", n - 2, x(i, 0)) for i in range(n)]
    hyps += [f"(not (eq {v(base + i)} {v(base + j)}))" for i in range(n) for j in range(i)]
    return hyps
link = lambda a, b: f"(all 0 {v(1)} (eq (sel {v(a)} (bvar 0)) (sel {v(b)} (bvar 0))))"
T126 = 2**126
O = {
 "minus": ob([f"(le {v(3)} {-T126})", f"(le {T126} (add {v(2)} {v(3)}))", f"(le (mul {v(2)} {v(4)}) 5)", f"(le 0 {v(4)})"], f"(lt {v(4)} (mul {v(2)} {v(4)}))"),
 "minus-upper": ob([f"(le {T126} {v(3)})", f"(le (add {v(2)} {v(3)}) {-T126})", f"(le (mul {v(2)} {v(4)}) 5)", f"(le 0 {v(4)})"], f"(lt {v(4)} (mul {v(2)} {v(4)}))"),
 "not": ob([], nest(lambda p, i: f"(not {p})", 997, "(le 0 0)")),
 "and-deep": ob([], nest(lambda p, i: f"(and (le {v(i)} {v(i)}) {p})", 990, "(all 0 5 (le 0 (bvar 0)))")),
 "and-left": ob([], nest(lambda p, i: f"(and {p} (le {v(i)} {v(i)}))", 990, "(all 0 5 (le 0 (bvar 0)))")),
 "all-deep": ob([f"(all 0 5 (lt (sel {v(1)} (bvar 0)) 0))"], nest(lambda p, i: f"(all 0 {v(2)} {p})", 990, "(le (bvar 989) (bvar 3))")),
 "imp-deep": ob([f"(all 0 5 (lt (sel {v(1)} (bvar 0)) 0))"], nest(lambda p, i: f"(imp (lt {v(i)} {i}) (all 0 {v(2)} {p}))", 450, f"(lt (sel {v(1)} (add {v(3)} {v(4)})) 0)")),
 "imp-left": ob([f"(all 0 5 (lt (sel {v(1)} (bvar 0)) 0))"], nest(lambda p, i: f"(imp {p} (lt (sel {v(1)} {i % 5}) 0))", 990, "false")),
 "add-deep": ob([], f"(le 0 {nest(lambda p, i: f'(add {p} {v(i)})', 990, '0')})"),
 "mul-deep": ob([], f"(le 0 {nest(lambda p, i: f'(mul {p} (add {v(i)} 1))', 990, '1')})"),
 "upd-deep": ob([f"(all 0 (len {v(1)}) (le 0 (sel {v(1)} (bvar 0))))"], f"(all 0 (len {v(1)}) (le 0 (sel {nest(lambda p, i: f'(upd {p} {v(i + 2)} {i})', 400, v(1))} (bvar 0))))"),
 "last-var": ob([f"(le 0 {v(4294967295)})", f"(all 0 9 (le (bvar 0) (sel {v(4294967294)} (bvar 0))))"], f"(all 0 9 (and (le 0 (sel {v(4294967294)} (bvar 0))) (le (bvar 0) {v(4294967295)})))"),
 "last-var-1": ob([f"(all 0 9 (le (bvar 0) (sel {v(4294967293)} (bvar 0))))"] + pigeons(9, 100), f"(all 0 9 (and (all 0 9 (all 0 9 (lt (bvar 1) (bvar 0)))) (le 0 (sel {v(4294967293)} (bvar 0)))))"),
 "many": ob([f"(le 0 {v(i)})" for i in range(5100)], f"(le 0 {v(5)})"),
}
for k in (300, 1000, 2000, 4000):
    # The last link first, so that each round of `refute_part` finds one more array.
    links = [link(10 + i, 11 + i) for i in reversed(range(k))]
    O[f"links-{k}"] = ob(links + pigeons(9, 10_000_000), nest(lambda p, i: f"(and (le (sel {v(10)} {i}) (sel {v(10)} {i})) {p})", 150, f"(lt (sel {v(10)} 3) (sel {v(9)} 0))"))
    O[f"links-only-{k}"] = ob(links, f"(lt (sel {v(10)} 3) (sel {v(9)} 0))")
    O[f"aeq-only-{k}"] = ob([f"(aeq {v(10 + i)} {v(11 + i)})" for i in reversed(range(k))], f"(lt (sel {v(10)} 3) (sel {v(9)} 0))")
for k, t in O.items(): open(f"{sys.argv[1]}/{k}.obs", "w").write(t)
# The same links in the two orders: the first needs a round of `refute_part` for each link, the second one round.
for k in (5000, 10000, 20000):
    for name, order in (("back", list(reversed(range(k)))), ("forth", list(range(k)))):
        t = ob([link(10 + i, 11 + i) for i in order], f"(lt (sel {v(10)} 3) (sel {v(9)} 0))")
        open(f"{sys.argv[1]}/order-{k}-{name}.obs", "w").write(t)
