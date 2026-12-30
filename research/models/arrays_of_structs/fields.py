"""Prints `insert_at` and `remove_at` for an array of structs with N fields, as the lowering would give it: one array for each field.

    python3 fields.py N > insert.troth && troth prove insert.troth
"""
import sys

n = int(sys.argv[1])
F = [f"f{i}" for i in range(n)]
each = lambda text, sep=" && ": sep.join(text.replace("#", f) for f in F)
even = lambda a: each(f"{a}.#.len() == {a}.f0.len()")
print(f"""struct Row {{ {each('#: i64', ', ')} }}
struct Rows {{ {each('#: [i64]', ', ')} }}
spec fn even(a: Rows) -> bool {{ {even('a')} }}
spec fn at(a: Rows, i: u64) -> Row {{ Row {{ {each('#: a.#[i]', ', ')} }} }}

fn insert_at(a: &mut Rows, n: u64, p: u64, x: Row)
    requires {{ p <= n, n < a.f0.len(), even(a) }}
    ensures {{
        final(a).f0.len() == old(a).f0.len(), even(final(a)), at(final(a), p) == x,
        forall k in 0..p: at(final(a), k) == at(old(a), k),
        forall k in p + 1..n + 1: at(final(a), k) == at(old(a), k - 1),
    }}
{{
    let mut i = n;
    while i > p
        invariant {{
            p <= i, i <= n, a.f0.len() == old(a).f0.len(), even(a),
            forall k in 0..i: at(a, k) == at(old(a), k),
            forall k in i + 1..n + 1: at(a, k) == at(old(a), k - 1),
        }}
        decreases i
    {{
        {each('a.#[i] = a.#[i - 1];', ' ')}
        i = i - 1;
    }}
    {each('a.#[p] = x.#;', ' ')}
}}""")
