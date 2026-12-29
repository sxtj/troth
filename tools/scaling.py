#!/usr/bin/env python3
"""Writes scaling programs for `crates/troth/examples/bench.rs`, and grows them until they stop working.

    scaling.py gen DIR FAMILY:N[,N..]..           writes FAMILY-N.troth and its false near miss FAMILY-N-false.troth
    scaling.py falsify TROTH FILE..               runs the counterexample of each near miss
    scaling.py grow BENCH DIR JSON [FAMILY..]     benchmarks each family at growing sizes

Every program has a contract that says something. A near miss differs in one claim, which is false: its first line names
a run that shows it. `grow` stops a family when a step takes more than STEP_SECONDS or STEP_MB, when the compiler
rejects it, or when two sizes in a row aren't verified. Run `falsify` and `grow` under tools/limit.py.
"""
import json, os, subprocess, sys

STEP_SECONDS, STEP_MB = 5, 1000
ROUND_SECONDS, ROUND_GB = 20, 1.5  # for one round of one program, enforced by bench


def program(body, false_run=None):
    return (f"// counterexample: {false_run}\n" if false_run else "") + body


def clauses(items):
    return "{ " + ",\n              ".join(items) + " }"


def fn(sig, body, requires=(), ensures=()):
    req = f"\n    requires {clauses(requires)}" if requires else ""
    ens = f"\n    ensures {clauses(ensures)}" if ensures else ""
    return f"fn {sig}{req}{ens}\n{{\n{body}\n}}\n"


BOUNDED = ["-1000 <= x", "x <= 1000"]


def ifs(n, false):
    body = "    if x > y { x = x - 1; } else { x = x + 1; }\n" * n + "    x"
    ens = [f"-{1000 + n} <= result", f"result <= {1000 + n - false}"]
    return program(fn("f(mut x: i64, y: i64) -> i64", body, BOUNDED, ens), false and f"f 1000 {2000 + n}")


def nested_ifs(n, false):
    inner = ""
    for k in reversed(range(n)):
        inner = f"if x > {k} {{ r = {k + 1};\n{inner} }}"
    body = f"    let mut r: i64 = 0;\n    {inner}\n    r"
    ens = ["0 <= result", f"result <= {n - false}", "x >= 0 ==> result <= x"]
    return program(fn("f(x: i64) -> i64", body, ensures=ens), false and f"f {n}")


def variants(name, n):
    return f"enum {name} {{ {', '.join(f'V{k}' for k in range(n))} }}\n\n"


def match_arms(n, false):
    arms = "".join(f"        E::V{k} => {k},\n" for k in range(n))
    ens = ["0 <= result", f"result < {n - false}"]
    f = fn("f(e: E) -> i64", f"    match e {{\n{arms}    }}", ensures=ens)
    main = fn("main() -> i64", f"    f(E::V{n - 1})", ensures=ens)
    return program(variants("E", n) + f + main, false and "main")


def match_wildcard(n, false):
    arms = "".join(f"        E::V{k} => {k},\n" for k in range(n // 2))
    body = f"    match e {{\n{arms}        _ => if x > 0 {{ {n} }} else {{ {n + 1} }},\n    }}"
    ens = ["0 <= result", f"result <= {n + 1 - false}"]
    f = fn("f(e: E, x: i64) -> i64", body, ensures=ens)
    main = fn("main() -> i64", f"    f(E::V{n - 1}, 0)", ensures=ens)
    return program(variants("E", n) + f + main, false and "main")


def matches(n, false):
    one = "    match s { Step::Up => { x = x + 1; } Step::Down => { x = x - 1; } Step::Stay => {} }\n"
    ens = [f"-{1000 + n} <= result", f"result <= {1000 + n - false}"]
    f = fn("f(s: Step, mut x: i64) -> i64", one * n + "    x", BOUNDED, ens)
    main = fn("main() -> i64", "    f(Step::Up, 1000)", ensures=ens)
    return program("enum Step { Up, Down, Stay }\n\n" + f + main, false and "main")


def array(n, false):
    body = f"    [{', '.join(map(str, range(n)))}]"
    ens = [f"result.len() == {n}", "result[0] == 0", f"result[{n - 1}] == {n - 1 + false}"]
    return program(fn("main() -> [i64]", body, ensures=ens), false and "main")


def calls(n, false):
    fns = []
    for k in range(n):
        body = f"    f{k + 1}(x) + 1" if k + 1 < n else "    x + 1"
        ens = [f"result == x + {n - k + (false and k == 0)}"]
        fns.append(fn(f"f{k}(x: i64) -> i64", body, ["0 <= x", "x <= 1000"], ens))
    return program("\n".join(fns), false and "f0 0")


def recursion(n, false):
    """A cycle of n functions that call each other."""
    fns = []
    for k in range(n):
        body = f"    if x == 0 {{ 0 }} else {{ f{(k + 1) % n}(x - 1) + 1 }}"
        ens = ["result == x"] + (["result < 1000"] if false and k == 0 else [])
        fns.append(fn(f"f{k}(x: u64) -> u64", body, ["x <= 1000"], ens).replace("\n{\n", "\n    decreases x\n{\n"))
    return program("\n".join(fns), false and "f0 1000")


BOUND = ["0 < m", "m <= 100"]


def loop(i, body, invariant):
    return (f"let mut {i}: u64 = 0;\nwhile {i} < m\n    invariant {clauses([f'{i} <= m'] + invariant)}\n"
            f"    decreases m - {i}\n{{\n{body}\n{i} = {i} + 1;\n}}\n")


def nested_loops(n, false):
    inner = f"r = i{n - 1};"
    for k in reversed(range(n)):
        inner = loop(f"i{k}", inner, ["r < m"])
    ens = ["result + 1 < m" if false else "result < m"]
    return program(fn("f(m: u64) -> u64", f"let mut r: u64 = 0;\n{inner}r", BOUND, ens), false and "f 2")


def loops(n, false):
    body = "".join(loop(f"i{k}", "x = x + 1;", [f"x == {k} * m + i{k}"]) for k in range(n))
    ens = [f"result < {n} * m" if false else f"result == {n} * m"]
    return program(fn("f(m: u64) -> u64", f"let mut x: u64 = 0;\n{body}x", BOUND, ens), false and "f 1")


def many_clauses(n, false):
    req = ["0 <= x", "x <= 1000"] + [f"x <= {1001 + k}" for k in range(n)]
    ens = [f"result <= {1001 + k}" for k in range(n)] + (["result <= 1000"] if false else [])
    return program(fn("f(x: i64) -> i64", "    x + 1", req, ens), false and "f 1000")


def quantifiers(n, false):
    """n nested quantifiers over a sorted array."""
    head = "".join(f"forall i{k} in {f'i{k - 1}' if k else 0}..result.len(): " for k in range(n))
    ens = [head + f"result[i0] {'<' if false else '<='} result[i{n - 1}]"]
    req = ["forall i in 0..a.len(): forall j in i..a.len(): a[i] <= a[j]"]
    return program(fn("f(a: [i64]) -> [i64]", "    a", req, ens), false and "f [1]")


def functions(n, false):
    fns = []
    for k in range(n):
        ens = ["result >= x", "result >= y", "result == x || result == y"]
        ens += ["result > x"] if false and k == n - 1 else []
        body = "    let mut r = x;\n    if y > x { r = y; }\n    r"
        fns.append(fn(f"g{k}(x: i64, y: i64) -> i64", body, ensures=ens))
    return program("\n".join(fns), false and f"g{n - 1} 1 0")


def fields(n, false):
    names = [f"f{k}" for k in range(n)]
    struct = f"struct S {{ {', '.join(f'{x}: i64' for x in names)} }}\n\n"
    ups = " ".join(f"s.{x} = s.{x} + 1;" for x in names)
    req = [f"0 <= s.{x}, s.{x} <= 1000" for x in names]
    ens = [f"old(s).{x} <= result.{x}, result.{x} <= old(s).{x} + {0 if false and x == names[-1] else 1}" for x in names]
    f = fn("f(mut s: S, c: bool) -> S", f"    if c {{ {ups} }}\n    s", req, ens)
    zero = f"S {{ {', '.join(f'{x}: 0' for x in names)} }}"
    main = fn("main() -> S", f"    f({zero}, true)", ensures=[f"result.{names[-1]} <= {0 if false else 1}"])
    return program(struct + f + main, false and "main")


# The programs below are rebuilt from the descriptions in BENCHMARKS.md of programs that were never committed.


def largest(n, false):
    xs = [f"x{k}" for k in range(n)]
    body = "    let mut m = x0;\n" + "".join(f"    if {x} > m {{ m = {x}; }}\n" for x in xs) + "    m"
    ens = [f"result >= {x}" for x in xs] + [" || ".join(f"result == {x}" for x in xs)]
    if false:
        ens[n - 1] = f"result > x{n - 1}"
    sig = f"f({', '.join(f'{x}: i64' for x in xs)}) -> i64"
    return program(fn(sig, body, ensures=ens), false and f"f {' '.join(map(str, range(n)))}")


def swap3(a, b):
    return f"    if {a} > {b} {{ let t = {a}; {a} = {b}; {b} = t; }}\n"


def sort3_values(n, false):
    body = swap3("a", "b") + swap3("b", "c") + swap3("a", "b") + "    (a, b, c)"
    ens = [f"result.0 {'<' if false else '<='} result.1", "result.1 <= result.2",
           "result.0 + result.1 + result.2 == old(a) + old(b) + old(c)"]
    ens += [f"result.0 <= old({x}), old({x}) <= result.2" for x in "abc"]
    req = [f"-1000 <= {x}, {x} <= 1000" for x in "abc"]
    sig = "f(mut a: i64, mut b: i64, mut c: i64) -> (i64, i64, i64)"
    return program(fn(sig, body, req, ens), false and "f 1 1 1")


def sort3_array(n, false):
    body = swap3("a[0]", "a[1]") + swap3("a[1]", "a[2]") + swap3("a[0]", "a[1]") + "    a"
    ens = ["result.len() == 3", "permutation(result, old(a))",
           f"result[0] {'<' if false else '<='} result[1]", "result[1] <= result[2]"]
    return program(fn("f(mut a: [i64]) -> [i64]", body, ["a.len() == 3"], ens), false and "f [1,1,1]")


def partition(n, false):
    body = """    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while j < a.len()
        invariant {
            i <= j, j <= a.len(), a.len() == old(a).len(), permutation(a, old(a)),
            forall k in 0..i: a[k] < pivot,
            forall k in i..j: a[k] >= pivot,
        }
        decreases a.len() - j
    {
        if a[j] < pivot {
            let t = a[i];
            a[i] = a[j];
            a[j] = t;
            i = i + 1;
        }
        j = j + 1;
    }
    (a, i)"""
    ens = ["result.0.len() == old(a).len()", "permutation(result.0, old(a))", "result.1 <= result.0.len()",
           "forall k in 0..result.1: result.0[k] < pivot",
           f"forall k in result.1..result.0.len(): result.0[k] {'>' if false else '>='} pivot"]
    return program(fn("f(mut a: [i64], pivot: i64) -> ([i64], u64)", body, ensures=ens), false and "f [0] 0")


def else_ifs(n, false):
    chain = " else ".join(f"if x < {k + 1} {{ {10 + k} }}" for k in range(n))
    ens = ["result >= 10", f"result <= {10 + n - false}", f"x < {n} ==> result == x + 10"]
    body = f"    {chain} else {{ {10 + n} }}"
    return program(fn("f(x: u64) -> u64", body, ensures=ens), false and f"f {n}")


def two_chains(n, false):
    def chain(x):
        return "    " + " else ".join(f"if {x} == {k} {{ r = r + {k + 1}; }}" for k in range(n)) + " else { r = r + 1; }\n"

    body = "    let mut r: u64 = 0;\n" + chain("x") + chain("y") + "    r"
    ens = ["2 <= result", f"result <= {2 * n - false}"]
    return program(fn("f(x: u64, y: u64) -> u64", body, ensures=ens), false and f"f {n - 1} {n - 1}")


def limit_each(n, false):
    body = "".join(f"    if a[{k}] > 100 {{ a[{k}] = 100; }}\n" for k in range(n)) + "    a"
    ens = [f"result.len() == {n}", f"forall k in 0..result.len(): result[k] {'<' if false else '<='} 100"]
    run = f"f [{','.join(['200'] * n)}]"
    return program(fn("f(mut a: [i64]) -> [i64]", body, [f"a.len() == {n}"], ens), false and run)


SMALL = [1, 2, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256]
FINE = [2, 4, 5, 6, 7, 8, 10, 12, 16, 20]
# Family: (generator, the sizes that `grow` takes)
FAMILIES = {
    "ifs": (ifs, [2, 4, 8, 16, 32, 48, 64, 96, 128, 160, 190]),
    "nested-ifs": (nested_ifs, SMALL),
    "match-arms": (match_arms, SMALL),
    "match-wildcard": (match_wildcard, SMALL[1:]),
    "matches": (matches, SMALL),
    "array": (array, [10, 25, 50, 100, 150, 200]),
    "calls": (calls, SMALL + [384, 512]),
    "recursion": (recursion, SMALL + [384, 512]),
    "nested-loops": (nested_loops, SMALL),
    "loops": (loops, SMALL),
    "clauses": (many_clauses, SMALL + [384, 512]),
    "quantifiers": (quantifiers, SMALL),
    "functions": (functions, SMALL + [384, 512]),
    "fields": (fields, SMALL),
    "largest": (largest, [2, 4, 8, 10, 16, 24, 32, 48, 64, 96, 128, 192]),
    "sort3-values": (sort3_values, [3]),
    "sort3-array": (sort3_array, [3]),
    "partition": (partition, [1]),
    "else-ifs": (else_ifs, [5, 10, 20, 30, 50, 75, 100, 150, 190]),
    "two-chains": (two_chains, FINE + [25, 30]),
    "limit-each": (limit_each, FINE),
}


def write(folder, family, n):
    os.makedirs(folder, exist_ok=True)
    paths = []
    for false in (False, True):
        paths.append(os.path.join(folder, f"{family}-{n}{'-false' if false else ''}.troth"))
        with open(paths[-1], "w") as f:
            f.write(FAMILIES[family][0](n, false))
    return paths


def falsify(troth, files):
    bad = 0
    for file in files:
        with open(file) as f:
            line = f.readline()
        if not line.startswith("// counterexample: "):
            continue
        run = line.split(": ", 1)[1].split()
        p = subprocess.run([troth, "run", file, *run], capture_output=True, text=True, timeout=60)
        if "`ensures` doesn't hold" not in p.stderr:
            bad += 1
            print(f"NOT SHOWN FALSE: {file}: {p.stdout.strip()} {p.stderr.strip()}")
    print(f"{bad} near misses not shown false")
    return bad != 0


def grow(bench, folder, out, families):
    print("| Family | n | Outcome | Obligations | Steps, ms | Ratio | `troth prove`, ms | Peak, MB | Ratio per n |")
    print("|---|---|---|---|---|---|---|---|---|", flush=True)
    for family in families or FAMILIES:
        last, unproved = None, 0
        for n in FAMILIES[family][1]:
            path = write(folder, family, n)[0]
            code = subprocess.run([bench, "--json", out, "--rounds", "3", "--seconds", str(ROUND_SECONDS),
                                   "--gb", str(ROUND_GB), path], stdout=subprocess.DEVNULL).returncode
            if code:
                sys.exit(f"bench failed with {code}")
            with open(out) as f:
                r = [json.loads(l) for l in f if l.startswith('{"program"')][-1]
            ms = sum(r[k]["median"] for k in ("front_ms", "vcgen_ms", "search_ms", "check_ms") if k in r)
            prove = r.get("prove_ms", {}).get("median")
            peak = max(r.get(k, 0) for k in ("vcgen_peak_mb", "search_peak_mb", "check_peak_mb", "worker_peak_mb"))
            done = r["outcome"] in ("verified", "unproved")
            ratio = f"{ms / last[1]:.2f}" if last and done else "-"
            per_n = f"{(ms / last[1]) ** (1 / (n / last[0])):.2f}" if last and done else "-"
            why = r["outcome"] + (f" ({r['detail']})" if r.get("detail") else "")
            why += f", prove stopped for {r['prove_stopped']}" if "prove_stopped" in r else ""
            print(f"| {family} | {n} | {why[:80]} | {r.get('obligations', '-')} | {ms:.0f} | {ratio} | "
                  f"{'-' if prove is None else round(prove)} | {peak} | {per_n} |", flush=True)
            unproved = unproved + 1 if r["outcome"] == "unproved" else 0
            last = (n, ms)
            slow = max(ms, prove or 0) > STEP_SECONDS * 1000
            if not done or "prove_stopped" in r or slow or peak > STEP_MB or unproved == 2:
                break


def main():
    match sys.argv[1:]:
        case ["gen", folder, *specs] if specs:
            for spec in specs:
                family, sizes = spec.split(":")
                for n in sizes.split(","):
                    print(*write(folder, family, int(n)), sep="\n")
        case ["falsify", troth, *files] if files:
            sys.exit(falsify(troth, files))
        case ["grow", bench, folder, out, *families]:
            grow(bench, folder, out, families)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
