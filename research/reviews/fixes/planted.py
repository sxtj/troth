#!/usr/bin/env python3
"""Plants one bug at a time in a copy of the repository and says which proof or test notices.

    planted.py COPY [NAME..]        run it under tools/limit.py, with about eight names at a time

COPY is a folder with `git archive HEAD | tar -x -C COPY`, where `lake build` in formal/ and `cargo test --no-run` have run.
It is changed and put back. This worktree isn't touched.
"""
import json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

SYM, CHECK, MAIN = "formal/Troth/SymExec.lean", "formal/Troth/Check.lean", "formal/Main.lean"
SEXPR, LEMMAS = "crates/core/src/sexpr.rs", "crates/prover/src/checker.rs"
TYPES, REPORT = "crates/troth/src/types.rs", "crates/troth/src/report.rs"
SEARCH, SIMPLEX = "crates/prover/src/search.rs", "crates/prover/src/simplex.rs"
WHILE = "b.mentions x || inv.mentions x || dec.any (·.mentions x) || s.mentions x"
RET = "| .call _ _ _ es | .ret _ es => es.any (·.mentions x)"
# Name: file, text, text with the bug.
BUGS = {
    # Which variables are read later. All of these keep the proofs, by design.
    "loop-forgets-measure": (SYM, "let live := fun x => inv.mentions x || dec.any (·.mentions x)", "let live := fun x => inv.mentions x"),
    "loop-forgets-invariant": (SYM, "let live := fun x => inv.mentions x || dec.any (·.mentions x)", "let live := fun x => dec.any (·.mentions x)"),
    "seq-forgets-outside": (SYM, "(fun x => live x || t.mentions x)", "(fun x => t.mentions x)"),
    "seq-forgets-next": (SYM, "(fun x => live x || t.mentions x)", "live"),
    "store-forgets-array": (SYM, "a == x || i.mentions x || e.mentions x", "i.mentions x || e.mentions x"),
    "store-forgets-index": (SYM, "a == x || i.mentions x || e.mentions x", "a == x || e.mentions x"),
    "fill-forgets-length": (SYM, "e.mentions x || n.mentions x", "e.mentions x"),
    "call-forgets-arguments": (SYM, RET, "| .call .. => false\n  | .ret _ es => es.any (·.mentions x)"),
    "ret-forgets-values": (SYM, RET, "| .ret .. => false\n  | .call _ _ _ es => es.any (·.mentions x)"),
    "while-forgets-condition": (SYM, WHILE, WHILE.replace("b.mentions x || ", "", 1)),
    "while-forgets-invariant": (SYM, WHILE, WHILE.replace("inv.mentions x || ", "")),
    "while-forgets-measure": (SYM, WHILE, WHILE.replace("dec.any (·.mentions x) || ", "")),
    "while-forgets-body": (SYM, WHILE, WHILE.replace(" || s.mentions x", "")),
    "ite-forgets-condition": (SYM, "| .ite _ b s t => b.mentions x || s.mentions x", "| .ite _ b s t => s.mentions x"),
    "ite-forgets-else": (SYM, "s.mentions x || t.mentions x\n  | .while", "s.mentions x\n  | .while"),
    "prove-forgets": (SYM, "| .prove _ p => p.mentions x", "| .prove .. => false"),
    "assert-forgets": (SYM, "  | .assignB _ _ b | .assert _ b => b.mentions x", "  | .assignB _ _ b => b.mentions x\n  | .assert .. => false"),
    "idx-forgets-index": (SYM, "| .bin _ _ _ a b | .idx a b => a.mentions x || b.mentions x", "| .bin _ _ _ a b => a.mentions x || b.mentions x\n  | .idx a _ => a.mentions x"),
    "len-forgets": (SYM, "| .cast _ _ a | .len a => a.mentions x", "| .cast _ _ a => a.mentions x\n  | .len _ => false"),
    "everything-is-live": (SYM, "st1.join F.env B live r.1 s1 t1", "st1.join F.env B (fun _ => true) r.1 s1 t1"),
    "no-type-after-join": (SYM, "(if live x then [.hasTy (.var n) t] else [])", "(if live x then [] else [])"),
    # The lemma.
    "reader-swaps": (MAIN, 'return .mulCong (← readTerm a) (← readTerm b) (← readTerm c)', 'return .mulCong (← readTerm b) (← readTerm a) (← readTerm c)'),
    "reader-as-mulmono": (MAIN, 'return .mulCong (← readTerm a)', 'return .mulMono (← readTerm a)'),
    "lemma-without-premise": (CHECK, "| .mulCong a b c => some (.imp (.cmp .eq a b) (.cmp .eq", "| .mulCong a b c => some (.imp (.lit true) (.cmp .eq"),
    "lemma-only-le": (CHECK, "some (.imp (.cmp .eq a b) (.cmp .eq (.bin .mul a c) (.bin .mul b c)))", "some (.imp (.cmp .eq a b) (.cmp .le (.bin .mul a c) (.bin .mul b c)))"),
    "writer-swaps": (SEXPR, '"(mulcong {a} {b} {c})"', '"(mulcong {b} {a} {c})"'),
    "rust-lemma-turned": (LEMMAS, "imp(eq(a, b), eq(&times_c(a), &times_c(b)))", "imp(eq(a, b), eq(&times_c(b), &times_c(a)))"),
    # Unreachable code.
    "match-returns-if-any": (TYPES, "arms.iter().all(|a| a.body.ty.is_none())", "arms.iter().any(|a| a.body.ty.is_none())"),
    "if-returns-if-one": (TYPES, "a.ty.is_none() && b.ty.is_none()", "a.ty.is_none() || b.ty.is_none()"),
    "value-after-return": (TYPES, "        b.tail.as_ref().map_or(Ok(()), |e| runs(&stmts, e.span))?;\n", ""),
    "statement-after-return": (TYPES, "            runs(&stmts, s.span)?;\n", ""),
    "value-that-returns": (TYPES, "Some(s) if s.leaves() => {", "Some(s) if s.returns() => {"),
    "right-of-and-returns": (TYPES, "Kind::Bin(BinOp::And | BinOp::Or, a, _) => a.leaves(),", "Kind::Bin(BinOp::And | BinOp::Or, a, b) => a.leaves() || b.leaves(),"),
    # Warnings and counts.
    "no-warning-without-sample": (REPORT, "} else if s.admitted == 0 && s.ran > 0 {", "} else if false {"),
    "warning-if-one-unfinished": (REPORT, "s.unfinished == s.admitted &&", "s.unfinished > 0 &&"),
    "warning-for-total": (REPORT, 's.unfinished == s.admitted && self.termination(i) == "partial"', "s.unfinished == s.admitted"),
    "says-total": (REPORT, '(Status::Proved, false) => "partial"', '(Status::Proved, false) => "total"'),
    "counts-all-as-accepted": (REPORT, "(own.clone().count(), own.filter(|c| c.verdict == Verdict::Ok).count())", "(own.clone().count(), own.count())"),
    # The search. These can only lose proofs.
    "lower-bound-sign": (SEARCH, "bound(if upper { n } else { -n }, upper)", "bound(n, upper)"),
    "bound-from-assumption": (SEARCH, "if *id as usize == mark.facts {\n                        Some((others, *k))", "if *id as usize > mark.facts {\n                        Some((others, *k))"),
    "no-bounds-of-factors": (SEARCH, "if !certain && self.bound_factors()? {", "if false && self.bound_factors()? {"),
    "no-split-on-factors": (SEARCH, "if certain || level < LATE { None } else { self.undecided_factor()? };", "if certain || level < 99 { None } else { self.undecided_factor()? };"),
    "splits-on-factors-early": (SEARCH, "if certain || level < LATE {", "if certain {"),
    "derives-for-ever": (SEARCH, "const MAX_DERIVED: usize = 2;", "const MAX_DERIVED: usize = 1 << 40;"),
    "branch-remembers-bounded": (SEARCH, "        self.bounded = mark.bounded;\n", ""),
    "no-mulcong": (SEARCH, "                        if is_eq {\n                            let lemma", "                        if is_eq && level > 9 {\n                            let lemma"),
    "quotient-without-lemma": (SEARCH, "if matches!(u, Term::Bin(Op::Div | Op::Mod, ..)) { self.settle(0, 1) }", "if false { self.settle(0, 1) }"),
    "open-if-model-agrees": (SEARCH, "&& (!holds || !self.products.is_empty())", "&& !holds"),
    "double-negation": (SEARCH, "            return self.literally(p);\n", "            _ = p;\n"),
    "sum-mixes-denominators": (SIMPLEX, "let (u, v) = (p.d / g, self.d / g);", "let (v, u) = (p.d / g, self.d / g);"),
    "product-not-reduced": (SIMPLEX, "let (g, h) = (gcd(self.n, o.d) as Int, gcd(o.n, self.d) as Int);", "let (g, h) = (1, 1);"),
    "shift-forgets-rows": (SIMPLEX, "new.into_iter().for_each", "new.into_iter().take(1).for_each"),
    "fraction-ends-search": (SIMPLEX, "                        Err(Reason::Overflow) => {}\n", ""),
}


def sh(folder, *command, timeout=300):
    try: p = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired: return 124, "timeout"
    return p.returncode, p.stdout


def failing(copy, formal, skip=()):
    if formal:
        code, text = sh(f"{copy}/formal", "lake", "build")
        if code: return ["proof: " + ", ".join(sorted(set(re.findall(r"error: (\S+\.lean)", text))))]
    code, text = sh(copy, "cargo", "test", "--no-run", "--message-format=json")
    if code: return ["DOESN'T BUILD " + text[-1500:]]
    found = [json.loads(l) for l in text.splitlines() if l.startswith("{")]
    exes = [(m["target"]["name"], m["executable"], os.path.dirname(m["manifest_path"])) for m in found if m.get("executable") and m["profile"]["test"] and m["target"]["name"] not in skip]

    def run(exe):
        code, text = sh(exe[2], exe[1], timeout=150)
        names = re.findall(r"^test (\S+) \.\.\. FAILED", text, re.M)
        return [f"{exe[0]}::{n}" for n in names] or ([f"{exe[0]} stopped"] if code else [])
    with ThreadPoolExecutor(3) as pool: return sum(pool.map(run, exes), [])


def main():
    copy, *names = sys.argv[1:]
    copy = os.path.abspath(copy)
    for name in names or ["none", *BUGS]:
        start, tests = time.time(), []
        if name == "none": tests = failing(copy, False)
        else:
            file, old, new = BUGS[name]
            path = f"{copy}/{file}"
            good = open(path).read()
            # The proof about `seq` repeats that text.
            assert good.count(old) == (2 if name.startswith("seq-") else 1), (name, good.count(old))
            try:
                open(path, "w").write(good.replace(old, new))
                # The tests of the search never see the generator.
                tests = failing(copy, file.startswith("formal/"), ("prover", "troth_prover") if file == SYM else ())
            finally:
                open(path, "w").write(good)
                if file.startswith("formal/"): assert sh(f"{copy}/formal", "lake", "build")[0] == 0
        print(f"{name:26} {time.time() - start:4.0f} s  {', '.join(tests) or 'NOT NOTICED'}", flush=True)


if __name__ == "__main__": main()
