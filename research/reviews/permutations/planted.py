#!/usr/bin/env python3
"""Plants one mistake about permutations by positions at a time in copies of the repository, and says which test or proof notices it first.

    python3 tools/limit.py --seconds 600 5 python3 research/reviews/permutations/planted.py DIR [NAME..]

The author of the change wrote this, not a reviewer. It runs like `research/reviews/elements/planted.py`, which it uses. Exit code 1 if nothing notices a mistake.
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../elements"))
import planted

CHECK, READER = "formal/Troth/Check.lean", "formal/Main.lean"
CHECKER, SEARCH, TEXT = "crates/prover/src/checker.rs", "crates/prover/src/search.rs", "crates/core/src/sexpr.rs"
INSIDE = "(.ands (.and (.cmp .le (.lit 0) i) (.cmp .lt i (.len b)))"
READ = '  | .list [.atom "permindex", a, b, p] => return .permIndex (← readTable a) (← readTable b) (← readTerm p)'
TWICE = "(.all (.lit 0) (.len a) (.all (.lit 0) (.bvar 0) (.not (.cmp .eq i (.sel p (.bvar 1))))))"
planted.BUGS = {
    # The rule in Lean. The proof is what has to notice these.
    "check-twice": ("a row may be taken twice", (CHECK, TWICE, "(.lit true)")),
    "check-twice-one": ("only the first row isn't taken twice", (CHECK, TWICE, TWICE.replace("(.all (.lit 0) (.len a)", "(.all (.lit 0) (.lit 1)"))),
    "check-below": ("a position may be negative", (CHECK, INSIDE, "(.ands (.and (.lit true) (.cmp .lt i (.len b)))")),
    "check-above": ("a position may be too large", (CHECK, INSIDE, "(.ands (.and (.cmp .le (.lit 0) i) (.lit true))")),
    "check-at-end": ("a position may be the length", (CHECK, INSIDE, "(.ands (.and (.cmp .le (.lit 0) i) (.cmp .le i (.len b)))")),
    "check-length": ("the tables may have different numbers of rows", (CHECK, "some (.imp (.and (.cmp .eq (.len a) (.len b))\n          (.and (.all", "some (.imp (.and (.lit true)\n          (.and (.all")),
    "check-first-column": ("only the first columns have to agree", (CHECK, "(.sel b i)) (a :: as) (b :: bs)", "(.sel b i)) [a] [b]")),
    "check-count": ("tables with different numbers of columns", (CHECK, "if as.length = bs.length && (p ::", "if as.length ≤ bs.length && (p ::")),
    "check-closed": ("the positions can have a free index", (CHECK, "(p :: a :: as ++ b :: bs).all (·.closed 0)", "(a :: as ++ b :: bs).all (·.closed 0)")),
    "reader-turned": ("`trothck` reads the two tables the wrong way round", (READER, "return .permIndex (← readTable a) (← readTable b)", "return .permIndex (← readTable b) (← readTable a)")),
    "reader-last": ("`trothck` forgets the last column of tables with several", (READER, READ, READ.replace("(← readTable a) (← readTable b)", "(← half a) (← half b)").replace("return", "let half x := do let t ← readTable x; return if t.length > 1 then t.dropLast else t\n    return"))),
    # Its copy in the search, and its text.
    "prover-twice": ("the same as check-twice", (CHECKER, "and(all(row), all(twice))", "and(all(row), if n == n { Form::Lit(true) } else { all(twice) })")),
    "prover-inside": ("a position may be the length", (CHECKER, "row.fold(and(le(&zero, &i), lt(&i, &len(b.first()?))), and)", "row.fold(and(le(&zero, &i), le(&i, &len(b.first()?))), and)")),
    "prover-first-column": ("only the first columns have to agree", (CHECKER, "let row = a.iter().zip(b).map(|(a, b)| eq(&sel(a, &k), &sel(b, &i)));", "let row = a.iter().zip(b).take(1).map(|(a, b)| eq(&sel(a, &k), &sel(b, &i)));")),
    "prover-closed": ("free indices are fine", (CHECKER, "a.len() == b.len() && !lemma_args(l).into_iter().any(has_bvar)", "a.len() == b.len()")),
    "prover-count": ("tables with different numbers of columns", (CHECKER, "a.len() == b.len() && !lemma_args(l)", "a.len() <= b.len() && !lemma_args(l)")),
    "text-turned": ("the text has the two tables the wrong way round", (TEXT, '"(permindex {} {} {p})", Cols(a), Cols(b)', '"(permindex {} {} {p})", Cols(b), Cols(a)')),
    # The search. These can only lose proofs.
    "search-no-positions": ("only guesses equal arrays", (SEARCH, "out.push((a, b, Some(p)))", "drop((a, b, p))")),
    "search-one-way": ("finds `b[i] == a[p[i]]` and not `a[p[i]] == b[i]`", (SEARCH, "out.push((b, a, Some(p)))", "drop((a, b, p))")),
    "search-no-equal": ("doesn't guess that arrays are equal", (SEARCH, "out.push((a, b, None))", "drop((a, b))")),
    "search-first-column": ("only facts about the first column suggest something", (SEARCH, "x.iter().zip(y).any(|(c, d)| is(c, a) && is(d, b))", "x.iter().zip(y).take(1).any(|(c, d)| is(c, a) && is(d, b))")),
    "search-pairs": ("each pair of tables that isn't right counts", (SEARCH, "                    fails = true;\n", "                    fails = true;\n                    wrong += 1;\n                    if wrong >= MAX_WRONG {\n                        return Ok(vec![]);\n                    }\n")),
    "search-stays-wrong": ("a guess that failed is tried again and again", (SEARCH, "if lemmas.iter().any(failed) {", "if wrong > 99 && lemmas.iter().any(failed) {")),
    "search-one-wrong": ("gives up after the first wrong guess", (SEARCH, "const MAX_WRONG: usize = 4;", "const MAX_WRONG: usize = 1;")),
    "search-all-at-once": ("the lemmas for all columns at once", (SEARCH, "if new && elements {", "if false && new && elements {")),
    "search-writes": ("arrays with writes come first", (SEARCH, "[true, false].into_iter()", "[false].into_iter()")),
}


def noticed(root, formal):
    if formal and (b := planted.sh(f"{root}/formal", "lake", "build")).returncode:
        return ["proofs: " + ", ".join(dict.fromkeys(re.findall(r"^error: (\S+?\.lean:\d+)", b.stdout, re.M)))]
    if formal and planted.sh(f"{root}/formal", "lake", "env", "lean", "Statements.lean").returncode:
        return ["audit: Statements.lean"]
    for command in [
        "-p troth-prover -- lemmas_are_as_specified obligations positions agrees_with_trothck",
        "-p troth --test proofs -- permutation merge_sort swapped_by_a_call",
    ]:
        p = planted.sh(root, *f"cargo test --release -q --no-fail-fast {command}".split())
        if p.returncode:
            return re.findall(r"^(\S+) --- FAILED", p.stdout, re.M) or ["doesn't build: " + p.stdout[-1500:]]
    return []


planted.noticed = noticed

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
