# Review of `&mut` parameters

Commit reviewed: `b9f1caf`, against `5e657b1`. Done by an AI reviewer (Claude) that wrote none of the feature.
"Observed" means that a command showed it. "Inferred" means that it follows from reading.

**Result: no false claim was accepted and no soundness bug was found.** Six planted bugs got past the tests, one of them of the kind that makes
false claims pass. Each has a test now.

| File | What it does |
|---|---|
| `pairs.py` | 48 pairs of a true and a nearly true claim, written by hand, and 43 programs that must not compile |
| `oracle.py` | Random programs, run by a second evaluator, by `troth run` and by `trothck run`, and claims of known truth for `troth prove` |
| `planted.py` | Plants 29 bugs, one at a time, and lists the tests or proofs that notice |
| `trees.py` | Source trees that the front end can't make, such as calls with overlapping places |

```sh
python3 tools/limit.py --seconds 300 4 python3 research/reviews/mut/pairs.py
python3 tools/limit.py --seconds 180 4 python3 research/reviews/mut/oracle.py run 0 2500
python3 tools/limit.py --seconds 300 4 python3 research/reviews/mut/oracle.py prove 0 1200
python3 tools/limit.py --seconds 700 6 python3 research/reviews/mut/planted.py old-first last-step
```

`oracle.py` is the one from the review of enums, extended. Its meaning of `&mut` was written from LANGUAGE_SPEC.md: arguments by value from left to
right, then the places are read, and the final values are written back when the call returns.

## Numbers (observed)

- **Runs**: 4,648 programs, 55,568 runs compared with `trothck` and 44,720 with `troth run`: results, final values, faults, and the values
  of `requires` and `ensures`. 68,589 `&mut` arguments were written back in them. No difference.
- **Claims**: 3,428 wrong claims about a result, a final value or a variable after a call, and 170 programs that fault. None was
  accepted. Of 897 programs whose contracts are all true, 890 were accepted, so the refusals mean something.
- **By hand**: all 48 true claims accepted, all 48 false ones refused, all 43 errors with the expected code.
- `differential.rs` with 8,000 programs: no difference. `formal/audit.sh`: ok.
- All nine examples verify, with 433 obligations, as PROGRESS.md says.

## Findings

None is about soundness.

1. **Tests, medium.** `differential.rs` and `claims.rs` compare the interpreter with the tree, and both come from the same typed program. A bug in
   `types.rs` that both see is invisible to them. With `outer-variable`, `&mut x` changed an outer `x` instead of the one that hides it, and
   the whole suite passed. The new run `inner_variable` notices.
2. **Hanging tests on macOS, medium, not from this feature.** One run of `claims.rs` waited for more than nine minutes for a `trothck`
   that had ended. Observed with `lsof`: the watcher `sh` of `limits.rs` held the write end of the pipe for its output. Inferred: the watcher was
   started by one thread between the moments when another made that pipe and marked it as not inherited. `troth` talks to
   `trothck` from one thread, so only tests should meet this. Holding one lock while either is started would avoid it.
3. **Messages, low.** `f(&mut x + 1)` says to write `&mut` before the argument, where it already is. `final(s.x)` says
   "expected `)`, found `.`" and not to write `final(s).x`. A bare `&mut` parameter in `decreases` is called a `mut` parameter.
4. **Grammar, low.** `f((&mut x))` is accepted, though LANGUAGE_SPEC.md has no parentheses there. The meaning is the expected one.
5. **Generator, low.** `gen.rs` never writes `old(x)` in `prove` or an invariant. Only hand-written tests cover it, and they noticed both
   planted bugs of this kind.

## The theorems

- `Fn.post`, `Fn.approves` and `Fn.finals` say what the documents claim (inferred). `ensures` sees the arguments by value, then the final values, with `old` for
  the entry. `source_sound` also gives the types of the final values.
- The theorems aren't empty for this feature: `Statements.lean` has calls whose audit is `broken` only because of a final value or its type.
- A tree that can't be lowered, or that core refuses, ends `trothck check` with exit code 2, also for overlapping places (observed with `trees.py`).
- **No theorem says that the places of an accepted program are apart**, or that passing by reference does the same. SOUNDNESS.md says so
  about references. The first is a consequence of `retsFit`, and should become a theorem before native code relies on it.
- `final-is-entry` changed the semantics and the lowering together. The proofs stopped because their steps no longer fit, but
  the statement would still be true (inferred). After such a change with repaired proofs, only `proofs.rs` would notice.

## Planted bugs

"Before" is with the tests of `b9f1caf`. The first eleven, except `unit-ensures`, are in code that the interpreter and the tree share.

| Bug | Noticed before | Now |
|---|---|---|
| `places-reversed` | corpus, claims, differential | |
| `values-reversed` | claims, differential | |
| `refs-reversed` | corpus, checker, claims, differential | |
| `final-first` | proofs | |
| `outer-variable` | **nothing** | corpus |
| `first-like-field` | corpus, proofs, differential | |
| `old-in-prove` | proofs, checker | |
| `old-is-final` | proofs | |
| `old-first` | proofs (planted with the new tests in place) | |
| `unit-ensures` | proofs, checker (as above) | |
| `arguments-order` | corpus, checker (as above) | |
| `overlap-neighbour` | corpus | |
| `overlap-by-value` | corpus | |
| `array-type` | **nothing** | corpus |
| `shadowed-ref` | **nothing** | corpus |
| `short-circuit` | **nothing** | corpus |
| `last-step` | **nothing** | corpus |
| `invariant-old` | proofs, checker | |
| `callees` | claims, proofs | |
| `renumber` | claims, checker | |
| `too-many-parts` | **nothing** | hostile |
| `reborrow` | differential | |
| `reader-vals` | corpus, checker, proofs, claims, differential | |
| `places-first` | doesn't prove: `Fuel.lean` | |
| `values-last` | doesn't prove: `LowerSound.lean` | |
| `ensures-offset` | doesn't prove: `LowerSound.lean`, `Fn.post_core` | |
| `final-is-entry` | doesn't prove: `LowerSound.lean`, `Fn.post_core` | |
| `outs-untyped` | doesn't prove: `LowerSound.lean`, `approves_iff` | |
| `twice-assigned` | doesn't prove: `Typing.lean`, `Store.wt_setMany` | |

Of the six that nothing noticed, only `outer-variable` made a false claim pass: `troth prove` said "verified" for `prove x == 3` about a variable that
holds 1 (observed). With `array-type` and `last-step`, `trothck` can't lower the tree, and the answer is "not verified" (observed). The other three
only accept what the documents say is refused (inferred).

## Not checked

- The proofs line by line. I read the definitions and statements, and relied on Lean and `audit.sh` for the rest.
- `research/models/MutRef.lean`, the sources that the design cites, and what it says about other languages.
- `troth mutate`, `--json` and `--evidence` with `&mut`, beyond the existing tests.
- Random programs with loops for `troth prove`. `oracle.py prove` makes none, so invariants with `&mut` were only tested by hand, in `pairs.py`.
- Termination on random programs. Only a few measures were tried by hand.
- Speed and memory, large programs with many `&mut` parameters beyond the limit on variables, and any system but macOS.
