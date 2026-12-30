# Review of native code

Commit reviewed: `700f777`, against `1d4f42e`. Done by an AI agent (Claude) that wrote none of it. `native` has moved on since, and what came
after isn't reviewed. "Observed" means that a command showed it. "Inferred" means that it follows from reading or from a calculation.

**Result: no native program gave a wrong result or a wrong fault, and nothing was built without an accepted proof.** What doesn't hold is the
promise about memory, for printing, and `troth build` can overwrite a file that nobody named. `a = f(a)` in a loop copies the array each time.

| File | What it does |
|---|---|
| `arrays.py` | Random source programs with many arrays that are shared, changed, passed twice and moved in loops and branches |
| `core.py` | Random core programs with ranges up to 128 bits, and an evaluator written from `Semantics.lean` |
| `harness/` | Runs them natively and compares: result, tiny memory limits, and what the runtime has counted at the end |
| `planted.py` | By the author, not a part of this review |

```sh
export PYTHONDONTWRITEBYTECODE=1; N=research/reviews/native; mkdir /tmp/w1 /tmp/w2
python3 $N/arrays.py /tmp/w1 0 500; python3 $N/core.py lean /tmp/w1 target/debug/troth formal/.lake/build/bin/trothck
python3 $N/core.py /tmp/w2 0 500
python3 tools/limit.py --seconds 170 4 cargo run -q --manifest-path $N/harness/Cargo.toml --target-dir target/review -- /tmp/w1     # and /tmp/w2
```

## Findings

### 1. Printing a result took up to 5.7 times the memory limit (observed)

`Val::of` counts 16 bytes for each element. `Val::show` then makes a `String` for each one, a list of these, and the whole text, and counts none of it.

```troth
fn main(n: u64) -> [u8] { if n < 100000000 { [200; n] } else { [200; 0] } }
```

| `TROTH_MEMORY_MB` | Run | Exit code | Peak |
|---|---|---|---|
| 100 | `[u8]`, 6,000,000 elements | 0 | 569 MB |
| 200 | `[u8]`, 12,000,000 elements | 0 | 1,137 MB |
| 200 | `[i64]`, 8,500,000 elements | 0 | 1,138 MB |
| 200 | `[bool]`, 12,000,000 elements | 0 | 814 MB |

5.7 is the most that I saw, not a bound. With the 4 GB that are the default, this would be about 23 GB (inferred, not tried), so a program that keeps its limit can fill a computer with 16 GB.
KNOWN_LIMITATIONS.md says that only arrays are counted, but also that a program may be killed "if the system has less than that", which is
too weak. Expected: exit code 3, or no extra memory. Writing the elements to a buffered `stdout` one by one needs neither the strings nor the
copy in `Val::of`.

### 2. `troth build` can overwrite a source file (observed)

**`@NAME`.** `rustc` reads an argument that starts with `@` as a file with more arguments, and `PROGRAM` is passed to it as it is.

```sh
echo m.troth > args; troth build m.troth @args      # exit code 0, and m.troth is now a program
```

The check "is a source file, and would be lost" doesn't see it. Further lines in that file are options for `rustc`. With `-Clinker=./evil`,
`./evil` ran. Expected: a program with the name `@args`, or an error.

**Upper case.** The check looks for a name that ends in `.troth`. On a disk that ignores case, as on most Macs, `troth build m.troth OTHER.TROTH` replaces
an existing `other.troth`. `M.TROTH` is refused, because it is the source itself. Expected: the ending in any case is refused.

### 3. `PROGRAM` is written in place, by `rustc` (observed)

- `troth build m.troth -` says "built with rustc", ends with 0, and there is no program. `rustc` wrote it to `stdout`, which `troth` drops.
- `troth build m.troth -x` fails in the linker and leaves eight files `-x.*.rcgu.o` in the folder.
- If `rustc` is stopped by `TROTH_SECONDS` or `TROTH_MEMORY_MB`, or `troth` is killed, a file `prog.*.rcgu.o` stays beside `PROGRAM`.
- A `rustc` that fails halfway destroys the old `PROGRAM`. I only saw this with a fake one: the real one kept the old file in each of my tests.
- An existing file of any other kind, such as `notes.txt`, is replaced without a question, as other compilers do.

Expected: `PROGRAM` is complete or untouched, and nothing else is left. One change would fix 3 and the first half of 2: let `rustc` write into the `Scratch` folder that
exists already, and move the result to `PROGRAM` at the end.

### 4. `a = f(a)` in a loop copies the array each time (observed)

Decision 15 says that it "copies nothing". That is so for `&mut` arguments, but not if `f` returns the array. The lowering puts the result in a
variable of its own, and `while` counts everything that the body reads as live at its end. So the printer writes `v5 = v10.clone();`, `v10` keeps
its share, and the next `put` copies.

```troth
fn set(mut a: [i64], i: u64) -> [i64] { if i < a.len() { a[i] = 1; } a }
fn main(n: u64) -> u64 {
    if n > 1000000 { return 0; }
    let mut a = [0; n]; let mut i: u64 = 0;
    while i < n { a = set(a, i); i = i + 1; }
    a.len()
}
```

| In the loop | n = 50,000 | n = 100,000 |
|---|---|---|
| `a = set(a, i)`, also through a tuple, a struct, a second variable or an `if` | about 0.3 s | about 1.3 s |
| `a = set(set(a, i), i)`, with a variable in between | 0.7 s | 2.6 s |
| A `&mut` argument, or three assignments that swap two arrays | 0.0 s | 0.0 s |

It also needs the memory twice: with 100 MB, the loop with `set` ends with exit code 3 for an array of 56 MB, and the one with `&mut` doesn't.
Results are right. Expected: what is live at the start of the loop, found by going through the body until nothing changes, or a sentence in decision 15
and KNOWN_LIMITATIONS.md. No test looks at this: a needless copy changes no result, and `large_runs` has only the `&mut` case.

### 5. Some accepted programs can't be built, or take minutes (observed)

- **Nested results.** If `main` returns structs, tuples or enums that are more than 64 levels deep, `rustc` stops with "recursion limit reached while
  expanding `format!`", because `show` puts one `format!` in another. The language allows 256 parts. `troth run` prints them.
- **Many arrays.** `main` returns a struct whose fields are all `[u8]`: with 50 fields the build takes 1.4 s, with 100 8.8 s, with 150 38 s, and with 250
  it wasn't done after 100 s. `troth prove` takes 0.1 s. 200 variables with arrays in one function take 22 s.

LANGUAGE_SPEC.md says that native programs have "none of these limits". Expected: a mention there or in KNOWN_LIMITATIONS.md. The first one can be
avoided with a larger `recursion_limit` in the text (not tried).

### 6. A program names the home folder of whoever built it (observed)

`compile` maps the temporary folder to nothing, so that messages don't "name a folder of this computer". But `strings PROGRAM` shows paths such as
`/Users/NAME/.rustup/toolchains/.../library/alloc/src/rc.rs`, 11 of them here. It probably depends on the `rust-src` component (inferred). Expected: none. Mapping
`rustc --print sysroot` as well should do it (not tried).

### 7. Nothing ties the printed core to the accepted one (observed)

With a `TROTHCK` that is honest except that `core` prints a 9 for each 7, a program that is proved to return 7 is built, and returns 9. THREAT_MODEL.md
excludes a replaced `trothck`, so this isn't a hole in it. But `trothck check` never sees the text that native code is made of, so these are
trusted too, and decision 15 doesn't list them: the printing of core in `trothck`, which no theorem speaks about, and the reader in
`crates/core/src/sexpr.rs`. In ARCHITECTURE.md, "Lean, proved" is under `trothck core`, and only the lowering is proved.

### 8. No test notices if results aren't counted (observed)

If the line with `reserve` is taken out of `Val::of`, `tests/native.rs` passes, and `planted.py` has no such bug. The harness here finds it. The same holds for
needless copies of arrays that a function returns (finding 4) and for memory that nothing counts (finding 1): no test measures how long a run takes or how much memory it really
uses, only what it counts.
Expected: a test that returns a large array with a low `TROTH_MEMORY_MB`, and wants exit code 3.

### 9. Small differences and wording

- `troth run` takes `0x10` and `1_0` as arguments and refuses `+5`. A native program does the opposite. (observed)
- `TROTH_MEMORY_MB=0` is an error for `troth`, and allowed in a native program. If the value isn't UTF-8, a native program silently takes 4 GB. (observed)
- With `TROTH_MEMORY_MB=17592186044415`, an array of 2^63 - 1 `bool`s ends with 101 and "this is a bug in troth", and smaller ones that don't fit with
  134. `reserve` could refuse more than `isize::MAX`. (observed)
- An argument that isn't UTF-8 ends in a panic with 101, as in `troth` itself. GUIDE.md doesn't mention 101. (observed)
- After a build that was refused, the old `PROGRAM` is still there and runs. `prove --evidence` removes old evidence in this case. (observed)
- Decision 15 says that `rustc` takes "most of a second for a small program". The whole of `troth build` took 0.29 to 0.47 s. (observed)

**Not new:** if `trothck` is a script and its child hangs, `TROTH_SECONDS` doesn't end the run, because the child keeps the pipe open. The version before
does the same.

## What was tried without finding anything

- **Random source programs** (observed): 3,004 programs from `arrays.py` with 18,008 calls, 9,057 of which returned and the others faulted, against `trothck run`. The
  text shares an array in 48,618 places. Each call ran again with nine limits from 0 to 3,000 bytes, and ended in the same way or, 104,572 times, as
  `resource`. After each call without such a limit, the runtime had counted exactly 16 bytes for each element of the results. No difference.
- **Random core programs** (observed): 2,000 programs from `core.py` with 11,207 calls, in the same way, but against the evaluator. No difference. The evaluator agreed with
  Lean on all 18,008 calls above. These programs mix ranges as the lowering never does, up to 128 bits.
- With an earlier form of the same generators, 5,649 source programs and 1,500 core programs more. No difference.
- **Can the harness fail?** Yes. Two bugs planted in a copy, on 217 and 300 programs: if `put` doesn't count its copy, it finds 635 wrong calls, and `large_runs`
  notices it too. If `Val::of` doesn't count the results, it finds 841 (finding 8). Two changes in the emitted text gave
  94 and 158 wrong calls.
- **Refusals by `rustc`** because an array was moved too early: none in all of these. I didn't plant such a bug. The author did.
- **Endless loops and recursion** with a contract that says `false` afterwards, compiled with `-O`: none returned.
- **Large stack frames.** Up to 10 `&mut` structs with 200 fields in each of 20 calls: at most 48 kB for a call. At 60 such calls `rustc` needed over 4 GB.
  16 MB of margin look like enough. This is measured, not proved.
- **A checker that lies**: 33 builds with scripts that are silent, print garbage, are killed, exit with 2 after a right answer, hang or print other core. A program was
  built only when the real `check` had accepted the source. Broken core gave an error, or a program that ends with 101, but never a panic of `troth` and
  never foreign Rust text.
- **`troth prove`, before and after**: 958 runs with 303 files and 10 checkers, comparing `stdout`, `stderr`, exit code and the files of `--evidence`,
  byte by byte. No difference.
- **Names and numbers** (observed): a program whose structs, enums, variants, fields and functions are called `String`, `Self`, `Option`, `impl`, `unsafe`, `crate`,
  `panic`, `show`, `call`, `start` and so on is built and prints what `troth run` prints. A lying `trothck core` with 11 odd numbers such as `9;x`, `9}`, `0x9` and `9"`, as
  literals and as ranges, and with odd variables, functions and conditions, gave an error or the number that was meant. Statements that are 200,000 levels deep were
  fine. With expressions that are 20,000 levels deep, `rustc` crashes, and `troth` says so and ends with 2.
- **Memory for arguments** isn't counted before the program starts, but the system limits their length. An array of 450,000 elements took 51 MB, and with a limit of
  1 MB it ended with 3 at a peak of 11 MB.
- **Files**: names with spaces and other letters, a folder, a folder that doesn't exist, an empty name, a link to the source, a hard link to it, a file without the
  right to write. All fine or refused.
- **Nesting**: 180 `else if`, 180 variants, 180 operators in a row, 150 loops in each other. All built, with the results of `troth run`.
- **Numbers in the documents**: `measure.py` gave the same as BENCHMARKS.md, within 10%.
- `cargo test --test native` passes.

## Not looked at

- Linux, other versions of `rustc`, and processors other than Apple's.
- `rustc` and LLVM themselves, and whether the handwritten Rust programs in `benchmarks/native/` are a fair comparison.
- Whether the lowering is right. It is proved, and other reviews are about it.
- A really full memory. All runs had low limits.
- `show` on random programs, since the harness prints results itself. Only programs written by hand compared it with `troth run`.
- `native.rs` as it is on `native` now.
