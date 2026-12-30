# Review of programs that run in a loop

Commit reviewed: `9b029d2`, against `dc81c42`. Done by an AI agent (Claude) that wrote none of it. "Observed" means that a command showed it, or that
Lean accepted it. "Inferred" means that it follows from reading.

**Result: no `step` ran without a proof or with a false `requires`, and `troth serve` and native programs never differed.** What doesn't hold: if
standard input or output can't be used, both lose all of it and end with exit code 0. I found no gap in the argument that two more functions are enough for native programs,
and `Loop.lean` proves it except for two steps that I only read. Nobody but me has read that proof.

| File | What it does |
|---|---|
| `Loop.lean` | What `serve_sound` leaves out. The stronger theorem and the one about the two functions of `step.rs` were here too, see the end |
| `states.py` | Random programs with nested states, run by `troth serve` and natively on the same chunks |
| `closed.sh` | Finding 1 |
| `planted.py` | By the author, not a part of this review, and not run by it |

```sh
export PATH="$HOME/.elan/bin:$PATH" PYTHONDONTWRITEBYTECODE=1; mkdir /tmp/w
(cd formal && python3 ../tools/limit.py --seconds 100 4 lake env lean ../research/reviews/serve/Loop.lean)
python3 tools/limit.py --seconds 170 4 python3 research/reviews/serve/states.py target/debug/troth /tmp/w 1000 200 6
python3 tools/limit.py --seconds 60 4 sh research/reviews/serve/closed.sh target/debug/troth /tmp/w
```

## Findings

### 1. Input or output that can't be used is lost, with exit code 0 (observed, medium)

`echo hello > in; ./upper < in 1< in` writes nothing, says nothing and ends with 0. `cat` and `tr` say "Bad file descriptor" and end with 1.

| | `troth serve` | Native | `cat` |
|---|---|---|---|
| Output open for reading only, `1< in` | 0 | 0 | 1 |
| Output closed, `>&-` | 0 | 0 | not tried |
| Input open for writing only, `0> other` | 0, as if it were empty | 0, the same | not tried |
| Input closed, `<&-` | 0, as if it were empty | 0, the same | 1 |

The cause is Rust's library (seen in its source). `io::stdout()` and `io::stdin()` take the error `EBADF` for success and for the end of the input, and at the start of a program a closed
descriptor 0, 1 or 2 becomes `/dev/null`. For the two that are open in the wrong way, reading and writing through a `File` made from
`io::stdout().as_fd().try_clone_to_owned()` gave the error in a small trial. It doesn't help for closed ones. SOUNDNESS.md says that "written" means that the operating
system was asked to. Here it was asked, and said no. Expected: exit code 2, or a sentence in KNOWN_LIMITATIONS.md.

### 2. `serve_sound` says less than the text above it (observed, low)

The comment in `Serve.lean` says that the loop ends "only after the last input, before a call that `requires` or the types refuse, or without fuel". The statement has
`| .refused => True`, and `Allowed` allows fewer outputs than inputs. So a loop that refuses every call without looking at it satisfies the conclusions of both
theorems (`never_sound`, `never_total`). `Allowed` also only says that there are some states that fit, not that they are the ones that `step` returned. What
happens is in the definitions of `serve` and `serveOne`, and these are right: `serve_exact` proves that the outputs are those of the calls of `runFn`, in order,
each from the state before, and that `refused` means that the types or `requires` are false for that state and the next input. With `Ran` and its proof it has about 35 lines. Expected: this theorem, or a comment that promises less.

Two phrases in SOUNDNESS.md have the same problem. "Starting from the state of the call before" is so for `serve`, but the statement only says that such states exist. "Each call returns" needs
both theorems: `serve_total` only excludes `timeout`, and allows `failed`, because it doesn't ask for `stepShape`. The rest is as it says there.

- The hypotheses can be met: `trothck serve` evaluates `S.check` and `stepShape` and runs. (observed)
- A state or an input that doesn't have its type is refused by `argsFit`. `Statements.lean` has an example with -1. States with arrays are nothing special, and most random programs below have them.
- With `ensures { false }`, `step` is accepted only if it never returns or `requires` is never true. Then `serve_sound` says that there is no output. (inferred)
- Neither theorem says anything about `start`. That its result has the type of the state follows from `source_sound`. (inferred)

### 3. `tests/serve.rs` doesn't notice five mistakes in the loop (observed, low)

Planted in a copy, one at a time. Each changes what `troth` does, as a run showed, and `cargo test --test serve` still passes. I didn't run the other tests with them.

| Change | What it does |
|---|---|
| `send`: `Err(_) => 0` where reading fails | `troth serve FILE < FOLDER` ends with 0 instead of 2 |
| `read` in `native_runtime.rs`: an empty chunk where reading fails | The same for native programs |
| `Checker::serve`: `self.limits` with its limit on time | A server is stopped after 10 minutes (seen with `TROTH_SECONDS=1`) |
| `main.rs`: `[step]` for `[start, step]` before `step-partial` | A `start` that may never return needs no `--partial` |
| `main.rs`: no `.or(start_requires)` | A native program is built although `start` requires `1 > 2` |

A sixth, which drops errors of `write`, is noticed.

### 4. An idle `troth serve` uses a quarter of a processor (observed, low)

15 s of waiting for input took 3.6 s of processor time, and 0.01 s for a native program. Two threads each start `ps` and `footprint` five times a second, one for `troth` and
one for `trothck` (inferred). That is fine for a proof that takes a second, and not for a server that waits for days.

### 5. `requires` can cost much more than `step` (observed, low)

An array is a list in Lean, so `s[k]` takes `k` steps, and `forall k in 0..s.len(): s[k] <= 9` takes the square of the length, before every call. `step` only returns `(s, input)` here:

| Elements in the state | Time for each call |
|---|---|
| 3,000 | under 0.01 s |
| 10,000 | 0.08 s |
| 30,000 | 0.5 s |
| 100,000 | 5.7 s |
| 1,000,000 | no answer in 60 s |

Without `requires`, ten calls with 100,000 elements took 0.02 s in all. A quantifier also makes a list of its whole range: `requires { forall k in 0..100000000: k >= 0 }` takes 5.6 s for each call, and with
`18446744073709551615` a program that is proved is stopped at its first call for using too much memory, with exit code 2 (tried with `TROTH_MEMORY_MB=3000`). KNOWN_LIMITATIONS.md says "less if the state is large".

### 6. Small things

- `requires { s < 100, input.len() < 9 }`: `step-requires` points to `s < 100`, which holds. (observed) It always points to the first clause, and to the one of `step`
  even if the one of `start` fails. (inferred)
- If nobody reads the output and `trothck` is then stopped because of its memory, `troth` says so only when somebody reads or closes the pipe. `connect` waits for the thread that
  writes. (observed)

### 7. Documents

- SOUNDNESS.md, "Trusted", doesn't list the loop. Item 2 has only "reading source trees, and the exit code" for `Main.lean`, and item 4 doesn't have the passing on of bytes. The section before it,
  decision 16 and ARCHITECTURE.md do.
- SOUNDNESS.md, decision 16 and HANDOFF.md say that it isn't proved in Lean that two functions are enough. `linked_enough` proves it
  except for two steps, see below. It needs another reader before the documents rely on it.
- EFFECTS.md counts 230 lines in `troth`. `git diff --numstat` gives 340 new and 74 removed ones.

## What was tried without finding anything

- **The two functions for native programs** (observed): `linked_enough` says that if `trothck` accepts a program with `start_step` and `step_step`, then `serve` never ends as `refused`, for any
  inputs of the type `[u8]`, any fuel, and whatever `start` returned. It uses only the three usual axioms. I logged what `trothck` got from `troth build` for one program, and both functions are
  the ones of the theorem. Left to read: `requires` only names parameters, because `Spec.lower` refuses other variables (inferred), and a call does the same in the program without the
  two functions, because they come last (inferred). That native code does what `serve` does is tested.
- **31 small programs** (observed), built and served: `()`, an empty struct, nested structs, tuples and enums as states; functions called `start_step`, `step_step`, `read`, `write`, `serve` and `f0`; `requires` with
  quantifiers, indices, `old` (refused) and `spec fn`s; `step` that is recursive, `partial` or calls `start`; `start` that never returns or has a false `requires`; `spec fn`s in between; `main` beside them.
  10 were refused with `step-requires`, because no `ensures` implies it for any input, as documented, and `troth serve` stopped before the bad call in each one that got there.
- **Random programs** (observed): 662 programs from `states.py`, 1,986 runs with 13,734 calls and 2.1 MB of output. No difference, and always exit code 0. 18 more weren't proved.
  I looked at 7 of these, and the search had given up.
- **Can that fail?** Yes, in a copy. If a native program doesn't keep the last part of the state, 6 of 102 runs differ, and 22 more programs aren't built. If `troth serve` drops
  the last byte of chunks above 1,000 bytes, 64 of 168 do.
- **Sizes** (observed): 64 runs of `upper` with 0 to 131,072 bytes, among them one more and one less than 1,024, 2,048, 8,192 and 65,536, from a file and from a pipe in random pieces.
- **Errors** (observed): a folder as input, input and output that don't block, a limit on the size of files, a reader that leaves early or just before the last output. All end with 2, or by the signal for the limit.
  From a terminal, one Ctrl-D ends both programs.
- **Signals** (observed): `WINCH`, `STOP`, `CONT`, `CHLD` and `URG`, 20 times each during a run. Nothing was lost.
- **Processes** (observed): `troth` or `trothck` ended by `KILL`, `TERM` or `INT`. The other one was gone within half a second, and so were the files. A refused call ends `troth serve` at once, also if its input stays open.
- **Two pipes** (observed): one byte of input that gives two outputs of 3 MB, and 900 MB in and out. No deadlock.
- **Memory** (observed): 900 MB through `troth serve` with 3 and 4 MB in use. 400 MB through two native programs with `TROTH_MEMORY_MB=1`, so nothing is counted twice. A state that grows ends with 2 and 3.
- **Numbers in the documents** (observed): 108 tests pass and 1 is ignored. `audit.sh` is ok. `measure.py` gives the same within 5%, except 8 ms instead of 9 for `troth run` on `primes`. 10 million rounds in one call work, and 20 million end with "Stack overflow
  detected". `upper` handled 240 kB per second here, and GUIDE.md says 170.

## Not looked at

- Linux, other versions of `rustc`, and files on a network, where an error can come after the last `write`.
- A disk that is full. The limit on the size of files stood in for it.
- `EINTR` by itself. No signal above made a `read` fail, as far as I could see. Both loops try again (inferred).
- Native programs against the semantics with chunks of more than 1,024 bytes, except for `upper` and a program that returns the chunk before.
- Random programs have no `requires` for `step`. Only those written by hand do.
- A `trothck` that lies, and files in the temporary folder that somebody else changes. THREAT_MODEL.md excludes both.

## What the author did with it

1. Reading and writing go through files, so input or output that can't be used ends with 2. What is closed before the program starts still ends with 0, and is in KNOWN_LIMITATIONS.md.
2. `serve_exact` is in `Serve.lean`, and `linked_enough` in `formal/Troth/Link.lean`. The author of `Serve.lean` has read their statements and definitions, and `audit.sh` covers them.
3. `tests/serve.rs` notices all five, and `planted.py` has them.
4. `footprint` only runs after the process did, for more than 0.02 s.
5. KNOWN_LIMITATIONS.md has it.
6. `step-requires` points at all clauses. The message about memory still waits.
7. Corrected.
