# Review of arrays with one owner in native code

Commit reviewed: `dc81c42` (`native-arrays`), against `7555525` (`native`). Done by an AI agent (Claude) that wrote none of it. "Observed" means that a
command showed it. "Inferred" means that it follows from reading or from a calculation. "Before" is `7555525`.

**Result: no program gave a wrong result or a wrong fault, `rustc` refused none, and memory was counted right each time.** What doesn't hold is that calling a
function that only reads an array copies nothing. Several usual ways to write such a call copy the whole array, which the version before didn't. Loops become
quadratic, and a verified parser that needed 25 MB now ends with "out of memory" at 4 GB.

| File | What it does |
|---|---|
| `shapes.py` | Verified programs that copy an array that nobody changes, with time and memory, to compare two versions (findings 1 to 3) |
| `refs.py` | Random core programs in which most parameters are references, with the evaluator of [`../native/core.py`](../native/core.py) |

```sh
export PYTHONDONTWRITEBYTECODE=1; A=research/reviews/arrays; mkdir /tmp/w3
python3 tools/limit.py --seconds 170 4 python3 $A/shapes.py target/debug/troth     # TROTHCK=.. to use another version of troth
python3 $A/refs.py /tmp/w3 0 400
python3 tools/limit.py --seconds 170 4 cargo run -q --manifest-path research/reviews/native/harness/Cargo.toml --target-dir target/review -- /tmp/w3
```

## Findings

### 1. A verified parser runs out of memory where it didn't before (observed)

`research/models/frontend/parser.troth` at `2b4f6ce`, a recursive parser whose six arrays are as long as the input. `troth build` accepts it with 1,900 of
1,900 obligations. The input is `[40,..,40,3,41,..,41]`, one name in so many parentheses:

| Parentheses | Before | Now |
|---|---|---|
| 2,500 | 8 MB | 639 MB |
| 5,000 | 13 MB | 2,126 MB |
| 10,000 | 25 MB, `Parsed::Node(10000)` | **exit code 3, "out of memory or stack"**, at 4,437 MB |

`binary` starts with `let entry = p;`, for its invariant and a lemma, and then calls itself through others. Each level holds a copy now. Before, they shared
one until somebody changed it. A copy of the state for a proof is something that verified programs need often. The smallest program is `depth` in `shapes.py`:

```troth
fn f(mut a: [i64], d: u64) -> u64 decreases d {
    if d == 0 { if a.len() > 0 { a[0] = 1; } return a.len(); }
    let r = f(a, d - 1);
    if r < a.len() { r } else { a.len() }
}
fn main(n: u64) -> u64 { if n > 1000000 { return 0; } f([0; n], 1000) }
```

With n = 200,000 it took 5 MB, and takes 1,617 MB. With n = 1,000,000 it took 18 MB, and ends with exit code 3.

### 2. A call that only reads an array copies it if another argument has a call or an `if` (observed)

```troth
fn get(a: [i64], i: u64) -> i64 { if i < a.len() { a[i] } else { 0 } }
fn half(i: u64) -> u64 { i / 2 }
..  while i < n decreases n - i { x = get(a, half(i)); i = i + 1; }
```

The lowering saves the arguments in variables, to keep the order of evaluation, and the printer copies for `v11 = v3`: `v11 = v3.copy()?; .. f0(&v11, v12, )`. The same
happens for each call with an element as a `&mut` argument, because `arguments` in `Lower.lean` then saves all others. Only a parameter that is a reference itself
isn't copied. Times of `shapes.py`, which are 0.01 s before in every line:

| In the loop | n = 100,000 | n = 200,000 |
|---|---|---|
| `get(a, half(i))` | 1.0 s | 3.9 s |
| `get(a, if i > 5 { i - 5 } else { 0 })` | 1.0 s | 3.9 s |
| `add(&mut s[i % 9], a, i)`, where `add` only reads `a` | 1.0 s | 3.9 s |
| `let j = half(i); get(a, j)`, and `add` with a variable instead of the element | 0.0 s | 0.0 s |

`get(table, hash(key))` has this shape, so this is likely in real programs. A lookup in a table with n = 1,000,000 didn't end in 60 s.

These sentences aren't true because of it: "calling a function that only reads an array copies nothing" (decision 15), "It copies a parameter only if the function
changes it or gives it back" (NATIVE_CODE.md), and "leaves the copy out .. for a parameter that a function only reads" (KNOWN_LIMITATIONS.md). `large_runs` has only variables
and constants as further arguments. Expected: the variable is a reference too, or the copy is made only if the array changes before the call.

### 3. More copies of arrays that nobody changes (observed)

Each of these takes 1.0 s for n = 100,000 and 3.9 s for 200,000 in a loop, and 0.01 s before. How likely they are is my opinion.

| Name in `shapes.py` | In the loop | Likely? |
|---|---|---|
| `match` | `match e { E::None => { } E::Some(b) => { .. b[i] .. } }`, where `e` is a variable. Arrays that the arm doesn't read are copied too | yes, for state in an enum |
| `struct` | `let t = s; k = t.k;` copies all arrays of `s`, for one number | yes |
| `either` | `let c = if x > 0 { a } else { b };` | yes |
| `rare` | A call of a function that changes its parameter in a branch that isn't taken | yes |
| `length` | `let (b, m) = put(a, i); a = b;` where `put` ends with `(a, a.len())`. The other order, `(a.len(), a)`, copies nothing | yes |
| `first` | A call of `fn first(a: [i64], c: bool) -> i64 { let mut b = a; if c { b = [0; 3]; } .. }` | seldom |

- Decision 15 has a sentence about `let b = a`, which covers `struct`, `either` and, with good will, `match`. Nothing says that it is worse than before.
- `first` contradicts "A parameter that a function never changes, returns or passes to a function that does is a reference". `spread` makes `a` owned, because `b` is.
- A variable that only `prove` or an invariant reads is copied too, as in `let before = a; a[i] = 1; prove a.len() == before.len();`. That is as slow as before
  (3.9 s, before 4.7 s for n = 200,000). The printer knows that nothing reads `before` later, so it could leave the assignment out.

### 4. `borrow` is quadratic (observed, only a cost for generated programs)

Time of `native::functions` alone, with `--release`, for core programs that nobody proved:

| Program | Before | Now |
|---|---|---|
| 2,000 functions, each passes its array to the next one, the last one changes its own | 0.02 s | 0.5 s |
| The same with 4,000 | 0.04 s | 2.1 s |
| The same with 8,000 | 0.08 s | 8.0 s |
| 8,000, but each function comes after the one that it calls | 0.08 s | 0.08 s |
| One function with 4,000 variables, `let x1 = x0; let x2 = x1; ..`, all of them integers | 0.01 s | 0.2 s |
| The same with 9,000 | 0.01 s | 1.2 s |

Each round of `borrow` moves one step up a chain of callers, and looks at all functions again. `spread` goes through `same` in the order of the text and moves one step in each
pass if the last variable is the one that is returned. It also does this for integers, which are never references. It matters little: for 2,000 functions, `rustc` takes 16 s,
and `troth prove` took 31 s for 500. With both together, and `MAX_EXPS`, about a minute seems possible (inferred, not tried).

### 5. Wording

- docs/HANDOFF.md says that recursion "takes half as long again, for looking at the stack". That is about half of the reason. `calls` took 0.57 s, without the look
  0.47 to 0.50 s, and in Rust 0.38 s. BENCHMARKS.md has the right numbers. (observed)
- `troth build` isn't only slow for many variables with arrays. One variable that gets a new array 200 times, `a = [1; 3];`, takes 12 s in `rustc`, and with 400 it wasn't
  done after 30 s. Before it was the same. (observed)
- PROGRESS.md doesn't say which seeds gave 7,363 runs that returned and 14,490 that faulted. The 2,500 from 0 on give 7,297 and 14,637, also without a difference. (observed)

## The questions

Frames and the times of `rustc` alone were measured with core programs that nobody proved. The runtime was in front of them, as in a real program.

- **Does `rustc` take longer?** No, for programs with references far less. A function with 500 names for one array it only reads: 20 s before, 0.2 s now. A call with 199 arrays: more than
  90 s, now 0.9 s. A result with 100 arrays 8.6 s, now 10.4 s, and with 150 34 s, now 38 s. 200 arrays that are moved: 7.8 s, now 11.4 s. (observed)
- **Can a function that calls nothing run over the end of the stack?** I found no way. The largest frame was 24 kB, for 3,000 numbers that are all needed at the end. It grows with
  8 bytes for each number, so `MAX_VARS` allows about 80 kB, or 160 kB if all were `i128` (inferred). 100 fills in one function gave 4.6 kB, and `rustc` needs too long
  for many more. Twenty calls that change a struct with 250 numbers gave 5 kB. Before `rustc` makes a frame of 16 MB, it would need far more than an hour or
  the memory of the computer (inferred). Recursion that calls a function with a frame of 16 kB at each level ended with `resource` at the usual place, for three depths. (observed)
- **Can the counter wrap around?** No. `reserve` keeps it below `isize::MAX`, all arrays are made after a `reserve` of the same size, their length never changes,
  and each is dropped once (inferred). With `TROTH_MEMORY_MB=1099511627775` and lengths of 2^62 and 2^63 - 1, the exit code was 3. (observed)

## What was tried without finding anything

- **`refs.py`** (observed): 3,000 programs with 20,965 calls, 15,231 of which returned, seeds 0 to 399, 1,000 to 2,299 and 3,000 to 4,299. In the first 400, 931 of 1,579 functions have references, with
  1,593 variables that are references too. One array is often passed several times, functions call themselves and each other, and references are assigned in branches and
  loops. `core.py` has references in 76 of 400 functions, and one such variable.
- **`arrays.py`** (observed): 838 new programs with 5,027 calls, seeds from 500,000, 501,000 and 502,000 on. **`core.py`**: 800 with 4,308 calls, seeds from 600,000 on.
- In all of these the harness ran each call with nine tiny limits too, and looked at what is counted at the end, also after faults and early returns. No difference.
- `random_programs` with 1,000 programs from seed 700,000 on, and with 2,500 from 0 on (observed).
- **Can `refs.py` fail?** Yes. Four bugs planted in a copy, with 40 programs: `rustc` refuses 1 without `borrowed.for_each`, 15 without the first `spread`, 24
  without the second one, and 11 if a loop forgets what the next round reads.
- **By hand** (observed): one program with 20 functions, 50 runs compared with `troth run`. Functions that nobody calls, also with recursion in a circle; three parameters
  that swap in a loop; two functions that call each other, of which one changes its array; `f(&mut a, a, a)`; arrays moved in one branch and assigned again; `return` in the middle of a loop and before
  other code; enums with structs with arrays as variables of a loop, as `&mut`, and as parts of tuples in the result.
- **`planted.py`**: 6 of its 46 bugs, `never-borrowed`, `borrowed-live`, `passed-on`, `same-owned`, `copy-free` and `never-freed`. The tests notice each.
- **`measure.py`** gave the numbers of BENCHMARKS.md, within 0.02 s. The times before for `primes`, `sort` and `calls` are right as well, and so are 11 s and 40 s for results with
  100 and 150 arrays.
- **Examples and `benchmarks/`**: of 20 programs, only `array_ops` and `fletcher` have a copy in their text, one each. (observed)

## Not looked at

- Linux, other versions of `rustc`, and processors other than Apple's.
- The 40 other bugs of `planted.py`, and the variants in `research/LOG.md` that aren't in the repository.
- Whether finding 1 would go away if arrays that nobody reads any more were dropped at once.
- The parts of `native.rs` that this change doesn't touch: files, names, printing results. They were in the [review before](../native/README.md).
- `reserve` on several threads. A program has one.
