# Known limitations

## Language

- `&mut` exists only for parameters. The argument is a variable, a field or an element of an array. No stored or returned
  references, no shared ones, and no slices.
- `swap(&mut a[i], &mut a[j])` needs a proof that `i != j`, also if a swap of an element with itself would do no harm. Put
  `if i != j { .. }` around it, or pass the whole array.
- A program can be in several files, but all of them share one set of names, and nothing is private to a file. Every file has to be named on the command line. A file that is left out is noticed only if another one uses it. Of several files with syntax errors, only the first one is reported. Limits for sizes that count over the whole program can name a function in another file than the one that is too large.
- No borrowing beyond that, moves, recursive types, generics, modules, closures, effects, error handling, strings,
  floating point or concurrency. Assigning an array copies it. Native code
  does that only when one of two copies changes, and usually not if nobody reads the other one later. `troth build` notes where it does. It misses that for an array that only proofs read if it goes through
  two variables in a loop, as in `p = q; q = a;`, and copies all elements in each round.
- `troth build` also notes a copy, and `--no-copies` refuses it, where a function that calls itself with a new array each time only looks at the first one, and the caller reads that again later. It also does where two owners of an array only read it, as in `(a, a)`. No element is copied there, but the array is as slow as one that is. In a loop, a note can say `read again later` of an array that only goes to a variable that nobody reads.
- A native program can keep an array longer than it has to, and so need up to twice the memory in the worst case that we know: a function that is done with its array makes another one as large, and its caller still has the first ([example](research/reviews/copies/cases/peak.troth)).
- Arrays hold integers, booleans, and structs, tuples and enums of these. An element can't have an array in it, and `main` can't have an array of structs as a parameter.
- An enum in an element is one array for each field of each variant, and one or more that say which variant it is. What belongs to the other variants is 0 in every run, but the search doesn't know that. So for elements with an enum in them
  that has more than two variants, or variants with fields, these aren't found: `a == b`, or `permutation(a, b)`, from `forall k in 0..a.len(): a[k] == b[k]`; `a == old(a)` after `a[i] = x;` with an `x` that is equal to `a[i]`; and
  `permutation(a, old(a))` after `swap(&mut a[i], &mut a[j]);`, where only the contract of `swap` says what it does. Swap in place, as in `let t = a[i]; a[i] = a[j]; a[j] = t;`, and claim `forall` instead of `==`.
- For elements that are an enum with two variants without fields, and nothing else, `permutation(a, b)` isn't found from `forall k in 0..a.len(): a[k] == b[k]` or `a[k] == b[p[k]]` either.
- For structs with 100 or more fields, `permutation(a, old(a))` isn't found after `swap(&mut a[i], &mut a[j]);`, because it takes too much work. With 60 it takes 6 seconds. Swapped in place, it is found with 250. The last step of a [shift](docs/design/PERMUTATIONS.md#what-works-today)
  isn't found with 20 fields, but with `prove a == g;`. With 12 it takes 4 seconds.
- A loop that only calls lemmas runs in a native program too, and what it reads is kept for it.
- Patterns can't be nested, and enums can't be compared with `==` in code. Use `match`.
- Native code is an experiment, **tested and not proved**. `troth build` needs `rustc`, and refuses a `main` with `requires`. The program
  prints the result of `main` for the arguments of the command line, or runs `start` and `step`. Both interpreters are for reference, not speed.
- A native program counts only the memory of its arrays and of its result. If the system has less than `TROTH_MEMORY_MB` allows, the program may be killed
  or abort instead of ending with exit code 3.
- In a native program, functions that each make an array for the next one, as in `fn f(a: [u8]) -> u64 { let b = g(a); h(b) }`, keep all of these arrays until the last one returns.
  A function that no longer has to change an array, because only proofs need that, borrows it, and then its caller keeps the array too. Deep recursion can run out of memory because of that.
- `troth build` is slow if one function has many variables with arrays, or `main` returns many: 11 s for 100 arrays, 40 s for 150.
- Input and output are bytes on standard input and output, for `start` and `step`. A program can't end before its input does. If standard input or output is closed before the program starts, it runs as if
  there were no input, or as if somebody read the output, and ends with exit code 0.
- `troth serve` handles some hundred kB per second, or less if the state is large. An array is a list there, so a program that keeps all of its input and looks at it byte by byte takes time with at least the square of its length: the [JSON parser](docs/design/JSON.md) 5 s for 9 kB, and 21 s for 18 kB. A loop with some ten million rounds in one call ends it with "Stack overflow detected" and exit code 2.
  It evaluates `requires` before each call, which can cost far more than the call: a `forall` over a state of 30,000 elements takes half a second, and one over 100,000 takes 6 s.
- `troth serve` uses about 7 % of a processor while it waits, because it looks at its memory five times a second.
- No wrapping or saturating operators, shifts or bitwise operators.

## Verification

- That copying `&mut` arguments in and out does the same as passing a reference is tested, not proved.
- After a call, only `ensures` is known about a `&mut` argument, even about parts that the function doesn't touch. Say
  that they stay the same.
- **The front end isn't proved**, only tested. The theorems are about the typed source tree that it prints.
- Running out of memory or stack is outside every theorem. A "total" function returns after finitely many steps of
  the semantics, which has unlimited memory and stack.
- For a function reported as `partial`, "verified" doesn't mean that it returns.
- An index out of bounds is an error in every contract except `decreases`, where it is 0. A function with such a measure
  still returns if it is verified.
- Every use of an index in a contract is something to prove, and each of these lists the ones before it. The same use again counts
  once if no other is between them. `a[i] + a[j] + a[i] + a[j]` counts as four, and `s(a, i) + s(a, i + 1)`, nested in 10 spec functions, makes 1,024 of them for each place that has to prove them. With 10, 2,048 obligations take 1.6 s, and
  each further one makes that four times as long.
- That every index is inside is one claim for each clause. For a long chain of `&&` it takes much memory: 120 calls of a
  spec function with 26 parts take 0.5 GB, and 190 take 1.3 GB. More than about 200 are `nesting-too-deep`. As separate clauses, 120 take 0.1 GB.
- Arithmetic proofs are linear after products are multiplied out. Something like `2*a*b <= a*a + b*b` isn't found.
  Specifications can divide only by a literal above zero.
- Specifications have no sequences, sets, multisets or recursive definitions. `permutation(a, b)` is built in,
  and proved for swaps. A sort that shifts elements, a rotation or a merge needs [a second array](docs/design/PERMUTATIONS.md#what-works-today) for the proof. Nothing can be proved from how often each value is there,
  as in a sort that counts them and then writes each one that often.
- A goal that can't be proved may take several seconds before the search gives up, and longer if there are many writes to arrays that a `permutation` is about: 20 seconds for 12 writes to each of two arrays, and three minutes for 40. In a program with many arrays and quantified facts, a few of them together take a minute.
- Obligations grow with the program and not with its paths, but the search for one proof can still need a case for
  every path. It finds bounds for integers and array lengths across `if`s in a row by itself, but not across long
  `else if` chains in a row, and not for array elements: a claim about all elements after twelve `if`s that each
  change one isn't found, after nine it is. A `prove` after each `if` that says what holds so far makes both easy again
  ([BENCHMARKS.md](BENCHMARKS.md)). `if`s nested 64 deep with code after each take 8 seconds.
- An array of structs is one array for each integer or boolean in a struct, and for an enum one for each field of each variant and those that say which variant it is. So obligations grow with the number of fields: about ten more for each in a function that inserts an element.
  Troth also has to prove that these arrays stay equally long. In a function with very many branches it may not find that, and the error is `array-lengths` or `bounds`. Split the function up then. With four fields, and one store in each branch, it finds it for
  320 `if`s after each other (3 s), for one chain of 80 `else if`s (13 s and 1.6 GB) and not for 100, and for 24 chains of five after each other and not for 32. If all fields are read at the end, 24 are too many as well. Four plain arrays need less time and memory, and fail at about the same sizes.
  An element as `&mut` argument is as many values as it has fields, and so are a copy of one and an element of a literal. The limits for arguments and literals don't look at that. Ten calls with two elements of 56 fields each leave 442 of 2,306 obligations unproved, and one call with
  eight elements of 250 fields needs more than 2.5 GB.
- Each `if` or `match` inside a term of a specification multiplies the formula around it by the number of its cases, also through
  calls of `spec fn`s, and the time to search grows with the square of that. Cases with the same condition twice, once true and once false, are left out: ten nested calls of a `spec fn` with one `if` have two cases if all get
  the same argument for it, and 1,024 if each gets its own, which take 1.2 s. The same means written the same, so `c` and `!c` are two conditions. The limit of the front end (`spec-too-large`) counts
  them all, so 14 such calls are refused. `if`s that aren't inside a term, as in `if c { x < y } else { x == y }`, don't multiply.
- Calls with many elements of arrays as `&mut` arguments are expensive together. The limit of 32 is for one call, but each obligation lists the earlier
  ones of the whole function: four calls with 32 elements of one array take 0.9 s, and six 1.8 s.
- One such element in a call makes sample runs slow if there are many arguments by value, because each is copied to a variable first:
  20 calls with 100 values take 16 s instead of 1 s. `trothck check` itself takes 0.1 s for them.
- Obligations of `n` stores in a row, such as those of an array literal, grow with the square of `n`. A claim about
  all of its elements needs a case for each store, which grows with the cube: 100 elements take 0.8 seconds. `[x; n]` has neither problem.
- A function whose variables have thousands of parts takes minutes to verify. Nested `match`es with `_` on an enum with
  many variants get there quickly.
- Loop invariants and measures must be written by hand.
- `--approved` can refuse a contract that means the same or more, because the search doesn't find every proof. It refuses every change of a type or a parameter, also a wider one, and only sees functions that the approved file names.
  It knows a function by its contract alone, so what only the body shows doesn't count. There is no warning about an approved contract whose `requires` nothing satisfies, and every program meets such a one, nor about one that no function can meet. The added functions don't run on samples, so a failed proof comes without a counterexample.
- Every `prove` searches again for all proofs, unless `TROTH_CACHE` [names a file](docs/GUIDE.md#proofs-from-the-last-run). With it, a program can verify that doesn't verify without it, because an old certificate can fit where the search
  finds nothing today. After a large change of contracts it saves little. What the search can't prove, it tries again each time.

## Tools

- `--approved` is only for `troth prove`. `troth build`, `serve` and `mutate` refuse it.
- `troth contracts` prints an item too many if a field, a parameter or a variant has the name of a `spec fn`, a constant or a type. If it is a type, `--approved` then also refuses changes of that one, unless you delete it from the file. It leaves out comments between the items.
- Sample runs and mutation tests use a few hundred small inputs per function. Finding nothing means little.
  Values whose parts have to fit together, such as sorted arrays, come only from runs of the program. If no function makes one, or a function wants certain bytes in a text, there may be no sample. Then the warning that nothing may satisfy `requires` says little.
- Both interpreters give up on a single array with more than 10,000 elements. Many smaller arrays can still use a
  lot of memory.
- A mutant that loops forever is "unknown", because a run can't show that it never ends.
- A mutant that still meets its contract may be equivalent to the original. Someone has to look.
- Messages show a value that no variable holds any more, such as one from before an assignment, as `?7`.
- The evidence manifest isn't signed.
- If `prove --evidence` is interrupted while it writes, the next run asks to move the files away.
- `troth` stops `trothck`, and itself, above 4 GB each, and stops one run of `trothck` after 10 minutes.
  `TROTH_MEMORY_MB` and `TROTH_SECONDS` change that. Memory is measured five times a second, so a process can go over
  the limit for a moment. Several `troth`s at once aren't limited together: use `tools/limit.py`.
- If `troth` is killed, a small shell process stops `trothck`. Killing that one too leaves `trothck` running.
- Developed on macOS on Apple Silicon. On Linux, only the tests have been run. Windows hasn't been tried.
