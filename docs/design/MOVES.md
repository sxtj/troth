# Moves: seeing where an array is copied

Status: 2026-12-31. **Step 1 is built**, with `--no-copies`, and step 2 isn't. The owner left it to the author whether to go on. A [reviewer](../../research/reviews/copies/README.md) tried to break the code. Only its author has read the design. The counts come from a changed copy of the compiler that printed each copy, before step 1.
[What came out differently](#what-came-out-differently) says where the design was wrong.
**Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

**Don't add moves to the language. Let `troth build` say where it copies an array, and why.**

```text
sums.troth:49:5: note: this copies an array, because it is read again later
```

`troth build` already finds the last use of each array and moves it there ([decision 15](../decisions/0015-native-code-through-rust.md)). What was missing is that nobody saw where that doesn't work. An operator `copy a`, without which a copy is an error, can come later if the notes show that people need it. This page says how
it would look, so that nothing built now is in its way.

## What a move would be here

In Rust, a move decides who frees the memory, and using a value afterwards is an error because it is gone. In Troth, arrays are values, `let b = a;` gives `b` the same elements, and changing one never changes the other. That is the
definition in `Source.lean`, and every proof uses it. So a move can't change what a program computes. It is only about time and memory.

That has two consequences:

- **Nothing in `formal/` has to change**, whatever we choose. A rule about moves would be a rule of the front end that refuses programs. If it is wrong, a program is slow, and no claim is false.
- **It has to be worth it for speed alone**, because it can't make a proof easier or a program safer.

## How often it happens

Of the 25 programs in `examples/`, `frontend/` and `benchmarks/`, 19 can be built, and the others have no `main` or one with `requires`. **Two of the 19 copy an array, in one place each**, both in `main`. The matching engine, the lexer and the parser copy nothing. This counts places in the program, not how often they run or how many bytes they copy.

- `array_ops` has `let back = reverse(a);` and reads `a` afterwards. `reverse` changes its parameter, so somebody has to copy.
- `fletcher` has `matches(data, fletcher16(data))`, and neither function changes anything. The copy was the compiler's own: the second argument is a call, so the first one goes to a variable before it. **Nobody would guess that from the source.** It is gone since step 1.

But one place is enough to be expensive. An array that is copied anywhere has a slower type wherever it goes, also in functions that change nothing about it: a sort of 20,000 numbers takes 0.69 s instead of 0.07 s if its caller keeps
the array from before ([times](../../BENCHMARKS.md#native-code)). Before the notes, the only way to find that place was to try.

**Copies for proofs don't count.** `let mut g = a;` for a proof about [a shift](PERMUTATIONS.md#what-works-today) isn't made in native code. In the two functions there, the count is 0, and 2 if nothing is left out.
There is a known case that isn't left out: `p = q; q = a;` in a loop ([limitations](../../KNOWN_LIMITATIONS.md)). A note would show it.

## Step 1: notes

- **When.** `troth build`, after the proof, on standard error. It prints one line for each place, in the order of the source. Exit code and program stay the same.
- **What.** The statement, and why the array can't be moved. Core has no names for arrays that are parts of a struct, so the note points to the text and doesn't name the array. The reason is one of three:

  | "this copies an array, because it is ..." | When |
  |---|---|
  | `read again later` | A later statement, a later argument or the next round of a loop reads it, maybe under another name or only on some way |
  | `changed or returned later` | Whatever comes after the statement doesn't read it, but changes or returns it. A `&mut` parameter always goes back to the caller |
  | `needed twice here` | `(a, a)`, `f(a, &mut a)`, or returning `a` from a function with `a: &mut [T]` |

- **One note for one place**, also if several arrays are copied there: a struct with two arrays, or an array of structs, which is one array for each field.
- **How.** `Printer::value` in `native.rs` is the one place that writes `.clone()`, and it runs inside of a statement whose label leads to the source, as for errors. The last round of `print` has the copies that are left.
- **Not noted:** elements that are copied because the program does so in a loop, the arrays of `troth run` and `trothck`, which copy always, and an array with several owners that copies its elements at the first change, which can be elsewhere.
  Nor what every native program does once: it reads the arguments of `main`, or a piece of the input, into new arrays, and copies the result of `main` to print it. Constants can't be arrays, and an array literal makes a new array each time, which is no copy.
- **The copy in `fletcher` went first.** A note about something that the program didn't ask for helps nobody.
- **With `--no-copies`**, it is an error (`array-copied`) with exit code 1, and no program is written. An older file with that name stays as it was, as always when `troth build` refuses a program. For a program where it matters, that keeps it so.

### What came out differently

- **The copy in `fletcher` was one of many.** The compiler also copied `a` in `(a, sum(a))`, `S { items: a, n: sum(a) }`, `a = set(a, sum(a))` and `add(a, &mut c[0])`, whenever something after the first value was a call or an element. In these, the variable isn't only looked at, so what this page proposed wouldn't have been enough.
  Now `x = y` for arrays is made as late as possible, and until then whoever wants `x` reads `y` ([sink.rs](../../crates/troth/src/sink.rs)). It goes no further than the end of the block, or the first statement that changes `x` or `y`, also if it changes them only inside of a branch or a loop. So `f(a, g(&mut a))` still copies `a`, and has to.
- **A copy that is left can be noted at another place than one expects.** In `let b = a; let c = sort(a);`, with `b` read later, the note is at `sort(a)` and not at `let b = a`.
- **"It is read again later" isn't always true.** An array can be copied because it is only changed later, or because it goes back to the caller. These have words of their own.
- **Functions that nobody calls** were in the native program too, and could make arrays slower that they never see. They are empty now, and there are no notes about them.
- **A note can be about an array of which no element is ever copied.** Two owners that only read their array share it: `(a, a)` where both parts are only looked at, or an assignment `b = a` in a branch. The note is true in that the array has two owners and the slower type, but a program with notes may copy nothing.
- **A program can need more memory at once.** If the variable that got the array is gone, the function only borrows it, and its caller keeps it until the end. In the worst case that we know, a program needs twice as much as before, because it makes another array of that size in between.
- **One copy of the compiler's own is left that we know of.** A function that calls itself with a new array for each level gets its arrays for good, also if it only looks at them, because otherwise each level would keep one ([decision 15](../decisions/0015-native-code-through-rust.md)). If its first caller reads the array later, that is a copy. No element is copied for it, but the array has the slower type.

## Step 2, if the notes show a need: `copy`

`copy a` is the same value as `a`, and a program that copies without it is refused. There are two ways to say when that is, and they differ for calls:

| | The compiler looks at the whole program | Each function is looked at alone |
|---|---|---|
| Rule | An error where `build` would copy | A parameter with `mut` takes the array, one without only looks at it. Using an array after it was taken is an error, and so is giving away one that was only lent |
| `f(a); g(a);` with parameters without `mut` | Fine | Fine |
| `fn id(a: [u8]) -> [u8] { a }` | Fine, if the caller doesn't need `a` any more | An error: `a` was only lent. Write `mut a`, or `copy a` |
| Changing the body of a function | Can make its callers wrong | Can't |
| Programs to change | 1 of 19, one place | Not counted |
| For a proof only: `let mut g = a;` | Fine | Needs `copy`, although nothing is copied. Or a word for variables that only proofs read |

The second one is what other languages do. In Hylo, copies are explicit by default, a value that was consumed can't be used again, and the compiler offers to insert the copies (`web_hylobindings`). Swift asks for `copy x` only for parameters with
`borrowing` or `consuming`, and says that the compiler may still leave the copy out (`web_se0377`). Both have a word for a parameter that is only lent. In Troth, a missing `mut` would be that word.

**If step 2 comes, I would take the second one**, because an error should not depend on the body of another function. It refuses programs that are accepted today, so it needs a yes of its own.

## Alternatives

- **Nothing.** The engine showed that moves wouldn't have changed anything there ([roadmap](../../ROADMAP.md#what-the-matching-engine-said)). But then the tenfold loss of time stays invisible.
- **Ownership and borrowing as in Rust**, with references that can be stored. That is about sharing without a copy, not about seeing copies. It would change what a value is, and [decision 12](../decisions/0012-mutable-parameters.md) left it out.
- **Make copies cheap**, by sharing until somebody changes an array. That is what happens now after a copy, and it is the reason for the tenfold time.
- **A slower type only where the copy goes.** The compiler could copy all elements at once where the copy is, and keep the fast type everywhere else. An earlier version did, and some verified programs became quadratic ([review](../../research/reviews/arrays/README.md)).

## What would change this recommendation

- **Values that must not exist twice**, such as a capability to write to a file ([EFFECTS.md](EFFECTS.md#step-2-capabilities-as-mut-parameters)). For these, using one twice would be wrong and not only slow. Such a rule would belong to the meaning of programs, and needs a design of its own.
- **Threads**, which may not share an array that somebody changes.
- Notes in programs that people write, which they can't get rid of.

## Done when

- A test for each way to copy: `let`, a field, a component of a result, an argument, a result, in a loop, and the two that aren't copies, a last use and an array only for a proof. Each has the line of the note.
- The only note for a program in the repository is the one in `array_ops`. (Since then, `examples/merge_sort.troth` has the second: a merge reads the old elements while it writes the new ones.)
- `--no-copies` refuses that one, and the engine is built with it in its test.
- A mistake planted in `value` that forgets a copy in the list is noticed.

All of this is in `tests/native.rs` (`where_arrays_are_copied`, `copies_in_the_repository`, `notes`) and `tests/serve.rs`. The random programs there check that each `.clone()` in the Rust text is in the list.

## Open

Whether seeing the copies is enough. The notes will say. Step 2 needs the owner's yes.

## What was read

| Source | Read | Used for |
|---|---|---|
| `web_se0377` | Passages about copies, found by searching the page | Swift's `borrowing`, `consuming` and `copy` |
| `web_hylobindings` | The page "Bindings" of the language tour | Hylo's consuming operations and explicit copies |

No program in these languages was run.
