# Moves: seeing where an array is copied

Status: 2026-12-30. **Nothing of it is built yet**, and only its author has read it. The owner left it to the author whether to go on. The author's decision: build step 1, and not step 2. The counts come from a changed copy of the compiler that printed each copy.
**Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

**Don't add moves to the language. Let `troth build` say where it copies an array, and why.**

```text
sums.troth:49:5: note: this copies an array, because it is read again later
```

`troth build` already finds the last use of each array and moves it there ([decision 15](../decisions/0015-native-code-through-rust.md)). What is missing is that nobody sees where that doesn't work. An operator `copy a`, without which a copy is an error, can come later if the notes show that people need it. This page says how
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
- `fletcher` has `matches(data, fletcher16(data))`, and neither function changes anything. The copy is the compiler's own: the second argument is a call, so the first one goes to a variable before it. **Nobody would guess that from the source**, and `build` could avoid it, since that variable is only looked at (**inference**, not tried).

But one place is enough to be expensive. An array that is copied anywhere has a slower type wherever it goes, also in functions that change nothing about it: a sort of 20,000 numbers takes 0.69 s instead of 0.07 s if its caller keeps
the array from before ([times](../../BENCHMARKS.md#native-code)). Today, the only way to find that place is to try.

**Copies for proofs don't count.** `let mut g = a;` for a proof about [a shift](PERMUTATIONS.md#what-works-today) isn't made in native code. In the two functions there, the count is 0, and 2 if nothing is left out.
There is a known case that isn't left out: `p = q; q = a;` in a loop ([limitations](../../KNOWN_LIMITATIONS.md)). A note would show it.

## Step 1: notes

- **When.** `troth build`, after the proof. It prints one line for each place, in the order of the source. Exit code and program stay the same.
- **What.** The statement, and that the array is read again later. Core has no names for arrays that are parts of a struct, so the note points to the text and doesn't name the array.
- **How.** `Printer::value` in `native.rs` is the one place that writes `.clone()`, and it runs inside of a statement whose label leads to the source, as for errors. The last round of `print` has the copies that are left.
- **Not noted:** elements that are copied because the program does so in a loop, the arrays of `troth run` and `trothck`, which copy always, and an array with several owners that copies its elements at the first change, which can be elsewhere.
- **Fix the copy in `fletcher` first.** A note about something that the program didn't ask for helps nobody.
- **With `--no-copies`**, it is an error (`array-copied`) and no program is written. For a program where it matters, that keeps it so.

## Step 2, if the notes show a need: `copy`

`copy a` is the same value as `a`, and a program that copies without it is refused. There are two ways to say when that is, and they differ for calls:

| | The compiler looks at the whole program | Each function is looked at alone |
|---|---|---|
| Rule | An error where `build` would copy | A parameter with `mut` takes the array, one without only looks at it. Using an array after it was taken is an error, and so is giving away one that was only lent |
| `f(a); g(a);` with parameters without `mut` | Fine | Fine |
| `fn id(a: [u8]) -> [u8] { a }` | Fine, if the caller doesn't need `a` any more | An error: `a` was only lent. Write `mut a`, or `copy a` |
| Changing the body of a function | Can make its callers wrong | Can't |
| Programs to change | 1 of 19, one place, once the copy in `fletcher` is gone | Not counted |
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
- The only note for a program in the repository is the one in `array_ops`.
- `--no-copies` refuses that one, and the engine is built with it in its test.
- A mistake planted in `value` that forgets a copy in the list is noticed.

## Open

Whether seeing the copies is enough. The notes will say. Step 2 needs the owner's yes.

## What was read

| Source | Read | Used for |
|---|---|---|
| `web_se0377` | Passages about copies, found by searching the page | Swift's `borrowing`, `consuming` and `copy` |
| `web_hylobindings` | The page "Bindings" of the language tour | Hylo's consuming operations and explicit copies |

No program in these languages was run.
