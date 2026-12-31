# Arrays of structs

Status: **all three steps are built, 2026-12-30** ([decision 17](../decisions/0017-arrays-of-structs-are-columns.md) for step 1, and [decision 18](../decisions/0018-core-compares-tables.md) for steps 2 and 3). What follows is the text from before step 1 was built. [What came out differently](#what-came-out-differently) is at the end. Numbers are from
one Apple M3 Pro. The files that they come from are in [research/models/arrays_of_structs](../../research/models/arrays_of_structs).

## Recommendation

**Let arrays hold structs. In the source semantics, an array of structs is a list of structs. The lowering turns it into one core array for each field, a "column". Core, the
obligations and the certificates stay as they are.**

```troth
struct Order { key: i64, id: i64, qty: i64 }
struct Side { orders: [Order], len: u64 }

fn insert_at(a: &mut [Order], n: u64, p: u64, x: Order)
    requires { p <= n, n < a.len() }
    ensures {
        final(a).len() == old(a).len(), final(a)[p] == x,
        forall k in 0..p: final(a)[k] == old(a)[k],
        forall k in p + 1..n + 1: final(a)[k] == old(a)[k - 1],
    }
```

**Build step 1, but it isn't urgent.** It costs about as much as enums did, and what it buys is safer contracts, not speed or shorter proofs. [Samples that satisfy `requires`](../HANDOFF.md#e-the-matching-engine-done) cost less, need no change to Lean, and should come first or at the same time.

**Why this way**

1. **What has to be trusted grows little.** In a prototype, `Source.lean` gets 72 more lines and loses 1. `Syntax.lean`, `Semantics.lean`, the generator, the checker and the format of certificates don't change. The front end, whose step from text to tree is tested and not proved, grows by a few hundred lines.
2. **Today's search can do the proofs.** I wrote the matching engine with orders and trades in arrays of structs, and then by hand what the lowering would make of it. That verifies, without a lemma or a `prove`.
3. **A change to one field leaves the others alone.** After `a[i].qty = x`, the other columns are the same variables as before, so nothing has to be proved about them. The idea is old: Mehta and Nipkow, who follow Bornat and Burstall,
   model memory as one function for each field name (`mehta2003pointer`).
4. **No program that verifies today can change its meaning**, because the definitions only get new cases. A test can show that: all trees and obligations stay the same.

**What it buys is less than ROADMAP.md made it sound.** The matching engine doesn't get shorter, faster, or easier to prove:

| Matching engine | Today | With arrays of structs, lowered by hand |
|---|---|---|
| Lines of code about the book, without comments | 300 | 293 |
| Tokens in them | 5,110 | 4,934 |
| Obligations of the whole program | 1,345 | 1,312 |
| `troth prove`, median of 5 | 2.45 s | 2.48 s |
| Native, 1,000,000 lines | 0.17 s | 0.17 s, the same output |

The [parser in Troth](../../frontend/README.md) would gain more. A node is six arrays there, and 40 functions take the six values of one node as six parameters. Rewritten with a script, without compiling the result, it has 11 % fewer tokens.

The better reasons:

- **A contract can't forget a field.** `new.orders[k] == before.orders[k]` is about the whole order. With three arrays, a contract that leaves out one of them is weaker, still verifies, and nobody is told.
- **Fields can have their own types.** The engine keeps quantities and numbers of orders in `i64` only because one function moves elements of all three arrays.
- **Functions can take and return an element.** Today, that is three arguments, or a struct that is put together from three arrays by hand.

And one thing gets worse: `insert_at` for `[Order]` can't be used for `[Trade]`. Today one `insert_at` for `[i64]` serves every column of both. That needs generics, which this isn't.

**What would change my mind**

- Programs need `permutation` on structs, or arrays inside of elements, more than anything else here. Both point to rows in core ([alternatives](#alternatives)).
- The generated facts about lengths ([below](#lengths)) fail in programs that people write. So far that took 24 chains of `else if` in one function.
- The proof about the lowering needs changes to core.

## What changes for a program

Today, `[Order]` is the error `array-element`: "the elements of an array must be integers or booleans".

### Step 1, for which I ask for a yes

Elements can be structs and tuples whose parts are integers, booleans, and again such structs and tuples, with at least one integer or boolean in them.

| | Meaning |
|---|---|
| `a.len()`, `[x; n]` | As today |
| `a[i]` | The whole element. Faults with `bounds`, as today |
| `a[i].x`, also in a loop condition | One field. Evaluates `a`, then `i`, then checks the bounds |
| `a[i] = e;`, `a[i].x = e;` | Evaluates `i`, then `e`, then checks the bounds, as for `a[i] = e` today. The other fields stay |
| `b = a;`, parameters except those of `main`, results, fields, `&mut a` for the whole array | As today: copies, and copy in and copy out |
| In contracts: `a[i] == x`, `a == b`, `a[i].x`, `old(a)[i]`, `forall` | Equality of all fields. `a[i]` out of bounds has 0 in every field, and the front end asks for a proof that this doesn't happen ([decision 13](../decisions/0013-indices-in-contracts.md)) |

The grammar doesn't change. Both parsers already accept any expression on the left of `=`, and the type checker refuses it.

### What stays an error

| | Code | Later? |
|---|---|---|
| Enums in elements | `array-element` | Step 3. The columns of the variants that an element isn't have to be 0, or two equal arrays would have different columns. The lowering can do that, and somebody has to prove it |
| Arrays in elements, `[[u8]]` or a struct with an array | `array-element` | No. Core has no arrays of arrays |
| A struct without any integer or boolean | `array-element` | No. It has no column, so the length would be lost (`nothing_left` in the [model](../../research/models/Columns.lean)) |
| `[x, y]` with structs | `array-element` | Step 2 |
| `&mut a[i]` and `&mut a[i].x` for an array of structs | `mut-place` | Step 2. Until then: `let mut x = a[i]; f(&mut x); a[i] = x;` |
| `[Order]` as a parameter of `main` | `main-params`, as for structs today | No |
| `permutation(a, b)` for arrays of structs | `permutation-element`, new | Step 3 |

**`permutation` is the one to know about.** It would be wrong to ask for it column by column. `(1, 1), (2, 2)` and `(1, 2), (2, 1)` agree in each column, up to the order, and yet the second isn't a rearrangement of the first
(`not_rearranged` in the model). So a sort of structs can prove that the result is sorted, but not that it has the same elements. Step 3 would give core's `perm` a list of columns, and one rule of the checker with it. That is a change to core, with its own yes.

**Overlap in step 2.** `&mut a[i]` and `&mut a[j]` need `i != j`, as today. `&mut a[i].x` and `&mut a[j].y` are always apart, also if `i == j`.

## How it is lowered

`orders: [Order]` becomes three core variables, `key`, `id` and `qty`, each an `arr`.

| Source | Core |
|---|---|
| `a.len()` | The length of the first column |
| `a[i].id` | `id[i]`, one bounds check |
| `let x = a[i];` | One read for each column, with the same `i` |
| `a[i] = x;` | `i` and `x` go to new variables, and then one store for each column |
| `a[i].qty = x;` | One store |
| `[x; n]` | One fill for each column, with the same `n` |
| `a == b` in a contract | `aeq` for each column |
| `a[i]` in a contract | One `sel` for each column |

`a[i].id` in a loop condition needs a rule of its own. Today, `Exp.code` takes a part of a value only if all of its parts are variables or literals. It has to allow the same index in columns of one array too. Leaving out the other columns is right
because all of them have the same length, so either all of these reads fault or none.

### Lengths

Core doesn't know that `key`, `id` and `qty` are equally long. In a run they always are, but the prover has to be told: without that, 14 obligations of the engine fail. So the lowering adds `len(id) == len(key)` and `len(qty) == len(key)`

- to `requires`, for each array of structs in a parameter,
- to `ensures`, for each in a result or a `&mut` parameter,
- to the invariant of a loop, for each that the loop changes,
- as a `prove` after an `if` or `match`, for each that it changes.

**Is that sound?** The facts in `ensures`, invariants and `prove` are obligations too, so a wrong one means that the program is refused. **The facts in `requires` are different.** A caller has to prove them, but nobody calls `main`, `start` or `step`, or a function of a library. There they are assumed, and a wrong one
could make a false contract verify. What protects us is only the proof about the lowering: it has to show that whenever the arguments have their types and satisfy the `requires` of the source, core's `requires` holds, with these facts in it (`Fn.pre_core` in `LowerSound.lean`). In the model, that is `columns_even`.
Without this proof, step 1 must not be merged.

**Can they fail to be proved?** Yes, in long functions. Every array of structs comes from a parameter, a call, a fill or a store, and each of these keeps the lengths equal, but the search has to find that across all branches. The programmer can't help with a `prove`, because the source has no name for a column.
I tried functions with chains of `else if` in a row, where each arm stores to another of four fields ([branches.py](../../research/models/arrays_of_structs/branches.py)):

| Chains in a row | 8 | 12 | 16 | 24 |
|---|---|---|---|---|
| Without the `prove` after each `if` | All proved, 1.9 s | Lengths fail | Lengths fail | Not tried |
| With it | All proved, 1.1 s | Lengths proved, 1.9 s | Lengths proved, 2.8 s | Lengths fail |
| With it, and `prove a.len() == old(a).len();`, which a programmer can write | All proved, 0.5 s | All proved, 1.0 s | All proved, 1.7 s | All proved, 4.4 s |

In the second row, the function's own claim that the length stays the same fails from 12 chains on. For one array of integers it is still found there. So a claim about a length gets harder with more fields. The message for a fact that isn't proved has to name the array, say that Troth added the claim, and suggest that `prove`.

### What it costs per field

`insert_at` for structs with N fields, lowered by hand ([fields.py](../../research/models/arrays_of_structs/fields.py)):

| Fields | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| Obligations | 32 | 42 | 62 | 102 | 182 |
| `troth prove` | 0.02 s | 0.02 s | 0.07 s | 0.18 s | 1.13 s |

Ten more obligations for each field, and a time that grows faster than that. Fine for 8 fields, and slow for a program with many functions about structs of 16. Contracts are checked for indices once for each index and not for each column, so the real numbers should be a little lower.

### In native code

The printer of functions doesn't change, since it reads core. Only `show` in `native.rs`, which prints the result of `main`, needs a case for arrays of structs, like `Display` in `interp.rs`. An array of structs is stored as one array for each field. Loops over one field are fast that way, and moving whole elements touches as many places in memory as there are fields. Each has its own bounds check. A layout with whole structs side by side would be a
later change of the printer, without any effect on what a program means.

## What changes in the repository

I changed copies of two files ([prototype.diff](../../research/models/arrays_of_structs/prototype.diff)). They compile. Core's type checker accepts what comes out for three small programs, and source and core have the same outcome in all 735 runs, 277 of them faults. **The proofs aren't adapted.** The `prove` after an `if` or `match` isn't in it yet.

| File | What | Size |
|---|---|---|
| `Source.lean` | `Elem`, `Ty.rows`, `Val.rows`, two primitives, `storeRow`, `Spec.row` | 72 lines more, 1 less |
| `Lower.lean` | Columns, the facts about lengths, the rule for `a[i].x` | 122 more, 8 less |
| `LowerSpec.lean` | Four cases in three theorems are missing. The one about equality also needs that columns are equally long, for every value on the way | Compiled to see what breaks |
| `LowerExp.lean` | Six theorems break. The largest cases are reading an element, and leaving out columns | Compiled to see what breaks |
| `LowerRun.lean`, `LowerCall.lean`, `LowerSound.lean`, `Link.lean`, `Serve.lean` | Stores, the added facts at calls, loops and returns | Not tried |
| `Main.lean` | The reader of trees, and `serve` | Small |
| `source.rs`, `tree.rs`, `types.rs`, `interp.rs`, `gen.rs`, `sample.rs`, `mutate.rs`, `report.rs`, `native.rs` | The same language in Rust. `interp.rs` and `tree.rs` separately | A few hundred lines |
| SOURCE.md, LANGUAGE_SPEC.md, SOUNDNESS.md, KNOWN_LIMITATIONS.md, a decision record | | |

For comparison: enums took 635 new lines in the Lean files of the source and its lowering, and `&mut` to elements 771. I expect this to be of that size, or somewhat more.

**Two choices in the definitions**

- **A new kind of array, or one kind for both?** `Ty.arr` and `Val.arr` could hold elements of any flat type. That is nicer to read, but it changes each line that is about arrays today, and all proofs about them. The prototype has a second kind, `rows`, next to `arr`. It
  costs some repetition, as `len` has two cases. In return, no existing line of the definitions means something else.
- **Why `Elem`, and not `List Val` inside of `Val`?** Because Lean 4.37.1 then neither derives `DecidableEq` for `Val` nor accepts `induction` on it, which many proofs here use. `Elem` has only integers and pairs, so an array inside of an element can't even be written.

### Done when

- `tools/test.py`, `formal/audit.sh` and `formal/audit_test.sh` pass.
- The trees and numbers of obligations of every program in the repository are the same as before: 557 for the examples, 1,345 for the engine, 15,317 for the lexer and the parser.
- `gen.rs` makes programs with arrays of structs, for the comparison of the two interpreters with Lean and with native code.
- Each error in the table above has a test, and each new rule a true case and a similar false one. Among them: a program that would be right if a store to one field changed another, and two arrays that differ in the last field only.
- 10 to 30 planted mistakes in the lowering and the front end are noticed. Some must be about lengths: a fact left out, a wrong column, a store with the index of another one, and **a wrong fact in the `requires` of a function that nobody calls**, which only the proof can notice.
- The matching engine is changed to `[Order]` and `[Trade]`, passes its test against the second engine, and `unique.troth` still shows that its contract allows only one result.
- An agent that didn't write it has tried to break it.

## Alternatives

| | Columns in the lowering | Columns made by the front end | Rows in core |
|---|---|---|---|
| What changes in Lean | Source, lowering, and its proof | Nothing | Everything about arrays: about 230 lines below the lowering mention them, in definitions, rules of the checker and proofs |
| Who says what `[Order]` means | `Source.lean` | `tree.rs`, which isn't proved | `Source.lean` |
| Equal lengths | Facts that are added. Proved in the program, or for `requires` by the proof about the lowering | The same, but the tree shows them as if the program had written them | Nothing to say |
| Obligations | Grow with the number of fields | The same | One for each read or store |
| A store to one field | Other columns untouched | The same | A step in the proof for each later read of another field |
| `permutation` | Needs a change to core | The same | Comes with it |
| Certificates and the search | As today | As today | New rules for both |

- **Columns made by the front end** would be the cheapest. Two things speak against it, as for [`&mut`](MUTABLE_REFERENCES.md#candidates): a program should have one meaning, in `Source.lean`, and a mistake in the translation would be found only by tests.
- **Rows in core** would be the cleanest to look at, and the most expensive. It changes the part that everything else rests on, for a gain that we couldn't measure in the engine. It can still come later: what a program means wouldn't change, only how it is lowered.
- **One array with all fields one after the other**, `a[3 * i + 1]`: all fields get the same range, and every index in a contract has a factor, which our search handles worst. Not tried.
- **Nothing.** Possible. The engine and the parser exist without it, and both are verified. Then the price is the one above: contracts that can forget a field, and functions with six parameters for one node.

**What others do.** Blood has ordinary vectors of structs, and `@derive(std.SoA)` for one vector per field (`std/soa.blood` at `05e0a6f`). There the columns can get different lengths, so its `len` is the smallest one, and its other functions check each column. Here equal lengths would be
proved. In Rattle I looked only at the guide, and found nothing on this. A web search found no machine-checked proof of exactly this translation. That is one search, and no claim that there is none.

## The part of the engine about the book

[matching.troth](../../examples/loops/matching.troth) is the whole program. When this was written, nothing could check it. [columns.troth](../../research/models/arrays_of_structs/columns.troth) is the same program lowered by hand, and verifies. For example,

```troth
    insert_at(&mut s.key, n, p, key);
    insert_at(&mut s.id, n, p, id);
    insert_at(&mut s.qty, n, p, qty);
```

becomes `insert_at(&mut s.orders, n, p, x);`, and this contract

```troth
spec fn has_new(new: Side, before: Side, p: u64, key: i64, id: i64, qty: i64) -> bool {
    new.len == before.len + 1 && p < new.len && new.key[p] == key && new.id[p] == id && new.qty[p] == qty
        && (forall k in 0..p: new.key[k] == before.key[k] && new.id[k] == before.id[k] && new.qty[k] == before.qty[k])
        && (forall k in p + 1..new.len:
            new.key[k] == before.key[k - 1] && new.id[k] == before.id[k - 1] && new.qty[k] == before.qty[k - 1])
}
```

becomes

```troth
spec fn has_new(new: Side, before: Side, p: u64, order: Order) -> bool {
    new.len == before.len + 1 && p < new.len && new.orders[p] == order
        && (forall k in 0..p: new.orders[k] == before.orders[k])
        && (forall k in p + 1..new.len: new.orders[k] == before.orders[k - 1])
}
```

One contract is not the same. `taken` says today that the columns `key` and `id` don't change at all, also behind the last order. An array of structs has no name for a column, so the new one speaks only of the orders that are there. Whether it still allows only one result, as `unique.troth` shows for today's, wasn't tried.

## What was read

| Source | Read | Used for |
|---|---|---|
| `mehta2003pointer` | Abstract, §1 to §4, start of §5 | One function for each field |
| Blood, `std/soa.blood` | The description at the top | Columns with different lengths |
| Rattle, `docs/GUIDE.md` | Searched for arrays, not read | Nothing found |

## What came out differently

Step 1 was built on the same day. What the text above got wrong or left open:

- **The prototype was unsound.** It decided from the core code which columns `(..).0` may leave out, and there `(a[i], b[i]).0` looks like a part of one element. With a shorter `b`, the program lost a bounds check. No test or run had shown it, and its author found it while planning the proof. The
  lowering looks at the source now, and `Exp.code_run` proves that nothing is lost. This was never in a released version.
- **It took more proof than expected**: about 1,800 new lines in `formal/`, where I expected about 800. The largest parts are that all parts of an element have the same fault, and that columns are equally long in every value that a contract speaks about.
- **`trothck` refuses more trees**, which the compiler never prints: a store to a part of an element without an integer, a fill whose element has another type than the array, and a comparison of arrays of different structs. Without that, the lowering would have been wrong for them.
- **Lengths are found further than the measurements above say.** The `prove` is after every `if`, also the nested ones of an `else if` chain. With that, all lengths are found for 24 chains of five branches (5.3 s), and not for 32. There, four plain arrays instead of one array of structs fail too,
  and a function that is split in two verifies. A `prove` about the length doesn't help then, so the message says to split the function up. The function's own claim that the length stays is found for 8 chains, and not for 12 without a `prove`, as above ([chains.py](../../research/models/arrays_of_structs/chains.py)).
- **A new array in a branch didn't verify at first.** The lowering claimed equal lengths after a branch also for variables that exist only inside of it, and that can't be proved. The [reviewer](../../research/reviews/arrays_of_structs/README.md) found it with the
  first `match` on an enum with an array of structs in it. All programs that I had measured declare their arrays before the branches.
- **The engine** has 1,332 obligations, 13 fewer than before and 20 more than when it was lowered by hand. It verified at the first try, without a lemma or a `prove`. The proof that its contract allows only one result does too, so what `taken` no longer says about places behind the last order can't be seen.
- **Names.** Messages show core's arrays as `a[].x`, which isn't syntax of the language, and an element of one as `a[i].x`.

Steps 2 and 3, on the same day:

- **`&mut a[i].x` needed less than whole elements would have.** Copying the whole element to variables and back would lose a change if two fields of one element are arguments of the same call. Copying only the columns of the part avoids that.
- **A `match` on an element** reads the tag, and then the fields of a variant. Each is a read that can fault. The lowering now puts everything that is read from an array in variables before the `match` (`Exp.faults`), so the proof about `match` didn't have to change.
- **`permutation` changed one definition, four rules and the search.** Certificates and trees of programs without arrays of structs are the same as before. In core, a table can have columns of different lengths, which no run has. The rule for a swap has to ask for both rows in every column because of that.
- **Not everything about enums is found.** That all elements of two arrays are equal isn't enough to prove that the arrays are, because core doesn't know that the columns of the other variants are 0 ([limitations](../../KNOWN_LIMITATIONS.md)).
