# Mutable references

Status: a proposal, 2026-12-28. Both stages are implemented
([decision 12](../decisions/0012-mutable-parameters.md) and [decision 14](../decisions/0014-elements-as-mutable-arguments.md) say where
they differ). The implementation of stage 1 has been [reviewed](../../research/reviews/mut/README.md) by an AI agent that didn't write it. No one but the author has reviewed this and its model.
Keys such as `racordon2022mvs` refer to [REFERENCES.bib](../../research/REFERENCES.bib). [What was read](#what-was-read)
says how much of each source was opened.

## Recommendation

**Add `&mut` as a way to pass a parameter, not as a type. Define it as copy in, copy out. Reject a call whose `&mut`
places overlap.**

```troth
fn deposit(balance: &mut i64, amount: i64)
    requires { 0 <= amount, balance + amount <= 1000000 }
    ensures { final(balance) == old(balance) + amount }
{ balance = balance + amount; }

deposit(&mut book.from.balance, 50);
```

- A borrow lasts for exactly one call. It can't be stored or returned, so there are no lifetimes.
- Calling `f(&mut p)` means: evaluate the other arguments, copy `p` in, run `f`, copy the final value back to `p`.
- Two places overlap if one path is a prefix of the other. `s.a` and `s.b` are fine together, `s` and `s.a` aren't.
- Native code may later pass a pointer. That needs a theorem that nobody can tell the difference. Until it is
  proved for `Source.lean`, native code has to copy.

**Why this one.**

1. **Core already has it.** A core call assigns a list of results to a list of variables, and the core type checker
   already demands that these variables are distinct (`retsFit` in `Typing.lean`). So `&mut` results are more
   results, and the overlap check exists and is part of the proved checker. Core, obligations, certificates and search don't change.
2. **It is small.** I changed copies of `Source.lean` and `Lower.lean` this way: 38 lines added and 21 removed. They
   compile. On one program with an early return and two fields as places, two inputs gave the same result in source
   and core, and an overlapping call was refused. The proofs weren't adapted, and the copies aren't in this branch.
3. **It is provable.** In a small model ([MutRef.lean](../../research/models/MutRef.lean)), by reference and by value are
   proved equal, with recursion, reborrowing, faults and array elements. Without the check, they differ.
4. **Today's prover handles the results.** Four examples below, written out by hand as value in, value out, verify now.

**What it gives up:** functions that return a reference, structs that hold one, and changing the payload of an enum in place.
As arrays held only integers and booleans when this was written, a returned reference could reach only one number or a field.

**What would change my mind:**

- The matching engine, or another real program, needs a stored or returned borrow and becomes much worse with an index
  or a second call instead. This can only be judged once arrays can hold structs.
- The theorem for the real `Source.lean` needs changes to core, or far more than the model's size suggests.
- A native back end removes the copies by itself, by finding values that are used only once. Then the by-reference theorem isn't needed.
- Contracts of functions on large structs become mostly "the rest is unchanged". Then something like `modifies` is
  needed, but as shorthand for a clause.

## Candidates

- **A. Second-class `&mut` parameters.** As above. Swift, Hylo and Ada's `in out` are of this kind.
- **A0. The same, only in the front end.** `tree.rs` turns `&mut` into a tuple result and an assignment. No Lean change at all.
- **B. First-class borrows, translated to functions.** As in Aeneas: a function that returns a borrow also gets a
  backward function, which says what the lender gets back.
- **C. First-class borrows with prophecies.** As in RustHorn, Creusot and now Verus: a borrow is a pair of the
  current value and the value at its end, which is not known yet.
- **D. A heap with frames or permissions.** As in Dafny (`modifies`), Low\*, Steel and Viper.

| | A | A0 | B | C | D |
|---|---|---|---|---|---|
| **Can express** | Mutation through calls, reborrowing | Same as A | Also returned and stored borrows, with limits on nesting | Same as B, and nested ones | Also shared mutable data |
| **Trusted definitions** | About 20 lines in `Source.lean` | None in Lean. The meaning of a borrow is in trusted Rust | Loans in values, regions in signatures, rules for ending a borrow | A meaning for values from the future in contracts, which `Source.lean` can't evaluate when they are created | A heap, addresses, allocation |
| **Proof effort here** | Lowering: few cases change. By reference: one new file | None now. For native code, all of A | A new semantics and a new translation proof | A semantics or logic with prophecies. RustHornBelt took two people about six months on top of RustBelt | A new core and a new program logic |
| **Obligations and search** | As for a call today | Same as A | Backward functions become terms in formulas | One more unknown per borrow, and facts about when it is settled | Disjointness facts and quantified frame conditions, which our search is weak at |
| **Native code** | Pointer, after one theorem | A pass has to find the pattern again, or copy | Pointer, after a theorem like that of `ho2024borrowcheck` | Pointer, after a theorem like RustHornBelt's | Pointer directly |

**A over A0.** A0 is tempting and sound for what it states. But CLAUDE.md says that a program has one meaning, in
`Source.lean`, and the roadmap wants the translation proved. With A0, forgetting to copy out on one `return` path is
a front end bug that no theorem notices, and the tree no longer says what was borrowed, which native code needs.

**A over B and C.** B and C pay for returned borrows. B's 2022 version has no nested borrows in signatures. In C, a contract such as Verus's `*final(pair) == (*final(ret), old(pair).1)` has to relate
two unknown values. A doesn't block either: its calls are their simplest case.

**A over D.** Without shared data, D asks for proofs of disjointness that A gets from the shape of the places.

## The questions, one by one

| Question | Answer |
|---|---|
| Ownership | Every variable owns its value, as today. No ownership types. Moves, to avoid copies in `let b = a`, are a separate optimisation |
| Exclusive access | For the time of the call, only the callee can name the place: it can't see the caller's variables, and there are no globals or closures. Each of these would need a new rule |
| Aliasing | The `&mut` places of one call are pairwise apart. By-value arguments may mention them, because they are evaluated before |
| Lifetimes | One call. Nothing to infer or write |
| Reborrowing | `g(&mut x)` or `g(&mut x.f)` where `x` is a `&mut` parameter. No special rule |
| Frames | What isn't under a `&mut` place can't change. Each scalar and array is its own core variable, so this costs no obligation. Inside a place, the contract must say what stays the same |
| Modular verification | The caller sees only `requires` and `ensures`, as today |
| Structs and tuples | Field paths are places. Troth can't assign to tuple components yet, so `&mut t.0` waits for that |
| Enum payloads | Not places, because which one exists depends on the tag. `match`, change a copy, build the variant again. The callee can take the whole enum as `&mut` |
| `a[i]` and `a[j]` | Stage 2. A check at run time that `i != j`, which the verifier must prove, like an `assert`. Slices would need a check that ranges don't meet, and an array update in core that takes a range |
| Invariants | Only `requires` and `ensures` clauses such as `valid(r)`. They may be broken inside the callee: nobody can look at the place until it returns |
| `old` and final values | `old(x)` on entry, `final(x)` on return. In `invariant` and `prove`, `x` is the current value |
| Termination | Unchanged. A function's measure uses `old(x)`. Fuel is used at the same places in both semantics |
| Faults halfway | A fault ends the program and carries no variables, so nobody sees a half-changed place. See [faults](#faults) |
| Recursion | Works in the model and in an example |
| Returning references | No. It needs lifetimes, or B or C. Lost: `get_mut`, iterators that change elements, walking down a tree in place. Hylo's subscripts, which lend a place to the caller's code and then resume, would be the next thing to study |
| Native code | See [by reference](#by-reference) |

## 1. Syntax

```
param ::= "mut"? NAME ":" type | NAME ":" "&mut" type
arg   ::= expr | "&mut" NAME ("." NAME)*          stage 2: ("[" expr "]")? at the end
```

`&` is a new token and `final` a new keyword. In the body, the parameter is an ordinary variable that can be assigned: `x = 1`, not `*x = 1`. `*x` gets an
error that says so. `&mut` at the call is required, so that a reader sees what may change.

`ensures` must say `old(x)` or `final(x)`. A bare `x` is an error, like for a `mut` parameter today. Verus had a
bare form for the updated value and removed it, and now requires `old(x)` (`web_verusguide`). `requires` uses a bare `x`, as it does now.

## 2. Static rules

1. `&mut` stands only before the type of a parameter of a `fn`, and before an argument for such a parameter. Not in
   `let`, fields, results or `spec fn`. `main` can't have such a parameter.
2. An argument for a `&mut T` parameter is `&mut p`. `p` starts at a `let mut` variable, a `mut` parameter or a `&mut` parameter, and has
   exactly the type `T`. A wider integer type isn't allowed, since the callee could write a value that doesn't fit.
3. The `&mut` places of a call are pairwise apart ([section 6](#6-overlapping-places)).
4. Such a call may stand where a call may stand today: not in a loop condition or on the right of `&&` and `||`.
5. Error codes: `mut-overlap`, `mut-place`, `mut-missing`, `mut-type`, `mut-position`, `bare-final`.

## 3. Operational semantics

By-value parameters come first in the tree and `&mut` ones last. The front end reorders them. That has no effect, as
reading a place does nothing else. The changes to `Source.lean`:

```lean
inductive Exp
  /-- The value of `a` is the tuple of the by-value arguments, and `ps` that of the `&mut` places. -/
  | call (f : Nat) (a : Exp) (ps : Place)          -- was: call (f : Nat) (a : Exp)

structure Fn
  /-- The by-value ones, and then the `&mut` ones. -/
  params : List Ty
  /-- How many of them are `&mut`. -/
  muts : Nat                                       -- new

inductive Out | ret (v : Val) (env : Env)  ...     -- was: ret (v : Val)
inductive End | done (v : Val) (outs : List Val)   -- was: done (v : Val)

-- in Exp.run
  | .ret _ a, env => (a.run call n env).andThen fun v env => .ret v env
  | .call f a ps, env => (a.run call n env).andThen fun v env =>
    match call f (v.comps ++ (ps.read env).comps) with
    | .done w outs => .ok w (ps.write env (tuple outs))
    | .fault f => .fault f
    | .timeout => .timeout

/-- The current values of the `&mut` parameters. -/
def Fn.finals (f : Fn) (env : Env) : List Val := (env.take f.params.length).drop (f.params.length - f.muts)

-- in runFn
      | .ok v env | .ret v env => .done v (fd.finals env)

/-- `var x` is the final value of a `&mut` parameter, and `old x` the value on entry. -/
def Fn.post (f : Fn) (args : List Val) (v : Val) (outs : List Val) : Prop :=
  f.ens.holds { vars := args.take (args.length - f.muts) ++ outs, old := args, result := v }
```

`Place` with `read`, `write` and `pair` exists already. Points that this settles:

- **Order.** By-value arguments first, from left to right. Then the places are read. So `f(&mut a, a.len())` and
  `f(&mut x, g(&mut x))` are fine: the borrow of the outer call starts when its arguments are values. Swift has the same
  rule: write access "starts after all of the non-in-out parameters have been evaluated" (`web_swiftbook`).
- **Early return.** `ret` must carry the variables, or the final values would be lost. The returned expression is
  evaluated first, so its own effects count.
- **`x = f(&mut x)`** copies out first and then assigns the result. The copied-out value is lost, but the meaning is
  clear. SPARK forbids this because Ada leaves the order open (`web_sparkrm`, 6.4.2).
- **Fuel** is used by calls and loops, as today. `runFn_mono` should keep its statement.

### Faults

`fault` carries no variables, so the change can't be seen. This isn't true in every language. In Ada, copying back
happens "after normal completion" (`web_adarm`, 6.4.1), so with an exception the caller can see whether a parameter was passed by copy or by reference.
**If Troth ever gets faults that can be caught, cleanup code, or threads that outlive a fault, the equality below becomes
false.** An error returned as a value is fine, since that is a normal return and copies out.

## 4. Typing

`Γ` gives each variable a type and says whether it can be assigned. A place judgment is new.

```
x : T in Γ, assignable        Γ ⊢ p place S    S has a field g : T
----------------------        ------------------------------------
     Γ ⊢ x place T                      Γ ⊢ p.g place T

f : (T₁ … Tₖ, &mut U₁ … &mut Uₘ) → R      Γ ⊢ eᵢ : Tᵢ      Γ ⊢ pⱼ place Uⱼ      pᵢ # pⱼ for i ≠ j
---------------------------------------------------------------------------------------------------
                          Γ ⊢ f(e₁ … eₖ, &mut p₁ … &mut pₘ) : R
```

In the body of `f`, each `x : &mut U` is in `Γ` as an assignable `x : U`. There is no judgment for lifetimes. The front
end checks this for good messages. What counts is the check in Lean: `Exp.lower` checks shapes and distinct variables, and the core type checker the ranges.

## 5. Lowering and the rule for calls

A place is a list of core variables. A call passes their values and gets them back as extra results:

```lean
    | .call f a ps => do
      let fd ← C.P[f]?
      let (s, es, ta, m) ← operand C a (a.lower C l) m
      let (ys, tp) ← ps.slots C
      if ta.like (tupleTy fd.vals) && tp.like (tupleTy fd.refs) && fd.ret.like t && distinct (xs ++ ys) then
        some (s.then (.call l (xs ++ ys) f (es ++ ys.map .var)), m)
      else none
```

`ret` appends the core variables of the `&mut` parameters to its values, and so does the end of the body. `Fn.lower`
gives the function that many more results, and `ens` sees them as `var x`. The parameters stay untouched, and `old x` reads them, as today.

The rule that this gives, with `v` for the by-value arguments and `u` for the places:

```
   to prove:   req_f(v, u)       and the measure decreases, if there is one
   then        u' and r are new and have the types of f's results
   assume      ens_f(v, old := u, final := u', result := r)
   go on with  p := u', and everything else as it was
```

This is `SymExec`'s rule for `call` as it stands. A call adds no obligation because of `&mut`.

Measured with the values written out by hand, using `troth prove` built from commit `558b6c4` (the files aren't in this branch):

| Example | Obligations | Result |
|---|---|---|
| E1 `swap_at`, called twice | 16 | verified |
| E2 two fields of a struct, with a call inside a call | 18 | verified |
| E3 recursion with a reborrow and a measure | 6 | verified |
| E4 `swap(&mut a[i], &mut a[j])` with `i != j` required | 11 | verified |
| E4 without that `requires` | 11 | the check `i != j` isn't proved, and a sample run with `i == j` faults |

## 6. Overlapping places

A **path** is a variable followed by selectors. A selector is a field, or in stage 2 the *value* of an index.

- `p` and `q` **overlap** if one is a prefix of the other. Equal paths overlap.
- `p # q`, **apart**, means that they don't: they start at different variables, or at the first selector where they
  differ, both have one.

| Places | |
|---|---|
| `x`, `y` | apart |
| `s.a`, `s.b` and `s.a.x`, `s.b.x` | apart |
| `s`, `s.a` | overlap |
| `s.a`, `s.a` | overlap |
| `a[1]`, `a[2]` | apart |
| `a[i]`, `a[j]` | apart if `i != j` when the call happens |
| `a`, `a[i]` | overlap |

In stage 1, paths have only fields, so the check is exact and needs no proof. In Lean it is `distinct` on the core
variables. The one difference is a place without any core variables, for which nothing can go wrong.

**Stage 2.** An index is evaluated once, in textual order with the by-value arguments, and kept. When all arguments are
evaluated, three things happen before the call, in this order:

1. Every element has to be inside of its array, as it is now. Otherwise the fault is `bounds`.
2. Any two elements with the same array need different indices. Otherwise the fault is `assert`.
3. The places are read, and the function is entered, so its `requires` comes after both.

*Where does `i != j` fail?* In `Exp.run`, as part of what a call means. `source_run` says that source and core end with the same
fault, so the lowering prints an `assert` that does the same, and can't leave it out. If the front end added it to the tree, `trothck`
couldn't tell when it is missing.

*Who refuses overlaps?* `apart` in `Source.lean`, a function of the places alone. Two elements pass it if they have the same path
to their array. A call with other overlaps is `stuck`, and `Exp.lower` gives nothing for it. An element's index is in a variable, which
may not be a place of the same call either, since storing the element after the call reads it again.

The tree has a place for an element whose index is a variable. The lowering reads the element to a temporary, calls, and
stores it back. The store can't fault, because the callee can't reach the array. SPARK compares the
values of literal indices (3.10), and so does the front end, with `mut-overlap`. Swift found swapping two elements to be a problem and added
`swapAt` (`web_swift0176`). For Troth too, `swap_at(&mut a, i, j)` is
the normal form if `i == j` can happen, as in selection sort. [Decision 14](../decisions/0014-elements-as-mutable-arguments.md) says what was built.

## 7. Theorems

**For stage 1**, in `formal/`:

1. `source_run`: every source run has the same outcome in core, now with final values.
2. `source_sound` with `.done v outs => v.hasTy f.ret ∧ argsFit outs f.refs ∧ f.post args v outs`, and `source_total` the same way.
3. `runFn_mono`, unchanged.

### By reference

**Before native code passes pointers**, in a new file `formal/Troth/Ref.lean`:

4. **By-reference execution equals by-value execution.** `runRef` runs the same tree on a store, where a `&mut` parameter is an address:

   ```lean
   theorem runRef_eq (h : S.lower = some P) (ok : P.ok = true) (hf : S[i]? = some f) (ha : argsFit args f.params) (n) :
       runRef S n i args = runFn S n i args
   ```

   It needs the types. `Val.fst` of an integer is `unit`, and writing it back makes a pair, so without types a callee that
   does nothing could change its caller's variable by value but not by reference.

The theorem has to cover, or native code has to avoid:

| Danger | What to do |
|---|---|
| Two `&mut` places overlap | Rejected. The theorem uses it |
| A place is read too early | The semantics reads it after all arguments |
| A by-value array or struct is passed as a pointer to save a copy, and overlaps a `&mut` place: `f(&mut a, a)` | Pass a pointer only if the callee doesn't write the parameter and it is apart from every `&mut` place of the call. Otherwise copy |
| The result is written straight into its destination: `x = f(&mut x)` | Use a temporary unless the destination is apart from all places |
| Order of the copies out | Irrelevant, as writes to places that are apart commute |
| A fault | See above. With output or other effects, the outputs before the fault must be equal too |
| `x = [0; 9]` for `x: &mut [i64]` changes the length | Pass the address of pointer and length, or forbid it. See the open questions |
| Out of memory or stack | Outside every theorem, as today. By reference needs less |
| The optimiser is told that pointers don't alias | Only on the strength of this theorem |

**Prior art.** Jasmin has this shape. Its arrays are values in the source, and a pass turns
some into pointers. The checker `check_all_disj` demands that a writable pointer argument is disjoint from all
others, while read-only ones may overlap. The theorem `it_alloc_progP` relates the two semantics, and its comment says that a call doesn't change the stack region
"except for the regions pointed to by the writable [reg ptr]s given as arguments" (`repo_jasmin`; I read the statement, not the proof).
Swiftlet has a similar language and a pen-and-paper proof of type soundness for its by-reference semantics (`racordon2022mvs`).
Neither is a contract language with a checker like ours, but nothing here is a new idea.

### What the model proves

[`MutRef.lean`](../../research/models/MutRef.lean) has integers, nodes (pairs, structs, arrays), assignment, `if`, loops, `assert`,
and calls with a result and `&mut` places, whose paths may contain computed indices. `runV` copies. `runR` has one memory, in which a `&mut`
parameter is an address and a write to it is a write to the caller's data. With `check`, a call with overlapping places stops with `alias`.

```lean
theorem agree (c : Bool) (P : List Fn) : ∀ (n : Nat) (s : Stmt) {ρ : List Path} {M : Val} {vs : List Val}, Frame ρ M vs →
    match runV true P n s (.node vs) with
    | .ok E => ∃ us, E = .node us ∧ us.length = vs.length ∧ runR c P n s ρ M = .ok (writes M ρ us)
    | .error e => (e = .alias ∧ c = false) ∨ runR c P n s ρ M = .error e
```

`Frame ρ M vs` says that in memory `M` the variables have the addresses `ρ`, which are pairwise apart, and the values
`vs`. So if by value ends well, by reference ends well too, the memory is the old one with the final values written
to these addresses, and nothing else has changed. Any other fault, and running out of fuel, is the same in both.

```lean
theorem same_outcome (c : Bool) (P : List Fn) (n : Nat) (s : Stmt) (vs : List Val)
    (h : runV true P n s (.node vs) ≠ .error .alias) :
    runR c P n s (fresh 0 vs.length) (.node vs) = runV true P n s (.node vs)

theorem static_same (P : List Fn) (hP : ∀ fd ∈ P, fd.body.static = true) (n : Nat) (s : Stmt) (vs : List Val)
    (hs : s.static = true) : runR false P n s (fresh 0 vs.length) (.node vs) = runV false P n s (.node vs)
```

The proposed `Source.lean` has no check inside a call. That is `runV false`, plain copy in and copy out. This connects the two:

```lean
theorem unchecked (P : List Fn) : ∀ (n : Nat) (s : Stmt) (E : Val),
    NoAlias (runV true P n s E) → runV false P n s E = runV true P n s E
```

`NoAlias r` says that `r` isn't the error `alias`. So `same_outcome` and `unchecked` are stage 2: if it is proved that no call stops with
`alias`, by reference equals plain by value, and neither needs the check. `static_same` is stage 1: places that differ in a
field or a literal index never need it.

```lean
/-- **Overlapping places.** `v = 0; bump(&mut v, &mut v)` leaves 1 in `v` by value and 2 by reference. -/
theorem overlap_differs :
    runV false [bump] 9 (callOn 0 [] (.var 0) (.var 0)) (.node [.int 0, .int 0]) = .ok (.node [.int 1, .int 0]) ∧
    runR false [bump] 9 (callOn 0 [] (.var 0) (.var 0)) (fresh 0 2) (.node [.int 0, .int 0]) = .ok (.node [.int 2, .int 0])
```

`overlap_faults` shows an `assert` that holds by value and fails by reference. So a proof about values says nothing about
pointers if places overlap. All six theorems use only `propext`, `Classical.choice` and `Quot.sound`.

**Not in the model:** effects inside argument expressions, so it says nothing about the order rule in section 3; early `return`; enums; types and ranges;
by-value arguments passed as pointers; a result written straight to its destination; and
machine memory. An address is a path into a tree, not a number.

## 8. Effort

Guesses. The measure is the commit that added enums and `match` (`4dadc57`): 643 lines added and 183 removed in `formal/`.

| File | Change | Lines, roughly |
|---|---|---|
| `formal/Troth/Source.lean`, `Lower.lean` | As above. Tried out in a copy | 60 |
| `formal/Troth/LowerRun.lean` | `Sim` and `CallOk` with final values | 40–80 |
| `formal/Troth/LowerSound.lean` | The cases `call` and `ret`, `Fn.lower_run`, `Fn.post_core`, the three theorems | 150–300 |
| `formal/Troth/LowerExp.lean`, `LowerSpec.lean`, `Fuel.lean` | Patterns, one more scope | 10–40 |
| `formal/Main.lean`, `Statements.lean` | Reader, new statements | 30 |
| `formal/Troth/{Syntax,Semantics,Typing,Hoare,Total,VCGen,SymExec,Check,Erasure}.lean` | None expected | 0 |
| `crates/core/src/source.rs` | Printing | 15 |
| `crates/troth/src/`: `lexer`, `ast`, `parser`, `types` | Tokens, parameter mode, places, overlap | 200–300 |
| `crates/troth/src/tree.rs`, `interp.rs` | Written separately. `interp` could pass real references, which would test the equality | 150–250 |
| `crates/troth/src/`: `gen`, `sample`, `mutate`, `report` | Random calls with places, printing final values, a mutant that swaps places | 150–250 |
| `crates/prover` | None | 0 |
| `tests/`, `SOURCE.md`, `LANGUAGE_SPEC.md`, `SOUNDNESS.md`, a decision record | About 25 rejected programs, some runs | 300 |
| Later: `formal/Troth/Ref.lean` | Theorem 4. The model has about 1,200 lines, of which 250 are about the check | 1,000–2,000 |

**Order:** stage 1 up to the theorems 1–3; then stage 2; theorem 4 together with native code, not before.

## 9. Known limitations

- No returned or stored references, no slices, no payloads of enums, and no elements of arrays of structs, which didn't exist when this was written.
- `final(r)` for a large struct needs a clause for every field that stays the same. Pass the smaller place instead.
- The same for arrays: a callee that changes `a[i]` must say `forall k in 0..a.len(): k != i ==> final(a)[k] == old(a)[k]`.
- A caller that wants to mention a value from before a call has to copy it to a variable first. That copy costs time at run
  time, even if only a `prove` uses it. A `ghost let` would solve this.
- Until native code passes pointers, `&mut` saves no copies.
- A `&mut` parameter counts three times towards the limit on the parts of a function's variables: entry, body and result.
- `if c { f(&mut x) } else { f(&mut y) }` can't be written as a choice of place.
- The theorems speak about the tree. That `&mut` in the text becomes the right place in the tree is tested, not proved.

## 10. Examples

E1 to E4 were verified in the written-out form. The others weren't run.

**Accepted**

```troth
// E1. The usual way to swap. `i == j` is allowed.
fn swap_at(a: &mut [i64], i: u64, j: u64)
    requires { i < a.len(), j < a.len() }
    ensures {
        final(a).len() == old(a).len(),
        final(a)[i] == old(a)[j], final(a)[j] == old(a)[i],
        forall k in 0..old(a).len(): k != i && k != j ==> final(a)[k] == old(a)[k],
        permutation(final(a), old(a)),
    }
{ let t = a[i]; a[i] = a[j]; a[j] = t; }

// E2. Two fields of one struct are apart. `k.fee` stays the same without a clause in `move_all`.
let moved = move_all(&mut k.from.balance, &mut k.to.balance);

// E3. Recursion. `n` is borrowed again for the inner call. The measure is about the entry value.
fn drain(n: &mut u64, out: &mut u64)
    requires { n + out <= 1000 }
    ensures { final(n) == 0, final(out) == old(n) + old(out) }
    decreases old(n)
{ if n > 0 { n = n - 1; out = out + 1; drain(&mut n, &mut out); } }

// E4. Stage 2. Accepted because `requires { i != j }` proves the check.
swap(&mut a[i], &mut a[j]);

// E5. The argument is a value before the borrow starts.
fill_up_to(&mut a, a.len());

// E6. The inner call is over before the outer one borrows `x`.
add(&mut x, twice(&mut x));

// E7. Early return. The caller still gets `x + 1`.
fn next(x: &mut i64) -> bool requires { x < 100 } ensures { final(x) == old(x) + 1 }
{ x = x + 1; if x > 9 { return true; } false }

// E8. A payload, by building the variant again.
match o { Order::Limit(price, size) => { let mut s = size; reduce(&mut s); o = Order::Limit(price, s); } _ => {} }

// E9. A fault halfway. Nobody sees the changed `x`, because the program ends. `prove` rejects it for the division.
fn half(x: &mut i64, d: i64) { x = 0; assert 10 / d > 0; }
```

**Rejected**

```troth
f(&mut v, &mut v);              // R1.  mut-overlap: by value and by reference would differ
f(&mut s, &mut s.a);            // R2.  mut-overlap: `s` is a prefix of `s.a`
f(&mut a, &mut a[0]);           // R3.  mut-overlap, for every index (stage 2)
swap(&mut a[1], &mut a[1]);     // R4.  mut-overlap: equal literals (stage 2)
let y = 1; f(&mut y);           // R5.  mut-place: `y` isn't `mut`
f(&mut (x + 1));                // R6.  mut-place: not a place. There would be nowhere to copy to
f(x);                           // R7.  mut-missing: the reader must see that `x` may change
let r = &mut x;                 // R8.  mut-position: a stored borrow would need a lifetime
fn pick(x: &mut i64) -> &mut i64 { x }   // R9.  mut-position: a returned one too
struct Cursor { at: &mut u64 }  // R10. mut-position
let mut b: u8 = 0; g(&mut b);   // R11. mut-type, if `g` takes `&mut u64`: it could write 300
fn inc(x: &mut i64) ensures { x > 0 } { .. }   // R12. bare-final: entry or return?
match o { Order::Limit(p, s) => { reduce(&mut s); } .. }   // R13. mut-place: `s` is a copy that isn't `mut`
while next(&mut x) { .. }       // R14. as today: no calls in a loop condition
swap(&mut a[i], &mut a[j]);     // R15. runs, but `prove` fails without `i != j` (stage 2)
```

## Open questions

1. **`final(x)` or a bare `x` in `ensures`?** I propose `final(x)`. Dafny and SPARK users know the bare form, and it is shorter.
2. **May a callee replace a whole `&mut [T]`, and so change its length?** I propose yes: values allow it, and native code passes the address
   of pointer and length. Forbidding it would make `final(a).len() == old(a).len()` free, which is a common clause.
3. **A or A0 first?** A0 would give the syntax sooner, with the meaning in trusted Rust until A is done. I propose A at once.
4. **Is theorem 4 a condition for `&mut` in the language, or only for native code?** The rule in
   [decision 4](../decisions/0004-values-first.md) can be read either way. I propose only for native code: until then a borrow *is* the copy, and nothing can differ.
5. **`f(&mut a, a)` with a large array:** a silent copy, or an error? I propose the copy, and a note from the native back end. Hylo rejects it.

## What was read

"Opened" is a PDF, page or source file that I fetched and searched. Only what is listed was read.

| Source | Read | Used for |
|---|---|---|
| `racordon2022mvs` (Swiftlet, Hylo's background) | Abstract, start of §3 on `inout`, the rules for calls in §4, §5.3, comparison with Rust in §8, Lemma A.1 | Design A, overlap by paths |
| `repo_jasmin` | `check_all_disj` and the call part of `stack_alloc.v`; statement and comment of `it_alloc_progP`; pages on arrays and on passes | Theorem 4 |
| `web_swiftbook`, `web_swift0176` | Memory Safety, In-Out Parameters; excerpts of SE-0176 | Order, copy in and copy out, `swapAt` |
| `web_adarm` | 6.2, 6.4.1 | By copy or by reference left open; exceptions |
| `web_sparkrm` | Definitions of path and overlap in 3.10; 6.4.2 | Overlap, `x = f(&mut x)` |
| `web_verusguide` | "Mutable references", most of it | `final`, returned borrows |
| `web_rustref`, `web_rustcdev` | Aliasing part of "Behavior considered undefined"; "Two-phase borrows", first half | `vec.push(vec.len())`, exclusivity |
| `web_hylo` | Code examples on `inout` and subscripts | `f(&mut a, a)`, subscripts |
| `web_dafnyref` | 7.1.6 | `modifies` |
| `ho2022aeneas` | Abstract, start of §1, start of §4, start of §7 | Design B |
| `ho2024borrowcheck` | Abstract and start of §1, arXiv version | Design B down to pointers |
| `matsushita2020rusthorn` | Abstract, start of §1, limitations, Theorem 1 and its outline | Design C |
| `matsushita2022rusthornbelt` | Abstract, §1, start of §4.1 | Design C, effort |
| `denis2022creusot` | Abstract, §1, §2.2, start of §3 | Design C |
| `astrauskas2019prusti` | Abstract, start of §6 on pledges | Returned borrows |
| `fromherz2021steel`, `protzenko2017lowstar` | Abstract; `swap` in Steel; contracts with `disjoint` and `modifies` in Low\* | Design D |
| `jaloyan2018spark` | Abstract, start of §1 | Ownership in SPARK |
| `jung2018rustbelt`, `jung2020stacked`, `villani2025tree`, `bernardy2018linearhaskell` | Abstract, start of §1 | Background only |
| `filliatre2016pragmatic` (Why3 regions) | Abstract from HAL. The PDF couldn't be fetched | Background only |

No tool or proof from these works was run.
