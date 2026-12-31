# 19. Approved contracts are proved again, not compared

**Decision.** `troth prove FILE --approved APPROVED` takes a second file with contracts and no bodies. For each function `f` in it, `troth` appends a function `f'` to the source tree of FILE. It has the contract from APPROVED, and its body only calls the `f` of FILE. `trothck` checks
all of it in one run, as an ordinary program. Nothing in `formal/` changed. `troth contracts FILE FUNCTION..` prints such a file. [The design](../design/CONTRACT_LOCK.md) has the reasons in full.

**Why.** Whoever can't prove a contract can make it weaker, and "verified" is then true about less. A comparison of texts or trees would find that, and also every other wording. A proof lets a program say the same in another way, or more, without asking anybody.

**How.**

- **The approved file is a program of its own.** The parser reads it in a mode in which a function has no body, and gives it one that calls itself. So the type checker sees nothing new, and no name in it can mean something in FILE.
- **Joined as source trees.** There, types are only positions, `spec fn`s and constants are put in, and functions have numbers. So only the number of the called function is translated. The names of types are gone too, which is why `approved.rs` compares all types first, by their names and with everything in them.
- **`f'` has to return.** It gets a measure above all others, unless the approved file says `partial`. So `trothck` also proves that `f` returns whenever the approved `requires` holds.
- **Three checks before the proof**, in Rust: functions that are gone, types and signatures that changed, and functions that may not return. They report everything at once, and if one fails, there is no proof and no evidence.
- **Invisible elsewhere.** The added functions don't run on samples, get no warnings and aren't in `mutate`. No program can name them, because of the `'`.
- **Which clause failed** is found by a second, small run of `trothck vcgen`, for messages only. The tree has no clause numbers, and adding them would have changed `formal/`.

**Trusted in addition.** `approved.rs`: the three checks, and that `f'` has the approved contract and calls the right function. Tested, and not proved. The manifest says which parts the certificates show, and which only the front end has checked.

**Never said.** `troth` doesn't know who wrote the file. It prints its SHA-256 and doesn't say that anybody approved it. A failed proof is "can't show that this follows", and not "is weaker".

**Alternatives.** Comparing texts, comparing trees, a hash in the manifest, or leaving it to git: [the design](../design/CONTRACT_LOCK.md#alternatives) has the reasons. Making the functions from text, as the experiment did, would let names of the two files meet.

**Review.** [Nothing wrong got through](../../research/reviews/approved/README.md).

**Costs.** With all functions approved, the matching engine has 1,888 obligations instead of 1,332, and the parser in Troth 13,606 instead of 11,701. The time grows by about a tenth.

**Given up.** A wider type of a parameter is refused, although it would do no harm. `troth build` and `troth serve` don't know `--approved`.

**Revisit** if somebody needs a type that may grow, such as an enum with one more variant, or if a theorem should say that `f` meets the contract of `f'`.
