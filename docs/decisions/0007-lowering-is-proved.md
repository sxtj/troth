# 7. The checker lowers source programs itself, and that is proved

**Decision.** The front end prints a typed source tree. `trothck` lowers it to core, generates the obligations and
checks the certificates. `formal/Troth/Source.lean` defines what a source tree means, independently of core, and
`source_sound` and `source_total` are about that meaning. Replaces [6](0006-lowering-is-tested.md).

**Why.** The lowering was 900 lines of trusted Rust, the largest part of the trusted base without a proof. The
definition that replaces it has 400 lines with its comments, and its core is an evaluator that reads like the
language reference, so a person can check it.

**How.** The source semantics is a function with fuel for loops and calls, and expressions and statements are one
type. The lowering fills given variables with a value (destination passing). When it would have to know that two
expressions don't interfere, it checks that and gives up if they do, instead of proving that they never do. The proof
is a simulation that covers results, early returns, faults and runs that go on, so it also carries termination over.

**Costs.** The language has a second definition in Lean, and every new construct needs a case in the lowering and in
its proof. That is on purpose: what can't be proved isn't added. Array literals and parameter lists are limited to 1,000 items,
because the tree nests them.

**Still trusted.** Lexer, parser, type checker, the printer of the tree, the reader in `Main.lean`, and the
definition of the source semantics. The second interpreter still runs against Lean on random programs, and now tests
these.

**Revisit** if the type checker is worth proving too. It could then run on the syntax tree in Lean.
