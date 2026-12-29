# 2. Obligations are generated and checked in Lean, and searched for in Rust

**Decision.** Rust searches for certificates. `trothck` generates the
obligations itself, from the program, and checks the certificates. `verified_sound` covers generator and
checker together, so an accepted program meets its contracts, not only the formulas that someone printed.

**Why.** "A valid proof of the wrong formula" is the failure that a small proof checker alone doesn't
prevent (charter, section 18). Verus, Dafny and Why3 trust their generators. Verified generators exist
in the literature; see `research/NOVELTY_ASSESSMENT.md` before claiming anything new here.

**How.** Three layers, each with its own soundness proof: a semantic weakest precondition (`Hoare.lean`),
symbolic execution that emits first-order obligations (`SymExec.lean`), and certificate checking
(`Check.lean`). Loops are cut at invariants and calls at contracts.

**Given up.** Obligations grow with the number of paths, since code after an `if` is walked once per branch.
No longer: see [8](0008-branches-join.md).

**Revisit if** path growth hurts real programs. The fix is a join point with a stated condition, not trust.
