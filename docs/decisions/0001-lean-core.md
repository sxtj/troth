# 1. The core language is defined in Lean 4, and that definition runs

**Decision.** `formal/Troth/{Syntax,Semantics}.lean` is the only definition of the core language. The same
`step` function is what the theorems are about and what `trothck run` executes as a test oracle. No Mathlib.

**Why.** Rattle has formal semantics from MIR down, but its front end is trusted, and that is where its
audit found most bugs (`research/RATTLE_ANALYSIS.md`). Its own new proof kernel has accepted proofs of
false. Lean has a small kernel with independent checkers, compiles to native code on macOS and Linux, and
Rattle's x86 model has a Lean version that could become a backend target.

**Given up.** AnTT's cubical features, which we have no use for. Lean is a second language that contributors
need. The compiled `trothck` also trusts Lean's compiler and runtime, not only its kernel.

**Revisit if** proofs need mathematics that core Lean lacks, such as reals for numerical error bounds.
