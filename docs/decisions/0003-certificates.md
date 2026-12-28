# 3. Certificates use linear integer arithmetic, case splits and instantiation. No SMT solver is trusted.

**Decision.** A certificate is a refutation tree with nine rules (CORE.md). Its leaves are linear
combinations with integer multipliers. Z3 may be used offline to look for bugs in our search, and never
as evidence.

**Why.** Each rule has a short soundness proof, checking takes no search, and failures are reproducible.
Blood avoids SMT in its prover for the same reasons, but checks its claims with the code that infers them.

**Given up.** Nonlinear arithmetic, bit vectors, and automation on quantifiers that a solver would give.
A program that needs them can state intermediate facts with `prove`.

**Revisit if** the examples need facts that take many manual hints. The next step would be reconstructing
solver proofs as certificates, which keeps the solver untrusted.
