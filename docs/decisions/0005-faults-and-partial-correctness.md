# 5. Checks stay in the program, and a proof is about faults

**Decision.** Arithmetic, casts and indexing are checked in the semantics and end the program with a named
fault. A proof shows that no fault happens. It never changes what the program does, and in particular
an unproved program still stops at the fault.

**Why.** In an unproved Rattle build, a violated `requires` can corrupt memory. Keeping the check makes
"unproved" mean "may stop", never "may do anything". A backend may later drop a check, but only when it holds
an accepted certificate for that check.

**Consequences.** `requires` isn't checked at run time by `troth run`'s semantics, but every operation that
depends on it is still checked. Stack and heap exhaustion are outside the semantics, and `KNOWN_LIMITATIONS.md`
has to say so. A proof without measures covers partial correctness only. Loops and recursive functions with
`decreases` clauses are also proved to terminate, and tools print `total` or `partial` for each function.
