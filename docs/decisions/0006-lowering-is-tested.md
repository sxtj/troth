# 6. The lowering from source to core is trusted, and tested against a second interpreter

Replaced by [7](0007-lowering-is-proved.md).

**Decision.** The Rust interpreter runs the typed surface syntax tree. It shares no code with the lowering.
Generated programs are run by it and, after lowering, by the Lean semantics, and the results must agree.

**Why.** The lowering is the largest piece of the trusted base that isn't proved. Two independent
implementations rarely share a bug. Testing isn't a proof, and `SOUNDNESS.md` says "tested".

**Revisit** once the surface language settles: move the type checker's output format and the lowering into
Lean, one construct at a time, starting with expressions.
