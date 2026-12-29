# Research

The files are in [research/](research/):

| File | Content |
|---|---|
| [PINS.md](research/PINS.md) | Exact commits and licences of the reference projects |
| [RATTLE_ANALYSIS.md](research/RATTLE_ANALYSIS.md), [BLOOD_ANALYSIS.md](research/BLOOD_ANALYSIS.md) | What each has, plans and lacks, with source locations |
| [FEATURE_MATRIX.md](research/FEATURE_MATRIX.md) | Rattle, Blood, and our decision for each feature |
| [RELATED_LANGUAGES.md](research/RELATED_LANGUAGES.md) | Mechanisms to take or reject from other systems |
| [INDEX.md](research/INDEX.md), [REFERENCES.bib](research/REFERENCES.bib) | 134 works, and how much of each was read. 81 only by their metadata |
| [OPEN_PROBLEMS.md](research/OPEN_PROBLEMS.md) | Questions that we could work on |
| [NOVELTY_ASSESSMENT.md](research/NOVELTY_ASSESSMENT.md) | What is and isn't new here, and what we may say |

Nothing from the literature or the reference projects has been reproduced. We didn't build Rattle or Blood.

## What it changed

- **No novelty claim.** Every ingredient exists elsewhere, and most pairs do. Leanified Hoare Logic (Lean, a generator
  proved sound) and Zero-Trust Formal Methods (verified certificate checkers, trust manifest) are the closest.
  At most the integration is new.
- **Certificates are checked by separate code**, not by the code that finds them, unlike Blood's prover.
- **Checks stay in unproved programs**, unlike Rattle's.
- **No proof cache yet.** When there is one, it holds certificates, which are checked again on every use. Rattle's
  cache let known false statements through.
- **A mutant counts as killed only if a run shows the violation.** A failed proof isn't a kill, and a survivor needs an
  accepted certificate. Everything else is "unknown".
- **Total correctness early**, so that "verified" can't be satisfied by a program that never returns.

## Hypotheses

All open, and we have no experiment for any of them yet: that verification effort can adapt to risk, that proofs can be reused
incrementally, that weak specifications can be found automatically, that counterexamples help an agent to repair a program, that
effects and verification support each other, that contracts can bound resources, and that compilation can be proved.
