# Novelty assessment

Date: 2026-12-28. Keys refer to `REFERENCES.bib`; `INDEX.md` says how much of each work was read. Statements about troth come from `LANGUAGE_SPEC.md`, `docs/specification/CORE.md` and the statement of `verified_sound` in `formal/Troth/Check.lean` on that date. I did not build the development, run its axiom audit or review its proofs.

## Verdict

**None of the five ingredients is new, and most pairs of them already exist together.** A Lean 4 language with an executable semantics and a generator proved sound was published two weeks ago (pichardie2026lhl). Certificates with Farkas, congruence and quantifier-instance steps, checked by verified checkers and shipped with a trust manifest, were published last month (philipp2026zerotrust).

What may remain is an **integration**: one theorem that covers obligation generation from the program and the checking of compact certificates together, with the manifest and the mutation evidence tied to that same checker. Describe it as integration, not as a new technique, until the checks at the end are done.

## The five ingredients

| Ingredient | Prior art | New in troth? |
|---|---|---|
| VC generator with a soundness proof | homeier1994vcg, vogels2010vcg, herms2012vcg, gregoire2008vcg; in HOL4 for a Dafny subset (nezamabadi2026dafnyvcg); in Lean: LHL (pichardie2026lhl), Loom and Velvet (gladshtein2026loom, gladshtein2026velvet), Flex v1 (khan2026flex) | No |
| Checked arithmetic certificates from an untrusted search | besson2007reflexive, besson2010polyhedral, armand2011smt, ekici2017smtcoq; philipp2026zerotrust; in Lean: dallolio2026crosscheck1, web_clever, repo_cairn, repo_anneal (`LinCert`), repo_leanlp, mohamed2025leansmt | No |
| Executable source semantics | owens2016functional, kumar2014cakeml, nezamabadi2026dafnyvcg; LHL proves its interpreter equivalent to its relation | No |
| Evidence manifest per property | web_framac and correnson2012combining, christakis2012collaborative, cruanes2013etb; philipp2026zerotrust (per artifact); repo_anneal (proven, assumed, not correct); repo_cairn, repo_noble; Rattle writes the axioms of each verdict | No |
| Specification adequacy by mutation | goldweber2024ironspec, amaral2026mutdafny, celik2019mcoq, groce2015mutants, repo_verusspeccheck; with evidence: silva2026dafnycert, todorov2020mutation, repo_mojoproof | No |

## Closest works, side by side

"Generator" means proved sound against a semantics. "Certificates" means a compact format from an untrusted search, checked by a verified checker. "—" means not seen in what was read, not proved absent.

| Work | Generator | Certificates | Executable semantics | Manifest | Mutation of specs or code | How obligations are discharged | What it lacks compared with troth |
|---|---|---|---|---|---|---|---|
| **LHL** (Lean) | Yes, and relatively complete | — | Yes, proved equivalent to the relation | — | — (false programs are refuted by running them) | Lean proofs written by an agent, checked by the kernel | Overflow as a fault (it has `BitVec` operations, but none of its seven faults is overflow), a certificate format and checker, manifest, a surface language |
| **Dafny subset** (HOL4) | Yes, total correctness | — | Yes, clocked | — | — | By hand | Certificates and automation. It **has** what we lack: a verified compiler |
| **CrossCheck I** (Lean) | The checker applies the logic's rules itself | Yes: invariants, potentials, Farkas | Big-step semantics; an interpreter was not seen | Reports assumed contracts | Tests on mutated certificates only | Certificates | Arrays, quantifiers, case splits. It **has** cost bounds, which we lack |
| **Zero-Trust FM** (Isabelle, Verus) | Only from Verus's intermediate language to SMT, validated per query | Yes: propositional, congruence, Farkas, integer bound, instance, rewriting | — for the source | Yes, per artifact, unsigned | 500 code mutants, 396 killed of 492 that compiled | Certificates from an extended Z3 | A semantics of the source; one theorem from source to verdict |
| **Flex v1** (Lean) | Yes, two small calculi | Kernel proofs, not a separate format | Operational semantics | — | — | Lean tactics with invariant inference | Certificate format, arrays in the verified calculi (not seen), manifest. v2 no longer describes the generators |
| **Loom, Velvet** (Lean) | Yes, derived from the monad | Optional, through Lean-SMT; solver trusted by default | Yes, by shallow embedding | — | Property-based tests | Solver, tactics, manual proof | Solver-free default, manifest, mutation |
| **Boogie validation** (Isabelle) | A certificate per run instead | — (validity of the VC is assumed) | Formal, not used to run programs | — | — | Outside its scope | The discharge step |
| **Anneal** (Lean) | Obligations stated in Lean over a MIR semantics | Yes, `LinCert` | Compared with rustc and Miri by testing | Yes, a receipt | Mutates its own trusted guards and user code | Lean proofs | Not studied closely enough to say. **Read it** |
| **Rattle** (AnTT) | Untrusted: it produces a proof of a theorem about MIR | Proof terms with holes filled by the author, checked by AnTT; not a compact arithmetic format | Formal semantics from MIR down | Writes the axioms behind each verdict | Not seen | AnTT proofs | Compact certificates found by search for value goals, which go to the author instead. Its **front end** (source to MIR) is trusted, as ours is. It **has** ownership and proofs down to x86, which we lack |
| **DafnyCert, MojoProof** | — | Certificates of weakness and strength; certified kills | MojoProof: yes, for LLVM IR | — | **Yes, with evidence** | Dafny; Lean kernel | A language with a verified checker around them |

Two claims need care:

- **Lambek** advertises "verified VC generation". The theorem `vcgen_sound` in its specification concludes that a set of dead branches may be removed. It is not about functional contracts (repo_lambek).
- **Flex** has two versions with different titles and contents. The verified generators and the figure 95.7% are in v1; v2 reports 529 of 540 (98.0%) on a different set. Cite the version.

## What may remain

In what we read, we did not find a system in which **one checker theorem** has all of these properties:

1. it starts from the program and recomputes the obligations itself, so that a forged obligation can't matter;
2. it accepts compact certificates (case splits, Farkas combinations, instances) without a solver and without elaborating a Lean proof per program;
3. it covers machine integers whose overflow is a named fault, arrays, bounded quantifiers, loops and calls;
4. the semantics in the theorem is the one that runs as the test oracle.

CrossCheck I has the Farkas part of 2, for integer variables; it has 1 only for the program that the certificate itself carries, and a separate theorem compares that program with a second description of the source. LHL has 1 and 4, and 3 except overflow and a syntax for specifications. Philipp has 2 and most of the certificate language, but no source program. The step from these to troth is engineering, though it may be useful engineering.

Two further combinations were not found, and troth doesn't have them yet either:

- mutation outcomes certified by the **same** checker: a kill backed by a run of the semantics, a survivor backed by an accepted certificate, everything else "unknown";
- a manifest for which it is **proved** what follows from it, including assumptions inherited from other modules.

**Ownership is not part of the claim.** Version 0.1 has no references. Verified ownership has a large literature of its own (jung2018rustbelt, matsushita2022rusthornbelt, ho2024borrowcheck).

## What would refute the remaining claim

- LHL's repository, or a later version, contains a certificate checker for its obligations.
- Besson et al. 2010 or later Coq work already joins a verified generator and checked arithmetic certificates for programs with arrays. The title of besson2010polyhedral suggests at least half of this.
- Anneal's `LinCert` is used inside a checker theorem about programs, not only as a lemma for Lean proofs.
- The verified generators of Herms et al., of SteelCore-style F* work or of the Isabelle Simpl line come with a verified discharge step.
- Rattle's derivation checker, which AnTT evaluates, turns out to play the same role for values as well as for ownership. `RATTLE_ANALYSIS.md` (section 3) says that it settles ownership only and leaves value goals to the author, and that Rattle's assurance comes from checking a proof, not from a verified generator. That file, not the source, is the basis here.

## Checks to do before any public claim

1. Read in full: besson2010polyhedral, vogels2010vcg, herms2012vcg, gregoire2008vcg, garchery2021transformations.
2. Inspect the code of LHL, Anneal, Strata, Loom and Flex v1 at a pinned commit. Only papers and READMEs were read.
3. Search the Isabelle Archive of Formal Proofs and the Coq/Rocq package index for "verified VC generator" and "certificate". Neither was searched.
4. Read farka2026corten, jacobs2026foundational and comer2026whiel past the abstract.
5. Repeat the search on the day of the claim. Five of the closest works appeared in the last ten weeks.
6. Measure something. Size and checking time of certificates against Lean proofs of the same obligations (LHL's benchmarks are public) would be a contribution even if the design is not new.

## Wording

- **Safe once `formal/audit.sh` passes on the commit in question:** "Troth's check of a typed source tree and its certificates is proved sound in Lean, and it lowers the tree and computes the obligations itself. The front end that produces the tree, reading the tree, printing the verdict, and Lean's compiler and runtime are not covered by that proof. The front end is tested."
- **Not safe:** "first", "only", "novel", "fully verified", "verified compiler", or any sentence that omits the front end or the command-line shell around the check.
