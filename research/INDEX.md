# Literature index

Date: 2026-12-28. Keys refer to `REFERENCES.bib`. Repositories are cited at the commit in their bib note.

**How to read the status column**

- **full**: the whole body was read.
- **partial**: the named sections were read.
- **abstract only**: abstract, or an excerpt returned by a search.
- **not obtained**: title, authors, venue and DOI were checked against Crossref, arXiv or the publisher's page, but the text was not read. For these rows, "establishes" is background knowledge and the title. Read the paper before relying on it.
- **README**: only the project's own description was read. Its claims were not checked.

"Reproduced?" is **no** for every row. No proof, build, benchmark or tool from any of these works was run.

## Verified and certifying VC generation

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| pichardie2026lhl | Lean 4 deep embedding of an imperative language (loops, arrays, procedures, early return, named faults). Fuel interpreter proved equivalent to the big-step relation. Hoare, wp and VC-generator methods each proved sound and relatively complete. | Mathematical integers plus `BitVec` operations; overflow is **not** among its seven faults; partial correctness; translation into the language is outside the proof; goals are proved by an agent as Lean proofs, with no certificate format. Draft of 2026-12-12. | **Closest prior art** to our Lean side. Its join rule and cut assertions address our path growth. | partial (§1–3, §4.1, §4.5, §6.2–6.3, §8) | no |
| nezamabadi2026dafnyvcg | HOL4: functional big-step semantics, VC generator proved sound for total correctness, and verified compiler to CakeML, for an imperative Dafny subset. | VCs discharged by hand, which the authors say does not scale; the front end that emits the syntax tree is unverified. | Closest prior art for "verified generator plus verified compiler". | full (§1–7) | no |
| dallolio2026crosscheck1 | Lean 4: cost logic proved sound, and a checker for programs annotated with invariants, potentials and Farkas multipliers. Acceptance implies a Hoare triple with a cost bound. | States are integer variables; affine expressions; no arrays; contracts of unanalysed callees are assumed and reported. | Closest prior art for "checked Farkas certificates tied to a program semantics". Template for our resource-bound phase. | partial (contributions, §5.4) | no |
| dallolio2026crosscheck2 | Clang plugin that emits those certificates; validates against a second, independent description of the source. | Companion paper; measurements not examined. | Second description of the source as a check on lowering. | abstract only | no |
| khan2026flex | **v2**: kernel-checked Horn-clause solving in Lean with invariant inference; 529 of 540 refinement-checker clauses proved. **v1** (other title, fewer authors): also two clause generators proved sound (Imp, a refinement calculus). | The verified generators are described in v1 and do not appear in the v2 text. In v2 the Flux front end is outside the proof. | Invariant inference with proofs; candidate for a later `troth infer`. | v2 partial (§1, §5.2–7.3); v1 abstract and excerpts | no |
| gladshtein2026loom | Lean framework: verifiers derived from monadic semantics, with VC generation proved sound, execution and testing. | Shallow embedding. | Prior art for verified generators in Lean. | partial (§1–2 start, §8, §9 start) | no |
| gladshtein2026velvet | Dafny-style verifier on Loom. 27 VERINA programs, 21 automatic; 3.67x slower than Dafny on average. | SMT answers are trusted by default; no shared heap; partial correctness by default. | Closest user-facing tool in Lean. | full (body) | no |
| pirlea2025veil | Lean framework for transition systems on the same line of work. | — | Protocol proofs later. | not obtained | no |
| web_leanvcgen | Lean's own `vcgen` tactic for monadic programs with user invariants. | — | Shows that a generator in Lean is not new. | abstract only (excerpt) | no |
| parthasarathy2021boogie | Isabelle certificate per run for three Boogie phases (CFG to DAG, passification, VC). 96 of 100 test programs certified. | Validity of the VC is assumed; AST-to-CFG not certified. | The alternative to verifying the generator once. | partial (§1–2, evaluation, §8–9) | no |
| parthasarathy2024viper | The same approach for the Viper-to-Boogie translation. | — | As above, one level up. | abstract only | no |
| homeier1994vcg | Early mechanically verified VC generator (HOL). | — | The idea dates from 1994. | not obtained | no |
| homeier1995vcg | Journal version. | Crossref lists Homeier alone. | As above. | not obtained | no |
| herms2012vcg | Verified, executable, multi-prover VC generator in Coq. | — | As above. | not obtained | no |
| vogels2010vcg | Machine-checked soundness of an **efficient** VC generator. | — | Shows that compact VCs can be verified; needed for join points. | not obtained | no |
| gregoire2008vcg | Verified VC generator for bytecode combined with static analyses. | — | Facts from an analysis feeding a verified generator. | not obtained | no |
| wildmoser2004pcc | Proof-carrying code in Isabelle, shallow against deep embedding. | — | Supports the deep embedding. | not obtained | no |
| jacobs2026foundational | Certifies individual VeriFast runs in Rocq ("hinted mirroring"). | 8 pages. | Replay for a separation-logic tool. | abstract only | no |
| farka2026corten | Rocq/Iris semantics and program logic for Rust at THIR level; claims the first mechanised surface-level semantics with a logic. | — | Reference point if troth gets references. | abstract only | no |
| serbanuta2026vericontest | Lean-backed Rust verifier evaluated on VeriContest. | — | Neighbouring tool. | abstract only | no |
| gloeckle2026wybecoder | Agents generate verified imperative code in Lean. | — | Agent workflow. | abstract only | no |
| feng2026leetproof | Program synthesis with a Velvet-style verifier. | — | Agent workflow. | abstract only | no |
| comer2026whiel | Relational program verification; Vampire results turned into Lean certificates. | — | Certificates from an untrusted prover. | abstract only (search summary) | no |
| cohen2024why3 | Coq formalisation of core Why3's logic. | — | How a mature tool was given a semantics afterwards. | not obtained | no |
| garchery2021transformations | Certificates for Why3 logical transformations, with checkers. | — | Certificate language for proof-task steps, close to our `split`/`inst` rules. | abstract only | no |
| flanagan2001compact | VCs without exponential growth. | — | Join points. | not obtained | no |
| leino2005efficient | Weakest preconditions of near-linear size. | — | Join points. | not obtained | no |
| barnett2006boogie | Boogie architecture. | Trusted generator. | Background. | not obtained | no |
| dijkstra1975guarded | Weakest preconditions. | — | Background. | not obtained | no |
| owens2016functional | Functional big-step semantics with a clock. | — | Style of executable semantics that suits proofs. | not obtained | no |

## Certificates, checkers, proof-carrying code

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| philipp2026zerotrust | Verified checkers (Isabelle and Verus) for LRAT, SMT and ASP certificates. SMT steps include Farkas, integer bound, congruence and quantifier instance. Per-query validation of Verus's last VC step. A trust manifest per artifact. | Verus's front end stays trusted: "closing this gap requires a semantics of the source language". Manifests are unsigned. Single author; submitted, not reviewed. | Closest prior art for our certificate rules **and** our manifest. Its red-team results matter to `trothck`. | partial (§1–5, §7, §9 start, §11) | no |
| necula1997pcc | Code ships with a proof that a consumer checks. | — | Origin of the model. | not obtained | no |
| appel2001fpcc | Proof-carrying code whose only base is a logic and a machine semantics. | — | Goal for a later backend. | not obtained | no |
| necula2003untrusted | Framework for untrusted VC generators. | — | Alternative to a verified generator. | not obtained | no |
| besson2007reflexive | Reflexive linear-arithmetic tactics in Coq from untrusted certificates. | — | Prior art for `lin`. | not obtained | no |
| besson2010polyhedral | Verified checking of polyhedral-analysis results for bytecode programs. | — | Likely early prior art for arithmetic certificates about **programs**. Read before publishing. | not obtained | no |
| besson2011modular | Modular SMT certificates checked by reflection in Coq. | — | Layout for combining theories. | not obtained | no |
| armand2011smt | SAT/SMT witnesses checked in Coq. | — | Prior art. | not obtained | no |
| ekici2017smtcoq | SMTCoq plug-in. | — | Prior art. | not obtained | no |
| mohamed2025leansmt | Lean tactic that reconstructs cvc5 proofs. | — | Route if we ever need solver strength. | abstract only | no |
| repo_leanlp | Lean tactic: SoPlex finds multipliers, a Lean checker validates them. | FFI stays in the runtime trust base. | Same pattern as `lin`. | abstract only (README excerpt) | no |
| detlefs2005simplify | Simplify: quantifier triggers and arithmetic for program checking. | — | Trigger heuristics for our search. | not obtained | no |
| web_clever | Farkas checker proved sound in Lean, used to delete run-time checks; claims labelled proven, checked, tested or trusted. | Project's own claims. Functional proofs are about a Lean model that the compiler emits. | Same certificate idea in a systems language. | README (web page) | no |
| repo_cairn | Lean-proved checker for affine certificates (17 obligations); hashed receipts; eight separate claim classes. | Its Python checker matches the Lean one by review only. | Good model for wording a manifest. | README (docs page) | no |
| repo_lambek | Lean systems compiler; `vcgen_sound` in its specification. | That theorem concludes soundness of **dead-branch removal**, not of functional contracts. Front ends not certifying. | Watch; do not cite the README's wider phrase. | README, spec excerpts | no |
| repo_noble | Kernels admitted only with Lean proofs bound to exact machine-code bytes; separate result levels. | Coverage per symbol; many published flows are not "admitted". | Binding evidence to artifact bytes; result vocabulary. | README (about half) | no |
| repo_aver | Language for AI authors; Lean certificates bound to the bytes of a wasm artifact. | — | As above. | README excerpts | no |
| repo_anneal | Rust verifier in Lean. Receipt says what is proven, assumed and not correct. Merged a reflective integer Farkas checker (`LinCert`). | Alpha; MIR capture is trusted. | Prior art for receipt and certificate in one tool. | README, trust document excerpts | no |
| repo_strata | Lean platform for language semantics and VCs, discharged by cvc5 or Z3. | No soundness theorem found in the README; code not searched. | Watch. | README | no |

## Specifications: adequacy, mutation, evidence

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| goldweber2024ironspec | Mutates **specifications**; a stronger mutant that still verifies signals weakness. Also spec-testing proofs and a sanity checker. Ten bugs overall. | 61 live mutants, 13 false positives; one QBFT re-verification takes about an hour. | Spec-side mutation; sanity checks. | partial (§1–5.4) | no |
| amaral2026mutdafny | Mutates **implementations**: 40 operators, 794 programs, 118,458 mutants, five weak specifications found. | "Killed" means that verification failed. Of 284 survivors inspected, 157 were equivalent. | Operator list; evidence that raw scores mislead. | partial (§1–3.4, §4 end, §5–8) | no |
| silva2026dafnycert | Checkable certificates that a specification is weak (verified alternative plus differing input) or strong (at most one output). 3,570 of 3,910 methods certified automatically. | Trusts Dafny and its compiler; "strong" means deterministic only. | Defines what our adequacy evidence should look like. | partial (§1–2.3, threats, §6.1–6.2) | no |
| repo_mojoproof | Mutation harness in Lean with **certified kills**, certified equivalents, and unknown classes kept apart. | GPU kernels in LLVM IR; one input instance per kill; certified survivors not implemented. | Closest prior art for certified mutation outcomes. | README, module documentation | no |
| todorov2020mutation | Mutation of models with verdicts KILLED (counterexample), SURVIVED (proof) and UNKNOWN. | Model checking. | Three-valued outcome is not ours. | abstract only (excerpt) | no |
| phipathananunth2022mutations | Mutation for specifications of smart contracts (Gambit). | 3 pages. | Prior art. | abstract only | no |
| repo_verusspeccheck | Property testing, fuzzing and mutation coverage for Verus contracts. | Under development. | Prior art. | README excerpt | no |
| celik2019mcoq | Mutation analysis for Coq; many incomplete specifications found. | Failing proof does not imply a wrong definition. | Same caveat applies to us. | abstract only (plus excerpt) | no |
| groce2015mutants | Falsification-driven verification: mutants check a verification harness. | — | Prior art. | not obtained | no |
| silva2026proofpulse | Interactive proof coverage for Dafny. | — | Which code a proof did not use. | abstract only | no |
| ghassabani2017coverage | Coverage metrics from proofs. | — | As above; our certificates name the hypotheses they use. | not obtained | no |
| kupferman2003vacuity | Vacuity detection. | Temporal model checking. | Vacuous `requires` and implications. | not obtained | no |
| correnson2012combining | Logic for consolidating property statuses from several analysers (Frama-C). | — | Direct prior art for the manifest. | not obtained (excerpt of the Frama-C manual, §8.3, read instead) | no |
| web_framac | Frama-C's status rules: a result counts as `surely_valid` only if its dependencies do; otherwise `valid_under_hyp`; also `considered_valid`, `inconsistent`, `valid_but_dead`. | Version 31. | Status vocabulary with dependencies; copy the idea. | partial (§8.3 excerpt) | no |
| le2018frama | Combines test and proof coverage in Frama-C. | — | As above. | not obtained | no |
| christakis2012collaborative | Makes a verifier's unsound assumptions explicit and hands them to testing. | — | Recording assumptions per property. | abstract only (excerpt) | no |
| cruanes2013etb | Evidential Tool Bus: claims backed by tool runs. | — | Prior art for composed evidence. | not obtained (excerpt of an earlier Rushby paper on the same tool read) | no |
| chaudhuri2026signal | AlphaProof Code: kernel-checked security proofs of Signal code at machine level. Proofs are compared with a held-out copy of the approved specification. | About 30,000 trusted lines (specification and AArch64/Linux semantics); no timing guarantee. | Pinning approved specifications; the bottleneck moved from proofs to specifications. | partial (§1–4) | no |
| repo_comparator | Lean tool that accepts a file with proofs only if its theorems are the ones in a file that you wrote. | You control the file with the statements, and nothing else was compiled before it. | Prior art for a held-out copy of what has to be proved. | README, until "Internals" | no |
| yang2026exverus | Source-level counterexamples help a model repair Verus proofs; 38% more tasks on average than the state of the art. | Invariant errors only; model-generated queries. | Keep obligations and counterexamples at source level. | partial (§1–4.3) | no |
| yang2025autoverus | Agents generate Verus proofs. | — | Agent workflow. | abstract only | no |
| fonseca2017empirical | Bugs in verified distributed systems sit in specifications, shims and tools. | — | Why the manifest must name the unproved parts. | not obtained | no |
| zhou2025cazamariposas | Debugging of SMT proof instability. | — | Supports certificates over solver runs. | not obtained | no |

## Incremental checking

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| leino2015caching | Statement checksums and assumption variables allow partial reuse. Fine-grained caching averaged 17% over basic caching in eight sessions. | The cache stores program snapshots, not proofs, so it is trusted. Unstable generated names caused misses. | Cache certificates and recheck them. | full | no |
| mokhov2020build | Taxonomy of build systems. | — | Vocabulary for keys and early cutoff. | not obtained | no |
| hammer2014adapton | Demand-driven incremental computation. | — | Background. | not obtained | no |
| repo_salsa | Incremental query framework in Rust. | — | Candidate library; not needed at our size. | README (description only) | no |

## Rust, ownership, aliasing

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| ho2022aeneas | Value-based semantics for borrows; translation of safe Rust to pure functions, with backward functions for returned borrows. | The 13.5k-line implementation is trusted; no unsafe code or interior mutability; soundness proof was future work in 2022. | Model for "`&mut` as value in, value out". | partial (§1–3 start, §5, §7–8 excerpts) | no |
| ho2024borrowcheck | Soundness of that symbolic semantics as a borrow checker. | — | **Read before the ownership phase**; it answers the 2022 gap at least in part. | not obtained | no |
| lattuada2023verus | SMT-based Rust verifier with linear ghost permissions; mode system formalised. | The formal calculus omits VC generation, mutable borrows and concurrency. Trusts rustc's borrow checker and Z3. | Ghost permissions; choice of modes. | partial (§1–3 start, §7–10 start, §11) | no |
| lattuada2024verus | Verus as a systems-verification foundation. | — | Scale evidence. | not obtained | no |
| jung2018rustbelt | Semantic soundness proof for a Rust core with unsafe libraries, in Iris. | — | Target shape for an ownership theorem. | not obtained | no |
| matsushita2022rusthornbelt | Soundness of the prophecy encoding used for functional Rust proofs. | Covers the encoding, not Creusot's code. | Alternative to backward functions. | not obtained | no |
| gaher2024refinedrust | Refinement-style Rust verification with foundational proofs. | — | Unsafe code later. | not obtained | no |
| denis2022creusot | Rust verification through Why3. | — | Comparison. | not obtained | no |
| astrauskas2019prusti | Rust types used to build Viper permission proofs. | — | Comparison. | not obtained | no |
| mehta2003pointer | Isabelle/HOL: Hoare logic for programs with pointers, with one function from addresses to values for each field name, after Bornat and Burstall. | — | Why [arrays of structs](../docs/design/ARRAYS_OF_STRUCTS.md) become one array for each field. | partial (§1–4, start of §5) | no |
| muller2016viper | Permission-based intermediate verification language. | — | Comparison. | not obtained | no |
| weiss2019oxide | Formal core of Rust-like borrowing. | arXiv draft v4; no venue listed. | Type-system starting point. | abstract only | no |
| jung2020stacked | Aliasing model for Rust. | — | Needed only for raw pointers. | not obtained | no |
| villani2025tree | Successor aliasing model. | — | As above. | not obtained | no |
| repo_minirust | Executable specification of a Rust-like MIR. | — | Style of an executable specification. | README (description only) | no |
| jung2018iris | Higher-order concurrent separation logic framework. | Rocq. | Concurrency phase. | not obtained | no |

## Effects, types, languages

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| leijen2014koka | Row-polymorphic effect types. | — | Basis for `needs`/`fails` rows. | not obtained | no |
| leijen2017effects | Typed compilation of row-typed algebraic effects. | — | Lowering of `provide`. | not obtained | no |
| nanevski2006htt | Hoare types with polymorphism and separation. | — | Contracts as types. | not obtained | no |
| nanevski2008htt | Journal version. | — | As above. | not obtained | no |
| ahman2017popl | Derives weakest-precondition calculi from monadic effect definitions. | — | Calculus for user effects without a new axiom each time. | abstract only | no |
| swamy2016fstar | F*: dependent types with several monadic effects. | — | Comparison. | not obtained | no |
| protzenko2017lowstar | Low*: verified low-level code extracted to C. | — | Erasure and extraction. | not obtained | no |
| web_karamel | KaRaMeL manual. | — | Comparison. | not obtained | no |
| zinzindohoue2017hacl | Verified cryptographic library in F*. | — | Comparison. | not obtained | no |
| bond2017vale | Verified assembly with a checked VC path. | — | Assembly escape hatch. | not obtained | no |
| divincenzo2024gradual | Gradual verification with run-time checks for unproved parts. | — | Supports "unproved means checked at run time". | abstract only | no |
| cousot1977abstract | Abstract interpretation. | — | Untrusted invariant inference. | not obtained | no |
| leino2010dafny | Dafny. | — | Comparison. | not obtained | no |
| filliatre2013why3 | Why3. | — | Comparison. | not obtained | no |
| demoura2021lean4 | Lean 4. | — | Host of the core. | not obtained | no |
| cui2005ats | ATS: programming with proofs. | — | Comparison. | not obtained | no |
| brady2021idris2 | Idris 2 and quantitative types. | arXiv version; "to appear in ECOOP 2021". | Erasure by quantity. | not obtained | no |
| mccormick2015spark | Textbook on SPARK. | — | Comparison. | not obtained | no |
| repo_rattle | Rust-like language with proofs over MIR and verified x86 backends. | Its threat model says that the front end is trusted and miscompiles some programs. | See `RATTLE_ANALYSIS.md`. | partial (README, THREAT_MODEL) | no |
| repo_blood | Reference project that this project started from. | — | See `BLOOD_ANALYSIS.md`. | partial (80 lines of README) | no |

## Compilers and systems proofs

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| leroy2009compcert | Verified optimising C compiler. | — | Semantic preservation. | not obtained | no |
| kumar2014cakeml | Verified ML implementation. | — | Compilation inside the logic. | not obtained | no |
| tan2019cakeml | Verified CakeML backend. | — | Possible backend target. | not obtained | no |
| lopes2021alive2 | Bounded translation validation for LLVM. | Bounded. | Check on an LLVM route. | not obtained | no |
| yang2011csmith | Random testing found many C compiler bugs, few in CompCert's verified parts. | — | Supports differential testing of the lowering. | not obtained | no |
| wheeler2005ddc | Detects trusting-trust attacks with a second compiler. | — | Trust in the `trothck` binary. | not obtained | no |
| klein2009sel4 | Verified OS kernel, functional correctness to C. | — | Refinement at scale. | not obtained | no |
| sewell2013sel4tv | Validates the compiled seL4 binary against the C semantics. | — | Per-program validation instead of a verified compiler. | not obtained | no |
| hawblitzel2015ironfleet | Verified distributed systems in Dafny. | — | Protocol to implementation. | not obtained | no |
| wilcox2015verdi | Verified system transformers in Coq. | — | As above. | not obtained | no |
| chen2015fscq | Crash Hoare Logic and a verified file system. | — | Crash conditions, if ever needed. | not obtained | no |
| lamport1994tla | Temporal logic of actions. | — | Protocol specification. | not obtained | no |
| lamport2002specifying | TLA+ book. | Bibliographic year not verified. | As above. | not obtained | no |

## Concurrency testing and resource bounds

| Key | What it establishes | Assumptions and limits | Relevance to troth | Read | Reproduced? |
|---|---|---|---|---|---|
| herlihy1990linearizability | Correctness condition for concurrent objects. | — | Specification of shared objects. | not obtained | no |
| ohearn2007csl | Concurrent separation logic. | — | Concurrency phase. | not obtained | no |
| flanagan2005dpor | Dynamic partial-order reduction. | — | Schedule exploration. | not obtained | no |
| musuvathi2007icb | Iterative context bounding (CHESS line). | — | As above. | not obtained | no |
| burckhardt2010pct | Randomised scheduler with a probability bound. | — | As above. | not obtained | no |
| zhou2021foundationdb | Database built around deterministic simulation. | — | Simulation testing. | not obtained | no |
| repo_madsim, repo_turmoil | Simulation libraries in Rust. | — | As above. | README (description only) | no |
| hoffmann2012aara | Multivariate amortised resource analysis. | — | Bound inference. | not obtained | no |
| hofmann2003heap | Linear heap bounds from types. | — | As above. | not obtained | no |
| carbonneaux2015cost | Certified compositional bounds for C. | — | As above. | not obtained | no |

## Corrections to our first bibliography

1. **arXiv 2612.26424.** The paper is titled "Formally Verifying Signal's Security at the Machine-Code Level". "AlphaProof Code" is the framework; our first wording mixes the paper title with the title of the project page, "AlphaProof Code: Verifying Signal's Security at the Machine-Code Level". The page `google-deepmind.github.io/code-verification` resolves.
2. **arXiv 2303.05491 (Verus).** This is the extended version of the OOPSLA 2023 paper (10.1145/3586037). The systems paper "Verus: A Practical Foundation for Systems Verification" is a different work (SOSP 2024, 10.1145/3694715.3695952).
3. **Oxide.** Only an arXiv draft was found (1903.00982, v4, comment "Latest draft"). No venue is listed.
4. **ExVerus.** Confirmed: ICML 2026, PMLR 306, pages 146030–146060, arXiv 2603.25810. The PMLR page and `github.com/claudeyj/exverus` both resolve. The title is "ExVerus: Verus Proof Repair via Counterexample Reasoning".
5. **Hoare Type Theory.** No paper with exactly this title was found. The works are "Polymorphism and separation in Hoare type theory" (ICFP 2006) and "Hoare type theory, polymorphism and separation" (JFP 18(5–6), 2008, 865–911).
6. **Verified Low-Level Programming Embedded in F\*.** Confirmed: PACMPL 1, ICFP 2017, 10.1145/3110261.
7. **Aeneas.** arXiv 2206.07185 is confirmed (ICFP 2022). Our first list lacked its 2024 follow-up on the soundness of the borrow semantics (`ho2024borrowcheck`).
8. **Gradual C0.** arXiv 2210.02428 is confirmed as a preprint (v3). The published version is TOPLAS 46(4), 2024, 10.1145/3704808; cite that one.
9. **Dates.** Crossref gives December 2017 for RustBelt and December 2019 for Stacked Borrows. The issues are POPL 2018 and POPL 2020, as in our first list.
10. **Systematic concurrency testing.** The OSDI 2008 CHESS paper was not confirmed: a guessed USENIX address returned 404. The confirmed PLDI 2007 and ASPLOS 2010 papers are cited instead.
11. The remaining entries exist with the stated venue and year.
