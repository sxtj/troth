# Feature matrix: Rattle and Blood

Built from `RATTLE_ANALYSIS.md` and `BLOOD_ANALYSIS.md` (read 2026-12-28). **Not reproduced:** nothing was built or run.

- Evidence prefixes: `R:` is `reference/rattle/`, `B:` is `reference/blood/`, `BB:` is `reference/blood-benchmarks/`.
- Status words: *implemented*, *partial*, *experimental*, *planned*, *absent*, *not found* (we looked and saw nothing, which is weaker than absent).
- Tags after a status: [doc] the project says so, [code] seen in source, [unverified] stated only. [code] includes source comments.
- "Our decision" is left to the architect.

| # | Mechanism | Rattle status | Blood status | Our decision | Evidence |
|---|---|---|---|---|---|
| **Language** | | | | | |
| 1 | Rust-like surface | Implemented, plus a Rust dialect and `.rs` files [doc] | Own syntax, no lifetimes [doc] | TBD by architect | `R:rattle/tests/dialect/README.md:3`, `B:README.md:29` |
| 2 | Formal semantics of the source | Absent; semantics start at MIR, front end trusted [doc] | Not found | TBD by architect | `R:README.md:38`, `R:rattle/docs/THREAT_MODEL.md:22` |
| 3 | Formal semantics of the IR | Implemented: trees, fault vs abort, target as parameter [doc] | Not found; BIR has an interpreter [doc] | TBD by architect | `R:rattle/logic/semantics/README.md:12`, `R:rattle/logic/semantics/README.md:13`, `B:docs/compiler-workflow.md:54` |
| 4 | Integer overflow | Proof obligation in plain Rattle, panic in the dialect [doc] | Run-time trap by default, opt-out per function [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:199`, `B:docs/guide/perf.md:45` |
| 5 | Checks kept when unproved | No: `requires` is dropped, safe code can corrupt memory [doc] | Yes: unproved guards stay checked [doc] | TBD by architect | `R:rattle/docs/THREAT_MODEL_DETAILS.md:354`, `B:compiler/prove/README.md:44` |
| 6 | Linear types | Implemented, the default for types and type parameters [doc] | Opt-in with `linear` [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:217`, `B:docs/guide/ownership.md:42` |
| 7 | Constant names in patterns | Silently bind in clauses [doc] | Silently changed to bind in struct and variant patterns [doc] | TBD by architect | `R:rattle/docs/THREAT_MODEL.md:56`, `B:releases/pending/v0.0.26.md:21` |
| 8 | Stored capturing closures | Closures have contracts [doc] | Planned (rule 15) [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:268`, `B:docs/features/ownership-spec.md:130` |
| **Ownership** | | | | | |
| 9 | Borrow checking | Implemented, path by path when needed, untrusted [doc] | Implemented, trusted, known unsound cases [doc] | TBD by architect | `R:rattle/compiler/borrowck/README.md:3`, `B:.github/SECURITY.md:28` |
| 10 | Lifetimes in signatures | Checked, as in Rust [doc] | Inferred origins, optional `from { a, b }` [doc] | TBD by architect | `R:rattle/compiler/borrowck/README.md:3`, `B:docs/features/ownership-spec.md:27` |
| 11 | Body edit can break a caller | No for proofs: callers see contracts only [doc] | Yes, stated by the spec [doc] | TBD by architect | `R:rattle/logic/README.md:39`, `B:docs/features/ownership-spec.md:8` |
| 12 | Second ownership check on the IR | Yes, a derivation checked in the logic [doc] | Yes, 14 rules on BIR, no soundness proof found [code] | TBD by architect | `R:rattle/compiler/proving/proof-terms/README.md:22`, `B:compiler/prove/verify_bir_own.blood:8` |
| 13 | Verified unsafe code | Implemented, by hand in separation logic [doc] | Absent; `std.Unsafe` is restricted by package [doc] | TBD by architect | `R:rattle/docs/BY_HAND.md:3`, `B:.github/SECURITY.md:27` |
| **Contracts and proofs** | | | | | |
| 14 | `requires` / `ensures` | Proved, never run [doc] | Run-time checks, not proofs [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:91`, `B:.github/SECURITY.md:31` |
| 15 | Clause language | Raw AnTT; legibility is an open question [doc] | Blood `bool` expressions [doc] | TBD by architect | `R:README.md:82`, `B:skills/blood/references/language.md:181` |
| 16 | Type invariants | `ghost` fields and models [doc] | Refinement types, static where the path proves it [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:138`, `B:skills/blood/references/language.md:176` |
| 17 | Termination proofs | `#[total]` with measures [doc] | Absent; run-time `@budget` [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:94`, `B:docs/guide/perf.md:44` |
| 18 | Named goals with named facts | Implemented [doc] | Not applicable | TBD by architect | `R:rattle/compiler/proving/derivation/README.md:44`, `R:rattle/compiler/proving/derivation/README.md:80` |
| 19 | Specs separated from proofs | Enforced: specs can't use `proofs/` [doc] | Not applicable | TBD by architect | `R:rattle/docs/THREAT_MODEL.md:3` |
| 20 | Automation | `grind`-style tactics on request, no induction [doc] | Numeric abstract domains, no SMT [doc] | TBD by architect | `R:rattle/compiler/proving/derivation/README.md:76`, `B:compiler/prove/README.md:45` |
| 21 | Proof kernel | Own, days old, 4 closed proofs of false on record [doc] | None | TBD by architect | `R:antt/docs/overview.md:12`, `R:antt/docs/overview.md:79` |
| 22 | Independent recheck | Second kernel via `antt-core`; the default uses one [doc] | Replay checker exists in tests only [code] | TBD by architect | `R:rattle/bootstrap/recheck/README.md:15`, `B:compiler/prove/witness_tests.blood:17` |
| 23 | Proof erasure | By construction; thin evidence [doc] | Not applicable | TBD by architect | `R:rattle/docs/GUIDE.md:179` |
| 24 | Vacuity defence | Advice to break the body by hand [doc] | Mutation gate and reach tracker as library calls [doc] | TBD by architect | `R:skills/rattle/SKILL.md:222`, `B:pkg/verify/README.md:78` |
| 25 | Resource exhaustion in the claim | Allowed always, so it satisfies any contract [doc] | No static claim; budgets trap [doc] | TBD by architect | `R:rattle/docs/THREAT_MODEL.md:15`, `B:docs/guide/perf.md:44` |
| 26 | Foreign function contracts | Axioms, printed with the verdict [doc] | Trusted native code behind `allow_ffi` [doc] | TBD by architect | `R:rattle/docs/THREAT_MODEL.md:45`, `B:.github/SECURITY.md:29` |
| **Effects and concurrency** | | | | | |
| 27 | Effects in signatures | Partial: separate clauses for IO, panic, termination [doc] | Implemented: `needs`, `fails` [doc] | TBD by architect | `R:README.md:81`, `B:docs/guide/effects.md:5` |
| 28 | Dependency injection | Not found | Services and layers, resolved at compile time [doc] | TBD by architect | `B:docs/guide/effects.md:13`, `B:README.md:26` |
| 29 | Package capabilities | Not found; no package manager [doc] | Implemented for fetched packages, opt-in in a workspace [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:277`, `B:docs/blood-defaults.md:104` |
| 30 | Structured concurrency | Partial: scoped threads in the library [code]; other threads can detach [doc] | Implemented: `scope`, `fork`, `race` [doc] | TBD by architect | `R:rattle/library/std/tests/threads/scoped/src/lib.rt:20`, `R:rattle/docs/GUIDE.md:252`, `B:docs/guide/concurrency.md:10` |
| 31 | Deadlock freedom | Provable with leveled locks [doc] | Only as a search over finite models [doc] | TBD by architect | `R:rattle/docs/GUIDE.md:250`, `B:pkg/verify/README.md:102` |
| 32 | Deterministic scheduling | Seeded MIR interpreter [doc] | VM engine only; native forks run inline [doc] | TBD by architect | `R:rattle/compiler/interpreter/README.md:16`, `B:docs/guide/concurrency.md:5` |
| **Testing** | | | | | |
| 33 | Property tests, shrinking, replay | Not found as a user feature | Implemented, `bt1_` tokens [doc] | TBD by architect | `B:docs/guide/testing.md:13`, `B:docs/compiler-workflow.md:64` |
| 34 | Model checking, linearizability | Not found | Implemented as a library, with typed verdicts [doc] | TBD by architect | `B:pkg/verify/README.md:26-34`, `B:pkg/verify/README.md:72` |
| 35 | Differential compiler fuzzing | Done; about 26,000 generated programs [doc] | In-tree tool, including warm vs cold stores [doc] | TBD by architect | `R:rattle/docs/THREAT_MODEL_DETAILS.md:379`, `B:tools/diff-fuzz/README.md:11` |
| **Compiler and build** | | | | | |
| 36 | Verified backend | Implemented for fault-free MIR without foreign code [doc] | Not found; LLVM and the compiler are trusted [doc], as are its own dev backends [code] | TBD by architect | `R:rattle/compiler/backend/refinement/README.md:9`, `B:.github/SECURITY.md:27`, `B:compiler/asm/x64.blood:1` |
| 37 | Check elimination | Plain dialect emits no overflow or bounds checks, proved or not [doc] | Analysis, then LLVM `nuw`/`nsw`; checker shares code with the inferrer [code] | TBD by architect | `R:rattle/docs/GUIDE.md:199`, `R:rattle/docs/THREAT_MODEL_DETAILS.md:354`, `B:compiler/llvm/llvm_body.blood:190`, `B:compiler/prove/domain/walk.blood:979-984` |
| 38 | Machine model | x86-64 in Lean and AnTT; tested, not proved [doc] | Not found | TBD by architect | `R:x86-model/README.md:3`, `R:x86-model/x86/docs/CLAIM.md:16` |
| 39 | Targets | x86-64 Linux only [doc] | macOS arm64, Linux x64 and wasm in CI; Windows experimental [doc] | TBD by architect | `R:README.md:87`, `B:docs/targets.md:11`, `B:docs/targets.md:17` |
| 40 | Incremental checking | `.dev` target; normal build reproves the crate [doc] | Query engine with tracked reads and absence [code] | TBD by architect | `R:rattle/docs/GUIDE.md:32`, `B:pkg/core/query.blood:24` |
| 41 | Cache soundness record | 21 false statements through the cache [doc] | Strict key rules, no public fault record found [doc] | TBD by architect | `R:antt/docs/soundness-record.md:34`, `B:docs/invariants.md:25` |
| 42 | Bootstrap | From source through AnTT; final binary unverified [doc] | From a prebuilt, hash-pinned release [code] | TBD by architect | `R:rattle/bootstrap/README.md:31`, `B:.github/release/seed.json:2` |
| 43 | Benchmark discipline | README claims, some marked preliminary [unverified] | Receipts and tiers; current data exploratory and noisy [doc] | TBD by architect | `R:README.md:12`, `BB:README.md:9` |
| 44 | Guidance for AI agents | Two skills with anti-cheating rules [doc] | One skill plus `AGENTS.md` honesty rules [doc] | TBD by architect | `R:skills/rattle/SKILL.md:24`, `B:AGENTS.md:53` |
