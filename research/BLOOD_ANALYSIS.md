# Blood analysis

Sources, read 2026-12-28:
`reference/blood` at `05e0a6fb61afe94c7e31c1bb7bcf9b1d2217d10e` (MIT);
`reference/blood-benchmarks` at `0e90979cd3e180ba52350dc0aea21c9154237f90` (MIT).
**Not reproduced:** nothing was built, run or timed. Tests cited here were read, not run.

Paths are relative to `reference/blood/`. Paths that start with `blood-benchmarks/` are relative to `reference/`.
Tags: **[doc]** the project's documentation says so. **[code]** seen in source. **[unverified]** stated, not confirmed.
README files inside source folders count as [doc]. [code] includes source comments, which are their author's claims.
Status words: *implemented*, *experimental*, *planned*, *documented guarantee* (they claim it, with the stated scope).

## 1. Summary

- Blood is a general-purpose, self-hosted language that compiles to native code and WebAssembly. It has no GC and no lifetime syntax. [doc] `README.md:23`, `README.md:29`, `README.md:233`
- Early pre-alpha, with no compatibility promise before 1.0. [doc] `README.md:20`
- It is **not** a proof system for user claims. `requires` and `ensures` run at run time: "They are not proofs." [doc] `.github/SECURITY.md:31`
- Worth studying: tracked-read incremental checking (section 2), effects in signatures (section 4), one replayable testing stack (sections 7 and 8).
- Its internal verifier removes run-time checks, and nothing independent checks it in production (section 9).
- Safe code can still be unsound: the ownership checker "still accepts some unsafe programs". [doc] `.github/SECURITY.md:28`

## 2. Incremental compilation and the query system

Status: implemented; parts of the cache discipline are marked as targets.

### Definition identity

- A definition has a permanent `DefId`, separate from its name and its content hash. [code] `pkg/core/identity.blood:3`
- The content and name indexes join on `DefId`, so a rename leaves the content blob alone. [code] `pkg/core/store.blood:42`
- A definition's references are slots that name other `DefId`s, kept in use order and never sorted. [code] `pkg/core/store.blood:30`, `pkg/core/store.blood:31`
- Digests are 256-bit, domain-tagged BLAKE3. [code] `pkg/core/identity.blood:39`, `pkg/core/identity.blood:40`

### Tracked reads

- Producers implement `Stage<R>` over `Reads`, with "no source, cache or filesystem in scope". [code] `pkg/core/query.blood:48`
- Every read enters the cache key, **including a read that found nothing** (`Presence.Absent`). [code] `pkg/core/query.blood:24`; [doc] `docs/invariants.md:23`
- Readers depend on a facet of a definition (signature, effects, ABI, body), not on all of it. [code] `pkg/core/query.blood:11`
- A `Gap` marks an input that could not be tracked, and gaps are sticky for the whole wave. [code] `pkg/core/query.blood:36`, `pkg/core/query.blood:41`, `compiler/query/wave.blood:5`
- "Evidence is data, never a permission to serve a hit." [code] `pkg/core/query.blood:81`
- A decoded cache entry in noncanonical form is rejected, never repaired into a hit. [code] `pkg/core/cache.blood:218`
- Two different observations of one selector are an error, not a choice. [code] `pkg/core/cache.blood:197-216`

### Store and policy

- The store is append-only, checksummed and predecessor-linked. `HEAD` is the only commit point, so later bytes are staging. [code] `compiler/store_v2/wal.blood:3-5`
- Rules: digests are never truncated, fields are length-framed and variant-tagged, `stat` data only speeds things up. [doc] `docs/invariants.md:25`
- Environment variables that affect output must go through one file and enter the verdict key. [doc] `docs/invariants.md:26`
- One closed registry of cache domains is marked "(target)", so it is planned. [doc] `docs/invariants.md:24`
- Format numbers are bumped by hand, with a changelog in source. [code] `pkg/core/identity.blood:93`
- A cache folder from an untrusted repository must not be used. [doc] `.github/SECURITY.md:30`

### Speed

- One-line change in 3.6 million lines checked in about 0.2 s. [unverified] `README.md:25`
- Their benchmark: 77.84 ms for a leaf body edit check, against 541.2 ms for `cargo check`. [doc] `blood-benchmarks/README.md:84`
- The same table has the **dev build** of that edit at 9,480 ms against 742.9 ms, 12.8x slower. [doc] `blood-benchmarks/README.md:87`
- So their own data supports fast checking and, in that test, contradicts fast edit-to-binary. Section 14 has the caveats.

## 3. Ownership without lifetimes

Status: implemented for rules 1-14 and 16. Rule 15 is planned. Known unsound cases remain.

- One writer or many readers, one owner, and nobody writes a lifetime. [doc] `docs/features/ownership-spec.md:6`, `docs/features/ownership-spec.md:7`
- The checker infers a summary per function: where the result can point, and what the call can change. [doc] `docs/features/ownership-spec.md:7`
- A view's *origins* are the places it may point into. A signature may name them: `-> view str from { a, b }`. [doc] `docs/features/ownership-spec.md:26`, `docs/features/ownership-spec.md:27`
- **Cost, stated by them:** "an edit to a body can make a caller fail". [doc] `docs/features/ownership-spec.md:8`, `docs/features/ownership-spec.md:9`
- Summaries for recursive groups come from a fixed point with a round limit of 256. [code] `compiler/own/sig.blood:3`, `compiler/own/sig.blood:6`
- Loans end at the holder's last use. [doc] `docs/features/ownership-spec.md:42`
- `mut` calls conflict only with the fields they can change. Rust refuses the accepted example. [doc] `docs/features/ownership-spec.md:59`, `docs/features/ownership-spec.md:60`
- A view returned in one branch while the other mutates the source is accepted. [doc] `docs/features/ownership-spec.md:157`
- Structs and vectors can hold views, spelled `view T`. [doc] `docs/features/ownership-spec.md:117`, `docs/features/ownership-spec.md:124`
- A capturing closure can't be stored yet. [doc] `docs/features/ownership-spec.md:130`
- No hidden reference counting; copies are explicit `.clone()`. [doc] `docs/guide/ownership.md:3`

### Documented gaps

- The checker "still accepts some unsafe programs". No public list of the cases was found. [doc] `.github/SECURITY.md:28`
- `docs/features/count-holes/` is **not** that list. Its 70 cases are regression fixtures: a test requires every `hole` and `guard` case to be refused. [code] `compiler/own/count_holes_shadow_tests.blood:405`, `compiler/own/count_holes_shadow_tests.blood:451`, `compiler/own/count_holes_shadow_tests.blood:458`, `compiler/own/count_holes_shadow_tests.blood:459`
- **There is a second net.** After lowering, a separate verifier checks 14 ownership rules on BIR, such as use of an uninitialized slot, a killed lender and an unconsumed linear value. [code] `compiler/prove/verify_bir_own.blood:1-4`, `compiler/prove/verify_bir_own.blood:8`
- It runs last in the gate before direct emission. [code] `compiler/prove/verify_bir.blood:80-83`
- Neither pass has a soundness proof that we found, and the published warning stands. Which accepted-but-unsafe programs the BIR pass would stop is unknown. [unverified]
- Raw memory needs `std.Unsafe`, which downloaded packages can't use. [doc] `.github/SECURITY.md:27`
- Safety also depends on the compiler, runtime, `std`, LLVM and linked native code. [doc] `.github/SECURITY.md:27`

## 4. Effects: needs, fails, service, layer, provide

Status: implemented.

- `fn f(x: T) -> U needs { S } fails { E }`. [doc] `docs/guide/effects.md:5`
- `needs` lists services (interfaces). `provide` supplies a `layer` (implementation). [doc] `docs/guide/effects.md:7`, `docs/guide/effects.md:13`
- One `provide` orders dependencies and drops stateful layers in reverse. [doc] `docs/guide/effects.md:21`
- Services are open interfaces, for pure code too. [doc] `docs/guide/effects.md:22`
- Service calls are resolved at compile time. [doc] `README.md:26`
- `fails` is a typed set of errors, propagated with `?`. [doc] `docs/guide/effects.md:5`, `docs/guide/effects.md:46`
- `defer` runs on every normal exit. Traps skip it. [doc] `docs/guide/effects.md:62`
- Because clock, files and randomness are services, tests swap them for in-memory or fixed layers. [doc] `docs/guide/testing.md:25`, `docs/guide/testing.md:27`

## 5. Capability limits

Status: implemented for dependencies; opt-in and incomplete inside a workspace.

- A fetched package gets nothing until granted, and only the root's grants count. [doc] `docs/blood-defaults.md:107`, `docs/blood-defaults.md:111`
- A transitive request needs a `Grant` naming the whole chain. [doc] `docs/blood-defaults.md:110`
- **Limit 1:** in a workspace, `caps` binds a package only if its own manifest sets it. [doc] `.github/SECURITY.md:29`
- **Limit 2:** `caps` doesn't limit services passed in by a caller, even with `caps: []`. [doc] `docs/blood-defaults.md:104`, `docs/blood-defaults.md:105`
- **Limit 3:** `allow_ffi: true` runs native code with all privileges. "It is not a sandbox." [doc] `.github/SECURITY.md:29`
- Fetched packages are pinned by content and checked against the lock. [doc] `docs/blood-defaults.md:118`, `docs/blood-defaults.md:121`

## 6. Structured concurrency and deterministic tasks

Status: implemented; the deterministic part covers one engine.

- `scope` joins its tasks on exit, and `fork` returns a linear `Task`. [doc] `docs/guide/concurrency.md:10`, `docs/guide/concurrency.md:11`
- `all`, `race`, `race_ok` and `with_timeout` cancel and join siblings. [doc] `docs/guide/concurrency.md:12`, `docs/guide/concurrency.md:13`
- **Deterministic virtual time exists only on the VM's fibers.** Natively, forks run inline, and the first `race` arm can beat a shorter sleep. [doc] `docs/guide/concurrency.md:5`
- On WebAssembly, tasks run in turn, so a receive that needs a later task never returns. [doc] `docs/guide/concurrency.md:7`

## 7. Property testing, shrinking and replay

Status: implemented.

- `(seed: u64)` tests run seeds 0-7. Adding `mut t: std.Tape` draws generated input from a tape. [doc] `docs/guide/testing.md:13`
- A failure prints a `bt1_` token, and `--replay` reruns it. Tokens are kept in regression tests. [doc] `docs/compiler-workflow.md:64`, `docs/compiler-workflow.md:65`
- If a replay passes, the test depends on something outside the tape. The advice is to find it, not to retry. [doc] `docs/compiler-workflow.md:66`, `docs/compiler-workflow.md:67`
- Shrinking works on the tape and is heuristic. [doc] `pkg/verify/README.md:76`
- `ReachTracker` catches passes that never reached the interesting state. [doc] `docs/guide/testing.md:64`

## 8. pkg/verify: model checking and linearizability

Status: implemented as a library. It checks finite models, not the source program, unless a conformance test links them.

- One model drives every engine, with one failure id, tape, token format and verdict type. [doc] `pkg/verify/README.md:4`, `pkg/verify/README.md:6`
- **Verdicts are honest by type.** `Proved` carries statistics. [doc] `pkg/verify/README.md:26`
- `Bounded` is "never a proof". [doc] `pkg/verify/README.md:28`, `pkg/verify/README.md:29`
- `Sampled` is "evidence, never a proof". [doc] `pkg/verify/README.md:30`
- `Unknown` carries a machine-readable reason. [doc] `pkg/verify/README.md:32`
- Safety: breadth-first search over states. [doc] `pkg/verify/README.md:69`
- Liveness: temporal properties under stated fairness. Symmetry-folded spaces never return `Proved`. [doc] `pkg/verify/README.md:70`, `pkg/verify/README.md:87`
- Conformance and refinement against a system under test. [doc] `pkg/verify/README.md:71`
- Linearizability: Wing-Gong search with Lowe's memo. [doc] `pkg/verify/README.md:72`
- **Mutation gate:** `breaks` requires a planted fault to give `Violated`. Any other verdict counts as survived. [doc] `pkg/verify/README.md:78`
- Pure tests are cached by compiler image, target, settings and dependency digest. [doc] `pkg/verify/README.md:174`, `pkg/verify/README.md:175`

## 9. compiler/prove: BIR verification and check elimination

Status: implemented. It proves the absence of specific traps, not user properties.

### What it does

- "A certificate-checking verifier, not a proof assistant." [doc] `compiler/prove/README.md:5`
- It discharges bounds, overflow, negation, division and shift guards. [doc] `compiler/prove/README.md:6-9`
- The domain is integer spans, difference edges, scaled bounds and a boolean arena. [code] `compiler/prove/kernel.blood:1-2`
- A guard is `Checked`, `Proved` or `IndexMax`. Unproved guards stay as run-time checks. [code] `compiler/bir/types.blood:715`; [doc] `compiler/prove/README.md:44`
- `Mode.Infer` upgrades guards at planning. `Mode.Check` rejects any claim it can't rederive. [doc] `compiler/prove/README.md:9-12`, `compiler/prove/README.md:21`, `compiler/prove/README.md:22`; [code] `compiler/prove/domain/check.blood:20`
- Direct emission needs a `VerifiedUnit`, whose private field only one function can set. [code] `compiler/prove/verify_bir.blood:80-86`
- One documented skip: `.ClosureChecked` units with no leaves or services. [doc] `compiler/prove/README.md:24`, `compiler/prove/README.md:25`
- There is no `assume` operation and no flag to turn the prover off. [doc] `compiler/prove/README.md:43`
- No SMT in the prover or CI. Solvers are allowed only offline, as a differential oracle. [doc] `compiler/prove/README.md:45`, `compiler/prove/README.md:46`

### What it does not do

- **The checker is not independent of the inferrer.** Both modes are one walker over one domain and kernel. [code] `compiler/prove/domain.blood:1`
- Both entry points end in the same `walk_bir_cfg_pass`, and one `vb_check_op` takes the mode as an argument. [code] `compiler/prove/verify_bir.blood:121`, `compiler/prove/verify_bir.blood:206`, `compiler/prove/domain/walk.blood:979-984`, `compiler/prove/domain/check.blood:13`
- A comment says that both modes "apply identical updates" to the abstract state. [code] `compiler/prove/domain/arith.blood:32`
- So `Check` catches forged or stale claims, but a wrong transfer function would be wrong in both. This is our inference.
- An independent, search-free replay checker for difference constraints exists, but "production solver calls do not invoke it". A search found its functions only in that test file. [code] `compiler/prove/witness_tests.blood:1`, `compiler/prove/witness_tests.blood:17`
- **A wrong claim is undefined behavior, not a slow path.** `IntAddNoWrap` becomes LLVM `add nuw` or `add nsw`. [code] `compiler/llvm/llvm_body.blood:190`
- `Bounds.Proved` skips the bounds branch. [code] `compiler/llvm/buf.blood:192`, `compiler/llvm/buf.blood:234`
- Pointers handed to `extern` C callees are trusted to keep lengths within capacity. [doc] `compiler/prove/README.md:40`, `compiler/prove/README.md:42`
- Size: 31,896 non-test and 53,463 test lines in `compiler/prove`, including the BIR ownership pass. [code] (`wc -l`)
- We read the domain and kernel part as trusted for memory safety. This is our inference.

## 10. requires and ensures are run-time checks

Status: implemented as run-time contracts. Static proof is not claimed.

- They are entry and exit checks on free functions, with pure, total `bool` clauses. Traits, services and layers can't have them. [doc] `skills/blood/references/language.md:180`, `skills/blood/references/language.md:181`
- A false `requires` traps and blames the caller. A false `ensures` blames the callee. [doc] `skills/blood/references/language.md:182`, `skills/blood/references/language.md:183`, `skills/blood/references/language.md:184`
- `ensures` is **skipped when the function fails**. [doc] `skills/blood/references/language.md:183`
- A few trivial literal violations are rejected statically. [doc] `skills/blood/references/language.md:184`, `skills/blood/references/language.md:185`
- A violated clause is a distinct trap terminator in the CFG. [code] `compiler/cfg/cfg.blood:400-403`
- After the check, clauses feed the bounds prover and LLVM, which remove redundant checks. [doc] `skills/blood/references/language.md:185`, `skills/blood/references/language.md:186`. The exact mechanism was not located. The `llvm.assume` calls found state slice-length and buffer facts, not contracts. [code] `compiler/llvm/body/function.blood:32`, `compiler/llvm/body/function.blood:51`
- Refinement types (`type Percent = u64 where self <= 100`) are proved for literals and guarded paths. Otherwise the author writes a trapping constructor or a `.check`. [doc] `skills/blood/references/language.md:176-179`
- Overflow is checked by default in dev and release. `@overflow(wrap)` opts a function out. [doc] `docs/guide/perf.md:36`, `docs/guide/perf.md:45`
- `@budget` caps steps, allocations and copies, with a trap when exceeded. [doc] `docs/guide/perf.md:44`

## 11. Backends: dev, LLVM, wasm

Status: LLVM implemented. Direct dev backends implemented; no guide page for them was found. Windows is experimental.

- `macos-arm64` and `linux-x64` are tested in CI, with release binaries. [doc] `docs/targets.md:11`, `docs/targets.md:13`
- Windows x64 is experimental, and Windows arm64 is cross-compile only. [doc] `docs/targets.md:17`, `docs/targets.md:18`
- `wasm32-unknown` is tested in CI. [doc] `docs/targets.md:19`
- The dev path patches single functions: a `DevUnit` is one relocatable function with a full identity. [code] `compiler/dev/unit.blood:1`, `compiler/dev/unit.blood:7`
- It can decline and hand over to the ordinary compiler. "A user trap is never a fallback." [code] `compiler/dev/unit.blood:50-52`
- `dev_x64` and `dev_arm64` run resident workers over Unix sockets. [code] `compiler/dev/channel.blood:1`
- They use Blood's own code generator: a shared native lowering pass with x86-64 and arm64 adapters, and a hand-written encoder. [code] `compiler/asm/lower_x64.blood:1`, `compiler/asm/lower_arm64.blood:1`, `compiler/asm/x64.blood:1-3`
- The x64 one serves only dev or test builds of plain Linux executables without line tables. [code] `compiler/emit/dev/x64.blood:6-9`
- LLVM is the default for ordinary dev builds. A targeted native test prefers a direct backend by itself. Otherwise an option or `BLOOD_DEV_BACKEND` selects one. [code] `compiler/emit/native/dev.blood:9-12`, `compiler/emit/native/dev.blood:17`, `compiler/emit/native/dev.blood:81-86`
- An unknown backend name warns and uses LLVM on the older build path, and is refused on the newer one ("K2"). [code] `compiler/emit/native/dev.blood:9-11`
- The fuzzer compares backends `vm`, `llvm-dev`, `llvm-rel`, `x64` and `guarded` on generated programs. [doc] `tools/diff-fuzz/README.md:9`
- It also compares warm stores with cold ones, including multi-step edit histories. [doc] `tools/diff-fuzz/README.md:11`, `tools/diff-fuzz/README.md:12`
- Miscompiles do ship: v0.0.23 fixes one present in v0.0.21 and v0.0.22. [doc] `releases/v0.0.23.md:12`
- WebAssembly output is 25% to 27% smaller than Rust after gzip, on six workloads; speed numbers are withheld. [unverified] `bench/wasm/README.md:142`, `bench/wasm/README.md:144`, `bench/wasm/README.md:9`

## 12. Self-hosting

Status: implemented; it rests on a prebuilt seed.

- `std/` and `compiler/` must build with the older compiler pinned in the seed file. [doc] `docs/compiler-workflow.md:51`, `docs/compiler-workflow.md:52`
- The seed is release v0.0.25 binaries, pinned by SHA-256. [code] `.github/release/seed.json:2`, `.github/release/seed.json:3`
- So new syntax can't be used in the compiler until the next release. [doc] `docs/compiler-workflow.md:52`, `docs/compiler-workflow.md:53`
- No source-only bootstrap path was found. [unverified]
- Compile-time code runs on the BIR interpreter. [doc] `docs/compiler-workflow.md:54`

## 13. AI tooling and working rules

Status: implemented.

- One skill, with reference files for errors, language, packages and traps. [code] (`skills/blood/`)
- `AGENTS.md` tells agents never to oversell boundaries, and lists run-time contracts and trusted FFI by name. [doc] `AGENTS.md:53`
- Diagnostics name the fix, for example the refinement constructor to call. [doc] `skills/blood/references/language.md:178`
- `{ CONST }` in struct and variant patterns silently changed to always bind a local. [doc] `releases/pending/v0.0.26.md:21`

## 14. Benchmark methodology

Status: implemented harness; published numbers are exploratory.

- Three tiers that are never mixed: strict 1:1, idiomatic safe, unchecked. [doc] `blood-benchmarks/METHODOLOGY.md:5`, `blood-benchmarks/METHODOLOGY.md:7`, `blood-benchmarks/METHODOLOGY.md:8`, `blood-benchmarks/METHODOLOGY.md:9`
- Matched per row: CPU target, allocator, overflow checks, LTO. [doc] `blood-benchmarks/METHODOLOGY.md:13`, `blood-benchmarks/METHODOLOGY.md:14`, `blood-benchmarks/METHODOLOGY.md:15`, `blood-benchmarks/METHODOLOGY.md:16`
- Output must match before any timing counts. [doc] `blood-benchmarks/METHODOLOGY.md:17`
- Each run leaves a JSON receipt with `instructions:u`, interleaved wall-clock runs, and exact flags. [doc] `blood-benchmarks/METHODOLOGY.md:22`, `blood-benchmarks/METHODOLOGY.md:24`, `blood-benchmarks/METHODOLOGY.md:25`, `blood-benchmarks/METHODOLOGY.md:27`
- No number is typed by hand. An inconclusive row is never a win or a tie. [doc] `blood-benchmarks/AGENTS.md:7`, `blood-benchmarks/AGENTS.md:15`
- **State of the data:** a shared 8-vCPU VM, tagged exploratory; 564 of 887 rows noisy; 1 of 6 headline suites qualified. [doc] `blood-benchmarks/README.md:9`
- 6 of 42 suites are measured. The receipts are for v0.0.17. [doc] `blood-benchmarks/README.md:25`, `blood-benchmarks/README.md:5`
- Losses are published: cold release build 1.5x slower than Cargo. [doc] `blood-benchmarks/README.md:91`
- The compile-scale test is a linear chain of 50 packages of monomorphic `u64` functions, against `cargo check`, with n=3. [doc] `blood-benchmarks/README.md:94`

## 15. Trusted base for memory safety

This list is ours, assembled from the citations above. Blood publishes no single list that we found.

1. The front end, type checker and ownership checker (`.github/SECURITY.md:27`, `.github/SECURITY.md:28`).
2. `compiler/prove`, since its claims become LLVM UB flags (`compiler/llvm/llvm_body.blood:190`).
3. BIR-to-LLVM lowering, the direct backends, LLVM and the linker.
4. `std`, the runtime, and all linked native code (`.github/SECURITY.md:27`).
5. The build cache folder (`.github/SECURITY.md:30`).
6. The prebuilt seed compiler (`.github/release/seed.json:2`).

## 16. Lessons for troth

References to our own files are to their state on 2026-12-28.

### Adopt

1. **Verdicts that can't be confused** (`pkg/verify/README.md:26-34`). Use distinct outcomes for proved, bounded, sampled, violated and unknown with a reason. This is our rule for words like "verified", expressed as a type.
2. **Tracked reads, including absence** (`pkg/core/query.blood:24`), with sticky gaps (`pkg/core/query.blood:41`). An untracked input must disable caching, not weaken it.
3. **Reject malformed cache entries, never repair them** (`pkg/core/cache.blood:218`).
4. **No `assume` and no bypass flag; unproved means still checked** (`compiler/prove/README.md:43`, `compiler/prove/README.md:44`). This is the safer half of the Rattle/Blood contrast.
5. **A mutation gate as a library call** (`pkg/verify/README.md:78`). It is the direct answer to vacuous contracts.
6. **Warm-against-cold differential fuzzing** (`tools/diff-fuzz/README.md:11`, `tools/diff-fuzz/README.md:12`). Start it with the first cache.
7. **Replay tokens for every randomized failure** (`docs/compiler-workflow.md:64`).
8. **Benchmark receipts, tiers and published losses** (`blood-benchmarks/METHODOLOGY.md:5`, `blood-benchmarks/AGENTS.md:15`).

### Adapt

1. **Certificates, but with a separate checker.** Blood wrote the independent replay checker and left it in tests (`compiler/prove/witness_tests.blood:17`). In ours, the search emits a witness and a small checker, proved sound in Lean, is the only thing that can remove a run-time check.
2. **Inferred origins inside a module, written summaries at public boundaries.** Whole-program inference lets a body edit break callers (`docs/features/ownership-spec.md:8`, `docs/features/ownership-spec.md:9`), which is bad for parallel agents and for semver. Blood already has the syntax (`docs/features/ownership-spec.md:27`).
3. **`needs`/`fails` as the effect system that contracts can cite.** Rattle has the proofs without the effects, and Blood the reverse. Put effects in the core semantics so that "no IO" is a theorem.
4. **Capabilities that bind by default.** Blood's `caps` is opt-in in a workspace and leaks through callers (`docs/blood-defaults.md:104`). Derive the limit from checked signatures.
5. **Run-time contracts as a labelled fallback.** Keep the trap for an unproved clause, but report it as checked, never as verified (`.github/SECURITY.md:31`). Also say what `ensures` means on failure, which Blood skips (`skills/blood/references/language.md:183`).
6. **Deterministic scheduling on every engine used for tests.** Blood's holds only on the VM (`docs/guide/concurrency.md:5`).
7. **Definition-level identity** (`pkg/core/store.blood:42`). Useful for proof reuse across renames, but start with content hashes per function. The full store is a project of its own: `compiler/query` and `compiler/store_v2` are about 70,000 non-test lines. [code] (`wc -l`)

### Reject

1. **Memory safety resting on unproved checkers.** Blood runs two, on source and on BIR (`compiler/prove/verify_bir_own.blood:8`), and still documents unsafe programs that pass (`.github/SECURITY.md:28`). Re-checking on the IR is worth copying; relying on it without a soundness proof is not.
2. **LLVM UB flags from an unverified analysis** (`compiler/llvm/llvm_body.blood:190`). Emit `nuw`/`nsw` or drop a check only from a checked certificate.
3. **Silent meaning changes in patterns** (`releases/pending/v0.0.26.md:21`). Rattle has the same corner in its clauses (Rattle's `rattle/docs/THREAT_MODEL.md:56`). Two independent projects hit it, so settle it before adding `match`: a binder that matches a constant in scope is an error.
4. **A binary-only bootstrap** (`.github/release/seed.json:2`). Keep a path from source.
5. **Headline speed numbers from a noisy shared machine** (`blood-benchmarks/README.md:9`). Publish nothing until a run qualifies.
