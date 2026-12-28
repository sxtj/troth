# Rattle analysis

Source: `reference/rattle` at `3237c1496bb7566637d2bacf51c67d8c984d4e56` (Apache-2.0), read 2026-12-28.
**Not reproduced:** nothing was built, run or rechecked. Every number below is the project's own unless it is tagged [code].

Paths are relative to `reference/rattle/`. The repo nests a `rattle/` folder, so `rattle/README.md` and `README.md` differ.
Tags: **[doc]** the project's documentation says so. **[code]** seen in source. **[unverified]** stated, not confirmed.
README files inside source folders count as [doc]. [code] includes source comments, which are their author's claims.
Status words: *implemented*, *experimental*, *planned*, *documented guarantee* (they claim it, with the stated scope).

## 1. Summary

- Rattle is a Rust-like language whose programs are proved against a formal semantics of its MIR, then compiled by verified backends to x86-64 Linux. [doc] `README.md:38`
- It is a research preview: unmaintained, closed to contributions, not security audited. [doc] `README.md:3`, `README.md:6`
- The proved chain is **MIR to executable only**. Source to MIR is trusted. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:5`, `rattle/docs/THREAT_MODEL.md:22`
- The front end is known to silently miscompile some programs, and those programs still verify. [doc] `rattle/docs/THREAT_MODEL.md:63`
- The proof assistant underneath (AnTT) is new. Its own record counts 31 false statements accepted, 21 through the cache. [doc] `antt/docs/overview.md:79`, `antt/docs/soundness-record.md:34`

## 2. Source language and Rust compatibility

Status: implemented, incomplete.

- Ownership, `&`/`&mut`, structs, enums, matching, generics, traits, closures and `async` follow Rust. [doc] `rattle/docs/GUIDE.md:3`
- **Two dialects, one core.** In plain Rattle each fallible operator is a proof obligation with no run-time check. [doc] `rattle/docs/GUIDE.md:199`
- In `#![dialect(Rust)]` or a `.rs` file, overflow, division by zero, bad shifts and bad indices panic. [doc] `rattle/tests/dialect/README.md:3`
- The dialect is sugar. The borrow checker, MIR, logic and backends never see it, but its desugaring is trusted and has no spec. [doc] `rattle/tests/dialect/README.md:5`
- Rust-dialect code is proved safe only. It may still panic, loop or answer wrongly. [doc] `rattle/docs/GUIDE.md:48`
- Types are linear by default, and type parameters too, so generic code that drops a `T` needs `T: Drop`. [doc] `rattle/docs/GUIDE.md:217`, `rattle/docs/GUIDE.md:221`
- Linearity does not rule out leaks. [doc] `rattle/docs/GUIDE.md:230`
- No unwinding: a panic kills the process and runs no destructors. [doc] `rattle/docs/GUIDE.md:236`
- Monomorphization is optional. Generic code can be compiled once with run-time type information. [doc] `rattle/docs/GUIDE.md:240`
- `Relaxed` atomics behave as acquire or release. [doc] `rattle/docs/GUIDE.md:252`
- Missing: `static mut`, `union`, `repr(packed)`, `asm!`, procedural macros, build scripts, a package manager. [doc] `rattle/docs/GUIDE.md:277`
- Missing: line tables and unwind tables. [doc] `rattle/docs/GUIDE.md:283`
- One target: x86-64 Linux, no glibc. [doc] `README.md:87`

## 3. Contracts and obligations

Status: implemented. The generator is untrusted; the meaning of a clause is trusted.

### Surface

- `requires`, `ensures`, `#[never_panics]`, `#[total]`, `#[unconfined]`. [doc] `rattle/docs/GUIDE.md:91`, `rattle/docs/GUIDE.md:93`, `rattle/docs/GUIDE.md:94`, `rattle/docs/GUIDE.md:95`
- With no contract a function still has to be free of UB and do no IO, but may panic or diverge. [doc] `rattle/docs/GUIDE.md:90`
- A clause is an AnTT proposition in AnTT syntax. It never runs. [doc] `rattle/docs/GUIDE.md:63`
- Clauses use mathematical values: a `u8` is a natural number, a `Vec` a list. [doc] `rattle/docs/GUIDE.md:71`
- `.now`, `.old` and `.new` name a reference's value at different times. [doc] `rattle/docs/GUIDE.md:99`
- Types carry `ghost` invariant fields and an `impl Model`. [doc] `rattle/docs/GUIDE.md:112`, `rattle/docs/GUIDE.md:138`
- Folder rule: `src/`, `specs/`, `proofs/`. Specs can't depend on `proofs/`, so a reviewer can skip proofs. [doc] `rattle/docs/THREAT_MODEL.md:3`, `rattle/docs/GUIDE.md:9`

### From MIR to goals

- A contract is one `spec`: any predicate on the function's run. `requires`/`ensures` are sugar for it. [doc] `rattle/compiler/proving/statements/README.md:3`
- Three stages, all untrusted: borrow-checker state, then a typing derivation, then a proof with named holes for value goals. [doc] `rattle/compiler/proving/derivation/README.md:3`, `rattle/compiler/proving/proof-terms/README.md:3`
- The split is explicit: "Rules handle ownership, and authors handle values". [doc] `rattle/compiler/proving/derivation/README.md:7`
- Operators give goals named after the result variable: `overflow_add-sum`, `nonzero_div-q`, `cast-small`, `in_bounds-a`. [doc] `rattle/compiler/proving/derivation/README.md:44`
- Ownership is settled by a derivation checker that AnTT evaluates. Only model goals reach the author. [doc] `rattle/compiler/proving/proof-terms/README.md:22`
- The proof is cut at joins and loop heads so no lemma grows with the function. [doc] `rattle/compiler/proving/proof-terms/README.md:28`
- Loop invariants and measures live in `proofs/Invariants.antt`, not in the source. [doc] `rattle/docs/GUIDE.md:181`
- Effect limits exist as clauses (`limited_to`, `no_effects`), and only `main`'s limit reaches the program's theorem. [doc] `rattle/compiler/proving/statements/README.md:49`, `rattle/compiler/proving/statements/README.md:72`
- They list unifying IO, panic and termination clauses into one effect system as an open question. [doc] `README.md:81`

### Contracts that mislead (documented failures)

- `Some LIMIT` in a clause binds a new variable and matches any `Some`. [doc] `rattle/docs/THREAT_MODEL.md:56`, `rattle/docs/THREAT_MODEL_DETAILS.md:114`
- `-` stops at 0 and division by 0 gives 0, silently. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:119`
- An existential over a struct ignores its invariant, so a proof can invent an impossible value. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:134`
- Cells, locks and atomics are invisible to equality. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:147`
- Reviews repeatedly found statements weaker than their source. One let a false `ensures` prove. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:383`
- They ask how to make contracts legible to people who don't know AnTT. It is unsolved. [doc] `README.md:82`

## 4. Tactics and goal records

Status: implemented; proof generation incomplete.

- No tactic runs unless `proofs/` asks for one. [doc] `rattle/compiler/proving/derivation/README.md:61`
- `default_tactic` tries `grind_qf`, then `grind`, with a rule set. [doc] `rattle/compiler/proving/derivation/README.md:76`
- A goal receives a record of named facts, one per step on the path to it. [doc] `rattle/compiler/proving/derivation/README.md:80`
- `?` leaves a hole, and the build prints its type. [doc] `rattle/docs/GUIDE.md:165`
- `prove!` states a mid-body fact that later goals use as `known.prove`. It never runs. [doc] `rattle/docs/GUIDE.md:171`, `rattle/docs/GUIDE.md:179`
- Tactics do no induction; the author writes the lemma. [doc] `skills/rattle/SKILL.md:177`
- Goal names are mostly stable, but reordering a comparison (`i < n` to `n > i`) or changing a constant renames goals. [doc] `rattle/compiler/proving/derivation/README.md:139`
- An unsupported-feature list covers ordinary safe code, which then needs hand proofs. [doc] `rattle/compiler/proving/proof-terms/README.md:104`, `rattle/docs/GUIDE.md:183`

## 5. Borrow checker: untrusted

Status: implemented.

- "It isn't trusted: a mistake here costs a good program or a missing proof, never a false theorem." [doc] `rattle/compiler/borrowck/README.md:3`
- The threat model repeats this, since AnTT checks its output. [doc] `rattle/docs/THREAT_MODEL.md:29`
- Path-sensitive on demand: a fast check assumes all flows, and only a failing loan is followed path by path. [doc] `rattle/compiler/borrowck/README.md:7`
- It is iterative, and it can't panic on a body that an earlier pass got wrong. [doc] `rattle/compiler/borrowck/README.md:13`, `rattle/compiler/borrowck/README.md:73`
- **Limit:** the argument needs the proof step. With proofs off, borrow-checker gaps become real memory unsafety. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:38`

## 6. Separation logic for unsafe code

Status: implemented; manual and costly.

- Raw-pointer code is proved by hand in separation logic, and so is some safe code. [doc] `rattle/docs/BY_HAND.md:3`
- A script steps through the MIR, tracking owned memory with `P ∗ Q` and `P ⊢ Q`. [doc] `rattle/docs/BY_HAND.md:23`, `rattle/docs/BY_HAND.md:77`
- Borrows store formulas, with no step index. [doc] `rattle/logic/README.md:35`
- A `&mut` has a ghost name for its value, so the lender learns the last value without prophecies. [doc] `rattle/logic/README.md:37`
- Callers see contracts, never bodies. One theorem links the crates. [doc] `rattle/logic/README.md:39`
- Heap safety is not an MIR property: use after free and heap overflow are ruled out by library contracts, which are trusted. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:19`, `rattle/docs/THREAT_MODEL.md:23`

## 7. MIR semantics

Status: implemented; its definitions are trusted.

- MIR is what source lowers to, what proofs are about, and what is compiled. [doc] `rattle/logic/semantics/README.md:3`
- A function means a tree of choices, operations and calls. A call is a node, so meaning is modular. [doc] `rattle/logic/semantics/README.md:12`
- **Fault and abort are different.** A fault is UB and must be ruled out. An abort is defined and says why. [doc] `rattle/logic/semantics/README.md:13`
- There are five kinds of abort, with separate ones for panic, stack and heap. [doc] `rattle/logic/semantics/README.md:79`
- Arithmetic carries a mode: `strict`, `wrapping`, `saturating` or `any_nan`. [doc] `rattle/logic/semantics/README.md:11`
- Locals are values; memory is bytes with provenance on pointer bytes. [doc] `rattle/logic/semantics/README.md:7`
- The target is a parameter (pointer width, byte order, widest atomic). [doc] `rattle/logic/semantics/README.md:10`
- MIR has no lifetimes, drops, closures, `Box` or allocator. [doc] `rattle/logic/semantics/README.md:18`
- There is no aliasing model, so references are non-null pointers. [doc] `rattle/logic/semantics/README.md:68`
- Threads interleave with per-thread views, and there is no `Relaxed`. [doc] `rattle/logic/semantics/README.md:16`, `rattle/logic/semantics/README.md:73`
- A seeded MIR interpreter tests lowering and backends. It is not proved to agree with the semantics, yet the compiler trusts it for constants. [doc] `rattle/compiler/interpreter/README.md:3`, `rattle/compiler/interpreter/README.md:20`

## 8. Verified backends and what the theorem says

Status: implemented; documented guarantee with a narrow scope.

- Theorem: every fair run of the executable corresponds to a fair run of its MIR, unless the process is killed. [doc] `rattle/compiler/backend/refinement/README.md:7`
- It covers only MIR that can't fault, and no foreign code. [doc] `rattle/compiler/backend/refinement/README.md:9`
- The statements are the records `IsCompiledFrom` and `IsBuiltFrom`. [code] `rattle/compiler/backend/refinement/linux/specs/Executable.antt:370`, `rattle/compiler/backend/codegen/specs/Program.antt:78`
- The program-level claim `IsVerified` uses only MIR semantics, so a flaw in the program logic can't make it false. [doc] `rattle/logic/guarantees/README.md:3`; [code] `rattle/logic/guarantees/src/Verified.antt:50`
- Only `main` has such a claim. [doc] `rattle/logic/guarantees/README.md:42`
- **Vacuity:** an executable that overflows its stack at once satisfies the theorem. [doc] `rattle/compiler/backend/refinement/README.md:13`, `rattle/docs/THREAT_MODEL_DETAILS.md:56`
- Three generators (quick, optimizing, baseline) share one ABI, linker and theorem, and can hand functions to each other. [doc] `rattle/compiler/backend/README.md:10`
- A generator may decline a function. Only tests bound how often. [doc] `rattle/compiler/backend/codegen/optimizing/README.md:26`
- The last build step recomputes and compares, so plans, hints and object files need no trust. [doc] `rattle/compiler/backend/build/README.md:21`
- Optimization effort is not proved: "Changing nothing meets every contract". [doc] `rattle/compiler/backend/build/README.md:43`
- Unproved builds go through code with no theorem. [doc] `rattle/compiler/backend/README.md:36`
- Cost, raw lines in `rattle/compiler/backend`, tests and comments included: 470,149 `.rt` under `src/`; 1,431,164 `.antt` under `proofs/` and `lemmas/`; 223,382 `.antt` under `specs/`. About 3 proof lines per code line. [code] (`wc -l`; each file has one such path component, checked)
- The "competitive with LLVM O3" and "10x faster debug builds" lines are goals and claims in the README. [unverified] `README.md:11`, `README.md:12`

## 9. x86-model, including the Lean version

Status: implemented; tested, not proved to match hardware.

- A formal x86 model in both Lean and AnTT, with a user-process machine and an executable runner. [doc] `x86-model/README.md:3`
- Lean toolchain `leanprover/lean4:v4.33.1`, with no external Lake packages, so no Mathlib. [code] `x86-model/lean-toolchain:1`, `x86-model/x86/lean/lake-manifest.json:3`
- Size, `.lean` lines: `x86/lean` 60,964 in 415 files; `x86-user/lean` 18,489 in 108; `x86-run` 6,132; `x86-demo` 4,425. [code] (`wc -l`)
- A grep finds no `axiom` declaration, `sorry`, `native_decide`, `bv_decide`, `ofReduceBool` or `implemented_by` in its `.lean` files. [code] (grep, not a Lean run)
- Its build is meant to fail if a module uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. [code] `x86-model/x86/lean/X86/Proofs/Proved.lean:51`; [doc] `x86-model/x86/README.md:83`
- `x86-demo` compiles a small expression language with a Lean theorem, `CompilerCorrect`, stated apart from its proof. [code] `x86-model/x86-demo/X86Demo/Compiler.lean:180`, `x86-model/x86-demo/X86Demo/Proofs/Correct.lean:221`
- Its `Main.lean` and Lean's compiler are trusted. [doc] `x86-model/x86-demo/README.md:11`
- **Match with real chips is tested, not proved**, and the chip tests are not in the repository. [doc] `x86-model/x86/docs/CLAIM.md:16`
- The model has bugs, and its claim is false where one shows. [doc] `x86-model/x86/docs/CLAIM.md:17`
- No progress claim. [doc] `x86-model/x86/docs/CLAIM.md:25`
- No theorem says that model runs are x86-TSO; that step is left to the client. [doc] `x86-model/x86/docs/THEOREMS.md:17`
- No Linux release is claimed to match the user-process model. [doc] `x86-model/x86-user/docs/CLAIM.md:27`
- Rattle's own proofs use the AnTT twin, which is only assumed equal to the tested Lean one. [doc] `rattle/docs/THREAT_MODEL.md:41`

**Can it be a later backend target?** Yes in principle. The Lean copy is the tested one and has no dependencies to reconcile.
Obstacles: our `formal/lean-toolchain` pins v4.37.1 against their v4.33.1; it covers x86 only, and this project is developed on macOS; it is unmaintained; and none of its theorems say what a particular instruction does. [doc] `x86-model/x86/docs/THEOREMS.md:5`

## 10. AnTT: the proof assistant

Status: implemented; experimental by its own account.

- Predicative Cartesian cubical type theory, designed for agent-written proofs, with predictable solvers. [doc] `antt/README.md:7`, `antt/README.md:9`
- Definitions are opaque by default so that caching holds, and declarations are checked in parallel. [doc] `antt/README.md:14`
- Elaborated terms are rechecked by a kernel with eliminators only and no metavariables. [doc] `antt/README.md:15`, `antt/docs/overview.md:11`
- Two kernels. The fast one gives `antt check` its verdicts; the slow one rechecks finished files in `antt-core`. Both are "only days old". [doc] `antt/docs/overview.md:12`
- The consistency proof covers the slow kernel's axiom-free rules, not the code around them, and is unpublished. [doc] `antt/README.md:87`
- The main kernel was written in hours. [doc] `antt/docs/soundness-record.md:70`
- Planted-fault testing of the main kernel, before its bytecode compiler: the suite saw 4,710 of 7,081 faults. Of the rest, 579 are caught by later texts, some 1,770 are argued harmless and about 160 are open (groups overlap). [doc] `antt/docs/soundness-record.md:75`
- The old kernel's 1,537 of 1,553 counts only faults that can move a verdict, so the two ratios don't compare. [doc] `antt/docs/soundness-record.md:75`
- Not done: a proof of the main kernel, a reading by a person, months of use. [doc] `antt/docs/soundness-record.md:79`

### Known soundness holes

- 591 wrong acceptances known on trunk since Aug 31, called a lower bound and nearly all found by their own attacks. [doc] `antt/docs/overview.md:75`
- 31 of them accepted a false statement: 4 in the main kernel, all closed proofs of ⊥. [doc] `antt/docs/overview.md:79`
- **J2:** a memoized call kept a variable from a dead context. **J3:** a head form was carried across a substitution. [doc] `antt/docs/soundness-record.md:63`, `antt/docs/soundness-record.md:64`
- **J4, J5:** counts cut to 32 bits. J5 worked at default limits, given about 51 GiB from source. [doc] `antt/docs/soundness-record.md:65`, `antt/docs/soundness-record.md:66`
- Hosts must build with overflow checks, or wrapping can yield false proofs. [doc] `antt/README.md:16`
- `antt/docs/soundness-ledger.md` describes the **old** kernel, so its invariants don't describe the current one. [doc] `antt/docs/soundness-ledger.md:3`
- Their own criticism: written and attacked by one family of models, with no outside audit. [doc] `antt/docs/overview.md:89`

### What "accepted" means

- The elaborator decides which term a text means, and nothing rechecks that. [doc] `antt/docs/overview.md:53`, `rattle/docs/THREAT_MODEL_DETAILS.md:386`
- 167 texts meant another term than they read. [doc] `antt/docs/overview.md:81`
- `antt check` trusts its cache. `--no-cache` checks everything. [doc] `antt/docs/what-accepted-says.md:11`
- Cached items are admitted "ON TRUST", so the cache folder's integrity joins the trusted base. [doc] `antt/docs/what-accepted-says.md:13`, `antt/docs/what-accepted-says.md:14`

## 11. Proof erasure

Status: by construction. The evidence is thin: no dedicated document was found.

- Clauses never run. [doc] `rattle/docs/GUIDE.md:63`
- `prove!` never runs, and a `ghost` field exists only in proofs. [doc] `rattle/docs/GUIDE.md:179`, `rattle/docs/GUIDE.md:138`
- Ghost parameters are visible only to clauses. [doc] `rattle/docs/REFERENCE.md:189`
- Whether MIR itself is free of ghost data was not confirmed in source. [unverified]

## 12. Trusted base

[doc] `rattle/docs/THREAT_MODEL.md:21`, `rattle/docs/THREAT_MODEL.md:22`, `rattle/docs/THREAT_MODEL.md:23`, `rattle/docs/THREAT_MODEL.md:24`, `rattle/docs/THREAT_MODEL.md:25`, `rattle/docs/THREAT_MODEL.md:26`, `rattle/docs/THREAT_MODEL.md:27`

1. AnTT's kernel, elaborator and cache.
2. The front end: lowering, and reading a contract.
3. Definitions: MIR semantics, logic definitions, theorem statements, library contracts.
4. The x86 and Linux model.
5. The driver that calls AnTT and writes the file.
6. The `rattle` executable, its bootstrap, AnTT and musl.
7. Bazel, the build rules, their caches and SHA-256.

- Each foreign function's contract is an axiom. One false axiom voids everything, including memory safety. [doc] `rattle/docs/THREAT_MODEL.md:45`
- Classical axioms are opt-in and printed. Their consistency with AnTT is expected, not proved. [doc] `rattle/docs/THREAT_MODEL.md:49`
- The adversary is the author of `proofs/`. Hostile source, specs and build files are out of scope. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:91`, `rattle/docs/THREAT_MODEL_DETAILS.md:97`
- An AI audit in December 2026 found about 40 front-end bugs and no miscompilation in a proved build's backend. It skipped AnTT and the x86 model. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:392`

## 13. Bootstrapping

Status: implemented; the final binary is unverified.

- AnTT runs a small compiler written in AnTT, which builds the first Rattle compiler. No prebuilt Rattle binary is needed. [doc] `rattle/README.md:15`, `rattle/bootstrap/README.md:18`
- Stage 5 must match stage 4 byte for byte. [doc] `rattle/bootstrap/README.md:16`
- The final executable is built without checking proofs and links AnTT. [doc] `rattle/bootstrap/README.md:31`
- A smaller `verified` compiler, without the prover, has a full verdict. `rattle` itself has a weaker one, with about 140 axioms for AnTT. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:51`, `rattle/docs/THREAT_MODEL_DETAILS.md:52`
- Recheck uses AnTT alone. By default one kernel runs; `KERNEL=both` is advised for releases. [doc] `rattle/bootstrap/recheck/README.md:15`
- The theorem doesn't cover stages 2 to 5. [doc] `rattle/bootstrap/recheck/README.md:38`
- Cost: 4 to 6 hours and 32 GiB from source. [doc] `rattle/README.md:31`

## 14. Caching and stale-cache faults

Status: implemented; the weakest documented part.

- AnTT has accepted false statements from stale files, for example after an allowed axiom changed. [doc] `rattle/docs/THREAT_MODEL.md:53`
- Over half of the known false acceptances came through the cache. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:387`
- 84 stale or differing answers are recorded besides those. [doc] `antt/docs/overview.md:80`
- The axiom list holds names, not statements. [doc] `antt/docs/what-accepted-says.md:9`
- Parts of the cache go by hashes shorter than SHA-256. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:224`
- Editing a file during a build can give a verdict about the older text. [doc] `rattle/docs/THREAT_MODEL.md:55`
- Users are told not to share caches with people or jobs they don't trust. [doc] `README.md:75`

## 15. Resource exhaustion and liveness

Status: a documented non-guarantee.

- A program that exhausts its stack satisfies any contract. [doc] `rattle/docs/THREAT_MODEL.md:15`
- Worked example: a body that always fails to allocate meets any `ensures`, even as `#[total]`. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:27`
- At O3 some short programs overflow at a recursion depth of about 100. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:23`
- Stack need varied 3x to over 10x between builds of one program. [doc] `rattle/compiler/backend/README.md:62`
- `#[total]` assumes no starved thread and excludes IO. [doc] `rattle/docs/THREAT_MODEL.md:13`
- A lost wake-up planted in the lock passed the standard library's proofs. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:256`
- No claim about time, memory use or side channels. [doc] `rattle/docs/THREAT_MODEL.md:17`
- Stating resource bounds in contracts is an open question. [doc] `README.md:83`
- The checker counts deterministic steps, the same on every machine, with 50,000,000 per task by default. [doc] `antt/docs/slow-checks.md:33`, `antt/docs/slow-checks.md:39`

## 16. Unproved builds

Status: implemented; documented as unsafe.

- `proved = False` guarantees nothing, and safe code can corrupt memory. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:38`
- A safe function's `requires` isn't checked in such a build: `vec::at` checks no bound, even called from a `.rs` file. [doc] `rattle/docs/THREAT_MODEL_DETAILS.md:354`
- A verified crate can't depend on an unproved one. [doc] `rattle/docs/GUIDE.md:33`

## 17. AI tooling

Status: implemented as two skills.

- `skills/rattle/SKILL.md` and `skills/antt/SKILL.md`, 248 and 258 lines. [code]
- "Expect twenty runs or more"; close goals one at a time. [doc] `skills/rattle/SKILL.md:22`
- Never pass by weakening a contract, strengthening `requires`, or adding `proved = False` or axioms. [doc] `skills/rattle/SKILL.md:24`
- A contract can be too weak and still prove, so break the body on purpose. [doc] `skills/rattle/SKILL.md:222`
- Large work: settle the claim, then test and time before proving. [doc] `skills/rattle/references/large.md:5`, `skills/rattle/references/large.md:6`
- Keep heuristics out of the proof: validate their result instead. [doc] `skills/rattle/references/large.md:8`
- A build reproves the whole edited crate, so split at about a thousand lines. [doc] `skills/rattle/references/large.md:11`
- These rules are advice. No tool was found that detects a weakened contract. [unverified]

## 18. Lessons for troth

References to our own files are to their state on 2026-12-28.

### Adopt

1. **Untrusted analysis, checked result.** Keep the type, borrow and proof-search code out of the trusted base (`rattle/compiler/borrowck/README.md:3`). A bug then costs a program, not a theorem.
2. **State the top theorem over core semantics alone.** `IsVerified` survives a flaw in the program logic (`rattle/logic/guarantees/README.md:3`).
3. **Specs can't import proofs** (`rattle/docs/THREAT_MODEL.md:3`). This makes "review only the contracts" true.
4. **Keep fault and abort apart in the semantics** (`rattle/logic/semantics/README.md:13`). `LANGUAGE_SPEC.md` puts exhaustion outside the semantics; an explicit abort outcome would let a theorem mention it.
5. **Name every goal after its operator and variable, and hand it named facts** (`rattle/compiler/proving/derivation/README.md:44`, `rattle/compiler/proving/derivation/README.md:80`). Agents can target `in_bounds-a`, not "goal 7".
6. **Deterministic step budgets, not wall-clock timeouts** (`antt/docs/slow-checks.md:33`).
7. **Recompute and compare at the last build step** (`rattle/compiler/backend/build/README.md:21`), so plans and object files need no trust.

### Adapt

1. **Contracts in the surface language, elaborated to Lean.** Rattle's clauses are raw AnTT, and legibility is an open problem for them (`README.md:82`). Keep our own syntax and offer a command that prints the resolved Lean statement; Rattle lists resolution as something it can't fully police (`rattle/docs/THREAT_MODEL_DETAILS.md:103`).
2. **Two dialects of checking, reversed default.** Keep run-time checks everywhere and let a proof remove them. Rattle drops the check and relies on the proof existing (`rattle/docs/GUIDE.md:199`, `rattle/docs/THREAT_MODEL_DETAILS.md:354`).
3. **Total spec operations need a warning.** `-` stopping at 0 misled people (`rattle/docs/THREAT_MODEL_DETAILS.md:119`). Our spec makes `a[i]` out of bounds equal 0 in clauses, which is the same class of trap. Emit a well-definedness obligation or a lint for unguarded indexing.
4. **Mutation check as a tool, not advice** (`skills/rattle/SKILL.md:222`). Break the body automatically and require the proof to fail.
5. **Use the Lean x86 model as a later target, not now.** It has no dependencies, but there is a toolchain gap, and hardware match is only tested (`x86-model/lean-toolchain:1`, `x86-model/x86/docs/CLAIM.md:16`).
6. **Separate `verified` compiler core.** A small certified path beside the full tool (`rattle/docs/THREAT_MODEL_DETAILS.md:51`) is a more reachable goal than verifying everything.

### Reject

1. **Writing our own proof kernel.** Four closed proofs of ⊥, from memoization and 32-bit truncation (`antt/docs/overview.md:79`, `antt/docs/soundness-record.md:63`, `antt/docs/soundness-record.md:66`). Use Lean's kernel and an independent rechecker. An elaborator still decides what a statement means, in Lean too (`antt/docs/overview.md:53`), so generate statements about the core program directly.
2. **A cached verdict as the verdict of record** (`rattle/docs/THREAT_MODEL_DETAILS.md:387`). Release verification starts from an empty cache, and the axiom report prints statements, not only names.
3. **An unspecified surface language.** Their audit found about 40 bugs there and none in the proved backend (`rattle/docs/THREAT_MODEL_DETAILS.md:392`). Give lowering a differential test against an independent interpreter from the first slice, and a formal source semantics early.
4. **Bare names in clause patterns that silently bind** (`rattle/docs/THREAT_MODEL.md:56`). Make it an error for a pattern binder to match a constant in scope. Blood changed the same corner silently, see `BLOOD_ANALYSIS.md`.
5. **Success output that hides vacuity.** If exhaustion satisfies every contract (`rattle/docs/THREAT_MODEL.md:15`), the verdict has to say so each time.
6. **Trusted foreign contracts without isolation** (`rattle/docs/THREAT_MODEL.md:45`). Taint any theorem that depends on one, and show the taint in the verdict.
