# Threat model

What could make `troth prove` say "verified" about a program that breaks its contract, and what stands in the way.

## Who we defend against

- **A wrong or malicious proof producer.** People, search code or language models may write programs,
  invariants, hints and certificates. None of them can make `trothck` accept a false obligation, as long as the
  trusted parts below are right.
- **Somebody who weakens a contract** that they can't prove. `--approved` finds that, if they can't change the approved file.
- **A mistaken author**, whose contract is weaker than intended. We can only help: see "Specifications".

We don't defend against someone who can replace the `trothck` binary, the Lean toolchain or the compiler.

## Paths to a wrong verdict

| Path | Defence | Left over |
|---|---|---|
| The certificate is wrong | `Cert.check_sound` | Lean's kernel, compiler and runtime |
| The obligation is wrong, or doesn't match the program | Computed in the checker; `Fn.obs_sound` | same |
| Lowering to core changes the meaning of the program | `source_sound`, `source_run` | same |
| Lowering changes the meaning of a `prove` or an invariant | `source_claims` | same |
| The source semantics isn't what we mean | It runs, and is compared with a second interpreter | Both may share a misunderstanding |
| The compiler builds, prints or `trothck` reads the wrong source tree | Differential tests on generated programs | **Not proved** |
| The tool misreports the checker's answer | Exit codes other than 0 and 1 are errors; verdicts must match the exit code | Tested only |
| `trothck` is missing or crashes | `prove` fails with an error and never falls back | |
| The source looks different in an editor or terminal from what the compiler reads | Control characters and text direction marks are errors; messages filter them | Look-alike letters can't occur outside comments |
| A contract was made weaker, so "verified" is about less than somebody approved | `troth prove --approved`: `trothck` proves that the approved contract still follows. The front end looks for functions that are gone or may not return, and for changed types | That check and the functions that it adds are **tested, not proved**. Whoever can change the approved file, `trothck` or what runs the check gets past it. So does a wrong program that no longer calls the approved function |
| A file of the program is left out, or another one than expected is read | The answer, the JSON and the manifest list every file, the manifest with hashes. A name that is missing or defined twice is an error | A file that no other one needs is missed only by who reads the list. That the list is right is **tested, not proved** |
| Evidence of another program is taken for this one's | Earlier evidence is deleted first; the manifest has hashes | It isn't signed |
| An old proof is used for a new program | `TROTH_CACHE` keeps certificates and never verdicts. `trothck` checks all of them in every run | Somebody who can write that file can make `troth` take any amount of time, or end with exit code 2 for a right program. A program may verify only with it, so release without |
| The processor, OS or compiler is wrong | None | Assumed |

## Paths to a native program that does something else

`troth build` makes a program only from a source that was accepted, but nothing is proved about the way from core to that program. A bug in
`native.rs`, what it uses (`unread.rs`, `sink.rs`), its runtime, `rustc`, LLVM or the linker can make it break a proved contract. What stands in the way are tests against the
Lean semantics, and the checks that stay in the program.

## Specifications

A proof is only as good as the contract. The tools point out some common traps, and none of this is a proof:

- `prove` runs functions on sample inputs and reports how many satisfied `requires`, with a warning if none did, or if no
  run of a `partial` function finished;
- it also warns if the search finds a contradiction in `requires`, but it doesn't find all of them;
- code after a `return` is an error, since a claim there would never be looked at;
- a bare `mut` parameter in `ensures` is an error, because it could mean two things;
- `a[i]` out of bounds in a specification is 0, not an error, so a missing guard can hide a mistake.

Mutation tests check that our own example contracts reject broken implementations.

## Denial of service

A program or certificate can make the search or the checker slow, or exhaust its stack. That must end as "not
verified". The search counts steps and has a depth limit.

## Untrusted source

`troth run` interprets the program. The language has no file, network or foreign calls, so a program can use
only time and memory. `troth serve` and native programs with `step` also read standard input and write standard output. What they read is only ever
bytes for `step`, whose contract has to hold for any. What they write can control a terminal, as with every other program. `troth build` gives `rustc` a text in which names from the source are only in escaped strings.
