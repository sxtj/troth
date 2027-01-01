# 22. Certificates are kept between runs, and always checked again

**Decision.** If `TROTH_CACHE` names a file, `troth prove`, `troth build` and `troth serve` keep the certificates there that `trothck` accepted, and try them before they search. Without it, nothing is kept. `trothck check` still checks the whole program in every run, and its exit code decides, as before. Nothing in `formal/` or `crates/prover` changed.
[The older design](../design/PROOF_CACHE.md) has the measurements that it began with, and [the log](../../research/LOG.md#28-which-certificates-still-fit-after-an-edit) the ones that decided how.

**Why.** For the [JSON parser](../design/JSON.md), the search was about 80 % of the time, and after each change to one function all of it ran again.

**How.**

- **A certificate comes with the facts that it needs, and no others.** So it still fits if something else is known too, or in another order. Each fact is stored as a hash of its text without the numbers of the variables, and these numbers, and the place where it was. That is tried first, so a program that didn't change gets the same certificates back.
- **Variables are paired.** An edit gives all later variables other numbers. So the goal is laid on the goal, which pairs some variables, then the needed fact with the fewest candidates, and so on. What is left open is guessed, and a wrong guess is noticed.
- **The Rust copy of the checker tries it**, like a certificate that the search has just found. If it doesn't fit, the next one is tried, and then the search runs.
- **If `trothck` refuses the result or ends without one**, and a certificate came from the file, `troth` says so, and the proof starts again without the file. Those that were refused are dropped from it, or all that were used if there was no answer and the second try gets one. So a damaged file can't keep a right program from being accepted.
- **One file for all programs**, with the newest certificates first. Above 64 MB, the oldest are dropped. It is read once more when the proof is done, because another `troth` may have written it, and the new one is written beside it under a random name and then moved over it. Anything that isn't a cache is an error, and stays as it is. A read-only cache is used and not changed.
- **Failures aren't kept.** A certificate is stored only after `trothck` has accepted it, also if the rest of the program isn't proved.

**Trusted in addition.** Nothing. `source_sound` holds for every list of certificates, so it doesn't matter where they come from.

**Why not by default.** A certificate can still fit where the search of today finds nothing. So a program can verify with the file and not without it, and a search that got worse can go unnoticed. Whoever sets the variable knows that, and tests, CI and releases run without.

**Alternatives.** A hash of the whole obligation: misses everything after the edit in the function that was edited, up to 23 of about 155 seconds of search for a small edit in the JSON parser. Numbering the variables by their first use: enough for an edit that adds facts, and not for a call or a loop, which adds variables that something is known about. The certificates of the last run with
all numbers moved by the same amount: as good after small edits, and a little worse after a large one. It needs all facts of the last run, and the names of functions. Keeping verdicts: [never](../design/PROOF_CACHE.md#what-has-to-be-proved).

**Given up.** `troth mutate` doesn't use it, because more mutants would be proved on a computer that has seen them. Two processes that write in the same moment keep only the certificates of the last one. A file that somebody made on purpose can use up the memory that `troth` may take, so that it ends with exit code 2, also for a right program. It can also take any amount of time, because `TROTH_SECONDS` only limits `trothck`. Nothing limits what a certificate may cost when it is tried: nothing wrong is accepted, it helps to run without the file, and nobody else can write it unless it is shared. A `troth` that is killed while it writes leaves a file `CACHE.` with a random name.

**Review.** [An AI agent](../../research/reviews/cache/README.md) tried to break this. It found no way to have a wrong program accepted. It did find certificates that were never found again, a file that could be overwritten, and the cost of a file made on purpose. The first two are fixed, and it has looked at the fixes too.

**Revisit** if `trothck check`, sample runs and the search for contracts that nothing satisfies, which are most of what is left, take too long. Or if somebody wants to share the file: it tells others what was proved, and certificates from strangers can waste time and memory. Then trying one needs a limit.
