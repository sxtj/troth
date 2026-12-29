# 11. Contracts inside of functions mean something in the source

**Decision.** `Source.lean` defines two kinds of runs. A normal one ignores contracts. An audited one evaluates the types
and `requires` when a function is called, the type and `ensures` when it returns, every `prove`, and the invariant of a
loop whenever the loop is about to evaluate its condition. It ends as `broken` at the first that is false. `source_claims` says that no audited run of an accepted
program is `broken`, and that it does what the program does.

**Why.** Until now the theorems about source programs mentioned only `requires` and `ensures` of the function that is
run. A lowering that turned every `prove` into `true` passed all of them, and `prove x == 7` would have been accepted. A
review found this gap.

**How.** Core didn't change. Its steps never looked at contracts, but every configuration of a verified run already
satisfied a weakest precondition that includes them (`Config.safe`), so `verified_claims` was a short proof. The
simulation of the lowering has one more case: where the source is `broken`, core comes to the same contract and it is
false there. For `old(x)` it had to know that the entry values of parameters survive in core, which nothing said before.

The first version didn't look at the types of arguments or at `ensures` of inner calls. A reviewer showed that these
didn't follow from what was stated, although the checker demands them.

**Alternatives.** A second evaluator only for audited runs would have been simpler to add, but the language would have
had two definitions that somebody must compare. A `prove` that faults in every run would need no second kind of run, but
contracts would stop being free: a `forall` over an array would run in every program.

**Costs.** One parameter more in `Exp.run`, and one outcome more in everything that is said about runs.

**Not covered.** The values of `decreases`. That functions return is proved, that a measure of the source goes down
isn't stated. Contracts that no run reaches can say anything.

**Revisit** if `ghost` variables or lemmas are added. They would need values in audited runs that normal runs don't have.
