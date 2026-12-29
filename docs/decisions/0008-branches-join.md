# 8. Branches join after an `if`

**Decision.** The code after an `if` is walked once. If both branches can reach it, each variable that they left
with different values gets a new logical variable. Implications under the condition and under its negation say what
each branch learned and which value the new variable has. CORE.md has the rule. It always applies. If only one branch
reaches the end, there is nothing to join.

**Why.** The obligations used to double with every `if`: ten in a row gave 2,046, and twenty were out of reach. Now
ten give 20 and forty give 80.

**How.** `join_sound` in `SymExec.lean`: whichever side was taken, the joined state describes the store. The facts of
the other side hold because their condition is false. The generator compares the two values of every variable in
scope, so the proof needs nothing about which variables a statement can change. The walk returns the state at the end
instead of taking the rest of the code as an argument.

What a branch learned is one implication for up to 256 facts and not one per fact. With one per fact, a chain of
30 `else if`s repeated every condition around every fact, and the search took over a hundred times as many steps. The
facts form a balanced tree, because the search refuses formulas that are nested more than 1,000 deep: with a list, a
branch with that many facts made everything after it fail.

**What the search does with it.** It splits on the condition itself, which settles everything under it at once, and
takes the last `if` first. Before it splits, it compares the new variable with both values that it can have. That
gives bounds such as `n <= old n + 1`, so a row of counters doesn't need a case for every path. None of this is
trusted.

**Costs.** One proof now needs the cases that used to be spread over many obligations. Two kinds of programs verified
before and don't any more: eight or more `if`s in a row that each change an array element, with a claim about the
whole array at the end, and two chains of 30 `else if`s in a row that add to the same variable. A `prove` in between
helps in both cases. Single `if`s with hundreds of calls or arms fail too (KNOWN_LIMITATIONS.md). Shorter chains
verify, but take longer than before (BENCHMARKS.md). Messages show facts with the condition that they hold under.

A fixed rule for when to walk the rest twice could avoid some of this, for example before a short rest. We left it
out: on programs of the size of the examples the difference is a few milliseconds.

**Revisit** if programs that change arrays in many branches matter. If one branch stores an element and the other
doesn't, the join could be a store of an unknown element, which should be easier to search than two arrays.
