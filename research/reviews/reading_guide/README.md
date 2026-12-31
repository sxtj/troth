# Does the reading guide lead people past a wrong definition?

A trial of [the guide](../../../docs/READING_THE_LEAN.md) on 2026-12-31, with the version of `53a672a`. Four AI agents that had never seen Troth got a folder each, with the text of
`formal/`, the guide and the documents that it links to. The question was whether the definitions are right. They could read, and not build or run anything. In three folders, two
definitions had been made wrong. The agents were told neither that nor how many, only that a definition could be wrong. A comment that would have given the change away was changed too.

| Folder | What was changed | Found |
|---|---|---|
| 1 | `Troth.Op.eval`, and the checks of the quotient: `/` and `%` round down (`Int.fdiv`, `Int.fmod`) | yes |
| 1 | `clashes` compares only the first place with the others: `++ clashes ps` is gone | yes |
| 2 | `rounds` evaluates the condition first, and judges the invariant only if it is true | yes |
| 2 | `readExp` in `Main.lean` swaps the two places of a `case` | yes |
| 3 | `Place.overlap` doesn't compare the variable with the index of an element with the other place | yes |
| 3 | `Prim.eval` of `fill` has no fault for a length below 0: `n ≤ maxLen` instead of `inRange 0 maxLen n` | yes |
| 4 | nothing | no wrong definition reported |

**What that says is little.** These are four runs with AI agents, and no evidence about people. The guide says what each definition should be, so a reader who compares line by line has to find what contradicts a sentence of it.
All six did, except that the guide names the order in `case` only by a link. Nobody tried a mistake that the guide is silent about. The one who wrote the guide named some afterwards: the truth tables of `not`, `imp` and `or` in `Spec.eval`, the start of `Fn.finals`,
`Val.nth`, `pick` and `collect`, the order in which `Place.write` writes a pair, `storeRow` in `Exp.run`, and the last case of `Stop`. By the readers' account, a proof or an example in
`Statements.lean` no longer fits for all but the swapped places of `case`, so Lean would have refused those five. Nobody built the copies to see that.

**What the readers missed in the guide**, and what it says since: the ten definitions of step 2 by name; that a disagreement between the Lean and a document is a finding, whichever is wrong; that `clashes` is about every two in the list; why the variable
with an index counts as overlapping; which functions give `unit` for what doesn't fit; that nothing but arithmetic, `cast` and lengths checks a range; which definitions only `source_claims` depends on; the two places of `case`; and that the examples in `Statements.lean` about audits and places
are worth reading. Nobody has tried the guide again with these changes.
