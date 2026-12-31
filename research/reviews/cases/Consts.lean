import Lean
import Troth
/-! Prints every constant of the project with a hash of its type, and of its value if it isn't a proof. Two versions can be compared with `diff`:

    (cd formal && lake env lean ../research/reviews/cases/Consts.lean | sort) > now
-/
open Lean

run_cmd do
  let env ← getEnv
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless m.getRoot == `Troth do continue
    for c in data.constants do
      let value := match c with
        | .defnInfo d => toString d.value.hash
        | .thmInfo _ => "proof"
        | .opaqueInfo d => s!"opaque {d.value.hash}"
        | .axiomInfo _ => "AXIOM"
        | _ => "-"
      IO.println s!"{m} {c.name} {c.type.hash} {value}"
