import Troth.Serve

/-!
What the review of the loop proved about `serve_sound` and `serve_total`. Nothing depends on this file. The other theorems of the review,
`serve_exact`, `never_refused` and `linked_enough`, are in `Serve.lean` and `Link.lean` now.

    cd formal && lake env lean ../research/reviews/serve/Loop.lean      # prints the axioms
-/

namespace Troth.Src

/-- The conclusions of `serve_sound` and `serve_total` hold for a loop that refuses everything. -/
def never : List Val → List Val × Stop | [] => ([], .finished) | _ => ([], .refused)

theorem never_sound (f : Fn) (s : Val) (xs : List Val) :
    Allowed f s xs (never xs).1 ∧
      match (never xs).2 with
      | .finished => (never xs).1.length = xs.length
      | .refused => True
      | .timeout => True
      | .failed _ => False := by
  cases xs <;> exact ⟨.nil, by simp [never]⟩

theorem never_total (xs : List Val) : (never xs).2 ≠ .timeout := by cases xs <;> simp [never]

end Troth.Src

#print axioms Troth.Src.never_sound
#print axioms Troth.Src.never_total
