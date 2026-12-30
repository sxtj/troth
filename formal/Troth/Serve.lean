import Troth.LowerSound

/-!
# A step function in a loop

A verified `step(state, input) -> (state, output)` is called once for each input. `serve` is that loop over a list of
inputs, and `serveOne` is one round of it. Nothing here reads or writes: whoever runs the loop on real input and output is
trusted to do what `serve` does. See `docs/design/EFFECTS.md`.
-/

namespace Troth.Src

/-- Whether `f` can be the step of a loop: it takes a state and an input, both by value, and returns the tuple of a new state
and an output. Both states have the same type. -/
def Fn.stepShape (f : Fn) : Bool :=
  match f.params, f.ret with
  | [s, _], .pair t (.pair _ .unit) => s == t && f.refs.isEmpty
  | _, _ => false

/-- Why a loop ended. -/
inductive Stop where
  /-- There are no more inputs. -/
  | finished
  /-- The state or the input doesn't have its type, or `requires` is false. The step wasn't called. -/
  | refused
  /-- The fuel was used up. -/
  | timeout
  /-- The step ended as `e`, which isn't a new state and an output. -/
  | failed (e : End)
  deriving Repr, DecidableEq

/-- One round: checks the types and `requires`, calls `f`, and gives the new state and the output. -/
def serveOne (S : Prog) (i : Nat) (f : Fn) (n : Nat) (s x : Val) : Except Stop (Val × Val) :=
  if f.admits true [s, x] then
    match runFn S n i [s, x] with
    | .done (.pair t (.pair y .unit)) [] => .ok (t, y)
    | .timeout => .error .timeout
    | e => .error (.failed e)
  else .error .refused

/-- Calls `f`, which is function `i` of `S`, once for each input, starting in the state `s`. Each call has the fuel `n`. The
result has the outputs up to the end of the loop, and why it ended. -/
def serve (S : Prog) (i : Nat) (f : Fn) (n : Nat) (s : Val) : List Val → List Val × Stop
  | [] => ([], .finished)
  | x :: xs =>
    match serveOne S i f n s x with
    | .ok (t, y) => let r := serve S i f n t xs; (y :: r.1, r.2)
    | .error e => ([], e)

/-- `ys` are outputs that the contract of `f` allows, call by call, for the first inputs in `xs`. -/
inductive Allowed (f : Fn) : Val → List Val → List Val → Prop where
  | nil {s xs} : Allowed f s xs []
  | step {s x t y xs ys} : argsFit [s, x] f.params = true → f.pre [s, x] → (Val.pair t (.pair y .unit)).hasTy f.ret = true →
      f.post [s, x] (.pair t (.pair y .unit)) [] → Allowed f t xs ys → Allowed f s (x :: xs) (y :: ys)

/-- What a step returns if its types are right. -/
theorem Fn.stepShape_result {f : Fn} (h : f.stepShape = true) {v : Val} {outs : List Val} (hv : v.hasTy f.ret = true)
    (ho : argsFit outs f.refs = true) : ∃ t y, v = .pair t (.pair y .unit) ∧ outs = [] := by
  unfold Fn.stepShape at h
  split at h
  next hr =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rw [h.2] at ho
    rw [hr] at hv
    cases outs <;> simp only [argsFit, Bool.false_eq_true] at ho
    rcases v with _ | _ | _ | ⟨t, _ | _ | _ | ⟨y, _ | _⟩ | _ | _⟩ | _ | _ <;> simp [Val.hasTy] at hv ⊢
  next => simp at h

theorem serveOne_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hs : f.stepShape = true) (n : Nat) (s x : Val) :
    match serveOne S i f n s x with
    | .ok (t, y) => argsFit [s, x] f.params = true ∧ f.pre [s, x] ∧ (Val.pair t (.pair y .unit)).hasTy f.ret = true ∧
        f.post [s, x] (.pair t (.pair y .unit)) []
    | .error e => e = .refused ∨ e = .timeout := by
  unfold serveOne
  by_cases hc : f.admits true [s, x] = true
  · obtain ⟨h1, h2⟩ := admits_iff.mp hc
    have r := source_sound h hf h1 h2 n
    simp only [hc, ite_true]
    cases hr : runFn S n i [s, x] with
    | done v outs =>
      rw [hr] at r
      obtain ⟨t, y, rfl, rfl⟩ := Fn.stepShape_result hs r.1 r.2.1
      exact ⟨h1, h2, r.1, r.2.2⟩
    | fault e | broken => rw [hr] at r; exact r.elim
    | timeout => exact .inr rfl
  · simp [hc]

/-- **A verified step in a loop.** If the checker accepts the program, then the contract of the step allows every output, and
the loop ends only after the last input, before a call that `requires` or the types refuse, or without fuel. If it comes to
the end, there is one output for each input. -/
theorem serve_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hs : f.stepShape = true) (n : Nat) (s : Val) (xs : List Val) :
    Allowed f s xs (serve S i f n s xs).1 ∧
      match (serve S i f n s xs).2 with
      | .finished => (serve S i f n s xs).1.length = xs.length
      | .refused => True
      | .timeout => True
      | .failed _ => False := by
  induction xs generalizing s with
  | nil => exact ⟨.nil, rfl⟩
  | cons x xs ih =>
    have r := serveOne_sound h hf hs n s x
    unfold serve
    cases ho : serveOne S i f n s x with
    | ok p =>
      rw [ho] at r
      obtain ⟨h1, h2, h3, h4⟩ := r
      obtain ⟨a, b⟩ := ih p.1
      refine ⟨.step h1 h2 h3 h4 a, ?_⟩
      revert b
      dsimp only
      split <;> simp
    | error e => rw [ho] at r; rcases r with rfl | rfl <;> exact ⟨.nil, trivial⟩

/-- **A loop around a step with a measure ends.** With enough fuel for each call, it gets through every finite list of inputs,
or up to the first call that is refused. -/
theorem serve_total {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hd : f.dec.isSome = true) (s : Val) (xs : List Val) : ∃ n, ∀ m, n ≤ m → (serve S i f m s xs).2 ≠ .timeout := by
  induction xs generalizing s with
  | nil => exact ⟨0, fun m _ => by simp [serve]⟩
  | cons x xs ih =>
    by_cases hc : f.admits true [s, x] = true
    · obtain ⟨h1, h2⟩ := admits_iff.mp hc
      obtain ⟨n, v, outs, hv, _⟩ := source_total h hf hd h1 h2
      have hr : ∀ m, n ≤ m → runFn S m i [s, x] = .done v outs := fun m hm => by
        rcases runFn_mono (S := S) hm i [s, x] with h | h
        · rw [hv] at h; cases h
        · rw [h, hv]
      -- What this round gives doesn't depend on the fuel any more.
      have same : ∀ m, n ≤ m → serveOne S i f m s x = serveOne S i f n s x := fun m hm => by
        simp only [serveOne, hr m hm, hv]
      cases ho : serveOne S i f n s x with
      | ok p =>
        obtain ⟨k, hk⟩ := ih p.1
        exact ⟨max n k, fun m hm => by simpa only [serve, same m (by omega), ho] using hk m (by omega)⟩
      | error e =>
        refine ⟨n, fun m hm => ?_⟩
        simp only [serve, same m hm, ho]
        rintro rfl
        simp only [serveOne, hc, ite_true, hv] at ho
        split at ho <;> simp_all
    · exact ⟨0, fun m _ => by simp [serve, serveOne, hc]⟩

end Troth.Src
