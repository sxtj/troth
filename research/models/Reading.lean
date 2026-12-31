import Lean
import Main

/-! What has to be read to know what the theorems say, for docs/READING_THE_LEAN.md. Nothing here is part of the proofs. To
repeat, in `formal/` after `lake build`: `lake env lean ../research/models/Reading.lean`. It ends with an error if a name in the
guide doesn't exist, or if the guide leaves out a definition of the first two lists.

It starts with the theorems that `Statements.lean` names after an `@`, and follows the types of everything and the bodies of
definitions, but no proofs. A constant that Lean made (a constructor, a field, a derived instance) counts as the declaration in
whose text it is. A `match` has no text of its own. It is followed and not counted, because Lean uses one for several definitions. -/

open Lean Elab Command

namespace Reading

/-- `trothck` evaluates these on the program that it has, and they stand only to the left of an arrow. Whatever they are, the
theorem holds for the programs for which they came out as it says. So nobody has to read them to know what is claimed. `Cert` is
here because `cs` is used for nothing else than to call them. -/
def computed : List Name := [``Troth.Src.Prog.check, ``Troth.Src.Prog.lower, ``Troth.Prog.ok, ``Troth.Prog.check, ``Troth.Cert.check,
  ``Troth.Fn.obs, ``Troth.Cert]

/-- Each list has what the ones before it don't have. Together they are all theorems in `Statements.lean`. -/
def groups : List (String × List Name) := [
  ("1. A verified program", [``Troth.Src.runFn_mono, ``Troth.Src.source_sound, ``Troth.Src.source_claims, ``Troth.Src.source_total]),
  ("2. A step function in a loop", [``Troth.Src.serve_sound, ``Troth.Src.serve_exact, ``Troth.Src.serve_total, ``Troth.Src.linked_enough]),
  ("3. `trothck run`", [``Troth.Src.source_run]),
  ("4. Core", [``Troth.verified_sound, ``Troth.verified_claims, ``Troth.verified_total, ``Troth.type_safety, ``Troth.erasure,
    ``Troth.Cert.check_sound, ``Troth.Fn.obs_sound, ``Troth.wp_safe])]

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def ours (env : Environment) (c : Name) : Bool := let m := moduleOf env c; m.getRoot == `Troth || m == `Main

/-- What `c` mentions. A `partial def` is opaque for the kernel, and its code is in `_unsafe_rec`. -/
def mentions (env : Environment) (c : Name) : List Name :=
  match env.find? c with
  | none => []
  | some (.thmInfo i) => i.type.getUsedConstants.toList
  | some (.inductInfo i) => i.type.getUsedConstants.toList ++ i.ctors
  | some i =>
    let code := (env.find? (c.str "_unsafe_rec")).getD i
    (i.type.getUsedConstants ++ ((code.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList

/-- Theorems are only followed if they are where it starts. -/
partial def reach (env : Environment) (stop : List Name) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | c :: todo =>
    let next := (mentions env c).filter fun d =>
      ours env d && !seen.contains d && !stop.contains d && !(env.find? d matches some (.thmInfo _))
    reach env stop (next.eraseDups ++ todo) (next.foldl .insert seen)

structure Decl where
  file : Name
  first : Nat
  last : Nat
  name : Name
  deriving BEq

def range? (c : Name) : CommandElabM (Option (Nat × Nat)) := do
  return (declRangeExt.find? (level := .server) (← getEnv) c).map fun r => (r.range.pos.line, r.range.endPos.line)

/-- All declarations that no other one contains. -/
def sources : CommandElabM (List Decl) := do
  let env ← getEnv
  let mut all : Array Decl := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Troth || m == `Main then
      for c in data.constNames do
        if let some (a, b) ← range? c then all := all.push ⟨m, a, b, c⟩
  -- The longest first, and the shortest name of those with the same text.
  let sorted := all.qsort fun x y => let (n, k) := (x.last - x.first, y.last - y.first)
    n > k || n == k && x.name.toString.length < y.name.toString.length
  let mut out : Std.HashMap Name (List Decl) := {}
  for d in sorted do
    let ds := out.getD d.file []
    unless ds.any fun e => e.first ≤ d.first && d.last ≤ e.last do out := out.insert d.file (d :: ds)
  return out.toList.flatMap (·.2)

def toSource (all : List Decl) (cs : NameSet) : CommandElabM (List Decl) := do
  let env ← getEnv
  let mut out := []
  for c in cs.toList do
    match ← range? c with
    | some (a, b) =>
      let some d := all.find? fun d => d.file == moduleOf env c && d.first ≤ a && b ≤ d.last | throwError "no source: {c}"
      out := d :: out
    -- Such as `match_1`, or `brecOn` of a type.
    | none => unless c.isInternalDetail || env.find? c.getPrefix matches some (.inductInfo _) | some (.ctorInfo _) do
        throwError "neither from the source nor made by Lean: {c}"
  return (out.eraseDups.toArray.qsort fun x y => x.first < y.first).toList

def sorted (ns : List Name) : List Name := ns.eraseDups.mergeSort fun a b => a.toString ≤ b.toString

def short (n : Name) : String := (n.replacePrefix `Troth.Src .anonymous).toString

def report (title : String) (ds : List Decl) (names : Bool := true) : CommandElabM Unit := do
  let mut text := s!"{title}: {ds.length} declarations, {(ds.map fun d => d.last + 1 - d.first).sum} lines"
  for file in sorted (ds.map (·.file)) do
    let here := ds.filter (·.file == file)
    text := text ++ s!"\n  {file}: {here.length} declarations, {(here.map fun d => d.last + 1 - d.first).sum} lines"
    if names then text := text ++ s!"\n    {" ".intercalate (here.map (short ·.name))}"
  logInfo text

/-- Nothing that is read may mention something of `computed`, and neither may the conclusion of a theorem. -/
def checkComputed (roots : List Name) (seen : NameSet) : CommandElabM Unit := do
  let env ← getEnv
  for c in seen.toList do
    for d in mentions env c do if computed.contains d then throwError "{c} mentions {d}"
  for c in roots do
    let some i := env.find? c | throwError "no {c}"
    let conclusion ← liftTermElabM <| Meta.forallTelescope i.type fun _ e => return e.getUsedConstants
    for d in conclusion do if computed.contains d then throwError "the conclusion of {c} mentions {d}"

/-- One word in code font in the guide, and not from the Lean: from Troth programs, the command line, or a variable. -/
def words : List String := ["requires", "ensures", "invariant", "decreases", "old", "i8", "example", "swap", "step", "troth", "trothck", "total", "partial", "check",
  "types", "core", "vcgen", "run", "refute", "Troth", "Troth.Src", "S", "a", "cs", "i", "n", "k", "g", "lo", "hi", "start",
  "return", "none", "true", "false"]

/-- The names that the guide mentions. `x` stands for `Troth.Src.x`, or for an `x` in `Main.lean` or in Lean's library. Everything else has
its full name, so that `Troth.Fn.post` isn't taken for `Troth.Src.Fn.post`. A word can also be a constructor or a field of one of `types`. -/
def guideNames (types : List Name) : CommandElabM (List Name) := do
  let env ← getEnv
  let every2 {α : Type} (first : Nat) (xs : List α) : List α := (xs.zipIdx.filter (·.2 % 2 == first)).map (·.1)
  let text := "".intercalate (every2 0 ((← IO.FS.readFile "../docs/READING_THE_LEAN.md").splitOn "```"))
  let mut out := []
  let mut other := []
  let mut bad := []
  for s in (every2 1 (text.splitOn "`")).eraseDups do
    if words.contains s then continue
    if !(s.toList.all fun c => c.isAlphanum || "._?!'«»".contains c) || [".lean", ".md", ".rs", ".sh"].any (s.endsWith ·) then other := s :: other; continue
    let found := [`Troth.Src ++ s.toName, s.toName].filter fun n => env.contains n && [`Troth, `Main, `Init].contains (moduleOf env n).getRoot
    match found with
    | [n] => out := n :: out
    | [] => unless types.any fun t => env.contains (t ++ s.toName) do bad := s :: bad
    | _ => bad := s!"{s} (which of {found}?)" :: bad
  unless bad.isEmpty do throwError "the guide mentions what doesn't exist: {bad.reverse}"
  logInfo m!"{out.length} names in the guide exist. Not looked at: {other.reverse}"
  return out

run_cmd do
  let env ← getEnv
  let named := ((← IO.FS.readFile "Statements.lean").splitOn "\n  @").drop 1 |>.map fun s => (s.splitOn "\n").head!.toName
  unless sorted named == sorted (groups.flatMap (·.2)) do
    throwError "the theorems in Statements.lean aren't those in `groups`: {named}"
  let all ← sources
  let mut lists : List (List Decl) := []
  for (title, roots) in groups do
    let seen := reach env computed roots
    checkComputed roots seen
    let ds := (← toSource all seen).filter fun d => !lists.any (·.contains d)
    report title ds
    lists := lists ++ [ds]
  report "Everything, with what `trothck` evaluates" (← toSource all (reach env [] (groups.flatMap (·.2)))) (names := false)
  report "The reader of trees in Main.lean" ((← toSource all ((reach env [] [``load]).insert ``load)).filter (·.file == `Main))
  let toRead := (lists.take 2).flatten.map (·.name)
  -- If the closure lost something, these would be the first to go.
  for c in [``Troth.Src.Place.overlap, ``Troth.Src.judge, ``Troth.allInRange, ``Troth.Src.Allowed] do
    unless toRead.contains c do throwError "{c} is missing"
  let names ← guideNames toRead
  let left := toRead.filter (!names.contains ·)
  unless left.isEmpty do throwError "the guide doesn't mention {left}"

end Reading
