import Troth

/-!
# `trothck`

The command line around `Prog.check`. The format is described in `docs/specification/CORE.md`.
Reading the core text is trusted: a program that is read wrongly is a different program. Reading
certificates is not, because `Cert.check` judges whatever was read.
-/

open Troth

inductive Sexpr where
  | atom (s : String)
  | list (xs : List Sexpr)
  deriving Inhabited

partial def Sexpr.text : Sexpr → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map Sexpr.text) ++ ")"

abbrev Read := Except String

/-- Reads every S-expression in a text. -/
def parse (s : String) : Read (List Sexpr) := do
  let mut stack : List (Array Sexpr) := []
  let mut top : Array Sexpr := #[]
  let mut atom := ""
  for c in (s.push ' ').toList do
    if c == '(' || c == ')' || c.isWhitespace then
      if atom != "" then
        top := top.push (.atom atom)
        atom := ""
      if c == '(' then
        stack := top :: stack
        top := #[]
      else if c == ')' then
        match stack with
        | [] => throw "unmatched )"
        | t :: r =>
          top := t.push (.list top.toList)
          stack := r
    else
      atom := atom.push c
  unless stack.isEmpty do throw "unclosed ("
  return top.toList

def bad {α : Type} (what : String) (s : Sexpr) : Read α :=
  .error s!"bad {what}: {(s.text.take 200)}"

def nat : Sexpr → Read Nat
  -- `toNat?` and `toInt?` alone would also accept `1_000`.
  | .atom a => match if a.all Char.isDigit then a.toNat? else none with
    | some n => .ok n
    | none => bad "number" (.atom a)
  | s => bad "number" s

def int : Sexpr → Read Int
  | .atom a => match if a.all (fun c => c.isDigit || c == '-') then a.toInt? else none with
    | some n => .ok n
    | none => bad "integer" (.atom a)
  | s => bad "integer" s

def list : Sexpr → Read (List Sexpr)
  | .list xs => .ok xs
  | s => bad "list" s

def readTy : Sexpr → Read Ty
  | .list [.atom "int", lo, hi] => return .int (← int lo) (← int hi)
  | .list [.atom "arr", lo, hi] => return .arr (← int lo) (← int hi)
  | s => bad "type" s

def op? : String → Option Op
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | "mod" => some .mod
  | _ => none

def cmp? : String → Option Cmp
  | "le" => some .le
  | "lt" => some .lt
  | "eq" => some .eq
  | _ => none

partial def readAExp : Sexpr → Read AExp
  | .list [.atom "var", x] => return .var (← nat x)
  | .list [.atom "cast", lo, hi, a] => return .cast (← int lo) (← int hi) (← readAExp a)
  | .list [.atom "len", a] => return .len (← readAExp a)
  | .list [.atom "idx", a, i] => return .idx (← readAExp a) (← readAExp i)
  | .list [.atom o, lo, hi, a, b] =>
    match op? o with
    | some op => return .bin op (← int lo) (← int hi) (← readAExp a) (← readAExp b)
    | none => bad "expression" (.atom o)
  | .atom a => return .lit (← int (.atom a))
  | s => bad "expression" s

partial def readBExp : Sexpr → Read BExp
  | .atom "true" => return .lit true
  | .atom "false" => return .lit false
  | .list [.atom "var", x] => return .var (← nat x)
  | .list [.atom "not", a] => return .not (← readBExp a)
  | .list [.atom "and", a, b] => return .and (← readBExp a) (← readBExp b)
  | .list [.atom "or", a, b] => return .or (← readBExp a) (← readBExp b)
  | .list [.atom c, a, b] =>
    match cmp? c with
    | some c => return .cmp c (← readAExp a) (← readAExp b)
    | none => bad "condition" (.atom c)
  | s => bad "condition" s

partial def readTerm : Sexpr → Read Term
  | .list [.atom "var", x] => return .var (← nat x)
  | .list [.atom "bvar", i] => return .bvar (← nat i)
  | .list [.atom "len", a] => return .len (← readTerm a)
  | .list [.atom "sel", a, i] => return .sel (← readTerm a) (← readTerm i)
  | .list [.atom "upd", a, i, v] => return .upd (← readTerm a) (← readTerm i) (← readTerm v)
  | .list [.atom o, a, b] =>
    match op? o with
    | some op => return .bin op (← readTerm a) (← readTerm b)
    | none => bad "term" (.atom o)
  | .atom a => return .lit (← int (.atom a))
  | s => bad "term" s

partial def readForm : Sexpr → Read Form
  | .atom "true" => return .lit true
  | .atom "false" => return .lit false
  | .list [.atom "aeq", a, b] => return .aeq (← readTerm a) (← readTerm b)
  | .list [.atom "perm", a, b] => return .perm (← readTerm a) (← readTerm b)
  | .list [.atom "hasty", t, ty] => return .hasTy (← readTerm t) (← readTy ty)
  | .list [.atom "not", p] => return .not (← readForm p)
  | .list [.atom "and", p, q] => return .and (← readForm p) (← readForm q)
  | .list [.atom "or", p, q] => return .or (← readForm p) (← readForm q)
  | .list [.atom "imp", p, q] => return .imp (← readForm p) (← readForm q)
  | .list [.atom "all", lo, hi, p] => return .all (← readTerm lo) (← readTerm hi) (← readForm p)
  | .list [.atom c, a, b] =>
    match cmp? c with
    | some c => return .cmp c (← readTerm a) (← readTerm b)
    | none => bad "formula" (.atom c)
  | s => bad "formula" s

partial def readStmt : Sexpr → Read Stmt
  | .list [.atom "skip"] => return .skip
  | .list [.atom "assign", l, x, e] => return .assign (← nat l) (← nat x) (← readAExp e)
  | .list [.atom "assignb", l, x, b] => return .assignB (← nat l) (← nat x) (← readBExp b)
  | .list [.atom "store", l, a, i, e] =>
    return .store (← nat l) (← nat a) (← readAExp i) (← readAExp e)
  | .list [.atom "fill", l, a, e, n] =>
    return .fill (← nat l) (← nat a) (← readAExp e) (← readAExp n)
  | .list [.atom "seq", s, t] => return .seq (← readStmt s) (← readStmt t)
  | .list [.atom "ite", l, b, s, t] =>
    return .ite (← nat l) (← readBExp b) (← readStmt s) (← readStmt t)
  | .list [.atom "while", l, b, inv, s] =>
    return .while (← nat l) (← readBExp b) (← readForm inv) none (← readStmt s)
  | .list [.atom "while", l, b, inv, .list [.atom "dec", t], s] =>
    return .while (← nat l) (← readBExp b) (← readForm inv) (some (← readTerm t)) (← readStmt s)
  | .list [.atom "assert", l, b] => return .assert (← nat l) (← readBExp b)
  | .list [.atom "prove", l, p] => return .prove (← nat l) (← readForm p)
  | .list [.atom "call", l, xs, f, args] =>
    return .call (← nat l) (← (← list xs).mapM nat) (← nat f) (← (← list args).mapM readAExp)
  | .list [.atom "ret", l, es] => return .ret (← nat l) (← (← list es).mapM readAExp)
  | s => bad "statement" s

def readVars (kind : String) : Sexpr → Read (List (Var × Ty))
  | .list (.atom k :: ds) => do
    unless k == kind do bad kind (.atom k)
    ds.mapM fun
      | .list [x, t] => return (← nat x, ← readTy t)
      | s => bad "declaration" s
  | s => bad kind s

def readFn : Sexpr → Read Fn
  | .list (.atom "fn" :: .atom name :: ps :: ls :: rs :: .list [.atom "req", p] ::
      .list [.atom "ens", q] :: rest) => do
    let (dec, body) ← match rest with
      | [.list [.atom "dec", r, t], b] => pure (some (← nat r, ← readTerm t), b)
      | [b] => pure (none, b)
      | _ => bad "function" (.atom name)
    return { name, params := ← readVars "params" ps, locals := ← readVars "locals" ls,
             rets := ← readVars "rets" rs, req := ← readForm p, ens := ← readForm q, dec,
             body := ← readStmt body }
  | s => bad "function" s

def readProg (text : String) : Read Prog := do
  match ← parse text with
  | [.list (.atom "program" :: fs)] => fs.mapM readFn
  | _ => throw "expected one (program ..)"

def readLemma : Sexpr → Read Lemma
  | .list [.atom "selupd", a, i, v, j] =>
    return .selUpd (← readTerm a) (← readTerm i) (← readTerm v) (← readTerm j)
  | .list [.atom "div", a, d] => return .div (← readTerm a) (← int d)
  | .list [.atom "congsel", a, i, j] => return .congSel (← readTerm a) (← readTerm i) (← readTerm j)
  | .list [.atom "congarr", a, b, i] => return .congArr (← readTerm a) (← readTerm b) (← readTerm i)
  | .list [.atom "mulmono", a, b, c] => return .mulMono (← readTerm a) (← readTerm b) (← readTerm c)
  | .list [.atom "aeqrefl", a] => return .aeqRefl (← readTerm a)
  | .list [.atom "divvar", a, d] => return .divVar (← readTerm a) (← readTerm d)
  | .list [.atom "selout", a, i] => return .selOut (← readTerm a) (← readTerm i)
  | .list [.atom "aeqtrans", a, b, c] => return .aeqTrans (← readTerm a) (← readTerm b) (← readTerm c)
  | .list [.atom "aeqext", a, b] => return .aeqExt (← readTerm a) (← readTerm b)
  | .list [.atom "permeq", a, b] => return .permEq (← readTerm a) (← readTerm b)
  | .list [.atom "permtrans", a, b, c] => return .permTrans (← readTerm a) (← readTerm b) (← readTerm c)
  | .list [.atom "permlen", a, b] => return .permLen (← readTerm a) (← readTerm b)
  | .list [.atom "permswap", a, i, j] => return .permSwap (← readTerm a) (← readTerm i) (← readTerm j)
  | s => bad "lemma" s

partial def readCert : Sexpr → Read Cert
  | .list (.atom "lin" :: cs) => do
    return .lin (← cs.mapM fun
      | .list [i, k] => return (← nat i, ← int k)
      | s => bad "multiplier" s)
  | .list [.atom "contra", i, j] => return .contra (← nat i) (← nat j)
  | .list [.atom "expand", i, c] => return .expand (← nat i) (← readCert c)
  | .list [.atom "cases", i, c, d] => return .cases (← nat i) (← readCert c) (← readCert d)
  | .list [.atom "split", p, c, d] => return .split (← readForm p) (← readCert c) (← readCert d)
  | .list [.atom "inst", i, t, c] => return .inst (← nat i) (← readTerm t) (← readCert c)
  | .list [.atom "skolem", i, c] => return .skolem (← nat i) (← readCert c)
  | .list [.atom "elem", i, t, c] => return .elem (← nat i) (← readTerm t) (← readCert c)
  | .list [.atom "lem", l, c] => return .lem (← readLemma l) (← readCert c)
  | s => bad "certificate" s

/-- An unreadable certificate is an absent one. -/
def readCerts (text : String) : Read (List (Option Cert)) := do
  match ← parse text with
  | [.list (.atom "certs" :: cs)] => return cs.map fun s => (readCert s).toOption
  | _ => throw "expected one (certs ..)"

/-! ## Printing -/

def Troth.Op.text : Op → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .mod => "mod"

def Troth.Cmp.text : Cmp → String
  | .le => "le"
  | .lt => "lt"
  | .eq => "eq"

def Troth.Ty.text : Ty → String
  | .int lo hi => s!"(int {lo} {hi})"
  | .arr lo hi => s!"(arr {lo} {hi})"

def Troth.Term.text : Term → String
  | .lit n => toString n
  | .var x => s!"(var {x})"
  | .bvar i => s!"(bvar {i})"
  | .bin op a b => s!"({op.text} {a.text} {b.text})"
  | .len a => s!"(len {a.text})"
  | .sel a i => s!"(sel {a.text} {i.text})"
  | .upd a i v => s!"(upd {a.text} {i.text} {v.text})"

def Troth.Form.text : Form → String
  | .lit b => toString b
  | .cmp c a b => s!"({c.text} {a.text} {b.text})"
  | .aeq a b => s!"(aeq {a.text} {b.text})"
  | .perm a b => s!"(perm {a.text} {b.text})"
  | .hasTy t ty => s!"(hasty {t.text} {ty.text})"
  | .not p => s!"(not {p.text})"
  | .and p q => s!"(and {p.text} {q.text})"
  | .or p q => s!"(or {p.text} {q.text})"
  | .imp p q => s!"(imp {p.text} {q.text})"
  | .all lo hi p => s!"(all {lo.text} {hi.text} {p.text})"

def Troth.Val.text : Val → String
  | .int n => toString n
  | .arr xs => "(" ++ " ".intercalate ("arr" :: xs.map toString) ++ ")"

def Troth.Fault.text : Fault → String
  | .overflow => "overflow"
  | .divZero => "div-zero"
  | .bounds => "bounds"
  | .assert => "assert"
  | .noReturn => "no-return"
  | .stuck => "stuck"

/-- Obligations with the position of their function, in the order of `Prog.obs`. -/
def numbered (P : Prog) : List (Nat × Ob) :=
  P.zipIdx.flatMap fun (f, i) => (f.obs P).map (i, ·)

/-! ## Running -/

/-- Runs give up on larger arrays and quantifier ranges, instead of using all memory or running forever:
arrays are linked lists, so a quantifier over one takes quadratic time. The ranges of nested quantifiers multiply.
Only `run` does this. Verdicts don't depend on it. -/
def sizeLimit : Int := 10000

/-- `Form.eval`, or `none` if the quantifiers range over more than `limit` in all. -/
def Troth.Form.tryEval (α : Var → Val) (limit : Int) : Form → List Int → Option Bool
  | .not p, ρ => (p.tryEval α limit ρ).map (!·)
  | .and p q, ρ => do if ← p.tryEval α limit ρ then q.tryEval α limit ρ else pure false
  | .or p q, ρ => do if ← p.tryEval α limit ρ then pure true else q.tryEval α limit ρ
  | .imp p q, ρ => do if ← p.tryEval α limit ρ then q.tryEval α limit ρ else pure true
  | .all lo hi p, ρ =>
    let l := (lo.eval α ρ).toInt
    let n := (hi.eval α ρ).toInt - l
    if n > limit then none
    else (List.range n.toNat).allM fun (i : Nat) => p.tryEval α (limit / n) ((l + i) :: ρ)
  | p, ρ => some (p.eval α ρ)

/-- Steps until the run ends or the fuel is used up. `none` if an array would be too large. -/
partial def drive (P : Prog) (fuel : Nat) (c : Config) : Option Config :=
  match fuel, c with
  | 0, _ => some c
  | fuel + 1, .run s _ σ =>
    let large : Bool := match s with
      | .fill _ _ _ n => match (n.eval σ).int with | .ok n => n > sizeLimit | .error _ => false
      | _ => false
    if large then none else drive P fuel (step P c)
  | _, _ => some c

def readVal : Sexpr → Read Val
  | .list (.atom "arr" :: xs) => return .arr (← xs.mapM int)
  | s => return .int (← int s)

def runLine (P : Prog) (line : String) : Read String := do
  match ← parse line with
  | [.list [.atom "run", f, fuel, .list vs]] =>
    let some fd := P[(← nat f)]? | throw "no such function"
    let vs ← vs.mapM readVal
    unless valsFit vs (tys fd.params) do return "(ill-typed)"
    let entry := fd.entry vs
    let some req := fd.req.tryEval entry.get sizeLimit [] | return "(limit)"
    match drive P (← nat fuel) (fd.start vs) with
    | none => return "(limit)"
    | some (.run ..) => return s!"(fuel (req {req}))"
    | some (.fault e) => return s!"(fault {e.text} (req {req}))"
    | some (.done rs) =>
      let some ens := fd.ens.tryEval (entry.setMany (names fd.rets) rs).get sizeLimit [] | return "(limit)"
      return s!"(done ({" ".intercalate (rs.map Val.text)}) (req {req}) (ens {ens}))"
  | _ => throw "expected (run FN FUEL (VALUE*))"

def load (path : String) : IO Prog := do
  match readProg (← IO.FS.readFile path) with
  | .ok P => return P
  | .error e => throw (.userError e)

/-- `(X N)` if the current value of program variable `X` is the logical variable `N`. -/
def current (vars : List (Var × Term)) : List String :=
  (dedup (vars.map (·.1))).filterMap fun x =>
    match vars.find? (·.1 == x) with
    | some (_, .var n) => some s!"({x} {n})"
    | _ => none

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  try
    match args with
    | ["types", core] =>
      let P ← load core
      for (f, i) in P.zipIdx do
        unless f.ok P do IO.println s!"(ill-typed {i} {f.name})"
      return if P.ok then 0 else 1
    | ["vcgen", core] =>
      let P ← load core
      unless P.ok do throw (.userError "the program doesn't type check")
      for (i, o) in numbered P do
        out.putStrLn s!"(ob {i} {o.lbl} {o.kind} ({" ".intercalate (o.hyps.map Form.text)}) {o.goal.text} ({" ".intercalate (current o.vars)}))"
      return 0
    | ["check", core, certs] =>
      let P ← load core
      unless P.ok do throw (.userError "the program doesn't type check")
      let cs ← match readCerts (← IO.FS.readFile certs) with
        | .ok cs => pure cs
        | .error e => throw (.userError e)
      for ((i, o), k) in (numbered P).zipIdx do
        let verdict := match (cs[k]?).join with
          | none => "missing"
          | some c => if o.check c then "ok" else "rejected"
        out.putStrLn s!"(verdict {i} {o.lbl} {o.kind} {verdict})"
      -- The exit code is the decision that `verified_sound` is about.
      match cs.mapM id with
      | some cs => return if P.check cs then 0 else 1
      | none => return 1
    | ["run", core] =>
      let P ← load core
      unless P.ok do throw (.userError "the program doesn't type check")
      let stdin ← IO.getStdin
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        if line.trimAscii.isEmpty then continue
        match runLine P line with
        | .ok r => out.putStrLn r
        | .error e => throw (.userError e)
      return 0
    | _ =>
      IO.eprintln "usage: trothck types|vcgen|run CORE\n       trothck check CORE CERTS"
      return 2
  catch e =>
    IO.eprintln s!"trothck: {e}"
    return 2
