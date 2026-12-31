import Troth

/-!
# `trothck`

The command line around `Src.Prog.check`. The formats are described in `docs/specification/SOURCE.md` and
`docs/specification/CORE.md`. Reading a source tree is trusted: a program that is read wrongly is a different
program. Reading certificates is not, because `Cert.check` judges whatever was read.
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

/-- The columns of a table, or an array, which is a table with one column. -/
def readTable : Sexpr → Read (List Term)
  | .list (.atom "cols" :: ts) => ts.mapM readTerm
  | t => return [← readTerm t]

partial def readForm : Sexpr → Read Form
  | .atom "true" => return .lit true
  | .atom "false" => return .lit false
  | .list [.atom "aeq", a, b] => return .aeq (← readTerm a) (← readTerm b)
  | .list [.atom "perm", a, b] => return .perm (← readTable a) (← readTable b)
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

/-! ## Source trees

Every constructor in `Troth/Source.lean` has one form here.
-/

partial def readSrcTy : Sexpr → Read Src.Ty
  | .atom "unit" => return .unit
  | .list [.atom "int", lo, hi] => return .int (← int lo) (← int hi)
  | .list [.atom "arr", lo, hi] => return .arr (← int lo) (← int hi)
  | .list [.atom "pair", a, b] => return .pair (← readSrcTy a) (← readSrcTy b)
  | .list [.atom "sum", a, b] => return .sum (← readSrcTy a) (← readSrcTy b)
  | .list [.atom "rows", t] => return .rows (← readSrcTy t)
  | s => bad "type" s

partial def readSpec : Sexpr → Read Src.Spec
  | .atom "unit" => return .unit
  | .atom "result" => return .result
  | .list [.atom "var", x] => return .var (← nat x)
  | .list [.atom "old", x] => return .old (← nat x)
  | .list [.atom "bound", i] => return .bound (← nat i)
  | .list [.atom "arg", i] => return .arg (← nat i)
  | .list [.atom "pair", a, b] => return .pair (← readSpec a) (← readSpec b)
  | .list [.atom "fst", a] => return .fst (← readSpec a)
  | .list [.atom "snd", a] => return .snd (← readSpec a)
  | .list [.atom "inl", a] => return .inl (← readSpec a)
  | .list [.atom "inr", a] => return .inr (← readSpec a)
  | .list [.atom "case", a, p, q] => return .case (← readSpec a) (← readSpec p) (← readSpec q)
  | .list [.atom "len", a] => return .len (← readSpec a)
  | .list [.atom "idx", a, i] => return .idx (← readSpec a) (← readSpec i)
  | .list [.atom "row", t, a, i] => return .row (← readSrcTy t) (← readSpec a) (← readSpec i)
  | .list [.atom "same", a, b] => return .same (← readSpec a) (← readSpec b)
  | .list [.atom "perm", a, b] => return .perm (← readSpec a) (← readSpec b)
  | .list [.atom "not", p] => return .not (← readSpec p)
  | .list [.atom "and", p, q] => return .and (← readSpec p) (← readSpec q)
  | .list [.atom "or", p, q] => return .or (← readSpec p) (← readSpec q)
  | .list [.atom "imp", p, q] => return .imp (← readSpec p) (← readSpec q)
  | .list [.atom "ite", c, a, b] => return .ite (← readSpec c) (← readSpec a) (← readSpec b)
  | .list [.atom "all", lo, hi, p] => return .all (← readSpec lo) (← readSpec hi) (← readSpec p)
  | .list [.atom "app", f, a] => return .app (← readSpec f) (← readSpec a)
  | .list [.atom o, a, b] =>
    match op? o, cmp? o with
    | some op, _ => return .bin op (← readSpec a) (← readSpec b)
    | _, some c => return .cmp c (← readSpec a) (← readSpec b)
    | _, _ => bad "specification" (.atom o)
  | .atom a => return .lit (← int (.atom a))
  | s => bad "specification" s

/-- A step into a pair: 0 is the first part, 1 the second. -/
def side : Sexpr → Read Bool
  | .atom "0" => return false
  | .atom "1" => return true
  | s => bad "side of a pair" s

partial def readPlace : Sexpr → Read Src.Place
  | .atom "unit" => return .unit
  | .list [.atom "var", x] => return .var (← nat x)
  | .list [.atom "fst", p] => return .fst (← readPlace p)
  | .list [.atom "snd", p] => return .snd (← readPlace p)
  | .list [.atom "pair", p, q] => return .pair (← readPlace p) (← readPlace q)
  | .list [.atom "elem", p, i] => return .elem (← readPlace p) (← nat i)
  | .list [.atom "elem", p, i, w] => return .elem (← readPlace p) (← nat i) (← (← list w).mapM side)
  | s => bad "place" s

partial def readExp : Sexpr → Read Src.Exp
  | .atom "unit" => return .unit
  | .list [.atom "var", x] => return .var (← nat x)
  | .list [.atom "pair", a, b] => return .pair (← readExp a) (← readExp b)
  | .list [.atom "fst", a] => return .fst (← readExp a)
  | .list [.atom "snd", a] => return .snd (← readExp a)
  | .list [.atom "inl", t, a] => return .inl (← readSrcTy t) (← readExp a)
  | .list [.atom "inr", t, a] => return .inr (← readSrcTy t) (← readExp a)
  | .list [.atom "case", t, e, p, q, a, b] =>
    return .case (← readSrcTy t) (← readExp e) (← readPlace p) (← readPlace q) (← readExp a) (← readExp b)
  | .list [.atom "cast", lo, hi, a] => return .prim (.cast (← int lo) (← int hi)) (← readExp a)
  | .list [.atom "not", a] => return .prim .not (← readExp a)
  | .list [.atom "len", a] => return .prim .len (← readExp a)
  | .list [.atom "idx", a] => return .prim .idx (← readExp a)
  | .list [.atom "row", a] => return .prim .row (← readExp a)
  | .list [.atom "fillrows", t, a] => return .prim (.fillRows (← readSrcTy t)) (← readExp a)
  | .list [.atom "fill", lo, hi, a] => return .prim (.fill (← int lo) (← int hi)) (← readExp a)
  | .list [.atom "collectrows", t, a] => return .prim (.collectRows (← readSrcTy t)) (← readExp a)
  | .list [.atom "collect", lo, hi, a] => return .prim (.collect (← int lo) (← int hi)) (← readExp a)
  | .list [.atom "pick", is, a] => return .prim (.pick (← (← list is).mapM nat)) (← readExp a)
  | .list [.atom "and", a, b] => return .and (← readExp a) (← readExp b)
  | .list [.atom "or", a, b] => return .or (← readExp a) (← readExp b)
  | .list [.atom "ite", t, c, a, b] => return .ite (← readSrcTy t) (← readExp c) (← readExp a) (← readExp b)
  | .list [.atom "seq", a, b] => return .seq (← readExp a) (← readExp b)
  | .list [.atom "assign", p, a] => return .assign (← readPlace p) (← readExp a)
  | .list [.atom "store", p, a] => return .store (← readPlace p) (← readExp a)
  | .list [.atom "storerow", p, w, a] => return .storeRow (← readPlace p) (← (← list w).mapM side) (← readExp a)
  | .list [.atom "loop", c, inv, a] => return .loop (← readExp c) (← readSpec inv) none (← readExp a)
  | .list [.atom "loop", c, inv, .list [.atom "dec", d], a] =>
    return .loop (← readExp c) (← readSpec inv) (some (← readSpec d)) (← readExp a)
  | .list [.atom "ret", t, a] => return .ret (← readSrcTy t) (← readExp a)
  | .list [.atom "assert", c] => return .assert (← readExp c)
  | .list [.atom "prove", p] => return .prove (← readSpec p)
  | .list [.atom "call", f, a, p] => return .call (← nat f) (← readExp a) (← readPlace p)
  | .list [.atom "at", l, a] => return .at (← nat l) (← readExp a)
  | .list [.atom c, a] =>
    match cmp? c with
    | some c => return .prim (.cmp c) (← readExp a)
    | none => bad "expression" (.atom c)
  | .list [.atom o, lo, hi, a] =>
    match op? o with
    | some op => return .prim (.bin op (← int lo) (← int hi)) (← readExp a)
    | none => bad "expression" (.atom o)
  | .atom a => return .lit (← int (.atom a))
  | s => bad "expression" s

def readFn : Sexpr → Read Src.Fn
  | .list (.atom "fn" :: .atom name :: .list (.atom "params" :: ps) :: .list (.atom "muts" :: ms) :: .list (.atom "locals" :: ls) ::
      .list [.atom "ret", r] :: .list [.atom "req", p] :: .list [.atom "ens", q] :: rest) => do
    let (dec, body) ← match rest with
      | [.list [.atom "dec", k, d], b] => pure (some (← nat k, ← readSpec d), b)
      | [b] => pure (none, b)
      | _ => bad "function" (.atom name)
    return { name, params := ← (ps ++ ms).mapM readSrcTy, vals := ps.length, locals := ← ls.mapM readSrcTy,
             ret := ← readSrcTy r, req := ← readSpec p, ens := ← readSpec q, dec, body := ← readExp body }
  | s => bad "function" s

def readProg (text : String) : Read Src.Prog := do
  match ← parse text with
  | [.list (.atom "program" :: fs)] => fs.mapM readFn
  | _ => throw "expected one (program ..)"

/-! ## Certificates -/

def readLemma : Sexpr → Read Lemma
  | .list [.atom "selupd", a, i, v, j] =>
    return .selUpd (← readTerm a) (← readTerm i) (← readTerm v) (← readTerm j)
  | .list [.atom "div", a, d] => return .div (← readTerm a) (← int d)
  | .list [.atom "congsel", a, i, j] => return .congSel (← readTerm a) (← readTerm i) (← readTerm j)
  | .list [.atom "congarr", a, b, i] => return .congArr (← readTerm a) (← readTerm b) (← readTerm i)
  | .list [.atom "mulmono", a, b, c] => return .mulMono (← readTerm a) (← readTerm b) (← readTerm c)
  | .list [.atom "mulcong", a, b, c] => return .mulCong (← readTerm a) (← readTerm b) (← readTerm c)
  | .list [.atom "aeqrefl", a] => return .aeqRefl (← readTerm a)
  | .list [.atom "divvar", a, d] => return .divVar (← readTerm a) (← readTerm d)
  | .list [.atom "selout", a, i] => return .selOut (← readTerm a) (← readTerm i)
  | .list [.atom "aeqtrans", a, b, c] => return .aeqTrans (← readTerm a) (← readTerm b) (← readTerm c)
  | .list [.atom "aeqext", a, b] => return .aeqExt (← readTerm a) (← readTerm b)
  | .list [.atom "permeq", a, b] => return .permEq (← readTable a) (← readTable b)
  | .list [.atom "permtrans", a, b, c] => return .permTrans (← readTable a) (← readTable b) (← readTable c)
  | .list [.atom "permlen", a, b] => return .permLen (← readTable a) (← readTable b)
  | .list [.atom "permswap", a, i, j] => return .permSwap (← readTable a) (← readTerm i) (← readTerm j)
  | .list [.atom "permindex", a, b, p] => return .permIndex (← readTable a) (← readTable b) (← readTerm p)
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

/-- An obligation as `vcgen` prints it. Its last field is only for messages. -/
def readOb : Sexpr → Read Ob
  | .list [.atom "ob", _, l, .atom kind, hyps, goal, _] =>
    return { lbl := ← nat l, kind, hyps := ← (← list hyps).mapM readForm, goal := ← readForm goal, vars := [] }
  | s => bad "obligation" s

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

def tableText : List Term → String
  | [t] => t.text
  | ts => s!"(cols {" ".intercalate (ts.map Term.text)})"

def Troth.Form.text : Form → String
  | .lit b => toString b
  | .cmp c a b => s!"({c.text} {a.text} {b.text})"
  | .aeq a b => s!"(aeq {a.text} {b.text})"
  | .perm as bs => s!"(perm {tableText as} {tableText bs})"
  | .hasTy t ty => s!"(hasty {t.text} {ty.text})"
  | .not p => s!"(not {p.text})"
  | .and p q => s!"(and {p.text} {q.text})"
  | .or p q => s!"(or {p.text} {q.text})"
  | .imp p q => s!"(imp {p.text} {q.text})"
  | .all lo hi p => s!"(all {lo.text} {hi.text} {p.text})"

def Troth.AExp.text : AExp → String
  | .lit n => toString n
  | .var x => s!"(var {x})"
  | .bin op lo hi a b => s!"({op.text} {lo} {hi} {a.text} {b.text})"
  | .cast lo hi a => s!"(cast {lo} {hi} {a.text})"
  | .len a => s!"(len {a.text})"
  | .idx a i => s!"(idx {a.text} {i.text})"

def Troth.BExp.text : BExp → String
  | .lit b => toString b
  | .var x => s!"(var {x})"
  | .cmp c a b => s!"({c.text} {a.text} {b.text})"
  | .not a => s!"(not {a.text})"
  | .and a b => s!"(and {a.text} {b.text})"
  | .or a b => s!"(or {a.text} {b.text})"

def words {α : Type} (f : α → String) (xs : List α) : String := "(" ++ " ".intercalate (xs.map f) ++ ")"

def Troth.Stmt.text : Stmt → String
  | .skip => "(skip)"
  | .assign l x e => s!"(assign {l} {x} {e.text})"
  | .assignB l x b => s!"(assignb {l} {x} {b.text})"
  | .store l a i e => s!"(store {l} {a} {i.text} {e.text})"
  | .fill l a e n => s!"(fill {l} {a} {e.text} {n.text})"
  | .seq s t => s!"(seq {s.text}\n{t.text})"
  | .ite l b s t => s!"(ite {l} {b.text}\n{s.text}\n{t.text})"
  | .while l b inv dec s =>
    s!"(while {l} {b.text}\n{inv.text}\n{dec.elim "" fun t => s!"(dec {t.text})\n"}{s.text})"
  | .assert l b => s!"(assert {l} {b.text})"
  | .prove l p => s!"(prove {l} {p.text})"
  | .call l xs f args => s!"(call {l} {words toString xs} {f} {words AExp.text args})"
  | .ret l es => s!"(ret {l} {words AExp.text es})"

def Troth.Fn.text (f : Fn) : String :=
  let vars := fun (kind : String) (xs : List (Var × Ty)) =>
    "(" ++ " ".intercalate (kind :: xs.map fun (x, t) => s!"({x} {t.text})") ++ ")"
  "\n".intercalate <| [s!"(fn {f.name}", vars "params" f.params, vars "locals" f.locals, vars "rets" f.rets,
    s!"(req {f.req.text})", s!"(ens {f.ens.text})"] ++
    f.dec.toList.map (fun (r, t) => s!"(dec {r} {t.text})") ++ [f.body.text ++ ")"]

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

def load (path : String) : IO Src.Prog := do IO.ofExcept (readProg (← IO.FS.readFile path))

/-- The functions that can't be lowered or that don't type check in core. -/
def illTyped (S : Src.Prog) : List (Nat × Src.Fn) :=
  let gs := S.map (Src.Fn.lower S)
  -- In place of a function that can't be lowered, so that the others keep their positions.
  let P : Prog := gs.map (·.getD default)
  (S.zipIdx.zip gs).filterMap fun ((f, i), g) => if g.any (·.ok P) then none else some (i, f)

/-- The program in core, if it type checks. -/
def lowered (S : Src.Prog) : IO Prog := do
  let some P := S.lower | throw (.userError "the program can't be lowered")
  unless P.ok do throw (.userError "the program doesn't type check")
  return P

/-- `n`, and how many formulas the lists have in common at their start. Those of the same program are mostly the same objects. -/
def common : List Form → List Form → Nat → Nat
  | p :: ps, q :: qs, n => if withPtrEq p q (fun _ => p == q) (by simp) then common ps qs (n + 1) else n
  | _, _, n => n

/-- `(X N)` if the current value of program variable `X` is the logical variable `N`. -/
def current (vars : List (Var × Term)) : List String :=
  (dedup (vars.map (·.1))).filterMap fun x =>
    match vars.find? (·.1 == x) with
    | some (_, .var n) => some s!"({x} {n})"
    | _ => none

def obText (i : Nat) (o : Ob) (hyps : List String) : String :=
  s!"(ob {i} {o.lbl} {o.kind} ({" ".intercalate hyps}) {o.goal.text} ({" ".intercalate (current o.vars)}))"

/-! ## A step function in a loop -/

/-- Runs `Src.serveOne` on real input and output, starting with the state that `start` returns. The input is a sequence of
chunks: their length on a line, and then the bytes. An empty chunk is the end of the input. `step` sees it too, and then the
loop is over. `S.check` has to be true, or `Src.serve_sound` says nothing. -/
def serve (S : Src.Prog) (cs : List Cert) (input output : IO.FS.Stream) : IO UInt32 := do
  let fail {α : Type} (message : String) : IO α := throw (.userError message)
  unless S.check cs do fail "the program isn't proved"
  let some i := S.findIdx? (·.name == "start") | fail "no function `start`"
  let some j := S.findIdx? (·.name == "step") | fail "no function `step`"
  let (some start, some step) := (S[i]?, S[j]?) | fail "no such function"
  let bytes : Src.Ty := .arr 0 255
  unless step.stepShape && step.params == [start.ret, bytes] && step.ret == .pair start.ret (.pair bytes .unit) do
    fail "`step` has to be a function from a state and an input of type `[u8]` to a new state and an output of type `[u8]`"
  unless start.params.isEmpty do fail "`start` has parameters"
  -- More than any run can use up.
  let fuel := 2 ^ 62
  unless start.admits true [] do
    IO.eprintln "`requires` of `start` is false"
    return 1
  let .done s _ := Src.runFn S fuel i [] | fail "`start` didn't return"
  let mut state := s
  let mut call := 0
  repeat
    call := call + 1
    let line ← input.getLine
    let some size := line.trimAscii.toNat? | fail "the input was cut off"
    let chunk ← input.read size.toUSize
    unless chunk.size == size do fail "the input was cut off"
    match Src.serveOne S j step fuel state (.arr (chunk.toList.map fun b => Int.ofNat b.toNat)) with
    | .ok (t, .arr ys) =>
      output.write (ys.map (·.toNat.toUInt8)).toByteArray
      output.flush
      state := t
    | .error .refused =>
      IO.eprintln s!"`requires` of `step` is false for call {call}, so `step` wasn't called"
      return 1
    | _ => fail s!"call {call} of `step` didn't return"
    if size == 0 then break
  return 0

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  try
    match args with
    | ["types", file] =>
      let bad := illTyped (← load file)
      for (i, f) in bad do out.putStrLn s!"(ill-typed {i} {f.name})"
      return if bad.isEmpty then 0 else 1
    | ["core", file] =>
      let P ← lowered (← load file)
      out.putStrLn s!"(program {"\n".intercalate (P.map Fn.text)})"
      return 0
    | ["vcgen", file] =>
      for (i, o) in numbered (← lowered (← load file)) do out.putStrLn (obText i o (o.hyps.map Form.text))
      return 0
    | ["vcgen", "--short", file] =>
      let mut known := []
      for (i, o) in numbered (← lowered (← load file)) do
        let same := common known o.hyps 0
        out.putStrLn (obText i o (s!"same {same}" :: (o.hyps.drop same).map Form.text))
        known := o.hyps ++ [o.goal]
      return 0
    | ["check", file, certs] =>
      let S ← load file
      let P ← lowered S
      let cs ← IO.ofExcept (readCerts (← IO.FS.readFile certs))
      for ((i, o), k) in (numbered P).zipIdx do
        let verdict := match (cs[k]?).join with
          | none => "missing"
          | some c => if o.check c then "ok" else "rejected"
        out.putStrLn s!"(verdict {i} {o.lbl} {o.kind} {verdict})"
      -- The exit code is the decision that `Src.source_sound` is about.
      match cs.mapM id with
      | some cs => return if S.check cs then 0 else 1
      | none => return 1
    | ["refute", obs, certs] =>
      -- For tests of the search: obligations that don't come from a program.
      let os ← IO.ofExcept ((parse (← IO.FS.readFile obs)).bind (·.mapM readOb))
      let cs ← IO.ofExcept (readCerts (← IO.FS.readFile certs))
      unless os.length == cs.length do throw (.userError "expected one certificate for each obligation")
      for (o, c) in os.zip cs do
        out.putStrLn s!"(verdict {o.kind} {if c.any o.check then "ok" else "rejected"})"
      return 0
    | ["run", file] =>
      -- Runs the core program. By `Src.source_run` the source program has the same outcomes, and by
      -- `Fn.pre_core` and `Fn.post_core` the same contract values.
      let P ← lowered (← load file)
      let stdin ← IO.getStdin
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        if line.trimAscii.isEmpty then continue
        out.putStrLn (← IO.ofExcept (runLine P line))
      return 0
    | ["serve", file, certs] =>
      let some cs := (← IO.ofExcept (readCerts (← IO.FS.readFile certs))).mapM id | throw (.userError "the program isn't proved")
      serve (← load file) cs (← IO.getStdin) out
    | _ =>
      IO.eprintln "usage: trothck types|core|vcgen|run TREE\n       trothck vcgen --short TREE\n       trothck check|serve TREE CERTS\n       trothck refute OBLIGATIONS CERTS"
      return 2
  catch e =>
    IO.eprintln s!"trothck: {e}"
    return 2
