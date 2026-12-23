import AIRLean.Overflow.Solve
import AIRLean.Overflow.Lower
import Lean.Data.Json

/-!
# The MAYWRAP search of the overflow analysis

For the accesses the interval analysis (`Overflow/Analyze.lean`) does not prove clean, a search
for a SUSPECT report: launch and argument values for which the byte offset the IR computes
(`W`, wrapping at the IR's widths) differs from the exact one (`E`, 128-bit) while the exact
address stays inside a buffer of at most `cap` bytes, under the kernel's own path and loop
conditions and the realism assumptions of docs/analyses.md; then the smallest such buffer found
by coordinate descent, the operation that wrapped first and the other products that can wrap.

This is the search `airlean/checks/overflow.py` ran in Python until 2026-12-15, step for step (the
former Python search's answers are frozen in tests/fixtures/lean_answers/overflow.json; tests/symb/test_overflow.py checks the reports): the
same terms in the same order (`Overflow/Term.lean`), so the same queries to CaDiCaL
(`Overflow/Solve.lean`) and the same models. Its results are SUSPECT leads, never verdicts: a
wrap at recorded sizes is DEFINITE only through `definite_sound` (lean/Cmd/OverflowCheck.lean).
-/

namespace AIRLean.OvfSearch
open AIRLean.IR AIRLean.Sem
open Lean (Json toJson)

def EXW : Nat := 128
def TWO32 : Int := 2 ^ 32
def STEP_CONFLICTS : Nat := 20000
def QUERY_WORK : Nat := 5000000
def CLAUSE_WORK : Nat := 1000
def CONFLICT_WORK : Nat := 100000
def growOps : List String := ["mul", "shl", "trunc"]

def bitLen (n : Nat) : Nat := if n == 0 then 0 else n.log2 + 1

/-! ## Sorted sets -/

def cmpList : List Nat → List Nat → _root_.Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpList as bs

/-- A side constraint or wrap site with the guards (choice arms) it holds under. -/
abbrev GP := Nat × List Nat

def cmpGP (x y : GP) : _root_.Ordering :=
  if x.1 < y.1 then .lt else if y.1 < x.1 then .gt else cmpList x.2 y.2

def unionA {α} [Inhabited α] (cmp : α → α → _root_.Ordering) (xs ys : Array α) : Array α := Id.run do
  if ys.isEmpty then return xs
  if xs.isEmpty then return ys
  let mut out := Array.mkEmpty (xs.size + ys.size)
  let mut i := 0
  let mut j := 0
  while i < xs.size || j < ys.size do
    if i ≥ xs.size then
      out := out.push ys[j]!; j := j + 1
    else if j ≥ ys.size then
      out := out.push xs[i]!; i := i + 1
    else match cmp xs[i]! ys[j]! with
      | .lt => out := out.push xs[i]!; i := i + 1
      | .gt => out := out.push ys[j]!; j := j + 1
      | .eq => out := out.push xs[i]!; i := i + 1; j := j + 1
  return out

def sortDedup {α} [Inhabited α] (cmp : α → α → _root_.Ordering) (xs : Array α) : Array α :=
  (xs.qsort fun a b => cmp a b == .lt).foldl (init := #[]) fun acc x =>
    if acc.size > 0 && cmp acc.back! x == .eq then acc else acc.push x

def cmpStr (a b : String) : _root_.Ordering := compare a b

/-! ## Values -/

/-- What a value depends on (`overflow.Meta`); `under`: an accumulator followed for one
iteration only (no report is then not a clean access). -/
structure Meta where
  leaves : Array String := #[]
  loops : Array String := #[]
  side : Array GP := #[]
  ops : Array GP := #[]
  data : Bool := false
  wide : Bool := false
  under : Bool := false
  deriving Inhabited

def Meta.merge (ms : List Meta) : Meta :=
  match ms with
  | [] => {}
  | [m] => m
  | m :: rest => rest.foldl (init := m) fun a b =>
    { leaves := unionA cmpStr a.leaves b.leaves, loops := unionA cmpStr a.loops b.loops,
      side := unionA cmpGP a.side b.side, ops := unionA cmpGP a.ops b.ops,
      data := a.data || b.data, wide := a.wide || b.wide, under := a.under || b.under }

def Meta.plus (m : Meta) (leaves loops : Array String := #[]) (side ops : Array Nat := #[])
    (data wide under : Bool := false) : Meta :=
  { leaves := unionA cmpStr m.leaves (sortDedup cmpStr leaves),
    loops := unionA cmpStr m.loops (sortDedup cmpStr loops),
    side := unionA cmpGP m.side (sortDedup cmpGP (side.map (·, []))),
    ops := unionA cmpGP m.ops (sortDedup cmpGP (ops.map (·, []))),
    data := m.data || data, wide := m.wide || wide, under := m.under || under }

/-- The same dependencies, valid only where guard `gid` holds (one arm of a choice). -/
def Meta.guarded (m : Meta) (gid : Nat) : Meta :=
  if m.side.isEmpty && m.ops.isEmpty then m else
  let g (x : GP) : GP := (x.1, (x.2.insert gid).mergeSort)
  { m with side := sortDedup cmpGP (m.side.map g), ops := sortDedup cmpGP (m.ops.map g) }

/-- `W`: the IR value (w-bit), `E`: the exact value (128-bit); `eb`: |E| fits in `eb` signed
bits; `lw`: `W` is the low bits of `E`; `ext`: `E` is `sext W` ('s') or `zext W` ('z'). -/
structure IntV where
  W : Nat
  E : Nat
  w : Nat
  mt : Meta := {}
  eb : Nat := 128
  lw : Bool := false
  ext : Option Char := none
  deriving Inhabited

def IntV.mk' (W E w : Nat) (mt : Meta := {}) (eb : Nat := EXW) (lw : Bool := false)
    (ext : Option Char := none) : IntV := { W, E, w, mt, eb := min eb EXW, lw, ext }

/-- `B`: the condition on IR values, `X`: on exact values. -/
structure BoolV where
  B : Nat
  mt : Meta := {}
  X : Nat
  deriving Inhabited

inductive Root where
  | param (i : Nat)
  | glob (n : String)
  | alloca (n : String)
  deriving BEq, Inhabited

structure PtrV where
  root : Option Root
  off : IntV
  space : Nat
  terms : Array IntV
  deriving Inhabited

inductive Val where
  | int (v : IntV)
  | bool (b : BoolV)
  | vec (lanes : Array (Option Val))
  | ptr (p : PtrV)
  | agg (elems : Array (Option Val))
  deriving Inhabited

def Val.tag : Val → Nat
  | .int _ => 0 | .bool _ => 1 | .vec _ => 2 | .ptr _ => 3 | .agg _ => 4

structure Leaf where
  key : String
  desc : String
  kind : String
  w : Nat
  signed : Bool
  var : Nat
  recorded : Option Int := none
  deriving Inhabited

structure Loop where
  header : String
  body : Std.HashSet String
  latches : Array String
  deriving Inhabited

structure OpRec where
  line : Nat
  dbg : Option String
  what : String
  E : Nat
  W : Nat
  w : Nat
  opnds : Array (Nat × Nat)
  deriving Inhabited

/-- A loop environment: header ↦ `init` / `prev`, and `#cond` ↦ `1` inside branch conditions;
sorted by key. -/
abbrev EnvL := List (String × String)

def envSet (env : EnvL) (k v : String) : EnvL :=
  ((env.filter (·.1 != k)) ++ [(k, v)]).mergeSort fun a b => a.1 ≤ b.1

inductive MemoE where
  | prog
  | done (v : Option Val)

/-! ## The analysis of one kernel -/

/-- The deepest chain of definitions lowered for one value (`Ctx.depth`). -/
def MAX_DEPTH : Nat := 2000

structure Ctx where
  m : Module
  fn : Function
  k : KernelInfo
  L : Layout
  cap : Nat
  conflicts : Nat
  minWork : Nat
  retries : Nat
  recorded : Std.HashMap (Nat × Nat × Nat) Int
  fcValues : Std.HashMap String Int
  fcSet : Std.HashSet String
  blocks : Std.HashMap String Block
  order : Array String
  defs : Std.HashMap String Instr
  blockOf : Std.HashMap String String
  params : Std.HashMap String Nat
  succ : Std.HashMap String (Array String)
  pred : Std.HashMap String (Array String)
  reach : Std.HashSet String
  idom : Std.HashMap String String
  loops : Std.HashMap String Loop
  loopsOf : Std.HashMap String (Array String)
  md : Std.HashMap String String
  cadical : String
  trace : Option IO.FS.Handle
  allocaStores : Std.HashMap (String × Int) (Nat × Array Value) := {}
  escapingAllocas : Std.HashSet String := {}
  /-- definitions being lowered, outermost first: past `MAX_DEPTH` the access is undecided (the
  Python search stopped at its recursion limit; a native stack overflow would end the run) -/
  depth : Nat := 0

structure St where
  memo : Std.HashMap (String × EnvL) MemoE := {}
  pmemo : Std.HashMap String (Option Val) := {}
  leaves : Std.HashMap String Leaf := {}
  leafside : Std.HashMap String (Array Nat) := {}
  side : Array Nat := #[]
  ops : Array OpRec := #[]
  opFlags : Array (List String) := #[]
  guards : Array Nat := #[]
  selectors : Array Nat := #[]
  kvars : Std.HashMap String Nat := {}
  ksid : Std.HashMap String Nat := {}
  accSteps : Array (Nat × Nat) := #[]
  fresh : Nat := 0
  loopcond : Std.HashMap String (Option BoolV) := {}
  work : Nat := 0
  typeErr : Option String := none
  /-- the LRAT checks of the `unsat` answers so far (`solveProg`) -/
  proofs : Array (Task Bool) := #[]

abbrev M := ReaderT Ctx (BM St)

def bail {α} (msg : String) : M α := throw (.bail msg)

/-! ### Debug locations (`DbgResolver.loc`) -/

/-- The text after each occurrence of `pat` in `s`, leftmost first; `wordStart`: only where
`pat` does not follow a word character (a regex's `\b`). -/
def occurrences (s pat : String) (wordStart : Bool := false) : List String := Id.run do
  let parts := (s.splitOn pat).toArray
  let mut out := #[]
  let mut pre := ""
  for i in [1:parts.size] do
    pre := if i == 1 then parts[0]! else pre ++ pat ++ parts[i - 1]!
    let ok := !wordStart || match pre.toList.getLast? with
      | some c => !(c.isAlphanum || c == '_')
      | none => true
    if ok then out := out.push (pat.intercalate (parts.toList.drop i))
  return out.toList

def digits (s : String) : String := String.ofList (s.toList.takeWhile Char.isDigit)

def dropS (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `!N` at the start of `s`. -/
def mdRef? (s : String) : Option String :=
  if s.startsWith "!" && !(digits (dropS s 1)).isEmpty then some ("!" ++ digits (dropS s 1)) else none

/-- `file:line` of a `!dbg` attachment: the innermost location's line and the file of its
scope chain (`DbgResolver.loc`). -/
def dbgLoc (md : Std.HashMap String String) (ref : Option String) : Option String := do
  let ref ← ref
  let t ← md.get? ref
  -- DILocation\(line: (\d+)(?:, column: \d+)?, scope: (!\d+)
  let m? := (occurrences t "DILocation(line: ").findSome? fun post =>
    let line := digits post
    if line.isEmpty then none else
    let rest := dropS post line.length
    let rest := if rest.startsWith ", column: " && !(digits (dropS rest 10)).isEmpty then
        dropS rest (10 + (digits (dropS rest 10)).length) else rest
    if rest.startsWith ", scope: " then (mdRef? (dropS rest 9)).map (line, ·) else none
  let (line, scope0) ← m?
  let mut scope := scope0
  for _ in [0:32] do
    let st ← md.get? scope
    match (occurrences st "file: " true).findSome? mdRef? with
    | some f =>
      let ft ← md.get? f
      let nm := (occurrences ft "filename: \"").head?.bind fun post =>
        let v := String.ofList (post.toList.takeWhile (· != '"'))
        if post.length > v.length then some v else none
      return s!"{nm.getD "?"}:{line}"
    | none =>
      match (occurrences st "scope: " true).findSome? mdRef? with
      | some s => scope := s
      | none => break
  return s!"?:{line}"

/-! ### Small helpers -/

def sxE (x w : Nat) : M Nat := if w < EXW then signExt (EXW - w) x else pure x
def zxE (x w : Nat) : M Nat := if w < EXW then zeroExt (EXW - w) x else pure x

def isConstIV (iv : IntV) : M Bool := do
  return iv.mt.leaves.isEmpty && iv.mt.loops.isEmpty && (← isConst iv.W)

def constValW (t : Nat) : M Int := do
  let n ← nd t
  return sx n.p n.w

def constVal (iv : IntV) : M Int := constValW iv.W

def isZero (iv : IntV) : M Bool := do
  return (← isConstIV iv) && (← constVal iv) == 0

def cint (v : Int) (w : Nat) : M IntV := do
  let W ← const v w
  let E ← const v EXW
  return IntV.mk' W E w {} (bitLen v.natAbs + 1) true (some 's')

def side (e : Nat) : M Nat :=
  modifyGetThe St fun s => (s.side.size, { s with side := s.side.push e })

def guard (e : Nat) : M Nat :=
  modifyGetThe St fun s => (s.guards.size, { s with guards := s.guards.push e })

def guardExpr (gids : List Nat) : M (Option Nat) := do
  if gids.isEmpty then return none
  let gs := (← getThe St).guards
  return some (← andT (gids.toArray.map (gs[·]!)))

def freshN : M Nat :=
  modifyGetThe St fun s => (s.fresh + 1, { s with fresh := s.fresh + 1 })

def opRec (ins : Instr) (E W w : Nat) (what : String) (operands : List IntV) : M Nat := do
  let mut opnds := #[]
  for o in operands do
    if !(← isConstIV o) then opnds := opnds.push (o.E, o.W)
  let flags := (ins.flags.filter fun f => f == "nsw" || f == "nuw").mergeSort
  modifyGetThe St fun s => (s.ops.size,
    { s with ops := s.ops.push { line := ins.line, dbg := ins.md.lookup "dbg", what, E, W, w, opnds },
             opFlags := s.opFlags.push flags })

def layoutR {α} (r : R α) : M α :=
  match r with
  | .ok a => pure a
  | .error f => throw (.unsup s!"layout: {repr f}")

def allocSize (t : Ty) : M Nat := do return (← layoutR ((← read).L.info t)).alloc
def storeSize (t : Ty) : M Nat := do return (← layoutR ((← read).L.info t)).size

def unsignedType (tn : String) : Bool :=
  ["u", "unsigned", "size_t", "bool"].any fun p => tn.startsWith p

def leaf (key desc kind : String) (w : Nat) (signed : Bool) (data : Bool := false)
    (recorded : Option Int := none) : M IntV := do
  let lf ← match (← getThe St).leaves.get? key with
    | some lf => pure lf
    | none => do
      let x ← var key w
      let lf : Leaf := { key, desc, kind, w, signed, var := x, recorded }
      modifyThe St fun s => { s with leaves := s.leaves.insert key lf }
      pure lf
  let E ← if signed then sxE lf.var w else zxE lf.var w
  let sides ← match (← getThe St).leafside.get? key with
    | some s => pure s
    | none => do
      let mut sides := #[]
      if signed && (kind == "const" || kind == "fc") || (kind == "free" && key.startsWith "p:") then
        sides := sides.push (← side (← ge (T E) (I 0)))
      if w > 40 then
        let a ← ge (T E) (I (-(2 ^ 40)))
        let b ← lt (T E) (I (2 ^ 40))
        sides := sides.push (← side (← andT #[a, b]))
      modifyThe St fun s => { s with leafside := s.leafside.insert key sides }
      pure sides
  let mt := ({ leaves := #[key], data } : Meta).plus (side := sides)
  let ext := some (if signed then 's' else 'z')
  if w > 40 then return IntV.mk' lf.var E w mt 41 true ext
  return IntV.mk' lf.var E w mt (if signed then w else w + 1) true ext

def freshLeaf (pre : String) (w : Nat) (signed : Bool := true) (data : Bool := false)
    (kind : String := "free") (desc : Option String := none) : M IntV := do
  let n ← freshN
  let key := s!"{pre}#{n}"
  leaf key (desc.getD key) kind w signed data

def freshBool (data : Bool := false) : M Val := do
  let n ← freshN
  let b ← var s!"b#{n}" 1
  return .bool { B := b, mt := { data }, X := b }

def opaqueV (ty : Ty) (data : Bool := false) : M (Option Val) := do
  match ty with
  | .int bits =>
    if bits == 1 then return some (← freshBool data)
    return some (.int (← freshLeaf "v" bits (data := data) (kind := if data then "data" else "call")))
  | .vec n (.int bits) =>
    let mut lanes := #[]
    for _ in [0:n] do lanes := lanes.push (← opaqueV (.int bits) data)
    return some (.vec lanes)
  | .ptr _ as => return some (.ptr { root := none, off := ← cint 0 64, space := as, terms := #[] })
  | _ => return none

def mkPtr (root : Option Root) (off : IntV) (space : Nat) (terms : Option (Array IntV) := none) :
    PtrV :=
  { root, off, space, terms := terms.getD #[off] }

def nullPtr (space : Nat) : M Val := do return .ptr (mkPtr none (← cint 0 64) space)

def mulExact (aE aeb bE beb : Nat) : M (Nat × Nat) := do
  let m := aeb + beb
  if m ≥ EXW then
    if m > EXW then bail "exact product too wide"
    return (← mul (T aE) (T bE), m)
  let m := max m 2
  let x ← extract (m - 1) 0 aE
  let y ← extract (m - 1) 0 bE
  let p ← mul (T x) (T y)
  return (← signExt (EXW - m) p, m)

def scaleExact (a : IntV) (c : Int) : M (Nat × Nat) := do
  return (← mul (T a.E) (I c), a.eb + bitLen c.natAbs)

def range64 (E : Nat) : M Nat := do
  let a ← ge (T E) (I (-(2 ^ 63)))
  let b ← lt (T E) (I (2 ^ 63))
  andT #[a, b]

/-! ### CFG (`FnAnalysis._cfg`) -/

def dominatesIn (idom : Std.HashMap String String) (a b : String) : Bool := Id.run do
  if !(idom.contains a) || !(idom.contains b) then return false
  let mut b := b
  for _ in [0:idom.size + 1] do
    if a == b then return true
    let nb := idom.getD b b
    if nb == b then return false
    b := nb
  return false

def dominates (a b : String) : M Bool := return dominatesIn (← read).idom a b

def edgeDominates (d t a : String) : M Bool := do
  if !(← dominates t a) then return false
  let c ← read
  return ((c.pred.getD t #[]).all fun p => p == d || dominatesIn c.idom t p)

def succOf (b : Block) : Array String :=
  let s := match b.instrs.back?.map (·.op) with
    | some (.br t) => #[t]
    | some (.condbr _ t f) => #[t, f]
    | some (.switch _ d cs) => #[d] ++ cs.toArray.map (fun (x : Int × String) => x.2)
    | _ => #[]
  s.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

structure Cfg where
  succ : Std.HashMap String (Array String)
  pred : Std.HashMap String (Array String)
  reach : Std.HashSet String
  idom : Std.HashMap String String
  loops : Std.HashMap String Loop
  loopsOf : Std.HashMap String (Array String)

def buildCfg (f : Function) : Cfg := Id.run do
  let mut succ : Std.HashMap String (Array String) := {}
  let mut keys : Array String := #[]
  for b in f.blocks do
    succ := succ.insert b.label (succOf b)
    keys := keys.push b.label
  let mut pred : Std.HashMap String (Array String) := {}
  for k in keys do pred := pred.insert k #[]
  for a in keys do
    for x in succ.getD a #[] do pred := pred.insert x ((pred.getD x #[]).push a)
  let entry := keys[0]!
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert entry
  let mut stack : Array (String × Nat) := #[(entry, 0)]
  let mut post : Array String := #[]
  while !stack.isEmpty do
    let (n, i) := stack.back!
    let ss := succ.getD n #[]
    let mut j := i
    let mut pushed := false
    while j < ss.size do
      let x := ss[j]!
      j := j + 1
      if !seen.contains x then
        seen := seen.insert x
        stack := stack.set! (stack.size - 1) (n, j)
        stack := stack.push (x, 0)
        pushed := true
        break
    if !pushed then
      post := post.push n
      stack := stack.pop
  let rpo := post.reverse
  let reach : Std.HashSet String := rpo.foldl (·.insert ·) {}
  let mut num : Std.HashMap String Nat := {}
  for h : i in [0:rpo.size] do num := num.insert rpo[i] i
  let mut idom : Std.HashMap String String := ({} : Std.HashMap String String).insert entry entry
  let mut changed := true
  while changed do
    changed := false
    for n in rpo.extract 1 rpo.size do
      let ps := (pred.getD n #[]).filter idom.contains
      if ps.isEmpty then continue
      let mut new := ps[0]!
      for p in ps.extract 1 ps.size do
        let mut a := p
        let mut b := new
        while a != b do
          while num.getD a 0 > num.getD b 0 do a := idom.getD a a
          while num.getD b 0 > num.getD a 0 do b := idom.getD b b
        new := a
      if idom.get? n != some new then
        idom := idom.insert n new
        changed := true
  let mut loops : Std.HashMap String Loop := {}
  for b in rpo do
    for h in succ.getD b #[] do
      if idom.contains h && dominatesIn idom h b then
        let lp := (loops.get? h).getD { header := h, body := ({} : Std.HashSet String).insert h, latches := #[] }
        let mut body := lp.body
        let mut work := #[b]
        while !work.isEmpty do
          let x := work.back!
          work := work.pop
          if body.contains x then continue
          body := body.insert x
          for p in pred.getD x #[] do
            if reach.contains p then work := work.push p
        loops := loops.insert h { lp with body, latches := lp.latches.push b }
  let mut loopsOf : Std.HashMap String (Array String) := {}
  for (h, lp) in loops.toList do
    for x in lp.body.toList do loopsOf := loopsOf.insert x ((loopsOf.getD x #[]).push h)
  return { succ, pred, reach, idom, loops, loopsOf }

/-! ### Values (`FnAnalysis.v` and the instructions) -/

def safeE {α} (x : M (Option α)) : M (Option α) :=
  tryCatch x fun e => match e with
    | .tool _ => throw e
    | _ => pure none

def bopStr : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .sdiv => "sdiv" | .udiv => "udiv"
  | .srem => "srem" | .urem => "urem" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"
  | .and => "and" | .or => "or" | .xor => "xor" | .fadd => "fadd" | .fsub => "fsub"
  | .fmul => "fmul" | .fdiv => "fdiv" | .frem => "frem"

def isLocal (v : Value) (n : String) : Bool :=
  match v with
  | .local x _ => x == n
  | _ => false

def valStr (v : Value) : String := reprStr v

/-- The args of an instruction in Python's order, as far as `_iv_signed` reads them. -/
def userArgs (i : Instr) : List Value :=
  match i.op with
  | .cast _ v _ => [v]
  | .icmp _ a b => [a, b]
  | _ => []

private def trailingZerosAux (defs : Std.HashMap String Instr) : Nat → Value → Nat
  | _, .int _ v =>
    if v == 0 then 64 else Id.run do
      let mut n := 0
      let x := v
      while (x >>> n) % 2 == 0 do n := n + 1
      return n
  | 0, .local _ _ => 0
  | fuel + 1, .local name _ =>
    match defs.get? name with
    | some ins => match ins.op with
      | .bin .shl a (.int _ c) => c.toNat + trailingZerosAux defs fuel a
      | .bin .mul a b => trailingZerosAux defs fuel a + trailingZerosAux defs fuel b
      | .bin .and a b => max (trailingZerosAux defs fuel a) (trailingZerosAux defs fuel b)
      | .cast .zext a _ | .cast .sext a _ => trailingZerosAux defs fuel a
      | _ => 0
    | none => 0
  | _, _ => 0

/-- `_trailing_zeros`. -/
def trailingZeros (defs : Std.HashMap String Instr) (val : Value) (depth : Nat := 0) : Nat :=
  if depth > 4 then
    match val with
    | .int _ _ => trailingZerosAux defs 0 val
    | _ => 0
  else trailingZerosAux defs (5 - depth) val

def invariant (val : Value) (lp : Loop) : M Bool := do
  match val with
  | .int _ _ => return true
  | .local name _ =>
    let c ← read
    if c.params.contains name then return true
    match c.blockOf.get? name with
    | some b => return !lp.body.contains b
    | none => return false
  | _ => return false

/-- A loop-invariant element step of a pointer induction variable (`_GepStep`), or a value. -/
inductive Step where
  | val (v : Value) (neg : Bool)
  | gep (idx : Value) (size : Nat)

def ivSigned (phiRes : String) (inc : List (Value × String)) (lp : Loop) : M Bool := do
  let c ← read
  let mut names : Std.HashSet String := ({} : Std.HashSet String).insert phiRes
  for (v, p) in inc do
    if lp.body.contains p then
      if let .local n _ := v then
        if let some d := c.defs.get? n then
          if d.flags.contains "nsw" then return true
          if d.flags.contains "nuw" then return false
          names := names.insert n
  for b in lp.body.toList do
    for i in ((c.blocks.get? b).map (·.instrs)).getD #[] do
      if (userArgs i).any fun a => match a with | .local n _ => names.contains n | _ => false then
        match i.op with
        | .cast .sext _ _ => return true
        | .icmp p _ _ => if p == .slt || p == .sle || p == .sgt || p == .sge then return true
        | _ => pure ()
  return false

def ivStep (phiRes : String) (back : List (Value × String)) (lp : Loop) : M (Option Step) := do
  let c ← read
  let mut steps : Array (Option (Value × Bool) × Option Instr) := #[]
  for (v, _) in back do
    let .local n _ := v | return none
    let some d := c.defs.get? n | return none
    match d.op with
    | .bin bop a b =>
      if bop == .add || bop == .sub then
        if isLocal a phiRes && (← invariant b lp) then
          steps := steps.push (some (b, bop == .sub), none); continue
        if bop == .add && isLocal b phiRes && (← invariant a lp) then
          steps := steps.push (some (a, false), none); continue
        return none
      return none
    | .gep _ base [idx] =>
      if isLocal base phiRes && (← invariant idx lp) then
        steps := steps.push (none, some d); continue
      return none
    | _ => return none
  if steps.isEmpty then return none
  match steps[0]! with
  | (none, some d) =>
    let .gep src _ [idx] := d.op | return none
    for s in steps do
      match s with
      | (none, some d2) =>
        let .gep _ _ [idx2] := d2.op | return none
        if valStr idx2 != valStr idx then return none
      | _ => return none
    return some (.gep idx (← allocSize src))
  | (some (fv, fneg), _) =>
    for s in steps do
      match s with
      | (some (v, neg), _) => if valStr v != valStr fv || neg != fneg then return none
      | _ => return none
    return some (.val fv fneg)
  | _ => return none

def kvar (h : String) (env : EnvL) : M (Nat × Array Nat) := do
  if env.lookup h == some "init" then return (← const 0 EXW, #[])
  let k ← match (← getThe St).kvars.get? h with
    | some k => pure k
    | none => do
      let k ← var s!"k_{h}" EXW
      modifyThe St fun s => { s with kvars := s.kvars.insert h k }
      let a ← ge (T k) (I 0)
      let b ← lt (T k) (I TWO32)
      let sid ← side (← andT #[a, b])
      modifyThe St fun s => { s with ksid := s.ksid.insert h sid }
      pure k
  let sid := (← getThe St).ksid.getD h 0
  if env.lookup h == some "prev" then return (← sub (T k) (I 1), #[sid])
  return (k, #[sid])

def choiceIntBool (vals : Array Val) : M (Option Val) := do
  let n ← freshN
  let mut sels := #[]
  for i in [0:vals.size - 1] do sels := sels.push (← var s!"sel#{n}_{i}" 1)
  modifyThe St fun s => { s with selectors := s.selectors ++ sels }
  let mut gids := #[]
  for i in [0:vals.size] do
    let mut lits := #[]
    for x in sels.extract 0 i do lits := lits.push (← notT x)
    if i < sels.size then lits := lits.push sels[i]!
    gids := gids.push (← guard (← andT lits))
  let metaOf : Val → Meta
    | .int x => x.mt | .bool x => x.mt | _ => {}
  let metas := (vals.zip gids).toList.map fun (x, g) => (metaOf x).guarded g
  match vals.back! with
  | .int last =>
    let mut W := last.W
    let mut E := last.E
    for k in [0:sels.size] do
      let i := sels.size - 1 - k
      let .int x := vals[i]! | return none
      W ← ite sels[i]! x.W W
      E ← ite sels[i]! x.E E
    let w := match vals[0]! with | .int x => x.w | _ => 0
    let eb := vals.foldl (fun m x => match x with | .int x => max m x.eb | _ => m) 0
    return some (.int (IntV.mk' W E w (Meta.merge metas) eb))
  | .bool last =>
    let mut B := last.B
    let mut X := last.X
    for k in [0:sels.size] do
      let i := sels.size - 1 - k
      let .bool x := vals[i]! | return none
      B ← ite sels[i]! x.B B
      X ← ite sels[i]! x.X X
    return some (.bool { B, mt := Meta.merge metas, X })
  | _ => return none

def icmpV (pred : ICmp) (a b : IntV) : M BoolV := do
  let ex := T a.E
  let ey := T b.E
  let X ← match pred with
    | .eq => eq ex ey
    | .ne => ne ex ey
    | .slt | .ult => lt ex ey
    | .sgt | .ugt => gt ex ey
    | .sle | .ule => le ex ey
    | .sge | .uge => ge ex ey
  let x := T a.W
  let y := T b.W
  let B ← match pred with
    | .eq => eq x y | .ne => ne x y | .slt => lt x y | .sle => le x y | .sgt => gt x y
    | .sge => ge x y | .ult => ult x y | .ule => ule x y | .ugt => ugt x y | .uge => uge x y
  let X := if a.mt.ops.isEmpty && b.mt.ops.isEmpty then B else X
  return { B, mt := Meta.merge [a.mt, b.mt], X }

def BoolV.both (b : BoolV) : M Nat := if b.X == b.B then pure b.B else andT #[b.B, b.X]

def BoolV.neg (b : BoolV) : M BoolV := do
  let B ← notT b.B
  let X ← if b.X == b.B then pure B else notT b.X
  return { B, mt := b.mt, X }

def lanewise (a b : Option Val) (fn : Val → Val → M (Option Val)) : M (Option Val) := do
  match a, b with
  | some (.vec la), some (.vec lb) =>
    if la.size != lb.size then return none
    let mut out := #[]
    for (x, y) in la.zip lb do
      match x, y with
      | some x, some y => out := out.push (← fn x y)
      | _, _ => out := out.push none
    return some (.vec out)
  | some (.vec _), _ | _, some (.vec _) => return none
  | some a, some b => fn a b
  | _, _ => return none

def binopInt (op : String) (a b : IntV) (w : Nat) (ins : Instr) : M IntV := do
  let mt := Meta.merge [a.mt, b.mt]
  let narrow := w ≤ 32
  let mut eb := max a.eb b.eb + 1
  let mut W := 0
  let mut E := 0
  if op == "add" then
    W ← add (T a.W) (T b.W); E ← add (T a.E) (T b.E)
  else if op == "sub" then
    W ← sub (T a.W) (T b.W); E ← sub (T a.E) (T b.E)
  else if op == "mul" then
    W ← mul (T a.W) (T b.W)
    let (e, eb') ← if ← isConstIV b then scaleExact a (← constVal b)
      else if ← isConstIV a then scaleExact b (← constVal a)
      else mulExact a.E a.eb b.E b.eb
    E := e; eb := eb'
  else if op == "shl" then
    W ← bin .shl (T a.W) (T b.W)
    if ← isConstIV b then
      let c ← constVal b
      if !(0 ≤ c && c < w) then bail "shift amount"
      let (e, eb') ← scaleExact a (2 ^ c.toNat)
      E := e; eb := eb'
    else
      let z ← zxE b.W w
      E ← bin .shl (T a.E) (T z); eb := EXW
  else if op == "udiv" || op == "urem" || op == "sdiv" || op == "srem" then
    let top : TOp := if op == "udiv" then .udiv else if op == "urem" then .urem
      else if op == "sdiv" then .sdiv else .srem
    let unsigned := op == "udiv" || op == "urem"
    W ← bin top (T a.W) (T b.W)
    if mt.ops.isEmpty then
      -- no wrap upstream: the exact result is the IR result
      let E' ← if unsigned then zxE W w else sxE W w
      return IntV.mk' W E' w mt (w + 1) true (some (if unsigned then 'z' else 's'))
    let mut c ← eq (T b.E) (I 0)
    let mut ovf? : Option Nat := none
    if !unsigned && w > 0 then
      let minW : Int := -(2 ^ (w - 1) : Int)
      let ovfW ← andT #[← eq (T a.W) (I minW), ← eq (T b.W) (I (-1))]
      let ovf ← if w ≤ EXW then do
        let ovfE ← andT #[← eq (T a.E) (I minW), ← eq (T b.E) (I (-1))]
        orT #[ovfW, ovfE]
      else pure ovfW
      ovf? := some ovf
      c ← orT #[c, ovf]
    let z ← const 0 EXW
    let q ← bin top (T a.E) (T b.E)
    E ← ite c z q
    if let some ovf := ovf? then
      let sw ← sxE W w
      E ← ite ovf sw E
    if unsigned then
      let n1 ← lt (T a.E) (I 0)
      let n2 ← lt (T b.E) (I 0)
      let o ← orT #[n1, n2]
      let zw ← zxE W w
      E ← ite o zw E
    return IntV.mk' W E w mt (max a.eb (w + 1) + 1)
  else if op == "lshr" || op == "ashr" then
    let l := op == "lshr"
    W ← bin (if l then .lshr else .ashr) (T a.W) (T b.W)
    if mt.ops.isEmpty then
      return IntV.mk' W (← if l then zxE W w else sxE W w) w mt (w + 1) true
        (some (if l then 'z' else 's'))
    let z ← zxE b.W w
    E ← bin .ashr (T a.E) (T z)
    if l then
      let n ← lt (T a.E) (I 0)
      let zw ← zxE W w
      E ← ite n zw E
    return IntV.mk' W E w mt (max a.eb (w + 1))
  else if op == "and" || op == "or" || op == "xor" then
    let top : TOp := if op == "and" then .and else if op == "or" then .or else .xor
    W ← bin top (T a.W) (T b.W)
    E ← bin top (T a.E) (T b.E)
    return IntV.mk' W E w mt (max a.eb b.eb)
  else bail s!"binop {op}"
  let lw := a.lw && b.lw
  if lw then
    -- the IR value is the low w bits of the exact value: one multiplier for the solver
    W ← extract (w - 1) 0 E
  if w ≥ 64 then
    let sid ← side (← range64 E)
    let wide := !((← isConstIV a) || (← isConstIV b)) || mt.wide
    return IntV.mk' W E w (mt.plus (side := #[sid]) (wide := wide)) (min eb 65) lw
  let mut mt := mt
  if narrow && (!mt.leaves.isEmpty || !mt.loops.isEmpty) then
    let oid ← opRec ins E W w op [a, b]
    mt := mt.plus (ops := #[oid])
    if op == "mul" || op == "shl" then
      let mut negc := false
      for x in (if op == "mul" then [a, b] else [a]) do
        if (← isConstIV x) && (← constVal x) < 0 then negc := true
      -- realism: a scaled index is non-negative (not a negative constant's own product)
      if !negc then mt := mt.plus (side := #[← side (← ge (T E) (I 0))])
  return IntV.mk' W E w mt eb lw

def castV (op : CastOp) (a : Option Val) (dt : Ty) (ins : Instr) : M (Option Val) := do
  let some a := a | return none
  let .int dbits := dt | return none
  match a with
  | .bool a =>
    let one : Int := if op == .zext then 1 else -1
    let c1 ← const one dbits
    let c0 ← const 0 dbits
    let W ← ite a.B c1 c0
    let e1 ← const one EXW
    let e0 ← const 0 EXW
    let E ← ite a.B e1 e0
    return some (.int (IntV.mk' W E dbits a.mt 2))
  | .int a =>
    if op == .trunc then
      if dbits == 1 then
        let x ← extract 0 0 a.W
        let B ← eq (T x) (I 1)
        return some (.bool { B, mt := a.mt, X := B })
      let W ← extract (dbits - 1) 0 a.W
      let mut mt := a.mt
      if !a.mt.leaves.isEmpty || !a.mt.loops.isEmpty then
        mt := mt.plus (ops := #[← opRec ins a.E W dbits "trunc" [a]])
      return some (.int (IntV.mk' W a.E dbits mt a.eb a.lw))
    if op == .zext then
      let W ← zeroExt (dbits - a.w) a.W
      let mut mt := a.mt
      if a.w ≤ 32 && (!a.mt.ops.isEmpty || !a.mt.loops.isEmpty) then
        -- a zero-extended exact value is meant to be non-negative
        mt := mt.plus (side := #[← side (← ge (T a.E) (I 0))])
      let ok := a.ext == some 'z' ||
        (a.ext == some 's' && (← isConst a.W) && (← constValW a.W) ≥ 0)
      return some (.int (IntV.mk' W a.E dbits mt a.eb ok (if ok then some 'z' else none)))
    let W ← signExt (dbits - a.w) a.W
    let ok := a.ext == some 's'
    return some (.int (IntV.mk' W a.E dbits a.mt a.eb ok (if ok then some 's' else none)))
  | _ => return none

def paramValue (idx : Nat) (ty : Ty) : M (Option Val) := do
  let c ← read
  let ka := c.k.args[idx]?
  if let .ptr _ as := ty then return some (.ptr (mkPtr (some (.param idx)) (← cint 0 64) as))
  if let some a := ka then
    if a.kind == .builtin then
      let short := AIRLean.Overflow.builtinShort (a.builtin.getD "")
      match ty with
      | .vec n (.int bits) =>
        let mut lanes := #[]
        for i in [0:n] do
          let ax := (["x", "y", "z"][i]?).getD "?"
          lanes := lanes.push (some (.int (← leaf s!"{short}.{ax}" s!"{short}.{ax}" "builtin" bits false)))
        return some (.vec lanes)
      | .int bits =>
        let d := if ["tid", "tgid", "lid", "tptg", "tgpg", "tpg"].contains short then s!"{short}.x" else short
        return some (.int (← leaf s!"{short}.x" d "builtin" bits false))
      | _ => pure ()
  if let .int bits := ty then
    let nm := match ka with
      | some a => if a.name.isEmpty then s!"arg{idx}" else a.name
      | none => s!"arg{idx}"
    let tn := (ka.map (·.typeName)).getD ""
    return some (.int (← leaf s!"p:{nm}" nm "free" bits (!unsignedType tn)))
  return none

def constLoad (root : Nat) (off : Int) (ty : Ty) : M (Option Val) := do
  let c ← read
  let ka := c.k.args[root]?
  let nm := match ka with
    | some a => if a.name.isEmpty then s!"buffer{root}" else a.name
    | none => s!"buffer{root}"
  let signed := !unsignedType ((ka.map (·.typeName)).getD "")
  let tsz := ka.bind (·.typeSize) |>.filter (· != 0)
  match ty with
  | .int bits =>
    if bits == 1 then
      let b ← var s!"c:{nm}+{off}" 1
      return some (.bool { B := b, X := b })
    let esz := max 1 (bits / 8)
    let desc := if tsz == some esz && off % esz == 0 then
        (if off != 0 then s!"{nm}[{off / esz}]" else nm)
      else if off == 0 && tsz == some esz then nm
      else s!"{nm}+{off}B"
    let rec_ := if off ≥ 0 then c.recorded.get? (root, off.toNat, bits) else none
    return some (.int (← leaf s!"c:{nm}+{off}:{bits}" desc "const" bits signed (recorded := rec_)))
  | .vec n (.int bits) =>
    let esz := max 1 (bits / 8)
    let mut lanes := #[]
    for i in [0:n] do lanes := lanes.push (← constLoad root (off + i * esz) (.int bits))
    return some (.vec lanes)
  | _ => return none

/-- A dynamic-offset read from constant buffer `root` (e.g. `shape[dim]` / `strides[dim]`).
Uses `kind := "const"` and the parameter's name/signedness so realism (`E ≥ 0`) applies. -/
def dynConstLoad (root : Nat) (ty : Ty) : M (Option Val) := do
  let c ← read
  let ka := c.k.args[root]?
  let nm := match ka with
    | some a => if a.name.isEmpty then s!"buffer{root}" else a.name
    | none => s!"buffer{root}"
  let signed := !unsignedType ((ka.map (·.typeName)).getD "")
  match ty with
  | .int bits =>
    if bits == 1 then return some (← freshBool false)
    let v ← freshLeaf s!"c:{nm}[dim]" bits (signed := signed) (data := false) (kind := "const")
      (desc := some s!"{nm}[dim]")
    return some (.int v)
  | .vec n (.int bits) =>
    let mut lanes := #[]
    for _ in [0:n] do lanes := lanes.push (← dynConstLoad root (.int bits))
    return some (.vec lanes)
  | _ => return none

def minmax? (name : String) : Option (Bool × Bool) :=
  let pre := [("llvm.smin.", true, true), ("llvm.smax.", true, false), ("llvm.umin.", false, true),
              ("llvm.umax.", false, false), ("air.min.s.", true, true), ("air.max.s.", true, false),
              ("air.min.u.", false, true), ("air.max.u.", false, false)]
  (pre.find? fun (p, _, _) => name.startsWith p).map fun (_, s, mn) => (s, mn)

def termOf (b : Block) : Option Instr := b.instrs.back?

def disjointOr (ins : Instr) (a b : IntV) : M Bool := do
  let (a0, b0) := match ins.op with | .bin _ x y => (x, y) | _ => (.md "", .md "")
  let constExact (x : IntV) : M Bool := do
    if !(← isConstIV x) then return false
    if !(← isConst x.E) then return false
    return (← constValW x.E) == (← constVal x)
  let cb ← constExact b
  let ca ← constExact a
  if !cb && !ca then return false
  let c ← constVal (if cb then b else a)
  if c < 0 then return false
  let tz := trailingZeros (← read).defs (if cb then a0 else b0)
  return c < 2 ^ tz

private def choiceAux (fuel : Nat) (vals : Array (Option Val)) : M (Option Val) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    if vals.isEmpty || vals.any (·.isNone) then return none
    let vals := vals.map (·.get!)
    if vals.size == 1 then return some vals[0]!
    let tag := vals[0]!.tag
    if vals.any (·.tag != tag) then return none
    match vals[0]! with
    | .int _ | .bool _ => choiceIntBool vals
    | .ptr p0 =>
      let ps := vals.filterMap fun | .ptr p => some p | _ => none
      if ps.any (·.root != p0.root) then return some (← nullPtr p0.space)
      let off ← choiceAux fuel (ps.map fun p => some (.int p.off))
      match off with
      | some (.int o) => return some (.ptr (mkPtr p0.root o p0.space))
      | _ => bail "pointer choice"
    | .vec l0 =>
      let ls := vals.filterMap fun | .vec l => some l | _ => none
      if ls.any (·.size != l0.size) then return none
      let mut out := #[]
      for i in [0:l0.size] do out := out.push (← choiceAux fuel (ls.map (·[i]!)))
      return some (.vec out)
    | .agg l0 =>
      let ls := vals.filterMap fun | .agg l => some l | _ => none
      if ls.any (·.size != l0.size) then return none
      let mut out := #[]
      for i in [0:l0.size] do out := out.push (← choiceAux fuel (ls.map (·[i]!)))
      return some (.agg out)

def choice (vals : Array (Option Val)) : M (Option Val) := choiceAux 1024 vals

private def selectAux (fuel : Nat) (c t f : Option Val) : M (Option Val) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let isVec : Option Val → Bool := fun | some (.vec _) => true | _ => false
    if isVec c || isVec t || isVec f then
      let (some (.vec tl), some (.vec fl)) := (t, f) | return none
      let cl : Array (Option Val) := match c with
        | some (.vec l) => l
        | _ => Array.replicate tl.size c
      let n := min cl.size (min tl.size fl.size)
      let mut out := #[]
      for i in [0:n] do out := out.push (← selectAux fuel cl[i]! tl[i]! fl[i]!)
      return some (.vec out)
    match c, t, f with
    | some (.bool cb), some t, some f =>
      match t, f with
      | .int ti, .int fi =>
        let gt ← guard cb.B
        let gf ← guard (← notT cb.B)
        let W ← ite cb.B ti.W fi.W
        let E ← ite cb.B ti.E fi.E
        return some (.int (IntV.mk' W E ti.w
          (Meta.merge [cb.mt, ti.mt.guarded gt, fi.mt.guarded gf]) (max ti.eb fi.eb)))
      | .bool tb, .bool fb =>
        let B ← ite cb.B tb.B fb.B
        let X ← ite cb.X tb.X fb.X
        return some (.bool { B, mt := Meta.merge [cb.mt, tb.mt, fb.mt], X })
      | .ptr tp, .ptr fp =>
        if tp.root != fp.root then return some (← nullPtr tp.space)
        let off ← selectAux fuel c (some (.int tp.off)) (some (.int fp.off))
        match off with
        | some (.int o) => return some (.ptr (mkPtr tp.root o tp.space))
        | _ => bail "pointer select"
      | _, _ => return none
    | _, _, _ => choice #[t, f]

def select (c t f : Option Val) : M (Option Val) := selectAux 1024 c t f

private def getAtAux : Option Val → List Nat → Option Val
  | v, [] => v
  | some (.agg elems), idx :: rest =>
    if idx < elems.size then getAtAux elems[idx]! rest else none
  | _, _ => none

private def initAggAux : Nat → Ty → M (Option Val)
  | 0, _ => return none
  | fuel + 1, t => do
    match (← read).m.resolve t with
    | .struct fs _ =>
      let mut elems := #[]
      for ft in fs do elems := elems.push (← initAggAux fuel ft)
      return some (.agg elems)
    | .arr n et =>
      if n ≤ 32 then
        let mut elems := #[]
        for _ in [0:n] do elems := elems.push (← initAggAux fuel et)
        return some (.agg elems)
      else return none
    | _ => return none

private def setAtAux : Option Val → List Nat → Option Val → Option Val
  | _, [], val => val
  | some (.agg elems), idx :: rest, val =>
    if h : idx < elems.size then
      some (.agg (elems.set idx (setAtAux elems[idx] rest val) h))
    else none
  | _, _, _ => none

mutual

private def vAux (fuel : Nat) (val : Value) (env : EnvL) : M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    match val with
    | .int (.int bits) value =>
      if bits == 1 then
        let b ← bool (value != 0)
        return some (.bool { B := b, X := b })
      return some (.int (← cint value bits))
    | .int _ _ => return none
    | .local name ty =>
      let c ← read
      if let some idx := c.params.get? name then
        if let some (some r) := (← getThe St).pmemo.get? name then return some r
        let r ← paramValue idx ty
        modifyThe St fun s => { s with pmemo := s.pmemo.insert name r }
        return r
      let some ins := c.defs.get? name | bail s!"undefined %{name}"
      let key := (name, env)
      match (← getThe St).memo.get? key with
      | some .prog => bail "cyclic value"
      | some (.done r) => return r
      | none =>
        if c.depth ≥ MAX_DEPTH then bail "definition chain too deep"
        modifyThe St fun s => { s with memo := s.memo.insert key .prog }
        let r ← tryCatch (withReader (fun c => { c with depth := c.depth + 1 }) (instrAux fuel ins env)) fun e => do
          modifyThe St fun s => { s with memo := s.memo.erase key }
          throw e
        modifyThe St fun s => { s with memo := s.memo.insert key (.done r) }
        return r
    | .undef ty | .poison ty =>
      let m := (← read).m
      match m.resolve ty with
      | .int bits => return some (.int (← freshLeaf "undef" bits))
      | .struct fs _ =>
        let mut elems := #[]
        for ft in fs do elems := elems.push (← vAux fuel (.undef ft) env)
        return some (.agg elems)
      | .arr n et =>
        if n ≤ 32 then
          let mut elems := #[]
          for _ in [0:n] do elems := elems.push (← vAux fuel (.undef et) env)
          return some (.agg elems)
        else return none
      | _ => return none
    | .zero ty =>
      let m := (← read).m
      match m.resolve ty with
      | .vec n (.int bits) =>
        let z ← cint 0 bits
        return some (.vec (Array.replicate n (some (.int z))))
      | .int bits => return some (.int (← cint 0 bits))
      | .struct fs _ =>
        let mut elems := #[]
        for ft in fs do elems := elems.push (← vAux fuel (.zero ft) env)
        return some (.agg elems)
      | .arr n et =>
        if n ≤ 32 then
          let mut elems := #[]
          for _ in [0:n] do elems := elems.push (← vAux fuel (.zero et) env)
          return some (.agg elems)
        else return none
      | _ => return none
    | .agg ty elems =>
      let m := (← read).m
      match m.resolve ty with
      | .vec _ _ =>
        let mut lanes := #[]
        for e in elems do lanes := lanes.push (← vAux fuel e env)
        return some (.vec lanes)
      | .struct _ _ | .arr _ _ =>
        let mut out := #[]
        for e in elems do out := out.push (← vAux fuel e env)
        return some (.agg out)
      | _ => return none
    | .null ty =>
      let sp := match ty with | .ptr _ a => a | _ => 0
      return some (← nullPtr sp)
    | .global name ty =>
      let sp := match ty with | .ptr _ a => a | _ => 0
      return some (.ptr (mkPtr (some (.glob name)) (← cint 0 64) sp))
    | .cexpr ty (.cast op a) =>
      if op == "bitcast" || op == "addrspacecast" then
        let b ← vAux fuel a env
        match b, ty with
        | some (.ptr p), .ptr _ as => return some (.ptr { p with space := as })
        | _, _ => return b
      return none
    | .cexpr _ (.gep src _ base idx) => gepAux fuel base idx src env none
    | _ => return none

private def vStepAux (fuel : Nat) (s : Step) (env : EnvL) : M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    match s with
    | .val x _ => vAux fuel x env
    | .gep idx size =>
      let some (.int x) ← vAux fuel idx env | return none
      let x ← if x.w < 64 then do
          let W ← signExt (64 - x.w) x.W
          pure (IntV.mk' W x.E 64 x.mt x.eb)
        else pure x
      let (E, eb) ← scaleExact x size
      let W ← mul (T x.W) (I size)
      return some (.int (IntV.mk' W E 64 x.mt eb))

private def instrAux (fuel : Nat) (ins : Instr) (env : EnvL) : M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    let ty := ins.ty
    match ins.op with
    | .bin bop a0 b0 =>
      let op := bopStr bop
      if op.startsWith "f" then return ← opaqueV ty
      let a ← vAux fuel a0 env
      let b ← vAux fuel b0 env
      let et := match ty with | .vec _ e => e | t => t
      let .int bits := et | return none
      if bits == 1 then
        let fb : Option TOp := match bop with
          | .and => some .and | .or => some .or | .xor => some .xor | _ => none
        let some fb := fb | return none
        return ← lanewise a b fun x y => do
          match x, y with
          | .bool x, .bool y =>
            let B ← bin fb (T x.B) (T y.B)
            let X ← bin fb (T x.X) (T y.X)
            return some (.bool { B, mt := Meta.merge [x.mt, y.mt], X })
          | _, _ => return none
      let mut op := op
      if op == "or" then
        if let (some (.int ia), some (.int ib)) := (a, b) then
          if ← disjointOr ins ia ib then op := "add"
      if op == "ashr" || op == "lshr" then
        if let some (.int ib) := b then
          if ← isConstIV ib then
            if let some r ← shiftPairAux fuel ins env (← constVal ib) bits then return some (.int r)
      let op' := op
      lanewise a b fun x y => do
        match x, y with
        | .int x, .int y => return some (.int (← binopInt op' x y bits ins))
        | _, _ => bail "binop of non-integers"
    | .icmp pred a0 b0 =>
      let a ← vAux fuel a0 env
      let b ← vAux fuel b0 env
      match a, b with
      | some (.ptr _), _ | _, some (.ptr _) => return some (← freshBool)
      | _, _ =>
        lanewise a b fun x y => do
          match x, y with
          | .int x, .int y => return some (.bool (← icmpV pred x y))
          | _, _ => return none
    | .fcmp _ _ _ => return some (← freshBool true)
    | .select c0 t0 f0 =>
      let c ← vAux fuel c0 env
      let t ← vAux fuel t0 env
      let f ← vAux fuel f0 env
      select c t f
    | .cast op a0 dst =>
      match op with
      | .zext | .sext | .trunc =>
        let a ← vAux fuel a0 env
        let dt := match dst with | .vec _ e => e | t => t
        match a with
        | some (.vec lanes) =>
          let mut out := #[]
          for x in lanes do out := out.push (← castV op x dt ins)
          return some (.vec out)
        | _ => castV op a dt ins
      | .bitcast | .addrspacecast =>
        let a ← vAux fuel a0 env
        match a, ty with
        | some (.ptr p), .ptr _ as => return some (.ptr { p with space := as })
        | some (.int x), .int bits => if bits == x.w then return a else pure ()
        | _, _ => pure ()
        match ty with
        | .int bits => return some (.int (← freshLeaf "bitcast" bits (data := true) (kind := "data")))
        | _ => return none
      | .fptosi | .fptoui => opaqueV ty true
      | .inttoptr =>
        let sp := match ty with | .ptr _ a => a | _ => 0
        return some (← nullPtr sp)
      | _ => opaqueV ty
    | .freeze a => vAux fuel a env
    | .phi inc => phiAux fuel ins inc env
    | .gep src base idx => gepAux fuel base idx src env (some ins)
    | .load lty p _ => loadAux fuel ins lty p env
    | .call callee _ args _ => callAux fuel ins callee args env
    | .extractelement vec0 idx0 =>
      let vec ← vAux fuel vec0 env
      let idx ← vAux fuel idx0 env
      if let (some (.vec lanes), some (.int i)) := (vec, idx) then
        if ← isConstIV i then
          let k ← constVal i
          if 0 ≤ k && k < lanes.size then return lanes[k.toNat]!
      opaqueV ty
    | .insertelement vec0 elt0 idx0 =>
      let vec ← vAux fuel vec0 env
      let elt ← vAux fuel elt0 env
      let idx ← vAux fuel idx0 env
      if let (some (.vec lanes), some (.int i)) := (vec, idx) then
        if ← isConstIV i then
          let k ← constVal i
          if 0 ≤ k && k < lanes.size then return some (.vec (lanes.set! k.toNat elt))
      opaqueV ty
    | .shufflevector a0 b0 mask =>
      let a ← vAux fuel a0 env
      let b ← vAux fuel b0 env
      if let (some (.vec la), some (.vec lb)) := (a, b) then
        let both := la ++ lb
        return some (.vec (mask.toArray.map fun i => match i with
          | some i => if i < both.size then both[i]! else none
          | none => none))
      opaqueV ty
    | .alloca _ _ _ =>
      let r := ins.res.getD ""
      return some (.ptr (mkPtr (some (.alloca r)) (← cint 0 64) 0))
    | .extractvalue agg0 idxs =>
      match getAtAux (← vAux fuel agg0 env) idxs with
      | some r => return some r
      | none => opaqueV ty
    | .insertvalue agg0 elt0 idxs =>
      let a0 ← vAux fuel agg0 env
      let a ← match a0 with
        | some (.agg _) => pure a0
        | _ => initAggAux 6 ty
      let ev ← vAux fuel elt0 env
      match setAtAux a idxs ev with
      | some r => return some r
      | none => opaqueV ty
    | _ => opaqueV ty

private def shiftPairAux (fuel : Nat) (ins : Instr) (env : EnvL) (k : Int) (w : Nat) : M (Option IntV) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    let src := match ins.op with | .bin _ a _ => a | _ => .md ""
    let defs := (← read).defs
    let d := match src with
      | .local n _ => defs.get? n
      | _ => none
    let some d := d | return none
    let .bin .shl x0 k0 := d.op | return none
    if !(0 < k && k < w) then return none
    let some (.int kb) ← vAux fuel k0 env | return none
    if !(← isConstIV kb) || (← constVal kb) != k then return none
    let some (.int x) ← vAux fuel x0 env | return none
    if x.w != w then return none
    let nb := w - k.toNat
    let Tm ← extract (nb - 1) 0 x.W
    let signed := match ins.op with | .bin .ashr _ _ => true | _ => false
    let W ← if signed then signExt k.toNat Tm else zeroExt k.toNat Tm
    let mut mt := x.mt
    if !x.mt.leaves.isEmpty || !x.mt.loops.isEmpty then
      mt := mt.plus (ops := #[← opRec ins x.E Tm nb "trunc" [x]])
    return some (IntV.mk' W x.E w mt x.eb false)

private def phiAux (fuel : Nat) (ins : Instr) (inc : List (Value × String)) (env : EnvL) : M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    let c ← read
    let res := ins.res.getD ""
    let lbl := c.blockOf.getD res ""
    let some lp := c.loops.get? lbl | do
      let mut vs := #[]
      for (x, _) in inc do vs := vs.push (← vAux fuel x env)
      choice vs
    let outside := inc.filter fun (_, p) => !lp.body.contains p
    let back := inc.filter fun (_, p) => lp.body.contains p
    let outsideVals : M (Array (Option Val)) := do
      let mut vs := #[]
      for (x, _) in outside do vs := vs.push (← vAux fuel x env)
      return vs
    if env.lookup lbl == some "init" || back.isEmpty then return ← choice (← outsideVals)
    if let some step ← ivStep res back lp then
      let neg := match step with | .val _ n => n | .gep _ _ => false
      let init ← choice (← outsideVals)
      let st ← vStepAux fuel step env
      let (k, sids) ← kvar lbl env
      match init, st with
      | some (.int init), some (.int st) =>
        let w := init.w
        let kw ← extract (w - 1) 0 k
        let (kE, keb) ← mulExact k 34 st.E st.eb
        let prod ← mul (T kw) (T st.W)
        let mut W ← if neg then sub (T init.W) (T prod) else add (T init.W) (T prod)
        let E ← if neg then sub (T init.E) (T kE) else add (T init.E) (T kE)
        if init.lw && st.lw then W ← extract (w - 1) 0 E
        -- the induction variable itself is assumed not to wrap
        let rng ← if ← ivSigned res inc lp then do
            let a ← ge (T E) (I (-(2 ^ (w - 1))))
            let b ← lt (T E) (I (2 ^ (w - 1)))
            andT #[a, b]
          else do
            let a ← ge (T E) (I 0)
            let b ← lt (T E) (I (2 ^ w))
            andT #[a, b]
        let sid ← side rng
        let mt := (Meta.merge [init.mt, st.mt]).plus (loops := #[lbl]) (side := sids.push sid)
        return some (.int (IntV.mk' W E w mt (max init.eb keb + 1) (init.lw && st.lw)))
      | some (.ptr ip), some (.int st) =>
        let o := ip.off
        let (kE, keb) ← mulExact k 34 st.E st.eb
        let k64 ← extract 63 0 k
        let prod ← mul (T k64) (T st.W)
        let W ← add (T o.W) (T prod)
        let E ← add (T o.E) (T kE)
        let sid ← side (← range64 E)
        let mt := (Meta.merge [o.mt, st.mt]).plus (loops := #[lbl]) (side := sids.push sid)
          (wide := true)
        return some (.ptr (mkPtr ip.root (IntV.mk' W E 64 mt (max o.eb keb + 1)) ip.space))
      | _, _ => return ← opaqueV ins.ty
    -- an accumulator: opaque in branch conditions (an under-approximation there could make a
    -- reachable access look unreachable)
    if (env.lookup "#cond").isSome then return ← opaqueV ins.ty
    if let some acc ← accSelectAux fuel ins back outside lp lbl env then return some acc
    -- other accumulators: the value on loop entry or after one iteration (Meta.under)
    let r ← if (env.filter fun (h, _) => !h.startsWith "#").length ≥ 3 then opaqueV ins.ty
      else do
        let first ← choice (← outsideVals)
        let env1 := envSet env lbl "init"
        let mut bs := #[]
        for (x, _) in back do bs := bs.push (← vAux fuel x env1)
        let second ← choice bs
        choice #[first, second]
    if let some (.int r) := r then
      if r.w ≤ 32 && back.any (fun (x, _) => match x with
          | .local n _ => match c.defs.get? n with
            | some i => match i.op with
              | .bin .add _ _ | .bin .sub _ _ | .bin .mul _ _ | .bin .shl _ _ => true
              | _ => false
            | none => false
          | _ => false) then
        return some (.int { r with mt := r.mt.plus (under := true) })
    return r

private def accSelectAux (fuel : Nat) (phiI : Instr) (back outside : List (Value × String)) (lp : Loop)
    (lbl : String) (env : EnvL) : M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    let c ← read
    let res := phiI.res.getD ""
    let strs := back.map fun (x, _) => valStr x
    if strs.eraseDups.length != 1 then return none
    let .local bn _ := back.head!.1 | return none
    let some d := c.defs.get? bn | return none
    let (dop, x, y) ← match d.op with
      | .bin .add x y => pure ("add", x, y)
      | .bin .sub x y => pure ("sub", x, y)
      | _ => return none
    let (x, y) := if dop == "add" && isLocal y res then (y, x) else (x, y)
    let sel := match y with
      | .local n _ => c.defs.get? n
      | _ => none
    let some sel := sel | return none
    let .select _ sa sb := sel.op | return none
    if !isLocal x res then return none
    if !(← invariant sa lp) || !(← invariant sb lp) then return none
    let mut ivs := #[]
    for (o, _) in outside do ivs := ivs.push (← vAux fuel o env)
    let init ← choice ivs
    let a ← vAux fuel sa env
    let b ← vAux fuel sb env
    let some (.int init) := init | return none
    let (some (.int a), some (.int b)) := (a, b) | return none
    if a.w != init.w || b.w != init.w then return none
    let w := init.w
    let (k, sids) ← kvar lbl env
    let j ← freshLeaf "acc" 32 (signed := false) (kind := "acc")
      (desc := some s!"steps taken by accumulator %{res}")
    let (ja, eba) ← mulExact j.E 34 a.E a.eb
    let kmj ← sub (T k) (T j.E)
    let (kb, ebb) ← mulExact kmj 34 b.E b.eb
    let jw ← extract (w - 1) 0 j.E
    let kw ← extract (w - 1) 0 k
    modifyThe St fun s => { s with accSteps := s.accSteps.push (j.E, k) }
    let p1 ← mul (T jw) (T a.W)
    let km ← sub (T kw) (T jw)
    let p2 ← mul (T km) (T b.W)
    let sW ← add (T p1) (T p2)
    let sE ← add (T ja) (T kb)
    let (W, E) ← if dop == "sub" then do pure (← sub (T init.W) (T sW), ← sub (T init.E) (T sE))
      else do pure (← add (T init.W) (T sW), ← add (T init.E) (T sE))
    let sid ← side (← le (T j.E) (T k))
    let mut mt := (Meta.merge [init.mt, a.mt, b.mt, j.mt]).plus (loops := #[lbl])
      (side := sids.push sid)
    if w ≥ 64 then
      mt := mt.plus (side := #[← side (← range64 E)]) (wide := true)
    else
      mt := mt.plus (ops := #[← opRec d E W w dop [init, a, b]])
    return some (.int (IntV.mk' W E w mt (max init.eb (max eba ebb) + 2)))

private def gepAux (fuel : Nat) (base0 : Value) (idxs : List Value) (src : Ty) (env : EnvL) (_ins : Option Instr) :
    M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    let some (.ptr base) ← vAux fuel base0 env | return none
    let mut off := base.off
    let mut t := src
    let mut terms : Array IntV := #[]
    let mut baseTerms := #[]
    for x in base.terms do
      if !(← isZero x) then baseTerms := baseTerms.push x
    let mut size := 0
    let mut n := 0
    for iv in idxs do
      if n == 0 then size ← allocSize t
      else
        let rt := (← read).L.resolve t
        match rt with
        | .struct fs packed =>
          let .int _ k := iv | bail "struct gep"
          let offs ← layoutR ((← read).L.fieldOffsets fs packed)
          terms := terms.push (← cint (offs[k.toNat]?.getD 0) 64)
          t := fs[k.toNat]?.getD .void
          n := n + 1
          continue
        | .arr _ e => t := e; size ← allocSize e
        | .vec _ e => t := e; size ← storeSize e
        | _ => bail "gep type"
      n := n + 1
      let x ← vAux fuel iv env
      let mut x ← match x with
        | some (.int x) => pure x
        | _ => bail "vector gep"
      if x.w < 64 then
        let W ← signExt (64 - x.w) x.W
        x := IntV.mk' W x.E 64 x.mt x.eb (x.ext == some 's')
      if size != 1 then
        let _c ← cint size 64
        let (E, eb) ← scaleExact x size
        let W ← if x.lw then extract 63 0 E else mul (T x.W) (T _c.W)
        let sid ← side (← range64 E)
        x := IntV.mk' W E 64 (x.mt.plus (side := #[sid])) (min eb 65) x.lw
      terms := terms.push x
    for x in terms do
      let lw := off.lw && x.lw
      let E ← add (T off.E) (T x.E)
      let W ← if lw then extract 63 0 E else add (T off.W) (T x.W)
      let wide := !((← isConstIV off) || (← isConstIV x)) || off.mt.wide || x.mt.wide
      off := IntV.mk' W E 64 ((Meta.merge [off.mt, x.mt]).plus (wide := wide))
        (min (max off.eb x.eb + 1) 66) lw
    let mut all := baseTerms
    for x in terms do
      if !(← isZero x) then all := all.push x
    return some (.ptr (mkPtr base.root off base.space (some (if all.isEmpty then #[off] else all))))

private def loadAux (fuel : Nat) (_ins : Instr) (ty : Ty) (p0 : Value) (env : EnvL) : M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    let c ← read
    let p ← vAux fuel p0 env
    if let .ptr _ as := ty then return some (← nullPtr as)
    if let some (.ptr pv) := p then
      if let some (.alloca name) := pv.root then
        if !c.escapingAllocas.contains name && (← isConstIV pv.off) then
          let off ← constVal pv.off
          if let some (sz, stored) := c.allocaStores.get? (name, off) then
            let loadSz := match c.L.info ty with | .ok ti => ti.size | .error _ => 0
            let rty := c.m.resolve ty
            if loadSz == sz && stored.all (fun sv => c.m.resolve sv.ty == rty) then
              if stored.size == 1 then
                return ← vAux fuel stored[0]! env
              else if !stored.isEmpty then
                let mut vals := #[]
                for sv in stored do vals := vals.push (← vAux fuel sv env)
                return ← choice vals
      if let some (.param root) := pv.root then
        if pv.space == 2 then
          if ← isConstIV pv.off then
            return ← constLoad root (← constVal pv.off) ty
          else
            return ← dynConstLoad root ty
      if let some (.glob g) := pv.root then
        let gv := c.m.globals.find? (·.name == g)
        if let some gv := gv then
          if (c.fcSet.contains g || gv.externallyInitialized) then
            if let .int bits := ty then
              if bits == 1 then
                if let some rv := c.fcValues.get? g then
                  let b ← bool (rv != 0)
                  return some (.bool { B := b, X := b })
                let b ← var s!"fc:{g}" 1
                return some (.bool { B := b, X := b })
              if let some rv := c.fcValues.get? g then return some (.int (← cint rv bits))
              return some (.int (← leaf s!"fc:{g}" s!"function constant {g}" "fc" bits true))
    let data := match p with
      | some (.ptr pv) => pv.space != 2
      | _ => true
    opaqueV ty data

private def callAux (fuel : Nat) (ins : Instr) (callee : String) (args : List Value) (env : EnvL) :
    M (Option Val) := do
  match fuel with
  | 0 => bail "definition chain too deep"
  | fuel + 1 =>
    if let some (signed, ismin) := minmax? callee then
      if let ([a0, b0], .int _) := (args, ins.ty) then
        let a ← vAux fuel a0 env
        let b ← vAux fuel b0 env
        if let (some (.int a), some (.int b)) := (a, b) then
          let cw ← if signed then lt (T a.W) (T b.W) else ult (T a.W) (T b.W)
          let ce ← lt (T a.E) (T b.E)
          let mt := Meta.merge [a.mt, b.mt]
          let eb := max a.eb b.eb
          if ismin then
            let W ← ite cw a.W b.W
            let E ← ite ce a.E b.E
            return some (.int (IntV.mk' W E a.w mt eb))
          let W ← ite cw b.W a.W
          let E ← ite ce b.E a.E
          return some (.int (IntV.mk' W E a.w mt eb))
    if ins.ty matches .void then return none
    opaqueV ins.ty

end

def v (val : Value) (env : EnvL) : M (Option Val) := vAux 10000 val env
def vStep (s : Step) (env : EnvL) : M (Option Val) := vStepAux 10000 s env
def instr (ins : Instr) (env : EnvL) : M (Option Val) := instrAux 10000 ins env
def shiftPair (ins : Instr) (env : EnvL) (k : Int) (w : Nat) : M (Option IntV) := shiftPairAux 10000 ins env k w
def phi (ins : Instr) (inc : List (Value × String)) (env : EnvL) : M (Option Val) := phiAux 10000 ins inc env
def accSelect (phiI : Instr) (back outside : List (Value × String)) (lp : Loop)
    (lbl : String) (env : EnvL) : M (Option Val) := accSelectAux 10000 phiI back outside lp lbl env
def gep (base0 : Value) (idxs : List Value) (src : Ty) (env : EnvL) (ins : Option Instr) :
    M (Option Val) := gepAux 10000 base0 idxs src env ins
def load (ins : Instr) (ty : Ty) (p0 : Value) (env : EnvL) : M (Option Val) := loadAux 10000 ins ty p0 env
def call (ins : Instr) (callee : String) (args : List Value) (env : EnvL) :
    M (Option Val) := callAux 10000 ins callee args env

def cond (val : Value) (env : EnvL) : M (Option BoolV) := do
  let env := envSet env "#cond" "1"
  match ← safeE (v val env) with
  | some (.bool b) => return some b
  | _ => return none

def pathConds (lbl : String) (env : EnvL := []) (within : Option (Std.HashSet String) := none) :
    M (Array BoolV) := do
  let c ← read
  let mut out := #[]
  let mut d := c.idom.get? lbl
  let mut a := lbl
  for _ in [0:c.idom.size + 1] do
    let some dd := d | break
    if dd == a then break
    if within.all (·.contains dd) then
      if let some t := (c.blocks.get? dd).bind termOf then
        match t.op with
        | .condbr cv tl fl =>
          if tl != fl then
            if ← edgeDominates dd tl lbl then
              if let some x ← cond cv env then out := out.push x
            else if ← edgeDominates dd fl lbl then
              if let some x ← cond cv env then out := out.push (← x.neg)
        | .switch sv dflt cases =>
          let x ← safeE (v sv (envSet env "#cond" "1"))
          if let some (.int x) := x then
            for (cv, cl) in cases do
              if (cases.filter (·.2 == cl)).length == 1 && cl != dflt then
                if ← edgeDominates dd cl lbl then
                  let k ← const cv x.w
                  let B ← eq (T x.W) (T k)
                  let X ← eq (T x.E) (I cv)
                  out := out.push { B, mt := x.mt, X }
        | _ => pure ()
    a := dd
    d := c.idom.get? dd
  return out

def orderedExit (cv : Value) (h : String) (env : EnvL) (contIfTrue : Bool) :
    M (Option BoolV) := do
  let .local cn _ := cv | return none
  let some ins := (← read).defs.get? cn | return none
  let .icmp pred a0 b0 := ins.op | return none
  if pred != .eq && pred != .ne then return none
  if (pred == .ne) != contIfTrue then return none
  let envc := envSet env "#cond" "1"
  let vals ← tryCatch (do
      let xp ← v a0 envc
      let yp ← v b0 envc
      let xn ← v a0 [("#cond", "1")]
      let yn ← v b0 [("#cond", "1")]
      pure (some (xp, yp, xn, yn)))
    fun e => match e with | .tool _ => throw e | _ => pure none
  let some (some (.int xp), some (.int yp), some (.int xn), some (.int yn)) := vals | return none
  let dx := xp.mt.loops.contains h
  let dy := yp.mt.loops.contains h
  let (X, Y, Xn) ← if dx && !dy then pure (xp, yp, xn)
    else if dy && !dx then pure (yp, xp, yn)
    else return none
  let up ← gt (T Xn.E) (T X.E)
  let down ← lt (T Xn.E) (T X.E)
  let l1 ← lt (T X.E) (T Y.E)
  let a1 ← andT #[up, l1]
  let g1 ← gt (T X.E) (T Y.E)
  let a2 ← andT #[down, g1]
  let nu ← notT up
  let nd' ← notT down
  let ne' ← ne (T X.W) (T Y.W)
  let a3 ← andT #[nu, nd', ne']
  let o ← orT #[a1, a2, a3]
  return some { B := o, mt := Meta.merge [X.mt, Y.mt, Xn.mt], X := o }

def loopCond (h : String) : M (Option BoolV) := do
  if let some r := (← getThe St).loopcond.get? h then return r
  modifyThe St fun s => { s with loopcond := s.loopcond.insert h none }
  let c ← read
  let some lp := c.loops.get? h | return none
  let (k, _) ← kvar h []
  let env : EnvL := [(h, "prev")]
  let mut alts := #[]
  let mut metas := #[]
  for latch in lp.latches do
    let mut conds := (← pathConds latch env (some lp.body))
    if let some t := (c.blocks.get? latch).bind termOf then
      if let .condbr cv tl _ := t.op then
        let contIfTrue := tl == h
        let mut x ← orderedExit cv h env contIfTrue
        if x.isNone then
          x ← cond cv env
          if let some y := x then
            if !contIfTrue then x := some (← y.neg)
        if let some y := x then conds := conds.push y
    if conds.isEmpty then alts := alts.push (← bool true)
    else
      let mut bs := #[]
      for x in conds do bs := bs.push (← x.both)
      alts := alts.push (← andT bs)
    metas := metas ++ conds.map (·.mt)
  let k0 ← eq (T k) (I 0)
  let o ← orT (#[k0] ++ alts)
  let r : BoolV := { B := o, mt := (Meta.merge metas.toList).plus (loops := #[h]), X := o }
  modifyThe St fun s => { s with loopcond := s.loopcond.insert h (some r) }
  return some r

/-! ### Accesses and queries -/

structure Access where
  ins : Instr
  ptr : Value
  size : Nat
  kind : String
  lbl : String

def sizeOf (t : Ty) : M Nat := do
  match (← read).L.info t with
  | .ok i => return max 1 i.size
  | .error _ => return 1

def accesses : M (Array Access) := do
  let c ← read
  let mut out := #[]
  for b in c.fn.blocks do
    if !c.reach.contains b.label then continue
    for ins in b.instrs do
      match ins.op with
      | .load ty p _ => out := out.push ⟨ins, p, ← sizeOf ty, "load", b.label⟩
      | .store x p _ => out := out.push ⟨ins, p, ← sizeOf x.ty, "store", b.label⟩
      | .atomicrmw _ p x _ => out := out.push ⟨ins, p, ← sizeOf x.ty, "atomicrmw", b.label⟩
      | .cmpxchg p _ x _ _ _ => out := out.push ⟨ins, p, ← sizeOf x.ty, "cmpxchg", b.label⟩
      | .call nm _ args _ =>
        if ["llvm.lifetime", "llvm.dbg", "llvm.assume", "air.is_uniform"].any fun p => nm.startsWith p then
          continue
        for a in args do
          if let .ptr pt as := a.ty then
            if as == 1 || as == 2 then out := out.push ⟨ins, a, ← sizeOf pt, s!"call {nm}", b.label⟩
      | _ => pure ()
  return out

def builtinConstraints (keys : Array String) : M (Array Nat) := do
  let c ← read
  let mut cs := #[]
  let lv := (← getThe St).leaves
  let var' (nm : String) : M (Option Nat) := do
    match lv.get? nm with
    | some lf => return some (← zxE lf.var lf.w)
    | none => return none
  for key in keys do
    let some lf := lv.get? key | continue
    if lf.kind != "builtin" then continue
    let x ← zxE lf.var lf.w
    let base := (key.splitOn ".").head!
    if base == "lane" || base == "qlane" then
      cs := cs.push (← lt (T x) (I (if base == "lane" then 32 else 4)))
    else if base == "sgid" || base == "qgid" then
      cs := cs.push (← lt (T x) (I (if base == "sgid" then 32 else 256)))
    else if base == "lindex" then
      cs := cs.push (← lt (T x) (I 1024))
    else if ["tpsg", "tew", "sgptg", "dsgptg", "qgptg", "dqgptg", "tptg", "dtptg"].contains base then
      let a ← ge (T x) (I 1)
      let b ← le (T x) (I 1024)
      cs := cs.push (← andT #[a, b])
    else if ["tgpg", "tpg", "dtgpg", "gsize"].contains base then
      cs := cs.push (← ge (T x) (I 1))
  for ax in ["x", "y", "z"] do
    let tid ← var' s!"tid.{ax}"
    let tgid ← var' s!"tgid.{ax}"
    let lid ← var' s!"lid.{ax}"
    let tptg ← var' s!"tptg.{ax}"
    let tgpg ← var' s!"tgpg.{ax}"
    let tpg ← var' s!"tpg.{ax}"
    if let some l := lid then
      cs := cs.push (← lt (T l) (I 1024))
      if let some t := tptg then cs := cs.push (← lt (T l) (T t))
    for g in [tid, tgid, tpg, tgpg] do
      if let some g := g then cs := cs.push (← lt (T g) (I (2 ^ 31)))
    if let (some a, some b) := (tgid, tgpg) then cs := cs.push (← lt (T a) (T b))
    if let (some a, some b) := (tid, tpg) then cs := cs.push (← lt (T a) (T b))
    if let (some t, some g, some l, some p) := (tid, tgid, lid, tptg) then
      let m ← mul (T g) (T p)
      let s ← add (T m) (T l)
      cs := cs.push (← eq (T t) (T s))
    if let (some g, some p) := (tgid, tptg) then
      let m ← mul (T g) (T p)
      cs := cs.push (← lt (T m) (I TWO32))
  let tps ← ["x", "y", "z"].mapM fun a => var' s!"tptg.{a}"
  if let [some a, some b, some d] := tps then
    let m1 ← mul (T a) (T b)
    let m2 ← mul (T m1) (T d)
    cs := cs.push (← le (T m2) (I 1024))
  -- realism: at most `cap` threads in all
  let mut perAxis := #[]
  for ax in ["x", "y", "z"] do
    let tid ← var' s!"tid.{ax}"
    let tgid ← var' s!"tgid.{ax}"
    let _lid ← var' s!"lid.{ax}"
    let tptg ← var' s!"tptg.{ax}"
    let tgpg ← var' s!"tgpg.{ax}"
    let tpg ← var' s!"tpg.{ax}"
    let mut n ← match tpg, tid with
      | some p, _ => pure (some p)
      | none, some t => pure (some (← add (T t) (I 1)))
      | none, none => pure none
    if n.isNone then
      let g ← match tgpg, tgid with
        | some p, _ => pure (some p)
        | none, some t => pure (some (← add (T t) (I 1)))
        | none, none => pure none
      if let some g := g then
        n ← match tptg with
          | some p => pure (some (← mul (T g) (T p)))
          | none => pure (some g)
    if let some nn := n then perAxis := perAxis.push nn
  if perAxis.size ≥ 2 then
    let mut prod := perAxis[0]!
    for n in perAxis.extract 1 perAxis.size do prod ← mul (T prod) (T n)
    cs := cs.push (← le (T prod) (I c.cap))
  return cs

def sides (m : Meta) : M (Array Nat) := do
  let st ← getThe St
  let mut out := #[]
  for (sid, g) in m.side do
    match ← guardExpr g with
    | none => out := out.push st.side[sid]!
    | some ge => out := out.push (← implies ge st.side[sid]!)
  return out

/-- What `query` takes from block `lbl`: its path conditions and its loops. -/
def pathKey (lbl : String) : M (List Nat × List String) := do
  let mut ids := #[]
  for x in ← pathConds lbl do ids := ids.push (← x.both)
  let loops := ((← read).loopsOf.getD lbl #[]).toList.mergeSort
  return (ids.toList.mergeSort, loops)

structure Query where
  ka : KernelArg
  off : IntV
  allm : Meta
  base : Array Nat
  rest : Option (Nat × IntV)
  under : Bool

inductive QR where
  | none
  | unknown
  | query (q : Query)

def query (ptr : Value) (size : Nat) (lbl : String) : M QR := do
  let c ← read
  let some (.ptr p) ← v ptr [] | return .none
  let some (.param root) := p.root | return .none
  let some ka := c.k.args[root]? | return .none
  if ka.kind != .buffer then return .none
  if let some bs := ka.bufferSize then if bs < 2 ^ 20 then return .none
  let under := p.terms.any (·.mt.under)
  if p.off.mt.ops.isEmpty then return if under then .unknown else .none
  -- summands of the offset that cannot wrap only shift the address: one non-negative R
  let narrow := p.terms.filter (!·.mt.ops.isEmpty)
  let pure_ := p.terms.filter (·.mt.ops.isEmpty)
  let mut sideC := #[]
  let mut rest := none
  let mut R := 0
  if !pure_.isEmpty then
    let n ← freshN
    R ← var s!"rest#{n}" EXW
    let a ← ge (T R) (I 0)
    let b ← lt (T R) (I c.cap)
    sideC := sideC.push (← andT #[a, b])
    let mut sw := X.n 0
    for t in pure_ do sw := T (← add sw (T t.W))
    let mut se := X.n 0
    for t in pure_ do se := T (← add se (T t.E))
    let (.t sw', .t se') := (sw, se) | bail "rest"
    rest := some (R, IntV.mk' sw' se' 64 (Meta.merge (pure_.toList.map (·.mt))))
  let mut E0 : Option Nat := none
  let mut W0 : Option Nat := none
  let mut eb := 2
  for t in narrow do
    sideC := sideC.push (← ge (T t.E) (I 0))
    match E0 with
    | none => E0 := some t.E
    | some e => E0 := some (← add (T e) (T t.E))
    match W0 with
    | none => W0 := some t.W
    | some w => W0 := some (← add (T w) (T t.W))
    eb := max eb t.eb + 1
  let mut E := E0.getD 0
  let mut W := W0.getD 0
  if !pure_.isEmpty then
    E ← add (T E) (T R)
    W ← add (T W) (T (← extract 63 0 R))
  let off := IntV.mk' W E 64 (Meta.merge (narrow.toList.map (·.mt))) eb
  let conds ← pathConds lbl
  let mut metas := #[off.mt] ++ conds.map (·.mt)
  let mut loopsDone : Std.HashSet String := {}
  let mut loopcs := #[]
  for _ in [0:8] do
    let mut lps : Array String := #[]
    for m in metas do
      for h in m.loops do if !loopsDone.contains h then lps := lps.push h
    for h in c.loopsOf.getD lbl #[] do if !loopsDone.contains h then lps := lps.push h
    let loops := sortDedup cmpStr lps
    if loops.isEmpty then break
    for h in loops do
      loopsDone := loopsDone.insert h
      if let some lc ← loopCond h then
        loopcs := loopcs.push lc
        metas := metas.push lc.mt
  let allm := Meta.merge metas.toList
  let mut base := (← sides allm) ++ sideC
  for x in conds ++ loopcs do base := base.push (← x.both)
  base := base ++ (← builtinConstraints allm.leaves)
  let Eoff := off.E
  let Wext ← signExt 64 off.W
  base := base.push (← ge (T Eoff) (I 0))
  let sum ← add (T Eoff) (I size)
  base := base.push (← le (T sum) (I c.cap))
  base := base.push (← ne (T Wext) (T Eoff))
  -- an index that grows past 2^(w-1) with non-negative scales lands at >= 2^(w-1) bytes
  let ops := (← getThe St).ops
  let wmax := off.mt.ops.foldl (fun m (i, _) => max m ops[i]!.w) 0
  let wmax := if off.mt.ops.isEmpty then 32 else wmax
  let sum2 ← add (T Eoff) (I size)
  base := base.push (← gt (T sum2) (I (2 ^ (min wmax 32 - 1))))
  let mut seen : Std.HashSet Nat := {}
  let mut uniq := #[]
  for b in base do
    if !seen.contains b then
      seen := seen.insert b
      uniq := uniq.push b
  return .query { ka, off, allm, base := uniq, rest, under }

/-! ### The search of one access -/

abbrev Model := Std.HashMap Nat Nat

def valM (m : Model) (e : Nat) : M Int := return svalue (← getThe TS) m e
def evM (m : Model) (e : Nat) : M Nat := return value (← getThe TS) m e

/-- symbcheck's answer to the conjunction of `cs`: `sat` with a model, `unsat` or `unknown`; the
work counted as `airlean/symb/solver.py` counted it. -/
def symbcheck (cs : Array Nat) (conflicts : Nat) : M (String × Option Model) := do
  let c ← read
  let conj ← andT cs
  let goal ← notT conj
  let ts ← getThe TS
  if let some h := c.trace then
    h.putStr (queryText ts goal ++ "=====\n")
    h.putStr s!"# at={← IO.monoMsNow}\n"
  let (p, vars) := toProg ts goal
  let (ans, times, check) ← solveProg c.cadical 60 conflicts p
  if let some t := check then modifyThe St fun s => { s with proofs := s.proofs.push t }
  let addWork (n : Nat) : M Unit := modifyThe St fun s => { s with work := s.work + n }
  match ans with
  | .valid cl =>
    addWork (QUERY_WORK + CLAUSE_WORK * cl)
    if let some h := c.trace then h.putStr s!"-> unsat\n# {times}\n"
    return ("unsat", none)
  | .invalid env cl =>
    addWork (QUERY_WORK + CLAUSE_WORK * cl)
    let m : Model := vars.foldl (fun m (k, t) => m.insert t (env k)) {}
    let conj' ← andT cs
    if value (← getThe TS) m conj' != 1 then
      throw (.tool "tool bug, please report: symbcheck's model does not satisfy the query")
    if let some h := c.trace then h.putStr s!"-> sat\n# {times}\n"
    return ("sat", some m)
  | .unknown cl _ =>
    addWork (QUERY_WORK + CLAUSE_WORK * cl + CONFLICT_WORK * conflicts)
    if let some h := c.trace then h.putStr s!"-> unknown\n# {times}\n"
    return ("unknown", none)
  | .error e =>
    throw (.tool s!"tool bug, please report: symbcheck rejects a query of the overflow search: {e}")

/-- `base` and `extra` with the inputs of `fixed` set to their values (substituted, not
asserted); `seed`: the conjuncts shuffled (CaDiCaL's search depends on their order). -/
def solve (base extra : Array Nat) (conflicts : Nat := STEP_CONFLICTS) (seed : Nat := 0)
    (fixed : Array (Nat × Nat) := #[]) : M (String × Option Model) := do
  let mut cs := base ++ extra
  if seed != 0 then cs := shuffle seed.toUInt32 cs
  if !fixed.isEmpty then
    let conj ← andT cs
    let mut sub : Std.HashMap Nat Nat := {}
    for (x, val) in fixed do sub := sub.insert x (← const val (← wd x))
    let c ← substitute conj sub
    let nc ← nd c
    if nc.op == .const then
      return if nc.p != 0 then ("sat", some (fixed.foldl (fun m (x, v) => m.insert x v) {}))
        else ("unsat", none)
    cs := #[c]
  let (r, m) ← symbcheck cs conflicts
  return (r, m.map fun m => m.fold (fun acc k v => acc.insert k v)
    (fixed.foldl (fun acc (x, v) => acc.insert x v) {}))

def sortedOps (ops : Array GP) : M (Array GP) := do
  let st ← getThe St
  return ops.qsort fun a b =>
    let la := st.ops[a.1]!.line
    let lb := st.ops[b.1]!.line
    la < lb || la == lb && (a.1 < b.1 || a.1 == b.1 && cmpList a.2 b.2 == .lt)

structure Culprit where
  line : Nat
  what : String
  bits : Nat
  exact : Int
  flags : List String
  src : Option String
  wraps : String

def culpritOf (off : IntV) (model : Model) : M (Option Culprit × Bool) := do
  let mut cands : Array (Nat × Nat × Nat × Nat) := #[]   -- (pr, grow, line, oid) ; then e
  let mut es : Array Int := #[]
  for (oid, g) in ← sortedOps off.mt.ops do
    if let some ge ← guardExpr g then
      if (← evM model ge) == 0 then continue
    let o := (← getThe St).ops[oid]!
    let e ← valM model o.E
    let ws ← valM model o.W
    let wu := ((← evM model o.W) : Int)
    let mut upstream := false
    for (oE, oW) in o.opnds do
      let x ← valM model oE
      if x != (← valM model oW) && x != ((← evM model oW) : Int) then upstream := true
    if upstream then continue
    let grow := if growOps.contains o.what then 0 else 1
    if e != ws && e != wu then
      cands := cands.push (0, grow, o.line, oid); es := es.push e
    else if e != ws then
      cands := cands.push (1, grow, o.line, oid); es := es.push e
  let st ← getThe St
  let narrowOnly := !cands.isEmpty && cands.all fun (_, _, _, oid) => st.ops[oid]!.w < 32
  if cands.isEmpty then return (none, narrowOnly)
  -- stable sort by (pr, grow, line)
  let idx := (Array.range cands.size).toList.mergeSort fun i j =>
    let a := cands[i]!
    let b := cands[j]!
    a.1 < b.1 || a.1 == b.1 && (a.2.1 < b.2.1 || a.2.1 == b.2.1 && a.2.2.1 ≤ b.2.2.1)
  let i := idx.head!
  let (pr, _, line, oid) := cands[i]!
  let o := st.ops[oid]!
  return (some { line, what := o.what, bits := o.w, exact := es[i]!, flags := st.opFlags[oid]!,
                 src := dbgLoc (← read).md o.dbg, wraps := if pr == 0 then "both" else "signed" },
          narrowOnly)

structure Also where
  line : Nat
  op : String
  src : Option String
  bytes : Int

structure Report where
  access : String
  arg : String
  argIndex : Option Nat
  elemSize : Nat
  line : Nat
  src : Option String
  minBytes : Int
  minBytesLower : Int
  exactOffset : Int
  wrappedOffset : Int
  culprit : Culprit
  trigger : Array (String × Int × Option Int)
  model : Array (String × Int)
  dataDependent : Bool
  narrowOnly : Bool
  mixedWidth : Bool
  also : Array Also := #[]

def report (a : Access) (ka : KernelArg) (off : IntV) (model : Model) (best : Int) (allm : Meta)
    (lo : Int) : M (Option Report) := do
  let (culprit, narrowOnly) ← culpritOf off model
  let some culprit := culprit | return none
  let st ← getThe St
  let mut trig : Array (String × Int × Option Int) := #[]
  let mut leaves := #[]
  for key in allm.leaves do
    let some lf := st.leaves.get? key | continue
    if lf.kind == "data" || key.startsWith "v#" || key.startsWith "undef#" || key.startsWith "bitcast#" then
      continue
    let val ← if lf.signed then valM model lf.var else pure ((← evM model lf.var) : Int)
    if lf.kind != "acc" then leaves := leaves.push (key, val)
    -- a later leaf of the same description replaces the value in place (a dict)
    match trig.findIdx? (·.1 == lf.desc) with
    | some i => trig := trig.set! i (lf.desc, val, lf.recorded)
    | none => trig := trig.push (lf.desc, val, lf.recorded)
  for h in allm.loops do
    if let some k := st.kvars.get? h then
      let d := s!"iteration of loop %{h}"
      let val ← valM model k
      match trig.findIdx? (·.1 == d) with
      | some i => trig := trig.set! i (d, val, none)
      | none => trig := trig.push (d, val, none)
  let c ← read
  return some {
    access := a.kind, arg := if ka.name.isEmpty then s!"buffer{ka.index}" else ka.name,
    argIndex := ka.location, elemSize := a.size, line := a.ins.line,
    src := dbgLoc c.md (a.ins.md.lookup "dbg"), minBytes := best, minBytesLower := lo,
    exactOffset := ← valM model off.E, wrappedOffset := ← valM model off.W, culprit,
    trigger := trig, model := leaves, dataDependent := allm.data, narrowOnly,
    mixedWidth := off.mt.wide }

inductive AR where
  | none
  | unknown
  | report (r : Report)

def solveAccess (a : Access) (q : Query) : M AR := do
  let c ← read
  let off := q.off
  let base := q.base
  let Eend ← add (T off.E) (I a.size)
  let (r0, m0) ← solve base #[] c.conflicts
  let mut r := r0
  let mut model0 := m0
  for seed in [1:c.retries + 1] do
    if r != "unknown" then break
    let (r', m') ← solve base #[] (max 5000 (c.conflicts / 3)) seed
    r := r'; model0 := m'
  if r != "sat" then return if r == "unknown" then .unknown else .none
  let mut model := model0.getD {}
  let mut best ← valM model Eend
  -- smallest buffer: coordinate descent (one source value free at a time) and bisection
  let st ← getThe St
  let mut coords := #[]
  for k in q.allm.leaves do
    if let some lf := st.leaves.get? k then coords := coords.push lf.var
  for h in q.allm.loops do
    if let some k := st.kvars.get? h then coords := coords.push k
  let budget := (← getThe St).work + c.minWork
  for _restart in [0:2] do
    for _round in [0:3] do
      let mut improved := false
      for x in coords do
        if (← getThe St).work > budget then break
        let sels := (← getThe St).selectors
        let mut fix := #[]
        for y in coords ++ sels do
          if y != x && !(fix.any (·.1 == y)) then fix := fix.push (y, ← evM model y)
        let mut lo : Int := 1
        let mut hi := best
        let mut steps := 0
        while hi - lo > max (1 : Int) (hi >>> 12) && steps < 40 && (← getThe St).work ≤ budget do
          steps := steps + 1
          let mid := (lo + hi) / 2
          let bound ← le (T Eend) (I mid)
          let (rr, m2) ← solve base #[bound] (fixed := fix)
          if rr == "sat" then
            model := m2.getD {}
            hi ← valM model Eend
          else if rr == "unsat" then lo := mid + 1
          else break
        if hi < best then
          best := hi; improved := true
      if !improved then break
    if (← getThe St).work > budget then break
    -- another combination of choices (phi incomings) with a smaller buffer?
    let sels := (← getThe St).selectors
    let mut fixedEqs := #[]
    for x in sels do fixedEqs := fixedEqs.push (← eq (T x) (I (← evM model x)))
    if fixedEqs.isEmpty then break
    let l ← lt (T Eend) (I best)
    let other ← notT (← andT fixedEqs)
    let (rr, m2) ← solve base #[l, other]
    if rr != "sat" then break
    model := m2.getD {}
    best ← valM model Eend
  let l ← lt (T Eend) (I best)
  let (rr, _) ← solve base #[l]
  let lo := if rr == "unsat" then best else 1
  let st ← getThe St
  let grow := (← sortedOps off.mt.ops).filter fun (oid, _) => growOps.contains st.ops[oid]!.what
  let (culprit, _) ← culpritOf off model
  if let some cul := culprit then
    if !grow.isEmpty && !growOps.contains cul.what then
      -- name first a product or narrowing cast that wraps as the culprit does
      let mut wraps := #[]
      for (oid, g) in grow do
        let o := (← getThe St).ops[oid]!
        let ge ← guardExpr g
        let both ← if cul.wraps == "both" then do pure #[← ne (T o.E) (T (← zxE o.W o.w))]
          else pure #[]
        let s ← ne (T o.E) (T (← sxE o.W o.w))
        wraps := wraps.push (← andT (#[s] ++ both ++ (ge.map (#[·])).getD #[]))
      let le' ← le (T Eend) (I best)
      let (rr, m2) ← solve base #[le', ← orT wraps]
      if rr == "sat" then
        model := m2.getD {}
        best ← valM model Eend
  -- j steps of `acc += c ? a : b` in k iterations: ask for few steps in many iterations
  let mut taken := #[]
  for (j, k) in (← getThe St).accSteps do
    if (← evM model j) > 0 then taken := taken.push (j, k)
  if !taken.isEmpty then
    for (cap, f) in [(some 16, 1024), (none, 1024), (none, 2)] do
      let mut few := #[]
      if let some cp := cap then
        for (j, _) in taken do few := few.push (← le (T j) (I cp))
      let mut extra := #[← le (T Eend) (I best)] ++ few
      for (j, k) in taken do
        let jf ← mul (T j) (I f)
        extra := extra.push (← ge (T k) (T jf))
      let (rr, m2) ← solve base extra
      if rr == "sat" then
        model := m2.getD {}
        best ← valM model Eend
        break
  let mut allm := q.allm
  if let some (R, P) := q.rest then
    -- R stands for the summands that cannot wrap: give them values a thread has
    let mut loopcs := #[]
    for h in P.mt.loops do
      if !allm.loops.contains h then
        if let some lc ← loopCond h then loopcs := loopcs.push lc
    let pm := Meta.merge ([allm, P.mt] ++ (loopcs.map (·.mt)).toList)
    let sels := (← getThe St).selectors
    let mut fix := #[]
    for y in coords ++ sels do
      if !(fix.any (·.1 == y)) then fix := fix.push (y, ← evM model y)
    let mut cs := #[← eq (T R) (T P.E)]
    cs := cs ++ (← sides pm)
    cs := cs ++ (← builtinConstraints pm.leaves)
    for x in loopcs do cs := cs.push (← x.both)
    let le' ← le (T Eend) (I best)
    let (rr, m2) ← solve base (cs.push le') (fixed := fix)
    let (rr, m2) ← if rr != "sat" then solve base cs (fixed := fix) else pure (rr, m2)
    if rr != "sat" then return .unknown
    model := m2.getD {}
    allm := pm
    best := max best (← valM model Eend)
  let some rep ← report a q.ka off model best allm lo | return .none
  -- other products on this address that can wrap too (each its own witness)
  let mut seen : Array Nat := #[rep.culprit.line]
  let mut also := #[]
  for (oid, g) in ← sortedOps off.mt.ops do
    let o := (← getThe St).ops[oid]!
    if !growOps.contains o.what || seen.contains o.line || seen.size > 6 then continue
    seen := seen.push o.line
    let ge ← guardExpr g
    let s ← ne (T o.E) (T (← sxE o.W o.w))
    let z ← ne (T o.E) (T (← zxE o.W o.w))
    let wrap ← andT #[s, z]
    let (rr, m3) ← solve q.base (#[wrap] ++ (ge.map (#[·])).getD #[])
    if rr == "sat" then
      also := also.push { line := o.line, op := o.what, src := dbgLoc c.md o.dbg,
                          bytes := ← valM (m3.getD {}) Eend }
  return .report { rep with also }

def checkAccess (a : Access) : M AR := do
  match ← query a.ptr a.size a.lbl with
  | .none => return .none
  | .unknown => return .unknown
  | .query q =>
    let r ← solveAccess a q
    -- an accumulator followed for one iteration only: no report proves nothing
    if let .none := r then if q.under then return .unknown
    return r

/-! ## One kernel (`analyze_module`) -/

def Culprit.json (c : Culprit) : Json :=
  Json.mkObj [("air_line", toJson c.line), ("op", Json.str c.what), ("bits", toJson c.bits),
    ("exact", toJson c.exact), ("flags", toJson c.flags), ("src", toJson c.src),
    ("wraps", Json.str c.wraps)]

def Report.json (r : Report) (kernel : String) : Json :=
  Json.mkObj [("status", Json.str "sat"), ("access", Json.str r.access), ("arg", Json.str r.arg),
    ("arg_index", toJson r.argIndex), ("elem_size", toJson r.elemSize),
    ("air_line", toJson r.line), ("src", toJson r.src), ("min_bytes", toJson r.minBytes),
    ("min_bytes_lower", toJson r.minBytesLower), ("exact_offset", toJson r.exactOffset),
    ("wrapped_offset", toJson r.wrappedOffset), ("culprit", r.culprit.json),
    ("trigger", Json.arr (r.trigger.map fun (d, v, rc) =>
      Json.arr #[Json.str d, toJson v, toJson rc])),
    ("model", Json.mkObj (r.model.toList.map fun (k, v) => (k, toJson v))),
    ("data_dependent", Json.bool r.dataDependent), ("narrow_only", Json.bool r.narrowOnly),
    ("mixed_width", Json.bool r.mixedWidth),
    ("also", Json.arr (r.also.map fun a => Json.mkObj [("air_line", toJson a.line),
      ("op", Json.str a.op), ("src", toJson a.src), ("bytes", toJson a.bytes)])),
    ("kernel", Json.str kernel)]

structure Cfg' where
  cap : Nat := 2 ^ 36
  conflicts : Nat := 50000
  kernelWork : Nat := 150000000000
  minWork : Nat := 20000000000
  budgetMs : Nat := 600000
  retries : Nat := 2
  cadical : String
  trace : Option IO.FS.Handle := none
  recorded : Std.HashMap (Nat × Nat × Nat) Int := {}
  fcValues : Std.HashMap String Int := {}

/-- What the driver does with one access. -/
inductive Step' where
  | skip
  | clean
  | stop (msg : String)
  | check
  | res (r : AR)

/-- The search of one kernel: every access through a buffer argument, except those in `skip`
(Lean proved them clean, or a recorded launch wraps there: DEFINITE), in block order. No access
is started once the kernel's queries did `kernelWork` units of work, or after `budgetMs` (a
safety cap). The answer: `reports`, `accesses`, `narrow_accesses`, `unknown`, `undecided`
(`[line, kind]`), `lean_clean` (accesses of `clean` skipped), `error`. -/
def analyzeKernel (m : Module) (kname : String) (cfg : Cfg') (clean definite : Std.HashSet (Nat × String))
    (t0 : Nat) : IO Json := do
  let err (e : String) := Json.mkObj [("kernel", Json.str kname), ("error", Json.str e),
    ("reports", Json.arr #[]), ("accesses", toJson 0), ("narrow_accesses", toJson 0),
    ("unknown", toJson 0), ("undecided", Json.arr #[]), ("lean_clean", toJson 0)]
  let some fn := m.function? kname | return err s!"setup: no function {kname}"
  let some ki := m.kernels.find? (·.name == kname) | return err s!"setup: no kernel {kname}"
  if fn.blocks.isEmpty then return err "setup: declaration only"
  let mut defs : Std.HashMap String Instr := {}
  let mut blockOf : Std.HashMap String String := {}
  let mut blocks : Std.HashMap String Block := {}
  for b in fn.blocks do
    blocks := blocks.insert b.label b
    for i in b.instrs do
      if let some r := i.res then
        defs := defs.insert r i
        blockOf := blockOf.insert r b.label
  let mut params : Std.HashMap String Nat := {}
  for h : i in [0:fn.params.length] do params := params.insert fn.params[i].name i
  let g := buildCfg fn
  let fcSet : Std.HashSet String := m.functionConstants.foldl
    (fun s e => match e.global with | some x => s.insert x | none => s) {}
  let L := Layout.ofModule m
  -- Collect constant-offset stores to non-escaping stack allocas for load forwarding.
  let (allocaStores, escapingAllocas) :
      Std.HashMap (String × Int) (Nat × Array Value) × Std.HashSet String := Id.run do
    let mut slotOf : Std.HashMap String (String × Option Int) := {}
    for b in fn.blocks do
      for i in b.instrs do
        if let some r := i.res then
          if let .alloca _ _ _ := i.op then
            slotOf := slotOf.insert r (r, some 0)
    let gepConstOff (src : Ty) (idx : List Value) : Option Int := Id.run do
      match idx with
      | [] => return some 0
      | iv :: rest =>
        let .int _ k0 := iv | return none
        let .ok i0 := L.info src | return none
        let mut off : Int := k0 * i0.alloc
        let mut curTy := src
        for iv' in rest do
          match m.resolve curTy with
          | .struct fs packed =>
            let .int _ k := iv' | return none
            let .ok offs := L.fieldOffsets fs packed | return none
            let some fo := offs[k.toNat]? | return none
            let some ft := fs[k.toNat]? | return none
            off := off + fo
            curTy := ft
          | .arr _ et =>
            let .int _ k := iv' | return none
            let .ok ei := L.info et | return none
            off := off + k * ei.alloc
            curTy := et
          | .vec _ et =>
            let .int _ k := iv' | return none
            let .ok ei := L.info et | return none
            off := off + k * ei.size
            curTy := et
          | _ => return none
        return some off
    let totalIns : Nat := fn.blocks.foldl (fun acc b => acc + b.instrs.size) 0
    for _ in [0:totalIns + 1] do
      let mut changed := false
      for b in fn.blocks do
        for i in b.instrs do
          if let some r := i.res then
            let derived : Option (String × Option Int) := match i.op with
              | .gep src (.local bn _) idx =>
                (slotOf.get? bn).map fun (s, bo) =>
                  match bo, gepConstOff src idx with
                  | some b0, some d0 => (s, some (b0 + d0))
                  | _, _ => (s, none)
              | .cast .bitcast (.local bn _) _ | .cast .addrspacecast (.local bn _) _
              | .freeze (.local bn _) =>
                slotOf.get? bn
              | _ => none
            if let some x := derived then
              if slotOf.get? r != some x then
                slotOf := slotOf.insert r x
                changed := true
      if !changed then break
    let mut esc : Std.HashSet String := {}
    let mut slotStores : Std.HashMap String (Array (Int × Nat × Value)) := {}
    for b in fn.blocks do
      for i in b.instrs do
        match i.op with
        | .select _ a b' =>
          for v in [a, b'] do
            if let .local vn _ := v then
              if let some (s, _) := slotOf.get? vn then esc := esc.insert s
        | .phi inc =>
          for (v, _) in inc do
            if let .local vn _ := v then
              if let some (s, _) := slotOf.get? vn then esc := esc.insert s
        | .store val p _ =>
          if let .local vn _ := val then
            if let some (s, _) := slotOf.get? vn then esc := esc.insert s
          if let .local pn _ := p then
            if let some (s, off?) := slotOf.get? pn then
              match off?, L.info val.ty with
              | some off, .ok ti =>
                if ti.size > 0 then
                  slotStores := slotStores.insert s ((slotStores.getD s #[]).push (off, ti.size, val))
                else esc := esc.insert s
              | _, _ => esc := esc.insert s
        | .atomicrmw _ p _ _ | .cmpxchg p _ _ _ _ _ =>
          if let .local pn _ := p then
            if let some (s, _) := slotOf.get? pn then esc := esc.insert s
        | .call callee _ args _ =>
          let skip := ["llvm.lifetime", "llvm.dbg", "llvm.assume", "air.is_uniform"].any
            (fun q => callee.startsWith q)
          if !skip then
            for a in args do
              if let .local an _ := a then
                if let some (s, _) := slotOf.get? an then esc := esc.insert s
        | _ => pure ()
    let mut stores : Std.HashMap (String × Int) (Nat × Array Value) := {}
    for (s, stArr) in slotStores.toList do
      if esc.contains s then continue
      for hi : i in [0:stArr.size] do
        let (off, sz, val) := stArr[i]
        let mut badOverlap := false
        for hj : j in [0:stArr.size] do
          if i != j then
            let (off2, sz2, _) := stArr[j]
            if off < off2 + sz2 && off2 < off + sz && (off != off2 || sz != sz2) then
              badOverlap := true
              break
        if !badOverlap then
          let cur := ((stores.get? (s, off)).map (·.2)).getD #[]
          stores := stores.insert (s, off) (sz, cur.push val)
    return (stores, esc)
  let ctx : Ctx := {
    m := m
    fn := fn
    k := ki
    L := L
    cap := cfg.cap
    conflicts := cfg.conflicts
    minWork := cfg.minWork
    retries := cfg.retries
    recorded := cfg.recorded
    fcValues := cfg.fcValues
    fcSet := fcSet
    blocks := blocks
    order := fn.blocks.map (·.label)
    defs := defs
    blockOf := blockOf
    params := params
    succ := g.succ
    pred := g.pred
    reach := g.reach
    idom := g.idom
    loops := g.loops
    loopsOf := g.loopsOf
    md := m.metadata.foldl (fun h (k, v) => h.insert k v) {}
    cadical := cfg.cadical
    trace := cfg.trace
    allocaStores := allocaStores
    escapingAllocas := escapingAllocas }
  let body : M Json := do
    let mut reports := #[]
    let mut nacc := 0
    let mut narrowAcc := 0
    let mut unknown := 0
    let mut undecided : Array Json := #[]
    let mut leanClean := 0
    let mut searched : Array Json := #[]
    let mut error : Option String := none
    let mut seen : Std.HashSet (String × Nat × List Nat × List String) := {}
    for a in ← accesses do
      nacc := nacc + 1
      let pname := match a.ptr with
        | .local n _ | .global n _ => n
        | x => reprStr x
      let onErr (e : Err) : M Step' := match e with
        | .tool _ => throw e
        | .type m => do modifyThe St (fun s => { s with typeErr := some s!"terms: {m}" }); pure (.res .unknown)
        | _ => pure (.res .unknown)
      -- one SSA pointer is one offset expression; what else the query depends on is the
      -- access's block (its path conditions and loops)
      let key? ← tryCatch (do pure (Except.ok (pname, a.size, ← pathKey a.lbl)))
        fun e => do pure (Except.error (← onErr e))
      let r ← match key? with
        | .error r => pure r
        | .ok key =>
          if seen.contains key then pure .skip else do
          seen := seen.insert key
          let pre : Step' ←
            if definite.contains (a.ins.line, a.kind) then pure .skip
            else if clean.contains (a.ins.line, a.kind) then pure .clean
            else if (← getThe St).work > cfg.kernelWork then
              pure (.stop s!"kernel work {cfg.kernelWork} exceeded")
            else if (← IO.monoMsNow) - t0 > cfg.budgetMs then
              pure (.stop s!"wall-clock cap {cfg.budgetMs / 1000}s exceeded")
            else pure .check
          if let .check := pre then
            searched := searched.push (Json.arr #[toJson a.ins.line, Json.str a.kind])
            tryCatch (Step'.res <$> checkAccess a) onErr
          else pure pre
      if let some m := (← getThe St).typeErr then
        error := some m
        modifyThe St fun s => { s with typeErr := none }
      match r with
      | .skip => pure ()
      | .clean => leanClean := leanClean + 1
      | .stop msg => error := some msg; break
      | .res .none | .check => pure ()
      | .res .unknown =>
        unknown := unknown + 1
        undecided := undecided.push (Json.arr #[toJson a.ins.line, Json.str a.kind])
      | .res (.report rep) =>
        narrowAcc := narrowAcc + 1
        reports := reports.push (rep.json kname)
    -- the search went on from each `unsat` answer while its proof was checked: no answer
    -- stands unless every proof is accepted
    for t in (← getThe St).proofs do
      unless ← IO.wait t do
        throw (.tool "tool bug, please report: Lean's LRAT checker rejects CaDiCaL's proof of a query of the overflow search")
    return Json.mkObj [("kernel", Json.str kname), ("error", toJson error),
      ("reports", Json.arr reports), ("accesses", toJson nacc),
      ("narrow_accesses", toJson narrowAcc), ("unknown", toJson unknown),
      ("undecided", Json.arr undecided), ("searched", Json.arr searched),
      ("lean_clean", toJson leanClean),
      ("work", toJson (← getThe St).work)]
  let ((r, _), _) ← ((body.run ctx).run {}).run {}
  match r with
  | .ok j => return j
  | .error e => throw (IO.userError e.msg)

end AIRLean.OvfSearch
