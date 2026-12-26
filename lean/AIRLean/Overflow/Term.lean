import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Terms of the overflow search

Hash-consed, deterministically simplified QF_BV bit-vector terms used by `Overflow/Search.lean`
and translated to `AIRLean.Symb.Formula` by `Overflow/Solve.lean`. Constant evaluation delegates
to Lean's core `BitVec` QF_BV operations (`smtUDiv`, `smtSDiv`, `srem`, `smod`, `sshiftRight'`,
`signExtend`, `slt`, `sle`) matching `AIRLean.Symb.Node.sem`.
-/

namespace AIRLean.OvfSearch

inductive TOp where
  | const | var | add | sub | mul | udiv | urem | sdiv | srem | smod | and | or | xor
  | shl | lshr | ashr | not | zext | sext | extract | concat | ite | eq | ult | ule | slt | sle
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq

def TOp.str : TOp → String
  | .const => "const" | .var => "var" | .add => "add" | .sub => "sub" | .mul => "mul"
  | .udiv => "udiv" | .urem => "urem" | .sdiv => "sdiv" | .srem => "srem" | .smod => "smod"
  | .and => "and" | .or => "or" | .xor => "xor" | .shl => "shl" | .lshr => "lshr"
  | .ashr => "ashr" | .not => "not" | .zext => "zext" | .sext => "sext"
  | .extract => "extract" | .concat => "concat" | .ite => "ite" | .eq => "eq" | .ult => "ult"
  | .ule => "ule" | .slt => "slt" | .sle => "sle"

def TOp.isCmp : TOp → Bool | .eq | .ult | .ule | .slt | .sle => true | _ => false
def TOp.comm : TOp → Bool | .add | .mul | .and | .or | .xor | .eq => true | _ => false
def TOp.narrows : TOp → Bool | .add | .mul | .shl | .udiv | .urem | .eq | .ult | .ule => true | _ => false

/-- A term: `p` is a constant's value or an extract's low bit, `name` a var's name. -/
structure TNode where
  op : TOp
  w : Nat
  a : Array Nat := #[]
  p : Nat := 0
  name : String := ""
  deriving Inhabited

structure TKey where
  op : TOp
  w : Nat
  p : Nat
  name : String
  a : Array Nat
  deriving BEq, Hashable

/-- The table of terms of one kernel: term `i` is `nodes[i]`. -/
structure TS where
  nodes : Array TNode := #[]
  tbl : Std.HashMap TKey Nat := {}

inductive Err where
  | bail (m : String) | unsup (m : String) | type (m : String) | tool (m : String)
  deriving Inhabited

def Err.msg : Err → String | .bail m | .unsup m | .type m | .tool m => m

abbrev BM (σ : Type) := ExceptT Err (StateT TS (StateT σ IO))

def mask (w : Nat) : Nat := 2 ^ w - 1
def sx (v w : Nat) : Int := if w > 0 && (v >>> (w - 1)) % 2 == 1 then (v : Int) - 2 ^ w else v
def modW (v : Int) (w : Nat) : Nat := (v % (2 ^ w : Nat)).toNat

/-- Evaluate a node from its arguments' values `v` (widths `ws`), matching `AIRLean.Symb.Node.sem`. -/
def applyOp (op : TOp) (w p : Nat) (ws v : Array Nat) : Nat :=
  let v0 := v.getD 0 0; let v1 := v.getD 1 0
  let x := BitVec.ofNat w v0; let y := BitVec.ofNat w v1
  let aw := ws.getD 0 0
  let xa := BitVec.ofNat aw v0; let ya := BitVec.ofNat aw v1
  match op with
  | .add => (x + y).toNat | .sub => (x - y).toNat | .mul => (x * y).toNat
  | .and => v0 &&& v1 | .or => v0 ||| v1 | .xor => v0 ^^^ v1 | .not => (~~~x).toNat
  | .udiv => (x.smtUDiv y).toNat | .urem => (x.umod y).toNat
  | .sdiv => (x.smtSDiv y).toNat | .srem => (x.srem y).toNat | .smod => (x.smod y).toNat
  | .shl => (x <<< y).toNat | .lshr => (x >>> y).toNat | .ashr => (x.sshiftRight' y).toNat
  | .ite => if v0 != 0 then v1 else v.getD 2 0
  | .zext => v0 | .sext => (xa.signExtend w).toNat
  | .extract => (v0 >>> p) &&& mask w
  | .concat => (v0 <<< ws.getD 1 0) ||| v1
  | .eq => if v0 == v1 then 1 else 0
  | .ult => if v0 < v1 then 1 else 0 | .ule => if v0 ≤ v1 then 1 else 0
  | .slt => if xa.slt ya then 1 else 0 | .sle => if xa.sle ya then 1 else 0
  | .const => p | .var => 0

/-- The nodes of the terms `es`, each after its arguments (`bv.topo`). -/
def topo (ts : TS) (es : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut seen : Std.HashSet Nat := {}
  for e in es do
    if seen.contains e then continue
    let mut stack : Array (Nat × Bool) := #[(e, false)]
    while !stack.isEmpty do
      let (t, done) := stack.back!
      stack := stack.pop
      if done then out := out.push t; continue
      if seen.contains t then continue
      seen := seen.insert t
      stack := stack.push (t, true)
      let a := ts.nodes[t]!.a
      for i in [0:a.size] do
        let x := a[a.size - 1 - i]!
        if !seen.contains x then stack := stack.push (x, false)
  return out

/-- `e`'s value when each var `x` has the value `env x` (`bv.value`). -/
def value (ts : TS) (env : Std.HashMap Nat Nat) (e : Nat) : Nat := Id.run do
  let n := ts.nodes[e]!
  if n.op == .const then return n.p
  let mut vals : Std.HashMap Nat Nat := {}
  for t in topo ts #[e] do
    let nt := ts.nodes[t]!
    let r := match nt.op with
      | .const => nt.p
      | .var => (env.getD t 0) % 2 ^ nt.w
      | op => applyOp op nt.w nt.p (nt.a.map (ts.nodes[·]!.w)) (nt.a.map (vals.getD · 0))
    vals := vals.insert t r
  return vals.getD e 0

def svalue (ts : TS) (env : Std.HashMap Nat Nat) (e : Nat) : Int :=
  sx (value ts env e) ts.nodes[e]!.w

section
variable {m : Type → Type} [Monad m] [MonadStateOf TS m] [MonadExceptOf Err m]

@[inline] def nd (i : Nat) : m TNode := return (← getThe TS).nodes[i]!
@[inline] def wd (i : Nat) : m Nat := return (← getThe TS).nodes[i]!.w

def mk (op : TOp) (w : Nat) (a : Array Nat := #[]) (p : Nat := 0) (name : String := "") : m Nat :=
  modifyGetThe TS fun s =>
    let k : TKey := { op, w, p, name, a }
    match s.tbl.get? k with
    | some i => (i, s)
    | none =>
      let i := s.nodes.size
      (i, { nodes := s.nodes.push { op, w, a, p, name }, tbl := s.tbl.insert k i })

def const (v : Int) (w : Nat) : m Nat := mk .const w #[] (modW v w)
def var (name : String) (w : Nat) : m Nat := mk .var w #[] 0 name
def isConst (i : Nat) : m Bool := return (← nd i).op == .const

inductive X where | t (i : Nat) | n (v : Int)
abbrev T (i : Nat) : X := .t i
abbrev I (v : Int) : X := .n v

def coerce (x : X) (w : Nat) : m Nat := match x with | .t i => pure i | .n v => const v w
def bool (b : Bool) : m Nat := const (if b then 1 else 0) 1

def notT (x : Nat) : m Nat := do
  let n ← nd x
  if n.op == .const then const ((n.p ^^^ 1 : Nat) : Int) 1
  else if n.op == .not then pure n.a[0]!
  else mk .not 1 #[x]

def zeroExt (k x : Nat) : m Nat := do
  if k == 0 then return x
  let n ← nd x
  if n.op == .const then const n.p (n.w + k)
  else if n.op == .zext then mk .zext (n.w + k) n.a
  else mk .zext (n.w + k) #[x]

def signExt (k x : Nat) : m Nat := do
  if k == 0 then return x
  let n ← nd x
  if n.op == .const then const (sx n.p n.w) (n.w + k)
  else mk .sext (n.w + k) #[x]

private def extractAux (fuel : Nat) (hi lo x : Nat) : m Nat := do
  let w := hi - lo + 1
  match fuel with
  | 0 => mk .extract w #[x] lo
  | fuel + 1 =>
    let n ← nd x
    if lo == 0 && w == n.w then return x
    if n.op == .const then return ← const (n.p >>> lo : Nat) w
    if n.op == .extract then return ← extractAux fuel (hi + n.p) (lo + n.p) n.a[0]!
    if n.op == .zext || n.op == .sext then
      let aw ← wd n.a[0]!
      if hi < aw then return ← extractAux fuel hi lo n.a[0]!
    if n.op == .zext then
      let a := n.a[0]!; let aw ← wd a
      if lo ≥ aw then return ← const 0 w
      return ← zeroExt (hi + 1 - aw) (← extractAux fuel (aw - 1) lo a)
    if n.op == .concat then
      let h := n.a[0]!; let l := n.a[1]!; let lw ← wd l
      if hi < lw then return ← extractAux fuel hi lo l
      if lo ≥ lw then return ← extractAux fuel (hi - lw) (lo - lw) h
    mk .extract w #[x] lo

def extract (hi lo x : Nat) : m Nat := do extractAux ((← getThe TS).nodes.size + 1) hi lo x

def ew (t : Nat) : m Nat := do
  let n ← nd t
  if n.op == .zext then wd n.a[0]!
  else if n.op == .const then pure (max 1 n.p.log2.succ)
  else pure n.w

def low (t k : Nat) : m Nat := do
  let n ← nd t
  if n.op == .const then const n.p k
  else let a := if n.op == .zext then n.a[0]! else t; zeroExt (k - (← wd a)) a

private def binAux (fuel : Nat) (op : TOp) (x y : X) : m Nat := do
  let w ← match x, y with
    | .t i, _ => wd i | _, .t j => wd j
    | _, _ => throwThe Err (.type s!"{op.str} of two integers")
  let x ← coerce x w; let y ← coerce y w
  let nx ← nd x; let ny ← nd y
  if nx.w != ny.w then throwThe Err (.type s!"{op.str} of widths {nx.w} and {ny.w}")
  let rw := if op.isCmp then 1 else w
  match fuel with
  | 0 => mk op rw #[x, y]
  | fuel + 1 =>
    let cx := nx.op == .const; let cy := ny.op == .const
    if cx && cy then return ← const (applyOp op rw 0 #[w, w] #[nx.p, ny.p] : Nat) rw
    let swap := op.comm && (cx || (!cy && x > y))
    let (x, y, nx, ny, cx, cy) := if swap then (y, x, ny, nx, cy, cx) else (x, y, nx, ny, cx, cy)
    if op.narrows && (nx.op == .zext || ny.op == .zext) then
      let ex ← ew x; let ey ← ew y
      if op == .eq || op == .ult || op == .ule then
        if nx.op == .const || ny.op == .const then
          if ny.op == .const && ny.p > mask ex then return ← bool (op != .eq)
          if nx.op == .const && nx.p > mask ey then return ← const 0 1
      let k? : Option Nat := match op with
        | .add => some (max ex ey + 1)
        | .mul => some (ex + ey)
        | .shl => if ny.op != .const then none else some (ex + ny.p)
        | .udiv => if ny.op == .const && ny.p != 0 then some (max ex ey) else none
        | _ => some (max ex ey)
      if let some k := k? then
        if k < w then
          let r ← binAux fuel op (.t (← low x k)) (.t (← low y k))
          return ← if op.isCmp then pure r else zeroExt (w - k) r
    let m := mask w
    let yv : Option Nat := if cy then some ny.p else none
    match op with
    | .add => if yv == some 0 then return x
    | .sub =>
      if yv == some 0 then return x
      if x == y then return ← const 0 w
    | .mul =>
      if yv == some 0 then return y
      if yv == some 1 then return x
    | .and =>
      if yv == some 0 then return y
      if yv == some m || x == y then return x
    | .or =>
      if yv == some 0 || x == y then return x
      if yv == some m then return y
    | .xor =>
      if yv == some 0 then return x
      if x == y then return ← const 0 w
      if yv == some m && w == 1 then return ← notT x
    | .shl | .lshr =>
      if yv == some 0 then return x
      if let some v := yv then if v ≥ w then return ← const 0 w
    | .ashr => if yv == some 0 then return x
    | .udiv | .sdiv =>
      if yv == some 1 then return x
      if let some v := yv then
        if op == .udiv && v != 0 && v &&& (v - 1) == 0 then return ← binAux fuel .lshr (.t x) (.n v.log2)
    | .urem | .srem | .smod =>
      if yv == some 1 then return ← const 0 w
      if let some v := yv then
        if op == .urem && v != 0 && v &&& (v - 1) == 0 then return ← binAux fuel .and (.t x) (.n (v - 1 : Nat))
    | .eq =>
      if x == y then return ← const 1 1
      if w == 1 && cy then return ← if yv != some 0 then pure x else notT x
    | .ult | .slt =>
      if x == y then return ← const 0 1
      if op == .ult && yv == some 0 then return ← const 0 1
    | .ule | .sle =>
      if x == y then return ← const 1 1
      if op == .ule && (yv == some m || (cx && nx.p == 0)) then return ← const 1 1
    | _ => pure ()
    mk op rw #[x, y]

def bin (op : TOp) (x y : X) : m Nat := binAux 256 op x y

def andT (xs : Array Nat) : m Nat := do xs.foldlM (fun r x => bin .and (.t r) (.t x)) (← const 1 1)
def orT (xs : Array Nat) : m Nat := do xs.foldlM (fun r x => bin .or (.t r) (.t x)) (← const 0 1)
def implies (x y : Nat) : m Nat := do orT #[← notT x, y]

def add (x y : X) : m Nat := bin .add x y
def sub (x y : X) : m Nat := bin .sub x y
def mul (x y : X) : m Nat := bin .mul x y
def eq (x y : X) : m Nat := bin .eq x y
def ne (x y : X) : m Nat := do notT (← bin .eq x y)
def lt (x y : X) : m Nat := bin .slt x y
def le (x y : X) : m Nat := bin .sle x y
def gt (x y : X) : m Nat := bin .slt y x
def ge (x y : X) : m Nat := bin .sle y x
def ult (x y : X) : m Nat := bin .ult x y
def ule (x y : X) : m Nat := bin .ule x y
def ugt (x y : X) : m Nat := bin .ult y x
def uge (x y : X) : m Nat := bin .ule y x

def ite (c x y : Nat) : m Nat := do
  let nc ← nd c; let w ← wd x
  if nc.op == .const then return if nc.p != 0 then x else y
  if x == y then return x
  if w == 1 then
    let nx ← nd x; let ny ← nd y
    if nx.op == .const && ny.op == .const then return ← if nx.p != 0 then pure c else notT c
  if nc.op == .not then mk .ite w #[nc.a[0]!, y, x]
  else mk .ite w #[c, x, y]

def rebuild (t : TNode) (a : Array Nat) : m Nat := do
  match t.op with
  | .not => notT a[0]!
  | .ite => ite a[0]! a[1]! a[2]!
  | .extract => extract (t.p + t.w - 1) t.p a[0]!
  | .zext => zeroExt (t.w - (← wd a[0]!)) a[0]!
  | .sext => signExt (t.w - (← wd a[0]!)) a[0]!
  | .concat =>
    let na ← nd a[0]!; let nb ← nd a[1]!
    if na.op == .const && nb.op == .const then const ((na.p <<< nb.w) ||| nb.p : Nat) (na.w + nb.w)
    else mk .concat (na.w + nb.w) a
  | op => bin op (.t a[0]!) (.t a[1]!)

def substitute (e : Nat) (sub : Std.HashMap Nat Nat) : m Nat := do
  let mut done : Std.HashMap Nat Nat := {}
  for t in topo (← getThe TS) #[e] do
    let r ← match sub.get? t with
      | some r => pure r
      | none => do
        let nt ← nd t
        if nt.a.isEmpty then pure t
        else
          let a := nt.a.map (done.getD · 0)
          if a == nt.a then pure t else rebuild nt a
    done := done.insert t r
  return done.getD e e

end
end AIRLean.OvfSearch
