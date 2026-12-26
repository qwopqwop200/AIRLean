import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.Overflow.Model

/-!
# Runtime definitions for LLVM DemandedBits overflow false-positive guards (`Overflow/DemandedGuardDefs`)
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-- `v` at width `w` looks shrunk to `d` demanded bits (bits `d..w-1` clear, bit `d-1` set). -/
def shrunkConst (d w : Nat) (v : Int) : Bool :=
  0 < d && d < w && (let u := canonU w v; decide (pw (d - 1) ≤ u) && decide (u < pw d))

def constOfVal : Value → Option Int | .int _ v => some v | _ => none
def bitsOfTy (m : Module) : Ty → Option Nat
  | .int b => some b
  | t => match m.resolve t with | .int b => some b | _ => none

def demandedValTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

/-- Shift amount `k` (`0 < k < w`) of `shl(a, k)` or `mul` by `2^k`, and whether shifted operand is left. -/
def shiftOf (op : BinOp) (bk ak : Option Int) (w : Nat) : Option (Nat × Bool) :=
  let pow (v : Int) := (List.range w).find? fun k => decide (0 < k) && decide (pw k = v)
  match op, bk, ak with
  | .shl, some k, _ => if 0 < k && k < w then some (k.toNat, true) else none
  | .mul, some v, _ => (pow v).map (·, true)
  | .mul, none, some v => (pow v).map (·, false)
  | _, _, _ => none

def fitsShiftAny (w k n : Nat) (x : Int) (signed : Bool) : Bool :=
  decide (0 < w) && decide (k ≤ w) &&
  (List.range n).any fun j =>
    let r := (x - ((j + 1 : Nat) : Int) * pw (w - k)) * pw k
    if signed then decide (-pw (w - 1) ≤ r) && decide (r < pw (w - 1))
    else decide (0 ≤ r) && decide (r < pw w)

def shrunkFits (w k n : Nat) (x : Int) : Bool := fitsShiftAny w k n x true
def shrunkFitsU (w k n : Nat) (x : Int) : Bool := fitsShiftAny w k n x false
def zextFits (w n : Nat) (x : Int) : Bool :=
  decide (0 < w) && (List.range n).any fun j =>
    let r := x - ((j + 1 : Nat) : Int) * pw w
    decide (-pw (w - 1) ≤ r) && decide (r < pw (w - 1))

/-! ### Bounded-fuel SSA traversals (0 `partial def`) -/

private structure CountCfg where
  isShrunk : Bool
  target : Nat

mutual
def countInB (cfg : CountCfg) (m : Module) (defs : Std.HashMap String Instr)
    (vis : Std.HashSet String) : (fuel : Nat) → Value → Nat × Bool × Bool × { r : Nat // r ≤ fuel }
  | fuel, .int ty v =>
    let hit := if cfg.isShrunk then
      match bitsOfTy m ty with | some w => if shrunkConst cfg.target w v then 1 else 0 | none => 0
    else 0
    (hit, false, false, ⟨fuel, Nat.le_refl _⟩)
  | 0, .local _ _ | 0, .cexpr _ _ => (0, true, false, ⟨0, Nat.le_refl 0⟩)
  | fuel + 1, .local name _ =>
    if vis.contains name then (0, false, true, ⟨fuel, Nat.le_succ _⟩)
    else match defs.get? name with
      | none => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
      | some ins =>
        let vis' := vis.insert name
        let step2 (a b : Value) (isMax : Bool) :=
          let (na, ea, ca, ⟨fa, hfa⟩) := countInB cfg m defs vis' fuel a
          let (nb, eb, cb, ⟨fb, hfb⟩) := countInB cfg m defs vis' fa b
          (if isMax then max na nb else na + nb, ea || eb, ca || cb,
            ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
        match ins.op with
        | .bin .add a b => step2 a b false
        | .bin .sub a b => if cfg.isShrunk then step2 a b false else (0, false, false, ⟨fuel, Nat.le_succ _⟩)
        | .select _ a b => step2 a b true
        | .freeze a =>
          let (na, ea, ca, ⟨fa, hfa⟩) := countInB cfg m defs vis' fuel a
          (na, ea, ca, ⟨fa, Nat.le_trans hfa (Nat.le_succ _)⟩)
        | .phi inc =>
          let (n, e, c, ⟨f, hf⟩) := countInPhi cfg m defs vis' fuel 0 false false inc
          (n, e, c, ⟨f, Nat.le_trans hf (Nat.le_succ _)⟩)
        | .cast .zext a _ =>
          let hit := if !cfg.isShrunk && bitsOfTy m (demandedValTy a) == some cfg.target then 1 else 0
          (hit, false, false, ⟨fuel, Nat.le_succ _⟩)
        | _ => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
  | fuel + 1, .cexpr _ ce =>
    let step2 (a b : Value) (isMax : Bool) :=
      let (na, ea, ca, ⟨fa, hfa⟩) := countInB cfg m defs vis fuel a
      let (nb, eb, cb, ⟨fb, hfb⟩) := countInB cfg m defs vis fa b
      (if isMax then max na nb else na + nb, ea || eb, ca || cb,
        ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
    match ce with
    | .bin .add _ a b => step2 a b false
    | .bin .sub _ a b => if cfg.isShrunk then step2 a b false else (0, false, false, ⟨fuel, Nat.le_succ _⟩)
    | .select _ a b => step2 a b true
    | .cast op a =>
      let hit := if !cfg.isShrunk && op == "zext" && bitsOfTy m (demandedValTy a) == some cfg.target then 1 else 0
      (hit, false, false, ⟨fuel, Nat.le_succ _⟩)
    | _ => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
  | fuel, _ => (0, false, false, ⟨fuel, Nat.le_refl _⟩)
termination_by fuel _ => (fuel, 0)

def countInPhi (cfg : CountCfg) (m : Module) (defs : Std.HashMap String Instr)
    (vis : Std.HashSet String) (fuel acc : Nat) (exh cycAcc : Bool) :
    List (Value × String) → Nat × Bool × Bool × { r : Nat // r ≤ fuel }
  | [] => (acc, exh, cycAcc, ⟨fuel, Nat.le_refl _⟩)
  | (v, _) :: rest =>
    let (nv, ev, cyc, ⟨fv, hfv⟩) := countInB cfg m defs vis fuel v
    let (nr, er, cr, ⟨fr, hfr⟩) :=
      countInPhi cfg m defs vis fv (max acc nv) (exh || ev || (cyc && nv > 0)) (cycAcc || cyc) rest
    (nr, er, cr, ⟨fr, Nat.le_trans hfr hfv⟩)
termination_by inc => (fuel, inc.length + 1)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · rcases Nat.lt_or_eq_of_le hfv with hlt | rfl
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
end

abbrev shrunkInB (m : Module) (defs : Std.HashMap String Instr) (d : Nat)
    (vis : Std.HashSet String) (fuel : Nat) (v : Value) :=
  countInB ⟨true, d⟩ m defs vis fuel v

abbrev shrunkInPhi (m : Module) (defs : Std.HashMap String Instr) (d : Nat)
    (vis : Std.HashSet String) (fuel acc : Nat) (exh cycAcc : Bool) (inc : List (Value × String)) :=
  countInPhi ⟨true, d⟩ m defs vis fuel acc exh cycAcc inc

abbrev zextInB (m : Module) (defs : Std.HashMap String Instr) (w : Nat)
    (vis : Std.HashSet String) (fuel : Nat) (v : Value) :=
  countInB ⟨false, w⟩ m defs vis fuel v

abbrev zextInPhi (m : Module) (defs : Std.HashMap String Instr) (w : Nat)
    (vis : Std.HashSet String) (fuel acc : Nat) (exh cycAcc : Bool) (inc : List (Value × String)) :=
  countInPhi ⟨false, w⟩ m defs vis fuel acc exh cycAcc inc

def shrunkIn (m : Module) (defs : Std.HashMap String Instr) (d : Nat) (v : Value)
    (budget : Nat := 256) : Option Nat :=
  let (n, exh, _, _) := shrunkInB m defs d {} budget v; if exh then none else some n

def zextIn (m : Module) (defs : Std.HashMap String Instr) (w : Nat) (v : Value)
    (budget : Nat := 256) : Option Nat :=
  let (n, exh, _, _) := zextInB m defs w {} budget v; if exh then none else some n

/-! ### Guard sites tracked during lowering and evaluated at thread runs -/

inductive DemandedKind where
  | shrunkShift (w k : Nat) (count : Option Nat)
  | zextTrunc (w : Nat) (count : Option Nat)
  deriving Repr, Inhabited, BEq

def DemandedKind.reason : DemandedKind → String
  | .shrunkShift _ _ _ => "demanded-bits shrunk constant"
  | .zextTrunc _ _ => "zext-trunc congruent"

def DemandedKind.matchesVal (x : Int) : DemandedKind → Bool
  | .shrunkShift w k none => decide (0 < w) && decide (k < w)
  | .shrunkShift w k (some n) =>
    if 0 < w && k < w then
      let s := x * pw k
      (decide (s < -pw (w - 1) ∨ pw (w - 1) ≤ s) && shrunkFits w k n x) ||
      (decide (s < 0 ∨ pw w ≤ s) && shrunkFitsU w k n x)
    else false
  | .zextTrunc w none => decide (0 < w)
  | .zextTrunc w (some n) =>
    if 0 < w then
      (decide (x < -pw (w - 1) ∨ pw (w - 1) ≤ x) || decide (x < 0 ∨ pw w ≤ x)) && zextFits w n x
    else false

structure DemandedSite where
  accId : Option Nat := none
  reg : Option Nat := none
  opnd : Opnd
  kind : DemandedKind
  deriving Repr, Inhabited

def demandedReasonsAt (sites : Array DemandedSite) (sliceRegs : Std.HashSet Nat)
    (accId : Nat) (regs : Regs) : List String := Id.run do
  let mut out : List String := []
  for site in sites do
    let applies := match site.accId, site.reg with
      | some id, _ => id == accId | none, some r => sliceRegs.contains r | none, none => false
    if applies then
      let v := match site.kind with | .shrunkShift _ _ _ => site.opnd.ex regs | .zextTrunc _ _ => site.opnd.ir regs
      if site.kind.matchesVal v then
        let r := site.kind.reason
        if !out.contains r then out := out ++ [r]
  return out

end AIRLean.Overflow
