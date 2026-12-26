import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.Overflow.Model

/-!
# Runtime definitions for LLVM DemandedBits overflow false-positive guards (`Overflow/DemandedGuardDefs`)

Executable predicates, bounded-fuel SSA traversals, and guard-site evaluation decoupled from the
soundness theorems and regression proofs in `AIRLean.Overflow.DemandedGuard`.
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-! ### DemandedBits predicates -/

/-- The constant `v` at width `w` looks shrunk to `d` demanded bits: bits `d..w-1` are clear and
bit `d - 1` is set (matching LLVM DemandedBits rewriting a negative constant `c` as `c mod 2^d`). -/
def shrunkConst (d w : Nat) (v : Int) : Bool :=
  0 < d && d < w && (let u := canonU w v; decide (pw (d - 1) ≤ u) && decide (u < pw d))

/-- Extract the integer constant of an IR value, if it is an integer literal. -/
def constOfVal : Value → Option Int
  | .int _ v => some v
  | _ => none

/-- Bit width of an integer IR type (resolving named types through `m`). -/
def bitsOfTy (m : Module) : Ty → Option Nat
  | .int b => some b
  | t => match m.resolve t with
    | .int b => some b
    | _ => none

def demandedValTy : Value → Ty
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .agg t _ | .cexpr t _ => t
  | .md _ => .metadata

/-- The shift amount `k` (`0 < k < w`) of `shl(a, k)` or `mul` by `2^k` with a constant operand,
together with whether the shifted operand is the left operand (`true`) or the right one (`false`). -/
def shiftOf (op : BinOp) (bk ak : Option Int) (w : Nat) : Option (Nat × Bool) :=
  let pow (v : Int) : Option Nat :=
    (List.range w).find? fun k => decide (0 < k) && decide (pw k = v)
  match op, bk, ak with
  | .shl, some k, _ => if 0 < k && k < w then some (k.toNat, true) else none
  | .mul, some v, _ => (pow v).map (·, true)
  | .mul, none, some v => (pow v).map (·, false)
  | _, _, _ => none

/-- A wrap of a shift by `k` at width `w` whose operand has value `x` and adds `n` shrunk
constants (`shrunkIn (w - k)`): some congruent representative `x - j * 2^(w - k)` (`1 ≤ j ≤ n`)
shifts by `k` without a signed `w`-bit wrap. -/
def shrunkFits (w k n : Nat) (x : Int) : Bool :=
  decide (0 < w) && decide (k ≤ w) &&
  (List.range n).any fun j =>
    let r := (x - ((j + 1 : Nat) : Int) * pw (w - k)) * pw k
    decide (-pw (w - 1) ≤ r) && decide (r < pw (w - 1))

/-- Unsigned counterpart of `shrunkFits`: some congruent representative `x - j * 2^(w - k)`
(`1 ≤ j ≤ n`) shifts by `k` without an unsigned `w`-bit wrap (`0 ≤ r < 2^w`). -/
def shrunkFitsU (w k n : Nat) (x : Int) : Bool :=
  decide (0 < w) && decide (k ≤ w) &&
  (List.range n).any fun j =>
    let r := (x - ((j + 1 : Nat) : Int) * pw (w - k)) * pw k
    decide (0 ≤ r) && decide (r < pw w)

/-- A lossy truncation to `w` bits of a wide value `x` that adds `n` zero-extended `w`-bit terms
(`zextIn w`): some congruent representative `x - j * 2^w` (`1 ≤ j ≤ n`) fits in signed `w` bits. -/
def zextFits (w n : Nat) (x : Int) : Bool :=
  decide (0 < w) &&
  (List.range n).any fun j =>
    let r := x - ((j + 1 : Nat) : Int) * pw w
    decide (-pw (w - 1) ≤ r) && decide (r < pw (w - 1))

/-! ### Bounded-fuel SSA traversals (0 `partial def`) -/

mutual
/-- Bounded-fuel search for shrunk constants (`shrunkConst d`) added into `v` through `add`,
`sub`, `select`, `freeze`, `phi`, and SSA `defs`.
Returns `(count, exhausted, hitCycle, remFuel)` with `remFuel ≤ fuel`. -/
def shrunkInB (m : Module) (defs : Std.HashMap String Instr) (d : Nat)
    (visiting : Std.HashSet String) :
    (fuel : Nat) → Value → Nat × Bool × Bool × { r : Nat // r ≤ fuel }
  | fuel, .int ty v =>
    let hit := match bitsOfTy m ty with
      | some w => if shrunkConst d w v then 1 else 0
      | none => 0
    (hit, false, false, ⟨fuel, Nat.le_refl _⟩)
  | 0, .local _ _ => (0, true, false, ⟨0, Nat.le_refl 0⟩)
  | fuel + 1, .local name _ =>
    if visiting.contains name then
      (0, false, true, ⟨fuel, Nat.le_succ _⟩)
    else
      match defs.get? name with
      | none => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
      | some ins =>
        let vis' := visiting.insert name
        match ins.op with
        | .bin .add a b | .bin .sub a b =>
          let (na, ea, ca, ⟨fa, hfa⟩) := shrunkInB m defs d vis' fuel a
          let (nb, eb, cb, ⟨fb, hfb⟩) := shrunkInB m defs d vis' fa b
          (na + nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
        | .select _ a b =>
          let (na, ea, ca, ⟨fa, hfa⟩) := shrunkInB m defs d vis' fuel a
          let (nb, eb, cb, ⟨fb, hfb⟩) := shrunkInB m defs d vis' fa b
          (max na nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
        | .freeze a =>
          let (na, ea, ca, ⟨fa, hfa⟩) := shrunkInB m defs d vis' fuel a
          (na, ea, ca, ⟨fa, Nat.le_trans hfa (Nat.le_succ _)⟩)
        | .phi inc =>
          let (n, e, cyc', ⟨f, hf⟩) := shrunkInPhi m defs d vis' fuel 0 false false inc
          (n, e, cyc', ⟨f, Nat.le_trans hf (Nat.le_succ _)⟩)
        | _ => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
  | 0, .cexpr _ _ => (0, true, false, ⟨0, Nat.le_refl 0⟩)
  | fuel + 1, .cexpr _ ce =>
    match ce with
    | .bin .add _ a b | .bin .sub _ a b =>
      let (na, ea, ca, ⟨fa, hfa⟩) := shrunkInB m defs d visiting fuel a
      let (nb, eb, cb, ⟨fb, hfb⟩) := shrunkInB m defs d visiting fa b
      (na + nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
    | .select _ a b =>
      let (na, ea, ca, ⟨fa, hfa⟩) := shrunkInB m defs d visiting fuel a
      let (nb, eb, cb, ⟨fb, hfb⟩) := shrunkInB m defs d visiting fa b
      (max na nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
    | _ => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
  | fuel, _ => (0, false, false, ⟨fuel, Nat.le_refl _⟩)
termination_by fuel _ => (fuel, 0)

/-- Fold `shrunkInB` over a `phi`'s incoming branches. A cyclic back-edge that adds zero shrunk
constants contributes `0` without exhausting the budget; one that adds a shrunk constant on every
iteration conservatively marks `exhausted = true`. Threads `cycAcc` out so multi-phi cycles
propagate their cycle flag to outer phis. -/
def shrunkInPhi (m : Module) (defs : Std.HashMap String Instr) (d : Nat)
    (visiting : Std.HashSet String) (fuel : Nat) (acc : Nat) (exh : Bool) (cycAcc : Bool) :
    List (Value × String) → Nat × Bool × Bool × { r : Nat // r ≤ fuel }
  | [] => (acc, exh, cycAcc, ⟨fuel, Nat.le_refl _⟩)
  | (v, _) :: rest =>
    let (nv, ev, cyc, ⟨fv, hfv⟩) := shrunkInB m defs d visiting fuel v
    let exh' := exh || ev || (cyc && nv > 0)
    let cycAcc' := cycAcc || cyc
    let (nr, er, cr, ⟨fr, hfr⟩) := shrunkInPhi m defs d visiting fv (max acc nv) exh' cycAcc' rest
    (nr, er, cr, ⟨fr, Nat.le_trans hfr hfv⟩)
termination_by inc => (fuel, inc.length + 1)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · rcases Nat.lt_or_eq_of_le hfv with hlt | rfl
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
end

/-- The maximum number of shrunk constants (`shrunkConst d`) added into `v`, or `none` if the
bounded-fuel search (`budget = 256`) ran out of steps or encountered a cyclic shrunk addition. -/
def shrunkIn (m : Module) (defs : Std.HashMap String Instr) (d : Nat) (v : Value)
    (budget : Nat := 256) : Option Nat :=
  let (n, exh, _, _) := shrunkInB m defs d {} budget v
  if exh then none else some n

mutual
/-- Bounded-fuel search for `zext`-from-`w`-bit terms added into `v` through `add`, `select`,
`freeze`, `phi`, and SSA `defs`.
Returns `(count, exhausted, hitCycle, remFuel)` with `remFuel ≤ fuel`. -/
def zextInB (m : Module) (defs : Std.HashMap String Instr) (w : Nat)
    (visiting : Std.HashSet String) :
    (fuel : Nat) → Value → Nat × Bool × Bool × { r : Nat // r ≤ fuel }
  | 0, .local _ _ => (0, true, false, ⟨0, Nat.le_refl 0⟩)
  | fuel + 1, .local name _ =>
    if visiting.contains name then
      (0, false, true, ⟨fuel, Nat.le_succ _⟩)
    else
      match defs.get? name with
      | none => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
      | some ins =>
        let vis' := visiting.insert name
        match ins.op with
        | .cast .zext a _ =>
          let hit := if bitsOfTy m (demandedValTy a) == some w then 1 else 0
          (hit, false, false, ⟨fuel, Nat.le_succ _⟩)
        | .bin .add a b =>
          let (na, ea, ca, ⟨fa, hfa⟩) := zextInB m defs w vis' fuel a
          let (nb, eb, cb, ⟨fb, hfb⟩) := zextInB m defs w vis' fa b
          (na + nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
        | .select _ a b =>
          let (na, ea, ca, ⟨fa, hfa⟩) := zextInB m defs w vis' fuel a
          let (nb, eb, cb, ⟨fb, hfb⟩) := zextInB m defs w vis' fa b
          (max na nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
        | .freeze a =>
          let (na, ea, ca, ⟨fa, hfa⟩) := zextInB m defs w vis' fuel a
          (na, ea, ca, ⟨fa, Nat.le_trans hfa (Nat.le_succ _)⟩)
        | .phi inc =>
          let (n, e, cyc', ⟨f, hf⟩) := zextInPhi m defs w vis' fuel 0 false false inc
          (n, e, cyc', ⟨f, Nat.le_trans hf (Nat.le_succ _)⟩)
        | _ => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
  | 0, .cexpr _ _ => (0, true, false, ⟨0, Nat.le_refl 0⟩)
  | fuel + 1, .cexpr _ ce =>
    match ce with
    | .cast op a =>
      let hit := if op == "zext" && bitsOfTy m (demandedValTy a) == some w then 1 else 0
      (hit, false, false, ⟨fuel, Nat.le_succ _⟩)
    | .bin .add _ a b =>
      let (na, ea, ca, ⟨fa, hfa⟩) := zextInB m defs w visiting fuel a
      let (nb, eb, cb, ⟨fb, hfb⟩) := zextInB m defs w visiting fa b
      (na + nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
    | .select _ a b =>
      let (na, ea, ca, ⟨fa, hfa⟩) := zextInB m defs w visiting fuel a
      let (nb, eb, cb, ⟨fb, hfb⟩) := zextInB m defs w visiting fa b
      (max na nb, ea || eb, ca || cb, ⟨fb, Nat.le_trans hfb (Nat.le_trans hfa (Nat.le_succ _))⟩)
    | _ => (0, false, false, ⟨fuel, Nat.le_succ _⟩)
  | fuel, _ => (0, false, false, ⟨fuel, Nat.le_refl _⟩)
termination_by fuel _ => (fuel, 0)

/-- Fold `zextInB` over a `phi`'s incoming branches (handles promoted 64-bit induction variables
initialised from `zext(base)` and stepped by `+1` without spuriously exhausting the budget).
Threads `cycAcc` out so multi-phi cycles propagate their cycle flag to outer phis. -/
def zextInPhi (m : Module) (defs : Std.HashMap String Instr) (w : Nat)
    (visiting : Std.HashSet String) (fuel : Nat) (acc : Nat) (exh : Bool) (cycAcc : Bool) :
    List (Value × String) → Nat × Bool × Bool × { r : Nat // r ≤ fuel }
  | [] => (acc, exh, cycAcc, ⟨fuel, Nat.le_refl _⟩)
  | (v, _) :: rest =>
    let (nv, ev, cyc, ⟨fv, hfv⟩) := zextInB m defs w visiting fuel v
    let exh' := exh || ev || (cyc && nv > 0)
    let cycAcc' := cycAcc || cyc
    let (nr, er, cr, ⟨fr, hfr⟩) := zextInPhi m defs w visiting fv (max acc nv) exh' cycAcc' rest
    (nr, er, cr, ⟨fr, Nat.le_trans hfr hfv⟩)
termination_by inc => (fuel, inc.length + 1)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · rcases Nat.lt_or_eq_of_le hfv with hlt | rfl
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
end

/-- The maximum number of `zext`-from-`w`-bit terms added into `v`, or `none` if the bounded-fuel
search (`budget = 256`) ran out of steps or encountered a cyclic `zext` addition. -/
def zextIn (m : Module) (defs : Std.HashMap String Instr) (w : Nat) (v : Value)
    (budget : Nat := 256) : Option Nat :=
  let (n, exh, _, _) := zextInB m defs w {} budget v
  if exh then none else some n

/-! ### Guard sites tracked during lowering and evaluated at thread runs -/

inductive DemandedKind where
  /-- Shifted operand `(x << k)` or `(x * 2^k)` at width `w` whose operand adds `count` shrunk
  constants (`none` when bounded-fuel search hit its budget). -/
  | shrunkShift (w k : Nat) (count : Option Nat)
  /-- Truncation to `w` bits of a wider value adding `count` zero-extended `w`-bit terms
  (`none` when bounded-fuel search hit its budget). -/
  | zextTrunc (w : Nat) (count : Option Nat)
  deriving Repr, Inhabited, BEq

/-- Explicit human-readable reason string for downgrading `DEFINITE` to `undecided`/SUSPECT. -/
def DemandedKind.reason : DemandedKind → String
  | .shrunkShift _ _ _ => "demanded-bits shrunk constant"
  | .zextTrunc _ _ => "zext-trunc congruent"

/-- Whether concrete pre-op value `x` matches this DemandedBits FP guard:
only fires when the unadjusted operation actually wraps / loses bits at width `w` AND a congruent
representative fits without wrapping. -/
def DemandedKind.matchesVal (x : Int) : DemandedKind → Bool
  | .shrunkShift w k none => decide (0 < w) && decide (k < w)
  | .shrunkShift w k (some n) =>
    if 0 < w && k < w then
      let shifted := x * pw k
      let wrapsS := decide (shifted < -pw (w - 1) ∨ pw (w - 1) ≤ shifted)
      let wrapsU := decide (shifted < 0 ∨ pw w ≤ shifted)
      (wrapsS && shrunkFits w k n x) || (wrapsU && shrunkFitsU w k n x)
    else false
  | .zextTrunc w none => decide (0 < w)
  | .zextTrunc w (some n) =>
    if 0 < w then
      let lossyS := decide (x < -pw (w - 1) ∨ pw (w - 1) ≤ x)
      let lossyU := decide (x < 0 ∨ pw w ≤ x)
      (lossyS || lossyU) && zextFits w n x
    else false

/-- A lowered DemandedBits guard site attached either to a specific rematerialised access
(`accId = some id`) or to a register (`reg = some r`) checked against the access's backward slice. -/
structure DemandedSite where
  accId : Option Nat := none
  reg : Option Nat := none
  opnd : Opnd
  kind : DemandedKind
  deriving Repr, Inhabited

/-- Evaluate all DemandedBits guard sites relevant to `accId` at concrete register state `regs`,
returning the deduplicated list of downgrade reason strings. -/
def demandedReasonsAt (sites : Array DemandedSite) (sliceRegs : Std.HashSet Nat)
    (accId : Nat) (regs : Regs) : List String := Id.run do
  let mut out : List String := []
  for site in sites do
    let applies := match site.accId with
      | some id => id == accId
      | none => match site.reg with
        | some r => sliceRegs.contains r
        | none => false
    if applies then
      let v := match site.kind with
        | .shrunkShift _ _ _ => site.opnd.ex regs
        | .zextTrunc _ _ => site.opnd.ir regs
      if site.kind.matchesVal v then
        let r := site.kind.reason
        if !out.contains r then
          out := out ++ [r]
  return out

end AIRLean.Overflow
