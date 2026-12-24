import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.Overflow.Model

/-!
# LLVM DemandedBits overflow false-positive guards

When LLVM's DemandedBits pass sees that only the low `d = w - k` bits of an expression `x + c`
are demanded (because the result is shifted left by `k` at width `w`, or multiplied by `2^k`), it
clears the high `k` bits of a negative constant `c`, rewriting `-c` as `(-c) mod 2^d` (bits
`d..w-1` clear and bit `d - 1` set). The IR's shift then wraps on values where the source's
`(x - c) << k` does not wrap, even though both produce the exact same `w`-bit result modulo `2^w`.

Similarly, when a wide integer is truncated to `w` bits (`trunc` to `iW`), LLVM may widen a
signed `w`-bit term with `zext` instead of `sext`: each negative `w`-bit term adds a spurious
`+2^w` that `trunc` drops, making the truncation look lossy when a congruent representative
`x - j * 2^w` fits in signed `w` bits.

All functions in this module are total (bounded `Nat` fuel, zero `partial def`, zero `sorry`).
Matching guards downgrade an otherwise-untainted recorded-launch wrap from `DEFINITE` to
`undecided`/SUSPECT with an explicit reason string, while genuine wraps without a fitting
congruent representative remain `DEFINITE`.

Headline soundness theorems:
* `shrunkConst_rep_mod`: a shrunk constant has a negative `d`-bit representative congruent after
  left-shifting by `w - d` modulo `2^w`.
* `shrunkFits_sound_mod` / `shrunkFitsU_sound_mod`: whenever `shrunkFits` (`shrunkFitsU`) holds,
  there exists a congruent shifted representative that fits in signed (unsigned) `w` bits and
  agrees identically modulo `2^w` (`canonS` / `canonU`).
* `zextFits_sound_mod`: whenever `zextFits` holds, there exists a congruent representative
  `x - j * 2^w` that fits in signed `w` bits and agrees identically modulo `2^w` after `trunc`.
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

private def valTy : Value → Ty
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
          let hit := if bitsOfTy m (valTy a) == some w then 1 else 0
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
      let hit := if op == "zext" && bitsOfTy m (valTy a) == some w then 1 else 0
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

/-! ### Soundness & specification theorems -/

theorem pw_add (a b : Nat) : pw (a + b) = pw a * pw b := by
  unfold pw
  exact Int.pow_add 2 a b

theorem sub_mul_pw_emod (x : Int) (j : Nat) (w : Nat) :
    (x - (j : Int) * pw w) % pw w = x % pw w := by
  have h : x - (j : Int) * pw w = x + (-(j : Int)) * pw w := by
    rw [Int.sub_eq_add_neg, Int.neg_mul]
  rw [h, Int.add_mul_emod_self_right]

theorem shifted_rep_emod {w k : Nat} (hk : k ≤ w) (x : Int) (j : Nat) :
    ((x - (j : Int) * pw (w - k)) * pw k) % pw w = (x * pw k) % pw w := by
  have hpow : pw (w - k) * pw k = pw w := by
    rw [← pw_add, Nat.sub_add_cancel hk]
  have heq : (x - (j : Int) * pw (w - k)) * pw k = x * pw k - (j : Int) * pw w := by
    rw [Int.sub_mul, Int.mul_assoc, hpow]
  rw [heq, sub_mul_pw_emod]

/-- A constant accepted by `shrunkConst d w v` represents a negative `d`-bit signed value
`v' = canonU w v - 2^d` in `[-2^(d-1), -1]` whose left shift by `w - d` agrees identically with
`v * 2^(w - d)` modulo `2^w`. -/
theorem shrunkConst_rep_mod {d w : Nat} {v : Int} (h : shrunkConst d w v = true) :
    0 < d ∧ d < w ∧
    -pw (d - 1) ≤ canonU w v - pw d ∧ canonU w v - pw d < 0 ∧
    ((canonU w v - pw d) * pw (w - d)) % pw w = (v * pw (w - d)) % pw w := by
  simp only [shrunkConst, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hdw⟩, ⟨hlo, hhi⟩⟩ := h
  refine ⟨hd, hdw, ?_, ?_, ?_⟩
  · have hsucc : pw d = 2 * pw (d - 1) := by
      rw [← pw_succ (d - 1), Nat.sub_add_cancel hd]
    omega
  · omega
  · have hpow : pw d * pw (w - d) = pw w := by
      rw [← pw_add, Nat.add_sub_cancel' (Nat.le_of_lt hdw)]
    have hsub : (canonU w v - pw d) * pw (w - d) = canonU w v * pw (w - d) - pw w := by
      rw [Int.sub_mul, hpow]
    rw [hsub]
    have h1 : (canonU w v * pw (w - d) - pw w) % pw w = (canonU w v * pw (w - d)) % pw w := by
      have hsub1 : canonU w v * pw (w - d) - pw w = canonU w v * pw (w - d) - (1 : Nat) * pw w := by
        simp
      rw [hsub1, sub_mul_pw_emod]
    rw [h1]
    unfold canonU
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- **Soundness of `shrunkFits` modulo `2^w` (signed).**
Whenever `shrunkFits w k n x = true`, there exists `j` (`1 ≤ j ≤ n`) such that the congruent
shifted representative `r = (x - j * 2^(w - k)) * 2^k` fits in signed `w` bits without wrapping,
agrees with `x * 2^k` modulo `2^w`, and equals `canonS w (x * 2^k)`. -/
theorem shrunkFits_sound_mod {w k n : Nat} {x : Int} (h : shrunkFits w k n x = true) :
    0 < w ∧ k ≤ w ∧
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧
      (let r := (x - (j : Int) * pw (w - k)) * pw k;
       -pw (w - 1) ≤ r ∧ r < pw (w - 1) ∧
       r % pw w = (x * pw k) % pw w ∧
       canonS w (x * pw k) = r) := by
  simp only [shrunkFits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hw, hkw⟩, ⟨j0, hj0, hlo, hhi⟩⟩ := h
  refine ⟨hw, hkw, j0 + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact hlo
  · exact hhi
  · exact shifted_rep_emod hkw x (j0 + 1)
  · have hmod := shifted_rep_emod hkw x (j0 + 1)
    have hcs : canonS w (x * pw k) = canonS w ((x - ((j0 + 1 : Nat) : Int) * pw (w - k)) * pw k) := by
      unfold canonS
      rw [hmod]
    rw [hcs]
    exact canonS_eq hw hlo hhi

/-- **Soundness of `shrunkFitsU` modulo `2^w` (unsigned).**
Whenever `shrunkFitsU w k n x = true`, there exists `j` (`1 ≤ j ≤ n`) such that the congruent
shifted representative `r = (x - j * 2^(w - k)) * 2^k` fits in unsigned `w` bits `[0, 2^w - 1]`,
agrees with `x * 2^k` modulo `2^w`, and equals `canonU w (x * 2^k)`. -/
theorem shrunkFitsU_sound_mod {w k n : Nat} {x : Int} (h : shrunkFitsU w k n x = true) :
    0 < w ∧ k ≤ w ∧
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧
      (let r := (x - (j : Int) * pw (w - k)) * pw k;
       0 ≤ r ∧ r < pw w ∧
       r % pw w = (x * pw k) % pw w ∧
       canonU w (x * pw k) = r) := by
  simp only [shrunkFitsU, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hw, hkw⟩, ⟨j0, hj0, hlo, hhi⟩⟩ := h
  refine ⟨hw, hkw, j0 + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact hlo
  · exact hhi
  · exact shifted_rep_emod hkw x (j0 + 1)
  · have hmod := shifted_rep_emod hkw x (j0 + 1)
    unfold canonU
    rw [← hmod]
    exact Int.emod_eq_of_lt hlo hhi

/-- An expression with zero shrunk constants never triggers `shrunkFits`. -/
theorem shrunkFits_zero (w k : Nat) (x : Int) : shrunkFits w k 0 x = false := by
  simp [shrunkFits]

/-- An expression with zero shrunk constants never triggers `shrunkFitsU`. -/
theorem shrunkFitsU_zero (w k : Nat) (x : Int) : shrunkFitsU w k 0 x = false := by
  simp [shrunkFitsU]

/-- **Soundness of `zextFits` modulo `2^w`.**
Whenever `zextFits w n x = true`, there exists `j` (`1 ≤ j ≤ n`) such that the congruent
representative `r = x - j * 2^w` fits in signed `w` bits without lossy truncation, agrees with
`x` modulo `2^w`, and equals `canonS w x`. -/
theorem zextFits_sound_mod {w n : Nat} {x : Int} (h : zextFits w n x = true) :
    0 < w ∧
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧
      (let r := x - (j : Int) * pw w;
       -pw (w - 1) ≤ r ∧ r < pw (w - 1) ∧
       r % pw w = x % pw w ∧
       canonS w x = r) := by
  simp only [zextFits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨hw, ⟨j0, hj0, hlo, hhi⟩⟩ := h
  refine ⟨hw, j0 + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact hlo
  · exact hhi
  · exact sub_mul_pw_emod x (j0 + 1) w
  · have hmod := sub_mul_pw_emod x (j0 + 1) w
    have hcs : canonS w x = canonS w (x - ((j0 + 1 : Nat) : Int) * pw w) := by
      unfold canonS
      rw [hmod]
    rw [hcs]
    exact canonS_eq hw hlo hhi

/-- A value with zero `zext`-from-`w` terms never triggers `zextFits`. -/
theorem zextFits_zero (w : Nat) (x : Int) : zextFits w 0 x = false := by
  simp [zextFits]

/-- Specification of `shiftOf`: any shift it extracts has `0 < k < w` and corresponds either to
`shl` by `k` (left operand shifted) or `mul` by `2^k`. -/
theorem shiftOf_sound {op : BinOp} {bk ak : Option Int} {w k : Nat} {left : Bool}
    (h : shiftOf op bk ak w = some (k, left)) :
    0 < k ∧ k < w ∧
    ((op = .shl ∧ bk = some (k : Int) ∧ left = true) ∨
     (op = .mul ∧ ((left = true ∧ bk = some (pw k)) ∨ (left = false ∧ ak = some (pw k))))) := by
  unfold shiftOf at h
  cases op <;> cases bk <;> cases ak <;> simp only at h <;> try cases h
  case shl.some.none v =>
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨by omega, by omega, Or.inl ⟨rfl, ?_, rfl⟩⟩
      congr 1; omega
    · cases h
  case shl.some.some v _ =>
    split at h
    · next hcond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨by omega, by omega, Or.inl ⟨rfl, ?_, rfl⟩⟩
      congr 1; omega
    · cases h
  case mul.some.none v =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨k', hfind, rfl, rfl⟩ := h
    have hp := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hp hmem
    exact ⟨hp.1, hmem, Or.inr ⟨rfl, Or.inl ⟨rfl, by rw [hp.2]⟩⟩⟩
  case mul.some.some v _ =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨k', hfind, rfl, rfl⟩ := h
    have hp := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hp hmem
    exact ⟨hp.1, hmem, Or.inr ⟨rfl, Or.inl ⟨rfl, by rw [hp.2]⟩⟩⟩
  case mul.none.some v =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨k', hfind, rfl, rfl⟩ := h
    have hp := List.find?_some hfind
    have hmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hp hmem
    exact ⟨hp.1, hmem, Or.inr ⟨rfl, Or.inr ⟨rfl, by rw [hp.2]⟩⟩⟩

/-! ### Regression theorems for 2-phi cycles (`P0-4`) -/

private def mkTestInstr (res : String) (ty : Ty) (op : Op) : Instr :=
  { res := some res, ty, op, line := 0 }

/-- Regression (P0-4): a 2-phi cycle adding a shrunk constant on each iteration
(`%p1 = phi [0, %entry], [%step, %latch]`, `%p2 = phi [%p1, %header]`,
`%step = add %p2, 2^29`) must cause `shrunkIn` to return `none` rather than `some 1`. -/
theorem shrunkIn_two_phi_cycle_none (m : Module) (defs : Std.HashMap String Instr)
    (hp1 : defs.get? "p1" = some (mkTestInstr "p1" (.int 32)
      (.phi [(.int (.int 32) 0, "entry"), (.local "step" (.int 32), "latch")])))
    (hp2 : defs.get? "p2" = some (mkTestInstr "p2" (.int 32)
      (.phi [(.local "p1" (.int 32), "header")])))
    (hstep : defs.get? "step" = some (mkTestInstr "step" (.int 32)
      (.bin .add (.local "p2" (.int 32)) (.int (.int 32) 536870912)))) :
    shrunkIn m defs 30 (.local "p1" (.int 32)) 32 = none := by
  have hc0 : shrunkConst 30 32 0 = false := by decide
  have hc1 : shrunkConst 30 32 536870912 = true := by decide
  have h0 : ∀ vis f, shrunkInB m defs 30 vis f (.int (.int 32) 0) =
      (0, false, false, ⟨f, Nat.le_refl f⟩) := by
    intro vis f; simp [shrunkInB, bitsOfTy, hc0]
  have h1 : ∀ vis f, shrunkInB m defs 30 vis f (.int (.int 32) 536870912) =
      (1, false, false, ⟨f, Nat.le_refl f⟩) := by
    intro vis f; simp [shrunkInB, bitsOfTy, hc1]
  let vis1 : Std.HashSet String := ({} : Std.HashSet String).insert "p1"
  let vis2 : Std.HashSet String := vis1.insert "step"
  let vis3 : Std.HashSet String := vis2.insert "p2"
  have h_p1_in : vis3.contains "p1" = true := by
    simp [vis3, vis2, vis1, Std.HashSet.contains_insert]
  have h_p2_not : vis2.contains "p2" = false := by
    simp [vis2, vis1, Std.HashSet.contains_insert, Std.HashSet.contains_empty]
  have h_step_not : vis1.contains "step" = false := by
    simp [vis1, Std.HashSet.contains_insert, Std.HashSet.contains_empty]
  have h_eval_p1_back : shrunkInB m defs 30 vis3 29 (.local "p1" (.int 32)) =
      (0, false, true, ⟨28, by omega⟩) := by
    simp [shrunkInB, h_p1_in]
  have h_eval_p2 : shrunkInB m defs 30 vis2 30 (.local "p2" (.int 32)) =
      (0, false, true, ⟨28, by omega⟩) := by
    rw [shrunkInB]
    simp only [h_p2_not, Bool.false_eq_true, ↓reduceIte, hp2, mkTestInstr, shrunkInPhi]
    have hb : shrunkInB m defs 30 (vis2.insert "p2") 29 (.local "p1" (.int 32)) =
        (0, false, true, ⟨28, by omega⟩) := h_eval_p1_back
    simp [hb]
  have h_eval_step : shrunkInB m defs 30 vis1 31 (.local "step" (.int 32)) =
      (1, false, true, ⟨28, by omega⟩) := by
    rw [shrunkInB]
    simp only [h_step_not, Bool.false_eq_true, ↓reduceIte, hstep, mkTestInstr]
    have h2 : shrunkInB m defs 30 (vis1.insert "step") 30 (.local "p2" (.int 32)) =
        (0, false, true, ⟨28, by omega⟩) := h_eval_p2
    simp [h2, h1]
  unfold shrunkIn
  rw [shrunkInB]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte, hp1, mkTestInstr,
    shrunkInPhi]
  rw [h0]
  have hs : shrunkInB m defs 30 (({} : Std.HashSet String).insert "p1") 31 (.local "step" (.int 32)) =
      (1, false, true, ⟨28, by omega⟩) := h_eval_step
  simp [hs]

/-- Regression (P0-4): a 2-phi cycle adding a `zext`-from-`i16` term on each iteration
(`%p1 = phi [0, %entry], [%step, %latch]`, `%p2 = phi [%p1, %header]`,
`%z = zext i16 %x to i32`, `%step = add %p2, %z`) must cause `zextIn` to return `none`
rather than `some 1`. -/
theorem zextIn_two_phi_cycle_none (m : Module) (defs : Std.HashMap String Instr)
    (hp1 : defs.get? "p1" = some (mkTestInstr "p1" (.int 32)
      (.phi [(.int (.int 32) 0, "entry"), (.local "step" (.int 32), "latch")])))
    (hp2 : defs.get? "p2" = some (mkTestInstr "p2" (.int 32)
      (.phi [(.local "p1" (.int 32), "header")])))
    (hz : defs.get? "z" = some (mkTestInstr "z" (.int 32)
      (.cast .zext (.local "x" (.int 16)) (.int 32))))
    (hstep : defs.get? "step" = some (mkTestInstr "step" (.int 32)
      (.bin .add (.local "p2" (.int 32)) (.local "z" (.int 32))))) :
    zextIn m defs 16 (.local "p1" (.int 32)) 32 = none := by
  have h0 : ∀ vis f, zextInB m defs 16 vis f (.int (.int 32) 0) =
      (0, false, false, ⟨f, Nat.le_refl f⟩) := by
    intro vis f; simp [zextInB]
  let vis1 : Std.HashSet String := ({} : Std.HashSet String).insert "p1"
  let vis2 : Std.HashSet String := vis1.insert "step"
  let vis3 : Std.HashSet String := vis2.insert "p2"
  have h_p1_in : vis3.contains "p1" = true := by
    simp [vis3, vis2, vis1, Std.HashSet.contains_insert]
  have h_p2_not : vis2.contains "p2" = false := by
    simp [vis2, vis1, Std.HashSet.contains_insert, Std.HashSet.contains_empty]
  have h_z_not : vis2.contains "z" = false := by
    simp [vis2, vis1, Std.HashSet.contains_insert, Std.HashSet.contains_empty]
  have h_step_not : vis1.contains "step" = false := by
    simp [vis1, Std.HashSet.contains_insert, Std.HashSet.contains_empty]
  have h_eval_p1_back : zextInB m defs 16 vis3 29 (.local "p1" (.int 32)) =
      (0, false, true, ⟨28, by omega⟩) := by
    simp [zextInB, h_p1_in]
  have h_eval_p2 : zextInB m defs 16 vis2 30 (.local "p2" (.int 32)) =
      (0, false, true, ⟨28, by omega⟩) := by
    rw [zextInB]
    simp only [h_p2_not, Bool.false_eq_true, ↓reduceIte, hp2, mkTestInstr, zextInPhi]
    have hb : zextInB m defs 16 (vis2.insert "p2") 29 (.local "p1" (.int 32)) =
        (0, false, true, ⟨28, by omega⟩) := h_eval_p1_back
    simp [hb]
  have h_eval_z : zextInB m defs 16 vis2 28 (.local "z" (.int 32)) =
      (1, false, false, ⟨27, by omega⟩) := by
    rw [zextInB]
    simp only [h_z_not, Bool.false_eq_true, ↓reduceIte, hz, mkTestInstr, bitsOfTy, valTy]
    rfl
  have h_eval_step : zextInB m defs 16 vis1 31 (.local "step" (.int 32)) =
      (1, false, true, ⟨27, by omega⟩) := by
    rw [zextInB]
    simp only [h_step_not, Bool.false_eq_true, ↓reduceIte, hstep, mkTestInstr]
    have h2 : zextInB m defs 16 (vis1.insert "step") 30 (.local "p2" (.int 32)) =
        (0, false, true, ⟨28, by omega⟩) := h_eval_p2
    have hz' : zextInB m defs 16 (vis1.insert "step") 28 (.local "z" (.int 32)) =
        (1, false, false, ⟨27, by omega⟩) := h_eval_z
    rw [h2]
    simp [hz']
  unfold zextIn
  rw [zextInB]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte, hp1, mkTestInstr,
    zextInPhi]
  rw [h0]
  have hs : zextInB m defs 16 (({} : Std.HashSet String).insert "p1") 31 (.local "step" (.int 32)) =
      (1, false, true, ⟨27, by omega⟩) := h_eval_step
  simp [hs]

end AIRLean.Overflow
