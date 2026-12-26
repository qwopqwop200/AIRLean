import AIRLean.IR.Syntax
import AIRLean.IR.LowerDefs
import AIRLean.Symb.Formula

/-!
# Shared Policy-Parameterized Symbolic Bit-Vector Execution Core (Runtime Definitions)

Runtime-safe BV node builders shared by `Symb.SymEval` (single-thread witness verification) and
`Prove.Exec` (multi-thread / equivalence verification):
* `BvOps M`: lightweight interface for emitting bit-vector nodes (`SymEval.B` wraps `B.node`,
  `Prove.SM` wraps `Dag`'s constant-folding smart constructors with zero overhead).
* Overflow, shift, division, bounds, comparison, and integer-cast builders:
  `noOvfCond`, `shiftInRangeCond`, `shlOvfCond`, `shrExactCond`, `divZeroCond`, `sdivOvfCond`,
  `divExactCond`, `oob66Cond`, `icmpCore`, `icastCore`.
* `IntBinPolicy` and `intBinCore`: unified policy-parameterized integer binary operation core
  supporting both `SymEval`'s guide-guided path-assumption / poison-producing execution and
  `Prove`'s obligation-recording execution.

Imports ONLY `IR.Syntax`, `IR.LowerDefs`, and `Symb.Formula` so `AirleanBin` stays lightweight.
Bit-vector soundness proofs live in `AIRLean.IR.CoreExec` (proof-only; never imported by
`AirleanBin`).
-/

namespace AIRLean.IR.CoreExec
open AIRLean.IR AIRLean.Symb

/-- Bit-vector node-building operations parameterized by monad `M`.
`SymEval` instantiates this over `StateM B` with `B.node`; `Prove` instantiates it over `SM`
with `Dag`'s constant-folding smart constructors. -/
structure BvOps (M : Type → Type) where
  bin     : Symb.Op → (w : Nat) → Arg → Arg → M Arg
  cmp     : Symb.Op → (aw : Nat) → Arg → Arg → M Arg
  not1    : Arg → M Arg
  and1    : Arg → Arg → M Arg
  or1     : Arg → Arg → M Arg
  eqN     : (w : Nat) → Arg → Arg → M Arg
  zext    : (aw w : Nat) → Arg → M Arg
  sext    : (aw w : Nat) → Arg → M Arg
  extract : (aw lo w : Nat) → Arg → M Arg
  ite     : (w : Nat) → Arg → Arg → Arg → M Arg

/-- Immediate encoding of `w`-bit `INT_MIN` (`2^(w - 1)`). -/
def intMinArg (w : Nat) : Arg := .imm (2 ^ (w - 1))

/-- Immediate encoding of `w`-bit `-1` / all-ones (`2^w - 1`). -/
def onesArg (w : Nat) : Arg := .imm (2 ^ w - 1)

section Builders
variable {M : Type → Type} [Monad M] (B : BvOps M)

/-- 1 iff `x op y` does not overflow `w`-bit signed (`signed = true`, via `sext`) or unsigned
(`signed = false`, via `zext`) arithmetic, checked in widened width `v` (`w + 1` for `add`/`sub`,
`2 * w` for `mul`) against the `w`-bit result `r`. -/
def noOvfCond (signed : Bool) (op : Symb.Op) (w v : Nat) (x y r : Arg) : M Arg := do
  let ext := if signed then B.sext else B.zext
  let xe ← ext w v x
  let ye ← ext w v y
  let re ← ext w v r
  let we ← B.bin op v xe ye
  B.eqN v we re

/-- 1 iff shift amount `y` is strictly below the bit width `w` (`y <u w`). -/
def shiftInRangeCond (w : Nat) (y : Arg) : M Arg :=
  B.cmp .ult w y (.imm w)

/-- 1 iff `shl` (`r = x <<< y`) does not shift out bits (`(r >> y) == x`): uses `ashr` for `nsw`
(`signed = true`) and `lshr` for `nuw` (`signed = false`). -/
def shlOvfCond (signed : Bool) (w : Nat) (x y r : Arg) : M Arg := do
  let bk ← B.bin (if signed then .ashr else .lshr) w r y
  B.eqN w bk x

/-- 1 iff `lshr`/`ashr` (`r = x >> y`) is `exact` (`(r <<< y) == x`). -/
def shrExactCond (w : Nat) (x y r : Arg) : M Arg := do
  let bk ← B.bin .shl w r y
  B.eqN w bk x

/-- 1 iff divisor `y` is zero (`y == 0`). -/
def divZeroCond (w : Nat) (y : Arg) : M Arg :=
  B.eqN w y (.imm 0)

/-- 1 iff signed division overflows (`x == INT_MIN ∧ y == -1`). -/
def sdivOvfCond (w : Nat) (x y : Arg) : M Arg := do
  let xMin ← B.eqN w x (intMinArg w)
  let yOne ← B.eqN w y (onesArg w)
  B.and1 xMin yOne

/-- 1 iff unsigned (`signed = false`) or signed (`signed = true`) division is `exact`
(`x % y == 0`). -/
def divExactCond (signed : Bool) (w : Nat) (x y : Arg) : M Arg := do
  let rem ← B.bin (if signed then .srem else .urem) w x y
  B.eqN w rem (.imm 0)

/-- Exact 66-bit signed out-of-bounds predicate (`1` iff `baseOff + off.toInt < 0` or
`n < baseOff + off.toInt + sz`), returning `none` if `baseOff`, `n`, or `sz` exceeds the
safe 62-bit window. -/
def oob66Cond (baseOff : Int) (off : Arg) (n sz : Nat) : Option (M Arg) :=
  if -(2 ^ 62 : Int) ≤ baseOff ∧ baseOff ≤ 2 ^ 62 ∧ n < 2 ^ 62 ∧ sz < 2 ^ 62 then
    some do
      let off66 ← B.sext 64 66 off
      let baseImm : Nat := (BitVec.ofInt 66 baseOff).toNat
      let pos ← B.bin .add 66 (.imm baseImm) off66
      let posEnd ← B.bin .add 66 pos (.imm sz)
      let neg ← B.cmp .slt 66 pos (.imm 0)
      let hi ← B.cmp .slt 66 (.imm n) posEnd
      B.or1 neg hi
  else none

/-- Canonicalized `w`-bit integer comparison returning a 1-bit `Arg` (using
`IR.Lower.canonICmpPair`). -/
def icmpCore (pr : ICmp) (w : Nat) (x y : Arg) : M Arg := do
  let (pr', u, v) := AIRLean.IR.Lower.canonICmpPair pr x y
  match pr' with
  | .eq  => B.eqN w u v
  | .ne  => do let e ← B.eqN w u v; B.not1 e
  | .ult => B.cmp .ult w u v
  | .ule => B.cmp .ule w u v
  | .slt => B.cmp .slt w u v
  | _    => B.cmp .sle w u v

/-- Core `w`-to-`v`-bit integer cast (`zext`, `sext`, `trunc`) with standard 1..64 width checks. -/
def icastCore (op : CastOp) (w v : Nat) (x : Arg) : Option (M Arg) :=
  match op with
  | .zext  => if 0 < w ∧ w < v ∧ v ≤ 64 then some (B.zext w v x) else none
  | .sext  => if 0 < w ∧ w < v ∧ v ≤ 64 then some (B.sext w v x) else none
  | .trunc => if 0 < v ∧ v < w ∧ w ≤ 64 then some (B.extract w 0 v x) else none
  | _      => none

/-- Policy controlling how `intBinCore` handles poison guards, division faults, and return values. -/
structure IntBinPolicy (M : Type → Type) (R : Type) where
  retVal        : (w : Nat) → Arg → M R
  guardSafe     : (w : Nat) → (why : String) → Arg → M R → M R
  guardSafe2    : (w : Nat) → (why1 why2 : String) → Arg → Arg → M R → M R
  guardDivFault : (w : Nat) → (x y : Arg) → (signed : Bool) → M R → M R
  unsup         : String → M R

/-- Policy-parameterized `w`-bit integer binary operation core covering `add`, `sub`, `mul`,
`and`, `or`, `xor`, `shl`, `lshr`, `ashr`, `udiv`, `urem`, `sdiv`, `srem` with `nsw`/`nuw`/`exact`. -/
def intBinCore {R : Type} (P : IntBinPolicy M R)
    (op : BinOp) (fl : Flags) (w : Nat) (x y : Arg) : M R := do
  let nsw := fl.contains "nsw"
  let nuw := fl.contains "nuw"
  let exact := fl.contains "exact"
  match op with
  | .add | .sub | .mul =>
    let sop : Symb.Op := match op with | .add => .add | .sub => .sub | _ => .mul
    let v := if op == .mul then 2 * w else w + 1
    let r ← B.bin sop w x y
    match nsw, nuw with
    | true, true =>
      let s ← noOvfCond B true sop w v x y r
      let u ← noOvfCond B false sop w v x y r
      P.guardSafe2 w "signed overflow (nsw)" "unsigned overflow (nuw)" s u (P.retVal w r)
    | true, false =>
      let s ← noOvfCond B true sop w v x y r
      P.guardSafe w "signed overflow (nsw)" s (P.retVal w r)
    | false, true =>
      let u ← noOvfCond B false sop w v x y r
      P.guardSafe w "unsigned overflow (nuw)" u (P.retVal w r)
    | false, false => P.retVal w r
  | .and => P.retVal w (← B.bin .and w x y)
  | .or  => P.retVal w (← B.bin .or w x y)
  | .xor => P.retVal w (← B.bin .xor w x y)
  | .shl =>
    let inR ← shiftInRangeCond B w y
    P.guardSafe w "shift by the width or more" inR do
      let r ← B.bin .shl w x y
      match nsw, nuw with
      | true, true =>
        let s ← shlOvfCond B true w x y r
        let u ← shlOvfCond B false w x y r
        P.guardSafe2 w "shl nsw shifts out a bit" "shl nuw shifts out a bit" s u (P.retVal w r)
      | true, false =>
        let s ← shlOvfCond B true w x y r
        P.guardSafe w "shl nsw shifts out a bit" s (P.retVal w r)
      | false, true =>
        let u ← shlOvfCond B false w x y r
        P.guardSafe w "shl nuw shifts out a bit" u (P.retVal w r)
      | false, false => P.retVal w r
  | .lshr | .ashr =>
    let inR ← shiftInRangeCond B w y
    P.guardSafe w "shift by the width or more" inR do
      let sop : Symb.Op := if op == .lshr then .lshr else .ashr
      let r ← B.bin sop w x y
      if exact then
        let ex ← shrExactCond B w x y r
        P.guardSafe w "exact shift drops a bit" ex (P.retVal w r)
      else P.retVal w r
  | .udiv | .urem | .sdiv | .srem =>
    let signed := op == .sdiv || op == .srem
    let isDiv := op == .udiv || op == .sdiv
    let sop : Symb.Op := match op with
      | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem
    P.guardDivFault w x y signed do
      if isDiv && exact then
        let ex ← divExactCond B signed w x y
        let why := if signed then "sdiv exact with a remainder" else "udiv exact with a remainder"
        P.guardSafe w why ex do
          P.retVal w (← B.bin sop w x y)
      else P.retVal w (← B.bin sop w x y)
  | _ => P.unsup "float operation on integers"

end Builders

end AIRLean.IR.CoreExec
