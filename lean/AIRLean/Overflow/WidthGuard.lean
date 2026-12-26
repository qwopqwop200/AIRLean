import Lean.Data.Json

/-!
# 32/64-Bit Sibling Kernel Width-Guard Counterexample Checker (`WidthGuard`)
-/

namespace AIRLean.Overflow.WidthGuard
open Lean (Json)

def int32Max : Nat := 2147483647
def uint32Max : Nat := 4294967295

inductive OffsetLimit where | i32 | u32 deriving Repr, BEq, DecidableEq, Inhabited

def OffsetLimit.bound : OffsetLimit → Nat | .i32 => int32Max | .u32 => uint32Max
def OffsetLimit.name : OffsetLimit → String | .i32 => "int32" | .u32 => "uint32"

structure StridedShape where
  dims : List Nat
  strides : List Int
  elemBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def prodDims : List Nat → Nat | [] => 1 | d :: ds => d * prodDims ds
def maxElemOffset : List Nat → List Int → Nat
  | d :: ds, s :: ss => (d - 1) * s.natAbs + maxElemOffset ds ss | _, _ => 0
def contiguousStrides : List Nat → List Int | [] => [] | _ :: ds => (prodDims ds : Int) :: contiguousStrides ds
@[inline] def StridedShape.numel (sh : StridedShape) : Nat := prodDims sh.dims

def StridedShape.maxReachableElemOffset (sh : StridedShape) : Nat :=
  if sh.dims.length == sh.strides.length && sh.numel > 0 then maxElemOffset sh.dims sh.strides else 0
@[inline] def StridedShape.maxReachableOffset (sh : StridedShape) : Nat := sh.maxReachableElemOffset * sh.elemBytes

structure WidthGuardWitness where
  shape : StridedShape
  numelLimit : Nat
  offsetLimit : OffsetLimit
  numelVal : Nat
  maxOffsetBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def checkWidthGuard (sh : StridedShape) (numelLimit : Nat := int32Max)
    (offsetLimit : OffsetLimit := .i32) : Option WidthGuardWitness :=
  let n := sh.numel; let off := sh.maxReachableOffset
  if sh.dims.length == sh.strides.length && sh.elemBytes > 0 && n > 0 && n ≤ numelLimit && off > offsetLimit.bound then
    some { shape := sh, numelLimit, offsetLimit, numelVal := n, maxOffsetBytes := off }
  else none

def synthesizeWidthGuardWitness (numelLimit : Nat := int32Max) (elemBytes : Nat := 2)
    (offsetLimit : OffsetLimit := .i32) : Option WidthGuardWitness :=
  if elemBytes == 0 then none
  else checkWidthGuard { dims := [2], strides := [((offsetLimit.bound / elemBytes + 1) : Int)], elemBytes } numelLimit offsetLimit

theorem widthGuard_witness_sound {sh : StridedShape} {numelLimit : Nat}
    {offsetLimit : OffsetLimit} {w : WidthGuardWitness}
    (h : checkWidthGuard sh numelLimit offsetLimit = some w) :
    w.shape = sh ∧ w.numelVal = sh.numel ∧ w.maxOffsetBytes = sh.maxReachableOffset ∧
    0 < sh.numel ∧ sh.numel ≤ numelLimit ∧ offsetLimit.bound < sh.maxReachableOffset := by
  unfold checkWidthGuard at h; dsimp only at h; split at h
  · rename_i hc; simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨_, _⟩, hp⟩, hle⟩, hgt⟩ := hc; exact ⟨rfl, rfl, rfl, hp, hle, hgt⟩
  · cases h

theorem widthGuard_witness_sound_i32 {sh : StridedShape} {numelLimit : Nat} {w : WidthGuardWitness}
    (h : checkWidthGuard sh numelLimit .i32 = some w) :
    sh.numel ≤ numelLimit ∧ int32Max < sh.maxReachableOffset :=
  let ⟨_, _, _, _, hle, hgt⟩ := widthGuard_witness_sound h; ⟨hle, hgt⟩

theorem empty_shape_never_witness {sh : StridedShape} {numelLimit : Nat} {offsetLimit : OffsetLimit}
    (hempty : sh.numel = 0) : checkWidthGuard sh numelLimit offsetLimit = none := by
  unfold checkWidthGuard; simp [hempty]

private theorem contiguousStrides_length (dims : List Nat) : (contiguousStrides dims).length = dims.length := by
  induction dims with | nil => rfl | cons _ ds ih => simp [contiguousStrides, ih]

private theorem maxElemOffset_contiguous_eq :
    ∀ dims : List Nat, 0 < prodDims dims → maxElemOffset dims (contiguousStrides dims) + 1 = prodDims dims
  | [], _ => rfl
  | d :: ds, hpos => by
    simp only [prodDims] at hpos
    have hd : 0 < d := by cases d <;> simp_all
    have hds : 0 < prodDims ds := by cases hp : prodDims ds <;> simp_all
    have ih := maxElemOffset_contiguous_eq ds hds
    simp only [maxElemOffset, contiguousStrides, Int.natAbs_natCast, prodDims]
    have hmul : (d - 1) * prodDims ds + prodDims ds = d * prodDims ds := by
      cases d with | zero => omega | succ k => simp [Nat.succ_mul]
    omega

theorem contiguous_maxElemOffset_eq (sh : StridedShape)
    (hcontig : sh.strides = contiguousStrides sh.dims) (hpos : 0 < sh.numel) :
    sh.maxReachableElemOffset + 1 = sh.numel ∧ sh.maxReachableOffset = (sh.numel - 1) * sh.elemBytes := by
  have helem : sh.maxReachableElemOffset = maxElemOffset sh.dims (contiguousStrides sh.dims) := by
    unfold StridedShape.maxReachableElemOffset; simp [hcontig, contiguousStrides_length, hpos]
  have heq := maxElemOffset_contiguous_eq sh.dims hpos
  exact ⟨helem ▸ heq, by unfold StridedShape.maxReachableOffset; rw [helem, show maxElemOffset sh.dims (contiguousStrides sh.dims) = sh.numel - 1 by unfold StridedShape.numel; omega]⟩

theorem contiguous_never_exceeds_numel_stride (sh : StridedShape)
    (hcontig : sh.strides = contiguousStrides sh.dims) :
    sh.maxReachableElemOffset ≤ sh.numel ∧ sh.maxReachableOffset ≤ sh.numel * sh.elemBytes := by
  by_cases hpos : 0 < sh.numel
  · obtain ⟨h1, h2⟩ := contiguous_maxElemOffset_eq sh hcontig hpos
    exact ⟨by omega, h2 ▸ Nat.mul_le_mul_right sh.elemBytes (Nat.sub_le _ 1)⟩
  · have hm : sh.maxReachableElemOffset = 0 := by
      unfold StridedShape.maxReachableElemOffset; simp [show sh.numel = 0 by omega]
    simp [StridedShape.maxReachableOffset, hm]

def witnessJson (w : WidthGuardWitness) : Json :=
  Json.mkObj [
    ("dims", .arr (w.shape.dims.map fun (x : Nat) => Json.num ⟨Int.ofNat x, 0⟩).toArray),
    ("strides", .arr (w.shape.strides.map fun x => Json.num ⟨x, 0⟩).toArray),
    ("elem_bytes", .num w.shape.elemBytes), ("numel", .num w.numelVal),
    ("numel_limit", .num w.numelLimit), ("offset_limit", .str w.offsetLimit.name),
    ("max_offset_bytes", .num w.maxOffsetBytes)]

end AIRLean.Overflow.WidthGuard
