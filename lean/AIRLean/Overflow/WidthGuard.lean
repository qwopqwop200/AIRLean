import Lean.Data.Json

/-!
# 32/64-Bit Sibling Kernel Width-Guard Counterexample Checker (`WidthGuard`)

Models the **MLX #3836** dispatch-guard bug class: a host dispatcher selects between a 32-bit
indexing kernel and a 64-bit sibling kernel using an element-count guard (`numel <= INT32_MAX`),
assuming `numel <= INT32_MAX` guarantees every byte/element offset stays within 32-bit signed
(`INT32_MAX = 2^31 - 1`) or unsigned (`UINT32_MAX = 2^32 - 1`) arithmetic.

For contiguous layouts that guard is safe (modulo `elemBytes`), because
`maxReachableElemOffset = numel - 1 < numel` (`contiguous_never_exceeds_numel_stride`).
For **non-contiguous strided views** (e.g. `as_strided` with `dims = [2]`, `strides = [2^30 + 1]`,
`elemBytes = 2`), a tiny tensor (`numel = 2 <= INT32_MAX`) has `maxReachableOffset > INT32_MAX`,
slipping past the 32-bit dispatch guard and wrapping 32-bit address arithmetic on the GPU.

## Headline theorems
* `widthGuard_witness_sound` — every witness emitted by `checkWidthGuard` strictly satisfies
  `0 < sh.numel ∧ sh.numel ≤ numelLimit ∧ offsetLimit.bound < sh.maxReachableOffset`.
* `widthGuard_witness_sound_i32` — specialization to `INT32_MAX` (`2^31 - 1`).
* `contiguous_never_exceeds_numel_stride` — for any row-major contiguous layout
  (`sh.strides = contiguousStrides sh.dims`), `sh.maxReachableElemOffset ≤ sh.numel` and
  `sh.maxReachableOffset ≤ sh.numel * sh.elemBytes`.
* `empty_shape_never_witness` — empty tensors (`sh.numel = 0`) never produce a witness (Zero-FP).
-/

namespace AIRLean.Overflow.WidthGuard

open Lean (Json)

/-- Signed 32-bit maximum (`2^31 - 1 = 2147483647`). -/
def int32Max : Nat := 2147483647

/-- Unsigned 32-bit maximum (`2^32 - 1 = 4294967295`). -/
def uint32Max : Nat := 4294967295

/-- Target 32-bit address-width limit checked against `maxReachableOffset`. -/
inductive OffsetLimit where
  | i32
  | u32
  deriving Repr, BEq, DecidableEq, Inhabited

def OffsetLimit.bound : OffsetLimit → Nat
  | .i32 => int32Max
  | .u32 => uint32Max

def OffsetLimit.name : OffsetLimit → String
  | .i32 => "int32"
  | .u32 => "uint32"

/-- Strided tensor layout descriptor: dimension extents, signed element strides, and element size
in bytes. -/
structure StridedShape where
  dims : List Nat
  strides : List Int
  elemBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Total element count (`∏ dims`, with `prodDims [] = 1`). -/
def prodDims : List Nat → Nat
  | [] => 1
  | d :: ds => d * prodDims ds

/-- Sum of `(d_i - 1) * |s_i|` over matched `(dims, strides)` pairs. -/
def maxElemOffset : List Nat → List Int → Nat
  | [], [] => 0
  | d :: ds, s :: ss => (d - 1) * s.natAbs + maxElemOffset ds ss
  | _, _ => 0

/-- Row-major contiguous element strides for `dims`: `[∏_{j>i} d_j]`. -/
def contiguousStrides : List Nat → List Int
  | [] => []
  | _ :: ds => (prodDims ds : Int) :: contiguousStrides ds

/-- Total number of elements in `sh`. -/
@[inline] def StridedShape.numel (sh : StridedShape) : Nat :=
  prodDims sh.dims

/-- Maximum reachable linear element offset (in elements) across all valid indices of `sh`.
Returns `0` when the tensor is empty (`numel = 0`) or rank-mismatched (Zero-FP guard). -/
def StridedShape.maxReachableElemOffset (sh : StridedShape) : Nat :=
  if sh.dims.length == sh.strides.length && sh.numel > 0 then
    maxElemOffset sh.dims sh.strides
  else
    0

/-- Maximum reachable byte offset `maxReachableElemOffset * elemBytes`. -/
@[inline] def StridedShape.maxReachableOffset (sh : StridedShape) : Nat :=
  sh.maxReachableElemOffset * sh.elemBytes

/-- Concrete counterexample witness showing that a `numel <= numelLimit` guard admits a strided
shape whose maximum reachable byte offset strictly exceeds `offsetLimit`. -/
structure WidthGuardWitness where
  shape : StridedShape
  numelLimit : Nat
  offsetLimit : OffsetLimit
  numelVal : Nat
  maxOffsetBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Check whether `sh` bypasses a 32-bit sibling kernel dispatch guard `numel <= numelLimit`
while reaching a byte offset strictly past `offsetLimit.bound` (`INT32_MAX` or `UINT32_MAX`).
Returns `none` for empty tensors (`numel = 0`), rank mismatches, or shapes safely within bounds. -/
def checkWidthGuard (sh : StridedShape) (numelLimit : Nat := int32Max)
    (offsetLimit : OffsetLimit := .i32) : Option WidthGuardWitness :=
  let n := sh.numel
  let off := sh.maxReachableOffset
  if sh.dims.length == sh.strides.length &&
     sh.elemBytes > 0 &&
     n > 0 &&
     n ≤ numelLimit &&
     off > offsetLimit.bound then
    some {
      shape := sh
      numelLimit := numelLimit
      offsetLimit := offsetLimit
      numelVal := n
      maxOffsetBytes := off
    }
  else
    none

/-- Synthesize a minimal 2-element 1D strided counterexample (`dims = [2]`) that passes
`numel <= numelLimit` yet strictly exceeds `offsetLimit.bound` in bytes. -/
def synthesizeWidthGuardWitness (numelLimit : Nat := int32Max) (elemBytes : Nat := 2)
    (offsetLimit : OffsetLimit := .i32) : Option WidthGuardWitness :=
  if elemBytes == 0 then none
  else
    let minStride := offsetLimit.bound / elemBytes + 1
    let sh : StridedShape := { dims := [2], strides := [(minStride : Int)], elemBytes }
    checkWidthGuard sh numelLimit offsetLimit

/-! ## Soundness & contiguous-layout theorems -/

/-- **Witness soundness**: every `WidthGuardWitness` emitted by `checkWidthGuard` strictly
satisfies `0 < sh.numel ∧ sh.numel ≤ numelLimit ∧ offsetLimit.bound < sh.maxReachableOffset`. -/
theorem widthGuard_witness_sound {sh : StridedShape} {numelLimit : Nat}
    {offsetLimit : OffsetLimit} {w : WidthGuardWitness}
    (h : checkWidthGuard sh numelLimit offsetLimit = some w) :
    w.shape = sh ∧
    w.numelVal = sh.numel ∧
    w.maxOffsetBytes = sh.maxReachableOffset ∧
    0 < sh.numel ∧
    sh.numel ≤ numelLimit ∧
    offsetLimit.bound < sh.maxReachableOffset := by
  unfold checkWidthGuard at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨_, _⟩, hpos⟩, hle⟩, hgt⟩ := hc
    exact ⟨rfl, rfl, rfl, hpos, hle, hgt⟩
  · cases h

/-- Specialization of `widthGuard_witness_sound` to the signed 32-bit `INT32_MAX` bound. -/
theorem widthGuard_witness_sound_i32 {sh : StridedShape} {numelLimit : Nat}
    {w : WidthGuardWitness}
    (h : checkWidthGuard sh numelLimit .i32 = some w) :
    sh.numel ≤ numelLimit ∧ int32Max < sh.maxReachableOffset := by
  obtain ⟨_, _, _, _, hle, hgt⟩ := widthGuard_witness_sound h
  exact ⟨hle, hgt⟩

/-- **Zero-FP empty-tensor guard**: an empty shape (`sh.numel = 0`) never produces a width-guard
counterexample witness. -/
theorem empty_shape_never_witness {sh : StridedShape} {numelLimit : Nat}
    {offsetLimit : OffsetLimit} (hempty : sh.numel = 0) :
    checkWidthGuard sh numelLimit offsetLimit = none := by
  unfold checkWidthGuard
  simp [hempty]

private theorem contiguousStrides_length (dims : List Nat) :
    (contiguousStrides dims).length = dims.length := by
  induction dims with
  | nil => rfl
  | cons _ ds ih => simp [contiguousStrides, ih]

private theorem maxElemOffset_contiguous_eq :
    ∀ dims : List Nat, 0 < prodDims dims →
      maxElemOffset dims (contiguousStrides dims) + 1 = prodDims dims
  | [], _ => rfl
  | d :: ds, hpos => by
    simp only [prodDims] at hpos
    have hd : 0 < d := by
      cases d with
      | zero => simp at hpos
      | succ _ => omega
    have hds : 0 < prodDims ds := by
      cases hp : prodDims ds with
      | zero => simp [hp] at hpos
      | succ _ => omega
    have ih := maxElemOffset_contiguous_eq ds hds
    simp only [maxElemOffset, contiguousStrides, Int.natAbs_natCast, prodDims]
    have hmul : (d - 1) * prodDims ds + prodDims ds = d * prodDims ds := by
      cases d with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega

/-- Exact contiguous element offset identity: for any non-empty row-major contiguous tensor,
`sh.maxReachableElemOffset + 1 = sh.numel` and
`sh.maxReachableOffset = (sh.numel - 1) * sh.elemBytes`. -/
theorem contiguous_maxElemOffset_eq (sh : StridedShape)
    (hcontig : sh.strides = contiguousStrides sh.dims)
    (hpos : 0 < sh.numel) :
    sh.maxReachableElemOffset + 1 = sh.numel ∧
    sh.maxReachableOffset = (sh.numel - 1) * sh.elemBytes := by
  have hlen : sh.dims.length = sh.strides.length := by
    rw [hcontig, contiguousStrides_length]
  have helem : sh.maxReachableElemOffset = maxElemOffset sh.dims (contiguousStrides sh.dims) := by
    unfold StridedShape.maxReachableElemOffset
    simp [hlen, hpos, hcontig]
  have heq := maxElemOffset_contiguous_eq sh.dims hpos
  constructor
  · rw [helem]; exact heq
  · unfold StridedShape.maxReachableOffset
    rw [helem]
    have hsub : maxElemOffset sh.dims (contiguousStrides sh.dims) = sh.numel - 1 := by
      unfold StridedShape.numel; omega
    rw [hsub]

/-- **Contiguous layout upper bound**: for *any* row-major contiguous tensor (empty or non-empty),
`sh.maxReachableElemOffset ≤ sh.numel` and `sh.maxReachableOffset ≤ sh.numel * sh.elemBytes`.
Consequently, a `numel * elemBytes <= INT32_MAX` guard is strictly sound for contiguous tensors,
whereas a bare `numel <= INT32_MAX` guard fails for non-contiguous strided views. -/
theorem contiguous_never_exceeds_numel_stride (sh : StridedShape)
    (hcontig : sh.strides = contiguousStrides sh.dims) :
    sh.maxReachableElemOffset ≤ sh.numel ∧
    sh.maxReachableOffset ≤ sh.numel * sh.elemBytes := by
  by_cases hpos : 0 < sh.numel
  · obtain ⟨h1, h2⟩ := contiguous_maxElemOffset_eq sh hcontig hpos
    refine ⟨by omega, ?_⟩
    rw [h2]
    exact Nat.mul_le_mul_right sh.elemBytes (Nat.sub_le sh.numel 1)
  · have hz : sh.numel = 0 := by omega
    have hm : sh.maxReachableElemOffset = 0 := by
      unfold StridedShape.maxReachableElemOffset
      simp [hz]
    simp [StridedShape.maxReachableOffset, hm]

/-! ## JSON witness serialization -/

def witnessJson (w : WidthGuardWitness) : Json :=
  Json.mkObj [
    ("dims", .arr (w.shape.dims.map fun (x : Nat) => Json.num ⟨Int.ofNat x, 0⟩).toArray),
    ("strides", .arr (w.shape.strides.map fun x => Json.num ⟨x, 0⟩).toArray),
    ("elem_bytes", .num w.shape.elemBytes),
    ("numel", .num w.numelVal),
    ("numel_limit", .num w.numelLimit),
    ("offset_limit", .str w.offsetLimit.name),
    ("max_offset_bytes", .num w.maxOffsetBytes)
  ]

end AIRLean.Overflow.WidthGuard
