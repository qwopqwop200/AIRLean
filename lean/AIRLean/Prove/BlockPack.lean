/-!
# Compositional Multi-Byte & Split-Plane Bit-Extraction Oracle (`BlockPack`)

GGML K-quants (`Q3_K`, `Q5_K`, `Q6_K`), importance-quants (`IQ4_XS`), and ternary quants (`TQ1_0`)
split a single logical quantized weight or sub-block scale across 2–3 non-contiguous byte planes
(e.g., low 4 bits in `ql` + high 2 bits in `qh` for `Q6_K`, or 4+1 for `Q5_K`, or 2+1 for `Q3_K`).

Exhaustive joint enumeration over `k` input bytes scales as `2^(8k)` (65,536 for 2 bytes, 16.7M
for 3 bytes). `BlockPack` avoids that blowup via **compositional per-slice verification**:
1. Each `FieldSlice` extracts a contiguous bit range `[bitLo, bitHi)` from a single byte
   `byteIdx` and shifts it to `[dstShift, dstShift + width)`.
2. A `SplitField` combines 1–3 slices by bitwise OR (`|||`).
3. When the slices have pairwise-disjoint destination bit masks (`slicesDisjoint ss outW = true`),
   their OR equals carry-free addition (`evalSlicesOr = evalSlicesAdd`), each destination bit `i`
   depends solely on the unique slice covering `i`, and two `SplitField`s whose slices match on
   their 256-entry single-byte tables agree on *every* multi-byte block (`disjointSlices_recombine_sound`).

## Headline theorems
* `disjointSlices_recombine_sound` — compositional `BitVec` disjoint-OR recombination theorem:
  (1) disjoint OR equals carry-free addition, (2) every slice stays within its `dstMask`, and
  (3) per-slice 256-entry single-byte agreement implies full multi-byte `BitVec` equality.
* `q6k_split_disjoint` — all 256 `Q6_K` (4+2) element extractions are pairwise disjoint in 6 bits.
* `q5k_split_disjoint` — all 256 `Q5_K` (4+1) element extractions are pairwise disjoint in 5 bits.
* `q3k_split_disjoint` — all 256 `Q3_K` (2+1) element extractions are pairwise disjoint in 3 bits.
* `tq1_0_decode_range` and `tq1_0_roundtrip` — base-3 5-trit `TQ1_0` decode stays in `{-1, 0, 1}`
  and round-trips over all 243 canonical codes.
-/

namespace AIRLean.Prove.BlockPack

/-! ## `FieldSlice` and `SplitField` definitions -/

/-- A single bit-field slice extracted from byte `byteIdx` at bit range `[bitLo, bitHi)` and
placed at destination bit offset `dstShift`. -/
structure FieldSlice where
  byteIdx : Nat
  bitLo : Nat
  bitHi : Nat
  dstShift : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Bit width of a slice (`bitHi - bitLo`). -/
@[inline] def FieldSlice.width (s : FieldSlice) : Nat :=
  s.bitHi - s.bitLo

/-- Structural validity of a single-byte slice: non-empty range inside an 8-bit byte. -/
@[inline] def FieldSlice.validByte (s : FieldSlice) : Bool :=
  s.bitLo < s.bitHi && s.bitHi ≤ 8

/-- Destination bit range fits inside an `outW`-bit output value. -/
@[inline] def FieldSlice.fitsOut (s : FieldSlice) (outW : Nat) : Bool :=
  s.validByte && s.dstShift + s.width ≤ outW

/-- Destination bit mask of slice `s` inside `BitVec outW`: bits `[dstShift, dstShift + width)`
are `1`, all other bits are `0`. -/
def FieldSlice.dstMask (s : FieldSlice) (outW : Nat) : BitVec outW :=
  ((BitVec.allOnes s.width).setWidth outW) <<< s.dstShift

/-- Extract slice `s` from a single byte `b` into `BitVec outW`. -/
def FieldSlice.evalByte (s : FieldSlice) (b : UInt8) (outW : Nat) : BitVec outW :=
  (((BitVec.ofNat 8 b.toNat).extractLsb' s.bitLo s.width).setWidth outW) <<< s.dstShift

/-- Extract slice `s` from a multi-byte quantized block (out-of-range byte reads `0`). -/
@[inline] def FieldSlice.evalBlock (s : FieldSlice) (block : Array UInt8) (outW : Nat) :
    BitVec outW :=
  s.evalByte (block.getD s.byteIdx 0) outW

/-- 256-entry single-byte evaluation table for a single slice (O(256), never `2^(8k)`). -/
def FieldSlice.byteTable (s : FieldSlice) (outW : Nat) : Array Nat :=
  (Array.range 256).map fun v => (s.evalByte (UInt8.ofNat v) outW).toNat

/-- A logical quantized field formed as the disjoint bitwise OR of 1..3 `FieldSlice`s across
separate byte planes, with an optional signed bias (`signedOffset`, e.g. `-32` for `Q6_K`). -/
structure SplitField where
  name : String
  outW : Nat
  slices : List FieldSlice
  signedOffset : Int := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Recombine a list of slices by bitwise OR (`|||`). -/
def evalSlicesOr (ss : List FieldSlice) (block : Array UInt8) (outW : Nat) : BitVec outW :=
  ss.foldr (fun s acc => s.evalBlock block outW ||| acc) 0#outW

/-- Recombine a list of slices by carry-free addition (`+`). -/
def evalSlicesAdd (ss : List FieldSlice) (block : Array UInt8) (outW : Nat) : BitVec outW :=
  ss.foldr (fun s acc => s.evalBlock block outW + acc) 0#outW

/-- Combined destination mask of a list of slices. -/
def slicesMask (ss : List FieldSlice) (outW : Nat) : BitVec outW :=
  ss.foldr (fun s acc => s.dstMask outW ||| acc) 0#outW

/-- Evaluate a `SplitField` on a multi-byte block as a `BitVec outW`. -/
@[inline] def SplitField.eval (f : SplitField) (block : Array UInt8) : BitVec f.outW :=
  evalSlicesOr f.slices block f.outW

/-- Evaluate a `SplitField` as a signed integer `eval.toNat + signedOffset`. -/
@[inline] def SplitField.evalSigned (f : SplitField) (block : Array UInt8) : Int :=
  (f.eval block).toNat + f.signedOffset

/-- Two slices are destination-disjoint in `outW` bits iff their `dstMask`s have empty overlap. -/
@[inline] def sliceDisjoint (a b : FieldSlice) (outW : Nat) : Bool :=
  (a.dstMask outW &&& b.dstMask outW) == 0#outW

/-- All slices in `ss` fit within `outW` and have pairwise-disjoint destination bit masks. -/
def slicesDisjoint : List FieldSlice → Nat → Bool
  | [], _ => true
  | s :: rest, outW =>
    s.fitsOut outW &&
    ((s.dstMask outW &&& slicesMask rest outW) == 0#outW) &&
    slicesDisjoint rest outW

/-! ## Soundness proofs for disjoint `BitVec` recombination -/

/-- Every bit set by `s.evalByte b outW` lies inside `s.dstMask outW`. -/
theorem evalByte_subset_dstMask (s : FieldSlice) (b : UInt8) (outW : Nat) :
    (s.evalByte b outW &&& ~~~s.dstMask outW) = 0#outW := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldSlice.evalByte, FieldSlice.dstMask, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases hlt : i < s.dstShift
  · simp [hlt]
  · by_cases hw : i - s.dstShift < s.width <;> by_cases ho : i - s.dstShift < outW <;>
      simp [hlt, hw, ho]

/-- If `x` is contained in mask `m1`, `y` is contained in mask `m2`, and `m1 &&& m2 = 0`, then
`x` and `y` have no overlapping `1` bits (`x &&& y = 0`). -/
theorem masked_disjoint_and_zero {w : Nat} {x y m1 m2 : BitVec w}
    (hx : (x &&& ~~~m1) = 0#w) (hy : (y &&& ~~~m2) = 0#w)
    (hdisj : (m1 &&& m2) = 0#w) :
    (x &&& y) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hxi := congrArg (fun v => v.getLsbD i) hx
  have hyi := congrArg (fun v => v.getLsbD i) hy
  have hdi := congrArg (fun v => v.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.true_and] at hxi hyi hdi ⊢
  cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;> simp_all

/-- Disjoint bitvectors (`x &&& y = 0`) have zero carry at every bit, so `x ||| y = x + y`. -/
theorem disjoint_or_eq_add {w : Nat} {x y : BitVec w} (h : (x &&& y) = 0#w) :
    (x ||| y) = (x + y) := by
  have hzero : ∀ i < w, x.getLsbD i = false ∨ y.getLsbD i = false := by
    intro i hi
    have hi' := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hi'
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  have hcarry : ∀ i ≤ w, BitVec.carry i x y false = false := by
    intro i hi
    induction i with
    | zero => simp [BitVec.carry_zero]
    | succ j ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      unfold Bool.atLeastTwo
      rcases hzero j (by omega) with hx | hy
      · simp [hx]
      · simp [hy]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_add hi, hcarry i (by omega), Bool.bne_false]
  rcases hzero i hi with hx | hy
  · simp [hx]
  · simp [hy]

/-- `evalSlicesOr ss block outW` only sets bits inside `slicesMask ss outW`. -/
theorem evalSlicesOr_subset_mask (ss : List FieldSlice) (block : Array UInt8) (outW : Nat) :
    (evalSlicesOr ss block outW &&& ~~~slicesMask ss outW) = 0#outW := by
  induction ss with
  | nil => simp [evalSlicesOr, slicesMask]
  | cons s rest ih =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hs := congrArg (fun v => v.getLsbD i)
      (evalByte_subset_dstMask s (block.getD s.byteIdx 0) outW)
    have hr := congrArg (fun v => v.getLsbD i) ih
    change ((s.evalBlock block outW ||| evalSlicesOr rest block outW) &&&
      ~~~(s.dstMask outW ||| slicesMask rest outW)).getLsbD i = (0#outW).getLsbD i
    simp only [FieldSlice.evalBlock, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hs hr ⊢
    cases hm1 : (s.dstMask outW).getLsbD i <;> cases hm2 : (slicesMask rest outW).getLsbD i <;>
      simp_all

/-- Two slices with identical `byteIdx` and identical 256-entry `byteTable` produce identical
`BitVec outW` outputs on every multi-byte block. -/
theorem slice_eq_of_byteTable_eq {s1 s2 : FieldSlice} {outW : Nat}
    (hidx : s1.byteIdx = s2.byteIdx)
    (htab : s1.byteTable outW = s2.byteTable outW)
    (block : Array UInt8) :
    s1.evalBlock block outW = s2.evalBlock block outW := by
  let b := block.getD s1.byteIdx 0
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hget : (s1.byteTable outW)[b.toNat]? = (s2.byteTable outW)[b.toNat]? := by
    rw [htab]
  simp only [FieldSlice.byteTable, Array.getElem?_map, Array.getElem?_range, hb, ↓reduceIte,
    Option.map_some, Option.some.injEq] at hget
  have hof : UInt8.ofNat b.toNat = b := by
    cases b with
    | ofBitVec bv =>
      simp [UInt8.ofNat, UInt8.toNat]
  rw [hof] at hget
  unfold FieldSlice.evalBlock
  rw [← hidx]
  exact BitVec.eq_of_toNat_eq hget

/-- **Compositional multi-byte disjoint-OR recombination soundness**:
1. When `slicesDisjoint ss outW = true`, bitwise OR recombination equals carry-free addition
   (`evalSlicesOr ss block outW = evalSlicesAdd ss block outW`) on every multi-byte block, and all
   active bits stay inside `slicesMask ss outW`.
2. If two slice lists `ss1`, `ss2` have matching length and matching per-slice `(byteIdx, byteTable)`
   entries (each only 256 entries, avoiding `2^(8k)` blowup), then `evalSlicesOr ss1 block outW =
   evalSlicesOr ss2 block outW` for *every* multi-byte block. -/
theorem disjointSlices_recombine_sound {ss : List FieldSlice} {outW : Nat}
    (hdisj : slicesDisjoint ss outW = true) (block : Array UInt8) :
    evalSlicesOr ss block outW = evalSlicesAdd ss block outW ∧
    (evalSlicesOr ss block outW &&& ~~~slicesMask ss outW) = 0#outW := by
  refine ⟨?_, evalSlicesOr_subset_mask ss block outW⟩
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [slicesDisjoint, Bool.and_eq_true, beq_iff_eq] at hdisj
    obtain ⟨⟨_, hmask⟩, hrest⟩ := hdisj
    change s.evalBlock block outW ||| evalSlicesOr rest block outW =
      s.evalBlock block outW + evalSlicesAdd rest block outW
    rw [← ih hrest]
    exact disjoint_or_eq_add (masked_disjoint_and_zero
      (evalByte_subset_dstMask s (block.getD s.byteIdx 0) outW)
      (evalSlicesOr_subset_mask rest block outW)
      hmask)

/-- Per-slice matching predicate: two slice lists have the same length and matching
`(byteIdx, byteTable outW)` at every position (256-entry single-byte tables). -/
def slicesMatchTables (outW : Nat) : List FieldSlice → List FieldSlice → Prop
  | [], [] => True
  | a :: as, b :: bs =>
    a.byteIdx = b.byteIdx ∧ a.byteTable outW = b.byteTable outW ∧ slicesMatchTables outW as bs
  | _, _ => False

/-- Per-slice 256-entry table equivalence lifts compositionally to multi-byte `SplitField`
equivalence without enumerating `2^(8k)` joint byte assignments. -/
theorem splitSlices_compositional_eq {outW : Nat} :
    ∀ {ss1 ss2 : List FieldSlice},
      slicesMatchTables outW ss1 ss2 →
      ∀ block : Array UInt8, evalSlicesOr ss1 block outW = evalSlicesOr ss2 block outW
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | a :: as, b :: bs, ⟨hidx, htab, hrest⟩, block => by
    change a.evalBlock block outW ||| evalSlicesOr as block outW =
      b.evalBlock block outW ||| evalSlicesOr bs block outW
    rw [slice_eq_of_byteTable_eq hidx htab block, splitSlices_compositional_eq hrest block]

/-! ## Concrete GGML split-plane specifications (`Q3_K`, `Q5_K`, `Q6_K`, `IQ4_XS`) -/

/-- `Q3_K` 256-element super-block layout (`hmask` 32 bytes at `[0..32)`, `qs` 64 bytes at `[32..96)`):
each element `i ∈ [0, 256)` combines 2 low bits from `qs` at `dstShift = 0` and 1 high bit from
`hmask` at `dstShift = 2`, with signed offset `-4`. -/
def q3kSplit (elemIdx : Nat) : SplitField :=
  let group128 := elemIdx / 128
  let rem128 := elemIdx % 128
  let shiftIdx := rem128 / 32
  let lane32 := rem128 % 32
  let qsByte := 32 + group128 * 32 + lane32
  let qsLo := shiftIdx * 2
  let hmByte := lane32
  let hmBit := group128 * 4 + shiftIdx
  { name := s!"Q3_K[{elemIdx}]"
    outW := 3
    slices := [
      { byteIdx := qsByte, bitLo := qsLo, bitHi := qsLo + 2, dstShift := 0 },
      { byteIdx := hmByte, bitLo := hmBit, bitHi := hmBit + 1, dstShift := 2 }
    ]
    signedOffset := -4 }

/-- `Q5_K` 256-element super-block layout (`qh` 32 bytes at `[16..48)`, `qs` 128 bytes at `[48..176)`):
each element `i ∈ [0, 256)` combines 4 low bits from `qs` at `dstShift = 0` and 1 high bit from
`qh` at `dstShift = 4`, with signed offset `-16`. -/
def q5kSplit (elemIdx : Nat) : SplitField :=
  let chunk64 := elemIdx / 64
  let rem64 := elemIdx % 64
  let hiNib := rem64 / 32
  let lane32 := rem64 % 32
  let qsByte := 48 + chunk64 * 32 + lane32
  let qsLo := hiNib * 4
  let qhByte := 16 + lane32
  let qhBit := chunk64 * 2 + hiNib
  { name := s!"Q5_K[{elemIdx}]"
    outW := 5
    slices := [
      { byteIdx := qsByte, bitLo := qsLo, bitHi := qsLo + 4, dstShift := 0 },
      { byteIdx := qhByte, bitLo := qhBit, bitHi := qhBit + 1, dstShift := 4 }
    ]
    signedOffset := -16 }

/-- `Q6_K` 256-element super-block layout (`ql` 128 bytes at `[0..128)`, `qh` 64 bytes at `[128..192)`):
each element `i ∈ [0, 256)` combines 4 low bits from `ql` at `dstShift = 0` and 2 high bits from
`qh` at `dstShift = 4`, with signed offset `-32`. -/
def q6kSplit (elemIdx : Nat) : SplitField :=
  let half128 := elemIdx / 128
  let rem128 := elemIdx % 128
  let quad := rem128 / 32
  let lane32 := rem128 % 32
  let qlByte := half128 * 64 + (quad % 2) * 32 + lane32
  let qlLo := (quad / 2) * 4
  let qhByte := 128 + half128 * 32 + lane32
  let qhLo := quad * 2
  { name := s!"Q6_K[{elemIdx}]"
    outW := 6
    slices := [
      { byteIdx := qlByte, bitLo := qlLo, bitHi := qlLo + 4, dstShift := 0 },
      { byteIdx := qhByte, bitLo := qhLo, bitHi := qhLo + 2, dstShift := 4 }
    ]
    signedOffset := -32 }

/-- `IQ4_XS` 6-bit sub-block scale extraction for sub-block `sb ∈ [0, 8)`:
4 low bits from `scales_l` (`[4..8)`) at `dstShift = 0` + 2 high bits from `scales_h` (`[2..4)`)
at `dstShift = 4`, with signed offset `-32`. -/
def iq4xsScaleSplit (sb : Nat) : SplitField :=
  let slByte := 4 + sb / 2
  let slLo := (sb % 2) * 4
  let shByte := 2 + sb / 4
  let shLo := (sb % 4) * 2
  { name := s!"IQ4_XS_scale[{sb}]"
    outW := 6
    slices := [
      { byteIdx := slByte, bitLo := slLo, bitHi := slLo + 4, dstShift := 0 },
      { byteIdx := shByte, bitLo := shLo, bitHi := shLo + 2, dstShift := 4 }
    ]
    signedOffset := -32 }

private def checkTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => checkTree d base p && checkTree d (base + 2 ^ d) p

private theorem checkTree_spec : ∀ {d base : Nat} {p : Nat → Bool},
    checkTree d base p = true → ∀ k, base ≤ k → k < base + 2 ^ d → p k = true
  | 0, base, p, h, k, hlo, hhi => by
    have hk : k = base := by omega
    subst hk; exact h
  | d + 1, base, p, h, k, hlo, hhi => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : k < base + 2 ^ d
    · exact checkTree_spec h.1 k hlo hlt
    · have hhi' : k < (base + 2 ^ d) + 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
        omega
      exact checkTree_spec h.2 k (by omega) hhi'

/-- **All 256 `Q6_K` (4+2) element extractions are destination-disjoint in 6 bits.** -/
theorem q6k_split_disjoint :
    ∀ i : Fin 256, slicesDisjoint (q6kSplit i.val).slices 6 = true := by
  have hall : checkTree 8 0 (fun k => slicesDisjoint (q6kSplit k).slices 6) = true := by decide
  intro i
  exact checkTree_spec hall i.val (Nat.zero_le _) (by simp [i.isLt])

/-- **All 256 `Q5_K` (4+1) element extractions are destination-disjoint in 5 bits.** -/
theorem q5k_split_disjoint :
    ∀ i : Fin 256, slicesDisjoint (q5kSplit i.val).slices 5 = true := by
  have hall : checkTree 8 0 (fun k => slicesDisjoint (q5kSplit k).slices 5) = true := by decide
  intro i
  exact checkTree_spec hall i.val (Nat.zero_le _) (by simp [i.isLt])

/-- **All 256 `Q3_K` (2+1) element extractions are destination-disjoint in 3 bits.** -/
theorem q3k_split_disjoint :
    ∀ i : Fin 256, slicesDisjoint (q3kSplit i.val).slices 3 = true := by
  have hall : checkTree 8 0 (fun k => slicesDisjoint (q3kSplit k).slices 3) = true := by decide
  intro i
  exact checkTree_spec hall i.val (Nat.zero_le _) (by simp [i.isLt])

/-- **All 8 `IQ4_XS` (4+2) sub-block scale extractions are destination-disjoint in 6 bits.** -/
theorem iq4xs_scale_split_disjoint :
    ∀ sb : Fin 8, slicesDisjoint (iq4xsScaleSplit sb.val).slices 6 = true := by
  decide

/-! ## Base-3 ternary `TQ1_0` 5-trit unpacking table (243 canonical codes) -/

/-- Decode one canonical base-3 byte `b ∈ [0, 243)` into 5 ternary weights in `{-1, 0, +1}`. -/
def decodeTQ1_0Trits (b : Nat) : List Int :=
  let v := b % 243
  [ ((v % 3 : Nat) : Int) - 1,
    (((v / 3) % 3 : Nat) : Int) - 1,
    (((v / 9) % 3 : Nat) : Int) - 1,
    (((v / 27) % 3 : Nat) : Int) - 1,
    (((v / 81) % 3 : Nat) : Int) - 1 ]

/-- Encode 5 ternary weights in `{-1, 0, +1}` back into a canonical base-3 byte `0..242`. -/
def encodeTQ1_0Trits : List Int → Nat
  | [t0, t1, t2, t3, t4] =>
    (t0 + 1).toNat + 3 * (t1 + 1).toNat + 9 * (t2 + 1).toNat +
      27 * (t3 + 1).toNat + 81 * (t4 + 1).toNat
  | _ => 0

/-- 243-entry precomputed base-3 `TQ1_0` trit decode table. -/
def tq1_0TritTable : Array (List Int) :=
  (Array.range 243).map decodeTQ1_0Trits

/-- Every trit produced by `decodeTQ1_0Trits` lies strictly in `{-1, 0, +1}`. -/
theorem tq1_0_decode_range :
    ∀ b : Fin 243, ∀ t ∈ decodeTQ1_0Trits b.val, t = -1 ∨ t = 0 ∨ t = 1 := by
  intro b t ht
  simp only [decodeTQ1_0Trits, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every canonical `TQ1_0` byte `0..242` round-trips exactly through base-3 trit decode + encode. -/
theorem tq1_0_roundtrip :
    ∀ b : Fin 243, encodeTQ1_0Trits (decodeTQ1_0Trits b.val) = b.val := by
  have hall : checkTree 8 0 (fun k =>
      decide (k ≥ 243) || (encodeTQ1_0Trits (decodeTQ1_0Trits k) == k)) = true := by
    decide
  intro b
  have h := checkTree_spec hall b.val (Nat.zero_le _) (by have := b.isLt; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.resolve_left (by have := b.isLt; omega)

end AIRLean.Prove.BlockPack
