/-! Compositional multi-byte & split-plane bit-extraction oracle (`BlockPack`):
disjoint-OR recombination (`disjointSlices_recombine_sound`), GGML `Q3_K`/`Q5_K`/`Q6_K`/`IQ4_XS`
disjointness, and base-3 `TQ1_0` trit decode/encode round-trip. -/

namespace AIRLean.Prove.BlockPack

structure FieldSlice where
  byteIdx : Nat
  bitLo : Nat
  bitHi : Nat
  dstShift : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

@[inline] def FieldSlice.width (s : FieldSlice) : Nat := s.bitHi - s.bitLo
@[inline] def FieldSlice.validByte (s : FieldSlice) : Bool := s.bitLo < s.bitHi && s.bitHi ≤ 8
@[inline] def FieldSlice.fitsOut (s : FieldSlice) (outW : Nat) : Bool := s.validByte && s.dstShift + s.width ≤ outW
def FieldSlice.dstMask (s : FieldSlice) (outW : Nat) : BitVec outW := ((BitVec.allOnes s.width).setWidth outW) <<< s.dstShift
def FieldSlice.evalByte (s : FieldSlice) (b : UInt8) (outW : Nat) : BitVec outW :=
  (((BitVec.ofNat 8 b.toNat).extractLsb' s.bitLo s.width).setWidth outW) <<< s.dstShift
@[inline] def FieldSlice.evalBlock (s : FieldSlice) (block : Array UInt8) (outW : Nat) : BitVec outW :=
  s.evalByte (block.getD s.byteIdx 0) outW
def FieldSlice.byteTable (s : FieldSlice) (outW : Nat) : Array Nat :=
  (Array.range 256).map fun v => (s.evalByte (UInt8.ofNat v) outW).toNat

structure SplitField where
  name : String
  outW : Nat
  slices : List FieldSlice
  signedOffset : Int := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def evalSlicesOr (ss : List FieldSlice) (block : Array UInt8) (outW : Nat) : BitVec outW :=
  ss.foldr (fun s acc => s.evalBlock block outW ||| acc) 0#outW
def evalSlicesAdd (ss : List FieldSlice) (block : Array UInt8) (outW : Nat) : BitVec outW :=
  ss.foldr (fun s acc => s.evalBlock block outW + acc) 0#outW
def slicesMask (ss : List FieldSlice) (outW : Nat) : BitVec outW :=
  ss.foldr (fun s acc => s.dstMask outW ||| acc) 0#outW

@[inline] def SplitField.eval (f : SplitField) (block : Array UInt8) : BitVec f.outW := evalSlicesOr f.slices block f.outW
@[inline] def SplitField.evalSigned (f : SplitField) (block : Array UInt8) : Int := (f.eval block).toNat + f.signedOffset
@[inline] def sliceDisjoint (a b : FieldSlice) (outW : Nat) : Bool := (a.dstMask outW &&& b.dstMask outW) == 0#outW

def slicesDisjoint : List FieldSlice → Nat → Bool
  | [], _ => true
  | s :: rest, outW => s.fitsOut outW && ((s.dstMask outW &&& slicesMask rest outW) == 0#outW) && slicesDisjoint rest outW

theorem evalByte_subset_dstMask (s : FieldSlice) (b : UInt8) (outW : Nat) :
    (s.evalByte b outW &&& ~~~s.dstMask outW) = 0#outW := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [FieldSlice.evalByte, FieldSlice.dstMask, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases hlt : i < s.dstShift; · simp [hlt]
  · by_cases hw : i - s.dstShift < s.width <;> by_cases ho : i - s.dstShift < outW <;> simp [hlt, hw, ho]

theorem masked_disjoint_and_zero {w : Nat} {x y m1 m2 : BitVec w}
    (hx : (x &&& ~~~m1) = 0#w) (hy : (y &&& ~~~m2) = 0#w) (hdisj : (m1 &&& m2) = 0#w) : (x &&& y) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hxi := congrArg (·.getLsbD i) hx; have hyi := congrArg (·.getLsbD i) hy; have hdi := congrArg (·.getLsbD i) hdisj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hxi hyi hdi ⊢
  cases hm1 : m1.getLsbD i <;> cases hm2 : m2.getLsbD i <;> simp_all

theorem disjoint_or_eq_add {w : Nat} {x y : BitVec w} (h : (x &&& y) = 0#w) : (x ||| y) = (x + y) := by
  have hzero : ∀ i < w, x.getLsbD i = false ∨ y.getLsbD i = false := fun i _ => by
    have hi' := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hi'
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  have hcarry : ∀ i ≤ w, BitVec.carry i x y false = false := fun i hi => by
    induction i with
    | zero => simp [BitVec.carry_zero]
    | succ j ih => rw [BitVec.carry_succ, ih (by omega)]; unfold Bool.atLeastTwo; rcases hzero j (by omega) with hx | hy <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_add hi, hcarry i (by omega), Bool.bne_false]
  rcases hzero i hi with hx | hy <;> simp_all

theorem evalSlicesOr_subset_mask (ss : List FieldSlice) (block : Array UInt8) (outW : Nat) :
    (evalSlicesOr ss block outW &&& ~~~slicesMask ss outW) = 0#outW := by
  induction ss with
  | nil => simp [evalSlicesOr, slicesMask]
  | cons s rest ih =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hs := congrArg (·.getLsbD i) (evalByte_subset_dstMask s (block.getD s.byteIdx 0) outW)
    have hr := congrArg (·.getLsbD i) ih
    change ((s.evalBlock block outW ||| evalSlicesOr rest block outW) &&&
      ~~~(s.dstMask outW ||| slicesMask rest outW)).getLsbD i = (0#outW).getLsbD i
    simp only [FieldSlice.evalBlock, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hs hr ⊢
    cases hm1 : (s.dstMask outW).getLsbD i <;> cases hm2 : (slicesMask rest outW).getLsbD i <;> simp_all

theorem slice_eq_of_byteTable_eq {s1 s2 : FieldSlice} {outW : Nat}
    (hidx : s1.byteIdx = s2.byteIdx) (htab : s1.byteTable outW = s2.byteTable outW) (block : Array UInt8) :
    s1.evalBlock block outW = s2.evalBlock block outW := by
  let b := block.getD s1.byteIdx 0
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hget : (s1.byteTable outW)[b.toNat]? = (s2.byteTable outW)[b.toNat]? := by rw [htab]
  simp only [FieldSlice.byteTable, Array.getElem?_map, Array.getElem?_range, hb, ↓reduceIte,
    Option.map_some, Option.some.injEq] at hget
  have hof : UInt8.ofNat b.toNat = b := by cases b with | ofBitVec _ => simp [UInt8.ofNat, UInt8.toNat]
  rw [hof] at hget; unfold FieldSlice.evalBlock; rw [← hidx]; exact BitVec.eq_of_toNat_eq hget

theorem disjointSlices_recombine_sound {ss : List FieldSlice} {outW : Nat}
    (hdisj : slicesDisjoint ss outW = true) (block : Array UInt8) :
    evalSlicesOr ss block outW = evalSlicesAdd ss block outW ∧ (evalSlicesOr ss block outW &&& ~~~slicesMask ss outW) = 0#outW := by
  refine ⟨?_, evalSlicesOr_subset_mask ss block outW⟩
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [slicesDisjoint, Bool.and_eq_true, beq_iff_eq] at hdisj
    change s.evalBlock block outW ||| evalSlicesOr rest block outW = s.evalBlock block outW + evalSlicesAdd rest block outW
    rw [← ih hdisj.2]
    exact disjoint_or_eq_add (masked_disjoint_and_zero (evalByte_subset_dstMask s _ outW) (evalSlicesOr_subset_mask rest block outW) hdisj.1.2)

def slicesMatchTables (outW : Nat) : List FieldSlice → List FieldSlice → Prop
  | [], [] => True
  | a :: as, b :: bs => a.byteIdx = b.byteIdx ∧ a.byteTable outW = b.byteTable outW ∧ slicesMatchTables outW as bs
  | _, _ => False

theorem splitSlices_compositional_eq {outW : Nat} :
    ∀ {ss1 ss2 : List FieldSlice}, slicesMatchTables outW ss1 ss2 →
      ∀ block : Array UInt8, evalSlicesOr ss1 block outW = evalSlicesOr ss2 block outW
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => False.elim h
  | a :: as, b :: bs, ⟨hidx, htab, hrest⟩, block => by
    change a.evalBlock block outW ||| evalSlicesOr as block outW = b.evalBlock block outW ||| evalSlicesOr bs block outW
    rw [slice_eq_of_byteTable_eq hidx htab block, splitSlices_compositional_eq hrest block]

private def twoPlaneSplit (name : String) (b1 lo1 w1 b2 lo2 w2 : Nat) (signedOffset : Int) : SplitField :=
  { name, outW := w1 + w2
    slices := [{ byteIdx := b1, bitLo := lo1, bitHi := lo1 + w1, dstShift := 0 },
               { byteIdx := b2, bitLo := lo2, bitHi := lo2 + w2, dstShift := w1 }]
    signedOffset }

private theorem twoPlaneSplit_disjoint (name : String) (b1 lo1 w1 b2 lo2 w2 : Nat) (off : Int)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (h1 : lo1 + w1 ≤ 8) (h2 : lo2 + w2 ≤ 8) :
    slicesDisjoint (twoPlaneSplit name b1 lo1 w1 b2 lo2 w2 off).slices (w1 + w2) = true := by
  simp only [twoPlaneSplit, slicesDisjoint, slicesMask, List.foldr, FieldSlice.fitsOut,
    FieldSlice.validByte, FieldSlice.width, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_true]
  refine ⟨⟨⟨⟨by omega, by omega⟩, decide_eq_true_eq.mpr (by omega)⟩, ?_⟩,
    ⟨⟨by omega, by omega⟩, decide_eq_true_eq.mpr (by omega)⟩, ?_⟩
  all_goals (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [FieldSlice.dstMask, FieldSlice.width, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.or_false, Bool.and_false])
  by_cases hlt : i < w1 <;> simp [hlt, show lo1 + w1 - lo1 = w1 by omega]

def q3kSplit (elemIdx : Nat) : SplitField :=
  let g := elemIdx / 128; let r := elemIdx % 128; let sh := r / 32; let l := r % 32
  twoPlaneSplit s!"Q3_K[{elemIdx}]" (32 + g * 32 + l) (sh * 2) 2 l (g * 4 + sh) 1 (-4)

def q5kSplit (elemIdx : Nat) : SplitField :=
  let c := elemIdx / 64; let r := elemIdx % 64; let h := r / 32; let l := r % 32
  twoPlaneSplit s!"Q5_K[{elemIdx}]" (48 + c * 32 + l) (h * 4) 4 (16 + l) (c * 2 + h) 1 (-16)

def q6kSplit (elemIdx : Nat) : SplitField :=
  let h := elemIdx / 128; let r := elemIdx % 128; let q := r / 32; let l := r % 32
  twoPlaneSplit s!"Q6_K[{elemIdx}]" (h * 64 + (q % 2) * 32 + l) ((q / 2) * 4) 4 (128 + h * 32 + l) (q * 2) 2 (-32)

def iq4xsScaleSplit (sb : Nat) : SplitField :=
  twoPlaneSplit s!"IQ4_XS_scale[{sb}]" (4 + sb / 2) ((sb % 2) * 4) 4 (2 + sb / 4) ((sb % 4) * 2) 2 (-32)

theorem q6k_split_disjoint : ∀ i : Fin 256, slicesDisjoint (q6kSplit i.val).slices 6 = true := fun ⟨_, _⟩ =>
  twoPlaneSplit_disjoint _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem q5k_split_disjoint : ∀ i : Fin 256, slicesDisjoint (q5kSplit i.val).slices 5 = true := fun ⟨_, _⟩ =>
  twoPlaneSplit_disjoint _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem q3k_split_disjoint : ∀ i : Fin 256, slicesDisjoint (q3kSplit i.val).slices 3 = true := fun ⟨_, _⟩ =>
  twoPlaneSplit_disjoint _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem iq4xs_scale_split_disjoint : ∀ sb : Fin 8, slicesDisjoint (iq4xsScaleSplit sb.val).slices 6 = true := fun ⟨_, _⟩ =>
  twoPlaneSplit_disjoint _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

def decodeTQ1_0Trits (b : Nat) : List Int :=
  let v := b % 243
  [((v % 3 : Nat) : Int) - 1, (((v / 3) % 3 : Nat) : Int) - 1, (((v / 9) % 3 : Nat) : Int) - 1,
   (((v / 27) % 3 : Nat) : Int) - 1, (((v / 81) % 3 : Nat) : Int) - 1]

def encodeTQ1_0Trits : List Int → Nat
  | [t0, t1, t2, t3, t4] => (t0 + 1).toNat + 3 * (t1 + 1).toNat + 9 * (t2 + 1).toNat + 27 * (t3 + 1).toNat + 81 * (t4 + 1).toNat
  | _ => 0

theorem tq1_0_decode_range : ∀ b : Fin 243, ∀ t ∈ decodeTQ1_0Trits b.val, t = -1 ∨ t = 0 ∨ t = 1 := fun b t ht => by
  simp only [decodeTQ1_0Trits, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega

theorem tq1_0_roundtrip : ∀ b : Fin 243, encodeTQ1_0Trits (decodeTQ1_0Trits b.val) = b.val := fun ⟨_, _⟩ => by
  simp only [decodeTQ1_0Trits, encodeTQ1_0Trits, Int.sub_add_cancel, Int.toNat_natCast]; omega

end AIRLean.Prove.BlockPack
