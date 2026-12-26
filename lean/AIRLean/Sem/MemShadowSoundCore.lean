import AIRLean.Sem.ShadowSound
import AIRLean.Sem.CollSh
import AIRLean.Sem.Paged

/-!
# Soundness of memory shadows and collective shadows

Extends `Sem.ShadowSound` to byte-level memory shadows (`Shadow.MemSh`, `Shadow.Paged`),
typed load/store shadow trees (`Monitor.LTree`, `Monitor.leafFast`, `Monitor.loadSh`,
`Monitor.storeSh`), memory-writing calls (`Monitor.callWrites`), and SIMD-group collective
shadows (`CollSh.collShs`):

* **Byte-array operations**: `byteAt_fillBytes`, `byteAt_setBytes`, `scanBytes_spec`,
  `pagedScan_spec`, `pagedSet_spec` prove the optimized block/doubling/paged routines agree
  byte-for-byte with their bitwise specifications.
* **Memory shadows (`MemSh`)**: `memSh_store_byte`, `memSh_load_bitsExact`, `memSh_exactIn_iff`,
  `memSh_taint_inexact`, `memSh_store_load_bitsExact`.
* **Typed memory & call shadows**: `leafFast_eq_load`, `loadSh_bitsExact`, `storeSh_sound`,
  `callWrites_sound`.
* **SIMD-group collectives (`CollSh`)**: `collShs_reduce_bitsExact`, `collShs_scan_bitsExact`,
  `collShs_mma_bitsExact`.
-/

namespace AIRLean.Sem.Shadow

/-- Direct (non-paged, non-overlay) `MemSh` whose backing array size fits in `USize`. -/
def MemSh.Flat (m : MemSh) : Prop := m.pg = none ∧ m.ov = none ∧ m.st.size < USize.size

end AIRLean.Sem.Shadow

namespace AIRLean.Sem.Monitor

/-- Leaf `(o, n, int)` occurs in layout tree `lt`. -/
def LTree.HasLeaf : LTree → Nat → Nat → Bool → Prop
  | .leaf o' n' i', o, n, int => o = o' ∧ n = n' ∧ int = i'
  | .run o' m st sz i', o, n, int => ∃ k, k < m ∧ o = o' + k * st ∧ n = sz ∧ int = i'
  | .node xs, o, n, int => ∃ (k : Nat) (_ : k < xs.size), xs[k].HasLeaf o n int

/-- Byte offset `j` belongs to some leaf of layout tree `lt`. -/
def LTree.Covers (lt : LTree) (j : Nat) : Prop :=
  ∃ o n int, lt.HasLeaf o n int ∧ o ≤ j ∧ j < o + n

/-- Every allocation in `ms` is a direct flat store (`MemSh.Flat`). -/
def MemShs.AllFlat (ms : MemShs) : Prop :=
  ∀ id c sp, ms.get? id = some (c, sp) → c.Flat

end AIRLean.Sem.Monitor

namespace AIRLean.Sem.MemShadowSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.MonitorSound AIRLean.Sem.ShadowSound AIRLean.Sem.CollSh
open AIRLean.Sem.ProofUtil

/-! ## Byte-array primitives -/

theorem byteAt_eq (b : ByteArray) (i : Nat) :
    byteAt b i = if h : i < b.size then b.data[i] else 0 := by
  unfold byteAt; split <;> rfl

theorem byteAt_eq_get! (b : ByteArray) (i : Nat) : byteAt b i = b.get! i := by
  cases b with | mk a => rw [byteAt_eq, Paged.get!_mk]; simp only [ByteArray.size]; by_cases h : i < a.size <;> simp [h]

theorem byteAt_copySlice (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (destOff len j : Nat)
    (hd : destOff ≤ dest.size) (hs : srcOff + len ≤ src.size) :
    (src.copySlice srcOff dest destOff len false).size = max dest.size (destOff + len) ∧
    byteAt (src.copySlice srcOff dest destOff len false) j =
      if destOff ≤ j ∧ j < destOff + len then byteAt src (srcOff + (j - destOff))
      else byteAt dest j := by
  simp only [ByteArray.size] at hd hs
  have hsz : (src.copySlice srcOff dest destOff len false).size = max dest.size (destOff + len) := by
    simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract, Nat.sub_zero]; omega
  refine ⟨hsz, ?_⟩
  rw [byteAt_eq, byteAt_eq, byteAt_eq]
  by_cases hrange : destOff ≤ j ∧ j < destOff + len
  · have h1 : j < (src.copySlice srcOff dest destOff len false).size := by rw [hsz]; simp only [ByteArray.size]; omega
    have h2 : srcOff + (j - destOff) < src.size := by simp only [ByteArray.size]; omega
    simp only [hrange, and_self, ite_true, h1, h2, ↓reduceDIte]
    simp only [ByteArray.copySlice]
    rw [Array.getElem_append_left (by simp only [Array.size_append, Array.size_extract, Nat.sub_zero]; omega),
      Array.getElem_append_right (by simp only [Array.size_extract, Nat.sub_zero]; omega)]
    simp only [Array.size_extract, Nat.sub_zero, show min destOff dest.data.size = destOff by omega, Array.getElem_extract]
  · simp only [hrange, ite_false]
    by_cases hlo : j < destOff
    · have h1 : j < (src.copySlice srcOff dest destOff len false).size := by rw [hsz]; simp only [ByteArray.size]; omega
      have h2 : j < dest.size := by simp only [ByteArray.size]; omega
      simp only [h1, h2, ↓reduceDIte]
      simp only [ByteArray.copySlice]
      rw [Array.getElem_append_left (by simp only [Array.size_append, Array.size_extract, Nat.sub_zero]; omega),
        Array.getElem_append_left (by simp only [Array.size_extract, Nat.sub_zero]; omega)]
      simp [Array.getElem_extract]
    · by_cases hhi : j < dest.size
      · have h1 : j < (src.copySlice srcOff dest destOff len false).size := by rw [hsz]; simp only [ByteArray.size] at hhi ⊢; omega
        simp only [h1, hhi, ↓reduceDIte]
        simp only [ByteArray.copySlice]
        rw [Array.getElem_append_right (by simp only [Array.size_append, Array.size_extract, Nat.sub_zero]; omega)]
        simp only [Array.size_append, Array.size_extract, Nat.sub_zero, Array.getElem_extract]; congr 1; simp only [ByteArray.size] at hhi; omega
      · have h1 : ¬ j < (src.copySlice srcOff dest destOff len false).size := by rw [hsz]; simp only [ByteArray.size] at hhi ⊢; omega
        simp only [h1, hhi, ↓reduceDIte]

theorem byteAt_extract (a : ByteArray) (b e j : Nat) (hbe : b ≤ e) (he : e ≤ a.size) :
    (a.extract b e).size = e - b ∧
    byteAt (a.extract b e) j = if j < e - b then byteAt a (b + j) else 0 := by
  have hc := byteAt_copySlice a b ByteArray.empty 0 (e - b) j (by simp [ByteArray.size]) (by omega)
  change (a.copySlice b ByteArray.empty 0 (e - b) false).size = e - b ∧
    byteAt (a.copySlice b ByteArray.empty 0 (e - b) false) j = _
  have hempty : ByteArray.empty.size = 0 := rfl
  refine ⟨by rw [hc.1, hempty]; omega, ?_⟩
  rw [hc.2]; simp only [Nat.zero_le, Nat.zero_add, true_and, Nat.sub_zero]
  by_cases hj : j < e - b <;> simp [hj, byteAt_eq, hempty]

private theorem fillBytesGo_spec (v : UInt8) (n : Nat) (b : ByteArray)
    (hpos : 0 < b.size) (hle : b.size ≤ n)
    (hall : ∀ j, j < b.size → byteAt b j = v) :
    (fillBytesGo n b).size = n ∧
    ∀ j, byteAt (fillBytesGo n b) j = if j < n then v else 0 := by
  unfold fillBytesGo
  by_cases hlt : b.size < n
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hpos, hlt⟩)]
    have hcopy := byteAt_copySlice b 0 b b.size (min b.size (n - b.size))
    have hsz : (b.copySlice 0 b b.size (min b.size (n - b.size)) false).size = b.size + min b.size (n - b.size) := by
      have := (hcopy 0 (Nat.le_refl _) (by omega)).1; omega
    exact fillBytesGo_spec v n (b.copySlice 0 b b.size (min b.size (n - b.size)) false)
      (by rw [hsz]; omega) (by rw [hsz]; omega) fun j hj => by
      rw [(hcopy j (Nat.le_refl _) (by omega)).2]; split
      · exact hall (0 + (j - b.size)) (by rw [hsz] at hj; omega)
      · exact hall j (by omega)
  · rw [dite_eq_right_of_eq_false (eq_false (fun h => hlt h.2))]
    refine ⟨by omega, fun j => ?_⟩
    by_cases hj : j < n
    · simp only [hj, ite_true]; exact hall j (by omega)
    · simp only [hj, ite_false]; rw [byteAt_eq]; simp [show ¬ j < b.size by omega]
termination_by n - b.size
decreasing_by simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract] at hlt hpos ⊢; omega

private theorem fillBytes_spec (v : UInt8) (n : Nat) :
    (fillBytes v n).size = n ∧ ∀ i, byteAt (fillBytes v n) i = if i < n then v else 0 := by
  unfold fillBytes; split
  · next h0 => simp only [beq_iff_eq] at h0; subst h0; exact ⟨rfl, fun _ => by simp [byteAt_eq, ByteArray.size]⟩
  · next hne =>
    have hpos : 0 < n := by simp only [beq_iff_eq] at hne; omega
    exact fillBytesGo_spec v n (ByteArray.mk #[v]) (by simp [ByteArray.size]) (by simp [ByteArray.size]; omega)
      fun j hj => by simp only [ByteArray.size, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add] at hj
                     obtain rfl : j = 0 := by omega
                     rfl

theorem size_fillBytes (v : UInt8) (n : Nat) : (fillBytes v n).size = n := (fillBytes_spec v n).1

/-- Byte `i` of `fillBytes v n` is `v` inside `[0, n)` and `0` outside. -/
theorem byteAt_fillBytes (v : UInt8) (n i : Nat) :
    byteAt (fillBytes v n) i = if i < n then v else 0 := (fillBytes_spec v n).2 i

private theorem usize_succ_toNat {a b : USize} (h : a < b) : (a + 1).toNat = a.toNat + 1 := by
  have h1 : a.toNat < b.toNat := USize.lt_iff_toNat_lt.1 h
  have h2 : b.toNat < USize.size := USize.toNat_lt_size b
  have h3 : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [USize.toNat_add, USize.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ System.Platform.numBits)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem size_uset (st : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < st.size) :
    (st.uset i v h).size = st.size := by
  cases st; simp [ByteArray.uset, ByteArray.size]

private theorem byteAt_uset (st : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < st.size) (j : Nat) :
    byteAt (st.uset i v h) j = if i.toNat = j then v else byteAt st j := by
  cases st with
  | mk a =>
    rw [byteAt_eq, byteAt_eq]
    simp only [ByteArray.uset, ByteArray.size] at h ⊢
    by_cases e : i.toNat = j
    · subst e; simp [h, Array.getElem_set_self]
    · by_cases hj : j < a.size
      · simp [hj, e]
      · simp [hj, e]

private theorem setGo_spec (st : ByteArray) (i stop : USize) (keep set : UInt8)
    (hstop : stop.toNat ≤ st.size) :
    (setGo st i stop keep set).size = st.size ∧
    ∀ j, byteAt (setGo st i stop keep set) j =
      if i.toNat ≤ j ∧ j < stop.toNat then (byteAt st j &&& keep) ||| set else byteAt st j := by
  unfold setGo
  by_cases h : i < stop ∧ i.toNat < st.size
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hlt : i.toNat < stop.toNat := USize.lt_iff_toNat_lt.1 h.1
    have hsucc := usize_succ_toNat h.1
    have hnext := setGo_spec (st.uset i (((st.uget i h.2) &&& keep) ||| set) h.2)
      (i + 1) stop keep set (by rw [size_uset]; exact hstop)
    refine ⟨by rw [hnext.1, size_uset], fun j => ?_⟩
    rw [hnext.2 j, byteAt_uset, hsucc]
    by_cases e : i.toNat = j
    · subst e
      have h1 : ¬ (i.toNat + 1 ≤ i.toNat ∧ i.toNat < stop.toNat) := by omega
      have h2 : i.toNat ≤ i.toNat ∧ i.toNat < stop.toNat := ⟨Nat.le_refl _, hlt⟩
      have huget : st.uget i h.2 = byteAt st i.toNat := by rw [byteAt_eq]; simp [h.2]; rfl
      simp [h1, huget]; intro; omega
    · have hiff : (i.toNat + 1 ≤ j ∧ j < stop.toNat) ↔ (i.toNat ≤ j ∧ j < stop.toNat) := by omega
      simp only [hiff, e, ite_false]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hge : stop.toNat ≤ i.toNat := by
      cases Nat.lt_or_ge i.toNat stop.toNat with
      | inl hlt => exfalso; exact h ⟨USize.lt_iff_toNat_lt.2 hlt, by omega⟩
      | inr hge => exact hge
    refine ⟨rfl, fun j => ?_⟩
    have hn : ¬ (i.toNat ≤ j ∧ j < stop.toNat) := by omega
    simp [hn]
termination_by stop.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h.1
  have := usize_succ_toNat h.1
  omega

private theorem toUSize_toNat {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  simp [Nat.toUSize, Nat.mod_eq_of_lt (hsz ▸ h)]

private theorem byteArray_beq_eq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      have hd : (da == db) = true := h
      rw [beq_iff_eq] at hd
      subst hd; rfl

private theorem setBlocks_spec (st : ByteArray) (i stop : Nat) (keep set px : UInt8)
    (pat fill : ByteArray)
    (hi_le : i ≤ stop) (hstop : stop ≤ st.size) (hus : st.size < USize.size)
    (hpat : pat = fillBytes px 4096)
    (hfill : fill = fillBytes ((px &&& keep) ||| set) 4096) :
    (setBlocks st i stop keep set px pat fill).size = st.size ∧
    ∀ j, byteAt (setBlocks st i stop keep set px pat fill) j =
      if i ≤ j ∧ j < stop then (byteAt st j &&& keep) ||| set else byteAt st j := by
  unfold setBlocks
  split
  · next hblk =>
    have hstep : ∀ (px0 : UInt8) (pat0 fill0 : ByteArray),
        pat0 = fillBytes px0 4096 → fill0 = fillBytes ((px0 &&& keep) ||| set) 4096 →
        let st' := if st.extract i (i + 4096) == pat0 then fill0.copySlice 0 st i 4096 else
          setGo st i.toUSize (i + 4096).toUSize keep set
        (setBlocks st' (i + 4096) stop keep set px0 pat0 fill0).size = st.size ∧
        ∀ j, byteAt (setBlocks st' (i + 4096) stop keep set px0 pat0 fill0) j =
          if i ≤ j ∧ j < stop then (byteAt st j &&& keep) ||| set else byteAt st j := by
      intro px0 pat0 fill0 hpat0 hfill0
      have hblk_spec :
          let st' := if st.extract i (i + 4096) == pat0 then fill0.copySlice 0 st i 4096 else
            setGo st i.toUSize (i + 4096).toUSize keep set
          st'.size = st.size ∧ ∀ j, byteAt st' j =
            if i ≤ j ∧ j < i + 4096 then (byteAt st j &&& keep) ||| set else byteAt st j := by
        dsimp only
        by_cases heq : (st.extract i (i + 4096) == pat0) = true
        · simp only [heq, ite_true]
          have hce := byteAt_copySlice fill0 0 st i 4096
          have hfsz : fill0.size = 4096 := by rw [hfill0, size_fillBytes]
          refine ⟨by change (fill0.copySlice 0 st i 4096 false).size = st.size
                     have := (hce 0 (by omega) (by rw [hfsz]; omega)).1; omega, fun j => ?_⟩
          change byteAt (fill0.copySlice 0 st i 4096 false) j = _
          rw [(hce j (by omega) (by rw [hfsz]; omega)).2]
          by_cases hr : i ≤ j ∧ j < i + 4096
          · simp only [hr, and_self, ite_true]
            rw [hfill0, byteAt_fillBytes, ite_eq_left_of_eq_true _ _ (eq_true (by omega : 0 + (j - i) < 4096))]
            have hxj : byteAt st j = px0 := by
              have he := (byteAt_extract st i (i + 4096) (j - i) (by omega) (by omega)).2
              rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : j - i < i + 4096 - i)),
                show i + (j - i) = j by omega] at he
              rw [← he, byteArray_beq_eq heq, hpat0, byteAt_fillBytes,
                ite_eq_left_of_eq_true _ _ (eq_true (by omega : j - i < 4096))]
            rw [hxj]
          · simp [hr]
        · simp only [heq, Bool.false_eq_true, ite_false]
          have hsg := setGo_spec st i.toUSize (i + 4096).toUSize keep set (by rw [toUSize_toNat (by omega)]; omega)
          rwa [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
      have hrec := setBlocks_spec _ (i + 4096) stop keep set px0 pat0 fill0
        (by omega) (by rw [hblk_spec.1]; omega) (by rw [hblk_spec.1]; exact hus) hpat0 hfill0
      refine ⟨by rw [hrec.1, hblk_spec.1], fun j => ?_⟩
      rw [hrec.2 j, hblk_spec.2 j]
      by_cases h1 : i + 4096 ≤ j ∧ j < stop
      · simp [h1, show ¬ j < i + 4096 by omega, show i ≤ j ∧ j < stop by omega]
      · by_cases h2 : i ≤ j ∧ j < i + 4096
        · simp [show ¬ i + 4096 ≤ j by omega, h2, show i ≤ j ∧ j < stop by omega]
        · simp [h1, h2, show ¬ (i ≤ j ∧ j < stop) by omega]
    cases hx : (byteAt st i == px)
    · simp only [hx, Bool.false_eq_true, ite_false]; exact hstep (byteAt st i) _ _ rfl rfl
    · simp only [hx, ite_true]; exact hstep px pat fill hpat hfill
  · next hlt =>
    have hsg := setGo_spec st i.toUSize stop.toUSize keep set (by rw [toUSize_toNat (by omega)]; omega)
    rwa [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
termination_by stop - i
decreasing_by omega

private theorem setBytes_spec (st : ByteArray) (lo hi : Nat) (keep set : UInt8)
    (hus : st.size < USize.size) :
    (setBytes st lo hi keep set).size = st.size ∧
    ∀ j, byteAt (setBytes st lo hi keep set) j =
      if lo ≤ j ∧ j < min hi st.size then (byteAt st j &&& keep) ||| set else byteAt st j := by
  unfold setBytes; dsimp only; split
  · next hlt =>
    split
    · have hsg := setGo_spec st lo.toUSize (min hi st.size).toUSize keep set (by rw [toUSize_toNat (by omega)]; omega)
      rwa [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
    · exact setBlocks_spec st lo (min hi st.size) keep set (byteAt st lo)
        (fillBytes (byteAt st lo) 4096) (fillBytes ((byteAt st lo &&& keep) ||| set) 4096)
        (by omega) (Nat.min_le_right _ _) hus rfl rfl
  · next hge => exact ⟨rfl, fun j => by simp [show ¬ (lo ≤ j ∧ j < min hi st.size) by omega]⟩

theorem size_setBytes (st : ByteArray) (lo hi : Nat) (keep set : UInt8)
    (hus : st.size < USize.size) : (setBytes st lo hi keep set).size = st.size :=
  (setBytes_spec st lo hi keep set hus).1

/-- `setBytes` updates exactly the bytes in `[lo, min hi st.size)` by `(b &&& keep) ||| set`. -/
theorem byteAt_setBytes (st : ByteArray) (lo hi : Nat) (keep set : UInt8) (j : Nat)
    (hus : st.size < USize.size) :
    byteAt (setBytes st lo hi keep set) j =
      if lo ≤ j ∧ j < min hi st.size then (byteAt st j &&& keep) ||| set else byteAt st j :=
  (setBytes_spec st lo hi keep set hus).2 j

private theorem forall_lt8 {P : Nat → Prop} (h : ∀ i : Fin 8, P i.val) (k : Nat) (hk : k < 8) : P k :=
  h ⟨k, hk⟩

private theorem bit_lt8_ff (k : Nat) (hk : k < 8) : (255#32).getLsbD k = true :=
  forall_lt8 (P := fun k => (255#32).getLsbD k = true) (by decide) k hk

private theorem bit_ge8_ff (k : Nat) (hk : k < 8) : (255#32).getLsbD (8 + k) = false :=
  forall_lt8 (P := fun k => (255#32).getLsbD (8 + k) = false) (by decide) k hk

private theorem scanStep_low (acc : UInt32) (x : UInt8) :
    ((acc ||| x.toUInt32) &&& ((0xFF : UInt32) ||| (x.toUInt32 <<< 8))).toUInt8 = acc.toUInt8 ||| x := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt8.toBitVec_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl, bit_lt8_ff k hk]
  simp [hk, show k < 32 by omega]

private theorem scanStep_high (acc : UInt32) (x : UInt8) :
    (((acc ||| x.toUInt32) &&& ((0xFF : UInt32) ||| (x.toUInt32 <<< 8))) >>> 8).toUInt8 =
      (acc >>> 8).toUInt8 &&& x := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt8.toBitVec_and,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl,
    show (8 : UInt32).toBitVec % 32 = (8#32 : BitVec 32) from rfl,
    show ∀ y : BitVec 32, y >>> (8#32 : BitVec 32) = y >>> 8 from fun _ => rfl,
    show ∀ y : BitVec 32, y <<< (8#32 : BitVec 32) = y <<< 8 from fun _ => rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, bit_ge8_ff k hk]
  simp [hk, show ¬ (8 + k < 8) by omega, show k < 32 by omega, show 8 + k < 32 by omega, show 8 + k - 8 = k by omega]

private theorem scanGo_step_iff {P : UInt8 → Prop} {st : ByteArray} {i stop : Nat}
    (hlt : i < stop) {a : UInt8} :
    ((P a ∧ P (byteAt st i)) ∧ ∀ j, i + 1 ≤ j → j < stop → P (byteAt st j)) ↔
      P a ∧ ∀ j, i ≤ j → j < stop → P (byteAt st j) :=
  ⟨fun ⟨⟨ha, hi⟩, hrest⟩ => ⟨ha, fun j hj1 hj2 => if e : j = i then e ▸ hi else hrest j (by omega) hj2⟩,
   fun ⟨ha, hall⟩ => ⟨⟨ha, hall i (Nat.le_refl _) hlt⟩, fun j hj1 hj2 => hall j (by omega) hj2⟩⟩

private theorem scanGo_spec (st : ByteArray) (i stop : USize) (acc : UInt32)
    (hstop : stop.toNat ≤ st.size) :
    (∀ m : UInt8, ((scanGo st i stop acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ j, i.toNat ≤ j → j < stop.toNat → (byteAt st j &&& m = 0)) ∧
    (∀ m : UInt8, (((scanGo st i stop acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, i.toNat ≤ j → j < stop.toNat → (byteAt st j &&& m = m)) := by
  unfold scanGo
  by_cases h : i < stop ∧ i.toNat < st.size
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hlt : i.toNat < stop.toNat := USize.lt_iff_toNat_lt.1 h.1
    have hsucc := usize_succ_toNat h.1
    have hx : st.uget i h.2 = byteAt st i.toNat := by rw [byteAt_eq]; simp [h.2]; rfl
    have hnext := scanGo_spec st (i + 1) stop
      ((acc ||| (st.uget i h.2).toUInt32) &&& ((0xFF : UInt32) ||| ((st.uget i h.2).toUInt32 <<< 8))) hstop
    exact ⟨fun m => by rw [hnext.1 m, scanStep_low, hx, u8_or_and_eq_zero, hsucc]; exact scanGo_step_iff (P := (· &&& m = 0)) hlt,
      fun m => by rw [hnext.2 m, scanStep_high, hx, u8_and_eq_self_iff, hsucc]; exact scanGo_step_iff (P := (· &&& m = m)) hlt⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hge : stop.toNat ≤ i.toNat := by
      cases Nat.lt_or_ge i.toNat stop.toNat with
      | inl hlt => exact absurd ⟨USize.lt_iff_toNat_lt.2 hlt, by omega⟩ h
      | inr hge => exact hge
    exact ⟨fun _ => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩,
           fun _ => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩⟩
termination_by stop.toNat - i.toNat
decreasing_by have := USize.lt_iff_toNat_lt.1 h.1; have := usize_succ_toNat h.1; omega

theorem and_ff_low (acc : UInt32) : (acc &&& 0xFF).toUInt8 = acc.toUInt8 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl, bit_lt8_ff k hk]; simp [hk]

theorem and_ff_high (acc : UInt32) : ((acc &&& 0xFF) >>> 8).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and,
    UInt8.toBitVec_zero, BitVec.getLsbD_zero,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl,
    show (8 : UInt32).toBitVec % 32 = (8#32 : BitVec 32) from rfl,
    show ∀ y : BitVec 32, y >>> (8#32 : BitVec 32) = y >>> 8 from fun _ => rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, bit_ge8_ff k hk]; simp [hk]

private theorem u8_zero_and_eq_self {m : UInt8} (h : (0 : UInt8) &&& m = m) : m = 0 := by
  simpa using h.symm

/-- Dual bitwise OR-zero / AND-self range-scan specification shared by flat (`scanBytes`),
paged (`pagedScan`), and overlay (`ovScan`) byte stores. -/
def ScanSpec (res acc : UInt32) (lo hi : Nat) (byte : Nat → UInt8) : Prop :=
  (∀ m : UInt8, (res.toUInt8 &&& m = 0) ↔
    (acc.toUInt8 &&& m = 0) ∧ ∀ j, lo ≤ j → j < hi → (byte j &&& m = 0)) ∧
  (∀ m : UInt8, ((res >>> 8).toUInt8 &&& m = m) ↔
    ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, lo ≤ j → j < hi → (byte j &&& m = m))

theorem scanSpec_empty {acc : UInt32} {lo hi : Nat} {byte : Nat → UInt8} (hle : ¬ lo < hi) :
    ScanSpec acc acc lo hi byte :=
  ⟨fun _ => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩,
   fun _ => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩⟩

theorem scanSpec_extend_past_size {res acc : UInt32} {lo hi sz : Nat} {byte : Nat → UInt8}
    (hlt : lo < hi) (hhi : ¬ hi ≤ sz)
    (hzero : ∀ j, sz ≤ j → byte j = 0)
    (hres : ScanSpec res (acc &&& 0xFF) lo (min hi sz) byte) :
    ScanSpec res acc lo hi byte := by
  refine ⟨fun m => (hres.1 m).trans ?_, fun m => (hres.2 m).trans ?_⟩
  · rw [and_ff_low]
    exact ⟨fun ⟨ha, hrest⟩ => ⟨ha, fun j hj1 hj2 => by
        by_cases hjs : j < sz
        · exact hrest j hj1 (by omega)
        · rw [hzero j (by omega)]; simp⟩,
      fun ⟨ha, hall⟩ => ⟨ha, fun j hj1 hj2 => hall j hj1 (by omega)⟩⟩
  · rw [and_ff_high]
    exact ⟨fun ⟨hm0, _⟩ => by obtain rfl := u8_zero_and_eq_self hm0; exact ⟨by simp, fun _ _ _ => by simp⟩,
      fun ⟨_, hall⟩ => by
        have h0 := hall (max lo sz) (Nat.le_max_left _ _) (by omega)
        rw [hzero (max lo sz) (Nat.le_max_right _ _)] at h0
        obtain rfl := u8_zero_and_eq_self h0; exact ⟨by simp, fun _ _ _ => by simp⟩⟩

/-- Bitwise specification of `scanBytes`: low byte accumulates OR over `[lo, hi)`, high byte
accumulates AND over `[lo, hi)` (with 0 past `st.size`). -/
theorem scanBytes_spec (st : ByteArray) (lo hi : Nat) (acc : UInt32)
    (hus : st.size < USize.size) :
    (∀ m : UInt8, ((scanBytes st lo hi acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ j, lo ≤ j → j < hi → (byteAt st j &&& m = 0)) ∧
    (∀ m : UInt8, (((scanBytes st lo hi acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, lo ≤ j → j < hi → (byteAt st j &&& m = m)) := by
  unfold scanBytes
  by_cases hlt : lo < hi
  · simp only [hlt, ite_true]
    by_cases hhi : hi ≤ st.size
    · simp only [hhi, ite_true, show lo < st.size by omega, show min hi st.size = hi by omega]
      have hsg := scanGo_spec st lo.toUSize hi.toUSize acc (by rw [toUSize_toNat (by omega)]; exact hhi)
      rwa [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
    · simp only [hhi, ite_false]
      have hmin : min hi st.size = st.size := by omega
      have hz : ∀ j, st.size ≤ j → byteAt st j = 0 := fun j hj => by rw [byteAt_eq]; simp [show ¬ j < st.size by omega]
      apply scanSpec_extend_past_size hlt hhi hz
      by_cases hlo : lo < st.size
      · simp only [hlo, ite_true, hmin]
        have hsg := scanGo_spec st lo.toUSize st.size.toUSize (acc &&& 0xFF)
          (by rw [toUSize_toNat hus]; exact Nat.le_refl _)
        rwa [toUSize_toNat (by omega), toUSize_toNat hus] at hsg
      · simp only [hlo, ite_false]
        exact scanSpec_empty (by omega)
  · simp only [hlt, ite_false]
    exact scanSpec_empty hlt

/-! ## Paged byte-store scan and set -/

private theorem foldl_pagedScan_pred (p : Paged) (segs : List (Nat × Nat × Nat)) (acc : UInt32)
    (proj : UInt32 → UInt8) (P : UInt8 → Prop)
    (hstep : ∀ k a b acc0,
      P (proj (scanBytes (p.cur k) a b acc0)) ↔ P (proj acc0) ∧ ∀ o, a ≤ o → o < b → P (byteAt (p.cur k) o)) :
    P (proj (segs.foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc) acc)) ↔
      P (proj acc) ∧ ∀ k a b, (k, a, b) ∈ segs → ∀ o, a ≤ o → o < b → P (byteAt (p.cur k) o) := by
  induction segs generalizing acc with
  | nil => exact ⟨fun h => ⟨h, fun _ _ _ hm => nomatch hm⟩, fun h => h.1⟩
  | cons s rest ih =>
    obtain ⟨k0, a0, b0⟩ := s
    simp only [List.foldl_cons, ih, hstep]
    exact ⟨fun ⟨⟨ha, h0⟩, hrest⟩ => ⟨ha, fun k a b hm o ho1 ho2 => by
        rcases List.mem_cons.1 hm with he | hm
        · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact h0 o ho1 ho2
        · exact hrest k a b hm o ho1 ho2⟩,
      fun ⟨ha, hall⟩ => ⟨⟨ha, hall k0 a0 b0 List.mem_cons_self⟩,
        fun k a b hm => hall k a b (List.mem_cons_of_mem _ hm)⟩⟩

private theorem foldl_pagedScan_spec (p : Paged) (segs : List (Nat × Nat × Nat)) (acc : UInt32)
    (hp : p.page < USize.size) :
    (∀ m : UInt8, ((segs.foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc) acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ k a b, (k, a, b) ∈ segs → ∀ o, a ≤ o → o < b → (byteAt (p.cur k) o &&& m = 0)) ∧
    (∀ m : UInt8, (((segs.foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc) acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ k a b, (k, a, b) ∈ segs → ∀ o, a ≤ o → o < b → (byteAt (p.cur k) o &&& m = m)) :=
  ⟨fun m => foldl_pagedScan_pred p segs acc UInt32.toUInt8 (· &&& m = 0)
      (fun k a b acc0 => (scanBytes_spec (p.cur k) a b acc0 (by rw [Paged.cur_size]; omega)).1 m),
   fun m => foldl_pagedScan_pred p segs acc (fun x => (x >>> 8).toUInt8) (· &&& m = m)
      (fun k a b acc0 => (scanBytes_spec (p.cur k) a b acc0 (by rw [Paged.cur_size]; omega)).2 m)⟩

/-- Bitwise specification of `pagedScan` over a well-formed `Paged` store. -/
theorem pagedScan_spec (p : Paged) (lo hi : Nat) (acc : UInt32)
    (hwf : p.WF) (hp : p.page < USize.size) :
    (∀ m : UInt8, ((pagedScan p lo hi acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ j, lo ≤ j → j < hi → (p.get j &&& m = 0)) ∧
    (∀ m : UInt8, (((pagedScan p lo hi acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, lo ≤ j → j < hi → (p.get j &&& m = m)) := by
  unfold pagedScan
  by_cases hlt : lo < hi
  · simp only [hlt, ite_true]
    have hfold := foldl_pagedScan_spec p (Paged.segs p.page lo (min hi p.size))
      (if hi ≤ p.size then acc else acc &&& 0xFF) hp
    have hbyte_cur : ∀ (k a b o : Nat), (k, a, b) ∈ Paged.segs p.page lo (min hi p.size) →
        a ≤ o → o < b → byteAt (p.cur k) o = p.get (k * p.page + o) := by
      intro k a b o hm ho1 ho2
      have hseg := Paged.mem_segs p.page lo (min hi p.size) k a b hm
      have hdiv : (k * p.page + o) / p.page = k := by
        rw [Nat.mul_comm, Nat.mul_add_div hwf.1, Nat.div_eq_of_lt (by omega)]; omega
      have hmod : (k * p.page + o) % p.page = o := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [Paged.get, ite_eq_left (by omega : k * p.page + o < p.size), hdiv, hmod, byteAt_eq_get!]
    have hsegs_iff : ∀ (P : UInt8 → Prop),
        (∀ k a b, (k, a, b) ∈ Paged.segs p.page lo (min hi p.size) → ∀ o, a ≤ o → o < b → P (byteAt (p.cur k) o)) ↔
        (∀ j, lo ≤ j → j < min hi p.size → P (p.get j)) := fun P =>
      ⟨fun hsegs j hj1 hj2 => by
        obtain ⟨a, b, hm, ha', hb'⟩ := Paged.segs_covers p.page lo (min hi p.size) j hwf.1 hj1 hj2
        have h1 := hsegs (j / p.page) a b hm (j % p.page) ha' hb'
        rw [hbyte_cur _ _ _ _ hm ha' hb', show j / p.page * p.page + j % p.page = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j p.page] at h1
        exact h1,
      fun hall k a b hm o ho1 ho2 => by
        have hseg := Paged.mem_segs p.page lo (min hi p.size) k a b hm
        rw [hbyte_cur k a b o hm ho1 ho2]; exact hall (k * p.page + o) (by omega) (by omega)⟩
    have hfold_min : ScanSpec
        ((Paged.segs p.page lo (min hi p.size)).foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc)
          (if hi ≤ p.size then acc else acc &&& 0xFF))
        (if hi ≤ p.size then acc else acc &&& 0xFF) lo (min hi p.size) p.get :=
      ⟨fun m => (hfold.1 m).trans (by rw [hsegs_iff (· &&& m = 0)]),
       fun m => (hfold.2 m).trans (by rw [hsegs_iff (· &&& m = m)])⟩
    by_cases hhi : hi ≤ p.size
    · simp only [hhi, ite_true, show min hi p.size = hi by omega] at hfold_min ⊢
      exact hfold_min
    · simp only [hhi, ite_false] at hfold_min ⊢
      exact scanSpec_extend_past_size hlt hhi (fun j hj => by simp [Paged.get, show ¬ j < p.size by omega]) hfold_min
  · simp only [hlt, ite_false]
    exact scanSpec_empty hlt

private theorem segs_nodup_aux (page hi : Nat) (hp : 0 < page) :
    ∀ n lo, hi - lo ≤ n →
      ((Paged.segs page lo hi).map Prod.fst).Nodup ∧
      ∀ k a b, (k, a, b) ∈ Paged.segs page lo hi → lo / page ≤ k := by
  intro n
  induction n with
  | zero =>
    intro lo hn
    rw [Paged.segs]
    split
    · omega
    · exact ⟨List.nodup_nil, fun _ _ _ hm => nomatch hm⟩
  | succ n ih =>
    intro lo hn
    rw [Paged.segs]
    split
    · next h =>
      have hnext := Paged.lt_next lo page h.2
      have hrec := ih (min hi (lo / page * page + page)) (by omega)
      simp only [List.map_cons, List.nodup_cons]
      have hgt : ∀ k a b, (k, a, b) ∈ Paged.segs page (min hi (lo / page * page + page)) hi →
          lo / page < k := by
        intro k a b hm
        have h1 := hrec.2 k a b hm
        by_cases hmin : hi ≤ lo / page * page + page
        · have hseg := Paged.mem_segs page (min hi (lo / page * page + page)) hi k a b hm
          omega
        · have heq : min hi (lo / page * page + page) = (lo / page + 1) * page := by
            rw [Nat.succ_mul]; omega
          rw [heq, Nat.mul_div_cancel _ hp] at h1; omega
      have hnotmem : lo / page ∉ (Paged.segs page (min hi (lo / page * page + page)) hi).map Prod.fst := by
        intro hm
        obtain ⟨⟨k, a, b⟩, hmem, heq⟩ := List.mem_map.1 hm
        have := hgt k a b hmem; dsimp only at heq; omega
      refine ⟨⟨hnotmem, hrec.1⟩, fun k a b hm => ?_⟩
      rcases List.mem_cons.1 hm with he | hm
      · injection he with hk _; subst hk; exact Nat.le_refl _
      · have := hgt k a b hm; omega
    · exact ⟨List.nodup_nil, fun _ _ _ hm => nomatch hm⟩

private theorem touch_wf (p : Paged) (hwf : p.WF) (k : Nat) :
    (p.touch k).WF ∧ (p.touch k).size = p.size ∧ (p.touch k).page = p.page := by
  unfold Paged.touch
  split
  · exact ⟨Paged.modify_wf _ _ _ hwf, (Paged.modify_size _ _ _).1, (Paged.modify_size _ _ _).2.1⟩
  · exact ⟨hwf, rfl, rfl⟩

private theorem touchRange_spec (p : Paged) (lo hi : Nat) (hwf : p.WF) :
    (p.touchRange lo hi).WF ∧ (p.touchRange lo hi).size = p.size ∧
    (p.touchRange lo hi).page = p.page ∧ ∀ j, (p.touchRange lo hi).get j = p.get j := by
  unfold Paged.touchRange
  dsimp only
  split
  · exact ⟨hwf, rfl, rfl, fun _ => rfl⟩
  · suffices ∀ (ks : List Nat) (q : Paged), q.WF →
        (ks.foldl Paged.touch q).WF ∧ (ks.foldl Paged.touch q).size = q.size ∧
        (ks.foldl Paged.touch q).page = q.page ∧ ∀ j, (ks.foldl Paged.touch q).get j = q.get j by
      exact this _ p hwf
    intro ks
    induction ks with
    | nil => intro q hq; exact ⟨hq, rfl, rfl, fun _ => rfl⟩
    | cons k ks ih =>
      intro q hq
      obtain ⟨hwf1, hs1, hp1⟩ := touch_wf q hq k
      obtain ⟨hwf2, hs2, hp2, hget2⟩ := ih (q.touch k) hwf1
      exact ⟨hwf2, hs2.trans hs1, hp2.trans hp1, fun j => by
        simp only [List.foldl_cons]; rw [hget2, Paged.get_touch]⟩

private theorem foldl_pagedSet_spec (segs : List (Nat × Nat × Nat)) (keep set : UInt8) :
    ∀ (p : Paged), p.WF → p.page < USize.size →
      (segs.map Prod.fst).Nodup →
      (∀ k a b, (k, a, b) ∈ segs → k < p.pages.size ∧ a < b ∧ b ≤ min p.page (p.size - k * p.page)) →
      let p' := segs.foldl (fun p (k, a, b) => p.modify k (setBytes · a b keep set)) p
      p'.WF ∧ p'.size = p.size ∧ p'.page = p.page ∧
      ∀ j, p'.get j =
        if segs.any (fun (k, a, b) => k == j / p.page && decide (a ≤ j % p.page) && decide (j % p.page < b) && decide (j < p.size))
        then (p.get j &&& keep) ||| set else p.get j := by
  induction segs with
  | nil =>
    intro p hwf _ _ _
    refine ⟨hwf, rfl, rfl, fun j => by simp⟩
  | cons s rest ih =>
    intro p hwf hp hnd hbd
    obtain ⟨k0, a0, b0⟩ := s
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hni, hnd'⟩ := hnd
    obtain ⟨hk0, ha0b0, hb0⟩ := hbd k0 a0 b0 List.mem_cons_self
    let p1 := p.modify k0 (setBytes · a0 b0 keep set)
    have hp1_wf : p1.WF := Paged.modify_wf p k0 _ hwf
    obtain ⟨hp1_sz, hp1_pg, hp1_psz⟩ := Paged.modify_size p k0 (setBytes · a0 b0 keep set)
    have hbd' : ∀ k a b, (k, a, b) ∈ rest →
        k < p1.pages.size ∧ a < b ∧ b ≤ min p1.page (p1.size - k * p1.page) := by
      intro k a b hm; rw [hp1_psz, hp1_pg, hp1_sz]
      exact hbd k a b (List.mem_cons_of_mem _ hm)
    have hrec := ih p1 hp1_wf (hp1_pg ▸ hp) hnd' hbd'
    dsimp only at hrec ⊢
    simp only [List.foldl_cons, List.any_cons]
    refine ⟨hrec.1, hrec.2.1.trans hp1_sz, hrec.2.2.1.trans hp1_pg, fun j => ?_⟩
    rw [hrec.2.2.2 j, hp1_pg, hp1_sz]
    have hp1_get : p1.get j =
        if (k0 == j / p.page && decide (a0 ≤ j % p.page) && decide (j % p.page < b0) && decide (j < p.size)) = true
        then (p.get j &&& keep) ||| set else p.get j := by
      unfold Paged.get
      rw [hp1_sz, hp1_pg, Paged.modify_cur p k0 (j / p.page) _ hk0]
      by_cases hjs : j < p.size
      · simp only [hjs, decide_true, Bool.and_true, ite_true]
        by_cases hk : j / p.page = k0
        · simp only [hk, beq_self_eq_true, Bool.true_and, ite_true]
          have hmod_lt : j % p.page < min p.page (p.size - k0 * p.page) := by
            rw [← hk]; exact Paged.mod_lt_len p hwf j hjs
          rw [Paged.fit_get _ _ _ hmod_lt, ← byteAt_eq_get!,
            byteAt_setBytes _ _ _ _ _ _ (by rw [Paged.cur_size]; omega), Paged.cur_size]
          have hmin : min b0 (min p.page (p.size - k0 * p.page)) = b0 := by omega
          rw [hmin, byteAt_eq_get!]
          by_cases hr : a0 ≤ j % p.page ∧ j % p.page < b0
          · simp [hr.1, hr.2]
          · simp only [hr, ite_false]
            have hf : (decide (a0 ≤ j % p.page) && decide (j % p.page < b0)) = false := by
              by_cases h1 : a0 ≤ j % p.page <;> by_cases h2 : j % p.page < b0 <;> simp_all
            simp [hf]
        · have hne : (k0 == j / p.page) = false := beq_false_of_ne (Ne.symm hk)
          simp [hk, hne]
      · simp [hjs]
    by_cases hrest : rest.any (fun (k, a, b) => k == j / p.page && decide (a ≤ j % p.page) && decide (j % p.page < b) && decide (j < p.size)) = true
    · simp only [hrest, ite_true, Bool.or_true]
      rw [List.any_eq_true] at hrest
      obtain ⟨⟨k', a', b'⟩, hm, hcond⟩ := hrest
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      have hne : k0 ≠ j / p.page := fun e => hni (List.mem_map.2 ⟨(k', a', b'), hm, by simp [hcond.1.1.1, e]⟩)
      have hbf : (k0 == j / p.page) = false := beq_false_of_ne hne
      simp [hp1_get, hbf]
    · have hrf : rest.any (fun (k, a, b) => k == j / p.page && decide (a ≤ j % p.page) && decide (j % p.page < b) && decide (j < p.size)) = false :=
        Bool.eq_false_iff.2 hrest
      simp only [hrf, Bool.false_eq_true, ite_false, Bool.or_false, hp1_get]

/-- Byte-wise specification of `pagedSet` when the touch limit is not exceeded (`over = false`). -/
theorem pagedSet_spec (p : Paged) (lo hi : Nat) (keep set : UInt8)
    (hwf : p.WF) (hp : p.page < USize.size)
    (hover : (pagedSet p lo hi keep set).over = false) :
    (pagedSet p lo hi keep set).WF ∧ (pagedSet p lo hi keep set).size = p.size ∧
    ∀ j, (pagedSet p lo hi keep set).get j =
      if lo ≤ j ∧ j < min hi p.size then (p.get j &&& keep) ||| set else p.get j := by
  unfold pagedSet at hover ⊢
  dsimp only at hover ⊢
  cases ho : (p.touchRange lo hi).over
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hwf1, hs1, hp1, hg1⟩ := touchRange_spec p lo hi hwf
    have hnd := (segs_nodup_aux (p.touchRange lo hi).page (min hi (p.touchRange lo hi).size) hwf1.1 _ lo (Nat.le_refl _)).1
    have hbd : ∀ k a b, (k, a, b) ∈ Paged.segs (p.touchRange lo hi).page lo (min hi (p.touchRange lo hi).size) →
        k < (p.touchRange lo hi).pages.size ∧ a < b ∧
        b ≤ min (p.touchRange lo hi).page ((p.touchRange lo hi).size - k * (p.touchRange lo hi).page) := by
      intro k a b hm
      have hseg := Paged.mem_segs _ _ _ k a b hm
      have hka_lt : k * (p.touchRange lo hi).page + a < (p.touchRange lo hi).size := by omega
      have hdiv : (k * (p.touchRange lo hi).page + a) / (p.touchRange lo hi).page = k := by
        rw [Nat.mul_comm, Nat.mul_add_div hwf1.1, Nat.div_eq_of_lt (by omega)]; omega
      have hk_lt : k < (p.touchRange lo hi).pages.size := by
        rw [← hdiv]; exact Paged.page_lt _ hwf1 _ hka_lt
      exact ⟨hk_lt, hseg.2.2.1, by omega⟩
    have hfold := foldl_pagedSet_spec _ keep set (p.touchRange lo hi) hwf1 (hp1 ▸ hp) hnd hbd
    dsimp only at hfold
    refine ⟨hfold.1, hfold.2.1.trans hs1, fun j => ?_⟩
    rw [hfold.2.2.2 j, hs1, hp1, hg1 j]
    have hiff : ((Paged.segs p.page lo (min hi p.size)).any
        (fun (k, a, b) => k == j / p.page && decide (a ≤ j % p.page) && decide (j % p.page < b) && decide (j < p.size)) = true) ↔
        (lo ≤ j ∧ j < min hi p.size) := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨⟨k, a, b⟩, hm, hc⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have hseg := Paged.mem_segs p.page lo (min hi p.size) k a b hm
        have heq : j / p.page * p.page + j % p.page = j := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod j p.page
        rw [hc.1.1.1] at hseg; omega
      · rintro ⟨h1, h2⟩
        obtain ⟨a, b, hm, ha, hb⟩ := Paged.segs_covers p.page lo (min hi p.size) j hwf.1 h1 h2
        exact ⟨(j / p.page, a, b), hm, by simp [ha, hb, show j < p.size by omega]⟩
    by_cases hr : lo ≤ j ∧ j < min hi p.size
    · simp [hr, hiff.2 hr]
    · simp [hr, show ¬ ((Paged.segs p.page lo (min hi p.size)).any
        (fun (k, a, b) => k == j / p.page && decide (a ≤ j % p.page) && decide (j % p.page < b) && decide (j < p.size)) = true) from fun h => hr (hiff.1 h)]
  · simp [ho] at hover



/-! ## `MemSh` soundness (direct flat store `pg = none ∧ ov = none`) -/

theorem memSh_byte_flat {m : MemSh} (hf : m.Flat) (i : Nat) : m.byte i = byteAt m.st i := by
  simp [MemSh.byte, hf.1, hf.2.1]

theorem memSh_scan_flat {m : MemSh} (hf : m.Flat) (lo hi : Nat) (acc : UInt32) :
    m.scan lo hi acc = scanBytes m.st lo hi acc := by
  simp [MemSh.scan, hf.1, hf.2.1]

theorem memSh_setRange_flat {m : MemSh} (hf : m.Flat) (lo hi : Nat) (keep set : UInt8) :
    (m.setRange lo hi keep set).Flat ∧
    (m.setRange lo hi keep set).size = m.size ∧
    (m.setRange lo hi keep set).st.size = m.st.size ∧
    (m.setRange lo hi keep set).bads = m.bads ∧
    ∀ j, (m.setRange lo hi keep set).byte j =
      if lo ≤ j ∧ j < min hi m.st.size then (m.byte j &&& keep) ||| set else m.byte j := by
  have hsz := size_setBytes m.st lo hi keep set hf.2.2
  have hsr : m.setRange lo hi keep set = { m with st := setBytes m.st lo hi keep set } := by
    unfold MemSh.setRange; rw [hf.1, hf.2.1]
  rw [hsr]
  refine ⟨⟨hf.1, hf.2.1, hsz.symm ▸ hf.2.2⟩, rfl, hsz, rfl, fun j => ?_⟩
  simp only [MemSh.byte, hf.1, hf.2.1]
  exact byteAt_setBytes m.st lo hi keep set j hf.2.2

/-- Byte state encoded by `MemSh.store` for shadow `s`. -/
def storeMask (s : Sh) : UInt8 :=
  fInit ||| (if s.lvl.isGen then fGen else 0) ||| (if s.lvl.isApx then fApx else 0) |||
    (if s.bad.isSome then fBad else 0)

/-- `MemSh.store` writes `storeMask s` to `[off, min (off + n) m.st.size)` and leaves every other
byte unchanged, preserving `Flat` and `st.size`. -/
theorem memSh_store_byte {m : MemSh} (hf : m.Flat) (off n : Nat) (s : Sh) :
    (m.store off n s).Flat ∧ (m.store off n s).size = m.size ∧
    (m.store off n s).st.size = m.st.size ∧
    ∀ j, (m.store off n s).byte j =
      if off ≤ j ∧ j < min (off + n) m.st.size then storeMask s else m.byte j := by
  unfold MemSh.store
  dsimp only
  have hbase : ({ m with bads := {} } : MemSh).Flat := hf
  have hsr := memSh_setRange_flat hbase off (off + n) 0 (storeMask s)
  refine ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j => ?_⟩
  have hb := hsr.2.2.2.2 j
  change ({ ({ m with bads := {} }.setRange off (off + n) 0 (storeMask s)) with bads := _ }).byte j = _
  simp only [MemSh.byte, hsr.1.1, hsr.1.2.1] at hb ⊢
  rw [hb]
  split
  · simp [UInt8.and_zero, UInt8.zero_or]
  · rfl

private theorem foldl_insert_bads (l : List Nat) (off : Nat) (b : Bad) (h : Std.HashMap Nat Bad)
    {k : Nat} (hk : k ∈ l) :
    (l.foldl (fun h i => h.insert (off + i) b) h).get? (off + k) = some b := by
  induction l generalizing h with
  | nil => cases hk
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hk with rfl | hk'
    · by_cases hmem : k ∈ l
      · exact ih _ hmem
      · suffices ∀ (xs : List Nat) (m : Std.HashMap Nat Bad), k ∉ xs →
            (xs.foldl (fun m i => m.insert (off + i) b) m).get? (off + k) = m.get? (off + k) by
          rw [this l _ hmem, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
          simp
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ihx =>
          intro m hna
          simp only [List.mem_cons, not_or] at hna
          simp only [List.foldl_cons]
          rw [ihx _ hna.2, Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
            Std.HashMap.getElem?_insert]
          have hne : (off + x == off + k) = false := beq_false_of_ne (by omega)
          simp [hne]
    · exact ih _ hk'

theorem memSh_store_bads {m : MemSh} {off n : Nat} {s : Sh} {b : Bad} (hb : s.bad = some b)
    {i : Nat} (hi : i < n) :
    (m.store off n s).bads.get? (off + i) = some b := by
  unfold MemSh.store
  dsimp only
  rw [hb]
  exact foldl_insert_bads (List.range n) off b m.bads (List.mem_range.2 hi)

private theorem u8_and_bit_iff (x : UInt8) (pos : Nat) (hpos : pos < 8)
    (f : UInt8) (hf : ∀ k, k < 8 → f.toBitVec.getLsbD k = decide (k = pos)) :
    (x &&& f != 0) = true ↔ x &&& f = f := by
  simp only [bne_iff_ne, ne_eq, ← UInt8.toBitVec_inj, UInt8.toBitVec_and, UInt8.toBitVec_zero,
    BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  constructor
  · intro hne k hk; rw [hf k hk]
    by_cases e : k = pos
    · subst e; cases hx : x.toBitVec.getLsbD k
      · exact absurd (fun j hj => by rw [hf j hj]; by_cases ej : j = k <;> simp [ej, hx]) hne
      · simp
    · simp [e]
  · intro heq hz; have h1 := heq pos hpos; have h2 := hz pos hpos; rw [hf pos hpos] at h1 h2; simp_all

private theorem u8_and_fInit_iff (x : UInt8) : (x &&& fInit != 0) = true ↔ x &&& fInit = fInit :=
  u8_and_bit_iff x 0 (by decide) fInit (forall_lt8 (by decide))

private theorem u8_and_fBad_iff (x : UInt8) : (x &&& fBad != 0) = true ↔ x &&& fBad = fBad :=
  u8_and_bit_iff x 3 (by decide) fBad (forall_lt8 (by decide))

private theorem ff00_low : (0xFF00 : UInt32).toUInt8 = 0 := by decide
private theorem ff00_high : ((0xFF00 : UInt32) >>> 8).toUInt8 = 0xFF := by decide

private theorem scan_init_any {m : MemSh} (hf : m.Flat) (off n : Nat) (mask : UInt8) :
    ((m.scan off (off + n) 0xFF00).toUInt8 &&& mask = 0) ↔
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& mask = 0) := by
  rw [memSh_scan_flat hf, (scanBytes_spec m.st off (off + n) 0xFF00 hf.2.2).1 mask, ff00_low]
  simp only [UInt8.zero_and, true_and, memSh_byte_flat hf]

private theorem scan_init_all {m : MemSh} (hf : m.Flat) (off n : Nat) (mask : UInt8) :
    (((m.scan off (off + n) 0xFF00) >>> 8).toUInt8 &&& mask = mask) ↔
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& mask = mask) := by
  rw [memSh_scan_flat hf, (scanBytes_spec m.st off (off + n) 0xFF00 hf.2.2).2 mask, ff00_high,
    UInt8.and_comm, u8_and_ff]
  simp only [true_and, memSh_byte_flat hf]

/-- When `MemSh.load` returns exact bits, every loaded byte is free of `fGen` and `fApx`, and
when no `fBad` byte is present every loaded byte is initialized and not stale. -/
theorem memSh_load_bitsExact {m : MemSh} (hf : m.Flat) {off n line : Nat} {int : Bool}
    (h : (m.load off n line int).bitsExact = true) :
    (∀ j, off ≤ j → j < off + n → (m.byte j &&& (fGen ||| fApx) == 0)) ∧
    (((m.scan off (off + n) 0xFF00).toUInt8 &&& fBad == 0) →
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& fInit != 0) ∧ (m.byte j &&& fStale == 0)) := by
  unfold MemSh.load at h; dsimp only at h
  have hga : (m.scan off (off + n) 0xFF00).toUInt8 &&& fGen = 0 ∧
      (m.scan off (off + n) 0xFF00).toUInt8 &&& fApx = 0 := by
    have hl : ((if (m.scan off (off + n) 0xFF00).toUInt8 &&& fGen != 0 then Lvl.gen else .exact).join
        (if (m.scan off (off + n) 0xFF00).toUInt8 &&& fApx != 0 then .apx else .exact)) = .exact := by
      repeat' split at h
      all_goals simp_all [Sh.bitsExact, Kind.varies, Option.all_some]
    cases hg : ((m.scan off (off + n) 0xFF00).toUInt8 &&& fGen != 0) <;>
      cases ha : ((m.scan off (off + n) 0xFF00).toUInt8 &&& fApx != 0) <;>
      simp_all [Lvl.join]
  have hgen := (scan_init_any hf off n fGen).1 hga.1
  have hapx := (scan_init_any hf off n fApx).1 hga.2
  refine ⟨fun j h1 h2 => beq_iff_eq.2 (by rw [UInt8.and_comm, u8_or_and_eq_zero, UInt8.and_comm, UInt8.and_comm fApx]; exact ⟨hgen j h1 h2, hapx j h1 h2⟩),
    fun hnobad j h1 h2 => ?_⟩
  have hnb : ¬ ((m.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0) = true := by
    simp only [beq_iff_eq] at hnobad; simp [hnobad]
  simp only [hnb] at h
  by_cases hst : ((m.scan off (off + n) 0xFF00).toUInt8 &&& fStale != 0) = true
  · simp [hst, Sh.bitsExact, Kind.varies, Option.all_some] at h
  · have hst_j := (scan_init_any hf off n fStale).1 (by simpa using hst) j h1 h2
    simp only [hst] at h
    by_cases hinit : (n == 0 || ((m.scan off (off + n) 0xFF00) >>> 8).toUInt8 &&& fInit != 0) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at hinit
      rcases hinit with rfl | hinit
      · omega
      · exact ⟨(u8_and_fInit_iff _).2 ((scan_init_all hf off n fInit).1 ((u8_and_fInit_iff _).1 hinit) j h1 h2), by simp [hst_j]⟩
    · simp [hinit, Sh.bitsExact, Kind.varies, Option.all_some] at h

/-- Exact byte-wise characterization of `MemSh.exactIn`. -/
theorem memSh_exactIn_iff {m : MemSh} (hf : m.Flat) (off n : Nat) :
    m.exactIn off n = true ↔
      ∀ j, off ≤ j → j < off + n →
        (m.byte j &&& fInit != 0) = true ∧ (m.byte j &&& (fGen ||| fApx ||| fBad ||| fStale) == 0) = true := by
  unfold MemSh.exactIn
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rw [scan_init_any hf off n (fGen ||| fApx ||| fBad ||| fStale)]
  constructor
  · rintro ⟨hinit, hclean⟩ j h1 h2
    refine ⟨?_, hclean j h1 h2⟩
    rcases hinit with rfl | hinit
    · omega
    · exact (u8_and_fInit_iff _).2 ((scan_init_all hf off n fInit).1 ((u8_and_fInit_iff _).1 hinit) j h1 h2)
  · intro hall
    refine ⟨?_, fun j h1 h2 => (hall j h1 h2).2⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      exact (u8_and_fInit_iff _).2 ((scan_init_all hf off n fInit).2 fun j h1 h2 =>
        (u8_and_fInit_iff _).1 (hall j h1 h2).1)

theorem memSh_taint_byte {m : MemSh} (hf : m.Flat) (off n : Nat) :
    (m.taint off n).Flat ∧ (m.taint off n).size = m.size ∧
    (m.taint off n).st.size = m.st.size ∧
    ∀ j, (m.taint off n).byte j =
      if min off m.size ≤ j ∧ j < min (min off m.size + min n (m.size - min off m.size)) m.st.size
      then (m.byte j &&& fBad) ||| (fInit ||| fGen ||| fApx) else m.byte j := by
  unfold MemSh.taint
  dsimp only
  have hbase : ({ m with bads := {} } : MemSh).Flat := hf
  have hsr := memSh_setRange_flat hbase (min off m.size)
    (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx)
  refine ⟨⟨hsr.1.1, hsr.1.2.1, hsr.1.2.2⟩, hsr.2.1, hsr.2.2.1, fun j => ?_⟩
  have hb := hsr.2.2.2.2 j
  simp only [MemSh.byte, hsr.1.1, hsr.1.2.1] at hb ⊢
  exact hb

/-- Any load overlapping a tainted byte of `m.taint off n` has `bitsExact = false`. -/
theorem memSh_taint_inexact {m : MemSh} (hf : m.Flat) {off n lo len line : Nat} {int : Bool}
    (hov : ∃ j, off ≤ j ∧ j < off + n ∧ j < m.size ∧ j < m.st.size ∧ lo ≤ j ∧ j < lo + len) :
    ((m.taint off n).load lo len line int).bitsExact = false := by
  obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ := hov
  obtain ⟨hft, _, _, htb⟩ := memSh_taint_byte hf off n
  cases hbe : ((m.taint off n).load lo len line int).bitsExact
  · rfl
  · exfalso
    have hga := (memSh_load_bitsExact hft hbe).1 j h5 h6
    simp only [beq_iff_eq] at hga
    rw [htb j, ite_eq_left (by omega)] at hga
    have hbit := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hga
    simp [fGen, fApx, fInit, fBad] at hbit

private theorem list_range_cons_zero {n : Nat} (hn : 0 < n) : ∃ r, List.range n = 0 :: r := by
  cases n with | zero => omega | succ k => exact ⟨(List.range k).map (· + 1), by simp [List.range_succ_eq_map]⟩

/-- Loading back `n > 0` bytes stored with `s` inside `m.st.size` yields exact bits only when `s`
itself had exact bits. -/
theorem memSh_store_load_bitsExact {m : MemSh} (hf : m.Flat) {off n line : Nat} {int : Bool} {s : Sh}
    (hn : 0 < n) (hbound : off + n ≤ m.st.size)
    (h : ((m.store off n s).load off n line int).bitsExact = true) :
    s.bitsExact = true := by
  obtain ⟨hfs, _, _, hsb⟩ := memSh_store_byte hf off n s
  have hga := (memSh_load_bitsExact hfs h).1 off (Nat.le_refl _) (by omega)
  simp only [beq_iff_eq] at hga; rw [hsb off, ite_eq_left (by omega)] at hga
  have hlvl : s.lvl = .exact := by
    cases hl : s.lvl <;> cases hbi : s.bad.isSome <;>
      first | rfl | (simp only [storeMask, hl, hbi, Lvl.isGen, Lvl.isApx, fInit, fGen, fApx, fBad, ite_true, ite_false, Bool.false_eq_true] at hga; revert hga; decide)
  cases hbd : s.bad with
  | none => simp [Sh.bitsExact, hlvl, hbd]
  | some b =>
    have hbyte0 : (m.store off n s).byte off &&& fBad = fBad := by
      rw [hsb off, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      simp only [storeMask, hbd, hlvl, Option.isSome_some, Lvl.isGen, Lvl.isApx, fInit, fGen, fApx, fBad, ite_true, ite_false, Bool.false_eq_true]; decide
    have hany_bad : ((m.store off n s).scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0 :=
      bne_iff_ne.2 fun hz => by have := (scan_init_any hfs off n fBad).1 hz off (Nat.le_refl _) (by omega); rw [hbyte0] at this; cases this
    obtain ⟨r, hr⟩ := list_range_cons_zero hn
    unfold MemSh.load at h; dsimp only at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hany_bad), hr, List.findSome?_cons] at h
    have hb0_ne : ((m.store off n s).byte (off + 0) &&& fBad != 0) = true := by rw [Nat.add_zero, hbyte0]; decide
    simp only [hb0_ne, ite_true, memSh_store_bads hbd hn, Option.map_some, Sh.bitsExact, Bool.and_eq_true, beq_iff_eq, Option.all_some] at h
    simp [Sh.bitsExact, hlvl, hbd, h.2]

/-! ## Typed memory shadows (`leafFast`, `loadSh`, `storeSh`, `callWrites`) -/

/-- `leafFast` returns the exact same shadow as `MemSh.load` whenever it fires. -/
theorem leafFast_eq_load {ms : MemSh} (hf : ms.Flat) {off n line : Nat} {int : Bool} {shd : Shd}
    (h : leafFast ms off n = some shd) :
    shd = .one (ms.load off n line int) := by
  unfold leafFast at h; split at h
  · cases h
  · next hn0 =>
    have hn : 0 < n := by simp only [beq_iff_eq] at hn0; omega
    dsimp only at h; split at h
    · cases h
    · next hns =>
      unfold MemSh.load; dsimp only; split at h
      · next hnb =>
        have hnb' : ¬ ((ms.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0) = true := by simp only [beq_iff_eq] at hnb; simp [hnb]
        have hns' : ¬ ((ms.scan off (off + n) 0xFF00).toUInt8 &&& fStale != 0) = true := by
          intro hst; simp [hnb, hst] at hns
        split at h
        · next hinit =>
          simp only [hnb', hns', hinit, Bool.or_true, ite_true]
          injection h with h'; rw [← h']
          cases ((if (ms.scan off (off + n) 0xFF00).toUInt8 &&& fGen != 0 then Lvl.gen else .exact).join
            (if (ms.scan off (off + n) 0xFF00).toUInt8 &&& fApx != 0 then .apx else .exact)) <;> rfl
        · cases h
      · next hbad =>
        have hbad' : ((ms.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0) = true := bne_iff_ne.2 (mt beq_iff_eq.2 hbad)
        split at h
        · next hall_bad =>
          cases hg : ms.bads.get? off with
          | none => rw [hg] at h; cases h
          | some x =>
            rw [hg] at h; simp only [Option.some.injEq] at h
            obtain ⟨r, hr⟩ := list_range_cons_zero hn
            rw [← h, ite_eq_left_of_eq_true _ _ (eq_true hbad'), hr, List.findSome?_cons]
            have hb0 := (scan_init_all hf off n fBad).1 ((u8_and_fBad_iff _).1 hall_bad) (off + 0) (by omega) (by omega)
            have hb0' : ms.byte off &&& fBad ≠ 0 := by rw [Nat.add_zero] at hb0; rw [hb0]; decide
            rw [Std.HashMap.get?_eq_getElem?] at hg; simp [hb0', hg]
            cases x with | mk _ _ _ p _ _ => cases p <;> simp
        · cases h

private def ltreeSpanStep {xs : Array LTree} (acc : Option (Nat × Nat)) (p : { x // x ∈ xs }) : Option (Nat × Nat) :=
  match acc, p.1.span with
  | some (lo, hi), some (lo', hi') => if hi == lo' then some (lo, hi') else none
  | _, _ => none

private theorem ltreeSpanStep_none {xs : Array LTree} : ∀ (l : List { x // x ∈ xs }), l.foldl ltreeSpanStep none = none
  | [] => rfl
  | _ :: l => ltreeSpanStep_none l

private theorem ltreeSpanStep_foldl_spec {xs : Array LTree} {lo hi : Nat} :
    ∀ (l : List { x // x ∈ xs }) (curLo curHi : Nat),
      (∀ p ∈ l, ∀ a b, p.1.span = some (a, b) → a ≤ b) →
      l.foldl ltreeSpanStep (some (curLo, curHi)) = some (lo, hi) →
      curLo = lo ∧ curHi ≤ hi ∧
      (∀ j, (∃ p ∈ l, ∃ a b, p.1.span = some (a, b) ∧ a ≤ j ∧ j < b) ↔ curHi ≤ j ∧ j < hi) ∧
      (∀ k (hk : k + 1 < l.length) a1 b1 a2 b2,
        l[k].1.span = some (a1, b1) → l[k + 1].1.span = some (a2, b2) → b1 = a2)
  | [], curLo, curHi, _, hf => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, Nat.le_refl _, fun _ => ⟨fun ⟨_, hm, _⟩ => (nomatch hm), fun ⟨h1, h2⟩ => (by omega)⟩, fun _ hk => by simp at hk⟩
  | p :: l, curLo, curHi, hle_all, hf => by
    simp only [List.foldl_cons, ltreeSpanStep] at hf
    cases hp : p.1.span with
    | none => rw [hp] at hf; dsimp only at hf; rw [ltreeSpanStep_none] at hf; cases hf
    | some seg =>
      obtain ⟨lo', hi'⟩ := seg
      rw [hp] at hf; dsimp only at hf
      split at hf
      · next heq =>
        obtain rfl : curHi = lo' := beq_iff_eq.1 heq
        have hle_p := hle_all p List.mem_cons_self curHi hi' hp
        obtain ⟨rfl, hle, hiff, hadj⟩ := ltreeSpanStep_foldl_spec l curLo hi'
          (fun q hq => hle_all q (List.mem_cons_of_mem _ hq)) hf
        refine ⟨rfl, by omega, fun j => ?_, fun k hk a1 b1 a2 b2 h1 h2 => ?_⟩
        · constructor
          · rintro ⟨q, hq, a, b, hsq, h1, h2⟩
            rcases List.mem_cons.1 hq with rfl | hq
            · rw [hp, Option.some.injEq, Prod.mk.injEq] at hsq; omega
            · have := (hiff j).1 ⟨q, hq, a, b, hsq, h1, h2⟩; omega
          · rintro ⟨h1, h2⟩
            by_cases hj : j < hi'
            · exact ⟨p, List.mem_cons_self, curHi, hi', hp, h1, hj⟩
            · obtain ⟨q, hq, a, b, hsq, ha, hb⟩ := (hiff j).2 ⟨by omega, h2⟩
              exact ⟨q, List.mem_cons_of_mem _ hq, a, b, hsq, ha, hb⟩
        · cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
            rw [hp, Option.some.injEq, Prod.mk.injEq] at h1
            cases l with
            | nil => simp at hk
            | cons q l' =>
              simp only [List.getElem_cons_zero] at h2
              simp only [List.foldl_cons, ltreeSpanStep, h2] at hf
              split at hf
              · next heq2 => simp only [beq_iff_eq] at heq2; omega
              · rw [ltreeSpanStep_none] at hf; cases hf
          | succ k' => exact hadj k' (by simp at hk; omega) a1 b1 a2 b2 h1 h2
      · rw [ltreeSpanStep_none] at hf; cases hf

theorem ltree_span_covers : ∀ {lt : LTree} {lo hi : Nat},
    lt.span = some (lo, hi) → lo ≤ hi ∧ ∀ j, lt.Covers j ↔ lo ≤ j ∧ j < hi
  | .leaf o n int, lo, hi, h => by
    unfold LTree.span at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨by omega, fun j => ⟨?_, ?_⟩⟩
    · rintro ⟨o', n', i', hl, h1, h2⟩; simp only [LTree.HasLeaf] at hl; obtain ⟨rfl, rfl, rfl⟩ := hl; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨o, n, int, by simp [LTree.HasLeaf], h1, h2⟩
  | .run o n st sz int, lo, hi, h => by
    unfold LTree.span at h; split at h
    · next heq =>
      have hst_sz : st = sz := beq_iff_eq.1 heq; subst sz
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, fun j => ⟨?_, ?_⟩⟩
      · rintro ⟨o', n', i', hl, h1, h2⟩; simp only [LTree.HasLeaf] at hl; obtain ⟨k, hk, rfl, hsz', rfl⟩ := hl
        have hmul : (k + 1) * st ≤ n * st := Nat.mul_le_mul_right st (by omega)
        rw [Nat.succ_mul] at hmul; omega
      · rintro ⟨h1, h2⟩
        by_cases hsz : st = 0
        · subst hsz; simp at h2; omega
        · refine ⟨o + ((j - o) / st) * st, st, int, ?_, ?_, ?_⟩
          · rw [LTree.HasLeaf]; exact ⟨(j - o) / st, (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega), rfl, rfl, rfl⟩
          · have hdiv := Nat.div_add_mod (j - o) st; rw [Nat.mul_comm] at hdiv; omega
          · have hdiv := Nat.div_add_mod (j - o) st; have hmod := Nat.mod_lt (j - o) (by omega : 0 < st); rw [Nat.mul_comm] at hdiv; omega
    · cases h
  | .node xs, lo, hi, h => by
    unfold LTree.span at h; split at h
    · next hpos =>
      rw [← Array.foldl_toList] at h
      change xs.attach.toList.foldl ltreeSpanStep (xs[0].span.map fun (lo, _) => (lo, lo)) = some (lo, hi) at h
      cases h0 : xs[0].span with
      | none => rw [h0, Option.map_none, ltreeSpanStep_none] at h; cases h
      | some p0 =>
        obtain ⟨lo0, hi0⟩ := p0; rw [h0, Option.map_some] at h
        have hchild : ∀ (p : { x // x ∈ xs }) a b, p.1.span = some (a, b) → a ≤ b ∧ ∀ j, p.1.Covers j ↔ a ≤ j ∧ j < b := fun p a b hsp => by
          have : sizeOf p.1 < sizeOf (LTree.node xs) := by have := Array.sizeOf_lt_of_mem p.2; simp only [LTree.node.sizeOf_spec]; omega
          exact ltree_span_covers (lt := p.1) hsp
        obtain ⟨rfl, hle, hiff, _⟩ := ltreeSpanStep_foldl_spec xs.attach.toList lo0 lo0 (fun p _ a b hsp => (hchild p a b hsp).1) h
        refine ⟨hle, fun j => ?_⟩
        rw [← hiff j]
        constructor
        · rintro ⟨o, n, int, hl, h1, h2⟩; simp only [LTree.HasLeaf] at hl; obtain ⟨k, hk, hlk⟩ := hl
          have hp_mem : ⟨xs[k], Array.getElem_mem hk⟩ ∈ xs.attach.toList := Array.mem_toList_iff.2 (Array.mem_attach xs _)
          have hsp_some : ∃ a b, xs[k].span = some (a, b) := by
            by_cases hnone : xs[k].span = none
            · exfalso
              have : ∀ (l : List { x // x ∈ xs }) (acc : Option (Nat × Nat)),
                  (⟨xs[k], Array.getElem_mem hk⟩ : { x // x ∈ xs }) ∈ l → l.foldl ltreeSpanStep acc = none := by
                intro l; induction l with
                | nil => intro _ hm; cases hm
                | cons q l ih =>
                  intro acc hm; simp only [List.foldl_cons]
                  rcases List.mem_cons.1 hm with rfl | hm
                  · simp only [ltreeSpanStep, hnone]; exact ltreeSpanStep_none l
                  · exact ih _ hm
              rw [this xs.attach.toList _ hp_mem] at h; cases h
            · cases hsp : xs[k].span with
              | none => exact absurd hsp hnone
              | some seg => exact ⟨seg.1, seg.2, rfl⟩
          obtain ⟨a, b, hsp⟩ := hsp_some
          exact ⟨⟨xs[k], Array.getElem_mem hk⟩, hp_mem, a, b, hsp, ((hchild ⟨xs[k], Array.getElem_mem hk⟩ a b hsp).2 j).1 ⟨o, n, int, hlk, h1, h2⟩⟩
        · rintro ⟨⟨x, hx⟩, _, a, b, hsp, h1, h2⟩
          obtain ⟨o, n, int, hl, ho1, ho2⟩ := ((hchild ⟨x, hx⟩ a b hsp).2 j).2 ⟨h1, h2⟩
          obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
          exact ⟨o, n, int, by rw [LTree.HasLeaf]; exact ⟨k, hk, hl⟩, ho1, ho2⟩
    · cases h
termination_by lt _ _ _ => sizeOf lt
decreasing_by
  have := Array.sizeOf_lt_of_mem p.2; simp only [LTree.node.sizeOf_spec]; omega

private theorem opt_beq_eq {α : Type} [BEq α] (h : ∀ a b : α, (a == b) = true → a = b)
    {x y : Option α} (hxy : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases hxy | exact congrArg some (h _ _ hxy)

private theorem bad_beq_eq {a b : Bad} (h : (a == b) = true) : a = b := by
  obtain ⟨k1, l1, t1, p1, loc1, z1⟩ := a; obtain ⟨k2, l2, t2, p2, loc2, z2⟩ := b
  simp only [BEq.beq, instBEqBad.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, rfl, hp, hloc, rfl⟩ := h
  rw [opt_beq_eq (fun _ _ hx => by simpa using hx) hp, opt_beq_eq (fun _ _ hx => by simpa using hx) hloc]

private theorem sh_beq_eq {a b : Sh} (h : (a == b) = true) : a = b := by
  obtain ⟨l1, b1⟩ := a; obtain ⟨l2, b2⟩ := b
  simp only [BEq.beq, instBEqSh.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hb⟩ := h; exact congrArg (Sh.mk l1) (opt_beq_eq (fun _ _ => bad_beq_eq) hb)

private theorem runLoad_getElem (ms : MemSh) (base o n st sz : Nat) (slow : Nat → Shd)
    (i : Nat) (prev : Shd) (out : Array Shd) :
    ∃ hsz : (runLoad ms base o n st sz slow i prev out).size = out.size + (n - i),
      ∀ (j : Nat) (hj : j < out.size + (n - i)),
        (runLoad ms base o n st sz slow i prev out)[j]'(by omega) =
          if h : j < out.size then out[j]
          else (leafFast ms (base + (o + (i + (j - out.size)) * st)) sz).getD
                 (slow (o + (i + (j - out.size)) * st)) := by
  unfold runLoad; split
  · next hi =>
    dsimp only
    let x0 := (leafFast ms (base + (o + i * st)) sz).getD (slow (o + i * st))
    have hx_eq : (match leafFast ms (base + (o + i * st)) sz with
        | some x => match x, prev with | .one a, .one b => if a.bad.isSome && a == b then prev else x | _, _ => x
        | none => slow (o + i * st)) = x0 := by
      dsimp only [x0]
      cases leafFast ms (base + (o + i * st)) sz with
      | none => rfl
      | some x => cases x with
        | many _ => rfl
        | one a => cases prev with
          | many _ => rfl
          | one b =>
            dsimp only; split
            · next heq =>
                simp only [Bool.and_eq_true] at heq
                exact congrArg Shd.one (sh_beq_eq heq.2).symm
            · rfl
    suffices ∀ x : Shd, x = x0 →
        ∃ hsz : (runLoad ms base o n st sz slow (i + 1) x (out.push x)).size = out.size + (n - i),
          ∀ (j : Nat) (hj : j < out.size + (n - i)),
            (runLoad ms base o n st sz slow (i + 1) x (out.push x))[j]'(by omega) =
              if h : j < out.size then out[j]
              else (leafFast ms (base + (o + (i + (j - out.size)) * st)) sz).getD
                     (slow (o + (i + (j - out.size)) * st)) from this _ hx_eq
    rintro _ rfl
    obtain ⟨hsz, hget⟩ := runLoad_getElem ms base o n st sz slow (i + 1) x0 (out.push x0)
    simp only [Array.size_push] at hsz hget
    refine ⟨by omega, fun j hj => ?_⟩
    rw [hget j (by omega)]
    by_cases hlt : j < out.size
    · simp only [hlt, show j < out.size + 1 by omega, dite_true, Array.getElem_push_lt hlt]
    · by_cases heq : j = out.size
      · subst heq; simp only [Nat.lt_irrefl, dite_false, show out.size < out.size + 1 by omega, dite_true,
          Array.getElem_push_eq, Nat.sub_self, Nat.add_zero, x0]
      · simp only [hlt, show ¬ j < out.size + 1 by omega, dite_false,
          show i + 1 + (j - (out.size + 1)) = i + (j - out.size) by omega]
  · next hi => exact ⟨by omega, fun j hj => by simp [show j < out.size by omega]⟩
termination_by n - i

private theorem load_bitsExact_of_exactIn {ms : MemSh} (hf : ms.Flat) {lo hi o n line : Nat} {int : Bool}
    (hex : ms.exactIn lo (hi - lo) = true) (h1 : lo ≤ o) (h2 : o + n ≤ hi) :
    (ms.load o n line int).bitsExact = true := by
  have hall := (memSh_exactIn_iff hf lo (hi - lo)).1 hex
  have hbyte : ∀ j, o ≤ j → j < o + n →
      (ms.byte j &&& fInit != 0) = true ∧ (ms.byte j &&& (fGen ||| fApx ||| fBad ||| fStale) == 0) = true :=
    fun j hj1 hj2 => hall j (by omega) (by omega)
  have hzero : ∀ mask : UInt8, (mask &&& (fGen ||| fApx ||| fBad ||| fStale) = mask) →
      (ms.scan o (o + n) 0xFF00).toUInt8 &&& mask = 0 := by
    intro mask hsub
    rw [scan_init_any hf o n mask]
    intro j hj1 hj2
    have hc := (hbyte j hj1 hj2).2
    simp only [beq_iff_eq] at hc
    rw [← hsub, UInt8.and_comm mask, ← UInt8.and_assoc, hc, UInt8.zero_and]
  have hgen : (ms.scan o (o + n) 0xFF00).toUInt8 &&& fGen = 0 := hzero fGen (by decide)
  have hapx : (ms.scan o (o + n) 0xFF00).toUInt8 &&& fApx = 0 := hzero fApx (by decide)
  have hbad : (ms.scan o (o + n) 0xFF00).toUInt8 &&& fBad = 0 := hzero fBad (by decide)
  have hst : (ms.scan o (o + n) 0xFF00).toUInt8 &&& fStale = 0 := hzero fStale (by decide)
  have hinit : ((ms.scan o (o + n) 0xFF00) >>> 8).toUInt8 &&& fInit = fInit :=
    (scan_init_all hf o n fInit).2 fun j hj1 hj2 => (u8_and_fInit_iff _).1 (hbyte j hj1 hj2).1
  unfold MemSh.load
  simp [hgen, hapx, hbad, hst, (u8_and_fInit_iff _).2 hinit, Lvl.join, Sh.bitsExact]

private theorem leaf_bitsExact_eq (ms : MemSh) (id base line o n : Nat) (int : Bool) :
    (loadSh.leaf ms id base line o n int).allBitsExact = (ms.load (base + o) n line int).bitsExact := by
  unfold loadSh.leaf
  simp only [Shd.allBitsExact_one]
  split
  · rfl
  · simp only [Sh.bitsExact]
    cases (ms.load (base + o) n line int).bad <;> rfl

private theorem elemAt_bitsExact_eq {ms : MemSh} (hf : ms.Flat) (id base line o n : Nat) (int : Bool) :
    (loadSh.elemAt ms id base line o n int).allBitsExact = (ms.load (base + o) n line int).bitsExact := by
  unfold loadSh.elemAt
  cases hlf : leafFast ms (base + o) n with
  | none => exact leaf_bitsExact_eq ms id base line o n int
  | some shd =>
    rw [leafFast_eq_load hf (line := line) (int := int) hlf]
    simp [Shd.allBitsExact_one]

private theorem loadSh_span_bitsExact {ms : MemSh} (hf : ms.Flat) {base line o n : Nat} {int : Bool}
    {lt : LTree} {slowShd : Shd} (hhl : lt.HasLeaf o n int)
    (hslow : slowShd.allBitsExact = true → (ms.load (base + o) n line int).bitsExact = true)
    (h : (match lt.span with
      | some (lo, hi) => if lo < hi && ms.exactIn (base + lo) (hi - lo) then Shd.exact else slowShd
      | none => slowShd).allBitsExact = true) :
    (ms.load (base + o) n line int).bitsExact = true := by
  cases hsp : lt.span with
  | none => rw [hsp] at h; exact hslow h
  | some seg =>
    obtain ⟨lo, hi⟩ := seg; rw [hsp] at h; dsimp only at h; split at h
    · next hex =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
      obtain ⟨_, hcov⟩ := ltree_span_covers hsp
      by_cases hn0 : n = 0
      · subst hn0
        have h1 : ms.scan (base + o) (base + o + 0) 0xFF00 = 0xFF00 := by rw [memSh_scan_flat hf]; unfold scanBytes; simp
        unfold MemSh.load; dsimp only; rw [h1, ff00_low]; simp [Lvl.join, Sh.bitsExact]
      · have hlo' : lo ≤ o := ((hcov o).1 ⟨o, n, int, hhl, Nat.le_refl _, by omega⟩).1
        have hhi' : o + n ≤ hi := by have := ((hcov (o + n - 1)).1 ⟨o, n, int, hhl, by omega, by omega⟩).2; omega
        exact load_bitsExact_of_exactIn hf (lo := base + lo) (hi := base + hi)
          (by simpa [show base + hi - (base + lo) = hi - lo by omega] using hex.2) (by omega) (by omega)
    · exact hslow h

/-- If `loadSh` returns exact bits across a layout tree `lt`, then every leaf `(o, n, int)` of `lt`
has exact bits under `MemSh.load`. -/
theorem loadSh_bitsExact {ms : MemSh} (hf : ms.Flat) {id base line : Nat} :
    ∀ {lt : LTree}, (loadSh ms id base line lt).allBitsExact = true →
      ∀ o n int, lt.HasLeaf o n int → (ms.load (base + o) n line int).bitsExact = true
  | .leaf o' n' i', h, o, n, int, hl => by
    simp only [LTree.HasLeaf] at hl; obtain ⟨rfl, rfl, rfl⟩ := hl; unfold loadSh at h; rwa [leaf_bitsExact_eq] at h
  | .run o' m st sz i', h, o, n, int, hl => by
    simp only [LTree.HasLeaf] at hl; obtain ⟨k, hk, rfl, rfl, rfl⟩ := hl; unfold loadSh at h
    exact loadSh_span_bitsExact hf (lt := .run o' m st n int) (by rw [LTree.HasLeaf]; exact ⟨k, hk, rfl, rfl, rfl⟩) (fun hs => by
      rw [Shd.allBitsExact_many, Array.all_eq_true] at hs
      obtain ⟨hsz, hget⟩ := runLoad_getElem ms base o' m st n (loadSh.leaf ms id base line · n int) 0 .exact (Array.mkEmpty m)
      have hmt : (Array.mkEmpty (α := Shd) m).size = 0 := rfl
      have h' := hs k (by rw [Array.size_attach, hsz, hmt]; omega)
      simp only [Array.getElem_attach] at h'; rw [hget k (by rw [hmt]; omega)] at h'
      simp only [hmt, Nat.not_lt_zero, dite_false, Nat.sub_zero, Nat.zero_add] at h'
      have heq := elemAt_bitsExact_eq hf id base line (o' + k * st) n int
      unfold loadSh.elemAt at heq; rwa [heq] at h') h
  | .node xs, h, o, n, int, hl => by
    simp only [LTree.HasLeaf] at hl; obtain ⟨k, hk, hlk⟩ := hl; unfold loadSh at h
    exact loadSh_span_bitsExact hf (lt := .node xs) (by rw [LTree.HasLeaf]; exact ⟨k, hk, hlk⟩) (fun hs => by
      rw [Shd.allBitsExact_many, Array.all_eq_true] at hs
      have h' := hs k (by simp [hk])
      rw [Array.getElem_attach] at h'; dsimp only at h'; rw [Array.getElem_map, Array.getElem_attach] at h'
      have hchild : ∀ (x : LTree) (hx : x ∈ xs),
          (match x, hx with | .leaf o n int, _ => loadSh.elemAt ms id base line o n int | _, _ => loadSh ms id base line x).allBitsExact = true →
          x.HasLeaf o n int → (ms.load (base + o) n line int).bitsExact = true := fun x hx hxe hxl => by
        cases x with
        | leaf o' n' i' => simp only [LTree.HasLeaf] at hxl; obtain ⟨rfl, rfl, rfl⟩ := hxl; rwa [elemAt_bitsExact_eq hf] at hxe
        | node ys => exact loadSh_bitsExact hf hxe o n int hxl
        | run o' m st sz i' => exact loadSh_bitsExact hf hxe o n int hxl
      exact hchild xs[k] (Array.getElem_mem hk) h' hlk) h
termination_by lt _ _ _ _ _ => sizeOf lt
decreasing_by
  all_goals exact Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem hx) (by simp [LTree.node.sizeOf_spec])

private def PreservesOut (P : Nat → Prop) (m m' : MemSh) : Prop :=
  m'.Flat ∧ m'.size = m.size ∧ m'.st.size = m.st.size ∧ ∀ j, P j → m'.byte j = m.byte j

private theorem PreservesOut.refl {P : Nat → Prop} {m : MemSh} (hf : m.Flat) : PreservesOut P m m :=
  ⟨hf, rfl, rfl, fun _ _ => rfl⟩

private theorem PreservesOut.trans {P : Nat → Prop} {m1 m2 m3 : MemSh}
    (h1 : PreservesOut P m1 m2) (h2 : PreservesOut P m2 m3) : PreservesOut P m1 m3 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, fun j hj => (h2.2.2.2 j hj).trans (h1.2.2.2 j hj)⟩

private theorem PreservesOut.mono {P Q : Nat → Prop} {m m' : MemSh}
    (h : PreservesOut P m m') (hpq : ∀ j, Q j → P j) : PreservesOut Q m m' :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hpq j hj)⟩

private theorem foldl_preservesOut {α : Type} {P : Nat → Prop} (f : MemSh → α → MemSh) :
    ∀ (l : List α) (m : MemSh), m.Flat → (∀ x ∈ l, ∀ m0, m0.Flat → PreservesOut P m0 (f m0 x)) →
      PreservesOut P m (l.foldl f m)
  | [], _, hm, _ => PreservesOut.refl hm
  | x :: xs, m, hm, hf =>
    have h1 := hf x List.mem_cons_self m hm
    h1.trans (foldl_preservesOut f xs (f m x) h1.1 (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

private theorem memSh_store_preservesOut {m : MemSh} (hf : m.Flat) (off n : Nat) (s : Sh) :
    PreservesOut (fun j => ¬ (off ≤ j ∧ j < off + n)) m (m.store off n s) := by
  obtain ⟨hf', hsz', hst', hb'⟩ := memSh_store_byte hf off n s
  exact ⟨hf', hsz', hst', fun j hj => by rw [hb' j, ite_eq_right (fun h => by omega)]⟩

private theorem storeLeaf_outside {m : MemSh} (hf : m.Flat) (off n : Nat) (s : Sh) :
    PreservesOut (fun j => ¬ (off ≤ j ∧ j < off + n)) m (storeLeaf m off n s) := by
  unfold storeLeaf
  cases hb : s.bad with
  | none => exact memSh_store_preservesOut hf off n s
  | some b =>
    simp only; cases hk : b.kind <;> cases hp : b.part <;> simp only
    all_goals try exact memSh_store_preservesOut hf off n s
    rename_i p; rcases p with ⟨u, t⟩; split
    · simpa [hk] using foldl_preservesOut (P := fun j => ¬ (off ≤ j ∧ j < off + n))
        (fun m i => let mask : UInt64 := (0xFF : UInt64) <<< (8 * i).toUInt64
          if u &&& mask != 0 then m.store (off + i) 1 { lvl := s.lvl, bad := some { b with part := none } }
          else m.store (off + i) 1 { lvl := if t &&& mask != 0 || b.taint then s.lvl else .exact, bad := none })
        (List.range n) m hf fun i hi m0 hm0 => by
          have hi' := List.mem_range.1 hi
          dsimp only; split <;> exact (memSh_store_preservesOut hm0 (off + i) 1 _).mono fun _ hj => by omega
    · exact memSh_store_preservesOut hf off n s

private theorem storeLeafRuns_sound (base : Nat) (ms : MemSh) (xs : Array LTree) (ys : Array Shd)
    (hf : ms.Flat)
    (hsize : ys.size = xs.size)
    (hleaves : ∀ (i : Nat) (hi : i < xs.size), ∃ o n int, xs[i] = .leaf o n int)
    (hcont : ∀ (i : Nat) (hi : i + 1 < xs.size) o1 n1 i1 o2 n2 i2,
      xs[i] = .leaf o1 n1 i1 → xs[i + 1] = .leaf o2 n2 i2 → o1 + n1 = o2) :
    PreservesOut (fun j => ∀ (i : Nat) (hi : i < xs.size) o n int, xs[i] = .leaf o n int → ¬ (base + o ≤ j ∧ j < base + o + n))
      ms (storeLeafRuns base ms xs ys) := by
  unfold storeLeafRuns; rw [← Array.foldl_toList]
  let runStep : MemSh × Option (Nat × Nat × Sh) → LTree × Shd → MemSh × Option (Nat × Nat × Sh) :=
    fun (ms, run) (x, y) => match x with
      | .leaf o n _ =>
        let sh := y.summary
        match run with
        | some (a, k, r) => if r == sh && r.bad.all (·.part.isNone) then (ms, some (a, k + n, r))
            else (storeLeaf ms (base + a) k r, some (o, n, sh))
        | none => (ms, some (o, n, sh))
      | _ => (ms, run)
  have hinv : ∀ (ps : List (LTree × Shd)) (m : MemSh) (run : Option (Nat × Nat × Sh)),
      m.Flat →
      (∀ p ∈ ps, ∃ o n int, p.1 = .leaf o n int) →
      (∀ a k r, run = some (a, k, r) → match ps with | (.leaf o _ _, _) :: _ => a + k = o | _ => True) →
      (∀ i (hi : i + 1 < ps.length) o1 n1 i1 o2 n2 i2,
        ps[i].1 = .leaf o1 n1 i1 → ps[i + 1].1 = .leaf o2 n2 i2 → o1 + n1 = o2) →
      let (m', r') := ps.foldl runStep (m, run)
      let fin := match r' with | some (a, k, r) => storeLeaf m' (base + a) k r | none => m'
      PreservesOut (fun j => (∀ a k r, run = some (a, k, r) → ¬ (base + a ≤ j ∧ j < base + a + k)) ∧
        ∀ p ∈ ps, ∀ o n int, p.1 = .leaf o n int → ¬ (base + o ≤ j ∧ j < base + o + n)) m fin := by
    intro ps; induction ps with
    | nil =>
      intro m run hm _ _ _
      cases run with
      | none => exact PreservesOut.refl hm
      | some seg => obtain ⟨a, k, r⟩ := seg; exact (storeLeaf_outside hm (base + a) k r).mono fun j h => h.1 a k r rfl
    | cons p ps ih =>
      intro m run hm hlf hrun hcn
      obtain ⟨x, y⟩ := p; obtain ⟨o, n, int, rfl⟩ := hlf (x, y) List.mem_cons_self
      have hlf' : ∀ q ∈ ps, ∃ o n int, q.1 = .leaf o n int := fun q hq => hlf q (List.mem_cons_of_mem _ hq)
      have hcn' : ∀ i (hi : i + 1 < ps.length) o1 n1 i1 o2 n2 i2,
          ps[i].1 = .leaf o1 n1 i1 → ps[i + 1].1 = .leaf o2 n2 i2 → o1 + n1 = o2 :=
        fun i hi => hcn (i + 1) (by simp; omega)
      have hnext_end : match ps with | (.leaf o2 _ _, _) :: _ => o + n = o2 | _ => True := by
        cases ps with
        | nil => trivial
        | cons q _ => obtain ⟨qx, _⟩ := q; cases qx with | leaf o2 n2 i2 => exact hcn 0 (by simp) o n int o2 n2 i2 rfl rfl | _ => trivial
      have hrun_new : ∀ a' k' r', some (o, n, y.summary) = some (a', k', r') →
          match ps with | (.leaf o2 _ _, _) :: _ => a' + k' = o2 | _ => True := by
        intro a' k' r' he; simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact hnext_end
      simp only [List.foldl_cons, runStep]
      cases run with
      | none =>
        exact (ih m (some (o, n, y.summary)) hm hlf' hrun_new hcn').mono fun j ⟨_, hps⟩ =>
          ⟨fun a' k' r' he => by simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
                                 exact hps (.leaf o n int, y) List.mem_cons_self o n int rfl,
           fun q hq => hps q (List.mem_cons_of_mem _ hq)⟩
      | some seg =>
        obtain ⟨a, k, r⟩ := seg; have hak : a + k = o := hrun a k r rfl
        by_cases heq : (r == y.summary && r.bad.all (·.part.isNone)) = true
        · simp only [heq, ite_true]
          exact (ih m (some (a, k + n, r)) hm hlf' (fun a' k' r' he => by
              simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
              rw [show a + (k + n) = o + n by omega]; exact hnext_end) hcn').mono fun j ⟨hnr, hps⟩ =>
            ⟨fun a' k' r' he => by
                simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
                have h1 := hnr a k r rfl; have h2 := hps (.leaf o n int, y) List.mem_cons_self o n int rfl; omega,
             fun q hq => hps q (List.mem_cons_of_mem _ hq)⟩
        · simp only [heq, Bool.false_eq_true, ite_false]
          have h1 := (storeLeaf_outside hm (base + a) k r).mono
            (Q := fun j => (∀ a' k' r', some (a, k, r) = some (a', k', r') → ¬ (base + a' ≤ j ∧ j < base + a' + k')) ∧
              ∀ q ∈ (LTree.leaf o n int, y) :: ps, ∀ o' n' i', q.1 = .leaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n'))
            (fun j h => h.1 a k r rfl)
          exact h1.trans ((ih _ (some (o, n, y.summary)) h1.1 hlf' hrun_new hcn').mono fun j ⟨_, hps⟩ =>
            ⟨fun a' k' r' he => by simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
                                   exact hps (.leaf o n int, y) List.mem_cons_self o n int rfl,
             fun q hq => hps q (List.mem_cons_of_mem _ hq)⟩)
  have hres := hinv (xs.zip ys).toList ms none hf
    (fun p hp => by obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hp)
                    simp only [Array.size_zip] at hi; simp only [Array.getElem_zip]; exact hleaves i (by omega))
    (fun _ _ _ h => nomatch h)
    (fun i hi o1 n1 i1 o2 n2 i2 h1 h2 => by
      simp only [Array.length_toList, Array.size_zip] at hi
      simp only [Array.getElem_toList, Array.getElem_zip] at h1 h2
      exact hcont i (by omega) o1 n1 i1 o2 n2 i2 h1 h2)
  exact hres.mono fun j hj => ⟨fun _ _ _ h => (nomatch h), fun p hp o n int hpl => by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hp)
    simp only [Array.size_zip] at hi; simp only [Array.getElem_zip] at hpl
    exact hj i (by omega) o n int hpl⟩

private theorem ltree_node_span_cont {xs : Array LTree} {lo hi : Nat}
    (hsp : (LTree.node xs).span = some (lo, hi))
    {i : Nat} (hi' : i + 1 < xs.size) {o1 n1 o2 n2 : Nat} {b1 b2 : Bool}
    (h1 : xs[i] = .leaf o1 n1 b1) (h2 : xs[i + 1] = .leaf o2 n2 b2) :
    o1 + n1 = o2 := by
  unfold LTree.span at hsp; split at hsp
  · rw [← Array.foldl_toList] at hsp
    change xs.attach.toList.foldl ltreeSpanStep (xs[0].span.map fun (lo, _) => (lo, lo)) = some (lo, hi) at hsp
    cases h0 : xs[0].span with
    | none => rw [h0, Option.map_none, ltreeSpanStep_none] at hsp; cases hsp
    | some p0 =>
      obtain ⟨lo0, _⟩ := p0; rw [h0, Option.map_some] at hsp
      have hadj := (ltreeSpanStep_foldl_spec xs.attach.toList lo0 lo0 (fun _ _ _ _ h => (ltree_span_covers h).1) hsp).2.2.2
      exact hadj i (by simp; omega) o1 (o1 + n1) o2 (o2 + n2)
        (by simp [h1, LTree.span]) (by simp [h2, LTree.span])
  · cases hsp

private theorem storeSh_one_sound {ms : MemSh} {lt : LTree} {base : Nat} {x : Sh} {fallback : MemSh}
    (hf : ms.Flat)
    (hfb : PreservesOut (fun j => ∀ o' n' i', lt.HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) ms fallback) :
    let res := match lt.span with
      | some (lo, hi) => if x.bad.all (·.part.isNone) then storeLeaf ms (base + lo) (hi - lo) x else fallback
      | none => fallback
    PreservesOut (fun j => ∀ o' n' i', lt.HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) ms res ∧
    (∀ x' lo hi, Shd.one x = .one x' → lt.span = some (lo, hi) → x'.bad.all (·.part.isNone) = true →
      res = storeLeaf ms (base + lo) (hi - lo) x') := by
  dsimp only
  cases hsp : lt.span with
  | none => exact ⟨hfb, fun _ _ _ _ h' _ => by cases h'⟩
  | some seg =>
    obtain ⟨lo, hi⟩ := seg
    by_cases hpart : x.bad.all (·.part.isNone) = true
    · simp only [hpart, ite_true]
      obtain ⟨hle, hcov⟩ := ltree_span_covers hsp
      refine ⟨(storeLeaf_outside hf (base + lo) (hi - lo) x).mono fun j hj ⟨h1, h2⟩ => by
          obtain ⟨o', n', i', hl, ho1, ho2⟩ := (hcov (j - base)).2 (by omega)
          exact hj o' n' i' hl (by omega),
        fun x' lo' hi' hx hsp' _ => by
          simp only [Shd.one.injEq, Option.some.injEq, Prod.mk.injEq] at hx hsp'
          obtain ⟨rfl, rfl⟩ := hsp'; cases hx; rfl⟩
    · simp only [hpart, Bool.false_eq_true, ite_false]
      exact ⟨hfb, fun x' _ _ hx _ hpart' => absurd (Shd.one.inj hx ▸ hpart') hpart⟩

private theorem storeSh_many_if_sound {base : Nat} {ms : MemSh} {lt : LTree}
    {xs : Array LTree} {ys : Array Shd} {fallback : MemSh} (hf : ms.Flat)
    (hfb : PreservesOut (fun j => ∀ o' n' i', lt.HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) ms fallback)
    (hruns : ys.size = xs.size → (xs.all fun | .leaf _ _ _ => true | _ => false) = true →
      (∀ (i : Nat) (hi : i < xs.size), ∃ o n int, xs[i] = .leaf o n int) ∧
      (∀ (i : Nat) (hi : i + 1 < xs.size) o1 n1 i1 o2 n2 i2,
        xs[i] = .leaf o1 n1 i1 → xs[i + 1] = .leaf o2 n2 i2 → o1 + n1 = o2) ∧
      (∀ j, (∀ o' n' i', lt.HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) →
        ∀ (i : Nat) (hi : i < xs.size) o' n' i', xs[i] = .leaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n'))) :
    PreservesOut (fun j => ∀ o' n' i', lt.HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) ms
      (if ys.size == xs.size && xs.all (fun | .leaf _ _ _ => true | _ => false) then storeLeafRuns base ms xs ys else fallback) := by
  split
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨hleaves, hcont, hmono⟩ := hruns hcond.1 hcond.2
    exact (storeLeafRuns_sound base ms xs ys hf hcond.1 hleaves hcont).mono hmono
  · exact hfb

private theorem storeSh_post_many {base : Nat} {ms res : MemSh} {lt : LTree} {ys : Array Shd}
    {sp : Option (Nat × Nat)}
    (hpo : PreservesOut (fun j => ∀ o' n' i', lt.HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) ms res) :
    res.Flat ∧ res.size = ms.size ∧ res.st.size = ms.st.size ∧
    (∀ j, (∀ o n int, lt.HasLeaf o n int → ¬ (base + o ≤ j ∧ j < base + o + n)) → res.byte j = ms.byte j) ∧
    (∀ x lo hi, Shd.many ys = .one x → sp = some (lo, hi) → x.bad.all (·.part.isNone) = true →
      res = storeLeaf ms (base + lo) (hi - lo) x) :=
  ⟨hpo.1, hpo.2.1, hpo.2.2.1, hpo.2.2.2, fun _ _ _ hx _ _ => by cases hx⟩

/-- Soundness of `storeSh`: preserves `MemSh.Flat` and backing size, leaves every byte outside the
layout tree untouched, and for a uniform shadow `.one x` without a partial-init byte mask on a
tiled tree equals a single `storeLeaf`. -/
theorem storeSh_sound (s : Shd) (base : Nat) :
    ∀ {ms : MemSh} {lt : LTree}, ms.Flat →
      (storeSh s base ms lt).Flat ∧ (storeSh s base ms lt).size = ms.size ∧
      (storeSh s base ms lt).st.size = ms.st.size ∧
      (∀ j, (∀ o n int, lt.HasLeaf o n int → ¬ (base + o ≤ j ∧ j < base + o + n)) →
        (storeSh s base ms lt).byte j = ms.byte j) ∧
      (∀ x lo hi, s = .one x → lt.span = some (lo, hi) → x.bad.all (·.part.isNone) = true →
        storeSh s base ms lt = storeLeaf ms (base + lo) (hi - lo) x) := by
  intro ms lt hf
  cases lt with
  | leaf o n int =>
    unfold storeSh
    have hpo := (storeLeaf_outside hf (base + o) n s.summary).mono
      (Q := fun j => ∀ o' n' i', (LTree.leaf o n int).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n'))
      (fun j hj => hj o n int (by simp [LTree.HasLeaf]))
    exact ⟨hpo.1, hpo.2.1, hpo.2.2.1, hpo.2.2.2, fun x lo hi hs hsp _ => by
      subst hs; unfold LTree.span at hsp; simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp; simp [Shd.summary]⟩
  | run o m st sz int =>
    unfold storeSh
    have hfold_run : ∀ (s0 : Shd),
        PreservesOut (fun j => ∀ o' n' i', (LTree.run o m st sz int).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n'))
          ms ((LTree.run o m st sz int).elems.zipIdx.foldl (fun m (x, i) => match x with
            | .leaf o' n' _ => storeLeaf m (base + o') n' (s0.get i).summary | _ => m) ms) := fun s0 => by
      rw [← Array.foldl_toList]
      exact foldl_preservesOut _ _ ms hf fun ⟨x, i⟩ hp m0 hm0 => by
        obtain ⟨k, hk, heq⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hp)
        simp only [Array.size_zipIdx, LTree.elems, Array.size_ofFn] at hk
        simp only [Array.getElem_zipIdx, LTree.elems, Array.getElem_ofFn, Prod.mk.injEq] at heq
        cases x with
        | leaf o' n' i' =>
          simp only [LTree.leaf.injEq] at heq
          exact (storeLeaf_outside hm0 (base + o') n' (s0.get i).summary).mono fun j hj =>
            hj o' n' i' (by rw [LTree.HasLeaf]; exact ⟨k, hk, heq.1.1.symm, heq.1.2.1.symm, heq.1.2.2.symm⟩)
        | _ => exact PreservesOut.refl hm0
    cases s with
    | one x =>
      obtain ⟨hpo, hsp⟩ := storeSh_one_sound (lt := .run o m st sz int) (x := x) hf (hfold_run (.one x))
      cases hsp0 : (LTree.run o m st sz int).span <;> simp only [hsp0] at hpo hsp ⊢ <;> exact ⟨hpo.1, hpo.2.1, hpo.2.2.1, hpo.2.2.2, hsp⟩
    | many ys =>
      cases hsp : (LTree.run o m st sz int).span with
      | none => dsimp only; exact storeSh_post_many (hfold_run (.many ys))
      | some _ =>
        dsimp only
        refine storeSh_post_many (storeSh_many_if_sound (lt := .run o m st sz int) hf (hfold_run (.many ys)) fun _ _ => ?_)
        have hst_eq : st = sz := by unfold LTree.span at hsp; split at hsp <;> first | exact beq_iff_eq.1 ‹_› | cases hsp
        exact ⟨fun i _ => ⟨o + i * st, sz, int, by simp [LTree.elems]⟩,
          fun i _ o1 n1 i1 o2 n2 i2 h1 h2 => by
            simp only [LTree.elems, Array.getElem_ofFn, LTree.leaf.injEq] at h1 h2
            rw [← h1.1, ← h1.2.1, ← h2.1, hst_eq, Nat.succ_mul]; omega,
          fun j hj i hi o' n' i' hli => by
            simp only [LTree.elems, Array.size_ofFn] at hi
            simp only [LTree.elems, Array.getElem_ofFn, LTree.leaf.injEq] at hli
            exact hj o' n' i' (by rw [LTree.HasLeaf]; exact ⟨i, hi, hli.1.symm, hli.2.1.symm, hli.2.2.symm⟩)⟩
  | node xs =>
    unfold storeSh
    have hfold_node : ∀ (s0 : Shd),
        PreservesOut (fun j => ∀ o' n' i', (LTree.node xs).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n'))
          ms (xs.attach.zipIdx.foldl (fun m (⟨x, _⟩, i) => storeSh (s0.get i) base m x) ms) := fun s0 => by
      rw [← Array.foldl_toList]
      exact foldl_preservesOut _ _ ms hf fun ⟨⟨x, hx⟩, i⟩ _ m0 hm0 => by
        have : sizeOf x < sizeOf (LTree.node xs) := by have := Array.sizeOf_lt_of_mem hx; simp only [LTree.node.sizeOf_spec]; omega
        obtain ⟨hf1, hsz1, hst1, hb1, _⟩ := storeSh_sound (s0.get i) base hm0 (lt := x)
        exact ⟨hf1, hsz1, hst1, fun j hj => hb1 j fun o' n' i' hxl => by
          obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx; exact hj o' n' i' (by rw [LTree.HasLeaf]; exact ⟨k, hk, hxl⟩)⟩
    cases s with
    | one x =>
      obtain ⟨hpo, hsp⟩ := storeSh_one_sound (lt := .node xs) (x := x) hf (hfold_node (.one x))
      cases hsp0 : (LTree.node xs).span <;> simp only [hsp0] at hpo hsp ⊢ <;> exact ⟨hpo.1, hpo.2.1, hpo.2.2.1, hpo.2.2.2, hsp⟩
    | many ys =>
      cases hsp : (LTree.node xs).span with
      | none => dsimp only; exact storeSh_post_many (hfold_node (.many ys))
      | some _ =>
        dsimp only
        refine storeSh_post_many (storeSh_many_if_sound (lt := .node xs) hf (hfold_node (.many ys)) fun _ hall => ?_)
        rw [Array.all_eq_true] at hall
        exact ⟨fun i hi => by
            have := hall i hi; cases hx : xs[i] with
            | leaf o n int => exact ⟨o, n, int, rfl⟩
            | _ => simp [hx] at this,
          fun i hi _ _ _ _ _ _ h1 h2 => ltree_node_span_cont hsp hi h1 h2,
          fun j hj i hi o' n' i' hli =>
            hj o' n' i' (by rw [LTree.HasLeaf]; exact ⟨i, hi, by rw [hli]; simp [LTree.HasLeaf]⟩)⟩
termination_by _ lt => sizeOf lt


theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    forIn (m := Id) l init (fun x acc => ForInStep.yield (f acc x)) = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp only [Bind.bind, List.foldl_cons]
    exact ih (f init x)

theorem forIn_range_eq_foldl {α : Type} (m : Nat) (init : α) (f : α → Nat → α) :
    forIn (m := Id) [:m] init (fun i acc => ForInStep.yield (f acc i)) =
      (List.range' 0 m).foldl f init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
  have hst : ([:m] : Std.Legacy.Range).start = 0 := rfl
  have hsp : ([:m] : Std.Legacy.Range).step = 1 := rfl
  rw [hsz, hst, hsp]
  exact list_forIn_yield_eq_foldl (List.range' 0 m 1) init f

theorem forIn_range_congr {β : Type} (r : Std.Legacy.Range) (init : β)
    (f g : Nat → β → Id (ForInStep β)) (h : ∀ i b, f i b = g i b) :
    forIn r init f = forIn r init g := by
  congr; funext i b; exact h i b


end AIRLean.Sem.MemShadowSound
