import AIRLean.Sem.ShadowSound
import AIRLean.Sem.CollSh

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

/-! ## Byte-array primitives -/

theorem byteAt_eq (b : ByteArray) (i : Nat) :
    byteAt b i = if h : i < b.size then b.data[i] else 0 := by
  unfold byteAt
  split
  · rfl
  · rfl

theorem byteAt_eq_get! (b : ByteArray) (i : Nat) : byteAt b i = b.get! i := by
  cases b with
  | mk a =>
    rw [byteAt_eq, Paged.get!_mk]
    simp only [ByteArray.size]
    by_cases h : i < a.size <;> simp [h]

theorem byteAt_copySlice (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (destOff len j : Nat)
    (hd : destOff ≤ dest.size) (hs : srcOff + len ≤ src.size) :
    (src.copySlice srcOff dest destOff len false).size = max dest.size (destOff + len) ∧
    byteAt (src.copySlice srcOff dest destOff len false) j =
      if destOff ≤ j ∧ j < destOff + len then byteAt src (srcOff + (j - destOff))
      else byteAt dest j := by
  simp only [ByteArray.size] at hd hs
  have h1 : min destOff dest.data.size = destOff := by omega
  have h2 : min len (src.data.size - srcOff) = len := by omega
  have h3 : min (srcOff + len) src.data.size - srcOff = len := by omega
  have hsz : (src.copySlice srcOff dest destOff len false).size = max dest.size (destOff + len) := by
    simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract,
      Nat.sub_zero, h1, h2, h3]
    omega
  refine ⟨hsz, ?_⟩
  rw [byteAt_eq, byteAt_eq, byteAt_eq]
  simp only [ByteArray.copySlice, ByteArray.size] at hsz ⊢
  by_cases hrange : destOff ≤ j ∧ j < destOff + len
  · simp only [hrange, and_self, ite_true]
    have hj_lt : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
        dest.data.extract (destOff + min len (src.data.size - srcOff))).size := by
      rw [hsz]; omega
    have hj_src : srcOff + (j - destOff) < src.data.size := by omega
    simp only [hj_lt, hj_src, ↓reduceDIte]
    rw [Array.getElem_append_left (by simp only [ByteArray.size, Array.size_append, Array.size_extract, Nat.sub_zero]; omega)]
    rw [Array.getElem_append_right (by simp only [ByteArray.size, Array.size_extract, Nat.sub_zero]; omega)]
    simp only [Array.size_extract, Nat.sub_zero, h1, Array.getElem_extract]
  · simp only [hrange, ite_false]
    by_cases hlo : j < destOff
    · have hj_lt : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
          dest.data.extract (destOff + min len (src.data.size - srcOff))).size := by
        rw [hsz]; omega
      have hj_d : j < dest.data.size := by omega
      simp only [hj_lt, hj_d, ↓reduceDIte]
      rw [Array.getElem_append_left (by simp only [ByteArray.size, Array.size_append, Array.size_extract, Nat.sub_zero]; omega)]
      rw [Array.getElem_append_left (by simp only [ByteArray.size, Array.size_extract, Nat.sub_zero]; omega)]
      simp [Array.getElem_extract]
    · by_cases hhi : j < dest.data.size
      · have hj_ge : destOff + len ≤ j := by omega
        have hj_lt : j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
            dest.data.extract (destOff + min len (src.data.size - srcOff))).size := by
          rw [hsz]; omega
        simp only [hj_lt, hhi, ↓reduceDIte]
        rw [Array.getElem_append_right (by simp only [ByteArray.size, Array.size_append, Array.size_extract, Nat.sub_zero]; omega)]
        simp only [ByteArray.size, Array.size_append, Array.size_extract, Nat.sub_zero, h1, h2, h3, Array.getElem_extract]
        congr 1; omega
      · have hj_nlt : ¬ j < (dest.data.extract 0 destOff ++ src.data.extract srcOff (srcOff + len) ++
            dest.data.extract (destOff + min len (src.data.size - srcOff))).size := by
          rw [hsz]; omega
        simp only [hj_nlt, hhi, ↓reduceDIte]

theorem byteAt_extract (a : ByteArray) (b e j : Nat) (hbe : b ≤ e) (he : e ≤ a.size) :
    (a.extract b e).size = e - b ∧
    byteAt (a.extract b e) j = if j < e - b then byteAt a (b + j) else 0 := by
  have hc := byteAt_copySlice a b ByteArray.empty 0 (e - b) j (by simp [ByteArray.size]) (by omega)
  have hdef : a.extract b e = a.copySlice b ByteArray.empty 0 (e - b) false := rfl
  rw [hdef]
  have hempty : ByteArray.empty.size = 0 := rfl
  refine ⟨by rw [hc.1, hempty]; omega, ?_⟩
  rw [hc.2]
  simp only [Nat.zero_le, Nat.zero_add, true_and, Nat.sub_zero]
  by_cases hj : j < e - b
  · simp [hj]
  · simp [hj, byteAt_eq, hempty]

private theorem fillBytesGo_spec (v : UInt8) (n : Nat) (b : ByteArray)
    (hpos : 0 < b.size) (hle : b.size ≤ n)
    (hall : ∀ j, j < b.size → byteAt b j = v) :
    (fillBytesGo n b).size = n ∧
    ∀ j, byteAt (fillBytesGo n b) j = if j < n then v else 0 := by
  unfold fillBytesGo
  by_cases hlt : b.size < n
  · have hc : 0 < b.size ∧ b.size < n := ⟨hpos, hlt⟩
    simp only [hc, and_self, ↓reduceDIte]
    have hcopy := byteAt_copySlice b 0 b b.size (min b.size (n - b.size))
    have hsz : (b.copySlice 0 b b.size (min b.size (n - b.size)) false).size = b.size + min b.size (n - b.size) := by
      have := (hcopy 0 (Nat.le_refl _) (by omega)).1
      omega
    have hpos' : 0 < (b.copySlice 0 b b.size (min b.size (n - b.size)) false).size := by omega
    have hle' : (b.copySlice 0 b b.size (min b.size (n - b.size)) false).size ≤ n := by omega
    have hall' : ∀ j, j < (b.copySlice 0 b b.size (min b.size (n - b.size)) false).size →
        byteAt (b.copySlice 0 b b.size (min b.size (n - b.size)) false) j = v := by
      intro j hj
      rw [(hcopy j (Nat.le_refl _) (by omega)).2]
      split
      · exact hall (0 + (j - b.size)) (by omega)
      · exact hall j (by omega)
    exact fillBytesGo_spec v n _ hpos' hle' hall'
  · have hc : ¬ (0 < b.size ∧ b.size < n) := fun h => hlt h.2
    simp only [hc, ↓reduceDIte]
    have heq : b.size = n := by omega
    refine ⟨heq, fun j => ?_⟩
    by_cases hj : j < n
    · simp only [hj, ite_true]; exact hall j (by omega)
    · simp only [hj, ite_false]; rw [byteAt_eq]; simp [show ¬ j < b.size by omega]
termination_by n - b.size
decreasing_by
  simp only [ByteArray.copySlice, ByteArray.size, Array.size_append, Array.size_extract] at hlt hpos ⊢
  omega

theorem size_fillBytes (v : UInt8) (n : Nat) : (fillBytes v n).size = n := by
  unfold fillBytes
  split
  · next h0 => simp only [beq_iff_eq] at h0; subst h0; rfl
  · next hne =>
    have hpos : 0 < n := by simp only [beq_iff_eq] at hne; omega
    exact (fillBytesGo_spec v n (ByteArray.mk #[v]) (by simp [ByteArray.size]) (by simp [ByteArray.size]; omega)
      fun j hj => by
        simp only [ByteArray.size, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add] at hj
        have : j = 0 := by omega
        subst this; rfl).1

/-- Byte `i` of `fillBytes v n` is `v` inside `[0, n)` and `0` outside. -/
theorem byteAt_fillBytes (v : UInt8) (n i : Nat) :
    byteAt (fillBytes v n) i = if i < n then v else 0 := by
  unfold fillBytes
  split
  · next h0 => simp only [beq_iff_eq] at h0; subst h0; simp [byteAt_eq, ByteArray.size]
  · next hne =>
    have hpos : 0 < n := by simp only [beq_iff_eq] at hne; omega
    exact (fillBytesGo_spec v n (ByteArray.mk #[v]) (by simp [ByteArray.size]) (by simp [ByteArray.size]; omega)
      fun j hj => by
        simp only [ByteArray.size, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add] at hj
        have : j = 0 := by omega
        subst this; rfl).2 i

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
      simp [h1, h2, huget]; intro; omega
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
  have h1 := USize.lt_iff_toNat_lt.1 h.1
  have h2 := usize_succ_toNat h.1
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
    let x := byteAt st i
    let px' := if x == px then px else x
    let pat' := if x == px then pat else fillBytes x 4096
    let fill' := if x == px then fill else fillBytes ((x &&& keep) ||| set) 4096
    have hpat' : pat' = fillBytes px' 4096 := by
      dsimp only [px', pat']; split
      · exact hpat
      · rfl
    have hfill' : fill' = fillBytes ((px' &&& keep) ||| set) 4096 := by
      dsimp only [px', fill']; split
      · exact hfill
      · rfl
    have hstep : ∃ st' : ByteArray,
        st' = (if st.extract i (i + 4096) == pat' then fill'.copySlice 0 st i 4096 else
          setGo st i.toUSize (i + 4096).toUSize keep set) ∧
        st'.size = st.size ∧
        ∀ j, byteAt st' j =
          if i ≤ j ∧ j < i + 4096 then (byteAt st j &&& keep) ||| set else byteAt st j := by
      refine ⟨_, rfl, ?_⟩
      by_cases heq : (st.extract i (i + 4096) == pat') = true
      · simp only [heq, ite_true]
        have hce := byteAt_copySlice fill' 0 st i 4096
        have hfsz : fill'.size = 4096 := by rw [hfill', size_fillBytes]
        have hcopy_sz : (fill'.copySlice 0 st i 4096 false).size = st.size := by
          have := (hce 0 (by omega) (by rw [hfsz]; omega)).1
          omega
        refine ⟨hcopy_sz, fun j => ?_⟩
        have hcj := (hce j (by omega) (by rw [hfsz]; omega)).2
        change byteAt (fill'.copySlice 0 st i 4096 false) j = _
        rw [hcj]
        by_cases hr : i ≤ j ∧ j < i + 4096
        · simp only [hr, and_self, ite_true]
          rw [hfill', byteAt_fillBytes, ite_eq_left_of_eq_true _ _ (eq_true (by omega : 0 + (j - i) < 4096))]
          have heq' : st.extract i (i + 4096) = pat' := byteArray_beq_eq heq
          have hxj : byteAt st j = px' := by
            have he := (byteAt_extract st i (i + 4096) (j - i) (by omega) (by omega)).2
            rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : j - i < i + 4096 - i)),
              show i + (j - i) = j by omega] at he
            rw [← he, heq', hpat', byteAt_fillBytes,
              ite_eq_left_of_eq_true _ _ (eq_true (by omega : j - i < 4096))]
          rw [hxj]
        · simp [hr]
      · simp only [heq, Bool.false_eq_true, ite_false]
        have hsg := setGo_spec st i.toUSize (i + 4096).toUSize keep set
          (by rw [toUSize_toNat (by omega)]; omega)
        rw [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
        exact hsg
    obtain ⟨st', hst'_def, hst'_sz, hst'_byte⟩ := hstep
    have hrec := setBlocks_spec st' (i + 4096) stop keep set px' pat' fill'
      (by omega) (by omega) (by omega) hpat' hfill'
    have hcombine : ∀ (px0 : UInt8) (pat0 fill0 st0 : ByteArray),
        px0 = px' → pat0 = pat' → fill0 = fill' → st0 = st' →
        (setBlocks st0 (i + 4096) stop keep set px0 pat0 fill0).size = st.size ∧
        ∀ j, byteAt (setBlocks st0 (i + 4096) stop keep set px0 pat0 fill0) j =
          if i ≤ j ∧ j < stop then (byteAt st j &&& keep) ||| set else byteAt st j := by
      rintro _ _ _ _ rfl rfl rfl rfl
      refine ⟨by rw [hrec.1, hst'_sz], fun j => ?_⟩
      rw [hrec.2 j, hst'_byte j]
      by_cases h1 : i + 4096 ≤ j ∧ j < stop
      · have h2 : ¬ j < i + 4096 := by omega
        have h3 : i ≤ j ∧ j < stop := by omega
        simp [h1, h2, h3]
      · by_cases h2 : i ≤ j ∧ j < i + 4096
        · have h1' : ¬ i + 4096 ≤ j := by omega
          have h3 : i ≤ j ∧ j < stop := by omega
          simp [h1', h2, h3]
        · have h3 : ¬ (i ≤ j ∧ j < stop) := by omega
          simp [h1, h2, h3]
    have hres_main : ∀ (p : UInt8 × ByteArray × ByteArray),
        p = (px', pat', fill') →
        let st0 := if st.extract i (i + 4096) == p.2.1 then p.2.2.copySlice 0 st i 4096
          else setGo st i.toUSize (i + 4096).toUSize keep set
        (setBlocks st0 (i + 4096) stop keep set p.1 p.2.1 p.2.2).size = st.size ∧
        ∀ j, byteAt (setBlocks st0 (i + 4096) stop keep set p.1 p.2.1 p.2.2) j =
          if i ≤ j ∧ j < stop then (byteAt st j &&& keep) ||| set else byteAt st j := by
      rintro ⟨px0, pat0, fill0⟩ hp
      injection hp with h1 h2; injection h2 with h2' h3'
      exact hcombine px0 pat0 fill0 _ h1 h2' h3' (by rw [h2', h3', hst'_def])
    exact hres_main (if x == px then (px, pat, fill)
        else (x, fillBytes x 4096, fillBytes ((x &&& keep) ||| set) 4096))
      (by cases hx : (x == px) <;> simp only [px', pat', fill', hx, ite_true, ite_false, Bool.false_eq_true])
  · next hlt =>
    have hsg := setGo_spec st i.toUSize stop.toUSize keep set
      (by rw [toUSize_toNat (by omega)]; omega)
    rw [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
    exact hsg
termination_by stop - i
decreasing_by omega

theorem size_setBytes (st : ByteArray) (lo hi : Nat) (keep set : UInt8)
    (hus : st.size < USize.size) :
    (setBytes st lo hi keep set).size = st.size := by
  unfold setBytes
  dsimp only
  split
  · next hlt =>
    split
    · exact (setGo_spec st lo.toUSize (min hi st.size).toUSize keep set
        (by rw [toUSize_toNat (by omega)]; omega)).1
    · exact (setBlocks_spec st lo (min hi st.size) keep set (byteAt st lo)
        (fillBytes (byteAt st lo) 4096) (fillBytes ((byteAt st lo &&& keep) ||| set) 4096)
        (by omega) (Nat.min_le_right _ _) hus rfl rfl).1
  · rfl

/-- `setBytes` updates exactly the bytes in `[lo, min hi st.size)` by `(b &&& keep) ||| set`. -/
theorem byteAt_setBytes (st : ByteArray) (lo hi : Nat) (keep set : UInt8) (j : Nat)
    (hus : st.size < USize.size) :
    byteAt (setBytes st lo hi keep set) j =
      if lo ≤ j ∧ j < min hi st.size then (byteAt st j &&& keep) ||| set else byteAt st j := by
  unfold setBytes
  dsimp only
  split
  · next hlt =>
    split
    · have hsg := setGo_spec st lo.toUSize (min hi st.size).toUSize keep set
        (by rw [toUSize_toNat (by omega)]; omega)
      rw [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
      exact hsg.2 j
    · exact (setBlocks_spec st lo (min hi st.size) keep set (byteAt st lo)
        (fillBytes (byteAt st lo) 4096) (fillBytes ((byteAt st lo &&& keep) ||| set) 4096)
        (by omega) (Nat.min_le_right _ _) hus rfl rfl).2 j
  · next hge =>
    have hn : ¬ (lo ≤ j ∧ j < min hi st.size) := by omega
    simp [hn]

private theorem u8_or_and_eq_zero (a b m : UInt8) :
    ((a ||| b) &&& m = 0) ↔ (a &&& m = 0 ∧ b &&& m = 0) := by
  constructor
  · intro h
    constructor
    · apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
        UInt8.toBitVec_zero, BitVec.getLsbD_zero] at this ⊢
      cases ha : a.toBitVec.getLsbD k <;> cases hm : m.toBitVec.getLsbD k <;> simp_all
    · apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
        UInt8.toBitVec_zero, BitVec.getLsbD_zero] at this ⊢
      cases hb : b.toBitVec.getLsbD k <;> cases hm : m.toBitVec.getLsbD k <;> simp_all
  · rintro ⟨ha, hb⟩
    apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) ha
    have h2 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) hb
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
      UInt8.toBitVec_zero, BitVec.getLsbD_zero] at h1 h2 ⊢
    cases hm : m.toBitVec.getLsbD k <;> simp_all

private theorem u8_and_eq_self_iff (a b m : UInt8) :
    ((a &&& b) &&& m = m) ↔ (a &&& m = m ∧ b &&& m = m) := by
  constructor
  · intro h
    constructor
    · apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at this ⊢
      cases ha : a.toBitVec.getLsbD k <;> cases hm : m.toBitVec.getLsbD k <;> simp_all
    · apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) h
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at this ⊢
      cases hb : b.toBitVec.getLsbD k <;> cases hm : m.toBitVec.getLsbD k <;> simp_all
  · rintro ⟨ha, hb⟩
    apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) ha
    have h2 := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) hb
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at h1 h2 ⊢
    cases hm : m.toBitVec.getLsbD k <;> simp_all

private theorem bit_lt8_ff (k : Nat) (hk : k < 8) : (255#32).getLsbD k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bit_ge8_ff (k : Nat) (hk : k < 8) : (255#32).getLsbD (8 + k) = false := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem scanStep_low (acc : UInt32) (x : UInt8) :
    ((acc ||| x.toUInt32) &&& ((0xFF : UInt32) ||| (x.toUInt32 <<< 8))).toUInt8 = acc.toUInt8 ||| x := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt8.toBitVec_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl]
  have hk32 : k < 32 := by omega
  rw [bit_lt8_ff k hk]
  simp [hk, hk32]

private theorem scanStep_high (acc : UInt32) (x : UInt8) :
    (((acc ||| x.toUInt32) &&& ((0xFF : UInt32) ||| (x.toUInt32 <<< 8))) >>> 8).toUInt8 =
      (acc >>> 8).toUInt8 &&& x := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32, UInt8.toBitVec_and,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl,
    show (8 : UInt32).toBitVec % 32 = (8#32 : BitVec 32) from rfl,
    show ∀ y : BitVec 32, y >>> (8#32 : BitVec 32) = y >>> 8 from fun _ => rfl,
    show ∀ y : BitVec 32, y <<< (8#32 : BitVec 32) = y <<< 8 from fun _ => rfl]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hge : ¬ (8 + k < 8) := by omega
  have hk32 : k < 32 := by omega
  have hlt32 : 8 + k < 32 := by omega
  have hsub : 8 + k - 8 = k := by omega
  have hx8 : x.toBitVec.getLsbD (8 + k) = false := by
    rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
  rw [bit_ge8_ff k hk, hx8]
  simp [hk, hk32, hge, hlt32, hsub]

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
    constructor
    · intro m
      rw [hnext.1 m, scanStep_low, hx, u8_or_and_eq_zero, hsucc]
      constructor
      · rintro ⟨⟨ha, hi⟩, hrest⟩
        refine ⟨ha, fun j hj1 hj2 => ?_⟩
        by_cases e : j = i.toNat
        · subst e; exact hi
        · exact hrest j (by omega) hj2
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall i.toNat (Nat.le_refl _) hlt⟩, fun j hj1 hj2 => hall j (by omega) hj2⟩
    · intro m
      rw [hnext.2 m, scanStep_high, hx, u8_and_eq_self_iff, hsucc]
      constructor
      · rintro ⟨⟨ha, hi⟩, hrest⟩
        refine ⟨ha, fun j hj1 hj2 => ?_⟩
        by_cases e : j = i.toNat
        · subst e; exact hi
        · exact hrest j (by omega) hj2
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall i.toNat (Nat.le_refl _) hlt⟩, fun j hj1 hj2 => hall j (by omega) hj2⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hge : stop.toNat ≤ i.toNat := by
      cases Nat.lt_or_ge i.toNat stop.toNat with
      | inl hlt => exfalso; exact h ⟨USize.lt_iff_toNat_lt.2 hlt, by omega⟩
      | inr hge => exact hge
    exact ⟨fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩,
           fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩⟩
termination_by stop.toNat - i.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.1 h.1
  have h2 := usize_succ_toNat h.1
  omega

private theorem and_ff_low (acc : UInt32) : (acc &&& 0xFF).toUInt8 = acc.toUInt8 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl]
  rw [bit_lt8_ff k hk]; simp [hk]

private theorem and_ff_high (acc : UInt32) : ((acc &&& 0xFF) >>> 8).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and,
    UInt8.toBitVec_zero, BitVec.getLsbD_zero,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl,
    show (8 : UInt32).toBitVec % 32 = (8#32 : BitVec 32) from rfl,
    show ∀ y : BitVec 32, y >>> (8#32 : BitVec 32) = y >>> 8 from fun _ => rfl]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  rw [bit_ge8_ff k hk]; simp [hk]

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
    · simp only [hhi, ite_true]
      have hlo : lo < st.size := by omega
      have hmin : min hi st.size = hi := by omega
      simp only [hlo, ite_true, hmin]
      have hsg := scanGo_spec st lo.toUSize hi.toUSize acc (by rw [toUSize_toNat (by omega)]; exact hhi)
      rw [toUSize_toNat (by omega), toUSize_toNat (by omega)] at hsg
      exact hsg
    · simp only [hhi, ite_false]
      have hmin : min hi st.size = st.size := by omega
      by_cases hlo : lo < st.size
      · simp only [hlo, ite_true, hmin]
        have hsg := scanGo_spec st lo.toUSize st.size.toUSize (acc &&& 0xFF)
          (by rw [toUSize_toNat hus]; exact Nat.le_refl _)
        rw [toUSize_toNat (by omega), toUSize_toNat hus] at hsg
        constructor
        · intro m
          rw [hsg.1 m, and_ff_low]
          constructor
          · rintro ⟨ha, hrest⟩
            refine ⟨ha, fun j hj1 hj2 => ?_⟩
            by_cases hjs : j < st.size
            · exact hrest j hj1 hjs
            · rw [byteAt_eq]; simp [hjs]
          · rintro ⟨ha, hall⟩
            exact ⟨ha, fun j hj1 hj2 => hall j hj1 (by omega)⟩
        · intro m
          rw [hsg.2 m, and_ff_high]
          constructor
          · rintro ⟨hm0, _⟩
            have hm : m = 0 := by simpa using hm0.symm
            subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
          · rintro ⟨_, hall⟩
            have h0 := hall st.size (by omega) (by omega)
            rw [byteAt_eq] at h0; simp only [Nat.lt_irrefl, dite_false] at h0
            have hm : m = 0 := by simpa using h0.symm
            subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
      · simp only [hlo, ite_false]
        constructor
        · intro m
          rw [and_ff_low]
          constructor
          · intro ha
            refine ⟨ha, fun j hj1 _ => ?_⟩
            rw [byteAt_eq]; simp [show ¬ j < st.size by omega]
          · exact fun ha => ha.1
        · intro m
          rw [and_ff_high]
          constructor
          · intro hm0
            have hm : m = 0 := by simpa using hm0.symm
            subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
          · rintro ⟨_, hall⟩
            have h0 := hall lo (Nat.le_refl _) hlt
            rw [byteAt_eq] at h0; simp only [hlo, dite_false] at h0
            have hm : m = 0 := by simpa using h0.symm
            subst hm; simp
  · simp only [hlt, ite_false]
    exact ⟨fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩,
           fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩⟩

/-! ## Paged byte-store scan and set -/

private theorem foldl_pagedScan_spec (p : Paged) (segs : List (Nat × Nat × Nat)) (acc : UInt32)
    (hp : p.page < USize.size) :
    (∀ m : UInt8, ((segs.foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc) acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ k a b, (k, a, b) ∈ segs → ∀ o, a ≤ o → o < b → (byteAt (p.cur k) o &&& m = 0)) ∧
    (∀ m : UInt8, (((segs.foldl (fun acc (k, a, b) => scanBytes (p.cur k) a b acc) acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ k a b, (k, a, b) ∈ segs → ∀ o, a ≤ o → o < b → (byteAt (p.cur k) o &&& m = m)) := by
  induction segs generalizing acc with
  | nil =>
    exact ⟨fun m => ⟨fun h => ⟨h, fun _ _ _ hm => nomatch hm⟩, fun h => h.1⟩,
           fun m => ⟨fun h => ⟨h, fun _ _ _ hm => nomatch hm⟩, fun h => h.1⟩⟩
  | cons s rest ih =>
    obtain ⟨k0, a0, b0⟩ := s
    have hcur_us : (p.cur k0).size < USize.size := by rw [Paged.cur_size]; omega
    have hstep := scanBytes_spec (p.cur k0) a0 b0 acc hcur_us
    have hrec := ih (scanBytes (p.cur k0) a0 b0 acc)
    constructor
    · intro m
      simp only [List.foldl_cons]
      rw [hrec.1 m, hstep.1 m]
      constructor
      · rintro ⟨⟨ha, h0⟩, hrest⟩
        refine ⟨ha, fun k a b hm o ho1 ho2 => ?_⟩
        rcases List.mem_cons.1 hm with he | hm
        · injection he with hk hrest'; injection hrest' with ha' hb'
          subst hk; subst ha'; subst hb'; exact h0 o ho1 ho2
        · exact hrest k a b hm o ho1 ho2
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall k0 a0 b0 List.mem_cons_self⟩,
               fun k a b hm => hall k a b (List.mem_cons_of_mem _ hm)⟩
    · intro m
      simp only [List.foldl_cons]
      rw [hrec.2 m, hstep.2 m]
      constructor
      · rintro ⟨⟨ha, h0⟩, hrest⟩
        refine ⟨ha, fun k a b hm o ho1 ho2 => ?_⟩
        rcases List.mem_cons.1 hm with he | hm
        · injection he with hk hrest'; injection hrest' with ha' hb'
          subst hk; subst ha'; subst hb'; exact h0 o ho1 ho2
        · exact hrest k a b hm o ho1 ho2
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall k0 a0 b0 List.mem_cons_self⟩,
               fun k a b hm => hall k a b (List.mem_cons_of_mem _ hm)⟩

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
      have hj_lt : k * p.page + o < p.size := by omega
      have hdiv : (k * p.page + o) / p.page = k := by
        rw [Nat.mul_comm, Nat.mul_add_div hwf.1, Nat.div_eq_of_lt (by omega)]; omega
      have hmod : (k * p.page + o) % p.page = o := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [Paged.get, ite_eq_left hj_lt, hdiv, hmod, byteAt_eq_get!]
    constructor
    · intro m
      rw [hfold.1 m]
      have hacc_low : (if hi ≤ p.size then acc else acc &&& 0xFF).toUInt8 = acc.toUInt8 := by
        split
        · rfl
        · exact and_ff_low acc
      rw [hacc_low]
      constructor
      · rintro ⟨ha, hsegs⟩
        refine ⟨ha, fun j hj1 hj2 => ?_⟩
        by_cases hjp : j < p.size
        · obtain ⟨a, b, hm, ha', hb'⟩ := Paged.segs_covers p.page lo (min hi p.size) j hwf.1 hj1 (by omega)
          have h1 := hsegs (j / p.page) a b hm (j % p.page) ha' hb'
          rw [hbyte_cur _ _ _ _ hm ha' hb'] at h1
          have heq : j / p.page * p.page + j % p.page = j := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod j p.page
          rwa [heq] at h1
        · simp [Paged.get, hjp]
      · rintro ⟨ha, hall⟩
        refine ⟨ha, fun k a b hm o ho1 ho2 => ?_⟩
        have hseg := Paged.mem_segs p.page lo (min hi p.size) k a b hm
        rw [hbyte_cur k a b o hm ho1 ho2]
        exact hall (k * p.page + o) (by omega) (by omega)
    · intro m
      rw [hfold.2 m]
      by_cases hhi : hi ≤ p.size
      · simp only [hhi, ite_true]
        constructor
        · rintro ⟨ha, hsegs⟩
          refine ⟨ha, fun j hj1 hj2 => ?_⟩
          obtain ⟨a, b, hm, ha', hb'⟩ := Paged.segs_covers p.page lo (min hi p.size) j hwf.1 hj1 (by omega)
          have h1 := hsegs (j / p.page) a b hm (j % p.page) ha' hb'
          rw [hbyte_cur _ _ _ _ hm ha' hb'] at h1
          have heq : j / p.page * p.page + j % p.page = j := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod j p.page
          rwa [heq] at h1
        · rintro ⟨ha, hall⟩
          refine ⟨ha, fun k a b hm o ho1 ho2 => ?_⟩
          have hseg := Paged.mem_segs p.page lo (min hi p.size) k a b hm
          rw [hbyte_cur k a b o hm ho1 ho2]
          exact hall (k * p.page + o) (by omega) (by omega)
      · simp only [hhi, ite_false, and_ff_high]
        constructor
        · rintro ⟨hm0, _⟩
          have hm : m = 0 := by simpa using hm0.symm
          subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
        · rintro ⟨_, hall⟩
          have h0 := hall (max lo p.size) (Nat.le_max_left _ _) (by omega)
          simp only [Paged.get, show ¬ max lo p.size < p.size by omega, ite_false] at h0
          have hm : m = 0 := by simpa using h0.symm
          subst hm; exact ⟨by simp, fun _ _ _ _ _ _ _ => by simp⟩
  · simp only [hlt, ite_false]
    exact ⟨fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩,
           fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩⟩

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
  · simp only [ho, Bool.false_eq_true, ite_false]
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
  simp only [MemSh.byte, hsr.1.1, hsr.1.2.1, hf.1, hf.2.1] at hb ⊢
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
  simp only [bne_iff_ne]
  constructor
  · intro hne
    apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, hf k hk]
    by_cases e : k = pos
    · subst e
      simp only [decide_true, Bool.and_true]
      cases hx : x.toBitVec.getLsbD k
      · exfalso; apply hne
        apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, hf j hj, UInt8.toBitVec_zero, BitVec.getLsbD_zero]
        by_cases ej : j = k
        · subst ej; simp [hx]
        · simp [ej]
      · rfl
    · simp [e]
  · intro heq hz
    rw [heq] at hz
    have := congrArg (fun y : UInt8 => y.toBitVec.getLsbD pos) hz
    rw [hf pos hpos] at this
    simp at this

private theorem u8_and_fInit_iff (x : UInt8) : (x &&& fInit != 0) = true ↔ x &&& fInit = fInit :=
  u8_and_bit_iff x 0 (by decide) fInit fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem u8_and_fBad_iff (x : UInt8) : (x &&& fBad != 0) = true ↔ x &&& fBad = fBad :=
  u8_and_bit_iff x 3 (by decide) fBad fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ff00_low : (0xFF00 : UInt32).toUInt8 = 0 := by decide
private theorem ff00_high : ((0xFF00 : UInt32) >>> 8).toUInt8 = 0xFF := by decide

private theorem scan_init_any {m : MemSh} (hf : m.Flat) (off n : Nat) (mask : UInt8) :
    ((m.scan off (off + n) 0xFF00).toUInt8 &&& mask = 0) ↔
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& mask = 0) := by
  rw [memSh_scan_flat hf]
  have hs := (scanBytes_spec m.st off (off + n) 0xFF00 hf.2.2).1 mask
  rw [hs, ff00_low]
  simp only [UInt8.zero_and, true_and]
  constructor
  · intro h j h1 h2; rw [memSh_byte_flat hf]; exact h j h1 h2
  · intro h j h1 h2; rw [← memSh_byte_flat hf]; exact h j h1 h2

private theorem scan_init_all {m : MemSh} (hf : m.Flat) (off n : Nat) (mask : UInt8) :
    (((m.scan off (off + n) 0xFF00) >>> 8).toUInt8 &&& mask = mask) ↔
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& mask = mask) := by
  rw [memSh_scan_flat hf]
  have hs := (scanBytes_spec m.st off (off + n) 0xFF00 hf.2.2).2 mask
  rw [hs, ff00_high]
  have hff : (0xFF : UInt8) &&& mask = mask := by
    apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [hff]
  simp only [true_and]
  constructor
  · intro h j h1 h2; rw [memSh_byte_flat hf]; exact h j h1 h2
  · intro h j h1 h2; rw [← memSh_byte_flat hf]; exact h j h1 h2

/-- When `MemSh.load` returns exact bits, every loaded byte is free of `fGen` and `fApx`, and
when no `fBad` byte is present every loaded byte is initialized and not stale. -/
theorem memSh_load_bitsExact {m : MemSh} (hf : m.Flat) {off n line : Nat} {int : Bool}
    (h : (m.load off n line int).bitsExact = true) :
    (∀ j, off ≤ j → j < off + n → (m.byte j &&& (fGen ||| fApx) == 0)) ∧
    (((m.scan off (off + n) 0xFF00).toUInt8 &&& fBad == 0) →
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& fInit != 0) ∧ (m.byte j &&& fStale == 0)) := by
  unfold MemSh.load at h
  dsimp only at h
  have hlvl_exact : ∀ (any : UInt8),
      ((if any &&& fGen != 0 then Lvl.gen else .exact).join
        (if any &&& fApx != 0 then .apx else .exact)) = .exact →
      any &&& fGen = 0 ∧ any &&& fApx = 0 := by
    intro any hl
    by_cases hg : (any &&& fGen != 0) = true
    · simp only [hg, ite_true] at hl
      cases ha : (any &&& fApx != 0) <;> simp [ha, Lvl.join] at hl
    · by_cases ha : (any &&& fApx != 0) = true
      · simp only [hg, Bool.false_eq_true, ite_false, ha, ite_true, Lvl.join] at hl
        cases hl
      · exact ⟨by simpa using hg, by simpa using ha⟩
  have hga : (m.scan off (off + n) 0xFF00).toUInt8 &&& fGen = 0 ∧
      (m.scan off (off + n) 0xFF00).toUInt8 &&& fApx = 0 := by
    apply hlvl_exact
    split at h
    · simp only [Sh.bitsExact, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    · split at h
      · simp [Sh.bitsExact, Kind.varies, Option.all_some] at h
      · split at h
        · simp only [Sh.bitsExact, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
        · simp [Sh.bitsExact, Kind.varies, Option.all_some] at h
  have hgen := (scan_init_any hf off n fGen).1 hga.1
  have hapx := (scan_init_any hf off n fApx).1 hga.2
  constructor
  · intro j h1 h2
    simp only [beq_iff_eq]
    have hg := hgen j h1 h2
    have ha := hapx j h1 h2
    apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1' := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) hg
    have h2' := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) ha
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
      UInt8.toBitVec_zero, BitVec.getLsbD_zero] at h1' h2' ⊢
    cases hb : (m.byte j).toBitVec.getLsbD k <;> simp_all
  · intro hnobad j h1 h2
    have hnb : ¬ ((m.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0) = true := by
      simp only [beq_iff_eq] at hnobad; simp [hnobad]
    simp only [hnb, ite_false] at h
    by_cases hst : ((m.scan off (off + n) 0xFF00).toUInt8 &&& fStale != 0) = true
    · simp [hst, Sh.bitsExact, Kind.varies, Option.all_some] at h
    · have hst0 : (m.scan off (off + n) 0xFF00).toUInt8 &&& fStale = 0 := by simpa using hst
      have hst_j := (scan_init_any hf off n fStale).1 hst0 j h1 h2
      simp only [hst, ite_false] at h
      by_cases hinit : (n == 0 || ((m.scan off (off + n) 0xFF00) >>> 8).toUInt8 &&& fInit != 0) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at hinit
        rcases hinit with rfl | hinit
        · omega
        · have hall := (scan_init_all hf off n fInit).1 ((u8_and_fInit_iff _).1 hinit) j h1 h2
          exact ⟨(u8_and_fInit_iff _).2 hall, by simp [hst_j]⟩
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
  simp only [MemSh.byte, hsr.1.1, hsr.1.2.1, hf.1, hf.2.1] at hb ⊢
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

/-- Loading back `n > 0` bytes stored with `s` inside `m.st.size` yields exact bits only when `s`
itself had exact bits. -/
theorem memSh_store_load_bitsExact {m : MemSh} (hf : m.Flat) {off n line : Nat} {int : Bool} {s : Sh}
    (hn : 0 < n) (hbound : off + n ≤ m.st.size)
    (h : ((m.store off n s).load off n line int).bitsExact = true) :
    s.bitsExact = true := by
  obtain ⟨hfs, _, _, hsb⟩ := memSh_store_byte hf off n s
  have hga := (memSh_load_bitsExact hfs h).1 off (Nat.le_refl _) (by omega)
  simp only [beq_iff_eq] at hga
  rw [hsb off, ite_eq_left (by omega)] at hga
  have hlvl : s.lvl = .exact := by
    cases hl : s.lvl with
    | exact => rfl
    | gen =>
      cases hbi : s.bad.isSome <;>
        (simp only [storeMask, hl, hbi, Lvl.isGen, Lvl.isApx, fInit, fGen, fApx, fBad, ite_true, ite_false, Bool.false_eq_true] at hga; revert hga; decide)
    | apx =>
      cases hbi : s.bad.isSome <;>
        (simp only [storeMask, hl, hbi, Lvl.isGen, Lvl.isApx, fInit, fGen, fApx, fBad, ite_true, ite_false, Bool.false_eq_true] at hga; revert hga; decide)
    | both =>
      cases hbi : s.bad.isSome <;>
        (simp only [storeMask, hl, hbi, Lvl.isGen, Lvl.isApx, fInit, fGen, fApx, fBad, ite_true, ite_false, Bool.false_eq_true] at hga; revert hga; decide)
  cases hbd : s.bad with
  | none => simp [Sh.bitsExact, hlvl, hbd]
  | some b =>
    have hbyte0 : (m.store off n s).byte off &&& fBad = fBad := by
      rw [hsb off, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      simp only [storeMask, hbd, hlvl, Option.isSome_some, Lvl.isGen, Lvl.isApx, fInit, fGen, fApx, fBad,
        ite_true, ite_false, Bool.false_eq_true]
      decide
    have hany_bad : ((m.store off n s).scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0 := by
      rw [bne_iff_ne]
      intro hz
      have := (scan_init_any hfs off n fBad).1 hz off (Nat.le_refl _) (by omega)
      rw [hbyte0] at this; cases this
    have hbad0 : (m.store off n s).bads.get? (off + 0) = some b := memSh_store_bads hbd hn
    have hrange : ∃ r, List.range n = 0 :: r := by
      cases n with
      | zero => omega
      | succ k => exact ⟨(List.range k).map (· + 1), by simp [List.range_succ_eq_map]⟩
    obtain ⟨r, hr⟩ := hrange
    unfold MemSh.load at h
    dsimp only at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hany_bad), hr, List.findSome?_cons] at h
    have hb0_ne : ((m.store off n s).byte (off + 0) &&& fBad != 0) = true := by
      rw [Nat.add_zero, hbyte0]; decide
    simp only [hb0_ne, ite_true, hbad0, Option.map_some, Sh.bitsExact, Bool.and_eq_true,
      beq_iff_eq, Option.all_some] at h
    simp [Sh.bitsExact, hlvl, hbd, h.2]

/-! ## Typed memory shadows (`leafFast`, `loadSh`, `storeSh`, `callWrites`) -/

/-- `leafFast` returns the exact same shadow as `MemSh.load` whenever it fires. -/
theorem leafFast_eq_load {ms : MemSh} (hf : ms.Flat) {off n line : Nat} {int : Bool} {shd : Shd}
    (h : leafFast ms off n = some shd) :
    shd = .one (ms.load off n line int) := by
  unfold leafFast at h
  split at h
  · cases h
  · next hn0 =>
    have hn : 0 < n := by simp only [beq_iff_eq] at hn0; omega
    dsimp only at h
    split at h
    · cases h
    · next hns =>
      unfold MemSh.load
      dsimp only
      split at h
      · next hnb =>
        have hnb' : ¬ ((ms.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0) = true := by
          simp only [beq_iff_eq] at hnb; simp [hnb]
        have hns' : ¬ ((ms.scan off (off + n) 0xFF00).toUInt8 &&& fStale != 0) = true := by
          simp only [Bool.and_eq_true, not_and] at hns
          exact hns hnb
        split at h
        · next hinit =>
          simp only [hnb', hns', hinit, Bool.or_true, ite_false, ite_true]
          injection h with h'; rw [← h']
          cases ((if (ms.scan off (off + n) 0xFF00).toUInt8 &&& fGen != 0 then Lvl.gen else .exact).join
            (if (ms.scan off (off + n) 0xFF00).toUInt8 &&& fApx != 0 then .apx else .exact)) <;> rfl
        · cases h
      · next hbad =>
        have hbad' : ((ms.scan off (off + n) 0xFF00).toUInt8 &&& fBad != 0) = true := by
          simp only [beq_iff_eq] at hbad; exact bne_iff_ne.2 hbad
        split at h
        · next hall_bad =>
          cases hg : ms.bads.get? off with
          | none => rw [hg] at h; cases h
          | some x =>
            rw [hg] at h
            simp only [Option.some.injEq] at h
            rw [← h, ite_eq_left_of_eq_true _ _ (eq_true hbad')]
            have hb0 : ms.byte (off + 0) &&& fBad = fBad :=
              (scan_init_all hf off n fBad).1 ((u8_and_fBad_iff _).1 hall_bad)
                (off + 0) (by omega) (by omega)
            have hrange : ∃ r, List.range n = 0 :: r := by
              cases n with
              | zero => omega
              | succ k => exact ⟨(List.range k).map (· + 1), by simp [List.range_succ_eq_map]⟩
            obtain ⟨r, hr⟩ := hrange
            rw [hr, List.findSome?_cons]
            have hb0' : ms.byte off &&& fBad ≠ 0 := by
              have h0 : off + 0 = off := Nat.add_zero off
              rw [h0] at hb0; rw [hb0]; decide
            rw [Std.HashMap.get?_eq_getElem?] at hg
            simp [hb0', hg]
            cases hp : x.part with
            | none =>
              cases x with
              | mk k l t p loc z =>
                simp only at hp; subst hp
                simp
            | some p =>
              simp [hp]
        · cases h

theorem ltree_span_covers : ∀ {lt : LTree} {lo hi : Nat},
    lt.span = some (lo, hi) → lo ≤ hi ∧ ∀ j, lt.Covers j ↔ lo ≤ j ∧ j < hi
  | .leaf o n _, lo, hi, h => by
    unfold LTree.span at h; injection h with h'; injection h' with h1 h2
    subst h1; subst h2
    refine ⟨by omega, fun j => ?_⟩
    unfold LTree.Covers LTree.HasLeaf
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨o, n, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩
  | .run o n st sz _, lo, hi, h => by
    unfold LTree.span at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq
      injection h with h'; injection h' with h1 h2; subst h1; subst h2
      refine ⟨by omega, fun j => ?_⟩
      unfold LTree.Covers LTree.HasLeaf
      constructor
      · rintro ⟨o', n', i', ⟨k, hk, ho', hn', hi'⟩, h1, h2⟩
        subst o'; subst n'; subst i'
        rw [heq] at h1 h2
        have hmul : (k + 1) * sz ≤ n * sz := Nat.mul_le_mul_right sz (by omega)
        rw [Nat.succ_mul] at hmul; omega
      · rintro ⟨h1, h2⟩
        by_cases hsz : sz = 0
        · subst hsz; simp at h2; omega
        · refine ⟨o + ((j - o) / sz) * st, sz, _, ⟨(j - o) / sz, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          · rw [heq]; have hdiv := Nat.div_add_mod (j - o) sz; rw [Nat.mul_comm] at hdiv; omega
          · rw [heq]; have hdiv := Nat.div_add_mod (j - o) sz
            have hmod := Nat.mod_lt (j - o) (by omega : 0 < sz)
            rw [Nat.mul_comm] at hdiv; omega
    · cases h
  | .node xs, lo, hi, h => by
    unfold LTree.span at h
    split at h
    · next hpos =>
      rw [← Array.foldl_toList] at h
      let step : Option (Nat × Nat) → { x // x ∈ xs } → Option (Nat × Nat) :=
        fun acc ⟨x, _⟩ => match acc, x.span with
          | some (lo, hi), some (lo', hi') => if hi == lo' then some (lo, hi') else none
          | _, _ => none
      have hnone : ∀ (l : List { x // x ∈ xs }), l.foldl step none = none := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      suffices ∀ (l : List { x // x ∈ xs }) (curLo curHi : Nat),
          l.foldl step (some (curLo, curHi)) = some (lo, hi) →
          curLo = lo ∧ curHi ≤ hi ∧
          (∀ j, (∃ p ∈ l, p.1.Covers j) ↔ curHi ≤ j ∧ j < hi) by
        change xs.attach.toList.foldl step (xs[0].span.map fun (lo, _) => (lo, lo)) = some (lo, hi) at h
        cases h0 : xs[0].span with
        | none => rw [h0] at h; simp only [Option.map_none] at h; rw [hnone] at h; cases h
        | some p0 =>
          obtain ⟨lo0, hi0⟩ := p0
          rw [h0] at h; simp only [Option.map_some] at h
          obtain ⟨rfl, hle, hiff⟩ := this xs.attach.toList lo0 lo0 h
          refine ⟨hle, fun j => ?_⟩
          rw [← hiff j]
          unfold LTree.Covers
          constructor
          · rintro ⟨o, n, int, hl, h1, h2⟩
            unfold LTree.HasLeaf at hl
            obtain ⟨k, hk, hlk⟩ := hl
            exact ⟨⟨xs[k], Array.getElem_mem hk⟩, Array.mem_toList_iff.2 (Array.mem_attach xs _), o, n, int, hlk, h1, h2⟩
          · rintro ⟨⟨x, hx⟩, _, o, n, int, hl, h1, h2⟩
            obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
            exact ⟨o, n, int, by unfold LTree.HasLeaf; exact ⟨k, hk, hl⟩, h1, h2⟩
      intro l
      induction l with
      | nil =>
        intro curLo curHi hf
        simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨rfl, Nat.le_refl _, fun j => ⟨(fun ⟨_, hm, _⟩ => nomatch hm), fun ⟨h1, h2⟩ => by omega⟩⟩
      | cons p l ih =>
        intro curLo curHi hf
        simp only [List.foldl_cons, step] at hf
        cases hp : p.1.span with
        | none => rw [hp] at hf; dsimp only at hf; rw [hnone] at hf; cases hf
        | some seg =>
          obtain ⟨lo', hi'⟩ := seg
          rw [hp] at hf; dsimp only at hf
          split at hf
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            obtain ⟨rfl, hle, hiff⟩ := ih curLo hi' hf
            have : sizeOf p.1 < sizeOf (LTree.node xs) := by
              have := Array.sizeOf_lt_of_mem p.2
              simp only [LTree.node.sizeOf_spec]; omega
            obtain ⟨hle_p, hp_cov⟩ := ltree_span_covers hp
            refine ⟨rfl, by omega, fun j => ?_⟩
            constructor
            · rintro ⟨q, hq, hc⟩
              rcases List.mem_cons.1 hq with rfl | hq
              · have := (hp_cov j).1 hc; omega
              · have := (hiff j).1 ⟨q, hq, hc⟩; omega
            · rintro ⟨h1, h2⟩
              by_cases hj : j < hi'
              · exact ⟨p, List.mem_cons_self, (hp_cov j).2 ⟨h1, hj⟩⟩
              · obtain ⟨q, hq, hc⟩ := (hiff j).2 ⟨by omega, h2⟩
                exact ⟨q, List.mem_cons_of_mem _ hq, hc⟩
          · rw [hnone] at hf; cases hf
    · cases h
termination_by lt _ _ _ => sizeOf lt
decreasing_by
  have := Array.sizeOf_lt_of_mem p.2
  simp only [LTree.node.sizeOf_spec]; omega

private theorem opt_beq_eq {α : Type} [BEq α] (h : ∀ a b : α, (a == b) = true → a = b)
    {x y : Option α} (hxy : (x == y) = true) : x = y := by
  cases x <;> cases y
  · rfl
  · cases hxy
  · cases hxy
  · congr 1; exact h _ _ hxy

private theorem bad_beq_eq {a b : Bad} (h : (a == b) = true) : a = b := by
  cases a with
  | mk k1 l1 t1 p1 loc1 z1 =>
    cases b with
    | mk k2 l2 t2 p2 loc2 z2 =>
      simp only [BEq.beq, instBEqBad.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl, hp, hloc, rfl⟩ := h
      have hp' : p1 = p2 := opt_beq_eq (fun _ _ hx => by simpa using hx) hp
      have hloc' : loc1 = loc2 := opt_beq_eq (fun _ _ hx => by simpa using hx) hloc
      subst hp'; subst hloc'; rfl

private theorem sh_beq_eq {a b : Sh} (h : (a == b) = true) : a = b := by
  cases a with
  | mk l1 b1 =>
    cases b with
    | mk l2 b2 =>
      simp only [BEq.beq, instBEqSh.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hb⟩ := h
      congr 1
      exact opt_beq_eq (fun _ _ hx => bad_beq_eq hx) hb

private theorem runLoad_getElem (ms : MemSh) (base o n st sz : Nat) (slow : Nat → Shd)
    (i : Nat) (prev : Shd) (out : Array Shd) :
    ∃ hsz : (runLoad ms base o n st sz slow i prev out).size = out.size + (n - i),
      ∀ (j : Nat) (hj : j < out.size + (n - i)),
        (runLoad ms base o n st sz slow i prev out)[j]'(by omega) =
          if h : j < out.size then out[j]
          else (leafFast ms (base + (o + (i + (j - out.size)) * st)) sz).getD
                 (slow (o + (i + (j - out.size)) * st)) := by
  unfold runLoad
  split
  · next hi =>
    dsimp only
    let x0 := (leafFast ms (base + (o + i * st)) sz).getD (slow (o + i * st))
    have hx_eq : (match leafFast ms (base + (o + i * st)) sz with
        | some x => match x, prev with
          | .one a, .one b => if a.bad.isSome && a == b then prev else x
          | _, _ => x
        | none => slow (o + i * st)) = x0 := by
      dsimp only [x0]
      cases hlf : leafFast ms (base + (o + i * st)) sz with
      | none => rfl
      | some x =>
        cases x with
        | many _ => rfl
        | one a =>
          cases prev with
          | many _ => rfl
          | one b =>
            dsimp only
            split
            · next heq =>
              simp only [Bool.and_eq_true] at heq
              exact congrArg Shd.one (sh_beq_eq heq.2).symm
            · rfl
    have hpush : ∀ (x : Shd), x = x0 →
        ∃ hsz : (runLoad ms base o n st sz slow (i + 1) x (out.push x)).size = out.size + (n - i),
          ∀ (j : Nat) (hj : j < out.size + (n - i)),
            (runLoad ms base o n st sz slow (i + 1) x (out.push x))[j]'(by omega) =
              if h : j < out.size then out[j]
              else (leafFast ms (base + (o + (i + (j - out.size)) * st)) sz).getD
                     (slow (o + (i + (j - out.size)) * st)) := by
      rintro _ rfl
      obtain ⟨hsz, hget⟩ := runLoad_getElem ms base o n st sz slow (i + 1) x0 (out.push x0)
      simp only [Array.size_push] at hsz hget
      refine ⟨by omega, fun j hj => ?_⟩
      have h1 := hget j (by omega)
      rw [h1]
      by_cases hlt : j < out.size
      · have hlt' : j < out.size + 1 := by omega
        simp only [hlt, hlt', dite_true, Array.getElem_push_lt hlt]
      · by_cases heq : j = out.size
        · subst heq
          have hlt' : out.size < out.size + 1 := by omega
          simp only [Nat.lt_irrefl, dite_false, hlt', dite_true, Array.getElem_push_eq, Nat.sub_self, Nat.add_zero, x0]
        · have hnlt' : ¬ j < out.size + 1 := by omega
          simp only [hlt, hnlt', dite_false]
          have e : i + 1 + (j - (out.size + 1)) = i + (j - out.size) := by omega
          rw [e]
    exact hpush _ hx_eq
  · next hi =>
    refine ⟨by omega, fun j hj => ?_⟩
    have hlt : j < out.size := by omega
    simp [hlt]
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

/-- If `loadSh` returns exact bits across a layout tree `lt`, then every leaf `(o, n, int)` of `lt`
has exact bits under `MemSh.load`. -/
theorem loadSh_bitsExact {ms : MemSh} (hf : ms.Flat) {id base line : Nat} :
    ∀ {lt : LTree}, (loadSh ms id base line lt).allBitsExact = true →
      ∀ o n int, lt.HasLeaf o n int → (ms.load (base + o) n line int).bitsExact = true
  | .leaf o' n' i', h, o, n, int, hl => by
    unfold LTree.HasLeaf at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    unfold loadSh at h
    rwa [leaf_bitsExact_eq] at h
  | .run o' m st sz i', h, o, n, int, hl => by
    unfold LTree.HasLeaf at hl
    obtain ⟨k, hk, rfl, rfl, rfl⟩ := hl
    unfold loadSh at h
    have hslow : (Shd.many (runLoad ms base o' m st n (loadSh.leaf ms id base line · n int) 0 .exact
        (Array.mkEmpty m))).allBitsExact = true →
        (ms.load (base + (o' + k * st)) n line int).bitsExact = true := by
      intro hs
      rw [Shd.allBitsExact_many, Array.all_eq_true] at hs
      obtain ⟨hsz, hget⟩ := runLoad_getElem ms base o' m st n (loadSh.leaf ms id base line · n int) 0 .exact (Array.mkEmpty m)
      have hmt : (Array.mkEmpty (α := Shd) m).size = 0 := rfl
      have hgetk := hget k (by rw [hmt]; omega)
      have h' := hs k (by rw [Array.size_attach, hsz, hmt]; omega)
      simp only [Array.getElem_attach] at h'
      rw [hgetk] at h'
      simp only [hmt, Nat.not_lt_zero, dite_false, Nat.sub_zero, Nat.zero_add] at h'
      have heq := elemAt_bitsExact_eq hf id base line (o' + k * st) n int
      unfold loadSh.elemAt at heq
      rwa [heq] at h'
    cases hsp : (LTree.run o' m st n int).span with
    | none => rw [hsp] at h; exact hslow h
    | some seg =>
      obtain ⟨lo, hi⟩ := seg
      rw [hsp] at h; dsimp only at h
      split at h
      · next hex =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
        obtain ⟨hle, hcov⟩ := ltree_span_covers hsp
        by_cases hsz0 : n = 0
        · subst hsz0
          have h1 : (ms.scan (base + (o' + k * st)) (base + (o' + k * st) + 0) 0xFF00) = 0xFF00 := by
            rw [memSh_scan_flat hf]; unfold scanBytes; simp
          unfold MemSh.load; dsimp only; rw [h1, ff00_low]
          simp [Lvl.join, Sh.bitsExact]
        · have hhl : (LTree.run o' m st n int).HasLeaf (o' + k * st) n int :=
            by unfold LTree.HasLeaf; exact ⟨k, hk, rfl, rfl, rfl⟩
          have hlo' : lo ≤ o' + k * st := ((hcov (o' + k * st)).1
            ⟨o' + k * st, n, int, hhl, Nat.le_refl _, by omega⟩).1
          have hhi' : o' + k * st + n ≤ hi := by
            have := ((hcov (o' + k * st + n - 1)).1
              ⟨o' + k * st, n, int, hhl, by omega, by omega⟩).2
            omega
          exact load_bitsExact_of_exactIn hf (lo := base + lo) (hi := base + hi)
            (by simpa [show base + hi - (base + lo) = hi - lo by omega] using hex.2)
            (by omega) (by omega)
      · exact hslow h
  | .node xs, h, o, n, int, hl => by
    unfold LTree.HasLeaf at hl
    obtain ⟨k, hk, hlk⟩ := hl
    unfold loadSh at h
    have hslow : (Shd.many (xs.attach.map fun ⟨x, _⟩ => match x with
        | .leaf o n int => loadSh.elemAt ms id base line o n int
        | _ => loadSh ms id base line x)).allBitsExact = true →
        (ms.load (base + o) n line int).bitsExact = true := by
      intro hs
      rw [Shd.allBitsExact_many, Array.all_eq_true] at hs
      have h' := hs k (by simp [hk])
      simp only [Array.getElem_attach, Array.getElem_map] at h'
      have hat : xs.attach[k]'(by simp [hk]) = ⟨xs[k], Array.getElem_mem hk⟩ := by
        simp [Array.getElem_attach]
      rw [hat] at h'
      have hchild : ∀ (x : LTree) (hx : x ∈ xs),
          (match x, hx with | .leaf o n int, _ => loadSh.elemAt ms id base line o n int | _, _ => loadSh ms id base line x).allBitsExact = true →
          x.HasLeaf o n int → (ms.load (base + o) n line int).bitsExact = true := by
        intro x hx hxe hxl
        have hsz_lt : sizeOf x < sizeOf (LTree.node xs) := by
          have := Array.sizeOf_lt_of_mem hx
          simp only [LTree.node.sizeOf_spec]; omega
        cases x with
        | leaf o' n' i' =>
          unfold LTree.HasLeaf at hxl
          obtain ⟨rfl, rfl, rfl⟩ := hxl
          rwa [elemAt_bitsExact_eq hf] at hxe
        | node ys => exact loadSh_bitsExact hf hxe o n int hxl
        | run o' m st sz i' => exact loadSh_bitsExact hf hxe o n int hxl
      exact hchild xs[k] (Array.getElem_mem hk) h' hlk
    cases hsp : (LTree.node xs).span with
    | none => rw [hsp] at h; exact hslow h
    | some seg =>
      obtain ⟨lo, hi⟩ := seg
      rw [hsp] at h; dsimp only at h
      split at h
      · next hex =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
        obtain ⟨hle, hcov⟩ := ltree_span_covers hsp
        by_cases hn0 : n = 0
        · subst hn0
          have h1 : (ms.scan (base + o) (base + o + 0) 0xFF00) = 0xFF00 := by
            rw [memSh_scan_flat hf]; unfold scanBytes; simp
          unfold MemSh.load; dsimp only; rw [h1, ff00_low]
          simp [Lvl.join, Sh.bitsExact]
        · have hhl : (LTree.node xs).HasLeaf o n int := by unfold LTree.HasLeaf; exact ⟨k, hk, hlk⟩
          have hlo' : lo ≤ o := ((hcov o).1 ⟨o, n, int, hhl, Nat.le_refl _, by omega⟩).1
          have hhi' : o + n ≤ hi := by
            have := ((hcov (o + n - 1)).1 ⟨o, n, int, hhl, by omega, by omega⟩).2
            omega
          exact load_bitsExact_of_exactIn hf (lo := base + lo) (hi := base + hi)
            (by simpa [show base + hi - (base + lo) = hi - lo by omega] using hex.2)
            (by omega) (by omega)
      · exact hslow h
termination_by lt _ _ _ _ _ => sizeOf lt
decreasing_by
  all_goals exact Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem hx) (by simp [LTree.node.sizeOf_spec])

private theorem storeLeaf_outside {m : MemSh} (hf : m.Flat) (off n : Nat) (s : Sh) :
    (storeLeaf m off n s).Flat ∧ (storeLeaf m off n s).size = m.size ∧
    (storeLeaf m off n s).st.size = m.st.size ∧
    ∀ j, ¬ (off ≤ j ∧ j < off + n) → (storeLeaf m off n s).byte j = m.byte j := by
  have hdef : ∀ (m : MemSh), m.Flat →
      (m.store off n s).Flat ∧ (m.store off n s).size = m.size ∧
      (m.store off n s).st.size = m.st.size ∧
      ∀ j, ¬ (off ≤ j ∧ j < off + n) → (m.store off n s).byte j = m.byte j := by
    intro m hm
    obtain ⟨hf', hsz', hst', hb'⟩ := memSh_store_byte hm off n s
    refine ⟨hf', hsz', hst', fun j hj => ?_⟩
    rw [hb' j, ite_eq_right (fun h => by omega)]
  unfold storeLeaf
  cases hb : s.bad with
  | none => exact hdef m hf
  | some b =>
    simp only
    cases hk : b.kind <;> cases hp : b.part <;> simp only
    all_goals try exact hdef m hf
    rename_i p
    rcases p with ⟨u, t⟩
    split
    · suffices ∀ (is : List Nat) (m0 : MemSh), m0.Flat → (∀ i ∈ is, i < n) →
          let res := is.foldl (fun m i =>
            let mask : UInt64 := (0xFF : UInt64) <<< (8 * i).toUInt64
            if u &&& mask != 0 then
              m.store (off + i) 1 { lvl := s.lvl, bad := some { b with part := none } }
            else
              let lvl := if t &&& mask != 0 || b.taint then s.lvl else .exact
              m.store (off + i) 1 { lvl, bad := none }) m0
          res.Flat ∧ res.size = m0.size ∧ res.st.size = m0.st.size ∧
          ∀ j, ¬ (off ≤ j ∧ j < off + n) → res.byte j = m0.byte j by
        simpa [hk] using this (List.range n) m hf (fun i hi => List.mem_range.1 hi)
      intro is
      induction is with
      | nil => intro m0 hm0 _; exact ⟨hm0, rfl, rfl, fun _ _ => rfl⟩
      | cons i is ih =>
        intro m0 hm0 his
        simp only [List.foldl_cons]
        have hi : i < n := his i List.mem_cons_self
        have hstep : ∀ (sh1 : Sh),
            let m1 := m0.store (off + i) 1 sh1
            m1.Flat ∧ m1.size = m0.size ∧ m1.st.size = m0.st.size ∧
            ∀ j, ¬ (off ≤ j ∧ j < off + n) → m1.byte j = m0.byte j := by
          intro sh1
          obtain ⟨hf1, hsz1, hst1, hb1⟩ := memSh_store_byte hm0 (off + i) 1 sh1
          refine ⟨hf1, hsz1, hst1, fun j hj => ?_⟩
          rw [hb1 j, ite_eq_right (fun h => by omega)]
        split
        · obtain ⟨hf1, hsz1, hst1, hb1⟩ := hstep _
          have hrec := ih _ hf1 (fun x hx => his x (List.mem_cons_of_mem _ hx))
          exact ⟨hrec.1, hrec.2.1.trans hsz1, hrec.2.2.1.trans hst1,
            fun j hj => (hrec.2.2.2 j hj).trans (hb1 j hj)⟩
        · obtain ⟨hf1, hsz1, hst1, hb1⟩ := hstep _
          have hrec := ih _ hf1 (fun x hx => his x (List.mem_cons_of_mem _ hx))
          exact ⟨hrec.1, hrec.2.1.trans hsz1, hrec.2.2.1.trans hst1,
            fun j hj => (hrec.2.2.2 j hj).trans (hb1 j hj)⟩
    · exact hdef m hf

private theorem storeLeafRuns_sound (base : Nat) (ms : MemSh) (xs : Array LTree) (ys : Array Shd)
    (hf : ms.Flat)
    (hsize : ys.size = xs.size)
    (hleaves : ∀ (i : Nat) (hi : i < xs.size), ∃ o n int, xs[i] = .leaf o n int)
    (hcont : ∀ (i : Nat) (hi : i + 1 < xs.size) o1 n1 i1 o2 n2 i2,
      xs[i] = .leaf o1 n1 i1 → xs[i + 1] = .leaf o2 n2 i2 → o1 + n1 = o2) :
    (storeLeafRuns base ms xs ys).Flat ∧ (storeLeafRuns base ms xs ys).size = ms.size ∧
    (storeLeafRuns base ms xs ys).st.size = ms.st.size ∧
    (∀ j, (∀ (i : Nat) (hi : i < xs.size) o n int, xs[i] = .leaf o n int → ¬ (base + o ≤ j ∧ j < base + o + n)) →
      (storeLeafRuns base ms xs ys).byte j = ms.byte j) := by
  unfold storeLeafRuns
  rw [← Array.foldl_toList]
  suffices ∀ (ps : List (LTree × Shd)) (m : MemSh) (run : Option (Nat × Nat × Sh)),
      m.Flat →
      (∀ p ∈ ps, ∃ o n int, p.1 = .leaf o n int) →
      (∀ a k r, run = some (a, k, r) → match ps with | (LTree.leaf o _ _, _) :: _ => a + k = o | _ => True) →
      (∀ i (hi : i + 1 < ps.length) o1 n1 i1 o2 n2 i2,
        ps[i].1 = .leaf o1 n1 i1 → ps[i + 1].1 = .leaf o2 n2 i2 → o1 + n1 = o2) →
      let (m', r') := ps.foldl (fun (ms, run) (x, y) => match x with
        | .leaf o n _ =>
          let sh := y.summary
          match run with
          | some (a, k, r) => if r == sh && r.bad.all (·.part.isNone) then (ms, some (a, k + n, r))
              else (storeLeaf ms (base + a) k r, some (o, n, sh))
          | none => (ms, some (o, n, sh))
        | _ => (ms, run)) (m, run)
      let fin := match r' with | some (a, k, r) => storeLeaf m' (base + a) k r | none => m'
      fin.Flat ∧ fin.size = m.size ∧ fin.st.size = m.st.size ∧
      ∀ j, (∀ a k r, run = some (a, k, r) → ¬ (base + a ≤ j ∧ j < base + a + k)) →
        (∀ p ∈ ps, ∀ o n int, p.1 = .leaf o n int → ¬ (base + o ≤ j ∧ j < base + o + n)) →
        fin.byte j = m.byte j by
    have hps_leaf : ∀ p ∈ (xs.zip ys).toList, ∃ o n int, p.1 = .leaf o n int := by
      intro p hp
      rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      simp only [Array.size_zip] at hi
      simp only [Array.getElem_zip]
      exact hleaves i (by omega)
    have hps_cont : ∀ i (hi : i + 1 < (xs.zip ys).toList.length) o1 n1 i1 o2 n2 i2,
        (xs.zip ys).toList[i].1 = .leaf o1 n1 i1 →
        (xs.zip ys).toList[i + 1].1 = .leaf o2 n2 i2 → o1 + n1 = o2 := by
      intro i hi o1 n1 i1 o2 n2 i2 h1 h2
      simp only [Array.length_toList, Array.size_zip] at hi
      simp only [Array.getElem_toList, Array.getElem_zip] at h1 h2
      exact hcont i (by omega) o1 n1 i1 o2 n2 i2 h1 h2
    have hres := this (xs.zip ys).toList ms none hf hps_leaf (fun _ _ _ h => nomatch h) hps_cont
    dsimp only at hres
    refine ⟨hres.1, hres.2.1, hres.2.2.1, fun j hj => hres.2.2.2 j (fun _ _ _ h => nomatch h) ?_⟩
    intro p hp o n int hpl
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [Array.size_zip] at hi
    simp only [Array.getElem_zip] at hpl
    exact hj i (by omega) o n int hpl
  intro ps
  induction ps with
  | nil =>
    intro m run hm _ _ _
    cases run with
    | none => exact ⟨hm, rfl, rfl, fun _ _ _ => rfl⟩
    | some seg =>
      obtain ⟨a, k, r⟩ := seg
      obtain ⟨hf', hsz', hst', hb'⟩ := storeLeaf_outside hm (base + a) k r
      exact ⟨hf', hsz', hst', fun j hr _ => hb' j (hr a k r rfl)⟩
  | cons p ps ih =>
    intro m run hm hlf hrun hcn
    obtain ⟨x, y⟩ := p
    obtain ⟨o, n, int, rfl⟩ := hlf (x, y) List.mem_cons_self
    have hlf' : ∀ q ∈ ps, ∃ o n int, q.1 = .leaf o n int := fun q hq => hlf q (List.mem_cons_of_mem _ hq)
    have hcn' : ∀ i (hi : i + 1 < ps.length) o1 n1 i1 o2 n2 i2,
        ps[i].1 = .leaf o1 n1 i1 → ps[i + 1].1 = .leaf o2 n2 i2 → o1 + n1 = o2 := by
      intro i hi o1 n1 i1 o2 n2 i2 h1 h2
      exact hcn (i + 1) (by simp; omega) o1 n1 i1 o2 n2 i2 h1 h2
    have hnext_end : match ps with | (.leaf o2 _ _, _) :: _ => o + n = o2 | _ => True := by
      cases ps with
      | nil => trivial
      | cons q qs =>
        obtain ⟨qx, qy⟩ := q
        cases qx with
        | leaf o2 n2 i2 => exact hcn 0 (by simp) o n int o2 n2 i2 rfl rfl
        | node _ => trivial
        | run _ _ _ _ _ => trivial
    simp only [List.foldl_cons]
    cases run with
    | none =>
      have hrec := ih m (some (o, n, y.summary)) hm hlf' (fun a k r he => by
        injection he with h'; injection h' with ha hkr; injection hkr with hk _; subst ha; subst hk; exact hnext_end) hcn'
      dsimp only at hrec ⊢
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun j _ hps => hrec.2.2.2 j ?_ (fun q hq => hps q (List.mem_cons_of_mem _ hq))⟩
      intro a k r he
      injection he with h'; injection h' with ha hkr; injection hkr with hk _
      subst ha; subst hk
      exact hps (.leaf o n int, y) List.mem_cons_self o n int rfl
    | some seg =>
      obtain ⟨a, k, r⟩ := seg
      have hak : a + k = o := hrun a k r rfl
      by_cases heq : (r == y.summary && r.bad.all (·.part.isNone)) = true
      · simp only [heq, ite_true]
        have hrec := ih m (some (a, k + n, r)) hm hlf' (fun a' k' r' he => by
          injection he with h'; injection h' with ha' hkr'; injection hkr' with hk' _
          subst ha'; subst hk'
          have : a + (k + n) = o + n := by omega
          rw [this]; exact hnext_end) hcn'
        dsimp only at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun j hnr hps => hrec.2.2.2 j ?_ (fun q hq => hps q (List.mem_cons_of_mem _ hq))⟩
        intro a' k' r' he
        injection he with h'; injection h' with ha' hkr'; injection hkr' with hk' _
        subst ha'; subst hk'
        have h1 := hnr a k r rfl
        have h2 := hps (.leaf o n int, y) List.mem_cons_self o n int rfl
        omega
      · simp only [heq, Bool.false_eq_true, ite_false]
        obtain ⟨hf1, hsz1, hst1, hb1⟩ := storeLeaf_outside hm (base + a) k r
        have hrec := ih (storeLeaf m (base + a) k r) (some (o, n, y.summary)) hf1 hlf' (fun a' k' r' he => by
          injection he with h'; injection h' with ha' hkr'; injection hkr' with hk' _
          subst ha'; subst hk'; exact hnext_end) hcn'
        dsimp only at hrec ⊢
        refine ⟨hrec.1, hrec.2.1.trans hsz1, hrec.2.2.1.trans hst1, fun j hnr hps => ?_⟩
        rw [hrec.2.2.2 j (fun a' k' r' he => by
            injection he with h'; injection h' with ha' hkr'; injection hkr' with hk' _
            subst ha'; subst hk'; exact hps (.leaf o n int, y) List.mem_cons_self o n int rfl)
          (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
        exact hb1 j (hnr a k r rfl)

private theorem ltree_node_span_cont {xs : Array LTree} {lo hi : Nat}
    (hsp : (LTree.node xs).span = some (lo, hi))
    {i : Nat} (hi' : i + 1 < xs.size) {o1 n1 o2 n2 : Nat}
    {b1 b2 : Bool}
    (h1 : xs[i] = .leaf o1 n1 b1) (h2 : xs[i + 1] = .leaf o2 n2 b2) :
    o1 + n1 = o2 := by
  unfold LTree.span at hsp
  split at hsp
  · rw [← Array.foldl_toList] at hsp
    have hnone : ∀ (l : List { x // x ∈ xs }),
        l.foldl (fun (acc : Option (Nat × Nat)) ⟨x, _⟩ => match acc, x.span with
          | some (lo, hi), some (lo', hi') => if hi == lo' then some (lo, hi') else none
          | _, _ => none) none = none := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    suffices ∀ (l : List { x // x ∈ xs }) (acc : Option (Nat × Nat)),
        l.foldl (fun (acc : Option (Nat × Nat)) ⟨x, _⟩ => match acc, x.span with
          | some (lo, hi), some (lo', hi') => if hi == lo' then some (lo, hi') else none
          | _, _ => none) acc = some (lo, hi) →
        ∀ k (hk : k + 1 < l.length) o1 n1 b1 o2 n2 b2,
          l[k].1 = .leaf o1 n1 b1 → l[k + 1].1 = .leaf o2 n2 b2 → o1 + n1 = o2 by
      have hres := this xs.attach.toList _ hsp i (by simp; omega) o1 n1 b1 o2 n2 b2
        (by simp [Array.getElem_attach, h1]) (by simp [Array.getElem_attach, h2])
      exact hres
    intro l
    induction l with
    | nil => intro _ _ k hk; simp at hk
    | cons p l ih =>
      intro acc hf k hk oa na ba ob nb bb hka hkb
      cases acc with
      | none => simp only [List.foldl_cons] at hf; rw [hnone] at hf; cases hf
      | some seg =>
        obtain ⟨a, b⟩ := seg
        simp only [List.foldl_cons] at hf
        cases hp : p.1.span with
        | none => rw [hp] at hf; rw [hnone] at hf; cases hf
        | some seg' =>
          obtain ⟨lo', hi'⟩ := seg'
          rw [hp] at hf; dsimp only at hf
          split at hf
          · cases k with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hka hkb
              rw [hka] at hp; unfold LTree.span at hp
              injection hp with hp'; injection hp' with hlo' hhi'
              cases l with
              | nil => simp at hk
              | cons q l' =>
                simp only [List.getElem_cons_zero] at hkb
                simp only [List.foldl_cons, hkb, LTree.span] at hf
                split at hf
                · next heq => simp only [beq_iff_eq] at heq; omega
                · rw [hnone] at hf; cases hf
            | succ k' =>
              exact ih (some (a, hi')) hf k' (by simp at hk; omega) oa na ba ob nb bb hka hkb
          · rw [hnone] at hf; cases hf
  · cases hsp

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
    obtain ⟨hf', hsz', hst', hb'⟩ := storeLeaf_outside hf (base + o) n s.summary
    refine ⟨hf', hsz', hst', fun j hj => ?_, fun x lo hi hs hsp _ => ?_⟩
    · have hhl : (LTree.leaf o n int).HasLeaf o n int := by unfold LTree.HasLeaf; exact ⟨rfl, rfl, rfl⟩
      exact hb' j (hj o n int hhl)
    · subst hs
      unfold LTree.span at hsp; injection hsp with h'; injection h' with h1 h2; subst h1; subst h2
      simp [Shd.summary]
  | run o m st sz int =>
    unfold storeSh
    have hfold_run : ∀ (s0 : Shd) (ms0 : MemSh), ms0.Flat →
        let xs := (LTree.run o m st sz int).elems
        let res := (xs.zipIdx).foldl (fun m (x, i) => match x with
          | .leaf o' n' _ => storeLeaf m (base + o') n' (s0.get i).summary
          | _ => m) ms0
        res.Flat ∧ res.size = ms0.size ∧ res.st.size = ms0.st.size ∧
        ∀ j, (∀ o' n' i', (LTree.run o m st sz int).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) →
          res.byte j = ms0.byte j := by
      intro s0 ms0 hf0
      dsimp only
      rw [← Array.foldl_toList]
      suffices ∀ (ps : List (LTree × Nat)) (m0 : MemSh), m0.Flat →
          (∀ p ∈ ps, ∀ o' n' i', p.1 = .leaf o' n' i' → (LTree.run o m st sz int).HasLeaf o' n' i') →
          let res := ps.foldl (fun m (x, i) => match x with
            | .leaf o' n' _ => storeLeaf m (base + o') n' (s0.get i).summary
            | _ => m) m0
          res.Flat ∧ res.size = m0.size ∧ res.st.size = m0.st.size ∧
          ∀ j, (∀ o' n' i', (LTree.run o m st sz int).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) →
            res.byte j = m0.byte j by
        apply this _ ms0 hf0
        intro p hp o' n' i' hpl
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hp
        obtain ⟨k, hk, rfl⟩ := hp
        simp only [Array.size_zipIdx, LTree.elems, Array.size_ofFn] at hk
        simp only [Array.getElem_zipIdx, LTree.elems, Array.getElem_ofFn] at hpl
        injection hpl with ho hn hi'
        unfold LTree.HasLeaf; exact ⟨k, hk, ho.symm, hn.symm, hi'.symm⟩
      intro ps
      induction ps with
      | nil => intro m0 hm0 _; exact ⟨hm0, rfl, rfl, fun _ _ => rfl⟩
      | cons p ps ih =>
        intro m0 hm0 hp
        obtain ⟨x, i⟩ := p
        simp only [List.foldl_cons]
        cases x with
        | leaf o' n' i' =>
          obtain ⟨hf1, hsz1, hst1, hb1⟩ := storeLeaf_outside hm0 (base + o') n' (s0.get i).summary
          have hrec := ih _ hf1 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
          refine ⟨hrec.1, hrec.2.1.trans hsz1, hrec.2.2.1.trans hst1, fun j hj => ?_⟩
          rw [hrec.2.2.2 j hj]
          exact hb1 j (hj o' n' i' (hp (.leaf o' n' i', i) List.mem_cons_self o' n' i' rfl))
        | node _ => exact ih m0 hm0 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        | run _ _ _ _ _ => exact ih m0 hm0 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    cases s with
    | one x =>
      cases hsp : (LTree.run o m st sz int).span with
      | none =>
        simp only [hsp]
        have h := hfold_run (.one x) ms hf
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ _ _ h' _ => by cases h'⟩
      | some seg =>
        obtain ⟨lo, hi⟩ := seg
        simp only [hsp]
        by_cases hpart : x.bad.all (·.part.isNone) = true
        · simp only [hpart, ite_true]
          obtain ⟨hf', hsz', hst', hb'⟩ := storeLeaf_outside hf (base + lo) (hi - lo) x
          obtain ⟨hle, hcov⟩ := ltree_span_covers hsp
          refine ⟨hf', hsz', hst', fun j hj => ?_, fun x' lo' hi' hx hsp' _ => ?_⟩
          · exact hb' j (fun ⟨h1, h2⟩ => by
              obtain ⟨o', n', i', hl, ho1, ho2⟩ := (hcov (j - base)).2 (by omega)
              exact hj o' n' i' hl (by omega))
          · injection hx with hx'; subst hx'
            injection hsp' with h'; injection h' with h1 h2; subst h1; subst h2; rfl
        · simp only [hpart, Bool.false_eq_true, ite_false]
          have h := hfold_run (.one x) ms hf
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun x' lo' hi' hx _ hpart' => ?_⟩
          injection hx with hx'; subst hx'
          exact absurd hpart' hpart
    | many ys =>
      cases hsp : (LTree.run o m st sz int).span with
      | none =>
        simp only [hsp]
        have h := hfold_run (.many ys) ms hf
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ _ hx _ _ => by cases hx⟩
      | some seg =>
        obtain ⟨lo, hi⟩ := seg
        simp only [hsp]
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hst_eq : st = sz := by
            unfold LTree.span at hsp; split at hsp
            · next heq => exact beq_iff_eq.1 heq
            · cases hsp
          have hsr := storeLeafRuns_sound base ms (LTree.run o m st sz int).elems ys hf hcond.1
            (fun i hi => ⟨o + i * st, sz, int, by simp [LTree.elems]⟩)
            (fun i hi o1 n1 i1 o2 n2 i2 h1 h2 => by
              simp only [LTree.elems, Array.getElem_ofFn, LTree.leaf.injEq] at h1 h2
              rw [← h1.1, ← h1.2.1, ← h2.1, hst_eq, Nat.succ_mul]; omega)
          refine ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j ?_, fun _ _ _ hx _ _ => by cases hx⟩
          intro i hi o' n' i' hli
          simp only [LTree.elems, Array.size_ofFn] at hi
          simp only [LTree.elems, Array.getElem_ofFn, LTree.leaf.injEq] at hli
          exact hj o' n' i' (by unfold LTree.HasLeaf; exact ⟨i, hi, hli.1.symm, hli.2.1.symm, hli.2.2.symm⟩)
        · have h := hfold_run (.many ys) ms hf
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ _ hx _ _ => by cases hx⟩
  | node xs =>
    unfold storeSh
    have hfold_node : ∀ (s0 : Shd) (ms0 : MemSh), ms0.Flat →
        let res := (xs.attach.zipIdx).foldl (fun m (⟨x, _⟩, i) => storeSh (s0.get i) base m x) ms0
        res.Flat ∧ res.size = ms0.size ∧ res.st.size = ms0.st.size ∧
        ∀ j, (∀ o' n' i', (LTree.node xs).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) →
          res.byte j = ms0.byte j := by
      intro s0 ms0 hf0
      dsimp only
      rw [← Array.foldl_toList]
      suffices ∀ (ps : List ({ x // x ∈ xs } × Nat)) (m0 : MemSh), m0.Flat →
          let res := ps.foldl (fun m (⟨x, _⟩, i) => storeSh (s0.get i) base m x) m0
          res.Flat ∧ res.size = m0.size ∧ res.st.size = m0.st.size ∧
          ∀ j, (∀ o' n' i', (LTree.node xs).HasLeaf o' n' i' → ¬ (base + o' ≤ j ∧ j < base + o' + n')) →
            res.byte j = m0.byte j by
        exact this _ ms0 hf0
      intro ps
      induction ps with
      | nil => intro m0 hm0; exact ⟨hm0, rfl, rfl, fun _ _ => rfl⟩
      | cons p ps ih =>
        intro m0 hm0
        obtain ⟨⟨x, hx⟩, i⟩ := p
        simp only [List.foldl_cons]
        have : sizeOf x < sizeOf (LTree.node xs) := by
          have := Array.sizeOf_lt_of_mem hx; simp only [LTree.node.sizeOf_spec]; omega
        obtain ⟨hf1, hsz1, hst1, hb1, _⟩ := storeSh_sound (s0.get i) base hm0 (lt := x)
        have hrec := ih _ hf1
        refine ⟨hrec.1, hrec.2.1.trans hsz1, hrec.2.2.1.trans hst1, fun j hj => ?_⟩
        rw [hrec.2.2.2 j hj, hb1 j]
        intro o' n' i' hxl
        obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
        exact hj o' n' i' (by unfold LTree.HasLeaf; exact ⟨k, hk, hxl⟩)
    cases s with
    | one x =>
      cases hsp : (LTree.node xs).span with
      | none =>
        simp only [hsp]
        have h := hfold_node (.one x) ms hf
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ _ _ h' _ => by cases h'⟩
      | some seg =>
        obtain ⟨lo, hi⟩ := seg
        simp only [hsp]
        by_cases hpart : x.bad.all (·.part.isNone) = true
        · simp only [hpart, ite_true]
          obtain ⟨hf', hsz', hst', hb'⟩ := storeLeaf_outside hf (base + lo) (hi - lo) x
          obtain ⟨hle, hcov⟩ := ltree_span_covers hsp
          refine ⟨hf', hsz', hst', fun j hj => ?_, fun x' lo' hi' hx hsp' _ => ?_⟩
          · exact hb' j (fun ⟨h1, h2⟩ => by
              obtain ⟨o', n', i', hl, ho1, ho2⟩ := (hcov (j - base)).2 (by omega)
              exact hj o' n' i' hl (by omega))
          · injection hx with hx'; subst hx'
            injection hsp' with h'; injection h' with h1 h2; subst h1; subst h2; rfl
        · simp only [hpart, Bool.false_eq_true, ite_false]
          have h := hfold_node (.one x) ms hf
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun x' lo' hi' hx _ hpart' => ?_⟩
          injection hx with hx'; subst hx'
          exact absurd hpart' hpart
    | many ys =>
      cases hsp : (LTree.node xs).span with
      | none =>
        simp only [hsp]
        have h := hfold_node (.many ys) ms hf
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ _ hx _ _ => by cases hx⟩
      | some seg =>
        obtain ⟨lo, hi⟩ := seg
        simp only [hsp]
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hcond
          have hleaves : ∀ (i : Nat) (hi : i < xs.size), ∃ o n int, xs[i] = .leaf o n int := by
            intro i hi
            have := hcond.2 i hi
            cases hx : xs[i] with
            | leaf o n int => exact ⟨o, n, int, rfl⟩
            | node _ => simp [hx] at this
            | run _ _ _ _ _ => simp [hx] at this
          have hsr := storeLeafRuns_sound base ms xs ys hf hcond.1 hleaves
            (fun i hi o1 n1 i1 o2 n2 i2 h1 h2 => ltree_node_span_cont hsp hi h1 h2)
          refine ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j ?_, fun _ _ _ hx _ _ => by cases hx⟩
          intro i hi o' n' i' hli
          exact hj o' n' i' (by unfold LTree.HasLeaf; exact ⟨i, hi, by rw [hli]; unfold LTree.HasLeaf; exact ⟨rfl, rfl, rfl⟩⟩)
        · have h := hfold_node (.many ys) ms hf
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ _ _ hx _ _ => by cases hx⟩
termination_by ms lt => sizeOf lt

/-! ## Memory-writing calls (`callWrites`) -/

private instance : LawfulBEq AId where
  eq_of_beq {a b} h := by
    cases a with
    | mk n1 =>
      cases b with
      | mk n2 =>
        have h' : (n1 == n2) = true := h
        rw [beq_iff_eq] at h'; subst h'; rfl
  rfl {a} := by
    cases a with
    | mk n => exact beq_self_eq_true n

private instance : LawfulHashable AId where
  hash_eq {a b} h := by
    have : a = b := eq_of_beq h
    subst this; rfl

/-- Every byte modified within an allocation's logical size `c.size` is marked generated or
approximate (`fGen ||| fApx`). -/
def TaintedDiff (ms ms' : MemShs) : Prop :=
  ∀ id c sp c' sp', ms.get? id = some (c, sp) → ms'.get? id = some (c', sp') →
    c'.size = c.size ∧
    ∀ j, j < c.size → c'.byte j ≠ c.byte j → (c'.byte j &&& (fGen ||| fApx) != 0) = true

private theorem taintedDiff_refl (ms : MemShs) : TaintedDiff ms ms := by
  intro id c sp c' sp' h1 h2
  rw [h1] at h2; injection h2 with h'; injection h' with hc _
  subst hc; exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩

private theorem taintedDiff_trans {a b c : MemShs}
    (h1 : TaintedDiff a b) (h2 : TaintedDiff b c)
    (hpres : ∀ id x sp, a.get? id = some (x, sp) → ∃ y sp', b.get? id = some (y, sp'))
    (hkeep : ∀ id x sp y sp' j, b.get? id = some (x, sp) → c.get? id = some (y, sp') →
      j < x.size → (x.byte j &&& (fGen ||| fApx) != 0) = true →
      (y.byte j &&& (fGen ||| fApx) != 0) = true) :
    TaintedDiff a c := by
  intro id x sp z sp'' ha hc
  obtain ⟨y, sp', hb⟩ := hpres id x sp ha
  obtain ⟨hsz1, hd1⟩ := h1 id x sp y sp' ha hb
  obtain ⟨hsz2, hd2⟩ := h2 id y sp' z sp'' hb hc
  refine ⟨hsz2.trans hsz1, fun j hj hne => ?_⟩
  by_cases hxy : y.byte j = x.byte j
  · exact hd2 j (hsz1.symm ▸ hj) (hxy ▸ hne)
  · exact hkeep id y sp' z sp'' j hb hc (hsz1.symm ▸ hj) (hd1 j hj hxy)

private theorem memShs_get?_modify (ms : MemShs) (id k : Nat) (f : MemSh × AddrSpace → MemSh × AddrSpace) :
    (ms.modify id f).get? k = if k = id then (ms.get? k).map f else ms.get? k := by
  unfold MemShs.get? MemShs.modify
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_modify]
  by_cases e : k = id
  · subst e; simp
  · have hne : (({ id := id } : AId) == { id := k }) = false := by
      change (id == k) = false; exact beq_false_of_ne (Ne.symm e)
    simp [e, hne]

private theorem memShs_get?_insert (ms : MemShs) (id k : Nat) (v : MemSh × AddrSpace) :
    (ms.insert id v).get? k = if k = id then some v else ms.get? k := by
  unfold MemShs.get? MemShs.insert
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  by_cases e : k = id
  · subst e; simp
  · have hne : (({ id := id } : AId) == { id := k }) = false := by
      change (id == k) = false; exact beq_false_of_ne (Ne.symm e)
    simp [e, hne]

private theorem u8_taint_has_ga (b : UInt8) :
    (((b &&& fBad) ||| (fInit ||| fGen ||| fApx)) &&& (fGen ||| fApx) != 0) = true := by
  rw [bne_iff_ne]
  intro hz
  have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hz
  simp [fBad, fInit, fGen, fApx] at this

private theorem taintWhole_sound {ms : MemShs} (hf : ms.AllFlat) (id : Nat) :
    (taintWhole ms id).1.AllFlat ∧ TaintedDiff ms (taintWhole ms id).1 ∧
    (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', (taintWhole ms id).1.get? k = some (c', sp')) ∧
    (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → (taintWhole ms id).1.get? k = some (c', sp') →
      (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) := by
  unfold taintWhole
  cases hg : ms.get? id with
  | none =>
    simp only [hg]
    exact ⟨hf, taintedDiff_refl ms, fun k c sp h => ⟨c, sp, h⟩, fun k c sp c' sp' j h1 h2 hb => by
      rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb⟩
  | some p =>
    obtain ⟨c0, sp0⟩ := p
    simp only [hg]
    split
    · exact ⟨hf, taintedDiff_refl ms, fun k c sp h => ⟨c, sp, h⟩, fun k c sp c' sp' j h1 h2 hb => by
        rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb⟩
    · have hfc0 := hf id c0 sp0 hg
      obtain ⟨hft, hszt, _, hbt⟩ := memSh_taint_byte hfc0 0 c0.size
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k c' sp' hk
        rw [memShs_get?_modify] at hk
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, hg] at hk
          injection hk with h'; injection h' with hc _; subst hc; exact hft
        · rw [ite_eq_right e] at hk; exact hf k c' sp' hk
      · intro k c sp c' sp' h1 h2
        rw [memShs_get?_modify] at h2
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc
          rw [hg] at h1; injection h1 with h1'; injection h1' with hc0 _; subst hc0
          refine ⟨hszt, fun j hj hne => ?_⟩
          rw [MemSh.taintAll, hbt j] at hne ⊢
          split at hne
          · next hr => rw [ite_eq_left hr]; exact u8_taint_has_ga _
          · exact absurd rfl hne
        · rw [ite_eq_right e, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc
          exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩
      · intro k c sp hk
        rw [memShs_get?_modify]
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, hk]; exact ⟨c.taintAll, sp, rfl⟩
        · rw [ite_eq_right e]; exact ⟨c, sp, hk⟩
      · intro k c sp c' sp' j h1 h2 hb
        rw [memShs_get?_modify] at h2
        by_cases e : k = id
        · subst e; rw [ite_eq_left rfl, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc
          rw [hg] at h1; injection h1 with h1'; injection h1' with hc0 _; subst hc0
          rw [MemSh.taintAll, hbt j]
          split
          · exact u8_taint_has_ga _
          · exact hb
        · rw [ite_eq_right e, h1] at h2
          injection h2 with h'; injection h' with hc _; subst hc; exact hb

private theorem taintEverything_sound {ms : MemShs} (hf : ms.AllFlat) :
    (taintEverything ms).AllFlat ∧ TaintedDiff ms (taintEverything ms) ∧
    (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', (taintEverything ms).get? k = some (c', sp')) ∧
    (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → (taintEverything ms).get? k = some (c', sp') →
      (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) := by
  unfold taintEverything
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Nat) (acc : MemShs),
      acc.AllFlat → TaintedDiff ms acc →
      (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', acc.get? k = some (c', sp')) →
      (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → acc.get? k = some (c', sp') →
        (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) →
      let res := l.foldl (fun acc id => acc.modify id fun (s, as) => (s.taintAll, as)) acc
      res.AllFlat ∧ TaintedDiff ms res ∧
      (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', res.get? k = some (c', sp')) ∧
      (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → res.get? k = some (c', sp') →
        (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) by
    apply this _ ms hf (taintedDiff_refl ms) (fun k c sp h => ⟨c, sp, h⟩)
    intro k c sp c' sp' j h1 h2 hb
    rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb
  intro l
  induction l with
  | nil => intro acc h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  | cons id0 l ih =>
    intro acc h1 h2 h3 h4
    simp only [List.foldl_cons]
    apply ih (acc.modify id0 fun (s, as) => (s.taintAll, as))
    · intro k c' sp' hk
      rw [memShs_get?_modify] at hk
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl] at hk
        cases hm : acc.get? k with
        | none => rw [hm] at hk; cases hk
        | some p =>
          rw [hm] at hk; injection hk with h'; injection h' with hc _; subst hc
          exact (memSh_taint_byte (h1 k p.1 p.2 hm) 0 p.1.size).1
      · rw [ite_eq_right e] at hk; exact h1 k c' sp' hk
    · intro k c sp c' sp' ha hb
      rw [memShs_get?_modify] at hb
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl] at hb
        cases hm : acc.get? k with
        | none => rw [hm] at hb; cases hb
        | some p =>
          rw [hm] at hb; injection hb with h'; injection h' with hc _; subst hc
          obtain ⟨hsz1, htd1⟩ := h2 k c sp p.1 p.2 ha hm
          obtain ⟨_, hszt, _, hbt⟩ := memSh_taint_byte (h1 k p.1 p.2 hm) 0 p.1.size
          refine ⟨hszt.trans hsz1, fun j hj hne => ?_⟩
          rw [MemSh.taintAll, hbt j] at hne ⊢
          split at hne
          · next hr => rw [ite_eq_left hr]; exact u8_taint_has_ga _
          · next hr =>
            rw [ite_eq_right hr]
            exact htd1 j hj hne
      · rw [ite_eq_right e] at hb; exact h2 k c sp c' sp' ha hb
    · intro k c sp hk
      rw [memShs_get?_modify]
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl]
        obtain ⟨c', sp', hm⟩ := h3 k c sp hk
        rw [hm]; exact ⟨c'.taintAll, sp', rfl⟩
      · rw [ite_eq_right e]; exact h3 k c sp hk
    · intro k c sp c' sp' j ha hb hga
      rw [memShs_get?_modify] at hb
      by_cases e : k = id0
      · subst e; rw [ite_eq_left rfl] at hb
        cases hm : acc.get? k with
        | none => rw [hm] at hb; cases hb
        | some p =>
          rw [hm] at hb; injection hb with h'; injection h' with hc _; subst hc
          obtain ⟨_, _, _, hbt⟩ := memSh_taint_byte (h1 k p.1 p.2 hm) 0 p.1.size
          rw [MemSh.taintAll, hbt j]
          split
          · exact u8_taint_has_ga _
          · exact h4 k c sp p.1 p.2 j ha hm hga
      · rw [ite_eq_right e] at hb; exact h4 k c sp c' sp' j ha hb hga

private theorem taintRoots_sound {σ : Type} (env : Env σ) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (roots : Option (Array Root)) :
    TaintedDiff ms (taintRoots env regs sh ms roots).1 := by
  unfold taintRoots
  cases roots with
  | none => exact (taintEverything_sound hf).2.1
  | some rs =>
    dsimp only
    rw [← Array.forIn_toList]
    let step : Root → Option (MemShs × UInt8) × MemShs × UInt8 →
        Id (ForInStep (Option (MemShs × UInt8) × MemShs × UInt8)) :=
      fun r __s =>
        match ptrOf? (match r with
          | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
          | .global g => ((env.global? g).getD unset, .exact)).1 with
        | some q =>
          if (match r with
              | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
              | .global g => ((env.global? g).getD unset, .exact)).2.isExact then
            ForInStep.yield (none, (taintWhole __s.2.1 q.alloc).1, max __s.2.2 (taintWhole __s.2.1 q.alloc).2)
          else ForInStep.done (some (taintEverything __s.2.1, 2), __s.2.1, __s.2.2)
        | none => ForInStep.done (some (taintEverything __s.2.1, 2), __s.2.1, __s.2.2)
    suffices ∀ (xs : List Root) (cur : MemShs) (l : UInt8),
        cur.AllFlat → TaintedDiff ms cur →
        (∀ k c sp, ms.get? k = some (c, sp) → ∃ c' sp', cur.get? k = some (c', sp')) →
        (∀ k c sp c' sp' j, ms.get? k = some (c, sp) → cur.get? k = some (c', sp') →
          (c.byte j &&& (fGen ||| fApx) != 0) = true → (c'.byte j &&& (fGen ||| fApx) != 0) = true) →
        let __s := forIn (m := Id) xs (none, cur, l) step
        TaintedDiff ms (match __s.1 with | some ret => ret | none => (__s.2.1, __s.2.2)).1 by
      have h := this rs.toList ms 0 hf (taintedDiff_refl ms) (fun k c sp h => ⟨c, sp, h⟩)
        (fun k c sp c' sp' j h1 h2 hb => by rw [h1] at h2; injection h2 with h'; injection h' with hc _; subst hc; exact hb)
      dsimp only [Id.run, Bind.bind, Pure.pure]
      have hcongr : ∀ {β : Type} (l : List Root) (init : β) (f g : Root → β → Id (ForInStep β)),
          (∀ a b, f a b = g a b) → forIn l init f = forIn l init g :=
        fun l init f g hfg => by congr; funext a b; exact hfg a b
      rw [hcongr rs.toList (none, ms, (0 : UInt8)) _ step (fun r __s => by cases r <;> rfl)]
      dsimp only at h
      cases hret : (forIn (m := Id) rs.toList (none, ms, (0 : UInt8)) step).1 <;>
        (simp only [hret] at h ⊢; exact h)
    intro xs
    induction xs with
    | nil => intro cur _ _ hd _ _; exact hd
    | cons r xs ih =>
      intro cur l hfc hd hpres hkeep
      dsimp only
      rw [List.forIn_cons]
      simp only [Bind.bind, Pure.pure]
      let vs : Val × Shd := match r with
        | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
        | .global g => ((env.global? g).getD unset, .exact)
      have hstep : step r (none, cur, l) =
          match ptrOf? vs.1 with
          | some q =>
            if vs.2.isExact then
              ForInStep.yield (none, (taintWhole cur q.alloc).1, max l (taintWhole cur q.alloc).2)
            else ForInStep.done (some (taintEverything cur, (2 : UInt8)), cur, l)
          | none => ForInStep.done (some (taintEverything cur, (2 : UInt8)), cur, l) := rfl
      rw [hstep]
      cases hptr : ptrOf? vs.1 with
      | none =>
        dsimp only
        have hte := taintEverything_sound hfc
        exact taintedDiff_trans hd hte.2.1 hpres (fun k x sp y sp' j h1 h2 _ => hte.2.2.2 k x sp y sp' j h1 h2)
      | some q =>
        dsimp only
        by_cases hex : vs.2.isExact = true
        · simp only [hex, ite_true]
          have htw := taintWhole_sound hfc q.alloc
          exact ih (taintWhole cur q.alloc).1 (max l (taintWhole cur q.alloc).2) htw.1
            (taintedDiff_trans hd htw.2.1 hpres (fun k x sp y sp' j h1 h2 _ => htw.2.2.2 k x sp y sp' j h1 h2))
            (fun k c sp hk => by obtain ⟨c1, sp1, h1⟩ := hpres k c sp hk; exact htw.2.2.1 k c1 sp1 h1)
            (fun k c sp c' sp' j h1 h2 hb => by
              obtain ⟨c1, sp1, h1'⟩ := hpres k c sp h1
              exact htw.2.2.2 k c1 sp1 c' sp' j h1' h2 (hkeep k c sp c1 sp1 j h1 h1' hb))
        · simp only [hex, ite_false]
          have hte := taintEverything_sound hfc
          exact taintedDiff_trans hd hte.2.1 hpres (fun k x sp y sp' j h1 h2 _ => hte.2.2.2 k x sp y sp' j h1 h2)

private theorem list_forIn_yield_eq_foldl {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    forIn (m := Id) l init (fun x acc => ForInStep.yield (f acc x)) = l.foldl f init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp only [Pure.pure, Bind.bind, List.foldl_cons]
    exact ih (f init x)

private theorem forIn_range_eq_foldl {α : Type} (m : Nat) (init : α) (f : α → Nat → α) :
    forIn (m := Id) [:m] init (fun i acc => ForInStep.yield (f acc i)) =
      (List.range' 0 m).foldl f init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hsz : ([:m] : Std.Legacy.Range).size = m := by simp [Std.Legacy.Range.size]
  have hst : ([:m] : Std.Legacy.Range).start = 0 := rfl
  have hsp : ([:m] : Std.Legacy.Range).step = 1 := rfl
  rw [hsz, hst, hsp]
  exact list_forIn_yield_eq_foldl (List.range' 0 m 1) init f

private theorem forIn_range_congr {β : Type} (r : Std.Legacy.Range) (init : β)
    (f g : Nat → β → Id (ForInStep β)) (h : ∀ i b, f i b = g i b) :
    forIn r init f = forIn r init g := by
  congr; funext i b; exact h i b

private theorem copyBytes_sound (src : MemSh) (o1 : Nat) (dst : MemSh) (o2 n : Nat) (hf : dst.Flat) :
    (copyBytes src o1 dst o2 n).Flat ∧ (copyBytes src o1 dst o2 n).size = dst.size ∧
    (copyBytes src o1 dst o2 n).st.size = dst.st.size ∧
    ∀ j, ¬ (o2 ≤ j ∧ j < o2 + n) → (copyBytes src o1 dst o2 n).byte j = dst.byte j := by
  let step : Std.HashMap Nat Bad × MemSh → Nat → Std.HashMap Nat Bad × MemSh := fun (bads, d) i =>
    let (a, b) := (o1 + i, o2 + i)
    let x := src.byte a
    let bads := match src.bads.get? a with
      | some y => if x &&& fBad != 0 then bads.insert b y else bads.erase b
      | none => bads.erase b
    (bads, d.setRange b (b + 1) 0 x)
  suffices ∀ (k : Nat) (st : Std.HashMap Nat Bad × MemSh), st.2.Flat →
      let res := ((List.range' k (n - k)).foldl step st).2
      res.Flat ∧ res.size = st.2.size ∧ res.st.size = st.2.st.size ∧
      ∀ j, ¬ (o2 + k ≤ j ∧ j < o2 + n) → res.byte j = st.2.byte j by
    have h0 := this 0 (dst.bads, { dst with bads := {} }) hf
    have hfor : forIn (m := Id) [:n] (dst.bads, { dst with bads := {} })
        (fun i acc => pure (ForInStep.yield (step acc i))) =
        (List.range' 0 n).foldl step (dst.bads, { dst with bads := {} }) :=
      forIn_range_eq_foldl n (dst.bads, { dst with bads := {} }) step
    have hcopy : copyBytes src o1 dst o2 n =
        let p := (List.range' 0 n).foldl step (dst.bads, { dst with bads := {} })
        { p.2 with bads := p.1 } := by
      unfold copyBytes
      dsimp only [Id.run, Bind.bind, Pure.pure]
      exact congrArg (fun p : Std.HashMap Nat Bad × MemSh => { p.2 with bads := p.1 }) hfor
    rw [hcopy]
    dsimp only at h0 ⊢
    simp only [Nat.sub_zero, Nat.add_zero] at h0
    refine ⟨h0.1, h0.2.1, h0.2.2.1, fun j hj => ?_⟩
    have hb := h0.2.2.2 j hj
    simp only [MemSh.byte, h0.1.1, h0.1.2.1, hf.1, hf.2.1] at hb ⊢
    exact hb
  intro k
  induction hm : n - k generalizing k with
  | zero =>
    intro st hd
    dsimp only
    rw [List.range', List.foldl_nil]
    exact ⟨hd, rfl, rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro st hd
    rw [List.range'_succ, List.foldl_cons]
    have hsr := memSh_setRange_flat hd (o2 + k) (o2 + k + 1) 0 (src.byte (o1 + k))
    have hd1 : (step st k).2.Flat := hsr.1
    have hrec := ih (k + 1) (by omega) _ hd1
    refine ⟨hrec.1, hrec.2.1.trans hsr.2.1, hrec.2.2.1.trans hsr.2.2.1, fun j hj => ?_⟩
    rw [hrec.2.2.2 j (by omega)]
    have hb := hsr.2.2.2.2 j
    simp only [step, MemSh.byte, hsr.1.1, hsr.1.2.1, hd.1, hd.2.1] at hb ⊢
    rw [hb, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private theorem modify_store_taint_diff {ms : MemShs} (hf : ms.AllFlat) (id off n : Nat) (s : Sh) :
    TaintedDiff ms (ms.modify id fun (c, sp) => ((c.store off n s).taint off n, sp)) := by
  intro k c sp c' sp' h1 h2
  rw [memShs_get?_modify] at h2
  by_cases e : k = id
  · subst e; rw [ite_eq_left rfl, h1] at h2
    injection h2 with h'; injection h' with hc _; subst hc
    have hfc := hf k c sp h1
    obtain ⟨hfs, hszs, hsts, hbs⟩ := memSh_store_byte hfc off n s
    obtain ⟨hft, hszt, _, hbt⟩ := memSh_taint_byte hfs off n
    refine ⟨hszt.trans hszs, fun j hj hne => ?_⟩
    rw [hbt j, hszs, hsts] at hne ⊢
    by_cases hr : off ≤ j ∧ j < off + n
    · by_cases hjs : j < c.st.size
      · have hcond : min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size := by omega
        rw [ite_eq_left hcond]; exact u8_taint_has_ga _
      · have hcond1 : ¬ (min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size) := by omega
        rw [ite_eq_right hcond1, hbs j, ite_eq_right (by omega)] at hne
        exact absurd rfl hne
    · have hcond1 : ¬ (min off c.size ≤ j ∧ j < min (min off c.size + min n (c.size - min off c.size)) c.st.size) := by omega
      rw [ite_eq_right hcond1, hbs j, ite_eq_right (by omega)] at hne
      exact absurd rfl hne
  · rw [ite_eq_right e, h1] at h2
    injection h2 with h'; injection h' with hc _; subst hc
    exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩

private theorem prefix_disjoint {s : List Char} {p1 p2 : List Char} (k : Nat)
    (h1 : p1 <+: s) (h2 : p2 <+: s)
    (hk1 : k < p1.length) (hk2 : k < p2.length)
    (hne : p1[k]? ≠ p2[k]?) : False := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  have h1' : (p1 ++ t1)[k]? = p1[k]? := List.getElem?_append_left hk1
  have h2' : (p2 ++ t2)[k]? = p2[k]? := List.getElem?_append_left hk2
  exact hne (h1'.symm.trans ((congrArg (·[k]?) (ht1.trans ht2.symm)).trans h2'))

private theorem write_taint_helper {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    {ms : MemShs} (hf : ms.AllFlat) (args : Array Opnd) (d : Nat) (ex : Bool) (f : Ptr → MemSh → MemSh)
    (hmod : ∀ q c sp, ms.get? q.alloc = some (c, sp) → 0 ≤ q.off →
      TaintedDiff ms (ms.modify q.alloc fun (c, sp) => (f q c, sp))) :
    TaintedDiff ms (if (!(((shOf sh (args.getD d (.const unset))).summary.isExact &&
        (shOf sh (args.getD d (.const unset))).summary.bad.isNone) && ex)) = true then
        taintRoots env regs sh ms (opndRoots mf (args.getD d (.const unset)))
      else match (do
          let q ← ptrOf? (fetch regs (args.getD d (.const unset)))
          let (c, sp) ← ms.get? q.alloc
          if q.off < 0 then none else some (q, c, sp)) with
        | some (q, _, _) => (ms.modify q.alloc fun (c, sp) => (f q c, sp), 0)
        | none => (taintEverything ms, 2)).1 := by
  split
  · exact taintRoots_sound env regs sh hf _
  · cases hc : (do
        let q ← ptrOf? (fetch regs (args.getD d (.const unset)))
        let (c, sp) ← ms.get? q.alloc
        if q.off < 0 then none else some (q, c, sp)) with
    | none => exact (taintEverything_sound hf).2.1
    | some triple =>
      obtain ⟨q, c, sp⟩ := triple
      cases hp : ptrOf? (fetch regs (args.getD d (.const unset))) with
      | none => rw [hp] at hc; cases hc
      | some q' =>
        rw [hp] at hc
        simp only [bind, Option.bind] at hc
        cases hg : ms.get? q'.alloc with
        | none => rw [hg] at hc; cases hc
        | some cs =>
          obtain ⟨c', sp'⟩ := cs
          rw [hg] at hc
          dsimp only at hc
          split at hc
          · cases hc
          · next hge =>
            injection hc with h'; injection h' with hq _
            subst q'
            exact hmod q c' sp' hg (by omega)

/-- Soundness of `Monitor.callWrites`: under path taint (`pa.high = true`) or `air.sincos`,
every byte modified within an allocation's size is marked generated/approximate (`fGen ||| fApx`),
so no subsequent load overlapping it can have exact bits. -/
theorem callWrites_sound {σ : Type} (env : Env σ) (mf : MFn) (regs : Array Val) (sh : Array Shd)
    (pa : Path) (name : String) (args : Array Opnd) {ms : MemShs} (hf : ms.AllFlat)
    (hcond : pa.high = true ∨ isSincos name = true) :
    TaintedDiff ms (callWrites env mf regs sh pa name args ms).1 := by
  unfold callWrites
  dsimp only
  split
  · next hmem =>
    have hpa : pa.high = true := by
      rcases hcond with h | hs
      · exact h
      · exfalso; unfold isSincos at hs
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs
        have hmem' := String.startsWith_string_iff.1 hmem
        rcases hs with h1 | h1 | h1 <;>
          exact prefix_disjoint 0 hmem' h1 (by decide) (by decide) (by decide)
    split
    · next n _ =>
      let sa1 := (shOf sh (args.getD 1 (.const unset))).summary
      let ex2 := (shOf sh (args.getD 2 (.const unset))).summary.isExact &&
        (shOf sh (args.getD 2 (.const unset))).summary.bad.isNone
      exact write_taint_helper env mf regs sh hf args 0 ex2
        (fun q c =>
          let c := c.store q.off.toNat n (if sa1.bad.isSome then { lvl := .both } else sa1)
          if pa.high then c.taint q.off.toNat n else c)
        (fun q _ _ _ _ => by
          simp only [hpa, ite_true]
          exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
    · exact (taintEverything_sound hf).2.1
  · split
    · next hcp =>
      have hpa : pa.high = true := by
        rcases hcond with h | hs
        · exact h
        · exfalso; unfold isSincos at hs
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs
          rw [Bool.or_eq_true] at hcp
          rcases hcp with hcp | hcp <;>
          · have hcp' := String.startsWith_string_iff.1 hcp
            rcases hs with h1 | h1 | h1 <;>
              exact prefix_disjoint 0 hcp' h1 (by decide) (by decide) (by decide)
      split
      · next n q1 src _ _ _ =>
        let ex1 := (shOf sh (args.getD 1 (.const unset))).summary.isExact &&
          (shOf sh (args.getD 1 (.const unset))).summary.bad.isNone
        let ex2 := (shOf sh (args.getD 2 (.const unset))).summary.isExact &&
          (shOf sh (args.getD 2 (.const unset))).summary.bad.isNone
        exact write_taint_helper env mf regs sh hf args 0 (ex1 && ex2)
          (fun q c =>
            let c := copyBytes src q1.off.toNat c q.off.toNat n
            if pa.high then c.taint q.off.toNat n else c)
          (fun q _ _ _ _ => by
            simp only [hpa, ite_true]
            intro k c sp c' sp' h1 h2
            rw [memShs_get?_modify] at h2
            by_cases e : k = q.alloc
            · subst e; simp only [ite_true] at h2; rw [h1] at h2
              injection h2 with h'; injection h' with hc _; subst hc
              have hfc := hf q.alloc c sp h1
              obtain ⟨hfcp, hszcp, hstcp, hbcp⟩ := copyBytes_sound src q1.off.toNat c q.off.toNat n hfc
              obtain ⟨hft, hszt, _, hbt⟩ := memSh_taint_byte hfcp q.off.toNat n
              refine ⟨hszt.trans hszcp, fun j hj hne => ?_⟩
              rw [hbt j, hszcp, hstcp] at hne ⊢
              by_cases hr : q.off.toNat ≤ j ∧ j < q.off.toNat + n
              · by_cases hjs : j < c.st.size
                · have hc1 : min q.off.toNat c.size ≤ j ∧
                      j < min (min q.off.toNat c.size + min n (c.size - min q.off.toNat c.size)) c.st.size := by omega
                  simp only [hc1, and_self, ite_true]; exact u8_taint_has_ga _
                · have hc1 : ¬ (min q.off.toNat c.size ≤ j ∧
                      j < min (min q.off.toNat c.size + min n (c.size - min q.off.toNat c.size)) c.st.size) := by omega
                  simp only [hc1, ite_false] at hne
                  rw [memSh_byte_flat hfcp, byteAt_eq, dite_eq_right_iff.2 (fun h => absurd h (by omega)),
                    memSh_byte_flat hfc, byteAt_eq, dite_eq_right_iff.2 (fun h => absurd h hjs)] at hne
                  exact absurd rfl hne
              · have hc1 : ¬ (min q.off.toNat c.size ≤ j ∧
                    j < min (min q.off.toNat c.size + min n (c.size - min q.off.toNat c.size)) c.st.size) := by omega
                simp only [hc1, ite_false] at hne
                rw [hbcp j hr] at hne
                exact absurd rfl hne
            · simp only [e, ite_false] at h2; rw [h1] at h2
              injection h2 with h'; injection h' with hc _; subst hc
              exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩)
      · exact (taintEverything_sound hf).2.1
    · split
      · exact taintRoots_sound env regs sh hf _
      · split
        · next hfr =>
          have hpa : pa.high = true := by
            rcases hcond with h | hs
            · exact h
            · exfalso; unfold isSincos at hs; unfold isFrexp at hfr
              simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, String.startsWith_string_iff] at hs hfr
              rcases hfr with hfr' | hfr'
              · rcases hs with h1 | h2 | h3
                · exact prefix_disjoint 4 hfr' h1 (by decide) (by decide) (by decide)
                · exact prefix_disjoint 5 hfr' h2 (by decide) (by decide) (by decide)
                · exact prefix_disjoint 4 hfr' h3 (by decide) (by decide) (by decide)
              · rcases hs with h1 | h1 | h1 <;>
                  exact prefix_disjoint 0 hfr' h1 (by decide) (by decide) (by decide)
          let v0 := fetch regs (args.getD 0 (.const unset))
          let n := frexpStoreBytes v0
          let s := if frexpNonNormal v0 then (shOf sh (args.getD 0 (.const unset))).summary.approx
            else (shOf sh (args.getD 0 (.const unset))).summary
          exact write_taint_helper env mf regs sh hf args 1 true
            (fun q c =>
              let c := c.store q.off.toNat n s
              if pa.high then c.taint q.off.toNat n else c)
            (fun q _ _ _ _ => by
              simp only [hpa, ite_true]
              exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
        · split
          · let n := sincosStoreBytes (fetch regs (args.getD 0 (.const unset)))
            exact write_taint_helper env mf regs sh hf args 1 true
              (fun q c =>
                let c := c.store q.off.toNat n (shOf sh (args.getD 0 (.const unset))).summary.approx
                if pa.high then c.taint q.off.toNat n else c)
              (fun q _ _ _ _ => by
                cases hpa : pa.high
                · simp only [Bool.false_eq_true, ite_false]
                  intro k c sp c' sp' h1 h2
                  rw [memShs_get?_modify] at h2
                  by_cases e : k = q.alloc
                  · subst e; simp only [ite_true] at h2; rw [h1] at h2
                    injection h2 with h'; injection h' with hc _; subst hc
                    have hfc := hf q.alloc c sp h1
                    obtain ⟨_, hszs, _, hbs⟩ := memSh_store_byte hfc q.off.toNat n ((shOf sh (args.getD 0 (.const unset))).summary.approx)
                    refine ⟨hszs, fun j hj hne => ?_⟩
                    rw [hbs j] at hne ⊢
                    split at hne
                    · next hr =>
                      simp only [hr, and_self, ite_true, bne_iff_ne]
                      intro hz
                      have hapx : ((shOf sh (args.getD 0 (.const unset))).summary.approx).lvl.isApx = true := by
                        unfold Sh.approx; cases (shOf sh (args.getD 0 (.const unset))).summary.lvl <;> rfl
                      unfold storeMask at hz
                      rw [hapx] at hz
                      have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 2) hz
                      simp [fInit, fGen, fApx, fBad] at this
                    · exact absurd rfl hne
                  · simp only [e, ite_false] at h2; rw [h1] at h2
                    injection h2 with h'; injection h' with hc _; subst hc
                    exact ⟨rfl, fun _ _ hne => absurd rfl hne⟩
                · simp only [ite_true]
                  exact modify_store_taint_diff hf q.alloc q.off.toNat n _)
          · exact taintedDiff_refl ms

/-! ## SIMD-group collective shadows (`CollSh`) -/

theorem comb_bitsExact {a b : Sh} (h : (CollSh.comb a b).bitsExact = true) :
    a.bitsExact = true ∧ b.bitsExact = true := by
  unfold CollSh.comb at h
  split at h
  · next ha =>
    simp only [Bool.and_eq_true, Sh.isExact, beq_iff_eq, Option.isNone_iff_eq_none] at ha
    exact ⟨by simp [Sh.bitsExact, ha.1, ha.2], h⟩
  · split at h
    · next hb =>
      simp only [Bool.and_eq_true, Sh.isExact, beq_iff_eq, Option.isNone_iff_eq_none] at hb
      exact ⟨h, by simp [Sh.bitsExact, hb.1, hb.2]⟩
    · exact join_bitsExact h

private theorem foldl_comb_bitsExact {α : Type} (f : α → Sh) (l : List α) (init : Sh)
    (h : (l.foldl (fun a x => CollSh.comb a (f x)) init).bitsExact = true) :
    init.bitsExact = true ∧ ∀ x ∈ l, (f x).bitsExact = true := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons x l ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    obtain ⟨h3, h4⟩ := comb_bitsExact h1
    refine ⟨h3, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h4
    · exact h2 y hy

/-- Active-lane predicate matching `CollSh.collShs`. -/
def laneOn (act : Array (Option (Array Shd × Bool))) (l : Nat) : Bool :=
  match act[l]? with | some (some _) => true | _ => false

/-- Operand shadow lookup matching `CollSh.collShs`. -/
def laneOpnd (act : Array (Option (Array Shd × Bool))) (l i : Nat) : Shd :=
  match act[l]? with | some (some (s, _)) => s.getD i .exact | _ => .exact

/-- Path-taint lookup matching `CollSh.collShs`. -/
def lanePt (act : Array (Option (Array Shd × Bool))) (l : Nat) : Bool :=
  match act[l]? with | some (some (_, p)) => p | _ => false

private theorem foldl_set!_const_size (l : List Nat) (v : Shd) (a : Array Shd) :
    (l.foldl (fun o x => o.set! x v) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ih, Array.size_set!]

private theorem foldl_set!_const_get (l : List Nat) (v : Shd) (a : Array Shd) {j : Nat} (hj : j < a.size) :
    (l.foldl (fun o x => o.set! x v) a)[j]'(by rw [foldl_set!_const_size]; exact hj) =
      if j ∈ l then v else a[j] := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (a.set! x v) (by simp [hj])]
    by_cases hl : j ∈ l
    · simp [hl]
    · simp only [hl, or_false]
      by_cases e : x = j
      · subst e; simp [Array.set!_eq_setIfInBounds]
      · have e' : ¬ j = x := Ne.symm e
        simp only [e', ite_false]
        have h1 : (a.set! x v)[j]'(by simp [hj]) = (a.setIfInBounds x v)[j]'(by simp [hj]) := by
          simp only [Array.set!_eq_setIfInBounds]
        rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, e]

/-- Soundness of `CollSh.collShs` for reductions, `any`, `all` and `ballot`: if active lane `l`
receives exact bits, then every active lane `k` in the same group (`k / W = l / W`) had an exact
operand summary. -/
theorem collShs_reduce_bitsExact (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out)
    (hkind : (match c.kind with | .reduce .. | .any | .all | .ballot _ => True | _ => False))
    {l : Nat} (hl : l < Group.SIMD) (hon : laneOn act l = true)
    (hex : ((collShs c line vlen act ids).getD l .exact).allBitsExact = true) :
    let W := if c.quad then 4 else Group.SIMD
    ∀ k, k < Group.SIMD → k / W = l / W → laneOn act k = true →
      (laneOpnd act k 0).summary.bitsExact = true := by
  intro W k hk hgrp hkon
  have hW : W = 4 ∨ W = 32 := by dsimp only [W]; cases c.quad <;> simp [Group.SIMD]
  have hdiv_lt : l / W < Group.SIMD / W := by
    rcases hW with hW | hW <;> rw [hW] <;> simp [Group.SIMD] at hl ⊢ <;> omega
  let redSh (lanes : List Nat) : Sh :=
    let s0 := lanes.foldl (fun a m => CollSh.comb a (laneOpnd act m 0).summary) {}
    if lanes.any (lanePt act) then s0.raise else s0
  have hstep_red : ∀ (out0 : Array Shd), out0.size = Group.SIMD →
      let out := (List.range' 0 (Group.SIMD / W)).foldl (fun out gi =>
        let lanes := (List.range' (gi * W) W).filter (laneOn act)
        let s : Shd := .one (redSh lanes)
        lanes.foldl (fun o j => o.set! j s) out) out0
      ∃ hsz : out.size = Group.SIMD,
        out[l]'(by omega) = .one (redSh ((List.range' ((l / W) * W) W).filter (laneOn act))) := by
    intro out0 hout0
    suffices ∀ (gs : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
        (∀ gi ∈ gs, gi < Group.SIMD / W) →
        let res := gs.foldl (fun out gi =>
          let lanes := (List.range' (gi * W) W).filter (laneOn act)
          let s : Shd := .one (redSh lanes)
          lanes.foldl (fun o j => o.set! j s) out) o
        ∃ hsz : res.size = Group.SIMD,
          res[l]'(by omega) =
            if l / W ∈ gs then .one (redSh ((List.range' ((l / W) * W) W).filter (laneOn act)))
            else o[l]'(by omega) by
      obtain ⟨hsz, hget⟩ := this (List.range' 0 (Group.SIMD / W)) out0 hout0
        (fun gi hgi => by rw [List.mem_range'] at hgi; omega)
      have hmem : l / W ∈ List.range' 0 (Group.SIMD / W) := by rw [List.mem_range']; exact ⟨l / W, hdiv_lt, by omega⟩
      exact ⟨hsz, by simpa [hmem] using hget⟩
    intro gs
    induction gs with
    | nil => intro o ho _; exact ⟨ho, by simp⟩
    | cons g gs ih =>
      intro o ho hbd
      simp only [List.foldl_cons, List.mem_cons]
      let lanes := (List.range' (g * W) W).filter (laneOn act)
      let s : Shd := .one (redSh lanes)
      have ho1 : (lanes.foldl (fun o j => o.set! j s) o).size = Group.SIMD := by
        rw [foldl_set!_const_size, ho]
      obtain ⟨hsz, hget⟩ := ih _ ho1 (fun gi hgi => hbd gi (List.mem_cons_of_mem _ hgi))
      refine ⟨hsz, ?_⟩
      rw [hget]
      by_cases hgs : l / W ∈ gs
      · simp [hgs]
      · simp only [hgs, or_false]
        rw [foldl_set!_const_get lanes s o (by omega)]
        by_cases eg : l / W = g
        · subst eg
          have hmem_l : l ∈ lanes := by
            simp only [lanes, List.mem_filter, List.mem_range', hon, and_true]
            refine ⟨l % W, ?_, ?_⟩
            · rcases hW with hW | hW <;> rw [hW] <;> omega
            · have := Nat.div_add_mod l W; rw [Nat.mul_comm] at this; omega
          simp [hmem_l, s, lanes]
        · have hnmem_l : l ∉ lanes := by
            intro hm
            simp only [lanes, List.mem_filter, List.mem_range'] at hm
            obtain ⟨⟨r, hr, he⟩, _⟩ := hm
            simp only [Nat.one_mul] at he
            have hdiv_eq : l / W = g := by
              rw [he, Nat.mul_comm g W, Nat.mul_add_div (by rcases hW with hW | hW <;> omega),
                Nat.div_eq_of_lt hr]; omega
            exact eg hdiv_eq
          simp [eg, hnmem_l]
  have hcoll_eq : collShs c line vlen act ids =
      (List.range' 0 (Group.SIMD / W)).foldl (fun out gi =>
        let lanes := (List.range' (gi * W) W).filter (laneOn act)
        let s : Shd := .one (redSh lanes)
        lanes.foldl (fun o j => o.set! j s) out) (Array.replicate Group.SIMD .exact) := by
    unfold collShs
    cases hk' : c.kind <;> simp only [hk'] at hkind
    all_goals
      dsimp only [Id.run, Bind.bind, Pure.pure]
      rw [forIn_range_congr [:Group.SIMD / W] (Array.replicate Group.SIMD Shd.exact) _
        (fun gi out => ForInStep.yield (
          let lanes := (List.range' (gi * W) W).filter (laneOn act)
          let s : Shd := .one (redSh lanes)
          lanes.foldl (fun o j => o.set! j s) out))
        (fun gi out => by
          dsimp only [W, redSh, laneOn, laneOpnd, lanePt]
          rw [list_forIn_yield_eq_foldl]; rfl)]
      exact forIn_range_eq_foldl (Group.SIMD / W) (Array.replicate Group.SIMD Shd.exact) _
  rw [hcoll_eq] at hex
  obtain ⟨hsz, hget⟩ := hstep_red (Array.replicate Group.SIMD .exact) (by simp)
  have hgd : ((List.range' 0 (Group.SIMD / W)).foldl (fun out gi =>
        let lanes := (List.range' (gi * W) W).filter (laneOn act)
        let s : Shd := .one (redSh lanes)
        lanes.foldl (fun o j => o.set! j s) out) (Array.replicate Group.SIMD .exact)).getD l .exact =
      .one (redSh ((List.range' ((l / W) * W) W).filter (laneOn act))) := by
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hget
  rw [hgd, Shd.allBitsExact_one] at hex
  dsimp only [redSh] at hex
  split at hex
  · simp [Sh.raise, Sh.bitsExact] at hex
  · have hall := (foldl_comb_bitsExact (fun m => (laneOpnd act m 0).summary) _ {} hex).2
    apply hall k
    simp only [List.mem_filter, List.mem_range', hkon, and_true]
    refine ⟨k % W, ?_, ?_⟩
    · rcases hW with hW | hW <;> rw [hW] <;> omega
    · have := Nat.div_add_mod k W; rw [Nat.mul_comm, hgrp] at this; omega

/-- Soundness of `CollSh.collShs` for inclusive and exclusive scans: if active lane `l` receives
exact bits, then every active lane `k` in the same group with `k ≤ l` (inclusive) or `k < l`
(exclusive) had an exact operand summary. -/
theorem collShs_scan_bitsExact (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out)
    {op : Group.RedOp} {signed incl : Bool} (hkind : c.kind = .scan op signed incl)
    {l : Nat} (hl : l < Group.SIMD) (hon : laneOn act l = true)
    (hex : ((collShs c line vlen act ids).getD l .exact).allBitsExact = true) :
    let W := if c.quad then 4 else Group.SIMD
    ∀ k, k < Group.SIMD → k / W = l / W → laneOn act k = true →
      (if incl then k ≤ l else k < l) →
      (laneOpnd act k 0).summary.bitsExact = true := by
  intro W k hk hgrp hkon hord
  have hW : W = 4 ∨ W = 32 := by dsimp only [W]; cases c.quad <;> simp [Group.SIMD]
  have hdiv_lt : l / W < Group.SIMD / W := by
    rcases hW with hW | hW <;> rw [hW] <;> simp [Group.SIMD] at hl ⊢ <;> omega
  let laneSh (m : Nat) : Sh :=
    let op := (laneOpnd act m 0).summary
    if lanePt act m then op.raise else op
  let scanGroup (o : Array Shd) (gi : Nat) : Array Shd :=
    (((List.range' (gi * W) W).filter (laneOn act)).foldl (fun (st : Array Shd × Sh) j =>
      let excl := st.2
      let acc := CollSh.comb st.2 (laneSh j)
      (st.1.set! j (.one (if incl then acc else excl)), acc)) (o, {})).1
  have hcoll_eq : collShs c line vlen act ids =
      (List.range' 0 (Group.SIMD / W)).foldl scanGroup (Array.replicate Group.SIMD .exact) := by
    unfold collShs
    rw [hkind]
    dsimp only [Id.run, Bind.bind, Pure.pure]
    rw [forIn_range_congr [:Group.SIMD / W] (Array.replicate Group.SIMD Shd.exact) _
      (fun gi out => ForInStep.yield (scanGroup out gi))
      (fun gi out => by
        dsimp only [scanGroup, W, laneOn, laneOpnd, lanePt, laneSh]
        rw [list_forIn_yield_eq_foldl]; rfl)]
    exact forIn_range_eq_foldl (Group.SIMD / W) (Array.replicate Group.SIMD Shd.exact) scanGroup
  have hscan_list : ∀ (lanes : List Nat) (o : Array Shd) (acc : Sh) (ho : o.size = Group.SIMD),
      lanes.Pairwise (· < ·) →
      let res := lanes.foldl (fun (st : Array Shd × Sh) j =>
        let excl := st.2
        let acc := CollSh.comb st.2 (laneSh j)
        (st.1.set! j (.one (if incl then acc else excl)), acc)) (o, acc)
      ∃ hsz : res.1.size = Group.SIMD,
        (∀ j (hj : j < Group.SIMD), j ∉ lanes → res.1[j]'(by omega) = o[j]'(by omega)) ∧
        (∀ j (hj : j < Group.SIMD), j ∈ lanes →
          res.1[j]'(by omega) = .one ((lanes.filter fun m => if incl then m ≤ j else m < j).foldl
            (fun a m => CollSh.comb a (laneSh m)) acc)) := by
    intro lanes
    induction lanes with
    | nil =>
      intro o acc ho _
      exact ⟨ho, fun j _ _ => rfl, fun _ _ hm => nomatch hm⟩
    | cons x xs ih =>
      intro o acc ho hpw
      simp only [List.pairwise_cons] at hpw
      obtain ⟨hgt, hpw'⟩ := hpw
      let acc1 := CollSh.comb acc (laneSh x)
      let o1 := o.set! x (.one (if incl then acc1 else acc))
      have ho1 : o1.size = Group.SIMD := by simp [o1, ho]
      obtain ⟨hsz, hnot, hmem⟩ := ih o1 acc1 ho1 hpw'
      simp only [List.foldl_cons]
      refine ⟨hsz, fun j hj hnm => ?_, fun j hj hm => ?_⟩
      · simp only [List.mem_cons, not_or] at hnm
        rw [hnot j hj hnm.2]
        have e : x ≠ j := Ne.symm hnm.1
        have h1 : o1[j]'(by omega) = (o.setIfInBounds x (.one (if incl then acc1 else acc)))[j]'(by simp [ho, hj]) := by
          simp only [o1, Array.set!_eq_setIfInBounds]
        rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, e]
      · rcases List.mem_cons.1 hm with rfl | hmx
        · have hx_nmem : j ∉ xs := fun hm => Nat.lt_irrefl _ (hgt j hm)
          rw [hnot j hj hx_nmem]
          have hset : o1[j]'(by omega) = .one (if incl then acc1 else acc) := by
            simp [o1, Array.set!_eq_setIfInBounds]
          rw [hset]
          have hfilt_nil : (xs.filter fun m => if incl then m ≤ j else m < j) = [] := by
            rw [List.filter_eq_nil_iff]
            intro m hm; have := hgt m hm; cases incl <;> simp <;> omega
          have hltj : ¬ j < j := Nat.lt_irrefl j
          cases incl
          · simp only [Bool.false_eq_true, ite_false] at hfilt_nil ⊢
            simp [hfilt_nil, hltj]
          · simp only [ite_true] at hfilt_nil ⊢
            simp [hfilt_nil, acc1]
        · have hxlt : x < j := hgt j hmx
          rw [hmem j hj hmx]
          have hxcond : (if incl then decide (x ≤ j) else decide (x < j)) = true := by
            cases incl <;> simp <;> omega
          simp [hxcond, acc1]
  have hpw_range' : ∀ a m, (List.range' a m).Pairwise (· < ·) := by
    intro a m
    induction m generalizing a with
    | zero => exact List.Pairwise.nil
    | succ m ih =>
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih (a + 1)⟩
      rw [List.mem_range'] at hb; omega
  have hstep_scan : ∀ (gs : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
      let res := gs.foldl scanGroup o
      ∃ hsz : res.size = Group.SIMD,
        res[l]'(by omega) =
          if l / W ∈ gs then
            .one ((((List.range' ((l / W) * W) W).filter (laneOn act)).filter fun m =>
              if incl then m ≤ l else m < l).foldl (fun a m => CollSh.comb a (laneSh m)) {})
          else o[l]'(by omega) := by
    intro gs
    induction gs with
    | nil => intro o ho; exact ⟨ho, by simp⟩
    | cons g gs ih =>
      intro o ho
      simp only [List.foldl_cons, List.mem_cons]
      let lanes := (List.range' (g * W) W).filter (laneOn act)
      have hpw : lanes.Pairwise (· < ·) := List.Pairwise.filter _ (hpw_range' (g * W) W)
      obtain ⟨hsz1, hnot1, hmem1⟩ := hscan_list lanes o {} ho hpw
      obtain ⟨hsz, hget⟩ := ih (scanGroup o g) hsz1
      refine ⟨hsz, ?_⟩
      rw [hget]
      by_cases hgs : l / W ∈ gs
      · simp [hgs]
      · simp only [hgs, or_false]
        by_cases eg : l / W = g
        · subst eg
          have hmem_l : l ∈ lanes := by
            simp only [lanes, List.mem_filter, List.mem_range', hon, and_true]
            refine ⟨l % W, ?_, ?_⟩
            · rcases hW with hW | hW <;> rw [hW] <;> omega
            · have := Nat.div_add_mod l W; rw [Nat.mul_comm] at this; omega
          simpa [scanGroup, lanes] using hmem1 l hl hmem_l
        · have hnmem_l : l ∉ lanes := by
            intro hm
            simp only [lanes, List.mem_filter, List.mem_range'] at hm
            obtain ⟨⟨r, hr, he⟩, _⟩ := hm
            simp only [Nat.one_mul] at he
            have hdiv_eq : l / W = g := by
              rw [he, Nat.mul_comm g W, Nat.mul_add_div (by rcases hW with hW | hW <;> omega),
                Nat.div_eq_of_lt hr]; omega
            exact eg hdiv_eq
          simp only [eg, ite_false]
          exact hnot1 l hl hnmem_l
  rw [hcoll_eq] at hex
  obtain ⟨hsz, hget⟩ := hstep_scan (List.range' 0 (Group.SIMD / W)) (Array.replicate Group.SIMD .exact) (by simp)
  have hmem : l / W ∈ List.range' 0 (Group.SIMD / W) := by rw [List.mem_range']; exact ⟨l / W, hdiv_lt, by omega⟩
  simp only [hmem, ite_true] at hget
  have hgd : ((List.range' 0 (Group.SIMD / W)).foldl scanGroup (Array.replicate Group.SIMD .exact)).getD l .exact =
      .one ((((List.range' ((l / W) * W) W).filter (laneOn act)).filter fun m =>
        if incl then m ≤ l else m < l).foldl (fun a m => CollSh.comb a (laneSh m)) {}) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hget
  rw [hgd, Shd.allBitsExact_one] at hex
  have hall := (foldl_comb_bitsExact laneSh _ {} hex).2
  have hks : (laneSh k).bitsExact = true := by
    apply hall k
    simp only [List.mem_filter, List.mem_range', hkon, and_true]
    refine ⟨⟨k % W, ?_, ?_⟩, ?_⟩
    · rcases hW with hW | hW <;> rw [hW] <;> omega
    · have := Nat.div_add_mod k W; rw [Nat.mul_comm, hgrp] at this; omega
    · cases incl <;> simp_all
  dsimp only [laneSh] at hks
  split at hks
  · simp [Sh.raise, Sh.bitsExact] at hks
  · exact hks

/-- Soundness of `CollSh.collShs` for `simdgroup_matrix_8x8_multiply_accumulate`:
* with any inactive lane, every active lane's elements are `.inactive` (`allBitsExact = false`);
* with all 32 lanes active, lanes `j ≥ 2` are `.undef` (`allBitsExact = false`), and lane `0` or
  `1` has exact bits only when every lane `k < 32` and operand `i < 3` has exact bits in elements
  `0` and `1`. -/
theorem collShs_mma_bitsExact (c : Group.Coll) (line : Nat) (vlen : Option Nat)
    (act : Array (Option (Array Shd × Bool))) (ids : Array Group.Out)
    {ty : FKind} (hkind : c.kind = .mma ty) :
    let out := collShs c line vlen act ids
    ((∃ k, k < Group.SIMD ∧ laneOn act k = false) →
      ∀ l, l < Group.SIMD → laneOn act l = true →
        ∀ j, j < vlen.getD 2 → ((out.getD l .exact).get j).allBitsExact = false) ∧
    ((∀ k, k < Group.SIMD → laneOn act k = true) →
      ∀ l, l < Group.SIMD →
        (∀ j, 2 ≤ j → j < vlen.getD 2 → ((out.getD l .exact).get j).allBitsExact = false) ∧
        ((((out.getD l .exact).get 0).allBitsExact = true ∨ ((out.getD l .exact).get 1).allBitsExact = true) →
          ∀ k, k < Group.SIMD → ∀ i, i < 3 →
            ((laneOpnd act k i).get 0).summary.bitsExact = true ∧
            ((laneOpnd act k i).get 1).summary.bitsExact = true)) := by
  intro out
  have hdef : out =
      let n := vlen.getD 2
      let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
      let mark (k : Kind) (t : Bool := false) : Shd := .one { bad := some { kind := k, line, taint := t } }
      if (List.range Group.SIMD).any (!laneOn act ·) then
        let s : Shd := .many (Array.replicate n (mark .inactive anyPt))
        (List.range Group.SIMD).foldl (fun o l => if laneOn act l then o.set! l s else o)
          (Array.replicate Group.SIMD .exact)
      else
        let x0 := (List.range Group.SIMD).foldl (fun a l =>
          (List.range 3).foldl (fun a i =>
            let s := laneOpnd act l i
            CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) {}
        let x := if anyPt then x0.raise else x0
        Array.replicate Group.SIMD (.many (#[Shd.one x, .one x] ++ Array.replicate (n - 2) (mark .undef))) := by
    dsimp only [out]; unfold collShs; rw [hkind]; rfl
  constructor
  · rintro ⟨k0, hk0, hoff0⟩ l hl hon j hj
    have hany : (List.range Group.SIMD).any (!laneOn act ·) = true := by
      rw [List.any_eq_true]
      exact ⟨k0, List.mem_range.2 hk0, by simp [hoff0]⟩
    rw [hdef]; dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hany)]
    let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
    let s : Shd := .many (Array.replicate (vlen.getD 2) (.one { bad := some { kind := .inactive, line, taint := anyPt } }))
    suffices ∀ (ls : List Nat) (o : Array Shd) (ho : o.size = Group.SIMD),
        ∃ hsz : (ls.foldl (fun o m => if laneOn act m then o.set! m s else o) o).size = Group.SIMD,
          (ls.foldl (fun o m => if laneOn act m then o.set! m s else o) o)[l]'(by omega) =
            if l ∈ ls ∧ laneOn act l = true then s else o[l]'(by omega) by
      obtain ⟨hsz, hget⟩ := this (List.range Group.SIMD) (Array.replicate Group.SIMD Shd.exact) (by simp)
      have hmem : l ∈ List.range Group.SIMD := List.mem_range.2 hl
      change (((List.range Group.SIMD).foldl (fun (o : Array Shd) m => if laneOn act m then o.set! m s else o)
        (Array.replicate Group.SIMD Shd.exact)).getD l Shd.exact |>.get j).allBitsExact = false
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some, hget]
      simp only [hmem, hon, and_self, ite_true]
      simp [s, Shd.get, Array.getElem?_eq_getElem (by simp [hj] : j < (Array.replicate (vlen.getD 2) _).size),
        Sh.bitsExact, Kind.varies]
    intro ls
    induction ls with
    | nil => intro o ho; exact ⟨ho, by simp⟩
    | cons m ms ih =>
      intro o ho
      simp only [List.foldl_cons, List.mem_cons]
      have ho1 : (if laneOn act m then o.set! m s else o).size = Group.SIMD := by split <;> simp [ho]
      obtain ⟨hsz, hget⟩ := ih _ ho1
      refine ⟨hsz, ?_⟩
      rw [hget]
      by_cases hms : l ∈ ms ∧ laneOn act l = true
      · simp [hms.1, hms.2]
      · have hn1 : ¬ (l ∈ ms ∧ laneOn act l = true) := hms
        rw [ite_eq_right_of_eq_false _ _ (eq_false hn1)]
        by_cases e : l = m
        · subst e
          by_cases hm : laneOn act l = true
          · simp [hm, Array.set!_eq_setIfInBounds]
          · simp [hm]
        · have hne : m ≠ l := Ne.symm e
          have hn2 : ¬ ((l = m ∨ l ∈ ms) ∧ laneOn act l = true) := by
            rintro ⟨rfl | h1, h2⟩
            · exact e rfl
            · exact hms ⟨h1, h2⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hn2)]
          split
          · have h1 : (o.set! m s)[l]'(by simp [ho, hl]) = (o.setIfInBounds m s)[l]'(by simp [ho, hl]) := by
              simp only [Array.set!_eq_setIfInBounds]
            rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, hne]
          · rfl
  · intro hall_on l hl
    have hnany : (List.range Group.SIMD).any (!laneOn act ·) = false := by
      rw [List.any_eq_false]
      intro m hm; simp [hall_on m (List.mem_range.1 hm)]
    rw [hdef]; dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hnany]))]
    let anyPt := (List.range Group.SIMD).any fun l => laneOn act l && lanePt act l
    let x0 := (List.range Group.SIMD).foldl (fun a l =>
      (List.range 3).foldl (fun a i =>
        let s := laneOpnd act l i
        CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) {}
    let x := if anyPt then x0.raise else x0
    have hgd : (Array.replicate Group.SIMD
        (Shd.many (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })))).getD l Shd.exact =
        Shd.many (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })) := by
      rw [Array.getD, dite_eq_left_of_eq_true (eq_true (by simp [hl]))]; simp
    rw [hgd]
    constructor
    · intro j hj1 hj2
      have hlt : j < (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })).size := by
        simp; omega
      simp only [Shd.get, Array.getElem?_eq_getElem hlt, Option.getD_some]
      rw [Array.getElem_append_right (by simp; omega)]
      simp [Sh.bitsExact, Kind.varies]
    · intro h01 k hk i hi
      have h0lt : 0 < (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })).size := by simp; omega
      have h1lt : 1 < (#[Shd.one x, Shd.one x] ++ Array.replicate (vlen.getD 2 - 2) (Shd.one { bad := some { kind := .undef, line } })).size := by simp; omega
      have hx_ex : x.bitsExact = true := by
        rcases h01 with h0 | h1
        · simp only [Shd.get, Array.getElem?_eq_getElem h0lt, Option.getD_some,
            Array.getElem_append_left (by simp : 0 < #[Shd.one x, Shd.one x].size),
            List.getElem_toArray, List.getElem_cons_zero, Shd.allBitsExact_one] at h0
          exact h0
        · simp only [Shd.get, Array.getElem?_eq_getElem h1lt, Option.getD_some,
            Array.getElem_append_left (by simp : 1 < #[Shd.one x, Shd.one x].size),
            List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
            Shd.allBitsExact_one] at h1
          exact h1
      have hx0_ex : x0.bitsExact = true := by
        dsimp only [x] at hx_ex
        split at hx_ex
        · simp [Sh.raise, Sh.bitsExact] at hx_ex
        · exact hx_ex
      have hfold_outer : ∀ (ls : List Nat) (init : Sh),
          (ls.foldl (fun a m =>
            (List.range 3).foldl (fun a i =>
              let s := laneOpnd act m i
              CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a) init).bitsExact = true →
          init.bitsExact = true ∧ ∀ m ∈ ls, ∀ i ∈ List.range 3,
            ((laneOpnd act m i).get 0).summary.bitsExact = true ∧
            ((laneOpnd act m i).get 1).summary.bitsExact = true := by
        intro ls
        induction ls with
        | nil => intro init h; exact ⟨h, fun _ hm => nomatch hm⟩
        | cons m ms ih =>
          intro init h
          simp only [List.foldl_cons] at h
          obtain ⟨h1, h2⟩ := ih _ h
          have hinner : ∀ (is : List Nat) (a0 : Sh),
              (is.foldl (fun a i =>
                let s := laneOpnd act m i
                CollSh.comb (CollSh.comb a (s.get 0).summary) (s.get 1).summary) a0).bitsExact = true →
              a0.bitsExact = true ∧ ∀ i ∈ is,
                ((laneOpnd act m i).get 0).summary.bitsExact = true ∧
                ((laneOpnd act m i).get 1).summary.bitsExact = true := by
            intro is
            induction is with
            | nil => intro a0 h'; exact ⟨h', fun _ hi' => nomatch hi'⟩
            | cons i0 is' ihi =>
              intro a0 h'
              simp only [List.foldl_cons] at h'
              obtain ⟨ha, hb⟩ := ihi _ h'
              obtain ⟨hc, hd⟩ := comb_bitsExact ha
              obtain ⟨he, hf'⟩ := comb_bitsExact hc
              refine ⟨he, fun i' hi' => ?_⟩
              rcases List.mem_cons.1 hi' with rfl | hi'
              · exact ⟨hf', hd⟩
              · exact hb i' hi'
          obtain ⟨h3, h4⟩ := hinner (List.range 3) init h1
          refine ⟨h3, fun m' hm' => ?_⟩
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact h4
          · exact h2 m' hm'
      exact (hfold_outer (List.range Group.SIMD) {} hx0_ex).2 k (List.mem_range.2 hk) i (List.mem_range.2 hi)

end AIRLean.Sem.MemShadowSound
