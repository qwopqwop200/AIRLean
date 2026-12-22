import AIRLean.Sem.MemShadowSound
import AIRLean.Sem.FinderSound

/-!
# Soundness of `MemSh` overlay mode and parallel-TG access-set logs

Extends `Sem.MemShadowSound` and `Sem.FinderSound` to the two parallel-threadgroup modes
used by `Sem.EvalDriver`:

1. **`MemSh` sparse 4 KiB page overlay (`m.pg = none`, `m.ov = some ov`)**:
   - `ShOverlay.WF`, `ShOverlay.RangesCover`, and `MemSh.Overlay` state well-formedness of the
     sparse page overlay over a read-only backing `ByteArray`.
   - `ovScan_spec` proves `Shadow.ovScan` matches the exact bitwise OR/AND specification of
     `Shadow.scanBytes` over `ovByte st ov`.
   - `ovSetRange_spec` proves `Shadow.ovSetRange` preserves `ShOverlay.WF` and `RangesCover`
     and updates bytes identically to `Shadow.setBytes`.
   - `memSh_ov_setRange`, `memSh_ov_store_byte`, `memSh_ov_taint_byte` lift the byte-update
     laws of `MemSh` to overlay mode.
   - `memSh_ov_load_eq_flat`, `memSh_ov_exactIn_eq_flat`, `memSh_ov_leafFast_eq_flat`, and
     `memSh_ov_loadSh_eq_flat` prove exact behavioral equivalence between an overlay `MemSh`
     and its flattened flat `MemSh`, immediately yielding `memSh_ov_load_bitsExact`,
     `memSh_ov_exactIn_iff`, `memSh_ov_taint_inexact`, `memSh_ov_store_load_bitsExact`,
     `memSh_ov_leafFast_eq_load`, and `memSh_ov_loadSh_bitsExact`.
   - `materializeOverlay_spec` proves the range-by-range `copySlice` commit performed by
     `EvalDriver.commitPar` reproduces `ovByte st ov j` byte-for-byte on the base `ByteArray`.

2. **Parallel-TG access-set log mode (`r.hz.log = some entries`)**:
   - `HzLogValid` states well-formedness in log mode (`log.isSome` and tracked sizes `< USize.size`).
   - `replayHzLog` models the exact log replay performed by `EvalDriver.commitPar`.
   - `hzRec_log_spec` and `hzRec_log_replay_equiv` prove that `Run.hzRec` in log mode appends
     the exact entry whose replay matches direct-mode `Run.hzRec` mask-for-mask.
   - `replayHzLog_valid`, `replayHzLog_mono`, `replayHzLog_sets`, `replayHzLog_exact_bit`
     prove that replaying any log preserves `FinderSound.HzValid` and `FinderSound.HzMono`,
     sets every logged range's bit, and sets bit `1` only for untainted entries.
   - `access_hzLog` proves `Run.access` in log mode preserves `HzLogValid`, only appends the
     single `hzRec` entry (prefix monotonicity), and commutes with `replayHzLog`.
-/

namespace AIRLean.Sem.Shadow

/-- Well-formedness of a sparse 4 KiB page overlay `ov` over read-only backing array `st`:
`st.size < USize.size`, and every materialized page `p` starts within `st` and has exact
length `min (p * ovPage + ovPage) st.size - p * ovPage`. -/
def ShOverlay.WF (st : ByteArray) (ov : ShOverlay) : Prop :=
  st.size < USize.size ∧
  ∀ p pg, ov.pages.get? p = some pg →
    p * ovPage < st.size ∧ pg.size = min (p * ovPage + ovPage) st.size - p * ovPage

/-- Every byte where `ov` differs from `st` is covered by some recorded half-open interval
in `ov.ranges`. -/
def ShOverlay.RangesCover (st : ByteArray) (ov : ShOverlay) : Prop :=
  ∀ j, ovByte st ov j ≠ byteAt st j → ∃ r ∈ ov.ranges, r.1 ≤ j ∧ j < r.2

/-- A `MemSh` in parallel-TG overlay mode (`pg = none`, `ov = some ov`, `ov.WF st`). -/
def MemSh.Overlay (m : MemSh) : Prop :=
  m.pg = none ∧ ∃ ov, m.ov = some ov ∧ ov.WF m.st

/-- The flat backing array semantically represented by `ov` over `st`. -/
def ovFlatten (st : ByteArray) (ov : ShOverlay) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin st.size) => ovByte st ov i.val⟩

/-- Materialized flat `MemSh` equivalent to an overlay `MemSh`. -/
def MemSh.flatten (m : MemSh) (ov : ShOverlay) : MemSh :=
  { m with st := ovFlatten m.st ov, ov := none }

end AIRLean.Sem.Shadow

namespace AIRLean.Sem.MemShadowOverlaySound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.Finder
open AIRLean.Sem.Group (Loc)
open AIRLean.Sem.MemShadowSound
open AIRLean.Sem.FinderSound

/-! ## Helpers on `ShOverlay`, `ovByte`, `ovScan`, `ovSetRange` -/

theorem ovPage_pos : 0 < ovPage := by decide

private theorem range'_succ_right (s k : Nat) :
    List.range' s (k + 1) = List.range' s k ++ [s + k] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show List.range' s (k + 1 + 1) = s :: List.range' (s + 1) (k + 1) from rfl,
        show List.range' s (k + 1) = s :: List.range' (s + 1) k from rfl,
        List.cons_append, ih (s + 1)]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem ovByte_past_size {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) {j : Nat}
    (hge : st.size ≤ j) : ovByte st ov j = 0 := by
  unfold ovByte
  cases hp : ov.pages.get? (j / ovPage) with
  | none =>
    simp only [byteAt_eq]
    simp [show ¬ j < st.size by omega]
  | some pg =>
    obtain ⟨hlt, hsz⟩ := hwf.2 (j / ovPage) pg hp
    have hdiv := Nat.div_add_mod j ovPage
    have hmul : (j / ovPage) * ovPage + j % ovPage = j := by rw [Nat.mul_comm]; exact hdiv
    have hnot : ¬ j % ovPage < pg.size := by omega
    simp only [byteAt_eq, hnot, ↓reduceDIte]

private theorem u32_and_ff_low (acc : UInt32) : (acc &&& 0xFF).toUInt8 = acc.toUInt8 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, show (0xFF : UInt32).toBitVec = 255#32 from rfl]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem u32_and_ff_high (acc : UInt32) : ((acc &&& 0xFF) >>> 8).toUInt8 = 0 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and,
    UInt8.toBitVec_zero, BitVec.getLsbD_zero,
    show (0xFF : UInt32).toBitVec = 255#32 from rfl,
    show (8 : UInt32).toBitVec % 32 = (8#32 : BitVec 32) from rfl,
    show ∀ y : BitVec 32, y >>> (8#32 : BitVec 32) = y >>> 8 from fun _ => rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem ovScanPage_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st)
    (p a b : Nat) (acc : UInt32) (ha : p * ovPage ≤ a) (hb : b ≤ p * ovPage + ovPage) :
    let res : UInt32 := match ov.pages.get? p with
      | some pg => scanBytes pg (a - p * ovPage) (b - p * ovPage) acc
      | none => scanBytes st a b acc
    (∀ m : UInt8, (res.toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ j, a ≤ j → j < b → (ovByte st ov j &&& m = 0)) ∧
    (∀ m : UInt8, ((res >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, a ≤ j → j < b → (ovByte st ov j &&& m = m)) := by
  dsimp only
  have hdiv_eq : ∀ j, a ≤ j → j < b → j / ovPage = p ∧ j % ovPage = j - p * ovPage := by
    intro j hj1 hj2
    have hd : j / ovPage = p := by
      have h1 : p * ovPage ≤ j := by omega
      have h2 : j < (p + 1) * ovPage := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : p ≤ j / ovPage := (Nat.le_div_iff_mul_le ovPage_pos).2 h1
      have h4 : j / ovPage < p + 1 := (Nat.div_lt_iff_lt_mul ovPage_pos).2 h2
      omega
    have hm : j % ovPage = j - p * ovPage := by
      have hdm := Nat.div_add_mod j ovPage
      rw [hd, Nat.mul_comm] at hdm; omega
    exact ⟨hd, hm⟩
  cases hp : ov.pages.get? p with
  | none =>
    have hs := scanBytes_spec st a b acc hwf.1
    refine ⟨fun m => ?_, fun m => ?_⟩
    · rw [hs.1 m]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
        rw [ovByte, (hdiv_eq j hj1 hj2).1, hp]; exact h2 j hj1 hj2
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
        have h := h2 j hj1 hj2; rw [ovByte, (hdiv_eq j hj1 hj2).1, hp] at h; exact h
    · rw [hs.2 m]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
        rw [ovByte, (hdiv_eq j hj1 hj2).1, hp]; exact h2 j hj1 hj2
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
        have h := h2 j hj1 hj2; rw [ovByte, (hdiv_eq j hj1 hj2).1, hp] at h; exact h
  | some pg =>
    obtain ⟨hlt, hsz⟩ := hwf.2 p pg hp
    have hpg_us : pg.size < USize.size := by have := hwf.1; omega
    have hs := scanBytes_spec pg (a - p * ovPage) (b - p * ovPage) acc hpg_us
    refine ⟨fun m => ?_, fun m => ?_⟩
    · rw [hs.1 m]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
        obtain ⟨hd, hm⟩ := hdiv_eq j hj1 hj2
        rw [ovByte, hd, hp, hm]
        exact h2 (j - p * ovPage) (by omega) (by omega)
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun k hk1 hk2 => ?_⟩
        have hj1 : a ≤ p * ovPage + k := by omega
        have hj2 : p * ovPage + k < b := by omega
        have h := h2 (p * ovPage + k) hj1 hj2
        obtain ⟨hd, hm⟩ := hdiv_eq (p * ovPage + k) hj1 hj2
        rw [ovByte, hd, hp, hm, show p * ovPage + k - p * ovPage = k by omega] at h
        exact h
    · rw [hs.2 m]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun j hj1 hj2 => ?_⟩
        obtain ⟨hd, hm⟩ := hdiv_eq j hj1 hj2
        rw [ovByte, hd, hp, hm]
        exact h2 (j - p * ovPage) (by omega) (by omega)
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun k hk1 hk2 => ?_⟩
        have hj1 : a ≤ p * ovPage + k := by omega
        have hj2 : p * ovPage + k < b := by omega
        have h := h2 (p * ovPage + k) hj1 hj2
        obtain ⟨hd, hm⟩ := hdiv_eq (p * ovPage + k) hj1 hj2
        rw [ovByte, hd, hp, hm, show p * ovPage + k - p * ovPage = k by omega] at h
        exact h

private theorem forIn_rco_eq_foldl {α : Type} (lo hi : Nat) (init : α) (f : Nat → α → α) :
    (Id.run do
      let mut s := init
      for p in [lo : hi] do
        s := f p s
      return s) = (List.range' lo (hi - lo)).foldl (fun s p => f p s) init := by
  simp [Id.run]
  rfl

/-- Bitwise specification of `Shadow.ovScan`: identical to `scanBytes_spec` over `ovByte st ov`. -/
theorem ovScan_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st)
    (lo hi : Nat) (acc : UInt32) :
    (∀ m : UInt8, ((ovScan st ov lo hi acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ j, lo ≤ j → j < hi → (ovByte st ov j &&& m = 0)) ∧
    (∀ m : UInt8, (((ovScan st ov lo hi acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, lo ≤ j → j < hi → (ovByte st ov j &&& m = m)) := by
  unfold ovScan
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    have hscan_stop : ∀ (acc1 : UInt32),
        let stop := min hi st.size
        lo < stop →
        let p0 := lo / ovPage
        let p1 := (stop - 1) / ovPage
        let res := if p0 == p1 then
            match ov.pages.get? p0 with
            | some pg => scanBytes pg (lo - p0 * ovPage) (stop - p0 * ovPage) acc1
            | none => scanBytes st lo stop acc1
          else Id.run do
            let mut acc := acc1
            for p in [p0 : p1 + 1] do
              let pLo := p * ovPage
              let a := max lo pLo
              let b := min stop (pLo + ovPage)
              acc := match ov.pages.get? p with
                | some pg => scanBytes pg (a - pLo) (b - pLo) acc
                | none => scanBytes st a b acc
            return acc
        (∀ m : UInt8, (res.toUInt8 &&& m = 0) ↔
          (acc1.toUInt8 &&& m = 0) ∧ ∀ j, lo ≤ j → j < stop → (ovByte st ov j &&& m = 0)) ∧
        (∀ m : UInt8, ((res >>> 8).toUInt8 &&& m = m) ↔
          ((acc1 >>> 8).toUInt8 &&& m = m) ∧ ∀ j, lo ≤ j → j < stop → (ovByte st ov j &&& m = m)) := by
      intro acc1 stop hlo_stop p0 p1
      dsimp only
      have hp0_le : p0 * ovPage ≤ lo := Nat.div_mul_le_self lo ovPage
      have hp1_lt : stop - 1 < (p1 + 1) * ovPage := by
        rw [Nat.add_mul, Nat.one_mul]
        have hdm := Nat.div_add_mod (stop - 1) ovPage
        have hltm := Nat.mod_lt (stop - 1) ovPage_pos
        dsimp only [p1]; rw [Nat.mul_comm] at hdm; omega
      have hp0_le_p1 : p0 ≤ p1 := Nat.div_le_div_right (by omega)
      by_cases heq : p0 = p1
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
        have hb : stop ≤ p1 * ovPage + ovPage := by
          rw [Nat.add_mul, Nat.one_mul] at hp1_lt; omega
        exact ovScanPage_spec hwf p1 lo stop acc1 (by rw [← heq]; exact hp0_le) hb
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        let step : UInt32 → Nat → UInt32 := fun acc p =>
          let pLo := p * ovPage
          let a := max lo pLo
          let b := min stop (pLo + ovPage)
          match ov.pages.get? p with
          | some pg => scanBytes pg (a - pLo) (b - pLo) acc
          | none => scanBytes st a b acc
        rw [forIn_rco_eq_foldl p0 (p1 + 1) acc1 (fun p s => step s p)]
        have hfold : ∀ (k : Nat) (acc0 : UInt32), p0 + k ≤ p1 + 1 →
            let res := (List.range' p0 k).foldl step acc0
            (∀ m : UInt8, (res.toUInt8 &&& m = 0) ↔
              (acc0.toUInt8 &&& m = 0) ∧
              ∀ j, lo ≤ j → j < min stop ((p0 + k) * ovPage) → (ovByte st ov j &&& m = 0)) ∧
            (∀ m : UInt8, ((res >>> 8).toUInt8 &&& m = m) ↔
              ((acc0 >>> 8).toUInt8 &&& m = m) ∧
              ∀ j, lo ≤ j → j < min stop ((p0 + k) * ovPage) → (ovByte st ov j &&& m = m)) := by
          intro k
          induction k with
          | zero =>
            intro acc0 _
            simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
            refine ⟨fun m => ⟨fun h => ⟨h, fun j hj1 hj2 => by omega⟩, fun h => h.1⟩,
                    fun m => ⟨fun h => ⟨h, fun j hj1 hj2 => by omega⟩, fun h => h.1⟩⟩
          | succ k ih =>
            intro acc0 hk
            rw [range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hprev := ih acc0 (by omega)
            have hpg := ovScanPage_spec hwf (p0 + k) (max lo ((p0 + k) * ovPage))
              (min stop ((p0 + k) * ovPage + ovPage))
              ((List.range' p0 k).foldl step acc0) (Nat.le_max_right _ _) (Nat.min_le_right _ _)
            have hmul_eq : (p0 + (k + 1)) * ovPage = (p0 + k) * ovPage + ovPage := by
              rw [show p0 + (k + 1) = (p0 + k) + 1 by omega, Nat.add_mul, Nat.one_mul]
            refine ⟨fun m => ?_, fun m => ?_⟩
            · rw [hpg.1 m, hprev.1 m, hmul_eq]
              constructor
              · rintro ⟨⟨ha, h1⟩, h2⟩
                refine ⟨ha, fun j hj1 hj2 => ?_⟩
                by_cases hsplit : j < (p0 + k) * ovPage
                · exact h1 j hj1 (by omega)
                · exact h2 j (by omega) (by omega)
              · rintro ⟨ha, hall⟩
                exact ⟨⟨ha, fun j hj1 hj2 => hall j hj1 (by omega)⟩,
                  fun j hj1 hj2 => hall j (by omega) (by omega)⟩
            · rw [hpg.2 m, hprev.2 m, hmul_eq]
              constructor
              · rintro ⟨⟨ha, h1⟩, h2⟩
                refine ⟨ha, fun j hj1 hj2 => ?_⟩
                by_cases hsplit : j < (p0 + k) * ovPage
                · exact h1 j hj1 (by omega)
                · exact h2 j (by omega) (by omega)
              · rintro ⟨ha, hall⟩
                exact ⟨⟨ha, fun j hj1 hj2 => hall j hj1 (by omega)⟩,
                  fun j hj1 hj2 => hall j (by omega) (by omega)⟩
        have hfin := hfold (p1 + 1 - p0) acc1 (by omega)
        have hmin_eq : min stop ((p0 + (p1 + 1 - p0)) * ovPage) = stop := by
          rw [show p0 + (p1 + 1 - p0) = p1 + 1 by omega]; omega
        rw [hmin_eq] at hfin
        exact hfin
    by_cases hhi : hi ≤ st.size
    · simp only [hhi, ↓reduceIte]
      have hstop : min hi st.size = hi := by omega
      have hnotge : ¬ lo ≥ min hi st.size := by omega
      simp only [hnotge, ↓reduceIte]
      have hs := hscan_stop acc (by omega)
      dsimp only at hs
      simp only [hstop] at hs ⊢
      exact hs
    · simp only [hhi, ↓reduceIte]
      have hstop : min hi st.size = st.size := by omega
      by_cases hge : lo ≥ min hi st.size
      · simp only [hge, ↓reduceIte]
        constructor
        · intro m
          rw [u32_and_ff_low]
          constructor
          · intro ha; refine ⟨ha, fun j hj1 _ => ?_⟩
            rw [ovByte_past_size hwf (by omega)]; simp
          · exact fun h => h.1
        · intro m
          rw [u32_and_ff_high]
          constructor
          · intro hm0
            have hm : m = 0 := by simpa using hm0.symm
            subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
          · rintro ⟨_, hall⟩
            have h0 := hall lo (Nat.le_refl _) hlt
            rw [ovByte_past_size hwf (by omega)] at h0
            have hm : m = 0 := by simpa using h0.symm
            subst hm; simp
      · simp only [hge, ↓reduceIte]
        have hs := hscan_stop (acc &&& 0xFF) (by omega)
        dsimp only at hs
        constructor
        · intro m
          refine (hs.1 m).trans ?_
          rw [u32_and_ff_low]
          constructor
          · rintro ⟨ha, hrest⟩
            refine ⟨ha, fun j hj1 hj2 => ?_⟩
            by_cases hjs : j < st.size
            · exact hrest j hj1 (by omega)
            · rw [ovByte_past_size hwf (by omega)]; simp
          · rintro ⟨ha, hall⟩
            exact ⟨ha, fun j hj1 hj2 => hall j hj1 (by omega)⟩
        · intro m
          refine (hs.2 m).trans ?_
          rw [u32_and_ff_high]
          constructor
          · rintro ⟨hm0, _⟩
            have hm : m = 0 := by simpa using hm0.symm
            subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
          · rintro ⟨_, hall⟩
            have h0 := hall st.size (by omega) (by omega)
            rw [ovByte_past_size hwf (Nat.le_refl _)] at h0
            have hm : m = 0 := by simpa using h0.symm
            subst hm; exact ⟨by simp, fun _ _ _ => by simp⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩,
           fun m => ⟨fun ha => ⟨ha, fun _ h1 h2 => by omega⟩, fun ha => ha.1⟩⟩

private theorem array_mem_setBang {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) :
    ∀ x, x ∈ a.set! i v ↔ x = v ∨ ∃ (k : Nat) (hk : k < a.size), k ≠ i ∧ a[k] = x := by
  intro x
  have hset : a.set! i v = a.set i v hi := by
    change a.setIfInBounds i v = a.set i v hi
    simp [Array.setIfInBounds, hi]
  rw [hset]
  constructor
  · intro hm
    obtain ⟨k, hk, hget⟩ := Array.mem_iff_getElem.1 hm
    rw [Array.size_set] at hk
    by_cases e : i = k
    · subst e; simp only [Array.getElem_set_self] at hget; exact .inl hget.symm
    · simp only [Array.getElem_set, e, ↓reduceIte] at hget
      exact .inr ⟨k, hk, Ne.symm e, hget⟩
  · rintro (rfl | ⟨k, hk, hne, rfl⟩)
    · rw [Array.mem_iff_getElem]
      exact ⟨i, by rw [Array.size_set]; exact hi, by simp⟩
    · rw [Array.mem_iff_getElem]
      exact ⟨k, by rw [Array.size_set]; exact hk, by simp [Array.getElem_set, Ne.symm hne]⟩

/-- Exact byte-wise specification of `Shadow.ovSetRange`: preserves `ShOverlay.WF` and
`ShOverlay.RangesCover`, and updates bytes in `[lo, min hi st.size)` identically to `setBytes`. -/
theorem ovSetRange_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st)
    (lo hi : Nat) (keep set : UInt8) :
    let ov' := ovSetRange st ov lo hi keep set
    ov'.WF st ∧
    (∀ j, ovByte st ov' j =
      if lo ≤ j ∧ j < min hi st.size then (ovByte st ov j &&& keep) ||| set else ovByte st ov j) ∧
    (ov.RangesCover st → ov'.RangesCover st) := by
  dsimp only
  by_cases hge : lo ≥ min hi st.size
  · unfold ovSetRange
    simp only [hge, ↓reduceIte, Id.run, pure]
    refine ⟨hwf, fun j => ?_, fun hc => hc⟩
    have hnot : ¬ (lo ≤ j ∧ j < min hi st.size) := by omega
    simp [hnot]
  · rcases ov with ⟨pages0, ranges0⟩
    let stop := min hi st.size
    have hlo_stop : lo < stop := by omega
    let p0 := lo / ovPage
    let p1 := (stop - 1) / ovPage
    have hp0_le : p0 * ovPage ≤ lo := Nat.div_mul_le_self lo ovPage
    have hp0_le_p1 : p0 ≤ p1 := Nat.div_le_div_right (by omega)
    have hp1_lt : stop - 1 < (p1 + 1) * ovPage := by
      rw [Nat.add_mul, Nat.one_mul]
      have hdm := Nat.div_add_mod (stop - 1) ovPage
      have hltm := Nat.mod_lt (stop - 1) ovPage_pos
      dsimp only [p1]; rw [Nat.mul_comm] at hdm; omega
    let step : Std.HashMap Nat ByteArray → Nat → Std.HashMap Nat ByteArray := fun pages p =>
      let pLo := p * ovPage
      let pHi := min (pLo + ovPage) st.size
      let a := max lo pLo - pLo
      let b := min stop pHi - pLo
      let pg := match pages.get? p with
        | some pg => pg
        | none => st.extract pLo pHi
      (pages.erase p).insert p (setBytes pg a b keep set)
    have hstep_spec : ∀ (pages : Std.HashMap Nat ByteArray) (p : Nat),
        p * ovPage < st.size →
        (∀ q pg, pages.get? q = some pg →
          q * ovPage < st.size ∧ pg.size = min (q * ovPage + ovPage) st.size - q * ovPage) →
        (∀ q pg, (step pages p).get? q = some pg →
          q * ovPage < st.size ∧ pg.size = min (q * ovPage + ovPage) st.size - q * ovPage) ∧
        (∀ j, ovByte st ⟨step pages p, #[]⟩ j =
          if max lo (p * ovPage) ≤ j ∧ j < min stop (p * ovPage + ovPage)
          then (ovByte st ⟨pages, #[]⟩ j &&& keep) ||| set
          else ovByte st ⟨pages, #[]⟩ j) := by
      intro pages p hp_lt hpwf
      let pLo := p * ovPage
      let pHi := min (pLo + ovPage) st.size
      let a := max lo pLo - pLo
      let b := min stop pHi - pLo
      let pg0 := match pages.get? p with
        | some pg => pg
        | none => st.extract pLo pHi
      have hpg0_sz : pg0.size = pHi - pLo := by
        dsimp only [pg0]
        cases hget : pages.get? p with
        | some pg => exact (hpwf p pg hget).2
        | none => exact (byteAt_extract st pLo pHi 0 (by omega) (Nat.min_le_right _ _)).1
      have hpg0_us : pg0.size < USize.size := by have := hwf.1; omega
      have hpg0_byte : ∀ k, k < pHi - pLo → byteAt pg0 k = ovByte st ⟨pages, #[]⟩ (pLo + k) := by
        intro k hk
        have hd : (pLo + k) / ovPage = p := by
          have h1 : p * ovPage ≤ pLo + k := by omega
          have h2 : pLo + k < (p + 1) * ovPage := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h3 : p ≤ (pLo + k) / ovPage := (Nat.le_div_iff_mul_le ovPage_pos).2 h1
          have h4 : (pLo + k) / ovPage < p + 1 := (Nat.div_lt_iff_lt_mul ovPage_pos).2 h2
          omega
        have hm : (pLo + k) % ovPage = k := by
          have hdm := Nat.div_add_mod (pLo + k) ovPage
          rw [hd, Nat.mul_comm] at hdm; omega
        unfold ovByte; dsimp only [pg0]; rw [hd, hm]
        cases hget : pages.get? p with
        | some pg => rfl
        | none =>
          have he := (byteAt_extract st pLo pHi k (by omega) (Nat.min_le_right _ _)).2
          rw [he]; simp [hk]
      have hmap : ∀ q, (step pages p).get? q =
          if p == q then some (setBytes pg0 a b keep set) else pages.get? q := by
        intro q
        simp only [step, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
          Std.HashMap.getElem?_erase]
        cases hq : (p == q) <;> simp [hq, pg0, a, b, pLo, pHi]
      constructor
      · intro q pg hq
        rw [hmap q] at hq
        by_cases e : p = q
        · subst e
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          exact ⟨hp_lt, (size_setBytes pg0 a b keep set hpg0_us).trans hpg0_sz⟩
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte] at hq
          exact hpwf q pg hq
      · intro j
        unfold ovByte
        dsimp only
        rw [hmap (j / ovPage)]
        by_cases e : p = j / ovPage
        · simp only [e, beq_self_eq_true, ↓reduceIte]
          have hdiv := Nat.div_add_mod j ovPage
          have hmul : pLo + j % ovPage = j := by
            dsimp only [pLo]; rw [e, Nat.mul_comm]; exact hdiv
          have hmod_lt : j % ovPage < ovPage := Nat.mod_lt j ovPage_pos
          rw [byteAt_setBytes pg0 a b keep set (j % ovPage) hpg0_us, hpg0_sz]
          by_cases hin : max lo pLo ≤ j ∧ j < min stop (pLo + ovPage)
          · have hcond : a ≤ j % ovPage ∧ j % ovPage < min b (pHi - pLo) := by
              dsimp only [a, b, pHi, stop] at *; omega
            have hin' : max lo (j / ovPage * ovPage) ≤ j ∧ j < min stop (j / ovPage * ovPage + ovPage) := by
              dsimp only [pLo] at hin; rwa [← e]
            simp only [hcond, hin', ↓reduceIte]
            rw [hpg0_byte (j % ovPage) (by dsimp only [pHi, stop] at *; omega), hmul]
            unfold ovByte; rfl
          · have hnot : ¬ (a ≤ j % ovPage ∧ j % ovPage < min b (pHi - pLo)) := by
              dsimp only [a, b, pHi, stop] at *; omega
            have hnot' : ¬ (max lo (j / ovPage * ovPage) ≤ j ∧ j < min stop (j / ovPage * ovPage + ovPage)) := by
              dsimp only [pLo] at hin; rwa [← e]
            simp only [hnot, hnot', ↓reduceIte]
            by_cases hlt : j % ovPage < pHi - pLo
            · rw [hpg0_byte (j % ovPage) hlt, hmul]; rfl
            · rw [byteAt_eq]; simp only [hpg0_sz, hlt, ↓reduceDIte]
              have hjge : st.size ≤ j := by dsimp only [pHi] at hlt; omega
              exact (ovByte_past_size (ov := ⟨pages, #[]⟩) ⟨hwf.1, hpwf⟩ hjge).symm
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ (max lo (p * ovPage) ≤ j ∧ j < min stop (p * ovPage + ovPage)) := by
            intro h
            have h1 : p * ovPage ≤ j := by omega
            have h2 : j < (p + 1) * ovPage := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h3 : p ≤ j / ovPage := (Nat.le_div_iff_mul_le ovPage_pos).2 h1
            have h4 : j / ovPage < p + 1 := (Nat.div_lt_iff_lt_mul ovPage_pos).2 h2
            omega
          simp [hnot]
    have hfold : ∀ (k : Nat), p0 + k ≤ p1 + 1 →
        let pages' := (List.range' p0 k).foldl step pages0
        (∀ q pg, pages'.get? q = some pg →
          q * ovPage < st.size ∧ pg.size = min (q * ovPage + ovPage) st.size - q * ovPage) ∧
        (∀ j, ovByte st ⟨pages', #[]⟩ j =
          if lo ≤ j ∧ j < min stop ((p0 + k) * ovPage)
          then (ovByte st ⟨pages0, #[]⟩ j &&& keep) ||| set
          else ovByte st ⟨pages0, #[]⟩ j) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
        exact ⟨hwf.2, fun j => by
          have hnot : ¬ (lo ≤ j ∧ j < min stop (p0 * ovPage)) := by omega
          simp [hnot]⟩
      | succ k ih =>
        intro hk
        rw [range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hpwf, hpbyte⟩ := ih (by omega)
        have hplt : (p0 + k) * ovPage < st.size := by
          have h1 : (p0 + k) * ovPage ≤ p1 * ovPage := Nat.mul_le_mul_right ovPage (by omega)
          have h2 : p1 * ovPage ≤ stop - 1 := Nat.div_mul_le_self (stop - 1) ovPage
          omega
        obtain ⟨hwf', hbyte'⟩ := hstep_spec ((List.range' p0 k).foldl step pages0) (p0 + k) hplt hpwf
        refine ⟨hwf', fun j => ?_⟩
        rw [hbyte' j, hpbyte j]
        have hmul_eq : (p0 + (k + 1)) * ovPage = (p0 + k) * ovPage + ovPage := by
          rw [show p0 + (k + 1) = (p0 + k) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [hmul_eq]
        by_cases h1 : max lo ((p0 + k) * ovPage) ≤ j ∧ j < min stop ((p0 + k) * ovPage + ovPage)
        · have hnot_prev : ¬ (lo ≤ j ∧ j < min stop ((p0 + k) * ovPage)) := by omega
          have hin : lo ≤ j ∧ j < min stop ((p0 + k) * ovPage + ovPage) := by omega
          simp only [h1, ↓reduceIte]; simp only [hnot_prev, ↓reduceIte]; simp only [hin, ↓reduceIte]
        · by_cases hprev : lo ≤ j ∧ j < min stop ((p0 + k) * ovPage)
          · have hin : lo ≤ j ∧ j < min stop ((p0 + k) * ovPage + ovPage) := by omega
            simp only [h1, ↓reduceIte]; simp only [hprev, ↓reduceIte]; simp only [hin, ↓reduceIte]
          · have hnot : ¬ (lo ≤ j ∧ j < min stop ((p0 + k) * ovPage + ovPage)) := by omega
            simp only [h1, ↓reduceIte]; simp only [hprev, ↓reduceIte]; simp only [hnot, ↓reduceIte]
    have hpages_eq : (ovSetRange st { pages := pages0, ranges := ranges0 } lo hi keep set).pages =
        (List.range' p0 (p1 + 1 - p0)).foldl step pages0 := by
      unfold ovSetRange
      simp only [hge, ↓reduceIte]
      exact forIn_rco_eq_foldl p0 (p1 + 1) pages0 (fun p ps => step ps p)
    have hranges_eq : (ovSetRange st { pages := pages0, ranges := ranges0 } lo hi keep set).ranges =
        match ranges0.back? with
        | some (a, b) => if lo ≤ b && a ≤ stop then ranges0.set! (ranges0.size - 1) (min a lo, max b stop)
          else ranges0.push (lo, stop)
        | none => ranges0.push (lo, stop) := by
      unfold ovSetRange
      simp only [hge, ↓reduceIte]
      rfl
    have hov_eq : ovSetRange st { pages := pages0, ranges := ranges0 } lo hi keep set =
        { pages := (List.range' p0 (p1 + 1 - p0)).foldl step pages0,
          ranges := match ranges0.back? with
            | some (a, b) => if lo ≤ b && a ≤ stop then ranges0.set! (ranges0.size - 1) (min a lo, max b stop)
              else ranges0.push (lo, stop)
            | none => ranges0.push (lo, stop) } := by
      cases hres : ovSetRange st { pages := pages0, ranges := ranges0 } lo hi keep set with
      | mk ps rs =>
        rw [hres] at hpages_eq hranges_eq
        cases hpages_eq; cases hranges_eq; rfl
    rw [hov_eq]
    obtain ⟨hwf_fin, hbyte_fin⟩ := hfold (p1 + 1 - p0) (by omega)
    have hmin_eq : min stop ((p0 + (p1 + 1 - p0)) * ovPage) = stop := by
      rw [show p0 + (p1 + 1 - p0) = p1 + 1 by omega]; omega
    simp only [hmin_eq] at hbyte_fin
    refine ⟨⟨hwf.1, hwf_fin⟩, fun j => hbyte_fin j, fun hcov j hne => ?_⟩
    dsimp only
    by_cases hin : lo ≤ j ∧ j < stop
    · cases hback : ranges0.back? with
      | none =>
        exact ⟨(lo, stop), Array.mem_push.2 (.inr rfl), hin.1, hin.2⟩
      | some ab =>
        obtain ⟨a, b⟩ := ab
        by_cases hov : (lo ≤ b && a ≤ stop) = true
        · simp only [hov, ↓reduceIte]
          have hpos : 0 < ranges0.size := by
            cases hsz : ranges0.size with
            | zero => simp [Array.back?, hsz] at hback
            | succ _ => omega
          refine ⟨(min a lo, max b stop), ?_, by omega, by omega⟩
          exact (array_mem_setBang ranges0 (ranges0.size - 1) (min a lo, max b stop) (by omega) _).2 (.inl rfl)
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(lo, stop), Array.mem_push.2 (.inr rfl), hin.1, hin.2⟩
    · have hne0 : ovByte st ⟨pages0, ranges0⟩ j ≠ byteAt st j := by
        have hb := hbyte_fin j
        simp only [hin, ↓reduceIte] at hb
        exact hb ▸ hne
      obtain ⟨r, hr, hr1, hr2⟩ := hcov j hne0
      cases hback : ranges0.back? with
      | none =>
        exact ⟨r, Array.mem_push.2 (.inl hr), hr1, hr2⟩
      | some ab =>
        obtain ⟨a, b⟩ := ab
        by_cases hov : (lo ≤ b && a ≤ stop) = true
        · simp only [hov, ↓reduceIte]
          have hpos : 0 < ranges0.size := by
            cases hsz : ranges0.size with
            | zero => simp [Array.back?, hsz] at hback
            | succ _ => omega
          obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hr
          by_cases hlast : k = ranges0.size - 1
          · subst hlast
            have hget_last : ranges0[ranges0.size - 1] = (a, b) := by
              unfold Array.back? at hback
              simp only [show ranges0.size - 1 < ranges0.size by omega,
                Array.getElem?_eq_getElem, Option.some.injEq] at hback
              exact hback
            rw [hget_last] at hr1 hr2
            refine ⟨(min a lo, max b stop), ?_, by omega, by omega⟩
            exact (array_mem_setBang ranges0 (ranges0.size - 1) (min a lo, max b stop) (by omega) _).2 (.inl rfl)
          · refine ⟨ranges0[k], ?_, hr1, hr2⟩
            exact (array_mem_setBang ranges0 (ranges0.size - 1) (min a lo, max b stop) (by omega) _).2
              (.inr ⟨k, hk, hlast, rfl⟩)
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          exact ⟨r, Array.mem_push.2 (.inl hr), hr1, hr2⟩

/-! ## Exact flat-equivalence of `MemSh` in overlay mode -/

theorem size_ovFlatten (st : ByteArray) (ov : ShOverlay) :
    (ovFlatten st ov).size = st.size := by
  simp only [ovFlatten, ByteArray.size, Array.size_ofFn]

theorem byteAt_ovFlatten {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) (j : Nat) :
    byteAt (ovFlatten st ov) j = ovByte st ov j := by
  rw [byteAt_eq]
  simp only [ovFlatten, ByteArray.size]
  by_cases hj : j < st.data.size
  · simp only [Array.size_ofFn, hj, ↓reduceDIte, Array.getElem_ofFn]
  · simp only [Array.size_ofFn, hj, ↓reduceDIte]
    exact (ovByte_past_size hwf (by rw [ByteArray.size]; omega)).symm

theorem memSh_flatten_flat {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hwf : ov.WF m.st) :
    (m.flatten ov).Flat :=
  ⟨hpg, rfl, by dsimp only [MemSh.flatten]; rw [size_ovFlatten]; exact hwf.1⟩

theorem memSh_ov_byte_eq_flatten {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (j : Nat) :
    m.byte j = (m.flatten ov).byte j := by
  simp only [MemSh.byte, MemSh.flatten, hpg, hov]
  exact (byteAt_ovFlatten hwf j).symm

private theorem u8_eq_of_and_zero_iff {a b : UInt8}
    (h : ∀ m : UInt8, (a &&& m = 0) ↔ (b &&& m = 0)) : a = b := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  let mask : UInt8 := (1 : UInt8) <<< k.toUInt8
  have hmask : ∀ x : UInt8, (x &&& mask = 0) ↔ x.toBitVec.getLsbD k = false := by
    intro x
    have hbit : ∀ i, i < 8 → mask.toBitVec.getLsbD i = decide (i = k) := by
      intro i hi
      dsimp only [mask]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    constructor
    · intro hz
      have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD k) hz
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_zero, BitVec.getLsbD_and,
        BitVec.getLsbD_zero, hbit k hk, decide_true, Bool.and_true] at this
      exact this
    · intro hf
      apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_zero, BitVec.getLsbD_and,
        BitVec.getLsbD_zero, hbit i hi]
      by_cases e : i = k
      · subst e; simp [hf]
      · simp [e]
  have heq := (hmask a).symm.trans ((h mask).trans (hmask b))
  cases ha : a.toBitVec.getLsbD k <;> cases hb : b.toBitVec.getLsbD k <;> simp_all

private theorem u8_eq_of_and_self_iff {a b : UInt8}
    (h : ∀ m : UInt8, (a &&& m = m) ↔ (b &&& m = m)) : a = b := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
  let mask : UInt8 := (1 : UInt8) <<< k.toUInt8
  have hmask : ∀ x : UInt8, (x &&& mask = mask) ↔ x.toBitVec.getLsbD k = true := by
    intro x
    have hbit : ∀ i, i < 8 → mask.toBitVec.getLsbD i = decide (i = k) := by
      intro i hi
      dsimp only [mask]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    constructor
    · intro hz
      have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD k) hz
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, hbit k hk, decide_true,
        Bool.and_true] at this
      exact this
    · intro ht
      apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, hbit i hi]
      by_cases e : i = k
      · subst e; simp [ht]
      · simp [e]
  have heq := (hmask a).symm.trans ((h mask).trans (hmask b))
  cases ha : a.toBitVec.getLsbD k <;> cases hb : b.toBitVec.getLsbD k <;> simp_all

/-- Both the low byte (OR) and high byte (AND) of `m.scan` in overlay mode equal those of
`m.flatten ov`. -/
theorem memSh_ov_scan_bytes_eq_flatten {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (lo hi : Nat) (acc : UInt32) :
    (m.scan lo hi acc).toUInt8 = ((m.flatten ov).scan lo hi acc).toUInt8 ∧
    ((m.scan lo hi acc) >>> 8).toUInt8 = (((m.flatten ov).scan lo hi acc) >>> 8).toUInt8 := by
  have hs1 := ovScan_spec hwf lo hi acc
  have hs2 := scanBytes_spec (ovFlatten m.st ov) lo hi acc (by rw [size_ovFlatten]; exact hwf.1)
  simp only [MemSh.scan, MemSh.flatten, hpg, hov]
  constructor
  · apply u8_eq_of_and_zero_iff; intro mask
    rw [hs1.1 mask, hs2.1 mask]
    simp only [byteAt_ovFlatten hwf]
  · apply u8_eq_of_and_self_iff; intro mask
    rw [hs1.2 mask, hs2.2 mask]
    simp only [byteAt_ovFlatten hwf]

/-- `MemSh.load` in overlay mode returns the exact same `Sh` as on `m.flatten ov`. -/
theorem memSh_ov_load_eq_flat {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st)
    (off n line : Nat) (int : Bool) :
    m.load off n line int = (m.flatten ov).load off n line int := by
  obtain ⟨hlo, hhi⟩ := memSh_ov_scan_bytes_eq_flatten hpg hov hwf off (off + n) 0xFF00
  have hb : ∀ j, m.byte j = (m.flatten ov).byte j := memSh_ov_byte_eq_flatten hpg hov hwf
  unfold MemSh.load
  simp only [hlo, hhi, hb]
  rfl

/-- `MemSh.exactIn` in overlay mode returns the exact same result as on `m.flatten ov`. -/
theorem memSh_ov_exactIn_eq_flat {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (off n : Nat) :
    m.exactIn off n = (m.flatten ov).exactIn off n := by
  obtain ⟨hlo, hhi⟩ := memSh_ov_scan_bytes_eq_flatten hpg hov hwf off (off + n) 0xFF00
  unfold MemSh.exactIn
  simp only [hlo, hhi]

/-- `Monitor.leafFast` in overlay mode returns the exact same result as on `m.flatten ov`. -/
theorem memSh_ov_leafFast_eq_flat {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (off n : Nat) :
    leafFast m off n = leafFast (m.flatten ov) off n := by
  obtain ⟨hlo, hhi⟩ := memSh_ov_scan_bytes_eq_flatten hpg hov hwf off (off + n) 0xFF00
  have hbads : m.bads = (m.flatten ov).bads := rfl
  unfold leafFast
  simp only [hlo, hhi, hbads]

/-- `Monitor.loadSh` in overlay mode returns the exact same `Shd` as on `m.flatten ov`. -/
theorem memSh_ov_loadSh_eq_flat {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st)
    (id base line : Nat) (lt : LTree) :
    loadSh m id base line lt = loadSh (m.flatten ov) id base line lt := by
  have hleaf : ∀ o n int,
      loadSh.leaf m id base line o n int = loadSh.leaf (m.flatten ov) id base line o n int := by
    intro o n int
    unfold loadSh.leaf MemSh.anyIn
    rw [memSh_ov_load_eq_flat hpg hov hwf (base + o) n line int,
        (memSh_ov_scan_bytes_eq_flatten hpg hov hwf (base + o) (base + o + n) 0xFF00).1]
  have helem : ∀ o n int,
      loadSh.elemAt m id base line o n int = loadSh.elemAt (m.flatten ov) id base line o n int := by
    intro o n int
    unfold loadSh.elemAt
    rw [memSh_ov_leafFast_eq_flat hpg hov hwf, hleaf]
  have hrun : ∀ o n st sz int i cur acc,
      runLoad m base o n st sz (loadSh.leaf m id base line · sz int) i cur acc =
      runLoad (m.flatten ov) base o n st sz (loadSh.leaf (m.flatten ov) id base line · sz int) i cur acc := by
    intro o n st sz int
    have : ∀ (k i : Nat) (cur : Shd) (acc : Array Shd), n - i = k →
        runLoad m base o n st sz (loadSh.leaf m id base line · sz int) i cur acc =
        runLoad (m.flatten ov) base o n st sz (loadSh.leaf (m.flatten ov) id base line · sz int) i cur acc := by
      intro k
      induction k with
      | zero =>
        intro i cur acc hk
        unfold runLoad
        have hnot : ¬ i < n := by omega
        simp [hnot]
      | succ k ih =>
        intro i cur acc hk
        unfold runLoad
        have hlt : i < n := by omega
        simp only [hlt, ↓reduceDIte]
        rw [memSh_ov_leafFast_eq_flat hpg hov hwf, hleaf]
        cases leafFast (m.flatten ov) (base + (o + i * st)) sz with
        | some s =>
          split <;> first | rfl | exact ih (i + 1) _ _ (by omega)
        | none =>
          exact ih (i + 1) _ _ (by omega)
    intro i cur acc
    exact this (n - i) i cur acc rfl
  cases lt with
  | leaf o n int =>
    unfold loadSh; exact hleaf o n int
  | run o n st sz int =>
    unfold loadSh
    cases (LTree.run o n st sz int).span with
    | none => dsimp only; rw [hrun]
    | some seg =>
      dsimp only
      rw [memSh_ov_exactIn_eq_flat hpg hov hwf]
      split
      · rfl
      · rw [hrun]
  | node xs =>
    unfold loadSh
    have hstep_sub : ∀ x : {s : LTree // s ∈ xs},
        (match x.val, x.property with
          | .leaf o n int, _ => loadSh.elemAt m id base line o n int
          | _, _ => loadSh m id base line x.val) =
        (match x.val, x.property with
          | .leaf o n int, _ => loadSh.elemAt (m.flatten ov) id base line o n int
          | _, _ => loadSh (m.flatten ov) id base line x.val) := by
      rintro ⟨s, hs⟩
      have hsz_lt : sizeOf s < sizeOf (LTree.node xs) := by
        have := Array.sizeOf_lt_of_mem hs
        simp only [LTree.node.sizeOf_spec]
        omega
      cases s with
      | leaf o n int => exact helem o n int
      | run o n st sz int =>
        have : 1 + o + n + st + sz + 1 < 1 + sizeOf xs := by
          cases int <;> simp at hsz_lt <;> omega
        exact memSh_ov_loadSh_eq_flat hpg hov hwf id base line (.run o n st sz int)
      | node ys =>
        have : sizeOf ys < sizeOf xs := by simp only [LTree.node.sizeOf_spec] at hsz_lt; omega
        exact memSh_ov_loadSh_eq_flat hpg hov hwf id base line (.node ys)
    cases (LTree.node xs).span with
    | none =>
      dsimp only
      congr 1; congr 1; funext x; exact hstep_sub x
    | some seg =>
      dsimp only
      rw [memSh_ov_exactIn_eq_flat hpg hov hwf]
      split
      · rfl
      · congr 1; congr 1; funext x; exact hstep_sub x
termination_by lt

/-! ## Overlay-mode `MemSh` soundness theorems -/

/-- `MemSh.setRange` in overlay mode preserves `MemSh.Overlay`, leaves `m.st` untouched, and
updates bytes in `[lo, min hi m.st.size)` identically to flat mode. -/
theorem memSh_ov_setRange {m : MemSh} (hov : m.Overlay) (lo hi : Nat) (keep set : UInt8) :
    let m' := m.setRange lo hi keep set
    m'.Overlay ∧ m'.size = m.size ∧ m'.st = m.st ∧
    ∀ j, m'.byte j =
      if lo ≤ j ∧ j < min hi m.st.size then (m.byte j &&& keep) ||| set else m.byte j := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  obtain ⟨hwf', hbyte', _⟩ := ovSetRange_spec hwf lo hi keep set
  unfold MemSh.setRange
  simp only [hpg, hmov]
  refine ⟨⟨rfl, ovSetRange m.st ov lo hi keep set, rfl, hwf'⟩, trivial, trivial, fun j => ?_⟩
  simp only [MemSh.byte, hpg, hmov]
  exact hbyte' j

/-- `MemSh.store` in overlay mode preserves `MemSh.Overlay`, preserves `m.st`, and sets every
byte in `[off, min (off + n) m.st.size)` to `storeMask s`. -/
theorem memSh_ov_store_byte {m : MemSh} (hov : m.Overlay) (off n : Nat) (s : Sh) :
    let m' := m.store off n s
    m'.Overlay ∧ m'.size = m.size ∧ m'.st = m.st ∧
    ∀ j, m'.byte j =
      if off ≤ j ∧ j < min (off + n) m.st.size then storeMask s else m.byte j := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  unfold MemSh.store
  dsimp only
  have h1 : ({ m with bads := {} } : MemSh).Overlay := ⟨hpg, ov, hmov, hwf⟩
  have hsr := memSh_ov_setRange h1 off (off + n) 0 (storeMask s)
  refine ⟨⟨hsr.1.1, hsr.1.2⟩, hsr.2.1, hsr.2.2.1, fun j => ?_⟩
  have hb := hsr.2.2.2 j
  change (({ m with bads := {} } : MemSh).setRange off (off + n) 0 (storeMask s)).byte j = _
  rw [hb]
  simp only [MemSh.byte, hpg, hmov]
  by_cases hin : off ≤ j ∧ j < min (off + n) m.st.size
  · simp [hin]
  · simp [hin]

/-- When `MemSh.load` returns exact bits in overlay mode, every loaded byte is free of `fGen`
and `fApx`, and when no `fBad` byte is present every loaded byte is initialized and not stale. -/
theorem memSh_ov_load_bitsExact {m : MemSh} (hov : m.Overlay) {off n line : Nat} {int : Bool}
    (h : (m.load off n line int).bitsExact = true) :
    (∀ j, off ≤ j → j < off + n → (m.byte j &&& (fGen ||| fApx) == 0)) ∧
    (((m.scan off (off + n) 0xFF00).toUInt8 &&& fBad == 0) →
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& fInit != 0) ∧ (m.byte j &&& fStale == 0)) := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  rw [memSh_ov_load_eq_flat hpg hmov hwf] at h
  have hflat := memSh_load_bitsExact (memSh_flatten_flat hpg hwf) h
  obtain ⟨hlo, _⟩ := memSh_ov_scan_bytes_eq_flatten hpg hmov hwf off (off + n) 0xFF00
  have hb := memSh_ov_byte_eq_flatten hpg hmov hwf
  refine ⟨fun j h1 h2 => by rw [hb j]; exact hflat.1 j h1 h2, fun hnb j h1 h2 => ?_⟩
  rw [hb j]
  exact hflat.2 (by rwa [← hlo]) j h1 h2

/-- Exact byte-wise characterization of `MemSh.exactIn` in overlay mode. -/
theorem memSh_ov_exactIn_iff {m : MemSh} (hov : m.Overlay) (off n : Nat) :
    m.exactIn off n = true ↔
      ∀ j, off ≤ j → j < off + n →
        (m.byte j &&& fInit != 0) = true ∧ (m.byte j &&& (fGen ||| fApx ||| fBad ||| fStale) == 0) = true := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  rw [memSh_ov_exactIn_eq_flat hpg hmov hwf, memSh_exactIn_iff (memSh_flatten_flat hpg hwf)]
  simp only [memSh_ov_byte_eq_flatten hpg hmov hwf]

/-- Any load overlapping a tainted byte of `m.taint off n` in overlay mode has `bitsExact = false`. -/
theorem memSh_ov_taint_inexact {m : MemSh} (hov : m.Overlay) {off n lo len line : Nat} {int : Bool}
    (h : ∃ j, off ≤ j ∧ j < off + n ∧ j < m.size ∧ j < m.st.size ∧ lo ≤ j ∧ j < lo + len) :
    ((m.taint off n).load lo len line int).bitsExact = false := by
  obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  have hbase : ({ m with bads := {} } : MemSh).Overlay := ⟨hpg, ov, hmov, hwf⟩
  have hsr := memSh_ov_setRange hbase (min off m.size)
    (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx)
  cases hbe : ((m.taint off n).load lo len line int).bitsExact
  · rfl
  · exfalso
    unfold MemSh.taint at hbe
    dsimp only at hbe
    have hov_t : ({ ({ m with bads := {} } : MemSh).setRange (min off m.size)
        (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx) with
        bads := if m.anyIn (min off m.size) (min n (m.size - min off m.size)) fBad then
          m.bads.fold (fun h k b => h.insert k (if min off m.size ≤ k && k < min off m.size + min n (m.size - min off m.size) then { b with taint := true } else b)) {}
          else m.bads } : MemSh).Overlay := ⟨hsr.1.1, hsr.1.2⟩
    have hga := (memSh_ov_load_bitsExact hov_t hbe).1 j h5 h6
    simp only [beq_iff_eq] at hga
    have hbyte_eq : ({ ({ m with bads := {} } : MemSh).setRange (min off m.size)
        (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx) with
        bads := if m.anyIn (min off m.size) (min n (m.size - min off m.size)) fBad then
          m.bads.fold (fun h k b => h.insert k (if min off m.size ≤ k && k < min off m.size + min n (m.size - min off m.size) then { b with taint := true } else b)) {}
          else m.bads } : MemSh).byte j =
        (({ m with bads := {} } : MemSh).setRange (min off m.size)
        (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx)).byte j := rfl
    rw [hbyte_eq, hsr.2.2.2 j] at hga
    have hin : min off m.size ≤ j ∧ j < min (min off m.size + min n (m.size - min off m.size)) m.st.size := by omega
    simp only [hin, and_self, ↓reduceIte] at hga
    have hbit := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hga
    simp [fGen, fApx, fInit, fBad] at hbit

/-- Loading back `n > 0` bytes stored with `s` in overlay mode inside `m.st.size` yields exact
bits only when `s` itself had exact bits. -/
theorem memSh_ov_store_load_bitsExact {m : MemSh} (hov : m.Overlay) {off n line : Nat} {int : Bool}
    {s : Sh} (hn : 0 < n) (hbound : off + n ≤ m.st.size)
    (h : ((m.store off n s).load off n line int).bitsExact = true) :
    s.bitsExact = true := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  obtain ⟨hov', _, _, hsb⟩ := memSh_ov_store_byte ⟨hpg, ov, hmov, hwf⟩ off n s
  obtain ⟨hpg', ov', hmov', hwf'⟩ := hov'
  -- The stored overlay `m.store off n s` flattens to the same bytes as `(m.flatten ov).store off n s`.
  have hload_flat : ((m.flatten ov).store off n s).load off n line int =
      (m.store off n s).load off n line int := by
    have hfl := memSh_flatten_flat hpg hwf
    have hst_flat := memSh_store_byte hfl off n s
    have hbyte_eq : ∀ j, ((m.flatten ov).store off n s).byte j = ((m.store off n s).flatten ov').byte j := by
      intro j
      rw [← memSh_ov_byte_eq_flatten hpg' hmov' hwf', hsb j, hst_flat.2.2.2 j,
        show (m.flatten ov).st.size = m.st.size from size_ovFlatten m.st ov,
        memSh_ov_byte_eq_flatten hpg hmov hwf]
    have hscan_eq :
        (((m.flatten ov).store off n s).scan off (off + n) 0xFF00).toUInt8 =
          (((m.store off n s).flatten ov').scan off (off + n) 0xFF00).toUInt8 ∧
        ((((m.flatten ov).store off n s).scan off (off + n) 0xFF00) >>> 8).toUInt8 =
          ((((m.store off n s).flatten ov').scan off (off + n) 0xFF00) >>> 8).toUInt8 := by
      have hs1 := scanBytes_spec ((m.flatten ov).store off n s).st off (off + n) 0xFF00 hst_flat.1.2.2
      have hs2 := scanBytes_spec ((m.store off n s).flatten ov').st off (off + n) 0xFF00
        (memSh_flatten_flat hpg' hwf').2.2
      rw [memSh_scan_flat hst_flat.1, memSh_scan_flat (memSh_flatten_flat hpg' hwf')]
      constructor
      · apply u8_eq_of_and_zero_iff; intro mask
        rw [hs1.1 mask, hs2.1 mask]
        have h1 : ∀ j, byteAt ((m.flatten ov).store off n s).st j =
            byteAt ((m.store off n s).flatten ov').st j := fun j => by
          rw [← memSh_byte_flat hst_flat.1, ← memSh_byte_flat (memSh_flatten_flat hpg' hwf')]
          exact hbyte_eq j
        simp only [h1]
      · apply u8_eq_of_and_self_iff; intro mask
        rw [hs1.2 mask, hs2.2 mask]
        have h1 : ∀ j, byteAt ((m.flatten ov).store off n s).st j =
            byteAt ((m.store off n s).flatten ov').st j := fun j => by
          rw [← memSh_byte_flat hst_flat.1, ← memSh_byte_flat (memSh_flatten_flat hpg' hwf')]
          exact hbyte_eq j
        simp only [h1]
    have hbads_eq : ((m.flatten ov).store off n s).bads = ((m.store off n s).flatten ov').bads := by
      have hsc := (memSh_ov_scan_bytes_eq_flatten hpg hmov hwf off (off + n) 0xFF00).1
      have hsc_e : (({ m with bads := {} } : MemSh).scan off (off + n) 0xFF00).toUInt8 =
          (({ m.flatten ov with bads := {} } : MemSh).scan off (off + n) 0xFF00).toUInt8 := hsc
      unfold MemSh.store MemSh.flatten
      dsimp only
      rw [hsc_e]
      rfl
    rw [memSh_ov_load_eq_flat hpg' hmov' hwf']
    unfold MemSh.load
    simp only [hscan_eq.1, hscan_eq.2, hbyte_eq, hbads_eq]
  rw [← hload_flat] at h
  exact memSh_store_load_bitsExact (memSh_flatten_flat hpg hwf) hn
    (by dsimp only [MemSh.flatten]; rw [size_ovFlatten]; exact hbound) h

/-- `Monitor.leafFast` returns the exact same shadow as `MemSh.load` in overlay mode. -/
theorem memSh_ov_leafFast_eq_load {m : MemSh} (hov : m.Overlay) {off n line : Nat} {int : Bool}
    {shd : Shd} (h : leafFast m off n = some shd) :
    shd = .one (m.load off n line int) := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  rw [memSh_ov_leafFast_eq_flat hpg hmov hwf] at h
  rw [memSh_ov_load_eq_flat hpg hmov hwf]
  exact leafFast_eq_load (memSh_flatten_flat hpg hwf) h

/-- If `Monitor.loadSh` returns exact bits in overlay mode across a layout tree `lt`, then every
leaf `(o, n, int)` of `lt` has exact bits under `MemSh.load`. -/
theorem memSh_ov_loadSh_bitsExact {m : MemSh} (hov : m.Overlay) {id base line : Nat} {lt : LTree}
    (h : (loadSh m id base line lt).allBitsExact = true) :
    ∀ o n int, lt.HasLeaf o n int → (m.load (base + o) n line int).bitsExact = true := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  rw [memSh_ov_loadSh_eq_flat hpg hmov hwf] at h
  intro o n int hl
  rw [memSh_ov_load_eq_flat hpg hmov hwf]
  exact loadSh_bitsExact (memSh_flatten_flat hpg hwf) h o n int hl

/-! ## Overlay materialization (`EvalDriver.commitPar` shadow merge) -/

/-- Exact range-by-range `copySlice` commit performed by `EvalDriver.commitPar` when merging a
parallel threadgroup's `ShOverlay` back into the base `ByteArray` (`EvalDriver.lean` lines 1766-1775). -/
def materializeRange (ov : ShOverlay) (st : ByteArray) (r : Nat × Nat) : ByteArray :=
  let (lo, hi) := r
  let hi := min hi st.size
  if lo < hi then
    (List.range' (lo / ovPage) ((hi - 1) / ovPage + 1 - lo / ovPage)).foldl (fun st p =>
      match ov.pages.get? p with
      | some pgData =>
        let pLo := p * ovPage
        let segLo := max lo pLo
        let segHi := min hi (pLo + pgData.size)
        if segLo < segHi then
          pgData.copySlice (segLo - pLo) st segLo (segHi - segLo)
        else st
      | none => st) st
  else st

/-- Apply `materializeRange` across all recorded ranges of `ov`. -/
def materializeOverlay (st : ByteArray) (ov : ShOverlay) : ByteArray :=
  ov.ranges.foldl (materializeRange ov) st

private theorem materializeRange_spec {st0 : ByteArray} {ov : ShOverlay} (hwf : ov.WF st0)
    (st : ByteArray) (hsz : st.size = st0.size) (r : Nat × Nat) :
    let st' := materializeRange ov st r
    st'.size = st0.size ∧
    ∀ j, byteAt st' j =
      if r.1 ≤ j ∧ j < min r.2 st0.size ∧ (ov.pages.get? (j / ovPage)).isSome then
        ovByte st0 ov j
      else byteAt st j := by
  rcases r with ⟨lo, hi0⟩
  unfold materializeRange
  dsimp only
  rw [hsz]
  let hi := min hi0 st0.size
  by_cases hlt : lo < min hi0 st0.size
  · simp only [hlt, ↓reduceIte]
    let p0 := lo / ovPage
    let p1 := (hi - 1) / ovPage
    have hp0_le : p0 * ovPage ≤ lo := Nat.div_mul_le_self lo ovPage
    have hp0_le_p1 : p0 ≤ p1 := Nat.div_le_div_right (by omega)
    have hp1_lt : hi - 1 < (p1 + 1) * ovPage := by
      rw [Nat.add_mul, Nat.one_mul]
      have hdm := Nat.div_add_mod (hi - 1) ovPage
      have hltm := Nat.mod_lt (hi - 1) ovPage_pos
      dsimp only [p1]; rw [Nat.mul_comm] at hdm; omega
    let step : ByteArray → Nat → ByteArray := fun cur p =>
      match ov.pages.get? p with
      | some pgData =>
        let pLo := p * ovPage
        let segLo := max lo pLo
        let segHi := min hi (pLo + pgData.size)
        if segLo < segHi then
          pgData.copySlice (segLo - pLo) cur segLo (segHi - segLo)
        else cur
      | none => cur
    have hfold : ∀ (k : Nat), p0 + k ≤ p1 + 1 →
        let cur := (List.range' p0 k).foldl step st
        cur.size = st0.size ∧
        ∀ j, byteAt cur j =
          if lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome then
            ovByte st0 ov j
          else byteAt st j := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
        refine ⟨hsz, fun j => ?_⟩
        have hnot : ¬ (lo ≤ j ∧ j < min (min hi0 st0.size) (p0 * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome) := by
          omega
        change byteAt st j = if lo ≤ j ∧ j < min (min hi0 st0.size) (p0 * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st0 ov j else byteAt st j
        simp only [hnot, ↓reduceIte]
      | succ k ih =>
        intro hk
        rw [range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hsz_p, hbyte_p⟩ := ih (by omega)
        let cur := (List.range' p0 k).foldl step st
        have hmul_eq : (p0 + (k + 1)) * ovPage = (p0 + k) * ovPage + ovPage := by
          rw [show p0 + (k + 1) = (p0 + k) + 1 by omega, Nat.add_mul, Nat.one_mul]
        dsimp only [step]
        cases hpg : ov.pages.get? (p0 + k) with
        | none =>
          refine ⟨hsz_p, fun j => ?_⟩
          rw [hbyte_p j, hmul_eq]
          by_cases hprev : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome
          · have hnew : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome :=
              ⟨hprev.1, by omega, hprev.2.2⟩
            simp only [hprev, ↓reduceIte]; simp only [hnew, ↓reduceIte]
          · have hnot : ¬ (lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome) := by
              intro hn
              by_cases hlt' : j < (p0 + k) * ovPage
              · exact hprev ⟨hn.1, by omega, hn.2.2⟩
              · have hd : j / ovPage = p0 + k := by
                  have h1 : (p0 + k) * ovPage ≤ j := by omega
                  have h2 : j < (p0 + k + 1) * ovPage := by rw [Nat.add_mul, Nat.one_mul]; omega
                  have h3 : p0 + k ≤ j / ovPage := (Nat.le_div_iff_mul_le ovPage_pos).2 h1
                  have h4 : j / ovPage < p0 + k + 1 := (Nat.div_lt_iff_lt_mul ovPage_pos).2 h2
                  omega
                rw [hd, hpg] at hn
                cases hn.2.2
            simp only [hprev, ↓reduceIte]; simp only [hnot, ↓reduceIte]
        | some pgData =>
          obtain ⟨hp_lt, hpg_sz⟩ := hwf.2 (p0 + k) pgData hpg
          let pLo := (p0 + k) * ovPage
          let segLo := max lo pLo
          let segHi := min hi (pLo + pgData.size)
          have hsegHi_eq : segHi = min hi (pLo + ovPage) := by
            dsimp only [segHi, pLo, hi] at *; omega
          by_cases hseg : max lo ((p0 + k) * ovPage) < min hi ((p0 + k) * ovPage + pgData.size)
          · simp only [hseg, ↓reduceIte]
            have hcs := fun j => byteAt_copySlice pgData (segLo - pLo) cur segLo (segHi - segLo) j
              (by rw [hsz_p]; dsimp only [segLo, segHi, hi] at *; omega)
              (by dsimp only [segLo, segHi] at *; omega)
            have hcs' : ∀ j,
                (pgData.copySlice (max lo ((p0 + k) * ovPage) - (p0 + k) * ovPage)
                  ((List.range' p0 k).foldl step st)
                  (max lo ((p0 + k) * ovPage))
                  (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage))).size =
                  max ((List.range' p0 k).foldl step st).size
                    (max lo ((p0 + k) * ovPage) +
                      (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage))) ∧
                byteAt (pgData.copySlice (max lo ((p0 + k) * ovPage) - (p0 + k) * ovPage)
                  ((List.range' p0 k).foldl step st)
                  (max lo ((p0 + k) * ovPage))
                  (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage))) j =
                  if max lo ((p0 + k) * ovPage) ≤ j ∧
                     j < max lo ((p0 + k) * ovPage) +
                       (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage))
                  then byteAt pgData (max lo ((p0 + k) * ovPage) - (p0 + k) * ovPage + (j - max lo ((p0 + k) * ovPage)))
                  else byteAt ((List.range' p0 k).foldl step st) j := fun j => hcs j
            dsimp only [step] at hcs' hsz_p hbyte_p
            refine ⟨by rw [(hcs' 0).1, hsz_p]; dsimp only [hi] at *; omega, fun j => ?_⟩
            rw [(hcs' j).2, hbyte_p j, hmul_eq]
            have hseg_add : max lo ((p0 + k) * ovPage) + (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage)) =
                min hi ((p0 + k) * ovPage + pgData.size) := by omega
            rw [hseg_add]
            by_cases hin : max lo ((p0 + k) * ovPage) ≤ j ∧ j < min hi ((p0 + k) * ovPage + pgData.size)
            · have hd : j / ovPage = p0 + k := by
                have h1 : pLo ≤ j := by dsimp only [pLo]; omega
                have h2 : j < (p0 + k + 1) * ovPage := by
                  rw [Nat.add_mul, Nat.one_mul]; dsimp only [segHi, pLo] at hsegHi_eq; omega
                have h3 : p0 + k ≤ j / ovPage := (Nat.le_div_iff_mul_le ovPage_pos).2 h1
                have h4 : j / ovPage < p0 + k + 1 := (Nat.div_lt_iff_lt_mul ovPage_pos).2 h2
                omega
              have hm : j % ovPage = j - (p0 + k) * ovPage := by
                have hdm := Nat.div_add_mod j ovPage
                rw [hd, Nat.mul_comm] at hdm; omega
              have hnew : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome := by
                rw [hd, hpg]; dsimp only [segHi, pLo] at hsegHi_eq; exact ⟨by omega, by omega, rfl⟩
              simp only [hin, ↓reduceIte]; simp only [hnew, ↓reduceIte]
              unfold ovByte; rw [hd, hpg, hm]
              have hidx_eq : max lo ((p0 + k) * ovPage) - (p0 + k) * ovPage + (j - max lo ((p0 + k) * ovPage)) =
                  j - (p0 + k) * ovPage := by
                have hle1 : (p0 + k) * ovPage ≤ max lo ((p0 + k) * ovPage) := Nat.le_max_right _ _
                have hle2 : max lo ((p0 + k) * ovPage) ≤ j := hin.1
                omega
              exact congrArg (byteAt pgData) hidx_eq
            · simp only [hin, ↓reduceIte]
              by_cases hprev : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome
              · have hnew : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome :=
                  ⟨hprev.1, by omega, hprev.2.2⟩
                simp only [hprev, ↓reduceIte]; simp only [hnew, ↓reduceIte]
              · have hnot : ¬ (lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome) := by
                  intro hn
                  have hnp : ¬ (lo ≤ j ∧ j < min hi ((p0 + k) * ovPage)) := fun h => hprev ⟨h.1, h.2, hn.2.2⟩
                  dsimp only [segHi, pLo] at hsegHi_eq; omega
                simp only [hprev, ↓reduceIte]; simp only [hnot, ↓reduceIte]
          · simp only [hseg, ↓reduceIte]
            refine ⟨hsz_p, fun j => ?_⟩
            rw [hbyte_p j, hmul_eq]
            by_cases hprev : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome
            · have hnew : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome :=
                ⟨hprev.1, by omega, hprev.2.2⟩
              simp only [hprev, ↓reduceIte]; simp only [hnew, ↓reduceIte]
            · have hnot : ¬ (lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome) := by
                intro hn
                have hnp : ¬ (lo ≤ j ∧ j < min hi ((p0 + k) * ovPage)) := fun h => hprev ⟨h.1, h.2, hn.2.2⟩
                dsimp only [segHi, pLo] at hsegHi_eq; omega
              simp only [hprev, ↓reduceIte]; simp only [hnot, ↓reduceIte]
    have hfin := hfold (p1 + 1 - p0) (by omega)
    have hmin_eq : min hi ((p0 + (p1 + 1 - p0)) * ovPage) = hi := by
      rw [show p0 + (p1 + 1 - p0) = p1 + 1 by omega]; omega
    simp only [hmin_eq] at hfin
    exact hfin
  · simp only [hlt, ↓reduceIte]
    refine ⟨hsz, fun j => ?_⟩
    have hnot : ¬ (lo ≤ j ∧ j < min hi0 st0.size ∧ (ov.pages.get? (j / ovPage)).isSome) := by
      omega
    change byteAt st j = if lo ≤ j ∧ j < min hi0 st0.size ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st0 ov j else byteAt st j
    simp only [hnot, ↓reduceIte]

/-- **Soundness of `EvalDriver.commitPar`'s shadow overlay merge.** Committing a well-formed
`ShOverlay` whose ranges cover its modified bytes onto `st` preserves `st.size` and produces
`ovByte st ov j` at every byte `j`. -/
theorem materializeOverlay_spec {st : ByteArray} {ov : ShOverlay}
    (hwf : ov.WF st) (hcov : ov.RangesCover st) :
    (materializeOverlay st ov).size = st.size ∧
    ∀ j, byteAt (materializeOverlay st ov) j = ovByte st ov j := by
  unfold materializeOverlay
  rw [← Array.foldl_toList]
  suffices hinv : ∀ (rs : List (Nat × Nat)) (cur : ByteArray),
      cur.size = st.size →
      (rs.foldl (materializeRange ov) cur).size = st.size ∧
      ∀ j, byteAt (rs.foldl (materializeRange ov) cur) j =
        if (∃ r ∈ rs, r.1 ≤ j ∧ j < min r.2 st.size) ∧ (ov.pages.get? (j / ovPage)).isSome then
          ovByte st ov j
        else byteAt cur j by
    obtain ⟨hsz, hbytes⟩ := hinv ov.ranges.toList st rfl
    refine ⟨hsz, fun j => ?_⟩
    rw [hbytes j]
    by_cases hcond : (∃ r ∈ ov.ranges.toList, r.1 ≤ j ∧ j < min r.2 st.size) ∧
        (ov.pages.get? (j / ovPage)).isSome
    · simp only [hcond, and_self, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      by_cases heq : ovByte st ov j = byteAt st j
      · exact heq.symm
      · exfalso
        have hjlt : j < st.size := by
          by_cases hjlt : j < st.size
          · exact hjlt
          · exfalso
            have h1 := ovByte_past_size hwf (by omega : st.size ≤ j)
            have h2 : byteAt st j = 0 := by rw [byteAt_eq]; simp [hjlt]
            exact heq (h1.trans h2.symm)
        have hpage : (ov.pages.get? (j / ovPage)).isSome = true := by
          cases hp : ov.pages.get? (j / ovPage) with
          | none => exfalso; apply heq; unfold ovByte; rw [hp]
          | some _ => rfl
        obtain ⟨r, hr, hr1, hr2⟩ := hcov j heq
        exact hcond ⟨⟨r, Array.mem_toList_iff.2 hr, hr1, by omega⟩, hpage⟩
  intro rs
  induction rs with
  | nil =>
    intro cur hsz
    simp only [List.foldl_nil]
    refine ⟨hsz, fun j => ?_⟩
    have hnot : ¬ ((∃ r ∈ ([] : List (Nat × Nat)), r.1 ≤ j ∧ j < min r.2 st.size) ∧
        (ov.pages.get? (j / ovPage)).isSome) := fun ⟨⟨_, hm, _⟩, _⟩ => nomatch hm
    simp only [hnot, ↓reduceIte]
  | cons r rest ih =>
    intro cur hsz
    simp only [List.foldl_cons]
    obtain ⟨hsz1, hb1⟩ := materializeRange_spec hwf cur hsz r
    obtain ⟨hsz2, hb2⟩ := ih (materializeRange ov cur r) hsz1
    refine ⟨hsz2, fun j => ?_⟩
    rw [hb2 j, hb1 j]
    by_cases hrest : (∃ r' ∈ rest, r'.1 ≤ j ∧ j < min r'.2 st.size) ∧
        (ov.pages.get? (j / ovPage)).isSome
    · have hall : (∃ r' ∈ r :: rest, r'.1 ≤ j ∧ j < min r'.2 st.size) ∧
          (ov.pages.get? (j / ovPage)).isSome := by
        obtain ⟨⟨r', hr', h1, h2⟩, hp⟩ := hrest
        exact ⟨⟨r', List.mem_cons_of_mem _ hr', h1, h2⟩, hp⟩
      simp only [hrest, hall, and_self, ↓reduceIte]
    · simp only [hrest, ↓reduceIte]
      by_cases hr : r.1 ≤ j ∧ j < min r.2 st.size ∧ (ov.pages.get? (j / ovPage)).isSome
      · have hall : (∃ r' ∈ r :: rest, r'.1 ≤ j ∧ j < min r'.2 st.size) ∧
            (ov.pages.get? (j / ovPage)).isSome :=
          ⟨⟨r, List.mem_cons_self, hr.1, hr.2.1⟩, hr.2.2⟩
        simp only [hr, hall, and_self, ↓reduceIte]
      · have hnot : ¬ ((∃ r' ∈ r :: rest, r'.1 ≤ j ∧ j < min r'.2 st.size) ∧
            (ov.pages.get? (j / ovPage)).isSome) := by
          rintro ⟨⟨r', hr', h1, h2⟩, hp⟩
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact hr ⟨h1, h2, hp⟩
          · exact hrest ⟨⟨r', hr', h1, h2⟩, hp⟩
        simp only [hr, hnot, ↓reduceIte]

/-! ## Parallel-TG access-set log mode (`r.hz.log = some entries`) -/

/-- Well-formedness of `Hz` in parallel-TG log mode: `log` is `some _` and every tracked
allocation size fits in `USize`. -/
def HzLogValid (hz : Hz) : Prop :=
  hz.log.isSome = true ∧ ∀ id sz, hz.track.get? id = some sz → sz < USize.size

/-- One log entry replayed into `Hz.masks` (`EvalDriver.commitPar` lines 1824-1829). -/
def replayHzStep (track : Std.HashMap Nat Nat) (masks : Std.HashMap (Nat × Nat) ByteArray)
    (e : Nat × Nat × Nat × Nat × UInt8) : Std.HashMap (Nat × Nat) ByteArray :=
  let (alloc, kind, off, n, bit) := e
  match track.get? alloc with
  | none => masks
  | some size =>
    let key := (alloc, kind)
    let m := (masks.get? key).getD (Shadow.fillBytes 0 size)
    (masks.erase key).insert key (Shadow.setBytes m off (off + n) 0xFF bit)

/-- Replay an entire parallel-TG access-set log onto `masks` (`EvalDriver.commitPar` lines 1822-1830). -/
def replayHzLog (track : Std.HashMap Nat Nat) (masks : Std.HashMap (Nat × Nat) ByteArray)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8)) : Std.HashMap (Nat × Nat) ByteArray :=
  entries.foldl (replayHzStep track) masks

theorem replayHzLog_push (track : Std.HashMap Nat Nat) (masks : Std.HashMap (Nat × Nat) ByteArray)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8)) (e : Nat × Nat × Nat × Nat × UInt8) :
    replayHzLog track masks (entries.push e) = replayHzStep track (replayHzLog track masks entries) e := by
  unfold replayHzLog
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Array.foldl_toList]

/-- Exact specification of `Run.hzRec` in log mode: preserves `track`, `masks`, and `HzLogValid`,
and appends the exact `(alloc, kind, off, n, bit)` entry iff tracked, non-empty, and not a
constant view. -/
theorem hzRec_log_spec {r : Run} {entries : Array (Nat × Nat × Nat × Nat × UInt8)}
    (hlog : r.hz.log = some entries) (hv : HzLogValid r.hz)
    (l : Loc) (n : Nat) (write atomic taint : Bool) :
    let r' := r.hzRec l n write atomic taint
    r'.hz.track = r.hz.track ∧ r'.hz.masks = r.hz.masks ∧ HzLogValid r'.hz ∧
    ∃ entries', r'.hz.log = some entries' ∧ entries.toList <+: entries'.toList ∧
      entries' =
        match r.hz.track.get? l.alloc with
        | none => entries
        | some _ =>
          if n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc) then entries
          else entries.push (l.alloc, (if atomic then 2 else if write then 1 else 0),
                             l.off, n, (if taint then 2 else 1)) := by
  unfold Run.hzRec
  cases htrk : r.hz.track.get? l.alloc with
  | none =>
    exact ⟨rfl, rfl, hv, entries, hlog, List.prefix_refl _, rfl⟩
  | some size =>
    dsimp only
    by_cases hskip : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) = true
    · simp only [hskip, ↓reduceIte]
      exact ⟨trivial, trivial, hv, entries, hlog, List.prefix_refl _, rfl⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hlog]
      refine ⟨trivial, trivial, ⟨rfl, hv.2⟩, _, rfl, ?_, rfl⟩
      rw [Array.toList_push]
      exact List.prefix_append _ _

/-- **Step-by-step equivalence of log mode and direct mask mode.** If a log-mode run `rLog`
replays to the exact masks of a direct-mode run `rDir` with the same `track` and `viewHolders`,
then `Run.hzRec` preserves that exact simulation invariant. -/
theorem hzRec_log_replay_equiv {rLog rDir : Run}
    {entries : Array (Nat × Nat × Nat × Nat × UInt8)}
    {masks0 : Std.HashMap (Nat × Nat) ByteArray}
    (hlog : rLog.hz.log = some entries)
    (hdir : rDir.hz.log = none)
    (htrk : rLog.hz.track = rDir.hz.track)
    (hvh : rLog.viewHolders = rDir.viewHolders)
    (hsim : rDir.hz.masks = replayHzLog rLog.hz.track masks0 entries)
    (l : Loc) (n : Nat) (write atomic taint : Bool) :
    ∃ entries',
      (rLog.hzRec l n write atomic taint).hz.log = some entries' ∧
      (rDir.hzRec l n write atomic taint).hz.masks = replayHzLog rLog.hz.track masks0 entries' := by
  unfold Run.hzRec
  rw [← htrk, ← hvh]
  cases hget : rLog.hz.track.get? l.alloc with
  | none =>
    exact ⟨entries, hlog, hsim⟩
  | some size =>
    dsimp only
    by_cases hskip : (n == 0 || (l.space == 2 && rLog.viewHolders.contains l.alloc)) = true
    · simp only [hskip, ↓reduceIte]
      exact ⟨entries, hlog, hsim⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hlog, hdir]
      refine ⟨entries.push (l.alloc, (if atomic then 2 else if write then 1 else 0),
                            l.off, n, (if taint then 2 else 1)), rfl, ?_⟩
      rw [replayHzLog_push]
      unfold replayHzStep
      dsimp only
      rw [hget, ← hsim]

private theorem u8_and_self (a : UInt8) : a &&& a = a := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> rfl

private theorem u8_and_ff (a : UInt8) : a &&& 0xFF = a := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem u8_and_or_self (a b : UInt8) : a &&& (a ||| b) = a := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem u8_or_and_right (a b : UInt8) : (a ||| b) &&& b = b := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem u8_and_assoc (a b c : UInt8) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]

private theorem u8_or_two_and_one (a b : UInt8) (hb : b &&& 1 = 0) :
    (a ||| b) &&& 1 = a &&& 1 := by
  apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbi := congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hb
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_zero, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbi ⊢
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases ha : a.toBitVec.getLsbD 0 <;> cases hb' : b.toBitVec.getLsbD 0 <;> simp_all
  all_goals simp

private theorem replayHzStep_spec {hz : Hz} (hv : HzValid hz) (e : Nat × Nat × Nat × Nat × UInt8) :
    let hz' : Hz := { hz with masks := replayHzStep hz.track hz.masks e }
    HzValid hz' ∧ HzMono hz hz' ∧
    (∀ size, hz.track.get? e.1 = some size →
      ∀ j, e.2.2.1 ≤ j → j < min (e.2.2.1 + e.2.2.2.1) size →
        (hzByte hz' (e.1, e.2.1) j &&& e.2.2.2.2) = e.2.2.2.2) ∧
    (∀ k j, (k ≠ (e.1, e.2.1) ∨ j < e.2.2.1 ∨ e.2.2.1 + e.2.2.2.1 ≤ j ∨ e.2.2.2.2 &&& 1 = 0) →
      (hzByte hz' k j &&& 1) = (hzByte hz k j &&& 1)) := by
  rcases e with ⟨alloc, kind, off, n, bit⟩
  dsimp only [replayHzStep]
  cases htrk : hz.track.get? alloc with
  | none =>
    exact ⟨hv, HzMono.refl hv.1, (fun _ h => by cases h), (fun _ _ _ => rfl)⟩
  | some size =>
    dsimp only
    have hsz_us : size < USize.size := hv.2.1 alloc size htrk
    let key := (alloc, kind)
    let m0 := (hz.masks.get? key).getD (Shadow.fillBytes 0 size)
    have hm0_sz : m0.size = size := by
      dsimp only [m0]
      cases hget : hz.masks.get? key with
      | none => exact size_fillBytes 0 size
      | some m => exact hv.2.2.2 alloc kind size m htrk hget
    have hm0_us : m0.size < USize.size := hm0_sz ▸ hsz_us
    have hm0_byte : ∀ j, byteAt m0 j = hzByte hz key j := by
      intro j
      dsimp only [m0, hzByte]
      cases hget : hz.masks.get? key with
      | none =>
        dsimp only [Option.getD]
        rw [byteAt_fillBytes 0 size j]
        split <;> rfl
      | some m => rfl
    have hmap : ∀ k, ((hz.masks.erase key).insert key (Shadow.setBytes m0 off (off + n) 0xFF bit)).get? k =
        if key == k then some (Shadow.setBytes m0 off (off + n) 0xFF bit) else hz.masks.get? k := by
      intro k
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase]
      cases h : (key == k) <;> simp [h]
    have hvalid' : HzValid { hz with masks := (hz.masks.erase key).insert key (Shadow.setBytes m0 off (off + n) 0xFF bit) } := by
      refine ⟨hv.1, hv.2.1, ?_, ?_⟩
      · intro k m hk
        rw [hmap k] at hk
        by_cases e : key = k
        · subst e; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
          subst hk; rw [size_setBytes m0 off (off + n) 0xFF bit hm0_us]; exact hm0_us
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte] at hk
          exact hv.2.2.1 k m hk
      · intro id kd sz m hid hk
        rw [hmap (id, kd)] at hk
        by_cases e : key = (id, kd)
        · simp only [e, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          have hids : alloc = id := congrArg Prod.fst e
          subst hids
          rw [htrk] at hid
          have hsz_eq := Option.some.inj hid
          rw [size_setBytes m0 off (off + n) 0xFF bit hm0_us, hm0_sz, hsz_eq]
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte] at hk
          exact hv.2.2.2 id kd sz m hid hk
    have hbyte_key : ∀ j,
        hzByte { hz with masks := (hz.masks.erase key).insert key (Shadow.setBytes m0 off (off + n) 0xFF bit) } key j =
        if off ≤ j ∧ j < min (off + n) size then hzByte hz key j ||| bit else hzByte hz key j := by
      intro j
      unfold hzByte; dsimp only; simp only [hmap key, beq_self_eq_true, ↓reduceIte]
      rw [byteAt_setBytes m0 off (off + n) 0xFF bit j hm0_us, hm0_sz, hm0_byte j, u8_and_ff]
      rfl
    have hbyte_ne : ∀ k, k ≠ key → ∀ j,
        hzByte { hz with masks := (hz.masks.erase key).insert key (Shadow.setBytes m0 off (off + n) 0xFF bit) } k j =
        hzByte hz k j := by
      intro k hne j
      unfold hzByte; dsimp only; simp only [hmap k, beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]
    refine ⟨hvalid', ⟨hv.1, hv.1, rfl, fun k j => ?_⟩, ?_, ?_⟩
    · by_cases e : k = key
      · subst e; rw [hbyte_key j]
        split
        · exact u8_and_or_self _ _
        · exact u8_and_self _
      · rw [hbyte_ne k e j]; exact u8_and_self _
    · intro sz' hsz' j hj1 hj2
      have hsz_eq := Option.some.inj hsz'
      subst hsz_eq
      change (hzByte { hz with masks := (hz.masks.erase key).insert key (Shadow.setBytes m0 off (off + n) 0xFF bit) } key j &&& bit) = bit
      rw [hbyte_key j]
      simp only [hj1, hj2, and_self, ↓reduceIte]
      exact u8_or_and_right _ _
    · intro k j hcond
      by_cases e : k = key
      · subst e; rw [hbyte_key j]
        by_cases hin : off ≤ j ∧ j < min (off + n) size
        · simp only [hin, and_self, ↓reduceIte]
          rcases hcond with hne | hlt | hge | hb0
          · exact absurd rfl hne
          · omega
          · omega
          · exact u8_or_two_and_one _ _ hb0
        · simp only [hin, ↓reduceIte]
      · rw [hbyte_ne k e j]

/-- Replaying any parallel-TG access-set log onto a `HzValid` state preserves `HzValid` and
`HzMono`. -/
theorem replayHzLog_valid_mono {hz : Hz} (hv : HzValid hz)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8)) :
    let hz' : Hz := { hz with masks := replayHzLog hz.track hz.masks entries }
    HzValid hz' ∧ HzMono hz hz' := by
  unfold replayHzLog
  rw [← Array.foldl_toList]
  suffices ∀ (es : List (Nat × Nat × Nat × Nat × UInt8)) (h0 : Hz), HzValid h0 →
      let h' : Hz := { h0 with masks := es.foldl (replayHzStep h0.track) h0.masks }
      HzValid h' ∧ HzMono h0 h' by
    exact this entries.toList hz hv
  intro es
  induction es with
  | nil =>
    intro h0 hv0
    exact ⟨hv0, HzMono.refl hv0.1⟩
  | cons e rest ih =>
    intro h0 hv0
    simp only [List.foldl_cons]
    have hs := replayHzStep_spec hv0 e
    have hr := ih { h0 with masks := replayHzStep h0.track h0.masks e } hs.1
    exact ⟨hr.1, hs.2.1.trans hr.2⟩

/-- Every logged entry `(alloc, kind, off, n, bit)` with a tracked `alloc` sets `bit` across
`[off, min (off + n) size)` after `replayHzLog`. -/
theorem replayHzLog_sets {hz : Hz} (hv : HzValid hz)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8))
    {alloc kind off n size : Nat} {bit : UInt8}
    (hmem : (alloc, kind, off, n, bit) ∈ entries)
    (htrk : hz.track.get? alloc = some size)
    {j : Nat} (hj1 : off ≤ j) (hj2 : j < min (off + n) size) :
    (hzByte { hz with masks := replayHzLog hz.track hz.masks entries } (alloc, kind) j &&& bit) = bit := by
  unfold replayHzLog
  rw [← Array.foldl_toList]
  have hmemL : (alloc, kind, off, n, bit) ∈ entries.toList := Array.mem_toList_iff.2 hmem
  suffices ∀ (es : List (Nat × Nat × Nat × Nat × UInt8)) (h0 : Hz),
      HzValid h0 → h0.track = hz.track →
      (alloc, kind, off, n, bit) ∈ es →
      (hzByte { h0 with masks := es.foldl (replayHzStep h0.track) h0.masks } (alloc, kind) j &&& bit) = bit by
    exact this entries.toList hz hv rfl hmemL
  intro es
  induction es with
  | nil => intro _ _ _ hm; cases hm
  | cons e rest ih =>
    intro h0 hv0 ht0 hm
    simp only [List.foldl_cons]
    have hs := replayHzStep_spec hv0 e
    rcases List.mem_cons.1 hm with rfl | hm'
    · have hset := hs.2.2.1 size (ht0.symm ▸ htrk) j hj1 hj2
      have hrest := (replayHzLog_valid_mono hs.1 rest.toArray).2
      unfold replayHzLog at hrest
      rw [← Array.foldl_toList, List.toList_toArray] at hrest
      have hm_j := hrest.2.2.2 (alloc, kind) j
      -- `bit` is set in `h1`, and `h1 &&& h2 = h1`, so `h2 &&& bit = bit`.
      have hcalc : (hzByte { h0 with masks := rest.foldl (replayHzStep h0.track) (replayHzStep h0.track h0.masks (alloc, kind, off, n, bit)) } (alloc, kind) j &&& bit) = bit := by
        have hstep1 : hzByte { h0 with masks := replayHzStep h0.track h0.masks (alloc, kind, off, n, bit) } (alloc, kind) j &&&
            hzByte { h0 with masks := rest.foldl (replayHzStep h0.track) (replayHzStep h0.track h0.masks (alloc, kind, off, n, bit)) } (alloc, kind) j =
            hzByte { h0 with masks := replayHzStep h0.track h0.masks (alloc, kind, off, n, bit) } (alloc, kind) j := hm_j
        apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k _
        have a := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) hset
        have b := congrArg (fun x : UInt8 => x.toBitVec.getLsbD k) hstep1
        simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at a b ⊢
        cases hx : (hzByte { h0 with masks := replayHzStep h0.track h0.masks (alloc, kind, off, n, bit) } (alloc, kind) j).toBitVec.getLsbD k <;>
          cases hy : (hzByte { h0 with masks := rest.foldl (replayHzStep h0.track) (replayHzStep h0.track h0.masks (alloc, kind, off, n, bit)) } (alloc, kind) j).toBitVec.getLsbD k <;>
          cases hz : bit.toBitVec.getLsbD k <;> simp_all
      exact hcalc
    · exact ih { h0 with masks := replayHzStep h0.track h0.masks e } hs.1 ht0 hm'

/-- Replaying a log never sets exact bit `1` at `((alloc, kind), j)` unless some entry covering
`((alloc, kind), j)` carried an exact bit (`bit &&& 1 ≠ 0`). -/
theorem replayHzLog_exact_bit {hz : Hz} (hv : HzValid hz)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8)) (k : Nat × Nat) (j : Nat)
    (hno : ∀ e ∈ entries,
      k ≠ (e.1, e.2.1) ∨ j < e.2.2.1 ∨ e.2.2.1 + e.2.2.2.1 ≤ j ∨ e.2.2.2.2 &&& 1 = 0) :
    (hzByte { hz with masks := replayHzLog hz.track hz.masks entries } k j &&& 1) =
    (hzByte hz k j &&& 1) := by
  unfold replayHzLog
  rw [← Array.foldl_toList]
  suffices ∀ (es : List (Nat × Nat × Nat × Nat × UInt8)) (h0 : Hz), HzValid h0 →
      (∀ e ∈ es, k ≠ (e.1, e.2.1) ∨ j < e.2.2.1 ∨ e.2.2.1 + e.2.2.2.1 ≤ j ∨ e.2.2.2.2 &&& 1 = 0) →
      (hzByte { h0 with masks := es.foldl (replayHzStep h0.track) h0.masks } k j &&& 1) =
      (hzByte h0 k j &&& 1) by
    exact this entries.toList hz hv fun e hm => hno e (Array.mem_toList_iff.1 hm)
  intro es
  induction es with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
    intro h0 hv0 hall
    simp only [List.foldl_cons]
    have hs := replayHzStep_spec hv0 e
    have hrest := ih { h0 with masks := replayHzStep h0.track h0.masks e } hs.1
      fun e' hm => hall e' (List.mem_cons_of_mem _ hm)
    exact hrest.trans (hs.2.2.2 k j (hall e List.mem_cons_self))

private theorem addAll_hz_log_eq {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold Run.addAll at h
  simp only [Except.ok.injEq] at h
  subst h
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr
  obtain ⟨uses, fs'⟩ := pr
  have h1 : (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).hz.masks = r.hz.masks ∧
      (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).hz.track = r.hz.track ∧
      (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).hz.log = r.hz.log := by
    split <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at h1 ⊢
  suffices ∀ (l : List Fnd) (r0 : Run),
      r0.hz.masks = r.hz.masks ∧ r0.hz.track = r.hz.track ∧ r0.hz.log = r.hz.log →
      let rf := l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0
      rf.hz.masks = r.hz.masks ∧ rf.hz.track = r.hz.track ∧ rf.hz.log = r.hz.log by
    rw [← Array.foldl_toList]
    exact this fs'.toList r1 h1
  intro l
  induction l with
  | nil => intro r0 h0; exact h0
  | cons f rest ih =>
    intro r0 h0
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h0
    · have hunb : ∀ (rx : Run) (ln : Nat), (rx.unbenign ln).hz = rx.hz := by
        intro rx ln; unfold Run.unbenign
        cases rx.found.get? ("race", ln) with
        | none => rfl
        | some g => dsimp only; split <;> rfl
      have hadd1 : ∀ (ra : Run) (fa : Fnd), (ra.add1 fa).hz = ra.hz := by
        intro ra fa; unfold Run.add1; dsimp only
        have ha : (if fa.kind == "race" && !(fa.race.any (·.benign)) then ra.unbenign fa.line else ra).hz = ra.hz := by
          split
          · exact hunb _ _
          · rfl
        generalize (if fa.kind == "race" && !(fa.race.any (·.benign)) then ra.unbenign fa.line else ra) = r2 at ha ⊢
        split
        · exact ha
        · have hb : (if fa.kind == "oob-write" then { r2 with oobw := true } else r2).hz = ra.hz := by
            split <;> exact ha
          generalize (if fa.kind == "oob-write" then { r2 with oobw := true } else r2) = r3 at hb ⊢
          split <;> exact hb
      have hadd : (r0.add f).hz = r0.hz := by
        unfold Run.add
        split
        · split
          · rfl
          · split
            · exact hadd1 _ _
            · rfl
        · exact hadd1 _ _
      have htr : ((r0.add f).traced f drop).hz = (r0.add f).hz := by
        unfold Run.traced
        cases (r0.add f).tr with
        | none => rfl
        | some _ => dsimp only; split <;> rfl
      rw [htr, hadd]
      exact h0

private theorem if_err_ok_ov {α : Type} {c : Bool} {msg : String} {k : Except String α} {v : α}
    (h : (if c = true then Except.error msg else k) = .ok v) : k = .ok v := by
  cases c
  · simpa using h
  · simp at h

/-- **Soundness of `Run.access` in parallel-TG log mode.** `Run.access` preserves `HzLogValid`,
records the exact `hzRec` log entry (and never drops or alters prior log entries), and its
updated log replays identically to direct-mode `hzRec`. -/
theorem access_hzLog {r r' : Run} {entries : Array (Nat × Nat × Nat × Nat × UInt8)}
    {j : Nat} {s s' : FT} {l : Loc} {n : Nat} {write atomic : Bool} {line : Nat} {m : Mem}
    (hlog : r.hz.log = some entries) (hv : HzLogValid r.hz)
    (h : r.access j s l n write atomic line m = .ok (r', s')) :
    r'.hz.log = (r.hzRec l n write atomic s.rtaint).hz.log ∧
    r'.hz.track = r.hz.track ∧ r'.hz.masks = r.hz.masks ∧ HzLogValid r'.hz ∧
    ∃ entries', r'.hz.log = some entries' ∧ entries.toList <+: entries'.toList := by
  have hspec := hzRec_log_spec hlog hv l n write atomic s.rtaint
  unfold Run.access at h
  generalize hr1_eq : r.hzRec l n write atomic s.rtaint = r1 at hspec h
  cases hq : s.quiet with
  | true =>
    simp only [hq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    obtain ⟨ht, hm, hv1, entries', hlog', hpre, _⟩ := hspec
    exact ⟨rfl, ht, hm, hv1, entries', hlog', hpre⟩
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    have hr2_hz : (r1.pfRec { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line).hz = r1.hz := by
      generalize (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
        else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) = trk
      unfold Run.pfRec; cases r1.pf with
      | none => rfl
      | some _ => dsimp only; split <;> rfl
    generalize hr2_def : r1.pfRec { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line = r2 at hr2_hz h
    suffices hfields : r'.hz.masks = r1.hz.masks ∧ r'.hz.track = r1.hz.track ∧ r'.hz.log = r1.hz.log by
      obtain ⟨ht, hm, hv1, entries', hlog', hpre, _⟩ := hspec
      refine ⟨hfields.2.2, hfields.2.1.trans ht, hfields.1.trans hm, ?_, entries',
        hfields.2.2.trans hlog', hpre⟩
      exact ⟨by rw [hfields.2.2, hlog']; rfl, by rw [hfields.2.1]; exact hv1.2⟩
    cases hcond : (!r2.races || n == 0 || l.space > 3 ||
        !(if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
          else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) ||
        (l.space == 2 && r2.viewHolders.contains l.alloc)) with
    | true =>
      simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; rw [hr2_hz]; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases hacc : RaceDet.access r2.rc r2.rd _ l.space l.alloc l.off n _ with
      | error e => rw [hacc] at h; cases h
      | ok res =>
        rw [hacc] at h
        obtain ⟨rd, outs⟩ := res
        dsimp only at h
        simp only [throw, throwThe, MonadExceptOf.throw] at h
        replace h := if_err_ok_ov (if_err_ok_ov h)
        have hloop : ∀ (xs : List RaceDet.Out) (cur : Run) (rcy : Option Nat)
                (cur' : Run) (rcy' : Option Nat) (sh : Shd),
                cur.hz.masks = r1.hz.masks → cur.hz.track = r1.hz.track → cur.hz.log = r1.hz.log →
                forIn (m := Except String) xs (cur, rcy) (fun o st => do
                  if o.deferrable && o.definite && sh.summary.bad.isNone then
                    let f := if (st.1.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                      else raceFnd { o.info with suffix := .unused } false
                    let r ← st.1.addAll #[f]
                    if st.2.isNone then
                      pure (ForInStep.yield ({ r with racy := r.racy.push o.info }, some r.racy.size))
                    else pure (ForInStep.yield (r, st.2))
                  else
                    let r ← st.1.addAll #[raceFnd o.info o.definite]
                    pure (ForInStep.yield (r, st.2))) = .ok (cur', rcy') →
                cur'.hz.masks = r1.hz.masks ∧ cur'.hz.track = r1.hz.track ∧ cur'.hz.log = r1.hz.log := by
          intro xs
          induction xs with
          | nil =>
            intro cur rcy cur' rcy' sh h1 h2 h3 hf
            simp only [forIn, List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, _⟩ := hf
            exact ⟨h1, h2, h3⟩
          | cons o rest ih =>
            intro cur rcy cur' rcy' sh h1 h2 h3 hf
            rw [List.forIn_cons] at hf
            simp only [bind, Except.bind] at hf
            cases hd : (o.deferrable && o.definite && sh.summary.bad.isNone) with
            | true =>
              simp only [hd, ↓reduceIte] at hf
              cases hadd : cur.addAll #[if (cur.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                  else raceFnd { o.info with suffix := .unused } false] with
              | error e => rw [hadd] at hf; cases hf
              | ok r3 =>
                rw [hadd] at hf; dsimp only at hf
                have h3' := addAll_hz_log_eq hadd
                cases hrc : rcy.isNone with
                | true =>
                  simp only [hrc, ↓reduceIte, pure, Except.pure] at hf
                  exact ih { r3 with racy := r3.racy.push o.info } (some r3.racy.size) cur' rcy' sh
                    (h3'.1.trans h1) (h3'.2.1.trans h2) (h3'.2.2.trans h3) hf
                | false =>
                  simp only [hrc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hf
                  exact ih r3 rcy cur' rcy' sh (h3'.1.trans h1) (h3'.2.1.trans h2) (h3'.2.2.trans h3) hf
            | false =>
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hf
              cases hadd : cur.addAll #[raceFnd o.info o.definite] with
              | error e => rw [hadd] at hf; cases hf
              | ok r3 =>
                rw [hadd] at hf; dsimp only [pure, Except.pure] at hf
                have h3' := addAll_hz_log_eq hadd
                exact ih r3 rcy cur' rcy' sh (h3'.1.trans h1) (h3'.2.1.trans h2) (h3'.2.2.trans h3) hf
        rw [← Array.forIn_toList] at h
        cases hfor : forIn (m := Except String) outs.toList ({ r2 with rd }, (none : Option Nat)) _ with
        | error e => rw [hfor] at h; cases h
        | ok st =>
          rw [hfor] at h
          obtain ⟨r3, rcy⟩ := st
          have h3 := hloop outs.toList { r2 with rd } none r3 rcy _ (by rw [hr2_hz]) (by rw [hr2_hz]) (by rw [hr2_hz]) hfor
          dsimp only at h
          cases rcy with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h; exact h3
          | some i =>
            cases hstg : s.g.stage <;> simp only [hstg] at h
            all_goals (try (by_cases hwa : (write || atomic) = true <;> simp only [hwa, ↓reduceIte] at h))
            all_goals (try (cases hwh : s.sh.regs.getD s.g.t.pending .exact <;> simp only [hwh] at h))
            all_goals (simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h; cases h; try exact h3)

end AIRLean.Sem.MemShadowOverlaySound
