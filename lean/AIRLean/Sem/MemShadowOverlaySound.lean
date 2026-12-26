import AIRLean.Sem.MemShadowSound
import AIRLean.Sem.FinderSound

/-!
# Soundness of `MemSh` overlay mode and parallel-TG access-set logs

Extends `Sem.MemShadowSound` and `Sem.FinderSound` to sparse 4 KiB page overlays (`m.pg = none`,
`m.ov = some ov`) and parallel-TG access-set logs (`r.hz.log = some entries`).
-/

namespace AIRLean.Sem.Shadow

/-- Well-formedness of a sparse 4 KiB page overlay `ov` over read-only backing array `st`. -/
def ShOverlay.WF (st : ByteArray) (ov : ShOverlay) : Prop :=
  st.size < USize.size ∧
  ∀ p pg, ov.pages.get? p = some pg →
    p * ovPage < st.size ∧ pg.size = min (p * ovPage + ovPage) st.size - p * ovPage

/-- Every byte where `ov` differs from `st` is covered by some interval in `ov.ranges`. -/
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
open AIRLean.Sem.MemShadowSound AIRLean.Sem.FinderSound AIRLean.Sem.ProofUtil

/-! ## Helpers on `ShOverlay`, `ovByte`, `ovScan`, `ovSetRange` -/

theorem ovPage_pos : 0 < ovPage := by decide

private theorem ovPage_div_mod {p j : Nat} (h1 : p * ovPage ≤ j) (h2 : j < p * ovPage + ovPage) :
    j / ovPage = p ∧ j % ovPage = j - p * ovPage := by
  have hd : j / ovPage = p := by
    have := (Nat.le_div_iff_mul_le ovPage_pos).2 h1
    have := (Nat.div_lt_iff_lt_mul ovPage_pos).2 (by rw [Nat.add_mul, Nat.one_mul]; omega : j < (p + 1) * ovPage)
    omega
  have := Nat.div_add_mod j ovPage; rw [hd, Nat.mul_comm] at this; exact ⟨hd, by omega⟩

private theorem ovPage_mul_succ (p k : Nat) : (p + (k + 1)) * ovPage = (p + k) * ovPage + ovPage := by
  rw [show p + (k + 1) = (p + k) + 1 by omega, Nat.add_mul, Nat.one_mul]

private theorem ovPage_span_lt {stop : Nat} : stop - 1 < ((stop - 1) / ovPage + 1) * ovPage := by
  rw [Nat.add_mul, Nat.one_mul]
  have h1 := Nat.div_add_mod (stop - 1) ovPage
  have h2 := Nat.mod_lt (stop - 1) ovPage_pos
  rw [Nat.mul_comm] at h1; omega

private theorem hashMap_erase_insert_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (k : α) (v : β) (q : α) :
    ((m.erase k).insert k v).get? q = if k == q then some v else m.get? q := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase]; cases (k == q) <;> simp

private theorem range'_succ_right (s k : Nat) : List.range' s (k + 1) = List.range' s k ++ [s + k] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show List.range' s (k + 1 + 1) = s :: List.range' (s + 1) (k + 1) from rfl,
        show List.range' s (k + 1) = s :: List.range' (s + 1) k from rfl, List.cons_append, ih (s + 1)]
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem forIn_rco_eq_foldl {α : Type} (lo hi : Nat) (init : α) (f : Nat → α → α) :
    (do let __s ← forIn (m := Id) [lo : hi] init fun p s => pure (ForInStep.yield (f p s)); pure __s).run =
      (List.range' lo (hi - lo)).foldl (fun s p => f p s) init := by
  simp only [Id.run, Bind.bind, Pure.pure, Std.Legacy.Range.forIn_eq_forIn_range',
    show ([lo : hi] : Std.Legacy.Range).start = lo from rfl,
    show ([lo : hi] : Std.Legacy.Range).size = hi - lo by simp [Std.Legacy.Range.size],
    show ([lo : hi] : Std.Legacy.Range).step = 1 from rfl]
  exact list_forIn_yield_eq_foldl (List.range' lo (hi - lo)) init (fun s p => f p s)

theorem ovByte_past_size {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) {j : Nat}
    (hge : st.size ≤ j) : ovByte st ov j = 0 := by
  unfold ovByte; cases hp : ov.pages.get? (j / ovPage) with
  | none => simp [byteAt_eq, show ¬ j < st.size by omega]
  | some pg =>
    obtain ⟨_, hsz⟩ := hwf.2 (j / ovPage) pg hp
    have := Nat.div_add_mod j ovPage; rw [Nat.mul_comm] at this
    simp [byteAt_eq, show ¬ j % ovPage < pg.size by omega]

private theorem ovScanPage_pred {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st)
    (p a b : Nat) (acc : UInt32) (ha : p * ovPage ≤ a) (hb : b ≤ p * ovPage + ovPage)
    (proj : UInt32 → UInt8) (P : UInt8 → Prop)
    (hscan : ∀ (arr : ByteArray) (lo hi : Nat), arr.size < USize.size →
      (P (proj (scanBytes arr lo hi acc)) ↔ P (proj acc) ∧ ∀ j, lo ≤ j → j < hi → P (byteAt arr j))) :
    P (proj (match ov.pages.get? p with
      | some pg => scanBytes pg (a - p * ovPage) (b - p * ovPage) acc
      | none => scanBytes st a b acc)) ↔ P (proj acc) ∧ ∀ j, a ≤ j → j < b → P (ovByte st ov j) := by
  cases hp : ov.pages.get? p with
  | none =>
    rw [hscan st a b hwf.1]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj1 hj2 => by rw [ovByte, (ovPage_div_mod (p := p) (by omega) (by omega)).1, hp]; exact h2 j hj1 hj2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun j hj1 hj2 => by have h := h2 j hj1 hj2; rwa [ovByte, (ovPage_div_mod (p := p) (by omega) (by omega)).1, hp] at h⟩⟩
  | some pg =>
    obtain ⟨_, hsz⟩ := hwf.2 p pg hp; rw [hscan pg (a - p * ovPage) (b - p * ovPage) (by have := hwf.1; omega)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj1 hj2 => by
        obtain ⟨hd, hm⟩ := ovPage_div_mod (by omega : p * ovPage ≤ j) (by omega)
        rw [ovByte, hd, hp, hm]; exact h2 (j - p * ovPage) (by omega) (by omega)⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun k hk1 hk2 => by
        have h := h2 (p * ovPage + k) (by omega) (by omega)
        obtain ⟨hd, hm⟩ := ovPage_div_mod (by omega : p * ovPage ≤ p * ovPage + k) (by omega)
        rwa [ovByte, hd, hp, hm, show p * ovPage + k - p * ovPage = k by omega] at h⟩⟩

private theorem ovScanPage_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st)
    (p a b : Nat) (acc : UInt32) (ha : p * ovPage ≤ a) (hb : b ≤ p * ovPage + ovPage) :
    let res : UInt32 := match ov.pages.get? p with
      | some pg => scanBytes pg (a - p * ovPage) (b - p * ovPage) acc
      | none => scanBytes st a b acc
    ScanSpec res acc a b (ovByte st ov) :=
  ⟨fun m => ovScanPage_pred hwf p a b acc ha hb UInt32.toUInt8 (· &&& m = 0)
      (fun arr lo hi hus => (scanBytes_spec arr lo hi acc hus).1 m),
   fun m => ovScanPage_pred hwf p a b acc ha hb (fun x => (x >>> 8).toUInt8) (· &&& m = m)
      (fun arr lo hi hus => (scanBytes_spec arr lo hi acc hus).2 m)⟩

/-- Bitwise specification of `Shadow.ovScan`: identical to `scanBytes_spec` over `ovByte st ov`. -/
theorem ovScan_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) (lo hi : Nat) (acc : UInt32) :
    (∀ m : UInt8, ((ovScan st ov lo hi acc).toUInt8 &&& m = 0) ↔
      (acc.toUInt8 &&& m = 0) ∧ ∀ j, lo ≤ j → j < hi → (ovByte st ov j &&& m = 0)) ∧
    (∀ m : UInt8, (((ovScan st ov lo hi acc) >>> 8).toUInt8 &&& m = m) ↔
      ((acc >>> 8).toUInt8 &&& m = m) ∧ ∀ j, lo ≤ j → j < hi → (ovByte st ov j &&& m = m)) := by
  unfold ovScan; by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    have hscan_stop : ∀ (acc1 : UInt32), let stop := min hi st.size; lo < stop →
        let p0 := lo / ovPage; let p1 := (stop - 1) / ovPage
        ScanSpec (if p0 == p1 then match ov.pages.get? p0 with
            | some pg => scanBytes pg (lo - p0 * ovPage) (stop - p0 * ovPage) acc1 | none => scanBytes st lo stop acc1
          else Id.run do
            let mut acc := acc1
            for p in [p0 : p1 + 1] do
              let pLo := p * ovPage; let a := max lo pLo; let b := min stop (pLo + ovPage)
              acc := match ov.pages.get? p with | some pg => scanBytes pg (a - pLo) (b - pLo) acc | none => scanBytes st a b acc
            return acc) acc1 lo stop (ovByte st ov) := fun acc1 hlo_stop => by
      let stop := min hi st.size; let p0 := lo / ovPage; let p1 := (stop - 1) / ovPage
      have hp0_le : p0 * ovPage ≤ lo := Nat.div_mul_le_self lo ovPage
      have hp1_lt : stop - 1 < (p1 + 1) * ovPage := ovPage_span_lt
      have hp0_le_p1 : p0 ≤ p1 := Nat.div_le_div_right (by omega)
      by_cases heq : p0 = p1
      · have hcond : (lo / ovPage == (min hi st.size - 1) / ovPage) = true := beq_iff_eq.2 heq
        simp only [hcond, ↓reduceIte]
        have hres := ovScanPage_spec hwf p1 lo stop acc1 (heq ▸ hp0_le) (by rw [Nat.add_mul, Nat.one_mul] at hp1_lt; omega)
        dsimp only [p0, p1, stop] at heq hres ⊢; rw [heq]; exact hres
      · have hcond : (lo / ovPage == (min hi st.size - 1) / ovPage) = false := beq_false_of_ne heq
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        let step : UInt32 → Nat → UInt32 := fun acc p =>
          let pLo := p * ovPage; let a := max lo pLo; let b := min stop (pLo + ovPage)
          match ov.pages.get? p with | some pg => scanBytes pg (a - pLo) (b - pLo) acc | none => scanBytes st a b acc
        suffices h : ScanSpec ((List.range' p0 (p1 + 1 - p0)).foldl step acc1) acc1 lo stop (ovByte st ov) by
          rw [← forIn_rco_eq_foldl p0 (p1 + 1) acc1 (fun p s => step s p)] at h; exact h
        have hfold_pred : ∀ (proj : UInt32 → UInt8) (P : UInt8 → Prop)
            (hs : ∀ p a b a0, p * ovPage ≤ a → b ≤ p * ovPage + ovPage →
              (P (proj (match ov.pages.get? p with | some pg => scanBytes pg (a - p * ovPage) (b - p * ovPage) a0 | none => scanBytes st a b a0)) ↔
                P (proj a0) ∧ ∀ j, a ≤ j → j < b → P (ovByte st ov j))) (k : Nat), p0 + k ≤ p1 + 1 →
            (P (proj ((List.range' p0 k).foldl step acc1)) ↔
              P (proj acc1) ∧ ∀ j, lo ≤ j → j < min stop ((p0 + k) * ovPage) → P (ovByte st ov j)) := fun proj P hs k => by
          induction k with
          | zero => exact fun _ => by simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]; exact ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, (·.1)⟩
          | succ k ih =>
            intro hk; rw [range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil,
              hs (p0 + k) _ _ _ (Nat.le_max_right _ _) (Nat.min_le_right _ _), ih (by omega), ovPage_mul_succ]
            exact ⟨fun ⟨⟨ha, h1⟩, h2⟩ => ⟨ha, fun j h1' h2' => if hsp : j < (p0 + k) * ovPage then h1 j h1' (by omega) else h2 j (by omega) (by omega)⟩,
              fun ⟨ha, hall⟩ => ⟨⟨ha, fun j h1' h2' => hall j h1' (by omega)⟩, fun j h1' h2' => hall j (by omega) (by omega)⟩⟩
        have hmin : min stop ((p0 + (p1 + 1 - p0)) * ovPage) = stop := by rw [show p0 + (p1 + 1 - p0) = p1 + 1 by omega]; omega
        exact ⟨fun m => by simpa [hmin] using hfold_pred UInt32.toUInt8 (· &&& m = 0) (fun p a b a0 ha hb => (ovScanPage_spec hwf p a b a0 ha hb).1 m) (p1 + 1 - p0) (by omega),
          fun m => by simpa [hmin] using hfold_pred (fun x => (x >>> 8).toUInt8) (· &&& m = m) (fun p a b a0 ha hb => (ovScanPage_spec hwf p a b a0 ha hb).2 m) (p1 + 1 - p0) (by omega)⟩
    by_cases hhi : hi ≤ st.size
    · have hmin : min hi st.size = hi := by omega
      simp only [hhi, hmin, show ¬ lo ≥ hi by omega, ↓reduceIte]
      have hs := hscan_stop acc (by omega); dsimp only at hs; rwa [hmin] at hs
    · simp only [hhi, ↓reduceIte]; apply scanSpec_extend_past_size hlt hhi (fun _ hj => ovByte_past_size hwf hj)
      by_cases hge : lo ≥ min hi st.size
      · simp only [hge, ↓reduceIte]; exact scanSpec_empty (by omega)
      · simp only [hge, ↓reduceIte]; exact hscan_stop (acc &&& 0xFF) (by omega)
  · simp only [hlt, ↓reduceIte]; exact scanSpec_empty hlt

private theorem array_mem_setBang {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α) (hi : i < a.size) :
    ∀ x, x ∈ a.set! i v ↔ x = v ∨ ∃ (k : Nat) (hk : k < a.size), k ≠ i ∧ a[k] = x := fun x => by
  rw [show a.set! i v = a.set i v hi by change a.setIfInBounds i v = a.set i v hi; simp [Array.setIfInBounds, hi]]
  refine ⟨fun hm => ?_, fun h => h.elim (fun he => he ▸ Array.mem_iff_getElem.2 ⟨i, by simp [hi], by simp⟩)
    (fun ⟨k, hk, hne, he⟩ => Array.mem_iff_getElem.2 ⟨k, by simp [hk], by simp [Array.getElem_set, Ne.symm hne, he]⟩)⟩
  obtain ⟨k, hk, hg⟩ := Array.mem_iff_getElem.1 hm; rw [Array.size_set] at hk
  by_cases e : i = k
  · subst e; exact .inl (by simpa using hg.symm)
  · exact .inr ⟨k, hk, Ne.symm e, by simpa [Array.getElem_set, e] using hg⟩

private theorem pushOrMerge_covers (ranges0 : Array (Nat × Nat)) (lo stop : Nat) :
    let rs' := match ranges0.back? with
      | some (a, b) => if lo ≤ b && a ≤ stop then ranges0.set! (ranges0.size - 1) (min a lo, max b stop) else ranges0.push (lo, stop)
      | none => ranges0.push (lo, stop)
    (∃ r' ∈ rs', r'.1 ≤ lo ∧ stop ≤ r'.2) ∧ (∀ r ∈ ranges0, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) := by
  dsimp only; cases hback : ranges0.back? with
  | none => exact ⟨⟨(lo, stop), Array.mem_push.2 (.inr rfl), by omega, by omega⟩, fun r hr => ⟨r, Array.mem_push.2 (.inl hr), by omega, by omega⟩⟩
  | some ab =>
    obtain ⟨a, b⟩ := ab; by_cases hov : (lo ≤ b && a ≤ stop) = true
    · simp only [hov, ↓reduceIte]
      have hpos : 0 < ranges0.size := by cases hsz : ranges0.size with | zero => simp [Array.back?, hsz] at hback | succ _ => omega
      have hmem_m := (array_mem_setBang ranges0 (ranges0.size - 1) (min a lo, max b stop) (by omega) _).2 (.inl rfl)
      refine ⟨⟨_, hmem_m, by omega, by omega⟩, fun r hr => ?_⟩
      obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hr
      by_cases hlast : k = ranges0.size - 1
      · subst hlast
        have hgl : ranges0[ranges0.size - 1] = (a, b) := by
          unfold Array.back? at hback; simp only [show ranges0.size - 1 < ranges0.size by omega, Array.getElem?_eq_getElem, Option.some.injEq] at hback; exact hback
        rw [hgl]; exact ⟨_, hmem_m, by omega, by omega⟩
      · exact ⟨ranges0[k], (array_mem_setBang ranges0 (ranges0.size - 1) _ (by omega) _).2 (.inr ⟨k, hk, hlast, rfl⟩), by omega, by omega⟩
    · simp only [hov, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨(lo, stop), Array.mem_push.2 (.inr rfl), by omega, by omega⟩, fun r hr => ⟨r, Array.mem_push.2 (.inl hr), by omega, by omega⟩⟩

/-- Exact byte-wise specification of `Shadow.ovSetRange`: preserves `ShOverlay.WF` and
`ShOverlay.RangesCover`, and updates bytes in `[lo, min hi st.size)` identically to `setBytes`. -/
theorem ovSetRange_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) (lo hi : Nat) (keep set : UInt8) :
    let ov' := ovSetRange st ov lo hi keep set
    ov'.WF st ∧
    (∀ j, ovByte st ov' j = if lo ≤ j ∧ j < min hi st.size then (ovByte st ov j &&& keep) ||| set else ovByte st ov j) ∧
    (ov.RangesCover st → ov'.RangesCover st) := by
  dsimp only; by_cases hge : lo ≥ min hi st.size
  · unfold ovSetRange; simp only [hge, ↓reduceIte, Id.run, pure]; exact ⟨hwf, fun j => by simp [show ¬ (lo ≤ j ∧ j < min hi st.size) by omega], id⟩
  · rcases ov with ⟨pages0, ranges0⟩
    let stop := min hi st.size; have hlo_stop : lo < stop := by omega
    let p0 := lo / ovPage; let p1 := (stop - 1) / ovPage
    have hp0_le : p0 * ovPage ≤ lo := Nat.div_mul_le_self lo ovPage
    have hp0_le_p1 : p0 ≤ p1 := Nat.div_le_div_right (by omega)
    have hp1_lt : stop - 1 < (p1 + 1) * ovPage := ovPage_span_lt
    let step : Std.HashMap Nat ByteArray → Nat → Std.HashMap Nat ByteArray := fun pages p =>
      let pLo := p * ovPage; let pHi := min (pLo + ovPage) st.size
      let pg := match pages.get? p with | some pg => pg | none => st.extract pLo pHi
      (pages.erase p).insert p (setBytes pg (max lo pLo - pLo) (min stop pHi - pLo) keep set)
    have hstep_spec : ∀ (pages : Std.HashMap Nat ByteArray) (p : Nat), p * ovPage < st.size →
        (∀ q pg, pages.get? q = some pg → q * ovPage < st.size ∧ pg.size = min (q * ovPage + ovPage) st.size - q * ovPage) →
        (∀ q pg, (step pages p).get? q = some pg → q * ovPage < st.size ∧ pg.size = min (q * ovPage + ovPage) st.size - q * ovPage) ∧
        (∀ j, ovByte st ⟨step pages p, #[]⟩ j =
          if max lo (p * ovPage) ≤ j ∧ j < min stop (p * ovPage + ovPage)
          then (ovByte st ⟨pages, #[]⟩ j &&& keep) ||| set else ovByte st ⟨pages, #[]⟩ j) := fun pages p hp_lt hpwf => by
      let pLo := p * ovPage; let pHi := min (pLo + ovPage) st.size
      let a := max lo pLo - pLo; let b := min stop pHi - pLo
      let pg0 := match pages.get? p with | some pg => pg | none => st.extract pLo pHi
      have hpg0_sz : pg0.size = pHi - pLo := by
        dsimp only [pg0]; cases hg : pages.get? p with
        | some pg => exact (hpwf p pg hg).2
        | none => exact (byteAt_extract st pLo pHi 0 (by omega) (Nat.min_le_right _ _)).1
      have hpg0_us : pg0.size < USize.size := by have := hwf.1; omega
      have hpg0_byte : ∀ k, k < pHi - pLo → byteAt pg0 k = ovByte st ⟨pages, #[]⟩ (pLo + k) := fun k hk => by
        obtain ⟨hd, _⟩ := ovPage_div_mod (by omega : p * ovPage ≤ pLo + k) (by omega)
        unfold ovByte; dsimp only [pg0]; rw [hd, show (pLo + k) % ovPage = k by omega]
        cases pages.get? p with | some _ => rfl | none => rw [(byteAt_extract st pLo pHi k (by omega) (Nat.min_le_right _ _)).2]; simp [hk]
      have hmap := hashMap_erase_insert_get? pages p (setBytes pg0 a b keep set)
      refine ⟨fun q pg hq => ?_, fun j => ?_⟩
      · rw [hmap q] at hq; by_cases e : p = q
        · subst e; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hq; subst hq
          exact ⟨hp_lt, (size_setBytes pg0 a b keep set hpg0_us).trans hpg0_sz⟩
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte] at hq; exact hpwf q pg hq
      · unfold ovByte; dsimp only; rw [hmap (j / ovPage)]; by_cases e : p = j / ovPage
        · simp only [e, beq_self_eq_true, ↓reduceIte]
          have hmul : pLo + j % ovPage = j := by dsimp only [pLo]; rw [e, Nat.mul_comm]; exact Nat.div_add_mod j ovPage
          have := Nat.mod_lt j ovPage_pos
          rw [byteAt_setBytes pg0 a b keep set (j % ovPage) hpg0_us, hpg0_sz]
          by_cases hin : max lo pLo ≤ j ∧ j < min stop (pLo + ovPage)
          · simp only [show a ≤ j % ovPage ∧ j % ovPage < min b (pHi - pLo) by dsimp only [a, b, pHi, stop] at *; omega,
              show max lo (j / ovPage * ovPage) ≤ j ∧ j < min stop (j / ovPage * ovPage + ovPage) by dsimp only [pLo] at hin; rwa [← e]]
            rw [hpg0_byte (j % ovPage) (by dsimp only [pHi, stop] at *; omega), hmul]; rfl
          · simp only [show ¬ (a ≤ j % ovPage ∧ j % ovPage < min b (pHi - pLo)) by dsimp only [a, b, pHi, stop] at *; omega,
              show ¬ (max lo (j / ovPage * ovPage) ≤ j ∧ j < min stop (j / ovPage * ovPage + ovPage)) by dsimp only [pLo] at hin; rwa [← e], ↓reduceIte]
            by_cases hlt : j % ovPage < pHi - pLo
            · rw [hpg0_byte (j % ovPage) hlt, hmul]; rfl
            · rw [byteAt_eq]; simp only [hpg0_sz, hlt, ↓reduceDIte]
              exact (ovByte_past_size (ov := ⟨pages, #[]⟩) ⟨hwf.1, hpwf⟩ (by dsimp only [pHi] at hlt; omega)).symm
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (fun h => e (ovPage_div_mod (p := p) (by omega) (by omega)).1.symm)]
    have hfold : ∀ (k : Nat), p0 + k ≤ p1 + 1 →
        let pages' := (List.range' p0 k).foldl step pages0
        (∀ q pg, pages'.get? q = some pg → q * ovPage < st.size ∧ pg.size = min (q * ovPage + ovPage) st.size - q * ovPage) ∧
        (∀ j, ovByte st ⟨pages', #[]⟩ j = if lo ≤ j ∧ j < min stop ((p0 + k) * ovPage)
          then (ovByte st ⟨pages0, #[]⟩ j &&& keep) ||| set else ovByte st ⟨pages0, #[]⟩ j) := fun k => by
      induction k with
      | zero => exact fun _ => ⟨hwf.2, fun j => by simp [show ¬ (lo ≤ j ∧ j < min stop (p0 * ovPage)) by omega]⟩
      | succ k ih =>
        intro hk; rw [range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hpwf, hpbyte⟩ := ih (by omega)
        have hplt : (p0 + k) * ovPage < st.size := by
          have := Nat.mul_le_mul_right ovPage (show p0 + k ≤ p1 by omega)
          have := Nat.div_mul_le_self (stop - 1) ovPage; dsimp only [p1, stop] at *; omega
        obtain ⟨hwf', hbyte'⟩ := hstep_spec _ (p0 + k) hplt hpwf
        refine ⟨hwf', fun j => ?_⟩; rw [hbyte' j, hpbyte j, ovPage_mul_succ]
        by_cases hnew : max lo ((p0 + k) * ovPage) ≤ j ∧ j < min stop ((p0 + k) * ovPage + ovPage)
        · rw [ite_eq_left hnew, ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right hnew]; by_cases hold : lo ≤ j ∧ j < min stop ((p0 + k) * ovPage)
          · rw [ite_eq_left hold, ite_eq_left (by omega)]
          · rw [ite_eq_right hold, ite_eq_right (by omega)]
    have hov_eq : ovSetRange st { pages := pages0, ranges := ranges0 } lo hi keep set =
        { pages := (List.range' p0 (p1 + 1 - p0)).foldl step pages0,
          ranges := match ranges0.back? with
            | some (a, b) => if lo ≤ b && a ≤ stop then ranges0.set! (ranges0.size - 1) (min a lo, max b stop) else ranges0.push (lo, stop)
            | none => ranges0.push (lo, stop) } := by
      unfold ovSetRange; simp only [hge, ↓reduceIte, Id.run, bind, pure]
      have hfl := forIn_rco_eq_foldl p0 (p1 + 1) pages0 (fun p ps => step ps p)
      exact congrArg (ShOverlay.mk · _) hfl
    rw [hov_eq]; obtain ⟨hwf_fin, hbyte_fin⟩ := hfold (p1 + 1 - p0) (by omega)
    simp only [show min stop ((p0 + (p1 + 1 - p0)) * ovPage) = stop by rw [show p0 + (p1 + 1 - p0) = p1 + 1 by omega]; omega] at hbyte_fin
    obtain ⟨hcov_new, hcov_old⟩ := pushOrMerge_covers ranges0 lo stop
    refine ⟨⟨hwf.1, hwf_fin⟩, hbyte_fin, fun hcov j hne => ?_⟩
    by_cases hin : lo ≤ j ∧ j < stop
    · obtain ⟨r', hr', h1, h2⟩ := hcov_new; exact ⟨r', hr', by omega, by omega⟩
    · have hb := hbyte_fin j; simp only [hin, ↓reduceIte] at hb
      obtain ⟨r, hr, hr1, hr2⟩ := hcov j (hb ▸ hne); obtain ⟨r', hr', h1, h2⟩ := hcov_old r hr; exact ⟨r', hr', by omega, by omega⟩

/-! ## Exact flat-equivalence of `MemSh` in overlay mode -/

theorem size_ovFlatten (st : ByteArray) (ov : ShOverlay) : (ovFlatten st ov).size = st.size := by
  simp only [ovFlatten, ByteArray.size, Array.size_ofFn]

theorem byteAt_ovFlatten {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) (j : Nat) :
    byteAt (ovFlatten st ov) j = ovByte st ov j := by
  rw [byteAt_eq]; simp only [ovFlatten, ByteArray.size]
  by_cases hj : j < st.data.size
  · simp only [hj, Array.size_ofFn, ↓reduceDIte, Array.getElem_ofFn]
  · simp only [hj, Array.size_ofFn, ↓reduceDIte]; exact (ovByte_past_size hwf (by show st.data.size ≤ j; omega)).symm

theorem memSh_flatten_flat {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hwf : ov.WF m.st) : (m.flatten ov).Flat :=
  ⟨hpg, rfl, by dsimp only [MemSh.flatten]; rw [size_ovFlatten]; exact hwf.1⟩

theorem memSh_ov_byte_eq_flatten {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (j : Nat) :
    m.byte j = (m.flatten ov).byte j := by simp only [MemSh.byte, MemSh.flatten, hpg, hov]; exact (byteAt_ovFlatten hwf j).symm

private theorem u8_singleBit_getLsbD (k i : Nat) (hk : k < 8) (hi : i < 8) :
    ((1 : UInt8) <<< k.toUInt8).toBitVec.getLsbD i = decide (i = k) :=
  (show ∀ (a b : Fin 8), ((1 : UInt8) <<< a.val.toUInt8).toBitVec.getLsbD b.val = decide (b.val = a.val) by decide) ⟨k, hk⟩ ⟨i, hi⟩

private theorem scan_bytes_eq_of_spec {r1 r2 acc : UInt32} {lo hi : Nat} {f1 f2 : Nat → UInt8}
    (h1 : ScanSpec r1 acc lo hi f1) (h2 : ScanSpec r2 acc lo hi f2) (hfeq : ∀ j, f1 j = f2 j) :
    r1.toUInt8 = r2.toUInt8 ∧ (r1 >>> 8).toUInt8 = (r2 >>> 8).toUInt8 := by
  have hbit : ∀ (x : UInt8) (k : Nat) (hk : k < 8),
      ((x &&& ((1 : UInt8) <<< k.toUInt8) = 0) ↔ x.toBitVec.getLsbD k = false) ∧
      ((x &&& ((1 : UInt8) <<< k.toUInt8) = ((1 : UInt8) <<< k.toUInt8)) ↔ x.toBitVec.getLsbD k = true) := fun x k hk => by
    simp only [← UInt8.toBitVec_inj, UInt8.toBitVec_and, UInt8.toBitVec_zero,
      BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    exact ⟨⟨fun hz => by have := hz k hk; rwa [u8_singleBit_getLsbD k k hk hk, decide_eq_true rfl, Bool.and_true] at this,
        fun hf i hi => by rw [u8_singleBit_getLsbD k i hk hi]; by_cases e : i = k <;> simp [e, hf]⟩,
      ⟨fun hz => by have := hz k hk; rwa [u8_singleBit_getLsbD k k hk hk, decide_eq_true rfl, Bool.and_true] at this,
        fun ht i hi => by rw [u8_singleBit_getLsbD k i hk hi]; by_cases e : i = k <;> simp [e, ht]⟩⟩
  have ext : ∀ {a b : UInt8} (t : Bool) (P : UInt8 → UInt8 → Prop),
      (∀ x k, k < 8 → (P x ((1 : UInt8) <<< k.toUInt8) ↔ x.toBitVec.getLsbD k = t)) → (∀ m, P a m ↔ P b m) → a = b :=
    fun t _ hc h => UInt8.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun k hk => by
      have heq := (hc _ k hk).symm.trans ((h _).trans (hc _ k hk)); cases t <;> simp_all)
  exact ⟨ext false (· &&& · = 0) (fun x k hk => (hbit x k hk).1) fun m => by rw [h1.1 m, h2.1 m]; simp only [hfeq],
    ext true (fun x m => x &&& m = m) (fun x k hk => (hbit x k hk).2) fun m => by rw [h1.2 m, h2.2 m]; simp only [hfeq]⟩

/-- Both the low byte (OR) and high byte (AND) of `m.scan` in overlay mode equal those of `m.flatten ov`. -/
theorem memSh_ov_scan_bytes_eq_flatten {m : MemSh} {ov : ShOverlay}
    (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (lo hi : Nat) (acc : UInt32) :
    (m.scan lo hi acc).toUInt8 = ((m.flatten ov).scan lo hi acc).toUInt8 ∧
    ((m.scan lo hi acc) >>> 8).toUInt8 = (((m.flatten ov).scan lo hi acc) >>> 8).toUInt8 := by
  simp only [MemSh.scan, MemSh.flatten, hpg, hov]
  exact scan_bytes_eq_of_spec (ovScan_spec hwf lo hi acc)
    (scanBytes_spec (ovFlatten m.st ov) lo hi acc (by rw [size_ovFlatten]; exact hwf.1)) (fun j => (byteAt_ovFlatten hwf j).symm)

/-- `MemSh.load` in overlay mode returns the exact same `Sh` as on `m.flatten ov`. -/
theorem memSh_ov_load_eq_flat {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st)
    (off n line : Nat) (int : Bool) : m.load off n line int = (m.flatten ov).load off n line int := by
  obtain ⟨hlo, hhi⟩ := memSh_ov_scan_bytes_eq_flatten hpg hov hwf off (off + n) 0xFF00
  unfold MemSh.load; simp only [hlo, hhi, memSh_ov_byte_eq_flatten hpg hov hwf]; rfl

/-- `MemSh.exactIn` in overlay mode returns the exact same result as on `m.flatten ov`. -/
theorem memSh_ov_exactIn_eq_flat {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (off n : Nat) :
    m.exactIn off n = (m.flatten ov).exactIn off n := by
  obtain ⟨hlo, hhi⟩ := memSh_ov_scan_bytes_eq_flatten hpg hov hwf off (off + n) 0xFF00
  unfold MemSh.exactIn; simp only [hlo, hhi]

/-- `Monitor.leafFast` in overlay mode returns the exact same result as on `m.flatten ov`. -/
theorem memSh_ov_leafFast_eq_flat {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st) (off n : Nat) :
    leafFast m off n = leafFast (m.flatten ov) off n := by
  obtain ⟨hlo, hhi⟩ := memSh_ov_scan_bytes_eq_flatten hpg hov hwf off (off + n) 0xFF00
  unfold leafFast; simp only [hlo, hhi]; rfl

private theorem runLoad_congr {m1 m2 : MemSh} {base o n st sz : Nat} {s1 s2 : Nat → Shd}
    (hlf : ∀ off, leafFast m1 off sz = leafFast m2 off sz) (hsl : ∀ off, s1 off = s2 off) (i : Nat) (cur : Shd) (acc : Array Shd) :
    runLoad m1 base o n st sz s1 i cur acc = runLoad m2 base o n st sz s2 i cur acc := by
  unfold runLoad; by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, hlf, hsl]; cases leafFast m2 (base + (o + i * st)) sz with
    | some _ => split <;> exact runLoad_congr hlf hsl (i + 1) _ _
    | none => exact runLoad_congr hlf hsl (i + 1) _ _
  · simp [hlt]
termination_by n - i

/-- `Monitor.loadSh` in overlay mode returns the exact same `Shd` as on `m.flatten ov`. -/
theorem memSh_ov_loadSh_eq_flat {m : MemSh} {ov : ShOverlay} (hpg : m.pg = none) (hov : m.ov = some ov) (hwf : ov.WF m.st)
    (id base line : Nat) (lt : LTree) : loadSh m id base line lt = loadSh (m.flatten ov) id base line lt := by
  have hleaf : ∀ o n int, loadSh.leaf m id base line o n int = loadSh.leaf (m.flatten ov) id base line o n int := fun o n int => by
    unfold loadSh.leaf MemSh.anyIn
    rw [memSh_ov_load_eq_flat hpg hov hwf (base + o) n line int, (memSh_ov_scan_bytes_eq_flatten hpg hov hwf (base + o) (base + o + n) 0xFF00).1]
  have helem : ∀ o n int, loadSh.elemAt m id base line o n int = loadSh.elemAt (m.flatten ov) id base line o n int := fun o n int => by
    unfold loadSh.elemAt; rw [memSh_ov_leafFast_eq_flat hpg hov hwf, hleaf]
  cases lt with
  | leaf o n int => unfold loadSh; exact hleaf o n int
  | run o n st sz int =>
    have hrun := runLoad_congr (m1 := m) (m2 := m.flatten ov) (base := base) (o := o) (n := n) (st := st) (sz := sz)
      (fun off => memSh_ov_leafFast_eq_flat hpg hov hwf off sz) (fun off => hleaf off sz int)
    unfold loadSh; cases (LTree.run o n st sz int).span with
    | none => dsimp only; exact congrArg Shd.many (hrun ..)
    | some _ => dsimp only; rw [memSh_ov_exactIn_eq_flat hpg hov hwf]; split; rfl; exact congrArg Shd.many (hrun ..)
  | node xs =>
    unfold loadSh
    have hsub : ∀ x : {s : LTree // s ∈ xs},
        (match x.val, x.property with | .leaf o n int, _ => loadSh.elemAt m id base line o n int | _, _ => loadSh m id base line x.val) =
        (match x.val, x.property with | .leaf o n int, _ => loadSh.elemAt (m.flatten ov) id base line o n int | _, _ => loadSh (m.flatten ov) id base line x.val) := by
      rintro ⟨s, hs⟩; have hsz_lt : sizeOf s < sizeOf (LTree.node xs) := by have := Array.sizeOf_lt_of_mem hs; simp only [LTree.node.sizeOf_spec]; omega
      cases s with
      | leaf o n int => exact helem o n int
      | run o n st sz int => exact memSh_ov_loadSh_eq_flat hpg hov hwf id base line _
      | node ys => exact memSh_ov_loadSh_eq_flat hpg hov hwf id base line _
    cases (LTree.node xs).span with
    | none => dsimp only; congr 1; congr 1; funext x; exact hsub x
    | some _ => dsimp only; rw [memSh_ov_exactIn_eq_flat hpg hov hwf]; split; rfl; congr 1; congr 1; funext x; exact hsub x
termination_by lt
decreasing_by
  all_goals
    have hsz_lt := Array.sizeOf_lt_of_mem hs
    simp only [LTree.node.sizeOf_spec] at hsz_lt ⊢
    omega

/-! ## Overlay-mode `MemSh` soundness theorems -/

/-- `MemSh.setRange` in overlay mode preserves `MemSh.Overlay`, leaves `m.st` untouched, and
updates bytes in `[lo, min hi m.st.size)` identically to flat mode. -/
theorem memSh_ov_setRange {m : MemSh} (hov : m.Overlay) (lo hi : Nat) (keep set : UInt8) :
    let m' := m.setRange lo hi keep set
    m'.Overlay ∧ m'.size = m.size ∧ m'.st = m.st ∧
    ∀ j, m'.byte j = if lo ≤ j ∧ j < min hi m.st.size then (m.byte j &&& keep) ||| set else m.byte j := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov; obtain ⟨hwf', hbyte', _⟩ := ovSetRange_spec hwf lo hi keep set
  unfold MemSh.setRange; simp only [hpg, hmov]
  exact ⟨⟨rfl, _, rfl, hwf'⟩, trivial, trivial, fun j => by simp only [MemSh.byte, hpg, hmov]; exact hbyte' j⟩

/-- `MemSh.store` in overlay mode preserves `MemSh.Overlay`, preserves `m.st`, and sets every
byte in `[off, min (off + n) m.st.size)` to `storeMask s`. -/
theorem memSh_ov_store_byte {m : MemSh} (hov : m.Overlay) (off n : Nat) (s : Sh) :
    let m' := m.store off n s
    m'.Overlay ∧ m'.size = m.size ∧ m'.st = m.st ∧
    ∀ j, m'.byte j = if off ≤ j ∧ j < min (off + n) m.st.size then storeMask s else m.byte j := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov; unfold MemSh.store; dsimp only
  have hsr := memSh_ov_setRange (m := { m with bads := {} }) ⟨hpg, ov, hmov, hwf⟩ off (off + n) 0 (storeMask s)
  exact ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j => by
    have hb := hsr.2.2.2 j
    change (({ m with bads := {} } : MemSh).setRange off (off + n) 0 (storeMask s)).byte j = _
    rw [hb]; simp only [MemSh.byte, hpg, hmov]; split <;> simp⟩

/-- When `MemSh.load` returns exact bits in overlay mode, every loaded byte is free of `fGen`
and `fApx`, and when no `fBad` byte is present every loaded byte is initialized and not stale. -/
theorem memSh_ov_load_bitsExact {m : MemSh} (hov : m.Overlay) {off n line : Nat} {int : Bool}
    (h : (m.load off n line int).bitsExact = true) :
    (∀ j, off ≤ j → j < off + n → (m.byte j &&& (fGen ||| fApx) == 0)) ∧
    (((m.scan off (off + n) 0xFF00).toUInt8 &&& fBad == 0) →
      ∀ j, off ≤ j → j < off + n → (m.byte j &&& fInit != 0) ∧ (m.byte j &&& fStale == 0)) := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov; rw [memSh_ov_load_eq_flat hpg hmov hwf] at h
  have hflat := memSh_load_bitsExact (memSh_flatten_flat hpg hwf) h
  obtain ⟨hlo, _⟩ := memSh_ov_scan_bytes_eq_flatten hpg hmov hwf off (off + n) 0xFF00
  have hb := memSh_ov_byte_eq_flatten hpg hmov hwf
  exact ⟨fun j h1 h2 => hb j ▸ hflat.1 j h1 h2, fun hnb j h1 h2 => hb j ▸ hflat.2 (by rwa [← hlo]) j h1 h2⟩

/-- Exact byte-wise characterization of `MemSh.exactIn` in overlay mode. -/
theorem memSh_ov_exactIn_iff {m : MemSh} (hov : m.Overlay) (off n : Nat) :
    m.exactIn off n = true ↔ ∀ j, off ≤ j → j < off + n →
      (m.byte j &&& fInit != 0) = true ∧ (m.byte j &&& (fGen ||| fApx ||| fBad ||| fStale) == 0) = true := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  rw [memSh_ov_exactIn_eq_flat hpg hmov hwf, memSh_exactIn_iff (memSh_flatten_flat hpg hwf)]
  simp only [memSh_ov_byte_eq_flatten hpg hmov hwf]

/-- Any load overlapping a tainted byte of `m.taint off n` in overlay mode has `bitsExact = false`. -/
theorem memSh_ov_taint_inexact {m : MemSh} (hov : m.Overlay) {off n lo len line : Nat} {int : Bool}
    (h : ∃ j, off ≤ j ∧ j < off + n ∧ j < m.size ∧ j < m.st.size ∧ lo ≤ j ∧ j < lo + len) :
    ((m.taint off n).load lo len line int).bitsExact = false := by
  obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  have hsr := memSh_ov_setRange (m := { m with bads := {} }) ⟨hpg, ov, hmov, hwf⟩ (min off m.size)
    (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx)
  cases hbe : ((m.taint off n).load lo len line int).bitsExact
  · rfl
  · unfold MemSh.taint at hbe; dsimp only at hbe
    let m1 := ({ m with bads := {} } : MemSh).setRange (min off m.size)
      (min off m.size + min n (m.size - min off m.size)) fBad (fInit ||| fGen ||| fApx)
    generalize (if m.anyIn (min off m.size) (min n (m.size - min off m.size)) fBad then
      m.bads.fold (fun h k b => h.insert k (if min off m.size ≤ k && k < min off m.size + min n (m.size - min off m.size) then { b with taint := true } else b)) {}
      else m.bads) = bads' at hbe
    have hga := beq_iff_eq.1 ((memSh_ov_load_bitsExact (m := { m1 with bads := bads' }) hsr.1 hbe).1 j h5 h6)
    change m1.byte j &&& (fGen ||| fApx) = 0 at hga; rw [hsr.2.2.2 j, ite_eq_left (by dsimp only; omega)] at hga
    have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 1) hga; simp [fGen, fApx, fInit, fBad] at this

private theorem memSh_load_eq_of_flat_eq {m1 m2 : MemSh} (hf1 : m1.Flat) (hf2 : m2.Flat)
    (hb : ∀ j, m1.byte j = m2.byte j) (hbads : m1.bads = m2.bads) (off n line : Nat) (int : Bool) :
    m1.load off n line int = m2.load off n line int := by
  have hsc := scan_bytes_eq_of_spec (scanBytes_spec m1.st off (off + n) 0xFF00 hf1.2.2)
    (scanBytes_spec m2.st off (off + n) 0xFF00 hf2.2.2) (fun j => by rw [← memSh_byte_flat hf1, ← memSh_byte_flat hf2]; exact hb j)
  unfold MemSh.load; rw [memSh_scan_flat hf1, memSh_scan_flat hf2]; simp only [hsc.1, hsc.2, hb, hbads]

/-- Loading back `n > 0` bytes stored with `s` in overlay mode inside `m.st.size` yields exact
bits only when `s` itself had exact bits. -/
theorem memSh_ov_store_load_bitsExact {m : MemSh} (hov : m.Overlay) {off n line : Nat} {int : Bool}
    {s : Sh} (hn : 0 < n) (hbound : off + n ≤ m.st.size)
    (h : ((m.store off n s).load off n line int).bitsExact = true) : s.bitsExact = true := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  obtain ⟨⟨hpg', ov', hmov', hwf'⟩, _, _, hsb⟩ := memSh_ov_store_byte ⟨hpg, ov, hmov, hwf⟩ off n s
  have hfl := memSh_flatten_flat hpg hwf; have hst_flat := memSh_store_byte hfl off n s
  have hload_flat : ((m.flatten ov).store off n s).load off n line int = (m.store off n s).load off n line int := by
    rw [memSh_ov_load_eq_flat hpg' hmov' hwf']
    refine memSh_load_eq_of_flat_eq hst_flat.1 (memSh_flatten_flat hpg' hwf') (fun j => by
      rw [← memSh_ov_byte_eq_flatten hpg' hmov' hwf', hsb j, hst_flat.2.2.2 j,
        show (m.flatten ov).st.size = m.st.size from size_ovFlatten m.st ov, memSh_ov_byte_eq_flatten hpg hmov hwf]) ?_ off n line int
    unfold MemSh.store MemSh.flatten; dsimp only
    rw [(memSh_ov_scan_bytes_eq_flatten (m := { m with bads := {} }) hpg hmov hwf off (off + n) 0xFF00).1]; rfl
  rw [← hload_flat] at h
  exact memSh_store_load_bitsExact hfl hn (by dsimp only [MemSh.flatten]; rw [size_ovFlatten]; exact hbound) h

/-- `Monitor.leafFast` returns the exact same shadow as `MemSh.load` in overlay mode. -/
theorem memSh_ov_leafFast_eq_load {m : MemSh} (hov : m.Overlay) {off n line : Nat} {int : Bool}
    {shd : Shd} (h : leafFast m off n = some shd) : shd = .one (m.load off n line int) := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov
  rw [memSh_ov_leafFast_eq_flat hpg hmov hwf] at h; rw [memSh_ov_load_eq_flat hpg hmov hwf]
  exact leafFast_eq_load (memSh_flatten_flat hpg hwf) h

/-- If `Monitor.loadSh` returns exact bits in overlay mode across a layout tree `lt`, then every
leaf `(o, n, int)` of `lt` has exact bits under `MemSh.load`. -/
theorem memSh_ov_loadSh_bitsExact {m : MemSh} (hov : m.Overlay) {id base line : Nat} {lt : LTree}
    (h : (loadSh m id base line lt).allBitsExact = true) :
    ∀ o n int, lt.HasLeaf o n int → (m.load (base + o) n line int).bitsExact = true := by
  obtain ⟨hpg, ov, hmov, hwf⟩ := hov; rw [memSh_ov_loadSh_eq_flat hpg hmov hwf] at h
  intro o n int hl; rw [memSh_ov_load_eq_flat hpg hmov hwf]; exact loadSh_bitsExact (memSh_flatten_flat hpg hwf) h o n int hl

/-! ## Overlay materialization (`EvalDriver.commitPar` shadow merge) -/

/-- Exact range-by-range `copySlice` commit performed by `EvalDriver.commitPar`. -/
def materializeRange (ov : ShOverlay) (st : ByteArray) (r : Nat × Nat) : ByteArray :=
  let (lo, hi) := r; let hi := min hi st.size
  if lo < hi then
    (List.range' (lo / ovPage) ((hi - 1) / ovPage + 1 - lo / ovPage)).foldl (fun st p =>
      match ov.pages.get? p with
      | some pgData =>
        let pLo := p * ovPage; let segLo := max lo pLo; let segHi := min hi (pLo + pgData.size)
        if segLo < segHi then pgData.copySlice (segLo - pLo) st segLo (segHi - segLo) else st
      | none => st) st
  else st

/-- Apply `materializeRange` across all recorded ranges of `ov`. -/
def materializeOverlay (st : ByteArray) (ov : ShOverlay) : ByteArray := ov.ranges.foldl (materializeRange ov) st

private theorem materializeRange_spec {st0 : ByteArray} {ov : ShOverlay} (hwf : ov.WF st0)
    (st : ByteArray) (hsz : st.size = st0.size) (r : Nat × Nat) :
    let st' := materializeRange ov st r
    st'.size = st0.size ∧ ∀ j, byteAt st' j =
      if r.1 ≤ j ∧ j < min r.2 st0.size ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st0 ov j else byteAt st j := by
  rcases r with ⟨lo, hi0⟩; unfold materializeRange; dsimp only; rw [hsz]
  let hi := min hi0 st0.size
  by_cases hlt : lo < min hi0 st0.size
  · simp only [hlt, ↓reduceIte]
    let p0 := lo / ovPage; let p1 := (hi - 1) / ovPage
    have hp0_le : p0 * ovPage ≤ lo := Nat.div_mul_le_self lo ovPage
    have hp0_le_p1 : p0 ≤ p1 := Nat.div_le_div_right (by omega)
    have hp1_lt : hi - 1 < (p1 + 1) * ovPage := ovPage_span_lt
    let step : ByteArray → Nat → ByteArray := fun cur p =>
      match ov.pages.get? p with
      | some pgData =>
        let pLo := p * ovPage; let segLo := max lo pLo; let segHi := min hi (pLo + pgData.size)
        if segLo < segHi then pgData.copySlice (segLo - pLo) cur segLo (segHi - segLo) else cur
      | none => cur
    have hfold : ∀ (k : Nat), p0 + k ≤ p1 + 1 → let cur := (List.range' p0 k).foldl step st
        cur.size = st0.size ∧ ∀ j, byteAt cur j =
          if lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st0 ov j else byteAt st j := fun k => by
      induction k with
      | zero => exact fun _ => ⟨hsz, fun j => by simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]; rw [ite_eq_right (by omega)]⟩
      | succ k ih =>
        intro hk; rw [range'_succ_right, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hsz_p, hbyte_p⟩ := ih (by omega)
        have hkeep : ∀ j, (lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome → j < (p0 + k) * ovPage) →
            (if lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st0 ov j else byteAt st j) =
            (if lo ≤ j ∧ j < min hi ((p0 + k) * ovPage + ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st0 ov j else byteAt st j) :=
          fun j hl => by
            by_cases hprev : lo ≤ j ∧ j < min hi ((p0 + k) * ovPage) ∧ (ov.pages.get? (j / ovPage)).isSome
            · rw [ite_eq_left hprev, ite_eq_left ⟨hprev.1, by omega, hprev.2.2⟩]
            · rw [ite_eq_right hprev, ite_eq_right fun hn => hprev ⟨hn.1, by have := hl hn; omega, hn.2.2⟩]
        dsimp only [step]; cases hpg : ov.pages.get? (p0 + k) with
        | none =>
          exact ⟨hsz_p, fun j => by
            rw [hbyte_p j, ovPage_mul_succ]; apply hkeep; intro hn
            exact Classical.byContradiction fun hge => by rw [(ovPage_div_mod (by omega : (p0 + k) * ovPage ≤ j) (by omega)).1, hpg] at hn; cases hn.2.2⟩
        | some pgData =>
          obtain ⟨_, hpg_sz⟩ := hwf.2 (p0 + k) pgData hpg
          have : min hi ((p0 + k) * ovPage + pgData.size) = min hi ((p0 + k) * ovPage + ovPage) := by dsimp only [hi] at *; omega
          by_cases hseg : max lo ((p0 + k) * ovPage) < min hi ((p0 + k) * ovPage + pgData.size)
          · simp only [hseg, ↓reduceIte]
            have hcs := fun j => byteAt_copySlice pgData (max lo ((p0 + k) * ovPage) - (p0 + k) * ovPage)
              ((List.range' p0 k).foldl step st) (max lo ((p0 + k) * ovPage))
              (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage)) j
              (by rw [hsz_p]; dsimp only [hi] at *; omega) (by omega)
            dsimp only [step] at hcs hsz_p hbyte_p
            refine ⟨by change (pgData.copySlice _ _ _ _ false).size = st0.size; rw [(hcs 0).1, hsz_p]; dsimp only [hi] at *; omega, fun j => ?_⟩
            change byteAt (pgData.copySlice _ _ _ _ false) j = _
            rw [(hcs j).2, hbyte_p j, ovPage_mul_succ,
              show max lo ((p0 + k) * ovPage) + (min hi ((p0 + k) * ovPage + pgData.size) - max lo ((p0 + k) * ovPage)) =
                min hi ((p0 + k) * ovPage + pgData.size) by omega]
            by_cases hin : max lo ((p0 + k) * ovPage) ≤ j ∧ j < min hi ((p0 + k) * ovPage + pgData.size)
            · obtain ⟨hd, hm⟩ := ovPage_div_mod (by omega : (p0 + k) * ovPage ≤ j) (by omega)
              rw [ite_eq_left hin, ite_eq_left (by rw [hd, hpg]; exact ⟨by omega, by omega, rfl⟩)]
              unfold ovByte; rw [hd, hpg, hm]; exact congrArg (byteAt pgData) (by have := Nat.le_max_right lo ((p0 + k) * ovPage); omega)
            · simp only [hin, ↓reduceIte]; exact hkeep j fun _ => by omega
          · simp only [hseg, ↓reduceIte]
            exact ⟨hsz_p, fun j => by rw [hbyte_p j, ovPage_mul_succ]; exact hkeep j fun _ => by omega⟩
    simpa only [show min hi ((p0 + (p1 + 1 - p0)) * ovPage) = hi by rw [show p0 + (p1 + 1 - p0) = p1 + 1 by omega]; omega] using hfold (p1 + 1 - p0) (by omega)
  · simp only [hlt, ↓reduceIte]; exact ⟨hsz, fun j => by rw [ite_eq_right (by omega)]⟩

/-- **Soundness of `EvalDriver.commitPar`'s shadow overlay merge.** -/
theorem materializeOverlay_spec {st : ByteArray} {ov : ShOverlay} (hwf : ov.WF st) (hcov : ov.RangesCover st) :
    (materializeOverlay st ov).size = st.size ∧ ∀ j, byteAt (materializeOverlay st ov) j = ovByte st ov j := by
  unfold materializeOverlay; rw [← Array.foldl_toList]
  have hinv : ∀ (rs : List (Nat × Nat)) (cur : ByteArray), cur.size = st.size →
      (rs.foldl (materializeRange ov) cur).size = st.size ∧ ∀ j, byteAt (rs.foldl (materializeRange ov) cur) j =
        if (∃ r ∈ rs, r.1 ≤ j ∧ j < min r.2 st.size) ∧ (ov.pages.get? (j / ovPage)).isSome then ovByte st ov j else byteAt cur j := fun rs => by
    induction rs with
    | nil => exact fun _ hsz => ⟨hsz, fun _ => by simp⟩
    | cons r0 rest ih =>
      intro cur hsz; obtain ⟨hsz1, hb1⟩ := materializeRange_spec hwf cur hsz r0
      obtain ⟨hsz2, hb2⟩ := ih _ hsz1; refine ⟨hsz2, fun j => ?_⟩; rw [List.foldl_cons, hb2 j, hb1 j]
      by_cases hrest : (∃ r ∈ rest, r.1 ≤ j ∧ j < min r.2 st.size) ∧ (ov.pages.get? (j / ovPage)).isSome
      · rw [ite_eq_left hrest, ite_eq_left ⟨let ⟨r, hr, h⟩ := hrest.1; ⟨r, List.mem_cons_of_mem _ hr, h⟩, hrest.2⟩]
      · rw [ite_eq_right hrest]; by_cases hr0 : r0.1 ≤ j ∧ j < min r0.2 st.size ∧ (ov.pages.get? (j / ovPage)).isSome
        · rw [ite_eq_left hr0, ite_eq_left ⟨⟨r0, List.mem_cons_self, hr0.1, hr0.2.1⟩, hr0.2.2⟩]
        · rw [ite_eq_right hr0, ite_eq_right fun ⟨⟨r, hm, h1, h2⟩, hp⟩ => (List.mem_cons.1 hm).elim (fun e => hr0 (e ▸ ⟨h1, h2, hp⟩)) (fun hm => hrest ⟨⟨r, hm, h1, h2⟩, hp⟩)]
  obtain ⟨hsz, hbytes⟩ := hinv ov.ranges.toList st rfl
  refine ⟨hsz, fun j => ?_⟩; rw [hbytes j]
  by_cases hcond : (∃ r ∈ ov.ranges.toList, r.1 ≤ j ∧ j < min r.2 st.size) ∧ (ov.pages.get? (j / ovPage)).isSome
  · rw [ite_eq_left hcond]
  · rw [ite_eq_right hcond]; by_cases heq : ovByte st ov j = byteAt st j; exact heq.symm
    have hjlt : j < st.size := Classical.byContradiction fun hge =>
      heq ((ovByte_past_size hwf (by omega)).trans (by rw [byteAt_eq]; simp [hge]))
    have hpage : (ov.pages.get? (j / ovPage)).isSome = true := by
      cases hp : ov.pages.get? (j / ovPage) with | none => exact absurd (by unfold ovByte; rw [hp]) heq | some _ => rfl
    obtain ⟨r, hr, hr1, hr2⟩ := hcov j heq
    exact absurd ⟨⟨r, Array.mem_toList_iff.2 hr, hr1, by omega⟩, hpage⟩ hcond

/-! ## Parallel-TG access-set log mode (`r.hz.log = some entries`) -/

/-- Well-formedness of `Hz` in parallel-TG log mode. -/
def HzLogValid (hz : Hz) : Prop :=
  hz.log.isSome = true ∧ ∀ id sz, hz.track.get? id = some sz → sz < USize.size

/-- One log entry replayed into `Hz.masks`. -/
def replayHzStep (track : Std.HashMap Nat Nat) (masks : Std.HashMap (Nat × Nat) ByteArray)
    (e : Nat × Nat × Nat × Nat × UInt8) : Std.HashMap (Nat × Nat) ByteArray :=
  let (alloc, kind, off, n, bit) := e
  match track.get? alloc with
  | none => masks
  | some size =>
    let key := (alloc, kind); let m := (masks.get? key).getD (Shadow.fillBytes 0 size)
    (masks.erase key).insert key (Shadow.setBytes m off (off + n) 0xFF bit)

/-- Replay an entire parallel-TG access-set log onto `masks`. -/
def replayHzLog (track : Std.HashMap Nat Nat) (masks : Std.HashMap (Nat × Nat) ByteArray)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8)) : Std.HashMap (Nat × Nat) ByteArray :=
  entries.foldl (replayHzStep track) masks

theorem replayHzLog_push (track : Std.HashMap Nat Nat) (masks : Std.HashMap (Nat × Nat) ByteArray)
    (entries : Array (Nat × Nat × Nat × Nat × UInt8)) (e : Nat × Nat × Nat × Nat × UInt8) :
    replayHzLog track masks (entries.push e) = replayHzStep track (replayHzLog track masks entries) e := by
  unfold replayHzLog; rw [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.foldl_toList]

/-- Exact specification of `Run.hzRec` in log mode. -/
theorem hzRec_log_spec {r : Run} {entries : Array (Nat × Nat × Nat × Nat × UInt8)}
    (hlog : r.hz.log = some entries) (hv : HzLogValid r.hz) (l : Loc) (n : Nat) (write atomic taint : Bool) :
    let r' := r.hzRec l n write atomic taint
    r'.hz.track = r.hz.track ∧ r'.hz.masks = r.hz.masks ∧ HzLogValid r'.hz ∧
    ∃ entries', r'.hz.log = some entries' ∧ entries.toList <+: entries'.toList ∧
      entries' = match r.hz.track.get? l.alloc with
        | none => entries
        | some _ => if n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc) then entries
          else entries.push (l.alloc, (if atomic then 2 else if write then 1 else 0), l.off, n, (if taint then 2 else 1)) := by
  unfold Run.hzRec; cases r.hz.track.get? l.alloc with
  | none => exact ⟨rfl, rfl, hv, entries, hlog, List.prefix_refl _, rfl⟩
  | some _ =>
    dsimp only; by_cases hskip : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) = true
    · exact ⟨by simp [hskip], by simp [hskip], by simp [hskip, hv], entries, by simp [hskip, hlog], List.prefix_refl _, by simp [hskip]⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hlog]
      exact ⟨trivial, trivial, ⟨rfl, hv.2⟩, _, rfl, by rw [Array.toList_push]; exact List.prefix_append _ _, rfl⟩

/-- **Step-by-step equivalence of log mode and direct mask mode.** -/
theorem hzRec_log_replay_equiv {rLog rDir : Run} {entries : Array (Nat × Nat × Nat × Nat × UInt8)}
    {masks0 : Std.HashMap (Nat × Nat) ByteArray}
    (hlog : rLog.hz.log = some entries) (hdir : rDir.hz.log = none)
    (htrk : rLog.hz.track = rDir.hz.track) (hvh : rLog.viewHolders = rDir.viewHolders)
    (hsim : rDir.hz.masks = replayHzLog rLog.hz.track masks0 entries)
    (l : Loc) (n : Nat) (write atomic taint : Bool) :
    ∃ entries', (rLog.hzRec l n write atomic taint).hz.log = some entries' ∧
      (rDir.hzRec l n write atomic taint).hz.masks = replayHzLog rLog.hz.track masks0 entries' := by
  unfold Run.hzRec; rw [← htrk, ← hvh]; cases hget : rLog.hz.track.get? l.alloc with
  | none => exact ⟨entries, hlog, hsim⟩
  | some _ =>
    dsimp only; by_cases hskip : (n == 0 || (l.space == 2 && rLog.viewHolders.contains l.alloc)) = true
    · simp [hskip, hlog, hsim]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hlog, hdir]
      exact ⟨_, rfl, by rw [replayHzLog_push]; unfold replayHzStep; dsimp only; rw [hget, ← hsim]⟩

private theorem u8_or_two_and_one (a b : UInt8) (hb : b &&& 1 = 0) : (a ||| b) &&& 1 = a &&& 1 := by
  have := fun i => congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hb
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_ofNat, BitVec.getLsbD_and, BitVec.getLsbD_ofNat] at this; sem_u8_ext

private theorem u8_and_mono {a b c : UInt8} (hab : a &&& b = a) (hac : a &&& c = c) : b &&& c = c := by
  have := fun i => congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hab
  have := fun i => congrArg (fun x : UInt8 => x.toBitVec.getLsbD i) hac
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and] at *; sem_u8_ext

private theorem replayHzStep_spec {hz : Hz} (hv : HzValid hz) (e : Nat × Nat × Nat × Nat × UInt8) :
    let hz' : Hz := { hz with masks := replayHzStep hz.track hz.masks e }
    HzValid hz' ∧ HzMono hz hz' ∧
    (∀ size, hz.track.get? e.1 = some size → ∀ j, e.2.2.1 ≤ j → j < min (e.2.2.1 + e.2.2.2.1) size →
      (hzByte hz' (e.1, e.2.1) j &&& e.2.2.2.2) = e.2.2.2.2) ∧
    (∀ k j, (k ≠ (e.1, e.2.1) ∨ j < e.2.2.1 ∨ e.2.2.1 + e.2.2.2.1 ≤ j ∨ e.2.2.2.2 &&& 1 = 0) →
      (hzByte hz' k j &&& 1) = (hzByte hz k j &&& 1)) := by
  rcases e with ⟨alloc, kind, off, n, bit⟩; dsimp only [replayHzStep]
  cases htrk : hz.track.get? alloc with
  | none => exact ⟨hv, HzMono.refl hv.1, (fun _ h => by cases h), (fun _ _ _ => rfl)⟩
  | some size =>
    have hsz_us := hv.2.1 alloc size htrk; let key := (alloc, kind)
    let m0 := (hz.masks.get? key).getD (Shadow.fillBytes 0 size)
    let m' := Shadow.setBytes m0 off (off + n) 0xFF bit
    let hz' : Hz := { hz with masks := (hz.masks.erase key).insert key m' }
    have hm0_sz : m0.size = size := by
      dsimp only [m0]; cases hg : hz.masks.get? key with | none => exact size_fillBytes 0 size | some m => exact hv.2.2.2 alloc kind size m htrk hg
    have hm0_us : m0.size < USize.size := hm0_sz ▸ hsz_us
    have hm0_byte : ∀ j, byteAt m0 j = hzByte hz key j := fun j => by
      dsimp only [m0, hzByte]; cases hz.masks.get? key with | none => simp [byteAt_fillBytes] | some _ => rfl
    have hmap := hashMap_erase_insert_get? hz.masks key m'
    have hvalid' : HzValid hz' := ⟨hv.1, hv.2.1,
      fun k m hk => by
        rw [hmap k] at hk; by_cases e : key = k
        · subst e; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk; subst hk
          rw [size_setBytes m0 off (off + n) 0xFF bit hm0_us]; exact hm0_us
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte] at hk; exact hv.2.2.1 k m hk,
      fun id kd sz m hid hk => by
        rw [hmap (id, kd)] at hk; by_cases e : key = (id, kd)
        · simp only [e, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk; subst hk
          obtain rfl : alloc = id := congrArg Prod.fst e; rw [htrk] at hid
          rw [size_setBytes m0 off (off + n) 0xFF bit hm0_us, hm0_sz, Option.some.inj hid]
        · simp only [beq_false_of_ne e, Bool.false_eq_true, ↓reduceIte] at hk; exact hv.2.2.2 id kd sz m hid hk⟩
    have hbyte_key : ∀ j, hzByte hz' key j = if off ≤ j ∧ j < min (off + n) size then hzByte hz key j ||| bit else hzByte hz key j := fun j => by
      unfold hzByte; dsimp only [hz']; simp only [hmap key, beq_self_eq_true, ↓reduceIte]
      rw [byteAt_setBytes m0 off (off + n) 0xFF bit j hm0_us, hm0_sz, hm0_byte j]
      by_cases hr : off ≤ j ∧ j < min (off + n) size <;> simp [hr, u8_and_ff, hzByte]
    have hbyte_ne : ∀ k, k ≠ key → ∀ j, hzByte hz' k j = hzByte hz k j := fun k hne j => by
      unfold hzByte; dsimp only [hz']; simp [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, beq_false_of_ne (Ne.symm hne)]
    refine ⟨hvalid', ⟨hv.1, hv.1, rfl, fun k j => ?_⟩, fun _ hs j h1 h2 => ?_, fun k j hc => ?_⟩
    · by_cases e : k = key
      · subst e; rw [hbyte_key j]; split; exact u8_and_or_self _ _; exact u8_and_self _
      · rw [hbyte_ne k e j]; exact u8_and_self _
    · obtain rfl := Option.some.inj hs; change (hzByte hz' key j &&& bit) = bit
      rw [hbyte_key j, ite_eq_left ⟨h1, h2⟩]; exact u8_or_and_right _ _
    · by_cases e : k = key
      · subst e; rw [hbyte_key j]; split; rcases hc with hne | hlt | hge | hb0; exact absurd rfl hne; omega; omega; exact u8_or_two_and_one _ _ hb0; rfl
      · rw [hbyte_ne k e j]

private theorem replayHzLog_valid_mono_list :
    ∀ (es : List (Nat × Nat × Nat × Nat × UInt8)) (h0 : Hz), HzValid h0 →
      let h' : Hz := { h0 with masks := es.foldl (replayHzStep h0.track) h0.masks }
      HzValid h' ∧ HzMono h0 h'
  | [], h0, hv0 => ⟨hv0, HzMono.refl hv0.1⟩
  | e :: rest, h0, hv0 =>
    let hs := replayHzStep_spec hv0 e
    let hr := replayHzLog_valid_mono_list rest { h0 with masks := replayHzStep h0.track h0.masks e } hs.1
    ⟨hr.1, hs.2.1.trans hr.2⟩

/-- Replaying any parallel-TG access-set log onto a `HzValid` state preserves `HzValid` and `HzMono`. -/
theorem replayHzLog_valid_mono {hz : Hz} (hv : HzValid hz) (entries : Array (Nat × Nat × Nat × Nat × UInt8)) :
    let hz' : Hz := { hz with masks := replayHzLog hz.track hz.masks entries }
    HzValid hz' ∧ HzMono hz hz' := by
  unfold replayHzLog; rw [← Array.foldl_toList]; exact replayHzLog_valid_mono_list entries.toList hz hv

/-- Every logged entry `(alloc, kind, off, n, bit)` with a tracked `alloc` sets `bit` across
`[off, min (off + n) size)` after `replayHzLog`. -/
theorem replayHzLog_sets {hz : Hz} (hv : HzValid hz) (entries : Array (Nat × Nat × Nat × Nat × UInt8))
    {alloc kind off n size : Nat} {bit : UInt8} (hmem : (alloc, kind, off, n, bit) ∈ entries)
    (htrk : hz.track.get? alloc = some size) {j : Nat} (hj1 : off ≤ j) (hj2 : j < min (off + n) size) :
    (hzByte { hz with masks := replayHzLog hz.track hz.masks entries } (alloc, kind) j &&& bit) = bit := by
  unfold replayHzLog; rw [← Array.foldl_toList]
  have aux : ∀ (es : List (Nat × Nat × Nat × Nat × UInt8)) (h0 : Hz), HzValid h0 → h0.track = hz.track →
      (alloc, kind, off, n, bit) ∈ es →
      (hzByte { h0 with masks := es.foldl (replayHzStep h0.track) h0.masks } (alloc, kind) j &&& bit) = bit := fun es => by
    induction es with
    | nil => exact fun _ _ _ hm => nomatch hm
    | cons e rest ih =>
      intro h0 hv0 ht0 hm; simp only [List.foldl_cons]; have hs := replayHzStep_spec hv0 e
      exact (List.mem_cons.1 hm).elim
        (fun he => by subst he; exact u8_and_mono ((replayHzLog_valid_mono_list rest _ hs.1).2.2.2.2 (alloc, kind) j) (hs.2.2.1 size (ht0.symm ▸ htrk) j hj1 hj2))
        (ih _ hs.1 ht0)
  exact aux entries.toList hz hv rfl (Array.mem_toList_iff.2 hmem)

/-- Replaying a log never sets exact bit `1` at `((alloc, kind), j)` unless some entry covering it carried bit `1`. -/
theorem replayHzLog_exact_bit {hz : Hz} (hv : HzValid hz) (entries : Array (Nat × Nat × Nat × Nat × UInt8))
    (k : Nat × Nat) (j : Nat)
    (hno : ∀ e ∈ entries, k ≠ (e.1, e.2.1) ∨ j < e.2.2.1 ∨ e.2.2.1 + e.2.2.2.1 ≤ j ∨ e.2.2.2.2 &&& 1 = 0) :
    (hzByte { hz with masks := replayHzLog hz.track hz.masks entries } k j &&& 1) = (hzByte hz k j &&& 1) := by
  unfold replayHzLog; rw [← Array.foldl_toList]
  have aux : ∀ (es : List (Nat × Nat × Nat × Nat × UInt8)) (h0 : Hz), HzValid h0 →
      (∀ e ∈ es, k ≠ (e.1, e.2.1) ∨ j < e.2.2.1 ∨ e.2.2.1 + e.2.2.2.1 ≤ j ∨ e.2.2.2.2 &&& 1 = 0) →
      (hzByte { h0 with masks := es.foldl (replayHzStep h0.track) h0.masks } k j &&& 1) = (hzByte h0 k j &&& 1) := fun es => by
    induction es with
    | nil => exact fun _ _ _ => rfl
    | cons e _ ih =>
      intro h0 hv0 hall; simp only [List.foldl_cons]; have hs := replayHzStep_spec hv0 e
      exact (ih _ hs.1 fun e' hm => hall e' (List.mem_cons_of_mem _ hm)).trans (hs.2.2.2 k j (hall e List.mem_cons_self))
  exact aux entries.toList hz hv fun e hm => hno e (Array.mem_toList_iff.1 hm)

private theorem addAll_hz_log_eq {r r' : Run} {fs : Array Fnd} {defer drop : Bool} (h : r.addAll fs defer drop = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold Run.addAll at h; simp only [Except.ok.injEq] at h; subst h
  have h1 : ∀ (u : Bool) (xs : Array Fnd), (if u then r else { r with hz := { r.hz with uses := r.hz.uses ++ xs } }).hz.masks = r.hz.masks ∧
      (if u then r else { r with hz := { r.hz with uses := r.hz.uses ++ xs } }).hz.track = r.hz.track ∧
      (if u then r else { r with hz := { r.hz with uses := r.hz.uses ++ xs } }).hz.log = r.hz.log := by intro u _; cases u <;> exact ⟨rfl, rfl, rfl⟩
  have hunb : ∀ (rx : Run) ln, (rx.unbenign ln).hz = rx.hz := fun rx ln => by
    unfold Run.unbenign; cases rx.found.get? ("race", ln) <;> dsimp only <;> first | rfl | (split <;> rfl)
  have hadd1 : ∀ (ra : Run) fa, (ra.add1 fa).hz = ra.hz := fun ra fa => by
    unfold Run.add1; dsimp only
    have ha : (if fa.kind == "race" && !(fa.race.any (·.benign)) then ra.unbenign fa.line else ra).hz = ra.hz := by split; exact hunb _ _; rfl
    generalize (if fa.kind == "race" && !(fa.race.any (·.benign)) then ra.unbenign fa.line else ra) = r2 at ha ⊢
    split; exact ha
    have hb : (if fa.kind == "oob-write" then { r2 with oobw := true } else r2).hz = ra.hz := by split <;> exact ha
    generalize (if fa.kind == "oob-write" then { r2 with oobw := true } else r2) = r3 at hb ⊢; split <;> exact hb
  have hadd : ∀ (ra : Run) fa, (ra.add fa).hz = ra.hz := fun _ _ => by unfold Run.add; repeat' (first | rfl | exact hadd1 _ _ | split)
  have htr : ∀ (ra : Run) fa, (ra.traced fa drop).hz = ra.hz := fun ra _ => by unfold Run.traced; cases ra.tr <;> dsimp only <;> first | rfl | (split <;> rfl)
  rw [← Array.foldl_toList]
  have aux : ∀ (l : List Fnd) (r0 : Run), r0.hz.masks = r.hz.masks ∧ r0.hz.track = r.hz.track ∧ r0.hz.log = r.hz.log →
      let rf := l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f } else (r.add f).traced f drop) r0
      rf.hz.masks = r.hz.masks ∧ rf.hz.track = r.hz.track ∧ rf.hz.log = r.hz.log := fun l => by
    induction l with
    | nil => exact fun _ h0 => h0
    | cons _ _ ih => exact fun _ h0 => by simp only [List.foldl_cons]; apply ih; split; exact h0; rw [htr, hadd]; exact h0
  exact aux _ _ (h1 _ _)

/-- **Soundness of `Run.access` in parallel-TG log mode.** -/
theorem access_hzLog {r r' : Run} {entries : Array (Nat × Nat × Nat × Nat × UInt8)}
    {j : Nat} {s s' : FT} {l : Loc} {n : Nat} {write atomic : Bool} {line : Nat} {m : Mem}
    (hlog : r.hz.log = some entries) (hv : HzLogValid r.hz) (h : r.access j s l n write atomic line m = .ok (r', s')) :
    r'.hz.log = (r.hzRec l n write atomic s.rtaint).hz.log ∧ r'.hz.track = r.hz.track ∧ r'.hz.masks = r.hz.masks ∧
    HzLogValid r'.hz ∧ ∃ entries', r'.hz.log = some entries' ∧ entries.toList <+: entries'.toList := by
  have hspec := hzRec_log_spec hlog hv l n write atomic s.rtaint
  unfold Run.access at h; generalize hr1_eq : r.hzRec l n write atomic s.rtaint = r1 at hspec h
  cases hq : s.quiet with
  | true =>
    simp only [hq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; obtain ⟨ht, hm, hv1, e', hl', hpre, _⟩ := hspec; exact ⟨rfl, ht, hm, hv1, e', hl', hpre⟩
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    have hr2_hz : (r1.pfRec { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line).hz = r1.hz := by
      generalize (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
        else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) = trk
      unfold Run.pfRec; cases r1.pf with | none => rfl | some _ => dsimp only; split <;> rfl
    generalize hr2_def : r1.pfRec { s with quiet := false, via := none } l n write atomic _ line = r2 at hr2_hz h
    suffices hf : r'.hz.masks = r1.hz.masks ∧ r'.hz.track = r1.hz.track ∧ r'.hz.log = r1.hz.log by
      obtain ⟨ht, hm, hv1, e', hl', hpre, _⟩ := hspec
      exact ⟨hf.2.2, hf.2.1.trans ht, hf.1.trans hm, ⟨by rw [hf.2.2, hl']; rfl, by rw [hf.2.1]; exact hv1.2⟩, e', hf.2.2.trans hl', hpre⟩
    cases hcond : (!r2.races || n == 0 || l.space > 3 ||
        !(if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
          else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) ||
        (l.space == 2 && r2.viewHolders.contains l.alloc)) with
    | true => simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; rw [hr2_hz]; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨rd, outs⟩, _, h⟩ := except_bind_eq_ok.1 h
      dsimp only at h; simp only [throw, throwThe, MonadExceptOf.throw] at h
      replace h := (except_ite_eq_ok_right.1 (except_ite_eq_ok_right.1 h).2).2
      rw [← Array.forIn_toList] at h; obtain ⟨⟨r3, rcy⟩, hfor, h⟩ := except_bind_eq_ok.1 h
      have h3 : r3.hz.masks = r1.hz.masks ∧ r3.hz.track = r1.hz.track ∧ r3.hz.log = r1.hz.log :=
        forIn_except_list_pres (fun st : Run × Option Nat => st.1.hz.masks = r1.hz.masks ∧ st.1.hz.track = r1.hz.track ∧ st.1.hz.log = r1.hz.log)
          _ (fun _ _ ⟨_, _⟩ ⟨hm1, ht1, hl1⟩ => by
            split
            · next s' hs =>
              split at hs <;> split at hs
              all_goals obtain ⟨_, hadd, hrem⟩ := except_bind_eq_ok.1 hs; have h3' := addAll_hz_log_eq hadd
              all_goals try split at hrem
              all_goals simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hrem; subst hrem
              all_goals exact ⟨h3'.1.trans hm1, h3'.2.1.trans ht1, h3'.2.2.trans hl1⟩
            · next s' hs =>
              split at hs <;> split at hs
              all_goals obtain ⟨_, _, hrem⟩ := except_bind_eq_ok.1 hs
              all_goals try split at hrem
              all_goals simp [pure, Except.pure] at hrem
            · trivial) ⟨by rw [hr2_hz], by rw [hr2_hz], by rw [hr2_hz]⟩ hfor
      dsimp only at h; cases rcy with
      | none => simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact h3
      | some _ =>
        cases hstg : s.g.stage <;> simp only [hstg] at h
        all_goals (try (by_cases hwa : (write || atomic) = true <;> simp only [hwa, ↓reduceIte] at h))
        all_goals (try (cases hwh : s.sh.regs.getD s.g.t.pending .exact <;> simp only [hwh] at h))
        all_goals (simp only [pure, Except.pure] at h; cases h; try exact h3)

end AIRLean.Sem.MemShadowOverlaySound
