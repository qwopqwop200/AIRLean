import AIRLean.Sem.RaceDet
import AIRLean.Model.BenignRaces

/-!
# Soundness of `Sem.RaceDet` (vector clocks, benign-race rules, and conflict detection)

This module proves soundness properties of the executable stage B race detector (`Sem/RaceDet.lean`)
and bridges its runtime benign-race checks (`sameValue`, `St.flushWW`, `Info.benign`, and the
per-byte snapshot merge in `recWord`) to the schedule-independence theorems in
`Model/BenignRaces.lean` (`final_unique_of_agree`, `flush_sound`, `pairwise_sound`):

* **Vector clocks & happens-before (`FrClks`, `Fr`, `VC`, `vcJoin`, `vcCovers`, `St.hbLevel`)**:
  - `vcCovers_join_iff`: `vcJoin` is the exact boolean disjunction of `vcCovers`.
  - `vcCovers_mono`: earlier epochs and smaller clocks remain covered.
  - `hbLevel_mono`, `syncFence_hb_mono`, `syncAtomic_hb_mono`, `barrier_hb_mono`: synchronization
    operations only grow vector clocks (never drop happens-before coverage).
  - `syncFence_local_no_cross_tg`: thread-scope (`scope = 0`) and threadgroup-scope (`scope = 1`)
    non-LLVM fences never modify cross-threadgroup clocks (`vc0`, `vc1`).
* **Benign-race bridge to `Model/BenignRaces.lean`**:
  - `sameValue_iff`: exact byte-wise characterization of `sameValue` over `Fin 4`.
  - `byte_mergeSnap`, `recMerge_eq_recNew`: the 4-byte merged snapshot in `recWord` preserves each
    previously-written byte's own value, matching `BenignRaces.recNew` byte-for-byte.
  - `flushWW_agree_implies_flushOK`, `flushWW_benign_sound`: when `St.flushWW`'s byte-wise
    agreement fold succeeds (`same = true`), all matching writers in the word slot satisfy
    `BenignRaces.FlushOK`, so under complete uncapped records (`!full`) every interleaving of the
    per-thread writes ends with the same 4-byte word (`BenignRaces.final_unique_of_agree`).
  - `pairwise_sameValue_sound`: pairwise `sameValue` checks against `recNew` records imply
    `BenignRaces.PairOK`, `AgreeLast`, and schedule-independent final word state.
* **Conflict classification & tier safety**:
  - `info_benign_not_full`, `info_benign_same_not_aread`: capped word tables and post-atomic-read
    same-value writes are never labelled benign.
  - `conflict_benign_not_definite`: a benign race output from `conflict` is never DEFINITE.
  - `conflict_definite_sound`: any DEFINITE conflict is untainted, non-benign, not same-value, not
    a test-and-set flag, unordered by `hbLevel`, and (within a threadgroup) in the same epoch and
    between distinct SIMD groups with untainted synchronization.
  - `recStep_detects_conflict`: `recStep` invokes `conflict` on every cross-thread overlapping
    non-both-atomic pair with at least one write.
-/

namespace AIRLean.Sem.RaceDetSound
open AIRLean.Sem.RaceDet
open AIRLean.BenignRaces

/-! ## Vector-clock primitives (`FrClks`, `Fr`, `VC`, `vcJoin`, `vcCovers`) -/

private theorem frClks_get?_insertMax (c : FrClks) (th clk t clk' : Nat) :
    ((c.insertMax th clk).get? t).any (· ≥ clk') =
      ((c.get? t).any (· ≥ clk') || (th == t && decide (clk ≥ clk'))) := by
  cases c with
  | empty =>
    simp only [FrClks.insertMax, FrClks.get?, Option.any_none, Bool.false_or]
    by_cases h : th = t
    · subst h; simp [Option.any]
    · simp [h, beq_false_of_ne h]
  | one u v =>
    unfold FrClks.insertMax
    by_cases hu : u = th
    · subst hu
      simp only [beq_self_eq_true, ↓reduceIte, FrClks.get?]
      by_cases ht : u = t
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte, Option.any_some, Bool.true_and, ge_iff_le]
        cases h1 : decide (clk' ≤ v) <;> cases h2 : decide (clk' ≤ clk) <;>
          simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_false,
            Bool.or_true, Bool.false_or, decide_eq_true_iff, decide_eq_false_iff_not] <;> omega
      · simp [beq_false_of_ne ht]
    · have hne : (u == th) = false := beq_false_of_ne hu
      simp only [hne, Bool.false_eq_true, ↓reduceIte, FrClks.get?,
        Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_empty]
      by_cases hth : th = t
      · subst hth
        simp only [beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, Option.any_some,
          Option.any_none, Bool.false_or, Bool.true_and]
      · have hth' : (th == t) = false := beq_false_of_ne hth
        simp only [hth', Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.or_false]
  | many m =>
    unfold FrClks.insertMax
    by_cases hlt : ((m.get? th).all (· < clk)) = true
    · simp only [hlt, ↓reduceIte, FrClks.get?]
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      by_cases ht : th = t
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Option.any_some]
        cases hget : m[th]? with
        | none => simp
        | some v =>
          rw [Std.HashMap.get?_eq_getElem?, hget] at hlt
          simp only [Option.all_some, decide_eq_true_eq] at hlt
          simp only [Option.any_some, ge_iff_le]
          cases h1 : decide (clk' ≤ clk) <;> cases h2 : decide (clk' ≤ v) <;>
            simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_true,
              Bool.false_or] <;> omega
      · rw [beq_false_of_ne ht]; simp
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte, FrClks.get?]
      by_cases ht : th = t
      · subst ht
        simp only [beq_self_eq_true, Bool.true_and]
        cases hget : m.get? th with
        | none => rw [hget] at hlt; simp at hlt
        | some v =>
          rw [hget] at hlt
          simp only [Option.all_some, decide_eq_true_eq] at hlt
          simp only [Option.any_some, ge_iff_le]
          cases h1 : decide (clk' ≤ v) <;> cases h2 : decide (clk' ≤ clk) <;>
            simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_true,
              Bool.true_or, Bool.false_or, Bool.or_false] <;> omega
      · simp [beq_false_of_ne ht]

private theorem hashMap_fold_frClks (m1 m2 : Std.HashMap Nat Nat) (t clk : Nat) :
    ((m2.fold (fun d u c => if (d.get? u).all (· < c) then d.insert u c else d) m1).get? t).any (· ≥ clk) =
      ((m1.get? t).any (· ≥ clk) || (m2.get? t).any (· ≥ clk)) := by
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hfold : ∀ (l : List (Nat × Nat)) (acc : Std.HashMap Nat Nat),
      ((l.foldl (fun d kv => if (d.get? kv.1).all (· < kv.2) then d.insert kv.1 kv.2 else d) acc).get? t).any (· ≥ clk) =
        ((acc.get? t).any (· ≥ clk) || l.any (fun kv => kv.1 == t && decide (kv.2 ≥ clk))) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons kv rest ih =>
      intro acc
      obtain ⟨u, c⟩ := kv
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      have hstep := frClks_get?_insertMax (.many acc) u c t clk
      simp only [FrClks.insertMax, FrClks.get?] at hstep
      have hstep' : (((if (acc.get? u).all (· < c) then acc.insert u c else acc).get? t).any (· ≥ clk)) =
          ((acc.get? t).any (· ≥ clk) || (u == t && decide (c ≥ clk))) := by
        by_cases hc : ((acc.get? u).all (· < c)) = true
        · simp only [hc, ↓reduceIte, FrClks.get?] at hstep ⊢; exact hstep
        · simp only [hc, ↓reduceIte, FrClks.get?] at hstep ⊢; exact hstep
      rw [hstep', Bool.or_assoc]
  rw [hfold]
  congr 1
  cases hget : m2.get? t with
  | none =>
    simp only [Option.any_none]
    apply Bool.eq_false_iff.2
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨⟨u, c⟩, hmem, hc⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hu : u = t := hc.1
    subst hu
    have hget' : m2.get? u = some c := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hmem
    rw [hget] at hget'; cases hget'
  | some v =>
    simp only [Option.any_some]
    cases hv : decide (v ≥ clk)
    · apply Bool.eq_false_iff.2
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨⟨u, c⟩, hmem, hc⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hu : u = t := hc.1
      subst hu
      have hget' : m2.get? u = some c := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hmem
      rw [hget] at hget'; injection hget' with hvc; subst hvc
      rw [hv] at hc; cases hc.2
    · rw [List.any_eq_true]
      have hmem : (t, v) ∈ m2.toList := by
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
        exact hget
      exact ⟨(t, v), hmem, by simp [hv]⟩

theorem frClks_join_any (a b : FrClks) (t clk : Nat) :
    ((a.join b).get? t).any (· ≥ clk) =
      ((a.get? t).any (· ≥ clk) || (b.get? t).any (· ≥ clk)) := by
  cases a with
  | empty => simp [FrClks.join, FrClks.get?]
  | one u v =>
    cases b with
    | empty => simp [FrClks.join, FrClks.get?]
    | one u2 v2 =>
      unfold FrClks.join
      rw [frClks_get?_insertMax]
      simp only [FrClks.get?]
      by_cases h : u2 = t
      · subst h; simp
      · simp [beq_false_of_ne h]
    | many m =>
      unfold FrClks.join
      rw [frClks_get?_insertMax]
      simp only [FrClks.get?, Bool.or_comm]
      congr 1
      by_cases h : u = t
      · subst h; simp
      · simp [beq_false_of_ne h]
  | many m1 =>
    cases b with
    | empty => simp [FrClks.join, FrClks.get?]
    | one u v =>
      unfold FrClks.join
      rw [frClks_get?_insertMax]
      simp only [FrClks.get?]
      by_cases h : u = t
      · subst h; simp
      · simp [beq_false_of_ne h]
    | many m2 =>
      unfold FrClks.join
      simp only [FrClks.get?]
      exact hashMap_fold_frClks m1 m2 t clk

/-- Frontier coverage predicate matching `vcCovers`. -/
def frCovers (f : Fr) (epoch th clk : Nat) : Bool :=
  epoch < f.epoch || (epoch == f.epoch && (f.clks.get? th).any (· ≥ clk))

theorem frCovers_join (g f : Fr) (ep th clk : Nat) :
    frCovers (g.join f) ep th clk = (frCovers g ep th clk || frCovers f ep th clk) := by
  unfold Fr.join frCovers
  by_cases he : g.epoch = f.epoch
  · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, frClks_join_any]
    cases decide (ep < f.epoch) <;> cases (ep == f.epoch) <;>
      cases (g.clks.get? th).any (· ≥ clk) <;> cases (f.clks.get? th).any (· ≥ clk) <;> rfl
  · have hne : (g.epoch != f.epoch) = true := bne_iff_ne.2 he
    simp only [hne, ↓reduceIte]
    by_cases hgt : f.epoch < g.epoch
    · have hgt' : g.epoch > f.epoch := hgt
      simp only [hgt', ↓reduceIte]
      cases hf : decide (ep < f.epoch)
      · cases hfe : (ep == f.epoch)
        · simp
        · simp only [beq_iff_eq] at hfe
          have hlt : ep < g.epoch := by omega
          simp [hlt]
      · simp only [decide_eq_true_eq] at hf
        have hlt : ep < g.epoch := by omega
        simp [hlt]
    · have hlt : g.epoch < f.epoch := by omega
      have hgt' : ¬ g.epoch > f.epoch := by omega
      simp only [hgt', ↓reduceIte]
      cases hg : decide (ep < g.epoch)
      · cases hge : (ep == g.epoch)
        · simp
        · simp only [beq_iff_eq] at hge
          have hlt' : ep < f.epoch := by omega
          simp [hlt']
      · simp only [decide_eq_true_eq] at hg
        have hlt' : ep < f.epoch := by omega
        simp [hlt']

theorem vcCovers_eq_frCovers (vc : VC) (tg ep th clk : Nat) :
    vcCovers vc tg ep th clk = match vc.get? tg with
      | some f => frCovers f ep th clk
      | none => false := rfl

private theorem hashMap_empty_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (he : m.isEmpty = true) (k : α) : m.get? k = none := by
  rw [Std.HashMap.get?_eq_getElem?]
  cases h : m[k]? with
  | none => rfl
  | some v =>
    have hmem : k ∈ m := Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [h])
    have hne : m.isEmpty = false := Std.HashMap.isEmpty_eq_false_iff_exists_mem.2 ⟨k, hmem⟩
    rw [he] at hne; cases hne

private theorem hashMap_fold_vcJoin (m1 m2 : Std.HashMap Nat Fr) (tg ep th clk : Nat) :
    (match (m2.fold (fun out k f => out.insert k (match out.get? k with
      | some g => g.join f | none => f)) m1).get? tg with
      | some f => frCovers f ep th clk | none => false) =
    ((match m1.get? tg with | some f => frCovers f ep th clk | none => false) ||
     (match m2.get? tg with | some f => frCovers f ep th clk | none => false)) := by
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hfold : ∀ (l : List (Nat × Fr)) (acc : Std.HashMap Nat Fr),
      (match (l.foldl (fun out kf => out.insert kf.1 (match out.get? kf.1 with
        | some g => g.join kf.2 | none => kf.2)) acc).get? tg with
        | some f => frCovers f ep th clk | none => false) =
      ((match acc.get? tg with | some f => frCovers f ep th clk | none => false) ||
       l.any (fun kf => kf.1 == tg && frCovers kf.2 ep th clk)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons kf rest ih =>
      intro acc
      obtain ⟨k, f⟩ := kf
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      have hstep :
          (match (acc.insert k (match acc.get? k with | some g => g.join f | none => f)).get? tg with
            | some f' => frCovers f' ep th clk | none => false) =
          ((match acc.get? tg with | some g => frCovers g ep th clk | none => false) ||
           (k == tg && frCovers f ep th clk)) := by
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases hk : k = tg
        · subst hk
          simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]
          cases hget : acc.get? k with
          | none => simp
          | some g => simp [frCovers_join]
        · simp [beq_false_of_ne hk, Std.HashMap.get?_eq_getElem?]
      rw [hstep, Bool.or_assoc]
  rw [hfold]
  congr 1
  cases hget : m2.get? tg with
  | none =>
    dsimp only
    apply Bool.eq_false_iff.2
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨⟨k, f⟩, hmem, hc⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hk : k = tg := hc.1
    subst hk
    have hget' : m2.get? k = some f := by
      rw [Std.HashMap.get?_eq_getElem?]
      exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hmem
    rw [hget] at hget'; cases hget'
  | some f =>
    dsimp only
    cases hf : frCovers f ep th clk
    · apply Bool.eq_false_iff.2
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨⟨k, f'⟩, hmem, hc⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hk : k = tg := hc.1
      subst hk
      have hget' : m2.get? k = some f' := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hmem
      rw [hget] at hget'; injection hget' with hff; subst hff
      rw [hf] at hc; cases hc.2
    · rw [List.any_eq_true]
      have hmem : (tg, f) ∈ m2.toList := by
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]
        exact hget
      exact ⟨(tg, f), hmem, by simp [hf]⟩

/-- Exact characterization of `vcJoin`: a joined vector clock covers `(tg, ep, th, clk)` iff at
least one of its operands does. -/
theorem vcCovers_join_iff (a b : VC) (tg ep th clk : Nat) :
    vcCovers (vcJoin a b) tg ep th clk = (vcCovers a tg ep th clk || vcCovers b tg ep th clk) := by
  rw [vcCovers_eq_frCovers, vcCovers_eq_frCovers, vcCovers_eq_frCovers]
  cases a with
  | empty => simp [vcJoin, VC.get?]
  | single k1 f1 =>
    cases b with
    | empty => simp [vcJoin, VC.get?]
    | single k2 f2 =>
      unfold vcJoin
      by_cases hk : k1 = k2
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, VC.get?]
        by_cases ht : k1 = tg
        · subst ht; simp [frCovers_join]
        · simp [beq_false_of_ne ht]
      · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, VC.get?,
          Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
          Std.HashMap.getElem?_empty]
        by_cases h2 : k2 = tg
        · subst h2
          simp [beq_false_of_ne hk]
        · by_cases h1 : k1 = tg
          · subst h1
            simp [beq_false_of_ne (Ne.symm hk)]
          · simp [beq_false_of_ne h1, beq_false_of_ne h2]
    | many m =>
      unfold vcJoin
      by_cases hm : m.isEmpty = true
      · simp only [hm, ↓reduceIte, VC.get?, hashMap_empty_get? m hm, Bool.or_false]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, VC.get?,
          Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases ht : k1 = tg
        · subst ht
          simp only [beq_self_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?]
          cases m[k1]? with
          | none => simp
          | some g => simp [frCovers_join]
        · simp [beq_false_of_ne ht, Std.HashMap.get?_eq_getElem?]
  | many m1 =>
    cases b with
    | empty => simp [vcJoin, VC.get?]
    | single k2 f2 =>
      unfold vcJoin
      by_cases hm : m1.isEmpty = true
      · simp only [hm, ↓reduceIte, VC.get?, hashMap_empty_get? m1 hm, Bool.false_or]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, VC.get?,
          Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases ht : k2 = tg
        · subst ht
          simp only [beq_self_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?]
          cases m1[k2]? with
          | none => simp
          | some g => simp [frCovers_join]
        · simp [beq_false_of_ne ht, Std.HashMap.get?_eq_getElem?]
    | many m2 =>
      unfold vcJoin
      by_cases hm2 : m2.isEmpty = true
      · simp only [hm2, ↓reduceIte, VC.get?, hashMap_empty_get? m2 hm2, Bool.or_false]
      · by_cases hm1 : m1.isEmpty = true
        · simp only [hm2, hm1, Bool.false_eq_true, ↓reduceIte, VC.get?,
            hashMap_empty_get? m1 hm1, Bool.false_or]
        · simp only [hm2, hm1, Bool.false_eq_true, ↓reduceIte, VC.get?]
          exact hashMap_fold_vcJoin m1 m2 tg ep th clk

theorem vcCovers_join_left {a : VC} (b : VC) {tg ep th clk : Nat}
    (h : vcCovers a tg ep th clk = true) : vcCovers (vcJoin a b) tg ep th clk = true := by
  rw [vcCovers_join_iff, h]; rfl

theorem vcCovers_join_right (a : VC) {b : VC} {tg ep th clk : Nat}
    (h : vcCovers b tg ep th clk = true) : vcCovers (vcJoin a b) tg ep th clk = true := by
  rw [vcCovers_join_iff, h]; simp

/-- Earlier epochs and smaller clocks remain covered by the same vector clock. -/
theorem vcCovers_mono {vc : VC} {tg ep1 ep2 th clk1 clk2 : Nat}
    (h : vcCovers vc tg ep2 th clk2 = true)
    (hle : ep1 < ep2 ∨ (ep1 = ep2 ∧ clk1 ≤ clk2)) :
    vcCovers vc tg ep1 th clk1 = true := by
  unfold vcCovers at h ⊢
  cases hget : vc.get? tg with
  | none => rw [hget] at h; cases h
  | some f =>
    rw [hget] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases hle with hlt | ⟨rfl, hclk⟩
    · rcases h with h1 | ⟨rfl, _⟩
      · exact .inl (by omega)
      · exact .inl hlt
    · rcases h with h1 | ⟨rfl, h2⟩
      · exact .inl h1
      · right; refine ⟨rfl, ?_⟩
        cases hg : f.clks.get? th with
        | none => simp [hg] at h2
        | some v =>
          simp only [hg, Option.any_some, decide_eq_true_eq, ge_iff_le] at h2 ⊢
          omega

/-! ## Happens-before monotonicity across synchronization operations -/

/-- Pointwise order on vector clocks: `a ≤ b` iff everything `a` covers is covered by `b`. -/
def VCLe (a b : VC) : Prop :=
  ∀ tg ep th clk, vcCovers a tg ep th clk = true → vcCovers b tg ep th clk = true

theorem VCLe.refl (a : VC) : VCLe a a := fun _ _ _ _ h => h

theorem VCLe.trans {a b c : VC} (h1 : VCLe a b) (h2 : VCLe b c) : VCLe a c :=
  fun tg ep th clk h => h2 tg ep th clk (h1 tg ep th clk h)

theorem VCLe.join_left (a b : VC) : VCLe a (vcJoin a b) :=
  fun _ _ _ _ h => vcCovers_join_left b h

theorem VCLe.join_right (a b : VC) : VCLe b (vcJoin a b) :=
  fun _ _ _ _ h => vcCovers_join_right a h

/-- Pointwise clock growth on a thread's `HB` clocks consulted by `St.hbLevel`. -/
def HBLe (h1 h2 : HB) : Prop :=
  VCLe h1.vc0 h2.vc0 ∧ VCLe h1.vc1 h2.vc1 ∧
  VCLe h1.tg3 h2.tg3 ∧ VCLe h1.tg1 h2.tg1 ∧ VCLe h1.tgW h2.tgW

theorem HBLe.refl (h : HB) : HBLe h h :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩

theorem HBLe.trans {a b c : HB} (h1 : HBLe a b) (h2 : HBLe b c) : HBLe a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

/-- Growing a thread's vector clocks only strengthens `hbLevel`: level 0 stays level 0, and
ordered (`isSome`) stays ordered. -/
theorem hbLevel_mono {S1 S2 : St} (htg : S2.tg = S1.tg) (space : Nat) (r : Rec) (th : Nat)
    (hle : HBLe (S1.hb.getD th {}) (S2.hb.getD th {})) :
    (S1.hbLevel space r th = some 0 → S2.hbLevel space r th = some 0) ∧
    ((S1.hbLevel space r th).isSome = true → (S2.hbLevel space r th).isSome = true) := by
  unfold St.hbLevel
  rw [htg]
  obtain ⟨hv0, hv1, ht3, ht1, htW⟩ := hle
  generalize S1.hb.getD th {} = h1 at hv0 hv1 ht3 ht1 htW ⊢
  generalize S2.hb.getD th {} = h2 at hv0 hv1 ht3 ht1 htW ⊢
  by_cases hsame : r.tg == S1.tg
  · simp only [hsame, ↓reduceIte]
    by_cases hs3 : space == 3
    · simp only [hs3, ↓reduceIte]
      constructor
      · intro h0
        split at h0
        · next hc => simp [ht3 _ _ _ _ hc]
        · split at h0 <;> cases h0
      · intro hs
        split at hs
        · next hc => simp [ht3 _ _ _ _ hc]
        · split at hs
          · next hc =>
            simp only [Bool.or_eq_true] at hc
            have hc2 : (vcCovers h2.tgW r.tg r.epoch r.th r.clk || vcCovers h2.vc1 r.tg r.epoch r.th r.clk) = true := by
              rcases hc with hc | hc
              · simp [htW _ _ _ _ hc]
              · simp [hv1 _ _ _ _ hc]
            split <;> simp [hc2]
          · cases hs
    · simp only [hs3, Bool.false_eq_true, ↓reduceIte]
      by_cases hs1 : space == 1
      · simp only [hs1, ↓reduceIte]
        constructor
        · intro h0
          split at h0
          · next hc =>
            simp only [Bool.or_eq_true] at hc
            have hc2 : (vcCovers h2.vc0 r.tg r.mep r.th r.clk || vcCovers h2.tg1 r.tg r.mep r.th r.clk) = true := by
              rcases hc with hc | hc
              · simp [hv0 _ _ _ _ hc]
              · simp [ht1 _ _ _ _ hc]
            simp [hc2]
          · split at h0 <;> cases h0
        · intro hs
          split at hs
          · next hc =>
            simp only [Bool.or_eq_true] at hc
            have hc2 : (vcCovers h2.vc0 r.tg r.mep r.th r.clk || vcCovers h2.tg1 r.tg r.mep r.th r.clk) = true := by
              rcases hc with hc | hc
              · simp [hv0 _ _ _ _ hc]
              · simp [ht1 _ _ _ _ hc]
            simp [hc2]
          · split at hs
            · next hc =>
              simp only [Bool.or_eq_true] at hc
              have hc2 : (vcCovers h2.vc1 r.tg r.epoch r.th r.clk || vcCovers h2.tgW r.tg r.epoch r.th r.clk) = true := by
                rcases hc with hc | hc
                · simp [hv1 _ _ _ _ hc]
                · simp [htW _ _ _ _ hc]
              split <;> simp [hc2]
            · cases hs
      · simp [hs1]
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h0
      split at h0
      · next hc => simp [hv0 _ _ _ _ hc]
      · split at h0 <;> cases h0
    · intro hs
      split at hs
      · next hc => simp [hv0 _ _ _ _ hc]
      · split at hs
        · next hc =>
          split <;> simp [hv1 _ _ _ _ hc]
        · cases hs

private theorem array_getD_setIfInBounds {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v d : α) :
    (a.setIfInBounds i v).getD j d = if i = j ∧ i < a.size then v else a.getD j d := by
  unfold Array.setIfInBounds Array.getD
  by_cases hi : i < a.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < a.size
    · simp only [hj, ↓reduceDIte]
      by_cases he : i = j
      · subst he; simp [Array.getElem_set_self, hi]
      · simp [he, Array.getElem_set]
    · have hne : i ≠ j := fun e => hj (e ▸ hi)
      simp [hj, hne]
  · simp [hi]

private theorem hble_ite {c : Bool} {h h1 h2 : HB} (h1' : HBLe h h1) (h2' : HBLe h h2) :
    HBLe h (if c then h1 else h2) := by
  cases c
  · exact h2'
  · exact h1'

private theorem hble_join_vc0 (h : HB) (v : VC) : HBLe h { h with vc0 := vcJoin h.vc0 v } :=
  ⟨.join_left _ _, .refl _, .refl _, .refl _, .refl _⟩
private theorem hble_join_vc1 (h : HB) (v : VC) : HBLe h { h with vc1 := vcJoin h.vc1 v } :=
  ⟨.refl _, .join_left _ _, .refl _, .refl _, .refl _⟩
private theorem hble_join_tg3 (h : HB) (v : VC) : HBLe h { h with tg3 := vcJoin h.tg3 v } :=
  ⟨.refl _, .refl _, .join_left _ _, .refl _, .refl _⟩
private theorem hble_join_tg1 (h : HB) (v : VC) : HBLe h { h with tg1 := vcJoin h.tg1 v } :=
  ⟨.refl _, .refl _, .refl _, .join_left _ _, .refl _⟩
private theorem hble_join_tgW (h : HB) (v : VC) : HBLe h { h with tgW := vcJoin h.tgW v } :=
  ⟨.refl _, .refl _, .refl _, .refl _, .join_left _ _⟩

private theorem hble_step {h h1 h2 : HB} (a : HBLe h h1) (b : HBLe h1 h2) : HBLe h h2 :=
  a.trans b

private theorem hble_fn_ite {c : Bool} {h : HB} {f : HB → HB} (hf : ∀ x, HBLe x (f x)) :
    HBLe h (if c then f h else h) := by
  cases c
  · exact .refl _
  · exact hf h

private theorem hble_compose {h : HB} {f g : HB → HB} (hf : ∀ x, HBLe x (f x)) (hg : ∀ x, HBLe x (g x)) :
    HBLe h (g (f h)) := (hf h).trans (hg (f h))

private theorem hble_of_eq {h1 h2 : HB}
    (h0 : h1.vc0 = h2.vc0 := by rfl) (h1' : h1.vc1 = h2.vc1 := by rfl)
    (h3 : h1.tg3 = h2.tg3 := by rfl) (h1t : h1.tg1 = h2.tg1 := by rfl)
    (hw : h1.tgW = h2.tgW := by rfl) : HBLe h1 h2 :=
  ⟨h0 ▸ .refl _, h1' ▸ .refl _, h3 ▸ .refl _, h1t ▸ .refl _, hw ▸ .refl _⟩

/-- `St.syncFence` monotonically grows every thread's vector clocks (and preserves `S.tg`). -/
theorem syncFence_hb_mono (S : St) (th : Nat) (sem : RaceDet.Sem) (j : Nat) :
    (S.syncFence th sem).tg = S.tg ∧
    HBLe (S.hb.getD j {}) ((S.syncFence th sem).hb.getD j {}) := by
  rcases sem with ⟨order, scope, flags, llvm⟩
  refine ⟨rfl, ?_⟩
  unfold St.syncFence
  dsimp only
  rw [array_getD_setIfInBounds]
  by_cases hc : th = j ∧ th < S.hb.size
  · rcases hc with ⟨rfl, hlt⟩
    simp only [hlt, and_self, ↓reduceIte]
    have hstep1 : ∀ x : HB, HBLe x (if ((scope == 1 || scope == 2 || scope == 3) && flags &&& 2 != 0 && !llvm) = true then
        let h := if (isAcq order && !x.tgP3.isEmpty) = true then { x with tg3 := vcJoin x.tg3 x.tgP3 } else x
        if isRel order = true then { h with tgF3 := vcJoin h.tg3 (S.own th 3) } else h else x) := fun x =>
      hble_ite (hble_step (hble_ite (hble_join_tg3 _ _) (.refl _)) (hble_ite hble_of_eq (.refl _))) (.refl _)
    have hstep2 : ∀ x : HB, HBLe x (if ((scope == 1 || scope == 2 || scope == 3) && flags &&& 1 != 0 && !llvm) = true then
        let h := if (isAcq order && !x.tgP1.isEmpty) = true then { x with tg1 := vcJoin x.tg1 x.tgP1 } else x
        if isRel order = true then { h with tgF1 := vcJoin h.tg1 (S.own th 0) } else h else x) := fun x =>
      hble_ite (hble_step (hble_ite (hble_join_tg1 _ _) (.refl _)) (hble_ite hble_of_eq (.refl _))) (.refl _)
    have hstep3 : ∀ x : HB, HBLe x (if (scope == 1 || scope == 2 || scope == 3 || llvm) = true then
        let h := if (isAcq order && !x.tgPW.isEmpty) = true then { x with tgW := vcJoin x.tgW x.tgPW } else x
        if isRel order = true then { h with tgFW := vcJoin h.tgW (S.own th 1) } else h else x) := fun x =>
      hble_ite (hble_step (hble_ite (hble_join_tgW _ _) (.refl _)) (hble_ite hble_of_eq (.refl _))) (.refl _)
    have hstep4 : ∀ x : HB, HBLe x (if (!(scope == 2 || scope == 3 || llvm)) = true then x else
        let h := if ((scope == 2 || scope == 3) && flags &&& 1 != 0 && !llvm) = true then
          let h := if (isAcq order && !x.pacq0.isEmpty) = true then { x with vc0 := vcJoin x.vc0 x.pacq0 } else x
          if isRel order = true then { h with fvc0 := vcJoin h.vc0 (S.own th 0) } else h else x
        let h := if (isAcq order && !h.pacq1.isEmpty) = true then { h with vc1 := vcJoin h.vc1 h.pacq1 } else h
        if isRel order = true then { h with fvc1 := vcJoin h.vc1 (S.own th 1) } else h) := fun x =>
      hble_ite (.refl _)
        (hble_step
          (hble_ite (hble_step (hble_ite (hble_join_vc0 _ _) (.refl _)) (hble_ite hble_of_eq (.refl _))) (.refl _))
          (hble_step (hble_ite (hble_join_vc1 _ _) (.refl _)) (hble_ite hble_of_eq (.refl _))))
    have hstep5 : ∀ x : HB, HBLe x (if (isRel order && (scope == 1 || scope == 2 || scope == 3 || llvm)) = true then
        { x with clk := x.clk + 1 } else x) := fun _ => hble_ite hble_of_eq (.refl _)
    exact ((((hstep1 _).trans (hstep2 _)).trans (hstep3 _)).trans (hstep4 _)).trans (hstep5 _)
  · simp only [hc, ↓reduceIte]
    exact .refl _

/-- Thread-scope (`scope = 0`) and threadgroup-scope (`scope = 1`) non-LLVM fences never alter
cross-threadgroup clocks `vc0` or `vc1`, and therefore never change cross-threadgroup `hbLevel`. -/
theorem syncFence_local_no_cross_tg (S : St) (th : Nat) (order scope flags : Nat)
    (hlocal : scope = 0 ∨ scope = 1) (r : Rec) (hne : r.tg ≠ S.tg) (space j : Nat) :
    (S.syncFence th (order, scope, flags, false)).hbLevel space r j = S.hbLevel space r j := by
  have hvc : ((S.syncFence th (order, scope, flags, false)).hb.getD j {}).vc0 = (S.hb.getD j {}).vc0 ∧
      ((S.syncFence th (order, scope, flags, false)).hb.getD j {}).vc1 = (S.hb.getD j {}).vc1 := by
    unfold St.syncFence
    dsimp only
    rw [array_getD_setIfInBounds]
    by_cases hc : th = j ∧ th < S.hb.size
    · rcases hc with ⟨rfl, hlt⟩
      simp only [hlt, and_self, ↓reduceIte]
      have hnot : (!(scope == 2 || scope == 3 || false)) = true := by
        rcases hlocal with rfl | rfl <;> rfl
      have hkeep : ∀ (c : Bool) (h0 a b : HB),
          (a.vc0 = h0.vc0 ∧ a.vc1 = h0.vc1) →
          (b.vc0 = h0.vc0 ∧ b.vc1 = h0.vc1) →
          (if c then a else b).vc0 = h0.vc0 ∧ (if c then a else b).vc1 = h0.vc1 := by
        intro c h0 a b ha hb; cases c <;> assumption
      let h0 := S.hb.getD th {}
      have s1 : ∀ x : HB, x.vc0 = h0.vc0 ∧ x.vc1 = h0.vc1 →
          (let h := if ((scope == 1 || scope == 2 || scope == 3) && flags &&& 2 != 0 && !false) = true then
              let h := if (isAcq order && !x.tgP3.isEmpty) = true then { x with tg3 := vcJoin x.tg3 x.tgP3 } else x
              if isRel order = true then { h with tgF3 := vcJoin h.tg3 (S.own th 3) } else h
            else x
           h.vc0 = h0.vc0 ∧ h.vc1 = h0.vc1) := fun x hx =>
        hkeep _ h0 _ _ (hkeep _ h0 _ _ (hkeep _ h0 _ _ hx hx) (hkeep _ h0 _ _ hx hx)) hx
      have s2 : ∀ x : HB, x.vc0 = h0.vc0 ∧ x.vc1 = h0.vc1 →
          (let h := if ((scope == 1 || scope == 2 || scope == 3) && flags &&& 1 != 0 && !false) = true then
              let h := if (isAcq order && !x.tgP1.isEmpty) = true then { x with tg1 := vcJoin x.tg1 x.tgP1 } else x
              if isRel order = true then { h with tgF1 := vcJoin h.tg1 (S.own th 0) } else h
            else x
           h.vc0 = h0.vc0 ∧ h.vc1 = h0.vc1) := fun x hx =>
        hkeep _ h0 _ _ (hkeep _ h0 _ _ (hkeep _ h0 _ _ hx hx) (hkeep _ h0 _ _ hx hx)) hx
      have s3 : ∀ x : HB, x.vc0 = h0.vc0 ∧ x.vc1 = h0.vc1 →
          (let h := if (scope == 1 || scope == 2 || scope == 3 || false) = true then
              let h := if (isAcq order && !x.tgPW.isEmpty) = true then { x with tgW := vcJoin x.tgW x.tgPW } else x
              if isRel order = true then { h with tgFW := vcJoin h.tgW (S.own th 1) } else h
            else x
           h.vc0 = h0.vc0 ∧ h.vc1 = h0.vc1) := fun x hx =>
        hkeep _ h0 _ _ (hkeep _ h0 _ _ (hkeep _ h0 _ _ hx hx) (hkeep _ h0 _ _ hx hx)) hx
      have hs3 := s3 _ (s2 _ (s1 h0 ⟨rfl, rfl⟩))
      simp only [hnot, ↓reduceIte]
      exact hkeep _ h0 _ _ hs3 hs3
    · simp only [hc, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  unfold St.hbLevel
  have htg : (S.syncFence th (order, scope, flags, false)).tg = S.tg := rfl
  rw [htg, beq_false_of_ne hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hvc.1, hvc.2]

private def syncAtomicAcqStep (order scope flags : Nat) (llvm : Bool) (ak : AKind)
    (ent? : Option (VC × VC × Option Nat)) (tgEnt? : Option (VC × VC × VC)) (h0 : HB) : HB :=
  let devScope := (scope == 2 || scope == 3) && !llvm
  let strong := devScope && flags &&& 1 != 0
  let tgScope := scope == 1 || scope == 2 || scope == 3
  let tgAir := tgScope && !llvm
  let tgStrong3 := tgAir && flags &&& 2 != 0
  let tgStrong1 := tgAir && flags &&& 1 != 0
  let acq := isAcq order
  Id.run do
    let mut h := h0
    if ak != .store then
      if let some (l0, l1, _) := ent? then
        if !l0.isEmpty then
          if acq && strong then h := { h with vc0 := vcJoin h.vc0 l0 }
          else if devScope then h := { h with pacq0 := vcJoin h.pacq0 l0 }
        if !l1.isEmpty then
          if acq then h := { h with vc1 := vcJoin h.vc1 l1 }
          else h := { h with pacq1 := vcJoin h.pacq1 l1 }
      if let some (lt3, lt1, ltw) := tgEnt? then
        if !lt3.isEmpty then
          if acq && tgStrong3 then h := { h with tg3 := vcJoin h.tg3 lt3 }
          else if tgAir then h := { h with tgP3 := vcJoin h.tgP3 lt3 }
        if !lt1.isEmpty then
          if acq && tgStrong1 then h := { h with tg1 := vcJoin h.tg1 lt1 }
          else if tgAir then h := { h with tgP1 := vcJoin h.tgP1 lt1 }
        if !ltw.isEmpty then
          if acq && (tgScope || llvm) then h := { h with tgW := vcJoin h.tgW ltw }
          else if tgScope || llvm then h := { h with tgPW := vcJoin h.tgPW ltw }
    return h

private theorem hble_pacq0 (h : HB) (v : VC) : HBLe h { h with pacq0 := v } :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩
private theorem hble_pacq1 (h : HB) (v : VC) : HBLe h { h with pacq1 := v } :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩
private theorem hble_tgP3 (h : HB) (v : VC) : HBLe h { h with tgP3 := v } :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩
private theorem hble_tgP1 (h : HB) (v : VC) : HBLe h { h with tgP1 := v } :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩
private theorem hble_tgPW (h : HB) (v : VC) : HBLe h { h with tgPW := v } :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩

private theorem syncAtomicAcqStep_mono (order scope flags : Nat) (llvm : Bool) (ak : AKind)
    (ent? : Option (VC × VC × Option Nat)) (tgEnt? : Option (VC × VC × VC)) (h0 : HB) :
    HBLe h0 (syncAtomicAcqStep order scope flags llvm ak ent? tgEnt? h0) := by
  unfold syncAtomicAcqStep
  have hs_l0 : ∀ (l0 : VC) (x : HB) (k : HB → HB), (∀ y, HBLe y (k y)) →
      HBLe x (if (!l0.isEmpty) = true then
        if (isAcq order && ((scope == 2 || scope == 3) && !llvm && flags &&& 1 != 0)) = true then
          k { x with vc0 := vcJoin x.vc0 l0 }
        else if ((scope == 2 || scope == 3) && !llvm) = true then k { x with pacq0 := vcJoin x.pacq0 l0 }
        else k x else k x) := fun l0 x k hk =>
    hble_ite (hble_ite ((hble_join_vc0 _ _).trans (hk _))
      (hble_ite ((hble_pacq0 _ _).trans (hk _)) (hk _))) (hk _)
  have hs_l1 : ∀ (l1 : VC) (x : HB) (k : HB → HB), (∀ y, HBLe y (k y)) →
      HBLe x (if (!l1.isEmpty) = true then
        if isAcq order = true then k { x with vc1 := vcJoin x.vc1 l1 }
        else k { x with pacq1 := vcJoin x.pacq1 l1 } else k x) := fun l1 x k hk =>
    hble_ite (hble_ite ((hble_join_vc1 _ _).trans (hk _)) ((hble_pacq1 _ _).trans (hk _))) (hk _)
  have hs_t3 : ∀ (lt3 : VC) (x : HB) (k : HB → HB), (∀ y, HBLe y (k y)) →
      HBLe x (if (!lt3.isEmpty) = true then
        if (isAcq order && ((scope == 1 || scope == 2 || scope == 3) && !llvm && flags &&& 2 != 0)) = true then
          k { x with tg3 := vcJoin x.tg3 lt3 }
        else if ((scope == 1 || scope == 2 || scope == 3) && !llvm) = true then k { x with tgP3 := vcJoin x.tgP3 lt3 }
        else k x else k x) := fun lt3 x k hk =>
    hble_ite (hble_ite ((hble_join_tg3 _ _).trans (hk _))
      (hble_ite ((hble_tgP3 _ _).trans (hk _)) (hk _))) (hk _)
  have hs_t1 : ∀ (lt1 : VC) (x : HB) (k : HB → HB), (∀ y, HBLe y (k y)) →
      HBLe x (if (!lt1.isEmpty) = true then
        if (isAcq order && ((scope == 1 || scope == 2 || scope == 3) && !llvm && flags &&& 1 != 0)) = true then
          k { x with tg1 := vcJoin x.tg1 lt1 }
        else if ((scope == 1 || scope == 2 || scope == 3) && !llvm) = true then k { x with tgP1 := vcJoin x.tgP1 lt1 }
        else k x else k x) := fun lt1 x k hk =>
    hble_ite (hble_ite ((hble_join_tg1 _ _).trans (hk _))
      (hble_ite ((hble_tgP1 _ _).trans (hk _)) (hk _))) (hk _)
  have hs_tw : ∀ (ltw : VC) (x : HB),
      HBLe x (if (!ltw.isEmpty) = true then
        if (isAcq order && (scope == 1 || scope == 2 || scope == 3 || llvm)) = true then
          { x with tgW := vcJoin x.tgW ltw }
        else if (scope == 1 || scope == 2 || scope == 3 || llvm) = true then { x with tgPW := vcJoin x.tgPW ltw }
        else x else x) := fun ltw x =>
    hble_ite (hble_ite (hble_join_tgW _ _) (hble_ite (hble_tgPW _ _) (.refl _))) (.refl _)
  cases (ak != .store)
  · exact .refl _
  · simp only [↓reduceIte]
    cases ent? with
    | none =>
      cases tgEnt? with
      | none => exact .refl _
      | some e =>
        obtain ⟨lt3, lt1, ltw⟩ := e
        dsimp only [Id.run, pure, bind]
        exact hs_t3 lt3 h0 _ (fun x => hs_t1 lt1 x _ (fun y => hs_tw ltw y))
    | some e1 =>
      obtain ⟨l0, l1, _⟩ := e1
      cases tgEnt? with
      | none =>
        dsimp only [Id.run, pure, bind]
        exact hs_l0 l0 h0 _ (fun x => hs_l1 l1 x id (fun _ => .refl _))
      | some e2 =>
        obtain ⟨lt3, lt1, ltw⟩ := e2
        dsimp only [Id.run, pure, bind]
        exact hs_l0 l0 h0 _ (fun x => hs_l1 l1 x _ (fun y => hs_t3 lt3 y _ (fun z => hs_t1 lt1 z _ (fun w => hs_tw ltw w))))

/-- `St.syncAtomic` monotonically grows every thread's vector clocks (and preserves `S.tg`). -/
theorem syncAtomic_hb_mono (S : St) (th : Nat) (k : Nat × Nat × Nat) (ak : AKind) (sem : RaceDet.Sem)
    (j : Nat) :
    (S.syncAtomic th k ak sem).tg = S.tg ∧
    HBLe (S.hb.getD j {}) ((S.syncAtomic th k ak sem).hb.getD j {}) := by
  rcases sem with ⟨order, scope, flags, llvm⟩
  have hst : S.syncAtomic th k ak (order, scope, flags, llvm) =
      let ent? := S.sync.get? k
      let tgKey := (S.tg, k.2.1, k.2.2)
      let tgEnt? := S.syncTg.get? tgKey
      let S1 := if ak != .store then
        { S with aread := true, rf := match ent? with
          | some (_, _, last) => if !isAcq order && last.any (· != S.tg) then S.rf.insert (S.tg, th) else S.rf
          | none => S.rf } else S
      let h := syncAtomicAcqStep order scope flags llvm ak ent? tgEnt? (S1.hb.getD th {})
      if ak == .load then { S1 with hb := S1.hb.setIfInBounds th h }
      else
        let devScope := (scope == 2 || scope == 3) && !llvm
        let strong := devScope && flags &&& 1 != 0
        let tgScope := scope == 1 || scope == 2 || scope == 3
        let tgAir := tgScope && !llvm
        let tgStrong3 := tgAir && flags &&& 2 != 0
        let tgStrong1 := tgAir && flags &&& 1 != 0
        let (e0, e1, _) := ent?.getD ({}, {}, none)
        let (et3, et1, etw) := tgEnt?.getD ({}, {}, {})
        let rel := isRel order
        let S' := { S1 with hb := S1.hb.setIfInBounds th h }
        let r0 := if rel && strong then vcJoin h.vc0 (S'.own th 0) else if devScope then h.fvc0 else {}
        let r1 := if rel then vcJoin h.vc1 (S'.own th 1) else h.fvc1
        let rt3 := if rel && tgStrong3 then vcJoin h.tg3 (S'.own th 3) else if tgAir then h.tgF3 else {}
        let rt1 := if rel && tgStrong1 then vcJoin h.tg1 (S'.own th 0) else if tgAir then h.tgF1 else {}
        let rtw := if rel && (tgScope || llvm) then vcJoin h.tgW (S'.own th 1) else if tgScope || llvm then h.tgFW else {}
        let (e0, e1) := if ak == .store then (r0, r1)
          else (if r0.isEmpty then e0 else vcJoin e0 r0, if r1.isEmpty then e1 else vcJoin e1 r1)
        let (et3, et1, etw) := if ak == .store then (rt3, rt1, rtw)
          else (if rt3.isEmpty then et3 else vcJoin et3 rt3,
                if rt1.isEmpty then et1 else vcJoin et1 rt1,
                if rtw.isEmpty then etw else vcJoin etw rtw)
        let h := if rel then { h with clk := h.clk + 1 } else h
        { S1 with sync := S1.sync.insert k (e0, e1, some S1.tg),
                  syncTg := S1.syncTg.insert tgKey (et3, et1, etw),
                  hb := S1.hb.setIfInBounds th h } := rfl
  rw [hst]
  dsimp only
  have hS1_tg : (if (ak != .store) = true then
      { S with aread := true, rf := match S.sync.get? k with
        | some (_, _, last) => if !isAcq order && last.any (· != S.tg) then S.rf.insert (S.tg, th) else S.rf
        | none => S.rf } else S).tg = S.tg := by cases (ak != .store) <;> rfl
  have hS1_hb : (if (ak != .store) = true then
      { S with aread := true, rf := match S.sync.get? k with
        | some (_, _, last) => if !isAcq order && last.any (· != S.tg) then S.rf.insert (S.tg, th) else S.rf
        | none => S.rf } else S).hb = S.hb := by cases (ak != .store) <;> rfl
  generalize (if (ak != .store) = true then
      { S with aread := true, rf := match S.sync.get? k with
        | some (_, _, last) => if !isAcq order && last.any (· != S.tg) then S.rf.insert (S.tg, th) else S.rf
        | none => S.rf } else S) = S1 at hS1_tg hS1_hb ⊢
  have hle := syncAtomicAcqStep_mono order scope flags llvm ak (S.sync.get? k)
    (S.syncTg.get? (S.tg, k.2.1, k.2.2)) (S1.hb.getD th {})
  cases (ak == .load)
  · simp only [Bool.false_eq_true, ↓reduceIte, hS1_tg, hS1_hb, true_and]
    rw [array_getD_setIfInBounds]
    by_cases hc : th = j ∧ th < S.hb.size
    · rcases hc with ⟨rfl, hlt⟩
      simp only [hlt, and_self, ↓reduceIte]
      rw [hS1_hb] at hle
      exact hle.trans (hble_ite hble_of_eq (.refl _))
    · simp only [hc, ↓reduceIte]; exact .refl _
  · simp only [↓reduceIte, hS1_tg, hS1_hb, true_and]
    rw [array_getD_setIfInBounds]
    by_cases hc : th = j ∧ th < S.hb.size
    · rcases hc with ⟨rfl, hlt⟩
      simp only [hlt, and_self, ↓reduceIte]
      rw [hS1_hb] at hle
      exact hle
    · simp only [hc, ↓reduceIte]; exact .refl _

private theorem vc_fold_covers (get : Nat → VC) :
    ∀ (ths : List Nat) (init : VC) (k : Nat), k ∈ ths →
      VCLe init (ths.foldl (fun J j => let v := get j; if v.isEmpty then J else vcJoin J v) init) ∧
      VCLe (get k) (ths.foldl (fun J j => let v := get j; if v.isEmpty then J else vcJoin J v) init) := by
  have hmono : ∀ (ths : List Nat) (init : VC),
      VCLe init (ths.foldl (fun J j => let v := get j; if v.isEmpty then J else vcJoin J v) init) := by
    intro ths
    induction ths with
    | nil => intro init; exact .refl _
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons]
      have hstep : VCLe init (if (get a).isEmpty then init else vcJoin init (get a)) := by
        cases (get a).isEmpty
        · exact .join_left _ _
        · exact .refl _
      exact hstep.trans (ih _)
  intro ths
  induction ths with
  | nil => intro _ _ hk; cases hk
  | cons a rest ih =>
    intro init k hk
    refine ⟨hmono (a :: rest) init, ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hk with rfl | hmem
    · have hcur : VCLe (get k) (if (get k).isEmpty then init else vcJoin init (get k)) := by
        cases he : (get k).isEmpty
        · exact .join_right _ _
        · intro tg ep th clk hc
          cases hgk : get k with
          | empty => rw [hgk] at hc; cases hc
          | single _ _ => rw [hgk] at he; cases he
          | many m =>
            rw [hgk] at he hc
            simp only [VC.isEmpty] at he
            have hmt : m[tg]? = none := by
              rw [← Std.HashMap.get?_eq_getElem?]; exact hashMap_empty_get? m he tg
            simp [vcCovers, VC.get?, hmt] at hc
      exact hcur.trans (hmono rest _)
    · exact (ih _ k hmem).2

private theorem hb_modify_foldl (ths : List Nat) (lv : Nat) (J : VC) (hb : Array HB) (j : Nat) :
    let hb' := ths.foldl (fun hb i => hb.modify i fun h => if lv == 0 then { h with vc0 := J } else { h with vc1 := J }) hb
    hb'.size = hb.size ∧
    ((hb'.getD j {}).tg3 = (hb.getD j {}).tg3 ∧
     (hb'.getD j {}).tg1 = (hb.getD j {}).tg1 ∧
     (hb'.getD j {}).tgW = (hb.getD j {}).tgW) ∧
    (j ∈ ths ∧ j < hb.size →
      (if lv == 0 then (hb'.getD j {}).vc0 = J ∧ (hb'.getD j {}).vc1 = (hb.getD j {}).vc1
       else (hb'.getD j {}).vc1 = J ∧ (hb'.getD j {}).vc0 = (hb.getD j {}).vc0)) ∧
    (j ∉ ths → hb'.getD j {} = hb.getD j {}) := by
  induction ths generalizing hb with
  | nil =>
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, (fun ⟨hmem, _⟩ => by cases hmem), (fun _ => rfl)⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    let f : HB → HB := fun h => if lv == 0 then { h with vc0 := J } else { h with vc1 := J }
    have hmod_sz : (hb.modify a f).size = hb.size := Array.size_modify
    have hmod_get : ∀ k, (hb.modify a f).getD k {} =
        if a = k ∧ a < hb.size then f (hb.getD k {}) else hb.getD k {} := by
      intro k
      unfold Array.modify Array.modifyM Array.getD
      by_cases ha : a < hb.size
      · simp only [ha, ↓reduceDIte, Id.run, pure, bind, Array.size_set]
        by_cases hk : k < hb.size
        · simp only [hk, ↓reduceDIte]
          by_cases he : a = k
          · subst he; simp [Array.getElem_set_self, ha]
          · simp [he, Array.getElem_set]
        · have hne : a ≠ k := fun e => hk (e ▸ ha)
          simp [hk, hne]
      · simp [ha]
    have hrec := ih (hb.modify a f)
    refine ⟨hrec.1.trans hmod_sz, ?_, ?_, ?_⟩
    · have hmg := hmod_get j
      have htg_f : (f (hb.getD j {})).tg3 = (hb.getD j {}).tg3 ∧
          (f (hb.getD j {})).tg1 = (hb.getD j {}).tg1 ∧
          (f (hb.getD j {})).tgW = (hb.getD j {}).tgW := by
        dsimp only [f]; cases (lv == 0) <;> exact ⟨rfl, rfl, rfl⟩
      have htg_m : ((hb.modify a f).getD j {}).tg3 = (hb.getD j {}).tg3 ∧
          ((hb.modify a f).getD j {}).tg1 = (hb.getD j {}).tg1 ∧
          ((hb.modify a f).getD j {}).tgW = (hb.getD j {}).tgW := by
        rw [hmg]; split
        · exact htg_f
        · exact ⟨rfl, rfl, rfl⟩
      exact ⟨hrec.2.1.1.trans htg_m.1, hrec.2.1.2.1.trans htg_m.2.1, hrec.2.1.2.2.trans htg_m.2.2⟩
    · intro ⟨hmem, hj⟩
      by_cases hrest : j ∈ rest
      · have hr := hrec.2.2.1 ⟨hrest, hmod_sz.symm ▸ hj⟩
        cases hlv : (lv == 0)
        · dsimp only [f] at hr
          simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          refine ⟨hr.1, hr.2.trans ?_⟩
          have hmg := hmod_get j
          dsimp only [f] at hmg
          simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hmg
          rw [hmg]
          split <;> rfl
        · dsimp only [f] at hr
          simp only [hlv, ↓reduceIte] at hr ⊢
          refine ⟨hr.1, hr.2.trans ?_⟩
          have hmg := hmod_get j
          dsimp only [f] at hmg
          simp only [hlv, ↓reduceIte] at hmg
          rw [hmg]
          split <;> rfl
      · rcases List.mem_cons.1 hmem with rfl | h'
        · rw [hrec.2.2.2 hrest, hmod_get j]
          simp only [hj, and_self, ↓reduceIte, f]
          cases (lv == 0) <;> simp
        · exact absurd h' hrest
    · intro hnot
      simp only [List.mem_cons, not_or] at hnot
      rw [hrec.2.2.2 hnot.2, hmod_get j]
      have hne : ¬ (a = j ∧ a < hb.size) := fun h => hnot.1 h.1.symm
      simp [hne]

private def barrierLvStep (S0 : St) (ths : List Nat) (Sa : St) (lv : Nat) : St :=
  let get (j : Nat) (lv : Nat) : VC := let h := S0.hb.getD j {}; if lv == 0 then h.vc0 else h.vc1
  let J := ths.foldl (fun J j => let v := get j lv; if v.isEmpty then J else vcJoin J v) {}
  if J.isEmpty then Sa
  else { Sa with hb := ths.foldl (fun hb j =>
    hb.modify j fun h => if lv == 0 then { h with vc0 := J } else { h with vc1 := J }) Sa.hb }

private theorem barrierLvStep_spec (S0 Sa : St) (ths : List Nat) (lv j : Nat)
    (hagree : ∀ k, (lv == 0 → (Sa.hb.getD k {}).vc0 = (S0.hb.getD k {}).vc0) ∧
                   (lv != 0 → (Sa.hb.getD k {}).vc1 = (S0.hb.getD k {}).vc1)) :
    let Sb := barrierLvStep S0 ths Sa lv
    Sb.tg = Sa.tg ∧ Sb.epoch = Sa.epoch ∧ Sb.mep1 = Sa.mep1 ∧ Sb.mep3 = Sa.mep3 ∧
    (lv == 0 → ∀ k, (Sb.hb.getD k {}).vc1 = (Sa.hb.getD k {}).vc1) ∧
    HBLe (Sa.hb.getD j {}) (Sb.hb.getD j {}) := by
  unfold barrierLvStep
  dsimp only
  have hJdef : ∀ k ∈ ths, VCLe (let h := S0.hb.getD k {}; if lv == 0 then h.vc0 else h.vc1)
      (ths.foldl (fun J k => let v := (let h := S0.hb.getD k {}; if lv == 0 then h.vc0 else h.vc1); if v.isEmpty then J else vcJoin J v) {}) :=
    fun k hk => (vc_fold_covers (fun k => let h := S0.hb.getD k {}; if lv == 0 then h.vc0 else h.vc1) ths {} k hk).2
  generalize ths.foldl (fun J k => let v := (let h := S0.hb.getD k {}; if lv == 0 then h.vc0 else h.vc1); if v.isEmpty then J else vcJoin J v) {} = J at hJdef ⊢
  cases J.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
    · intro hlv0 k
      have hf := hb_modify_foldl ths lv J Sa.hb k
      dsimp only at hf
      by_cases hk : k ∈ ths ∧ k < Sa.hb.size
      · have hu := hf.2.2.1 hk
        simp only [hlv0, ↓reduceIte] at hu ⊢
        exact hu.2
      · by_cases hmem : k ∈ ths
        · have hge : ¬ k < Sa.hb.size := fun hlt => hk ⟨hmem, hlt⟩
          have hsz := hf.1
          simp only [Array.getD, hsz, hge, ↓reduceDIte]
        · rw [hf.2.2.2 hmem]
    · have hf := hb_modify_foldl ths lv J Sa.hb j
      dsimp only at hf
      by_cases hj : j ∈ ths ∧ j < Sa.hb.size
      · have hcov := hJdef j hj.1
        have hupd := hf.2.2.1 hj
        cases hlv0 : (lv == 0)
        · simp only [hlv0, Bool.false_eq_true, ↓reduceIte] at hupd hcov hf ⊢
          have hne : (lv != 0) = true := by simp [bne, hlv0]
          have hag := (hagree j).2 hne
          exact ⟨by rw [hupd.2]; exact .refl _, by rw [hupd.1, hag]; exact hcov,
            by rw [hf.2.1.1]; exact .refl _, by rw [hf.2.1.2.1]; exact .refl _,
            by rw [hf.2.1.2.2]; exact .refl _⟩
        · simp only [hlv0, ↓reduceIte] at hupd hcov hf ⊢
          have hag := (hagree j).1 hlv0
          exact ⟨by rw [hupd.1, hag]; exact hcov, by rw [hupd.2]; exact .refl _,
            by rw [hf.2.1.1]; exact .refl _, by rw [hf.2.1.2.1]; exact .refl _,
            by rw [hf.2.1.2.2]; exact .refl _⟩
      · by_cases hmem : j ∈ ths
        · have hge : ¬ j < Sa.hb.size := fun hlt => hj ⟨hmem, hlt⟩
          have hget0 : Sa.hb.getD j {} = {} := by simp only [Array.getD, hge, ↓reduceDIte]
          have hsz := hf.1
          have hget1 : (ths.foldl (fun hb k => hb.modify k fun h => if lv == 0 then { h with vc0 := J } else { h with vc1 := J }) Sa.hb).getD j {} = {} := by
            simp only [Array.getD, hsz, hge, ↓reduceDIte]
          rw [hget0, hget1]; exact .refl _
        · rw [hf.2.2.2 hmem]; exact .refl _
  · simp only [↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, (fun _ _ => trivial), .refl _⟩

/-- `St.barrier` advances `epoch` by 1, advances `mep1` / `mep3` iff the corresponding `mem_flags`
bit is set, preserves `tg`, and monotonically grows every thread's vector clocks. -/
theorem barrier_hb_mono (S : St) (flags : Nat) (hasSync : Bool) (ths : List Nat) (all : Nat)
    (strict : Bool) (j : Nat) :
    let S' := S.barrier flags hasSync ths all strict
    S'.tg = S.tg ∧ S'.epoch = S.epoch + 1 ∧
    S'.mep1 = S.mep1 + (if all &&& 1 != 0 then 1 else 0) ∧
    S'.mep3 = S.mep3 + (if all &&& 2 != 0 then 1 else 0) ∧
    HBLe (S.hb.getD j {}) (S'.hb.getD j {}) := by
  unfold St.barrier
  dsimp only
  cases hasSync
  · exact ⟨rfl, rfl, rfl, rfl, .refl _⟩
  · let S0 : St := ({ S with
        epoch := S.epoch + 1, syncTaintTg := false,
        tgm := if strict || all &&& 2 == 0 then S.tgm else {},
        fired := (S.fired.map fun _ => #[]),
        mep1 := S.mep1 + (if all &&& 1 != 0 then 1 else 0),
        mep3 := S.mep3 + (if all &&& 2 != 0 then 1 else 0) } : St)
    change let S' := (if all &&& 1 != 0 then [0, 1] else [1]).foldl (barrierLvStep S0 ths) S0
      S'.tg = S0.tg ∧ S'.epoch = S0.epoch ∧
      S'.mep1 = S0.mep1 ∧ S'.mep3 = S0.mep3 ∧
      HBLe (S0.hb.getD j {}) (S'.hb.getD j {})
    cases (all &&& 1 != 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      have h1 := barrierLvStep_spec S0 S0 ths 1 j (fun _ => ⟨(fun _ => rfl), (fun _ => rfl)⟩)
      dsimp only at h1
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩
    · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil]
      have h0 := barrierLvStep_spec S0 S0 ths 0 j (fun _ => ⟨(fun _ => rfl), (fun _ => rfl)⟩)
      dsimp only at h0
      have h1 := barrierLvStep_spec S0 (barrierLvStep S0 ths S0 0) ths 1 j
        (fun k => ⟨(fun h => by cases h), (fun _ => h0.2.2.2.2.1 rfl k)⟩)
      dsimp only at h1
      exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.1.trans h0.2.2.1,
        h1.2.2.2.1.trans h0.2.2.2.1, h0.2.2.2.2.2.trans h1.2.2.2.2.2⟩

/-! ## Benign-race rules and bridge to `AIRLean.BenignRaces` -/

private theorem bit255_32 (k : Nat) (hk : k < 32) : (255#32).getLsbD k = decide (k < 8) := by
  by_cases h8 : k < 8
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [BitVec.getLsbD_ofNat]
    have hlt : (255 : Nat).testBit k = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [hlt, h8]

private def byteMask32 : Nat → UInt32
  | 0 => 0xFF
  | 1 => 0xFF00
  | 2 => 0xFF0000
  | _ => 0xFF000000

private def bitMask8 : Nat → UInt8
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 8

private theorem u32_byte_eq_iff_mask (x y : UInt32) (i : Fin 4) :
    (byte x i.val = byte y i.val) ↔ ((x ^^^ y) &&& byteMask32 i.val = 0) := by
  unfold byte
  rcases i with ⟨v, hv⟩
  have hcase : ∀ (sh : Nat) (msk : UInt32),
      sh + 8 ≤ 32 →
      (∀ k, k < 32 → msk.toBitVec.getLsbD k = decide (sh ≤ k ∧ k < sh + 8)) →
      (((x >>> sh.toUInt32) &&& 0xFF = (y >>> sh.toUInt32) &&& 0xFF) ↔
        ((x ^^^ y) &&& msk = 0)) := by
    intro sh msk hsh hmsk
    have hmod : (sh.toUInt32.toBitVec % 32).toNat = sh := by
      have h1 : sh.toUInt32.toNat = sh := by simp [Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32)]
      change sh.toUInt32.toNat % 32 = sh
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro h
      apply UInt32.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, UInt32.toBitVec_zero,
        BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero, hmsk k hk]
      by_cases hr : sh ≤ k ∧ k < sh + 8
      · simp only [hr, and_self, decide_true, Bool.and_true]
        have hk' := congrArg (fun z : UInt32 => z.toBitVec.getLsbD (k - sh)) h
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, BitVec.getLsbD_and,
          BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
          show (0xFF : UInt32).toBitVec = 255#32 from rfl, hmod,
          bit255_32 (k - sh) (by omega), show k - sh < 8 by omega, decide_true, Bool.and_true,
          show sh + (k - sh) = k by omega] at hk'
        simp [hk']
      · simp [hr]
    · intro h
      apply UInt32.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, BitVec.getLsbD_and,
        BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        show (0xFF : UInt32).toBitVec = 255#32 from rfl, hmod, bit255_32 k hk]
      by_cases h8 : k < 8
      · simp only [h8, decide_true, Bool.and_true]
        have hlt32 : sh + k < 32 := by omega
        have hk' := congrArg (fun z : UInt32 => z.toBitVec.getLsbD (sh + k)) h
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, UInt32.toBitVec_zero,
          BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
          hmsk (sh + k) hlt32, show sh ≤ sh + k ∧ sh + k < sh + 8 by omega,
          decide_true, Bool.and_true] at hk'
        cases hx : x.toBitVec.getLsbD (sh + k) <;> cases hy : y.toBitVec.getLsbD (sh + k) <;> simp_all
      · simp [h8]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · exact hcase 0 0xFF (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
        k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hcase 8 0xFF00 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
        k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hcase 16 0xFF0000 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
        k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact hcase 24 0xFF000000 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
        k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bit_eq_getLsbD (x : UInt8) (i : Fin 4) :
    bit x i.val = x.toBitVec.getLsbD i.val := by
  unfold bit
  rcases i with ⟨v, hv⟩
  have h1 : ∀ (sh : Nat), sh < 4 →
      ((x >>> sh.toUInt8) &&& 1 == 1) = x.toBitVec.getLsbD sh := by
    intro sh hsh
    have hmod : (sh.toUInt8.toBitVec % 8).toNat = sh := by
      rcases (show sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    cases hx : x.toBitVec.getLsbD sh
    · simp only [beq_eq_false_iff_ne]; intro heq
      have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD 0) heq
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_shiftRight, UInt8.toBitVec_one,
        BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hmod,
        Nat.add_zero, hx] at this
      simp at this
    · simp only [beq_iff_eq]
      apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_shiftRight, UInt8.toBitVec_one,
        BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hmod]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
  exact h1 v hv

private theorem bit_and_u8 (a b : UInt8) (i : Fin 4) :
    bit (a &&& b) i.val = (bit a i.val && bit b i.val) := by
  rw [bit_eq_getLsbD, bit_eq_getLsbD, bit_eq_getLsbD, UInt8.toBitVec_and, BitVec.getLsbD_and]

private theorem mask_bit_eq_zero_iff (m : UInt8) (i : Fin 4) :
    (m &&& bitMask8 i.val = 0) ↔ bit m i.val = false := by
  rw [bit_eq_getLsbD]
  rcases i with ⟨v, hv⟩
  have h1 : ∀ (p : Nat) (msk : UInt8), p < 4 →
      (∀ k, k < 8 → msk.toBitVec.getLsbD k = decide (k = p)) →
      ((m &&& msk = 0) ↔ m.toBitVec.getLsbD p = false) := by
    intro p msk hp hmsk
    constructor
    · intro hz
      have := congrArg (fun z : UInt8 => z.toBitVec.getLsbD p) hz
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_zero, BitVec.getLsbD_and,
        BitVec.getLsbD_zero, hmsk p (by omega), decide_true, Bool.and_true] at this
      exact this
    · intro hf
      apply UInt8.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [UInt8.toBitVec_and, UInt8.toBitVec_zero, BitVec.getLsbD_and,
        BitVec.getLsbD_zero, hmsk k hk]
      by_cases e : k = p
      · subst e; simp [hf]
      · simp [e]
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h1 0 1 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact h1 1 2 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact h1 2 4 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact h1 3 8 (by omega) fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact byte-wise characterization of `RaceDet.sameValue`: both accesses are plain writes, and
on every byte `i : Fin 4` covered by both masks their snapshots agree. -/
theorem sameValue_iff (r : RaceDet.Rec) (mask : UInt8) (a : Access) (snap : UInt32) :
    sameValue r mask a snap = true ↔
      a.write = true ∧ r.write = true ∧ a.atomic = false ∧ r.atomic = false ∧
      ∀ i : Fin 4, bit r.mask i.val = true → bit mask i.val = true →
        byte snap i.val = byte r.snap i.val := by
  unfold sameValue
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq]
  have hm0 : ((r.mask &&& mask) &&& 1 = 0) ↔ bit (r.mask &&& mask) 0 = false :=
    mask_bit_eq_zero_iff (r.mask &&& mask) (0 : Fin 4)
  have hm1 : ((r.mask &&& mask) &&& 2 = 0) ↔ bit (r.mask &&& mask) 1 = false :=
    mask_bit_eq_zero_iff (r.mask &&& mask) (1 : Fin 4)
  have hm2 : ((r.mask &&& mask) &&& 4 = 0) ↔ bit (r.mask &&& mask) 2 = false :=
    mask_bit_eq_zero_iff (r.mask &&& mask) (2 : Fin 4)
  have hm3 : ((r.mask &&& mask) &&& 8 = 0) ↔ bit (r.mask &&& mask) 3 = false :=
    mask_bit_eq_zero_iff (r.mask &&& mask) (3 : Fin 4)
  have hd0 : ((snap ^^^ r.snap) &&& 0xFF = 0) ↔ byte snap 0 = byte r.snap 0 :=
    (u32_byte_eq_iff_mask snap r.snap (0 : Fin 4)).symm
  have hd1 : ((snap ^^^ r.snap) &&& 0xFF00 = 0) ↔ byte snap 1 = byte r.snap 1 :=
    (u32_byte_eq_iff_mask snap r.snap (1 : Fin 4)).symm
  have hd2 : ((snap ^^^ r.snap) &&& 0xFF0000 = 0) ↔ byte snap 2 = byte r.snap 2 :=
    (u32_byte_eq_iff_mask snap r.snap (2 : Fin 4)).symm
  have hd3 : ((snap ^^^ r.snap) &&& 0xFF000000 = 0) ↔ byte snap 3 = byte r.snap 3 :=
    (u32_byte_eq_iff_mask snap r.snap (3 : Fin 4)).symm
  rw [hm0, hm1, hm2, hm3, hd0, hd1, hd2, hd3]
  constructor
  · rintro ⟨⟨⟨⟨haw, hrw⟩, haa⟩, hra⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩
    refine ⟨haw, hrw, haa, hra, fun i hr hm => ?_⟩
    have hboth : bit (r.mask &&& mask) i.val = true := by rw [bit_and_u8, hr, hm]; rfl
    rcases i with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
    · exact h0.resolve_left (by simp [hboth])
    · exact h1.resolve_left (by simp [hboth])
    · exact h2.resolve_left (by simp [hboth])
    · exact h3.resolve_left (by simp [hboth])
  · rintro ⟨haw, hrw, haa, hra, hall⟩
    have hfor : ∀ i : Fin 4, bit (r.mask &&& mask) i.val = false ∨ byte snap i.val = byte r.snap i.val := by
      intro i
      cases hb : bit (r.mask &&& mask) i.val
      · exact .inl rfl
      · rw [bit_and_u8, Bool.and_eq_true] at hb
        exact .inr (hall i hb.1 hb.2)
    exact ⟨⟨⟨⟨haw, hrw⟩, haa⟩, hra⟩,
      ⟨⟨⟨hfor ⟨0, by omega⟩, hfor ⟨1, by omega⟩⟩, hfor ⟨2, by omega⟩⟩, hfor ⟨3, by omega⟩⟩⟩

/-- The exact 4-byte snapshot merge performed by `recWord` when updating a thread's same-epoch
write record (`RaceDet.lean` lines 788-793). -/
def mergeSnap (old : UInt8) (msnap snap : UInt32) : UInt32 :=
  (if old &&& 1 != 0 then msnap &&& 0xFF else snap &&& 0xFF) |||
  (if old &&& 2 != 0 then msnap &&& 0xFF00 else snap &&& 0xFF00) |||
  (if old &&& 4 != 0 then msnap &&& 0xFF0000 else snap &&& 0xFF0000) |||
  (if old &&& 8 != 0 then msnap &&& 0xFF000000 else snap &&& 0xFF000000)

private theorem u32_byte_lane_mask (a0 a1 a2 a3 : UInt32) (i : Fin 4) :
    byte ((a0 &&& 0xFF) ||| (a1 &&& 0xFF00) ||| (a2 &&& 0xFF0000) ||| (a3 &&& 0xFF000000)) i.val =
      match i.val with
      | 0 => byte a0 0
      | 1 => byte a1 1
      | 2 => byte a2 2
      | _ => byte a3 3 := by
  unfold byte
  rcases i with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> (
    apply UInt32.toBitVec_inj.1; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      show (0xFF : UInt32).toBitVec = 255#32 from rfl, bit255_32 k hk]
    by_cases h8 : k < 8
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases a0.toBitVec.getLsbD _ <;> cases a1.toBitVec.getLsbD _ <;>
         cases a2.toBitVec.getLsbD _ <;> cases a3.toBitVec.getLsbD _ <;> decide)
    · simp [h8])

/-- Byte `i` of `recWord`'s merged snapshot (`mergeSnap (mmask &&& ~~~mask) msnap snap`) keeps the
thread's own earlier byte `msnap` on bytes covered by `mmask` but not `mask`, and takes `snap`
otherwise — matching `BenignRaces.recNew` byte-for-byte. -/
theorem byte_mergeSnap (mmask mask : UInt8) (msnap snap : UInt32) (i : Fin 4) :
    byte (mergeSnap (mmask &&& ~~~mask) msnap snap) i.val =
      if bit mmask i.val && !bit mask i.val then byte msnap i.val else byte snap i.val := by
  unfold mergeSnap
  have h1 : ∀ (c : Bool) (x y m : UInt32), (if c then x &&& m else y &&& m) = (if c then x else y) &&& m := by
    intro c x y m; cases c <;> rfl
  rw [h1, h1, h1, h1, u32_byte_lane_mask]
  have hold : ∀ j : Fin 4,
      (((mmask &&& ~~~mask) &&& bitMask8 j.val) != 0) =
        (bit mmask j.val && !bit mask j.val) := by
    intro j
    have hbit : bit (mmask &&& ~~~mask) j.val = (bit mmask j.val && !bit mask j.val) := by
      rw [bit_eq_getLsbD, bit_eq_getLsbD, bit_eq_getLsbD, UInt8.toBitVec_and, UInt8.toBitVec_not,
        BitVec.getLsbD_and, BitVec.getLsbD_not]
      have hj8 : j.val < 8 := by omega
      simp [hj8]
    rw [← hbit]
    cases hb : bit (mmask &&& ~~~mask) j.val
    · have hz := (mask_bit_eq_zero_iff (mmask &&& ~~~mask) j).2 hb
      simp [hz]
    · apply bne_iff_ne.2
      intro hz
      have hf := (mask_bit_eq_zero_iff (mmask &&& ~~~mask) j).1 hz
      rw [hb] at hf; cases hf
  rcases i with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
  · have h : ((mmask &&& ~~~mask) &&& 1 != 0) = (bit mmask 0 && !bit mask 0) := hold (0 : Fin 4)
    dsimp only; rw [h]; cases (bit mmask 0 && !bit mask 0) <;> rfl
  · have h : ((mmask &&& ~~~mask) &&& 2 != 0) = (bit mmask 1 && !bit mask 1) := hold (1 : Fin 4)
    dsimp only; rw [h]; cases (bit mmask 1 && !bit mask 1) <;> rfl
  · have h : ((mmask &&& ~~~mask) &&& 4 != 0) = (bit mmask 2 && !bit mask 2) := hold (2 : Fin 4)
    dsimp only; rw [h]; cases (bit mmask 2 && !bit mask 2) <;> rfl
  · have h : ((mmask &&& ~~~mask) &&& 8 != 0) = (bit mmask 3 && !bit mask 3) := hold (3 : Fin 4)
    dsimp only; rw [h]; cases (bit mmask 3 && !bit mask 3) <;> rfl

/-- Byte-level view of a `RaceDet.Rec` as a `BenignRaces.Rec (Fin 4) UInt32`. -/
def toBenignRec (r : RaceDet.Rec) : BenignRaces.Rec (Fin 4) UInt32 where
  mask i := bit r.mask i.val
  snap i := byte r.snap i.val

/-- Byte-level view of a plain write `(th, mask, snap)` as a `BenignRaces.Ev Nat (Fin 4) UInt32`. -/
def toBenignEv (th : Nat) (mask : UInt8) (snap : UInt32) : BenignRaces.Ev Nat (Fin 4) UInt32 where
  t := th
  W i := bit mask i.val
  val i := byte snap i.val

/-- Updating a thread's `RaceDet.Rec` with `recWord`'s same-epoch snapshot merge transforms
`toBenignRec` identically to `BenignRaces.recNew`. -/
theorem recMerge_eq_recNew (m0 : Fin 4 → UInt32) (t : Nat) (tr : List (BenignRaces.Ev Nat (Fin 4) UInt32))
    (r : RaceDet.Rec) (mask : UInt8) (snap : UInt32)
    (hprev : toBenignRec r = BenignRaces.recNew m0 t tr)
    (hmem : ∀ i : Fin 4, byte snap i.val = BenignRaces.mem m0 (toBenignEv t mask snap :: tr) i) :
    toBenignRec { r with
      mask := r.mask ||| mask,
      snap := if (r.mask &&& ~~~mask) != 0 then mergeSnap (r.mask &&& ~~~mask) r.snap snap else snap } =
    BenignRaces.recNew m0 t (toBenignEv t mask snap :: tr) := by
  have hm_eq : ∀ i : Fin 4, bit r.mask i.val = (BenignRaces.recNew m0 t tr).mask i := fun i =>
    congrArg (fun x => x.mask i) hprev
  have hs_eq : ∀ i : Fin 4, byte r.snap i.val = (BenignRaces.recNew m0 t tr).snap i := fun i =>
    congrArg (fun x => x.snap i) hprev
  simp only [toBenignRec, BenignRaces.recNew, ↓reduceIte, toBenignEv]
  congr 1
  · funext i
    rw [← hm_eq i, bit_eq_getLsbD, bit_eq_getLsbD, bit_eq_getLsbD, UInt8.toBitVec_or,
      BitVec.getLsbD_or, Bool.or_comm]
  · funext i
    have hmi := hmem i
    dsimp only [toBenignEv] at hmi
    rw [← hm_eq i, ← hs_eq i, ← hmi]
    by_cases hold : ((r.mask &&& ~~~mask) != 0) = true
    · simp only [hold, ↓reduceIte]
      exact byte_mergeSnap r.mask mask r.snap snap i
    · simp only [hold, Bool.false_eq_true, ↓reduceIte]
      have hz : r.mask &&& ~~~mask = 0 := by simpa using hold
      have hbi : (bit r.mask i.val && !bit mask i.val) = false := by
        have h1 : (0 : UInt8) &&& bitMask8 i.val = 0 := by
          rcases i with ⟨v, hv⟩
          change (0 : UInt8) &&& bitMask8 v = 0
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        have := (mask_bit_eq_zero_iff (r.mask &&& ~~~mask) i).1 (by rw [hz]; exact h1)
        rw [bit_eq_getLsbD, UInt8.toBitVec_and, UInt8.toBitVec_not, BitVec.getLsbD_and,
          BitVec.getLsbD_not] at this
        rw [bit_eq_getLsbD, bit_eq_getLsbD]
        have hi8 : i.val < 8 := by omega
        simpa [hi8] using this
      simp [hbi]

/-- One step of `St.flushWW`'s per-word agreement fold (`RaceDet.lean` lines 835-845). -/
def flushStep (epoch tg : Nat) (st : Array (Option UInt32) × Nat × Bool) (r : RaceDet.Rec) :
    Array (Option UInt32) × Nat × Bool :=
  let (last, n, same) := st
  if r.write && !r.atomic && r.epoch == epoch && r.tg == tg then Id.run do
    let mut last : Array (Option UInt32) := last
    let mut same := same
    for i in [0:4] do
      if bit r.mask i then
        match last[i]! with
        | some x => if x != byte r.snap i then same := false
        | none => last := last.set! i (some (byte r.snap i))
    return (last, n + 1, same)
  else (last, n, same)

private def flushByteStep (r : RaceDet.Rec) (i : Nat) (acc : Array (Option UInt32) × Bool) :
    Array (Option UInt32) × Bool :=
  if bit r.mask i then
    match acc.1[i]! with
    | some x => if x != byte r.snap i then (acc.1, false) else acc
    | none => (acc.1.set! i (some (byte r.snap i)), acc.2)
  else acc

private theorem flushStep_unfold (epoch tg : Nat) (last : Array (Option UInt32)) (n : Nat)
    (same : Bool) (r : RaceDet.Rec) :
    flushStep epoch tg (last, n, same) r =
      if r.write && !r.atomic && r.epoch == epoch && r.tg == tg then
        let res := flushByteStep r 3 (flushByteStep r 2 (flushByteStep r 1 (flushByteStep r 0 (last, same))))
        (res.1, n + 1, res.2)
      else (last, n, same) := by
  unfold flushStep
  by_cases hm : (r.write && !r.atomic && r.epoch == epoch && r.tg == tg) = true
  · simp only [hm, ↓reduceIte]
    have hbody : ∀ (i : Nat) (acc : Array (Option UInt32) × Bool),
        (if bit r.mask i = true then
          match acc.1[i]! with
          | some x => if (x != byte r.snap i) = true then ForInStep.yield (acc.1, false) else ForInStep.yield acc
          | none => ForInStep.yield (acc.1.set! i (some (byte r.snap i)), acc.2)
        else ForInStep.yield acc) = ForInStep.yield (flushByteStep r i acc) := by
      intro i acc
      unfold flushByteStep
      by_cases hb : bit r.mask i = true
      · simp only [hb, ↓reduceIte]
        cases acc.1[i]! with
        | none => rfl
        | some x => by_cases hx : (x != byte r.snap i) = true <;> simp [hx]
      · simp [hb]
    have hforIn :
        (forIn [:4] (last, same) (fun i __s =>
          if bit r.mask i = true then
            match __s.1[i]! with
            | some x => if (x != byte r.snap i) = true then pure (ForInStep.yield (__s.1, false))
                        else pure (ForInStep.yield (__s.1, __s.2))
            | none => pure (ForInStep.yield (__s.1.set! i (some (byte r.snap i)), __s.2))
          else pure (ForInStep.yield (__s.1, __s.2))) : Id (Array (Option UInt32) × Bool)) =
        (forIn [:4] (last, same) (fun i __s => pure (ForInStep.yield (flushByteStep r i __s)))) := by
      congr 1; funext i __s; exact hbody i __s
    have hfor : (Id.run do
        let mut last : Array (Option UInt32) := last
        let mut same := same
        for i in [0:4] do
          if bit r.mask i then
            match last[i]! with
            | some x => if x != byte r.snap i then same := false
            | none => last := last.set! i (some (byte r.snap i))
        return (last, n + 1, same)) =
      (let res := Id.run do
        let mut s := (last, same)
        for i in [0:4] do
          s := flushByteStep r i s
        return s
       (res.1, n + 1, res.2)) := by
      dsimp only [Id.run, pure, bind]
      have hforIn' :
          (forIn (m := Id) [:4] (last, same) fun i __s =>
            if bit r.mask i = true then
              match __s.1[i]! with
              | some x => if (x != byte r.snap i) = true then ForInStep.yield (__s.1, false)
                          else ForInStep.yield (__s.1, __s.2)
              | none => ForInStep.yield (__s.1.set! i (some (byte r.snap i)), __s.2)
            else ForInStep.yield (__s.1, __s.2)) =
          (forIn (m := Id) [:4] (last, same) fun i __s => ForInStep.yield (flushByteStep r i __s)) := hforIn
      rw [hforIn']
    rw [hfor]
    have hfold : ∀ (s : Array (Option UInt32) × Bool),
        (Id.run do
          let mut s := s
          for i in [0:4] do
            s := flushByteStep r i s
          return s) = flushByteStep r 3 (flushByteStep r 2 (flushByteStep r 1 (flushByteStep r 0 s))) := by
      intro s; simp [Id.run, List.range']; rfl
    rw [hfold]
  · simp [hm]

private theorem array_getBang_setBang {α : Type} [Inhabited α] (a : Array α) (k j : Nat) (v : α)
    (hk : k < a.size) (hj : j < a.size) :
    (a.set! k v)[j]! = if k = j then v else a[j]! := by
  change (a.setIfInBounds k v).getD j default = if k = j then v else a.getD j default
  rw [array_getD_setIfInBounds]
  by_cases e : k = j
  · subst e; simp [hk]
  · have hne : ¬ (k = j ∧ k < a.size) := fun h => e h.1
    simp [e, hne]

private theorem flushByteStep_spec (r : RaceDet.Rec) (k : Nat) (hk : k < 4)
    (last : Array (Option UInt32)) (hsz : last.size = 4) (same : Bool) :
    let res := flushByteStep r k (last, same)
    res.1.size = 4 ∧
    (res.2 = true → same = true) ∧
    (∀ i : Fin 4, i.val ≠ k → res.1[i.val]! = last[i.val]!) ∧
    (∀ i : Fin 4, ∀ v, last[i.val]! = some v → res.1[i.val]! = some v) ∧
    (res.2 = true → bit r.mask k = true → res.1[k]! = some (byte r.snap k)) ∧
    (res.2 = true → bit r.mask k = true → ∀ v, last[k]! = some v → v = byte r.snap k) := by
  unfold flushByteStep
  by_cases hb : bit r.mask k = true
  · simp only [hb, ↓reduceIte]
    cases hget : last[k]! with
    | none =>
      refine ⟨by simp [hsz], (fun h => h), ?_, ?_, ?_, (fun _ _ _ h => by cases h)⟩
      · intro i hne
        rw [array_getBang_setBang last k i.val _ (by omega) (by omega)]
        simp [Ne.symm hne]
      · intro i v hv
        have hne : k ≠ i.val := by intro e; subst e; rw [hget] at hv; cases hv
        rw [array_getBang_setBang last k i.val _ (by omega) (by omega)]
        simp [hne, hv]
      · intro _ _
        rw [array_getBang_setBang last k k _ (by omega) (by omega)]
        simp
    | some x =>
      by_cases hne : (x != byte r.snap k) = true
      · simp only [hne, ↓reduceIte]
        exact ⟨hsz, (fun h => by cases h), (fun _ _ => trivial), (fun _ _ hv => hv),
          (fun h => by cases h), (fun h => by cases h)⟩
      · have heq : x = byte r.snap k := by simpa using hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hsz, (fun h => h), (fun _ _ => trivial), (fun _ _ hv => hv),
          (fun _ _ => by rw [hget, heq]), (fun _ _ v hv => (Option.some.inj hv).symm.trans heq)⟩
  · simp [hb, hsz]

/-- When `St.flushWW`'s agreement fold finishes with `same = true`, every two matching plain-write
records in `ent` agree byte-for-byte on every byte both masks cover. -/
theorem flushWW_agree_implies_flushOK (epoch tg : Nat) (ent : WordSlot)
    (h : (ent.foldl (flushStep epoch tg) (#[none, none, none, none], 0, true)).2.2 = true) :
    ∀ r1 ∈ ent.toArray, ∀ r2 ∈ ent.toArray,
      (r1.write && !r1.atomic && r1.epoch == epoch && r1.tg == tg) = true →
      (r2.write && !r2.atomic && r2.epoch == epoch && r2.tg == tg) = true →
      ∀ i : Fin 4, bit r1.mask i.val = true → bit r2.mask i.val = true →
        byte r1.snap i.val = byte r2.snap i.val := by
  rw [WordSlot.foldl_eq_toArray, ← Array.foldl_toList] at h
  suffices hinv : ∀ (l : List RaceDet.Rec) (last : Array (Option UInt32)) (n : Nat) (same : Bool),
      last.size = 4 →
      (l.foldl (flushStep epoch tg) (last, n, same)).2.2 = true →
      (l.foldl (flushStep epoch tg) (last, n, same)).1.size = 4 ∧
      (∀ i : Fin 4, ∀ v, last[i.val]! = some v →
        (l.foldl (flushStep epoch tg) (last, n, same)).1[i.val]! = some v) ∧
      (∀ r ∈ l, (r.write && !r.atomic && r.epoch == epoch && r.tg == tg) = true →
        ∀ i : Fin 4, bit r.mask i.val = true →
          (l.foldl (flushStep epoch tg) (last, n, same)).1[i.val]! = some (byte r.snap i.val)) by
    have hr := hinv ent.toArray.toList #[none, none, none, none] 0 true rfl h
    intro r1 hr1 r2 hr2 hm1 hm2 i hb1 hb2
    have h1 := hr.2.2 r1 (Array.mem_toList_iff.2 hr1) hm1 i hb1
    have h2 := hr.2.2 r2 (Array.mem_toList_iff.2 hr2) hm2 i hb2
    rw [h1] at h2
    exact Option.some.inj h2
  intro l
  induction l with
  | nil =>
    intro last n same hsz _
    exact ⟨hsz, fun _ _ hv => hv, fun _ hm => nomatch hm⟩
  | cons r rest ih =>
    intro last n same hsz hs
    simp only [List.foldl_cons] at hs ⊢
    rw [flushStep_unfold] at hs ⊢
    by_cases hmatch : (r.write && !r.atomic && r.epoch == epoch && r.tg == tg) = true
    · simp only [hmatch, ↓reduceIte] at hs ⊢
      let s0 := flushByteStep r 0 (last, same)
      let s1 := flushByteStep r 1 s0
      let s2 := flushByteStep r 2 s1
      let s3 := flushByteStep r 3 s2
      have hb0 := flushByteStep_spec r 0 (by omega) last hsz same
      have hb1 := flushByteStep_spec r 1 (by omega) s0.1 hb0.1 s0.2
      have hb2 := flushByteStep_spec r 2 (by omega) s1.1 hb1.1 s1.2
      have hb3 := flushByteStep_spec r 3 (by omega) s2.1 hb2.1 s2.2
      have hrec := ih s3.1 (n + 1) s3.2 hb3.1 hs
      have hstep_same : ∀ (xs : List RaceDet.Rec) (la : Array (Option UInt32)) (m : Nat),
          la.size = 4 → (xs.foldl (flushStep epoch tg) (la, m, false)).2.2 = false := by
        intro xs
        induction xs with
        | nil => intro _ _ _; rfl
        | cons r' xs' ihx =>
          intro la m hla
          simp only [List.foldl_cons]
          rw [flushStep_unfold]
          split
          · let t0 := flushByteStep r' 0 (la, false)
            let t1 := flushByteStep r' 1 t0
            let t2 := flushByteStep r' 2 t1
            let t3 := flushByteStep r' 3 t2
            have p0 := flushByteStep_spec r' 0 (by omega) la hla false
            have p1 := flushByteStep_spec r' 1 (by omega) t0.1 p0.1 t0.2
            have p2 := flushByteStep_spec r' 2 (by omega) t1.1 p1.1 t1.2
            have p3 := flushByteStep_spec r' 3 (by omega) t2.1 p2.1 t2.2
            have hf : t3.2 = false := by
              cases ht : t3.2
              · rfl
              · exact absurd (p0.2.1 (p1.2.1 (p2.2.1 (p3.2.1 ht)))) (by decide)
            change (xs'.foldl (flushStep epoch tg) (t3.1, m + 1, t3.2)).2.2 = false
            rw [hf]; exact ihx t3.1 (m + 1) p3.1
          · exact ihx la m hla
      have hs3 : s3.2 = true := by
        cases hq : s3.2
        · change (rest.foldl (flushStep epoch tg) (s3.1, n + 1, s3.2)).2.2 = true at hs
          rw [hq, hstep_same rest s3.1 (n + 1) hb3.1] at hs; cases hs
        · rfl
      have hs2 := hb3.2.1 hs3
      have hs1 := hb2.2.1 hs2
      have hs0 := hb1.2.1 hs1
      refine ⟨hrec.1, ?_, ?_⟩
      · intro i v hv
        exact hrec.2.1 i v (hb3.2.2.2.1 i v (hb2.2.2.2.1 i v (hb1.2.2.2.1 i v (hb0.2.2.2.1 i v hv))))
      · intro r' hr' hm' i hbi
        rcases List.mem_cons.1 hr' with rfl | hr'
        · apply hrec.2.1 i (byte r'.snap i.val)
          rcases i with ⟨v, hv⟩
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl
          · exact hb3.2.2.2.1 ⟨0, by omega⟩ _ (hb2.2.2.2.1 ⟨0, by omega⟩ _ (hb1.2.2.2.1 ⟨0, by omega⟩ _ (hb0.2.2.2.2.1 hs0 hbi)))
          · exact hb3.2.2.2.1 ⟨1, by omega⟩ _ (hb2.2.2.2.1 ⟨1, by omega⟩ _ (hb1.2.2.2.2.1 hs1 hbi))
          · exact hb3.2.2.2.1 ⟨2, by omega⟩ _ (hb2.2.2.2.2.1 hs2 hbi)
          · exact hb3.2.2.2.2.1 hs3 hbi
        · exact hrec.2.2 r' hr' hm' i hbi
    · simp only [hmatch, ↓reduceIte] at hs ⊢
      have hrec := ih last n same hsz hs
      refine ⟨hrec.1, hrec.2.1, fun r' hr' hm' i hbi => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact absurd hm' hmatch
      · exact hrec.2.2 r' hr' hm' i hbi

/-- **End-to-end soundness of `St.flushWW`'s benign-race rule.** When `flushWW` sees a complete
(uncapped) word slot whose matching plain-write records correspond to `BenignRaces.recNew` for
trace `tr` and `flushWW`'s agreement check passes (`same = true`), then `BenignRaces.FlushOK` and
`BenignRaces.AgreeLast tr` hold, so every interleaving `tr'` of the same per-thread writes ends
with the exact same 4-byte word (`BenignRaces.final_unique_of_agree`). -/
theorem flushWW_benign_sound (m0 : Fin 4 → UInt32) (epoch tg : Nat) (ent : WordSlot)
    (tr tr' : List (BenignRaces.Ev Nat (Fin 4) UInt32))
    (hagree : (ent.foldl (flushStep epoch tg) (#[none, none, none, none], 0, true)).2.2 = true)
    (hcomplete : ∀ t, (∃ i, (BenignRaces.recNew m0 t tr).mask i = true) →
      ∃ r ∈ ent.toArray, (r.write && !r.atomic && r.epoch == epoch && r.tg == tg) = true ∧
        toBenignRec r = BenignRaces.recNew m0 t tr)
    (hil : BenignRaces.Interleaving tr tr') :
    BenignRaces.AgreeLast tr ∧ BenignRaces.mem m0 tr = BenignRaces.mem m0 tr' := by
  have hflush : BenignRaces.FlushOK (fun t => BenignRaces.recNew m0 t tr) := by
    intro t t' i hm hm'
    obtain ⟨r1, hr1, hm1, heq1⟩ := hcomplete t ⟨i, hm⟩
    obtain ⟨r2, hr2, hm2, heq2⟩ := hcomplete t' ⟨i, hm'⟩
    have hbit1 : bit r1.mask i.val = true := by
      have := congrArg (fun x => x.mask i) heq1; exact this.trans hm
    have hbit2 : bit r2.mask i.val = true := by
      have := congrArg (fun x => x.mask i) heq2; exact this.trans hm'
    have hbyte := flushWW_agree_implies_flushOK epoch tg ent hagree r1 hr1 r2 hr2 hm1 hm2 i hbit1 hbit2
    have hs1 : (BenignRaces.recNew m0 t tr).snap i = byte r1.snap i.val :=
      (congrArg (fun x => x.snap i) heq1).symm
    have hs2 : (BenignRaces.recNew m0 t' tr).snap i = byte r2.snap i.val :=
      (congrArg (fun x => x.snap i) heq2).symm
    rw [hs1, hs2, hbyte]
  have hag := BenignRaces.flush_sound m0 tr hflush
  exact ⟨hag, BenignRaces.final_unique_of_agree m0 hag hil⟩

/-- **End-to-end soundness of `sameValue`'s pairwise benign-race check.** If at every plain write
in a trace `tr`, `sameValue` holds against every other thread's `recNew` record, then
`BenignRaces.PairOK` and `AgreeLast tr` hold, so every interleaving `tr'` ends with the same word. -/
theorem pairwise_sameValue_sound (m0 : Fin 4 → UInt32)
    (tr tr' : List (BenignRaces.Ev Nat (Fin 4) UInt32))
    (hpair : ∀ e es, tr = e :: es ∨ (∃ pre, tr = pre ++ e :: es) →
      ∀ t, t ≠ e.t → ∀ r : RaceDet.Rec, ∀ mask : UInt8, ∀ snap : UInt32, ∀ a : Access,
        toBenignRec r = BenignRaces.recNew m0 t es →
        (∀ i : Fin 4, bit mask i.val = e.W i) →
        (∀ i : Fin 4, byte snap i.val = e.val i) →
        sameValue r mask a snap = true)
    (hrep : ∀ (e : BenignRaces.Ev Nat (Fin 4) UInt32) (r : BenignRaces.Rec (Fin 4) UInt32),
      ∃ (rr : RaceDet.Rec) (mask : UInt8) (snap : UInt32) (a : Access),
        toBenignRec rr = r ∧
        (∀ i : Fin 4, bit mask i.val = e.W i) ∧
        (∀ i : Fin 4, byte snap i.val = e.val i))
    (hil : BenignRaces.Interleaving tr tr') :
    BenignRaces.AgreeLast tr ∧ BenignRaces.mem m0 tr = BenignRaces.mem m0 tr' := by
  have hpok : ∀ (xs : List (BenignRaces.Ev Nat (Fin 4) UInt32)),
      (∀ e es, xs = e :: es ∨ (∃ pre, xs = pre ++ e :: es) →
        ∀ t, t ≠ e.t → ∀ i : Fin 4, e.W i = true → (BenignRaces.recNew m0 t es).mask i = true →
          (BenignRaces.recNew m0 t es).snap i = e.val i) →
      BenignRaces.PairOK m0 xs := by
    intro xs
    induction xs with
    | nil => intro _; trivial
    | cons e es ih =>
      intro hxs
      refine ⟨hxs e es (.inl rfl), ih fun e' es' hsub => ?_⟩
      apply hxs e' es'
      rcases hsub with rfl | ⟨pre, rfl⟩
      · exact .inr ⟨[e], rfl⟩
      · exact .inr ⟨e :: pre, rfl⟩
  have hok : BenignRaces.PairOK m0 tr := hpok tr fun e es hsub t hne i hw hm => by
    obtain ⟨rr, mask, snap, a, hrr, hmask, hsnap⟩ := hrep e (BenignRaces.recNew m0 t es)
    have hsv := (sameValue_iff rr mask a snap).1 (hpair e es hsub t hne rr mask snap a hrr hmask hsnap)
    have hbr : bit rr.mask i.val = true := by
      have := congrArg (fun x => x.mask i) hrr; exact this.trans hm
    have hbm : bit mask i.val = true := (hmask i).trans hw
    have hbe := hsv.2.2.2.2 i hbr hbm
    have hs : (BenignRaces.recNew m0 t es).snap i = byte rr.snap i.val :=
      (congrArg (fun x => x.snap i) hrr).symm
    rw [hs, ← hbe, hsnap i]
  have hag := BenignRaces.pairwise_sound m0 tr hok
  exact ⟨hag, BenignRaces.final_unique_of_agree m0 hag hil⟩

/-! ## Conflict classification, `Info.benign`, and `recStep` safety -/

/-- A capped word table (`full = true`) is never labelled benign. -/
theorem info_benign_not_full {i : RaceDet.Info} (h : i.benign = true) : i.full = false := by
  unfold RaceDet.Info.benign at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-- Same-value writes after an atomic returned a value (`aread = true`) are never labelled benign
(unless already discharged as `.wwBenign` without `aread`). -/
theorem info_benign_same_not_aread {i : RaceDet.Info} (h : i.benign = true)
    (ht : i.tmpl = .tgSame ∨ i.tmpl = .devSame) (hsuf : ¬ (i.suffix matches .wwBenign)) :
    i.aread = false := by
  unfold RaceDet.Info.benign at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.2 with ((⟨_, ha⟩ | htf) | hdf) | hwb
  · exact ha
  · rcases ht with h1 | h1 <;> rw [h1] at htf <;> cases htf
  · rcases ht with h1 | h1 <;> rw [h1] at hdf <;> cases hdf
  · cases hsf : i.suffix <;> simp [hsf] at hwb hsuf

/-- `conflict` never marks a benign race DEFINITE. -/
theorem conflict_benign_not_definite {C : Cfg} {S S' : St} {space alloc w : Nat}
    {r : RaceDet.Rec} {a : Access} {mask : UInt8} {snap : UInt32} {full : Bool} {o : Out}
    (h : conflict C S space alloc w r a mask snap full = .ok (S', some o))
    (hb : o.info.benign = true) : o.definite = false := by
  unfold conflict at h
  dsimp only at h
  split at h
  · generalize (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (key alloc w) } else S) = S1 at h
    split at h
    · generalize (if space == 3 then S1.mep3 else if space == 1 then S1.mep1 else 0) = mep at h
      by_cases hmf : ((C.strict && r.mep == mep) && (if C.usesAtomics then S.hbLevel space r a.th else none) != some 0) = true
      · simp only [hmf, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h; rfl
      · simp only [hmf, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; rfl
      · dsimp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; rfl
        · split at h
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
            · split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
              · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                obtain ⟨_, rfl⟩ := h; rfl
          · split at h
            · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
            · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨_, rfl⟩ := h; rfl
            · split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
              · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                obtain ⟨_, rfl⟩ := h; exfalso; revert hb; simp [RaceDet.Info.benign]; decide
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h; rfl
    · dsimp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h; rfl
      · split at h
        · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; rfl
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; exfalso; revert hb; simp [RaceDet.Info.benign]; decide

/-- Every DEFINITE conflict emitted by `conflict` is untainted, non-benign, not same-value, not a
test-and-set flag, unordered by `hbLevel`, and (for same-TG) in the same epoch and across distinct
SIMD groups with untainted synchronization. -/
theorem conflict_definite_sound {C : Cfg} {S S' : St} {space alloc w : Nat}
    {r : RaceDet.Rec} {a : Access} {mask : UInt8} {snap : UInt32} {full : Bool} {o : Out}
    (h : conflict C S space alloc w r a mask snap full = .ok (S', some o))
    (hd : o.definite = true) :
    a.taint = false ∧ r.taint = false ∧ o.info.benign = false ∧
    sameValue r mask a snap = false ∧ flagSet C r a = some false ∧
    (C.usesAtomics = true → S.hbLevel space r a.th = none) ∧
    (r.tg = S.tg → r.epoch = S.epoch ∧ r.th / 32 ≠ a.th / 32 ∧ S.syncTaintTg = false ∧
      o.info.tmpl = .tg ∧ !(a.write && r.write && !a.atomic && !r.atomic) = true) ∧
    (r.tg ≠ S.tg → S.syncTaintDev = false ∧ o.info.tmpl = .dev) := by
  unfold conflict at h
  dsimp only at h
  split at h
  · next htg =>
    simp only [beq_iff_eq] at htg
    have hS1_sync : (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (key alloc w) } else S).syncTaintTg = S.syncTaintTg := by
      split <;> rfl
    have hS1_ep : (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (key alloc w) } else S).epoch = S.epoch := by
      split <;> rfl
    generalize (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (key alloc w) } else S) = S1 at h hS1_sync hS1_ep
    split at h
    · generalize (if space == 3 then S1.mep3 else if space == 1 then S1.mep1 else 0) = mep at h
      by_cases hmf : ((C.strict && r.mep == mep) && (if C.usesAtomics then S.hbLevel space r a.th else none) != some 0) = true
      · simp only [hmf, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h; cases hd
      · simp only [hmf, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
    · next hep =>
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hep
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
      · split at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; cases hd
      · next hhb =>
        dsimp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; cases hd
        · next hnotSame =>
          split at h
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
            · split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
              · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                obtain ⟨_, rfl⟩ := h; cases hd
          · next hnotSg =>
            split at h
            · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
            · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨_, rfl⟩ := h; cases hd
            · next hflag =>
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
              · next hnotWW =>
                simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
                obtain ⟨_, rfl⟩ := h
                dsimp only at hd
                rw [hS1_sync] at hd
                have hta : a.taint = false := by
                  cases ha : a.taint <;> simp [ha] at hd ⊢
                have htr : r.taint = false := by
                  cases hr : r.taint <;> simp [hta, hr] at hd ⊢
                have hst : S.syncTaintTg = false := by
                  cases hs : S.syncTaintTg <;> simp [hta, htr, hs] at hd ⊢
                refine ⟨hta, htr, by simp [RaceDet.Info.benign]; decide, by simpa using hnotSame, hflag, ?_, ?_, fun hne => absurd htg hne⟩
                · intro hua; simpa [hua] using hhb
                · intro _
                  exact ⟨hep.trans hS1_ep, (fun he => hnotSg (by simp [he])), hst, rfl,
                    (by cases hww : (a.write && r.write && !a.atomic && !r.atomic) <;> simp_all)⟩
  · next htg =>
    simp only [beq_iff_eq] at htg
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; cases h.2
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h; cases hd
    · next hhb =>
      dsimp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨_, rfl⟩ := h; cases hd
      · next hnotSame =>
        split at h
        · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h; cases hd
        · next hflag =>
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
            Option.some.injEq] at h
          obtain ⟨_, rfl⟩ := h
          dsimp only at hd
          have hta : a.taint = false := by
            cases ha : a.taint <;> simp [ha] at hd ⊢
          have htr : r.taint = false := by
            cases hr : r.taint <;> simp [hta, hr] at hd ⊢
          have hst : S.syncTaintDev = false := by
            cases hs : S.syncTaintDev <;> simp [hta, htr, hs] at hd ⊢
          refine ⟨hta, htr, by simp [RaceDet.Info.benign]; decide, by simpa using hnotSame, hflag, ?_,
            fun he => absurd he htg, fun _ => ⟨hst, rfl⟩⟩
          intro hua; simpa [hua] using hhb

/-- Mixed-size or partially-overlapping atomics are never exempt from racing. -/
theorem atomicExempt_false_of_mixed_size {aScope aOff aSize rScope rOff rSize : Nat}
    {sameTg : Bool} (h : aOff ≠ rOff ∨ aSize ≠ rSize) :
    atomicExempt aScope aOff aSize rScope rOff rSize sameTg = false := by
  unfold atomicExempt
  rcases h with hoff | hsz
  · have hne : (aOff == rOff) = false := beq_false_of_ne hoff
    simp [hne]
  · have hne : (aSize == rSize) = false := beq_false_of_ne hsz
    simp [hne]

/-- Cross-threadgroup atomics where either side has narrow scope (`scope < 2`: thread or
threadgroup) are never exempt from racing. -/
theorem atomicExempt_false_of_narrow_scope_cross_tg {aScope aOff aSize rScope rOff rSize : Nat}
    (h : aScope < 2 ∨ rScope < 2) :
    atomicExempt aScope aOff aSize rScope rOff rSize false = false := by
  unfold atomicExempt
  rcases h with h1 | h2
  · simp [show ¬ 2 ≤ aScope by omega]
  · simp [show ¬ 2 ≤ rScope by omega]

/-- Thread-scope (`scope = 0`) atomics are never exempt from racing with another thread. -/
theorem atomicExempt_false_of_thread_scope {aScope aOff aSize rScope rOff rSize : Nat}
    {sameTg : Bool} (h : aScope = 0 ∨ rScope = 0) :
    atomicExempt aScope aOff aSize rScope rOff rSize sameTg = false := by
  unfold atomicExempt
  cases sameTg
  · rcases h with h1 | h2
    · simp [show ¬ 2 ≤ aScope by omega]
    · simp [show ¬ 2 ≤ rScope by omega]
  · rcases h with h1 | h2
    · simp [show ¬ 1 ≤ aScope by omega]
    · simp [show ¬ 1 ≤ rScope by omega]

/-- `recStep` invokes `conflict` on every cross-thread overlapping pair with at least one write
that is not exempted by `atomicExempt` (including mixed-size/partially-overlapping atomics and
narrow-scope cross-TG atomics). -/
theorem recStep_detects_non_exempt_atomic (C : Cfg) (space alloc w : Nat) (mask : UInt8)
    (a : Access) (snap : UInt32) (full : Bool) (S : St) (outs : Array Out) (mine : Option Nat)
    (i : Nat) (r : RaceDet.Rec)
    (hdiff : !(r.tg == S.tg && r.th == a.th) = true)
    (hov : (r.mask &&& mask != 0) = true)
    (hw : (a.write || r.write) = true)
    (hnotEx : !(a.atomic && r.atomic &&
      atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == S.tg)) = true) :
    recStep C space alloc w mask a snap full S outs mine i r =
      match conflict C S space alloc w r a mask snap full with
      | .error e => .error e
      | .ok (S', o) => .ok (S', (match o with | some o => outs.push o | none => outs), mine) := by
  unfold recStep
  have h1 : (r.tg == S.tg && r.th == a.th) = false := by
    cases h : (r.tg == S.tg && r.th == a.th) <;> simp_all
  have h2 : (r.mask &&& mask == 0) = false := by
    simp only [bne_iff_ne] at hov; exact beq_false_of_ne hov
  have h4 : (a.atomic && r.atomic &&
      atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == S.tg)) = false := by
    cases h : (a.atomic && r.atomic &&
      atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == S.tg)) <;> simp_all
  simp only [h1, h2, hw, h4, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]
  cases conflict C S space alloc w r a mask snap full <;> rfl

/-- `recStep` always invokes `conflict` on every pair of accesses from distinct threads that
overlap in bytes, have at least one write, and are not both atomic. -/
theorem recStep_detects_conflict (C : Cfg) (space alloc w : Nat) (mask : UInt8) (a : Access)
    (snap : UInt32) (full : Bool) (S : St) (outs : Array Out) (mine : Option Nat) (i : Nat)
    (r : RaceDet.Rec)
    (hdiff : !(r.tg == S.tg && r.th == a.th) = true)
    (hov : (r.mask &&& mask != 0) = true)
    (hw : (a.write || r.write) = true)
    (hnotBothAt : !(a.atomic && r.atomic) = true) :
    recStep C space alloc w mask a snap full S outs mine i r =
      match conflict C S space alloc w r a mask snap full with
      | .error e => .error e
      | .ok (S', o) => .ok (S', (match o with | some o => outs.push o | none => outs), mine) := by
  apply recStep_detects_non_exempt_atomic C space alloc w mask a snap full S outs mine i r hdiff hov hw
  have h4 : (a.atomic && r.atomic) = false := by
    cases h : (a.atomic && r.atomic) <;> simp_all
  simp [h4]

end AIRLean.Sem.RaceDetSound
