import AIRLean.Prove.SweepDisjointDefs

/-!
# O(N log N) Sweep-Line Byte-Span Disjointness Checker (`SweepDisjoint`)

Verifies race freedom over a concrete list of memory byte spans `[lo, hi)` tagged with
`(alloc, owner, isWrite)` in **O(N log N)** time rather than O(N²) pairwise comparison:

1. **`sortSpans`**: total O(N log N) merge sort ordering spans lexicographically by `(alloc, lo)`
   (zero `partial def`, verified to preserve membership and produce a sorted list).
2. **`scanSortedSpans`**: single-pass O(N) sweep over a sorted span list maintaining, per
   allocation, a `Top2` tracker of the two highest `hi` endpoints from distinct owners (both over
   all accesses and over writes only). This handles arbitrary nesting, same-owner overlapping spans,
   and concurrent reads from distinct owners without false positives or false negatives.
3. **`allDisjointSweep`**: composes `scanSortedSpans ∘ sortSpans`.

## Headline theorems
* `sortSpans_sorted` — `sortSpans xs` is sorted by `spanLe`.
* `mem_sortSpans_iff` — `x ∈ sortSpans xs ↔ x ∈ xs`.
* `scanSortedSpans_sound` — if `IsSorted xs` and `scanSortedSpans xs = true`, then any two spans
  `s1, s2 ∈ xs` on the same `alloc` with `s1.owner ≠ s2.owner` and at least one write satisfy
  `s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo`.
* `allDisjointSweep_sound` — if `allDisjointSweep xs = true`, then for ALL spans `s1, s2 ∈ xs`
  on the same `alloc` with `s1.owner ≠ s2.owner` and `s1.isWrite = true ∨ s2.isWrite = true`,
  `s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo`.
* `allDisjointSweep_sound_idx` — index-pair form for all `(i, j)` with `i < xs.length`,
  `j < xs.length`.
-/

namespace AIRLean.Prove.SweepDisjoint

theorem spanLe_total (a b : SpanItem) : spanLe a b = true ∨ spanLe b a = true := by
  simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem spanLe_trans {a b c : SpanItem}
    (hab : spanLe a b = true) (hbc : spanLe b c = true) :
    spanLe a c = true := by
  simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem spanLe_of_false {a b : SpanItem} (h : spanLe a b = false) : spanLe b a = true := by
  rcases spanLe_total a b with h1 | h2
  · rw [h] at h1; cases h1
  · exact h2

/-! ## Sortedness and ordering relations -/

/-- Pairwise sortedness predicate for `spanLe`: every element precedes all later elements. -/
inductive IsSorted : List SpanItem → Prop where
  | nil : IsSorted []
  | cons {x : SpanItem} {xs : List SpanItem} :
      (∀ y ∈ xs, spanLe x y = true) → IsSorted xs → IsSorted (x :: xs)

/-- `Before a b xs`: element `a` occurs strictly before element `b` in `xs`. -/
inductive Before {α : Type} (a b : α) : List α → Prop where
  | here {xs : List α} : b ∈ xs → Before a b (a :: xs)
  | there {x : α} {xs : List α} : Before a b xs → Before a b (x :: xs)

theorem mem_before_or_after {α : Type} {a b : α} :
    ∀ {xs : List α}, a ∈ xs → b ∈ xs → a ≠ b → Before a b xs ∨ Before b a xs
  | [], ha, _, _ => nomatch ha
  | x :: xs, ha, hb, hne => by
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hne
      · exact Or.inl (.here hb')
    · rcases hb with rfl | hb'
      · exact Or.inr (.here ha')
      · rcases mem_before_or_after ha' hb' hne with h1 | h2
        · exact Or.inl (.there h1)
        · exact Or.inr (.there h2)

/-! ## Total O(N log N) merge sort (`sortSpans`) -/

theorem splitList_length_le {α : Type} :
    ∀ xs : List α, (splitList xs).1.length ≤ xs.length ∧ (splitList xs).2.length ≤ xs.length
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | [_] => ⟨Nat.le_refl 1, Nat.zero_le 1⟩
  | _ :: _ :: rest => by
    have ⟨h1, h2⟩ := splitList_length_le rest
    simp only [splitList, List.length_cons]
    omega

theorem mem_splitList_iff {α : Type} (z : α) :
    ∀ xs : List α, (z ∈ (splitList xs).1 ∨ z ∈ (splitList xs).2) ↔ z ∈ xs
  | [] => by simp [splitList]
  | [x] => by simp [splitList]
  | x :: y :: rest => by
    have ih := mem_splitList_iff z rest
    simp only [splitList, List.mem_cons]; grind

theorem mem_mergeSpans_iff (z : SpanItem) :
    ∀ (a b : List SpanItem), z ∈ mergeSpans a b ↔ z ∈ a ∨ z ∈ b
  | [], ys => by simp [mergeSpans]
  | x :: xs, [] => by simp [mergeSpans]
  | x :: xs, y :: ys => by
    unfold mergeSpans
    split <;> (simp only [List.mem_cons]; rw [mem_mergeSpans_iff]; simp only [List.mem_cons]; grind)
termination_by a b => a.length + b.length

theorem mergeSpans_sorted :
    ∀ {a b : List SpanItem}, IsSorted a → IsSorted b → IsSorted (mergeSpans a b)
  | [], ys, _, hb => by simpa [mergeSpans] using hb
  | x :: xs, [], ha, _ => by simpa [mergeSpans] using ha
  | x :: xs, y :: ys, IsSorted.cons hx hxs, IsSorted.cons hy hys => by
    unfold mergeSpans
    split
    · rename_i hle
      refine IsSorted.cons (fun z hz => ?_) (mergeSpans_sorted hxs (IsSorted.cons hy hys))
      rw [mem_mergeSpans_iff] at hz
      rcases hz with h | h
      · exact hx z h
      · rcases List.mem_cons.mp h with rfl | h'; exact hle; exact spanLe_trans hle (hy z h')
    · rename_i hnot
      have hle := spanLe_of_false (Bool.eq_false_iff.mpr hnot)
      refine IsSorted.cons (fun z hz => ?_) (mergeSpans_sorted (IsSorted.cons hx hxs) hys)
      rw [mem_mergeSpans_iff] at hz
      rcases hz with h | h
      · rcases List.mem_cons.mp h with rfl | h'; exact hle; exact spanLe_trans hle (hx z h')
      · exact hy z h
termination_by a b => a.length + b.length

/-- `sortSpans` preserves exact element membership. -/
theorem mem_sortSpans_iff (z : SpanItem) :
    ∀ xs : List SpanItem, z ∈ sortSpans xs ↔ z ∈ xs
  | [] => by simp [sortSpans]
  | [x] => by simp [sortSpans]
  | x :: y :: rest => by
    unfold sortSpans; dsimp only
    rw [mem_mergeSpans_iff, mem_sortSpans_iff z (splitList (x :: y :: rest)).1,
        mem_sortSpans_iff z (splitList (x :: y :: rest)).2, mem_splitList_iff]
termination_by xs => xs.length
decreasing_by all_goals (have := splitList_length_le rest; simp only [splitList, List.length_cons]; omega)

/-- `sortSpans xs` is always sorted by `spanLe`. -/
theorem sortSpans_sorted : ∀ xs : List SpanItem, IsSorted (sortSpans xs)
  | [] => by simp only [sortSpans]; exact IsSorted.nil
  | [x] => by simp only [sortSpans]; exact IsSorted.cons (by simp) IsSorted.nil
  | x :: y :: rest => by
    unfold sortSpans; dsimp only
    exact mergeSpans_sorted
      (sortSpans_sorted (splitList (x :: y :: rest)).1)
      (sortSpans_sorted (splitList (x :: y :: rest)).2)
termination_by xs => xs.length
decreasing_by all_goals (have := splitList_length_le rest; simp only [splitList, List.length_cons]; omega)

/-! ## O(1)-per-span distinct-owner `Top2` endpoint tracker -/

/-- Semantic invariant: `t` upper-bounds every `(hi, owner)` pair in `S`, and `t.snd` upper-bounds
every pair in `S` whose owner differs from `t.fst`'s owner. -/
def Top2.Covers (t : Top2) (S : List (Nat × Nat)) : Prop :=
  ∀ h o, (h, o) ∈ S →
    (∃ h1 o1, t.fst = some (h1, o1) ∧ h ≤ h1) ∧
    (∀ h1 o1, t.fst = some (h1, o1) → o ≠ o1 → ∃ h2 o2, t.snd = some (h2, o2) ∧ h ≤ h2)

theorem Top2.covers_nil : ({} : Top2).Covers [] := by
  intro _ _ hm
  cases hm

theorem Top2.okFor_sound {t : Top2} {S : List (Nat × Nat)} {lo owner : Nat}
    (hcov : t.Covers S) (hok : t.okFor lo owner = true)
    {h o : Nat} (hmem : (h, o) ∈ S) (hne : o ≠ owner) :
    h ≤ lo := by
  obtain ⟨⟨h1, o1, hfst, hh1⟩, hsnd⟩ := hcov h o hmem
  unfold Top2.okFor at hok
  rw [hfst] at hok
  dsimp only at hok
  split at hok
  · rename_i hownerNe
    have hle : h1 ≤ lo := by simpa using hok
    omega
  · rename_i hownerEq
    have heo : owner = o1 := by
      have : (owner != o1) = false := Bool.eq_false_iff.mpr hownerEq
      simpa using this
    subst heo
    obtain ⟨h2, o2, hsndEq, hh2⟩ := hsnd h1 owner hfst hne
    rw [hsndEq] at hok
    have hle : h2 ≤ lo := by simpa using hok
    omega

private theorem Top2.covers_some_fst {t : Top2} {S : List (Nat × Nat)} {h1 o1 h o : Nat}
    (hcov : t.Covers S) (hfst : t.fst = some (h1, o1)) (hS : (h, o) ∈ S) :
    h ≤ h1 ∧ (o ≠ o1 → ∃ h2 o2, t.snd = some (h2, o2) ∧ h ≤ h2) := by
  obtain ⟨⟨_, _, hxEq, hhx⟩, hsnd⟩ := hcov h o hS
  rw [hfst] at hxEq; cases hxEq
  exact ⟨hhx, hsnd h1 o1 hfst⟩

theorem Top2.insert_covers {t : Top2} {S : List (Nat × Nat)}
    (hcov : t.Covers S) (hi owner : Nat) :
    (t.insert hi owner).Covers ((hi, owner) :: S) := by
  intro h o hmem
  simp only [List.mem_cons] at hmem
  unfold Top2.insert
  cases hfst : t.fst with
  | none =>
    rcases hmem with heq | hS
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨h, o, rfl, Nat.le_refl h⟩, fun _ _ heq hne => by cases heq; exact absurd rfl hne⟩
    · obtain ⟨⟨_, _, hsome, _⟩, _⟩ := hcov h o hS; rw [hfst] at hsome; cases hsome
  | some p1 =>
    rcases p1 with ⟨h1, o1⟩; dsimp only
    split
    · rename_i hsame; obtain rfl : owner = o1 := beq_iff_eq.mp hsame
      rcases hmem with heq | hS
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨max h1 h, o, rfl, Nat.le_max_right h1 h⟩, fun _ _ heq hne => by cases heq; exact absurd rfl hne⟩
      · obtain ⟨hh1, hsnd⟩ := Top2.covers_some_fst hcov hfst hS
        exact ⟨⟨max h1 hi, owner, rfl, Nat.le_trans hh1 (Nat.le_max_left h1 hi)⟩,
          fun _ _ heq hne => by cases heq; exact hsnd hne⟩
    · split
      · rename_i hgt
        rcases hmem with heq | hS
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨h, o, rfl, Nat.le_refl h⟩, fun _ _ heq hne => by cases heq; exact absurd rfl hne⟩
        · obtain ⟨hh1, _⟩ := Top2.covers_some_fst hcov hfst hS
          exact ⟨⟨hi, owner, rfl, by omega⟩, fun _ _ _ _ => ⟨h1, o1, rfl, hh1⟩⟩
      · rename_i hle
        cases hsndOpt : t.snd with
        | none =>
          rcases hmem with heq | hS
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨⟨h1, o1, rfl, by omega⟩, fun _ _ _ _ => ⟨h, o, rfl, Nat.le_refl h⟩⟩
          · obtain ⟨hh1, hsnd⟩ := Top2.covers_some_fst hcov hfst hS
            refine ⟨⟨h1, o1, rfl, hh1⟩, fun _ _ heq hne => ?_⟩
            cases heq; obtain ⟨_, _, h2eq, _⟩ := hsnd hne; rw [hsndOpt] at h2eq; cases h2eq
        | some p2 =>
          rcases p2 with ⟨h2, o2⟩; dsimp only
          split
          · rename_i hgt2
            rcases hmem with heq | hS
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨⟨h1, o1, rfl, by omega⟩, fun _ _ _ _ => ⟨h, o, rfl, Nat.le_refl h⟩⟩
            · obtain ⟨hh1, hsnd⟩ := Top2.covers_some_fst hcov hfst hS
              refine ⟨⟨h1, o1, rfl, hh1⟩, fun _ _ heq hne => ?_⟩
              cases heq; obtain ⟨_, _, hzeq, hhz⟩ := hsnd hne
              rw [hsndOpt] at hzeq; cases hzeq; exact ⟨hi, owner, rfl, by omega⟩
          · rename_i hle2
            rcases hmem with heq | hS
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨⟨h1, o1, hfst, by omega⟩, fun _ _ _ _ => ⟨h2, o2, hsndOpt, by omega⟩⟩
            · exact hcov h o hS

/-! ## Soundness proofs -/

private theorem scanSortedSpansAux_sound :
    ∀ (rest : List SpanItem) (curAlloc : Option Nat) (allTop writeTop : Top2)
      (seen : List SpanItem),
      IsSorted rest →
      (∀ p ∈ seen, curAlloc = some p.alloc) →
      (∀ p ∈ seen, ∀ q ∈ rest, spanLe p q = true) →
      allTop.Covers (seen.map fun p => (p.hi, p.owner)) →
      writeTop.Covers ((seen.filter (·.isWrite)).map fun p => (p.hi, p.owner)) →
      scanSortedSpansAux curAlloc allTop writeTop rest = true →
      (∀ p ∈ seen, ∀ q ∈ rest,
        p.alloc = q.alloc → p.owner ≠ q.owner → (p.isWrite = true ∨ q.isWrite = true) →
        p.hi ≤ q.lo) ∧
      (∀ p q, Before p q rest →
        p.alloc = q.alloc → p.owner ≠ q.owner → (p.isWrite = true ∨ q.isWrite = true) →
        p.hi ≤ q.lo)
  | [], _, _, _, _, _, _, _, _, _, _ =>
    ⟨(fun _ _ _ hq => nomatch hq), (fun _ _ hbef => nomatch hbef)⟩
  | s :: rs, curAlloc, allTop, writeTop, seen, hsorted, hseenAlloc, hseenLe, hallCov, hwriteCov,
      hscan => by
    cases hsorted with
    | cons hsLe hrsSorted =>
      unfold scanSortedSpansAux at hscan
      split at hscan
      · cases hscan
      · rename_i _hlo
        let same := curAlloc == some s.alloc
        let allT := if same then allTop else {}
        let writeT := if same then writeTop else {}
        let seen' := if same then seen else []
        have hallT : allT.Covers (seen'.map fun p => (p.hi, p.owner)) := by
          dsimp only [allT, seen']; split; exact hallCov; exact Top2.covers_nil
        have hwriteT : writeT.Covers ((seen'.filter (·.isWrite)).map fun p => (p.hi, p.owner)) := by
          dsimp only [writeT, seen']; split; exact hwriteCov; exact Top2.covers_nil
        have hpair : (if same = true then (allTop, writeTop) else ({}, {})) = (allT, writeT) := by
          dsimp only [allT, writeT]; split <;> rfl
        rw [show (curAlloc == some s.alloc) = same from rfl, hpair] at hscan; dsimp only at hscan
        have hok : (if s.isWrite then allT.okFor s.lo s.owner else writeT.okFor s.lo s.owner) = true := by
          cases hchk : (if s.isWrite then allT.okFor s.lo s.owner else writeT.okFor s.lo s.owner)
          · simp [hchk] at hscan
          · rfl
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscan
        have hwriteCov' :
            (if s.isWrite then writeT.insert s.hi s.owner else writeT).Covers
              (((s :: seen').filter (·.isWrite)).map fun p => (p.hi, p.owner)) := by
          cases hsw : s.isWrite
          · simpa [List.filter_cons, hsw] using hwriteT
          · simpa [List.filter_cons, hsw] using Top2.insert_covers hwriteT s.hi s.owner
        have hseenAlloc' : ∀ p ∈ s :: seen', some s.alloc = some p.alloc := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · rfl
          · dsimp only [seen'] at hp'
            split at hp'
            · rename_i hs; rw [← beq_iff_eq.mp hs]; exact hseenAlloc p hp'
            · cases hp'
        have hseenLe' : ∀ p ∈ s :: seen', ∀ q ∈ rs, spanLe p q = true := by
          intro p hp q hq; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hsLe q hq
          · dsimp only [seen'] at hp'
            split at hp'
            · exact hseenLe p hp' q (List.mem_cons_of_mem s hq)
            · cases hp'
        obtain ⟨ihSeen, ihRest⟩ :=
          scanSortedSpansAux_sound rs (some s.alloc) (allT.insert s.hi s.owner)
            (if s.isWrite then writeT.insert s.hi s.owner else writeT)
            (s :: seen') hrsSorted hseenAlloc' hseenLe' (Top2.insert_covers hallT s.hi s.owner)
            hwriteCov' hscan
        refine ⟨fun p hp q hq halloc hne hw => ?_, fun p q hbef halloc hne hw => ?_⟩
        · by_cases hsame : same = true
          · rcases List.mem_cons.mp hq with rfl | hq'
            · simp only [allT, writeT, hsame, ↓reduceIte] at hok
              cases hsw : q.isWrite
              · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hok
                have hpw : p.isWrite = true := by rcases hw with hp1 | hs1; exact hp1; rw [hsw] at hs1; cases hs1
                exact writeTop.okFor_sound hwriteCov hok (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hpw⟩, rfl⟩) hne
              · simp only [hsw, ↓reduceIte] at hok
                exact allTop.okFor_sound hallCov hok (List.mem_map.mpr ⟨p, hp, rfl⟩) hne
            · exact ihSeen p (List.mem_cons_of_mem s (by simpa [seen', hsame] using hp)) q hq' halloc hne hw
          · exfalso
            have hpAlloc : p.alloc ≠ s.alloc := fun heq =>
              hsame (beq_iff_eq.mpr (by rw [hseenAlloc p hp, heq]))
            have hps := hseenLe p hp s (List.mem_cons_self ..)
            simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hps
            rcases List.mem_cons.mp hq with rfl | hq'
            · omega
            · have hsq := hsLe q hq'
              simp only [spanLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsq
              omega
        · cases hbef with
          | here hq => exact ihSeen s (List.mem_cons_self ..) q hq halloc hne hw
          | there hbef' => exact ihRest p q hbef' halloc hne hw

/-- **Soundness of `scanSortedSpans`**: if `xs` is sorted by `spanLe` and `scanSortedSpans xs = true`,
then any two spans `s1, s2 ∈ xs` on the same `alloc` with distinct `owner`s (where at least one
is a write) are strictly disjoint (`s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo`). -/
theorem scanSortedSpans_sound {xs : List SpanItem}
    (hsorted : IsSorted xs) (hscan : scanSortedSpans xs = true) :
    ∀ s1 ∈ xs, ∀ s2 ∈ xs,
      s1.alloc = s2.alloc → s1.owner ≠ s2.owner → (s1.isWrite = true ∨ s2.isWrite = true) →
      s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo := by
  have ⟨_, hbef⟩ := scanSortedSpansAux_sound xs none {} {} [] hsorted
    (by simp) (by simp) Top2.covers_nil Top2.covers_nil hscan
  intro s1 hs1 s2 hs2 halloc hne hw
  have hsne : s1 ≠ s2 := fun h => hne (congrArg SpanItem.owner h)
  rcases mem_before_or_after hs1 hs2 hsne with h12 | h21
  · exact Or.inl (hbef s1 s2 h12 halloc hne hw)
  · exact Or.inr (hbef s2 s1 h21 halloc.symm hne.symm hw.symm)

/-- **Soundness of `allDisjointSweep` (O(N log N))**: if `allDisjointSweep xs = true` on ANY
unsorted list of `SpanItem`s, then for all pairs `s1, s2 ∈ xs` on the same `alloc` with distinct
`owner`s and at least one write, their intervals `[lo, hi)` are strictly disjoint
(`s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo`). -/
theorem allDisjointSweep_sound {xs : List SpanItem} (h : allDisjointSweep xs = true) :
    ∀ s1 ∈ xs, ∀ s2 ∈ xs,
      s1.alloc = s2.alloc → s1.owner ≠ s2.owner → (s1.isWrite = true ∨ s2.isWrite = true) →
      s1.hi ≤ s2.lo ∨ s2.hi ≤ s1.lo := by
  have hsorted := sortSpans_sorted xs
  have hmain := scanSortedSpans_sound hsorted h
  intro s1 hs1 s2 hs2 halloc hne hw
  exact hmain s1 ((mem_sortSpans_iff s1 xs).mpr hs1) s2 ((mem_sortSpans_iff s2 xs).mpr hs2)
    halloc hne hw

/-- Index-pair corollary of `allDisjointSweep_sound`: if `allDisjointSweep xs = true`, then for
every pair of indices `(i, j)` into `xs` with distinct owners and at least one write on the same
allocation, `xs[i].hi ≤ xs[j].lo ∨ xs[j].hi ≤ xs[i].lo`. -/
theorem allDisjointSweep_sound_idx {xs : List SpanItem} (h : allDisjointSweep xs = true)
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length)
    (halloc : xs[i].alloc = xs[j].alloc)
    (hne : xs[i].owner ≠ xs[j].owner)
    (hw : xs[i].isWrite = true ∨ xs[j].isWrite = true) :
    xs[i].hi ≤ xs[j].lo ∨ xs[j].hi ≤ xs[i].lo :=
  allDisjointSweep_sound h xs[i] (List.getElem_mem hi) xs[j] (List.getElem_mem hj) halloc hne hw

end AIRLean.Prove.SweepDisjoint
