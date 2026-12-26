import AIRLean.Hazard.IvsDefs

/-!
# Sorted disjoint interval sets (`V53a`)

Kernel-checked invariant preservation (`WF`) and membership soundness for `Ivs` operations.
-/

namespace AIRLean.Hazard.Ivs

/-- Well-formedness from `bound`: every `(lo, hi)` has `bound ≤ lo < hi` and strict separation. -/
def WFFrom (bound : Nat) : Ivs → Prop
  | [] => True
  | (lo, hi) :: rest => bound ≤ lo ∧ lo < hi ∧ WFFrom (hi + 1) rest

/-- Canonical interval-set invariant. -/
def WF (xs : Ivs) : Prop := WFFrom 0 xs

/-- Semantic membership of byte offset `x` in interval set `xs`. -/
def mem (x : Nat) (xs : Ivs) : Prop := ∃ iv ∈ xs, iv.1 ≤ x ∧ x < iv.2

theorem wfFrom_mono {b₁ b₂ : Nat} {xs : Ivs} (h : b₁ ≤ b₂) (hw : WFFrom b₂ xs) : WFFrom b₁ xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact ⟨Nat.le_trans h hw.1, hw.2.1, hw.2.2⟩

theorem wfFrom_lt_of_mem {b : Nat} {xs : Ivs} (hw : WFFrom b xs) {iv : Iv} (hiv : iv ∈ xs) :
    b ≤ iv.1 ∧ iv.1 < iv.2 := by
  induction xs generalizing b with
  | nil => cases hiv
  | cons hd tl ih =>
    obtain ⟨h1, h2, hrest⟩ := hw
    rcases List.mem_cons.mp hiv with rfl | h'
    · exact ⟨h1, h2⟩
    · have := ih hrest h'; omega

theorem mem_ge_of_wfFrom {b x : Nat} {xs : Ivs} (hw : WFFrom b xs) (hm : mem x xs) : b ≤ x := by
  obtain ⟨iv, hiv, h1, _⟩ := hm
  have := (wfFrom_lt_of_mem hw hiv).1; omega

private theorem mem_ge_head {a b x : Nat} {rest : Ivs} (hab : a < b) (hrest : WFFrom (b + 1) rest)
    (hm : mem x ((a, b) :: rest)) : a ≤ x :=
  mem_ge_of_wfFrom (show WFFrom a ((a, b) :: rest) from ⟨Nat.le_refl a, hab, hrest⟩) hm

theorem mem_nil (x : Nat) : ¬mem x [] := by rintro ⟨_, h, _⟩; cases h

theorem mem_cons_iff (x lo hi : Nat) (rest : Ivs) :
    mem x ((lo, hi) :: rest) ↔ (lo ≤ x ∧ x < hi) ∨ mem x rest := by
  unfold mem; simp [List.mem_cons, exists_eq_or_imp]

theorem wf_empty : WF empty := trivial

theorem wf_singleton (lo hi : Nat) : WF (singleton lo hi) := by
  unfold singleton WF; split <;> first | exact ⟨Nat.zero_le _, ‹_›, trivial⟩ | trivial

theorem mem_singleton_iff (lo hi x : Nat) : mem x (singleton lo hi) ↔ lo ≤ x ∧ x < hi := by
  unfold singleton; have := mem_nil x; split <;> first | (simp only [mem_cons_iff]; grind) | grind

theorem contains_iff (xs : Ivs) (x : Nat) : contains xs x = true ↔ mem x xs := by
  unfold contains mem; simp [List.any_eq_true]

private theorem wfFrom_insertAux {b lo hi : Nat} {xs : Ivs}
    (hb : b ≤ lo) (hlt : lo < hi) (hw : WFFrom b xs) : WFFrom b (insertAux lo hi xs) := by
  induction xs generalizing b lo hi with
  | nil => exact ⟨hb, hlt, trivial⟩
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv; obtain ⟨ha, hac, hrest⟩ := hw
    simp only [insertAux]; split
    · exact ⟨hb, hlt, ‹_›, hac, hrest⟩
    · split
      · exact ⟨ha, hac, ih (by omega) hlt hrest⟩
      · exact ih (by omega) (by omega) (wfFrom_mono (by omega) hrest)

theorem wf_insert {xs : Ivs} (hw : WF xs) (lo hi : Nat) : WF (insert xs lo hi) := by
  unfold insert; split <;> first | exact wfFrom_insertAux (Nat.zero_le _) ‹_› hw | exact hw

private theorem mem_insertAux_iff (x lo hi : Nat) (hlt : lo < hi) (xs : Ivs) :
    mem x (insertAux lo hi xs) ↔ mem x xs ∨ (lo ≤ x ∧ x < hi) := by
  induction xs generalizing lo hi with
  | nil => simp only [insertAux, mem_cons_iff]; have := mem_nil x; grind
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv; simp only [insertAux]; split
    · simp only [mem_cons_iff]; grind
    · split
      · simp only [mem_cons_iff, ih lo hi hlt]; grind
      · rw [ih (min lo a) (max hi c) (by omega)]; simp only [mem_cons_iff]; grind

theorem mem_insert_iff (xs : Ivs) (lo hi x : Nat) :
    mem x (insert xs lo hi) ↔ mem x xs ∨ (lo ≤ x ∧ x < hi) := by
  unfold insert; split <;> first | exact mem_insertAux_iff x lo hi ‹_› xs | grind

private theorem wfFrom_subtractAux {bound lo hi : Nat} {xs : Ivs}
    (hlt : lo < hi) (hw : WFFrom bound xs) : WFFrom bound (subtractAux lo hi xs) := by
  induction xs generalizing bound with
  | nil => trivial
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv; obtain ⟨ha, hac, hrest⟩ := hw
    simp only [subtractAux]; split
    · exact ⟨ha, hac, hrest⟩
    · split
      · exact ⟨ha, hac, ih hrest⟩
      · have htail : ∀ b', b' ≤ min hi c →
            WFFrom b' (if hi < c then (hi, c) :: rest else subtractAux lo hi rest) := fun b' hb' => by
          split <;> first | exact ⟨by omega, ‹_›, hrest⟩ | exact wfFrom_mono (by omega) (ih hrest)
        split <;> first | exact ⟨ha, ‹_›, htail (lo + 1) (by omega)⟩ | exact htail bound (by omega)

theorem wf_subtract {xs : Ivs} (hw : WF xs) (lo hi : Nat) : WF (subtract xs lo hi) := by
  unfold subtract; split <;> first | exact wfFrom_subtractAux ‹_› hw | exact hw

private theorem mem_subtractAux_iff {bound : Nat} (x lo hi : Nat) (hlt : lo < hi)
    {xs : Ivs} (hw : WFFrom bound xs) :
    mem x (subtractAux lo hi xs) ↔ mem x xs ∧ ¬(lo ≤ x ∧ x < hi) := by
  induction xs generalizing bound with
  | nil => simp only [subtractAux]; have := mem_nil x; grind
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv; obtain ⟨ha, hac, hrest⟩ := hw
    have hge_rest : mem x rest → c + 1 ≤ x := mem_ge_of_wfFrom hrest
    simp only [subtractAux]; split
    · have hge_hd := mem_ge_head (x := x) hac hrest; grind
    · split
      · simp only [mem_cons_iff, ih hrest]; grind
      · have htail : mem x (if hi < c then (hi, c) :: rest else subtractAux lo hi rest) ↔
            ((hi ≤ x ∧ x < c) ∨ mem x rest) ∧ ¬(lo ≤ x ∧ x < hi) := by
          split <;> simp only [mem_cons_iff, ih hrest] <;> grind
        split <;> simp only [mem_cons_iff, htail] <;> grind

theorem mem_subtract_iff {xs : Ivs} (hw : WF xs) (lo hi x : Nat) :
    mem x (subtract xs lo hi) ↔ mem x xs ∧ ¬(lo ≤ x ∧ x < hi) := by
  unfold subtract; split <;> first | exact mem_subtractAux_iff x lo hi ‹_› hw | grind

theorem wf_foldl_insert {l : List Iv} {acc : Ivs} (h : WF acc) :
    WF (l.foldl (fun a iv => insert a iv.1 iv.2) acc) := by
  induction l generalizing acc with
  | nil => exact h
  | cons iv _ ih => exact ih (wf_insert h iv.1 iv.2)

theorem mem_foldl_insert_iff (l acc : Ivs) (x : Nat) :
    mem x (l.foldl (fun a iv => insert a iv.1 iv.2) acc) ↔ mem x acc ∨ mem x l := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil]; have := mem_nil x; grind
  | cons iv rest ih =>
    obtain ⟨a, b⟩ := iv; simp only [List.foldl_cons, ih, mem_insert_iff, mem_cons_iff]; grind

theorem wf_union {xs ys : Ivs} (hx : WF xs) : WF (union xs ys) := wf_foldl_insert hx

theorem mem_union_iff (xs ys : Ivs) (x : Nat) :
    mem x (union xs ys) ↔ mem x xs ∨ mem x ys := mem_foldl_insert_iff ys xs x

private theorem wfFrom_inter {bound bx by_ : Nat} {xs ys : Ivs}
    (hb : bound ≤ bx ∨ bound ≤ by_) (hx : WFFrom bx xs) (hy : WFFrom by_ ys) :
    WFFrom bound (inter xs ys) := by
  match xs, ys with
  | [], _ | _ :: _, [] => simp [inter, WFFrom]
  | (a, b) :: xs', (c, d) :: ys' =>
    have hx' := hx; have hy' := hy
    obtain ⟨ha, hab, hxs'⟩ := hx; obtain ⟨hc, hcd, hys'⟩ := hy
    simp only [inter]; split
    · exact wfFrom_inter (hb.imp (by omega) id) hxs' hy'
    · split
      · exact wfFrom_inter (hb.imp id (by omega)) hx' hys'
      · have hlt : max a c < min b d := by omega
        simp only [hlt, ite_true]
        refine ⟨by omega, hlt, ?_⟩
        split
        · rw [show min b d = b by omega]; exact wfFrom_inter (Or.inl (Nat.le_refl _)) hxs' hy'
        · rw [show min b d = d by omega]; exact wfFrom_inter (Or.inr (Nat.le_refl _)) hx' hys'

theorem wf_inter {xs ys : Ivs} (hx : WF xs) (hy : WF ys) : WF (inter xs ys) :=
  wfFrom_inter (Or.inl (Nat.le_refl 0)) hx hy

private theorem mem_inter_iff_aux {bx by_ : Nat} {xs ys : Ivs}
    (hx : WFFrom bx xs) (hy : WFFrom by_ ys) (x : Nat) :
    mem x (inter xs ys) ↔ mem x xs ∧ mem x ys := by
  match xs, ys with
  | [], _ | _ :: _, [] => simp only [inter]; have := mem_nil x; grind
  | (a, b) :: xs', (c, d) :: ys' =>
    have hx' := hx; have hy' := hy
    obtain ⟨ha, hab, hxs'⟩ := hx; obtain ⟨hc, hcd, hys'⟩ := hy
    have hge_x := mem_ge_head (x := x) hab hxs'
    have hge_y := mem_ge_head (x := x) hcd hys'
    have hge_xs' : mem x xs' → b + 1 ≤ x := mem_ge_of_wfFrom hxs'
    have hge_ys' : mem x ys' → d + 1 ≤ x := mem_ge_of_wfFrom hys'
    simp only [inter]; split
    · simp only [mem_inter_iff_aux hxs' hy', mem_cons_iff]; grind
    · split
      · simp only [mem_inter_iff_aux hx' hys', mem_cons_iff]; grind
      · have hlt : max a c < min b d := by omega
        simp only [hlt, ite_true]; split <;>
          simp only [mem_inter_iff_aux hxs' hy', mem_inter_iff_aux hx' hys', mem_cons_iff] <;> grind

theorem mem_inter_iff {xs ys : Ivs} (hx : WF xs) (hy : WF ys) (x : Nat) :
    mem x (inter xs ys) ↔ mem x xs ∧ mem x ys := mem_inter_iff_aux hx hy x

private theorem overlaps_eq_not_inter_isEmpty {bx by_ : Nat} {xs ys : Ivs}
    (hx : WFFrom bx xs) (hy : WFFrom by_ ys) :
    overlaps xs ys = !(inter xs ys).isEmpty := by
  match xs, ys with
  | [], _ | _ :: _, [] => simp [overlaps, inter]
  | (a, b) :: xs', (c, d) :: ys' =>
    have hx' := hx; have hy' := hy
    obtain ⟨_, hab, hxs'⟩ := hx; obtain ⟨_, hcd, hys'⟩ := hy
    simp only [overlaps, inter]; split
    · exact overlaps_eq_not_inter_isEmpty hxs' hy'
    · split
      · exact overlaps_eq_not_inter_isEmpty hx' hys'
      · simp only [show max a c < min b d by omega, ite_true, List.isEmpty_cons, Bool.not_false]

theorem overlaps_iff {xs ys : Ivs} (hx : WF xs) (hy : WF ys) :
    overlaps xs ys = true ↔ ∃ x, mem x xs ∧ mem x ys := by
  rw [overlaps_eq_not_inter_isEmpty hx hy]
  have hwf := wf_inter hx hy
  cases h : inter xs ys with
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff, not_exists]
    intro x ⟨hx1, hy1⟩; exact mem_nil x (h ▸ (mem_inter_iff hx hy x).mpr ⟨hx1, hy1⟩)
  | cons iv rest =>
    rw [h] at hwf; simp only [List.isEmpty_cons, Bool.not_false, true_iff]
    exact ⟨iv.1, (mem_inter_iff hx hy iv.1).mp (h ▸ (mem_cons_iff ..).mpr (Or.inl ⟨Nat.le_refl _, hwf.2.1⟩))⟩

theorem wf_ofRuns (rs : Array (Nat × Nat)) : WF (ofRuns rs) := by
  unfold ofRuns; rw [← Array.foldl_toList]; exact wf_foldl_insert wf_empty

end AIRLean.Hazard.Ivs
