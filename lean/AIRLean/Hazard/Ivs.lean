/-!
# Sorted disjoint interval sets (`V53a`)

A canonical sorted, disjoint, coalesced set of non-empty half-open byte intervals `[lo, hi)`
(`Ivs`) with kernel-checked invariant preservation (`WF`) and membership soundness for:
* `empty`, `singleton`
* `contains` (`contains_iff`)
* `insert` (`wf_insert`, `mem_insert_iff`)
* `subtract` (`wf_subtract`, `mem_subtract_iff`)
* `overlaps` (`overlaps_iff`)
* `inter` (`wf_inter`, `mem_inter_iff`)
* `union` (`wf_union`, `mem_union_iff`)

Wired into `AIRLean.HazardUnwritten` for interval-based unwritten-byte set operations.
-/

namespace AIRLean.Hazard.Ivs

/-- A half-open byte interval `[lo, hi)`. -/
abbrev Iv := Nat × Nat

/-- Sorted, disjoint, non-adjacent non-empty half-open intervals `[lo, hi)`. -/
abbrev Ivs := List Iv

/-- Well-formedness from lower bound `bound`: every `(lo, hi)` has `bound ≤ lo < hi`, and
consecutive intervals are strictly separated (`hi + 1 ≤ nextLo`, so neither overlapping nor
adjacent). -/
def WFFrom (bound : Nat) : Ivs → Prop
  | [] => True
  | (lo, hi) :: rest => bound ≤ lo ∧ lo < hi ∧ WFFrom (hi + 1) rest

/-- Canonical interval-set invariant. -/
def WF (xs : Ivs) : Prop := WFFrom 0 xs

/-- Semantic membership of byte offset `x` in interval set `xs`. -/
def mem (x : Nat) (xs : Ivs) : Prop :=
  ∃ iv ∈ xs, iv.1 ≤ x ∧ x < iv.2

theorem wfFrom_mono {b₁ b₂ : Nat} {xs : Ivs} (h : b₁ ≤ b₂) (hw : WFFrom b₂ xs) :
    WFFrom b₁ xs := by
  cases xs with
  | nil => trivial
  | cons iv rest =>
    obtain ⟨lo, hi⟩ := iv
    exact ⟨Nat.le_trans h hw.1, hw.2.1, hw.2.2⟩

theorem mem_ge_of_wfFrom {b x : Nat} {xs : Ivs} (hw : WFFrom b xs) (hm : mem x xs) :
    b ≤ x := by
  induction xs generalizing b with
  | nil => obtain ⟨_, h, _⟩ := hm; cases h
  | cons iv rest ih =>
    obtain ⟨lo, hi⟩ := iv
    obtain ⟨hlo, hlt, hrest⟩ := hw
    obtain ⟨iv', hmem, h1, h2⟩ := hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · omega
    · have := ih hrest ⟨iv', hmem', h1, h2⟩
      omega

theorem mem_nil (x : Nat) : ¬mem x [] := by
  rintro ⟨_, h, _⟩; cases h

theorem mem_cons_iff (x lo hi : Nat) (rest : Ivs) :
    mem x ((lo, hi) :: rest) ↔ (lo ≤ x ∧ x < hi) ∨ mem x rest := by
  constructor
  · rintro ⟨iv, hmem, h1, h2⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨iv, hmem', h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨iv, hmem, h1, h2⟩)
    · exact ⟨(lo, hi), List.mem_cons_self .., h1, h2⟩
    · exact ⟨iv, List.mem_cons_of_mem _ hmem, h1, h2⟩

/-! ## Constructors and membership -/

def empty : Ivs := []

def singleton (lo hi : Nat) : Ivs :=
  if lo < hi then [(lo, hi)] else []

theorem wf_empty : WF empty := trivial

theorem wf_singleton (lo hi : Nat) : WF (singleton lo hi) := by
  unfold singleton WF
  split
  · next h => exact ⟨Nat.zero_le _, h, trivial⟩
  · trivial

def contains (xs : Ivs) (x : Nat) : Bool :=
  xs.any fun iv => decide (iv.1 ≤ x ∧ x < iv.2)

theorem contains_iff (xs : Ivs) (x : Nat) : contains xs x = true ↔ mem x xs := by
  unfold contains mem
  simp [List.any_eq_true]

/-! ## Insert (with coalescing) -/

private def insertAux (lo hi : Nat) : Ivs → Ivs
  | [] => [(lo, hi)]
  | (a, b) :: rest =>
    if hi < a then (lo, hi) :: (a, b) :: rest
    else if b < lo then (a, b) :: insertAux lo hi rest
    else insertAux (min lo a) (max hi b) rest

/-- Insert half-open interval `[lo, hi)` into `xs`, preserving canonical order and coalescing
overlapping or adjacent intervals. -/
def insert (xs : Ivs) (lo hi : Nat) : Ivs :=
  if lo < hi then insertAux lo hi xs else xs

private theorem wfFrom_insertAux {b lo hi : Nat} {xs : Ivs}
    (hb : b ≤ lo) (hlt : lo < hi) (hw : WFFrom b xs) :
    WFFrom b (insertAux lo hi xs) := by
  induction xs generalizing b lo hi with
  | nil => exact ⟨hb, hlt, trivial⟩
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv
    obtain ⟨ha, hac, hrest⟩ := hw
    simp only [insertAux]
    split
    · next h1 => exact ⟨hb, hlt, h1, hac, hrest⟩
    · next h1 =>
      split
      · next h2 =>
        refine ⟨ha, hac, ih (by omega) hlt hrest⟩
      · next h2 =>
        exact ih (by omega) (by omega) (wfFrom_mono (by omega) hrest)

theorem wf_insert {xs : Ivs} (hw : WF xs) (lo hi : Nat) : WF (insert xs lo hi) := by
  unfold insert
  split
  · next hlt => exact wfFrom_insertAux (Nat.zero_le _) hlt hw
  · exact hw

private theorem mem_insertAux_iff (x lo hi : Nat) (hlt : lo < hi) (xs : Ivs) :
    mem x (insertAux lo hi xs) ↔ mem x xs ∨ (lo ≤ x ∧ x < hi) := by
  induction xs generalizing lo hi with
  | nil =>
    simp only [insertAux, mem_cons_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact absurd h (mem_nil x)
    · rintro (h | h)
      · exact absurd h (mem_nil x)
      · exact Or.inl h
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv
    simp only [insertAux]
    split
    · simp only [mem_cons_iff]
      constructor
      · rintro (h | h | h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
    · next h1 =>
      split
      · simp only [mem_cons_iff, ih lo hi hlt]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · next h2 =>
        rw [ih (min lo a) (max hi c) (by omega)]
        simp only [mem_cons_iff]
        constructor
        · rintro (h | ⟨hlo, hhi⟩)
          · exact Or.inl (Or.inr h)
          · by_cases hax : a ≤ x ∧ x < c
            · exact Or.inl (Or.inl hax)
            · exact Or.inr ⟨by omega, by omega⟩
        · rintro ((⟨h1', h2'⟩ | h) | ⟨h1', h2'⟩)
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega⟩

theorem mem_insert_iff (xs : Ivs) (lo hi x : Nat) :
    mem x (insert xs lo hi) ↔ mem x xs ∨ (lo ≤ x ∧ x < hi) := by
  unfold insert
  split
  · next hlt => exact mem_insertAux_iff x lo hi hlt xs
  · next hge =>
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · omega

/-! ## Subtract -/

private def subtractAux (lo hi : Nat) : Ivs → Ivs
  | [] => []
  | (a, b) :: rest =>
    if hi ≤ a then (a, b) :: rest
    else if b ≤ lo then (a, b) :: subtractAux lo hi rest
    else
      let tail := if hi < b then (hi, b) :: rest else subtractAux lo hi rest
      if a < lo then (a, lo) :: tail else tail

/-- Remove half-open interval `[lo, hi)` from `xs`. -/
def subtract (xs : Ivs) (lo hi : Nat) : Ivs :=
  if lo < hi then subtractAux lo hi xs else xs

private theorem wfFrom_subtractAux {bound lo hi : Nat} {xs : Ivs}
    (hlt : lo < hi) (hw : WFFrom bound xs) :
    WFFrom bound (subtractAux lo hi xs) := by
  induction xs generalizing bound with
  | nil => trivial
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv
    obtain ⟨ha, hac, hrest⟩ := hw
    simp only [subtractAux]
    split
    · exact ⟨ha, hac, hrest⟩
    · next h1 =>
      split
      · exact ⟨ha, hac, ih hrest⟩
      · next h2 =>
        split
        · next halo =>
          refine ⟨ha, halo, ?_⟩
          split
          · next hhic => exact ⟨by omega, hhic, hrest⟩
          · exact wfFrom_mono (by omega) (ih hrest)
        · next hge =>
          split
          · next hhic => exact ⟨by omega, hhic, hrest⟩
          · exact wfFrom_mono (by omega) (ih hrest)

theorem wf_subtract {xs : Ivs} (hw : WF xs) (lo hi : Nat) : WF (subtract xs lo hi) := by
  unfold subtract
  split
  · next hlt => exact wfFrom_subtractAux hlt hw
  · exact hw

private theorem mem_subtractAux_iff {bound : Nat} (x lo hi : Nat) (hlt : lo < hi)
    {xs : Ivs} (hw : WFFrom bound xs) :
    mem x (subtractAux lo hi xs) ↔ mem x xs ∧ ¬(lo ≤ x ∧ x < hi) := by
  induction xs generalizing bound with
  | nil =>
    simp only [subtractAux]
    constructor
    · intro h; exact absurd h (mem_nil x)
    · rintro ⟨h, _⟩; exact absurd h (mem_nil x)
  | cons iv rest ih =>
    obtain ⟨a, c⟩ := iv
    obtain ⟨ha, hac, hrest⟩ := hw
    simp only [subtractAux]
    split
    · next hhia =>
      constructor
      · intro h
        have hge : a ≤ x :=
          mem_ge_of_wfFrom (show WFFrom a ((a, c) :: rest) from ⟨Nat.le_refl a, hac, hrest⟩) h
        exact ⟨h, by omega⟩
      · exact And.left
    · next h1 =>
      split
      · next hclo =>
        simp only [mem_cons_iff, ih hrest]
        constructor
        · rintro (⟨hax, hxc⟩ | ⟨hr, hnot⟩)
          · exact ⟨Or.inl ⟨hax, hxc⟩, by omega⟩
          · exact ⟨Or.inr hr, hnot⟩
        · rintro ⟨hax | hr, hnot⟩
          · exact Or.inl hax
          · exact Or.inr ⟨hr, hnot⟩
      · next h2 =>
        have htail : mem x (if hi < c then (hi, c) :: rest else subtractAux lo hi rest) ↔
            ((hi ≤ x ∧ x < c) ∨ mem x rest) ∧ ¬(lo ≤ x ∧ x < hi) := by
          split
          · next hhic =>
            simp only [mem_cons_iff]
            constructor
            · rintro (⟨h1', h2'⟩ | hr)
              · exact ⟨Or.inl ⟨h1', h2'⟩, by omega⟩
              · have hge := mem_ge_of_wfFrom hrest hr
                exact ⟨Or.inr hr, by omega⟩
            · rintro ⟨h | hr, _⟩
              · exact Or.inl h
              · exact Or.inr hr
          · next hgec =>
            rw [ih hrest]
            constructor
            · rintro ⟨hr, hnot⟩; exact ⟨Or.inr hr, hnot⟩
            · rintro ⟨⟨hy1, hy2⟩ | hr, hnot⟩
              · omega
              · exact ⟨hr, hnot⟩
        by_cases halo : a < lo
        · simp only [halo, ite_true, mem_cons_iff, htail]
          constructor
          · rintro (⟨hax, hxlo⟩ | ⟨⟨h1', h2'⟩ | hr, hnot⟩)
            · exact ⟨Or.inl ⟨hax, by omega⟩, by omega⟩
            · exact ⟨Or.inl ⟨by omega, h2'⟩, hnot⟩
            · exact ⟨Or.inr hr, hnot⟩
          · rintro ⟨⟨hax, hxc⟩ | hr, hnot⟩
            · by_cases hxlo : x < lo
              · exact Or.inl ⟨hax, hxlo⟩
              · exact Or.inr ⟨Or.inl ⟨by omega, hxc⟩, hnot⟩
            · exact Or.inr ⟨Or.inr hr, hnot⟩
        · simp only [halo, ite_false, mem_cons_iff, htail]
          constructor
          · rintro ⟨⟨h1', h2'⟩ | hr, hnot⟩
            · exact ⟨Or.inl ⟨by omega, h2'⟩, hnot⟩
            · exact ⟨Or.inr hr, hnot⟩
          · rintro ⟨⟨hax, hxc⟩ | hr, hnot⟩
            · exact ⟨Or.inl ⟨by omega, hxc⟩, hnot⟩
            · exact ⟨Or.inr hr, hnot⟩

theorem mem_subtract_iff {xs : Ivs} (hw : WF xs) (lo hi x : Nat) :
    mem x (subtract xs lo hi) ↔ mem x xs ∧ ¬(lo ≤ x ∧ x < hi) := by
  unfold subtract
  split
  · next hlt => exact mem_subtractAux_iff x lo hi hlt hw
  · next hge =>
    constructor
    · intro h; exact ⟨h, by omega⟩
    · exact And.left

/-! ## Union, Overlap, and Intersection -/

/-- Set union of two interval sets. -/
def union (xs ys : Ivs) : Ivs :=
  ys.foldl (fun acc iv => insert acc iv.1 iv.2) xs

theorem wf_union {xs ys : Ivs} (hx : WF xs) : WF (union xs ys) := by
  unfold union
  induction ys generalizing xs with
  | nil => exact hx
  | cons iv rest ih => exact ih (wf_insert hx iv.1 iv.2)

theorem mem_union_iff (xs ys : Ivs) (x : Nat) :
    mem x (union xs ys) ↔ mem x xs ∨ mem x ys := by
  unfold union
  induction ys generalizing xs with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h (mem_nil x)
  | cons iv rest ih =>
    obtain ⟨a, b⟩ := iv
    simp only [List.foldl_cons, ih, mem_insert_iff, mem_cons_iff]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- Linear-time overlap check between two canonical interval sets. -/
def overlaps : Ivs → Ivs → Bool
  | [], _ => false
  | _, [] => false
  | (a, b) :: xs, (c, d) :: ys =>
    if b ≤ c then overlaps xs ((c, d) :: ys)
    else if d ≤ a then overlaps ((a, b) :: xs) ys
    else true

private theorem overlaps_iff_aux {bx by_ : Nat} {xs ys : Ivs}
    (hx : WFFrom bx xs) (hy : WFFrom by_ ys) :
    overlaps xs ys = true ↔ ∃ x, mem x xs ∧ mem x ys := by
  match xs, ys with
  | [], _ =>
    simp only [overlaps, Bool.false_eq_true, false_iff]
    rintro ⟨x, h, _⟩; exact mem_nil x h
  | _ :: _, [] =>
    simp only [overlaps, Bool.false_eq_true, false_iff]
    rintro ⟨x, _, h⟩; exact mem_nil x h
  | (a, b) :: xs', (c, d) :: ys' =>
    have hx' := hx
    have hy' := hy
    obtain ⟨ha, hab, hxs'⟩ := hx
    obtain ⟨hc, hcd, hys'⟩ := hy
    simp only [overlaps]
    split
    · next hbc =>
      rw [overlaps_iff_aux hxs' hy']
      constructor
      · rintro ⟨x, hx1, hy1⟩
        exact ⟨x, (mem_cons_iff ..).mpr (Or.inr hx1), hy1⟩
      · rintro ⟨x, hx1, hy1⟩
        rcases (mem_cons_iff ..).mp hx1 with ⟨h1, h2⟩ | hx''
        · have hge :=
            mem_ge_of_wfFrom (show WFFrom c ((c, d) :: ys') from ⟨Nat.le_refl c, hcd, hys'⟩) hy1
          omega
        · exact ⟨x, hx'', hy1⟩
    · next hnotbc =>
      split
      · next hda =>
        rw [overlaps_iff_aux hx' hys']
        constructor
        · rintro ⟨x, hx1, hy1⟩
          exact ⟨x, hx1, (mem_cons_iff ..).mpr (Or.inr hy1)⟩
        · rintro ⟨x, hx1, hy1⟩
          rcases (mem_cons_iff ..).mp hy1 with ⟨h1, h2⟩ | hy''
          · have hge :=
              mem_ge_of_wfFrom (show WFFrom a ((a, b) :: xs') from ⟨Nat.le_refl a, hab, hxs'⟩) hx1
            omega
          · exact ⟨x, hx1, hy''⟩
      · next hnotda =>
        simp only [true_iff]
        refine ⟨max a c, (mem_cons_iff ..).mpr (Or.inl ⟨by omega, by omega⟩),
          (mem_cons_iff ..).mpr (Or.inl ⟨by omega, by omega⟩)⟩

theorem overlaps_iff {xs ys : Ivs} (hx : WF xs) (hy : WF ys) :
    overlaps xs ys = true ↔ ∃ x, mem x xs ∧ mem x ys :=
  overlaps_iff_aux hx hy

/-- Linear-time intersection of two canonical interval sets. -/
def inter : Ivs → Ivs → Ivs
  | [], _ => []
  | _, [] => []
  | (a, b) :: xs, (c, d) :: ys =>
    if b ≤ c then inter xs ((c, d) :: ys)
    else if d ≤ a then inter ((a, b) :: xs) ys
    else
      let lo := max a c
      let hi := min b d
      let rest := if b ≤ d then inter xs ((c, d) :: ys) else inter ((a, b) :: xs) ys
      if lo < hi then (lo, hi) :: rest else rest

private theorem wfFrom_inter {bound bx by_ : Nat} {xs ys : Ivs}
    (hb : bound ≤ bx ∨ bound ≤ by_)
    (hx : WFFrom bx xs) (hy : WFFrom by_ ys) :
    WFFrom bound (inter xs ys) := by
  match xs, ys with
  | [], _ => simp [inter, WFFrom]
  | _ :: _, [] => simp [inter, WFFrom]
  | (a, b) :: xs', (c, d) :: ys' =>
    have hx' := hx
    have hy' := hy
    obtain ⟨ha, hab, hxs'⟩ := hx
    obtain ⟨hc, hcd, hys'⟩ := hy
    simp only [inter]
    split
    · have hb' : bound ≤ b + 1 ∨ bound ≤ by_ := by
        rcases hb with h | h
        · exact Or.inl (by omega)
        · exact Or.inr h
      exact wfFrom_inter hb' hxs' hy'
    · next hnotbc =>
      split
      · have hb' : bound ≤ bx ∨ bound ≤ d + 1 := by
          rcases hb with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        exact wfFrom_inter hb' hx' hys'
      · next hnotda =>
        have hlt : max a c < min b d := by omega
        simp only [hlt, ite_true]
        refine ⟨by rcases hb with h | h <;> omega, hlt, ?_⟩
        split
        · next hbd =>
          have hmin : min b d = b := by omega
          rw [hmin]
          exact wfFrom_inter (Or.inl (Nat.le_refl _)) hxs' hy'
        · next hdb =>
          have hmin : min b d = d := by omega
          rw [hmin]
          exact wfFrom_inter (Or.inr (Nat.le_refl _)) hx' hys'

theorem wf_inter {xs ys : Ivs} (hx : WF xs) (hy : WF ys) : WF (inter xs ys) :=
  wfFrom_inter (Or.inl (Nat.le_refl 0)) hx hy

private theorem mem_inter_iff_aux {bx by_ : Nat} {xs ys : Ivs}
    (hx : WFFrom bx xs) (hy : WFFrom by_ ys) (x : Nat) :
    mem x (inter xs ys) ↔ mem x xs ∧ mem x ys := by
  match xs, ys with
  | [], _ =>
    simp only [inter]
    constructor
    · intro h; exact absurd h (mem_nil x)
    · rintro ⟨h, _⟩; exact absurd h (mem_nil x)
  | _ :: _, [] =>
    simp only [inter]
    constructor
    · intro h; exact absurd h (mem_nil x)
    · rintro ⟨_, h⟩; exact absurd h (mem_nil x)
  | (a, b) :: xs', (c, d) :: ys' =>
    have hx' := hx
    have hy' := hy
    obtain ⟨ha, hab, hxs'⟩ := hx
    obtain ⟨hc, hcd, hys'⟩ := hy
    simp only [inter]
    split
    · next hbc =>
      rw [mem_inter_iff_aux hxs' hy']
      constructor
      · rintro ⟨hx1, hy1⟩; exact ⟨(mem_cons_iff ..).mpr (Or.inr hx1), hy1⟩
      · rintro ⟨hx1, hy1⟩
        rcases (mem_cons_iff ..).mp hx1 with ⟨h1, h2⟩ | hx''
        · have hge :=
            mem_ge_of_wfFrom (show WFFrom c ((c, d) :: ys') from ⟨Nat.le_refl c, hcd, hys'⟩) hy1
          omega
        · exact ⟨hx'', hy1⟩
    · next hnotbc =>
      split
      · next hda =>
        rw [mem_inter_iff_aux hx' hys']
        constructor
        · rintro ⟨hx1, hy1⟩; exact ⟨hx1, (mem_cons_iff ..).mpr (Or.inr hy1)⟩
        · rintro ⟨hx1, hy1⟩
          rcases (mem_cons_iff ..).mp hy1 with ⟨h1, h2⟩ | hy''
          · have hge :=
              mem_ge_of_wfFrom (show WFFrom a ((a, b) :: xs') from ⟨Nat.le_refl a, hab, hxs'⟩) hx1
            omega
          · exact ⟨hx1, hy''⟩
      · next hnotda =>
        have hlt : max a c < min b d := by omega
        simp only [hlt, ite_true]
        rw [mem_cons_iff]
        split
        · next hbd =>
          rw [mem_inter_iff_aux hxs' hy']
          constructor
          · rintro (⟨h1, h2⟩ | ⟨hx1, hy1⟩)
            · exact ⟨(mem_cons_iff ..).mpr (Or.inl ⟨by omega, by omega⟩),
                     (mem_cons_iff ..).mpr (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨(mem_cons_iff ..).mpr (Or.inr hx1), hy1⟩
          · rintro ⟨hx1, hy1⟩
            rcases (mem_cons_iff ..).mp hx1 with ⟨h1, h2⟩ | hx''
            · rcases (mem_cons_iff ..).mp hy1 with ⟨h3, h4⟩ | hy''
              · exact Or.inl ⟨by omega, by omega⟩
              · have hge := mem_ge_of_wfFrom hys' hy''; omega
            · exact Or.inr ⟨hx'', hy1⟩
        · next hdb =>
          rw [mem_inter_iff_aux hx' hys']
          constructor
          · rintro (⟨h1, h2⟩ | ⟨hx1, hy1⟩)
            · exact ⟨(mem_cons_iff ..).mpr (Or.inl ⟨by omega, by omega⟩),
                     (mem_cons_iff ..).mpr (Or.inl ⟨by omega, by omega⟩)⟩
            · exact ⟨hx1, (mem_cons_iff ..).mpr (Or.inr hy1)⟩
          · rintro ⟨hx1, hy1⟩
            rcases (mem_cons_iff ..).mp hy1 with ⟨h3, h4⟩ | hy''
            · rcases (mem_cons_iff ..).mp hx1 with ⟨h1, h2⟩ | hx''
              · exact Or.inl ⟨by omega, by omega⟩
              · have hge := mem_ge_of_wfFrom hxs' hx''; omega
            · exact Or.inr ⟨hx1, hy''⟩

theorem mem_inter_iff {xs ys : Ivs} (hx : WF xs) (hy : WF ys) (x : Nat) :
    mem x (inter xs ys) ↔ mem x xs ∧ mem x ys :=
  mem_inter_iff_aux hx hy x

/-! ## Conversion helpers for `HazardUnwritten` -/

/-- Build a canonical `Ivs` from an array of `[lo, hi)` runs. -/
def ofRuns (rs : Array (Nat × Nat)) : Ivs :=
  rs.foldl (fun acc (lo, hi) => insert acc lo hi) []

theorem wf_ofRuns (rs : Array (Nat × Nat)) : WF (ofRuns rs) := by
  unfold ofRuns
  rw [← Array.foldl_toList]
  suffices ∀ (l : List (Nat × Nat)) (acc : Ivs), WF acc →
      WF (l.foldl (fun a iv => insert a iv.1 iv.2) acc) from this rs.toList [] wf_empty
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons iv rest ih => intro acc h; exact ih _ (wf_insert h iv.1 iv.2)

/-- Convert a canonical `Ivs` to an array of `[lo, hi)` runs. -/
def toRuns (xs : Ivs) : Array (Nat × Nat) := xs.toArray

/-- Shift every interval in `xs` by signed offset `delta`, dropping any part below 0. -/
def shift (xs : Ivs) (delta : Int) : Ivs :=
  xs.foldl (fun acc (lo, hi) =>
    let lo' := max 0 ((lo : Int) + delta)
    let hi' := max 0 ((hi : Int) + delta)
    insert acc lo'.toNat hi'.toNat) []

end AIRLean.Hazard.Ivs
