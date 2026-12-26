/-! Symbolic address disjointness algebra (`SegmentCensus`): `BoundedPtr`, `AffineDomain` hull &
GCD congruence separation, `TensorPropertyFact` indirect slot & `TwoDigits` KV-cache separation. -/

namespace AIRLean.Prove.SegmentCensus

def IntervalsDisjoint (lo1 len1 lo2 len2 : Nat) : Prop :=
  ∀ addr, ¬ ((lo1 ≤ addr ∧ addr < lo1 + len1) ∧ (lo2 ≤ addr ∧ addr < lo2 + len2))

structure BoundedPtr where
  alloc : Nat
  base : Nat
  extent : Nat
  deriving BEq, Repr, Inhabited, DecidableEq

def BoundedPtr.inBounds (p : BoundedPtr) (off size : Nat) : Prop := off + size ≤ p.extent
def BoundedPtr.contains (p : BoundedPtr) (alloc addr : Nat) : Prop := p.alloc = alloc ∧ p.base ≤ addr ∧ addr < p.base + p.extent

theorem BoundedPtr.inBounds_contains {p : BoundedPtr} {off size addr : Nat}
    (hb : p.inBounds off size) (haddr : p.base + off ≤ addr ∧ addr < p.base + off + size) :
    p.contains p.alloc addr := by
  unfold BoundedPtr.inBounds at hb; exact ⟨rfl, by omega, by omega⟩

def boundedPtrDisjointB (p q : BoundedPtr) : Bool :=
  (p.alloc != q.alloc) || (p.extent == 0) || (q.extent == 0) ||
  (p.base + p.extent ≤ q.base) || (q.base + q.extent ≤ p.base)

private theorem spanDisjoint_false {a1 lo1 hi1 a2 lo2 hi2 alloc addr : Nat} {e1 e2 : Bool}
    (h : (a1 != a2 || e1 || e2 || hi1 ≤ lo2 || hi2 ≤ lo1) = true)
    (h1 : a1 = alloc ∧ e1 = false ∧ lo1 ≤ addr ∧ addr < hi1)
    (h2 : a2 = alloc ∧ e2 = false ∧ lo2 ≤ addr ∧ addr < hi2) : False := by
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ((((hne | he1) | he2) | h12) | h21) <;> first | omega | simp_all

theorem boundedPtrDisjointB_contains_false (p q : BoundedPtr) (h : boundedPtrDisjointB p q = true)
    {alloc addr : Nat} (ha : p.contains alloc addr) (hb : q.contains alloc addr) : False := by
  obtain ⟨ha1, ha2, ha3⟩ := ha; obtain ⟨hb1, hb2, hb3⟩ := hb
  exact spanDisjoint_false h ⟨ha1, beq_eq_false_iff_ne.mpr (by omega), ha2, ha3⟩
    ⟨hb1, beq_eq_false_iff_ne.mpr (by omega), hb2, hb3⟩

theorem boundedPtrDisjointB_sound (p q : BoundedPtr) (h : boundedPtrDisjointB p q = true)
    {offP sizeP offQ sizeQ addr : Nat} (hp : p.inBounds offP sizeP) (hq : q.inBounds offQ sizeQ)
    (ha : p.base + offP ≤ addr ∧ addr < p.base + offP + sizeP)
    (hb : q.base + offQ ≤ addr ∧ addr < q.base + offQ + sizeQ) : p.alloc ≠ q.alloc := fun heq =>
  boundedPtrDisjointB_contains_false p q h (p.inBounds_contains hp ha) (heq ▸ q.inBounds_contains hq hb)

structure AffineDomain where
  alloc : Nat
  base : Nat
  stride : Nat
  count : Nat
  elemBytes : Nat
  deriving BEq, Repr, Inhabited, DecidableEq

def AffineDomain.mem (d : AffineDomain) (alloc addr : Nat) : Prop :=
  d.alloc = alloc ∧ ∃ i byteOff, i < d.count ∧ byteOff < d.elemBytes ∧ addr = d.base + d.stride * i + byteOff

def AffineDomain.isEmpty (d : AffineDomain) : Bool := d.count == 0 || d.elemBytes == 0
def AffineDomain.hullMin (d : AffineDomain) : Nat := d.base
def AffineDomain.hullMax (d : AffineDomain) : Nat :=
  if d.isEmpty then d.base else d.base + d.stride * (d.count - 1) + d.elemBytes

theorem AffineDomain.mem_bounds {d : AffineDomain} {alloc addr : Nat} (h : d.mem alloc addr) :
    d.alloc = alloc ∧ d.isEmpty = false ∧ d.hullMin ≤ addr ∧ addr < d.hullMax := by
  rcases h with ⟨halloc, i, byteOff, hi, hb, rfl⟩
  have hne : d.isEmpty = false := by simp only [AffineDomain.isEmpty, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
  have hmul := Nat.mul_le_mul_left d.stride (show i ≤ d.count - 1 by omega)
  exact ⟨halloc, hne, by unfold AffineDomain.hullMin; omega, by simp only [AffineDomain.hullMax, hne, Bool.false_eq_true, ↓reduceIte]; omega⟩

def hullDisjointB (a b : AffineDomain) : Bool :=
  a.isEmpty || b.isEmpty || (a.alloc != b.alloc) || (a.hullMax ≤ b.hullMin) || (b.hullMax ≤ a.hullMin)

theorem hullDisjointB_sound (a b : AffineDomain) (h : hullDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False :=
  spanDisjoint_false (by simp only [hullDisjointB, Bool.or_eq_true] at h ⊢; grind) (a.mem_bounds ha) (b.mem_bounds hb)

def gcdDisjointB (a b : AffineDomain) : Bool :=
  if a.alloc != b.alloc then false
  else
    let g := Nat.gcd a.stride b.stride
    if g == 0 then false
    else if a.elemBytes == 0 || b.elemBytes == 0 then true
    else
      let delta := (b.base % g + g - a.base % g) % g
      a.elemBytes ≤ delta && delta + b.elemBytes ≤ g

private theorem add_mod_eq_of_dvd {x s i d g : Nat} (hg : g ∣ s) : (x + s * i + d) % g = (x + d) % g := by
  rcases hg with ⟨k, rfl⟩
  rw [show x + g * k * i + d = (x + d) + g * (k * i) by have := Nat.mul_assoc g k i; omega, Nat.add_mul_mod_self_left]

theorem gcdDisjointB_iff_mod (a b : AffineDomain) (halloc : a.alloc = b.alloc)
    (hg : 0 < Nat.gcd a.stride b.stride) :
    gcdDisjointB a b = true ↔
      ∀ da db, da < a.elemBytes → db < b.elemBytes →
        (a.base + da) % Nat.gcd a.stride b.stride ≠ (b.base + db) % Nat.gcd a.stride b.stride := by
  simp only [gcdDisjointB, show (a.alloc != b.alloc) = false by simp [halloc],
    show (Nat.gcd a.stride b.stride == 0) = false by simp [Nat.ne_of_gt hg], Bool.false_eq_true, ↓reduceIte]
  by_cases hempty : a.elemBytes = 0 ∨ b.elemBytes = 0
  · simp only [show (a.elemBytes == 0 || b.elemBytes == 0) = true by simp [hempty], ↓reduceIte, true_iff]
    intro da db hda hdb; rcases hempty with h | h <;> omega
  · simp only [show (a.elemBytes == 0 || b.elemBytes == 0) = false by simp; omega,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    generalize Nat.gcd a.stride b.stride = g at hg ⊢
    let delta := (b.base % g + g - a.base % g) % g
    have hdeltaLt : delta < g := Nat.mod_lt _ hg
    have hra := Nat.mod_lt a.base hg; have hrb := Nat.mod_lt b.base hg
    have hdb_eq : (a.base % g + delta) % g = b.base % g := by
      simp only [delta, Nat.add_mod_mod]
      rw [show a.base % g + (b.base % g + g - a.base % g) = b.base % g + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrb]
    have key : ∀ da db, (a.base + da) % g = (b.base + db) % g ↔ da % g = (delta + db) % g := fun da db => by
      have hB : (b.base + db) % g = (a.base + (delta + db)) % g := by
        rw [Nat.add_mod b.base, ← hdb_eq, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc (a.base % g), Nat.mod_add_mod]
      rw [hB]; constructor
      · intro h
        have cancel : ∀ x, ((a.base + x) % g + (g - a.base % g)) % g = x % g := fun x => by
          rw [Nat.mod_add_mod, show a.base + x + (g - a.base % g) = x + g * (a.base / g + 1) by
            have := Nat.div_add_mod a.base g; rw [Nat.mul_add, Nat.mul_one]; omega, Nat.add_mul_mod_self_left]
        simpa [cancel] using congrArg (fun x => (x + (g - a.base % g)) % g) h
      · intro h; rw [Nat.add_mod a.base da, h, ← Nat.add_mod]
    constructor
    · intro ⟨h1, h2⟩ da db hda hdb heq
      have h := (key da db).mp heq; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro hall
      exact ⟨Decidable.byContradiction fun hlt => hall delta 0 (by omega) (by omega) ((key delta 0).mpr (by simp)),
        Decidable.byContradiction fun hgt => hall 0 (g - delta) (by omega) (by omega)
          ((key 0 (g - delta)).mpr (by rw [show delta + (g - delta) = g by omega]; simp))⟩

theorem gcdDisjointB_sound (a b : AffineDomain) (h : gcdDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False := by
  rcases ha with ⟨haAlloc, i, da, _, hda, rfl⟩; rcases hb with ⟨hbAlloc, j, db, _, hdb, heq⟩
  have halloc : a.alloc = b.alloc := haAlloc.trans hbAlloc.symm
  have hgPos : 0 < Nat.gcd a.stride b.stride := by
    rcases Nat.eq_zero_or_pos (Nat.gcd a.stride b.stride) with hg0 | hgP
    · unfold gcdDisjointB at h; simp [halloc, hg0] at h
    · exact hgP
  have hmod := (gcdDisjointB_iff_mod a b halloc hgPos).mp h da db hda hdb
  have hA := add_mod_eq_of_dvd (x := a.base) (i := i) (d := da) (Nat.gcd_dvd_left a.stride b.stride)
  have hB := add_mod_eq_of_dvd (x := b.base) (i := j) (d := db) (Nat.gcd_dvd_right a.stride b.stride)
  exact hmod (by rw [← hA, heq, hB])

def censusDisjointB (a b : AffineDomain) : Bool := hullDisjointB a b || gcdDisjointB a b

theorem censusDisjointB_sound (a b : AffineDomain) (h : censusDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False := by
  rcases Bool.or_eq_true _ _ |>.mp h with hHull | hGcd
  · exact hullDisjointB_sound a b hHull ha hb
  · exact gcdDisjointB_sound a b hGcd ha hb

inductive TensorPropertyFact where
  | bounds (tableAlloc : Nat) (lo hi : Nat)
  | injective (tableAlloc : Nat)
  | injectiveWithinRows (tableAlloc : Nat) (rowElems distinctElems : Nat)
  | twoDigits (pageTableAlloc : Nat) (slotsPerPage elemBytes pageStride : Nat)
  deriving BEq, Repr, Inhabited, DecidableEq

def TensorPropertyFact.alloc : TensorPropertyFact → Nat
  | .bounds a _ _ | .injective a | .injectiveWithinRows a _ _ | .twoDigits a _ _ _ => a

def TensorPropertyFact.Holds (fact : TensorPropertyFact) (table : Nat → Nat → Nat) : Prop :=
  match fact with
  | .bounds alloc lo hi => ∀ i, lo ≤ table alloc i ∧ table alloc i ≤ hi
  | .injective alloc => ∀ i j, i ≠ j → table alloc i ≠ table alloc j
  | .injectiveWithinRows alloc rowElems distinctElems =>
    0 < rowElems ∧ ∀ i j, i / rowElems = j / rowElems → i % rowElems < distinctElems →
      j % rowElems < distinctElems → i ≠ j → table alloc i ≠ table alloc j
  | .twoDigits alloc slotsPerPage elemBytes pageStride =>
    slotsPerPage * elemBytes ≤ pageStride ∧ ∀ p1 p2, p1 ≠ p2 → table alloc p1 ≠ table alloc p2

def slotsSeparatedB (fact : TensorPropertyFact) (slotStride elemBytes idx1 idx2 : Nat) : Bool :=
  if !(elemBytes ≤ slotStride) || idx1 == idx2 then false
  else match fact with
    | .injective _ | .twoDigits _ _ _ _ => true
    | .injectiveWithinRows _ rowElems distinctElems =>
      rowElems > 0 && idx1 / rowElems == idx2 / rowElems &&
      idx1 % rowElems < distinctElems && idx2 % rowElems < distinctElems
    | .bounds _ _ _ => false

private theorem disjoint_of_distinct_slots {base v1 v2 slotStride elemBytes : Nat}
    (hne : v1 ≠ v2) (hle : elemBytes ≤ slotStride) :
    IntervalsDisjoint (base + v1 * slotStride) elemBytes (base + v2 * slotStride) elemBytes := by
  have aux : ∀ a b, a < b → base + a * slotStride + elemBytes ≤ base + b * slotStride := fun a b h => by
    have := Nat.mul_le_mul_right slotStride (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  intro addr ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := aux v1 v2 h; omega
  · have := aux v2 v1 h; omega

theorem slotsSeparatedB_sound (fact : TensorPropertyFact) (table : Nat → Nat → Nat)
    (hfact : fact.Holds table) (slotStride elemBytes idx1 idx2 : Nat)
    (h : slotsSeparatedB fact slotStride elemBytes idx1 idx2 = true) :
    IntervalsDisjoint (table fact.alloc idx1 * slotStride) elemBytes (table fact.alloc idx2 * slotStride) elemBytes := by
  unfold slotsSeparatedB at h; split at h
  · cases h
  · rename_i hpre
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, not_or, Decidable.not_not] at hpre
    have hbase := @disjoint_of_distinct_slots 0; simp only [Nat.zero_add] at hbase
    cases fact with
    | bounds _ _ _ => cases h
    | injective _ => exact hbase (hfact idx1 idx2 hpre.2) hpre.1
    | injectiveWithinRows _ _ _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact hbase (hfact.2 idx1 idx2 h.1.1.2 h.1.2 h.2 hpre.2) hpre.1
    | twoDigits _ _ _ _ => exact hbase (hfact.2 idx1 idx2 hpre.2) hpre.1

def digitsSeparatedB (slotsPerPage elemBytes pageStride : Nat) (p1 s1 p2 s2 : Nat) : Bool :=
  s1 < slotsPerPage && s2 < slotsPerPage && slotsPerPage * elemBytes ≤ pageStride && (p1 != p2 || s1 != s2)

theorem digitsSeparatedB_sound (slotsPerPage elemBytes pageStride p1 s1 p2 s2 : Nat)
    (h : digitsSeparatedB slotsPerPage elemBytes pageStride p1 s1 p2 s2 = true) :
    IntervalsDisjoint (p1 * pageStride + s1 * elemBytes) elemBytes (p2 * pageStride + s2 * elemBytes) elemBytes := by
  simp only [digitsSeparatedB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨hs1, hs2⟩, hstride⟩, hdiff⟩
  by_cases hp : p1 = p2
  · subst hp; exact disjoint_of_distinct_slots (hdiff.resolve_left (fun h => h rfl)) (Nat.le_refl _)
  · have aux : ∀ a sa b, a < b → sa < slotsPerPage → a * pageStride + sa * elemBytes + elemBytes ≤ b * pageStride :=
      fun a sa b hab hsa => by
        have h1 := Nat.mul_le_mul_right elemBytes (Nat.succ_le_of_lt hsa)
        have h2 := Nat.mul_le_mul_right pageStride (Nat.succ_le_of_lt hab)
        rw [Nat.succ_mul] at h1 h2; omega
    intro addr ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    rcases Nat.lt_or_gt_of_ne hp with hlt | hgt
    · have := aux p1 s1 p2 hlt hs1; omega
    · have := aux p2 s2 p1 hgt hs2; omega

end AIRLean.Prove.SegmentCensus
