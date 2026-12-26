/-!
# Symbolic address disjointness algebra (`SegmentCensus`)

Static decidable address-disjointness algebra for GPU memory segments, indirect pointer tables,
strided affine accesses, and data-dependent scatter / paged KV-cache layouts:

1. **Narrow pointer bounds (`BoundedPtr`)**: sub-allocations and indirect pointer-table entries
   carrying a per-pointer byte `extent` (`[base, base + extent)` inside `alloc`), with decidable
   disjointness `boundedPtrDisjointB` (`boundedPtrDisjointB_sound`).
2. **Whole byte-hull separation (`hullDisjointB`)**: exact byte-hull separation across allocations
   or non-overlapping `[hullMin, hullMax)` spans (`hullDisjointB_sound`).
3. **GCD congruence separation (`gcdDisjointB`)**: O(1) modular-interval test modulo
   `g = Nat.gcd a.stride b.stride`, proved equivalent to universal residue disjointness
   `∀ da < a.elemBytes, ∀ db < b.elemBytes, (a.base + da) % g ≠ (b.base + db) % g`
   (`gcdDisjointB_iff_mod`, `gcdDisjointB_sound`). Discharges strided interleavings such as
   even/odd lanes (`2*i` vs `2*j + 1`) and bank-interleaved 4-byte writes (`8*i` vs `8*j + 4`).
4. **Combined static census (`censusDisjointB`)**: `hullDisjointB a b || gcdDisjointB a b`
   (`censusDisjointB_sound`).
5. **Tensor property facts (`TensorPropertyFact`)**:
   - `bounds`: element range `[lo, hi]`
   - `injective`: globally pairwise-distinct table entries
   - `injectiveWithinRows`: first `distinctElems` entries of every `rowElems`-wide row are distinct
   - `twoDigits`: paged KV-cache layout `pageTable[p] * pageStride + slot * elemBytes`
   Discharges indexed slot separation (`slotsSeparatedB`, `slotsSeparatedB_sound`) and mixed-radix
   two-digit paged KV-cache separation (`digitsSeparatedB`, `digitsSeparatedB_sound`,
   `twoDigitsFact_separated_sound`).
-/

namespace AIRLean.Prove.SegmentCensus

/-! ## Interval disjointness helper -/

/-- Two half-open byte intervals `[lo1, lo1 + len1)` and `[lo2, lo2 + len2)` share no byte. -/
def IntervalsDisjoint (lo1 len1 lo2 len2 : Nat) : Prop :=
  ∀ addr, ¬ ((lo1 ≤ addr ∧ addr < lo1 + len1) ∧ (lo2 ≤ addr ∧ addr < lo2 + len2))

/-! ## Per-pointer narrow `extent` (`BoundedPtr`) -/

/-- A sub-allocation or indirect pointer-table entry covering byte offsets
`[base, base + extent)` within allocation `alloc`. -/
structure BoundedPtr where
  alloc : Nat
  base : Nat
  extent : Nat
  deriving BEq, Repr, Inhabited, DecidableEq

/-- A relative access of `size` bytes at offset `off` from `p` stays within `p`'s narrow extent. -/
def BoundedPtr.inBounds (p : BoundedPtr) (off size : Nat) : Prop :=
  off + size ≤ p.extent

/-- Byte `(alloc, addr)` lies inside the narrow region owned by `p`. -/
def BoundedPtr.contains (p : BoundedPtr) (alloc addr : Nat) : Prop :=
  p.alloc = alloc ∧ p.base ≤ addr ∧ addr < p.base + p.extent

theorem BoundedPtr.inBounds_contains {p : BoundedPtr} {off size addr : Nat}
    (hb : p.inBounds off size) (haddr : p.base + off ≤ addr ∧ addr < p.base + off + size) :
    p.contains p.alloc addr := by
  refine ⟨rfl, ?_, ?_⟩
  · omega
  · unfold BoundedPtr.inBounds at hb; omega

/-- Decidable check that two `BoundedPtr` regions are byte-disjoint (different allocations,
either extent empty, or non-overlapping `[base, base + extent)` spans). -/
def boundedPtrDisjointB (p q : BoundedPtr) : Bool :=
  (p.alloc != q.alloc) ||
  (p.extent == 0) ||
  (q.extent == 0) ||
  (p.base + p.extent ≤ q.base) ||
  (q.base + q.extent ≤ p.base)

private theorem spanDisjoint_false {a1 lo1 hi1 a2 lo2 hi2 alloc addr : Nat} {e1 e2 : Bool}
    (h : (a1 != a2 || e1 || e2 || hi1 ≤ lo2 || hi2 ≤ lo1) = true)
    (h1 : a1 = alloc ∧ e1 = false ∧ lo1 ≤ addr ∧ addr < hi1)
    (h2 : a2 = alloc ∧ e2 = false ∧ lo2 ≤ addr ∧ addr < hi2) : False := by
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ((((hne | he1) | he2) | h12) | h21) <;> first | omega | simp_all

theorem boundedPtrDisjointB_contains_false (p q : BoundedPtr)
    (h : boundedPtrDisjointB p q = true)
    {alloc addr : Nat} (ha : p.contains alloc addr) (hb : q.contains alloc addr) : False := by
  obtain ⟨ha1, ha2, ha3⟩ := ha; obtain ⟨hb1, hb2, hb3⟩ := hb
  exact spanDisjoint_false h
    ⟨ha1, beq_eq_false_iff_ne.mpr (by omega), ha2, ha3⟩
    ⟨hb1, beq_eq_false_iff_ne.mpr (by omega), hb2, hb3⟩

/-- **Soundness of `boundedPtrDisjointB`**: if `boundedPtrDisjointB p q = true`, then no
same-allocation byte address can lie inside both an in-bounds access through `p` and an
in-bounds access through `q`. -/
theorem boundedPtrDisjointB_sound (p q : BoundedPtr)
    (h : boundedPtrDisjointB p q = true)
    {offP sizeP offQ sizeQ addr : Nat}
    (hp : p.inBounds offP sizeP)
    (hq : q.inBounds offQ sizeQ)
    (ha : p.base + offP ≤ addr ∧ addr < p.base + offP + sizeP)
    (hb : q.base + offQ ≤ addr ∧ addr < q.base + offQ + sizeQ) :
    p.alloc ≠ q.alloc := fun heq =>
  boundedPtrDisjointB_contains_false p q h (p.inBounds_contains hp ha) (heq ▸ q.inBounds_contains hq hb)

/-! ## Affine byte domains (`AffineDomain`) -/

/-- A strided affine byte-access domain within `alloc`: byte offsets
`base + stride * i + d` for `i < count` and `d < elemBytes`. -/
structure AffineDomain where
  alloc : Nat
  base : Nat
  stride : Nat
  count : Nat
  elemBytes : Nat
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Byte `(alloc, addr)` belongs to the affine domain `d`. -/
def AffineDomain.mem (d : AffineDomain) (alloc addr : Nat) : Prop :=
  d.alloc = alloc ∧ ∃ i byteOff, i < d.count ∧ byteOff < d.elemBytes ∧
    addr = d.base + d.stride * i + byteOff

/-- True iff `d` covers zero bytes (`count = 0` or `elemBytes = 0`). -/
def AffineDomain.isEmpty (d : AffineDomain) : Bool :=
  d.count == 0 || d.elemBytes == 0

/-- Inclusive lower bound of the byte hull of `d`. -/
def AffineDomain.hullMin (d : AffineDomain) : Nat := d.base

/-- Exclusive upper bound of the byte hull of `d`. -/
def AffineDomain.hullMax (d : AffineDomain) : Nat :=
  if d.isEmpty then d.base else d.base + d.stride * (d.count - 1) + d.elemBytes

theorem AffineDomain.mem_bounds {d : AffineDomain} {alloc addr : Nat} (h : d.mem alloc addr) :
    d.alloc = alloc ∧ d.isEmpty = false ∧ d.hullMin ≤ addr ∧ addr < d.hullMax := by
  rcases h with ⟨halloc, i, byteOff, hi, hb, rfl⟩
  have hne : d.isEmpty = false := by
    simp only [AffineDomain.isEmpty, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
  have hmul := Nat.mul_le_mul_left d.stride (show i ≤ d.count - 1 by omega)
  refine ⟨halloc, hne, ?_, ?_⟩
  · unfold AffineDomain.hullMin; omega
  · simp only [AffineDomain.hullMax, hne, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### 1. Whole byte-hull disjointness (`hullDisjointB`) -/

/-- Whole byte-hull separation: empty domain, distinct allocations, or non-overlapping
`[hullMin, hullMax)` byte hulls. -/
def hullDisjointB (a b : AffineDomain) : Bool :=
  a.isEmpty || b.isEmpty || (a.alloc != b.alloc) ||
  (a.hullMax ≤ b.hullMin) || (b.hullMax ≤ a.hullMin)

/-- **Soundness of `hullDisjointB`**: if `hullDisjointB a b = true`, no byte `(alloc, addr)` lies
in both `a` and `b`. -/
theorem hullDisjointB_sound (a b : AffineDomain) (h : hullDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False :=
  spanDisjoint_false
    (by simp only [hullDisjointB, Bool.or_eq_true] at h ⊢; grind)
    (a.mem_bounds ha) (b.mem_bounds hb)

/-! ### 2. GCD congruence disjointness (`gcdDisjointB`) -/

/-- O(1) modular-arc separation modulo `g = Nat.gcd a.stride b.stride`:
when `a.alloc == b.alloc` and `g > 0`, returns `true` iff every residue `(a.base + da) % g`
(`da < a.elemBytes`) is distinct from every residue `(b.base + db) % g` (`db < b.elemBytes`). -/
def gcdDisjointB (a b : AffineDomain) : Bool :=
  if a.alloc != b.alloc then false
  else
    let g := Nat.gcd a.stride b.stride
    if g == 0 then false
    else if a.elemBytes == 0 || b.elemBytes == 0 then true
    else
      let ra := a.base % g
      let rb := b.base % g
      let delta := (rb + g - ra) % g
      a.elemBytes ≤ delta && delta + b.elemBytes ≤ g

private theorem add_mod_eq_of_dvd {x s i d g : Nat} (hg : g ∣ s) :
    (x + s * i + d) % g = (x + d) % g := by
  rcases hg with ⟨k, rfl⟩
  have hre : x + g * k * i + d = (x + d) + g * (k * i) := by
    have hmul : g * k * i = g * (k * i) := Nat.mul_assoc g k i
    omega
  rw [hre, Nat.add_mul_mod_self_left]

/-- Exact characterization: when `a.alloc = b.alloc` and `g = Nat.gcd a.stride b.stride > 0`,
`gcdDisjointB a b = true` holds iff all byte residues of `a` and `b` modulo `g` are pairwise
distinct. -/
theorem gcdDisjointB_iff_mod (a b : AffineDomain) (halloc : a.alloc = b.alloc)
    (hg : 0 < Nat.gcd a.stride b.stride) :
    gcdDisjointB a b = true ↔
      ∀ da db, da < a.elemBytes → db < b.elemBytes →
        (a.base + da) % Nat.gcd a.stride b.stride ≠ (b.base + db) % Nat.gcd a.stride b.stride := by
  simp only [gcdDisjointB, show (a.alloc != b.alloc) = false by simp [halloc],
    show (Nat.gcd a.stride b.stride == 0) = false by simp [Nat.ne_of_gt hg],
    Bool.false_eq_true, ↓reduceIte]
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
      rw [show a.base % g + (b.base % g + g - a.base % g) = b.base % g + g by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hrb]
    have key : ∀ da db, (a.base + da) % g = (b.base + db) % g ↔ da % g = (delta + db) % g := by
      intro da db
      have hB : (b.base + db) % g = (a.base + (delta + db)) % g := by
        rw [Nat.add_mod b.base, ← hdb_eq, Nat.mod_add_mod, Nat.add_mod_mod,
          Nat.add_assoc (a.base % g), Nat.mod_add_mod]
      rw [hB]; constructor
      · intro h
        have h1 := congrArg (fun x => (x + (g - a.base % g)) % g) h
        have cancel : ∀ x, ((a.base + x) % g + (g - a.base % g)) % g = x % g := fun x => by
          rw [Nat.mod_add_mod, show a.base + x + (g - a.base % g) = x + g * (a.base / g + 1) by
            have := Nat.div_add_mod a.base g; rw [Nat.mul_add, Nat.mul_one]; omega,
            Nat.add_mul_mod_self_left]
        simpa [cancel] using h1
      · intro h; rw [Nat.add_mod a.base da, h, ← Nat.add_mod]
    constructor
    · intro ⟨h1, h2⟩ da db hda hdb heq
      have h := (key da db).mp heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro hall
      refine ⟨Decidable.byContradiction fun hlt =>
          hall delta 0 (by omega) (by omega) ((key delta 0).mpr (by simp)),
        Decidable.byContradiction fun hgt =>
          hall 0 (g - delta) (by omega) (by omega)
            ((key 0 (g - delta)).mpr (by rw [show delta + (g - delta) = g by omega]; simp))⟩

/-- **Soundness of `gcdDisjointB`**: if `gcdDisjointB a b = true`, no byte `(alloc, addr)` lies
in both `a` and `b`. -/
theorem gcdDisjointB_sound (a b : AffineDomain) (h : gcdDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False := by
  rcases ha with ⟨haAlloc, i, da, _, hda, rfl⟩
  rcases hb with ⟨hbAlloc, j, db, _, hdb, heq⟩
  have halloc : a.alloc = b.alloc := haAlloc.trans hbAlloc.symm
  have hgPos : 0 < Nat.gcd a.stride b.stride := by
    rcases Nat.eq_zero_or_pos (Nat.gcd a.stride b.stride) with hg0 | hgP
    · unfold gcdDisjointB at h
      simp [halloc, hg0] at h
    · exact hgP
  have hmod := (gcdDisjointB_iff_mod a b halloc hgPos).mp h da db hda hdb
  have hA : (a.base + a.stride * i + da) % Nat.gcd a.stride b.stride =
      (a.base + da) % Nat.gcd a.stride b.stride :=
    add_mod_eq_of_dvd (Nat.gcd_dvd_left a.stride b.stride)
  have hB : (b.base + b.stride * j + db) % Nat.gcd a.stride b.stride =
      (b.base + db) % Nat.gcd a.stride b.stride :=
    add_mod_eq_of_dvd (Nat.gcd_dvd_right a.stride b.stride)
  have hsame : (a.base + da) % Nat.gcd a.stride b.stride =
      (b.base + db) % Nat.gcd a.stride b.stride := by
    rw [← hA, heq, hB]
  exact hmod hsame

/-! ### 3. Combined static census (`censusDisjointB`) -/

/-- Combined static affine disjointness check: succeeds via either whole byte-hull separation
or GCD congruence separation. -/
def censusDisjointB (a b : AffineDomain) : Bool :=
  hullDisjointB a b || gcdDisjointB a b

/-- **Soundness of `censusDisjointB`**: if `censusDisjointB a b = true`, `a` and `b` share no
byte `(alloc, addr)`. -/
theorem censusDisjointB_sound (a b : AffineDomain) (h : censusDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False := by
  unfold censusDisjointB at h
  simp only [Bool.or_eq_true] at h
  rcases h with hHull | hGcd
  · exact hullDisjointB_sound a b hHull ha hb
  · exact gcdDisjointB_sound a b hGcd ha hb

/-! ## Data-dependent tensor property facts (`TensorPropertyFact`) -/

/-- Declared semantic properties of index / page-table allocations used to discharge
data-dependent scatter and paged KV-cache disjointness. -/
inductive TensorPropertyFact where
  /-- Every element read from `tableAlloc` lies in `[lo, hi]`. -/
  | bounds (tableAlloc : Nat) (lo hi : Nat)
  /-- Distinct element indices in `tableAlloc` hold distinct values. -/
  | injective (tableAlloc : Nat)
  /-- Within each row of `rowElems` elements, the first `distinctElems` entries are pairwise
  distinct. -/
  | injectiveWithinRows (tableAlloc : Nat) (rowElems distinctElems : Nat)
  /-- Paged KV-cache layout `pageTable[p] * pageStride + slot * elemBytes` with injective
  `pageTable` and `slotsPerPage * elemBytes ≤ pageStride`. -/
  | twoDigits (pageTableAlloc : Nat) (slotsPerPage elemBytes pageStride : Nat)
  deriving BEq, Repr, Inhabited, DecidableEq

/-- The allocation ID of the table governed by `fact`. -/
def TensorPropertyFact.alloc : TensorPropertyFact → Nat
  | .bounds a _ _ => a
  | .injective a => a
  | .injectiveWithinRows a _ _ => a
  | .twoDigits a _ _ _ => a

/-- Semantic satisfaction of a `TensorPropertyFact` by a table valuation
`table : alloc → index → value`. -/
def TensorPropertyFact.Holds (fact : TensorPropertyFact) (table : Nat → Nat → Nat) : Prop :=
  match fact with
  | .bounds alloc lo hi =>
    ∀ i, lo ≤ table alloc i ∧ table alloc i ≤ hi
  | .injective alloc =>
    ∀ i j, i ≠ j → table alloc i ≠ table alloc j
  | .injectiveWithinRows alloc rowElems distinctElems =>
    0 < rowElems ∧
    ∀ i j,
      i / rowElems = j / rowElems →
      i % rowElems < distinctElems →
      j % rowElems < distinctElems →
      i ≠ j →
      table alloc i ≠ table alloc j
  | .twoDigits alloc slotsPerPage elemBytes pageStride =>
    slotsPerPage * elemBytes ≤ pageStride ∧
    ∀ p1 p2, p1 ≠ p2 → table alloc p1 ≠ table alloc p2

/-! ### 4. Indirect slot separation (`slotsSeparatedB`) -/

/-- Decidable check that two indexed slot accesses `[tab(idx1) * slotStride, +elemBytes)` and
`[tab(idx2) * slotStride, +elemBytes)` are byte-disjoint given `fact`. -/
def slotsSeparatedB (fact : TensorPropertyFact) (slotStride elemBytes idx1 idx2 : Nat) : Bool :=
  if !(elemBytes ≤ slotStride) || idx1 == idx2 then false
  else
    match fact with
    | .injective _ => true
    | .injectiveWithinRows _ rowElems distinctElems =>
      rowElems > 0 &&
      idx1 / rowElems == idx2 / rowElems &&
      idx1 % rowElems < distinctElems &&
      idx2 % rowElems < distinctElems
    | .twoDigits _ _ _ _ => true
    | .bounds _ _ _ => false

private theorem disjoint_of_distinct_slots {base v1 v2 slotStride elemBytes : Nat}
    (hne : v1 ≠ v2) (hle : elemBytes ≤ slotStride) :
    IntervalsDisjoint (base + v1 * slotStride) elemBytes (base + v2 * slotStride) elemBytes := by
  have aux : ∀ a b, a < b → base + a * slotStride + elemBytes ≤ base + b * slotStride := fun a b h => by
    have := Nat.mul_le_mul_right slotStride (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  intro addr ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := aux v1 v2 h; omega
  · have := aux v2 v1 h; omega

/-- **Soundness of `slotsSeparatedB`**: when `fact.Holds table` and
`slotsSeparatedB fact slotStride elemBytes idx1 idx2 = true`, the byte intervals
`[table fact.alloc idx1 * slotStride, +elemBytes)` and
`[table fact.alloc idx2 * slotStride, +elemBytes)` are disjoint. -/
theorem slotsSeparatedB_sound
    (fact : TensorPropertyFact) (table : Nat → Nat → Nat)
    (hfact : fact.Holds table)
    (slotStride elemBytes idx1 idx2 : Nat)
    (h : slotsSeparatedB fact slotStride elemBytes idx1 idx2 = true) :
    IntervalsDisjoint
      (table fact.alloc idx1 * slotStride) elemBytes
      (table fact.alloc idx2 * slotStride) elemBytes := by
  unfold slotsSeparatedB at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i hpre
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      not_or, Decidable.not_not] at hpre
    rcases hpre with ⟨hle, hneIdx⟩
    have hbase := @disjoint_of_distinct_slots 0
    simp only [Nat.zero_add] at hbase
    cases fact with
    | bounds _ _ _ => exact absurd h Bool.false_ne_true
    | injective _ => exact hbase (hfact idx1 idx2 hneIdx) hle
    | injectiveWithinRows _ _ _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact hbase (hfact.2 idx1 idx2 h.1.1.2 h.1.2 h.2 hneIdx) hle
    | twoDigits _ _ _ _ => exact hbase (hfact.2 idx1 idx2 hneIdx) hle

/-! ### 5. Mixed-radix `TwoDigits` paged KV-cache separation (`digitsSeparatedB`) -/

/-- Mixed-radix `TwoDigits` paged KV-cache separation check: returns `true` when
`s1 < slotsPerPage`, `s2 < slotsPerPage`, `slotsPerPage * elemBytes ≤ pageStride`, and the
`(page, slot)` coordinates differ (`p1 ≠ p2 ∨ s1 ≠ s2`). -/
def digitsSeparatedB (slotsPerPage elemBytes pageStride : Nat) (p1 s1 p2 s2 : Nat) : Bool :=
  s1 < slotsPerPage &&
  s2 < slotsPerPage &&
  slotsPerPage * elemBytes ≤ pageStride &&
  (p1 != p2 || s1 != s2)

/-- **Soundness of `digitsSeparatedB`**: if `digitsSeparatedB slotsPerPage elemBytes pageStride
p1 s1 p2 s2 = true`, then `[p1 * pageStride + s1 * elemBytes, +elemBytes)` is disjoint from
`[p2 * pageStride + s2 * elemBytes, +elemBytes)`. -/
theorem digitsSeparatedB_sound
    (slotsPerPage elemBytes pageStride p1 s1 p2 s2 : Nat)
    (h : digitsSeparatedB slotsPerPage elemBytes pageStride p1 s1 p2 s2 = true) :
    IntervalsDisjoint
      (p1 * pageStride + s1 * elemBytes) elemBytes
      (p2 * pageStride + s2 * elemBytes) elemBytes := by
  simp only [digitsSeparatedB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨hs1, hs2⟩, hstride⟩, hdiff⟩
  by_cases hp : p1 = p2
  · subst hp
    exact disjoint_of_distinct_slots (hdiff.resolve_left (fun h => h rfl)) (Nat.le_refl _)
  · have aux : ∀ a sa b, a < b → sa < slotsPerPage →
        a * pageStride + sa * elemBytes + elemBytes ≤ b * pageStride := fun a sa b hab hsa => by
      have h1 := Nat.mul_le_mul_right elemBytes (Nat.succ_le_of_lt hsa)
      have h2 := Nat.mul_le_mul_right pageStride (Nat.succ_le_of_lt hab)
      rw [Nat.succ_mul] at h1 h2; omega
    intro addr ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    rcases Nat.lt_or_gt_of_ne hp with hlt | hgt
    · have := aux p1 s1 p2 hlt hs1; omega
    · have := aux p2 s2 p1 hgt hs2; omega

end AIRLean.Prove.SegmentCensus
