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
    p.alloc ≠ q.alloc := by
  have hpa := p.inBounds_contains hp ha
  have hqb := q.inBounds_contains hq hb
  unfold BoundedPtr.contains at hpa hqb
  unfold boundedPtrDisjointB at h
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  intro heq
  rcases h with ((((hne | hp0) | hq0) | hpq) | hqp)
  · exact hne heq
  · omega
  · omega
  · omega
  · omega

theorem boundedPtrDisjointB_contains_false (p q : BoundedPtr)
    (h : boundedPtrDisjointB p q = true)
    {alloc addr : Nat} (ha : p.contains alloc addr) (hb : q.contains alloc addr) : False := by
  unfold BoundedPtr.contains at ha hb
  unfold boundedPtrDisjointB at h
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((((hne | hp0) | hq0) | hpq) | hqp) <;> omega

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

private theorem mul_le_mul_left_nat {a b c : Nat} (h : b ≤ c) : a * b ≤ a * c :=
  Nat.mul_le_mul_left a h

theorem AffineDomain.mem_bounds {d : AffineDomain} {alloc addr : Nat} (h : d.mem alloc addr) :
    d.alloc = alloc ∧ d.isEmpty = false ∧ d.hullMin ≤ addr ∧ addr < d.hullMax := by
  rcases h with ⟨halloc, i, byteOff, hi, hb, rfl⟩
  have hne : d.isEmpty = false := by
    unfold AffineDomain.isEmpty
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    constructor <;> omega
  have hmul : d.stride * i ≤ d.stride * (d.count - 1) :=
    mul_le_mul_left_nat (by omega)
  refine ⟨halloc, hne, ?_, ?_⟩
  · unfold AffineDomain.hullMin; omega
  · unfold AffineDomain.hullMax
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-! ### 1. Whole byte-hull disjointness (`hullDisjointB`) -/

/-- Whole byte-hull separation: empty domain, distinct allocations, or non-overlapping
`[hullMin, hullMax)` byte hulls. -/
def hullDisjointB (a b : AffineDomain) : Bool :=
  a.isEmpty || b.isEmpty || (a.alloc != b.alloc) ||
  (a.hullMax ≤ b.hullMin) || (b.hullMax ≤ a.hullMin)

/-- **Soundness of `hullDisjointB`**: if `hullDisjointB a b = true`, no byte `(alloc, addr)` lies
in both `a` and `b`. -/
theorem hullDisjointB_sound (a b : AffineDomain) (h : hullDisjointB a b = true)
    {alloc addr : Nat} (ha : a.mem alloc addr) (hb : b.mem alloc addr) : False := by
  have ⟨haAlloc, haNE, haMin, haMax⟩ := a.mem_bounds ha
  have ⟨hbAlloc, hbNE, hbMin, hbMax⟩ := b.mem_bounds hb
  unfold hullDisjointB at h
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ((((hAE | hBE) | hne) | hab) | hba)
  · rw [haNE] at hAE; exact Bool.false_ne_true hAE
  · rw [hbNE] at hBE; exact Bool.false_ne_true hBE
  · exact hne (haAlloc.trans hbAlloc.symm)
  · omega
  · omega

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

private theorem shift_mod_cancel {base d g : Nat} (hg : 0 < g) (hd : d < g) :
    ((base + d) % g + (g - base % g)) % g = d := by
  have hrb : base % g < g := Nat.mod_lt base hg
  have h1 : ((base + d) % g + (g - base % g)) % g = (base + d + (g - base % g)) % g := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : base + d + (g - base % g) = d + g * (base / g + 1) := by
    have hdiv := Nat.div_add_mod base g
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

private theorem shift_mod_delta {baseA baseB d g : Nat} (hg : 0 < g)
    (hsum : (baseB % g + g - baseA % g) % g + d < g) :
    ((baseB + d) % g + (g - baseA % g)) % g = (baseB % g + g - baseA % g) % g + d := by
  have hra : baseA % g < g := Nat.mod_lt baseA hg
  have hrb : baseB % g < g := Nat.mod_lt baseB hg
  have h1 : ((baseB + d) % g + (g - baseA % g)) % g =
      ((baseB % g + g - baseA % g) + d) % g := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : baseB + d + (g - baseA % g) =
        ((baseB % g + g - baseA % g) + d) + g * (baseB / g) := by
      have hdiv := Nat.div_add_mod baseB g
      omega
    rw [h2, Nat.add_mul_mod_self_left]
  rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsum)]
  have hmod_d : d % g = d := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsum)
  rw [Nat.mod_eq_of_lt hsum]

/-- Exact characterization: when `a.alloc = b.alloc` and `g = Nat.gcd a.stride b.stride > 0`,
`gcdDisjointB a b = true` holds iff all byte residues of `a` and `b` modulo `g` are pairwise
distinct. -/
theorem gcdDisjointB_iff_mod (a b : AffineDomain) (halloc : a.alloc = b.alloc)
    (hg : 0 < Nat.gcd a.stride b.stride) :
    gcdDisjointB a b = true ↔
      ∀ da db, da < a.elemBytes → db < b.elemBytes →
        (a.base + da) % Nat.gcd a.stride b.stride ≠ (b.base + db) % Nat.gcd a.stride b.stride := by
  have hallocB : (a.alloc != b.alloc) = false := by simp [halloc]
  have hgB : (Nat.gcd a.stride b.stride == 0) = false := by simp [Nat.ne_of_gt hg]
  unfold gcdDisjointB
  simp only [hallocB, Bool.false_eq_true, ↓reduceIte, hgB]
  by_cases hempty : a.elemBytes = 0 ∨ b.elemBytes = 0
  · have hE : (a.elemBytes == 0 || b.elemBytes == 0) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]; exact hempty
    simp only [hE, ↓reduceIte, true_iff]
    intro da db hda hdb
    rcases hempty with ha0 | hb0 <;> omega
  · have haPos : 0 < a.elemBytes := by omega
    have hbPos : 0 < b.elemBytes := by omega
    have hE : (a.elemBytes == 0 || b.elemBytes == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      constructor <;> omega
    simp only [hE, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    generalize hgEq : Nat.gcd a.stride b.stride = g at hg ⊢
    let delta := (b.base % g + g - a.base % g) % g
    have hdeltaLt : delta < g := Nat.mod_lt _ hg
    constructor
    · intro ⟨h1, h2⟩ da db hda hdb heq
      have hdaLt : da < g := by omega
      have hsumLt : delta + db < g := by omega
      have hshA := shift_mod_cancel (base := a.base) (d := da) hg hdaLt
      have hshB := shift_mod_delta (baseA := a.base) (baseB := b.base) (d := db) hg hsumLt
      rw [heq] at hshA
      rw [hshB] at hshA
      omega
    · intro hall
      have h1 : a.elemBytes ≤ delta := by
        apply Decidable.byContradiction
        intro hlt
        have hda : delta < a.elemBytes := by omega
        have hcol := hall delta 0 hda hbPos
        apply hcol
        have hrb : b.base % g < g := Nat.mod_lt b.base hg
        have hra : a.base % g < g := Nat.mod_lt a.base hg
        have h0 : (b.base + 0) % g = b.base % g := by simp
        rw [h0]
        have hd_def : delta = (b.base % g + g - a.base % g) % g := rfl
        rw [hd_def, Nat.add_mod_mod, ← Nat.mod_add_mod]
        have hre : a.base % g + (b.base % g + g - a.base % g) = b.base % g + g := by omega
        rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hrb]
      have h2 : delta + b.elemBytes ≤ g := by
        apply Decidable.byContradiction
        intro hgt
        have hdb : g - delta < b.elemBytes := by omega
        have hcol := hall 0 (g - delta) haPos hdb
        apply hcol
        have hra : a.base % g < g := Nat.mod_lt a.base hg
        have hrb : b.base % g < g := Nat.mod_lt b.base hg
        have h0 : (a.base + 0) % g = a.base % g := by simp
        rw [h0, ← Nat.mod_add_mod]
        have hcases : (b.base % g + g - a.base % g) < g ∨ g ≤ (b.base % g + g - a.base % g) := by
          omega
        rcases hcases with hlt | hge
        · have hdEq : delta = b.base % g + g - a.base % g := Nat.mod_eq_of_lt hlt
          have hre : b.base % g + (g - delta) = a.base % g := by omega
          rw [hre, Nat.mod_eq_of_lt hra]
        · have hdEq : delta = b.base % g - a.base % g := by
            show (b.base % g + g - a.base % g) % g = b.base % g - a.base % g
            have hre : b.base % g + g - a.base % g = (b.base % g - a.base % g) + g := by omega
            rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hre : b.base % g + (g - delta) = a.base % g + g := by omega
          rw [hre, Nat.add_mod_right, Nat.mod_eq_of_lt hra]
      exact ⟨h1, h2⟩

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

private theorem disjoint_of_distinct_slots {v1 v2 slotStride elemBytes : Nat}
    (hne : v1 ≠ v2) (hle : elemBytes ≤ slotStride) :
    IntervalsDisjoint (v1 * slotStride) elemBytes (v2 * slotStride) elemBytes := by
  intro addr ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (v1 + 1) * slotStride ≤ v2 * slotStride :=
      Nat.mul_le_mul_right slotStride (Nat.succ_le_of_lt hlt)
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  · have hstep : (v2 + 1) * slotStride ≤ v1 * slotStride :=
      Nat.mul_le_mul_right slotStride (Nat.succ_le_of_lt hgt)
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega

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
    cases fact with
    | bounds alloc lo hi =>
      exact absurd h Bool.false_ne_true
    | injective alloc =>
      exact disjoint_of_distinct_slots (hfact idx1 idx2 hneIdx) hle
    | injectiveWithinRows alloc rowElems distinctElems =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨_, hrow⟩, hd1⟩, hd2⟩
      exact disjoint_of_distinct_slots (hfact.2 idx1 idx2 hrow hd1 hd2 hneIdx) hle
    | twoDigits alloc slotsPerPage elemBytes' pageStride =>
      exact disjoint_of_distinct_slots (hfact.2 idx1 idx2 hneIdx) hle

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
  unfold digitsSeparatedB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨hs1, hs2⟩, hstride⟩, hdiff⟩
  intro addr ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  by_cases hp : p1 = p2
  · subst hp
    have hsne : s1 ≠ s2 := by
      rcases hdiff with hne | hne
      · exact absurd rfl hne
      · exact hne
    rcases Nat.lt_or_gt_of_ne hsne with hlt | hgt
    · have hstep : (s1 + 1) * elemBytes ≤ s2 * elemBytes :=
        Nat.mul_le_mul_right elemBytes (Nat.succ_le_of_lt hlt)
      rw [Nat.add_mul, Nat.one_mul] at hstep
      omega
    · have hstep : (s2 + 1) * elemBytes ≤ s1 * elemBytes :=
        Nat.mul_le_mul_right elemBytes (Nat.succ_le_of_lt hgt)
      rw [Nat.add_mul, Nat.one_mul] at hstep
      omega
  · rcases Nat.lt_or_gt_of_ne hp with hlt | hgt
    · have hs1Step : (s1 + 1) * elemBytes ≤ slotsPerPage * elemBytes :=
        Nat.mul_le_mul_right elemBytes (Nat.succ_le_of_lt hs1)
      have hpStep : (p1 + 1) * pageStride ≤ p2 * pageStride :=
        Nat.mul_le_mul_right pageStride (Nat.succ_le_of_lt hlt)
      rw [Nat.add_mul, Nat.one_mul] at hs1Step hpStep
      omega
    · have hs2Step : (s2 + 1) * elemBytes ≤ slotsPerPage * elemBytes :=
        Nat.mul_le_mul_right elemBytes (Nat.succ_le_of_lt hs2)
      have hpStep : (p2 + 1) * pageStride ≤ p1 * pageStride :=
        Nat.mul_le_mul_right pageStride (Nat.succ_le_of_lt hgt)
      rw [Nat.add_mul, Nat.one_mul] at hs2Step hpStep
      omega

/-- End-to-end paged KV-cache separation combining an injective page-table `twoDigits` fact with
`digitsSeparatedB_sound` on logical page indices `lp1, lp2` and intra-page slots `s1, s2`. -/
theorem twoDigitsFact_separated_sound
    (alloc slotsPerPage elemBytes pageStride : Nat)
    (table : Nat → Nat → Nat)
    (hfact : (TensorPropertyFact.twoDigits alloc slotsPerPage elemBytes pageStride).Holds table)
    (lp1 s1 lp2 s2 : Nat)
    (hs1 : s1 < slotsPerPage) (hs2 : s2 < slotsPerPage)
    (hdiff : lp1 ≠ lp2 ∨ s1 ≠ s2) :
    IntervalsDisjoint
      (table alloc lp1 * pageStride + s1 * elemBytes) elemBytes
      (table alloc lp2 * pageStride + s2 * elemBytes) elemBytes := by
  have hpdiff : table alloc lp1 ≠ table alloc lp2 ∨ s1 ≠ s2 := by
    rcases hdiff with hlp | hs
    · exact Or.inl (hfact.2 lp1 lp2 hlp)
    · exact Or.inr hs
  apply digitsSeparatedB_sound slotsPerPage elemBytes pageStride
    (table alloc lp1) s1 (table alloc lp2) s2
  unfold digitsSeparatedB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨hs1, hs2⟩, hfact.1⟩, hpdiff⟩

end AIRLean.Prove.SegmentCensus
