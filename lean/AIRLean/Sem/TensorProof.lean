import AIRLean.Sem.Tensor
import AIRLean.Sem.Mem

/-!
# Tensor layout injectivity proofs (`V54b`)

Kernel-checked injectivity theorems for Metal 4 tensor layouts (`AIRLean.Sem.Tensor`):

1. **General positive-stride & contiguous layouts (`TensorLayout`)**:
   * `elemOff_injective`: for any positive non-overlapping strided layout (`PositiveStrided`,
     including both contiguous and padded layouts of arbitrary rank), distinct in-bounds
     multi-dimensional indices map to distinct element offsets.
   * `elemOff_contiguous_injective`: corollary for contiguous (row-major / column-major) strides.
   * `elemOff_lt_span`: every in-bounds element offset lies strictly below the layout's span.
   * `byteOff_injective`: distinct in-bounds indices map to distinct byte offsets for any
     element type `dt : DT` (`dt.bits > 0`).
2. **Cooperative tensor layouts (`Tensor.frag`, `Tensor.index`, `Tensor.layout`)**:
   * `frag_injective`: all 32 lanes of a SIMD group map to distinct `(row, col)` fragment origins.
   * `frag_bounds`: every fragment origin lies in `[0, 8) × {0, 2, 4, 6}`.
   * `index_injective`: logical `(row, col)` to tensor index (`Tensor.index`) is injective.
   * `coopCoord_injective`: the cooperative `R × C` tile coordinate map across threads, blocks,
     and 2-element pairs is injective (no two thread elements alias the same matrix cell).
3. **Tensor slice & element-pointer soundness (`TensorLayout.slice`, `elemPtrAddr`)**:
   * `slice_positiveStrided`: any in-bounds slice preserves `PositiveStrided`.
   * `slice_inBounds_parent`, `slice_elemOff_lt_parent_span`, `slice_elemOff_injective`:
     every in-bounds coordinate of an in-bounds slice maps injectively to an in-bounds parent
     offset strictly below the parent span.
   * `slice_compose_inBounds`, `slice_compose_baseOff`: chained slices compose associatively.
   * `elemPtrAddr_bounds`, `elemPtrAddr_aligned_injective`, `elemPtrAddr_injective`,
     `slice_elemPtrAddr_eq`, `slice_elemPtrAddr_bounds`: element pointers map coordinates
     injectively to exact backing byte addresses within the backing byte span.
   * `slice_oob_witness`: every non-empty out-of-bounds slice has a concrete coordinate escaping
     the parent tensor's extents.
-/

namespace AIRLean.Sem.TensorProof

open AIRLean.Sem.Tensor

/-! ## Strided tensor layouts -/

/-- A multi-dimensional strided tensor layout: per-dimension extents and element strides
(innermost dimension first, matching `Tensor.Desc.ext` and `Tensor.Desc.strides`). -/
structure TensorLayout where
  ext : List Nat
  strides : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Linear element offset of multi-dimensional index `idx` under `strides`. -/
def elemOff : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | i :: is, s :: ss => i * s + elemOff is ss

/-- `idx` is in bounds for extents `ext` (same rank, each coordinate strictly below its extent). -/
def InBounds : List Nat → List Nat → Prop
  | [], [] => True
  | i :: is, e :: es => i < e ∧ InBounds is es
  | _, _ => False

/-- Non-overlapping positive-stride predicate starting from lower bound `minS`:
each dimension's stride `s` satisfies `minS ≤ s`, `0 < s`, and the next dimension's stride is
at least `e * s` (allowing arbitrary outer padding while preventing aliasing). -/
def PositiveStridedFrom (minS : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | e :: es, s :: ss => minS ≤ s ∧ 0 < s ∧ PositiveStridedFrom (e * s) es ss
  | _, _ => False

/-- A positive non-overlapping strided layout (subsumes contiguous and padded layouts). -/
def PositiveStrided (ext strides : List Nat) : Prop :=
  PositiveStridedFrom 1 ext strides

/-- Total element span upper bound of a strided layout starting from `minS`. -/
def spanFrom (minS : Nat) : List Nat → List Nat → Nat
  | [], _ => minS
  | _, [] => minS
  | e :: es, s :: ss => spanFrom (e * s) es ss

/-- Contiguous strides starting from base stride `cur`. -/
def contiguousStridesFrom (cur : Nat) : List Nat → List Nat
  | [] => []
  | e :: es => cur :: contiguousStridesFrom (e * cur) es

/-- Standard contiguous strides `[1, e₀, e₀ * e₁, ...]` for extents `ext`. -/
def contiguousStrides (ext : List Nat) : List Nat :=
  contiguousStridesFrom 1 ext

/-- `PositiveStrided` holds for contiguous strides whenever all extents are positive. -/
theorem contiguousStrides_positiveFrom (cur : Nat) (hcur : 0 < cur) :
    ∀ ext : List Nat, (∀ e ∈ ext, 0 < e) →
      PositiveStridedFrom cur ext (contiguousStridesFrom cur ext)
  | [], _ => trivial
  | e :: es, hpos => by
    have he : 0 < e := hpos e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, 0 < e' := fun e' hm => hpos e' (List.mem_cons_of_mem _ hm)
    exact ⟨Nat.le_refl cur, hcur,
      contiguousStrides_positiveFrom (e * cur) (Nat.mul_pos he hcur) es hes⟩

theorem contiguousStrides_positive (ext : List Nat) (hpos : ∀ e ∈ ext, 0 < e) :
    PositiveStrided ext (contiguousStrides ext) :=
  contiguousStrides_positiveFrom 1 (by omega) ext hpos

theorem pos_of_inBounds : ∀ {idx ext : List Nat}, InBounds idx ext → ∀ e ∈ ext, 0 < e
  | [], [], _, _, h => nomatch h
  | i :: is, e :: es, ⟨hlt, hrest⟩, e', hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · omega
    · exact pos_of_inBounds hrest e' hm'

private theorem carry_add_mul_lt {c i e s : Nat} (hc : c < s) (hi : i < e) :
    c + i * s < e * s := by
  have h1 : i + 1 ≤ e := hi
  have h2 : (i + 1) * s ≤ e * s := Nat.mul_le_mul_right s h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Every in-bounds offset plus a carry below `minS` lies strictly below `spanFrom minS`. -/
theorem elemOff_lt_spanFrom :
    ∀ {minS : Nat} {ext strides idx : List Nat},
      PositiveStridedFrom minS ext strides →
      InBounds idx ext →
      ∀ {c : Nat}, c < minS →
      c + elemOff idx strides < spanFrom minS ext strides
  | _, [], [], [], _, _, _, hc => by simpa [elemOff, spanFrom] using hc
  | _, e :: es, s :: ss, i :: is, ⟨hle, _, hrest⟩, ⟨hi, hib⟩, c, hc => by
    simp only [elemOff, spanFrom]
    have := elemOff_lt_spanFrom hrest hib (carry_add_mul_lt (Nat.lt_of_lt_of_le hc hle) hi); omega
  | _, [], [], _ :: _, _, hb, _, _ | _, [], _ :: _, _, hs, _, _, _
  | _, _ :: _, [], _, hs, _, _, _ | _, _ :: _, _ :: _, [], _, hb, _, _ => by cases ‹False›

/-- Every in-bounds element offset of a positive-stride layout lies strictly below its span. -/
theorem elemOff_lt_span {ext strides idx : List Nat}
    (hs : PositiveStrided ext strides) (hb : InBounds idx ext) :
    elemOff idx strides < spanFrom 1 ext strides := by
  simpa using elemOff_lt_spanFrom hs hb (c := 0) (by omega)

private theorem div_mod_unique {c₁ c₂ i₁ i₂ s : Nat}
    (h1 : c₁ < s) (h2 : c₂ < s) (heq : c₁ + i₁ * s = c₂ + i₂ * s) :
    c₁ = c₂ ∧ i₁ = i₂ := by
  have hi : i₁ = i₂ := by
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | he | hgt
    · have := carry_add_mul_lt h1 hlt; omega
    · exact he
    · have := carry_add_mul_lt h2 hgt; omega
  subst hi; exact ⟨by omega, rfl⟩

private theorem elemOff_injective_aux :
    ∀ {minS : Nat} {ext strides idx₁ idx₂ : List Nat},
      PositiveStridedFrom minS ext strides →
      InBounds idx₁ ext →
      InBounds idx₂ ext →
      ∀ {c₁ c₂ : Nat}, c₁ < minS → c₂ < minS →
      c₁ + elemOff idx₁ strides = c₂ + elemOff idx₂ strides →
      c₁ = c₂ ∧ idx₁ = idx₂
  | _, [], [], [], [], _, _, _, _, _, _, _, heq => ⟨by simpa [elemOff] using heq, rfl⟩
  | _, e :: es, s :: ss, i₁ :: is₁, i₂ :: is₂, ⟨hle, _, hrest⟩,
      ⟨hi₁, hib₁⟩, ⟨hi₂, hib₂⟩, c₁, c₂, hc₁, hc₂, heq => by
    simp only [elemOff] at heq
    have hc₁s := Nat.lt_of_lt_of_le hc₁ hle; have hc₂s := Nat.lt_of_lt_of_le hc₂ hle
    obtain ⟨hpair, his⟩ := elemOff_injective_aux hrest hib₁ hib₂ (carry_add_mul_lt hc₁s hi₁)
      (carry_add_mul_lt hc₂s hi₂) (by omega)
    obtain ⟨hc, hi⟩ := div_mod_unique hc₁s hc₂s hpair
    exact ⟨hc, by rw [hi, his]⟩
  | _, [], [], _ :: _, _, _, hb1, _, _, _, _, _, _ | _, [], [], _, _ :: _, _, _, hb2, _, _, _, _, _
  | _, [], _ :: _, _, _, hs, _, _, _, _, _, _, _ | _, _ :: _, [], _, _, hs, _, _, _, _, _, _, _
  | _, _ :: _, _ :: _, [], _, _, hb1, _, _, _, _, _, _ | _, _ :: _, _ :: _, _, [], _, _, hb2, _, _, _, _, _ => by cases ‹False›

/-- **Main strided layout injectivity theorem (`V54b`)**: for any positive non-overlapping
strided tensor layout (`PositiveStrided`), distinct in-bounds indices yield distinct element
offsets. -/
theorem elemOff_injective {L : TensorLayout} (hs : PositiveStrided L.ext L.strides)
    {idx₁ idx₂ : List Nat} (hb₁ : InBounds idx₁ L.ext) (hb₂ : InBounds idx₂ L.ext)
    (heq : elemOff idx₁ L.strides = elemOff idx₂ L.strides) :
    idx₁ = idx₂ := by
  have heq' : 0 + elemOff idx₁ L.strides = 0 + elemOff idx₂ L.strides := by omega
  exact (elemOff_injective_aux hs hb₁ hb₂ (by omega) (by omega) heq').2

/-- Contiguous tensor layout injectivity (no extra extent positivity needed: `InBounds` implies it). -/
theorem elemOff_contiguous_injective {ext idx₁ idx₂ : List Nat}
    (hb₁ : InBounds idx₁ ext) (hb₂ : InBounds idx₂ ext)
    (heq : elemOff idx₁ (contiguousStrides ext) = elemOff idx₂ (contiguousStrides ext)) :
    idx₁ = idx₂ :=
  elemOff_injective (L := ⟨ext, contiguousStrides ext⟩)
    (contiguousStrides_positive ext (pos_of_inBounds hb₁)) hb₁ hb₂ heq

theorem dt_bits_pos (dt : DT) : 0 < dt.bits := by
  cases dt <;> decide

/-- Bit-offset injectivity for any Metal 4 tensor element type `dt : DT` (including sub-byte
packed formats `int2b`, `int4b`, `fp4e2m1`, `fp8e4m3`, `fp8e5m2`, `f16`, `bf16`, `f32`). -/
theorem bitOff_injective {L : TensorLayout} (dt : DT) (hs : PositiveStrided L.ext L.strides)
    {idx₁ idx₂ : List Nat} (hb₁ : InBounds idx₁ L.ext) (hb₂ : InBounds idx₂ L.ext)
    (heq : elemOff idx₁ L.strides * dt.bits = elemOff idx₂ L.strides * dt.bits) :
    idx₁ = idx₂ := by
  have hbits := dt_bits_pos dt
  have hoff : elemOff idx₁ L.strides = elemOff idx₂ L.strides :=
    Nat.eq_of_mul_eq_mul_right hbits heq
  exact elemOff_injective hs hb₁ hb₂ hoff

/-! ## Cooperative tensor layout injectivity (`Tensor.frag`, `Tensor.index`, `Tensor.layout`) -/

/-- All 32 SIMD lanes map to distinct `(row, col)` fragment origins in `Tensor.frag`. -/
theorem frag_injective : ∀ a b : Fin 32, frag a.val = frag b.val → a = b := by
  decide

/-- Every SIMD lane's fragment origin lies in `[0, 8) × {0, 2, 4, 6}`. -/
theorem frag_bounds : ∀ a : Fin 32,
    (frag a.val).1 < 8 ∧ (frag a.val).2 < 8 ∧ (frag a.val).2 % 2 = 0 := by
  decide

/-- `Tensor.index` is injective for any transpose flag. -/
theorem index_injective (trans : Bool) {a b : Nat × Nat}
    (h : Tensor.index a trans = Tensor.index b trans) : a = b := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases trans <;> simp only [Tensor.index, Bool.false_eq_true, ↓reduceIte] at h
  · have hlist := congrArg Array.toList h
    simp only [List.cons.injEq, and_true] at hlist
    exact Prod.ext (Int.ofNat.inj hlist.2) (Int.ofNat.inj hlist.1)
  · have hlist := congrArg Array.toList h
    simp only [List.cons.injEq, and_true] at hlist
    exact Prod.ext (Int.ofNat.inj hlist.1) (Int.ofNat.inj hlist.2)

/-- The cooperative tile coordinate formula used in `Tensor.layout`: thread `t` (in `0 .. 32*gr*gc-1`),
block-row index `kr`, block-col index `kc`, and pair offset `p ∈ {0, 1}` map to `(row, col)`. -/
def coopCoord (gr gc t kr kc p : Nat) : Nat × Nat :=
  let s := t / SIMD
  let sr := s / gc
  let sc := s % gc
  let (fr, fc) := frag (t % SIMD)
  ((sr + gr * kr) * 8 + fr, (sc + gc * kc) * 8 + fc + p)

private theorem coopTile_injective {gr gc t₁ t₂ : Nat} (kr₁ kr₂ kc₁ kc₂ : Nat)
    (hgc : 0 < gc) (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc))
    (f : Nat → Nat × Nat) (hfinj : ∀ a b : Fin 32, f a.val = f b.val → a = b)
    (hfr : (f (t₁ % SIMD)).1 = (f (t₂ % SIMD)).1)
    (hfc : (f (t₁ % SIMD)).2 = (f (t₂ % SIMD)).2)
    (hbr : t₁ / SIMD / gc + gr * kr₁ = t₂ / SIMD / gc + gr * kr₂)
    (hbc : t₁ / SIMD % gc + gc * kc₁ = t₂ / SIMD % gc + gc * kc₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ := by
  have hl₁ : t₁ % SIMD < 32 := Nat.mod_lt t₁ (by decide)
  have hl₂ : t₂ % SIMD < 32 := Nat.mod_lt t₂ (by decide)
  have hlane : t₁ % SIMD = t₂ % SIMD :=
    congrArg Fin.val (hfinj ⟨t₁ % SIMD, hl₁⟩ ⟨t₂ % SIMD, hl₂⟩ (Prod.ext hfr hfc))
  have hs₁ : t₁ / SIMD < gr * gc := Nat.div_lt_of_lt_mul (by unfold SIMD at ht₁ ⊢; omega)
  have hs₂ : t₂ / SIMD < gr * gc := Nat.div_lt_of_lt_mul (by unfold SIMD at ht₂ ⊢; omega)
  have hsr₁ : t₁ / SIMD / gc < gr := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs₁)
  have hsr₂ : t₂ / SIMD / gc < gr := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs₂)
  have hbr' : t₁ / SIMD / gc + kr₁ * gr = t₂ / SIMD / gc + kr₂ * gr := by
    rw [Nat.mul_comm kr₁ gr, Nat.mul_comm kr₂ gr]; exact hbr
  have hbc' : t₁ / SIMD % gc + kc₁ * gc = t₂ / SIMD % gc + kc₂ * gc := by
    rw [Nat.mul_comm kc₁ gc, Nat.mul_comm kc₂ gc]; exact hbc
  obtain ⟨hsr, hkr⟩ := div_mod_unique hsr₁ hsr₂ hbr'
  obtain ⟨hsc, hkc⟩ := div_mod_unique (Nat.mod_lt _ hgc) (Nat.mod_lt _ hgc) hbc'
  have hs : t₁ / SIMD = t₂ / SIMD := by
    rw [← Nat.div_add_mod (t₁ / SIMD) gc, ← Nat.div_add_mod (t₂ / SIMD) gc, hsr, hsc]
  exact ⟨by rw [← Nat.div_add_mod t₁ SIMD, ← Nat.div_add_mod t₂ SIMD, hs, hlane], hkr, hkc⟩

/-- Cooperative tile coordinate injectivity: no two distinct `(thread, kr, kc, pairBit)` tuples
map to the same `(row, col)` matrix element in `Tensor.layout`. -/
theorem coopCoord_injective {gr gc : Nat} (hgc : 0 < gc)
    {t₁ t₂ kr₁ kr₂ kc₁ kc₂ p₁ p₂ : Nat}
    (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc))
    (hp₁ : p₁ < 2) (hp₂ : p₂ < 2)
    (heq : coopCoord gr gc t₁ kr₁ kc₁ p₁ = coopCoord gr gc t₂ kr₂ kc₂ p₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ ∧ p₁ = p₂ := by
  unfold coopCoord at heq
  have hrow := congrArg Prod.fst heq; have hcol := congrArg Prod.snd heq
  have hb₁ := frag_bounds ⟨t₁ % SIMD, Nat.mod_lt t₁ (by decide)⟩
  have hb₂ := frag_bounds ⟨t₂ % SIMD, Nat.mod_lt t₂ (by decide)⟩
  dsimp only at hrow hcol hb₁ hb₂
  obtain ⟨ht, hkr, hkc⟩ := coopTile_injective kr₁ kr₂ kc₁ kc₂ hgc ht₁ ht₂ frag frag_injective
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨ht, hkr, hkc, by omega⟩

/-- All 32 SIMD lanes map to distinct `(row, col)` base origins in `Tensor.fragNax`. -/
theorem fragNax_injective : ∀ a b : Fin 32, fragNax a.val = fragNax b.val → a = b := by
  decide

/-- Every SIMD lane's NAX 16×16 base origin lies in `[0, 8) × {0, 4, 8, 12}`. -/
theorem fragNax_bounds : ∀ a : Fin 32,
    (fragNax a.val).1 < 8 ∧ (fragNax a.val).2 < 16 ∧ (fragNax a.val).2 % 4 = 0 := by
  decide

/-- The NAX 16×16 cooperative tile coordinate formula used in `Tensor.layoutNax`: thread `t`
(in `0 .. 32*gr*gc-1`), block-row index `kr`, block-col index `kc`, half-tile row bit `dr ∈ {0, 1}`,
and lane-local column offset `dc ∈ {0, 1, 2, 3}` map to `(row, col)`. -/
def coopCoordNax (gr gc t kr kc dr dc : Nat) : Nat × Nat :=
  let s := t / SIMD
  let sr := s / gc
  let sc := s % gc
  let (fr, fc) := fragNax (t % SIMD)
  ((sr + gr * kr) * 16 + fr + dr * 8, (sc + gc * kc) * 16 + fc + dc)

/-- NAX 16×16 cooperative tile coordinate injectivity: no two distinct
`(thread, kr, kc, dr, dc)` tuples map to the same `(row, col)` matrix element in `Tensor.layoutNax`. -/
theorem coopCoordNax_injective {gr gc : Nat} (hgc : 0 < gc)
    {t₁ t₂ kr₁ kr₂ kc₁ kc₂ dr₁ dr₂ dc₁ dc₂ : Nat}
    (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc))
    (hdr₁ : dr₁ < 2) (hdr₂ : dr₂ < 2)
    (hdc₁ : dc₁ < 4) (hdc₂ : dc₂ < 4)
    (heq : coopCoordNax gr gc t₁ kr₁ kc₁ dr₁ dc₁ = coopCoordNax gr gc t₂ kr₂ kc₂ dr₂ dc₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ ∧ dr₁ = dr₂ ∧ dc₁ = dc₂ := by
  unfold coopCoordNax at heq
  have hrow := congrArg Prod.fst heq; have hcol := congrArg Prod.snd heq
  have hb₁ := fragNax_bounds ⟨t₁ % SIMD, Nat.mod_lt t₁ (by decide)⟩
  have hb₂ := fragNax_bounds ⟨t₂ % SIMD, Nat.mod_lt t₂ (by decide)⟩
  dsimp only at hrow hcol hb₁ hb₂
  obtain ⟨ht, hkr, hkc⟩ := coopTile_injective kr₁ kr₂ kc₁ kc₂ hgc ht₁ ht₂ fragNax fragNax_injective
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨ht, hkr, hkc, by omega, by omega⟩

/-! ## Tensor slice layout preservation and element-pointer soundness -/

/-- Element-wise coordinate addition (`offs + idx`). -/
def addCoord : List Nat → List Nat → List Nat
  | [], [] => []
  | o :: os, i :: is => (o + i) :: addCoord os is
  | _, _ => []

/-- A slice `(offs, newExt)` lies within `parentExt`: same rank and `o + e ≤ pe` in every
dimension. -/
def SliceInBounds : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | o :: os, e :: es, p :: ps => o + e ≤ p ∧ SliceInBounds os es ps
  | _, _, _ => False

/-- A sliced tensor view: base element offset `elemOff offs L.strides` plus the sliced layout
(keeping parent strides with the new extents). -/
structure SlicedLayout where
  baseOff : Nat
  layout : TensorLayout
  deriving Repr, DecidableEq, Inhabited

/-- Slice transformation corresponding to `air.slice_private_tensor_private_tensor`: shifts the
base element offset by `elemOff offs L.strides`, keeps `L.strides`, and sets extents to `newExt`. -/
def TensorLayout.slice (L : TensorLayout) (offs newExt : List Nat) : SlicedLayout :=
  { baseOff := elemOff offs L.strides
    layout := { ext := newExt, strides := L.strides } }

/-- Chained slice on an already sliced layout. -/
def SlicedLayout.slice (S : SlicedLayout) (offs newExt : List Nat) : SlicedLayout :=
  { baseOff := S.baseOff + elemOff offs S.layout.strides
    layout := { ext := newExt, strides := S.layout.strides } }

/-- Backing linear element offset of coordinate `idx` inside a sliced layout. -/
def SlicedLayout.backingElemOff (S : SlicedLayout) (idx : List Nat) : Nat :=
  S.baseOff + elemOff idx S.layout.strides

/-- Byte offset of linear element offset `off` for element type `dt` (matching `Desc.addr`). -/
def elemByteOff (dt : DT) (off : Nat) : Nat :=
  (off * dt.bits) / 8

/-- Backing byte address computed by `air.get_data_pointer_private_tensor`:
`base + elemByteOff dt (elemOff idx strides)`. -/
def elemPtrAddr (base : Nat) (dt : DT) (strides idx : List Nat) : Nat :=
  base + elemByteOff dt (elemOff idx strides)

/-- Monotonicity of `PositiveStridedFrom` in the stride lower bound `minS`. -/
theorem positiveStridedFrom_mono {minS₁ minS₂ : Nat} (hle : minS₁ ≤ minS₂) :
    ∀ {ext strides : List Nat}, PositiveStridedFrom minS₂ ext strides →
      PositiveStridedFrom minS₁ ext strides
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hmin, hpos, hrest⟩ => ⟨Nat.le_trans hle hmin, hpos, hrest⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem slice_positiveStridedFrom :
    ∀ {minS : Nat} {offs newExt parentExt strides : List Nat},
      PositiveStridedFrom minS parentExt strides →
      SliceInBounds offs newExt parentExt →
      PositiveStridedFrom minS newExt strides
  | _, [], [], [], [], _, _ => trivial
  | _, _ :: _, e :: _, p :: _, s :: _, ⟨hmin, hpos, hrest⟩, ⟨hbound, hsb⟩ =>
    ⟨hmin, hpos, positiveStridedFrom_mono (Nat.mul_le_mul_right s (by omega)) (slice_positiveStridedFrom hrest hsb)⟩
  | _, [], [], [], _ :: _, h, _ | _, [], [], _ :: _, _, _, h | _, [], _ :: _, _, _, _, h
  | _, _ :: _, [], _, _, _, h | _, _ :: _, _ :: _, [], _, _, h | _, _ :: _, _ :: _, _ :: _, [], h, _ => nomatch h

/-- **Slice layout preservation**: any in-bounds slice of a `PositiveStrided` tensor layout
preserves the `PositiveStrided` non-overlapping stride invariant. -/
theorem slice_positiveStrided {L : TensorLayout} {offs newExt : List Nat}
    (hs : PositiveStrided L.ext L.strides) (hb : SliceInBounds offs newExt L.ext) :
    PositiveStrided (L.slice offs newExt).layout.ext (L.slice offs newExt).layout.strides :=
  slice_positiveStridedFrom hs hb

/-- Every in-bounds coordinate of an in-bounds slice translates to an in-bounds parent coordinate. -/
theorem slice_inBounds_parent :
    ∀ {offs newExt parentExt idx : List Nat},
      SliceInBounds offs newExt parentExt →
      InBounds idx newExt →
      InBounds (addCoord offs idx) parentExt
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨hbound, hsb⟩, ⟨hlt, hib⟩ =>
    ⟨by omega, slice_inBounds_parent hsb hib⟩
  | [], [], [], _ :: _, _, h | [], [], _ :: _, _, h, _ | [], _ :: _, _, _, h, _
  | _ :: _, [], _, _, h, _ | _ :: _, _ :: _, [], _, h, _ | _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

/-- Element-offset linearity under `addCoord`: `elemOff offs strides + elemOff idx strides =
elemOff (addCoord offs idx) strides` whenever `offs` and `idx` have equal rank. -/
theorem elemOff_addCoord :
    ∀ {offs idx strides : List Nat},
      offs.length = idx.length →
      elemOff offs strides + elemOff idx strides = elemOff (addCoord offs idx) strides
  | [], [], _, _ | _ :: _, _ :: _, [], _ => by simp [elemOff, addCoord]
  | _ :: _, _ :: _, _ :: ss, h => by
    have := elemOff_addCoord (strides := ss) (by simpa using h)
    simp only [elemOff, addCoord, Nat.add_mul]; omega
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem length_eq_of_inBounds : ∀ {idx ext : List Nat}, InBounds idx ext → idx.length = ext.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hr⟩ => congrArg Nat.succ (length_eq_of_inBounds hr)
  | [], _ :: _, h | _ :: _, [], h => nomatch h

theorem length_eq_of_sliceInBounds :
    ∀ {offs newExt parentExt : List Nat},
      SliceInBounds offs newExt parentExt → offs.length = newExt.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, hr⟩ => congrArg Nat.succ (length_eq_of_sliceInBounds hr)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => nomatch h

/-- A sliced view's backing element offset equals the parent layout's `elemOff` at `offs + idx`. -/
theorem slice_backingElemOff_eq {L : TensorLayout} {offs newExt idx : List Nat}
    (hs : SliceInBounds offs newExt L.ext) (hi : InBounds idx newExt) :
    (L.slice offs newExt).backingElemOff idx = elemOff (addCoord offs idx) L.strides := by
  unfold SlicedLayout.backingElemOff TensorLayout.slice
  exact elemOff_addCoord ((length_eq_of_sliceInBounds hs).trans (length_eq_of_inBounds hi).symm)

/-- **Slice backing-bounds soundness**: every in-bounds access to an in-bounds slice lies strictly
below the parent tensor's backing span. -/
theorem slice_elemOff_lt_parent_span {L : TensorLayout} {offs newExt idx : List Nat}
    (hstr : PositiveStrided L.ext L.strides)
    (hs : SliceInBounds offs newExt L.ext)
    (hi : InBounds idx newExt) :
    (L.slice offs newExt).backingElemOff idx < spanFrom 1 L.ext L.strides := by
  rw [slice_backingElemOff_eq hs hi]
  exact elemOff_lt_span hstr (slice_inBounds_parent hs hi)

/-- **Slice injectivity**: distinct in-bounds coordinates of an in-bounds slice map to distinct
backing element offsets (no aliasing introduced by slicing). -/
theorem slice_elemOff_injective {L : TensorLayout} {offs newExt idx₁ idx₂ : List Nat}
    (hstr : PositiveStrided L.ext L.strides)
    (hs : SliceInBounds offs newExt L.ext)
    (hi₁ : InBounds idx₁ newExt) (hi₂ : InBounds idx₂ newExt)
    (heq : (L.slice offs newExt).backingElemOff idx₁ = (L.slice offs newExt).backingElemOff idx₂) :
    idx₁ = idx₂ := by
  have hstr' := slice_positiveStrided hstr hs
  simp only [SlicedLayout.backingElemOff, TensorLayout.slice] at heq
  have hoff : elemOff idx₁ L.strides = elemOff idx₂ L.strides := by omega
  exact elemOff_injective (L := (L.slice offs newExt).layout) hstr' hi₁ hi₂ hoff

/-- Transitive composition of `SliceInBounds` for nested slices. -/
theorem slice_compose_inBounds :
    ∀ {o₁ e₁ o₂ e₂ p : List Nat},
      SliceInBounds o₁ e₁ p →
      SliceInBounds o₂ e₂ e₁ →
      SliceInBounds (addCoord o₁ o₂) e₂ p := by
  intro o₁; induction o₁ with
  | nil => intro e₁ o₂ e₂ p h1 h2; cases e₁ <;> cases p <;> cases o₂ <;> cases e₂ <;> simp_all [SliceInBounds, addCoord]
  | cons a as ih =>
    intro e₁ o₂ e₂ p h1 h2
    cases e₁ <;> cases p <;> simp only [SliceInBounds] at h1
    cases o₂ <;> cases e₂ <;> simp only [SliceInBounds] at h2
    exact ⟨by omega, ih h1.2 h2.2⟩

/-- Nested slices compose into a single slice at `addCoord o₁ o₂`. -/
theorem slice_compose_baseOff {L : TensorLayout} {o₁ e₁ o₂ e₂ : List Nat}
    (hlen : o₁.length = o₂.length) :
    ((L.slice o₁ e₁).slice o₂ e₂).baseOff = (L.slice (addCoord o₁ o₂) e₂).baseOff := by
  unfold SlicedLayout.slice TensorLayout.slice
  exact elemOff_addCoord hlen

/-- Every byte-sized element type (`8 ≤ dt.bits`) has `dt.bits = 8 * dt.size`. -/
theorem dt_bits_eq_eight_mul_size {dt : DT} (h : 8 ≤ dt.bits) : dt.bits = 8 * dt.size := by
  cases dt <;> simp_all [DT.bits, DT.size]

/-- For byte-sized element types, `elemByteOff dt off = off * dt.size`. -/
theorem elemByteOff_byteSized {dt : DT} (h : 8 ≤ dt.bits) (off : Nat) :
    elemByteOff dt off = off * dt.size := by
  unfold elemByteOff
  rw [dt_bits_eq_eight_mul_size h, ← Nat.mul_assoc, Nat.mul_comm off 8, Nat.mul_assoc]
  exact Nat.mul_div_right (off * dt.size) (by omega)

/-- **Element-pointer bounds soundness**: for any byte-sized `dt`, positive-strided layout `L`,
and in-bounds coordinate `idx`, the element pointer dereference `[addr, addr + dt.size)` lies
within `[base, base + spanFrom 1 L.ext L.strides * dt.size)`. -/
theorem elemPtrAddr_bounds {L : TensorLayout} {dt : DT} {base : Nat} {idx : List Nat}
    (hbyte : 8 ≤ dt.bits)
    (hstr : PositiveStrided L.ext L.strides)
    (hi : InBounds idx L.ext) :
    elemPtrAddr base dt L.strides idx + dt.size ≤ base + spanFrom 1 L.ext L.strides * dt.size := by
  unfold elemPtrAddr
  rw [elemByteOff_byteSized hbyte]
  have hlt : elemOff idx L.strides < spanFrom 1 L.ext L.strides := elemOff_lt_span hstr hi
  have hle : elemOff idx L.strides + 1 ≤ spanFrom 1 L.ext L.strides := hlt
  have hmul : (elemOff idx L.strides + 1) * dt.size ≤ spanFrom 1 L.ext L.strides * dt.size :=
    Nat.mul_le_mul_right dt.size hle
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- **Element-pointer injectivity** (general, including byte-aligned sub-byte packed formats):
distinct in-bounds coordinates with byte-aligned bit offsets map to distinct backing byte
addresses `elemPtrAddr base dt L.strides idx`. -/
theorem elemPtrAddr_aligned_injective {L : TensorLayout} {dt : DT} {base : Nat}
    {idx₁ idx₂ : List Nat}
    (hstr : PositiveStrided L.ext L.strides)
    (hi₁ : InBounds idx₁ L.ext) (hi₂ : InBounds idx₂ L.ext)
    (hal₁ : elemOff idx₁ L.strides * dt.bits % 8 = 0)
    (hal₂ : elemOff idx₂ L.strides * dt.bits % 8 = 0)
    (heq : elemPtrAddr base dt L.strides idx₁ = elemPtrAddr base dt L.strides idx₂) :
    idx₁ = idx₂ := by
  unfold elemPtrAddr elemByteOff at heq
  have hdiv : elemOff idx₁ L.strides * dt.bits / 8 = elemOff idx₂ L.strides * dt.bits / 8 := by omega
  have hbit : elemOff idx₁ L.strides * dt.bits = elemOff idx₂ L.strides * dt.bits := by omega
  exact bitOff_injective dt hstr hi₁ hi₂ hbit

/-- Element-pointer injectivity for all byte-sized element types (`f32`, `f16`, `bf16`, `i8`..`u32`,
`fp8e4m3`, `fp8e5m2`, `ue8m0`). -/
theorem elemPtrAddr_injective {L : TensorLayout} {dt : DT} {base : Nat}
    {idx₁ idx₂ : List Nat}
    (hbyte : 8 ≤ dt.bits)
    (hstr : PositiveStrided L.ext L.strides)
    (hi₁ : InBounds idx₁ L.ext) (hi₂ : InBounds idx₂ L.ext)
    (heq : elemPtrAddr base dt L.strides idx₁ = elemPtrAddr base dt L.strides idx₂) :
    idx₁ = idx₂ := by
  have hbits := dt_bits_eq_eight_mul_size hbyte
  refine elemPtrAddr_aligned_injective hstr hi₁ hi₂ ?_ ?_ heq
  · rw [hbits, ← Nat.mul_assoc, Nat.mul_comm _ 8, Nat.mul_assoc]; exact Nat.mul_mod_right 8 _
  · rw [hbits, ← Nat.mul_assoc, Nat.mul_comm _ 8, Nat.mul_assoc]; exact Nat.mul_mod_right 8 _

/-- **Sliced element-pointer equivalence**: taking an element pointer at `idx` from a sliced tensor
descriptor (`base + elemByteOff dt (elemOff offs strides)`) yields the exact same backing byte
address as taking the element pointer at `addCoord offs idx` on the parent tensor. -/
theorem slice_elemPtrAddr_eq {dt : DT} {base : Nat} {offs idx strides : List Nat}
    (hbyte : 8 ≤ dt.bits) (hlen : offs.length = idx.length) :
    elemPtrAddr (base + elemByteOff dt (elemOff offs strides)) dt strides idx =
      elemPtrAddr base dt strides (addCoord offs idx) := by
  unfold elemPtrAddr
  rw [elemByteOff_byteSized hbyte, elemByteOff_byteSized hbyte, elemByteOff_byteSized hbyte,
      ← elemOff_addCoord hlen, Nat.add_mul]
  omega

/-- **Sliced element-pointer bounds soundness**: every element pointer dereference through an
in-bounds slice of a `PositiveStrided` tensor lies within the parent tensor's backing byte span. -/
theorem slice_elemPtrAddr_bounds {L : TensorLayout} {dt : DT} {base : Nat}
    {offs newExt idx : List Nat}
    (hbyte : 8 ≤ dt.bits)
    (hstr : PositiveStrided L.ext L.strides)
    (hs : SliceInBounds offs newExt L.ext)
    (hi : InBounds idx newExt) :
    elemPtrAddr (base + elemByteOff dt (elemOff offs L.strides)) dt L.strides idx + dt.size ≤
      base + spanFrom 1 L.ext L.strides * dt.size := by
  have hlen : offs.length = idx.length :=
    (length_eq_of_sliceInBounds hs).trans (length_eq_of_inBounds hi).symm
  rw [slice_elemPtrAddr_eq hbyte hlen]
  exact elemPtrAddr_bounds hbyte hstr (slice_inBounds_parent hs hi)

/-- Any non-empty layout admits an in-bounds coordinate (the all-zeros origin). -/
private theorem exists_inBounds_of_pos :
    ∀ {ext : List Nat}, (∀ e ∈ ext, 0 < e) → ∃ idx, InBounds idx ext
  | [], _ => ⟨[], trivial⟩
  | e :: es, hpos => by
    have he : 0 < e := hpos e (List.mem_cons_self ..)
    obtain ⟨is, his⟩ := exists_inBounds_of_pos (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    exact ⟨0 :: is, ⟨he, his⟩⟩

/-- **Out-of-bounds slice witness**: if a non-empty slice `(offs, newExt)` of matching rank fails
`SliceInBounds offs newExt parentExt`, there exists an in-bounds slice coordinate `idx` whose
translated parent coordinate `addCoord offs idx` escapes `parentExt`. -/
theorem slice_oob_witness :
    ∀ {offs newExt parentExt : List Nat},
      offs.length = newExt.length →
      newExt.length = parentExt.length →
      (∀ e ∈ newExt, 0 < e) →
      ¬ SliceInBounds offs newExt parentExt →
      ∃ idx, InBounds idx newExt ∧ ¬ InBounds (addCoord offs idx) parentExt
  | [], [], [], _, _, _, hnot => absurd trivial hnot
  | [], [], _ :: _, _, h2, _, _ => by simp at h2
  | [], _ :: _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2
  | o :: os, e :: es, p :: ps, h1, h2, hpos, hnot => by
    have he : 0 < e := hpos e (List.mem_cons_self ..)
    have hpos' : ∀ x ∈ es, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    by_cases hbound : o + e ≤ p
    · have hnot' : ¬ SliceInBounds os es ps := fun hs => hnot ⟨hbound, hs⟩
      obtain ⟨is, his, hoob⟩ := slice_oob_witness (by simpa using h1) (by simpa using h2) hpos' hnot'
      exact ⟨0 :: is, ⟨he, his⟩, fun ⟨_, hr⟩ => hoob hr⟩
    · obtain ⟨is, his⟩ := exists_inBounds_of_pos hpos'
      refine ⟨(e - 1) :: is, ⟨by omega, his⟩, ?_⟩
      simp only [addCoord, InBounds]
      intro ⟨hlt, _⟩
      omega

/-! ## 64-bit pointer-window and `Ptr.ofAddr` slot preservation (`P0-11a`) -/

private theorem ofAddr_ofNat_eq {n : Nat} (hn : n < 2 ^ 64) :
    Ptr.ofAddr (UInt64.ofNat n) =
      if n / 2 ^ 40 < firstId then ⟨0, (n : Int)⟩
      else ⟨n / 2 ^ 40, (n : Int) - (((n / 2 ^ 40 : Nat) : Int) * 2 ^ 40 + 2 ^ 39)⟩ := by
  unfold Ptr.ofAddr; dsimp only
  have hx : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  have hu : ((UInt64.ofNat n) >>> 40).toNat = n / 2 ^ 40 := by
    simp [UInt64.toNat_shiftRight, hx, Nat.shiftRight_eq_div_pow]
  rw [hu, hx]

private theorem sliceBaseOk_iff {oldBase newBase : Int} :
    sliceBaseOk oldBase newBase = true ↔
      (0 ≤ oldBase ∧ oldBase < 2 ^ 64) ∧ (0 ≤ newBase ∧ newBase < 2 ^ 64) ∧
      let op := Ptr.ofAddr (UInt64.ofNat oldBase.toNat)
      let np := Ptr.ofAddr (UInt64.ofNat newBase.toNat)
      (firstId ≤ op.alloc → np.alloc = op.alloc) ∧ (op.alloc < firstId → np.alloc < firstId) := by
  unfold sliceBaseOk
  by_cases hb : (oldBase < 0 || oldBase ≥ 2 ^ 64 || newBase < 0 || newBase ≥ 2 ^ 64) = true
  · rw [ite_eq_left hb]; simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    simp only [Bool.false_eq_true, false_iff]; omega
  · rw [ite_eq_right hb]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
    dsimp only; split <;> simp only [beq_iff_eq, decide_eq_true_eq] <;> constructor <;> intro h <;>
      first | exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => h, fun _ => by omega⟩
            | exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => by omega, fun _ => h⟩
            | exact h.2.2.1 (by omega)
            | exact h.2.2.2 (by omega)

/-- **Pointer-window & slot-preservation soundness (`P0-11a`)**: whenever `sliceBaseOk oldBase newBase`
accepts a slice base shift, both coordinates stay within `[0, 2^64)`, `Ptr.ofAddr` preserves the
exact allocation ID (never escaping across a `2^40` slot boundary or wrapping mod `2^64` into
`alloc = 0` or an adjacent buffer), and for any tracked allocation (`alloc ≥ firstId`), the shifted
offset equals `oldPtr.off + (newBase - oldBase)` strictly inside `[-2^39, 2^39)`. -/
theorem sliceBase_preserves_alloc_window {oldBase newBase : Int}
    (h : sliceBaseOk oldBase newBase = true) :
    (0 ≤ oldBase ∧ oldBase < 2 ^ 64) ∧
    (0 ≤ newBase ∧ newBase < 2 ^ 64) ∧
    (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).alloc =
      (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc ∧
    (firstId ≤ (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc →
      (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).off =
        (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).off + (newBase - oldBase) ∧
      -(2 ^ 39 : Int) ≤ (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).off ∧
      (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).off < 2 ^ 39) := by
  obtain ⟨⟨ho0, ho64⟩, ⟨hn0, hn64⟩, htrk, hraw⟩ := sliceBaseOk_iff.1 h
  have hofO := ofAddr_ofNat_eq (n := oldBase.toNat) (by omega)
  have hofN := ofAddr_ofNat_eq (n := newBase.toNat) (by omega)
  have heq : (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).alloc =
      (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc := by
    by_cases hge : firstId ≤ (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc
    · exact htrk hge
    · have hlt := hraw (by omega)
      rw [hofO] at hge ⊢; rw [hofN] at hlt ⊢; split at hge <;> split at hlt <;> simp_all
  refine ⟨⟨ho0, ho64⟩, ⟨hn0, hn64⟩, heq, fun hge => ?_⟩
  have hdivO : ¬ oldBase.toNat / 2 ^ 40 < firstId := fun hc => by rw [hofO, ite_eq_left hc] at hge; simp [firstId] at hge
  have hdivN : ¬ newBase.toNat / 2 ^ 40 < firstId := fun hc => by rw [← heq, hofN, ite_eq_left hc] at hge; simp [firstId] at hge
  rw [hofO, ite_eq_right hdivO] at heq ⊢; rw [hofN, ite_eq_right hdivN] at heq ⊢
  dsimp only at heq ⊢; rw [heq]
  have hmod := Nat.mod_lt newBase.toNat (show 0 < 2 ^ 40 by decide)
  have hdm := Nat.div_add_mod newBase.toNat (2 ^ 40)
  rw [heq] at hdm; exact ⟨by omega, by omega, by omega⟩

/-- `sliceBaseOk` rejects any 64-bit underflow or overflow (`newBase < 0` or `newBase ≥ 2^64`). -/
theorem sliceBaseOk_rejects_wrap {oldBase newBase : Int}
    (hw : newBase < 0 ∨ newBase ≥ 2 ^ 64) :
    sliceBaseOk oldBase newBase = false :=
  Bool.eq_false_iff.2 fun h => by obtain ⟨_, ⟨h1, h2⟩, _⟩ := sliceBaseOk_iff.1 h; omega

/-- `sliceBaseOk` rejects any tracked-allocation shift that crosses a `2^40` slot boundary. -/
theorem sliceBaseOk_rejects_slot_escape {oldBase newBase : Int}
    (ho0 : 0 ≤ oldBase) (ho64 : oldBase < 2 ^ 64)
    (hn0 : 0 ≤ newBase) (hn64 : newBase < 2 ^ 64)
    (htrk : firstId ≤ oldBase.toNat / 2 ^ 40)
    (hesc : newBase.toNat / 2 ^ 40 ≠ oldBase.toNat / 2 ^ 40) :
    sliceBaseOk oldBase newBase = false :=
  Bool.eq_false_iff.2 fun h => by
    obtain ⟨_, _, htr, _⟩ := sliceBaseOk_iff.1 h
    have hofO := ofAddr_ofNat_eq (n := oldBase.toNat) (by omega)
    have hofN := ofAddr_ofNat_eq (n := newBase.toNat) (by omega)
    rw [hofO, ite_eq_right (by omega)] at htr
    have heq := htr htrk
    rw [hofN] at heq; split at heq
    · simp [firstId] at htrk heq; omega
    · exact hesc heq

/-- Any tracked-buffer slice shift whose resulting offset stays inside `[-2^39, 2^39)` (including
valid empty boundary slices where `oi ≥ ext[i]` and `ei ≤ 0`) passes `sliceBaseOk` and decodes via
`Ptr.ofAddr` to the exact shifted pointer inside the same allocation. -/
theorem sliceBaseOk_in_window {p : Ptr} {a : UInt64} {delta : Int}
    (ht : p.toAddr? = some a) (htrk : firstId ≤ p.alloc)
    (hlo : -(2 ^ 39 : Int) ≤ p.off + delta) (hhi : p.off + delta < 2 ^ 39) :
    sliceBaseOk (a.toNat : Int) ((a.toNat : Int) + delta) = true ∧
      Ptr.ofAddr (UInt64.ofNat ((a.toNat : Int) + delta).toNat) = ⟨p.alloc, p.off + delta⟩ := by
  have hofOld := ofAddr_toAddr p a ht
  obtain ⟨u, off⟩ := p; unfold Ptr.toAddr? at ht; dsimp only at ht htrk hlo hhi hofOld ⊢
  have hu0 : u ≠ 0 := by simp [firstId] at htrk; omega
  rw [ite_eq_right hu0] at ht
  split at ht
  · rename_i hwin; obtain ⟨_, hu24, hoffLo, hoffHi⟩ := hwin; cases ht
    have haNat : (UInt64.ofNat (u * 2 ^ 40 + (2 ^ 39 + off).toNat)).toNat =
        u * 2 ^ 40 + (2 ^ 39 + off).toNat := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have htoN : (((u * 2 ^ 40 + (2 ^ 39 + off).toNat : Nat) : Int) + delta).toNat =
        u * 2 ^ 40 + (2 ^ 39 + (off + delta)).toNat := by omega
    have hofNew : Ptr.ofAddr (UInt64.ofNat (u * 2 ^ 40 + (2 ^ 39 + (off + delta)).toNat)) = ⟨u, off + delta⟩ :=
      ofAddr_toAddr ⟨u, off + delta⟩ _ (by unfold Ptr.toAddr?; rw [ite_eq_right hu0, ite_eq_left ⟨htrk, hu24, hlo, hhi⟩])
    rw [haNat]
    exact ⟨sliceBaseOk_iff.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      by simp only [Int.toNat_natCast, htoN, hofOld, hofNew]; exact ⟨fun _ => trivial, fun h => by omega⟩⟩,
      by rw [htoN, hofNew]⟩
  · cases ht

end AIRLean.Sem.TensorProof
