import AIRLean.Sem.Tensor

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
  | _, [], [], _ :: _, _, hb, _, _ => nomatch hb
  | _, [], _ :: _, _, hs, _, _, _ => nomatch hs
  | _, _ :: _, [], _, hs, _, _, _ => nomatch hs
  | _, _ :: _, _ :: _, [], _, hb, _, _ => nomatch hb
  | _, e :: es, s :: ss, i :: is, ⟨hle, _hs, hrest⟩, ⟨hi, hib⟩, c, hc => by
    simp only [elemOff, spanFrom]
    have hcs : c < s := Nat.lt_of_lt_of_le hc hle
    have hc' : c + i * s < e * s := carry_add_mul_lt hcs hi
    have hrec := elemOff_lt_spanFrom hrest hib hc'
    omega

/-- Every in-bounds element offset of a positive-stride layout lies strictly below its span. -/
theorem elemOff_lt_span {ext strides idx : List Nat}
    (hs : PositiveStrided ext strides) (hb : InBounds idx ext) :
    elemOff idx strides < spanFrom 1 ext strides := by
  have h := elemOff_lt_spanFrom hs hb (c := 0) (by omega)
  simpa using h

private theorem div_mod_unique {c₁ c₂ i₁ i₂ s : Nat}
    (h1 : c₁ < s) (h2 : c₂ < s) (heq : c₁ + i₁ * s = c₂ + i₂ * s) :
    c₁ = c₂ ∧ i₁ = i₂ := by
  have hi : i₁ = i₂ := by
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | he | hgt
    · have hle : i₁ + 1 ≤ i₂ := hlt
      have hm : (i₁ + 1) * s ≤ i₂ * s := Nat.mul_le_mul_right s hle
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · exact he
    · have hle : i₂ + 1 ≤ i₁ := hgt
      have hm : (i₂ + 1) * s ≤ i₁ * s := Nat.mul_le_mul_right s hle
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
  subst hi
  exact ⟨by omega, rfl⟩

private theorem elemOff_injective_aux :
    ∀ {minS : Nat} {ext strides idx₁ idx₂ : List Nat},
      PositiveStridedFrom minS ext strides →
      InBounds idx₁ ext →
      InBounds idx₂ ext →
      ∀ {c₁ c₂ : Nat}, c₁ < minS → c₂ < minS →
      c₁ + elemOff idx₁ strides = c₂ + elemOff idx₂ strides →
      c₁ = c₂ ∧ idx₁ = idx₂
  | _, [], [], [], [], _, _, _, _, _, _, _, heq => ⟨by simpa [elemOff] using heq, rfl⟩
  | _, [], [], _ :: _, _, _, hb1, _, _, _, _, _, _ => nomatch hb1
  | _, [], [], _, _ :: _, _, _, hb2, _, _, _, _, _ => nomatch hb2
  | _, [], _ :: _, _, _, hs, _, _, _, _, _, _, _ => nomatch hs
  | _, _ :: _, [], _, _, hs, _, _, _, _, _, _, _ => nomatch hs
  | _, _ :: _, _ :: _, [], _, _, hb1, _, _, _, _, _, _ => nomatch hb1
  | _, _ :: _, _ :: _, _, [], _, _, hb2, _, _, _, _, _ => nomatch hb2
  | _, e :: es, s :: ss, i₁ :: is₁, i₂ :: is₂, ⟨hle, _hs, hrest⟩,
      ⟨hi₁, hib₁⟩, ⟨hi₂, hib₂⟩, c₁, c₂, hc₁, hc₂, heq => by
    simp only [elemOff] at heq
    have hc₁s : c₁ < s := Nat.lt_of_lt_of_le hc₁ hle
    have hc₂s : c₂ < s := Nat.lt_of_lt_of_le hc₂ hle
    have hc₁' : c₁ + i₁ * s < e * s := carry_add_mul_lt hc₁s hi₁
    have hc₂' : c₂ + i₂ * s < e * s := carry_add_mul_lt hc₂s hi₂
    have heq' : (c₁ + i₁ * s) + elemOff is₁ ss = (c₂ + i₂ * s) + elemOff is₂ ss := by omega
    obtain ⟨hpair, his⟩ := elemOff_injective_aux hrest hib₁ hib₂ hc₁' hc₂' heq'
    obtain ⟨hc, hi⟩ := div_mod_unique hc₁s hc₂s hpair
    exact ⟨hc, by rw [hi, his]⟩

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

/-- Cooperative tile coordinate injectivity: no two distinct `(thread, kr, kc, pairBit)` tuples
map to the same `(row, col)` matrix element in `Tensor.layout`. -/
theorem coopCoord_injective {gr gc : Nat} (hgc : 0 < gc)
    {t₁ t₂ kr₁ kr₂ kc₁ kc₂ p₁ p₂ : Nat}
    (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc))
    (hp₁ : p₁ < 2) (hp₂ : p₂ < 2)
    (heq : coopCoord gr gc t₁ kr₁ kc₁ p₁ = coopCoord gr gc t₂ kr₂ kc₂ p₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ ∧ p₁ = p₂ := by
  unfold coopCoord at heq
  have hrow : ((t₁ / SIMD / gc + gr * kr₁) * 8 + (frag (t₁ % SIMD)).1) =
              ((t₂ / SIMD / gc + gr * kr₂) * 8 + (frag (t₂ % SIMD)).1) :=
    congrArg Prod.fst heq
  have hcol : ((t₁ / SIMD % gc + gc * kc₁) * 8 + (frag (t₁ % SIMD)).2 + p₁) =
              ((t₂ / SIMD % gc + gc * kc₂) * 8 + (frag (t₂ % SIMD)).2 + p₂) :=
    congrArg Prod.snd heq
  have hl₁ : t₁ % SIMD < 32 := Nat.mod_lt t₁ (by decide)
  have hl₂ : t₂ % SIMD < 32 := Nat.mod_lt t₂ (by decide)
  have hb₁ := frag_bounds ⟨t₁ % SIMD, hl₁⟩
  have hb₂ := frag_bounds ⟨t₂ % SIMD, hl₂⟩
  dsimp only at hb₁ hb₂
  -- Row mod 8 / div 8 separates `fr` and `sr + gr * kr`
  have hfr : (frag (t₁ % SIMD)).1 = (frag (t₂ % SIMD)).1 := by omega
  have hbr : t₁ / SIMD / gc + gr * kr₁ = t₂ / SIMD / gc + gr * kr₂ := by omega
  -- Col mod 2 separates `p`, mod 8 separates `fc`, div 8 separates `sc + gc * kc`
  have hp : p₁ = p₂ := by omega
  have hfc : (frag (t₁ % SIMD)).2 = (frag (t₂ % SIMD)).2 := by omega
  have hbc : t₁ / SIMD % gc + gc * kc₁ = t₂ / SIMD % gc + gc * kc₂ := by omega
  -- `frag` injectivity gives equal SIMD lanes
  have hfragEq : frag (t₁ % SIMD) = frag (t₂ % SIMD) := Prod.ext hfr hfc
  have hlane : t₁ % SIMD = t₂ % SIMD :=
    congrArg Fin.val (frag_injective ⟨t₁ % SIMD, hl₁⟩ ⟨t₂ % SIMD, hl₂⟩ hfragEq)
  -- `sr < gr` and `sc < gc` separate `(sr, kr)` and `(sc, kc)`
  have hs₁ : t₁ / SIMD < gr * gc := Nat.div_lt_of_lt_mul (by unfold SIMD at ht₁ ⊢; omega)
  have hs₂ : t₂ / SIMD < gr * gc := Nat.div_lt_of_lt_mul (by unfold SIMD at ht₂ ⊢; omega)
  have hsr₁ : t₁ / SIMD / gc < gr := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs₁)
  have hsr₂ : t₂ / SIMD / gc < gr := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs₂)
  have hsc₁ : t₁ / SIMD % gc < gc := Nat.mod_lt _ hgc
  have hsc₂ : t₂ / SIMD % gc < gc := Nat.mod_lt _ hgc
  have hbr' : t₁ / SIMD / gc + kr₁ * gr = t₂ / SIMD / gc + kr₂ * gr := by
    rw [Nat.mul_comm kr₁ gr, Nat.mul_comm kr₂ gr]; exact hbr
  have hbc' : t₁ / SIMD % gc + kc₁ * gc = t₂ / SIMD % gc + kc₂ * gc := by
    rw [Nat.mul_comm kc₁ gc, Nat.mul_comm kc₂ gc]; exact hbc
  obtain ⟨hsr, hkr⟩ := div_mod_unique hsr₁ hsr₂ hbr'
  obtain ⟨hsc, hkc⟩ := div_mod_unique hsc₁ hsc₂ hbc'
  have hs : t₁ / SIMD = t₂ / SIMD := by
    rw [← Nat.div_add_mod (t₁ / SIMD) gc, ← Nat.div_add_mod (t₂ / SIMD) gc, hsr, hsc]
  have ht : t₁ = t₂ := by
    rw [← Nat.div_add_mod t₁ SIMD, ← Nat.div_add_mod t₂ SIMD, hs, hlane]
  exact ⟨ht, hkr, hkc, hp⟩

end AIRLean.Sem.TensorProof
