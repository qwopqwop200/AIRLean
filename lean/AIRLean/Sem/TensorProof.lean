import AIRLean.Sem.Tensor
import AIRLean.Sem.Mem

/-!
# Tensor layout injectivity proofs (`V54b`)

Kernel-checked injectivity, bounds, slice-preservation, and 64-bit pointer-window theorems for
`AIRLean.Sem.Tensor`.
-/

namespace AIRLean.Sem.TensorProof
open AIRLean.Sem.Tensor

structure TensorLayout where
  ext : List Nat
  strides : List Nat
  deriving Repr, DecidableEq, Inhabited

def elemOff : List Nat → List Nat → Nat
  | i :: is, s :: ss => i * s + elemOff is ss | _, _ => 0

def InBounds : List Nat → List Nat → Prop
  | [], [] => True | i :: is, e :: es => i < e ∧ InBounds is es | _, _ => False

def PositiveStridedFrom (minS : Nat) : List Nat → List Nat → Prop
  | [], [] => True | e :: es, s :: ss => minS ≤ s ∧ 0 < s ∧ PositiveStridedFrom (e * s) es ss | _, _ => False

def PositiveStrided (ext strides : List Nat) : Prop := PositiveStridedFrom 1 ext strides

def spanFrom (minS : Nat) : List Nat → List Nat → Nat
  | e :: es, s :: ss => spanFrom (e * s) es ss | _, _ => minS

def contiguousStridesFrom (cur : Nat) : List Nat → List Nat
  | [] => [] | e :: es => cur :: contiguousStridesFrom (e * cur) es

def contiguousStrides (ext : List Nat) : List Nat := contiguousStridesFrom 1 ext

theorem contiguousStrides_positiveFrom (cur : Nat) (hcur : 0 < cur) :
    ∀ ext : List Nat, (∀ e ∈ ext, 0 < e) → PositiveStridedFrom cur ext (contiguousStridesFrom cur ext)
  | [], _ => trivial
  | e :: es, hpos =>
    ⟨Nat.le_refl cur, hcur,
      contiguousStrides_positiveFrom (e * cur) (Nat.mul_pos (hpos e (List.mem_cons_self ..)) hcur) es
        (fun e' hm => hpos e' (List.mem_cons_of_mem _ hm))⟩

theorem contiguousStrides_positive (ext : List Nat) (hpos : ∀ e ∈ ext, 0 < e) :
    PositiveStrided ext (contiguousStrides ext) := contiguousStrides_positiveFrom 1 (by omega) ext hpos

theorem pos_of_inBounds : ∀ {idx ext : List Nat}, InBounds idx ext → ∀ e ∈ ext, 0 < e
  | [], [], _, _, h => nomatch h
  | _ :: _, _ :: _, ⟨hlt, hrest⟩, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · omega
    · exact pos_of_inBounds hrest _ hm'

private theorem carry_add_mul_lt {c i e s : Nat} (hc : c < s) (hi : i < e) : c + i * s < e * s := by
  have h2 : (i + 1) * s ≤ e * s := Nat.mul_le_mul_right s hi
  rw [Nat.add_mul, Nat.one_mul] at h2; omega

theorem elemOff_lt_spanFrom :
    ∀ {minS : Nat} {ext strides idx : List Nat},
      PositiveStridedFrom minS ext strides → InBounds idx ext →
      ∀ {c : Nat}, c < minS → c + elemOff idx strides < spanFrom minS ext strides
  | _, [], [], [], _, _, _, hc => by simpa [elemOff, spanFrom] using hc
  | _, _ :: _, _ :: _, _ :: _, ⟨hle, _, hrest⟩, ⟨hi, hib⟩, _, hc => by
    simp only [elemOff, spanFrom]
    have := elemOff_lt_spanFrom hrest hib (carry_add_mul_lt (Nat.lt_of_lt_of_le hc hle) hi); omega
  | _, [], [], _ :: _, _, hb, _, _ | _, [], _ :: _, _, hs, _, _, _
  | _, _ :: _, [], _, hs, _, _, _ | _, _ :: _, _ :: _, [], _, hb, _, _ => by cases ‹False›

theorem elemOff_lt_span {ext strides idx : List Nat}
    (hs : PositiveStrided ext strides) (hb : InBounds idx ext) :
    elemOff idx strides < spanFrom 1 ext strides := by simpa using elemOff_lt_spanFrom hs hb (c := 0) (by omega)

private theorem div_mod_unique {c₁ c₂ i₁ i₂ s : Nat}
    (h1 : c₁ < s) (h2 : c₂ < s) (heq : c₁ + i₁ * s = c₂ + i₂ * s) : c₁ = c₂ ∧ i₁ = i₂ := by
  have hi : i₁ = i₂ := by
    rcases Nat.lt_trichotomy i₁ i₂ with hlt | he | hgt
    · have := carry_add_mul_lt h1 hlt; omega
    · exact he
    · have := carry_add_mul_lt h2 hgt; omega
  subst hi; exact ⟨by omega, rfl⟩

private theorem elemOff_injective_aux :
    ∀ {minS : Nat} {ext strides idx₁ idx₂ : List Nat},
      PositiveStridedFrom minS ext strides → InBounds idx₁ ext → InBounds idx₂ ext →
      ∀ {c₁ c₂ : Nat}, c₁ < minS → c₂ < minS →
      c₁ + elemOff idx₁ strides = c₂ + elemOff idx₂ strides → c₁ = c₂ ∧ idx₁ = idx₂
  | _, [], [], [], [], _, _, _, _, _, _, _, heq => ⟨by simpa [elemOff] using heq, rfl⟩
  | _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨hle, _, hrest⟩, ⟨hi₁, hib₁⟩, ⟨hi₂, hib₂⟩, _, _, hc₁, hc₂, heq => by
    simp only [elemOff] at heq
    have hc₁s := Nat.lt_of_lt_of_le hc₁ hle; have hc₂s := Nat.lt_of_lt_of_le hc₂ hle
    obtain ⟨hpair, his⟩ := elemOff_injective_aux hrest hib₁ hib₂ (carry_add_mul_lt hc₁s hi₁) (carry_add_mul_lt hc₂s hi₂) (by omega)
    obtain ⟨hc, hi⟩ := div_mod_unique hc₁s hc₂s hpair; exact ⟨hc, by rw [hi, his]⟩
  | _, [], [], _ :: _, _, _, hb1, _, _, _, _, _, _ | _, [], [], _, _ :: _, _, _, hb2, _, _, _, _, _
  | _, [], _ :: _, _, _, hs, _, _, _, _, _, _, _ | _, _ :: _, [], _, _, hs, _, _, _, _, _, _, _
  | _, _ :: _, _ :: _, [], _, _, hb1, _, _, _, _, _, _ | _, _ :: _, _ :: _, _, [], _, _, hb2, _, _, _, _, _ => by cases ‹False›

theorem elemOff_injective {L : TensorLayout} (hs : PositiveStrided L.ext L.strides)
    {idx₁ idx₂ : List Nat} (hb₁ : InBounds idx₁ L.ext) (hb₂ : InBounds idx₂ L.ext)
    (heq : elemOff idx₁ L.strides = elemOff idx₂ L.strides) : idx₁ = idx₂ :=
  (elemOff_injective_aux hs hb₁ hb₂ (by omega) (by omega) (show 0 + elemOff idx₁ L.strides = 0 + elemOff idx₂ L.strides by omega)).2

theorem elemOff_contiguous_injective {ext idx₁ idx₂ : List Nat}
    (hb₁ : InBounds idx₁ ext) (hb₂ : InBounds idx₂ ext)
    (heq : elemOff idx₁ (contiguousStrides ext) = elemOff idx₂ (contiguousStrides ext)) : idx₁ = idx₂ :=
  elemOff_injective (L := ⟨ext, contiguousStrides ext⟩) (contiguousStrides_positive ext (pos_of_inBounds hb₁)) hb₁ hb₂ heq

theorem dt_bits_pos (dt : DT) : 0 < dt.bits := by cases dt <;> decide

theorem bitOff_injective {L : TensorLayout} (dt : DT) (hs : PositiveStrided L.ext L.strides)
    {idx₁ idx₂ : List Nat} (hb₁ : InBounds idx₁ L.ext) (hb₂ : InBounds idx₂ L.ext)
    (heq : elemOff idx₁ L.strides * dt.bits = elemOff idx₂ L.strides * dt.bits) : idx₁ = idx₂ :=
  elemOff_injective hs hb₁ hb₂ (Nat.eq_of_mul_eq_mul_right (dt_bits_pos dt) heq)

/-! ## Cooperative tensor layout injectivity -/

theorem frag_injective : ∀ a b : Fin 32, frag a.val = frag b.val → a = b := by decide
theorem frag_bounds : ∀ a : Fin 32, (frag a.val).1 < 8 ∧ (frag a.val).2 < 8 ∧ (frag a.val).2 % 2 = 0 := by decide

theorem index_injective (trans : Bool) {a b : Nat × Nat} (h : Tensor.index a trans = Tensor.index b trans) : a = b := by
  cases a; cases b; cases trans <;> simp only [Tensor.index, Bool.false_eq_true, ↓reduceIte] at h
  all_goals (have hl := congrArg Array.toList h; simp only [List.cons.injEq, and_true] at hl)
  · exact Prod.ext (Int.ofNat.inj hl.2) (Int.ofNat.inj hl.1)
  · exact Prod.ext (Int.ofNat.inj hl.1) (Int.ofNat.inj hl.2)

def coopCoord (gr gc t kr kc p : Nat) : Nat × Nat :=
  let s := t / SIMD; let (fr, fc) := frag (t % SIMD)
  ((s / gc + gr * kr) * 8 + fr, (s % gc + gc * kc) * 8 + fc + p)

private theorem coopTile_injective {gr gc t₁ t₂ : Nat} (kr₁ kr₂ kc₁ kc₂ : Nat)
    (hgc : 0 < gc) (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc))
    (f : Nat → Nat × Nat) (hfinj : ∀ a b : Fin 32, f a.val = f b.val → a = b)
    (hfr : (f (t₁ % SIMD)).1 = (f (t₂ % SIMD)).1) (hfc : (f (t₁ % SIMD)).2 = (f (t₂ % SIMD)).2)
    (hbr : t₁ / SIMD / gc + gr * kr₁ = t₂ / SIMD / gc + gr * kr₂)
    (hbc : t₁ / SIMD % gc + gc * kc₁ = t₂ / SIMD % gc + gc * kc₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ := by
  have hlane : t₁ % SIMD = t₂ % SIMD :=
    congrArg Fin.val (hfinj ⟨t₁ % SIMD, Nat.mod_lt t₁ (by decide)⟩ ⟨t₂ % SIMD, Nat.mod_lt t₂ (by decide)⟩ (Prod.ext hfr hfc))
  have hs₁ : t₁ / SIMD < gr * gc := Nat.div_lt_of_lt_mul (by unfold SIMD at ht₁ ⊢; omega)
  have hs₂ : t₂ / SIMD < gr * gc := Nat.div_lt_of_lt_mul (by unfold SIMD at ht₂ ⊢; omega)
  obtain ⟨hsr, hkr⟩ := div_mod_unique (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs₁))
    (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hs₂)) (by rw [Nat.mul_comm gr kr₁, Nat.mul_comm gr kr₂] at hbr; exact hbr)
  obtain ⟨hsc, hkc⟩ := div_mod_unique (Nat.mod_lt (t₁ / SIMD) hgc) (Nat.mod_lt (t₂ / SIMD) hgc)
    (by simpa [Nat.mul_comm] using hbc)
  have hs : t₁ / SIMD = t₂ / SIMD := by rw [← Nat.div_add_mod (t₁ / SIMD) gc, ← Nat.div_add_mod (t₂ / SIMD) gc, hsr, hsc]
  exact ⟨by rw [← Nat.div_add_mod t₁ SIMD, ← Nat.div_add_mod t₂ SIMD, hs, hlane], hkr, hkc⟩

theorem coopCoord_injective {gr gc : Nat} (hgc : 0 < gc)
    {t₁ t₂ kr₁ kr₂ kc₁ kc₂ p₁ p₂ : Nat}
    (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc)) (hp₁ : p₁ < 2) (hp₂ : p₂ < 2)
    (heq : coopCoord gr gc t₁ kr₁ kc₁ p₁ = coopCoord gr gc t₂ kr₂ kc₂ p₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ ∧ p₁ = p₂ := by
  unfold coopCoord at heq
  have hrow := congrArg Prod.fst heq; have hcol := congrArg Prod.snd heq
  have hb₁ := frag_bounds ⟨t₁ % SIMD, Nat.mod_lt t₁ (by decide)⟩
  have hb₂ := frag_bounds ⟨t₂ % SIMD, Nat.mod_lt t₂ (by decide)⟩
  dsimp only at hrow hcol hb₁ hb₂
  obtain ⟨ht, hkr, hkc⟩ := coopTile_injective kr₁ kr₂ kc₁ kc₂ hgc ht₁ ht₂ frag frag_injective (by omega) (by omega) (by omega) (by omega)
  exact ⟨ht, hkr, hkc, by omega⟩

theorem fragNax_injective : ∀ a b : Fin 32, fragNax a.val = fragNax b.val → a = b := by decide
theorem fragNax_bounds : ∀ a : Fin 32, (fragNax a.val).1 < 8 ∧ (fragNax a.val).2 < 16 ∧ (fragNax a.val).2 % 4 = 0 := by decide

def coopCoordNax (gr gc t kr kc dr dc : Nat) : Nat × Nat :=
  let s := t / SIMD; let (fr, fc) := fragNax (t % SIMD)
  ((s / gc + gr * kr) * 16 + fr + dr * 8, (s % gc + gc * kc) * 16 + fc + dc)

theorem coopCoordNax_injective {gr gc : Nat} (hgc : 0 < gc)
    {t₁ t₂ kr₁ kr₂ kc₁ kc₂ dr₁ dr₂ dc₁ dc₂ : Nat}
    (ht₁ : t₁ < SIMD * (gr * gc)) (ht₂ : t₂ < SIMD * (gr * gc))
    (hdr₁ : dr₁ < 2) (hdr₂ : dr₂ < 2) (hdc₁ : dc₁ < 4) (hdc₂ : dc₂ < 4)
    (heq : coopCoordNax gr gc t₁ kr₁ kc₁ dr₁ dc₁ = coopCoordNax gr gc t₂ kr₂ kc₂ dr₂ dc₂) :
    t₁ = t₂ ∧ kr₁ = kr₂ ∧ kc₁ = kc₂ ∧ dr₁ = dr₂ ∧ dc₁ = dc₂ := by
  unfold coopCoordNax at heq
  have hrow := congrArg Prod.fst heq; have hcol := congrArg Prod.snd heq
  have hb₁ := fragNax_bounds ⟨t₁ % SIMD, Nat.mod_lt t₁ (by decide)⟩
  have hb₂ := fragNax_bounds ⟨t₂ % SIMD, Nat.mod_lt t₂ (by decide)⟩
  dsimp only at hrow hcol hb₁ hb₂
  obtain ⟨ht, hkr, hkc⟩ := coopTile_injective kr₁ kr₂ kc₁ kc₂ hgc ht₁ ht₂ fragNax fragNax_injective (by omega) (by omega) (by omega) (by omega)
  exact ⟨ht, hkr, hkc, by omega, by omega⟩

/-! ## Tensor slice layout preservation and element-pointer soundness -/

def addCoord : List Nat → List Nat → List Nat
  | o :: os, i :: is => (o + i) :: addCoord os is | _, _ => []

def SliceInBounds : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True | o :: os, e :: es, p :: ps => o + e ≤ p ∧ SliceInBounds os es ps | _, _, _ => False

structure SlicedLayout where
  baseOff : Nat
  layout : TensorLayout
  deriving Repr, DecidableEq, Inhabited

def TensorLayout.slice (L : TensorLayout) (offs newExt : List Nat) : SlicedLayout :=
  { baseOff := elemOff offs L.strides, layout := { ext := newExt, strides := L.strides } }
def SlicedLayout.slice (S : SlicedLayout) (offs newExt : List Nat) : SlicedLayout :=
  { baseOff := S.baseOff + elemOff offs S.layout.strides, layout := { ext := newExt, strides := S.layout.strides } }
def SlicedLayout.backingElemOff (S : SlicedLayout) (idx : List Nat) : Nat := S.baseOff + elemOff idx S.layout.strides
def elemByteOff (dt : DT) (off : Nat) : Nat := (off * dt.bits) / 8
def elemPtrAddr (base : Nat) (dt : DT) (strides idx : List Nat) : Nat := base + elemByteOff dt (elemOff idx strides)

theorem positiveStridedFrom_mono {minS₁ minS₂ : Nat} (hle : minS₁ ≤ minS₂) :
    ∀ {ext strides : List Nat}, PositiveStridedFrom minS₂ ext strides → PositiveStridedFrom minS₁ ext strides
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hmin, hpos, hrest⟩ => ⟨Nat.le_trans hle hmin, hpos, hrest⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem slice_positiveStridedFrom :
    ∀ {minS : Nat} {offs newExt parentExt strides : List Nat},
      PositiveStridedFrom minS parentExt strides → SliceInBounds offs newExt parentExt →
      PositiveStridedFrom minS newExt strides
  | _, [], [], [], [], _, _ => trivial
  | _, _ :: _, _ :: _, _ :: _, s :: _, ⟨hmin, hpos, hrest⟩, ⟨_, hsb⟩ =>
    ⟨hmin, hpos, positiveStridedFrom_mono (Nat.mul_le_mul_right s (by omega)) (slice_positiveStridedFrom hrest hsb)⟩
  | _, [], [], [], _ :: _, h, _ | _, [], [], _ :: _, _, _, h | _, [], _ :: _, _, _, _, h
  | _, _ :: _, [], _, _, _, h | _, _ :: _, _ :: _, [], _, _, h | _, _ :: _, _ :: _, _ :: _, [], h, _ => nomatch h

theorem slice_positiveStrided {L : TensorLayout} {offs newExt : List Nat}
    (hs : PositiveStrided L.ext L.strides) (hb : SliceInBounds offs newExt L.ext) :
    PositiveStrided (L.slice offs newExt).layout.ext (L.slice offs newExt).layout.strides := slice_positiveStridedFrom hs hb

theorem slice_inBounds_parent :
    ∀ {offs newExt parentExt idx : List Nat},
      SliceInBounds offs newExt parentExt → InBounds idx newExt → InBounds (addCoord offs idx) parentExt
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨_, hsb⟩, ⟨_, hib⟩ => ⟨by omega, slice_inBounds_parent hsb hib⟩
  | [], [], [], _ :: _, _, h | [], [], _ :: _, _, h, _ | [], _ :: _, _, _, h, _
  | _ :: _, [], _, _, h, _ | _ :: _, _ :: _, [], _, h, _ | _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

theorem elemOff_addCoord :
    ∀ {offs idx strides : List Nat}, offs.length = idx.length →
      elemOff offs strides + elemOff idx strides = elemOff (addCoord offs idx) strides
  | [], [], _, _ | _ :: _, _ :: _, [], _ => by simp [elemOff, addCoord]
  | _ :: _, _ :: _, _ :: ss, h => by
    have := elemOff_addCoord (strides := ss) (by simpa using h)
    simp only [elemOff, addCoord, Nat.add_mul]; omega
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem length_eq_of_inBounds : ∀ {idx ext : List Nat}, InBounds idx ext → idx.length = ext.length
  | [], [], _ => rfl | _ :: _, _ :: _, ⟨_, hr⟩ => congrArg Nat.succ (length_eq_of_inBounds hr)
  | [], _ :: _, h | _ :: _, [], h => nomatch h

theorem length_eq_of_sliceInBounds :
    ∀ {offs newExt parentExt : List Nat}, SliceInBounds offs newExt parentExt → offs.length = newExt.length
  | [], [], [], _ => rfl | _ :: _, _ :: _, _ :: _, ⟨_, hr⟩ => congrArg Nat.succ (length_eq_of_sliceInBounds hr)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => nomatch h

theorem slice_backingElemOff_eq {L : TensorLayout} {offs newExt idx : List Nat}
    (hs : SliceInBounds offs newExt L.ext) (hi : InBounds idx newExt) :
    (L.slice offs newExt).backingElemOff idx = elemOff (addCoord offs idx) L.strides :=
  elemOff_addCoord ((length_eq_of_sliceInBounds hs).trans (length_eq_of_inBounds hi).symm)

theorem slice_elemOff_lt_parent_span {L : TensorLayout} {offs newExt idx : List Nat}
    (hstr : PositiveStrided L.ext L.strides) (hs : SliceInBounds offs newExt L.ext) (hi : InBounds idx newExt) :
    (L.slice offs newExt).backingElemOff idx < spanFrom 1 L.ext L.strides := by
  rw [slice_backingElemOff_eq hs hi]; exact elemOff_lt_span hstr (slice_inBounds_parent hs hi)

theorem slice_elemOff_injective {L : TensorLayout} {offs newExt idx₁ idx₂ : List Nat}
    (hstr : PositiveStrided L.ext L.strides) (hs : SliceInBounds offs newExt L.ext)
    (hi₁ : InBounds idx₁ newExt) (hi₂ : InBounds idx₂ newExt)
    (heq : (L.slice offs newExt).backingElemOff idx₁ = (L.slice offs newExt).backingElemOff idx₂) :
    idx₁ = idx₂ := by
  dsimp only [SlicedLayout.backingElemOff, TensorLayout.slice] at heq
  exact elemOff_injective (L := (L.slice offs newExt).layout) (slice_positiveStrided hstr hs) hi₁ hi₂ (by dsimp only [TensorLayout.slice]; omega)

theorem slice_compose_inBounds :
    ∀ {o₁ e₁ o₂ e₂ p : List Nat}, SliceInBounds o₁ e₁ p → SliceInBounds o₂ e₂ e₁ → SliceInBounds (addCoord o₁ o₂) e₂ p := by
  intro o₁; induction o₁ with
  | nil => intro e₁ o₂ e₂ p _ _; cases e₁ <;> cases p <;> cases o₂ <;> cases e₂ <;> simp_all [SliceInBounds, addCoord]
  | cons _ _ ih =>
    intro e₁ o₂ e₂ p h1 h2
    cases e₁ <;> cases p <;> simp only [SliceInBounds] at h1
    cases o₂ <;> cases e₂ <;> simp only [SliceInBounds] at h2
    exact ⟨by omega, ih h1.2 h2.2⟩

theorem slice_compose_baseOff {L : TensorLayout} {o₁ e₁ o₂ e₂ : List Nat} (hlen : o₁.length = o₂.length) :
    ((L.slice o₁ e₁).slice o₂ e₂).baseOff = (L.slice (addCoord o₁ o₂) e₂).baseOff := elemOff_addCoord hlen

theorem dt_bits_eq_eight_mul_size {dt : DT} (h : 8 ≤ dt.bits) : dt.bits = 8 * dt.size := by
  cases dt <;> simp_all [DT.bits, DT.size]

theorem elemByteOff_byteSized {dt : DT} (h : 8 ≤ dt.bits) (off : Nat) : elemByteOff dt off = off * dt.size := by
  unfold elemByteOff; rw [dt_bits_eq_eight_mul_size h, ← Nat.mul_assoc, Nat.mul_comm off 8, Nat.mul_assoc]
  exact Nat.mul_div_right (off * dt.size) (by omega)

theorem elemPtrAddr_bounds {L : TensorLayout} {dt : DT} {base : Nat} {idx : List Nat}
    (hbyte : 8 ≤ dt.bits) (hstr : PositiveStrided L.ext L.strides) (hi : InBounds idx L.ext) :
    elemPtrAddr base dt L.strides idx + dt.size ≤ base + spanFrom 1 L.ext L.strides * dt.size := by
  unfold elemPtrAddr; rw [elemByteOff_byteSized hbyte]
  have hmul : (elemOff idx L.strides + 1) * dt.size ≤ spanFrom 1 L.ext L.strides * dt.size :=
    Nat.mul_le_mul_right dt.size (elemOff_lt_span hstr hi)
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem elemPtrAddr_aligned_injective {L : TensorLayout} {dt : DT} {base : Nat} {idx₁ idx₂ : List Nat}
    (hstr : PositiveStrided L.ext L.strides) (hi₁ : InBounds idx₁ L.ext) (hi₂ : InBounds idx₂ L.ext)
    (hal₁ : elemOff idx₁ L.strides * dt.bits % 8 = 0) (hal₂ : elemOff idx₂ L.strides * dt.bits % 8 = 0)
    (heq : elemPtrAddr base dt L.strides idx₁ = elemPtrAddr base dt L.strides idx₂) : idx₁ = idx₂ := by
  unfold elemPtrAddr elemByteOff at heq; exact bitOff_injective dt hstr hi₁ hi₂ (by omega)

theorem elemPtrAddr_injective {L : TensorLayout} {dt : DT} {base : Nat} {idx₁ idx₂ : List Nat}
    (hbyte : 8 ≤ dt.bits) (hstr : PositiveStrided L.ext L.strides)
    (hi₁ : InBounds idx₁ L.ext) (hi₂ : InBounds idx₂ L.ext)
    (heq : elemPtrAddr base dt L.strides idx₁ = elemPtrAddr base dt L.strides idx₂) : idx₁ = idx₂ := by
  have hal : ∀ idx, elemOff idx L.strides * dt.bits % 8 = 0 := fun _ => by
    rw [dt_bits_eq_eight_mul_size hbyte, ← Nat.mul_assoc, Nat.mul_comm _ 8, Nat.mul_assoc]; exact Nat.mul_mod_right 8 _
  exact elemPtrAddr_aligned_injective hstr hi₁ hi₂ (hal idx₁) (hal idx₂) heq

theorem slice_elemPtrAddr_eq {dt : DT} {base : Nat} {offs idx strides : List Nat}
    (hbyte : 8 ≤ dt.bits) (hlen : offs.length = idx.length) :
    elemPtrAddr (base + elemByteOff dt (elemOff offs strides)) dt strides idx =
      elemPtrAddr base dt strides (addCoord offs idx) := by
  unfold elemPtrAddr; rw [elemByteOff_byteSized hbyte, elemByteOff_byteSized hbyte, elemByteOff_byteSized hbyte,
    ← elemOff_addCoord hlen, Nat.add_mul]; omega

theorem slice_elemPtrAddr_bounds {L : TensorLayout} {dt : DT} {base : Nat} {offs newExt idx : List Nat}
    (hbyte : 8 ≤ dt.bits) (hstr : PositiveStrided L.ext L.strides)
    (hs : SliceInBounds offs newExt L.ext) (hi : InBounds idx newExt) :
    elemPtrAddr (base + elemByteOff dt (elemOff offs L.strides)) dt L.strides idx + dt.size ≤
      base + spanFrom 1 L.ext L.strides * dt.size := by
  rw [slice_elemPtrAddr_eq hbyte ((length_eq_of_sliceInBounds hs).trans (length_eq_of_inBounds hi).symm)]
  exact elemPtrAddr_bounds hbyte hstr (slice_inBounds_parent hs hi)

private theorem exists_inBounds_of_pos : ∀ {ext : List Nat}, (∀ e ∈ ext, 0 < e) → ∃ idx, InBounds idx ext
  | [], _ => ⟨[], trivial⟩
  | e :: _, hpos =>
    let ⟨is, his⟩ := exists_inBounds_of_pos (fun _ hx => hpos _ (List.mem_cons_of_mem _ hx))
    ⟨0 :: is, ⟨hpos e (List.mem_cons_self ..), his⟩⟩

theorem slice_oob_witness :
    ∀ {offs newExt parentExt : List Nat},
      offs.length = newExt.length → newExt.length = parentExt.length →
      (∀ e ∈ newExt, 0 < e) → ¬ SliceInBounds offs newExt parentExt →
      ∃ idx, InBounds idx newExt ∧ ¬ InBounds (addCoord offs idx) parentExt
  | [], [], [], _, _, _, hnot => absurd trivial hnot
  | [], [], _ :: _, _, h2, _, _ => by simp at h2
  | [], _ :: _, _, h1, _, _, _ | _ :: _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _, _ => by simp at h2
  | o :: os, e :: es, p :: ps, h1, h2, hpos, hnot => by
    have he := hpos e (List.mem_cons_self ..)
    have hpos' : ∀ x ∈ es, 0 < x := fun _ hx => hpos _ (List.mem_cons_of_mem _ hx)
    by_cases hbound : o + e ≤ p
    · obtain ⟨is, his, hoob⟩ := slice_oob_witness (by simpa using h1) (by simpa using h2) hpos' (fun hs => hnot ⟨hbound, hs⟩)
      exact ⟨0 :: is, ⟨he, his⟩, fun ⟨_, hr⟩ => hoob hr⟩
    · obtain ⟨is, his⟩ := exists_inBounds_of_pos hpos'
      exact ⟨(e - 1) :: is, ⟨by omega, his⟩, fun ⟨_, _⟩ => by omega⟩

/-! ## 64-bit pointer-window and `Ptr.ofAddr` slot preservation (`P0-11a`) -/

private theorem ofAddr_ofNat_eq {n : Nat} (hn : n < 2 ^ 64) :
    Ptr.ofAddr (UInt64.ofNat n) =
      if n / 2 ^ 40 < firstId then ⟨0, (n : Int)⟩
      else ⟨n / 2 ^ 40, (n : Int) - (((n / 2 ^ 40 : Nat) : Int) * 2 ^ 40 + 2 ^ 39)⟩ := by
  unfold Ptr.ofAddr; dsimp only
  have hx : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  rw [show ((UInt64.ofNat n) >>> 40).toNat = n / 2 ^ 40 by simp [UInt64.toNat_shiftRight, hx, Nat.shiftRight_eq_div_pow], hx]

private theorem sliceBaseOk_iff {oldBase newBase : Int} :
    sliceBaseOk oldBase newBase = true ↔
      (0 ≤ oldBase ∧ oldBase < 2 ^ 64) ∧ (0 ≤ newBase ∧ newBase < 2 ^ 64) ∧
      let op := Ptr.ofAddr (UInt64.ofNat oldBase.toNat)
      let np := Ptr.ofAddr (UInt64.ofNat newBase.toNat)
      (firstId ≤ op.alloc → np.alloc = op.alloc) ∧ (op.alloc < firstId → np.alloc < firstId) := by
  unfold sliceBaseOk
  by_cases hb : (oldBase < 0 || oldBase ≥ 2 ^ 64 || newBase < 0 || newBase ≥ 2 ^ 64) = true
  · rw [ite_eq_left hb]; simp only [Bool.or_eq_true, decide_eq_true_eq] at hb; simp only [Bool.false_eq_true, false_iff]; omega
  · rw [ite_eq_right hb]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
    dsimp only; split <;> simp only [beq_iff_eq, decide_eq_true_eq] <;> constructor <;> intro h <;>
      first | exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => h, fun _ => by omega⟩
            | exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => by omega, fun _ => h⟩
            | exact h.2.2.1 (by omega) | exact h.2.2.2 (by omega)

theorem sliceBase_preserves_alloc_window {oldBase newBase : Int} (h : sliceBaseOk oldBase newBase = true) :
    (0 ≤ oldBase ∧ oldBase < 2 ^ 64) ∧ (0 ≤ newBase ∧ newBase < 2 ^ 64) ∧
    (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).alloc = (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc ∧
    (firstId ≤ (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc →
      (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).off = (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).off + (newBase - oldBase) ∧
      -(2 ^ 39 : Int) ≤ (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).off ∧
      (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).off < 2 ^ 39) := by
  obtain ⟨⟨ho0, ho64⟩, ⟨hn0, hn64⟩, htrk, hraw⟩ := sliceBaseOk_iff.1 h
  have hofO := ofAddr_ofNat_eq (n := oldBase.toNat) (by omega)
  have hofN := ofAddr_ofNat_eq (n := newBase.toNat) (by omega)
  have heq : (Ptr.ofAddr (UInt64.ofNat newBase.toNat)).alloc = (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc := by
    by_cases hge : firstId ≤ (Ptr.ofAddr (UInt64.ofNat oldBase.toNat)).alloc
    · exact htrk hge
    · have hlt := hraw (by omega); rw [hofO] at hge ⊢; rw [hofN] at hlt ⊢; split at hge <;> split at hlt <;> simp_all
  refine ⟨⟨ho0, ho64⟩, ⟨hn0, hn64⟩, heq, fun hge => ?_⟩
  have hdivO : ¬ oldBase.toNat / 2 ^ 40 < firstId := fun hc => by rw [hofO, ite_eq_left hc] at hge; simp [firstId] at hge
  have hdivN : ¬ newBase.toNat / 2 ^ 40 < firstId := fun hc => by rw [← heq, hofN, ite_eq_left hc] at hge; simp [firstId] at hge
  rw [hofO, ite_eq_right hdivO] at heq ⊢; rw [hofN, ite_eq_right hdivN] at heq ⊢; dsimp only at heq ⊢; rw [heq]
  have := Nat.mod_lt newBase.toNat (show 0 < 2 ^ 40 by decide); have := Nat.div_add_mod newBase.toNat (2 ^ 40)
  rw [heq] at *; exact ⟨by omega, by omega, by omega⟩

theorem sliceBaseOk_rejects_wrap {oldBase newBase : Int} (hw : newBase < 0 ∨ newBase ≥ 2 ^ 64) :
    sliceBaseOk oldBase newBase = false :=
  Bool.eq_false_iff.2 fun h => by obtain ⟨_, ⟨_, _⟩, _⟩ := sliceBaseOk_iff.1 h; omega

theorem sliceBaseOk_rejects_slot_escape {oldBase newBase : Int}
    (ho0 : 0 ≤ oldBase) (ho64 : oldBase < 2 ^ 64) (hn0 : 0 ≤ newBase) (hn64 : newBase < 2 ^ 64)
    (htrk : firstId ≤ oldBase.toNat / 2 ^ 40) (hesc : newBase.toNat / 2 ^ 40 ≠ oldBase.toNat / 2 ^ 40) :
    sliceBaseOk oldBase newBase = false :=
  Bool.eq_false_iff.2 fun h => by
    obtain ⟨_, _, htr, _⟩ := sliceBaseOk_iff.1 h
    have hofO := ofAddr_ofNat_eq (n := oldBase.toNat) (by omega)
    have hofN := ofAddr_ofNat_eq (n := newBase.toNat) (by omega)
    rw [hofO, ite_eq_right (by omega)] at htr
    have heq := htr htrk; rw [hofN] at heq; split at heq
    · simp [firstId] at htrk heq; omega
    · exact hesc heq

theorem sliceBaseOk_in_window {p : Ptr} {a : UInt64} {delta : Int}
    (ht : p.toAddr? = some a) (htrk : firstId ≤ p.alloc)
    (hlo : -(2 ^ 39 : Int) ≤ p.off + delta) (hhi : p.off + delta < 2 ^ 39) :
    sliceBaseOk (a.toNat : Int) ((a.toNat : Int) + delta) = true ∧
      Ptr.ofAddr (UInt64.ofNat ((a.toNat : Int) + delta).toNat) = ⟨p.alloc, p.off + delta⟩ := by
  have hofOld := ofAddr_toAddr p a ht
  obtain ⟨u, off⟩ := p; unfold Ptr.toAddr? at ht; dsimp only at ht htrk hlo hhi hofOld ⊢
  have hu0 : u ≠ 0 := by simp [firstId] at htrk; omega
  rw [ite_eq_right hu0] at ht; split at ht
  · rename_i hwin; obtain ⟨_, hu24, _, _⟩ := hwin; cases ht
    have haNat : (UInt64.ofNat (u * 2 ^ 40 + (2 ^ 39 + off).toNat)).toNat = u * 2 ^ 40 + (2 ^ 39 + off).toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have htoN : (((u * 2 ^ 40 + (2 ^ 39 + off).toNat : Nat) : Int) + delta).toNat = u * 2 ^ 40 + (2 ^ 39 + (off + delta)).toNat := by omega
    have hofNew : Ptr.ofAddr (UInt64.ofNat (u * 2 ^ 40 + (2 ^ 39 + (off + delta)).toNat)) = ⟨u, off + delta⟩ :=
      ofAddr_toAddr ⟨u, off + delta⟩ _ (by unfold Ptr.toAddr?; rw [ite_eq_right hu0, ite_eq_left ⟨htrk, hu24, hlo, hhi⟩])
    rw [haNat]
    exact ⟨sliceBaseOk_iff.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      by simp only [Int.toNat_natCast, htoN, hofOld, hofNew]; exact ⟨fun _ => trivial, fun h => by omega⟩⟩,
      by rw [htoN, hofNew]⟩
  · cases ht

end AIRLean.Sem.TensorProof
