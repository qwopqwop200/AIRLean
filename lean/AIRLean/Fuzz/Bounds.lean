import AIRLean.Bounds.FuzzSound
import AIRLean.Bounds.KernelBounds
import AIRLean.Fuzz.BoundsDefs

/-!
# Soundness proofs for the fuzz check's error bounds (`Fuzz/Bounds`)

Proves `dotB_sound`, `sumB_sound`, `meanB_sound`, `addmmB_sound`, `truncBlockDotB_ge_dotB`,
`truncBlockDotB_sound`, and `elemLibBound_*` against `ErrorBounds` / `FormatBounds` / `KernelBounds`.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds AIRLean.FormatBounds AIRLean.KernelBounds

theorem dotB_sound {u uo v p P s A r ρ : Rat} {K : Nat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u u K v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ dotB K uo A := by
  have := dot_any hu huo huo1 h hr hρ hcase; unfold dotB; grind

theorem sumB_sound {u uo v p P s A r ρ : Rat} {n : Nat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u 0 n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ sumB n uo A := sum_python hu huo huo1 h hr hρ hcase

theorem meanB_sound {u uo v p P s A m mh ρ r ρo : Rat} {n : Nat} (hu : 0 ≤ u) (huo : u ≤ uo)
    (huo1 : uo ≤ 1) (h : Ev u 0 n v p P s A) (hm : (n : Rat) * m = s)
    (hmh : (n : Rat) * mh = v * (1 + ρ)) (hρ : ab ρ ≤ u) (hr : r = mh + ρo)
    (hρo : ab ρo ≤ uo * ab mh) (hcase : ρo = 0 ∨ 2 * u ≤ uo) :
    ab (r - m) ≤ meanB n uo A := by
  have he := AIRLean.Bounds.meanBound_sound hu huo huo1 h hm hmh hρ hr hρo hcase
  obtain ⟨hn, -⟩ := leaves Rat.le_refl h
  unfold AIRLean.Bounds.meanBound at he
  rw [AIRLean.Bounds.pos_of_nonneg (by grind), AIRLean.Bounds.atLeastOne_of_one_le hn] at he
  unfold meanB; grind

theorem round2_mono {u a S X : Rat} (hu : 0 ≤ u) (ha : a ≤ S) :
    (X + u * (a + X)) + u * (a + (X + u * (a + X))) ≤ (X + u * (S + X)) + u * (S + (X + u * (S + X))) := by
  have h1 := mul_le_l (show a + X ≤ S + X by grind) hu
  have h2 := mul_le_l (show a + (X + u * (a + X)) ≤ S + (X + u * (S + X)) by grind) hu
  grind

theorem addmmB_sound {u v sx A al be c z r ρa ρb ρ ρo S : Rat} {K : Nat} (hu : 0 ≤ u)
    (hvs : ab (v - sx) ≤ (K * u + ((K : Rat) - 1) * u * u) * A) (hs : ab sx ≤ A)
    (ha : ab ρa ≤ (1 + u) ^ 3 - 1) (hb : ab ρb ≤ (1 + u) ^ 3 - 1)
    (hz : z = (al * v * (1 + ρa) + be * c * (1 + ρb)) * (1 + ρ)) (hρ : ab ρ ≤ u)
    (hr : r = z * (1 + ρo)) (hρo : ab ρo ≤ u) (hS : ab (al * sx + be * c) ≤ S) :
    ab (r - (al * sx + be * c)) ≤ addmmB K u A al be c S := by
  have := addmm_bound hu hvs hs ha hb hz hρ hr hρo
  rw [ab_mul be c] at this
  have := round2_mono (X := ab al * (((K * u + ((K : Rat) - 1) * u * u) * A) +
      ((1 + u) ^ 3 - 1) * (A + (K * u + ((K : Rat) - 1) * u * u) * A)) +
      ((1 + u) ^ 3 - 1) * (ab be * ab c)) hu hS
  unfold addmmB; grind

/-! ## Block-aligned truncating MMA bounds (`truncBlockDotB`) -/

theorem truncBlockDotB_ge_dotB {K b : Nat} {u tau S_hat : Rat}
    (hK : 1 ≤ K) (hb : 1 ≤ b) (hu : 0 ≤ u) (hu1 : u ≤ 1) (htau : 0 ≤ tau) (hS : 0 ≤ S_hat) :
    dotB K u S_hat ≤ truncBlockDotB K b u tau S_hat := by
  unfold dotB truncBlockDotB FormatBounds.truncBlockDotB
  have hceilR : (1 : Rat) ≤ (((K + b - 1) / b : Nat) : Rat) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega) : 1 ≤ (K + b - 1) / b)
  have hK1 : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
  have _ : 0 ≤ (K : Rat) * tau := nn (by grind) htau
  have _ := mul_le_l hu1 (nn (show (0 : Rat) ≤ (K : Rat) - 1 by grind) hu)
  have _ := nn (show (0 : Rat) ≤ 3 by grind) hu
  have _ := mul_le_l (show (K : Rat) + 2 ≤ (K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat) by grind)
    (show (0 : Rat) ≤ 2 * u by grind)
  have _ := Rat.mul_le_mul_of_nonneg_right (show ((K : Rat) + 2) * u + ((K : Rat) - 1) * u * u ≤
      ((K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat)) * (2 * u) by grind) hS
  grind

theorem truncBlockDotB_sound {u tau v s S_hat : Rat} {C K b : Nat}
    (hu : 0 ≤ u) (hC : C ≤ (K + b - 1) / b) (h : TruncBlockChain u tau C K v s S_hat) :
    ab (v - s) ≤ truncBlockDotB K b u tau S_hat :=
  FormatBounds.truncBlockDotB_sound hu hC h

/-! ## Input-magnitude-aware library bounds (`LIB_f(z)`) -/

theorem elemLibBound_nonneg {op : String} {u tau ulpY z yMag B : Rat}
    (hu : 0 ≤ u) (htau : 0 ≤ tau) (hulp : 0 ≤ ulpY) (hy : 0 ≤ yMag)
    (h : elemLibBound op u tau ulpY z yMag = some B) : 0 ≤ B := by
  have _ := nn hu hy; have _ := nn hu (ab_nonneg z)
  unfold elemLibBound at h; generalize pow2 (-96) = f96 at h
  split at h <;> cases h <;> grind

theorem elemLibBound_exp_ge_base {u tau ulpY z yMag B : Rat}
    (h : elemLibBound "exp" u tau ulpY z yMag = some B) :
    128 * ulpY + tau ≤ B ∧ (4 + 4 * ab z) * u * yMag + pow2 (-96) ≤ B := by
  unfold elemLibBound at h; generalize pow2 (-96) = f96 at h ⊢
  simp only [Option.some.injEq] at h; subst h; grind

theorem elemLibBound_gelu_ge_mag {u tau ulpY z yMag B : Rat}
    (hu : 0 ≤ u) (hy : 0 ≤ yMag)
    (h : elemLibBound "gelu" u tau ulpY z yMag = some B) :
    8 * u * ab z + tau ≤ B := by
  simp only [elemLibBound, Option.some.injEq] at h; subst h
  have := nn (nn (show (0 : Rat) ≤ 8 by grind) hu) hy; grind

theorem elemLibBound_mono_z {op : String} {u tau ulpY z₁ z₂ yMag B₁ B₂ : Rat}
    (hu : 0 ≤ u) (hy : 0 ≤ yMag) (hz : ab z₁ ≤ ab z₂)
    (h1 : elemLibBound op u tau ulpY z₁ yMag = some B₁)
    (h2 : elemLibBound op u tau ulpY z₂ yMag = some B₂) :
    B₁ ≤ B₂ := by
  unfold elemLibBound at h1 h2; generalize pow2 (-96) = f96 at h1 h2
  have huy := nn hu hy
  have _ := mul_le_l (show 4 + 4 * ab z₁ ≤ 4 + 4 * ab z₂ by grind) huy
  have _ := mul_le_l (show 4 + 2 * ab z₁ ≤ 4 + 2 * ab z₂ by grind) huy
  have _ := mul_le_l hz (nn (show (0 : Rat) ≤ 8 by grind) hu)
  split at h1
  all_goals try cases h1
  all_goals (simp only [Option.some.injEq] at h2; subst h2; grind)

end AIRLean.Fuzz
