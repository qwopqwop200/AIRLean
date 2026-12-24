import AIRLean.Bounds.FuzzSound
import AIRLean.Bounds.KernelBounds
import AIRLean.Fuzz.Num

/-!
# The fuzz check's error bounds

The bound `B` the fuzz check (`Fuzz.Check`) holds a GPU result to: a result farther than `B`
from the exact value is not the output of any implementation in the error model of
`Bounds/ErrorBounds.lean` (round to nearest with unit roundoff `u`, any evaluation order, an
accumulator at least as wide as the input). Each definition here is the expression of a proved
theorem, written as a function of the numbers the check computes:

* `dotB` — `FormatBounds.dot_any` (`dotB_sound`); `sumB` — `ErrorBounds.sum_python`
  (`sumB_sound`); `meanB` — `Bounds.meanBound_sound` (`meanB_sound`, accumulator the output
  type or at least one wider bit);
* `addmmB` — `KernelBounds.addmm_bound` with `E = dotB`'s dot-product part (`addmmB_sound`);
* `maskedB` — masked products `fl(fl(a m) fl(b m'))` (leaf error `(1 + u)³ - 1`,
  `ErrorBounds.total`) and two `round_out` steps; `qmmB` — `FormatBounds.affine_chunk` with
  `tree_abs` and `round_out` over every chunk length, as `bounds_gen.qmm_coef`.

The fuzzer also allows, outside the model, an absolute `flush` per output (Apple GPUs flush
float32 / bfloat16 subnormal results: measured), and per op a number of ulps of the result for
library functions (`Check.elemUlps`, the accuracy the Metal Shading Language specification
states, with margin) and for algorithms the model does not cover (Winograd convolutions). Those
terms are added by the check, not proved. The underflow allowance (`Check.flushB`) is proved
for the dot, sum and mean bounds in `Fuzz/Flush.lean`.
`tests/lean/test_lean_fuzz.py` checks that outputs the fuzzer accepts are never confirmed.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds AIRLean.FormatBounds AIRLean.KernelBounds

/-- `FormatBounds.dot_any`: a dot product of length `K`, accumulator unit `u`. -/
def dotB (K : Nat) (u A : Rat) : Rat := ((K + 2) * u + ((K : Rat) - 1) * u * u) * A

theorem dotB_sound {u uo v p P s A r ρ : Rat} {K : Nat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u u K v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ dotB K uo A := by
  have := dot_any hu huo huo1 h hr hρ hcase
  unfold dotB; grind

/-- `ErrorBounds.sum_python`: a sum of `n` terms. -/
def sumB (n : Nat) (u A : Rat) : Rat := (n + 2) * u * A

theorem sumB_sound {u uo v p P s A r ρ : Rat} {n : Nat} (hu : 0 ≤ u) (huo : u ≤ uo) (huo1 : uo ≤ 1)
    (h : Ev u 0 n v p P s A) (hr : r = v + ρ) (hρ : ab ρ ≤ uo * ab v) (hcase : ρ = 0 ∨ 2 * u ≤ uo) :
    ab (r - s) ≤ sumB n uo A := sum_python hu huo huo1 h hr hρ hcase

/-- The mean of `n` terms: `mean_bound` (the sum and its division) and one more rounding. -/
def meanB (n : Nat) (u A : Rat) : Rat := ((n + 2) * u + ((n : Rat) - 1) * u * u) * A / n

/-- The mean of `n` terms rounded to the output type (`Bounds.meanBound_sound`): with the
accumulator the output type (`ρo = 0`), or at least one wider bit (`2u ≤ uo`), within `meanB`. -/
theorem meanB_sound {u uo v p P s A m mh ρ r ρo : Rat} {n : Nat} (hu : 0 ≤ u) (huo : u ≤ uo)
    (huo1 : uo ≤ 1) (h : Ev u 0 n v p P s A) (hm : (n : Rat) * m = s)
    (hmh : (n : Rat) * mh = v * (1 + ρ)) (hρ : ab ρ ≤ u) (hr : r = mh + ρo)
    (hρo : ab ρo ≤ uo * ab mh) (hcase : ρo = 0 ∨ 2 * u ≤ uo) :
    ab (r - m) ≤ meanB n uo A := by
  have he := AIRLean.Bounds.meanBound_sound hu huo huo1 h hm hmh hρ hr hρo hcase
  obtain ⟨hn, -⟩ := leaves (Rat.le_refl) h
  unfold AIRLean.Bounds.meanBound at he
  rw [AIRLean.Bounds.pos_of_nonneg (by grind), AIRLean.Bounds.atLeastOne_of_one_le hn] at he
  unfold meanB
  grind

/-- `KernelBounds.addmm_bound`: `α (A B) + β C` with the dot product within `E` of exact
(`dot_bound`), relative errors `k = (1 + u)³ - 1` on each side, the sum's and the output's
roundings; `s` bounds `|α (A B) + β C|`. -/
def addmmB (K : Nat) (u A al be c s : Rat) : Rat :=
  let k := (1 + u) ^ 3 - 1
  let E := (K * u + ((K : Rat) - 1) * u * u) * A
  let e := ab al * (E + k * (A + E)) + k * ab be * ab c
  let e := e + u * (s + e)
  e + u * (s + e)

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
  have m := round2_mono (X := ab al * (((K * u + ((K : Rat) - 1) * u * u) * A) +
      ((1 + u) ^ 3 - 1) * (A + (K * u + ((K : Rat) - 1) * u * u) * A)) +
      ((1 + u) ^ 3 - 1) * (ab be * ab c)) hu hS
  unfold addmmB
  grind

/-- Masked products (`block_masked_mm`): leaf error `w = (1 + u)³ - 1` (`ErrorBounds.total`),
then the output mask's product and the output rounding (`round_out` twice). -/
def maskedB (K : Nat) (u A : Rat) : Rat :=
  let w := (1 + u) ^ 3 - 1
  let e := ((K : Rat) - 1) * u * (1 + w) + w
  let e := e + u * (1 + e)
  (e + u * (1 + e)) * A

/-- `bounds_gen.qmm_coef`: `affine_chunk` for a chunk of `m` terms sharing a scale (relative `g`),
`tree_abs` over the other chunks and `round_out`. -/
def qmmCoef (K m : Nat) (u : Rat) : Rat :=
  let g := ((m * u + ((m : Rat) - 1) * u * u) * (1 + u) + u) * (1 + u) + u
  let t := ((K : Rat) - m) * u * (1 + g) + g
  t + u * (1 + t)

/-- The largest `qmmCoef K m u` over the chunk lengths `1 ≤ m ≤ K`: the check does not take the
group layout from the fuzzer. -/
def qmmB (K : Nat) (u A : Rat) : Rat :=
  ((List.range K).foldl (fun acc m => max acc (qmmCoef K (m + 1) u)) (qmmCoef K 1 u)) * A

/-! ## Block-aligned truncating MMA bounds (`truncBlockDotB`) -/

/-- FTZ-safe error bound for a block-aligned truncating MMA dot product of length `K` and block
width `b`: `(K + 2 * ceil(K / b)) * 2 * u * S_hat + K * tau`. -/
abbrev truncBlockDotB (K b : Nat) (u tau S_hat : Rat) : Rat :=
  FormatBounds.truncBlockDotB K b u tau S_hat

/-- `truncBlockDotB` dominates `dotB` for every non-empty dot product (`1 ≤ K`, `1 ≤ b`),
unit roundoff `0 ≤ u ≤ 1`, FTZ slack `0 ≤ tau`, and absolute product sum `0 ≤ S_hat`. -/
theorem truncBlockDotB_ge_dotB {K b : Nat} {u tau S_hat : Rat}
    (hK : 1 ≤ K) (hb : 1 ≤ b) (hu : 0 ≤ u) (hu1 : u ≤ 1) (htau : 0 ≤ tau) (hS : 0 ≤ S_hat) :
    dotB K u S_hat ≤ truncBlockDotB K b u tau S_hat := by
  unfold dotB truncBlockDotB FormatBounds.truncBlockDotB
  have hceil : 1 ≤ (K + b - 1) / b := by
    have : b ≤ K + b - 1 := by omega
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
  have hceilR : (1 : Rat) ≤ (((K + b - 1) / b : Nat) : Rat) := by exact_mod_cast hceil
  have hK1 : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast hK
  have hK0 : (0 : Rat) ≤ (K : Rat) := by grind
  have htauTerm : 0 ≤ (K : Rat) * tau := nn hK0 htau
  have hu2 : ((K : Rat) - 1) * u * u ≤ ((K : Rat) - 1) * u := by
    have := mul_le_l hu1 (nn (show (0 : Rat) ≤ (K : Rat) - 1 by grind) hu)
    grind
  have hcoef1 : ((K : Rat) + 2) * u + ((K : Rat) - 1) * u * u ≤ (2 * (K : Rat) + 4) * u := by
    have := nn (show (0 : Rat) ≤ 3 by grind) hu
    grind
  have hcoef2 : (2 * (K : Rat) + 4) * u ≤
      ((K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat)) * (2 * u) := by
    have := mul_le_l (show (K : Rat) + 2 ≤ (K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat) by grind)
      (show (0 : Rat) ≤ 2 * u by grind)
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right (show ((K : Rat) + 2) * u + ((K : Rat) - 1) * u * u ≤
      ((K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat)) * (2 * u) by grind) hS
  grind

/-- Soundness of `Fuzz.truncBlockDotB` for any block-aligned truncating accumulation over at most
`ceil(K / b)` blocks (`FormatBounds.truncBlockDotB_sound`). -/
theorem truncBlockDotB_sound {u tau v s S_hat : Rat} {C K b : Nat}
    (hu : 0 ≤ u) (hC : C ≤ (K + b - 1) / b) (h : TruncBlockChain u tau C K v s S_hat) :
    ab (v - s) ≤ truncBlockDotB K b u tau S_hat :=
  FormatBounds.truncBlockDotB_sound hu hC h

/-! ## Input-magnitude-aware library bounds (`LIB_f(z)`) -/

/-- Input-magnitude-aware library error envelope `LIB_f(z)` for transcendental and activation ops
(`exp`, `ex2`, `gelu`, `sigmoid`): accounts for argument-scaling error `O(u * |z| * |y|)` and an
FTZ-safe floor `max(tau, 2^-96)`. Returns `none` for ops without a specialized `LIB_f(z)` rule. -/
def elemLibBound (op : String) (u tau ulpY z yMag : Rat) : Option Rat :=
  let floor96 := max tau (pow2 (-96))
  match op with
  | "exp" => some (max (128 * ulpY) ((4 + 4 * ab z) * u * yMag) + floor96)
  | "ex2" => some (max (64 * ulpY) ((4 + 2 * ab z) * u * yMag) + floor96)
  | "gelu" => some (8 * u * ab z + 8 * u * yMag + tau)
  | "sigmoid" => some (max (16 * ulpY) ((4 + 4 * ab z) * u * yMag) + floor96)
  | _ => none

theorem elemLibBound_nonneg {op : String} {u tau ulpY z yMag B : Rat}
    (hu : 0 ≤ u) (htau : 0 ≤ tau) (hulp : 0 ≤ ulpY) (hy : 0 ≤ yMag)
    (h : elemLibBound op u tau ulpY z yMag = some B) : 0 ≤ B := by
  have hz := ab_nonneg z
  have h128 : 0 ≤ 128 * ulpY := nn (by grind) hulp
  have h64 : 0 ≤ 64 * ulpY := nn (by grind) hulp
  have h16 : 0 ≤ 16 * ulpY := nn (by grind) hulp
  have h8z : 0 ≤ 8 * u * ab z := nn (nn (by grind) hu) hz
  have h8y : 0 ≤ 8 * u * yMag := nn (nn (by grind) hu) hy
  unfold elemLibBound at h
  generalize pow2 (-96) = f96 at h
  split at h <;> cases h <;> grind

theorem elemLibBound_exp_ge_base {u tau ulpY z yMag B : Rat}
    (h : elemLibBound "exp" u tau ulpY z yMag = some B) :
    128 * ulpY + tau ≤ B ∧ (4 + 4 * ab z) * u * yMag + pow2 (-96) ≤ B := by
  unfold elemLibBound at h
  generalize pow2 (-96) = f96 at h ⊢
  simp only [Option.some.injEq] at h
  subst h
  grind

theorem elemLibBound_gelu_ge_mag {u tau ulpY z yMag B : Rat}
    (hu : 0 ≤ u) (hy : 0 ≤ yMag)
    (h : elemLibBound "gelu" u tau ulpY z yMag = some B) :
    8 * u * ab z + tau ≤ B := by
  simp only [elemLibBound, Option.some.injEq] at h
  subst h
  have := nn (nn (show (0 : Rat) ≤ 8 by grind) hu) hy
  grind

theorem elemLibBound_mono_z {op : String} {u tau ulpY z₁ z₂ yMag B₁ B₂ : Rat}
    (hu : 0 ≤ u) (hy : 0 ≤ yMag) (hz : ab z₁ ≤ ab z₂)
    (h1 : elemLibBound op u tau ulpY z₁ yMag = some B₁)
    (h2 : elemLibBound op u tau ulpY z₂ yMag = some B₂) :
    B₁ ≤ B₂ := by
  unfold elemLibBound at h1 h2
  generalize pow2 (-96) = f96 at h1 h2
  have huy : 0 ≤ u * yMag := nn hu hy
  have h4 := mul_le_l (show 4 + 4 * ab z₁ ≤ 4 + 4 * ab z₂ by grind) huy
  have h2z := mul_le_l (show 4 + 2 * ab z₁ ≤ 4 + 2 * ab z₂ by grind) huy
  have h8 := mul_le_l hz (nn (show (0 : Rat) ≤ 8 by grind) hu)
  have heq4a : (4 + 4 * ab z₁) * u * yMag = u * yMag * (4 + 4 * ab z₁) := by grind
  have heq4b : (4 + 4 * ab z₂) * u * yMag = u * yMag * (4 + 4 * ab z₂) := by grind
  have heq2a : (4 + 2 * ab z₁) * u * yMag = u * yMag * (4 + 2 * ab z₁) := by grind
  have heq2b : (4 + 2 * ab z₂) * u * yMag = u * yMag * (4 + 2 * ab z₂) := by grind
  split at h1
  · simp only [Option.some.injEq] at h1 h2; subst h1; subst h2; grind
  · simp only [Option.some.injEq] at h1 h2; subst h1; subst h2; grind
  · simp only [Option.some.injEq] at h1 h2; subst h1; subst h2; grind
  · simp only [Option.some.injEq] at h1 h2; subst h1; subst h2; grind
  · cases h1

end AIRLean.Fuzz
