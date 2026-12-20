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

end AIRLean.Fuzz
