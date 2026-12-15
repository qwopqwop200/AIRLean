import AIRLean.Fuzz.Num

/-!
# Series with a ratio between terms: sin, cos, sinh, cosh (fuzz check, W4-C)

`gt t0 r` are the terms `t0 · r 0 ··· r (k - 1)` of a series and `gs t0 r` its partial sums.
`gtail` is the tail bound of `Num.tail` for any ratio sequence that stays at most `1/2` in
magnitude from some index on; `gRun` walks the series with rounded intervals (`gRun_sound`), and
`gEncl` encloses every later partial sum, hence the limit (`gEncl_sound`).

The instances (`tr`, `trOk_sound`) are the series of `sin x` (`t0 = x`, ratio
`-x² / ((2j + 2)(2j + 3))`), `cos x` (`1`, `-x² / ((2j + 1)(2j + 2))`), `sinh x` and `cosh x`
(the same with `+x²`). What links them to the functions: each function is the limit of its Taylor
series (an analysis fact, as for `exp` in `Num.lean`). Also assumed, not proved: `π ∈ piIv` (the
decimal digits of π) and that `sin`, `cos` are 1-Lipschitz (`trigAt`, an argument known only to
lie in an interval).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-- The terms `t0 · r 0 ··· r (k - 1)`. -/
def gt (t0 : Rat) (r : Nat → Rat) : Nat → Rat
  | 0 => t0
  | k + 1 => gt t0 r k * r k

/-- The partial sums of `gt`. -/
def gs (t0 : Rat) (r : Nat → Rat) : Nat → Rat
  | 0 => t0
  | k + 1 => gs t0 r k + gt t0 r (k + 1)

/-- **Tail of a series** whose ratios are at most `1/2` in magnitude from `n` on. -/
theorem gtail {t0 : Rat} {r : Nat → Rat} {n : Nat} (hr : ∀ j, n ≤ j → 2 * ab (r j) ≤ 1) (m : Nat) :
    ab (gs t0 r (n + m) - gs t0 r n) + 2 * ab (gt t0 r (n + m + 1)) ≤ 2 * ab (gt t0 r (n + 1)) := by
  induction m with
  | zero => simp only [Nat.add_zero, Rat.sub_self]; unfold ab; grind
  | succ m ih =>
    have h1 : 2 * ab (r (n + m + 1)) ≤ 1 := hr _ (by omega)
    have e1 : ab (gt t0 r (n + m + 1 + 1)) = ab (gt t0 r (n + m + 1)) * ab (r (n + m + 1)) := by
      show ab (gt t0 r (n + m + 1) * r (n + m + 1)) = _
      rw [ab_mul]
    have h2 := mul_le_l h1 (ab_nonneg (gt t0 r (n + m + 1)))
    have e : gs t0 r (n + (m + 1)) - gs t0 r n = (gs t0 r (n + m) - gs t0 r n) + gt t0 r (n + m + 1) := by
      show gs t0 r (n + m + 1) - gs t0 r n = _
      simp only [gs]; grind
    rw [e, show n + (m + 1) + 1 = n + m + 1 + 1 by omega, e1]
    have := ab_add (gs t0 r (n + m) - gs t0 r n) (gt t0 r (n + m + 1))
    grind

/-- Walk the series from `k` (enclosures `t ∋ gt k`, `s ∋ gs k`) until `ok k` (the ratios stay
at most `1/2` from `k` on) and the next term is below `tol`, at most `fuel` steps. -/
def gRun (p : Nat) (r : Nat → Rat) (ok : Nat → Bool) (tol : Rat) : Nat → Nat → Iv → Iv → Option (Nat × Iv × Iv)
  | fuel, k, t, s =>
    let t' := t.scale p (r k)
    if ok k = true ∧ 2 * t'.mag ≤ tol then some (k, s, t')
    else match fuel with
      | 0 => none
      | f + 1 => gRun p r ok tol f (k + 1) t' (s.add p t')

theorem gRun_sound {p : Nat} {t0 : Rat} {r : Nat → Rat} {ok : Nat → Bool} {tol : Rat} :
    ∀ (fuel k : Nat) (t s : Iv), t.Mem (gt t0 r k) → s.Mem (gs t0 r k) →
      ∀ {k' : Nat} {s' t' : Iv}, gRun p r ok tol fuel k t s = some (k', s', t') →
        ok k' = true ∧ s'.Mem (gs t0 r k') ∧ t'.Mem (gt t0 r (k' + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t s ht hs k' s' t' h
    simp only [gRun] at h
    split at h
    · rename_i hc; cases h; exact ⟨hc.1, hs, Iv.mem_scale _ ht⟩
    · cases h
  | succ f ih =>
    intro k t s ht hs k' s' t' h
    simp only [gRun] at h
    split at h
    · rename_i hc; cases h; exact ⟨hc.1, hs, Iv.mem_scale _ ht⟩
    · have ht' : (t.scale p (r k)).Mem (gt t0 r (k + 1)) := Iv.mem_scale _ ht
      exact ih (k + 1) _ _ ht' (Iv.mem_add hs ht') h

/-- An enclosure of the limit of `gs t0 r`, on the `2^-p` grid, until the tail is below `tol`. -/
def gEncl (p : Nat) (t0 : Rat) (r : Nat → Rat) (ok : Nat → Bool) (tol : Rat) (fuel : Nat) : Option Iv :=
  match gRun p r ok tol fuel 0 (Iv.pt t0) (Iv.pt t0) with
  | some (_, s, t) => some ⟨s.lo - 2 * t.mag, s.hi + 2 * t.mag⟩
  | none => none

/-- **Series enclosure.** If `ok k` certifies the ratios from `k` on, every partial sum from some
index on lies in `gEncl`, so the limit does. -/
theorem gEncl_sound {p : Nat} {t0 : Rat} {r : Nat → Rat} {ok : Nat → Bool} {tol : Rat} {fuel : Nat}
    {I : Iv} (hok : ∀ k, ok k = true → ∀ j, k ≤ j → 2 * ab (r j) ≤ 1)
    (h : gEncl p t0 r ok tol fuel = some I) : ∃ n, ∀ m, I.Mem (gs t0 r (n + m)) := by
  unfold gEncl at h
  split at h
  · rename_i k s t hr
    cases h
    obtain ⟨hk, hs, ht⟩ := gRun_sound fuel 0 _ _ (Iv.mem_pt t0) (Iv.mem_pt t0) hr
    refine ⟨k, fun m => ?_⟩
    have e := gtail (t0 := t0) (hok k hk) m
    have := ab_nonneg (gt t0 r (k + m + 1))
    have := Iv.ab_le_mag ht
    have := le_ab (gs t0 r (k + m) - gs t0 r k); have := neg_le_ab (gs t0 r (k + m) - gs t0 r k)
    obtain ⟨_, _⟩ := hs
    constructor <;> grind
  · cases h

/-! ## sin, cos, sinh, cosh -/

/-- The denominator `(2j + a + 1)(2j + a + 2)` of the ratio. -/
def trD (a j : Nat) : Nat := (2 * j + a + 1) * (2 * j + a + 2)

/-- The ratio `c / ((2j + a + 1)(2j + a + 2))`: `c = ∓x²`, `a = 1` (sin, sinh) or `0` (cos, cosh). -/
def tr (c : Rat) (a j : Nat) : Rat := c / (trD a j : Rat)

/-- The ratios are at most `1/2` from `k` on. -/
def trOk (c : Rat) (a k : Nat) : Bool := decide (2 * ab c ≤ (trD a k : Rat))

theorem trOk_sound {c : Rat} {a k : Nat} (h : trOk c a k = true) : ∀ j, k ≤ j → 2 * ab (tr c a j) ≤ 1 := by
  intro j hj
  have hk : 2 * ab c ≤ (trD a k : Rat) := by simpa [trOk] using h
  have hle : trD a k ≤ trD a j := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
  have hc : (trD a j : Rat) = (trD a k : Rat) + (e : Rat) := by rw [he]; push_cast; rfl
  have he0 := Rat.natCast_nonneg (a := e)
  have hpos : (0 : Rat) < (trD a j : Rat) := by
    have : 0 < trD a j := Nat.mul_pos (by omega) (by omega)
    have := Rat.natCast_nonneg (a := trD a j - 1)
    have e2 : ((trD a j : Nat) : Rat) = ((trD a j - 1 : Nat) : Rat) + 1 := by
      rw [show trD a j = (trD a j - 1) + 1 by omega]; push_cast; grind
    grind
  have ediv : ab (tr c a j) = ab c / (trD a j : Rat) := by
    unfold tr
    rw [Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpos)), ← Rat.div_def]
  rw [ediv]
  exact half_le hpos (by grind)

/-- The grid of the trigonometric enclosures and their tail. -/
def trigP : Nat := 96

/-- The limit of the series `t0`, ratio `tr c a`, for an argument `x`: the grid gets `3 |x|` more
bits (the terms grow to about `e^|x|` before they fall, and the rounding of the early terms grows
with them). At most 8000 terms. -/
def trEncl (x t0 c : Rat) (a : Nat) : Option Iv :=
  let p := trigP + 3 * (ab x).ceil.toNat
  gEncl p t0 (tr c a) (trOk c a) (pow2 (8 - (trigP : Int))) 8000

def sinIv (x : Rat) : Option Iv := trEncl x x (-(x * x)) 1
def cosIv (x : Rat) : Option Iv := trEncl x 1 (-(x * x)) 0
def sinhIv (x : Rat) : Option Iv := trEncl x x (x * x) 1
def coshIv (x : Rat) : Option Iv := trEncl x 1 (x * x) 0

theorem trEncl_sound {x t0 c : Rat} {a : Nat} {I : Iv} (h : trEncl x t0 c a = some I) :
    ∃ n, ∀ m, I.Mem (gs t0 (tr c a) (n + m)) :=
  gEncl_sound (fun _ hk => trOk_sound hk) h

/-- π (its first 38 digits; an assumption, like the series facts). -/
def piIv : Iv := ⟨31415926535897932384626433832795028841 / 10 ^ 37, 31415926535897932384626433832795028842 / 10 ^ 37⟩

/-- `sin` (`s = true`) or `cos` of a value known to lie in `[lo, hi]`: the enclosure at the
midpoint widened by half the width (`sin` and `cos` are 1-Lipschitz). -/
def trigAt (s : Bool) (lo hi : Rat) : Option Iv := do
  let c := (lo + hi) / 2
  let w := (hi - lo) / 2
  let I ← if s then sinIv c else cosIv c
  return ⟨I.lo - w, I.hi + w⟩

end AIRLean.Fuzz
