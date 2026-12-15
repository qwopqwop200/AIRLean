import AIRLean.Fuzz.Series
import AIRLean.Fuzz.Check

/-!
# Special functions for the fuzz check: log-gamma, the regularized incomplete gamma, ψ'' (W4-C)

Enclosures, each from a fact of analysis named here (not proved: Lean core has no real numbers):

* `lnGammaIv z` (`z > 0`): Stirling's series with 8 terms at `w = z + N ≥ 16`, and the
  recurrence `ln Γ(z) = ln Γ(z + N) - ln (z (z + 1) ··· (z + N - 1))`. For real `w > 0` the
  remainder after the term in `B_16` is at most the first omitted term, `|B_18| / (18 · 17 w^17)`
  in magnitude (DLMF 5.11.10-5.11.11).
* `gincIv a x` (`a > 0`, `x ≥ 0`): `P(a, x) = x^a e^-x / Γ(a + 1) · Σ_k x^k / ((a+1)···(a+k))`
  (DLMF 8.7.1 with 8.2.4). The series is the `gt`/`gs` series of `Series.lean` with ratio
  `x / (a + k + 1)`; `gincOk_sound` certifies its ratios, so `gEncl_sound` gives its enclosure.
* `psi2Iv x` (`x > 0`): `ψ''(x) = -2 Σ_{k ≥ 0} (x + k)^-3` (DLMF 5.15.1). The first `N` terms are
  summed (rounded outward); `f(t) = (x + t)^-3` is convex and decreasing, so the rest, with
  `y = x + N`, lies between `∫_N^∞ f + f(N) / 2 = 1 / (2 y²) + 1 / (2 y³)` (trapezoids) and
  `∫_{N - 1/2}^∞ f = 1 / (2 (y - 1/2)²)` (midpoints).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

def Iv.plus (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def Iv.cmul (c : Rat) (I : Iv) : Iv := if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩
/-- Rounded outward to the `2^-p` grid. -/
def Iv.round (p : Nat) (I : Iv) : Iv := ⟨dn p I.lo, up p I.hi⟩

/-- `q` rounded down `p` bits below its leading bit (for `q > 0`). -/
def dnR (p : Nat) (q : Rat) : Rat := -upR p (-q)

/-- `log` of an interval of positive values (`log` is increasing). -/
def logIvI (I : Iv) : Option Iv := do
  let a ← logIv I.lo
  let b ← logIv I.hi
  return ⟨a.lo, b.hi⟩

/-- `exp` of an interval (`exp` is increasing; `|x| ≤ 2^20`). -/
def expIvI (I : Iv) : Option Iv := do
  let a ← expHalve prec I.lo
  let b ← expHalve prec I.hi
  return ⟨max 0 a.lo, b.hi⟩

/-! ## log-gamma -/

/-- `B_2, B_4, …, B_18`. -/
def bern : Array Rat := #[1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798]

def lnGammaIv (z : Rat) : Option Iv := do
  if z ≤ 0 then none
  let N : Nat := if z < 16 then (16 - z).ceil.toNat else 0
  let w := z + N
  let pr := (List.range N).foldl (fun (a : Rat) (i : Nat) => a * (z + i)) (1 : Rat)
  let lw ← logIv w
  let lp ← if N = 0 then pure (Iv.pt 0) else logIv pr
  let l2pi ← logIvI ⟨2 * piIv.lo, 2 * piIv.hi⟩
  let s := (List.range 8).foldl (fun a k =>
    a + bern[k]! / (((2 * k + 2) * (2 * k + 1) : Nat) * w ^ (2 * k + 1))) (0 : Rat)
  let rem := ab bern[8]! / (18 * 17 * w ^ 17)
  let main := ((lw.cmul (w - 1/2)).plus (Iv.pt (s - w))).plus (l2pi.cmul (1/2))
  return ((main.plus ⟨-rem, rem⟩).plus lp.neg).round prec

/-! ## The regularized lower incomplete gamma function -/

/-- The ratio of consecutive terms of `Σ_k x^k / ((a+1)···(a+k))`. -/
def gincR (a x : Rat) (j : Nat) : Rat := x / (a + j + 1)

def gincOk (a x : Rat) (k : Nat) : Bool := decide (0 ≤ x ∧ 0 ≤ a ∧ 2 * x ≤ a + k + 1)

theorem gincOk_sound {a x : Rat} {k : Nat} (h : gincOk a x k = true) :
    ∀ j, k ≤ j → 2 * ab (gincR a x j) ≤ 1 := by
  intro j hj
  have h' : 0 ≤ x ∧ 0 ≤ a ∧ 2 * x ≤ a + k + 1 := by simpa [gincOk] using h
  obtain ⟨hx, ha, h2⟩ := h'
  have hkj : (k : Rat) ≤ (j : Rat) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    push_cast; have := Rat.natCast_nonneg (a := e); grind
  have hk0 := Rat.natCast_nonneg (a := k)
  have hpos : (0 : Rat) < a + j + 1 := by grind
  have e : ab (gincR a x j) = x / (a + j + 1) := by
    unfold gincR; apply ab_of_nonneg; rw [Rat.div_def]
    exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
  rw [e]
  exact half_le hpos (by grind)

/-- `Σ_k x^k / ((a+1)···(a+k))`: `gEncl` with a tail below `2^-88` (the sum is at least 1). -/
def gincS (a x : Rat) : Option Iv :=
  gEncl prec 1 (gincR a x) (gincOk a x) (pow2 (-88)) 100000

theorem gincS_sound {a x : Rat} {I : Iv} (h : gincS a x = some I) :
    ∃ n, ∀ m, I.Mem (gs 1 (gincR a x) (n + m)) :=
  gEncl_sound (fun _ hk => gincOk_sound hk) h

/-- `P(a, x)` for `a > 0`, `x ≥ 0` (at most 1). -/
def gincIv (a x : Rat) : Option Iv := do
  if a ≤ 0 ∨ x < 0 then none
  if x = 0 then return Iv.pt 0
  let S ← gincS a x
  let lx ← logIv x
  let lg ← lnGammaIv (a + 1)
  let E := ((lx.cmul a).plus (Iv.pt (-x))).plus lg.neg
  let e ← expIvI E
  return ⟨max 0 (e.lo * S.lo), min 1 (e.hi * S.hi)⟩

/-! ## ψ'' -/

/-- `ψ''(x)` for `x > 0`: `2^16` terms at most, the rest between the two integrals. -/
def psi2Iv (x : Rat) : Option Iv := do
  if x ≤ 0 then none
  let N : Nat := if x < 65536 then (65536 - x).ceil.toNat else 0
  let (lo, hi) := (List.range N).foldl (fun (lo, hi) k =>
    let t := 1 / ((x + k) ^ 3)
    (dnR prec (lo + t), upR prec (hi + t))) ((0 : Rat), (0 : Rat))
  let y := x + N
  let tlo := 1 / (2 * y ^ 2) + 1 / (2 * y ^ 3)
  let thi := 1 / (2 * (y - 1/2) ^ 2)
  return ⟨-2 * (hi + thi), -2 * (lo + tlo)⟩

end AIRLean.Fuzz
