import AIRLean.Bounds.ErrorBounds

/-!
# Exact numbers for the fuzz check

The fuzz check (`AIRLean.Fuzz.Check`, `lake exe airlean-bin fuzzcheck`) recomputes the exact reference of a
failing output element from the input values. This file holds the numbers it computes with.

* `decode` — a binary64 bit pattern as an exact `Rat` (or NaN, ±inf). The fuzzer sends every
  input and output value as the bit pattern of its exact float64 conversion (binary16, bfloat16
  and binary32 values are all exact in binary64).
* `dn`, `up` — rounding a `Rat` down and up to a multiple of `2^-p` (`dn_le`, `le_up`), so that
  interval endpoints stay short.
* `term`, `psum`, `tail` — the Taylor series of the exponential. `exp x` is the limit of
  `psum x m`; `tail` proves that once `2 |x| ≤ n + 2` every later partial sum is within
  `2 |term x (n + 1)|` of `psum x n`. `expRun` encloses `term` and `psum` in rounded intervals
  (`expRun_sound`), so `expEncl x` holds `psum x m` for every large `m`, hence the limit.
* `sqrtEncl` — `lo, hi ≥ 0` with `lo² ≤ q ≤ hi²` (checked when computed), so `sqrt q ∈ [lo, hi]`.

What links this to real numbers: `exp x` is defined as the limit of its partial sums, and `sqrt q`
as the `y ≥ 0` with `y² = q`; Lean proves the statements about partial sums and squares above.
Lean core has no real numbers, so these steps are the analysis facts the check rests on
(docs/lean.md): a limit of a sequence that stays in a closed interval lies in it; `exp` is
positive and increasing (`Check.logIv`, `Check.expFast` below `-128`); `exp (2y) = (exp y)²`
(`Check.expHalve`); `exp y ≤ 1 + y + y²` for `0 ≤ y ≤ 1` (`Check.expHi`).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Floats -/

/-- A float value: a finite number (`-0` is `0`), NaN or an infinity. -/
inductive FV where
  | num (q : Rat)
  | nan
  | inf (neg : Bool)
  deriving Inhabited

/-- `2 ^ e` for an integer `e`. -/
def pow2 (e : Int) : Rat :=
  if 0 ≤ e then ((2 ^ e.toNat : Nat) : Rat) else mkRat 1 (2 ^ (-e).toNat)

/-- The value of a binary64 bit pattern. -/
def decode (b : UInt64) : FV :=
  let e := ((b >>> 52) &&& 0x7ff).toNat
  let m := (b &&& 0xfffffffffffff).toNat
  let neg := b >>> 63 == 1
  if e == 0x7ff then (if m == 0 then .inf neg else .nan)
  else
    let v : Rat := if e == 0 then (m : Rat) * pow2 (-1074) else ((m + 2 ^ 52 : Nat) : Rat) * pow2 ((e : Int) - 1075)
    .num (if neg then -v else v)

/-! ## Rounding to a grid -/

/-- `q` rounded down to a multiple of `2^-p`. -/
def dn (p : Nat) (q : Rat) : Rat := (q.toDyadic p).toRat

/-- `q` rounded up to a multiple of `2^-p`. -/
def up (p : Nat) (q : Rat) : Rat := -dn p (-q)

theorem dn_le (p : Nat) (q : Rat) : dn p q ≤ q := Rat.toRat_toDyadic_le

theorem le_up (p : Nat) (q : Rat) : q ≤ up p q := by
  have := dn_le p (-q); unfold up; grind

/-- A closed interval `[lo, hi]`. -/
structure Iv where
  lo : Rat
  hi : Rat
  deriving Inhabited

/-- `q ∈ I`. -/
def Iv.Mem (I : Iv) (q : Rat) : Prop := I.lo ≤ q ∧ q ≤ I.hi

/-- The interval of the exact `q`. -/
def Iv.pt (q : Rat) : Iv := ⟨q, q⟩

theorem Iv.mem_pt (q : Rat) : (Iv.pt q).Mem q := ⟨Rat.le_refl, Rat.le_refl⟩

/-- An upper bound of `|q|` over the interval. -/
def Iv.mag (I : Iv) : Rat := max (ab I.lo) (ab I.hi)

theorem Iv.ab_le_mag {I : Iv} {q : Rat} (h : I.Mem q) : ab q ≤ I.mag := by
  have := le_ab I.hi; have := neg_le_ab I.lo; have := le_ab I.lo; have := neg_le_ab I.hi
  unfold Iv.mag; obtain ⟨h1, h2⟩ := h
  exact ab_le (by grind) (by grind)

/-! ## The exponential series -/

/-- The Taylor terms of `exp` at `x`: `x^k / k!`. -/
def term (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => term x k * (x / (k + 1))

/-- The partial sums `Σ_{j ≤ k} x^j / j!`. -/
def psum (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => psum x k + term x (k + 1)

theorem ab_div_nat (x : Rat) (k : Nat) : ab (x / (k + 1)) = ab x / (k + 1) := by
  have hk : (0 : Rat) < k + 1 := by have := Rat.natCast_nonneg (a := k); grind
  rw [Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hk)), ← Rat.div_def]

theorem half_le {a c : Rat} (hc : 0 < c) (h : 2 * a ≤ c) : 2 * (a / c) ≤ 1 := by
  have : a / c * c = a := Rat.div_mul_cancel (by grind)
  by_cases h' : 2 * (a / c) ≤ 1
  · exact h'
  · have := Rat.mul_lt_mul_of_pos_right (show 1 < 2 * (a / c) by grind) hc
    grind

/-- One more term at most halves once `2 |x| ≤ k + 2`. -/
theorem term_half {x : Rat} {k : Nat} (hx : 2 * ab x ≤ k + 2) :
    2 * ab (term x (k + 1 + 1)) ≤ ab (term x (k + 1)) := by
  have hk : (0 : Rat) < (k + 1 : Nat) + 1 := by have := Rat.natCast_nonneg (a := k + 1); grind
  have e : ab (term x (k + 1 + 1)) = ab (term x (k + 1)) * (ab x / ((k + 1 : Nat) + 1)) := by
    show ab (term x (k + 1) * (x / ((k + 1 : Nat) + 1))) = _
    rw [ab_mul, ab_div_nat]
  rw [e]
  have h2 : 2 * (ab x / ((k + 1 : Nat) + 1)) ≤ 1 := half_le hk (by push_cast; grind)
  have := mul_le_l h2 (ab_nonneg (term x (k + 1)))
  grind

/-- **Tail of the series.** If `2 |x| ≤ n + 2`, then for every `m`,
`|psum x (n + m) - psum x n| + 2 |term x (n + m + 1)| ≤ 2 |term x (n + 1)|`. -/
theorem tail {x : Rat} {n : Nat} (hx : 2 * ab x ≤ n + 2) (m : Nat) :
    ab (psum x (n + m) - psum x n) + 2 * ab (term x (n + m + 1)) ≤ 2 * ab (term x (n + 1)) := by
  induction m with
  | zero => simp only [Nat.add_zero, Rat.sub_self]; unfold ab; grind
  | succ m ih =>
    have hx' : 2 * ab x ≤ (n + m : Nat) + 2 := by
      have : (n : Rat) ≤ (n + m : Nat) := by push_cast; have := Rat.natCast_nonneg (a := m); grind
      grind
    have h := term_half hx'
    have e : psum x (n + (m + 1)) - psum x n = (psum x (n + m) - psum x n) + term x (n + m + 1) := by
      show psum x (n + m + 1) - psum x n = _
      simp only [psum]; grind
    rw [e, show n + (m + 1) + 1 = n + m + 1 + 1 by omega]
    have := ab_add (psum x (n + m) - psum x n) (term x (n + m + 1))
    grind

/-- The partial sum at `n` is within `2 |term x (n + 1)|` of every later one. -/
theorem psum_near {x : Rat} {n : Nat} (hx : 2 * ab x ≤ n + 2) (m : Nat) :
    ab (psum x (n + m) - psum x n) ≤ 2 * ab (term x (n + 1)) := by
  have := tail hx m; have := ab_nonneg (term x (n + m + 1)); grind

/-! ## Interval evaluation of the series -/

/-- `[lo, hi] * c` for a constant `c`, rounded outward to the `2^-p` grid. -/
def Iv.scale (p : Nat) (I : Iv) (c : Rat) : Iv :=
  let a := I.lo * c
  let b := I.hi * c
  ⟨dn p (min a b), up p (max a b)⟩

theorem Iv.mem_scale {p : Nat} {I : Iv} {q : Rat} (c : Rat) (h : I.Mem q) :
    (I.scale p c).Mem (q * c) := by
  obtain ⟨h1, h2⟩ := h
  have := dn_le p (min (I.lo * c) (I.hi * c)); have := le_up p (max (I.lo * c) (I.hi * c))
  by_cases hc : 0 ≤ c
  · have := Rat.mul_le_mul_of_nonneg_right h1 hc; have := Rat.mul_le_mul_of_nonneg_right h2 hc
    constructor <;> simp only [Iv.scale] <;> grind
  · have hc' : 0 ≤ -c := by grind
    have := Rat.mul_le_mul_of_nonneg_right h1 hc'; have := Rat.mul_le_mul_of_nonneg_right h2 hc'
    simp only [Rat.mul_neg] at *
    constructor <;> simp only [Iv.scale] <;> grind

/-- `I + J`, rounded outward. -/
def Iv.add (p : Nat) (I J : Iv) : Iv := ⟨dn p (I.lo + J.lo), up p (I.hi + J.hi)⟩

theorem Iv.mem_add {p : Nat} {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (I.add p J).Mem (a + b) := by
  have := dn_le p (I.lo + J.lo); have := le_up p (I.hi + J.hi)
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb
  constructor <;> simp only [Iv.add] <;> grind

/-- Walk the series from `k` (enclosures `t ∋ term x k`, `s ∋ psum x k`) until `2 |x| ≤ k + 2`
and the next term is below `tol`, at most `fuel` steps. Returns `k`, the enclosure of
`psum x k` and that of `term x (k + 1)`. -/
def expRun (p : Nat) (x tol : Rat) : Nat → Nat → Iv → Iv → Option (Nat × Iv × Iv)
  | fuel, k, t, s =>
    let t' := t.scale p (x / (k + 1))
    if 2 * ab x ≤ k + 2 ∧ 2 * t'.mag ≤ tol then some (k, s, t')
    else match fuel with
      | 0 => none
      | f + 1 => expRun p x tol f (k + 1) t' (s.add p t')

theorem expRun_sound {p : Nat} {x tol : Rat} :
    ∀ (fuel k : Nat) (t s : Iv), t.Mem (term x k) → s.Mem (psum x k) →
      ∀ {k' : Nat} {s' t' : Iv}, expRun p x tol fuel k t s = some (k', s', t') →
        2 * ab x ≤ k' + 2 ∧ s'.Mem (psum x k') ∧ t'.Mem (term x (k' + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k t s ht hs k' s' t' h
    simp only [expRun] at h
    split at h
    · cases h; exact ⟨by grind, hs, Iv.mem_scale _ ht⟩
    · cases h
  | succ f ih =>
    intro k t s ht hs k' s' t' h
    simp only [expRun] at h
    split at h
    · cases h; exact ⟨by grind, hs, Iv.mem_scale _ ht⟩
    · have ht' : (t.scale p (x / (k + 1))).Mem (term x (k + 1)) := Iv.mem_scale _ ht
      exact ih (k + 1) _ _ ht' (Iv.mem_add hs ht') h

/-- An enclosure of `exp x`: computed at grid `2^-p` until the tail is below `tol`. -/
def expEncl (p : Nat) (x tol : Rat) (fuel : Nat) : Option Iv :=
  match expRun p x tol fuel 0 (Iv.pt 1) (Iv.pt 1) with
  | some (_, s, t) => some ⟨s.lo - 2 * t.mag, s.hi + 2 * t.mag⟩
  | none => none

/-- **Exponential enclosure.** Every partial sum of the series of `exp x` from some index on
lies in `expEncl`, so its limit `exp x` does. -/
theorem expEncl_sound {p : Nat} {x tol : Rat} {fuel : Nat} {I : Iv}
    (h : expEncl p x tol fuel = some I) : ∃ n, ∀ m, I.Mem (psum x (n + m)) := by
  unfold expEncl at h
  split at h
  · rename_i k s t hr
    cases h
    obtain ⟨hx, hs, ht⟩ := expRun_sound fuel 0 _ _ (Iv.mem_pt 1) (Iv.mem_pt 1) hr
    refine ⟨k, fun m => ?_⟩
    have e := psum_near hx m
    have := Iv.ab_le_mag ht
    have := le_ab (psum x (k + m) - psum x k); have := neg_le_ab (psum x (k + m) - psum x k)
    obtain ⟨_, _⟩ := hs
    constructor <;> grind
  · cases h

/-! ## Square roots -/

/-- `[lo, hi]` if `0 ≤ lo ≤ hi`, `lo² ≤ q ≤ hi²`: then `sqrt q ∈ [lo, hi]`. -/
def sqrtCheck (q lo hi : Rat) : Option Iv :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ lo * lo ≤ q ∧ q ≤ hi * hi then some ⟨lo, hi⟩ else none

/-- An enclosure of `sqrt q` on the `2^-p` grid (from the integer square root, then checked). -/
def sqrtEncl (p : Nat) (q : Rat) : Option Iv :=
  let s := Nat.sqrt (q * ((4 ^ p : Nat) : Rat)).floor.toNat
  sqrtCheck q (mkRat s (2 ^ p)) (mkRat (s + 1) (2 ^ p))

/-- Squaring is increasing on `[0, ∞)`: the enclosure holds the `y ≥ 0` with `y² = q`. -/
theorem sqrtCheck_sound {q lo hi y : Rat} {I : Iv} (h : sqrtCheck q lo hi = some I) (hy : 0 ≤ y)
    (hyq : y * y = q) : I.Mem y := by
  unfold sqrtCheck at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨h0, h01, h1, h2⟩ := hc
    constructor
    · by_cases c : y < lo
      · exfalso
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt c) hy
        have := Rat.mul_lt_mul_of_pos_right c (show 0 < lo by grind)
        grind
      · show lo ≤ y; grind
    · by_cases c : hi < y
      · exfalso
        have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt c) (show 0 ≤ hi by grind)
        have := Rat.mul_lt_mul_of_pos_right c (show 0 < y by grind)
        grind
      · show y ≤ hi; grind
  · cases h

end AIRLean.Fuzz
