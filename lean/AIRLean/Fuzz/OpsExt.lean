import AIRLean.Fuzz.Special
import AIRLean.Fuzz.SpecialVal
import AIRLean.Bounds.Fuzz

/-!
# Extended op coverage for `fuzzcheck`

Extends `fuzzcheck` with proved exact and interval-enclosure models built on `Fuzz.Num`,
`Fuzz.Series`, `Fuzz.Check`, and `Fuzz.ValueMove`:

* interval arithmetic soundness (`ivPlus_mem`, `ivNeg_mem`, `ivCmul_mem`, `ivDiv_mem`);
* verified inverse-function enclosures via monotonic forward checks (`asinCheck_sound`,
  `acosCheck_sound`, `atanCheck_sound`, `asinhCheck_sound`, `acoshCheck_sound`,
  `atanhCheck_sound`), using the same certified-hint pattern as `Check.logCheck_sound`;
* exact unary ops (`ceil`, `floor`, `round`, `trunc`, `sign`, `sgn`, `frac`, `isfinite`,
  `signbit`) with half-to-even rounding theorem (`roundEven_near`);
* unary & activation ops (trigonometric, hyperbolic, inverse trig/hyperbolic, logarithmic,
  piecewise-linear, exponential activations, and PyTorch `special` elementary ops);
* binary & ternary float ops (`floor_divide`, `fmod`, `hypot`, `arctan2`/`atan2`, `power`/
  `float_power`, `lerp`, `addcmul`, `addcdiv`, `copysign`, `fmax`, `fmin`, `heaviside`,
  `isclose`, `ldexp`, `true_divide_int`, `xlogy`, `xlog1py`, `glu`);
* mixed-dtype promotion ops (`promote_add`, `promote_sub`, `promote_mul`, `promote_maximum`,
  `promote_minimum`, `promote_where`);
* reductions (`prod`, `cumprod`, `var`, `std`, `norm`), compiled graphs (`cg_*`), shape/quant/cast
  (`kron`, `outer`, `fp_dequantize`, `astype`, `embedding`, `avg_pool*`, `adaptive_*_pool*`,
  `conv_general3d`, `conv_transpose*`), and complex ops (`c_*`, `cu_*`, `polar`, `complex_abs`).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Interval arithmetic lemmas -/

theorem ivPlus_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (I.plus J).Mem (a + b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  exact ⟨by simp only [Iv.plus]; grind, by simp only [Iv.plus]; grind⟩

theorem ivNeg_mem {I : Iv} {a : Rat} (ha : I.Mem a) :
    I.neg.Mem (-a) := by
  obtain ⟨h1, h2⟩ := ha
  exact ⟨by simp only [Iv.neg]; grind, by simp only [Iv.neg]; grind⟩

theorem ivCmul_mem {I : Iv} {a : Rat} (c : Rat) (ha : I.Mem a) :
    (I.cmul c).Mem (c * a) := by
  obtain ⟨h1, h2⟩ := ha
  unfold Iv.cmul
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]
    exact ⟨Rat.mul_le_mul_of_nonneg_left h1 hc, Rat.mul_le_mul_of_nonneg_left h2 hc⟩
  · simp only [hc, ↓reduceIte]
    have hc' : 0 ≤ -c := by grind
    have m1 := Rat.mul_le_mul_of_nonneg_left h1 hc'
    have m2 := Rat.mul_le_mul_of_nonneg_left h2 hc'
    simp only [Rat.neg_mul] at m1 m2
    exact ⟨by grind, by grind⟩

def Iv.sub (I J : Iv) : Iv := I.plus J.neg

theorem ivSub_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (I.sub J).Mem (a - b) := by
  rw [Rat.sub_eq_add_neg]
  exact ivPlus_mem ha (ivNeg_mem hb)

/-- Reciprocal of a strictly positive or strictly negative interval. -/
def ivInv (I : Iv) : Option Iv :=
  if 0 < I.lo then some ⟨1 / I.hi, 1 / I.lo⟩
  else if I.hi < 0 then some ⟨1 / I.hi, 1 / I.lo⟩
  else none

/-- Division `I / J` when `0 ∉ J`. -/
def ivDiv (I J : Iv) : Option Iv := do
  let K ← ivInv J
  return ivMul I K

private theorem inv_anti_pos {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  have h1 : 1 / b * (a * b) = a := by
    have : 1 / b * b = 1 := Rat.div_mul_cancel (by grind)
    grind
  have h2 : 1 / a * (a * b) = b := by
    have : 1 / a * a = 1 := Rat.div_mul_cancel (by grind)
    grind
  by_cases h : 1 / b ≤ 1 / a
  · exact h
  · have hlt := Rat.mul_lt_mul_of_pos_right (show 1 / a < 1 / b by grind) (Rat.mul_pos ha hb)
    grind

private theorem inv_anti_neg {a b : Rat} (hb : b < 0) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have ha : a < 0 := by grind
  have habpos : 0 < a * b := by
    have m := Rat.mul_pos (show 0 < -a by grind) (show 0 < -b by grind)
    grind
  have h1 : 1 / b * (a * b) = a := by
    have : 1 / b * b = 1 := Rat.div_mul_cancel (by grind)
    grind
  have h2 : 1 / a * (a * b) = b := by
    have : 1 / a * a = 1 := Rat.div_mul_cancel (by grind)
    grind
  by_cases h : 1 / b ≤ 1 / a
  · exact h
  · have hlt := Rat.mul_lt_mul_of_pos_right (show 1 / a < 1 / b by grind) habpos
    grind

theorem ivInv_mem {I : Iv} {b : Rat} {K : Iv} (hb : I.Mem b) (h : ivInv I = some K) :
    K.Mem (1 / b) := by
  obtain ⟨h1, h2⟩ := hb
  unfold ivInv at h
  split at h
  · rename_i hpos
    cases h
    exact ⟨inv_anti_pos (by grind) h2, inv_anti_pos hpos h1⟩
  · split at h
    · rename_i hneg
      cases h
      exact ⟨inv_anti_neg hneg h2, inv_anti_neg (by grind) h1⟩
    · cases h

private theorem ivMul_mem_aux {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (ivMul I J).Mem (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  have hlo : (ivMul I J).lo ≤ min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := by
    unfold ivMul; simp [List.foldl]; grind
  have hhi : max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) ≤ (ivMul I J).hi := by
    unfold ivMul; simp [List.foldl]; grind
  have hbd : min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) ≤ a * b ∧
      a * b ≤ max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) := by
    by_cases ha0 : 0 ≤ a
    · have m1 := Rat.mul_le_mul_of_nonneg_left h3 ha0
      have m2 := Rat.mul_le_mul_of_nonneg_left h4 ha0
      by_cases hj1 : 0 ≤ J.lo
      · have m3 := Rat.mul_le_mul_of_nonneg_right h1 hj1
        by_cases hj2 : 0 ≤ J.hi
        · have m4 := Rat.mul_le_mul_of_nonneg_right h2 hj2; grind
        · grind
      · have hj1' : 0 ≤ -J.lo := by grind
        have m3 := Rat.mul_le_mul_of_nonneg_right h2 hj1'; simp only [Rat.mul_neg] at m3
        by_cases hj2 : 0 ≤ J.hi
        · have m4 := Rat.mul_le_mul_of_nonneg_right h2 hj2; grind
        · have hj2' : 0 ≤ -J.hi := by grind
          have m4 := Rat.mul_le_mul_of_nonneg_right h1 hj2'; simp only [Rat.mul_neg] at m4; grind
    · have ha0' : 0 ≤ -a := by grind
      have m1 := Rat.mul_le_mul_of_nonneg_left h3 ha0'; simp only [Rat.neg_mul] at m1
      have m2 := Rat.mul_le_mul_of_nonneg_left h4 ha0'; simp only [Rat.neg_mul] at m2
      by_cases hj1 : 0 ≤ J.lo
      · have m3 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ J.hi by grind)
        have m4 := Rat.mul_le_mul_of_nonneg_right h2 hj1; grind
      · have hj1' : 0 ≤ -J.lo := by grind
        have m3 := Rat.mul_le_mul_of_nonneg_right h1 hj1'; simp only [Rat.mul_neg] at m3
        by_cases hj2 : 0 ≤ J.hi
        · have m4 := Rat.mul_le_mul_of_nonneg_right h1 hj2; grind
        · have hj2' : 0 ≤ -J.hi := by grind
          have m4 := Rat.mul_le_mul_of_nonneg_right h2 hj2'; simp only [Rat.mul_neg] at m4; grind
  exact ⟨by grind, by grind⟩

theorem ivDiv_mem {I J K : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) (h : ivDiv I J = some K) :
    K.Mem (a / b) := by
  unfold ivDiv at h
  cases hR : ivInv J with
  | none => simp [hR] at h
  | some R =>
    simp [hR] at h
    subst h
    have h1 : a / b = a * (1 / b) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    rw [h1]
    exact ivMul_mem_aux ha (ivInv_mem hb hR)

/-! ## Range-reduced trig & elementary function enclosures -/

/-- `sin` or `cos` for any `x` with `|x| ≤ 10^9`, reducing modulo `2π` when `|x| > 24`. -/
def trigReduced (isSin : Bool) (x : Rat) : Option Iv := do
  if ab x ≤ 24 then
    if isSin then sinIv x else cosIv x
  else if ab x ≤ 10 ^ 9 then
    let twoPi : Iv := ⟨2 * piIv.lo, 2 * piIv.hi⟩
    let k : Int := (x / (2 * piIv.lo)).floor
    let kTwoPi := twoPi.cmul (k : Rat)
    let r := (Iv.pt x).sub kTwoPi
    if r.hi - r.lo > pow2 (-24) then none
    else trigAt isSin r.lo r.hi
  else none

def tanIv (x : Rat) : Option Iv := do
  let s ← trigReduced true x
  let c ← trigReduced false x
  ivDiv s c

def tanhIv (x : Rat) : Option Iv := do
  if 28 < x then return ⟨1 - pow2 (-48), 1⟩
  if x < -28 then return ⟨-1, -1 + pow2 (-48)⟩
  let e2 ← expFast prec (2 * x)
  let num : Iv := ⟨e2.lo - 1, e2.hi - 1⟩
  let den : Iv := ⟨e2.lo + 1, e2.hi + 1⟩
  let q ← ivDiv num den
  return ⟨max (-1) q.lo, min 1 q.hi⟩

def sigmoidIv (x : Rat) : Option Iv := do
  if 40 < x then return ⟨1 - pow2 (-48), 1⟩
  if x < -128 then return ⟨0, pow2 (-184)⟩
  let e ← expFast prec (-x)
  let q ← ivDiv (Iv.pt 1) ⟨1 + e.lo, 1 + e.hi⟩
  return ⟨max 0 q.lo, min 1 q.hi⟩

def softplusIv (x : Rat) : Option Iv := do
  if 40 < x then return ⟨x, x + pow2 (-48)⟩
  if x < -128 then return ⟨0, pow2 (-184)⟩
  let e ← expFast prec x
  logIvI ⟨1 + e.lo, 1 + e.hi⟩

def extExpm1Iv (x : Rat) : Option Iv := do
  if x < -128 then return ⟨-1, -1 + pow2 (-184)⟩
  if 128 < x then none
  if ab x ≤ 1 / 4 then
    let I ← expEncl (prec + 32) x (pow2 (-(prec : Int) - 24)) 4000
    return ⟨I.lo - 1, I.hi - 1⟩
  else
    let I ← expFast prec x
    return ⟨I.lo - 1, I.hi - 1⟩

def log1pIv (x : Rat) : Option Iv := do
  if x ≤ -1 then none
  logIv (1 + x)

def log2Iv (x : Rat) : Option Iv := do
  let lx ← logIv x
  let l2 ← logIv 2
  ivDiv lx l2

def log10Iv (x : Rat) : Option Iv := do
  let lx ← logIv x
  let l10 ← logIv 10
  ivDiv lx l10

def exp2Iv (x : Rat) : Option Iv := do
  if ab x > 180 then none
  let l2 ← logIv 2
  expIvI (l2.cmul x)

/-! ## Certified inverse-monotone checks (same pattern as `Check.logCheck_sound`) -/

def asinCheck (y zl zh : Rat) : Option Iv :=
  if -(piIv.lo / 2) ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo / 2 then
    match sinIv zl, sinIv zh with
    | some sl, some sh => if sl.hi ≤ y ∧ y ≤ sh.lo then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

theorem asinCheck_sound {y zl zh : Rat} {I : Iv} (h : asinCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ -(piIv.lo / 2) ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo / 2 ∧
    ∃ sl sh, sinIv zl = some sl ∧ sinIv zh = some sh ∧ sl.hi ≤ y ∧ y ≤ sh.lo := by
  unfold asinCheck at h
  split at h
  · rename_i hdom
    split at h
    · rename_i sl sh h1 h2
      split at h
      · cases h; exact ⟨rfl, hdom.1, hdom.2.1, hdom.2.2, sl, sh, h1, h2, by grind, by grind⟩
      · cases h
    · cases h
  · cases h

def acosCheck (y zl zh : Rat) : Option Iv :=
  if 0 ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo then
    match cosIv zl, cosIv zh with
    | some cl, some ch => if ch.hi ≤ y ∧ y ≤ cl.lo then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

theorem acosCheck_sound {y zl zh : Rat} {I : Iv} (h : acosCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ 0 ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo ∧
    ∃ cl ch, cosIv zl = some cl ∧ cosIv zh = some ch ∧ ch.hi ≤ y ∧ y ≤ cl.lo := by
  unfold acosCheck at h
  split at h
  · rename_i hdom
    split at h
    · rename_i cl ch h1 h2
      split at h
      · cases h; exact ⟨rfl, hdom.1, hdom.2.1, hdom.2.2, cl, ch, h1, h2, by grind, by grind⟩
      · cases h
    · cases h
  · cases h

def atanCheck (y zl zh : Rat) : Option Iv :=
  if -(piIv.lo / 2) < zl ∧ zl ≤ zh ∧ zh < piIv.lo / 2 then
    match tanIv zl, tanIv zh with
    | some tl, some th => if tl.hi ≤ y ∧ y ≤ th.lo then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

theorem atanCheck_sound {y zl zh : Rat} {I : Iv} (h : atanCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ -(piIv.lo / 2) < zl ∧ zl ≤ zh ∧ zh < piIv.lo / 2 ∧
    ∃ tl th, tanIv zl = some tl ∧ tanIv zh = some th ∧ tl.hi ≤ y ∧ y ≤ th.lo := by
  unfold atanCheck at h
  split at h
  · rename_i hdom
    split at h
    · rename_i tl th h1 h2
      split at h
      · cases h; exact ⟨rfl, hdom.1, hdom.2.1, hdom.2.2, tl, th, h1, h2, by grind, by grind⟩
      · cases h
    · cases h
  · cases h

def asinhCheck (y zl zh : Rat) : Option Iv :=
  if zl ≤ zh then
    match sinhIv zl, sinhIv zh with
    | some sl, some sh => if sl.hi ≤ y ∧ y ≤ sh.lo then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

theorem asinhCheck_sound {y zl zh : Rat} {I : Iv} (h : asinhCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ zl ≤ zh ∧
    ∃ sl sh, sinhIv zl = some sl ∧ sinhIv zh = some sh ∧ sl.hi ≤ y ∧ y ≤ sh.lo := by
  unfold asinhCheck at h
  split at h
  · rename_i hle
    split at h
    · rename_i sl sh h1 h2
      split at h
      · cases h; exact ⟨rfl, hle, sl, sh, h1, h2, by grind, by grind⟩
      · cases h
    · cases h
  · cases h

def acoshCheck (y zl zh : Rat) : Option Iv :=
  if 0 ≤ zl ∧ zl ≤ zh then
    match coshIv zl, coshIv zh with
    | some cl, some ch => if cl.hi ≤ y ∧ y ≤ ch.lo then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

theorem acoshCheck_sound {y zl zh : Rat} {I : Iv} (h : acoshCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ 0 ≤ zl ∧ zl ≤ zh ∧
    ∃ cl ch, coshIv zl = some cl ∧ coshIv zh = some ch ∧ cl.hi ≤ y ∧ y ≤ ch.lo := by
  unfold acoshCheck at h
  split at h
  · rename_i hdom
    split at h
    · rename_i cl ch h1 h2
      split at h
      · cases h; exact ⟨rfl, hdom.1, hdom.2, cl, ch, h1, h2, by grind, by grind⟩
      · cases h
    · cases h
  · cases h

def atanhCheck (y zl zh : Rat) : Option Iv :=
  if zl ≤ zh then
    match tanhIv zl, tanhIv zh with
    | some tl, some th => if tl.hi ≤ y ∧ y ≤ th.lo then some ⟨zl, zh⟩ else none
    | _, _ => none
  else none

theorem atanhCheck_sound {y zl zh : Rat} {I : Iv} (h : atanhCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ zl ≤ zh ∧
    ∃ tl th, tanhIv zl = some tl ∧ tanhIv zh = some th ∧ tl.hi ≤ y ∧ y ≤ th.lo := by
  unfold atanhCheck at h
  split at h
  · rename_i hle
    split at h
    · rename_i tl th h1 h2
      split at h
      · cases h; exact ⟨rfl, hle, tl, th, h1, h2, by grind, by grind⟩
      · cases h
    · cases h
  · cases h

def asinIv (y : Rat) : Option Iv :=
  if y < -1 ∨ 1 < y then none
  else if y = 1 then some ⟨piIv.lo / 2, piIv.hi / 2⟩
  else if y = -1 then some ⟨-(piIv.hi / 2), -(piIv.lo / 2)⟩
  else if y = 0 then some (Iv.pt 0)
  else
    let z := floatToRat (Float.asin (ratToFloat y))
    let d := pow2 (-36) * (1 + ab z)
    let lo := max (-(piIv.lo / 2)) (dn prec (z - d))
    let hi := min (piIv.lo / 2) (up prec (z + d))
    asinCheck y lo hi

def acosIv (y : Rat) : Option Iv :=
  if y < -1 ∨ 1 < y then none
  else if y = 1 then some (Iv.pt 0)
  else if y = -1 then some piIv
  else if y = 0 then some ⟨piIv.lo / 2, piIv.hi / 2⟩
  else
    let z := floatToRat (Float.acos (ratToFloat y))
    let d := pow2 (-36) * (1 + ab z)
    let lo := max 0 (dn prec (z - d))
    let hi := min piIv.lo (up prec (z + d))
    acosCheck y lo hi

def atanIv (y : Rat) : Option Iv :=
  if y = 0 then some (Iv.pt 0)
  else if ab y > pow2 30 then
    -- |atan(y) - sgn(y)*pi/2| ≤ 1/|y|
    let e := 1 / ab y
    if 0 < y then some ⟨piIv.lo / 2 - e, piIv.hi / 2⟩
    else some ⟨-(piIv.hi / 2), -(piIv.lo / 2) + e⟩
  else
    let z := floatToRat (Float.atan (ratToFloat y))
    let d := pow2 (-36) * (1 + ab z)
    let lim := piIv.lo / 2 - pow2 (-48)
    let lo := max (-lim) (dn prec (z - d))
    let hi := min lim (up prec (z + d))
    atanCheck y lo hi

def asinhIv (y : Rat) : Option Iv :=
  if y = 0 then some (Iv.pt 0)
  else if ab y > pow2 16 then
    -- asinh(y) = sgn(y) * ln(|y| + sqrt(y^2 + 1))
    do
      let ay := ab y
      let sq ← sqrtEncl prec (ay * ay + 1)
      let lg ← logIvI ⟨ay + sq.lo, ay + sq.hi⟩
      return if 0 < y then lg else lg.neg
  else
    let yf := ratToFloat y
    let z := floatToRat (Float.log (Float.abs yf + Float.sqrt (yf * yf + 1.0)))
    let z := if y < 0 then -z else z
    let d := pow2 (-36) * (1 + ab z)
    asinhCheck y (dn prec (z - d)) (up prec (z + d))

def acoshIv (y : Rat) : Option Iv :=
  if y < 1 then none
  else if y = 1 then some (Iv.pt 0)
  else if y > pow2 16 then
    do
      let sq ← sqrtEncl prec (y * y - 1)
      logIvI ⟨y + sq.lo, y + sq.hi⟩
  else
    let yf := ratToFloat y
    let z := floatToRat (Float.log (yf + Float.sqrt (yf * yf - 1.0)))
    let d := pow2 (-36) * (1 + ab z)
    acoshCheck y (max 0 (dn prec (z - d))) (up prec (z + d))

def atanhIv (y : Rat) : Option Iv :=
  if y ≤ -1 ∨ 1 ≤ y then none
  else if y = 0 then some (Iv.pt 0)
  else
    let r := (1 + y) / (1 - y)
    do
      let lg ← logIv r
      return lg.cmul (1 / 2)

def atan2IvSigned (y x : Rat) (yNeg : Bool) : Option Iv :=
  if x = 0 then
    if y > 0 then some ⟨piIv.lo / 2, piIv.hi / 2⟩
    else if y < 0 then some ⟨-(piIv.hi / 2), -(piIv.lo / 2)⟩
    else none
  else if x > 0 then atanIv (y / x)
  else do
    let a ← atanIv (y / x)
    return if y > 0 ∨ (y = 0 ∧ yNeg = false) then a.plus piIv else a.sub piIv

def atan2Iv (y x : Rat) : Option Iv :=
  if y = 0 ∧ x < 0 then none else atan2IvSigned y x false

def powRatNat (x : Rat) (n : Nat) : Rat := x ^ n

def powIv (x y : Rat) : Option Iv := do
  if y = 0 then return Iv.pt 1
  if y.den = 1 ∧ ab y ≤ 64 then
    let k := y.num.natAbs
    if y ≥ 0 then return Iv.pt (x ^ k)
    else if x ≠ 0 then return Iv.pt (1 / (x ^ k))
    else none
  else if x > 0 then
    let lx ← logIv x
    let p := lx.cmul y
    if p.mag > 120 then none
    expIvI p
  else if x = 0 ∧ y > 0 then return Iv.pt 0
  else none

/-! ## Exact rounding helpers & `roundEven_near` -/

/-- Truncation toward zero. -/
def truncRat (q : Rat) : Int :=
  if 0 ≤ q then q.floor else -((-q).floor)

/-- IEEE 754 round-to-nearest-even integer of a rational `q`. -/
def roundEven (q : Rat) : Int :=
  let fl := q.floor
  let rem := q - (fl : Rat)
  if rem < 1 / 2 then fl
  else if 1 / 2 < rem then fl + 1
  else if fl % 2 == 0 then fl else fl + 1

private theorem floor_le_self (q : Rat) : (q.floor : Rat) ≤ q :=
  Rat.floor_le q

private theorem self_lt_floor_add_one (q : Rat) : q < (q.floor : Rat) + 1 := by
  have := Rat.lt_floor_add_one q
  simpa using this

/-- **Round-to-nearest-even soundness:** `|roundEven q - q| ≤ 1/2`. -/
theorem roundEven_near (q : Rat) : 2 * ab ((roundEven q : Rat) - q) ≤ 1 := by
  have h1 := floor_le_self q
  have h2 := self_lt_floor_add_one q
  unfold roundEven
  by_cases c1 : q - (q.floor : Rat) < 1 / 2
  · simp only [c1, ↓reduceIte]
    have : ab ((q.floor : Rat) - q) = q - (q.floor : Rat) := by
      unfold ab; split <;> grind
    grind
  · simp only [c1, ↓reduceIte]
    by_cases c2 : 1 / 2 < q - (q.floor : Rat)
    · simp only [c2, ↓reduceIte]
      have he : (((q.floor + 1 : Int) : Rat)) = (q.floor : Rat) + 1 := by push_cast; rfl
      rw [he]
      have : ab ((q.floor : Rat) + 1 - q) = (q.floor : Rat) + 1 - q := by
        unfold ab; split <;> grind
      grind
    · simp only [c2, ↓reduceIte]
      have hhalf : q - (q.floor : Rat) = 1 / 2 := by grind
      split
      · have : ab ((q.floor : Rat) - q) = 1 / 2 := by unfold ab; split <;> grind
        grind
      · have he : (((q.floor + 1 : Int) : Rat)) = (q.floor : Rat) + 1 := by push_cast; rfl
        rw [he]
        have : ab ((q.floor : Rat) + 1 - q) = 1 / 2 := by unfold ab; split <;> grind
        grind

/-! ## Local helpers mirroring `More.lean` (so `OpsExt` stays independent of `More`) -/

private def extVariants (f : Fmt) (xs : Array Rat) : List (Array Rat) :=
  if xs.all (fun x => f.flush x = x) then [xs] else [xs, xs.map f.flush]

private def extEvEq (f : Option Fmt) : FV → FV → Bool
  | .nan, .nan => true
  | .inf a, .inf b => a == b
  | .num a, .num b => match f with
    | some f => f.flush a == f.flush b
    | none => a == b
  | _, _ => false

private def extFvNum : FV → Rat
  | .num q => q
  | _ => 0

private def extJudgeExact (r : Req) (f : Option Fmt) (es : List FV) (what : String) : M Outcome := do
  let e ← match es with
    | e :: _ => pure e
    | [] => throw "no reference"
  let isInt := (intBits (← r.str "dt")).isSome
  let readVal (k : String) : M FV := do
    if isInt then return .num ((← r.int k) : Rat)
    r.fv k
  if r.has "ref" then
    unless extEvEq f (← readVal "ref") e do throw "the fuzzer's reference differs from the exact value"
  let g ← readVal "gpu"
  let o : Outcome := { verdict := .within, why := s!"the GPU value is {what}", lo := extFvNum e, hi := extFvNum e }
  return if es.any (extEvEq f g) then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }

private def extJudgeBool (r : Req) (es : List Int) (what : String) : M Outcome := do
  let e ← match es with
    | e :: _ => pure e
    | [] => throw "no reference"
  if r.has "ref" then
    unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact value"
  let g ← r.int "gpu"
  let o : Outcome := { verdict := .within, why := s!"the GPU value is {what}", lo := e, hi := e }
  return if es.contains g then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }

private def extOpt {α : Type} (what : String) : Option α → M α
  | some a => pure a
  | none => throw s!"{what} enclosure failed"

private def extSqrtHi (q : Rat) : M Rat := do
  match sqrtEncl prec (max 0 q) with
  | some I => pure I.hi
  | none => throw "sqrt enclosure failed"

private def extNumModel (f : Fmt) (encl : List Iv) (B : Rat) : M Model := do
  let mag := encl.foldl (fun m I => max m I.mag) 0
  if f.mx < mag + B then throw "the result may overflow"
  return ⟨encl, B, true, f.mx, B / 16⟩

private def extBoxDist2 (gr gi : Rat) (R I : Iv) : Rat :=
  let dx := max 0 (max (R.lo - gr) (gr - R.hi))
  let dy := max 0 (max (I.lo - gi) (gi - I.hi))
  dx * dx + dy * dy

private def extJudgeC (r : Req) (boxes : List (Iv × Iv)) (B : Rat) : M Outcome := do
  let (R0, I0) ← match boxes with
    | b :: _ => pure b
    | [] => throw "no reference"
  if r.has "ref" then
    let rr ← r.num "ref"
    let ri ← r.num "ref_im"
    unless extBoxDist2 rr ri ⟨R0.lo - B / 16, R0.hi + B / 16⟩ ⟨I0.lo - B / 16, I0.hi + B / 16⟩ = 0 do
      throw "the fuzzer's float64 reference is farther than B/16 from the exact value"
  let o : Outcome := { verdict := .within, why := "the GPU value is within the bound of the exact value",
                       lo := R0.lo, hi := R0.hi, bound := B }
  match ← r.fv "gpu", ← r.fv "gpu_im" with
  | .num gr, .num gi =>
    if boxes.all fun (R, I) => B * B < extBoxDist2 gr gi R I then
      return { o with verdict := .confirmed, why := "the GPU value is farther than the bound from the exact value" }
    return o
  | _, _ => return { o with verdict := .confirmed, why := "a non-finite GPU value where every evaluation in the model is finite" }

/-! ## Exact unary ops (`ceil`, `floor`, `round`, `trunc`, `sign`, `sgn`, `frac`, `isfinite`, `signbit`) -/

def kUnaryExact (r : Req) (op : String) : M Outcome := do
  let dt ← r.str "dt"
  let f ← match fmtOf dt with
    | some f => pure f
    | none => throw "not a float type"
  match op with
  | "isfinite" =>
    let x ← r.fv "x"
    let b : Int := match x with | .num _ => 1 | _ => 0
    extJudgeBool r [b] "isfinite(x)"
  | "signbit" =>
    let bits ← parseHex (← r.str "x")
    let fv := decode bits
    match fv with
    | .nan => throw "signbit(NaN) is undocumented"
    | .num q =>
      if q = 0 then throw "signbit(±0) depends on zero sign"
      else if f.sub q && f.ftz then throw "signbit(subnormal) under FTZ"
      else extJudgeBool r [if bits >>> 63 == 1 then 1 else 0] "signbit(x)"
    | .inf neg => extJudgeBool r [if neg then 1 else 0] "signbit(x)"
  | _ =>
    let x ← r.num "x"
    let fn (a : Rat) : Rat := match op with
      | "ceil" => (a.ceil : Rat)
      | "floor" => (a.floor : Rat)
      | "round" => (roundEven a : Rat)
      | "trunc" => (truncRat a : Rat)
      | "sign" | "sgn" => if a > 0 then 1 else if a < 0 then -1 else 0
      | "frac" => a - (truncRat a : Rat)
      | _ => a
    let es := (extVariants f #[x]).map fun v => FV.num (fn v[0]!)
    extJudgeExact r (some f) es s!"exact {op}(x)"

/-! ## Extended unary & activation float ops (`ops_elem.py`, `ops_torch_extra.py`) -/

private def eluIv (a x : Rat) : Option Iv := do
  if x > 0 then return Iv.pt x
  let e ← extExpm1Iv x
  return e.cmul a

private def seluAlpha (lib : String) : Rat :=
  if lib == "mlx" then 167326 / 100000 else 16732632423543772848170429916717 / 10 ^ 31

private def seluScale (lib : String) : Rat :=
  if lib == "mlx" then 10507 / 10000 else 10507009873554804934193349852946 / 10 ^ 31

/-- Exact/interval enclosure and conservative error bound for unary & activation ops. -/
def kUnaryExt (r : Req) (f : Fmt) (lib op : String) : M Model := do
  let x ← r.num "x"
  let vs := extVariants f #[x]
  let u := f.u
  let u32_ : Rat := pow2 (-24)
  -- Guard known intermediate overflow domains (`ops_elem.LOOSE`)
  if op == "hardswish" ∧ ab x * 6 ≥ f.mx / 2 then throw "hardswish intermediate may overflow"
  let evalOne (a : Rat) : M (Iv × Rat) := do
    match op with
    | "relu" => pure (Iv.pt (max 0 a), f.ulp (max 0 a) + f.tau)
    | "relu6" =>
      let y := min 6 (max 0 a)
      pure (Iv.pt y, f.ulp y + f.tau)
    | "hardtanh" =>
      let y := min 1 (max (-1) a)
      pure (Iv.pt y, f.ulp (ab y) + f.tau)
    | "hardshrink" =>
      let y := if ab a > 1 / 2 then a else 0
      pure (Iv.pt y, f.ulp (ab y) + f.tau)
    | "softshrink" =>
      let y := if a > 1 / 2 then a - 1 / 2 else if a < -(1 / 2) then a + 1 / 2 else 0
      pure (Iv.pt y, 2 * f.ulp (ab y) + 2 * u + f.tau)
    | "leaky_relu" =>
      let y := if a > 0 then a else a / 100
      pure (Iv.pt y, 2 * f.ulp (ab y) + f.tau)
    | "prelu" =>
      let y := if a > 0 then a else a / 4
      pure (Iv.pt y, 16 * f.ulp (ab y) + 64 * u32_ * ab y + f.tau)
    | "rrelu_eval" =>
      -- PyTorch default lower=1/8, upper=1/3 -> eval slope = (1/8 + 1/3)/2 = 11/48
      let y := if a ≥ 0 then a else (11 / 48) * a
      pure (Iv.pt y, 16 * f.ulp (ab y) + 64 * u32_ * ab y + f.tau)
    | "threshold" =>
      let t ← r.num "t"
      let v ← r.num "v"
      let y := if a > t then a else v
      pure (Iv.pt y, 16 * f.ulp (ab y) + 64 * u32_ * ab y + f.tau)
    | "hardsigmoid" =>
      let y := min 1 (max 0 (a / 6 + 1 / 2))
      pure (Iv.pt y, 4 * f.ulp y + 2 * u + f.tau)
    | "hardswish" =>
      let y := a * min 6 (max 0 (a + 3)) / 6
      pure (Iv.pt y, 4 * f.ulp (ab y) + 2 * u * ab a + f.tau)
    | "softsign" =>
      let y := a / (1 + ab a)
      pure (Iv.pt y, 16 * f.ulp (ab y) + 64 * u32_ * ab y + 8 * u32_ * ab a + f.tau)
    | "sin" =>
      let I ← extOpt "sin" (trigReduced true a)
      pure (I, 16 * f.ulp I.mag + 2 * u + f.tau)
    | "cos" =>
      let I ← extOpt "cos" (trigReduced false a)
      pure (I, 16 * f.ulp I.mag + 2 * u + f.tau)
    | "sinh" =>
      if ab a > 95 then throw "sinh argument beyond 95"
      let I ← extOpt "sinh" (sinhIv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "cosh" =>
      if ab a > 95 then throw "cosh argument beyond 95"
      let I ← extOpt "cosh" (coshIv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "tanh" =>
      let I ← extOpt "tanh" (tanhIv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "tanhshrink" =>
      let T ← extOpt "tanh" (tanhIv a)
      let I := (Iv.pt a).sub T
      pure (I, 16 * f.ulp I.mag + 64 * u * I.mag + 8 * u * ab a + f.tau)
    | "sigmoid" | "expit" =>
      let I ← extOpt "sigmoid" (sigmoidIv a)
      pure (I, 16 * f.ulp I.mag + 4 * u + 64 * u32_ * I.mag + f.tau)
    | "silu" =>
      let S ← extOpt "sigmoid" (sigmoidIv a)
      let I := S.cmul a
      pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
    | "softplus" =>
      let I ← if lib == "torch" ∧ a > 20 then pure (Iv.pt a) else extOpt "softplus" (softplusIv a)
      pure (I, 32 * f.ulp I.mag + 8 * u + f.tau)
    | "log_sigmoid" =>
      let S ← extOpt "softplus" (softplusIv (-a))
      let I := S.neg
      pure (I, 32 * f.ulp I.mag + 8 * u + 64 * u32_ * I.mag + 8 * u32_ * ab a + f.tau)
    | "mish" =>
      if ab a > 40 then
        let I := if a > 40 then Iv.pt a else Iv.pt 0
        pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
      else
        let sp ← extOpt "softplus" (softplusIv a)
        let tLo ← extOpt "tanh" (tanhIv sp.lo)
        let tHi ← extOpt "tanh" (tanhIv sp.hi)
        let T : Iv := ⟨tLo.lo, tHi.hi⟩
        let I := T.cmul a
        pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
    | "elu" | "celu" =>
      let I ← extOpt "elu" (eluIv 1 a)
      pure (I, 32 * f.ulp I.mag + 4 * u + f.tau)
    | "selu" =>
      let E ← extOpt "selu" (eluIv (seluAlpha lib) a)
      let I := E.cmul (seluScale lib)
      pure (I, 32 * f.ulp I.mag + 8 * u + f.tau)
    | "gelu_tanh" =>
      if ab a > 20 then
        let I := if a > 20 then Iv.pt a else Iv.pt 0
        pure (I, 32 * f.ulp I.mag + 8 * u * ab a + f.tau)
      else
        let c2pi ← extOpt "2/pi" (ivDiv (Iv.pt 2) piIv)
        let s1 ← extOpt "sqrt" (sqrtEncl prec c2pi.lo)
        let s2 ← extOpt "sqrt" (sqrtEncl prec c2pi.hi)
        let sq : Iv := ⟨s1.lo, s2.hi⟩
        let poly := a + (44715 / 1000000) * (a * a * a)
        let z := sq.cmul poly
        let tLo ← extOpt "tanh" (tanhIv z.lo)
        let tHi ← extOpt "tanh" (tanhIv z.hi)
        let T : Iv := ⟨tLo.lo, tHi.hi⟩
        let I := (T.plus (Iv.pt 1)).cmul (a / 2)
        -- derivative bound: |x gelu'(x)| ≤ |x| * (1 + |x|)
        pure (I, 32 * f.ulp I.mag + 4 * u * ab a * (1 + ab a) + 8 * u * ab a + f.tau)
    | "log1p" =>
      let I ← extOpt "log1p" (log1pIv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "log2" =>
      let I ← extOpt "log2" (log2Iv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "log10" =>
      let I ← extOpt "log10" (log10Iv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "exp2" =>
      let I ← extOpt "exp2" (exp2Iv a)
      pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 4 * u32_ * ab a * I.mag + f.tau)
    | "arctan" =>
      let I ← extOpt "arctan" (atanIv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "arcsin" =>
      if ab a ≥ 1 then throw "arcsin near boundary |x| >= 1"
      let I ← extOpt "arcsin" (asinIv a)
      let den ← extOpt "sqrt" (sqrtEncl prec (1 - a * a))
      if den.lo ≤ 0 then throw "arcsin near singularity"
      let cond := ab a / den.lo
      pure (I, 16 * f.ulp I.mag + 2 * u * cond + f.tau)
    | "arccos" =>
      if ab a ≥ 1 then throw "arccos near boundary |x| >= 1"
      let I ← extOpt "arccos" (acosIv a)
      let den ← extOpt "sqrt" (sqrtEncl prec (1 - a * a))
      if den.lo ≤ 0 then throw "arccos near singularity"
      let cond := ab a / den.lo
      pure (I, 16 * f.ulp I.mag + 2 * u * cond + 2 * u + f.tau)
    | "arcsinh" =>
      let I ← extOpt "arcsinh" (asinhIv a)
      pure (I, 16 * f.ulp I.mag + f.tau)
    | "arccosh" =>
      if a ≤ 1 then throw "arccosh at x <= 1"
      let I ← extOpt "arccosh" (acoshIv a)
      let den ← extOpt "sqrt" (sqrtEncl prec (a * a - 1))
      if den.lo ≤ 0 then throw "arccosh near singularity"
      let cond := a / den.lo
      pure (I, 16 * f.ulp I.mag + 2 * u * cond + f.tau)
    | "arctanh" =>
      if ab a ≥ 1 then throw "arctanh at |x| >= 1"
      let I ← extOpt "arctanh" (atanhIv a)
      let cond := ab a / (1 - a * a)
      pure (I, 16 * f.ulp I.mag + 2 * u * cond + f.tau)
    | "rad2deg" =>
      let I ← extOpt "rad2deg" (ivDiv (Iv.pt (180 * a)) piIv)
      pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + f.tau)
    | "logit" =>
      let x1 ← if r.has "eps" then do
          let ep ← r.num "eps"
          if ep < 0 ∨ ep > 1 / 2 then throw "bad logit eps"
          pure (min (1 - ep) (max ep a))
        else pure a
      if x1 ≤ 0 ∨ x1 ≥ 1 then throw "logit outside (0, 1)"
      let I ← extOpt "logit" (logIv (x1 / (1 - x1)))
      let cond := ab x1 / (x1 * (1 - x1))
      pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 2 * pow2 (-18) * cond + f.tau)
    | "entr" =>
      if a < 0 then throw "entr(x < 0)"
      else if a = 0 then pure (Iv.pt 0, f.tau)
      else
        let lg ← extOpt "log" (logIv a)
        let I := (lg.cmul a).neg
        let cond := ab a * (1 + lg.mag)
        pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 2 * pow2 (-18) * cond + f.tau)
    | "sinc" =>
      if a = 0 then pure (Iv.pt 1, 16 * f.ulp 1 + f.tau)
      else if ab a > 10 ^ 6 then throw "sinc argument too large"
      else
        let px := piIv.cmul a
        let s ← extOpt "sin" (trigAt true px.lo px.hi)
        let I ← extOpt "sinc" (ivDiv s px)
        let cond := 1 + I.mag
        pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 2 * pow2 (-18) * cond + f.tau)
    | _ => throw s!"extended unary op {op} not modelled"
  let res ← vs.mapM (fun v => evalOne v[0]!)
  extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)

/-! ## Binary & ternary float ops (`ops_elem.py`, `ops_torch_extra.py`, `ops_cov_torch.py`) -/

def kBinaryExt (r : Req) (op : String) : M Outcome := do
  let dt ← r.str "dt"
  match op with
  | "copysign" =>
    let f ← match fmtOf dt with | some f => pure f | none => throw "not a float type"
    let x ← r.num "x"
    let ybits ← parseHex (← r.str "y")
    let neg := ybits >>> 63 == 1
    extJudgeExact r (some f) ((extVariants f #[x]).map fun v => FV.num (if neg then -ab v[0]! else ab v[0]!)) "copysign(x, y)"
  | "fmax" | "fmin" =>
    let f ← match fmtOf dt with | some f => pure f | none => throw "not a float type"
    let xv ← r.fv "x"
    let yv ← r.fv "y"
    match xv, yv with
    | .nan, .num b => extJudgeExact r (some f) ((extVariants f #[b]).map fun v => FV.num v[0]!) op
    | .num a, .nan => extJudgeExact r (some f) ((extVariants f #[a]).map fun v => FV.num v[0]!) op
    | .num a, .num b =>
      let fn (u v : Rat) : Rat := if op == "fmax" then max u v else min u v
      extJudgeExact r (some f) ((extVariants f #[a, b]).map fun v => FV.num (fn v[0]! v[1]!)) op
    | _, _ => throw "non-finite fmax/fmin"
  | "heaviside" =>
    let f ← match fmtOf dt with | some f => pure f | none => throw "not a float type"
    let x ← r.num "x"
    let y ← r.num "y"
    let fn (a b : Rat) : Rat := if a < 0 then 0 else if a = 0 then b else 1
    extJudgeExact r (some f) ((extVariants f #[x, y]).map fun v => FV.num (fn v[0]! v[1]!)) "heaviside(x, y)"
  | "isclose" =>
    let f ← match fmtOf dt with | some f => pure f | none => throw "not a float type"
    let xv ← r.fv "x"
    let yv ← r.fv "y"
    match xv, yv with
    | .nan, .nan => extJudgeBool r [1] "isclose(NaN, NaN)"
    | .num a, .num b =>
      let rtol : Rat := 1 / 1000
      let atol : Rat := 1 / 100000
      let check (u v : Rat) : Option Int :=
        let diff := ab (u - v)
        let lim := atol + rtol * ab v
        -- stay away from the boundary by 16 ulps to avoid float32 rounding ambiguity
        let margin := 16 * (f.ulp (max (ab u) (ab v)) + f.tau)
        if diff + margin < lim then some 1
        else if lim + margin < diff then some 0
        else none
      let vs := extVariants f #[a, b]
      let cs ← vs.mapM fun v => match check v[0]! v[1]! with | some c => pure c | none => throw "isclose near threshold"
      extJudgeBool r cs "isclose(x, y)"
    | _, _ => throw "non-finite isclose"
  | "true_divide_int" =>
    let f ← match fmtOf (r.kv.getD "odt" "float32") with | some f => pure f | none => throw "not a float odt"
    let a ← r.int "x"
    let b ← r.int "y"
    if b = 0 then throw "division by zero"
    let q : Rat := (a : Rat) / (b : Rat)
    let m ← extNumModel f [Iv.pt q] (16 * f.ulp (ab q) + 64 * pow2 (-24) * ab q + f.tau)
    let ref ← if r.has "ref" then some <$> r.fv "ref" else pure none
    if ¬ refOk m ref then throw "the fuzzer's float64 reference is farther than B/16 from the exact value"
    return judge m (← r.fv "gpu")
  | _ =>
    viaModel r fun f => do
      let u := f.u
      let u32_ : Rat := pow2 (-24)
      match op with
      | "floor_divide" =>
        let x ← r.num "x"
        let y ← r.num "y"
        if y = 0 then throw "division by zero"
        let vs := extVariants f #[x, y]
        let encl ← vs.mapM fun v => do
          if v[1]! = 0 then throw "flushed divisor is zero"
          pure (Iv.pt (((v[0]! / v[1]!).floor : Int) : Rat))
        let mag := encl.foldl (fun m I => max m I.mag) 0
        extNumModel f encl (1 + 2 * f.ulp mag + f.tau)
      | "fmod" =>
        let x ← r.num "x"
        let y ← r.num "y"
        if y = 0 then throw "division by zero"
        let vs := extVariants f #[x, y]
        let encl ← vs.mapM fun v => do
          if v[1]! = (0 : Rat) then throw "flushed divisor is zero"
          let q := truncRat (v[0]! / v[1]!)
          pure (Iv.pt (v[0]! - v[1]! * (q : Rat)))
        let mag := encl.foldl (fun m I => max m I.mag) 0
        let ymag := vs.foldl (fun m v => max m (ab v[1]!)) 0
        extNumModel f encl (2 * f.ulp ymag + 2 * f.ulp mag + f.tau)
      | "hypot" =>
        let x ← r.num "x"
        let y ← r.num "y"
        let vs := extVariants f #[x, y]
        let encl ← vs.mapM fun v => extOpt "hypot" (sqrtEncl prec (v[0]! * v[0]! + v[1]! * v[1]!))
        let mag := encl.foldl (fun m I => max m I.mag) 0
        extNumModel f encl (8 * f.ulp mag + f.tau)
      | "arctan2" | "atan2" =>
        let yBits ← parseHex (← r.str "x")
        let yNeg := yBits >>> 63 == 1
        let y ← r.num "x"
        let x ← r.num "y"
        if f.ftz && f.sub y && decide (x < 0) then
          throw "atan2 of subnormal on negative x-axis (FTZ sign-dependent)"
        let vs := extVariants f #[y, x]
        let encl ← vs.mapM fun v => extOpt "atan2" (atan2IvSigned v[0]! v[1]! yNeg)
        let mag := encl.foldl (fun m I => max m I.mag) 0
        extNumModel f encl (16 * f.ulp mag + 64 * u32_ * mag + f.tau)
      | "power" | "float_power" =>
        let x ← r.num "x"
        let y ← r.num "y"
        let vs := extVariants f #[x, y]
        let res ← vs.mapM fun v => do
          let a := v[0]!; let b := v[1]!
          let I ← extOpt "pow" (powIv a b)
          let la ← if a > 0 then (match logIv a with | some L => pure L.mag | none => pure 0) else pure 0
          let c := ab b * (1 + la)
          pure (I, (16 + 2 * c) * f.ulp I.mag + 64 * u32_ * I.mag + 2 * pow2 (-18) * c * I.mag + f.tau)
        extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
      | "lerp" =>
        let a ← r.num "x"
        let b ← r.num "y"
        let w ← r.num "w"
        if ab (b - a) * max 1 (ab w) ≥ f.mx / 4 then throw "lerp intermediate may overflow"
        let vs := extVariants f #[a, b, w]
        let encl := vs.map fun v => Iv.pt (v[0]! + v[2]! * (v[1]! - v[0]!))
        let mag := encl.foldl (fun m I => max m I.mag) 0
        extNumModel f encl (8 * f.ulp mag + 4 * u * (ab a + ab b) + f.tau)
      | "addcmul" =>
        let x ← r.num "x"
        let t1 ← r.num "t1"
        let t2 ← r.num "t2"
        let val ← r.num "val"
        let vs := extVariants f #[x, t1, t2, val]
        for v in vs do
          let t1' := v[1]!; let t2' := v[2]!; let val' := v[3]!
          let p12 := ab (t1' * t2')
          let pv1 := ab (val' * t1')
          let pv2 := ab (val' * t2')
          let pAll := ab val' * p12
          if f.mx / 4 < pAll ∨ f.mx / 4 < p12 ∨ f.mx / 4 < pv1 ∨ f.mx / 4 < pv2 then
            throw "addcmul intermediate may overflow"
          if (0 < p12 ∧ (p12 < 4 * f.tau ∨ (p12 < 4 * f.mn ∧ 1 < ab val'))) ∨
             (0 < pv1 ∧ (pv1 < 4 * f.tau ∨ (pv1 < 4 * f.mn ∧ 1 < ab t2'))) ∨
             (0 < pv2 ∧ (pv2 < 4 * f.tau ∨ (pv2 < 4 * f.mn ∧ 1 < ab t1'))) then
            throw "addcmul intermediate may underflow"
        let encl := vs.map fun v => Iv.pt (v[0]! + v[3]! * v[1]! * v[2]!)
        let mag := encl.foldl (fun m I => max m I.mag) 0
        let prodMag := ab val * ab t1 * ab t2
        extNumModel f encl (8 * f.ulp mag + 8 * u * (ab x + prodMag) + f.tau)
      | "addcdiv" =>
        let x ← r.num "x"
        let t1 ← r.num "t1"
        let t2 ← r.num "t2"
        let val ← r.num "val"
        if t2 = 0 then throw "division by zero"
        let vs := extVariants f #[x, t1, t2, val]
        let encl ← vs.mapM fun v => do
          let t1' := v[1]!; let t2' := v[2]!; let val' := v[3]!
          if t2' = (0 : Rat) then throw "flushed divisor is zero"
          let at2 := ab t2'
          let pv1 := ab (val' * t1')
          let q12 := ab t1' / at2
          let qv2 := ab val' / at2
          let qAll := pv1 / at2
          if f.mx / 4 < qAll ∨ f.mx / 4 < pv1 ∨ f.mx / 4 < q12 ∨ f.mx / 4 < qv2 ∨ f.mx / 4 < 1 / at2 then
            throw "addcdiv intermediate may overflow"
          if (0 < pv1 ∧ (pv1 < 4 * f.tau ∨ (pv1 < 4 * f.mn ∧ at2 < 1))) ∨
             (0 < q12 ∧ (q12 < 4 * f.tau ∨ (q12 < 4 * f.mn ∧ 1 < ab val'))) ∨
             (0 < qv2 ∧ (qv2 < 4 * f.tau ∨ (qv2 < 4 * f.mn ∧ 1 < ab t1'))) then
            throw "addcdiv intermediate may underflow"
          pure (Iv.pt (v[0]! + val' * t1' / t2'))
        let mag := encl.foldl (fun m I => max m I.mag) 0
        let qMag := ab val * ab t1 / ab t2
        extNumModel f encl (16 * f.ulp mag + 16 * u * (ab x + qMag) + f.tau)
      | "ldexp" =>
        let x ← r.num "x"
        let y ← r.int "y"
        if y < -200 ∨ y > 200 then throw "ldexp exponent out of range"
        let vs := extVariants f #[x]
        let encl := vs.map fun v => Iv.pt (v[0]! * pow2 y)
        let mag := encl.foldl (fun m I => max m I.mag) 0
        extNumModel f encl (16 * f.ulp mag + 64 * u32_ * mag + f.tau)
      | "xlogy" =>
        let x ← r.num "x"
        let y ← r.num "y"
        let vs := extVariants f #[x, y]
        let res ← vs.mapM fun v => do
          let a := v[0]!; let b := v[1]!
          if a = 0 then pure (Iv.pt 0, f.tau)
          else
            let lg ← extOpt "log" (logIv b)
            let I := lg.cmul a
            let cond := ab a * (1 + lg.mag)
            pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 2 * pow2 (-18) * cond + f.tau)
        extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
      | "xlog1py" =>
        let x ← r.num "x"
        let y ← r.num "y"
        let vs := extVariants f #[x, y]
        let res ← vs.mapM fun v => do
          let a := v[0]!; let b := v[1]!
          if a = 0 then pure (Iv.pt 0, f.tau)
          else
            let lg ← extOpt "log1p" (log1pIv b)
            let I := lg.cmul a
            let cond := ab a * (lg.mag + ab b / ab (1 + b))
            pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 2 * pow2 (-18) * cond + f.tau)
        extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
      | "glu" =>
        let a ← r.num "x"
        let b ← r.num "y"
        let vs := extVariants f #[a, b]
        let res ← vs.mapM fun v => do
          let S ← extOpt "sigmoid" (sigmoidIv v[1]!)
          let I := S.cmul v[0]!
          pure (I, 16 * f.ulp I.mag + 64 * u32_ * I.mag + 8 * u32_ * ab v[0]! * (1 + ab v[1]!) + f.tau)
        extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
      | _ => throw s!"binary op {op} not modelled"

/-! ## Mixed-dtype promotion ops (`ops_promote.py`) -/

def kPromote (r : Req) (op : String) : M Outcome := do
  let dt ← r.str "dt"
  match intBits dt with
  | some (bits, signed) =>
    if dt == "bool" then
      let res : Int ← match op with
        | "promote_add" | "promote_maximum" =>
          let a ← r.int "x"; let b ← r.int "y"
          pure (if a ≠ 0 || b ≠ 0 then 1 else 0)
        | "promote_mul" | "promote_minimum" =>
          let a ← r.int "x"; let b ← r.int "y"
          pure (if a ≠ 0 && b ≠ 0 then 1 else 0)
        | "promote_where" =>
          let c ← r.int "c"; let a ← r.int "x"; let b ← r.int "y"
          pure (if c ≠ 0 then (if a ≠ 0 then 1 else 0) else (if b ≠ 0 then 1 else 0))
        | _ => throw s!"promote bool op {op} not modelled"
      extJudgeBool r [res] op
    else
      let e : Int ← match op with
        | "promote_add" => pure (wrap bits signed ((← r.int "x") + (← r.int "y")))
        | "promote_sub" => pure (wrap bits signed ((← r.int "x") - (← r.int "y")))
        | "promote_mul" => pure (wrap bits signed ((← r.int "x") * (← r.int "y")))
        | "promote_maximum" => pure (wrap bits signed (max (← r.int "x") (← r.int "y")))
        | "promote_minimum" => pure (wrap bits signed (min (← r.int "x") (← r.int "y")))
        | "promote_where" =>
          let c ← r.int "c"; let a ← r.int "x"; let b ← r.int "y"
          pure (wrap bits signed (if c ≠ 0 then a else b))
        | _ => throw s!"promote int op {op} not modelled"
      if r.has "ref" then
        unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact value"
      let g ← r.int "gpu"
      let o : Outcome := { verdict := .within, why := s!"the GPU value is exact {op}", lo := e, hi := e }
      return if g = e then o else { o with verdict := .confirmed, why := s!"the GPU value {g} ≠ exact {op} ({e})" }
  | none =>
    viaModel r fun f => do
      let a ← r.num "x"
      let b ← r.num "y"
      let c : Int ← if op == "promote_where" then r.int "c" else pure 0
      let vs := extVariants f #[a, b]
      let encl := vs.map fun v =>
        let r_ : Rat := match op with
          | "promote_add" => v[0]! + v[1]!
          | "promote_sub" => v[0]! - v[1]!
          | "promote_mul" => v[0]! * v[1]!
          | "promote_maximum" => max v[0]! v[1]!
          | "promote_minimum" => min v[0]! v[1]!
          | "promote_where" => if c ≠ 0 then v[0]! else v[1]!
          | _ => 0
        Iv.pt r_
      let mag := encl.foldl (fun m I => max m I.mag) 0
      let B := 2 * f.ulp mag + f.tau
      if f.mx < mag + B then throw "the result may overflow"
      -- ops_mlx_extra rounds kron/outer references to c.dtype (up to 0.5 ulp from exact)
      pure ⟨encl, B, true, f.mx, max (B / 16) (f.ulp mag + f.tau)⟩

/-! ## Reductions (`prod`, `cumprod`, `var`, `std`, `norm`), compiled graphs (`cg_*`), shape/cast/quant -/

def kProd (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  match intBits dt with
  | some (bits, signed) =>
    let xs ← r.ints "x"
    let e := wrap bits signed (xs.foldl (· * ·) 1)
    if r.has "ref" then
      unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact value"
    let g ← r.int "gpu"
    let o : Outcome := { verdict := .within, why := "the GPU value is the exact integer product", lo := e, hi := e }
    return if g = e then o else { o with verdict := .confirmed, why := s!"the GPU value {g} ≠ product {e}" }
  | none =>
    viaModel r fun f => do
      let xs ← r.nums "x"
      if xs.size > 4096 then throw "product too long"
      -- Guard intermediate overflow / underflow in any association order (`_prod_loose`)
      let mut hiMag : Rat := 1
      let mut loMag : Rat := 1
      for x in xs do
        let ax := ab x
        if ax > 1 then hiMag := hiMag * ax
        else if ax > 0 then loMag := loMag * ax
        if hiMag > f.mx / 2 ∨ loMag < f.mn * 2 then throw "partial product may overflow or underflow"
      let rel := max (((2 * xs.size + 4 : Nat) : Rat) * f.u) (powUp (1 + f.u) xs.size - 1)
      if hiMag * (1 + rel) > f.mx ∨ loMag < f.mn * (1 + rel) then
        throw "partial product may overflow or underflow"
      let vs := extVariants f xs
      let encl := vs.map fun v => Iv.pt (v.foldl (· * ·) 1)
      let mag := encl.foldl (fun m I => max m I.mag) 0
      let B := rel * mag + 2 * f.ulp mag + f.tau
      extNumModel f encl B

def kVarStd (r : Req) (isStd : Bool) : M Outcome :=
  viaModel r fun f => do
    let xs ← r.nums "x"
    let ddof ← r.int "ddof"
    let n := xs.size
    if n = 0 ∨ (n : Int) ≤ ddof then throw "var/std invalid ddof"
    let N : Rat := ((n : Int) - ddof : Int)
    let u := f.u
    let mx := xs.foldl (fun m x => max m (ab x)) 0
    if Bounds.varOvf n u mx ≥ f.mx then throw "var/std partial sum may overflow"
    let A0 := asum xs
    if f.mx ≤ (1 + ((n : Rat) - 1) * u) * A0 then throw "sum may overflow"
    let vs := extVariants f xs
    let res ← vs.mapM fun v => do
      let mean := rsum v / (n : Rat)
      let s2 := v.foldl (fun s x => s + (x - mean) * (x - mean)) 0
      let vr := s2 / N
      let A := asum v
      let mxi := v.foldl (fun m x => max m (ab x)) 0
      let kappa ← if s2 > 0 then extSqrtHi (1 + (n : Rat) * mean * mean / s2) else pure 1
      let bv := max (Bounds.varBound n u A s2 N vr) (Bounds.varUpdating n u kappa s2 mxi N)
      let flSq := (n : Rat) * f.tau / N
      if isStd then
        let sd ← extOpt "sqrt" (sqrtEncl prec vr)
        let sMin ← extSqrtHi (f.mn + flSq)
        let sb ← extSqrtHi bv
        let bb := if sd.lo > 0 then min (bv / sd.lo) sb else sb
        pure (sd, bb + 4 * f.ulp sd.mag + sMin + f.tau)
      else
        pure (Iv.pt vr, bv + flSq + 4 * f.ulp vr + f.tau)
    extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)

def kNorm (r : Req) : M Outcome :=
  viaModel r fun f => do
    let xs ← r.nums "x"
    let ord ← r.str "ord"
    let n := xs.size
    if n = 0 then throw "empty norm"
    let u := f.u
    let vs := extVariants f xs
    match ord with
    | "inf" =>
      let encl := vs.map fun v => Iv.pt (v.foldl (fun m x => max m (ab x)) 0)
      extNumModel f encl f.tau
    | "1" =>
      let res ← vs.mapM fun v => do
        let A := asum v
        if f.mx ≤ (1 + ((n : Rat) - 1) * u) * A then throw "L1 norm may overflow"
        let fl := flushB f (v.map ab) (v.map fun x => [x]) false
        pure (Iv.pt A, sumB n u A + fl + f.tau)
      extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
    | "2" =>
      let res ← vs.mapM fun v => do
        let s2 := v.foldl (fun s x => s + x * x) 0
        if f.mx ≤ (1 + ((n : Rat) - 1) * u) * (1 + u) * s2 then throw "L2 norm sum of squares may overflow"
        let nm ← extOpt "sqrt" (sqrtEncl prec s2)
        let w := (1 + u) ^ 3 - 1
        let c := ((n : Rat) - 1) * u * (1 + w) + w
        let t := if c ≤ 1 then c / (2 - c) else c
        let sMin ← extSqrtHi ((n : Rat) * f.mn)
        pure (nm, t * nm.hi + 8 * f.ulp nm.mag + sMin + f.tau)
      extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
    | _ => throw s!"norm ord {ord} not modelled"

def kCompiled (r : Req) (op : String) : M Outcome :=
  viaModel r fun f => do
    let a ← r.num "a"
    let b ← r.num "b"
    let c ← r.num "c"
    let u := f.u
    let lim := f.mx / 2
    let vs := extVariants f #[a, b, c]
    let evalOne (a b c : Rat) : M (Rat × Rat) := match op with
      | "cg_fma_where" => do
        let p := a * b
        let arm1 := p - c
        let arm2 := max a c + ab b
        if lim < ab p ∨ lim < ab arm1 ∨ lim < ab arm2 then
          throw "compiled intermediate may overflow"
        let y := if a > b then arm1 else arm2
        pure (y, 3 * (ab p + ab c + ab a + ab b))
      | "cg_poly" => do
        let a2 := a * a
        let s := a2 + b
        let p := s * c
        if lim < a2 ∨ lim < ab s ∨ lim < ab p then
          throw "compiled intermediate may overflow"
        let y := p - a
        pure (y, 4 * ((a2 + ab b) * ab c + ab a))
      | "cg_minmax" => do
        let mn := min (max a b) c
        let t := mn * 2
        if lim < ab t then throw "compiled intermediate may overflow"
        pure (t + b, 2 * (ab t + ab b))
      | "cg_cast" => do
        let p := a * b
        if lim < ab p then throw "compiled intermediate may overflow"
        pure (p + c, 2 * (ab p + ab c))
      | "cg_square_div" => do
        let d := ab c + 1
        let df := a - b
        let sq := df * df
        if lim < d ∨ lim < ab df ∨ lim < sq then
          throw "compiled intermediate may overflow"
        pure (sq / d, 6 * (ab a + ab b) * (ab a + ab b) / d)
      | _ => throw s!"compiled op {op} not modelled"
    let res ← vs.mapM fun v => evalOne v[0]! v[1]! v[2]!
    let encl := res.map fun p => Iv.pt p.1
    let B := res.foldl (fun m p => max m (4 * u * p.2 + 4 * f.ulp (ab p.1) + f.tau)) 0
    extNumModel f encl B

def kKronOuter (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  match intBits dt with
  | some (bits, signed) =>
    let a ← r.int "x"
    let b ← r.int "y"
    let e := wrap bits signed (a * b)
    if r.has "ref" then
      unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact value"
    let g ← r.int "gpu"
    let o : Outcome := { verdict := .within, why := "the GPU value is exact x * y", lo := e, hi := e }
    return if g = e then o else { o with verdict := .confirmed, why := s!"the GPU value {g} ≠ {e}" }
  | none =>
    viaModel r fun f => do
      let a ← r.num "x"
      let b ← r.num "y"
      let vs := extVariants f #[a, b]
      let encl := vs.map fun v => Iv.pt (v[0]! * v[1]!)
      let mag := encl.foldl (fun m I => max m I.mag) 0
      let B := 2 * f.ulp mag + f.tau
      if f.mx < mag + B then throw "the result may overflow"
      -- ops_mlx_extra rounds kron/outer references to c.dtype (up to 0.5 ulp from exact)
      pure ⟨encl, B, true, f.mx, max (B / 16) (f.ulp mag + f.tau)⟩

def kAvgPool (r : Req) : M Outcome :=
  viaModel r fun f => do
    let xs ← r.nums "x"
    let denom ← r.num "denom"
    if denom ≤ 0 then throw "non-positive avg_pool divisor"
    let n := xs.size
    let u := f.u
    let A := asum xs
    if f.mx ≤ (1 + ((n : Rat) - 1) * u) * A then throw "avg_pool sum may overflow"
    let s := rsum xs
    let q := s / denom
    let fl := flushB f xs (xs.map fun x => [x]) false
    -- Match ops_torch_extra avg_pool linear bound + MPSGraph 1e-30 noise floor
    let mx := xs.foldl (fun m x => max m (ab x)) 0
    let noise := (1 + mx) / 10 ^ 30
    let B := ((n + 4 : Nat) : Rat) * u * A / denom + max fl (fl / denom) + 4 * f.ulp (ab q) + noise + f.tau
    extNumModel f [Iv.pt q] B

def kAstype (r : Req) : M Outcome := do
  let src ← r.str "dt"
  let dst ← r.str "odt"
  match intBits src, intBits dst with
  | some _, some (dbits, dsigned) =>
    let a ← r.int "x"
    let e := if dst == "bool" then (if a ≠ 0 then 1 else 0) else wrap dbits dsigned a
    if r.has "ref" then
      unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact value"
    let g ← r.int "gpu"
    let o : Outcome := { verdict := .within, why := "exact integer cast", lo := e, hi := e }
    return if g = e then o else { o with verdict := .confirmed, why := s!"cast {g} ≠ {e}" }
  | some _, none =>
    let f ← match fmtOf dst with | some f => pure f | none => throw "unknown float odt"
    let a ← r.int "x"
    let q : Rat := (a : Rat)
    -- Double-rounding allowance (<= 1 ulp, ops_mlx_extra2.cast)
    let B := 2 * f.ulp (ab q) + f.tau
    let m ← extNumModel f [Iv.pt q] B
    let m := { m with refTol := max (B / 16) (f.ulp (ab q) + f.tau) }
    let ref ← if r.has "ref" then some <$> r.fv "ref" else pure none
    if ¬ refOk m ref then throw "the fuzzer's float64 reference is farther than B/16 from the exact value"
    return judge m (← r.fv "gpu")
  | none, some (dbits, dsigned) =>
    let f ← match fmtOf src with | some f => pure f | none => throw "unknown float dt"
    let x ← r.num "x"
    let fn (a : Rat) : Int :=
      if dst == "bool" then (if a ≠ 0 then 1 else 0) else truncRat a
    let vs := extVariants f #[x]
    let lo : Int := if dsigned then -(2 ^ (dbits - 1)) else 0
    let hi : Int := if dsigned then 2 ^ (dbits - 1) - 1 else 2 ^ dbits - 1
    let es ← vs.mapM fun v => do
      let t := fn v[0]!
      if dst ≠ "bool" ∧ (t < lo ∨ t > hi) then throw "float-to-int out of range"
      pure t
    if r.has "ref" then
      unless es.contains (← r.int "ref") do throw "the fuzzer's reference differs from the exact value"
    let g ← r.int "gpu"
    let o : Outcome := { verdict := .within, why := "exact float-to-int cast", lo := es.headD 0, hi := es.headD 0 }
    return if es.contains g then o else { o with verdict := .confirmed, why := s!"cast {g} ≠ {es.headD 0}" }
  | none, none =>
    let sf ← match fmtOf src with | some f => pure f | none => throw "unknown float dt"
    let df ← match fmtOf dst with | some f => pure f | none => throw "unknown float odt"
    let x ← r.num "x"
    let vs := extVariants sf #[x]
    let encl := vs.map fun v => Iv.pt v[0]!
    let mag := encl.foldl (fun m I => max m I.mag) 0
    let B := df.ulp mag + df.tau
    let m ← extNumModel df encl B
    let m := { m with refTol := max (B / 16) (df.ulp mag + df.tau) }
    let ref ← if r.has "ref" then some <$> r.fv "ref" else pure none
    if ¬ refOk m ref then throw "the fuzzer's float64 reference is farther than B/16 from the exact value"
    return judge m (← r.fv "gpu")

/-! ## Complex ops (`c_*`, `cu_*`, `polar`, `complex_abs`) -/

private def cIvMul (z w : Iv × Iv) : Iv × Iv :=
  ((ivMul z.1 w.1).sub (ivMul z.2 w.2), (ivMul z.1 w.2).plus (ivMul z.2 w.1))
private def cIvDiv (z w : Iv × Iv) : Option (Iv × Iv) := do
  let den := (ivMul w.1 w.1).plus (ivMul w.2 w.2)
  if den.lo ≤ 0 then none
  let nr := (ivMul z.1 w.1).plus (ivMul z.2 w.2)
  let ni := (ivMul z.2 w.1).sub (ivMul z.1 w.2)
  return (← ivDiv nr den, ← ivDiv ni den)

private def cIvSqrt (a b : Rat) : Option (Iv × Iv) := do
  if a = 0 ∧ b = 0 then return (Iv.pt 0, Iv.pt 0)
  let m ← sqrtEncl prec (a * a + b * b)
  let s1 ← sqrtEncl prec (max 0 ((m.lo + ab a) / 2))
  let s2 ← sqrtEncl prec ((m.hi + ab a) / 2)
  let L : Iv := ⟨s1.lo, s2.hi⟩
  if L.lo ≤ 0 then none
  let S : Iv := ⟨ab b / (2 * L.hi), ab b / (2 * L.lo)⟩
  if 0 ≤ a then return (L, if 0 ≤ b then S else S.neg)
  if b = 0 then none -- branch cut ±i
  return (S, if 0 < b then L else L.neg)

private def cIvExp (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let ea ← expFast prec a
  let cb ← trigReduced false b
  let sb ← trigReduced true b
  return (ivMul ea cb, ivMul ea sb)

private def cIvSin (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let sa ← trigReduced true a; let ca ← trigReduced false a
  let sb ← sinhIv b; let cb ← coshIv b
  return (ivMul sa cb, ivMul ca sb)

private def cIvCos (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let sa ← trigReduced true a; let ca ← trigReduced false a
  let sb ← sinhIv b; let cb ← coshIv b
  return (ivMul ca cb, (ivMul sa sb).neg)

private def cIvSinh (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let sa ← sinhIv a; let ca ← coshIv a
  let sb ← trigReduced true b; let cb ← trigReduced false b
  return (ivMul sa cb, ivMul ca sb)

private def cIvCosh (a b : Rat) : Option (Iv × Iv) := do
  if ab a > 80 ∨ ab b > 80 then none
  let sa ← sinhIv a; let ca ← coshIv a
  let sb ← trigReduced true b; let cb ← trigReduced false b
  return (ivMul ca cb, ivMul sa sb)

private def cIvLog (a b : Rat) : Option (Iv × Iv) := do
  if b = 0 ∧ a ≤ 0 then none -- branch cut or 0
  let r2 := a * a + b * b
  if r2 ≤ 0 then none
  let lr ← logIv r2
  let th ← atan2Iv b a
  return (lr.cmul (1 / 2), th)

/-- MLX `cu_*` and `c_*` complex ops (output is one part `part=0/1`, or real for `c_abs`). -/
def kComplexMlx (r : Req) (op : String) : M Outcome :=
  viaModel r fun f => do
    let u := f.u
    match op with
    | "c_abs" =>
      let a ← r.num "re"; let b ← r.num "im"
      let vs := extVariants f #[a, b]
      let encl ← vs.mapM fun v => extOpt "c_abs" (sqrtEncl prec (v[0]! * v[0]! + v[1]! * v[1]!))
      let mag := encl.foldl (fun m I => max m I.mag) 0
      extNumModel f encl (4 * u * mag + 4 * f.ulp mag + f.tau)
    | "c_multiply" =>
      -- z * conj(z2) = (a*c + b*d) + i*(b*c - a*d)
      let a ← r.num "re"; let b ← r.num "im"; let c ← r.num "re2"; let d ← r.num "im2"
      let part ← r.int "part"
      let vs := extVariants f #[a, b, c, d]
      for v in vs do
        let a' := v[0]!; let b' := v[1]!; let c' := v[2]!; let d' := v[3]!
        if f.mx / 4 < ab (a' * c') + ab (b' * d') ∨ f.mx / 4 < ab (b' * c') + ab (a' * d') then
          throw "c_multiply intermediate may overflow"
      let encl := vs.map fun v => Iv.pt (if part = 0 then v[0]! * v[2]! + v[1]! * v[3]! else v[1]! * v[2]! - v[0]! * v[3]!)
      let az ← extSqrtHi (a * a + b * b)
      let az2 ← extSqrtHi (c * c + d * d)
      let mag := encl.foldl (fun m I => max m I.mag) 0
      extNumModel f encl (4 * u * az * az2 + 4 * f.ulp mag + f.tau)
    | "c_divide" =>
      let a ← r.num "re"; let b ← r.num "im"; let c ← r.num "re2"; let d ← r.num "im2"
      let part ← r.int "part"
      let vs := extVariants f #[a, b, c, d]
      let encl ← vs.mapM fun v => do
        let a' := v[0]!; let b' := v[1]!; let c' := v[2]!; let d' := v[3]!
        let den := c' * c' + d' * d'
        if den < 4 * f.mn ∨ f.mx / 4 < den then
          throw "c_divide denominator may underflow or overflow"
        if f.mx / 4 < ab (a' * c') + ab (b' * d') ∨ f.mx / 4 < ab (b' * c') + ab (a' * d') then
          throw "c_divide numerator may overflow"
        let q ← extOpt "c_div" (cIvDiv (Iv.pt a', Iv.pt b') (Iv.pt c', Iv.pt d'))
        pure (if part = 0 then q.1 else q.2)
      let az ← extSqrtHi (a * a + b * b)
      let az2 ← extSqrtHi (c * c + d * d)
      if az2 < 1 / 10 ^ 20 then throw "c_divide near zero divisor"
      let mag := encl.foldl (fun m I => max m I.mag) 0
      extNumModel f encl (16 * u * az / az2 + 4 * f.ulp mag + f.tau)
    | "c_sum" | "c_cumsum" =>
      let re ← r.nums "re"; let im ← r.nums "im"
      let part ← r.int "part"
      if re.size ≠ im.size ∨ re.isEmpty then throw "bad c_sum lengths"
      let n := re.size
      let res ← (extVariants f (re ++ im)).mapM fun v => do
        let re' := v.extract 0 n
        let im' := v.extract n (2 * n)
        let xs := if part = 0 then re' else im'
        let s := rsum xs
        let mut A : Rat := 0
        for k in [:n] do
          A := A + (← extSqrtHi (re'[k]! * re'[k]! + im'[k]! * im'[k]!))
        if f.mx / 4 < A then throw "c_sum may overflow"
        let fl := flushB f xs (xs.map fun x => [x]) false
        pure (Iv.pt s, ((n + 2 : Nat) : Rat) * u * A + fl + 4 * f.ulp (ab s) + f.tau)
      extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
    | "c_matmul" =>
      -- z @ swapaxes(z2, -1, -2): dot product of rows (re, im) and (re2, im2)
      let re ← r.nums "re"; let im ← r.nums "im"; let re2 ← r.nums "re2"; let im2 ← r.nums "im2"
      let part ← r.int "part"
      let n := re.size
      if im.size ≠ n ∨ re2.size ≠ n ∨ im2.size ≠ n ∨ n = 0 then throw "bad c_matmul lengths"
      let res ← (extVariants f (re ++ im ++ re2 ++ im2)).mapM fun v => do
        let re' := v.extract 0 n
        let im' := v.extract n (2 * n)
        let re2' := v.extract (2 * n) (3 * n)
        let im2' := v.extract (3 * n) (4 * n)
        let mut s : Rat := 0
        let mut A : Rat := 0
        let mut terms : Array Rat := #[]
        let mut fs : Array (List Rat) := #[]
        for k in [:n] do
          let (t1, f1, t2, f2) : Rat × List Rat × Rat × List Rat := if part = 0 then
              (re'[k]! * re2'[k]!, [re'[k]!, re2'[k]!], -(im'[k]! * im2'[k]!), [im'[k]!, im2'[k]!])
            else
              (re'[k]! * im2'[k]!, [re'[k]!, im2'[k]!], im'[k]! * re2'[k]!, [im'[k]!, re2'[k]!])
          s := s + t1 + t2
          terms := (terms.push t1).push t2
          fs := (fs.push f1).push f2
          let az ← extSqrtHi (re'[k]! * re'[k]! + im'[k]! * im'[k]!)
          let az2 ← extSqrtHi (re2'[k]! * re2'[k]! + im2'[k]! * im2'[k]!)
          A := A + az * az2
        if f.mx / 4 < A then throw "c_matmul may overflow"
        let fl := flushB f terms fs true
        pure (Iv.pt s, ((n + 4 : Nat) : Rat) * u * A + fl + 4 * f.ulp (ab s) + f.tau)
      extNumModel f (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
    | _ =>
      -- MLX `cu_*` unary complex ops (part = 0 real, 1 imag)
      let a ← r.num "re"; let b ← r.num "im"; let part ← r.int "part"
      let evalCu (x y : Rat) : M ((Iv × Iv) × Rat) := do
        let zmag ← extSqrtHi (x * x + y * y)
        match op with
        | "cu_exp" =>
          let w ← extOpt "cu_exp" (cIvExp x y)
          let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
          pure (w, zmag * wm)
        | "cu_sin" =>
          let w ← extOpt "cu_sin" (cIvSin x y)
          let dw ← extOpt "cu_cos" (cIvCos x y)
          let dm ← extSqrtHi (dw.1.mag * dw.1.mag + dw.2.mag * dw.2.mag)
          pure (w, zmag * dm)
        | "cu_cos" =>
          let w ← extOpt "cu_cos" (cIvCos x y)
          let dw ← extOpt "cu_sin" (cIvSin x y)
          let dm ← extSqrtHi (dw.1.mag * dw.1.mag + dw.2.mag * dw.2.mag)
          pure (w, zmag * dm)
        | "cu_sinh" =>
          let w ← extOpt "cu_sinh" (cIvSinh x y)
          let dw ← extOpt "cu_cosh" (cIvCosh x y)
          let dm ← extSqrtHi (dw.1.mag * dw.1.mag + dw.2.mag * dw.2.mag)
          pure (w, zmag * dm)
        | "cu_cosh" =>
          let w ← extOpt "cu_cosh" (cIvCosh x y)
          let dw ← extOpt "cu_sinh" (cIvSinh x y)
          let dm ← extSqrtHi (dw.1.mag * dw.1.mag + dw.2.mag * dw.2.mag)
          pure (w, zmag * dm)
        | "cu_tan" =>
          let sn ← extOpt "sin" (cIvSin x y); let cs ← extOpt "cos" (cIvCos x y)
          let w ← extOpt "tan" (cIvDiv sn cs)
          let cs2 := cIvMul cs cs
          let sec2 ← extOpt "sec2" (cIvDiv (Iv.pt 1, Iv.pt 0) cs2)
          let dm ← extSqrtHi (sec2.1.mag * sec2.1.mag + sec2.2.mag * sec2.2.mag)
          pure (w, zmag * dm)
        | "cu_tanh" =>
          let sn ← extOpt "sinh" (cIvSinh x y); let cs ← extOpt "cosh" (cIvCosh x y)
          let w ← extOpt "tanh" (cIvDiv sn cs)
          let cs2 := cIvMul cs cs
          let sech2 ← extOpt "sech2" (cIvDiv (Iv.pt 1, Iv.pt 0) cs2)
          let dm ← extSqrtHi (sech2.1.mag * sech2.1.mag + sech2.2.mag * sech2.2.mag)
          pure (w, zmag * dm)
        | "cu_log" =>
          let w ← extOpt "log" (cIvLog x y)
          pure (w, 1)
        | "cu_log1p" =>
          let w ← extOpt "log1p" (cIvLog (1 + x) y)
          let d ← extSqrtHi ((1 + x) * (1 + x) + y * y)
          if d ≤ 0 then throw "log1p at -1"
          pure (w, zmag / d)
        | "cu_log2" =>
          let w0 ← extOpt "log" (cIvLog x y)
          let l2 ← extOpt "log2" (logIv 2)
          let w := (← extOpt "div" (ivDiv w0.1 l2), ← extOpt "div" (ivDiv w0.2 l2))
          pure (w, 1 / l2.lo)
        | "cu_log10" =>
          let w0 ← extOpt "log" (cIvLog x y)
          let l10 ← extOpt "log10" (logIv 10)
          let w := (← extOpt "div" (ivDiv w0.1 l10), ← extOpt "div" (ivDiv w0.2 l10))
          pure (w, 1 / l10.lo)
        | "cu_rsqrt" =>
          let sq ← extOpt "sqrt" (cIvSqrt x y)
          let w ← extOpt "rsqrt" (cIvDiv (Iv.pt 1, Iv.pt 0) sq)
          let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
          pure (w, wm / 2)
        | _ => throw s!"cu op {op} not modelled"
      let vs := extVariants f #[a, b]
      let res ← vs.mapM fun v => evalCu v[0]! v[1]!
      let encl := res.map fun p => if part = 0 then p.1.1 else p.1.2
      let mut B : Rat := 0
      for (w, zdf) in res do
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        if wm > 10 ^ 30 then throw "cu result > 1e30 (loose)"
        let pmag := if part = 0 then w.1.mag else w.2.mag
        B := max B (Bounds.cuBound u wm zdf 0 (f.ulp pmag) + f.tau)
      extNumModel f encl B

/-- PyTorch complex ops (`c_*`, `polar`, `complex_abs`). -/
def kComplexTorch (r : Req) (op : String) : M Outcome := do
  let f ← match fmtOf (← r.str "dt") with | some f => pure f | none => throw "not a float type"
  let u := f.u
  let u32_ : Rat := pow2 (-24)
  let eps_ : Rat := pow2 (-18)
  match op with
  | "c_abs" | "complex_abs" =>
    viaModel r fun f => do
      let a ← r.num "a"; let b ← r.num "b"
      let vs := extVariants f #[a, b]
      let encl ← vs.mapM fun v => extOpt "abs" (sqrtEncl prec (v[0]! * v[0]! + v[1]! * v[1]!))
      let mag := encl.foldl (fun m I => max m I.mag) 0
      extNumModel f encl (Bounds.pertBound (f.ulp mag) u32_ mag (eps_ * mag) + f.tau)
  | "c_angle" =>
    viaModel r fun f => do
      let a ← r.num "a"; let b ← r.num "b"
      let bBits ← parseHex (← r.str "b")
      let bNeg := bBits >>> 63 == 1
      if f.ftz && f.sub b && decide (a < 0) then
        throw "c_angle of subnormal on negative real axis (FTZ sign-dependent)"
      let vs := extVariants f #[a, b]
      let encl ← vs.mapM fun v => extOpt "angle" (atan2IvSigned v[1]! v[0]! bNeg)
      let mag := encl.foldl (fun m I => max m I.mag) 0
      extNumModel f encl (Bounds.pertBound (f.ulp mag) u32_ mag (2 * eps_) + f.tau)
  | "polar" =>
    let a ← r.num "a"; let b ← r.num "b"
    let r_ := ab a
    let boxes ← (extVariants f #[r_, b]).mapM fun v => do
      let cb ← extOpt "cos" (trigReduced false v[1]!)
      let sb ← extOpt "sin" (trigReduced true v[1]!)
      return (cb.cmul v[0]!, sb.cmul v[0]!)
    let mag ← boxes.foldlM (fun m (R, I) => do return max m (← extSqrtHi (R.mag * R.mag + I.mag * I.mag))) 0
    let dev := eps_ * r_ * (1 + ab b)
    extJudgeC r boxes (Bounds.pertBound (f.ulp mag) u32_ mag dev + Bounds.complexExtra u32_ mag (f.ulp mag) + f.tau)
  | "c_sum" | "c_mean" | "c_cumsum" =>
    let a ← r.nums "a"; let b ← r.nums "b"
    if a.size ≠ b.size ∨ a.isEmpty then throw "bad complex sum"
    let K := a.size
    let denom : Rat := if op == "c_mean" then K else 1
    let res ← (extVariants f (a ++ b)).mapM fun v => do
      let a' := v.extract 0 K
      let b' := v.extract K (2 * K)
      let sr := rsum a'; let si := rsum b'
      let mut S : Rat := 0
      for k in [:K] do
        S := S + (← extSqrtHi (a'[k]! * a'[k]! + b'[k]! * b'[k]!))
      if f.mx / 8 < S then throw "complex sum may overflow"
      let fl := flushB f a' (a'.map fun x => [x]) false + flushB f b' (b'.map fun x => [x]) false
      let B := ((K + 8 : Nat) : Rat) * 2 * u * (S / denom) + fl / denom + 1 / 10 ^ 30 + f.tau
      pure ((Iv.pt (sr / denom), Iv.pt (si / denom)), B)
    extJudgeC r (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
  | "c_matmul" =>
    let a ← r.nums "a"; let b ← r.nums "b"; let c ← r.nums "c"; let e ← r.nums "e"
    let K := a.size
    if b.size ≠ K ∨ c.size ≠ K ∨ e.size ≠ K ∨ K = 0 then throw "bad complex matmul"
    let res ← (extVariants f (a ++ b ++ c ++ e)).mapM fun v => do
      let a' := v.extract 0 K
      let b' := v.extract K (2 * K)
      let c' := v.extract (2 * K) (3 * K)
      let e' := v.extract (3 * K) (4 * K)
      let mut sr : Rat := 0; let mut si : Rat := 0; let mut S : Rat := 0
      let mut tr : Array Rat := #[]; let mut fr : Array (List Rat) := #[]
      let mut ti : Array Rat := #[]; let mut fi : Array (List Rat) := #[]
      for k in [:K] do
        let p1 : Rat := a'[k]! * c'[k]!
        let p2 : Rat := -(b'[k]! * e'[k]!)
        let p3 : Rat := a'[k]! * e'[k]!
        let p4 : Rat := b'[k]! * c'[k]!
        sr := sr + p1 + p2
        si := si + p3 + p4
        tr := (tr.push p1).push p2
        fr := (fr.push [a'[k]!, c'[k]!]).push [b'[k]!, e'[k]!]
        ti := (ti.push p3).push p4
        fi := (fi.push [a'[k]!, e'[k]!]).push [b'[k]!, c'[k]!]
        S := S + (← extSqrtHi (a'[k]! * a'[k]! + b'[k]! * b'[k]!)) * (← extSqrtHi (c'[k]! * c'[k]! + e'[k]! * e'[k]!))
      if f.mx / 8 < S then throw "complex matmul may overflow"
      let fl := flushB f tr fr true + flushB f ti fi true
      let B := ((K + 8 : Nat) : Rat) * 2 * u * S + fl + 1 / 10 ^ 30 + f.tau
      pure ((Iv.pt sr, Iv.pt si), B)
    extJudgeC r (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
  | "c_prod" =>
    let a ← r.nums "a"; let b ← r.nums "b"
    if a.size ≠ b.size ∨ a.isEmpty ∨ a.size > 1024 then throw "bad complex prod"
    let K := a.size
    let rel := max (((K + 8 : Nat) : Rat) * 2 * u) (powUp (1 + 2 * u) K - 1)
    let res ← (extVariants f (a ++ b)).mapM fun v => do
      let a' := v.extract 0 K
      let b' := v.extract K (2 * K)
      let mut pr : Rat := 1; let mut pi : Rat := 0; let mut S : Rat := 1
      let mut worst : Rat := 1; let mut loMag : Rat := 1
      for k in [:K] do
        let ak ← extSqrtHi (a'[k]! * a'[k]! + b'[k]! * b'[k]!)
        let zLo := max (ab a'[k]!) (ab b'[k]!)
        S := S * ak
        if ak > 1 then worst := worst * ak
        if 0 < zLo ∧ zLo < 1 then loMag := loMag * zLo
        if worst > f.mx / 8 ∨ loMag < f.mn * 2 then
          throw "complex partial product may overflow or underflow"
        let nr := pr * a'[k]! - pi * b'[k]!
        let ni := pr * b'[k]! + pi * a'[k]!
        pr := nr; pi := ni
      if worst * (1 + rel) > f.mx / 2 ∨ loMag < f.mn * (1 + rel) then
        throw "complex partial product may overflow or underflow"
      let B := rel * S + 1 / 10 ^ 30 + f.tau
      pure ((Iv.pt pr, Iv.pt pi), B)
    extJudgeC r (res.map (·.1)) (res.foldl (fun m p => max m p.2) 0)
  | "c_mul" | "c_conj_mul" | "c_div" =>
    let a ← r.num "a"; let b ← r.num "b"; let c ← r.num "c"; let e ← r.num "e"
    let boxes ← (extVariants f #[a, b, c, e]).mapM fun v => do
      let z := (Iv.pt v[0]!, Iv.pt (if op == "c_conj_mul" then -v[1]! else v[1]!))
      let w := (Iv.pt v[2]!, Iv.pt v[3]!)
      if op == "c_div" then
        let a' := v[0]!; let b' := v[1]!; let c' := v[2]!; let d' := v[3]!
        let den := c' * c' + d' * d'
        if den < 4 * f.mn ∨ f.mx / 4 < den then
          throw "c_div denominator may underflow or overflow"
        if f.mx / 4 < ab (a' * c') + ab (b' * d') ∨ f.mx / 4 < ab (b' * c') + ab (a' * d') then
          throw "c_div numerator may overflow"
        extOpt "c_div" (cIvDiv z w)
      else pure (cIvMul z w)
    if boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then throw "complex result > max/8"
    let mag ← boxes.foldlM (fun m (R, I) => do return max m (← extSqrtHi (R.mag * R.mag + I.mag * I.mag))) 0
    let dev := 2 * eps_ * mag
    extJudgeC r boxes (Bounds.pertBound (f.ulp mag) u32_ mag dev + Bounds.complexExtra u32_ mag (f.ulp mag) + f.tau)
  | _ =>
    let a ← r.num "a"; let b ← r.num "b"
    if op ∈ ["c_exp", "c_expm1", "c_sin", "c_cos", "c_tanh", "c_sigmoid", "c_pow2"] ∧ (80 < ab a ∨ 80 < ab b) then
      throw "|Re z| or |Im z| > 80"
    let zmag ← extSqrtHi (a * a + b * b)
    let evalOne (x y : Rat) : M ((Iv × Iv) × Rat) := do
      match op with
      | "c_square" =>
        let w := cIvMul (Iv.pt x, Iv.pt y) (Iv.pt x, Iv.pt y)
        pure (w, 2 * eps_ * zmag * zmag)
      | "c_reciprocal" =>
        let den := x * x + y * y
        if den < 4 * f.mn ∨ f.mx / 4 < den then
          throw "c_reciprocal denominator may underflow or overflow"
        let w ← extOpt "recip" (cIvDiv (Iv.pt 1, Iv.pt 0) (Iv.pt x, Iv.pt y))
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        pure (w, eps_ * wm)
      | "c_sgn" =>
        if x = 0 ∧ y = 0 then pure ((Iv.pt 0, Iv.pt 0), 0)
        else
          let m ← extOpt "abs" (sqrtEncl prec (x * x + y * y))
          let w := (← extOpt "div" (ivDiv (Iv.pt x) m), ← extOpt "div" (ivDiv (Iv.pt y) m))
          pure (w, 2 * eps_)
      | "c_sqrt" =>
        let w ← extOpt "sqrt" (cIvSqrt x y)
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        pure (w, eps_ * wm)
      | "c_rsqrt" =>
        let sq ← extOpt "sqrt" (cIvSqrt x y)
        let w ← extOpt "rsqrt" (cIvDiv (Iv.pt 1, Iv.pt 0) sq)
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        pure (w, eps_ * wm)
      | "c_exp" =>
        let w ← extOpt "exp" (cIvExp x y)
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        pure (w, eps_ * zmag * wm)
      | "c_expm1" =>
        let w0 ← extOpt "exp" (cIvExp x y)
        let w := (w0.1.sub (Iv.pt 1), w0.2)
        let wm ← extSqrtHi (w0.1.mag * w0.1.mag + w0.2.mag * w0.2.mag)
        pure (w, eps_ * zmag * wm)
      | "c_log" =>
        let w ← extOpt "log" (cIvLog x y)
        pure (w, 2 * eps_)
      | "c_log1p" =>
        let w ← extOpt "log1p" (cIvLog (1 + x) y)
        let d ← extSqrtHi ((1 + x) * (1 + x) + y * y)
        if d ≤ 0 then throw "log1p at -1"
        pure (w, 2 * eps_ * zmag / d)
      | "c_log2" =>
        let w0 ← extOpt "log" (cIvLog x y)
        let l2 ← extOpt "log2" (logIv 2)
        let w := (← extOpt "div" (ivDiv w0.1 l2), ← extOpt "div" (ivDiv w0.2 l2))
        pure (w, 2 * eps_ / l2.lo)
      | "c_sin" =>
        let w ← extOpt "sin" (cIvSin x y)
        let ch ← extOpt "cosh" (coshIv (ab y * (1 + eps_)))
        pure (w, eps_ * zmag * ch.hi)
      | "c_cos" =>
        let w ← extOpt "cos" (cIvCos x y)
        let ch ← extOpt "cosh" (coshIv (ab y * (1 + eps_)))
        pure (w, eps_ * zmag * ch.hi)
      | "c_tanh" =>
        let sn ← extOpt "sinh" (cIvSinh x y); let cs ← extOpt "cosh" (cIvCosh x y)
        let w ← extOpt "tanh" (cIvDiv sn cs)
        let cs2 := cIvMul cs cs
        let sec2 ← extOpt "sech2" (cIvDiv (Iv.pt 1, Iv.pt 0) cs2)
        let dm ← extSqrtHi (sec2.1.mag * sec2.1.mag + sec2.2.mag * sec2.2.mag)
        pure (w, eps_ * zmag * dm)
      | "c_sigmoid" =>
        let e ← extOpt "exp" (cIvExp (-x) (-y))
        let den := (e.1.plus (Iv.pt 1), e.2)
        let w ← extOpt "sigmoid" (cIvDiv (Iv.pt 1, Iv.pt 0) den)
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        pure (w, eps_ * zmag * wm * (1 + wm))
      | "c_pow2" =>
        -- torch.pow(z, 2.5) = z^2 * sqrt(z)
        let z2 := cIvMul (Iv.pt x, Iv.pt y) (Iv.pt x, Iv.pt y)
        let sq ← extOpt "sqrt" (cIvSqrt x y)
        let w := cIvMul z2 sq
        let wm ← extSqrtHi (w.1.mag * w.1.mag + w.2.mag * w.2.mag)
        pure (w, 3 * eps_ * wm)
      | _ => throw s!"torch complex op {op} not modelled"
    let res ← (extVariants f #[a, b]).mapM fun v => evalOne v[0]! v[1]!
    let boxes := res.map (·.1)
    if boxes.any (fun (R, I) => f.mx / 8 < max R.mag I.mag) then throw "complex result > max/8"
    let mag ← boxes.foldlM (fun m (R, I) => do return max m (← extSqrtHi (R.mag * R.mag + I.mag * I.mag))) 0
    let dev := res.foldl (fun m p => max m p.2) 0
    extJudgeC r boxes (Bounds.pertBound (f.ulp mag) u32_ mag dev + Bounds.complexExtra u32_ mag (f.ulp mag) + pow2 (-40) * mag + f.tau)

/-! ## Fused elementwise DAG interval evaluator (`kDag`, `airlean/fuzz/fused_dag.py`) -/

def ivAbs (I : Iv) : Iv :=
  if I.lo ≤ 0 ∧ 0 ≤ I.hi then ⟨0, max (-I.lo) I.hi⟩
  else if I.hi < 0 then ⟨-I.hi, -I.lo⟩
  else I

theorem ivAbs_mem {I : Iv} {a : Rat} (ha : I.Mem a) : (ivAbs I).Mem (ab a) := by
  obtain ⟨h1, h2⟩ := ha
  unfold ivAbs ab
  split
  · rename_i h0
    split <;> exact ⟨by grind, by grind⟩
  · split
    · rename_i _ hneg
      split <;> exact ⟨by grind, by grind⟩
    · split <;> exact ⟨by grind, by grind⟩

def ivMax (I J : Iv) : Iv := ⟨max I.lo J.lo, max I.hi J.hi⟩
def ivMin (I J : Iv) : Iv := ⟨min I.lo J.lo, min I.hi J.hi⟩

theorem ivMax_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (ivMax I J).Mem (max a b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  exact ⟨by simp only [ivMax]; grind, by simp only [ivMax]; grind⟩

theorem ivMin_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (ivMin I J).Mem (min a b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  exact ⟨by simp only [ivMin]; grind, by simp only [ivMin]; grind⟩

/-- Sound interval enclosure of `where(c > 0, a, b)`. When `c` straddles `0`, takes the hull of
`A` and `B` so no boundary rounding can produce a false positive. -/
def ivWhereGt0 (C A B : Iv) : Iv :=
  if 0 < C.lo then A
  else if C.hi ≤ 0 then B
  else ⟨min A.lo B.lo, max A.hi B.hi⟩

theorem ivWhereGt0_mem {C A B : Iv} {c a b : Rat} (hc : C.Mem c) (ha : A.Mem a) (hb : B.Mem b) :
    (ivWhereGt0 C A B).Mem (if 0 < c then a else b) := by
  obtain ⟨hc1, hc2⟩ := hc; obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  unfold ivWhereGt0
  split
  · rename_i hpos
    have hgt : 0 < c := by grind
    simp only [hgt, ↓reduceIte]; exact ⟨ha1, ha2⟩
  · split
    · rename_i _ hle
      have hng : ¬ 0 < c := by grind
      simp only [hng, ↓reduceIte]; exact ⟨hb1, hb2⟩
    · split <;> exact ⟨by grind, by grind⟩

def ivWiden (I : Iv) (e : Rat) : Iv := ⟨I.lo - e, I.hi + e⟩

theorem ivWiden_mem {I : Iv} {a e : Rat} (ha : I.Mem a) (he : 0 ≤ e) :
    (ivWiden I e).Mem a := by
  obtain ⟨h1, h2⟩ := ha
  exact ⟨by simp only [ivWiden]; grind, by simp only [ivWiden]; grind⟩

/-- Exact consecutive integer representability limit `2^p` for format `f`. -/
def Fmt.exactIntLimit (f : Fmt) : Rat := pow2 (f.p : Int)

/-- One node of a fused elementwise DAG (`fused_dag.ALL_OPS`, 11 ops only; no transcendentals). -/
structure DagNode where
  op : String
  args : Array Nat
  deriving Repr

/-- Parse semicolon-separated `op:i0[:i1[:i2]]` node specifications. -/
def parseDag (s : String) : M (Array DagNode) := do
  if s.isEmpty then return #[]
  let parts := s.splitOn ";"
  let mut out : Array DagNode := #[]
  for part in parts do
    match part.splitOn ":" with
    | op :: rest =>
      let args ← rest.toArray.mapM fun tok => do
        let i ← parseInt tok
        if i < 0 then throw s!"negative dag arg {tok}"
        return i.toNat
      out := out.push ⟨op, args⟩
    | [] => throw "empty dag node"
  return out

/-- Sound exact interval for one of the 11 `ALL_OPS` applied to interval operands `vals`. -/
def evalDagNodeRaw (vals : Array Iv) (nd : DagNode) : M Iv := do
  let arg (k : Nat) : M Iv := do
    let some idx := nd.args[k]? | throw s!"missing arg {k} for {nd.op}"
    let some v := vals[idx]? | throw s!"dag arg {idx} out of range for {nd.op}"
    return v
  match nd.op with
  | "abs" => return ivAbs (← arg 0)
  | "neg" => return (← arg 0).neg
  | "floor" =>
    let I ← arg 0
    return ⟨(I.lo.floor : Rat), (I.hi.floor : Rat)⟩
  | "ceil" =>
    let I ← arg 0
    return ⟨(I.lo.ceil : Rat), (I.hi.ceil : Rat)⟩
  | "sqrt_pos" =>
    let I := (ivAbs (← arg 0)).plus (Iv.pt 1)
    let loIv ← extOpt "sqrt_pos lo" (sqrtEncl prec I.lo)
    let hiIv ← extOpt "sqrt_pos hi" (sqrtEncl prec I.hi)
    return ⟨loIv.lo, hiIv.hi⟩
  | "add" => return (← arg 0).plus (← arg 1)
  | "sub" => return (← arg 0).sub (← arg 1)
  | "mul" => return ivMul (← arg 0) (← arg 1)
  | "maximum" => return ivMax (← arg 0) (← arg 1)
  | "minimum" => return ivMin (← arg 0) (← arg 1)
  | "where_gt0" => return ivWhereGt0 (← arg 0) (← arg 1) (← arg 2)
  | op => throw s!"unsupported dag op {op}"

/-- Conservative per-node rounding slack for `f` (zero for exact ops in `exactInt` mode;
2 ulp + `f.tau` for arithmetic/sqrt ops in float mode to soundly cover FMA contraction and FTZ). -/
def dagNodeSlack (f : Fmt) (exactInt : Bool) (op : String) (I : Iv) : Rat :=
  if exactInt then 0
  else match op with
    | "abs" | "neg" | "floor" | "ceil" | "maximum" | "minimum" | "where_gt0" => f.tau
    | _ => 2 * f.ulp I.mag + f.tau

/-- Soundness of the exact-arithmetic step for the 8 core algebraic/order DAG ops. -/
theorem evalDagNodeRaw_alg_mem {vals : Array Iv} {reals : Array Rat} {nd : DagNode} {I : Iv}
    (hvals : ∀ k, (h : k < vals.size) → ∃ r, reals[k]? = some r ∧ vals[k].Mem r)
    (hok : evalDagNodeRaw vals nd = .ok I) :
    match nd.op with
    | "abs" => ∀ i0 r0, nd.args[0]? = some i0 → reals[i0]? = some r0 → I.Mem (ab r0)
    | "neg" => ∀ i0 r0, nd.args[0]? = some i0 → reals[i0]? = some r0 → I.Mem (-r0)
    | "add" => ∀ i0 i1 r0 r1, nd.args[0]? = some i0 → nd.args[1]? = some i1 →
        reals[i0]? = some r0 → reals[i1]? = some r1 → I.Mem (r0 + r1)
    | "sub" => ∀ i0 i1 r0 r1, nd.args[0]? = some i0 → nd.args[1]? = some i1 →
        reals[i0]? = some r0 → reals[i1]? = some r1 → I.Mem (r0 - r1)
    | "mul" => ∀ i0 i1 r0 r1, nd.args[0]? = some i0 → nd.args[1]? = some i1 →
        reals[i0]? = some r0 → reals[i1]? = some r1 → I.Mem (r0 * r1)
    | "maximum" => ∀ i0 i1 r0 r1, nd.args[0]? = some i0 → nd.args[1]? = some i1 →
        reals[i0]? = some r0 → reals[i1]? = some r1 → I.Mem (max r0 r1)
    | "minimum" => ∀ i0 i1 r0 r1, nd.args[0]? = some i0 → nd.args[1]? = some i1 →
        reals[i0]? = some r0 → reals[i1]? = some r1 → I.Mem (min r0 r1)
    | "where_gt0" => ∀ i0 i1 i2 r0 r1 r2, nd.args[0]? = some i0 → nd.args[1]? = some i1 →
        nd.args[2]? = some i2 → reals[i0]? = some r0 → reals[i1]? = some r1 →
        reals[i2]? = some r2 → I.Mem (if 0 < r0 then r1 else r2)
    | _ => True := by
  have lookupMem : ∀ {idx : Nat} {v : Iv} {r : Rat},
      vals[idx]? = some v → reals[idx]? = some r → v.Mem r := by
    intro idx v r hv hr
    have hlt : idx < vals.size := by
      cases h : decide (idx < vals.size) with
      | true => exact decide_eq_true_eq.mp h
      | false =>
        have hge : vals.size ≤ idx := Nat.le_of_not_lt (decide_eq_false_iff_not.mp h)
        rw [Array.getElem?_eq_none hge] at hv; cases hv
    obtain ⟨r', hr', hm⟩ := hvals idx hlt
    rw [hr] at hr'; cases hr'
    rw [Array.getElem?_eq_getElem hlt] at hv; cases hv
    exact hm
  unfold evalDagNodeRaw at hok
  dsimp only at hok
  split
  · rename_i hop
    intro i0 r0 ha0 hr0
    simp only [hop, ha0] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      simp only [hv0, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
      subst hok; exact ivAbs_mem (lookupMem hv0 hr0)
  · rename_i hop
    intro i0 r0 ha0 hr0
    simp only [hop, ha0] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      simp only [hv0, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
      subst hok; exact ivNeg_mem (lookupMem hv0 hr0)
  · rename_i hop
    intro i0 i1 r0 r1 ha0 ha1 hr0 hr1
    simp only [hop, ha0, ha1] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      cases hv1 : vals[i1]? with
      | none => simp [hv0, hv1, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | some v1 =>
        simp only [hv0, hv1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
        subst hok; exact ivPlus_mem (lookupMem hv0 hr0) (lookupMem hv1 hr1)
  · rename_i hop
    intro i0 i1 r0 r1 ha0 ha1 hr0 hr1
    simp only [hop, ha0, ha1] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      cases hv1 : vals[i1]? with
      | none => simp [hv0, hv1, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | some v1 =>
        simp only [hv0, hv1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
        subst hok; exact ivSub_mem (lookupMem hv0 hr0) (lookupMem hv1 hr1)
  · rename_i hop
    intro i0 i1 r0 r1 ha0 ha1 hr0 hr1
    simp only [hop, ha0, ha1] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      cases hv1 : vals[i1]? with
      | none => simp [hv0, hv1, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | some v1 =>
        simp only [hv0, hv1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
        subst hok; exact ivMul_mem_aux (lookupMem hv0 hr0) (lookupMem hv1 hr1)
  · rename_i hop
    intro i0 i1 r0 r1 ha0 ha1 hr0 hr1
    simp only [hop, ha0, ha1] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      cases hv1 : vals[i1]? with
      | none => simp [hv0, hv1, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | some v1 =>
        simp only [hv0, hv1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
        subst hok; exact ivMax_mem (lookupMem hv0 hr0) (lookupMem hv1 hr1)
  · rename_i hop
    intro i0 i1 r0 r1 ha0 ha1 hr0 hr1
    simp only [hop, ha0, ha1] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      cases hv1 : vals[i1]? with
      | none => simp [hv0, hv1, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | some v1 =>
        simp only [hv0, hv1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
        subst hok; exact ivMin_mem (lookupMem hv0 hr0) (lookupMem hv1 hr1)
  · rename_i hop
    intro i0 i1 i2 r0 r1 r2 ha0 ha1 ha2 hr0 hr1 hr2
    simp only [hop, ha0, ha1, ha2] at hok
    cases hv0 : vals[i0]? with
    | none => simp [hv0, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | some v0 =>
      cases hv1 : vals[i1]? with
      | none => simp [hv0, hv1, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | some v1 =>
        cases hv2 : vals[i2]? with
        | none => simp [hv0, hv1, hv2, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
        | some v2 =>
          simp only [hv0, hv1, hv2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
          subst hok; exact ivWhereGt0_mem (lookupMem hv0 hr0) (lookupMem hv1 hr1) (lookupMem hv2 hr2)
  · trivial

/-- Evaluate a fused elementwise DAG over finite inputs `xs` into a sound `Model` for output
index `outIdx`, reusing `viaModel` and `judge_num_sound`. Rejects overflow or exact-int range
exceedances as `unchecked` (never a false positive). -/
def kDagModel (r : Req) (f : Fmt) : M Model := do
  let xs ← r.nums "x"
  let nodes ← parseDag (← r.str "dag")
  let outI ← r.int "out"
  if outI < 0 then throw "negative output index"
  let outIdx := outI.toNat
  let exactInt := (r.kv.getD "exact" "0") == "1"
  let lim := f.exactIntLimit
  let evalOne (inp : Array Rat) : M Iv := do
    if exactInt then
      for v in inp do
        if v.den != 1 || lim < ab v then throw "exact-int input outside format exact integer range"
    let mut vals : Array Iv := inp.map Iv.pt
    for nd in nodes do
      if exactInt && (nd.op == "sqrt_pos" || nd.op == "mul") then
        throw s!"non-exact-int op {nd.op} in exact_int mode"
      let raw ← evalDagNodeRaw vals nd
      if exactInt then
        if raw.lo != raw.hi || raw.lo.den != 1 || lim < ab raw.lo then
          throw "exact-int intermediate outside format exact integer range"
        vals := vals.push raw
      else
        let slack := dagNodeSlack f false nd.op raw
        let w := ivWiden raw slack
        if f.mx < w.mag then throw "fused dag intermediate may overflow"
        vals := vals.push w
    match vals[outIdx]? with
    | some iv => pure iv
    | none => throw "dag output index out of range"
  let variants := extVariants f xs
  let encl ← variants.mapM evalOne
  let mag := encl.foldl (fun m I => max m I.mag) 0
  let B := if exactInt then 0 else f.ulp mag + f.tau
  if f.mx < mag + B then throw "fused dag output may overflow"
  let refTol := if exactInt then 0 else max (B / 16) (pow2 (-40) * max 1 mag)
  return ⟨encl, B, true, f.mx, refTol⟩

/-- Top-level `fuzzcheck` entry for `mlx.fused_dag` and `torch.fused_dag`. -/
def kDag (r : Req) : M Outcome :=
  viaModel r (kDagModel r ·)

/-! ## Top-level extended dispatcher (`checkExt`) -/

def checkExt (r : Req) : M Outcome := do
  let op ← r.str "op"
  match op.splitOn "." with
  | [lib, name] =>
    match name with
    -- Exact unary
    | "ceil" | "floor" | "round" | "trunc" | "sign" | "sgn" | "frac" | "isfinite" | "signbit" =>
      kUnaryExact r name
    -- Unary & activation float ops
    | "relu" | "relu6" | "hardtanh" | "hardshrink" | "softshrink" | "leaky_relu"
    | "hardsigmoid" | "hardswish" | "sin" | "cos" | "sinh" | "cosh" | "tanh"
    | "sigmoid" | "expit" | "silu" | "elu" | "celu" | "selu" | "softplus" | "log_sigmoid"
    | "mish" | "gelu_tanh" | "log1p" | "log2" | "log10" | "exp2"
    | "arctan" | "arcsin" | "arccos" | "arcsinh" | "arccosh" | "arctanh"
    | "tanhshrink" | "softsign" | "threshold" | "rrelu_eval" | "prelu" | "rad2deg"
    | "logit" | "entr" | "sinc" =>
      viaModel r (kUnaryExt r · lib name)
    -- Binary & ternary float ops
    | "floor_divide" | "fmod" | "hypot" | "arctan2" | "atan2" | "power" | "float_power"
    | "lerp" | "addcmul" | "addcdiv" | "copysign" | "fmax" | "fmin" | "heaviside"
    | "isclose" | "ldexp" | "true_divide_int" | "xlogy" | "xlog1py" | "glu" =>
      kBinaryExt r name
    -- Mixed-dtype promotion ops
    | "promote_add" | "promote_sub" | "promote_mul"
    | "promote_maximum" | "promote_minimum" | "promote_where" =>
      kPromote r name
    -- Reductions
    | "prod" | "cumprod" => kProd r
    | "var" => kVarStd r false
    | "std" => kVarStd r true
    | "norm" => kNorm r
    -- Compiled graphs & fused DAGs
    | "cg_fma_where" | "cg_poly" | "cg_minmax" | "cg_cast" | "cg_square_div" =>
      kCompiled r name
    | "fused_dag" => kDag r
    -- Shape, cast, quant, pooling, conv transpose
    | "kron" | "outer" => kKronOuter r
    | "astype" => kAstype r
    | "fp_dequantize" => viaModel r fun f => do
        let v ← r.num "x"
        let B := f.ulp (ab v) + f.tau
        let m ← extNumModel f [Iv.pt v] B
        pure { m with refTol := max (B / 16) (f.ulp (ab v) + f.tau) }
    | "embedding" => kMove r
    | "avg_pool1d" | "avg_pool2d" | "avg_pool3d"
    | "adaptive_avg_pool1d" | "adaptive_avg_pool2d" | "adaptive_avg_pool3d" => kAvgPool r
    | "adaptive_max_pool1d" | "adaptive_max_pool2d" | "adaptive_max_pool3d" => kExt r true
    | "conv_general3d" | "conv_transpose1d" | "conv_transpose2d" | "conv_transpose3d" =>
      viaModel r (kDot r · .conv)
    -- Complex ops
    | "cu_exp" | "cu_sin" | "cu_cos" | "cu_sinh" | "cu_cosh" | "cu_tan" | "cu_tanh"
    | "cu_log" | "cu_log2" | "cu_log10" | "cu_log1p" | "cu_rsqrt"
    | "c_multiply" | "c_divide" => kComplexMlx r name
    | "c_abs" => if lib == "mlx" then kComplexMlx r name else kComplexTorch r name
    | "c_sum" | "c_cumsum" | "c_matmul" =>
      if lib == "mlx" then kComplexMlx r name else kComplexTorch r name
    | "complex_abs" | "polar" | "c_angle" | "c_mul" | "c_conj_mul" | "c_div"
    | "c_reciprocal" | "c_square" | "c_pow2" | "c_sgn" | "c_sqrt" | "c_rsqrt"
    | "c_exp" | "c_expm1" | "c_log" | "c_log1p" | "c_log2" | "c_sin" | "c_cos"
    | "c_tanh" | "c_sigmoid" | "c_mean" | "c_prod" => kComplexTorch r name
    | _ => check r
  | _ => check r

end AIRLean.Fuzz
