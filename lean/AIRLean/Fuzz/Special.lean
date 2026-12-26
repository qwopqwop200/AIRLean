import AIRLean.Fuzz.Series
import AIRLean.Fuzz.Check

/-!
# Special functions for the fuzz check (`Fuzz/Special`)
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

def Iv.plus (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def Iv.cmul (c : Rat) (I : Iv) : Iv := if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩
def Iv.round (p : Nat) (I : Iv) : Iv := ⟨dn p I.lo, up p I.hi⟩
def dnR (p : Nat) (q : Rat) : Rat := -upR p (-q)
def logIvI (I : Iv) : Option Iv := do return ⟨(← logIv I.lo).lo, (← logIv I.hi).hi⟩
def expIvI (I : Iv) : Option Iv := do return ⟨max 0 (← expHalve prec I.lo).lo, (← expHalve prec I.hi).hi⟩
def bern : Array Rat := #[1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798]
def lnGammaIv (z : Rat) : Option Iv := do
  if z ≤ 0 then none
  let N : Nat := if z < 16 then (16 - z).ceil.toNat else 0; let w := z + N
  let pr := (List.range N).foldl (fun (a : Rat) (i : Nat) => a * (z + i)) (1 : Rat)
  let lw ← logIv w; let lp ← if N = 0 then pure (Iv.pt 0) else logIv pr
  let l2pi ← logIvI ⟨2 * piIv.lo, 2 * piIv.hi⟩
  let s := (List.range 8).foldl (fun a k => a + bern[k]! / (((2 * k + 2) * (2 * k + 1) : Nat) * w ^ (2 * k + 1))) (0 : Rat)
  let rem := ab bern[8]! / (18 * 17 * w ^ 17)
  let main := ((lw.cmul (w - 1/2)).plus (Iv.pt (s - w))).plus (l2pi.cmul (1/2))
  return ((main.plus ⟨-rem, rem⟩).plus lp.neg).round prec

def gincR (a x : Rat) (j : Nat) : Rat := x / (a + j + 1)
def gincOk (a x : Rat) (k : Nat) : Bool := decide (0 ≤ x ∧ 0 ≤ a ∧ 2 * x ≤ a + k + 1)

theorem gincOk_sound {a x : Rat} {k : Nat} (h : gincOk a x k = true) :
    ∀ j, k ≤ j → 2 * ab (gincR a x j) ≤ 1 := by
  intro j hj
  obtain ⟨hx, ha, h2⟩ : 0 ≤ x ∧ 0 ≤ a ∧ 2 * x ≤ a + k + 1 := by simpa [gincOk] using h
  have hkj : (k : Rat) ≤ (j : Rat) := by exact_mod_cast hj
  have hpos : (0 : Rat) < a + j + 1 := by have := Rat.natCast_nonneg (a := j); grind
  have e : ab (gincR a x j) = x / (a + j + 1) := by
    unfold gincR; rw [ab_of_nonneg (by rw [Rat.div_def]; exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hpos)))]
  rw [e]; exact half_le hpos (by grind)

def gincS (a x : Rat) : Option Iv := gEncl prec 1 (gincR a x) (gincOk a x) (pow2 (-88)) 100000

theorem gincS_sound {a x : Rat} {I : Iv} (h : gincS a x = some I) :
    ∃ n, ∀ m, I.Mem (gs 1 (gincR a x) (n + m)) := gEncl_sound (fun _ hk => gincOk_sound hk) h

def gincIv (a x : Rat) : Option Iv := do
  if a ≤ 0 ∨ x < 0 then none
  if x = 0 then return Iv.pt 0
  let S ← gincS a x; let lx ← logIv x; let lg ← lnGammaIv (a + 1)
  let e ← expIvI (((lx.cmul a).plus (Iv.pt (-x))).plus lg.neg)
  return ⟨max 0 (e.lo * S.lo), min 1 (e.hi * S.hi)⟩

def psi2Iv (x : Rat) : Option Iv := do
  if x ≤ 0 then none
  let N : Nat := if x < 65536 then (65536 - x).ceil.toNat else 0
  let (lo, hi) := (List.range N).foldl (fun (lo, hi) k =>
    let t := 1 / ((x + k) ^ 3); (dnR prec (lo + t), upR prec (hi + t))) ((0 : Rat), (0 : Rat))
  let y := x + N
  return ⟨-2 * (hi + 1 / (2 * (y - 1/2) ^ 2)), -2 * (lo + 1 / (2 * y ^ 2) + 1 / (2 * y ^ 3))⟩

end AIRLean.Fuzz
