import AIRLean.Fuzz.Num

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

def gt (t0 : Rat) (r : Nat → Rat) : Nat → Rat
  | 0 => t0 | k + 1 => gt t0 r k * r k

def gs (t0 : Rat) (r : Nat → Rat) : Nat → Rat
  | 0 => t0 | k + 1 => gs t0 r k + gt t0 r (k + 1)

theorem gtail {t0 : Rat} {r : Nat → Rat} {n : Nat} (hr : ∀ j, n ≤ j → 2 * ab (r j) ≤ 1) (m : Nat) :
    ab (gs t0 r (n + m) - gs t0 r n) + 2 * ab (gt t0 r (n + m + 1)) ≤ 2 * ab (gt t0 r (n + 1)) := by
  induction m with
  | zero => simp only [Nat.add_zero, Rat.sub_self]; unfold ab; grind
  | succ m ih =>
    have e1 : ab (gt t0 r (n + m + 1 + 1)) = ab (gt t0 r (n + m + 1)) * ab (r (n + m + 1)) := by
      show ab (gt t0 r (n + m + 1) * r (n + m + 1)) = _; rw [ab_mul]
    have h1 : 2 * ab (r (n + m + 1)) ≤ 1 := hr _ (by omega)
    have := mul_le_l h1 (ab_nonneg (gt t0 r (n + m + 1)))
    have e : gs t0 r (n + (m + 1)) - gs t0 r n = (gs t0 r (n + m) - gs t0 r n) + gt t0 r (n + m + 1) := by
      show gs t0 r (n + m + 1) - gs t0 r n = _; simp only [gs]; grind
    rw [e, show n + (m + 1) + 1 = n + m + 1 + 1 by omega, e1]
    have := ab_add (gs t0 r (n + m) - gs t0 r n) (gt t0 r (n + m + 1)); grind

def gRun (p : Nat) (r : Nat → Rat) (ok : Nat → Bool) (tol : Rat) : Nat → Nat → Iv → Iv → Option (Nat × Iv × Iv)
  | fuel, k, t, s =>
    let t' := t.scale p (r k)
    if ok k = true ∧ 2 * t'.mag ≤ tol then some (k, s, t')
    else match fuel with | 0 => none | f + 1 => gRun p r ok tol f (k + 1) t' (s.add p t')

theorem gRun_sound {p : Nat} {t0 : Rat} {r : Nat → Rat} {ok : Nat → Bool} {tol : Rat} :
    ∀ (fuel k : Nat) (t s : Iv), t.Mem (gt t0 r k) → s.Mem (gs t0 r k) →
      ∀ {k' : Nat} {s' t' : Iv}, gRun p r ok tol fuel k t s = some (k', s', t') →
        ok k' = true ∧ s'.Mem (gs t0 r k') ∧ t'.Mem (gt t0 r (k' + 1)) := by
  intro fuel k t s ht hs k' s' t' h
  induction fuel generalizing k t s with
  | zero | succ f ih =>
    simp only [gRun] at h; split at h
    · rename_i hc; cases h; exact ⟨hc.1, hs, Iv.mem_scale _ ht⟩
    · first | cases h | (have ht' := Iv.mem_scale (p := p) (r k) ht; exact ih (k + 1) _ _ ht' (Iv.mem_add hs ht') h)

def gEncl (p : Nat) (t0 : Rat) (r : Nat → Rat) (ok : Nat → Bool) (tol : Rat) (fuel : Nat) : Option Iv :=
  match gRun p r ok tol fuel 0 (Iv.pt t0) (Iv.pt t0) with
  | some (_, s, t) => some ⟨s.lo - 2 * t.mag, s.hi + 2 * t.mag⟩ | none => none

theorem gEncl_sound {p : Nat} {t0 : Rat} {r : Nat → Rat} {ok : Nat → Bool} {tol : Rat} {fuel : Nat}
    {I : Iv} (hok : ∀ k, ok k = true → ∀ j, k ≤ j → 2 * ab (r j) ≤ 1)
    (h : gEncl p t0 r ok tol fuel = some I) : ∃ n, ∀ m, I.Mem (gs t0 r (n + m)) := by
  unfold gEncl at h; split at h
  · rename_i k s t hr; cases h
    obtain ⟨hk, ⟨_, _⟩, ht⟩ := gRun_sound fuel 0 _ _ (Iv.mem_pt t0) (Iv.mem_pt t0) hr
    refine ⟨k, fun m => ?_⟩
    have := gtail (t0 := t0) (hok k hk) m; have := ab_nonneg (gt t0 r (k + m + 1)); have := Iv.ab_le_mag ht
    have := le_ab (gs t0 r (k + m) - gs t0 r k); have := neg_le_ab (gs t0 r (k + m) - gs t0 r k)
    constructor <;> grind
  · cases h

def trD (a j : Nat) : Nat := (2 * j + a + 1) * (2 * j + a + 2)
def tr (c : Rat) (a j : Nat) : Rat := c / (trD a j : Rat)
def trOk (c : Rat) (a k : Nat) : Bool := decide (2 * ab c ≤ (trD a k : Rat))

theorem trOk_sound {c : Rat} {a k : Nat} (h : trOk c a k = true) : ∀ j, k ≤ j → 2 * ab (tr c a j) ≤ 1 := by
  intro j hj
  have hk : 2 * ab c ≤ (trD a k : Rat) := by simpa [trOk] using h
  have hle : (trD a k : Rat) ≤ (trD a j : Rat) := by exact_mod_cast (Nat.mul_le_mul (by omega) (by omega) : trD a k ≤ trD a j)
  have hpos : (0 : Rat) < (trD a j : Rat) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega) : 0 < trD a j)
  have : ab (tr c a j) = ab c / (trD a j : Rat) := by
    rw [tr, Rat.div_def, ab_mul, ab_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hpos)), ← Rat.div_def]
  rw [this]; exact half_le hpos (by grind)

def trigP : Nat := 96
def trEncl (x t0 c : Rat) (a : Nat) : Option Iv :=
  gEncl (trigP + 3 * (ab x).ceil.toNat) t0 (tr c a) (trOk c a) (pow2 (8 - (trigP : Int))) 8000

def sinIv (x : Rat) : Option Iv := trEncl x x (-(x * x)) 1
def cosIv (x : Rat) : Option Iv := trEncl x 1 (-(x * x)) 0
def sinhIv (x : Rat) : Option Iv := trEncl x x (x * x) 1
def coshIv (x : Rat) : Option Iv := trEncl x 1 (x * x) 0

theorem trEncl_sound {x t0 c : Rat} {a : Nat} {I : Iv} (h : trEncl x t0 c a = some I) :
    ∃ n, ∀ m, I.Mem (gs t0 (tr c a) (n + m)) := gEncl_sound (fun _ hk => trOk_sound hk) h

def piIv : Iv := ⟨31415926535897932384626433832795028841 / 10 ^ 37, 31415926535897932384626433832795028842 / 10 ^ 37⟩
def trigAt (s : Bool) (lo hi : Rat) : Option Iv := do
  let c := (lo + hi) / 2; let w := (hi - lo) / 2
  let I ← if s then sinIv c else cosIv c
  return ⟨I.lo - w, I.hi + w⟩

end AIRLean.Fuzz
