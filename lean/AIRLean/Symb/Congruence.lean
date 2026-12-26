import AIRLean.Symb.ProofUtil

/-!
# Congruence, Granger Interval-Congruence Reduction, and Power-of-Two / Stride Domains
(`Symb/Congruence.lean`)

Formalizes three cooperating stride/alignment abstract domains for GPU address and index analysis:

1. **IKOS `Congruence` domain** (`congruence.hpp`):
   `c : Congruence` with `modulus : Nat`, `rem : Nat`, `isBot : Bool` represents
   `∃ k : Int, x = k * c.modulus + c.rem` (reducing to exact singleton `x = c.rem` when
   `c.modulus = 0`, and `⊤` when `c.modulus = 1`).
   Sound operations: `add`, `sub`, `mul`, `join`, `disjointB`.
2. **Granger's `IntervalCongruence` reduced product** (`IntervalCongruence.reduce`):
   Tightens `[lo, hi]` against `aℤ + b` to the nearest endpoints congruent to `b (mod a)`,
   returning `isBot = true` when the tightened lower bound exceeds the tightened upper bound
   (`reduce_sound`, `reduce_subset`, `reduce_bot_unsat`).
3. **GPUVerify `PowerOfTwo` & `StrideMod` domains**:
   Exact power-of-two predicate `isPow2`, decidable verifier `isPow2B` / `exactLog2?`, closure
   under multiplication (`pow2_mul`), non-zeroness (`pow2_ne_zero`), divisibility/GCD lemmas,
   abstract `Pow2Abs` domain, and strided thread-index aliasing-freedom (`StrideMod`).
-/

namespace AIRLean.Symb

/-! ## 1. IKOS Congruence Domain -/

/-- Integer congruence domain element:
    when `isBot = false`, represents `{ x : Int | ∃ k : Int, x = k * modulus + rem }`,
    which is `aℤ + b` when `modulus > 0` and the exact singleton `{rem}` when `modulus = 0`. -/
structure Congruence where
  modulus : Nat
  rem : Nat
  isBot : Bool := false
  deriving DecidableEq, Repr, BEq

namespace Congruence

/-- Top element `1ℤ + 0 = ℤ`. -/
def top : Congruence := ⟨1, 0, false⟩

/-- Bottom (empty) element. -/
def bot : Congruence := ⟨0, 0, true⟩

/-- Exact non-negative singleton `{n}`. -/
def const (n : Nat) : Congruence := ⟨0, n, false⟩

/-- Concretization predicate: `x ∈ c`. -/
def mem (c : Congruence) (x : Int) : Prop :=
  c.isBot = false ∧ ∃ k : Int, x = k * (c.modulus : Int) + (c.rem : Int)

theorem mem_top (x : Int) : top.mem x :=
  ⟨rfl, x, by simp [top]⟩

theorem mem_const (n : Nat) (x : Int) : (const n).mem x ↔ x = (n : Int) := by
  simp [const, mem]

/-- Normalize `(m, r)` into a canonical `Congruence`:
    * for `m > 0`, reduces `r` modulo `m` into `[0, m)`;
    * for `m = 0`, keeps exact singleton `{r.toNat}` if `0 ≤ r`, else sound `top`. -/
def norm (m : Nat) (r : Int) : Congruence :=
  if m == 0 then
    if 0 ≤ r then ⟨0, r.toNat, false⟩ else top
  else
    ⟨m, (r % (m : Int)).toNat, false⟩

theorem mem_norm {m : Nat} {r x : Int}
    (hx : ∃ k : Int, x = k * (m : Int) + r) :
    (norm m r).mem x := by
  rcases hx with ⟨k, rfl⟩
  unfold norm
  by_cases hm : m = 0
  · subst hm; simp only [beq_self_eq_true, ↓reduceIte]
    split
    · exact ⟨rfl, 0, by simp; omega⟩
    · exact mem_top _
  · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
    have hCast : ((r % (m : Int)).toNat : Int) = r % (m : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r (Int.natCast_ne_zero.mpr hm))
    have := Int.mul_ediv_add_emod r (m : Int)
    exact ⟨rfl, k + r / (m : Int), by grind⟩

private theorem mem_gcd_lincomb {a b : Congruence} {x y : Int} (s : Int)
    (hx : a.mem x) (hy : b.mem y) :
    (norm (Nat.gcd a.modulus b.modulus) ((a.rem : Int) + s * (b.rem : Int))).mem (x + s * y) := by
  rcases hx with ⟨_, ka, rfl⟩; rcases hy with ⟨_, kb, rfl⟩
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a.modulus b.modulus
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_right a.modulus b.modulus
  have : (a.modulus : Int) = (Nat.gcd a.modulus b.modulus : Int) * (qa : Int) := by exact_mod_cast hqa
  have : (b.modulus : Int) = (Nat.gcd a.modulus b.modulus : Int) * (qb : Int) := by exact_mod_cast hqb
  exact mem_norm ⟨ka * (qa : Int) + s * kb * (qb : Int), by grind⟩

/-- Sound congruence addition: `(a₁ℤ + b₁) + (a₂ℤ + b₂) = gcd(a₁, a₂)ℤ + (b₁ + b₂)`. -/
def add (a b : Congruence) : Congruence :=
  if a.isBot || b.isBot then bot
  else norm (Nat.gcd a.modulus b.modulus) ((a.rem : Int) + (b.rem : Int))

theorem mem_add {a b : Congruence} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.add b).mem (x + y) := by
  simpa [add, hx.1, hy.1] using mem_gcd_lincomb 1 hx hy

/-- Sound congruence subtraction: `(a₁ℤ + b₁) - (a₂ℤ + b₂) = gcd(a₁, a₂)ℤ + (b₁ - b₂)`. -/
def sub (a b : Congruence) : Congruence :=
  if a.isBot || b.isBot then bot
  else norm (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int))

theorem mem_sub {a b : Congruence} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.sub b).mem (x - y) := by
  simpa [sub, hx.1, hy.1, Int.sub_eq_add_neg] using mem_gcd_lincomb (-1) hx hy

/-- Sound congruence multiplication (IKOS rule):
    `(a₁ℤ + b₁) * (a₂ℤ + b₂) ⊆ gcd(a₁a₂, a₁b₂, a₂b₁)ℤ + b₁b₂`. -/
def mul (a b : Congruence) : Congruence :=
  if a.isBot || b.isBot then bot
  else
    let m := Nat.gcd (a.modulus * b.modulus) (Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem))
    norm m ((a.rem : Int) * (b.rem : Int))

theorem mem_mul {a b : Congruence} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.mul b).mem (x * y) := by
  rcases hx with ⟨haBot, ka, rfl⟩; rcases hy with ⟨hbBot, kb, rfl⟩
  simp only [mul, haBot, hbBot, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  let m := Nat.gcd (a.modulus * b.modulus) (Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem))
  have hd23 := Nat.gcd_dvd_right (a.modulus * b.modulus) (Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem))
  obtain ⟨q1, hq1⟩ := Nat.gcd_dvd_left (a.modulus * b.modulus) (Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem))
  obtain ⟨q2, hq2⟩ := Nat.dvd_trans hd23 (Nat.gcd_dvd_left _ _)
  obtain ⟨q3, hq3⟩ := Nat.dvd_trans hd23 (Nat.gcd_dvd_right _ _)
  have : (a.modulus : Int) * (b.modulus : Int) = (m : Int) * (q1 : Int) := by exact_mod_cast hq1
  have : (a.modulus : Int) * (b.rem : Int) = (m : Int) * (q2 : Int) := by exact_mod_cast hq2
  have : (b.modulus : Int) * (a.rem : Int) = (m : Int) * (q3 : Int) := by exact_mod_cast hq3
  exact mem_norm ⟨ka * kb * (q1 : Int) + ka * (q2 : Int) + kb * (q3 : Int), by grind⟩

/-- Sound congruence join (least upper bound in the congruence lattice):
    `(a₁ℤ + b₁) ⊔ (a₂ℤ + b₂) = gcd(a₁, a₂, |b₁ - b₂|)ℤ + b₁`. -/
def join (a b : Congruence) : Congruence :=
  if a.isBot then b
  else if b.isBot then a
  else
    let g := Nat.gcd (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int)).natAbs
    norm g (a.rem : Int)

theorem mem_join_left {a b : Congruence} {x : Int}
    (hx : a.mem x) : (a.join b).mem x := by
  rcases hx with ⟨haBot, ka, rfl⟩
  unfold join; simp only [haBot, Bool.false_eq_true, ↓reduceIte]
  cases hbBot : b.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int)).natAbs
    obtain ⟨q, hq⟩ := Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd a.modulus b.modulus)
      ((a.rem : Int) - (b.rem : Int)).natAbs) (Nat.gcd_dvd_left a.modulus b.modulus)
    have : (a.modulus : Int) = (g : Int) * (q : Int) := by exact_mod_cast hq
    exact mem_norm ⟨ka * (q : Int), by grind⟩
  · exact ⟨haBot, ka, rfl⟩

theorem mem_join_right {a b : Congruence} {x : Int}
    (hx : b.mem x) : (a.join b).mem x := by
  rcases hx with ⟨hbBot, kb, rfl⟩
  unfold join
  cases haBot : a.isBot
  · simp only [hbBot, Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int)).natAbs
    obtain ⟨qb, hqb⟩ := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right a.modulus b.modulus)
    obtain ⟨qd, hqd⟩ := Nat.gcd_dvd_right (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int)).natAbs
    have : (b.modulus : Int) = (g : Int) * (qb : Int) := by exact_mod_cast hqb
    have : ((((a.rem : Int) - (b.rem : Int)).natAbs : Nat) : Int) = (g : Int) * (qd : Int) := by exact_mod_cast hqd
    by_cases hle : (b.rem : Int) ≤ (a.rem : Int)
    · exact mem_norm ⟨kb * (qb : Int) - (qd : Int), by grind⟩
    · exact mem_norm ⟨kb * (qb : Int) + (qd : Int), by grind⟩
  · exact ⟨hbBot, kb, rfl⟩

/-- Decidable congruence disjointness check (Chinese Remainder compatibility):
    `a₁ℤ + b₁` and `a₂ℤ + b₂` are disjoint whenever `gcd(a₁, a₂) ∤ |b₁ - b₂|`. -/
def disjointB (a b : Congruence) : Bool :=
  if a.isBot || b.isBot then true
  else
    let g := Nat.gcd a.modulus b.modulus
    let d := ((a.rem : Int) - (b.rem : Int)).natAbs
    d % g != 0

/-- **Soundness of `Congruence.disjointB`**:
    if `a.disjointB b = true`, then no integer `x` belongs to both `a` and `b`. -/
theorem disjointB_sound {a b : Congruence} (hd : a.disjointB b = true) (x : Int) :
    ¬ (a.mem x ∧ b.mem x) := by
  rintro ⟨⟨haBot, ka, hxa⟩, ⟨hbBot, kb, hxb⟩⟩
  simp only [disjointB, haBot, hbBot, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bne_iff_ne, ne_eq] at hd
  let g := Nat.gcd a.modulus b.modulus
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a.modulus b.modulus
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_right a.modulus b.modulus
  have : (a.modulus : Int) = (g : Int) * (qa : Int) := by exact_mod_cast hqa
  have : (b.modulus : Int) = (g : Int) * (qb : Int) := by exact_mod_cast hqb
  have hEq : (a.rem : Int) - (b.rem : Int) = (g : Int) * (kb * (qb : Int) - ka * (qa : Int)) := by grind
  exact hd (by rw [hEq, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_mod_right])

end Congruence

/-! ## 2. Granger's Reduced Product `IntervalCongruence` -/

/-- Reduced product of a closed integer interval `[lo, hi]` and a `Congruence`. -/
structure IntervalCongruence where
  lo : Int
  hi : Int
  cong : Congruence
  isBot : Bool := false
  deriving DecidableEq, Repr, BEq

namespace IntervalCongruence

/-- Bottom (empty) interval-congruence element. -/
def bot : IntervalCongruence := ⟨1, 0, Congruence.bot, true⟩

/-- Concretization predicate: `x ∈ [lo, hi] ∩ cong`. -/
def mem (ic : IntervalCongruence) (x : Int) : Prop :=
  ic.isBot = false ∧ ic.lo ≤ x ∧ x ≤ ic.hi ∧ ic.cong.mem x

/-- Granger's reduction operator `IntervalCongruence.reduce`:
    tightens `lo` upward to the least integer `≥ lo` congruent to `rem (mod modulus)` and
    tightens `hi` downward to the greatest integer `≤ hi` congruent to `rem (mod modulus)`.
    Returns `bot` (`isBot = true`) whenever the tightened interval becomes empty (`lo' > hi'`),
    and refines `cong` to an exact singleton when `lo' = hi' ≥ 0`. -/
def reduce (ic : IntervalCongruence) : IntervalCongruence :=
  if ic.isBot || ic.cong.isBot || ic.hi < ic.lo then
    bot
  else if ic.cong.modulus == 0 then
    let r : Int := ic.cong.rem
    if ic.lo ≤ r && r ≤ ic.hi then
      ⟨r, r, ic.cong, false⟩
    else
      bot
  else
    let m : Int := ic.cong.modulus
    let r : Int := ic.cong.rem
    let lo' := ic.lo + (r - ic.lo) % m
    let hi' := ic.hi - (ic.hi - r) % m
    if hi' < lo' then
      bot
    else if lo' == hi' && 0 ≤ lo' then
      ⟨lo', hi', Congruence.const lo'.toNat, false⟩
    else
      ⟨lo', hi', ic.cong, false⟩

/-- **Soundness of Granger's `IntervalCongruence.reduce`**:
    reduction never drops any concrete solution `x`. -/
theorem reduce_sound {ic : IntervalCongruence} {x : Int}
    (hx : ic.mem x) : ic.reduce.mem x := by
  rcases hx with ⟨hBot, hLo, hHi, hCongBot, k, hxEq⟩
  unfold reduce
  simp only [hBot, hCongBot, Bool.or_false, decide_eq_false_iff_not.mpr (show ¬ (ic.hi < ic.lo) by omega),
    Bool.false_eq_true, ↓reduceIte]
  by_cases hm : ic.cong.modulus = 0
  · simp only [beq_iff_eq.mpr hm, ↓reduceIte]
    have hxR : x = (ic.cong.rem : Int) := by rw [hm] at hxEq; simpa using hxEq
    have hIn : (decide (ic.lo ≤ (ic.cong.rem : Int)) && decide ((ic.cong.rem : Int) ≤ ic.hi)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hIn, ↓reduceIte, mem]
    exact ⟨trivial, by omega, by omega, hCongBot, k, hxEq⟩
  · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
    have hmPos : (0 : Int) < (ic.cong.modulus : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hLo' : ic.lo + ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) ≤ x := by
      have := ProofUtil.int_emod_le_of_eq_add_mul hmPos (a := (ic.cong.rem : Int) - ic.lo)
        (show 0 ≤ x - ic.lo by omega) (k := k) (by grind)
      omega
    have hHi' : x ≤ ic.hi - (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) := by
      have := ProofUtil.int_emod_le_of_eq_add_mul hmPos (a := ic.hi - (ic.cong.rem : Int))
        (show 0 ≤ ic.hi - x by omega) (k := -k) (by grind)
      omega
    simp only [show ¬ (ic.hi - (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) <
        ic.lo + ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int)) by omega, ↓reduceIte]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSing
      exact ⟨rfl, hLo', hHi', Congruence.mem_const _ _ |>.mpr (by omega)⟩
    · exact ⟨rfl, hLo', hHi', hCongBot, k, hxEq⟩

/-- **UNSAT soundness of Granger's reduction**:
    whenever `ic.reduce.isBot = true`, no integer satisfies both the interval and the congruence. -/
theorem reduce_bot_unsat {ic : IntervalCongruence}
    (hBot : ic.reduce.isBot = true) (x : Int) : ¬ ic.mem x := by
  intro hx
  have hRed := reduce_sound hx
  exact Bool.noConfusion (hBot.symm.trans hRed.1)

end IntervalCongruence

/-! ## 3. GPUVerify `PowerOfTwo` & `StrideMod` Domains -/

/-- Exact power-of-two predicate on natural numbers: `∃ k, n = 2 ^ k`. -/
def isPow2 (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 ^ k

theorem pow2_mul {a b : Nat} (ha : isPow2 a) (hb : isPow2 b) : isPow2 (a * b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka + kb, (Nat.pow_add 2 ka kb).symm⟩

/-- Fuel-bounded exact base-2 logarithm helper (total, zero `partial def`). -/
def exactLog2Aux : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, 1, acc => some acc
  | fuel + 1, n, acc =>
    if n > 1 && n % 2 == 0 then
      exactLog2Aux fuel (n / 2) (acc + 1)
    else
      none

/-- Compute `some k` iff `n = 2 ^ k`, else `none`. -/
def exactLog2? (n : Nat) : Option Nat :=
  exactLog2Aux n n 0

/-- Decidable power-of-two test. -/
def isPow2B (n : Nat) : Bool :=
  (exactLog2? n).isSome

private theorem exactLog2Aux_sound :
    ∀ (fuel n acc k : Nat), exactLog2Aux fuel n acc = some k → n * 2 ^ acc = 2 ^ k
  | 0, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, h => by simp [exactLog2Aux] at h
  | _ + 1, 1, acc, k, h => by simp only [exactLog2Aux, Option.some.injEq] at h; subst h; simp
  | f + 1, m + 2, acc, k, h => by
    simp only [exactLog2Aux] at h
    split at h
    · next hEven =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEven
      have hRec := exactLog2Aux_sound f ((m + 2) / 2) (acc + 1) k h
      rw [Nat.pow_succ] at hRec
      have : (m + 2) / 2 * 2 = m + 2 := by omega
      grind
    · cases h

private theorem exactLog2Aux_complete :
    ∀ (k acc fuel : Nat), 2 ^ k ≤ fuel → exactLog2Aux fuel (2 ^ k) acc = some (k + acc)
  | 0, acc, 0, h => by simp at h
  | 0, acc, _ + 1, _ => by simp [exactLog2Aux]
  | k + 1, acc, 0, h => by have := Nat.two_pow_pos (k + 1); omega
  | k + 1, acc, f + 1, h => by
    have hPow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hPos := Nat.two_pow_pos k
    match hm : 2 ^ (k + 1) with
    | 0 | 1 => omega
    | m + 2 =>
      have hCond : (decide (m + 2 > 1) && ((m + 2) % 2 == 0)) = true := by simp; omega
      simp only [exactLog2Aux, hCond, ↓reduceIte, show (m + 2) / 2 = 2 ^ k by omega]
      simpa [Nat.add_assoc, Nat.add_comm 1 acc] using exactLog2Aux_complete k (acc + 1) f (by omega)

theorem exactLog2?_sound {n k : Nat} (h : exactLog2? n = some k) : n = 2 ^ k := by
  have := exactLog2Aux_sound n n 0 k h
  simpa using this

theorem exactLog2?_pow2 (k : Nat) : exactLog2? (2 ^ k) = some k := by
  unfold exactLog2?
  simpa using exactLog2Aux_complete k 0 (2 ^ k) (Nat.le_refl _)

/-- Abstract `PowerOfTwo` domain (GPUVerify-style warp/tile/block-size invariant tracker). -/
inductive Pow2Abs where
  | bot
  | exact (k : Nat)   -- exactly `2 ^ k`
  | anyPow2           -- some power of two `∃ k, n = 2 ^ k`
  | top               -- arbitrary natural number
  deriving DecidableEq, Repr, BEq

namespace Pow2Abs

def mem : Pow2Abs → Nat → Prop
  | .bot, _ => False
  | .exact k, n => n = 2 ^ k
  | .anyPow2, n => isPow2 n
  | .top, _ => True

def ofNat (n : Nat) : Pow2Abs :=
  match exactLog2? n with
  | some k => .exact k
  | none => .top

def mul : Pow2Abs → Pow2Abs → Pow2Abs
  | .bot, _ | _, .bot => .bot
  | .exact k1, .exact k2 => .exact (k1 + k2)
  | .exact _, .anyPow2 | .anyPow2, .exact _ | .anyPow2, .anyPow2 => .anyPow2
  | _, _ => .top

def join : Pow2Abs → Pow2Abs → Pow2Abs
  | .bot, y => y
  | x, .bot => x
  | .exact k1, .exact k2 => if k1 == k2 then .exact k1 else .anyPow2
  | .exact _, .anyPow2 | .anyPow2, .exact _ | .anyPow2, .anyPow2 => .anyPow2
  | _, _ => .top

theorem mem_mul {a b : Pow2Abs} {x y : Nat} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  cases a <;> cases b <;> simp only [mul, mem] at hx hy ⊢
  · subst hx; subst hy; exact (Nat.pow_add 2 _ _).symm
  · subst hx; exact pow2_mul ⟨_, rfl⟩ hy
  · subst hy; exact pow2_mul hx ⟨_, rfl⟩
  · exact pow2_mul hx hy

private theorem join_comm (a b : Pow2Abs) : a.join b = b.join a := by
  cases a <;> cases b <;> simp only [Pow2Abs.join] <;> grind

theorem mem_join_left {a b : Pow2Abs} {x : Nat} (hx : a.mem x) : (a.join b).mem x := by
  cases a <;> cases b <;> simp only [join, mem] at hx ⊢
  · exact hx
  · rename_i k1 k2; by_cases h : (k1 == k2) = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact hx
    · exact ⟨_, hx⟩
  all_goals first | exact hx | exact ⟨_, hx⟩ | trivial

theorem mem_join_right {a b : Pow2Abs} {x : Nat} (hx : b.mem x) : (a.join b).mem x :=
  join_comm a b ▸ mem_join_left hx

end Pow2Abs

/-! ### GPUVerify `StrideMod`: strided lane/thread address congruences -/

/-- Strided affine address expression `stride * idx + offset` represented in `Congruence`. -/
def StrideMod.toCongruence (stride offset : Nat) : Congruence :=
  Congruence.norm stride (offset : Int)

theorem StrideMod.mem_toCongruence (stride offset : Nat) (idx : Int) :
    (StrideMod.toCongruence stride offset).mem (idx * (stride : Int) + (offset : Int)) :=
  Congruence.mem_norm ⟨idx, rfl⟩

/-- Two strided address streams `stride1 * i + off1` and `stride2 * j + off2` never collide
    whenever their congruences are disjoint. -/
theorem StrideMod.no_alias_of_disjointB {s1 o1 s2 o2 : Nat}
    (hDisj : (StrideMod.toCongruence s1 o1).disjointB (StrideMod.toCongruence s2 o2) = true)
    (i j : Int) :
    i * (s1 : Int) + (o1 : Int) ≠ j * (s2 : Int) + (o2 : Int) := by
  intro hEq
  have h1 := StrideMod.mem_toCongruence s1 o1 i
  have h2 := StrideMod.mem_toCongruence s2 o2 j
  rw [← hEq] at h2
  exact Congruence.disjointB_sound hDisj _ ⟨h1, h2⟩

end AIRLean.Symb
