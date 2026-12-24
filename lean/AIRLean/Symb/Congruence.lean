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

theorem not_mem_bot (x : Int) : ¬ bot.mem x := by
  simp [bot, mem]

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
  · subst hm
    simp only [beq_self_eq_true, ↓reduceIte]
    split
    · next hnn =>
      refine ⟨rfl, 0, ?_⟩
      simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_add]
      omega
    · exact mem_top _
  · have hmB : (m == 0) = false := beq_false_of_ne hm
    simp only [hmB, Bool.false_eq_true, ↓reduceIte]
    have hmPos : (0 : Int) < (m : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hModNN : 0 ≤ r % (m : Int) := Int.emod_nonneg r (Int.ne_of_gt hmPos)
    have hCast : ((r % (m : Int)).toNat : Int) = r % (m : Int) := Int.toNat_of_nonneg hModNN
    have hDivMod : (m : Int) * (r / (m : Int)) + r % (m : Int) = r := Int.mul_ediv_add_emod r (m : Int)
    refine ⟨rfl, k + r / (m : Int), ?_⟩
    rw [hCast]
    have hMul : (k + r / (m : Int)) * (m : Int) = k * (m : Int) + (m : Int) * (r / (m : Int)) := by
      rw [Int.add_mul, Int.mul_comm (r / (m : Int)) (m : Int)]
    rw [hMul, Int.add_assoc, hDivMod]

/-- Sound congruence addition: `(a₁ℤ + b₁) + (a₂ℤ + b₂) = gcd(a₁, a₂)ℤ + (b₁ + b₂)`. -/
def add (a b : Congruence) : Congruence :=
  if a.isBot || b.isBot then bot
  else norm (Nat.gcd a.modulus b.modulus) ((a.rem : Int) + (b.rem : Int))

theorem mem_add {a b : Congruence} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.add b).mem (x + y) := by
  rcases hx with ⟨haBot, ka, rfl⟩
  rcases hy with ⟨hbBot, kb, rfl⟩
  unfold add
  simp only [haBot, hbBot, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a.modulus b.modulus
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_right a.modulus b.modulus
  apply mem_norm
  refine ⟨ka * (qa : Int) + kb * (qb : Int), ?_⟩
  have hqaI : (a.modulus : Int) = (Nat.gcd a.modulus b.modulus : Int) * (qa : Int) := by
    exact_mod_cast hqa
  have hqbI : (b.modulus : Int) = (Nat.gcd a.modulus b.modulus : Int) * (qb : Int) := by
    exact_mod_cast hqb
  rw [hqaI, hqbI]
  have h1 : ka * ((Nat.gcd a.modulus b.modulus : Int) * (qa : Int)) =
      (ka * (qa : Int)) * (Nat.gcd a.modulus b.modulus : Int) := by
    rw [Int.mul_comm (Nat.gcd a.modulus b.modulus : Int) (qa : Int), ← Int.mul_assoc]
  have h2 : kb * ((Nat.gcd a.modulus b.modulus : Int) * (qb : Int)) =
      (kb * (qb : Int)) * (Nat.gcd a.modulus b.modulus : Int) := by
    rw [Int.mul_comm (Nat.gcd a.modulus b.modulus : Int) (qb : Int), ← Int.mul_assoc]
  rw [Int.add_mul, ← h1, ← h2]
  omega

/-- Sound congruence subtraction: `(a₁ℤ + b₁) - (a₂ℤ + b₂) = gcd(a₁, a₂)ℤ + (b₁ - b₂)`. -/
def sub (a b : Congruence) : Congruence :=
  if a.isBot || b.isBot then bot
  else norm (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int))

theorem mem_sub {a b : Congruence} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.sub b).mem (x - y) := by
  rcases hx with ⟨haBot, ka, rfl⟩
  rcases hy with ⟨hbBot, kb, rfl⟩
  unfold sub
  simp only [haBot, hbBot, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a.modulus b.modulus
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_right a.modulus b.modulus
  apply mem_norm
  refine ⟨ka * (qa : Int) - kb * (qb : Int), ?_⟩
  have hqaI : (a.modulus : Int) = (Nat.gcd a.modulus b.modulus : Int) * (qa : Int) := by
    exact_mod_cast hqa
  have hqbI : (b.modulus : Int) = (Nat.gcd a.modulus b.modulus : Int) * (qb : Int) := by
    exact_mod_cast hqb
  rw [hqaI, hqbI]
  have h1 : ka * ((Nat.gcd a.modulus b.modulus : Int) * (qa : Int)) =
      (ka * (qa : Int)) * (Nat.gcd a.modulus b.modulus : Int) := by
    rw [Int.mul_comm (Nat.gcd a.modulus b.modulus : Int) (qa : Int), ← Int.mul_assoc]
  have h2 : kb * ((Nat.gcd a.modulus b.modulus : Int) * (qb : Int)) =
      (kb * (qb : Int)) * (Nat.gcd a.modulus b.modulus : Int) := by
    rw [Int.mul_comm (Nat.gcd a.modulus b.modulus : Int) (qb : Int), ← Int.mul_assoc]
  rw [Int.sub_mul, ← h1, ← h2]
  omega

/-- Sound congruence multiplication (IKOS rule):
    `(a₁ℤ + b₁) * (a₂ℤ + b₂) ⊆ gcd(a₁a₂, a₁b₂, a₂b₁)ℤ + b₁b₂`. -/
def mul (a b : Congruence) : Congruence :=
  if a.isBot || b.isBot then bot
  else
    let m := Nat.gcd (a.modulus * b.modulus) (Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem))
    norm m ((a.rem : Int) * (b.rem : Int))

theorem mem_mul {a b : Congruence} {x y : Int}
    (hx : a.mem x) (hy : b.mem y) : (a.mul b).mem (x * y) := by
  rcases hx with ⟨haBot, ka, rfl⟩
  rcases hy with ⟨hbBot, kb, rfl⟩
  unfold mul
  simp only [haBot, hbBot, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  let m := Nat.gcd (a.modulus * b.modulus) (Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem))
  have hd1 : m ∣ a.modulus * b.modulus := Nat.gcd_dvd_left _ _
  have hd23 : m ∣ Nat.gcd (a.modulus * b.rem) (b.modulus * a.rem) := Nat.gcd_dvd_right _ _
  have hd2 : m ∣ a.modulus * b.rem := Nat.dvd_trans hd23 (Nat.gcd_dvd_left _ _)
  have hd3 : m ∣ b.modulus * a.rem := Nat.dvd_trans hd23 (Nat.gcd_dvd_right _ _)
  rcases hd1 with ⟨q1, hq1⟩
  rcases hd2 with ⟨q2, hq2⟩
  rcases hd3 with ⟨q3, hq3⟩
  have hq1I : (a.modulus : Int) * (b.modulus : Int) = (m : Int) * (q1 : Int) := by
    exact_mod_cast hq1
  have hq2I : (a.modulus : Int) * (b.rem : Int) = (m : Int) * (q2 : Int) := by
    exact_mod_cast hq2
  have hq3I : (b.modulus : Int) * (a.rem : Int) = (m : Int) * (q3 : Int) := by
    exact_mod_cast hq3
  apply mem_norm
  refine ⟨ka * kb * (q1 : Int) + ka * (q2 : Int) + kb * (q3 : Int), ?_⟩
  have hExpand :
      (ka * (a.modulus : Int) + (a.rem : Int)) * (kb * (b.modulus : Int) + (b.rem : Int)) =
      ka * kb * ((a.modulus : Int) * (b.modulus : Int)) +
      ka * ((a.modulus : Int) * (b.rem : Int)) +
      kb * ((b.modulus : Int) * (a.rem : Int)) +
      (a.rem : Int) * (b.rem : Int) := by
    have t1 : (ka * (a.modulus : Int) + (a.rem : Int)) * (kb * (b.modulus : Int) + (b.rem : Int)) =
        (ka * (a.modulus : Int)) * (kb * (b.modulus : Int)) +
        (ka * (a.modulus : Int)) * (b.rem : Int) +
        (a.rem : Int) * (kb * (b.modulus : Int)) +
        (a.rem : Int) * (b.rem : Int) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have t2 : (ka * (a.modulus : Int)) * (kb * (b.modulus : Int)) =
        ka * kb * ((a.modulus : Int) * (b.modulus : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (a.modulus : Int) kb (b.modulus : Int),
          Int.mul_comm (a.modulus : Int) kb, Int.mul_assoc kb (a.modulus : Int) (b.modulus : Int),
          ← Int.mul_assoc]
    have t3 : (ka * (a.modulus : Int)) * (b.rem : Int) =
        ka * ((a.modulus : Int) * (b.rem : Int)) := Int.mul_assoc _ _ _
    have t4 : (a.rem : Int) * (kb * (b.modulus : Int)) =
        kb * ((b.modulus : Int) * (a.rem : Int)) := by
      rw [Int.mul_comm (a.rem : Int) (kb * (b.modulus : Int)), Int.mul_assoc]
    rw [t1, t2, t3, t4]
  rw [hExpand, hq1I, hq2I, hq3I]
  have s1 : ka * kb * ((m : Int) * (q1 : Int)) = (ka * kb * (q1 : Int)) * (m : Int) := by
    rw [Int.mul_comm (m : Int) (q1 : Int), ← Int.mul_assoc]
  have s2 : ka * ((m : Int) * (q2 : Int)) = (ka * (q2 : Int)) * (m : Int) := by
    rw [Int.mul_comm (m : Int) (q2 : Int), ← Int.mul_assoc]
  have s3 : kb * ((m : Int) * (q3 : Int)) = (kb * (q3 : Int)) * (m : Int) := by
    rw [Int.mul_comm (m : Int) (q3 : Int), ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, ← s1, ← s2, ← s3]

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
  unfold join
  simp only [haBot, Bool.false_eq_true, ↓reduceIte]
  by_cases hbBot : b.isBot = true
  · simp only [hbBot, ↓reduceIte]
    exact ⟨haBot, ka, rfl⟩
  · have hbBotF : b.isBot = false := Bool.eq_false_iff.mpr hbBot
    simp only [hbBotF, Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int)).natAbs
    have hd : g ∣ a.modulus := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    rcases hd with ⟨q, hq⟩
    have hqI : (a.modulus : Int) = (g : Int) * (q : Int) := by exact_mod_cast hq
    apply mem_norm
    refine ⟨ka * (q : Int), ?_⟩
    rw [hqI, Int.mul_comm (g : Int) (q : Int), ← Int.mul_assoc]

theorem mem_join_right {a b : Congruence} {x : Int}
    (hx : b.mem x) : (a.join b).mem x := by
  rcases hx with ⟨hbBot, kb, rfl⟩
  unfold join
  by_cases haBot : a.isBot = true
  · simp only [haBot, ↓reduceIte]
    exact ⟨hbBot, kb, rfl⟩
  · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
    simp only [haBotF, hbBot, Bool.false_eq_true, ↓reduceIte]
    let g := Nat.gcd (Nat.gcd a.modulus b.modulus) ((a.rem : Int) - (b.rem : Int)).natAbs
    have hdb : g ∣ b.modulus := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hdd : g ∣ ((a.rem : Int) - (b.rem : Int)).natAbs := Nat.gcd_dvd_right _ _
    rcases hdb with ⟨qb, hqb⟩
    rcases hdd with ⟨qd, hqd⟩
    have hqbI : (b.modulus : Int) = (g : Int) * (qb : Int) := by exact_mod_cast hqb
    have hqdI : ((((a.rem : Int) - (b.rem : Int)).natAbs : Nat) : Int) = (g : Int) * (qd : Int) := by
      exact_mod_cast hqd
    apply mem_norm
    by_cases hle : (b.rem : Int) ≤ (a.rem : Int)
    · have hDiff : (b.rem : Int) - (a.rem : Int) = -((g : Int) * (qd : Int)) := by omega
      refine ⟨kb * (qb : Int) - (qd : Int), ?_⟩
      change kb * (b.modulus : Int) + (b.rem : Int) = (kb * (qb : Int) - (qd : Int)) * (g : Int) + (a.rem : Int)
      rw [hqbI, Int.sub_mul, Int.mul_comm (g : Int) (qb : Int), ← Int.mul_assoc,
          Int.mul_comm (qd : Int) (g : Int)]
      omega
    · have hDiff : (b.rem : Int) - (a.rem : Int) = (g : Int) * (qd : Int) := by omega
      refine ⟨kb * (qb : Int) + (qd : Int), ?_⟩
      change kb * (b.modulus : Int) + (b.rem : Int) = (kb * (qb : Int) + (qd : Int)) * (g : Int) + (a.rem : Int)
      rw [hqbI, Int.add_mul, Int.mul_comm (g : Int) (qb : Int), ← Int.mul_assoc,
          Int.mul_comm (qd : Int) (g : Int)]
      omega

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
  unfold disjointB at hd
  simp only [haBot, hbBot, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hd
  let g := Nat.gcd a.modulus b.modulus
  obtain ⟨qa, hqa⟩ := Nat.gcd_dvd_left a.modulus b.modulus
  obtain ⟨qb, hqb⟩ := Nat.gcd_dvd_right a.modulus b.modulus
  have hqaI : (a.modulus : Int) = (g : Int) * (qa : Int) := by exact_mod_cast hqa
  have hqbI : (b.modulus : Int) = (g : Int) * (qb : Int) := by exact_mod_cast hqb
  have hEq : (a.rem : Int) - (b.rem : Int) = (g : Int) * (kb * (qb : Int) - ka * (qa : Int)) := by
    have hDiff : (a.rem : Int) - (b.rem : Int) = kb * (b.modulus : Int) - ka * (a.modulus : Int) := by
      omega
    rw [hDiff, hqaI, hqbI, Int.mul_sub]
    have s1 : kb * ((g : Int) * (qb : Int)) = (g : Int) * (kb * (qb : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm kb (g : Int), Int.mul_assoc]
    have s2 : ka * ((g : Int) * (qa : Int)) = (g : Int) * (ka * (qa : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm ka (g : Int), Int.mul_assoc]
    rw [s1, s2]
  have hAbs : ((a.rem : Int) - (b.rem : Int)).natAbs =
      g * (kb * (qb : Int) - ka * (qa : Int)).natAbs := by
    rw [hEq, Int.natAbs_mul, Int.natAbs_natCast]
  have hMod : ((a.rem : Int) - (b.rem : Int)).natAbs % g = 0 := by
    rw [hAbs, Nat.mul_mod_right]
  exact hd hMod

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

theorem not_mem_bot (x : Int) : ¬ bot.mem x := by
  simp [bot, mem]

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

private theorem int_mul_nonneg_of_gt_neg {q m : Int} (hm : 0 < m) (hgt : -m < q * m) :
    0 ≤ q * m := by
  by_cases hq : 0 ≤ q
  · exact Int.mul_nonneg hq (Int.le_of_lt hm)
  · have hqLe : q ≤ -1 := by omega
    have hMul : q * m ≤ (-1) * m := Int.mul_le_mul_of_nonneg_right hqLe (Int.le_of_lt hm)
    have hNeg : (-1) * m = -m := by omega
    omega

/-- **Soundness of Granger's `IntervalCongruence.reduce`**:
    reduction never drops any concrete solution `x`. -/
theorem reduce_sound {ic : IntervalCongruence} {x : Int}
    (hx : ic.mem x) : ic.reduce.mem x := by
  rcases hx with ⟨hBot, hLo, hHi, hCongBot, k, hxEq⟩
  unfold reduce
  have hNotLt : ¬ (ic.hi < ic.lo) := by omega
  simp only [hBot, hCongBot, Bool.or_false, decide_eq_false_iff_not.mpr hNotLt,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hm : ic.cong.modulus = 0
  · have hmB : (ic.cong.modulus == 0) = true := beq_iff_eq.mpr hm
    simp only [hmB, ↓reduceIte]
    have hxR : x = (ic.cong.rem : Int) := by
      rw [hm] at hxEq
      simpa using hxEq
    have hIn : (decide (ic.lo ≤ (ic.cong.rem : Int)) && decide ((ic.cong.rem : Int) ≤ ic.hi)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [hIn, ↓reduceIte, mem]
    exact ⟨trivial, by omega, by omega, hCongBot, k, hxEq⟩
  · have hmB : (ic.cong.modulus == 0) = false := beq_false_of_ne hm
    simp only [hmB, Bool.false_eq_true, ↓reduceIte]
    have hmPos : (0 : Int) < (ic.cong.modulus : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hNe0 : (ic.cong.modulus : Int) ≠ 0 := Int.ne_of_gt hmPos
    have hLoModNN : 0 ≤ ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) :=
      Int.emod_nonneg _ hNe0
    have hLoModLt : ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) < (ic.cong.modulus : Int) :=
      Int.emod_lt_of_pos _ hmPos
    have hHiModNN : 0 ≤ (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) :=
      Int.emod_nonneg _ hNe0
    have hHiModLt : (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) < (ic.cong.modulus : Int) :=
      Int.emod_lt_of_pos _ hmPos
    -- Prove lo' ≤ x
    have hDivLo : (ic.cong.modulus : Int) * (((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) +
        ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) = (ic.cong.rem : Int) - ic.lo :=
      Int.mul_ediv_add_emod ((ic.cong.rem : Int) - ic.lo) (ic.cong.modulus : Int)
    have hDiffLo : x - (ic.lo + ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int)) =
        (k + ((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) * (ic.cong.modulus : Int) := by
      have hMul : (k + ((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) * (ic.cong.modulus : Int) =
          k * (ic.cong.modulus : Int) + (ic.cong.modulus : Int) * (((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) := by
        rw [Int.add_mul, Int.mul_comm (((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) (ic.cong.modulus : Int)]
      rw [hMul]
      omega
    have hLo' : ic.lo + ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) ≤ x := by
      have hGt : -(ic.cong.modulus : Int) <
          (k + ((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) * (ic.cong.modulus : Int) := by omega
      have hNN := int_mul_nonneg_of_gt_neg hmPos hGt
      omega
    -- Prove x ≤ hi'
    have hDivHi : (ic.cong.modulus : Int) * ((ic.hi - (ic.cong.rem : Int)) / (ic.cong.modulus : Int)) +
        (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) = ic.hi - (ic.cong.rem : Int) :=
      Int.mul_ediv_add_emod (ic.hi - (ic.cong.rem : Int)) (ic.cong.modulus : Int)
    have hDiffHi : (ic.hi - (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int)) - x =
        ((ic.hi - (ic.cong.rem : Int)) / (ic.cong.modulus : Int) - k) * (ic.cong.modulus : Int) := by
      have hMul : ((ic.hi - (ic.cong.rem : Int)) / (ic.cong.modulus : Int) - k) * (ic.cong.modulus : Int) =
          (ic.cong.modulus : Int) * ((ic.hi - (ic.cong.rem : Int)) / (ic.cong.modulus : Int)) - k * (ic.cong.modulus : Int) := by
        rw [Int.sub_mul, Int.mul_comm _ (ic.cong.modulus : Int)]
      rw [hMul]
      omega
    have hHi' : x ≤ ic.hi - (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) := by
      have hGt : -(ic.cong.modulus : Int) <
          ((ic.hi - (ic.cong.rem : Int)) / (ic.cong.modulus : Int) - k) * (ic.cong.modulus : Int) := by omega
      have hNN := int_mul_nonneg_of_gt_neg hmPos hGt
      omega
    have hNotEmpty : ¬ (ic.hi - (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) <
        ic.lo + ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int)) := by omega
    simp only [hNotEmpty, ↓reduceIte]
    split
    · next hSing =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSing
      refine ⟨rfl, hLo', hHi', ?_⟩
      rw [Congruence.mem_const]
      omega
    · exact ⟨rfl, hLo', hHi', hCongBot, k, hxEq⟩

/-- Reduction never introduces spurious solutions (`ic.reduce ⊆ ic`). -/
theorem reduce_subset {ic : IntervalCongruence} {x : Int}
    (hx : ic.reduce.mem x) : ic.mem x := by
  unfold reduce at hx
  split at hx
  · exact False.elim (not_mem_bot x hx)
  · next hNotTriv =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Int.not_lt] at hNotTriv
    rcases hNotTriv with ⟨⟨hBot, hCongBot⟩, hLe⟩
    split at hx
    · next hm =>
      dsimp only at hx
      split at hx
      · next hIn =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn
        simp only [mem] at hx
        rcases hx with ⟨_, hxLo, hxHi, hCong⟩
        exact ⟨hBot, by omega, by omega, hCong⟩
      · exact False.elim (not_mem_bot x hx)
    · next hm =>
      dsimp only at hx
      have hmNe : ic.cong.modulus ≠ 0 := fun h => hm (beq_iff_eq.mpr h)
      have hmPos : (0 : Int) < (ic.cong.modulus : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hmNe)
      have hNe0 : (ic.cong.modulus : Int) ≠ 0 := Int.ne_of_gt hmPos
      have hLoModNN : 0 ≤ ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) :=
        Int.emod_nonneg _ hNe0
      have hHiModNN : 0 ≤ (ic.hi - (ic.cong.rem : Int)) % (ic.cong.modulus : Int) :=
        Int.emod_nonneg _ hNe0
      split at hx
      · exact False.elim (not_mem_bot x hx)
      · split at hx
        · next hSing =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSing
          rcases hx with ⟨_, hxLo, hxHi, hConst⟩
          rw [Congruence.mem_const] at hConst
          have hDivLo : (ic.cong.modulus : Int) * (((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)) +
              ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) = (ic.cong.rem : Int) - ic.lo :=
            Int.mul_ediv_add_emod ((ic.cong.rem : Int) - ic.lo) (ic.cong.modulus : Int)
          have hxVal : x = ic.lo + ((ic.cong.rem : Int) - ic.lo) % (ic.cong.modulus : Int) := by omega
          refine ⟨hBot, by omega, by omega, hCongBot, -(((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int)), ?_⟩
          have hNegMul : (-(((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int))) * (ic.cong.modulus : Int) =
              -((ic.cong.modulus : Int) * (((ic.cong.rem : Int) - ic.lo) / (ic.cong.modulus : Int))) := by
            rw [Int.neg_mul, Int.mul_comm _ (ic.cong.modulus : Int)]
          rw [hNegMul]
          omega
        · simp only [mem] at hx
          rcases hx with ⟨_, hxLo, hxHi, hCong⟩
          exact ⟨hBot, by omega, by omega, hCong⟩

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

theorem pow2_one : isPow2 1 := ⟨0, rfl⟩

theorem pow2_two : isPow2 2 := ⟨1, rfl⟩

theorem pow2_ne_zero {n : Nat} (h : isPow2 n) : n ≠ 0 := by
  rcases h with ⟨k, rfl⟩
  exact Nat.ne_of_gt (Nat.two_pow_pos k)

theorem pow2_pos {n : Nat} (h : isPow2 n) : 0 < n :=
  Nat.pos_of_ne_zero (pow2_ne_zero h)

theorem pow2_mul {a b : Nat} (ha : isPow2 a) (hb : isPow2 b) : isPow2 (a * b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka + kb, (Nat.pow_add 2 ka kb).symm⟩

theorem pow2_dvd_or_dvd {a b : Nat} (ha : isPow2 a) (hb : isPow2 b) : a ∣ b ∨ b ∣ a := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  by_cases hle : ka ≤ kb
  · left
    exact ⟨2 ^ (kb - ka), by rw [← Nat.pow_add, Nat.add_sub_of_le hle]⟩
  · right
    exact ⟨2 ^ (ka - kb), by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]⟩

theorem pow2_gcd_eq_min {a b : Nat} (ha : isPow2 a) (hb : isPow2 b) :
    Nat.gcd a b = min a b := by
  rcases pow2_dvd_or_dvd ha hb with h1 | h2
  · have hle : a ≤ b := Nat.le_of_dvd (pow2_pos hb) h1
    rw [Nat.gcd_eq_left h1, Nat.min_eq_left hle]
  · have hle : b ≤ a := Nat.le_of_dvd (pow2_pos ha) h2
    rw [Nat.gcd_eq_right h2, Nat.min_eq_right hle]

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
    ∀ (fuel n acc k : Nat), exactLog2Aux fuel n acc = some k → n * 2 ^ acc = 2 ^ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n acc k h
    cases h
  | succ f ih =>
    intro n acc k h
    match n with
    | 1 =>
      simp only [exactLog2Aux, Option.some.injEq] at h
      subst h
      simp
    | 0 =>
      simp [exactLog2Aux] at h
    | m + 2 =>
      simp only [exactLog2Aux] at h
      split at h
      · next hEven =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEven
        have hRec := ih ((m + 2) / 2) (acc + 1) k h
        have hHalf : (m + 2) / 2 * 2 = m + 2 := by omega
        calc
          (m + 2) * 2 ^ acc = ((m + 2) / 2 * 2) * 2 ^ acc := by rw [hHalf]
          _ = (m + 2) / 2 * (2 * 2 ^ acc) := by rw [Nat.mul_assoc]
          _ = (m + 2) / 2 * 2 ^ (acc + 1) := by rw [Nat.pow_succ, Nat.mul_comm 2 (2 ^ acc)]
          _ = 2 ^ k := hRec
      · cases h

private theorem exactLog2Aux_complete :
    ∀ (k acc fuel : Nat), 2 ^ k ≤ fuel → exactLog2Aux fuel (2 ^ k) acc = some (k + acc) := by
  intro k
  induction k with
  | zero =>
    intro acc fuel hFuel
    cases fuel with
    | zero => simp at hFuel
    | succ f => simp [exactLog2Aux]
  | succ k ih =>
    intro acc fuel hFuel
    cases fuel with
    | zero =>
      have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      omega
    | succ f =>
      have hPow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hGe2 : 2 ≤ 2 ^ (k + 1) := by omega
      match hm : 2 ^ (k + 1) with
      | 0 => omega
      | 1 => omega
      | m + 2 =>
        have hEven : (m + 2) % 2 = 0 := by omega
        have hDiv : (m + 2) / 2 = 2 ^ k := by omega
        have hCond : (decide (m + 2 > 1) && ((m + 2) % 2 == 0)) = true := by
          simp [hEven]
        simp only [exactLog2Aux, hCond, ↓reduceIte, hDiv]
        have hFuel' : 2 ^ k ≤ f := by omega
        have hRec := ih (acc + 1) f hFuel'
        have hIdx : k + (acc + 1) = k + 1 + acc := by omega
        rw [hIdx] at hRec
        exact hRec

theorem exactLog2?_sound {n k : Nat} (h : exactLog2? n = some k) : n = 2 ^ k := by
  have := exactLog2Aux_sound n n 0 k h
  simpa using this

theorem exactLog2?_pow2 (k : Nat) : exactLog2? (2 ^ k) = some k := by
  unfold exactLog2?
  simpa using exactLog2Aux_complete k 0 (2 ^ k) (Nat.le_refl _)

theorem isPow2B_iff (n : Nat) : isPow2B n = true ↔ isPow2 n := by
  unfold isPow2B isPow2
  constructor
  · intro h
    cases hLog : exactLog2? n with
    | none => simp [hLog] at h
    | some k => exact ⟨k, exactLog2?_sound hLog⟩
  · rintro ⟨k, rfl⟩
    simp [exactLog2?_pow2]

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

theorem mem_ofNat (n : Nat) : (ofNat n).mem n := by
  unfold ofNat
  cases h : exactLog2? n with
  | none => trivial
  | some k => exact exactLog2?_sound h

theorem mem_mul {a b : Pow2Abs} {x y : Nat} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  cases a <;> cases b <;> simp only [mul, mem] at hx hy ⊢
  · subst hx; subst hy; exact (Nat.pow_add 2 _ _).symm
  · subst hx; exact pow2_mul ⟨_, rfl⟩ hy
  · subst hy; exact pow2_mul hx ⟨_, rfl⟩
  · exact pow2_mul hx hy

theorem mem_join_left {a b : Pow2Abs} {x : Nat} (hx : a.mem x) : (a.join b).mem x := by
  cases a with
  | bot => cases hx
  | exact k1 =>
    simp only [mem] at hx
    cases b with
    | bot => exact hx
    | exact k2 =>
      unfold join
      by_cases h : (k1 == k2) = true
      · simp [h, mem, hx]
      · simp [h, mem]; exact ⟨k1, hx⟩
    | anyPow2 => exact ⟨k1, hx⟩
    | top => trivial
  | anyPow2 =>
    simp only [mem] at hx
    cases b <;> simp [join, mem, hx]
  | top =>
    cases b <;> simp [join, mem]

theorem mem_join_right {a b : Pow2Abs} {x : Nat} (hx : b.mem x) : (a.join b).mem x := by
  cases b with
  | bot => cases hx
  | exact k2 =>
    simp only [mem] at hx
    cases a with
    | bot => exact hx
    | exact k1 =>
      unfold join
      by_cases h : (k1 == k2) = true
      · have hEq : k1 = k2 := beq_iff_eq.mp h
        simp [h, mem, hEq, hx]
      · simp [h, mem]; exact ⟨k2, hx⟩
    | anyPow2 => exact ⟨k2, hx⟩
    | top => trivial
  | anyPow2 =>
    simp only [mem] at hx
    cases a <;> simp [join, mem, hx]
  | top =>
    cases a <;> simp [join, mem]

theorem ne_zero_of_exact {k n : Nat} (h : (Pow2Abs.exact k).mem n) : n ≠ 0 :=
  pow2_ne_zero ⟨k, h⟩

theorem ne_zero_of_anyPow2 {n : Nat} (h : Pow2Abs.anyPow2.mem n) : n ≠ 0 :=
  pow2_ne_zero h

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
