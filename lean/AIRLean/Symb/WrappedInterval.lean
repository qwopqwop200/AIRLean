/-!
# Wrapped Intervals over Modular Bit-Vectors (`Symb/WrappedInterval.lean`)

Formalization of Crab's `wrapped_interval.hpp` / Navas et al. (APLAS'12, *Signedness-Agnostic
Program Analysis: Precise Integer Bounds for Low-Level Code*) over `BitVec w`.

A wrapped interval `iv : WInt w` represents a clockwise modular arc `[iv.start, iv.stop]` on the
circle `ℤ / 2^w ℤ`, with explicit `isBot` and `isTop` flags. Membership `iv.mem x` is defined as
`(x - iv.start).toNat ≤ (iv.stop - iv.start).toNat` when neither `isBot` nor `isTop`.

## Main results
* Lattice & constant soundness: `WInt.mem_top`, `WInt.not_mem_bot`, `WInt.mem_const`
* Modular arithmetic soundness: `WInt.mem_add`, `WInt.mem_neg`, `WInt.mem_sub`
* Join, meet, and disjointness soundness: `WInt.mem_join_left`, `WInt.mem_join_right`,
  `WInt.mem_meet`, `WInt.mem_exactMeet_iff`, `WInt.disjointB_sound`
* Unsigned & signed limit-crossing characterizations: `WInt.not_crossUnsignedLimitB_mem_iff`,
  `WInt.not_crossSignedLimitB_mem_iff`
-/

namespace AIRLean.Symb

/-- Wrapped interval (clockwise modular arc) over `BitVec w`. -/
structure WInt (w : Nat) where
  start : BitVec w
  stop : BitVec w
  isBot : Bool := false
  isTop : Bool := false
  deriving DecidableEq, Repr, BEq

namespace WInt

/-- Top element covering every `x : BitVec w`. -/
def top (w : Nat) : WInt w := ⟨0#w, 0#w, false, true⟩

/-- Bottom (empty) element containing no `x : BitVec w`. -/
def bot (w : Nat) : WInt w := ⟨0#w, 0#w, true, false⟩

/-- Exact singleton wrapped interval `[c, c]`. -/
def const {w : Nat} (c : BitVec w) : WInt w := ⟨c, c, false, false⟩

/-- Non-empty clockwise arc `[a, b]` on `BitVec w`. -/
def mkArc {w : Nat} (a b : BitVec w) : WInt w := ⟨a, b, false, false⟩

/-- Clockwise modular arc containment predicate. -/
def mem {w : Nat} (iv : WInt w) (x : BitVec w) : Prop :=
  if iv.isBot then False
  else if iv.isTop then True
  else (x - iv.start).toNat ≤ (iv.stop - iv.start).toNat

/-- Decidable boolean membership check for `WInt`. -/
def memB {w : Nat} (iv : WInt w) (x : BitVec w) : Bool :=
  if iv.isBot then false
  else if iv.isTop then true
  else decide ((x - iv.start).toNat ≤ (iv.stop - iv.start).toNat)

theorem memB_iff {w : Nat} (iv : WInt w) (x : BitVec w) :
    iv.memB x = true ↔ iv.mem x := by
  unfold memB mem
  by_cases hb : iv.isBot = true
  · simp [hb]
  · by_cases ht : iv.isTop = true
    · simp [hb, ht]
    · simp [hb, ht]

/-- Span `(stop - start).toNat` of a non-bot, non-top arc (`0` for singleton, `2^w - 1` for full). -/
def span {w : Nat} (iv : WInt w) : Nat :=
  (iv.stop - iv.start).toNat

/-- Exact cardinality (number of elements) of a wrapped interval. -/
def card {w : Nat} (iv : WInt w) : Nat :=
  if iv.isBot then 0
  else if iv.isTop then 2 ^ w
  else iv.span + 1

theorem mem_top {w : Nat} (x : BitVec w) : (WInt.top w).mem x := by
  simp [WInt.top, WInt.mem]

theorem not_mem_bot {w : Nat} (x : BitVec w) : ¬ (WInt.bot w).mem x := by
  simp [WInt.bot, WInt.mem]

theorem mem_const {w : Nat} (c x : BitVec w) : (WInt.const c).mem x ↔ x = c := by
  simp only [WInt.const, WInt.mem, Bool.false_eq_true, ↓reduceIte, BitVec.sub_self,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.le_zero]
  constructor
  · intro h
    have h0 : x - c = 0#w := BitVec.eq_of_toNat_eq (by simpa using h)
    calc
      x = (x - c) + c := (BitVec.sub_add_cancel x c).symm
      _ = 0#w + c := by rw [h0]
      _ = c := by simp
  · intro h
    subst h
    simp

theorem mem_mkArc_start {w : Nat} (a b : BitVec w) : (mkArc a b).mem a := by
  simp [mkArc, mem]

theorem mem_mkArc_stop {w : Nat} (a b : BitVec w) : (mkArc a b).mem b := by
  simp [mkArc, mem]

/-! ### Core modular-arc helper lemmas -/

private theorem bv_add_neg_self {w : Nat} (a : BitVec w) : a + (-a) = 0#w := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem bv_neg_add_self {w : Nat} (a : BitVec w) : (-a) + a = 0#w := by
  rw [BitVec.add_comm, bv_add_neg_self]

private theorem bv_neg_sub {w : Nat} (a b : BitVec w) : -(a - b) = b - a := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem bv_sub_add_sub {w : Nat} (a b c : BitVec w) : (a - b) + (b - c) = a - c := by
  rw [BitVec.sub_eq_add_neg a b, BitVec.sub_eq_add_neg b c, BitVec.add_assoc,
      ← BitVec.add_assoc (-b) b (-c), bv_neg_add_self, BitVec.zero_add, ← BitVec.sub_eq_add_neg]

private theorem bv_add_sub_add {w : Nat} (x y a b : BitVec w) :
    (x + y) - (a + b) = (x - a) + (y - b) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg x a, BitVec.sub_eq_add_neg y b]
  ac_rfl

private theorem bv_neg_sub_neg {w : Nat} (a b : BitVec w) : (-a) - (-b) = b - a := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem bv_sub_sub_sub_right {w : Nat} (a b c : BitVec w) :
    (a - c) - (b - c) = a - b := by
  rw [BitVec.sub_eq_add_neg (a - c), bv_neg_sub, bv_sub_add_sub]

private theorem bv_sub_sub_sub_left {w : Nat} (a b c : BitVec w) :
    (a - b) - (a - c) = c - b := by
  rw [BitVec.sub_eq_add_neg (a - b), bv_neg_sub, BitVec.add_comm, bv_sub_add_sub]

private theorem toNat_add_of_lt {w : Nat} {u v : BitVec w} (h : u.toNat + v.toNat < 2 ^ w) :
    (u + v).toNat = u.toNat + v.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem toNat_sub_of_le' {w : Nat} {u v : BitVec w} (h : v.toNat ≤ u.toNat) :
    (u - v).toNat = u.toNat - v.toNat := by
  have hu : u.toNat < 2 ^ w := u.isLt
  have hv : v.toNat < 2 ^ w := v.isLt
  rw [BitVec.toNat_sub]
  have hEq : 2 ^ w - v.toNat + u.toNat = 2 ^ w + (u.toNat - v.toNat) := by omega
  rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Exact arc-containment condition: if `(inner.start - outer.start).toNat + inner.span ≤ outer.span`,
    then every element of `inner` belongs to `outer`. -/
def arcCoversB {w : Nat} (outer inner : WInt w) : Bool :=
  decide ((inner.start - outer.start).toNat + (inner.stop - inner.start).toNat ≤
          (outer.stop - outer.start).toNat)

theorem arcCoversB_sound {w : Nat} {outer inner : WInt w}
    (hoBot : outer.isBot = false) (hoTop : outer.isTop = false)
    (hiBot : inner.isBot = false) (hiTop : inner.isTop = false)
    (hCov : arcCoversB outer inner = true) {x : BitVec w}
    (hx : inner.mem x) : outer.mem x := by
  simp only [arcCoversB, decide_eq_true_eq] at hCov
  simp only [mem, hoBot, hoTop, hiBot, hiTop, Bool.false_eq_true, ↓reduceIte] at hx ⊢
  have hOuterLt : (outer.stop - outer.start).toNat < 2 ^ w := (outer.stop - outer.start).isLt
  have hSumLt : (x - inner.start).toNat + (inner.start - outer.start).toNat < 2 ^ w := by omega
  rw [← bv_sub_add_sub x inner.start outer.start, toNat_add_of_lt hSumLt]
  omega

/-! ### Modular arithmetic: `add`, `neg`, `sub` -/

/-- Sound wrapped-interval addition (`[a1, a2] + [b1, b2] = [a1 + b1, a2 + b2]` when spans do not
    overflow the circle, otherwise `top`). -/
def add {w : Nat} (a b : WInt w) : WInt w :=
  if a.isBot || b.isBot then bot w
  else if a.isTop || b.isTop then top w
  else
    let la := (a.stop - a.start).toNat
    let lb := (b.stop - b.start).toNat
    if la + lb + 1 < 2 ^ w then
      mkArc (a.start + b.start) (a.stop + b.stop)
    else
      top w

theorem mem_add {w : Nat} {a b : WInt w} {x y : BitVec w}
    (hx : a.mem x) (hy : b.mem y) : (a.add b).mem (x + y) := by
  unfold add
  by_cases haBot : a.isBot = true
  · simp [mem, haBot] at hx
  · by_cases hbBot : b.isBot = true
    · simp [mem, hbBot] at hy
    · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
      have hbBotF : b.isBot = false := Bool.eq_false_iff.mpr hbBot
      simp only [haBotF, hbBotF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hTop : (a.isTop || b.isTop) = true
      · simp only [hTop, ↓reduceIte]
        exact mem_top (x + y)
      · have hTopF : (a.isTop || b.isTop) = false := Bool.eq_false_iff.mpr hTop
        have haTopF : a.isTop = false := by cases h : a.isTop <;> simp_all
        have hbTopF : b.isTop = false := by cases h : b.isTop <;> simp_all
        simp only [hTopF, Bool.false_eq_true, ↓reduceIte]
        split
        · next hFit =>
          simp only [mem, haBotF, hbBotF, haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte] at hx hy
          simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte]
          rw [bv_add_sub_add x y a.start b.start, bv_add_sub_add a.stop b.stop a.start b.start]
          rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
          omega
        · exact mem_top (x + y)

/-- Sound wrapped-interval unary negation (`-[a1, a2] = [-a2, -a1]`). -/
def neg {w : Nat} (a : WInt w) : WInt w :=
  if a.isBot then bot w
  else if a.isTop then top w
  else mkArc (-a.stop) (-a.start)

theorem mem_neg {w : Nat} {a : WInt w} {x : BitVec w}
    (hx : a.mem x) : a.neg.mem (-x) := by
  unfold neg
  by_cases haBot : a.isBot = true
  · simp [mem, haBot] at hx
  · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
    simp only [haBotF, Bool.false_eq_true, ↓reduceIte]
    by_cases haTop : a.isTop = true
    · simp only [haTop, ↓reduceIte]
      exact mem_top (-x)
    · have haTopF : a.isTop = false := Bool.eq_false_iff.mpr haTop
      simp only [haTopF, Bool.false_eq_true, ↓reduceIte]
      simp only [mem, haBotF, haTopF, Bool.false_eq_true, ↓reduceIte] at hx
      simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte]
      have h1 : (-x) - (-a.stop) = (a.stop - a.start) - (x - a.start) := by
        rw [bv_neg_sub_neg, bv_sub_sub_sub_right]
      have h2 : (-a.start) - (-a.stop) = a.stop - a.start := bv_neg_sub_neg a.start a.stop
      rw [h1, h2, toNat_sub_of_le' hx]
      omega

/-- Sound wrapped-interval subtraction (`a - b = a + (-b)`). -/
def sub {w : Nat} (a b : WInt w) : WInt w :=
  a.add b.neg

theorem mem_sub {w : Nat} {a b : WInt w} {x y : BitVec w}
    (hx : a.mem x) (hy : b.mem y) : (a.sub b).mem (x - y) := by
  rw [BitVec.sub_eq_add_neg]
  exact mem_add hx (mem_neg hy)

/-! ### Optimal wrapped join -/

private def pickShorter {w : Nat} (a b : WInt w) (cand best : WInt w) : WInt w :=
  if arcCoversB cand a && arcCoversB cand b then
    if best.isTop || cand.span < best.span then cand else best
  else
    best

/-- Sound wrapped-interval join: selects the minimum-span clockwise arc among
    `{a, b, [a.start, b.stop], [b.start, a.stop]}` covering both `a` and `b`,
    falling back to `top w` if no proper arc covers both. -/
def join {w : Nat} (a b : WInt w) : WInt w :=
  if a.isBot then b
  else if b.isBot then a
  else if a.isTop || b.isTop then top w
  else
    let c1 := a
    let c2 := b
    let c3 := mkArc a.start b.stop
    let c4 := mkArc b.start a.stop
    let r1 := pickShorter a b c1 (top w)
    let r2 := pickShorter a b c2 r1
    let r3 := pickShorter a b c3 r2
    let r4 := pickShorter a b c4 r3
    if !r4.isTop && r4.span + 1 == 2 ^ w then top w else r4

private theorem pickShorter_sound_left {w : Nat} {a b cand best : WInt w}
    (haBot : a.isBot = false) (haTop : a.isTop = false)
    (hcBot : cand.isBot = false) (hcTop : cand.isTop = false)
    (hBest : ∀ x, a.mem x → best.mem x) :
    ∀ x, a.mem x → (pickShorter a b cand best).mem x := by
  intro x hx
  unfold pickShorter
  split
  · next hCov =>
    simp only [Bool.and_eq_true] at hCov
    split
    · exact arcCoversB_sound hcBot hcTop haBot haTop hCov.1 hx
    · exact hBest x hx
  · exact hBest x hx

private theorem pickShorter_sound_right {w : Nat} {a b cand best : WInt w}
    (hbBot : b.isBot = false) (hbTop : b.isTop = false)
    (hcBot : cand.isBot = false) (hcTop : cand.isTop = false)
    (hBest : ∀ x, b.mem x → best.mem x) :
    ∀ x, b.mem x → (pickShorter a b cand best).mem x := by
  intro x hx
  unfold pickShorter
  split
  · next hCov =>
    simp only [Bool.and_eq_true] at hCov
    split
    · exact arcCoversB_sound hcBot hcTop hbBot hbTop hCov.2 hx
    · exact hBest x hx
  · exact hBest x hx

theorem mem_join_left {w : Nat} {a b : WInt w} {x : BitVec w}
    (hx : a.mem x) : (a.join b).mem x := by
  unfold join
  by_cases haBot : a.isBot = true
  · simp [mem, haBot] at hx
  · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
    simp only [haBotF, Bool.false_eq_true, ↓reduceIte]
    by_cases hbBot : b.isBot = true
    · simp [hbBot, hx]
    · have hbBotF : b.isBot = false := Bool.eq_false_iff.mpr hbBot
      simp only [hbBotF, Bool.false_eq_true, ↓reduceIte]
      by_cases hTop : (a.isTop || b.isTop) = true
      · simp only [hTop, ↓reduceIte]
        exact mem_top x
      · have hTopF : (a.isTop || b.isTop) = false := Bool.eq_false_iff.mpr hTop
        have haTopF : a.isTop = false := by cases h : a.isTop <;> simp_all
        have hbTopF : b.isTop = false := by cases h : b.isTop <;> simp_all
        simp only [hTopF, Bool.false_eq_true, ↓reduceIte]
        have h0 : ∀ y, a.mem y → (top w).mem y := fun y _ => mem_top y
        have h1 := pickShorter_sound_left (b := b) haBotF haTopF haBotF haTopF h0
        have h2 := pickShorter_sound_left (b := b) haBotF haTopF hbBotF hbTopF h1
        have h3 := pickShorter_sound_left (b := b) (cand := mkArc a.start b.stop)
          haBotF haTopF rfl rfl h2
        have h4 := pickShorter_sound_left (b := b) (cand := mkArc b.start a.stop)
          haBotF haTopF rfl rfl h3
        split
        · exact mem_top x
        · exact h4 x hx

theorem mem_join_right {w : Nat} {a b : WInt w} {x : BitVec w}
    (hx : b.mem x) : (a.join b).mem x := by
  unfold join
  by_cases haBot : a.isBot = true
  · simp [haBot, hx]
  · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
    simp only [haBotF, Bool.false_eq_true, ↓reduceIte]
    by_cases hbBot : b.isBot = true
    · simp [mem, hbBot] at hx
    · have hbBotF : b.isBot = false := Bool.eq_false_iff.mpr hbBot
      simp only [hbBotF, Bool.false_eq_true, ↓reduceIte]
      by_cases hTop : (a.isTop || b.isTop) = true
      · simp only [hTop, ↓reduceIte]
        exact mem_top x
      · have hTopF : (a.isTop || b.isTop) = false := Bool.eq_false_iff.mpr hTop
        have haTopF : a.isTop = false := by cases h : a.isTop <;> simp_all
        have hbTopF : b.isTop = false := by cases h : b.isTop <;> simp_all
        simp only [hTopF, Bool.false_eq_true, ↓reduceIte]
        have h0 : ∀ y, b.mem y → (top w).mem y := fun y _ => mem_top y
        have h1 := pickShorter_sound_right (a := a) hbBotF hbTopF haBotF haTopF h0
        have h2 := pickShorter_sound_right (a := a) hbBotF hbTopF hbBotF hbTopF h1
        have h3 := pickShorter_sound_right (a := a) (cand := mkArc a.start b.stop)
          hbBotF hbTopF rfl rfl h2
        have h4 := pickShorter_sound_right (a := a) (cand := mkArc b.start a.stop)
          hbBotF hbTopF rfl rfl h3
        split
        · exact mem_top x
        · exact h4 x hx

/-! ### Disjointness, `exactMeet`, and sound single-arc `meet` -/

/-- Decidable disjointness test for wrapped intervals.
    Two non-empty, non-top arcs are disjoint iff neither contains the other's start point. -/
def disjointB {w : Nat} (a b : WInt w) : Bool :=
  if a.isBot || b.isBot then true
  else if a.isTop || b.isTop then false
  else !(a.memB b.start) && !(b.memB a.start)

private theorem inter_implies_start_in {w : Nat} {a1 a2 b1 b2 x : BitVec w}
    (ha : (x - a1).toNat ≤ (a2 - a1).toNat)
    (hb : (x - b1).toNat ≤ (b2 - b1).toNat) :
    ((a1 - b1).toNat ≤ (b2 - b1).toNat ∧ (x - a1).toNat ≤ (b2 - a1).toNat) ∨
    ((b1 - a1).toNat ≤ (a2 - a1).toNat ∧ (x - b1).toNat ≤ (a2 - b1).toNat) := by
  by_cases hle : (x - a1).toNat ≤ (x - b1).toNat
  · left
    have hD1 : (a1 - b1).toNat = (x - b1).toNat - (x - a1).toNat := by
      rw [← bv_sub_sub_sub_left x b1 a1, toNat_sub_of_le' hle]
    have hD2 : (b2 - a1).toNat = (b2 - b1).toNat - (a1 - b1).toNat := by
      rw [← bv_sub_sub_sub_right b2 a1 b1, toNat_sub_of_le' (by omega)]
    omega
  · right
    have hle' : (x - b1).toNat ≤ (x - a1).toNat := by omega
    have hD1 : (b1 - a1).toNat = (x - a1).toNat - (x - b1).toNat := by
      rw [← bv_sub_sub_sub_left x a1 b1, toNat_sub_of_le' hle']
    have hD2 : (a2 - b1).toNat = (a2 - a1).toNat - (b1 - a1).toNat := by
      rw [← bv_sub_sub_sub_right a2 b1 a1, toNat_sub_of_le' (by omega)]
    omega

/-- **Soundness of `WInt.disjointB`**:
    if `a.disjointB b = true`, then `a` and `b` share no common bit-vector `x`. -/
theorem disjointB_sound {w : Nat} {a b : WInt w}
    (hd : a.disjointB b = true) (x : BitVec w) :
    ¬ (a.mem x ∧ b.mem x) := by
  rintro ⟨hxa, hxb⟩
  unfold disjointB at hd
  by_cases haBot : a.isBot = true
  · simp [mem, haBot] at hxa
  · by_cases hbBot : b.isBot = true
    · simp [mem, hbBot] at hxb
    · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
      have hbBotF : b.isBot = false := Bool.eq_false_iff.mpr hbBot
      simp only [haBotF, hbBotF, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hd
      by_cases hTop : (a.isTop || b.isTop) = true
      · simp [hTop] at hd
      · have hTopF : (a.isTop || b.isTop) = false := Bool.eq_false_iff.mpr hTop
        have haTopF : a.isTop = false := by cases h : a.isTop <;> simp_all
        have hbTopF : b.isTop = false := by cases h : b.isTop <;> simp_all
        simp only [hTopF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true'] at hd
        have hNotBStart : ¬ a.mem b.start := by
          intro hm; rw [(memB_iff a b.start).mpr hm] at hd; cases hd.1
        have hNotAStart : ¬ b.mem a.start := by
          intro hm; rw [(memB_iff b a.start).mpr hm] at hd; cases hd.2
        simp only [mem, haBotF, hbBotF, haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte] at hxa hxb hNotBStart hNotAStart
        rcases inter_implies_start_in hxa hxb with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hNotAStart h1
        · exact hNotBStart h2

/-- Exact intersection of two wrapped intervals, returning 0, 1, or 2 disjoint clockwise arcs
    whose union equals `a ∩ b`. -/
def exactMeet {w : Nat} (a b : WInt w) : List (WInt w) :=
  if a.isBot || b.isBot then []
  else if a.isTop then [b]
  else if b.isTop then [a]
  else if arcCoversB b a then [a]
  else if arcCoversB a b then [b]
  else
    let bInA := a.memB b.start
    let aInB := b.memB a.start
    if bInA && aInB then
      [mkArc a.start b.stop, mkArc b.start a.stop]
    else if aInB then
      [mkArc a.start b.stop]
    else if bInA then
      [mkArc b.start a.stop]
    else
      []

private theorem mem_subarc_left {w : Nat} {a b : WInt w}
    (haBot : a.isBot = false) (haTop : a.isTop = false)
    (hbBot : b.isBot = false) (hbTop : b.isTop = false)
    (hNotCov : arcCoversB b a = false)
    (hAInB : b.memB a.start = true)
    {x : BitVec w} (hx : (mkArc a.start b.stop).mem x) :
    a.mem x ∧ b.mem x := by
  have hAB : b.mem a.start := (memB_iff b a.start).mp hAInB
  simp only [mem, haBot, haTop, hbBot, hbTop, Bool.false_eq_true, ↓reduceIte] at hAB ⊢
  simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte] at hx
  simp only [arcCoversB, decide_eq_false_iff_not, Nat.not_le] at hNotCov
  have hSpan : (b.stop - a.start).toNat = (b.stop - b.start).toNat - (a.start - b.start).toNat := by
    rw [← bv_sub_sub_sub_right b.stop a.start b.start, toNat_sub_of_le' hAB]
  have hInA : (x - a.start).toNat ≤ (a.stop - a.start).toNat := by omega
  have hInB : (x - b.start).toNat ≤ (b.stop - b.start).toNat := by
    have hBLt : (b.stop - b.start).toNat < 2 ^ w := (b.stop - b.start).isLt
    rw [← bv_sub_add_sub x a.start b.start, toNat_add_of_lt (by omega)]
    omega
  exact ⟨hInA, hInB⟩

private theorem mem_subarc_right {w : Nat} {a b : WInt w}
    (haBot : a.isBot = false) (haTop : a.isTop = false)
    (hbBot : b.isBot = false) (hbTop : b.isTop = false)
    (hNotCov : arcCoversB a b = false)
    (hBInA : a.memB b.start = true)
    {x : BitVec w} (hx : (mkArc b.start a.stop).mem x) :
    a.mem x ∧ b.mem x := by
  have h := mem_subarc_left hbBot hbTop haBot haTop hNotCov hBInA hx
  exact ⟨h.2, h.1⟩

/-- Exactness of `WInt.exactMeet`: `x` lies in some arc of `a.exactMeet b` iff `a.mem x ∧ b.mem x`. -/
theorem mem_exactMeet_iff {w : Nat} (a b : WInt w) (x : BitVec w) :
    (∃ iv ∈ a.exactMeet b, iv.mem x) ↔ a.mem x ∧ b.mem x := by
  unfold exactMeet
  by_cases haBot : a.isBot = true
  · simp [mem, haBot]
  · by_cases hbBot : b.isBot = true
    · simp [mem, hbBot]
    · have haBotF : a.isBot = false := Bool.eq_false_iff.mpr haBot
      have hbBotF : b.isBot = false := Bool.eq_false_iff.mpr hbBot
      simp only [haBotF, hbBotF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases haTop : a.isTop = true
      · simp [mem, haBotF, haTop]
      · by_cases hbTop : b.isTop = true
        · simp [mem, haTop, hbBotF, hbTop]
        · have haTopF : a.isTop = false := Bool.eq_false_iff.mpr haTop
          have hbTopF : b.isTop = false := Bool.eq_false_iff.mpr hbTop
          simp only [haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte]
          by_cases hCovBA : arcCoversB b a = true
          · simp only [hCovBA, ↓reduceIte, List.mem_singleton, exists_eq_left]
            exact ⟨fun h => ⟨h, arcCoversB_sound hbBotF hbTopF haBotF haTopF hCovBA h⟩,
                   fun h => h.1⟩
          · have hCovBAF : arcCoversB b a = false := Bool.eq_false_iff.mpr hCovBA
            simp only [hCovBAF, Bool.false_eq_true, ↓reduceIte]
            by_cases hCovAB : arcCoversB a b = true
            · simp only [hCovAB, ↓reduceIte, List.mem_singleton, exists_eq_left]
              exact ⟨fun h => ⟨arcCoversB_sound haBotF haTopF hbBotF hbTopF hCovAB h, h⟩,
                     fun h => h.2⟩
            · have hCovABF : arcCoversB a b = false := Bool.eq_false_iff.mpr hCovAB
              simp only [hCovABF, Bool.false_eq_true, ↓reduceIte]
              cases hBInA : a.memB b.start <;> cases hAInB : b.memB a.start
              · -- disjoint
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
                  false_and, exists_false, false_iff]
                intro ⟨hxa, hxb⟩
                simp only [mem, haBotF, hbBotF, haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte] at hxa hxb
                rcases inter_implies_start_in hxa hxb with ⟨h1, _⟩ | ⟨h2, _⟩
                · have : b.memB a.start = true := (memB_iff b a.start).mpr (by
                    simp only [mem, hbBotF, hbTopF, Bool.false_eq_true, ↓reduceIte]; exact h1)
                  rw [this] at hAInB; cases hAInB
                · have : a.memB b.start = true := (memB_iff a b.start).mpr (by
                    simp only [mem, haBotF, haTopF, Bool.false_eq_true, ↓reduceIte]; exact h2)
                  rw [this] at hBInA; cases hBInA
              · -- aInB = true, bInA = false
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
                  exists_eq_left]
                constructor
                · exact mem_subarc_left haBotF haTopF hbBotF hbTopF hCovBAF hAInB
                · rintro ⟨hxa, hxb⟩
                  simp only [mem, haBotF, hbBotF, haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte] at hxa hxb
                  rcases inter_implies_start_in hxa hxb with ⟨_, h1⟩ | ⟨h2, _⟩
                  · simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte]; exact h1
                  · have : a.memB b.start = true := (memB_iff a b.start).mpr (by
                      simp only [mem, haBotF, haTopF, Bool.false_eq_true, ↓reduceIte]; exact h2)
                    rw [this] at hBInA; cases hBInA
              · -- bInA = true, aInB = false
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
                  exists_eq_left]
                constructor
                · exact mem_subarc_right haBotF haTopF hbBotF hbTopF hCovABF hBInA
                · rintro ⟨hxa, hxb⟩
                  simp only [mem, haBotF, hbBotF, haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte] at hxa hxb
                  rcases inter_implies_start_in hxa hxb with ⟨h1, _⟩ | ⟨_, h2⟩
                  · have : b.memB a.start = true := (memB_iff b a.start).mpr (by
                      simp only [mem, hbBotF, hbTopF, Bool.false_eq_true, ↓reduceIte]; exact h1)
                    rw [this] at hAInB; cases hAInB
                  · simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte]; exact h2
              · -- both true: two disjoint intersection arcs
                simp only [Bool.and_self, ↓reduceIte, List.mem_cons, List.mem_singleton,
                  List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
                constructor
                · rintro (h1 | h2)
                  · exact mem_subarc_left haBotF haTopF hbBotF hbTopF hCovBAF hAInB h1
                  · exact mem_subarc_right haBotF haTopF hbBotF hbTopF hCovABF hBInA h2
                · rintro ⟨hxa, hxb⟩
                  simp only [mem, haBotF, hbBotF, haTopF, hbTopF, Bool.false_eq_true, ↓reduceIte] at hxa hxb
                  rcases inter_implies_start_in hxa hxb with ⟨_, h1⟩ | ⟨_, h2⟩
                  · exact Or.inl (by simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte]; exact h1)
                  · exact Or.inr (by simp only [mkArc, mem, Bool.false_eq_true, ↓reduceIte]; exact h2)

/-- Sound single-interval meet over-approximating `a ∩ b` (exact in all cases except 2-arc
    overlap, where it picks the smaller of `a` and `b`). -/
def meet {w : Nat} (a b : WInt w) : WInt w :=
  match a.exactMeet b with
  | [] => bot w
  | [iv] => iv
  | _ => if a.span ≤ b.span then a else b

theorem mem_meet {w : Nat} {a b : WInt w} {x : BitVec w}
    (ha : a.mem x) (hb : b.mem x) : (a.meet b).mem x := by
  have hEx : ∃ iv ∈ a.exactMeet b, iv.mem x := (mem_exactMeet_iff a b x).mpr ⟨ha, hb⟩
  unfold meet
  cases hM : a.exactMeet b with
  | nil =>
    rw [hM] at hEx
    rcases hEx with ⟨_, hNil, _⟩
    cases hNil
  | cons iv rest =>
    cases rest with
    | nil =>
      rw [hM] at hEx
      rcases hEx with ⟨iv', hMem, hIx⟩
      simp only [List.mem_singleton] at hMem
      subst hMem
      exact hIx
    | cons _ _ =>
      dsimp only
      split
      · exact ha
      · exact hb

/-! ### Unsigned and signed limit-crossing predicates -/

/-- Returns `true` iff `iv` crosses the unsigned wrap boundary `2^w - 1 -> 0` (or is `top`).
    When `false` and `!iv.isBot`, `iv` is a contiguous unsigned interval `[start.toNat, stop.toNat]`. -/
def crossUnsignedLimitB {w : Nat} (iv : WInt w) : Bool :=
  if iv.isBot then false
  else if iv.isTop then true
  else decide (iv.stop.toNat < iv.start.toNat)

/-- Returns `true` iff `iv` crosses the signed wrap boundary `2^(w-1) - 1 -> -2^(w-1)` (or is `top`).
    When `false` and `!iv.isBot`, `iv` is a contiguous signed interval `[start.toInt, stop.toInt]`. -/
def crossSignedLimitB {w : Nat} (iv : WInt w) : Bool :=
  if iv.isBot then false
  else if iv.isTop then true
  else decide (iv.stop.toInt < iv.start.toInt)

/-- When a non-bot wrapped interval does not cross the unsigned limit, modular containment is
    exact unsigned interval containment `start.toNat ≤ x.toNat ≤ stop.toNat`. -/
theorem not_crossUnsignedLimitB_mem_iff {w : Nat} {iv : WInt w}
    (hBot : iv.isBot = false) (hNoCross : iv.crossUnsignedLimitB = false) (x : BitVec w) :
    iv.mem x ↔ iv.start.toNat ≤ x.toNat ∧ x.toNat ≤ iv.stop.toNat := by
  unfold crossUnsignedLimitB at hNoCross
  simp only [hBot, Bool.false_eq_true, ↓reduceIte] at hNoCross
  by_cases hTop : iv.isTop = true
  · simp [hTop] at hNoCross
  · have hTopF : iv.isTop = false := Bool.eq_false_iff.mpr hTop
    simp only [hTopF, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Nat.not_lt] at hNoCross
    simp only [mem, hBot, hTopF, Bool.false_eq_true, ↓reduceIte]
    rw [toNat_sub_of_le' hNoCross]
    have hxLt : x.toNat < 2 ^ w := x.isLt
    have hsLt : iv.start.toNat < 2 ^ w := iv.start.isLt
    have htLt : iv.stop.toNat < 2 ^ w := iv.stop.isLt
    constructor
    · intro hMem
      by_cases hge : iv.start.toNat ≤ x.toNat
      · rw [toNat_sub_of_le' hge] at hMem
        omega
      · rw [BitVec.toNat_sub] at hMem
        have hWrap : (2 ^ w - iv.start.toNat + x.toNat) % 2 ^ w =
            2 ^ w - iv.start.toNat + x.toNat := by
          apply Nat.mod_eq_of_lt
          omega
        rw [hWrap] at hMem
        omega
    · rintro ⟨h1, h2⟩
      rw [toNat_sub_of_le' h1]
      omega

private theorem toNat_sub_intMin_eq {w : Nat} (hw : 0 < w) (x : BitVec w) :
    ((x - BitVec.intMin w).toNat : Int) = x.toInt + (2 ^ (w - 1) : Int) := by
  have hPow : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hMin : (BitVec.intMin w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_intMin]
    have hlt : 2 ^ (w - 1) < 2 ^ w := by
      have hp : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
      omega
    exact Nat.mod_eq_of_lt hlt
  have hCastPow : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by
    rw [Int.natCast_pow]; rfl
  have hCastPowW : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by
    rw [Int.natCast_pow]; rfl
  have hPowI : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast hPow
  have hxLt : x.toNat < 2 ^ w := x.isLt
  rw [BitVec.toNat_sub, hMin, BitVec.toInt_eq_toNat_cond]
  split
  · next hLo =>
    have hMod : (2 ^ w - 2 ^ (w - 1) + x.toNat) % 2 ^ w = 2 ^ (w - 1) + x.toNat := by
      have : 2 ^ w - 2 ^ (w - 1) + x.toNat = 2 ^ (w - 1) + x.toNat := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hMod]
    omega
  · next hHi =>
    have hMod : (2 ^ w - 2 ^ (w - 1) + x.toNat) % 2 ^ w = x.toNat - 2 ^ (w - 1) := by
      have hEq : 2 ^ w - 2 ^ (w - 1) + x.toNat = 2 ^ w + (x.toNat - 2 ^ (w - 1)) := by omega
      rw [hEq, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hMod]
    omega

/-- When a non-bot wrapped interval does not cross the signed limit, modular containment is
    exact signed interval containment `start.toInt ≤ x.toInt ≤ stop.toInt`. -/
theorem not_crossSignedLimitB_mem_iff {w : Nat} {iv : WInt w}
    (hBot : iv.isBot = false) (hNoCross : iv.crossSignedLimitB = false) (x : BitVec w) :
    iv.mem x ↔ iv.start.toInt ≤ x.toInt ∧ x.toInt ≤ iv.stop.toInt := by
  unfold crossSignedLimitB at hNoCross
  simp only [hBot, Bool.false_eq_true, ↓reduceIte] at hNoCross
  by_cases hTop : iv.isTop = true
  · simp [hTop] at hNoCross
  · have hTopF : iv.isTop = false := Bool.eq_false_iff.mpr hTop
    simp only [hTopF, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Int.not_lt] at hNoCross
    by_cases hw : w = 0
    · subst hw
      have hx0 : x = 0#0 := Subsingleton.elim x 0#0
      have hs0 : iv.start = 0#0 := Subsingleton.elim iv.start 0#0
      have ht0 : iv.stop = 0#0 := Subsingleton.elim iv.stop 0#0
      simp [mem, hBot, hTopF, hx0, hs0, ht0]
    · have hwPos : 0 < w := Nat.pos_of_ne_zero hw
      let iv' : WInt w := mkArc (iv.start - BitVec.intMin w) (iv.stop - BitVec.intMin w)
      have hShiftStart := toNat_sub_intMin_eq hwPos iv.start
      have hShiftStop := toNat_sub_intMin_eq hwPos iv.stop
      have hShiftX := toNat_sub_intMin_eq hwPos x
      have hNoCross' : iv'.crossUnsignedLimitB = false := by
        simp only [iv', mkArc, crossUnsignedLimitB, Bool.false_eq_true, ↓reduceIte,
          decide_eq_false_iff_not, Nat.not_lt]
        omega
      have hMemEq : iv.mem x ↔ iv'.mem (x - BitVec.intMin w) := by
        simp only [iv', mkArc, mem, hBot, hTopF, Bool.false_eq_true, ↓reduceIte]
        rw [bv_sub_sub_sub_right x iv.start (BitVec.intMin w),
            bv_sub_sub_sub_right iv.stop iv.start (BitVec.intMin w)]
      rw [hMemEq, not_crossUnsignedLimitB_mem_iff rfl hNoCross' (x - BitVec.intMin w)]
      simp only [iv', mkArc]
      omega

end WInt

end AIRLean.Symb
