import AIRLean.Fuzz.OpsExtDefs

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

theorem ivSub_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (I.sub J).Mem (a - b) := by
  rw [Rat.sub_eq_add_neg]
  exact ivPlus_mem ha (ivNeg_mem hb)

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

/-! ## Certified inverse-monotone checks (same pattern as `Check.logCheck_sound`) -/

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

/-! ## Exact rounding helpers & `roundEven_near` -/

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

/-! ## Fused elementwise DAG interval soundness (`evalDagNodeRaw_alg_mem`) -/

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

theorem ivMax_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (ivMax I J).Mem (max a b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  exact ⟨by simp only [ivMax]; grind, by simp only [ivMax]; grind⟩

theorem ivMin_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (ivMin I J).Mem (min a b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  exact ⟨by simp only [ivMin]; grind, by simp only [ivMin]; grind⟩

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

theorem ivWiden_mem {I : Iv} {a e : Rat} (ha : I.Mem a) (he : 0 ≤ e) :
    (ivWiden I e).Mem a := by
  obtain ⟨h1, h2⟩ := ha
  exact ⟨by simp only [ivWiden]; grind, by simp only [ivWiden]; grind⟩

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

end AIRLean.Fuzz
