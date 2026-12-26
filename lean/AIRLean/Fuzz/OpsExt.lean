import AIRLean.Fuzz.OpsExtDefs

/-!
# Soundness proofs for extended op coverage in `fuzzcheck` (`Fuzz/OpsExt`)

Proves interval arithmetic soundness (`ivPlus_mem`, `ivNeg_mem`, `ivCmul_mem`, `ivSub_mem`,
`ivInv_mem`, `ivDiv_mem`), inverse-monotone certified check soundness (`asinCheck_sound`..
`atanhCheck_sound`), round-to-nearest-even soundness (`roundEven_near`), and algebraic DAG
interval soundness (`evalDagNodeRaw_alg_mem`).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Interval arithmetic lemmas -/

theorem ivPlus_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (I.plus J).Mem (a + b) :=
  ⟨by obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; simp only [Iv.plus]; grind,
   by obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; simp only [Iv.plus]; grind⟩

theorem ivNeg_mem {I : Iv} {a : Rat} (ha : I.Mem a) : I.neg.Mem (-a) :=
  ⟨by obtain ⟨_, _⟩ := ha; simp only [Iv.neg]; grind,
   by obtain ⟨_, _⟩ := ha; simp only [Iv.neg]; grind⟩

private theorem mul_between_endpoints {l u x c : Rat} (hl : l ≤ x) (hu : x ≤ u) :
    min (l * c) (u * c) ≤ x * c ∧ x * c ≤ max (l * c) (u * c) := by
  by_cases hc : 0 ≤ c
  · have := Rat.mul_le_mul_of_nonneg_right hl hc; have := Rat.mul_le_mul_of_nonneg_right hu hc; grind
  · have hc' : 0 ≤ -c := by grind
    have m1 := Rat.mul_le_mul_of_nonneg_right hl hc'; have m2 := Rat.mul_le_mul_of_nonneg_right hu hc'
    simp only [Rat.mul_neg] at m1 m2; grind

theorem ivCmul_mem {I : Iv} {a : Rat} (c : Rat) (ha : I.Mem a) : (I.cmul c).Mem (c * a) := by
  unfold Iv.cmul; by_cases hc : 0 ≤ c <;> simp only [hc, ↓reduceIte]
  · exact ⟨Rat.mul_le_mul_of_nonneg_left ha.1 hc, Rat.mul_le_mul_of_nonneg_left ha.2 hc⟩
  · have hc' : 0 ≤ -c := by grind
    have k1 := Rat.mul_le_mul_of_nonneg_left ha.1 hc'; have k2 := Rat.mul_le_mul_of_nonneg_left ha.2 hc'
    simp only [Rat.neg_mul] at k1 k2; exact ⟨by grind, by grind⟩

theorem ivSub_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (I.sub J).Mem (a - b) := by
  rw [Rat.sub_eq_add_neg]; exact ivPlus_mem ha (ivNeg_mem hb)

private theorem inv_anti_of_mul_pos {a b : Rat} (habpos : 0 < a * b) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have ha0 : a ≠ 0 := by intro h; rw [h] at habpos; simp at habpos
  have hb0 : b ≠ 0 := by intro h; rw [h] at habpos; simp at habpos
  have h1 : 1 / b * (a * b) = a := by have := Rat.div_mul_cancel (a := (1 : Rat)) hb0; grind
  have h2 : 1 / a * (a * b) = b := by have := Rat.div_mul_cancel (a := (1 : Rat)) ha0; grind
  by_cases h : 1 / b ≤ 1 / a
  · exact h
  · have := Rat.mul_lt_mul_of_pos_right (show 1 / a < 1 / b by grind) habpos; grind

theorem ivInv_mem {I : Iv} {b : Rat} {K : Iv} (hb : I.Mem b) (h : ivInv I = some K) :
    K.Mem (1 / b) := by
  obtain ⟨h1, h2⟩ := hb; unfold ivInv at h; split at h
  · rename_i hpos; cases h
    exact ⟨inv_anti_of_mul_pos (Rat.mul_pos (by grind) (by grind)) h2,
           inv_anti_of_mul_pos (Rat.mul_pos hpos (by grind)) h1⟩
  · split at h
    · rename_i hneg; cases h
      exact ⟨inv_anti_of_mul_pos (by have := Rat.mul_pos (show 0 < -b by grind) (show 0 < -I.hi by grind); grind) h2,
             inv_anti_of_mul_pos (by have := Rat.mul_pos (show 0 < -I.lo by grind) (show 0 < -b by grind); grind) h1⟩
    · cases h

private theorem ivMul_mem_aux {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) :
    (ivMul I J).Mem (a * b) := by
  have hlo : (ivMul I J).lo ≤ min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := by
    unfold ivMul; simp [List.foldl]; grind
  have hhi : max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) ≤ (ivMul I J).hi := by
    unfold ivMul; simp [List.foldl]; grind
  have ⟨ma1, ma2⟩ := mul_between_endpoints (c := b) ha.1 ha.2
  have ⟨ml1, ml2⟩ := mul_between_endpoints (c := I.lo) hb.1 hb.2
  have ⟨mu1, mu2⟩ := mul_between_endpoints (c := I.hi) hb.1 hb.2
  rw [Rat.mul_comm J.lo I.lo, Rat.mul_comm J.hi I.lo, Rat.mul_comm b I.lo] at ml1 ml2
  rw [Rat.mul_comm J.lo I.hi, Rat.mul_comm J.hi I.hi, Rat.mul_comm b I.hi] at mu1 mu2
  exact ⟨by grind, by grind⟩

theorem ivDiv_mem {I J K : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) (h : ivDiv I J = some K) :
    K.Mem (a / b) := by
  unfold ivDiv at h; cases hR : ivInv J with
  | none => simp [hR] at h
  | some R =>
    simp [hR] at h; subst h
    rw [show a / b = a * (1 / b) by rw [Rat.div_def, Rat.div_def, Rat.one_mul]]
    exact ivMul_mem_aux ha (ivInv_mem hb hR)

/-! ## Certified inverse-monotone checks (unified via `invMonoCheck_sound`) -/

private theorem invMonoCheck_sound {fn : Rat → Option Iv} {inc : Bool} {dom : Prop} [Decidable dom]
    {y zl zh : Rat} {I : Iv} (h : invMonoCheck fn inc dom y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ dom ∧
    ∃ fl fh, fn zl = some fl ∧ fn zh = some fh ∧
      (if inc then fl.hi ≤ y ∧ y ≤ fh.lo else fh.hi ≤ y ∧ y ≤ fl.lo) := by
  cases inc <;> (unfold invMonoCheck at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; repeat' (first | cases h | split at h))
  · exact ⟨rfl, ‹_›, _, _, ‹_›, ‹_›, ‹_›⟩
  · exact ⟨rfl, ‹_›, _, _, ‹_›, ‹_›, ‹_›⟩

theorem asinCheck_sound {y zl zh : Rat} {I : Iv} (h : asinCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ -(piIv.lo / 2) ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo / 2 ∧
    ∃ sl sh, sinIv zl = some sl ∧ sinIv zh = some sh ∧ sl.hi ≤ y ∧ y ≤ sh.lo := by
  obtain ⟨rfl, ⟨h1, h2, h3⟩, sl, sh, hs1, hs2, hb⟩ := invMonoCheck_sound h
  exact ⟨rfl, h1, h2, h3, sl, sh, hs1, hs2, hb⟩

theorem acosCheck_sound {y zl zh : Rat} {I : Iv} (h : acosCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ 0 ≤ zl ∧ zl ≤ zh ∧ zh ≤ piIv.lo ∧
    ∃ cl ch, cosIv zl = some cl ∧ cosIv zh = some ch ∧ ch.hi ≤ y ∧ y ≤ cl.lo := by
  obtain ⟨rfl, ⟨h1, h2, h3⟩, cl, ch, hc1, hc2, hb⟩ := invMonoCheck_sound h
  exact ⟨rfl, h1, h2, h3, cl, ch, hc1, hc2, hb⟩

theorem atanCheck_sound {y zl zh : Rat} {I : Iv} (h : atanCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ -(piIv.lo / 2) < zl ∧ zl ≤ zh ∧ zh < piIv.lo / 2 ∧
    ∃ tl th, tanIv zl = some tl ∧ tanIv zh = some th ∧ tl.hi ≤ y ∧ y ≤ th.lo := by
  obtain ⟨rfl, ⟨h1, h2, h3⟩, tl, th, ht1, ht2, hb⟩ := invMonoCheck_sound h
  exact ⟨rfl, h1, h2, h3, tl, th, ht1, ht2, hb⟩

theorem asinhCheck_sound {y zl zh : Rat} {I : Iv} (h : asinhCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ zl ≤ zh ∧
    ∃ sl sh, sinhIv zl = some sl ∧ sinhIv zh = some sh ∧ sl.hi ≤ y ∧ y ≤ sh.lo := by
  obtain ⟨rfl, h1, sl, sh, hs1, hs2, hb⟩ := invMonoCheck_sound h
  exact ⟨rfl, h1, sl, sh, hs1, hs2, hb⟩

theorem acoshCheck_sound {y zl zh : Rat} {I : Iv} (h : acoshCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ 0 ≤ zl ∧ zl ≤ zh ∧
    ∃ cl ch, coshIv zl = some cl ∧ coshIv zh = some ch ∧ cl.hi ≤ y ∧ y ≤ ch.lo := by
  obtain ⟨rfl, ⟨h1, h2⟩, cl, ch, hc1, hc2, hb⟩ := invMonoCheck_sound h
  exact ⟨rfl, h1, h2, cl, ch, hc1, hc2, hb⟩

theorem atanhCheck_sound {y zl zh : Rat} {I : Iv} (h : atanhCheck y zl zh = some I) :
    I = ⟨zl, zh⟩ ∧ zl ≤ zh ∧
    ∃ tl th, tanhIv zl = some tl ∧ tanhIv zh = some th ∧ tl.hi ≤ y ∧ y ≤ th.lo := by
  obtain ⟨rfl, h1, tl, th, ht1, ht2, hb⟩ := invMonoCheck_sound h
  exact ⟨rfl, h1, tl, th, ht1, ht2, hb⟩

/-! ## Exact rounding (`roundEven_near`) & Fused DAG interval soundness -/

/-- **Round-to-nearest-even soundness:** `|roundEven q - q| ≤ 1/2`. -/
theorem roundEven_near (q : Rat) : 2 * ab ((roundEven q : Rat) - q) ≤ 1 := by
  have h1 := Rat.floor_le q; have h2 := Rat.lt_floor_add_one q
  push_cast at h2; unfold roundEven ab; dsimp only
  split
  · split <;> grind
  · split
    · push_cast; split <;> grind
    · split <;> (try push_cast) <;> split <;> grind

theorem ivAbs_mem {I : Iv} {a : Rat} (ha : I.Mem a) : (ivAbs I).Mem (ab a) := by
  obtain ⟨_, _⟩ := ha; unfold ivAbs ab; repeat' split <;> exact ⟨by grind, by grind⟩

theorem ivMax_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) : (ivMax I J).Mem (max a b) := by
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; unfold ivMax; exact ⟨by grind, by grind⟩

theorem ivMin_mem {I J : Iv} {a b : Rat} (ha : I.Mem a) (hb : J.Mem b) : (ivMin I J).Mem (min a b) := by
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; unfold ivMin; exact ⟨by grind, by grind⟩

theorem ivWhereGt0_mem {C A B : Iv} {c a b : Rat} (hc : C.Mem c) (ha : A.Mem a) (hb : B.Mem b) :
    (ivWhereGt0 C A B).Mem (if 0 < c then a else b) := by
  obtain ⟨_, _⟩ := hc; obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb
  unfold ivWhereGt0; repeat' split <;> exact ⟨by grind, by grind⟩

local macro "pop_arg" vals:ident v:ident hv:ident i:ident hok:ident : tactic =>
  `(tactic| (rcases $hv:ident : $vals:ident[$i:ident]? with _ | $v:ident
             focus simp [$hv:ident, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at $hok:ident
             simp only [$hv:ident, pure, Except.pure, bind, Except.bind] at $hok:ident))

local macro "dag_bin" nd:ident vals:ident hok:ident lookup:ident lem:ident : tactic =>
  `(tactic| (intro i0 i1 r0 r1 ha0 ha1 hr0 hr1; simp only [‹DagNode.op $nd:ident = _›, ha0, ha1] at $hok:ident
             pop_arg $vals v0 hv0 i0 $hok; pop_arg $vals v1 hv1 i1 $hok; cases $hok:ident
             exact $lem ($lookup hv0 hr0) ($lookup hv1 hr1)))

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
      vals[idx]? = some v → reals[idx]? = some r → v.Mem r := fun hv hr => by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hv
    obtain ⟨r', hr', hm⟩ := hvals _ hlt; rw [hr] at hr'; cases hr'; exact hm
  unfold evalDagNodeRaw at hok; dsimp only at hok
  split
  all_goals try trivial
  · intro i0 r0 ha0 hr0; simp only [‹nd.op = _›, ha0] at hok
    pop_arg vals v0 hv0 i0 hok; cases hok; exact ivAbs_mem (lookupMem hv0 hr0)
  · intro i0 r0 ha0 hr0; simp only [‹nd.op = _›, ha0] at hok
    pop_arg vals v0 hv0 i0 hok; cases hok; exact ivNeg_mem (lookupMem hv0 hr0)
  · dag_bin nd vals hok lookupMem ivPlus_mem
  · dag_bin nd vals hok lookupMem ivSub_mem
  · dag_bin nd vals hok lookupMem ivMul_mem_aux
  · dag_bin nd vals hok lookupMem ivMax_mem
  · dag_bin nd vals hok lookupMem ivMin_mem
  · intro i0 i1 i2 r0 r1 r2 ha0 ha1 ha2 hr0 hr1 hr2; simp only [‹nd.op = _›, ha0, ha1, ha2] at hok
    pop_arg vals v0 hv0 i0 hok; pop_arg vals v1 hv1 i1 hok; pop_arg vals v2 hv2 i2 hok; cases hok
    exact ivWhereGt0_mem (lookupMem hv0 hr0) (lookupMem hv1 hr1) (lookupMem hv2 hr2)

end AIRLean.Fuzz
