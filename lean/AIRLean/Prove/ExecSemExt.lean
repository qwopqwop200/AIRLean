import AIRLean.Prove.ExecSemCore

/-!
# Prove mode symbolic step simulation: external intrinsics and simdgroup_matrix
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

theorem wp_clampToWidth (e : SEnv) {vw w2 : Nat} (hw2 : 0 < w2) (hlt : w2 < vw) (ds : Bool)
    (v : Arg) {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' →
      r.val e.V w2 = BitVec.ofInt w2 (max (if ds then -(2 ^ (w2 - 1) : Int) else 0)
        (min (if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1) (v.val e.V vw).toInt))) → Q r s') :
    Wp (clampToWidth vw w2 ds v) s Q := by
  unfold clampToWidth
  refine wp_bind (wp_cmp e (by decide) fun ltLo s1 h1 v1 =>
    wp_bind (wp_ite e fun c1 s2 h2 v2 =>
      wp_bind (wp_cmp e (by decide) fun gtHi s3 h3 v3 =>
        wp_bind (wp_ite e fun c2 s4 h4 v4 =>
          wp_extract e fun r s5 h5 v5 => k r s5 (h1.trans (h2.trans (h3.trans (h4.trans h5)))) fun g => ?_))))
  have g4 := g.mono h5
  have g3 := g4.mono h4
  have g2 := g3.mono h3
  have g1 := g2.mono h2
  have e5 := v5 g
  have e4 := v4 g4
  have e3 := v3 g3
  have e2 := v2 g2
  have e1 := v1 g1
  simp only [Node.sem, setWidth1] at e1 e3
  rw [e5, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt), e4, e3, e2, e1,
    BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
  exact IntObl.clampBits_eq hw2 hlt ds (v.val e.V vw)

theorem isLifetime_split {name : String} (h : isLifetime name = true) :
    name.startsWith "llvm.lifetime" = true ∧ ∃ dir rest, name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest := by
  unfold isLifetime at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i dir rest heq; exact ⟨dir, rest, heq⟩
  · cases h2

theorem c_lifetime_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {w as : Nat} {sz : UInt64} {off : Int}
    (h : isLifetime name = true) (has : as = 0 ∨ as = 4) :
    (Concrete.ops L ftz).call ctx name rty #[.int w sz, .ptr as ⟨0, off⟩] pm = .ok (none, pm) := by
  obtain ⟨_, dir, rest, hsp⟩ := isLifetime_split h
  have hval : (#[Val.int w sz, Val.ptr as ⟨0, off⟩]).mapM pm.val =
      .ok #[.int w sz, Val.ptr 0 ⟨0, off⟩] := by
    have hp : pm.val (.ptr as ⟨0, off⟩) = .ok (.ptr 0 ⟨0, off⟩) := by
      rcases has with rfl | rfl <;> (simp [Concrete.Priv.val, Concrete.Priv.loc, firstId]; rfl)
    have h1 : pm.val (.int w sz) = .ok (.int w sz) := rfl
    rw [Array.mapM_eq_mapM_toList]
    change (List.mapM pm.val [.int w sz, .ptr as ⟨0, off⟩]).map List.toArray = _
    simp only [List.mapM_cons, List.mapM_nil, h1, hp]; rfl
  simp only [Concrete.ops, hval, bind, Except.bind]
  have hcall : Concrete.call L ftz ctx name rty #[.int w sz, .ptr 0 ⟨0, off⟩] pm.mem =
      .ok (none, pm.mem) := by
    unfold Concrete.call
    simp only [hsp]
    have hlife : Concrete.lifetime pm.mem (dir == "start") sz ⟨0, off⟩ = .ok pm.mem := by
      unfold Concrete.lifetime; simp only [Mem.get?, firstId]; rfl
    change (do let x ← Concrete.lifetime pm.mem (dir == "start") sz ⟨0, off⟩; pure (none, x)) = _
    rw [hlife]; rfl
  rw [hcall]; rfl

private theorem ext_res {sv : SV} {v' : Val} {c : Code} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {svs : List SV} {pm : Concrete.Priv} {V : Nat → PBV}
    (hn : svs.all notPtr = true)
    (hc : (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm = .ok (some v', pm))
    (hv : SVOK V sv v') :
    svs.all notPtr = true ∧ ∃ v',
      (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm = .ok (some v', pm) ∧
      SVOK V sv v' :=
  ⟨hn, v', hc, hv⟩

private theorem fltIntr1_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr1 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr1 at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · cases h
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · split at h
          · cases h; exact ⟨rfl, fun _ => rfl⟩
          · split at h
            · cases h; exact ⟨rfl, fun _ => rfl⟩
            · cases h
  · cases h

private theorem fltIntr2_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr2 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr2 at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · cases h
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · split at h
          · cases h; exact ⟨rfl, fun _ => rfl⟩
          · split at h
            · cases h; exact ⟨rfl, fun _ => rfl⟩
            · split at h
              · cases h; exact ⟨rfl, fun _ => rfl⟩
              · cases h
  · cases h

private theorem fltIntr3_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr3 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr3 at h
  split at h
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · split at h
          · cases h; exact ⟨rfl, fun _ => rfl⟩
          · cases h
  · cases h

private theorem convWidth_of_some {t : String} {w : Nat} (h : convWidth? t = some w) :
    convWidth t = w := by
  simp [convWidth, h]

theorem wp_extConvertVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {sat : Bool} {dk dt sk : String} {svs : List SV} {s : SS}
    {Q : SV → SS → Prop} (hconv : convertOf name = some (sat, dk, dt, sk))
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extConvertVal c rty name sat dk dt sk svs) s Q := by
  unfold extConvertVal
  split
  · -- float -> float
    rename_i kf y
    split
    · rename_i ko hko
      refine wp_if_unsup fun _ => ?_
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V ko.bits) =
          Opq.evalA (.fconvert kf ko c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fconvert kf ko c.ftz) (fkind_bits_le ko) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (v1 g)
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_ff hconv hko _,
        by show Val.flt ko _ = Val.flt ko (u64 (r.val e.V ko.bits)); rw [hu]; rfl⟩
    · exact wp_unsup
  · -- int -> float
    rename_i sg w y
    split
    · rename_i ko hko
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨hsk, h0, hw⟩, _⟩ := hk
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V ko.bits) =
          Opq.evalA (.airItof (sk == "s") w ko c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .airItof (sk == "s") w ko c.ftz) (fkind_bits_le ko) hw hw hw (v1 g)
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_if hconv hko hsk h0 hw _,
        by show Val.flt ko _ = Val.flt ko (u64 (r.val e.V ko.bits)); rw [hu]; rfl⟩
    · exact wp_unsup
  · -- float -> int
    rename_i kf y _
    split
    · rename_i w hwdt
      have hwEq : convWidth dt = w := convWidth_of_some hwdt
      subst hwEq
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨hdk, h0, hw⟩, _⟩ := hk
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V (convWidth dt)) =
          Opq.evalA (.fsatI (dk == "s") (convWidth dt) kf c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fsatI (dk == "s") (convWidth dt) kf c.ftz) hw (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (v1 g)
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_fi hconv hdk hwdt h0 hw _,
        by show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt))); rw [hu]; rfl⟩
    · exact wp_unsup
  · -- int -> int
    rename_i w1 y _
    split
    · rename_i w2 hwdt
      have hwEq : convWidth dt = w2 := convWidth_of_some hwdt
      subst hwEq
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨⟨hdk, hsk⟩, h01, hw1⟩, h02, hw2⟩, _⟩ := hk
      have hcall := IntObl.call_convert_ii (L := c.L) (ftz := c.ftz) (ctx := ctx)
        (rty := rty) (pm := pm) hconv hdk hsk hwdt h01 hw1 h02 hw2 (y.val e.V w1)
      cases sat
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
        split
        · rename_i heq
          simp only [beq_iff_eq] at heq
          refine wp_pure (k _ s (SLe.refl s) fun _ => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
            show Val.int (convWidth dt) _ = Val.int (convWidth dt) (u64 (y.val e.V (convWidth dt)))
            subst heq
            congr 2
            cases sk == "s"
            · simp [IntSpec.ival, BitVec.ofInt_natCast]
            · simp [IntSpec.ival]⟩)
        · split
          · rename_i _ hlt
            cases hs : (sk == "s")
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine wp_bind (wp_zext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
              apply ext_res rfl
              · simp only [List.map, SV.toVal, List.toArray]; exact hcall
              · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
                rw [v1 g, hs]; simp [IntSpec.ival, BitVec.ofInt_natCast]
            · simp only [↓reduceIte]
              refine wp_bind (wp_sext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
              apply ext_res rfl
              · simp only [List.map, SV.toVal, List.toArray]; exact hcall
              · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
                rw [v1 g, hs]; simp only [IntSpec.ival, ↓reduceIte]
                congr 2
                -- signExtend is ofInt of toInt when w1 ≤ convWidth dt
                try (apply BitVec.eq_of_toInt_eq
                     rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
                     have h1 := @BitVec.le_two_mul_toInt w1 (y.val e.V w1)
                     have h2 := @BitVec.two_mul_toInt_lt w1 (y.val e.V w1)
                     have hp : (2 : Int) ^ w1 ≤ (2 : Int) ^ (convWidth dt) :=
                       Int.pow_le_pow_right (by omega) (by omega)
                     have heven : (2 : Int) ^ (convWidth dt) = 2 * (2 : Int) ^ (convWidth dt - 1) := by
                       rw [← Int.pow_succ', show convWidth dt - 1 + 1 = convWidth dt by omega]
                     have heven1 : (2 : Int) ^ w1 = 2 * (2 : Int) ^ (w1 - 1) := by
                       rw [← Int.pow_succ', show w1 - 1 + 1 = w1 by omega]
                     have hcast : ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt := by simp
                     rw [Int.bmod_eq_of_le (by rw [hcast]; omega) (by rw [hcast]; omega)])
          · rename_i hne hlt
            simp only [beq_iff_eq] at hne
            have hge : convWidth dt ≤ w1 := by omega
            refine wp_bind (wp_extract e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
            apply ext_res rfl
            · simp only [List.map, SV.toVal, List.toArray]; exact hcall
            · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
              rw [v1 g, ← BitVec.setWidth_eq_extractLsb' hge]
              congr 2
              cases sk == "s"
              · simp [IntSpec.ival, BitVec.ofInt_natCast]
              · simp only [IntSpec.ival, ↓reduceIte]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
                split
                · rw [← Int.natCast_emod, Int.toNat_natCast]
                · have hpow : (2 : Int) ^ convWidth dt ∣ (2 : Int) ^ w1 := by
                    refine ⟨(2 : Int) ^ (w1 - convWidth dt), ?_⟩
                    rw [← Int.pow_add, show convWidth dt + (w1 - convWidth dt) = w1 by omega]
                  have hmod : (((y.val e.V w1).toNat : Int) - (2 ^ w1 : Nat)) % (2 ^ convWidth dt : Int) =
                      ((y.val e.V w1).toNat : Int) % (2 ^ convWidth dt : Int) := by
                    rw [Int.sub_emod, show ((2 ^ w1 : Nat) : Int) = (2 : Int) ^ w1 by simp,
                      Int.emod_eq_zero_of_dvd hpow, Int.sub_zero, Int.emod_emod]
                  rw [show ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt by simp,
                    hmod, ← show ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt by simp,
                    ← Int.natCast_emod, Int.toNat_natCast]
      · simp only [↓reduceIte] at hcall ⊢
        have hlt_vw : convWidth dt < max w1 (convWidth dt) + 1 := by omega
        cases hs : (sk == "s")
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine wp_bind (wp_zext e fun yv s1 h1 v1 =>
            wp_bind (wp_clampToWidth e h02 hlt_vw (dk == "s") yv fun r s2 h2 v2 =>
              wp_pure (k _ s2 (h1.trans h2) fun g => ?_)))
          apply ext_res rfl
          · simp only [List.map, SV.toVal, List.toArray]; exact hcall
          · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
            rw [v2 g, v1 (g.mono h2), hs]
            have htoInt : ((y.val e.V w1).setWidth (max w1 (convWidth dt) + 1)).toInt =
                ((y.val e.V w1).toNat : Int) := by
              rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth_of_le (by omega)]
              have hylt := (y.val e.V w1).isLt
              have hp : 2 * 2 ^ w1 ≤ 2 ^ (max w1 (convWidth dt) + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm 2]
                exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_max_left ..))
              simp [show 2 * (y.val e.V w1).toNat < 2 ^ (max w1 (convWidth dt) + 1) by omega]
            rw [htoInt]; rfl
        · simp only [↓reduceIte]
          refine wp_bind (wp_sext e fun yv s1 h1 v1 =>
            wp_bind (wp_clampToWidth e h02 hlt_vw (dk == "s") yv fun r s2 h2 v2 =>
              wp_pure (k _ s2 (h1.trans h2) fun g => ?_)))
          apply ext_res rfl
          · simp only [List.map, SV.toVal, List.toArray]; exact hcall
          · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
            rw [v2 g, v1 (g.mono h2), hs, BitVec.toInt_signExtend_of_le (by omega)]
            rfl
    · exact wp_unsup
  · exact wp_unsup

theorem wp_extTailVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extTailVal c rty name svs) s Q := by
  unfold extTailVal
  split
  · rename_i sg mx w x w' y hmm
    refine wp_if_unsup fun hk => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
    obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
    have hcall := IntObl.call_minmax (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmm
      (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
    rw [IntObl.minmax_ite] at hcall
    cases sg <;> cases mx
    all_goals
      simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
      refine wp_bind (wp_cmp e (by decide) fun lt s1 h1 v1 => wp_bind (wp_ite e
        fun r s2 h2 v2 => wp_pure (k _ s2 (h1.trans h2) fun g =>
          ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
            have e1 := v1 (g.mono h2)
            have e2 := v2 g
            simp only [Node.sem, setWidth1] at e1
            show Val.int w _ = Val.int w (u64 (r.val e.V w))
            rw [e2, e1, BitVec.getLsbD_ofBool]
            simp only [decide_true, Bool.true_and]⟩)))
  · -- 1-op scalar float intrinsic
    rename_i _ kf x
    split
    · rename_i o ho
      refine wp_if_unsup fun hres => ?_
      obtain ⟨hw, haw⟩ := fltIntr1_widths ho
      have hw64 : o.width ≤ 64 := by rw [hw]; exact fkind_bits_le kf
      have haw64 : ∀ i, o.argWidth i ≤ 64 := fun i => by rw [haw i]; exact fkind_bits_le kf
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      apply ext_res rfl
      · simp only [List.map, SV.toVal, List.toArray]
        exact IntObl.call_fltIntr1 ho (isFloatTy_eq hres) _
      · have hu : u64 (r.val e.V kf.bits) = o.evalA e.V x (.imm 0) (.imm 0) := by
          rw [← hw]; exact u64_opq_eq hw64 (haw64 0) (haw64 1) (haw64 2) (v1 g)
        show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
        rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val]
    · exact wp_unsup
  · -- 2-op scalar float intrinsic
    rename_i _ kf x k' y
    split
    · rename_i o ho
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨hk1, hres⟩ := hk
      cases fkind_beq hk1
      obtain ⟨hw, haw⟩ := fltIntr2_widths ho
      have hw64 : o.width ≤ 64 := by rw [hw]; exact fkind_bits_le kf
      have haw64 : ∀ i, o.argWidth i ≤ 64 := fun i => by rw [haw i]; exact fkind_bits_le kf
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      apply ext_res rfl
      · simp only [List.map, SV.toVal, List.toArray]
        exact IntObl.call_fltIntr2 ho (isFloatTy_eq hres) _ _
      · have hu : u64 (r.val e.V kf.bits) = o.evalA e.V x y (.imm 0) := by
          rw [← hw]; exact u64_opq_eq hw64 (haw64 0) (haw64 1) (haw64 2) (v1 g)
        show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
        rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val]
    · exact wp_unsup
  · -- 3-op scalar float intrinsic
    rename_i _ kf x k1 y k2 z
    split
    · rename_i o ho
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨hk1, hk2⟩, hres⟩ := hk
      cases fkind_beq hk1
      cases fkind_beq hk2
      obtain ⟨hw, haw⟩ := fltIntr3_widths ho
      have hw64 : o.width ≤ 64 := by rw [hw]; exact fkind_bits_le kf
      have haw64 : ∀ i, o.argWidth i ≤ 64 := fun i => by rw [haw i]; exact fkind_bits_le kf
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      apply ext_res rfl
      · simp only [List.map, SV.toVal, List.toArray]
        exact IntObl.call_fltIntr3 ho (isFloatTy_eq hres) _ _ _
      · have hu : u64 (r.val e.V kf.bits) = o.evalA e.V x y z := by
          rw [← hw]; exact u64_opq_eq hw64 (haw64 0) (haw64 1) (haw64 2) (v1 g)
        show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
        rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val]
    · exact wp_unsup
  · exact wp_unsup

theorem wp_extMoreVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extMoreVal c rty name svs) s Q := by
  unfold extMoreVal
  split
  · -- air.median3
    rename_i sg hm3
    split
    · rename_i w x w1 y w2 z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
      have hcall := IntObl.call_median3 (ftz := c.ftz) (ctx := ctx) (pm := pm)
        h0 hw hm3 (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
      have hmed : IntSpec.median3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w) =
          IntObl.minmax sg true (IntObl.minmax sg false (x.val e.V w) (y.val e.V w))
            (IntObl.minmax sg false (IntObl.minmax sg true (x.val e.V w) (y.val e.V w))
              (z.val e.V w)) := rfl
      rw [hmed, IntObl.minmax_ite, IntObl.minmax_ite, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
      cases sg
      all_goals
        simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
        refine wp_bind (wp_cmp e (by decide) fun c1 s1 h1 v1 =>
          wp_bind (wp_ite e fun mn s2 h2 v2 =>
            wp_bind (wp_ite e fun mx s3 h3 v3 =>
              wp_bind (wp_cmp e (by decide) fun c2 s4 h4 v4 =>
                wp_bind (wp_ite e fun m2 s5 h5 v5 =>
                  wp_bind (wp_cmp e (by decide) fun c3 s6 h6 v6 =>
                    wp_bind (wp_ite e fun r s7 h7 v7 =>
                      wp_pure (k _ s7 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))))
                        fun g => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
                          have e7 := v7 g
                          have e6 := v6 (g.mono h7)
                          have e5 := v5 ((g.mono h7).mono h6)
                          have e4 := v4 (((g.mono h7).mono h6).mono h5)
                          have e3 := v3 ((((g.mono h7).mono h6).mono h5).mono h4)
                          have e2 := v2 (((((g.mono h7).mono h6).mono h5).mono h4).mono h3)
                          have e1 := v1 ((((((g.mono h7).mono h6).mono h5).mono h4).mono h3).mono h2)
                          simp only [Node.sem, setWidth1] at e1 e4 e6
                          show Val.int w _ = Val.int w (u64 (r.val e.V w))
                          rw [e7, e6, e5, e4, e3, e2, e1, BitVec.getLsbD_ofBool,
                            BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                          simp only [decide_true, Bool.true_and]⟩))))))))
    · exact wp_unsup
  · split
    · -- air.rotate
      rename_i hrot
      split
      · rename_i w x w' y
        refine wp_if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
        obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
        refine wp_bind (wp_bin e (by decide) fun sm s1 h1 v1 =>
          wp_bind (wp_bin e (by decide) fun tt s2 h2 v2 =>
            wp_bind (wp_bin e (by decide) fun hi s3 h3 v3 =>
              wp_bind (wp_bin e (by decide) fun lo s4 h4 v4 =>
                wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
                  wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                    fun g => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_rotate h0 hw hrot (isIntTy_eq hres) _ _, by
                      have G4 := g.mono h5
                      have G3 := G4.mono h4
                      have G2 := G3.mono h3
                      have G1 := G2.mono h2
                      have e1 : sm.val e.V w = (y.val e.V w).umod (BitVec.ofNat w w) := v1 G1
                      have e2 : tt.val e.V w = BitVec.ofNat w w - sm.val e.V w := v2 G2
                      have e3 : hi.val e.V w = x.val e.V w <<< sm.val e.V w := v3 G3
                      have e4 : lo.val e.V w = x.val e.V w >>> tt.val e.V w := v4 G4
                      have e5 : r.val e.V w = hi.val e.V w ||| lo.val e.V w := v5 g
                      have hrv : r.val e.V w = IntSpec.fshl (x.val e.V w) (x.val e.V w) (y.val e.V w) := by
                        rw [e5, e3, e4, e2, e1]; exact IntObl.fshl_nodes h0 _ _ _
                      show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv]⟩))))))
      · exact wp_unsup
    · split
      · -- llvm.abs
        rename_i habs
        split
        · rename_i w x pv
          refine wp_if_unsup fun hk => ?_
          simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
          obtain ⟨⟨h0, hw⟩, hres⟩ := hk
          have hpv : u64 ((Arg.imm pv).val e.V 1) = if (pv % 2 == 1) then 1 else 0 := by
            apply UInt64.toNat_inj.mp
            simp only [Arg.val, Int.u64, BitVec.toNat_ofNat]
            have hlt : pv % 2 < 2 := Nat.mod_lt pv (by omega)
            cases h : pv % 2 with
            | zero => simp
            | succ m =>
              have hm : m = 0 := by omega
              subst hm; simp
          by_cases hp : pv % 2 = 1
          · simp only [hp, beq_self_eq_true, ↓reduceIte]
            refine wp_bind (wp_eqN e fun eq0 s1 h1 v1 =>
              wp_bind (wp_not1 e fun neq s2 h2 v2 =>
                wp_bind (wp_oblige e fun s3 h3 v3 =>
                  wp_bind (wp_cmp e (by decide) fun neg s4 h4 v4 =>
                    wp_bind (wp_bin e (by decide) fun nx s5 h5 v5 =>
                      wp_bind (wp_ite e fun r s6 h6 v6 =>
                        wp_pure (k _ s6 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
                          fun g => ⟨rfl, _, by
                            have G3 := ((g.mono h6).mono h5).mono h4
                            have G2 := G3.mono h3
                            have G1 := G2.mono h2
                            have hne : x.val e.V w ≠ BitVec.intMin w := by
                              intro hmin
                              apply (v2 G2).mp (v3 G3)
                              rw [v1 G1]
                              show x.val e.V w = BitVec.ofNat w (2 ^ (w - 1))
                              rw [hmin, IntObl.intMin_eq_ofNat]
                            simp only [List.map, SV.toVal, List.toArray, hpv, hp, beq_self_eq_true, ↓reduceIte]
                            exact IntObl.call_llvm_abs h0 hw habs (isIntTy_eq hres) (x.val e.V w) true (fun _ => hne), by
                            have e6 := v6 g
                            have e5 := v5 (g.mono h6)
                            have e4 := v4 ((g.mono h6).mono h5)
                            simp only [Node.sem, setWidth1] at e4 e5
                            have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                            rw [hz] at e4 e5
                            show Val.int w _ = Val.int w (u64 (r.val e.V w))
                            rw [e6, e5, e4, BitVec.getLsbD_ofBool]
                            simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩)))))))
          · have hpb : (pv % 2 == 1) = false := by simp [hp]
            simp only [hpb, Bool.false_eq_true, ↓reduceIte]
            refine wp_bind (wp_cmp e (by decide) fun neg s1 h1 v1 =>
              wp_bind (wp_bin e (by decide) fun nx s2 h2 v2 =>
                wp_bind (wp_ite e fun r s3 h3 v3 =>
                  wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
            apply ext_res rfl
            · simp only [List.map, SV.toVal, List.toArray, hpv, hpb, Bool.false_eq_true, ↓reduceIte]
              exact IntObl.call_llvm_abs h0 hw habs (isIntTy_eq hres) (x.val e.V w) false (by simp)
            · have e3 := v3 g
              have e2 := v2 (g.mono h3)
              have e1 := v1 ((g.mono h3).mono h2)
              simp only [Node.sem, setWidth1] at e1 e2
              have hz : Arg.val e.V w (.imm 0) = 0 := rfl
              rw [hz] at e1 e2
              show Val.int w _ = Val.int w (u64 (r.val e.V w))
              rw [e3, e2, e1, BitVec.getLsbD_ofBool]
              simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
        · exact wp_unsup
      · split
        · -- saturating add/sub
          rename_i sg isAdd hsat
          split
          · rename_i w x w' y
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
            obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
            have hcall := IntObl.call_sat_arith (ftz := c.ftz) (ctx := ctx) (pm := pm)
              h0 hw hsat (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
            cases sg
            · cases isAdd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_cmp e (by decide) fun uf s1 h1 v1 =>
                  wp_bind (wp_bin e (by decide) fun rv s2 h2 v2 =>
                    wp_bind (wp_ite e fun r s3 h3 v3 =>
                      wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e3 := v3 g
                  have e2 := v2 (g.mono h3)
                  have e1 := v1 ((g.mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e2
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [IntObl.usubSat_ite h0, e3, e2, e1, BitVec.getLsbD_ofBool]
                  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]; rfl
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_bin e (by decide) fun rv s1 h1 v1 =>
                  wp_bind (wp_cmp e (by decide) fun ov s2 h2 v2 =>
                    wp_bind (wp_ite e fun r s3 h3 v3 =>
                      wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e3 := v3 g
                  have e2 := v2 (g.mono h3)
                  have e1 := v1 ((g.mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e2
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [IntObl.uaddSat_ite h0, e3, e2, e1, BitVec.getLsbD_ofBool]
                  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]; rfl
            · cases isAdd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun rv s3 h3 v3 =>
                      wp_bind (wp_clampToWidth e h0 (by omega) true rv fun r s4 h4 v4 =>
                        wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e4 := v4 g
                  have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3)
                  have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e4, e3, e1, e2, IntObl.ssubSat_toInt h0]; rfl
              · simp only [↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun rv s3 h3 v3 =>
                      wp_bind (wp_clampToWidth e h0 (by omega) true rv fun r s4 h4 v4 =>
                        wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e4 := v4 g
                  have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3)
                  have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e4, e3, e1, e2, IntObl.saddSat_toInt h0]; rfl
          · exact wp_unsup
        · split
          · -- air.hadd / air.rhadd
            rename_i sg rnd hhadd
            split
            · rename_i w x w' y
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
              obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
              have hcall := IntObl.call_hadd (ftz := c.ftz) (ctx := ctx) (pm := pm)
                h0 hw hhadd (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
              have hshift1 : (BitVec.ofNat (w + 1) 1).toNat = 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega)]
              cases sg <;> cases rnd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                  wp_bind (wp_zext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_pure (wp_bind (wp_bin e (by decide) fun sh s4 h4 v4 =>
                        wp_bind (wp_extract e fun r s5 h5 v5 =>
                          wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                            fun g => ?_))))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                  have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e5, ← BitVec.setWidth_eq_extractLsb' (by omega), e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 false false (x.val e.V w) (y.val e.V w)
                  simp only [Bool.false_eq_true, ↓reduceIte] at this
                  rw [← this]; congr 3; apply BitVec.eq_of_toNat_eq; simp [Arg.val, hshift1]
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                  wp_bind (wp_zext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_bin e (by decide) fun ss2 s4 h4 v4 =>
                        wp_bind (wp_bin e (by decide) fun sh s5 h5 v5 =>
                          wp_bind (wp_extract e fun r s6 h6 v6 =>
                            wp_pure (k _ s6 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
                              fun g => ?_)))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e6 := v6 g; have e5 := v5 (g.mono h6); have e4 := v4 ((g.mono h6).mono h5)
                  have e3 := v3 (((g.mono h6).mono h5).mono h4); have e2 := v2 ((((g.mono h6).mono h5).mono h4).mono h3)
                  have e1 := v1 (((((g.mono h6).mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4 e5
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e6, ← BitVec.setWidth_eq_extractLsb' (by omega), e5, e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 false true (x.val e.V w) (y.val e.V w)
                  simp only [Bool.false_eq_true, ↓reduceIte] at this
                  rw [← this]; congr 3; apply BitVec.eq_of_toNat_eq; simp [Arg.val, hshift1]
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_pure (wp_bind (wp_bin e (by decide) fun sh s4 h4 v4 =>
                        wp_bind (wp_extract e fun r s5 h5 v5 =>
                          wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                            fun g => ?_))))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                  have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e5, ← BitVec.setWidth_eq_extractLsb' (by omega), e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 true false (x.val e.V w) (y.val e.V w)
                  simp only [Bool.false_eq_true, ↓reduceIte] at this
                  rw [← this]; congr 3
                  change _ = BitVec.sshiftRight _ (Arg.val e.V (w + 1) (Arg.imm 1)).toNat
                  rw [show (Arg.val e.V (w + 1) (Arg.imm 1)).toNat = 1 from hshift1]
              · simp only [↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_bin e (by decide) fun ss2 s4 h4 v4 =>
                        wp_bind (wp_bin e (by decide) fun sh s5 h5 v5 =>
                          wp_bind (wp_extract e fun r s6 h6 v6 =>
                            wp_pure (k _ s6 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
                              fun g => ?_)))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e6 := v6 g; have e5 := v5 (g.mono h6); have e4 := v4 ((g.mono h6).mono h5)
                  have e3 := v3 (((g.mono h6).mono h5).mono h4); have e2 := v2 ((((g.mono h6).mono h5).mono h4).mono h3)
                  have e1 := v1 (((((g.mono h6).mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4 e5
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e6, ← BitVec.setWidth_eq_extractLsb' (by omega), e5, e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 true true (x.val e.V w) (y.val e.V w)
                  simp only [↓reduceIte] at this
                  rw [← this]; congr 3
                  change _ = BitVec.sshiftRight _ (Arg.val e.V (w + 1) (Arg.imm 1)).toNat
                  rw [show (Arg.val e.V (w + 1) (Arg.imm 1)).toNat = 1 from hshift1]; rfl
            · exact wp_unsup
          · split
            · -- air.mul_hi / air.mad_hi
              rename_i sg isMad hmh
              split
              · rename_i w x w' y
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_mul_hi (ftz := c.ftz) (ctx := ctx) (pm := pm)
                  h0 hw hmh (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
                cases sg
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                    wp_bind (wp_zext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun r s4 h4 v4 =>
                          wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e4 := v4 g; have e3 := v3 (g.mono h4)
                    have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 false (x.val e.V w) (y.val e.V w)
                    simp only [Bool.false_eq_true, ↓reduceIte] at hm
                    rw [e4, e3, e1, e2, hm]
                · simp only [↓reduceIte]
                  refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                    wp_bind (wp_sext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun r s4 h4 v4 =>
                          wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e4 := v4 g; have e3 := v3 (g.mono h4)
                    have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 true (x.val e.V w) (y.val e.V w)
                    simp only [↓reduceIte] at hm
                    rw [e4, e3, e1, e2, hm]
              · rename_i w x w1 y w2 z
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_mad_hi (ftz := c.ftz) (ctx := ctx) (pm := pm)
                  h0 hw hmh (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
                cases sg
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                    wp_bind (wp_zext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun hi s4 h4 v4 =>
                          wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
                            wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                              fun g => ?_))))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                    have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3 e5
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 false (x.val e.V w) (y.val e.V w)
                    simp only [Bool.false_eq_true, ↓reduceIte] at hm
                    rw [e5, e4, e3, e1, e2, hm]; rfl
                · simp only [↓reduceIte]
                  refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                    wp_bind (wp_sext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun hi s4 h4 v4 =>
                          wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
                            wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                              fun g => ?_))))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                    have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3 e5
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 true (x.val e.V w) (y.val e.V w)
                    simp only [↓reduceIte] at hm
                    rw [e5, e4, e3, e1, e2, hm]; rfl
              · exact wp_unsup
            · split
              · -- air.normalize_function_constant_predicate
                rename_i hnfc
                split
                · rename_i w x
                  refine wp_if_unsup fun hk => ?_
                  simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
                  obtain ⟨⟨h0, hw⟩, hres⟩ := hk
                  refine wp_bind (wp_eqN e fun eq0 s1 h1 v1 =>
                    wp_bind (wp_not1 e fun nz s2 h2 v2 =>
                      wp_bind (wp_ite e fun r s3 h3 v3 =>
                        wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]
                    exact IntObl.call_norm_fc h0 hw hnfc (isIntTy_eq hres) _
                  · have e3 := v3 g; have e2 := v2 (g.mono h3); have e1 := v1 ((g.mono h3).mono h2)
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    rw [e3]
                    have hnz : (nz.val e.V 1).getLsbD 0 = true ↔ x.val e.V w ≠ 0 := by
                      show holds e.V nz ↔ _; rw [e2, e1]; rfl
                    by_cases hx0 : x.val e.V w = 0
                    · have h1 : (nz.val e.V 1).getLsbD 0 = false := by
                        cases hb : (nz.val e.V 1).getLsbD 0
                        · rfl
                        · exact absurd hx0 (hnz.mp hb)
                      simp only [ne_eq, hx0, not_true_eq_false, ↓reduceIte, h1, Bool.cond_false]
                      rfl
                    · have h1 : (nz.val e.V 1).getLsbD 0 = true := hnz.mpr hx0
                      simp only [ne_eq, hx0, not_false_eq_true, ↓reduceIte, h1, Bool.cond_true]
                      rfl
                · exact wp_unsup
              · exact wp_extTailVal e pm k

theorem isLifetimeStart_eq {name dir : String} {rest : List String}
    (hsp : name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest) :
    isLifetimeStart name = (dir == "start") := by
  unfold isLifetimeStart; rw [hsp]
  by_cases h : dir = "start"
  · subst h; rfl
  · simp [h]

theorem isMemset_split {name : String} (h : isMemset name = true) :
    name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
    ∃ rest, name.splitOn "." = "llvm" :: "memset" :: rest := by
  unfold isMemset at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, notOtherCall_of_bool h.1.2, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i rest heq; exact ⟨rest, heq⟩
  · cases h2

theorem isMemcpy_split {name : String} (h : isMemcpy name = true) :
    (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
    name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
    ∃ b rest, (b = "memcpy" ∨ b = "memmove") ∧ name.splitOn "." = "llvm" :: b :: rest := by
  unfold isMemcpy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, h.1.1.2, notOtherCall_of_bool h.1.2, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i rest heq; exact ⟨"memcpy", rest, Or.inl rfl, heq⟩
  · rename_i rest heq; exact ⟨"memmove", rest, Or.inr rfl, heq⟩
  · cases h2

theorem c_memset_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {V : Nat → PBV} {al w n : Nat} {off : Int} {bv : UInt64}
    {rest : List SV} {q : Ptr} {m' : Mem}
    (hms : isMemset name = true) (hrest : rest.all notPtr = true) (hn64 : n < 2 ^ 64)
    (hloc : pm.loc ⟨al, off⟩ = .ok q)
    (hm : Concrete.memset pm.mem q bv.toUInt8 n = .ok m') :
    (Concrete.ops L ftz).call ctx name rty
      ((Val.ptr 0 ⟨al, off⟩ :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) pm =
      .ok (none, { pm with mem := m' }) := by
  obtain ⟨_, _, restNm, hsp⟩ := isMemset_split hms
  have hp0 : pm.val (.ptr 0 ⟨al, off⟩) = .ok (.ptr 0 q) := by
    simp [Concrete.Priv.val, hloc]; rfl
  have hmap : ((Val.ptr 0 ⟨al, off⟩ :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray).mapM pm.val =
      .ok ((Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.toList_toArray, List.mapM_cons, hp0, mapM_val_self pm V hrest]
    rfl
  have hnt : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have h0 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[0]? = some (.ptr 0 q) := rfl
  have h1 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[1]? = some (.int 8 bv) := rfl
  have h2 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[2]? = some (.int w (UInt64.ofNat n)) := rfl
  simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : m' = pm.mem := by
      simp [Concrete.memset, pure, Except.pure] at hm
      exact hm.symm
    subst hm0
    cases restNm with
    | nil => simp [h0, h1, h2, hnt, pure, Except.pure]; rfl
    | cons _ _ => simp [h0, h1, h2, hnt, pure, Except.pure]; rfl
  · cases restNm with
    | nil => simp [h0, h1, h2, hnt, hn0, hm, pure, Except.pure]; rfl
    | cons _ _ => simp [h0, h1, h2, hnt, hn0, hm, pure, Except.pure]; rfl

theorem privMemcpyDisjoint_no_overlap {pm : Concrete.Priv} {V : Nat → PBV}
    {alD alS n : Nat} {offD offS : Arg} {qD qS : Ptr}
    (hlocD : pm.loc ⟨alD, (offD.val V 64).toInt⟩ = .ok qD)
    (hlocS : pm.loc ⟨alS, (offS.val V 64).toInt⟩ = .ok qS)
    (hdisj : privMemcpyDisjoint alD offD alS offS n = true) :
    Concrete.rangesOverlap qD.alloc qD.off qS.alloc qS.off n = false := by
  have hloc_spec : ∀ (al : Nat) (off : Int) (q : Ptr), pm.loc ⟨al, off⟩ = .ok q →
      q.off = off ∧
      ((al < firstId ∧ q.alloc = al) ∨
       (firstId ≤ al ∧ pm.base ≤ al ∧ al < pm.base + pm.mem.allocs.size ∧
        q.alloc = al - pm.base + firstId)) := by
    intro al off q h
    unfold Concrete.Priv.loc at h
    split at h
    · rename_i hlt
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
    · rename_i hge
      dsimp only at hge
      split at h
      · rename_i hrg
        dsimp only at hrg
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, Or.inr ⟨by omega, hrg.1, hrg.2, rfl⟩⟩
      · simp [Concrete.unsup] at h
  obtain ⟨hqDo, hqDa⟩ := hloc_spec alD _ qD hlocD
  obtain ⟨hqSo, hqSa⟩ := hloc_spec alS _ qS hlocS
  unfold privMemcpyDisjoint at hdisj
  simp only [Bool.or_eq_true, bne_iff_ne] at hdisj
  rcases hdisj with hne | hoffs
  · have hqne : qD.alloc ≠ qS.alloc := by
      rcases hqDa with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rcases hqSa with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩ <;> omega
    unfold Concrete.rangesOverlap
    simp [hqne]
  · cases offD with
    | imm oD =>
      cases offS with
      | imm oS =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hoffs
        obtain ⟨⟨hD63, hS63⟩, hsep⟩ := hoffs
        have hDint : ((Arg.imm oD).val V 64).toInt = (oD : Int) := by
          simp only [Arg.val, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : oD < 2 ^ 64)]
          split <;> omega
        have hSint : ((Arg.imm oS).val V 64).toInt = (oS : Int) := by
          simp only [Arg.val, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : oS < 2 ^ 64)]
          split <;> omega
        rw [hDint] at hqDo
        rw [hSint] at hqSo
        simp only [Concrete.rangesOverlap, hqDo, hqSo, Bool.and_eq_false_iff,
          bne_eq_false_iff_eq, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        omega
      | _ => simp at hoffs
    | _ => simp at hoffs

theorem c_memcpy_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {V : Nat → PBV} {alD alS w n : Nat} {offD offS : Int}
    {rest : List SV} {qD qS : Ptr} {m' : Mem}
    (hmc : isMemcpy name = true) (hrest : rest.all notPtr = true) (hn64 : n < 2 ^ 64)
    (hlocD : pm.loc ⟨alD, offD⟩ = .ok qD) (hlocS : pm.loc ⟨alS, offS⟩ = .ok qS)
    (hdisj : isMemcpyStrict name = true → n > 0 →
      Concrete.rangesOverlap qD.alloc qD.off qS.alloc qS.off n = false)
    (hm : Concrete.memcpy pm.mem qD qS n = .ok m') :
    (Concrete.ops L ftz).call ctx name rty
      ((Val.ptr 0 ⟨alD, offD⟩ :: Val.ptr 0 ⟨alS, offS⟩ :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) pm =
      .ok (none, { pm with mem := m' }) := by
  obtain ⟨_, _, _, b, restNm, hb, hsp⟩ := isMemcpy_split hmc
  have hpD : pm.val (.ptr 0 ⟨alD, offD⟩) = .ok (.ptr 0 qD) := by simp [Concrete.Priv.val, hlocD]; rfl
  have hpS : pm.val (.ptr 0 ⟨alS, offS⟩) = .ok (.ptr 0 qS) := by simp [Concrete.Priv.val, hlocS]; rfl
  have hmap : ((Val.ptr 0 ⟨alD, offD⟩ :: Val.ptr 0 ⟨alS, offS⟩ :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray).mapM pm.val =
      .ok ((Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.toList_toArray, List.mapM_cons, hpD, hpS, mapM_val_self pm V hrest]
    rfl
  have hnt : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have h0 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[0]? = some (.ptr 0 qD) := rfl
  have h1 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[1]? = some (.ptr 0 qS) := rfl
  have h2 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[2]? = some (.int w (UInt64.ofNat n)) := rfl
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : m' = pm.mem := by
      simp [Concrete.memcpy, pure, Except.pure] at hm
      exact hm.symm
    subst hm0
    rcases hb with rfl | rfl <;>
      (simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
       cases restNm with
       | nil => simp [h0, h1, h2, hnt, pure, Except.pure]; rfl
       | cons _ _ => simp [h0, h1, h2, hnt, pure, Except.pure]; rfl)
  · have hn_pos : n > 0 := Nat.pos_of_ne_zero hn0
    rcases hb with rfl | rfl
    · have hst : isMemcpyStrict name = true := by simp [isMemcpyStrict, hsp]
      have hchk : Concrete.memcpyChecked pm.mem qD qS n = .ok m' := by
        rw [Concrete.memcpyChecked_disjoint (hdisj hst hn_pos), hm]
      simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
      cases restNm with
      | nil => simp [h0, h1, h2, hnt, hn0, hchk, pure, Except.pure]; rfl
      | cons _ _ => simp [h0, h1, h2, hnt, hn0, hchk, pure, Except.pure]; rfl
    · simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
      cases restNm with
      | nil => simp [h0, h1, h2, hnt, hn0, hm, pure, Except.pure]; rfl
      | cons _ _ => simp [h0, h1, h2, hnt, hn0, hm, pure, Except.pure]; rfl

private theorem wp_cond_unsup {cond p : Bool} {msg : String} {α : Type} {body : SM α} {s : SS}
    {Q : α → SS → Prop}
    (k : (cond = true → p = true) → Wp body s Q) :
    Wp (if cond = true then (if p = true then body else (unsup msg : SM Unit) >>= fun _ => body) else body) s Q := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact k fun h => nomatch h
  · simp only [↓reduceIte]
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact wp_bind wp_unsup
    · simp only [↓reduceIte]; exact k fun _ => rfl

private theorem array_extract_full {α : Type} (a : Array α) : a.extract 0 a.size = a := by
  apply Array.ext <;> simp

private theorem array_singleton_eq {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    #[a[0]!] = a := by
  apply Array.ext
  · simp [h]
  · intro i hi1 hi2
    have : i = 0 := by simp at hi1; omega
    subst this; simp [getElem!_pos a 0 (by omega)]

private theorem svVecLen_none_toVal {V : Nat → PBV} : ∀ {svs : List SV},
    svVecLen svs = none → Int.V.vecLen (svs.map (SV.toVal V)).toArray = none := by
  intro svs h
  have hno : ∀ sv ∈ svs, ¬ (sv matches .vec _) := by
    induction svs with
    | nil => intro _ h1; cases h1
    | cons a l ih =>
      intro x hx
      cases a with
      | vec => simp [svVecLen] at h
      | _ =>
        simp only [svVecLen] at h
        cases hx with
        | head => simp
        | tail _ hx => exact ih h x hx
  unfold Int.V.vecLen
  suffices ∀ (l : List Val), (∀ v ∈ l, ¬ (v matches .vec _) ∧ ¬ (v matches .poison (.vec ..))) →
      (l.toArray.findSome? fun | .vec xs => some xs.size | .poison (.vec n _) => some n | _ => none) = none by
    apply this
    intro v hv
    obtain ⟨sv, hsv, rfl⟩ := List.mem_map.mp hv
    have h1 := hno sv hsv
    cases sv <;> simp [SV.toVal] at h1 ⊢
  intro l hl
  rw [Array.findSome?_eq_none_iff]
  intro v hv
  have h1 := hl v (by simpa using hv)
  cases v with
  | vec => exact absurd (by simp) h1.1
  | poison t => cases t <;> first | rfl | exact absurd (by simp) h1.2
  | _ => rfl

private theorem svVecLen_some_toVal {V : Nat → PBV} {svs : List SV} {n : Nat}
    (h : svVecLen svs = some n) : Int.V.vecLen (svs.map (SV.toVal V)).toArray = some n := by
  have hfind : ∀ (l : List SV), svVecLen l = some n →
      (l.map (SV.toVal V)).findSome? (fun | .vec xs => some xs.size | .poison (.vec m _) => some m | _ => none) = some n := by
    intro l
    induction l with
    | nil => intro h0; cases h0
    | cons a l ih =>
      intro h0
      cases a with
      | vec es =>
        simp only [svVecLen, Option.some.injEq] at h0
        simp [SV.toVal, toValList_eq_map, h0]
      | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
        simp only [svVecLen] at h0
        simp [SV.toVal, ih h0]
  unfold Int.V.vecLen
  rw [← Array.findSome?_toList, List.toList_toArray]
  exact hfind svs h

private theorem svLane_mapM_toVal {V : Nat → PBV} {n : Nat} : ∀ {svs : List SV} {cols : List (List SV)},
    svs.mapM (svLane n) = some cols →
    cols.length = svs.length ∧
    (∀ c ∈ cols, c.length = n) ∧
    (svs.map (SV.toVal V)).toArray.mapM (Int.V.lanes n) =
      some (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray := by
  intro svs cols h
  have hgen : ∀ (l : List SV) (cs : List (List SV)), l.mapM (svLane n) = some cs →
      cs.length = l.length ∧ (∀ c ∈ cs, c.length = n) ∧
      (l.map (SV.toVal V)).mapM (Int.V.lanes n) =
        some (cs.map fun c => (c.map (SV.toVal V)).toArray) := by
    intro l
    induction l with
    | nil =>
      intro cs hc; simp only [List.mapM_nil, pure, Option.some.injEq] at hc; subst hc
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
    | cons a l ih =>
      intro cs hc
      simp only [List.mapM_cons, bind, Option.bind] at hc
      cases ha : svLane n a with
      | none => rw [ha] at hc; cases hc
      | some ca =>
        rw [ha] at hc
        cases hl : l.mapM (svLane n) with
        | none => rw [hl] at hc; cases hc
        | some cl =>
          rw [hl] at hc; simp only [pure, Option.some.injEq] at hc; subst hc
          obtain ⟨hlen, hclen, hmap⟩ := ih cl hl
          have h1 : ca.length = n ∧ Int.V.lanes n (a.toVal V) = some (ca.map (SV.toVal V)).toArray := by
            cases a with
            | vec es =>
              simp only [svLane] at ha
              split at ha
              · rename_i heq; simp only [Option.some.injEq] at ha; subst ha
                have heq' : es.length = n := by simpa using heq
                refine ⟨heq', ?_⟩
                simp [SV.toVal, toValList_eq_map, Int.V.lanes, heq']
              · cases ha
            | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
              simp only [svLane, Option.some.injEq] at ha; subst ha
              refine ⟨by simp, ?_⟩
              simp [SV.toVal, Int.V.lanes, List.map_replicate]
          refine ⟨by simp [hlen], fun c hc => ?_, ?_⟩
          · cases hc with
            | head => exact h1.1
            | tail _ hc => exact hclen c hc
          · simp only [List.map_cons, List.mapM_cons, h1.2, hmap]; rfl
  obtain ⟨h1, h2, h3⟩ := hgen svs cols h
  refine ⟨h1, h2, ?_⟩
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray, h3]; rfl

private theorem perLane_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Concrete.perLane f args = .ok (.vec rs.toArray) := by
  simp only [Concrete.perLane, Concrete.lanesOf, hv, hl, Option.map_some, Functor.map, Except.map]
  suffices ((Array.range n).map fun i => ls.map (·[i]!)).mapM f = .ok rs.toArray by rw [this]
  rw [Array.mapM_eq_mapM_toList]
  suffices ((List.range n).map fun i => ls.map (·[i]!)).mapM f = .ok rs by
    rw [Array.toList_map, Array.toList_range, this]; rfl
  have hgen : ∀ (k : Nat) (hk : k ≤ n) (r : List Val), r.length = k →
      (∀ i (h1 : i < k) (h2 : i < r.length), f (ls.map (·[i]!)) = .ok r[i]) →
      ((List.range k).map fun i => ls.map (·[i]!)).mapM f = .ok r := by
    intro k
    induction k with
    | zero => intro _ r hr _; cases r with | nil => rfl | cons => simp at hr
    | succ k ih =>
      intro hk r hr hall
      have hlast : ∀ (l : List Val) (hne : l ≠ []),
          l = l.dropLast ++ [l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)] := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x t iht =>
          intro _
          cases t with
          | nil => rfl
          | cons y t' =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y t'), List.cons_append, List.length_cons,
              Nat.add_sub_cancel]
            have h1 := iht (List.cons_ne_nil y t')
            simp only [List.length_cons, Nat.add_sub_cancel] at h1
            conv => lhs; rw [h1]
            rfl
      have hrne : r ≠ [] := by intro h0; subst h0; simp at hr
      have hr_eq : r = r.dropLast ++ [r[k]'(by omega)] := by
        have h1 := hlast r hrne
        simpa [hr] using h1
      rw [List.range_succ, List.map_append, List.mapM_append, hr_eq]
      rw [ih (by omega) r.dropLast (by simp [hr]) (fun i h1 h2 => by
        rw [List.getElem_dropLast]; exact hall i (by omega) (by omega))]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
        hall k (Nat.lt_succ_self k) (by omega)]; rfl
  exact hgen n (Nat.le_refl n) rs hlen hstep

private theorem intV_lift_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Int.V.lift f args = .ok (.vec rs.toArray) := by
  simp only [Int.V.lift, hv, hl]
  have hforIn_push : ∀ (l : List Nat) (g : Nat → R Val) (acc : Array Val),
      forIn l acc (fun i out => do let v ← g i; pure (ForInStep.yield (out.push v))) =
        (fun vs => acc ++ vs.toArray) <$> l.mapM g := by
    intro l g
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.forIn_cons, List.mapM_cons, bind_assoc, pure_bind, ih, map_bind]
      congr 1; funext v; simp only [← bind_pure_comp]; congr 1; funext vs; simp
  have hforIn_range : forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v))) =
      (fun vs => vs.toArray) <$> (List.range n).mapM (fun i => f (ls.map fun l => l[i]!)) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', hforIn_push]
    simp
  have hmap : (List.range n).mapM (fun i => f (ls.map fun l => l[i]!)) = .ok rs := by
    have hgen : ∀ (k : Nat) (hk : k ≤ n) (r : List Val), r.length = k →
        (∀ i (h1 : i < k) (h2 : i < r.length), f (ls.map (·[i]!)) = .ok r[i]) →
        (List.range k).mapM (fun i => f (ls.map fun l => l[i]!)) = .ok r := by
      intro k
      induction k with
      | zero => intro _ r hr _; cases r with | nil => rfl | cons => simp at hr
      | succ k ih =>
        intro hk r hr hall
        have hlast : ∀ (l : List Val) (hne : l ≠ []),
            l = l.dropLast ++ [l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)] := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x t iht =>
            intro _
            cases t with
            | nil => rfl
            | cons y t' =>
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y t'), List.cons_append, List.length_cons,
                Nat.add_sub_cancel]
              have h1 := iht (List.cons_ne_nil y t')
              simp only [List.length_cons, Nat.add_sub_cancel] at h1
              conv => lhs; rw [h1]
              rfl
        have hrne : r ≠ [] := by intro h0; subst h0; simp at hr
        have hr_eq : r = r.dropLast ++ [r[k]'(by omega)] := by simpa [hr] using hlast r hrne
        rw [List.range_succ, List.mapM_append, hr_eq,
          ih (by omega) r.dropLast (by simp [hr]) (fun i h1 h2 => by
            rw [List.getElem_dropLast]; exact hall i (by omega) (by omega))]
        simp only [List.mapM_cons, List.mapM_nil, hall k (Nat.lt_succ_self k) (by omega)]; rfl
    exact hgen n (Nat.le_refl n) rs hlen hstep
  have hforIn_eq : forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v))) =
      .ok rs.toArray := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', hforIn_push, hmap, Functor.map, Except.map, Array.empty_append]
  change (do
    let out ← forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v)))
    pure (Val.vec out)) = Except.ok (Val.vec rs.toArray)
  rw [hforIn_eq]; rfl

/-- Lift a `Concrete.perLane` call across `n > 0` scalar lanes. -/
private theorem lift_perLane_call {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty ety : Ty} {n : Nat} {svs : List SV} {cols : List (List SV)} {rs : List Val}
    {pm : Concrete.Priv} {V : Nat → PBV} {f : Array Val → R Val}
    (hlen : rs.length = n)
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true)
    (hnovec : ∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none)
    (hcall_r : ∀ args, args.size = svs.length →
      Concrete.call L ftz ctx name rty args pm.mem = (Concrete.perLane f args).map (fun v => (some v, pm.mem)))
    (hcall_e : ∀ args, args.size = svs.length →
      Concrete.call L ftz ctx name ety args pm.mem = (Concrete.perLane f args).map (fun v => (some v, pm.mem)))
    (hlanes : ∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm) := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  have hvlC := svVecLen_some_toVal (V := V) hvl
  have hpm : (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
  let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
  have hlane_eq : ∀ i (hi : i < n),
      ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
    intro i hi
    apply Array.toList_inj.mp
    simp only [ls, Array.toList_map, List.toList_toArray, List.map_map]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Function.comp]
    have hj : j < cols.length := by simpa using hj1
    have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
    rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]
  have hf : ∀ i (hi : i < n) (hi2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i] := by
    intro i hi hi2
    have hc := hlanes i hi hi2
    rw [hcall_e _ (by simp [hclen]), Concrete.perLane, Concrete.lanesOf, hnovec i hi] at hc
    rw [hlane_eq i hi]
    cases hf0 : f ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray with
    | error err => rw [hf0] at hc; cases hc
    | ok v =>
      rw [hf0] at hc
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
      rw [hc.1]
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ (by simp), perLane_of_lanes hvlC hlanesM hlen hf]
  rfl

/-- Lift an `Int.V.lift` call across `n > 0` scalar lanes (restricting `hcall_e` to `SV`-backed lists). -/
private theorem lift_intV_call' {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty ety : Ty} {n : Nat} {svs : List SV} {cols : List (List SV)} {rs : List Val}
    {pm : Concrete.Priv} {V : Nat → PBV} {f : Array Val → R Val}
    (hlen : rs.length = n)
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true)
    (hnovec : ∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none)
    (hcall_r : ∀ args v, args.size = svs.length → Int.V.lift f args = .ok v →
      Concrete.call L ftz ctx name rty args pm.mem = .ok (some v, pm.mem))
    (hcall_e : ∀ (l : List SV) v, l.length = svs.length →
      Concrete.call L ftz ctx name ety (l.map (SV.toVal V)).toArray pm.mem = .ok (some v, pm.mem) →
      Int.V.lift f (l.map (SV.toVal V)).toArray = .ok v)
    (hlanes : ∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm) := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  have hvlC := svVecLen_some_toVal (V := V) hvl
  have hpm : (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
  let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
  have hlane_eq : ∀ i (hi : i < n),
      ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
    intro i hi
    apply Array.toList_inj.mp
    simp only [ls, Array.toList_map, List.toList_toArray, List.map_map]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Function.comp]
    have hj : j < cols.length := by simpa using hj1
    have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
    rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]
  have hf : ∀ i (hi : i < n) (hi2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i] := by
    intro i hi hi2
    have hl := hcall_e (cols.map (·.getD i .unset)) _ (by simp [hclen]) (hlanes i hi hi2)
    rw [Int.V.lift, hnovec i hi] at hl
    rw [hlane_eq i hi]; exact hl
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ _ (by simp) (intV_lift_of_lanes hvlC hlanesM hlen hf)]
  rfl

/-- Concrete `Concrete.call` lifting property for a pure scalar intrinsic on `n` lanes. -/
private def VecCallLift (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (name : String) (ety : Ty)
    (svs0 : List SV) (pm : Concrete.Priv) : Prop :=
  (∀ x ∈ svs0, ¬ (x matches .vec _)) ∧
  ∀ (n : Nat) (rty : Ty) (svs : List SV) (cols : List (List SV)) (rs : List Val) (V : Nat → PBV),
    L.resolve rty = .vec n ety → 0 < n → rs.length = n → svs.length = svs0.length →
    svs.all notPtr = true → svVecLen svs = some n → svs.mapM (svLane n) = some cols →
    (isLlvmAbs name = true → ¬ (svs.getD 1 .unset matches .vec _)) →
    (isExpect name = true → svs.getD 0 .unset matches .vec _) →
    (∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none) →
    (∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) →
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm)

private theorem concrete_call_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce")) :
    Concrete.call L ftz ctx name ty args m =
      match Concrete.laneTy (L.resolve ty) with
      | .float k =>
        (Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args).map
          (fun v => (some v, m))
      | _ =>
        match Int.V.intrinsic name args with
        | .ok v => .ok (some v, m)
        | .error e => if Int.Wide.hasWide args then
            (Int.Wide.intrinsic name args).map (fun v => (some v, m)) else .error e := by
  have hnb2 : (b == "memcpy" || b == "memmove") = false := by simp [hb.2.1, hb.2.2.1]
  have hnb3 : (b == "memset") = false := by simp [hb.2.2.2.1]
  have hnb4 : (b == "assume" || b == "dbg") = false := by simp [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have hnb5 : (b == "powi") = false := by simp [hb.2.2.2.2.2.2.1]
  have hnb6 : (b == "vector" && rest.head? == some "reduce") = false := by
    cases h1 : (b == "vector") <;> cases h2 : (rest.head? == some "reduce") <;> simp_all
  unfold Concrete.call
  dsimp only
  generalize hparts : name.splitOn "." = parts
  rw [hsp] at hparts
  split
  · rename_i dir _
    simp only [List.cons.injEq] at hparts; exact absurd hparts.2.1 hb.1
  · rename_i b' rest' _
    simp only [List.cons.injEq] at hparts; obtain ⟨_, rfl, rfl⟩ := hparts
    simp only [hnb2, hnb3, hnb4, hnb5, hnb6, Bool.false_eq_true, ↓reduceIte]
    cases Concrete.laneTy (L.resolve ty) with
    | float k => cases Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args <;> rfl
    | _ =>
      cases Int.V.intrinsic name args with
      | ok v => rfl
      | error e =>
        cases Int.Wide.hasWide args with
        | false => rfl
        | true => cases Int.Wide.intrinsic name args <;> rfl
  · simp at hparts
  · rename_i _ h1 h2 _; exact absurd hparts.symm (h2 b rest)

private theorem llvm_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  exact lift_perLane_call hlen hvl hcols hnp hnovec
    (fun args _ => by rw [concrete_call_llvm hsp hb, hrty]; rfl)
    (fun args _ => by rw [concrete_call_llvm hsp hb]; rfl) hlanes

private theorem air_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  have hcall_eq : ∀ ty args, Concrete.laneTy (L.resolve ty) = .float kf →
      Concrete.call L ftz ctx name ty args pm.mem =
        (Concrete.perLane (Concrete.floatLane kf (Float.airFloat fam kf ftz) name) args).map
          (fun v => (some v, pm.mem)) := by
    intro ty args hlt
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16⟩ := hfam
    unfold Concrete.call
    rw [hsp]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlt,
      Bool.false_eq_true, ↓reduceIte]
    cases Concrete.perLane (Concrete.floatLane kf (Float.airFloat fam kf ftz) name) args <;> rfl
  exact lift_perLane_call hlen hvl hcols hnp hnovec
    (fun args _ => hcall_eq rty args (by rw [hrty]; rfl))
    (fun args _ => hcall_eq (.float kf) args rfl) hlanes

private theorem air_convert_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {ety : Ty} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "air" :: "convert" :: rest) (hsz0 : svs0.length = 1)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name ety svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  have hcall_eq : ∀ ty (args : Array Val), args.size = svs.length →
      Concrete.call L ftz ctx name ty args pm.mem =
        (Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) args).map
          (fun v => (some v, pm.mem)) := by
    intro ty args hasz
    have h1 : args.size = 1 := by omega
    have hex : args.extract 0 1 = args := by rw [← h1]; exact array_extract_full args
    unfold Concrete.call; rw [hsp]; simp only [hex]
    cases Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) args <;> rfl
  exact lift_perLane_call hlen hvl hcols hnp hnovec (hcall_eq rty) (hcall_eq ety) hlanes

private theorem int_call_of_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hlt : Concrete.laneTy (L.resolve ty) = .int w) :
    Concrete.call L ftz ctx name ty args m =
      match Int.V.llvmIntr b rest args with
      | .ok v => .ok (some v, m)
      | .error e => if Int.Wide.hasWide args then
          (Int.Wide.intrinsic name args).map (fun v => (some v, m)) else .error e := by
  rw [concrete_call_llvm hsp hb, hlt]
  simp only [Int.V.intrinsic, hsp]

private theorem int_call_of_air {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false))
    (hlt : Concrete.laneTy (L.resolve ty) = .int w) :
    Concrete.call L ftz ctx name ty args m =
      (Int.V.airIntr fam (rest.dropLast.contains "s") args).map (fun v => (some v, m)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16, h17⟩ := hfam
  unfold Concrete.call; rw [hsp]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hlt,
    Bool.false_eq_true, ↓reduceIte, Int.V.intrinsic, hsp]
  cases Int.V.airIntr fam (rest.dropLast.contains "s") args <;> rfl

private theorem isWide_toVal_false {V : Nat → PBV} : ∀ (sv : SV), Int.Wide.isWide (sv.toVal V) = false
  | .int _ _ | .flt _ _ | .ptr _ _ _ | .agg _ | .unset => by unfold Int.Wide.isWide; rfl
  | .vec es => by
    simp only [SV.toVal, toValList_eq_map]
    conv => lhs; unfold Int.Wide.isWide
    refine any_attach_eq_false (es.map (SV.toVal V)).toArray Int.Wide.isWide fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (by simpa using hv)
    exact isWide_toVal_false x
termination_by sv => sizeOf sv

private theorem no_wide_of_svs {V : Nat → PBV} : ∀ {svs : List SV},
    Int.Wide.hasWide (svs.map (SV.toVal V)).toArray = false := by
  intro svs
  unfold Int.Wide.hasWide
  rw [← Array.any_toList, List.toList_toArray, Bool.eq_false_iff]
  intro ha
  obtain ⟨v, hv, hw⟩ := List.any_eq_true.mp ha
  obtain ⟨sv, _, rfl⟩ := List.mem_map.mp hv
  rw [isWide_toVal_false sv] at hw; cases hw

private theorem vec_call_of_pure_air {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false))
    (hair : ∀ args : Array Val, args.size = svs0.length →
      Int.V.airIntr fam (rest.dropLast.contains "s") args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  refine lift_intV_call' hlen hvl hcols hnp hnovec
    (fun args v hasz h => by
      rw [int_call_of_air hsp hfam (by rw [hrty]; rfl), hair args (by omega)]
      change (Int.V.lift _ args).map _ = _; rw [h]; rfl)
    (fun l v hlsz h => by
      rw [int_call_of_air hsp hfam rfl, hair _ (by simp [hlsz, hsz])] at h
      cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
      | ok v' =>
        rw [hp] at h; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]; exact hp
      | error e => rw [hp] at h; cases h) hlanes

private theorem vec_call_of_pure_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hllvm : ∀ args : Array Val, args.size = svs0.length →
      Int.V.llvmIntr b rest args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  refine lift_intV_call' hlen hvl hcols hnp hnovec
    (fun args v hasz h => by
      rw [int_call_of_llvm hsp hb (by rw [hrty]; rfl), hllvm args (by omega)]
      change (match Int.V.lift _ args with | .ok v => _ | .error e => _) = _; rw [h])
    (fun l v hlsz h => by
      rw [int_call_of_llvm hsp hb rfl, hllvm _ (by simp [hlsz, hsz])] at h
      cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
      | ok v' => rw [hp] at h; cases h; exact hp
      | error e => rw [hp, no_wide_of_svs] at h; cases h) hlanes

private theorem vec_call_of_expect {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: "expect" :: rest) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ hexp hnovec hlanes => ?_⟩
  have hexp_t : isExpect name = true := by unfold isExpect; rw [hsp]; rfl
  have hsv0_vec := hexp hexp_t
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind] at hcols
      have ha_lane : svLane n (.vec es) = if es.length == n then some es else none := rfl
      rw [ha_lane] at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some] at hcols
        cases hb' : svLane n b with
        | none => rw [hb'] at hcols; simp at hcols
        | some cb =>
          rw [hb'] at hcols; simp only [Option.bind_some, pure, Option.some.injEq] at hcols; subst hcols
          have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
              .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
            rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
          have hrs : rs = es.map (SV.toVal V) := by
            apply List.ext_getElem (by simp [hlen, hes])
            intro i hi1 hi2
            have hc := hlanes i (by omega) hi1
            have hb_ok : "expect" ≠ "lifetime" ∧ "expect" ≠ "memcpy" ∧ "expect" ≠ "memmove" ∧
                "expect" ≠ "memset" ∧ "expect" ≠ "assume" ∧ "expect" ≠ "dbg" ∧ "expect" ≠ "powi" ∧
                ¬ ("expect" = "vector" ∧ rest.head? = some "reduce") :=
              ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
            rw [int_call_of_llvm hsp hb_ok rfl] at hc
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length), Option.getD_some,
              Array.getElem?_eq_getElem (by simp : 0 < #[es[i].toVal V, (cb[i]?.getD .unset).toVal V].size),
              List.getElem_toArray, List.getElem_cons_zero, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
            simpa using hc.1.symm
          have hb_ok : "expect" ≠ "lifetime" ∧ "expect" ≠ "memcpy" ∧ "expect" ≠ "memmove" ∧
              "expect" ≠ "memset" ∧ "expect" ≠ "assume" ∧ "expect" ≠ "dbg" ∧ "expect" ≠ "powi" ∧
              ¬ ("expect" = "vector" ∧ rest.head? = some "reduce") :=
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, SV.toVal, toValList_eq_map,
            Array.getElem?_eq_getElem (by simp : 0 < #[Val.vec (es.map (SV.toVal V)).toArray, b.toVal V].size),
            List.getElem_toArray, List.getElem_cons_zero, pure, Except.pure, hrs]
          rfl
      · simp [hes] at hcols
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => simp at hsv0_vec
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem vec_call_of_llvm_abs {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name sfx : String}
    {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = ["llvm", "abs", sfx]) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols habs _ hnovec hlanes => ?_⟩
  have habs_t : isLlvmAbs name = true := by unfold isLlvmAbs; rw [hsp]; rfl
  have hnotvec1 := habs habs_t
  have hb_ok : "abs" ≠ "lifetime" ∧ "abs" ≠ "memcpy" ∧ "abs" ≠ "memmove" ∧
      "abs" ≠ "memset" ∧ "abs" ≠ "assume" ∧ "abs" ≠ "dbg" ∧ "abs" ≠ "powi" ∧
      ¬ ("abs" = "vector" ∧ ([sfx] : List String).head? = some "reduce") :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      have hb_lane : svLane n b = some (List.replicate n b) := by
        cases b with
        | vec _ => exact absurd (by simp) hnotvec1
        | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => rfl
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, hb_lane] at hcols
      have ha_lane : svLane n (.vec es) = if es.length == n then some es else none := rfl
      rw [ha_lane] at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some, pure, Option.some.injEq] at hcols
        subst hcols
        have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
            .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
          rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
        have h0 := hlanes 0 hn (by omega)
        rw [int_call_of_llvm hsp hb_ok rfl] at h0
        simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < es.length),
          List.getElem?_replicate, hn, ↓reduceIte, Option.getD_some,
          Array.getElem?_eq_getElem (by simp : 1 < #[es[0].toVal V, b.toVal V].size),
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        cases hfl : Int.V.flag (some (b.toVal V)) with
        | error e =>
          rw [hfl] at h0
          have hnw : Int.Wide.hasWide #[es[0].toVal V, b.toVal V] = false := by
            simpa using (no_wide_of_svs (V := V) (svs := [es[0], b]))
          simp [bind, Except.bind, hnw] at h0
        | ok p =>
          have hlift : Int.V.pure1 (fun w xs => Int.abs p w xs[0]!) #[(SV.vec es).toVal V] =
              .ok (.vec rs.toArray) := by
            have hvl1 : Int.V.vecLen #[(SV.vec es).toVal V] = some n := by
              simp [SV.toVal, toValList_eq_map, Int.V.vecLen, hes]
            have hl1 : (#[(SV.vec es).toVal V]).mapM (Int.V.lanes n) =
                some #[(es.map (SV.toVal V)).toArray] := by
              rw [Array.mapM_eq_mapM_toList]; simp [SV.toVal, toValList_eq_map, Int.V.lanes, hes]
            refine intV_lift_of_lanes hvl1 hl1 hlen fun i hi hi2 => ?_
            have hci := hlanes i hi hi2
            rw [int_call_of_llvm hsp hb_ok rfl] at hci
            have hnovi : Int.V.vecLen #[es[i].toVal V] = none := by
              have hni := hnovec i hi
              simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : i < es.length),
                List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some] at hni
              unfold Int.V.vecLen at hni ⊢
              rw [Array.findSome?_eq_none_iff] at hni ⊢
              intro v hv; exact hni v (by simp at hv ⊢; exact Or.inl hv)
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length),
              List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some,
              Array.getElem?_eq_getElem (by simp : 0 < #[es[i].toVal V, b.toVal V].size),
              Array.getElem?_eq_getElem (by simp : 1 < #[es[i].toVal V, b.toVal V].size),
              List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl,
              bind, Except.bind, Int.V.pure1, Int.V.lift, hnovi] at hci
            have heqi : (#[(es.map (SV.toVal V)).toArray]).map (·[i]!) = #[es[i].toVal V] := by
              apply Array.toList_inj.mp
              have hget : (es.map (SV.toVal V)).toArray[i]! = es[i].toVal V := by
                rw [getElem!_pos _ i (by simp [hes]; omega)]; simp
              simp [hget]
            rw [heqi]
            have hnw : Int.Wide.hasWide #[es[i].toVal V, b.toVal V] = false := by
              simpa using (no_wide_of_svs (V := V) (svs := [es[i], b]))
            cases hi0 : Int.V.ints #[es[i].toVal V] with
            | error err =>
              rw [hi0, hnw] at hci; cases hci
            | ok opt =>
              rw [hi0] at hci
              cases opt with
              | some p' =>
                obtain ⟨w', xs'⟩ := p'
                dsimp only at hci
                simp only [bind, Except.bind, hi0]
                cases ha0 : Int.abs p w' xs'[0]! with
                | error err => rw [ha0, hnw] at hci; cases hci
                | ok v' =>
                  rw [ha0] at hci
                  simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci
                  rw [← hci.1]
              | none =>
                dsimp only at hci
                simp only [bind, Except.bind, hi0]
                cases hw0 : Int.V.width #[es[i].toVal V] with
                | error err => rw [hw0, hnw] at hci; cases hci
                | ok w0 =>
                  rw [hw0] at hci
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci
                  rw [← hci.1]; rfl
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil,
            Array.getElem?_eq_getElem (by simp : 0 < #[(SV.vec es).toVal V, b.toVal V].size),
            Array.getElem?_eq_getElem (by simp : 1 < #[(SV.vec es).toVal V, b.toVal V].size),
            List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl,
            bind, Except.bind, hlift]
          rfl
      · simp [hes] at hcols
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
      cases b with
      | vec _ => exact absurd (by simp) hnotvec1
      | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => simp [svVecLen] at hvl
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem llvm_b_ok {b : String} {rest : List String}
    (h : b ∈ ["fma", "fmuladd", "fshl", "fshr", "sadd", "uadd", "ssub", "usub",
              "smin", "smax", "umin", "umax", "fabs", "floor", "ceil", "trunc",
              "round", "roundeven", "rint", "nearbyint", "sqrt", "minnum", "maxnum", "minimum", "maximum"]) :
    b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
      b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun hc => absurd hc.1 (by decide)⟩

private theorem stripPrec_eq_self {s : String}
    (hf : ¬ ("fast_".toList <+: s.toList)) (hp : ¬ ("precise_".toList <+: s.toList)) :
    Float.stripPrec s = s := by
  have hnone : ∀ (p : String), ¬ (p.toList <+: s.toList) → (s.dropPrefix? p) = none := by
    intro p hnp
    have hs : s.toSlice.startsWith p = false := by
      cases h : s.toSlice.startsWith p
      · rfl
      · exfalso
        have : p.toList <+: s.toList := by
          simpa [String.copy_toSlice] using String.Slice.startsWith_string_iff.mp h
        exact hnp this
    have hsk : s.toSlice.skipPrefix? p = none := by
      rw [String.Slice.skipPrefix?_eq_none_iff]; simp [hs]
    simp [String.dropPrefix?, String.Slice.dropPrefix?, hsk]
  simp [Float.stripPrec, hnone "fast_" hf, hnone "precise_" hp]

private theorem air_fam_plain {fam : String}
    (h : fam ∈ ["clamp", "max3", "min3", "abs", "abs_diff", "median3", "rotate",
                "add_sat", "sub_sat", "hadd", "rhadd", "mul_hi", "mad_hi", "max", "min", "fma"]) :
    (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
      fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
      fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
      fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
    (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
      Concrete.isGeomOrPackFam fam = false ∧ Concrete.isGetBuiltinFam fam = false) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide, ?_, by decide⟩
    rw [Concrete.isGeomOrPackFam, stripPrec_eq_self (by decide) (by decide)]
    decide

private theorem extract_eq_self {α : Type} (a : Array α) {n : Nat} (h : a.size = n) :
    a.extract 0 n = a := by
  subst h; exact array_extract_full a

private theorem extPureScalar_vecCallLift {c : Code} {ctx : ThreadCtx} {ety : Ty} {name : String}
    {svs0 : List SV} {pm : Concrete.Priv} {s s' : SS} {sv : SV}
    (h : (extPureScalar c ety name svs0).run s = .ok (sv, s'))
    (hety : (∃ w, ety = .int w) ∨ (∃ kf, ety = .float kf))
    (hnorm : isNormFC name = false) :
    VecCallLift c.L c.ftz ctx name ety svs0 pm := by
  have hres : c.L.resolve ety = ety := by
    rcases hety with ⟨w, h1⟩ | ⟨kf, h1⟩ <;> rw [h1] <;> rfl
  clear hety
  have hfloat : ∀ {kf}, isFloatTy (c.L.resolve ety) kf = true → ety = .float kf := by
    intro kf h1; rw [hres] at h1; cases ety <;> simp [isFloatTy] at h1; exact congrArg Ty.float h1
  have hint : ∀ {w}, isIntTy (c.L.resolve ety) w = true → ety = .int w := by
    intro w h1; rw [hres] at h1; cases ety <;> simp [isIntTy] at h1; exact congrArg Ty.int h1
  have hif : ∀ {α : Type} {a : α} (b : Bool) (m : SM α) (msg : String),
      ((do (unless b do unsup msg); m) : SM α).run s = .ok (a, s') → b = true := by
    intro α a b m msg hu
    cases b with
    | true => rfl
    | false => simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hu
  have hnv1 : ∀ {x : SV}, ¬ (x matches .vec _) → ∀ y ∈ [x], ¬ (y matches .vec _) := by
    intro x hx y hy; simp at hy; subst hy; exact hx
  have hnv2 : ∀ {x y : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ∀ z ∈ [x, y], ¬ (z matches .vec _) := by
    intro x y hx hy z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have hnv3 : ∀ {x y z : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ¬ (z matches .vec _) →
      ∀ u ∈ [x, y, z], ¬ (u matches .vec _) := by
    intro x y z hx hy hz u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
  unfold extPureScalar at h
  split at h
  · rename_i hfma
    split at h
    · rename_i kf x k' y k'' z
      have hk : (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf) = true := by
        cases h0 : (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf)
        · rw [h0] at h; cases h
        · rfl
      simp only [Bool.and_eq_true] at hk
      have heq := hfloat hk.2; subst heq
      unfold isFma at hfma
      split at hfma
      · rename_i sfx hsp
        exact llvm_perLane_lift hsp (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · rename_i sfx hsp
        exact llvm_perLane_lift hsp (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · rename_i sfx hsp
        exact air_perLane_lift hsp (let ⟨a, b, c, d, _⟩ := air_fam_plain (by decide); ⟨a, b, c, d⟩) (hnv3 (by simp) (by simp) (by simp))
      · cases hfma
    · cases h
  · split at h
    · rename_i left hfun
      split at h
      · rename_i w x w' y w'' z
        have hk : (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w) = true := by
          cases h0 : (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w)
          · rw [h0] at h; cases h
          · rfl
        simp only [Bool.and_eq_true] at hk
        have heq := hint hk.2; subst heq
        obtain ⟨sfx, hsp⟩ := funnel_split hfun
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsp
          exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
            (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
            (hnv3 (by simp) (by simp) (by simp))
        · simp only [↓reduceIte] at hsp
          exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
            (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
            (hnv3 (by simp) (by simp) (by simp))
      · cases h
    · split at h
      · rename_i hexp
        split at h
        · rename_i w x w' y
          have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
            cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
            · rw [h0] at h; cases h
            · rfl
          simp only [Bool.and_eq_true] at hk
          have heq := hint hk.2; subst heq
          unfold isExpect at hexp
          split at hexp
          · rename_i rest hsp
            exact vec_call_of_expect hsp rfl (hnv2 (by simp) (by simp))
          · cases hexp
        · cases h
      · split at h
        · rename_i sg hcl
          split at h
          · rename_i w x w1 lo w2 hi
            have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
              cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
              · rw [h0] at h; cases h
              · rfl
            simp only [Bool.and_eq_true] at hk
            have heq := hint hk.2; subst heq
            unfold clampOf at hcl; split at hcl
            · rename_i sfx1 sfx2 hsp
              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                (hnv3 (by simp) (by simp) (by simp))
            · cases hcl
          · cases h
        · split at h
          · rename_i sg mx hmm3
            split at h
            · rename_i w x w1 y w2 z
              have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                · rw [h0] at h; cases h
                · rfl
              simp only [Bool.and_eq_true] at hk
              have heq := hint hk.2; subst heq
              unfold minmax3Of at hmm3; split at hmm3
              · rename_i sfx1 sfx2 hsp
                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
              · rename_i sfx1 sfx2 hsp
                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
              · cases hmm3
            · cases h
          · split at h
            · rename_i sg habs
              split at h
              · rename_i w x
                have hk : (okW w && isIntTy (c.L.resolve ety) w) = true := by
                  cases h0 : (okW w && isIntTy (c.L.resolve ety) w)
                  · rw [h0] at h; cases h
                  · rfl
                simp only [Bool.and_eq_true] at hk
                have heq := hint hk.2; subst heq
                unfold airAbsOf at habs; split at habs
                · rename_i sfx1 sfx2 hsp
                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                    (fun args hasz => by
                      have hs1 : args = #[args[0]!] := (array_singleton_eq (by simpa using hasz)).symm
                      rw [hs1]; simp [Int.V.airIntr]; rfl)
                    (hnv1 (by simp))
                · cases habs
              · cases h
            · split at h
              · rename_i sg had
                split at h
                · rename_i w x w' y
                  have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                    cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                    · rw [h0] at h; cases h
                    · rfl
                  simp only [Bool.and_eq_true] at hk
                  have heq := hint hk.2; subst heq
                  unfold absDiffOf at had; split at had
                  · rename_i sfx1 sfx2 hsp
                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                      (hnv2 (by simp) (by simp))
                  · cases had
                · cases h
              · split at h
                · rename_i sat dk dt sk hconv
                  obtain ⟨rest, st, hsp, _⟩ := IntObl.convertOf_split hconv
                  unfold extConvertVal at h
                  split at h
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · cases h
                · unfold extMoreVal at h
                  split at h
                  · rename_i sg hmed
                    split at h
                    · rename_i w x w1 y w2 z
                      have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                        cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                        · rw [h0] at h; cases h
                        · rfl
                      simp only [Bool.and_eq_true] at hk
                      have heq := hint hk.2; subst heq
                      unfold median3Of at hmed; split at hmed
                      · rename_i sfx1 sfx2 hsp
                        exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                          (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                          (hnv3 (by simp) (by simp) (by simp))
                      · cases hmed
                    · cases h
                  · split at h
                    · rename_i hrot
                      split at h
                      · rename_i w x w' y
                        have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                          cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                          · rw [h0] at h; cases h
                          · rfl
                        simp only [Bool.and_eq_true] at hk
                        have heq := hint hk.2; subst heq
                        unfold isRotate at hrot; split at hrot
                        · rename_i sfx hsp
                          exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                            (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                            (hnv2 (by simp) (by simp))
                        · cases hrot
                      · cases h
                    · split at h
                      · rename_i hlabs
                        split at h
                        · rename_i w x p
                          have hk : (okW w && isIntTy (c.L.resolve ety) w) = true := by
                            cases h0 : (okW w && isIntTy (c.L.resolve ety) w)
                            · rw [h0] at h; cases h
                            · rfl
                          simp only [Bool.and_eq_true] at hk
                          have heq := hint hk.2; subst heq
                          unfold isLlvmAbs at hlabs; split at hlabs
                          · rename_i sfx hsp
                            exact vec_call_of_llvm_abs hsp rfl (hnv2 (by simp) (by simp))
                          · cases hlabs
                        · cases h
                      · split at h
                        · rename_i sg isAdd hsat
                          split at h
                          · rename_i w x w' y
                            have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                              cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                              · rw [h0] at h; cases h
                              · rfl
                            simp only [Bool.and_eq_true] at hk
                            have heq := hint hk.2; subst heq
                            unfold satArithOf at hsat; split at hsat
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx1 sfx2 hsp
                              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx1 sfx2 hsp
                              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · cases hsat
                          · cases h
                        · split at h
                          · rename_i sg rnd hha
                            split at h
                            · rename_i w x w' y
                              have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                · rw [h0] at h; cases h
                                · rfl
                              simp only [Bool.and_eq_true] at hk
                              have heq := hint hk.2; subst heq
                              unfold haddOf at hha; split at hha
                              · rename_i sfx1 sfx2 hsp
                                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                              · rename_i sfx1 sfx2 hsp
                                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                              · cases hha
                            · cases h
                          · split at h
                            · rename_i sg isMad hmh
                              split at h
                              · rename_i w x w' y
                                have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                  cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                  · rw [h0] at h; cases h
                                  · rfl
                                simp only [Bool.and_eq_true] at hk
                                have heq := hint hk.2; subst heq
                                unfold mulHiOf at hmh; split at hmh
                                · rename_i sfx1 sfx2 hsp
                                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv2 (by simp) (by simp))
                                · rename_i sfx1 sfx2 hsp; cases hmh
                                · cases hmh
                              · rename_i w x w1 y w2 z
                                have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                  cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                                  · rw [h0] at h; cases h
                                  · rfl
                                simp only [Bool.and_eq_true] at hk
                                have heq := hint hk.2; subst heq
                                unfold mulHiOf at hmh; split at hmh
                                · rename_i sfx1 sfx2 hsp; cases hmh
                                · rename_i sfx1 sfx2 hsp
                                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv3 (by simp) (by simp) (by simp))
                                · cases hmh
                              · cases h
                            · split at h
                              · rename_i hnf; rw [hnorm] at hnf; cases hnf
                              · unfold extTailVal at h
                                split at h
                                · rename_i sg mx w x w' y hmm
                                  have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                    cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                    · rw [h0] at h; cases h
                                    · rfl
                                  simp only [Bool.and_eq_true] at hk
                                  have heq := hint hk.2; subst heq
                                  unfold minmaxOf at hmm; split at hmm
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx1 sfx2 hsp
                                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx1 sfx2 hsp
                                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · cases hmm
                                · rename_i kf x
                                  cases ho : fltIntr1 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : isFloatTy (c.L.resolve ety) kf = true := by
                                      cases h0 : isFloatTy (c.L.resolve ety) kf
                                      · rw [h0] at h; cases h
                                      · rfl
                                    have heq := hfloat hk; subst heq
                                    unfold fltIntr1 at ho; split at ho
                                    · rename_i b sfx hsp
                                      have hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
                                          b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce") := by
                                        split at ho
                                        · rename_i hb1; have : b = "fabs" := beq_iff_eq.mp hb1; subst this; exact llvm_b_ok (by decide)
                                        · split at ho
                                          · rename_i hb2
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hb2
                                            rcases hb2 with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact llvm_b_ok (by decide)
                                          · split at ho
                                            · rename_i hb3
                                              simp only [Bool.or_eq_true, beq_iff_eq] at hb3
                                              rcases hb3 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                            · cases ho
                                      exact llvm_perLane_lift hsp hb (hnv1 (by simp))
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1
                                              simp only [Bool.or_eq_true, beq_iff_eq] at h1
                                              rcases h1 with ((h1 | h1) | h1) | h1 <;> (rw [h1]; decide)
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · split at ho
                                                · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv1 (by simp))
                                    · cases ho
                                · rename_i kf x k' y
                                  cases ho : fltIntr2 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : (kf == k' && isFloatTy (c.L.resolve ety) kf) = true := by
                                      cases h0 : (kf == k' && isFloatTy (c.L.resolve ety) kf)
                                      · rw [h0] at h; cases h
                                      · rfl
                                    simp only [Bool.and_eq_true] at hk
                                    have heq := hfloat hk.2; subst heq
                                    unfold fltIntr2 at ho; split at ho
                                    · rename_i b sfx hsp
                                      have hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
                                          b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce") := by
                                        split at ho
                                        · rename_i hb1
                                          simp only [Bool.or_eq_true, beq_iff_eq] at hb1
                                          rcases hb1 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                        · split at ho
                                          · rename_i hb2
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hb2
                                            rcases hb2 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                          · cases ho
                                      exact llvm_perLane_lift hsp hb (hnv2 (by simp) (by simp))
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · split at ho
                                                · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                · split at ho
                                                  · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                  · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv2 (by simp) (by simp))
                                    · cases ho
                                · rename_i kf x k1 y k2 z
                                  cases ho : fltIntr3 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf) = true := by
                                      cases h0 : (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf)
                                      · rw [h0] at h; cases h
                                      · rfl
                                    simp only [Bool.and_eq_true] at hk
                                    have heq := hfloat hk.2; subst heq
                                    unfold fltIntr3 at ho; split at ho
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv3 (by simp) (by simp) (by simp))
                                    · cases ho
                                · cases h

private theorem svVecLen_eq_none_of_noVec : ∀ {l : List SV},
    (∀ x ∈ l, ¬ (x matches .vec _)) → svVecLen l = none
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, ¬ (y matches .vec _) := fun y hy => h y (List.mem_cons_of_mem x hy)
    cases x with
    | vec _ => exact absurd (by simp) hx
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
      simp only [svVecLen]
      exact svVecLen_eq_none_of_noVec hrest

theorem wp_extPureScalar {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extPureScalar c rty name svs) s Q := by
  unfold extPureScalar
  by_cases hfma : isFma name = true
  · simp only [hfma, ↓reduceIte]
    split
    · rename_i kf x k' y k'' z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨hk1, hk2⟩, hres⟩ := hk
      cases fkind_beq hk1; cases fkind_beq hk2
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V kf.bits) = Opq.evalA (.fma kf c.ftz) e.V x y z :=
        u64_opq_eq (o := .fma kf c.ftz) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (v1 g)
      refine ⟨rfl, .flt kf (Float.fma kf c.ftz (u64 (x.val e.V kf.bits)) (u64 (y.val e.V kf.bits)) (u64 (z.val e.V kf.bits))).bits, ?_,
        by show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits)); rw [hu]; rfl⟩
      simpa only [List.map, SV.toVal, List.toArray] using
        IntObl.call_fma (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) hfma (isFloatTy_eq hres)
          (u64 (x.val e.V kf.bits)) (u64 (y.val e.V kf.bits)) (u64 (z.val e.V kf.bits))
    · exact wp_unsup
  have hfmaf : isFma name = false := Bool.eq_false_iff.mpr hfma
  simp only [hfmaf, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i left hleft
    split
    · rename_i w x w' y w'' z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
      obtain ⟨sfx, hsp⟩ := funnel_split hleft
      refine wp_bind (wp_bin e (by decide) fun sm s1 h1 v1 => wp_bind (wp_bin e (by decide)
        fun tt s2 h2 v2 => ?_))
      cases left
      all_goals
        simp only [ite_true, Bool.false_eq_true, ite_false] at hsp ⊢
        refine wp_bind (wp_bin e (by decide) fun hi s3 h3 v3 => wp_bind (wp_bin e (by decide)
          fun lo s4 h4 v4 => wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
          wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5)))) fun g => ?_))))
        have G4 := g.mono h5; have G3 := G4.mono h4; have G2 := G3.mono h3; have G1 := G2.mono h2
        have e1 : sm.val e.V w = (z.val e.V w).umod (BitVec.ofNat w w) := v1 G1
        have e2 : tt.val e.V w = BitVec.ofNat w w - sm.val e.V w := v2 G2
        have e5 : r.val e.V w = hi.val e.V w ||| lo.val e.V w := v5 g
      · have e3 : hi.val e.V w = x.val e.V w <<< tt.val e.V w := v3 G3
        have e4 : lo.val e.V w = y.val e.V w >>> sm.val e.V w := v4 G4
        have hrv : r.val e.V w = IntSpec.fshr (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
          rw [e5, e3, e4, e2, e1]; exact IntObl.fshr_nodes h0 _ _ _
        exact ⟨rfl, _, by
          simpa only [List.map, SV.toVal, List.toArray] using
            IntObl.call_fshr (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hsp (isIntTy_eq hres)
              (x.val e.V w) (y.val e.V w) (z.val e.V w),
          by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv]⟩
      · have e3 : hi.val e.V w = x.val e.V w <<< sm.val e.V w := v3 G3
        have e4 : lo.val e.V w = y.val e.V w >>> tt.val e.V w := v4 G4
        have hrv : r.val e.V w = IntSpec.fshl (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
          rw [e5, e3, e4, e2, e1]; exact IntObl.fshl_nodes h0 _ _ _
        exact ⟨rfl, _, by
          simpa only [List.map, SV.toVal, List.toArray] using
            IntObl.call_fshl (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hsp (isIntTy_eq hres)
              (x.val e.V w) (y.val e.V w) (z.val e.V w),
          by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv]⟩
    · exact wp_unsup
  · split
    · rename_i hexp
      split
      · rename_i w x w' y
        refine wp_if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
        obtain ⟨⟨rfl, _h0, _hw⟩, hres⟩ := hk
        exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨rfl, _,
          by simpa only [List.map, SV.toVal, List.toArray] using
            IntObl.call_expect (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) hexp (isIntTy_eq hres)
              (x.val e.V w) (y.val e.V w), rfl⟩)
      · exact wp_unsup
    · split
      · rename_i sg hcl
        split
        · rename_i w x w1 lo w2 hi
          refine wp_if_unsup fun hk => ?_
          simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
          obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
          have hcall := IntObl.call_clamp (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hcl
            (isIntTy_eq hres) (x.val e.V w) (lo.val e.V w) (hi.val e.V w)
          have hcl_eq : IntSpec.clamp sg (x.val e.V w) (lo.val e.V w) (hi.val e.V w) =
              IntObl.minmax sg false (IntObl.minmax sg true (x.val e.V w) (lo.val e.V w))
                (hi.val e.V w) := rfl
          rw [hcl_eq, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
          cases sg
          all_goals
            simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
            refine wp_bind (wp_cmp e (by decide) fun lt1 s1 h1 v1 =>
              wp_bind (wp_ite e fun m1 s2 h2 v2 =>
                wp_bind (wp_cmp e (by decide) fun lt2 s3 h3 v3 =>
                  wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
            have e4 := v4 g; have e3 := v3 (g.mono h4)
            have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
            simp only [Node.sem, setWidth1] at e1 e3
            exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
              by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                 rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                 simp only [decide_true, Bool.true_and]⟩
        · exact wp_unsup
      · split
        · rename_i sg mx hmm3
          split
          · rename_i w x w1 y w2 z
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
            obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
            have hcall := IntObl.call_minmax3 (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmm3
              (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
            have hm3 : (if mx then IntSpec.max3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w)
                else IntSpec.min3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w)) =
                IntObl.minmax sg mx (IntObl.minmax sg mx (x.val e.V w) (y.val e.V w)) (z.val e.V w) := by
              cases mx <;> rfl
            rw [hm3, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
            cases sg <;> cases mx
            all_goals
              simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
              refine wp_bind (wp_cmp e (by decide) fun lt1 s1 h1 v1 =>
                wp_bind (wp_ite e fun m1 s2 h2 v2 =>
                  wp_bind (wp_cmp e (by decide) fun lt2 s3 h3 v3 =>
                    wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
              have e4 := v4 g; have e3 := v3 (g.mono h4)
              have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
              simp only [Node.sem, setWidth1] at e1 e3
              exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                   rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                   simp only [decide_true, Bool.true_and]⟩
          · exact wp_unsup
        · split
          · rename_i sg habs
            split
            · rename_i w x
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
              obtain ⟨⟨h0, hw⟩, hres⟩ := hk
              have hcall := IntObl.call_air_abs (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw habs
                (isIntTy_eq hres) (x.val e.V w)
              cases sg
              · simp only [Bool.false_eq_true, ite_false]
                exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨rfl, _,
                  by simp only [List.map, SV.toVal, List.toArray]; exact hcall, rfl⟩)
              · simp only [ite_true]
                rw [IntObl.airAbs_ite] at hcall
                refine wp_bind (wp_cmp e (by decide) fun neg s1 h1 v1 =>
                  wp_bind (wp_bin e (by decide) fun nx s2 h2 v2 =>
                    wp_bind (wp_ite e fun r s3 h3 v3 => wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                have e3 := v3 g; have e2 := v2 (g.mono h3); have e1 := v1 ((g.mono h3).mono h2)
                simp only [Node.sem, setWidth1] at e1 e2
                have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                rw [hz] at e1 e2
                exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                  by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                     rw [e3, e2, e1, BitVec.getLsbD_ofBool]
                     simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩
            · exact wp_unsup
          · split
            · rename_i sg had
              split
              · rename_i w x w' y
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_abs_diff (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw had
                  (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
                rw [IntObl.absDiff_ite] at hcall
                cases sg
                all_goals
                  simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
                  refine wp_bind (wp_cmp e (by decide) fun lt s1 h1 v1 =>
                    wp_bind (wp_bin e (by decide) fun d1 s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun d2 s3 h3 v3 =>
                        wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                  have e4 := v4 g; have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e2 e3
                  exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                    by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                       rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool]
                       simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩
              · exact wp_unsup
            · split
              · rename_i sat dk dt sk hconv
                exact wp_extConvertVal (ctx := ctx) e pm hconv k
              · exact wp_extMoreVal (ctx := ctx) e pm k

theorem wp_extPure {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (hnp : svs.all notPtr = true)
    (k : ∀ sv s', SLe s s' → (Good e s' →
      ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extPure c rty name svs) s Q := by
  unfold extPure
  cases hvl : svVecLen svs with
  | none =>
    exact wp_extPureScalar (ctx := ctx) e pm fun sv s' hle hg => k sv s' hle fun g => (hg g).2
  | some n =>
    simp only []
    by_cases hnorm : isNormFC name = true
    · simp only [hnorm, ↓reduceIte]; exact wp_unsup
    have hnormf : isNormFC name = false := Bool.eq_false_iff.mpr hnorm
    simp only [hnormf, Bool.false_eq_true, ↓reduceIte]
    have habsf_if : ∀ {α : Type} {s0 : SS} {Q0 : α → SS → Prop} (b : Bool) (m1 m2 : SM α),
        Wp m1 s0 Q0 → (b = false → Wp m2 s0 Q0) → Wp (if b then m1 else m2) s0 Q0 := by
      intro α s0 Q0 b m1 m2 h1 h2
      cases b with
      | false => exact h2 rfl
      | true => exact h1
    refine habsf_if _ _ _ wp_unsup fun habsf => ?_
    refine habsf_if _ _ _ wp_unsup fun hexpf => ?_
    cases hrty : c.L.resolve rty with
    | vec n' ety =>
      simp only []
      refine wp_if_unsup fun hetyB => ?_
      have hety : (∃ w, ety = .int w) ∨ (∃ kf, ety = .float kf) := by
        cases ety <;> simp at hetyB
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      refine wp_if_unsup fun hnB => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnB
      obtain ⟨hnEq, hn⟩ := hnB
      rw [hnEq] at hrty
      cases hcols : svs.mapM (svLane n) with
      | none => exact wp_unsup
      | some cols =>
        simp only []
        have hstep : ∀ i s0 (Q0 : SV → SS → Prop),
            (∀ b s1, SLe s0 s1 → (Good e s1 →
              VecCallLift c.L c.ftz ctx name ety (cols.map (·.getD i .unset)) pm ∧
              ∃ v', Concrete.call c.L c.ftz ctx name ety
                  ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some v', pm.mem) ∧
                SVOK e.V b v') → Q0 b s1) →
            Wp (extPureScalar c ety name (cols.map (·.getD i .unset))) s0 Q0 := by
          intro i s0 Q0 k0 sv1 s1 hrun
          have hvlift := extPureScalar_vecCallLift (ctx := ctx) (pm := pm) hrun hety hnormf
          exact wp_extPureScalar (ctx := ctx) e pm (fun b s' hle hgood =>
            k0 b s' hle fun g => by
              obtain ⟨hnpi, v', hcalli, hsvi⟩ := hgood g
              have hpmi : ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray.mapM pm.val =
                  .ok ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray := by
                rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm e.V hnpi]; rfl
              simp only [Concrete.ops, hpmi, bind, Except.bind] at hcalli
              have hcalli' : Concrete.call c.L c.ftz ctx name ety
                  ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some v', pm.mem) := by
                cases hc0 : Concrete.call c.L c.ftz ctx name ety
                    ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem with
                | error err => rw [hc0] at hcalli; cases hcalli
                | ok p0 =>
                  rw [hc0] at hcalli
                  simp only [Except.mapError, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcalli
                  obtain ⟨h1, h2⟩ := hcalli
                  have hmem : p0.2 = pm.mem := congrArg Concrete.Priv.mem h2
                  rw [← h1, ← hmem]
              exact ⟨hvlift, v', hcalli', hsvi⟩) sv1 s1 hrun
        refine wp_bind (wp_mapM_sm (e := e) hstep (List.range n) fun lanes s' hle hlanes =>
          wp_pure (k (.vec lanes) s' hle fun g => ?_))
        obtain ⟨hlen, hall⟩ := hlanes g
        have hlen' : lanes.length = n := by simpa using hlen
        have hall' : ∀ i (hi : i < n),
            VecCallLift c.L c.ftz ctx name ety (cols.map (·.getD i .unset)) pm ∧
            ∃ v', Concrete.call c.L c.ftz ctx name ety
                ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some v', pm.mem) ∧
              SVOK e.V (lanes[i]'(by omega)) v' := by
          intro i hi
          have h1 := hall i (by simp [hi]) (by omega)
          simp only [List.getElem_range] at h1
          exact h1
        let rs : List Val := (List.range n).map fun i =>
          if h : i < n then Classical.choose (hall' i h).2 else default
        have hrs_len : rs.length = n := by simp [rs]
        have hrs_ok : ∀ i (h1 : i < n) (h2 : i < rs.length),
            Concrete.call c.L c.ftz ctx name ety
              ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some rs[i], pm.mem) ∧
            SVOK e.V (lanes[i]'(by omega)) rs[i] := by
          intro i h1 h2
          have hspec := Classical.choose_spec (hall' i h1).2
          have hget : rs[i] = Classical.choose (hall' i h1).2 := by simp [rs, h1]
          rw [hget]; exact hspec
        have hsvs_ok : SVsOK e.V lanes rs :=
          svsOK_of_getElem (by omega) fun i hi1 hi2 => (hrs_ok i (by omega) hi2).2
        have hvl0 := (hall' 0 hn).1
        obtain ⟨hclen, -, -⟩ := svLane_mapM_toVal (V := e.V) hcols
        have habs_imp : isLlvmAbs name = true → ¬ (svs.getD 1 .unset matches .vec _) := by
          intro h1 h2
          cases hd1 : svs.getD 1 .unset <;> rw [hd1] at h2 habsf <;> simp [h1] at h2 habsf
        have hexp_imp : isExpect name = true → svs.getD 0 .unset matches .vec _ := by
          intro h1
          exact Classical.byContradiction fun h2 => by
            cases hd0 : svs.getD 0 .unset <;> rw [hd0] at h2 hexpf <;> simp [h1] at h2 hexpf
        have hnovec : ∀ i (hi : i < n),
            Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray = none := by
          intro i hi
          exact svVecLen_none_toVal (svVecLen_eq_none_of_noVec (hall' i hi).1.1)
        refine ⟨.vec rs.toArray, ?_, ?_⟩
        · exact hvl0.2 n rty svs cols rs e.V hrty hn hrs_len (by simp [hclen]) hnp hvl hcols
            habs_imp hexp_imp hnovec (fun i hi hi2 => (hrs_ok i hi hi2).1)
        · show SVsOK e.V lanes rs.toArray.toList
          simpa using hsvs_ok
    | _ => exact wp_unsup

private theorem s64_ofNat_eq {w n : Nat} (hw : okW w = true) (hn : n < 2 ^ w) :
    (if (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) then ((UInt64.ofNat n).toNat : Int) - 2 ^ 64
     else ((UInt64.ofNat n).toNat : Int)) =
    (if n ≥ (0x8000000000000000 : Nat) then (n : Int) - 2 ^ 64 else (n : Int)) := by
  have hw64 : w ≤ 64 := by simp [okW] at hw; omega
  have hlt64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hw64)
  have ht : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
  have hge : (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) ↔ n ≥ (0x8000000000000000 : Nat) := by
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, ht]; rfl
  by_cases h : n ≥ (0x8000000000000000 : Nat)
  · simp [hge.mpr h, h, ht]
  · simp [show ¬ (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) from fun hc => h (hge.mp hc), h, ht]

private theorem u64_imm_eq {w n : Nat} (hw : okW w = true) (hn : n < 2 ^ w) (V : Nat → PBV) :
    u64 ((Arg.imm n).val V w) = UInt64.ofNat n := by
  have hw64 : w ≤ 64 := by simp [okW] at hw; omega
  have hlt64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hw64)
  apply UInt64.toNat_inj.mp
  unfold u64
  simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]

private theorem matPairS_ok {V : Nat → PBV} {sv : SV} {vc : Val} {p : Int × Int} {ss ss' : SS}
    (hsv : SVOK V sv vc) (h : (matPairS sv).run ss = .ok (p, ss')) :
    ss' = ss ∧ ∃ w1 w2 a b, vc = .vec #[.int w1 a, .int w2 b] ∧
      ((if a ≥ (0x8000000000000000 : UInt64) then (a.toNat : Int) - 2 ^ 64 else (a.toNat : Int)),
       (if b ≥ (0x8000000000000000 : UInt64) then (b.toNat : Int) - 2 ^ 64 else (b.toNat : Int))) = p := by
  unfold matPairS at h
  cases sv with
  | vec es =>
    cases es with
    | nil => cases h
    | cons e0 es1 =>
      cases e0 with
      | int w1 a1 =>
        cases a1 with
        | node _ => cases h
        | imm a =>
          cases es1 with
          | nil => cases h
          | cons e1 es2 =>
            cases e1 with
            | int w2 a2 =>
              cases a2 with
              | node _ => cases h
              | imm b =>
                cases es2 with
                | cons _ _ => cases h
                | nil =>
                  dsimp only at h
                  split at h
                  · rename_i hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    obtain ⟨⟨⟨hw1, ha⟩, hw2⟩, hb⟩ := hcond
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hvc_eq : ∃ v0 v1, vc = .vec #[v0, v1] ∧
                        SVOK V (.int w1 (.imm a)) v0 ∧ SVOK V (.int w2 (.imm b)) v1 := by
                      cases vc with
                      | vec vcs =>
                        simp only [SVOK] at hsv
                        have hlen := SVsOK.length hsv
                        cases hvl : vcs.toList with
                        | nil => simp [hvl] at hlen
                        | cons v0 rest1 =>
                          cases rest1 with
                          | nil => simp [hvl] at hlen
                          | cons v1 rest2 =>
                            cases rest2 with
                            | cons _ _ => simp [hvl] at hlen
                            | nil =>
                              rw [hvl] at hsv
                              obtain ⟨hv0, hv1, _⟩ := hsv
                              exact ⟨v0, v1, congrArg Val.vec (Array.toList_inj.mp hvl), hv0, hv1⟩
                      | _ => simp [SVOK] at hsv
                    obtain ⟨v0, v1, rfl, hv0, hv1⟩ := hvc_eq
                    simp only [SVOK] at hv0 hv1
                    refine ⟨rfl, w1, w2, UInt64.ofNat a, UInt64.ofNat b, ?_, ?_⟩
                    · rw [hv0, hv1, u64_imm_eq hw1 ha, u64_imm_eq hw2 hb]
                    · rw [s64_ofNat_eq hw1 ha, s64_ofNat_eq hw2 hb]
                  · cases h
            | _ => cases h
      | _ => cases h
  | _ => cases h

private theorem getD_of_toList {α : Type} [Inhabited α] {arr : Array α} {i : Nat} {x : α}
    (h : arr.toList[i]? = some x) : arr.getD i default = x := by
  by_cases hi : i < arr.size
  · simp only [Array.getD, hi, ↓reduceDIte]
    rw [List.getElem?_eq_getElem (by simpa using hi)] at h
    simp only [Option.some.injEq] at h
    exact h
  · have hge : arr.toList.length ≤ i := by simp; omega
    simp [List.getElem?_eq_none hge] at h

private theorem wp_matOffsetsS (e : SEnv) {lane esz : Nat} {rest : List SV} {restC : Array Val}
    (hrest : SVsOK e.V rest restC.toList) {s : SS} {Q : (Int × Int) → SS → Prop}
    (k : ∀ d0 d1 s', SLe s s' →
      Group.matOffsets lane esz restC = .ok (d0, d1) → Q (d0, d1) s') :
    Wp (matOffsetsS lane esz rest) s Q := by
  intro ⟨d0, d1⟩ s' h
  have hbind : ∀ {α β : Type} {m : SM α} {f : α → SM β} {s0 s2 : SS} {b : β},
      (m >>= f).run s0 = .ok (b, s2) → ∃ a s1, m.run s0 = .ok (a, s1) ∧ (f a).run s1 = .ok (b, s2) := by
    intro _ _ m f s0 s2 b hb
    simp only [StateT.run, bind, StateT.bind, Except.bind] at hb
    cases hm : m s0 with
    | error _ => rw [hm] at hb; cases hb
    | ok p => rw [hm] at hb; exact ⟨p.1, p.2, hm, hb⟩
  unfold matOffsetsS at h
  obtain ⟨⟨st, org⟩, s1, hstorg, hret⟩ := hbind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
  unfold matStOrgS at hstorg
  dsimp only at hstorg
  cases rest with
  | nil => cases hstorg
  | cons r0 rs1 =>
    cases hrc0 : restC.toList with
    | nil => rw [hrc0] at hrest; exact hrest.elim
    | cons vc0 vcs1 =>
      rw [hrc0] at hrest
      obtain ⟨h0, hrest1⟩ := hrest
      have hget0 : restC[0]? = some vc0 := by rw [← Array.getElem?_toList, hrc0]; rfl
      cases r0 with
      | int w a =>
        cases a with
        | node _ => cases hstorg
        | imm ev =>
          cases rs1 with
          | nil => cases hstorg
          | cons o rs2 =>
            cases rs2 with
            | nil => cases hstorg
            | cons rt rs3 =>
              cases rt with
              | int wt at0 =>
                cases at0 with
                | node _ => cases hstorg
                | imm tv =>
                  cases vcs1 with
                  | nil => exact hrest1.elim
                  | cons vc1 vcs2 =>
                    cases vcs2 with
                    | nil => exact hrest1.2.elim
                    | cons vc2 vcs3 =>
                      obtain ⟨h1, h2, _⟩ := hrest1
                      have hget1 : restC.getD 1 default = vc1 := getD_of_toList (by simp [hrc0])
                      have hget2 : restC[2]? = some vc2 := by rw [← Array.getElem?_toList, hrc0]; rfl
                      dsimp only at hstorg
                      split at hstorg
                      · rename_i hcond
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                        obtain ⟨⟨⟨hw, hev⟩, hwt⟩, htv⟩ := hcond
                        obtain ⟨org0, s1', hp1, htail⟩ := hbind hstorg
                        obtain ⟨rfl, ow1, ow2, oa, ob, hvc1, horg⟩ := matPairS_ok h1 hp1
                        simp only [SVOK] at h0 h2
                        have hlt64 : tv < 2 ^ 64 := Nat.lt_of_lt_of_le htv
                          (Nat.pow_le_pow_right (by omega) (by simp [okW] at hwt; omega))
                        split at htail
                        · rename_i ht0
                          have ht0' : tv = 0 := beq_iff_eq.mp ht0
                          subst ht0'
                          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htail
                          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htail
                          refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
                          unfold Group.matOffsets
                          rw [hget0, h0, u64_imm_eq hw hev, hget1, hvc1, hget2, h2, u64_imm_eq hwt htv]
                          dsimp only [bind, Except.bind, pure, Except.pure]
                          rw [← horg, s64_ofNat_eq hw hev]
                          rfl
                        · rename_i htn0
                          have htn0' : tv ≠ 0 := fun hz => htn0 (beq_iff_eq.mpr hz)
                          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htail
                          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htail
                          refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
                          unfold Group.matOffsets
                          have hne0 : UInt64.ofNat tv ≠ 0 := fun hz => by
                            have := congrArg UInt64.toNat hz
                            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at this
                            exact htn0' this
                          rw [hget0, h0, u64_imm_eq hw hev, hget1, hvc1, hget2, h2, u64_imm_eq hwt htv]
                          cases huv : UInt64.ofNat tv with
                          | ofBitVec bv =>
                            cases bv with
                            | ofFin fin =>
                              cases fin with
                              | mk n hn =>
                                cases n with
                                | zero =>
                                  exfalso; apply hne0; rw [huv]; rfl
                                | succ _ =>
                                  dsimp only [bind, Except.bind, pure, Except.pure]
                                  rw [← horg, s64_ofNat_eq hw hev]
                                  rfl
                      · cases hstorg
              | _ => cases hstorg
      | vec _ =>
        cases rs1 with
        | nil => cases hstorg
        | cons svS rs2 =>
          cases rs2 with
          | nil => cases hstorg
          | cons svO rs3 =>
            cases vcs1 with
            | nil => exact hrest1.elim
            | cons vc1 vcs2 =>
              cases vcs2 with
              | nil => exact hrest1.2.elim
              | cons vc2 vcs3 =>
                obtain ⟨h1, h2, _⟩ := hrest1
                have hget1 : restC.getD 1 default = vc1 := getD_of_toList (by simp [hrc0])
                have hget2 : restC.getD 2 default = vc2 := getD_of_toList (by simp [hrc0])
                cases vc0 with
                | vec _ =>
                  obtain ⟨st0, s1', hp1, htail1⟩ := hbind hstorg
                  obtain ⟨rfl, sw1, sw2, sa, sb, hvc1, hst⟩ := matPairS_ok h1 hp1
                  obtain ⟨org0, s2', hp2, htail2⟩ := hbind htail1
                  obtain ⟨rfl, ow1, ow2, oa, ob, hvc2, horg⟩ := matPairS_ok h2 hp2
                  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htail2
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htail2
                  refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
                  unfold Group.matOffsets
                  rw [hget0, hget1, hvc1, hget2, hvc2]
                  dsimp only [bind, Except.bind, pure, Except.pure]
                  rw [← hst, ← horg]
                  rfl
                | _ => simp [SVOK] at h0
      | _ => cases hstorg

private theorem wp_shiftOffS (e : SEnv) (off : Arg) (d : Int) {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' →
      (Good e s' → (off.val e.V 64).toInt + d = (r.val e.V 64).toInt) → Q r s') :
    Wp (shiftOffS off d) s Q := by
  unfold shiftOffS
  cases hdi : offImm d with
  | none => exact wp_unsup
  | some di =>
    simp only [offImm] at hdi
    split at hdi
    · rename_i hrange
      simp only [Option.some.injEq] at hdi
      subst hdi
      refine wp_bind (wp_bin e (by decide) fun r s1 h1 v1 => ?_)
      refine wp_bind (wp_noOvf e (wp_sextE e) (by decide) (F := (· + ·)) (fun _ _ => rfl)
        fun cc s2 h2 v2 => wp_bind (wp_oblige e fun s3 h3 v3 => wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)))
      have g2 := g.mono h3
      have g1 := g2.mono h2
      have hr : r.val e.V 64 = off.val e.V 64 + (Arg.imm (d % (2 ^ 64 : Int)).toNat).val e.V 64 := v1 g1
      have hov := (v2 g2).mp (v3 g)
      rw [hr] at hov
      have hd : (Arg.imm (d % (2 ^ 64 : Int)).toNat).val e.V 64 = BitVec.ofInt 64 d := by
        apply BitVec.eq_of_toNat_eq
        simp only [Arg.val, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        omega
      have htoInt := ptr_add_toInt hd hov
      rw [← hr] at htoInt
      have hwrap : Concrete.wrap64 d = d := by
        unfold Concrete.wrap64
        dsimp only
        split <;> omega
      rw [hwrap] at htoInt
      exact htoInt.symm
    · cases hdi

private theorem c_matInit_filled {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {n : Nat} {e : Ty} {v : Val} {rest : List Val} {vs : Array Val} {pm : Concrete.Priv}
    (hname : matInitOf name = some true) (hrty : L.resolve rty = .vec n e)
    (hvs : vs.toList = v :: rest) (hm : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm =
      .ok (some (.vec (Array.replicate n v)), pm) := by
  simp only [Concrete.ops, hm, bind, Except.bind]
  unfold matInitOf at hname
  split at hname
  · rename_i fam r heq
    split at hname
    · rename_i hsw
      dsimp only at hname
      split at hname
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hop⟩ := hcond
        have hget0 : vs[0]? = some v := by rw [← Array.getElem?_toList, hvs]; rfl
        simp only [AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte, hop, Concrete.matrix, hrty, hget0,
          bind, Except.bind, pure, Except.pure]
        rfl
      · split at hname <;> cases hname
    · cases hname
  · cases hname

private theorem c_matInit_diag {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {n : Nat} {e : Ty} {k : FKind} {v : Val} {rest : List Val} {vs : Array Val} {pm : Concrete.Priv}
    (hname : matInitOf name = some false)
    (hrty : L.resolve rty = .vec n e) (he : L.resolve e = .float k)
    (hvs : vs.toList = v :: rest) (hm : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm =
      .ok (some (.vec (#[if (Group.fragCoords (ctx.tidx % ctx.simdWidth)).1 == (Group.fragCoords (ctx.tidx % ctx.simdWidth)).2 then v else .flt k 0,
          if (Group.fragCoords (ctx.tidx % ctx.simdWidth)).1 == (Group.fragCoords (ctx.tidx % ctx.simdWidth)).2 + 1 then v else .flt k 0] ++
        Array.replicate (n - 2) (.flt k 0))), pm) := by
  simp only [Concrete.ops, hm, bind, Except.bind]
  unfold matInitOf at hname
  split at hname
  · rename_i fam r heq
    split at hname
    · rename_i hsw
      dsimp only at hname
      split at hname
      · cases hname
      · split at hname
        · rename_i hcond
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          have hget0 : vs[0]? = some v := by rw [← Array.getElem?_toList, hvs]; rfl
          rcases hcond with ⟨rfl, hop⟩ | ⟨rfl, hop⟩
          · simp only [AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte, hop, Concrete.matrix, hrty, he, hget0,
              bind, Except.bind, pure, Except.pure]
            rfl
          · simp only [AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte, hop, Concrete.matrix, hrty, he, hget0,
              bind, Except.bind, pure, Except.pure]
            rfl
        · cases hname
    · cases hname
  · cases hname

include hc in
theorem sim_ext {s : STh} {t : Thread} (ht : ThOK e.V s t pm)
    (hlane : t.ctx.tidx % Group.SIMD = s.lane ∧ t.ctx.simdWidth = Group.SIMD)
    {name : String} {rty : Ty}
    {args : Array Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ext name rty args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  obtain ⟨hfn, hpc, hr, hall, hrd, hst, hdp, hsteps, hpr⟩ := ht
  simp only at hfn hpc hr hall hrd hst hdp hsteps hpr hlane
  subst hfn hpc hrd hdp
  have haux : ThAux e.V s allocs stack pm := ⟨hall, hst, hpr⟩
  have hci : ((yprog p).fns.getD s.fn default).code.getD s.pc default = ⟨.ext name rty args, dst, line, note⟩ := by
    rw [show (yprog p).fns = p.fns from rfl, ← hc.1, hins]
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  by_cases hni : (name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call") = true
  · simp only [hni, ↓reduceIte]; exact wp_unsup
  have hniF : (name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call") = false :=
    Bool.eq_false_iff.mpr hni
  simp only [hniF, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hni1, hni2⟩ := Bool.or_eq_false_iff.mp hniF
  by_cases hms : isMatStore name = true
  · -- air.simdgroup_matrix_8x8_store
    simp only [hms, ↓reduceIte]
    cases hargs : args.toList with
    | nil => exact wp_unsup
    | cons vOp restOps =>
      refine wp_bind (wp_fetchS e hr vOp fun vFrag hvFrag => ?_)
      cases vFrag with
      | vec ves =>
        cases ves with
        | nil => exact wp_unsup
        | cons e0 ves1 =>
          cases ves1 with
          | nil => exact wp_unsup
          | cons e1 ves2 =>
            refine wp_bind (wp_discard (wp_defined fun he0d => ?_))
            refine wp_bind (wp_discard (wp_defined fun he1d => ?_))
            cases e0 with
            | flt k0 a0 =>
              cases e1 with
              | flt k1 a1 =>
                dsimp only
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hk
                obtain ⟨hk_eq, hk_nd⟩ := hk
                subst hk_eq
                refine wp_bind (wp_mapM_fetch e hr restOps fun restVs hrestVs hrestUn => ?_)
                cases restVs with
                | nil => exact wp_unsup
                | cons pSv rest =>
                  cases pSv with
                  | ptr as al off =>
                    dsimp only
                    refine wp_if_unsup fun hptr => ?_
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
                    obtain ⟨⟨has0, has3⟩, hrestNoPtr⟩ := hptr
                    cases hinfo : c.L.info (.float k0) with
                    | error _ => exact wp_unsup
                    | ok ti =>
                      dsimp only
                      refine wp_if_unsup fun htsz => ?_
                      have hti_sz : ti.size = k0.bits / 8 := beq_iff_eq.mp htsz
                      have hcsz : (Concrete.codec c.L c.ftz).size (.float k0) = ti.size := by
                        simp only [Concrete.codec, Concrete.size, hinfo]; rfl
                      have hpos_sz : 0 < ti.size := by rw [hti_sz]; cases k0 <;> simp_all [FKind.bits]
                      have hrest_svs : SVsOK e.V rest ((args.map (fetch regs)).extract 2 (args.map (fetch regs)).size).toList := by
                        have hmap : (args.map (fetch regs)).toList = fetch regs vOp :: restOps.map (fetch regs) := by
                          rw [Array.toList_map, hargs, List.map_cons]
                        have hrestC : restOps.map (fetch regs) =
                            (Val.ptr as ⟨al, (off.val e.V 64).toInt⟩) :: (rest.map (SV.toVal e.V)) := by
                          simpa [List.map_cons, SV.toVal] using svs_vals hrestVs hrestUn
                        have hlen_args : args.size = rest.length + 2 := by
                          have h1 : args.size = restOps.length + 1 := by
                            simpa [Array.length_toList] using congrArg List.length hargs
                          have h2 : restOps.length = rest.length + 1 := by
                            have := congrArg List.length hrestC; simp at this; exact this
                          omega
                        have hex : ((args.map (fetch regs)).extract 2 (args.map (fetch regs)).size).toList =
                            rest.map (SV.toVal e.V) := by
                          rw [Array.toList_extract, hmap, hrestC]
                          simp only [List.extract_eq_take_drop, List.drop_succ_cons, List.drop_zero,
                            Array.size_map, hlen_args, Nat.add_sub_cancel]
                          exact List.take_of_length_le (by simp)
                        rw [hex]
                        rw [hrestC] at hrestVs
                        exact hrestVs.2
                      refine wp_bind (wp_matOffsetsS e hrest_svs fun d0 d1 s1 hle1 hmat => ?_)
                      refine wp_bind (wp_shiftOffS e off d0 fun off0 s2 hle2 hoff0 => ?_)
                      refine wp_bind (wp_shiftOffS e off d1 fun off1 s3 hle3 hoff1 => ?_)
                      refine wp_pure fun g => ?_
                      have hv_vec : ∃ es, fetch regs vOp = .vec es ∧ SVsOK e.V (.flt k0 a0 :: .flt k0 a1 :: ves2) es.toList := by
                        cases hfv : fetch regs vOp with
                        | vec es => rw [hfv] at hvFrag; exact ⟨es, rfl, hvFrag⟩
                        | _ => rw [hfv] at hvFrag; exact hvFrag.elim
                      obtain ⟨es, hfv, hesOK⟩ := hv_vec
                      have e1_ok : (args.map (fetch regs)).any isUnset = false := by
                        rw [← Array.any_toList, Array.toList_map, hargs, List.map_cons, List.any_cons, hfv]
                        obtain ⟨cr1, -, -, -⟩ := svs_clean hrestVs hrestUn
                        simp [isUnset, cr1]
                      have hrest_head : ∃ pC restC, restOps.map (fetch regs) = pC :: restC ∧
                          pC = .ptr as ⟨al, (off.val e.V 64).toInt⟩ := by
                        have hv := svs_vals hrestVs hrestUn
                        simp only [List.map_cons, SV.toVal] at hv
                        exact ⟨_, _, hv, rfl⟩
                      obtain ⟨pC, restC, hrestMap, hpC⟩ := hrest_head
                      have e2_ok : (args.map (fetch regs)).any (yprog p).shared = true := by
                        rw [← Array.any_toList, Array.toList_map, hargs, List.map_cons, hrestMap]
                        simp only [List.any_cons, hpC, Prog.shared, yprog, Bool.true_and]
                        have hne0 : (as != 0) = true := by simp; omega
                        have hne4 : (as != 4) = true := by simp; omega
                        cases c.sharedAlloc al <;> simp [hne0, hne4]
                      have hms_parts : name.startsWith "air.simdgroup_matrix_8x8_store" = true ∧
                          name.startsWith "llvm.lifetime" = false ∧
                          name.startsWith "air.simdgroup_matrix_8x8_load" = false := by
                        unfold isMatStore at hms
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hms
                        exact ⟨hms.1.1, hms.1.2, hms.2⟩
                      have hvs0 : (args.map (fetch regs))[0]? = some (.vec es) := by
                        rw [← Array.getElem?_toList, Array.toList_map, hargs, List.map_cons, hfv]; rfl
                      have hvs1 : (args.map (fetch regs))[1]? = some (.ptr as ⟨al, (off.val e.V 64).toInt⟩) := by
                        rw [← Array.getElem?_toList, Array.toList_map, hargs, List.map_cons, hrestMap, hpC]; rfl
                      have hes_len : 2 ≤ es.size := by
                        have := SVsOK.length hesOK; simp at this; omega
                      have hes0_ok : SVOK e.V (.flt k0 a0) (es.getD 0 default) := by
                        have h0 := SVsOK.getElem hesOK 0 (by simp) (by simp; omega)
                        simp only [Array.getD, show 0 < es.size by omega, ↓reduceDIte]
                        exact h0
                      have hes1_ok : SVOK e.V (.flt k0 a1) (es.getD 1 default) := by
                        have h1 := SVsOK.getElem hesOK 1 (by simp) (by simp; omega)
                        simp only [Array.getD, show 1 < es.size by omega, ↓reduceDIte]
                        exact h1
                      have hleaf : es[0]? >>= Group.leafTy = some (.float k0) := by
                        have h0 := SVsOK.getElem hesOK 0 (by simp) (by simp; omega)
                        simp only [List.getElem_cons_zero, Array.getElem_toList, SVOK] at h0
                        rw [Array.getElem?_eq_getElem (by omega : 0 < es.size), h0]
                        rfl
                      show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
                      unfold Eval.step
                      simp only [hci, e1_ok, e2_ok, hni1, hni2, Bool.false_eq_true, ite_false]
                      have hys : (yprog p).yieldShared = true := rfl
                      simp only [hys, Bool.true_and, ite_true]
                      refine ⟨⟨k0, rfl, hk_nd⟩, _, name, rty, args.map (fetch regs), line, as, al,
                        off0, off1, d0, d1, es, rfl, hms_parts.2.1, hms_parts.2.2, hms_parts.1,
                        hvs0, hleaf, hes0_ok, hes1_ok, rfl, rfl, has0, has3, by omega,
                        ⟨(off.val e.V 64).toInt, hvs1, by rw [hlane.1, hcsz]; exact hmat,
                          hoff0 (g.mono hle3), hoff1 g⟩,
                        ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
                  | _ => exact wp_unsup
              | _ => exact wp_unsup
            | _ => exact wp_unsup
      | _ => exact wp_unsup
  have hmsf : isMatStore name = false := Bool.eq_false_iff.mpr hms
  simp only [hmsf, Bool.false_eq_true, ↓reduceIte]
  refine wp_bind (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_)
  obtain ⟨c1, -, c3, -⟩ := svs_clean hsvs hun
  have e1 : (args.map (fetch regs)).any isUnset = false := by
    rw [← Array.any_toList, Array.toList_map]; exact c1
  have e3 : (args.map (fetch regs)).any hasUndef = false := by
    rw [← Array.any_toList, Array.toList_map]; exact c3
  -- the concrete step when no argument is a pointer
  have hconc : svs.all notPtr = true → Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
      ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm () =
      match (Concrete.ops c.L c.ftz).call ctx name rty (args.map (fetch regs)) pm with
      | .ok (some v, m') =>
        .next ⟨ctx, s.fn, s.pc + 1, regs.setIfInBounds dst v, allocs, s.rdst, stack, s.depth,
          steps + 1, notes ||| (note ||| undefNote false), pend⟩ m' ()
      | .ok (none, m') => .next ⟨ctx, s.fn, s.pc + 1, regs, allocs, s.rdst, stack, s.depth, steps + 1,
          notes ||| undefNote false, pend⟩ m' ()
      | .error f => .stop (.fault f line)
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps + 1, notes, pend⟩ pm () := by
    intro hn
    have e2 : (args.map (fetch regs)).any (yprog p).shared = false := by
      rw [← Array.any_toList, Array.toList_map]; exact svs_noShared _ hsvs hun hn
    unfold Eval.step
    simp only [hci]
    simp only [e1, e2, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
    generalize (Concrete.ops c.L c.ftz).call ctx name rty (args.map (fetch regs)) pm = r
    rcases r with f | ⟨_ | v, m'⟩ <;> rfl
  have hA : args.map (fetch regs) = (svs.map (SV.toVal e.V)).toArray :=
    Array.toList_inj.mp (by rw [Array.toList_map, svs_vals hsvs hun])
  by_cases hml : isMatLoad name = true
  · -- air.simdgroup_matrix_8x8_load
    simp only [hml, ↓reduceIte]
    cases rty with
    | vec n ety =>
      cases ety with
      | float k =>
        cases svs with
        | nil => exact wp_unsup
        | cons pSv rest =>
          cases pSv with
          | ptr as al off =>
            dsimp only
            refine wp_if_unsup fun hcond => ?_
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
            obtain ⟨⟨⟨⟨hn2, hk_nd⟩, has0⟩, has3⟩, hrestNoPtr⟩ := hcond
            cases hinfo : c.L.info (.float k) with
            | error _ => exact wp_unsup
            | ok ti =>
              dsimp only
              refine wp_if_unsup fun htsz => ?_
              have hti_sz : ti.size = k.bits / 8 := beq_iff_eq.mp htsz
              have hcsz : (Concrete.codec c.L c.ftz).size (.float k) = ti.size := by
                simp only [Concrete.codec, Concrete.size, hinfo]; rfl
              have hpos_sz : 0 < ti.size := by rw [hti_sz]; cases k <;> simp_all [FKind.bits]
              have hrest_svs : SVsOK e.V rest ((args.map (fetch regs)).extract 1 (args.map (fetch regs)).size).toList := by
                have hA_list : args.toList.map (fetch regs) =
                    (Val.ptr as ⟨al, (off.val e.V 64).toInt⟩) :: rest.map (SV.toVal e.V) := by
                  simpa [List.map_cons, SV.toVal] using svs_vals hsvs hun
                rw [hA, Array.toList_extract]
                simp only [List.toList_toArray, List.map_cons, List.extract_eq_take_drop, List.drop_succ_cons,
                  List.drop_zero, List.size_toArray, List.length_cons,
                  Nat.sub_add_cancel (by omega : 1 ≤ rest.length + 1)]
                rw [List.take_of_length_le (by simp)]
                rw [hA_list] at hsvs
                exact hsvs.2
              refine wp_bind (wp_matOffsetsS e hrest_svs fun d0 d1 s1 hle1 hmat => ?_)
              refine wp_bind (wp_shiftOffS e off d0 fun off0 s2 hle2 hoff0 => ?_)
              refine wp_bind (wp_shiftOffS e off d1 fun off1 s3 hle3 hoff1 => ?_)
              refine wp_pure fun g => ?_
              have e2_ok : (args.map (fetch regs)).any (yprog p).shared = true := by
                rw [hA, ← Array.any_toList]
                simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, Prog.shared, yprog, Bool.true_and]
                have hne0 : (as != 0) = true := by simp; omega
                have hne4 : (as != 4) = true := by simp; omega
                cases c.sharedAlloc al <;> simp [hne0, hne4]
              have hml_parts : name.startsWith "air.simdgroup_matrix_8x8_load" = true ∧
                  name.startsWith "llvm.lifetime" = false := by
                unfold isMatLoad at hml
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hml
                exact hml
              have hvs0 : (args.map (fetch regs))[0]? = some (.ptr as ⟨al, (off.val e.V 64).toInt⟩) := by
                rw [hA, ← Array.getElem?_toList]; simp [SV.toVal]
              show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
              unfold Eval.step
              simp only [hci, e1, e2_ok, hni1, hni2, Bool.false_eq_true, ite_false]
              have hys : (yprog p).yieldShared = true := rfl
              simp only [hys, Bool.true_and, ite_true]
              refine ⟨hn2, ⟨k, rfl, hk_nd⟩, _, name, .vec n (.float k), args.map (fetch regs), line,
                as, al, off0, off1, d0, d1, rfl, hml_parts.2, hml_parts.1, rfl, rfl, rfl,
                has0, has3, by omega,
                ⟨(off.val e.V 64).toInt, hvs0, by rw [hlane.1, hcsz]; exact hmat,
                  hoff0 (g.mono hle3), hoff1 g⟩,
                ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩, rfl⟩
          | _ => exact wp_unsup
      | _ => exact wp_unsup
    | _ => exact wp_unsup
  have hmlf : isMatLoad name = false := Bool.eq_false_iff.mpr hml
  simp only [hmlf, Bool.false_eq_true, ↓reduceIte]
  cases hmi : matInitOf name with
  | some isFilled =>
    dsimp only
    refine wp_if_unsup fun hn => ?_
    have hn' : svs.all notPtr = true := hn
    have hpm : (args.map (fetch regs)).mapM pm.val = .ok (args.map (fetch regs)) := by
      rw [hA, Array.mapM_eq_mapM_toList, mapM_val_self pm e.V hn']; rfl
    cases isFilled with
    | true =>
      cases hrty : c.L.resolve rty with
      | vec n ety =>
        cases svs with
        | nil => exact wp_unsup
        | cons sv0 rest =>
          have hvs_cons : (args.map (fetch regs)).toList = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
            rw [hA]; rfl
          have hsv0 : SVOK e.V sv0 (SV.toVal e.V sv0) := by
            have h1 : args.toList.map (fetch regs) = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
              simpa [Array.toList_map] using hvs_cons
            rw [h1] at hsvs
            exact hsvs.1
          refine wp_pure fun _ => ?_
          rw [hconc hn', c_matInit_filled hmi hrty hvs_cons hpm]
          have hvecOK : SVOK e.V (.vec (List.replicate n sv0)) (.vec (Array.replicate n (SV.toVal e.V sv0))) := by
            simp only [SVOK, Array.toList_replicate]
            clear hconc hpm hvs_cons hmi hrty hn'
            induction n with
            | zero => trivial
            | succ k ih => exact ⟨hsv0, ih⟩
          exact sim_put hr hsteps haux hvecOK _ _ _ _ _
      | _ => exact wp_unsup
    | false =>
      cases hrty : c.L.resolve rty with
      | vec n ety =>
        cases svs with
        | nil => exact wp_unsup
        | cons sv0 rest =>
          have hvs_cons : (args.map (fetch regs)).toList = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
            rw [hA]; rfl
          have hsv0 : SVOK e.V sv0 (SV.toVal e.V sv0) := by
            have h1 : args.toList.map (fetch regs) = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
              simpa [Array.toList_map] using hvs_cons
            rw [h1] at hsvs
            exact hsvs.1
          dsimp only
          cases he : c.L.resolve ety with
          | float k =>
            refine wp_pure fun _ => ?_
            rw [hconc hn', c_matInit_diag hmi hrty he hvs_cons hpm]
            have hlane_eq : ctx.tidx % ctx.simdWidth = s.lane := by rw [hlane.2, hlane.1]
            rw [hlane_eq]
            have hzOK : SVOK e.V (.flt k (.imm 0)) (.flt k 0) := by simp [SVOK, Int.u64, Arg.val]
            have hrepOK : SVsOK e.V (List.replicate (n - 2) (.flt k (.imm 0)))
                (List.replicate (n - 2) (.flt k 0)) := by
              clear hconc hpm hvs_cons hmi hrty he hlane_eq hn'
              induction (n - 2) with
              | zero => trivial
              | succ m ih => exact ⟨hzOK, ih⟩
            have hvecOK : SVOK e.V
                (.vec ([if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 then sv0 else .flt k (.imm 0),
                        if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 + 1 then sv0 else .flt k (.imm 0)] ++
                       List.replicate (n - 2) (.flt k (.imm 0))))
                (.vec (#[if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 then SV.toVal e.V sv0 else .flt k 0,
                         if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 + 1 then SV.toVal e.V sv0 else .flt k 0] ++
                       Array.replicate (n - 2) (.flt k 0))) := by
              simp only [SVOK, Array.toList_append, Array.toList_replicate, List.cons_append, List.nil_append]
              refine ⟨?_, ?_, hrepOK⟩
              · split
                · exact hsv0
                · exact hzOK
              · split
                · exact hsv0
                · exact hzOK
            exact sim_put hr hsteps haux hvecOK _ _ _ _ _
          | _ => exact wp_unsup
      | _ => exact wp_unsup
  | none =>
  dsimp only
  by_cases hlife : isLifetime name = true
  · -- llvm.lifetime.start / end
    simp only [hlife, ↓reduceIte]
    split
    · rename_i w sz as al off
      split
      · rename_i hok
        refine wp_pure fun _ => ?_
        obtain ⟨hsw, _⟩ := isLifetime_split hlife
        by_cases e2 : (args.map (fetch regs)).any (yprog p).shared = true
        · show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2, hni1, hni2, Bool.false_eq_true, ite_false]
          have hys : (yprog p).yieldShared = true := rfl
          simp only [hys, Bool.true_and, ite_true]
          exact Or.inr ⟨_, _, _, _, _, rfl, Or.inl hsw, ⟨rfl, rfl, hr, haux.allocs, rfl,
            haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
        · have e2f : (args.map (fetch regs)).any (yprog p).shared = false := Bool.eq_false_iff.mpr e2
          have hsh : (as != 0 && as != 4) = false := by
            cases hcc : (as != 0 && as != 4)
            · rfl
            · exfalso; apply e2
              rw [hA, ← Array.any_toList]; simp [SV.toVal, Prog.shared, yprog, hcc]
          simp only [hsh, Bool.false_or, beq_iff_eq] at hok
          subst hok
          have has : as = 0 ∨ as = 4 := by
            by_cases h0 : as = 0
            · exact Or.inl h0
            · by_cases h4 : as = 4
              · exact Or.inr h4
              · exfalso; simp [h0, h4] at hsh
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map, SV.toVal, List.toArray]
          rw [c_lifetime_priv hlife has]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, haux.priv⟩⟩
      · split
        · rename_i _ hpriv
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hpriv
          obtain ⟨⟨⟨rfl, hlo⟩, hhi⟩, hnsa⟩ := hpriv
          obtain ⟨_, dir, restNm, hsp⟩ := isLifetime_split hlife
          have hnsa' : p.sharedAlloc al = false := by rw [← hc.2.2]; exact hnsa
          have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
            rw [hA, ← Array.any_toList]
            simp [SV.toVal, Prog.shared, yprog, hnsa']
          have hls : isLifetimeStart name = (dir == "start") := isLifetimeStart_eq hsp
          split
          · rename_i hns
            have hdir : (dir == "start") = false := by
              rw [← hls]; simpa using hns
            refine wp_pure fun _ => ?_
            have hloc := priv_loc_ok (off := (off.val e.V 64).toInt) haux.priv hlo hhi
            obtain ⟨m', hm', hpr'⟩ := priv_lifetime_ok (start := dir == "start")
              (sz := u64 (sz.val e.V w)) (off := (off.val e.V 64).toInt) haux.priv hlo hhi
              (fun h => by rw [hdir] at h; cases h)
            simp only [hdir, Bool.not_false, ↓reduceIte] at hpr'
            have hcall : (Concrete.ops c.L c.ftz).call ctx name rty
                #[.int w (u64 (sz.val e.V w)), .ptr 0 ⟨al, (off.val e.V 64).toInt⟩] pm =
                .ok (none, { pm with mem := m' }) := by
              have hval : (#[Val.int w (u64 (sz.val e.V w)), .ptr 0 ⟨al, (off.val e.V 64).toInt⟩]).mapM pm.val =
                  .ok #[.int w (u64 (sz.val e.V w)), .ptr 0 ⟨al - s.priv.base + firstId, (off.val e.V 64).toInt⟩] := by
                rw [Array.mapM_eq_mapM_toList]
                simp [Concrete.Priv.val, hloc]; rfl
              simp only [Concrete.ops, hval, bind, Except.bind, Concrete.call, hsp]
              simp [hm', pure, Except.pure]; rfl
            show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
            unfold Eval.step
            simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
            rw [hA]
            simp only [List.map, SV.toVal, List.toArray]
            rw [hcall]
            exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
              by simp only; omega, hpr'⟩⟩
          · rename_i hns
            have hdir : (dir == "start") = true := by
              rw [← hls]; cases hb : isLifetimeStart name <;> simp_all
            split
            · rename_i szn o
              refine wp_if_unsup fun hok => ?_
              simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
              obtain ⟨⟨⟨h0, hw⟩, hszlt⟩, holt⟩ := hok
              refine wp_pure fun _ => ?_
              have hsz64 : szn < 2 ^ 64 := Nat.lt_of_lt_of_le hszlt (Nat.pow_le_pow_right (by omega) hw)
              have hszu64 : u64 ((Arg.imm szn).val e.V w) = UInt64.ofNat szn := u64_ofNat_lt hszlt hw
              have hsz_toNat : (UInt64.ofNat szn).toNat = szn := by
                rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsz64
              have hsz_ge : (UInt64.ofNat szn ≥ 0x8000000000000000) ↔ (szn ≥ 0x8000000000000000) := by
                simp only [ge_iff_le, UInt64.le_iff_toNat_le, hsz_toNat]
                rfl
              have ho_toInt : ((Arg.imm o).val e.V 64).toInt = (o : Int) := by
                rw [BitVec.toInt_eq_toNat_cond]
                have hnat : ((Arg.imm o).val e.V 64).toNat = o := by
                  simp only [Arg.val_imm, BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (by omega)
                rw [hnat]
                have h2 : 2 * o < 2 ^ 64 := by omega
                simp [h2]
              have hloc := priv_loc_ok (off := (o : Int)) haux.priv hlo hhi
              obtain ⟨m', hm', hpr'⟩ := priv_lifetime_ok (start := dir == "start")
                (sz := UInt64.ofNat szn) (off := (o : Int)) haux.priv hlo hhi
                (fun _ => Int.natCast_nonneg o)
              simp only [hdir, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                hsz_ge, hsz_toNat, Int.toNat_natCast] at hpr'
              have hcall : (Concrete.ops c.L c.ftz).call ctx name rty
                  #[.int w (u64 ((Arg.imm szn).val e.V w)), .ptr 0 ⟨al, ((Arg.imm o).val e.V 64).toInt⟩] pm =
                  .ok (none, { pm with mem := m' }) := by
                rw [hszu64, ho_toInt]
                have hval : (#[Val.int w (UInt64.ofNat szn), .ptr 0 ⟨al, (o : Int)⟩]).mapM pm.val =
                    .ok #[.int w (UInt64.ofNat szn), .ptr 0 ⟨al - s.priv.base + firstId, (o : Int)⟩] := by
                  rw [Array.mapM_eq_mapM_toList]
                  simp [Concrete.Priv.val, hloc]; rfl
                simp only [Concrete.ops, hval, bind, Except.bind, Concrete.call, hsp]
                simp [hm', pure, Except.pure]; rfl
              show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
              unfold Eval.step
              simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
              rw [hA]
              simp only [List.map, SV.toVal, List.toArray]
              rw [hcall]
              exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
                by simp only; omega, hpr'⟩⟩
            · exact wp_unsup
        · exact wp_unsup
    · exact wp_unsup
  have hlifef : isLifetime name = false := Bool.eq_false_iff.mpr hlife
  simp only [hlifef, Bool.false_eq_true, ↓reduceIte]
  by_cases hms : isMemset name = true
  · -- llvm.memset
    simp only [hms, ↓reduceIte]
    split
    · rename_i as al off bv w n rest
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨h0, hw⟩, hnlt⟩, has3⟩, hrest⟩ := hok
      have hrest' : rest.all notPtr = true := hrest
      have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hnlt (Nat.pow_le_pow_right (by omega) hw)
      have hnu64 : u64 ((Arg.imm n).val e.V w) = UInt64.ofNat n := u64_ofNat_lt hnlt hw
      have hrest_nosh : (rest.map (SV.toVal e.V)).any (yprog p).shared = false := by
        have h1 : ∀ l : List SV, l.all notPtr = true → (l.map (SV.toVal e.V)).any (yprog p).shared = false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hl
            simp only [List.map_cons, List.any_cons, ih hl.2, Bool.or_false]
            cases x with
            | ptr => simp [notPtr, SV.hasPtr] at hl
            | int => rfl
            | flt => rfl
            | vec => rfl
            | agg => rfl
            | unset => rfl
        exact h1 rest hrest'
      obtain ⟨hms_sw, hno, _⟩ := isMemset_split hms
      by_cases has0 : as = 0
      · subst has0
        simp only [beq_self_eq_true, ↓reduceIte]
        refine wp_if_unsup fun hnsa => ?_
        have hnsa' : p.sharedAlloc al = false := by rw [← hc.2.2]; simpa using hnsa
        have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
          rw [hA, ← Array.any_toList]
          simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, hrest_nosh, Bool.or_false]
          simp [Prog.shared, yprog, hnsa']
        split
        · rename_i hn0
          have hn0' : n = 0 := by simpa using hn0
          subst hn0'
          refine wp_if_unsup fun hlocOk => wp_pure fun _ => ?_
          have hloc : ∃ q, pm.loc ⟨al, (off.val e.V 64).toInt⟩ = .ok q := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlocOk
            rcases hlocOk with hlt | ⟨hlo, hhi⟩
            · exact ⟨_, priv_loc_lt_firstId hlt⟩
            · exact ⟨_, priv_loc_ok haux.priv hlo hhi⟩
          obtain ⟨q, hq⟩ := hloc
          have hcall := c_memset_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
            (V := e.V) (w := w) (bv := u64 (bv.val e.V 8)) (n := 0) (m' := pm.mem)
            hms hrest' hn64 hq (by simp [Concrete.memset, pure, Except.pure])
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map_cons, SV.toVal, hnu64]
          rw [hcall]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, haux.priv⟩⟩
        · rename_i hn0
          have hn_pos : 0 < n := Nat.pos_of_ne_zero (by simpa using hn0)
          refine wp_pure fun _ => ?_
          refine ⟨hn_pos, hn64, haux.priv, fun pm' sp' ⟨q, hq, m', hm', hpm'⟩ hpr' => ?_⟩
          subst hpm'
          have hcall := c_memset_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
            (V := e.V) (w := w) (bv := u64 (bv.val e.V 8)) (n := n) (m' := m')
            hms hrest' hn64 hq hm'
          unfold Eval.step
          simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map_cons, SV.toVal, hnu64]
          rw [hcall]
          exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, hpr'⟩⟩
      · have has0f : (as == 0) = false := beq_false_of_ne has0
        have has_pos : 0 < as := Nat.pos_of_ne_zero has0
        have e2t : (args.map (fetch regs)).any (yprog p).shared = true := by
          rw [hA, ← Array.any_toList]
          simp [SV.toVal, Prog.shared, yprog, has0, show as ≠ 4 by omega]
        simp only [has0f, Bool.false_eq_true, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0
          simp only [beq_self_eq_true, ↓reduceIte]
          refine wp_pure fun _ => ?_
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2t, hni1, hni2, Bool.false_eq_true, ite_false]
          have hys : (yprog p).yieldShared = true := rfl
          simp only [hys, Bool.true_and, ite_true]
          refine Or.inr ⟨_, _, _, _, _, rfl, Or.inr ⟨Or.inr (Or.inr hms_sw), hno, w, ?_⟩,
            ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
          rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
          refine wp_pure fun _ => ?_
          refine ⟨hn_pos, hn64, ?_⟩
          cases as with
          | zero => exact absurd rfl has0
          | succ as' =>
            refine ⟨has_pos, has3,
              ⟨ctx, s.fn, s.pc + 1, regs, allocs, s.rdst, stack, s.depth, steps + 1, notes, dst⟩,
              name, rty, args.map (fetch regs), line, w, ?_, hms_sw, hno,
              ?_, ?_, ?_, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
            · unfold Eval.step
              simp only [hci, e1, e2t, hni1, hni2, Bool.false_eq_true, ite_false]
              have hys : (yprog p).yieldShared = true := rfl
              simp only [hys, Bool.true_and, ite_true]
            · rw [hA]; simp [SV.toVal]
            · rw [hA]; simp [SV.toVal]
            · rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
    · exact wp_unsup
  have hmsf : isMemset name = false := Bool.eq_false_iff.mpr hms
  simp only [hmsf, Bool.false_eq_true, ↓reduceIte]
  by_cases hmc : isMemcpy name = true
  · -- llvm.memcpy / memmove
    simp only [hmc, ↓reduceIte]
    split
    · rename_i asD alD offD asS alS offS w n rest
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨h0, hw⟩, hnlt⟩, hasD3⟩, hasS3⟩, hrest⟩ := hok
      have hrest' : rest.all notPtr = true := hrest
      have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hnlt (Nat.pow_le_pow_right (by omega) hw)
      have hnu64 : u64 ((Arg.imm n).val e.V w) = UInt64.ofNat n := u64_ofNat_lt hnlt hw
      have hrest_nosh : (rest.map (SV.toVal e.V)).any (yprog p).shared = false := by
        have h1 : ∀ l : List SV, l.all notPtr = true → (l.map (SV.toVal e.V)).any (yprog p).shared = false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hl
            simp only [List.map_cons, List.any_cons, ih hl.2, Bool.or_false]
            cases x with
            | ptr => simp [notPtr, SV.hasPtr] at hl
            | int => rfl
            | flt => rfl
            | vec => rfl
            | agg => rfl
            | unset => rfl
        exact h1 rest hrest'
      obtain ⟨hmc_sw, hnms, hno, _⟩ := isMemcpy_split hmc
      refine wp_cond_unsup fun hD_nsa => ?_
      refine wp_cond_unsup fun hS_nsa => ?_
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte]
        refine wp_cond_unsup fun hD_loc => ?_
        refine wp_cond_unsup fun hS_loc => wp_pure fun _ => ?_
        by_cases hboth : asD = 0 ∧ asS = 0
        · obtain ⟨rfl, rfl⟩ := hboth
          have hnsaD : p.sharedAlloc alD = false := by
            rw [← hc.2.2]; simpa using hD_nsa rfl
          have hnsaS : p.sharedAlloc alS = false := by
            rw [← hc.2.2]; simpa using hS_nsa rfl
          have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
            rw [hA, ← Array.any_toList]
            simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, hrest_nosh, Bool.or_false]
            simp [Prog.shared, yprog, hnsaD, hnsaS]
          have hlocD : ∃ qD, pm.loc ⟨alD, (offD.val e.V 64).toInt⟩ = .ok qD := by
            have h := hD_loc rfl
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with hlt | ⟨hlo, hhi⟩
            · exact ⟨_, priv_loc_lt_firstId hlt⟩
            · exact ⟨_, priv_loc_ok haux.priv hlo hhi⟩
          have hlocS : ∃ qS, pm.loc ⟨alS, (offS.val e.V 64).toInt⟩ = .ok qS := by
            have h := hS_loc rfl
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with hlt | ⟨hlo, hhi⟩
            · exact ⟨_, priv_loc_lt_firstId hlt⟩
            · exact ⟨_, priv_loc_ok haux.priv hlo hhi⟩
          obtain ⟨qD, hqD⟩ := hlocD
          obtain ⟨qS, hqS⟩ := hlocS
          have hcall := c_memcpy_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
            (V := e.V) (w := w) (n := 0) (m' := pm.mem)
            hmc hrest' hn64 hqD hqS (fun _ h => by omega) (by simp [Concrete.memcpy, pure, Except.pure])
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map_cons, SV.toVal, hnu64]
          rw [hcall]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, haux.priv⟩⟩
        · have e2t : (args.map (fetch regs)).any (yprog p).shared = true := by
            rw [hA, ← Array.any_toList]
            by_cases hD0 : asD = 0
            · have hS0 : asS ≠ 0 := fun h => hboth ⟨hD0, h⟩
              simp [SV.toVal, Prog.shared, yprog, hS0, show asS ≠ 4 by omega]
            · simp [SV.toVal, Prog.shared, yprog, hD0, show asD ≠ 4 by omega]
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2t, hni1, hni2, Bool.false_eq_true, ite_false]
          have hys : (yprog p).yieldShared = true := rfl
          simp only [hys, Bool.true_and, ite_true]
          refine Or.inr ⟨_, _, _, _, _, rfl, Or.inr ⟨?_, hno, w, ?_⟩,
            ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
          · rcases hmc_sw with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
          · rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
        refine wp_cond_unsup fun hi8 => ?_
        refine wp_cond_unsup fun hdisj => wp_pure fun _ => ?_
        refine ⟨hn_pos, hn64, ?_⟩
        have hshared : (0 < asD ∨ 0 < asS) →
            asD ≤ 3 ∧ asS ≤ 3 ∧ (0 < asD ∨ 0 < asS) ∧
            ((asD == 0) != (asS == 0) → (c.L.info (.int 8)).toOption.map (·.alloc) = some 1) ∧
            ∃ t' name rty vs line w,
              Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
                ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm () =
                .stop (.call name rty vs line) t' pm () ∧
              (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
              name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
              vs[0]? = some (.ptr asD ⟨alD, (offD.val e.V 64).toInt⟩) ∧
              vs[1]? = some (.ptr asS ⟨alS, (offS.val e.V 64).toInt⟩) ∧
              vs[2]? = some (.int w (UInt64.ofNat n)) ∧
              ThOK e.V { s with pc := s.pc + 1, steps := s.steps + 1 } t' pm := by
          intro hpos
          have e2t : (args.map (fetch regs)).any (yprog p).shared = true := by
            rw [hA, ← Array.any_toList]
            rcases hpos with hD | hS
            · simp [SV.toVal, Prog.shared, yprog, Nat.ne_of_gt hD, show asD ≠ 4 by omega]
            · simp [SV.toVal, Prog.shared, yprog, Nat.ne_of_gt hS, show asS ≠ 4 by omega]
          refine ⟨hasD3, hasS3, hpos, fun hdiff => by simpa using hi8 hdiff,
            ⟨ctx, s.fn, s.pc + 1, regs, allocs, s.rdst, stack, s.depth, steps + 1, notes, dst⟩,
            name, rty, args.map (fetch regs), line, w, ?_, hmc_sw, hnms, hno,
            ?_, ?_, ?_, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
          · unfold Eval.step
            simp only [hci, e1, e2t, hni1, hni2, Bool.false_eq_true, ite_false]
            have hys : (yprog p).yieldShared = true := rfl
            simp only [hys, Bool.true_and, ite_true]
          · rw [hA]; simp [SV.toVal]
          · rw [hA]; simp [SV.toVal]
          · rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
        cases asD with
        | zero =>
          cases asS with
          | zero =>
            have hnsaD : p.sharedAlloc alD = false := by
              rw [← hc.2.2]; simpa using hD_nsa rfl
            have hnsaS : p.sharedAlloc alS = false := by
              rw [← hc.2.2]; simpa using hS_nsa rfl
            have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
              rw [hA, ← Array.any_toList]
              simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, hrest_nosh, Bool.or_false]
              simp [Prog.shared, yprog, hnsaD, hnsaS]
            refine ⟨haux.priv, fun pm' sp' ⟨qD, qS, hqD, hqS, m', hm', hpm'⟩ hpr' => ?_⟩
            subst hpm'
            have hcall := c_memcpy_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
              (V := e.V) (w := w) (n := n) (m' := m')
              hmc hrest' hn64 hqD hqS
              (fun hst _ => privMemcpyDisjoint_no_overlap hqD hqS (hdisj (by simp [hst]))) hm'
            unfold Eval.step
            simp only [hci, e1, e2f, e3, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false]
            rw [hA]
            simp only [List.map_cons, SV.toVal, hnu64]
            rw [hcall]
            exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
              by simp only; omega, hpr'⟩⟩
          | succ asS' => exact hshared (Or.inr (Nat.succ_pos _))
        | succ asD' => exact hshared (Or.inl (Nat.succ_pos _))
    · exact wp_unsup
  have hmcf : isMemcpy name = false := Bool.eq_false_iff.mpr hmc
  simp only [hmcf, Bool.false_eq_true, ↓reduceIte]
  by_cases hnop : isNop name = true
  · -- a no-op call
    simp only [hnop, ite_true]
    refine wp_if_unsup fun hn => ?_
    have hn' : svs.all notPtr = true := hn
    refine wp_pure fun g => ?_
    rw [hconc hn', hA, c_nop hnop (by
      rw [Array.mapM_eq_mapM_toList, mapM_val_self pm e.V hn']; rfl)]
    exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
      by simp only; omega, haux.priv⟩⟩
  have hnf : isNop name = false := Bool.eq_false_iff.mpr hnop
  simp only [hnf, Bool.false_eq_true, ite_false]
  refine wp_if_unsup fun hn => ?_
  have hn' : svs.all notPtr = true := hn
  refine wp_bind (wp_extPure (ctx := ctx) e pm hn' fun sv s1 h1 v1 => wp_pure fun g => ?_)
  obtain ⟨v', hcall, hsv⟩ := v1 g
  rw [hconc hn', hA, hcall]
  exact sim_put hr hsteps haux hsv _ _ _ _ _


end Sim

end AIRLean.Prove
