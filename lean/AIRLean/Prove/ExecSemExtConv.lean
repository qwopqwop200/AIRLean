import AIRLean.Prove.ExecSemCore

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


end Sim

end AIRLean.Prove
