import AIRLean.Prove.ExecSemExtConv
import AIRLean.Prove.ExecSemExtPure
import AIRLean.Prove.ExecSemExtMem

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
