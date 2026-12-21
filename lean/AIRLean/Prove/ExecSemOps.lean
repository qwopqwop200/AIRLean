import AIRLean.Prove.ExecSemCore

/-!
# Prove mode symbolic step simulation: arithmetic, casts, memory, and calls
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

private theorem wp_udivSafeLane (e : SEnv) (op : BinOp) (sv : SV) {s : SS} {Q : Unit → SS → Prop}
    (k : ∀ s', Q () s') : Wp (udivSafeLane op sv) s Q := by
  cases sv with
  | int w x =>
    unfold udivSafeLane
    dsimp only
    split
    · split
      · exact wp_bind (wp_cmp e (by decide) fun _ _ _ _ => wp_oblige e fun s' _ _ => k s')
      · split
        · exact wp_bind (wp_cmp e (by decide) fun _ _ _ _ =>
            wp_bind (wp_cmp e (by decide) fun _ _ _ _ =>
              wp_bind (wp_and1 e fun _ _ _ _ =>
                wp_bind (wp_not1 e fun _ _ _ _ =>
                  wp_oblige e fun s' _ _ => k s'))))
        · exact wp_unsup
    · exact wp_unsup
  | _ => unfold udivSafeLane; exact wp_unsup

private theorem wp_udivSafeLanes (e : SEnv) (op : BinOp) : ∀ (xs : List SV) {s : SS}
    {Q : Unit → SS → Prop}, (∀ s', Q () s') → Wp (udivSafeLanes op xs) s Q
  | [], _, _, k => wp_pure (k _)
  | x :: xs, _, _, k =>
    wp_bind (wp_udivSafeLane e op x fun _ => wp_udivSafeLanes e op xs k)

private theorem wp_checkIbinNote (e : SEnv) (note : UInt8) (op : BinOp) (sx : SV)
    {s : SS} {Q : Unit → SS → Prop} (k : ∀ s', Q () s') :
    Wp (checkIbinNote note op sx) s Q := by
  unfold checkIbinNote
  split
  · exact wp_pure (k s)
  · split
    · cases sx with
      | vec xs => exact wp_udivSafeLanes e op xs k
      | _ => exact wp_udivSafeLane e op _ k
    · exact wp_unsup

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

/-! ## Scalar and vector arithmetic, select, and cast -/

theorem wp_ibinScalar {op : BinOp} {fl : Flags} {lane : Ty} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) {s : SS} {Q : SV → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → ∃ v',
      ibinLane (Concrete.ops c.L c.ftz) op fl lane vx vy = .ok v' ∧ SVOK e.V r v') → Q r s') :
    Wp (ibinScalar op fl sx sy) s Q := by
  cases sx with
  | int w x =>
    cases sy with
    | int w' y =>
      unfold ibinScalar
      refine wp_if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw
      refine wp_bind (wp_intBin e h0 hw fun r s1 h1 v1 => wp_pure (k (.int w r) s1 h1 fun g => ?_))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.int w (u64 (r.val e.V w)), ?_, svok_int _ _⟩
      simp only [ibinLane, choose, c_ibin h0 hw, v1 g]
    | _ => unfold ibinScalar; exact wp_unsup
  | _ => unfold ibinScalar; exact wp_unsup

include hc in
theorem sim_ibin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ibin op fl lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_checkIbinNote e note op sa fun _ => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  obtain ⟨ca1, ca2, -⟩ := svok_clean ha hua
  obtain ⟨cb1, cb2, -⟩ := svok_clean hb hub
  match sa, sb with
  | .vec xs, .vec ys =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
    rename_i vas vbs
    simp only
    refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
      ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
        ∃ v', ibinLane (Concrete.ops c.L c.ftz) op fl lane vx vy = .ok v' ∧ SVOK e.V z v')
      (fun x y s Q k => by
        cases x with
        | int w ax =>
          cases y with
          | int w' ay =>
            unfold ibinScalar
            refine wp_if_unsup fun hw => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
            obtain ⟨rfl, h0, hw⟩ := hw
            refine wp_bind (wp_intBin e h0 hw fun r s1 h1 v1 => wp_pure (k (.int w r) s1 h1 fun g vx vy hvx hvy => ?_))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            exact ⟨_, by simp only [ibinLane, choose, c_ibin h0 hw, v1 g], svok_int _ _⟩
          | _ => unfold ibinScalar; exact wp_unsup
        | _ => unfold ibinScalar; exact wp_unsup)
      xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hvbsLen : ys.length = vbs.size := by simpa using hb.length
    have hres : ∃ rs : List Val, rs.length = vas.size ∧
        (∀ i (h1 : i < vas.size) (h2 : i < vbs.size) (h3 : i < rs.length),
          ibinLane (Concrete.ops c.L c.ftz) op fl lane vas[i] vbs[i] = .ok rs[i]) ∧
        SVsOK e.V zs rs := by
      have hok : ∀ i (hi : i < vas.size), ∃ v',
          ibinLane (Concrete.ops c.L c.ftz) op fl lane vas[i] (vbs[i]'(by omega)) = .ok v' ∧
          SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
        hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
          (SVsOK.getElem ha i (by omega) (by simpa using hi))
          (SVsOK.getElem hb i (by omega) (by simp; omega))
      let rs : List Val := (List.range vas.size).map fun i =>
        if hi : i < vas.size then Classical.choose (hok i hi) else default
      refine ⟨rs, by simp [rs], fun i h1 h2 h3 => ?_, svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => ?_⟩
      · simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1
      · have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2
    obtain ⟨rs, hrlen, hrstep, hrsok⟩ := hres
    unfold Eval.step
    simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [lift2_vec_ok (by omega : vas.size = vbs.size) hrlen hrstep]
    exact sim_put hr hsteps haux (by show SVsOK e.V zs rs.toArray.toList; simpa using hrsok) _ _ _ _ _
  | .int w x, .int w' y =>
    refine wp_bind (wp_ibinScalar (c := c) (lane := lane) e ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
    obtain ⟨v', hv', hrv⟩ := hr' g
    have ha' : fetch regs a = .int w (u64 (x.val e.V w)) := ha
    have hb' : fetch regs b = .int w' (u64 (y.val e.V w')) := hb
    rw [ha', hb'] at hv'
    simp only [ibinLane, choose] at hv'
    unfold Eval.step
    simp only [hci, ha', hb', hv']
    exact sim_put hr hsteps haux hrv _ _ _ _ _
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, .flt _ _ | .int _ _, .ptr _ _ _ | .int _ _, .vec _ | .int _ _, .agg _ | .int _ _, .unset
  | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ =>
    exact wp_bind (by unfold ibinScalar; exact wp_unsup)

theorem wp_icmpScalar {pr : ICmp} {lane : Ty} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) {s : SS} {Q : SV → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → ∃ v',
      icmpLane (Concrete.ops c.L c.ftz) pr lane vx vy = .ok v' ∧ SVOK e.V r v') → Q r s') :
    Wp (icmpScalar pr sx sy) s Q := by
  cases sx with
  | int w x =>
    cases sy with
    | int w' y =>
      unfold icmpScalar
      refine wp_if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw
      refine wp_bind (wp_icmpN e fun r s1 h1 v1 => wp_pure (k (.int 1 r) s1 h1 fun g => ?_))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.int 1 (u64 (r.val e.V 1)), ?_, svok_int _ _⟩
      simp only [icmpLane, choose]
      rw [(Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane w _ _ h0 hw, ← v1 g]
    | _ => unfold icmpScalar; exact wp_unsup
  | ptr as1 al1 o1 =>
    cases sy with
    | ptr as2 al2 o2 =>
      unfold icmpScalar
      refine wp_bind (wp_ptrAddr e fun a1 s1 h1 v1 =>
        wp_bind (wp_ptrAddr e fun a2 s2 h2 v2 =>
          wp_bind (wp_icmpN e fun r s3 h3 v3 => wp_pure (k (.int 1 r) s3 (h1.trans (h2.trans h3)) fun g => ?_))))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.int 1 (u64 (r.val e.V 1)), ?_, svok_int _ _⟩
      simp only [icmpLane, choose, Concrete.ops]
      rw [pcmp_of_toAddr (v1 ((g.mono h3).mono h2)) (v2 (g.mono h3))]
      have hcmp := v3 g
      have hc64 := (Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane 64
        (a1.val e.V 64) (a2.val e.V 64) (by decide) (by decide)
      rw [← hcmp] at hc64
      have hval : Int.V.ofBool (Int.icmp pr 64 (u64 (a1.val e.V 64)) (u64 (a2.val e.V 64))) =
          Val.int 1 (u64 (r.val e.V 1)) := by
        simpa [Concrete.ops, Concrete.icmp, Concrete.okW, pure, Except.pure] using hc64
      rw [hval]
    | _ => unfold icmpScalar; exact wp_unsup
  | _ => unfold icmpScalar; exact wp_unsup

include hc in
theorem sim_icmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : ICmp}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.icmp pr lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  match sa, sb with
  | .vec xs, .vec ys =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
    rename_i vas vbs
    simp only
    refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
      ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
        ∃ v', icmpLane (Concrete.ops c.L c.ftz) pr lane vx vy = .ok v' ∧ SVOK e.V z v')
      (fun x y s Q k => by
        cases x with
        | int w ax =>
          cases y with
          | int w' ay =>
            unfold icmpScalar
            refine wp_if_unsup fun hw => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
            obtain ⟨rfl, h0, hw⟩ := hw
            refine wp_bind (wp_icmpN e fun r s1 h1 v1 => wp_pure (k (.int 1 r) s1 h1 fun g vx vy hvx hvy => ?_))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            refine ⟨_, ?_, svok_int _ _⟩
            simp only [icmpLane, choose]
            rw [(Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane w _ _ h0 hw, ← v1 g]
          | _ => unfold icmpScalar; exact wp_unsup
        | ptr as1 al1 o1 =>
          cases y with
          | ptr as2 al2 o2 =>
            unfold icmpScalar
            refine wp_bind (wp_ptrAddr e fun a1 s1 h1 v1 =>
              wp_bind (wp_ptrAddr e fun a2 s2 h2 v2 =>
                wp_bind (wp_icmpN e fun r s3 h3 v3 => wp_pure (k (.int 1 r) s3 (h1.trans (h2.trans h3))
                  fun g vx vy hvx hvy => ?_))))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            refine ⟨_, ?_, svok_int _ _⟩
            simp only [icmpLane, choose, Concrete.ops]
            rw [pcmp_of_toAddr (v1 ((g.mono h3).mono h2)) (v2 (g.mono h3))]
            have hcmp := v3 g
            have hc64 := (Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane 64
              (a1.val e.V 64) (a2.val e.V 64) (by decide) (by decide)
            rw [← hcmp] at hc64
            have hval : Int.V.ofBool (Int.icmp pr 64 (u64 (a1.val e.V 64)) (u64 (a2.val e.V 64))) =
                Val.int 1 (u64 (r.val e.V 1)) := by
              simpa [Concrete.ops, Concrete.icmp, Concrete.okW, pure, Except.pure] using hc64
            rw [hval]
          | _ => unfold icmpScalar; exact wp_unsup
        | _ => unfold icmpScalar; exact wp_unsup)
      xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hvbsLen : ys.length = vbs.size := by simpa using hb.length
    have hok : ∀ i (hi : i < vas.size), ∃ v',
        icmpLane (Concrete.ops c.L c.ftz) pr lane vas[i] (vbs[i]'(by omega)) = .ok v' ∧
        SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
      hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
        (SVsOK.getElem ha i (by omega) (by simpa using hi))
        (SVsOK.getElem hb i (by omega) (by simp; omega))
    let rs : List Val := (List.range vas.size).map fun i =>
      if hi : i < vas.size then Classical.choose (hok i hi) else default
    unfold Eval.step
    simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [lift2_vec_ok (rs := rs) (by omega : vas.size = vbs.size) (by simp only [rs, List.length_map, List.length_range])
      (fun i h1 h2 h3 => by
        simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1)]
    exact sim_put hr hsteps haux (by
      show SVsOK e.V zs rs.toArray.toList
      rw [List.toList_toArray]
      exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
        have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
  | .int w x, .int w' y =>
    refine wp_bind (wp_icmpScalar (c := c) (lane := lane) e ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
    obtain ⟨v', hv', hrv⟩ := hr' g
    have ha' : fetch regs a = .int w (u64 (x.val e.V w)) := ha
    have hb' : fetch regs b = .int w' (u64 (y.val e.V w')) := hb
    rw [ha', hb'] at hv'
    simp only [icmpLane, choose] at hv'
    unfold Eval.step
    simp only [hci, ha', hb', hv']
    exact sim_put hr hsteps haux hrv _ _ _ _ _
  | .ptr as1 al1 o1, .ptr as2 al2 o2 =>
    refine wp_bind (wp_icmpScalar (c := c) (lane := lane) e ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
    obtain ⟨v', hv', hrv⟩ := hr' g
    have ha' : fetch regs a = .ptr as1 ⟨al1, (o1.val e.V 64).toInt⟩ := ha
    have hb' : fetch regs b = .ptr as2 ⟨al2, (o2.val e.V 64).toInt⟩ := hb
    rw [ha', hb'] at hv'
    unfold Eval.step
    simp only [hci, ha', hb', isUnset, lift2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hv']
    exact sim_put hr hsteps haux hrv _ _ _ _ _
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, .flt _ _ | .int _ _, .ptr _ _ _ | .int _ _, .vec _ | .int _ _, .agg _ | .int _ _, .unset
  | .ptr _ _ _, .int _ _ | .ptr _ _ _, .flt _ _ | .ptr _ _ _, .vec _ | .ptr _ _ _, .agg _ | .ptr _ _ _, .unset
  | .flt _ _, _ | .agg _, _ | .unset, _ =>
    exact wp_bind (by unfold icmpScalar; exact wp_unsup)

theorem wp_fbinScalar {op : BinOp} {fl : Flags} {f : Float.FBin} (hf : Concrete.fbinOf op = some f)
    {k : FKind} {sx sy : SV} {vx vy : Val} (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy)
    {s : SS} {Q : SV → SS → Prop}
    (cont : ∀ r s', SLe s s' → (Good e s' → ∃ v',
      fbinLane (Concrete.ops c.L c.ftz) op fl k vx vy = .ok v' ∧ SVOK e.V r v') → Q r s') :
    Wp (fbinScalar c f k sx sy) s Q := by
  cases sx with
  | flt k1 x =>
    cases sy with
    | flt k2 y =>
      unfold fbinScalar
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      cases fkind_beq hk.1; cases fkind_beq hk.2
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.flt k r) s1 h1 fun g => ?_))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.flt k (u64 (r.val e.V k.bits)), ?_, svok_flt _ _⟩
      simp only [fbinLane, choose]
      change Concrete.fbin c.ftz op k _ _ = _
      simp only [Concrete.fbin, hf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fbin f k c.ftz) e.V x y (.imm 0) :=
        u64_opq_eq (o := .fbin f k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
      rw [hu]; rfl
    | _ => unfold fbinScalar; exact wp_unsup
  | _ => unfold fbinScalar; exact wp_unsup

include hc in
theorem sim_fbin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fbin op fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_unless fun _ => ?_
  split
  · rename_i f hf
    refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
    refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
    match sa, sb with
    | .vec xs, .vec ys =>
      cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
      cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
      rename_i vas vbs
      simp only
      refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
        ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
          ∃ v', fbinLane (Concrete.ops c.L c.ftz) op fl k vx vy = .ok v' ∧ SVOK e.V z v')
        (fun x y s Q cont => by
          cases x with
          | flt k1 ax =>
            cases y with
            | flt k2 ay =>
              unfold fbinScalar
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true] at hk
              cases fkind_beq hk.1; cases fkind_beq hk.2
              refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.flt k r) s1 h1 fun g vx vy hvx hvy => ?_))
              have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
              refine ⟨_, ?_, svok_flt _ _⟩
              simp only [fbinLane, choose]
              change Concrete.fbin c.ftz op k _ _ = _
              simp only [Concrete.fbin, hf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fbin f k c.ftz) e.V ax ay (.imm 0) :=
                u64_opq_eq (o := .fbin f k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
              rw [hu]; rfl
            | _ => unfold fbinScalar; exact wp_unsup
          | _ => unfold fbinScalar; exact wp_unsup)
        xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
      obtain ⟨hxy, hlen, hall⟩ := hzs g
      have hvasLen : xs.length = vas.size := by simpa using ha.length
      have hvbsLen : ys.length = vbs.size := by simpa using hb.length
      have hok : ∀ i (hi : i < vas.size), ∃ v',
          fbinLane (Concrete.ops c.L c.ftz) op fl k vas[i] (vbs[i]'(by omega)) = .ok v' ∧
          SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
        hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
          (SVsOK.getElem ha i (by omega) (by simpa using hi))
          (SVsOK.getElem hb i (by omega) (by simp; omega))
      let rs : List Val := (List.range vas.size).map fun i =>
        if hi : i < vas.size then Classical.choose (hok i hi) else default
      unfold Eval.step
      simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [lift2_vec_ok (rs := rs) (by omega : vas.size = vbs.size) (by simp only [rs, List.length_map, List.length_range])
        (fun i h1 h2 h3 => by
          simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
          exact (Classical.choose_spec (hok i h1)).1)]
      exact sim_put hr hsteps haux (by
        show SVsOK e.V zs rs.toArray.toList
        rw [List.toList_toArray]
        exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
          have hi : i < vas.size := by omega
          simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
          exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
    | .flt k1 x, .flt k2 y =>
      refine wp_bind (wp_fbinScalar (c := c) (fl := fl) e hf ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
      obtain ⟨v', hv', hrv⟩ := hr' g
      have ha' : fetch regs a = .flt k1 (u64 (x.val e.V k1.bits)) := ha
      have hb' : fetch regs b = .flt k2 (u64 (y.val e.V k2.bits)) := hb
      rw [ha', hb'] at hv'
      simp only [fbinLane, choose] at hv'
      unfold Eval.step
      simp only [hci, ha', hb', hv']
      exact sim_put hr hsteps haux hrv _ _ _ _ _
    | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
    | .flt _ _, .int _ _ | .flt _ _, .ptr _ _ _ | .flt _ _, .vec _ | .flt _ _, .agg _ | .flt _ _, .unset
    | .int _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ =>
      exact wp_bind (by unfold fbinScalar; exact wp_unsup)
  · exact wp_unsup

include hc in
theorem sim_fneg {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {fl : Flags}
    {k : FKind} {a : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fneg fl k a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  match sa with
  | .vec xs =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    rename_i vas
    simp only
    refine wp_bind (wp_mapM_sm e (R := fun x z =>
      ∀ vx, SVOK e.V x vx → ∃ v', ((match vx with
        | .poison _ => pure (.poison (.float k))
        | _ => (Concrete.ops c.L c.ftz).fneg fl k (choose vx)) : R Val) = .ok v' ∧ SVOK e.V z v')
      (fun x s Q cont => by
        cases x with
        | flt k1 ax =>
          unfold fnegScalar
          refine wp_if_unsup fun hk => ?_
          cases fkind_beq hk
          refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.flt k r) s1 h1 fun g vx hvx => ?_))
          have hvx : vx = _ := hvx; subst hvx
          refine ⟨_, ?_, svok_flt _ _⟩
          have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fneg k) e.V ax (.imm 0) (.imm 0) :=
            u64_opq_eq (o := .fneg k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
          rw [hu]; rfl
        | _ => unfold fnegScalar; exact wp_unsup)
      xs fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hok : ∀ i (hi : i < vas.size), ∃ v',
        ((match vas[i] with
          | .poison _ => pure (.poison (.float k))
          | _ => (Concrete.ops c.L c.ftz).fneg fl k (choose vas[i])) : R Val) = .ok v' ∧
        SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
      hall i (by omega) (by omega) vas[i] (SVsOK.getElem ha i (by omega) (by simpa using hi))
    let rs : List Val := (List.range vas.size).map fun i =>
      if hi : i < vas.size then Classical.choose (hok i hi) else default
    unfold Eval.step
    simp only [hci, hva, isUnset, Bool.false_eq_true, ↓reduceIte]
    rw [lift1_vec_ok (rs := rs) (by simp only [rs, List.length_map, List.length_range]) (fun i h1 h2 => by
        simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1)]
    exact sim_put hr hsteps haux (by
      show SVsOK e.V zs rs.toArray.toList
      rw [List.toList_toArray]
      exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
        have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
  | .flt k1 x =>
    simp only [fnegScalar]
    refine wp_bind (wp_if_unsup fun hk => ?_)
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (wp_pure fun g => ?_))
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hv : (Concrete.ops c.L c.ftz).fneg fl k (.flt k (u64 (x.val e.V k.bits))) =
        .ok (.flt k (u64 (r.val e.V k.bits))) := by
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fneg k) e.V x (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fneg k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, isUnset, lift1, choose, Bool.false_eq_true, ite_false, hv]
    exact sim_put hr hsteps haux (svok_flt _ _) _ _ _ _ _
  | .int _ _ | .ptr _ _ _ | .agg _ | .unset =>
    exact wp_bind (by unfold fnegScalar; exact wp_unsup)

include hc in
theorem sim_fcmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : FCmp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fcmp pr fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  match sa, sb with
  | .vec xs, .vec ys =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
    rename_i vas vbs
    simp only
    refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
      ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
        ∃ v', fcmpLane (Concrete.ops c.L c.ftz) pr fl k vx vy = .ok v' ∧ SVOK e.V z v')
      (fun x y s Q cont => by
        cases x with
        | flt k1 ax =>
          cases y with
          | flt k2 ay =>
            unfold fcmpScalar
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true] at hk
            cases fkind_beq hk.1; cases fkind_beq hk.2
            refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.int 1 r) s1 h1 fun g vx vy hvx hvy => ?_))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            refine ⟨_, ?_, svok_int _ _⟩
            have hu : u64 (r.val e.V 1) = if Float.fcmp pr k c.ftz (u64 (ax.val e.V k.bits))
                (u64 (ay.val e.V k.bits)) then 1 else 0 := u64_bool (v1 g)
            simp only [fcmpLane, choose]; rw [hu]; rfl
          | _ => unfold fcmpScalar; exact wp_unsup
        | _ => unfold fcmpScalar; exact wp_unsup)
      xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hvbsLen : ys.length = vbs.size := by simpa using hb.length
    have hok : ∀ i (hi : i < vas.size), ∃ v',
        fcmpLane (Concrete.ops c.L c.ftz) pr fl k vas[i] (vbs[i]'(by omega)) = .ok v' ∧
        SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
      hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
        (SVsOK.getElem ha i (by omega) (by simpa using hi))
        (SVsOK.getElem hb i (by omega) (by simp; omega))
    let rs : List Val := (List.range vas.size).map fun i =>
      if hi : i < vas.size then Classical.choose (hok i hi) else default
    unfold Eval.step
    simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [lift2_vec_ok (rs := rs) (by omega : vas.size = vbs.size) (by simp only [rs, List.length_map, List.length_range])
      (fun i h1 h2 h3 => by
        simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1)]
    exact sim_put hr hsteps haux (by
      show SVsOK e.V zs rs.toArray.toList
      rw [List.toList_toArray]
      exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
        have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
  | .flt k1 x, .flt k2 y =>
    simp only [fcmpScalar]
    refine wp_bind (wp_if_unsup fun hk => ?_)
    simp only [Bool.and_eq_true] at hk
    cases fkind_beq hk.1; cases fkind_beq hk.2
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (wp_pure fun g => ?_))
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hb : fetch regs b = _ := hb
    have hv : (Concrete.ops c.L c.ftz).fcmp pr fl k (.flt k (u64 (x.val e.V k.bits)))
        (.flt k (u64 (y.val e.V k.bits))) = .ok (.int 1 (u64 (r.val e.V 1))) := by
      have hu : u64 (r.val e.V 1) = if Float.fcmp pr k c.ftz (u64 (x.val e.V k.bits))
          (u64 (y.val e.V k.bits)) then 1 else 0 := u64_bool (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, hb, isUnset, Bool.false_eq_true, ite_false, Bool.or_false, lift2,
      fcmpLane, choose, hv]
    exact sim_put hr hsteps haux (svok_int _ _) _ _ _ _ _
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .flt _ _, .int _ _ | .flt _ _, .ptr _ _ _ | .flt _ _, .vec _ | .flt _ _, .agg _ | .flt _ _, .unset
  | .int _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ =>
    exact wp_bind (by unfold fcmpScalar; exact wp_unsup)

private theorem freezeValRec_clean {V : Nat → PBV} : ∀ {sv : SV} {v : Val},
    SVOK V sv v → sv.hasUnset = false → freezeValRec v = .ok v
  | .unset, _, _, hu => by simp [SV.hasUnset] at hu
  | .int _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .flt _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .ptr _ _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .vec es, .vec xs, h, hu => by
    simp only [SV.hasUnset] at hu
    conv => lhs; unfold freezeValRec
    simp only [Functor.map, Except.map]
    suffices (xs.attach.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs by rw [this]
    rw [Array.mapM_eq_mapM_toList]
    have hmap : (xs.attach.toList.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs.toList := by
      have hgen : ∀ (l : List { x // x ∈ xs }),
          (∀ p ∈ l, freezeValRec p.1 = .ok p.1) →
          l.mapM (fun p => freezeValRec p.1) = .ok (l.map Subtype.val) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons p l ihl =>
          intro hp
          simp only [List.mapM_cons, hp p (.head _), ihl fun q hq => hp q (.tail _ hq)]; rfl
      rw [hgen xs.attach.toList fun p _ => by
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (by simpa using p.2 : p.1 ∈ xs.toList)
        have hlen := h.length
        have hsv : SVOK V (es[i]'(by omega)) p.1 := by rw [← heq]; exact SVsOK.getElem h i (by omega) hi
        have hne := hasUnsetList_false hu (es[i]'(by omega)) (List.getElem_mem (by omega))
        exact freezeValRec_clean hsv hne]
      simp [Array.toList_attach]
    rw [hmap]; simp only [Functor.map, Except.map]
  | .agg fs, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu
    conv => lhs; unfold freezeValRec
    simp only [Functor.map, Except.map]
    suffices (xs.attach.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs by rw [this]
    rw [Array.mapM_eq_mapM_toList]
    have hmap : (xs.attach.toList.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs.toList := by
      have hgen : ∀ (l : List { x // x ∈ xs }),
          (∀ p ∈ l, freezeValRec p.1 = .ok p.1) →
          l.mapM (fun p => freezeValRec p.1) = .ok (l.map Subtype.val) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons p l ihl =>
          intro hp
          simp only [List.mapM_cons, hp p (.head _), ihl fun q hq => hp q (.tail _ hq)]; rfl
      rw [hgen xs.attach.toList fun p _ => by
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (by simpa using p.2 : p.1 ∈ xs.toList)
        have hlen := h.length
        have hsv : SVOK V (fs[i]'(by omega)) p.1 := by rw [← heq]; exact SVsOK.getElem h i (by omega) hi
        have hne := hasUnsetList_false hu (fs[i]'(by omega)) (List.getElem_mem (by omega))
        exact freezeValRec_clean hsv hne]
      simp [Array.toList_attach]
    rw [hmap]; simp only [Functor.map, Except.map]
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ =>
    h.elim
termination_by sv => sizeOf sv
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length))
    simp; omega
  · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < fs.length))
    simp; omega

private theorem freezeVal_clean {V : Nat → PBV} {sv : SV} {v : Val}
    (h : SVOK V sv v) (hu : sv.hasUnset = false) : freezeVal v = .ok v := by
  cases sv with
  | unset => simp [SV.hasUnset] at hu
  | int => cases h; rfl
  | flt => cases h; rfl
  | ptr => cases h; rfl
  | agg fs =>
    cases v <;> try exact h.elim
    exact freezeValRec_clean h hu
  | vec es =>
    cases v <;> try exact h.elim
    rename_i xs
    simp only [SV.hasUnset] at hu
    simp only [freezeVal, Functor.map, Except.map]
    let flane : Val → R Val := fun e => match e with
      | .poison t | .undef t => match zeroLeaf t with
        | some z => pure z | none => throw (.unsupported "freeze of a non-scalar poison")
      | e => pure e
    have hmap_xs : xs.mapM flane = .ok xs := by
      rw [Array.mapM_eq_mapM_toList]
      suffices xs.toList.mapM flane = .ok xs.toList by
        rw [this]; simp only [Functor.map, Except.map]
      have hgen : ∀ (l1 : List SV) (l2 : List Val), SVsOK V l1 l2 →
          (∀ x ∈ l1, x.hasUnset = false) → l2.mapM flane = .ok l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 h _
          cases l2 with
          | nil => rfl
          | cons _ _ => exact h.elim
        | cons s1 l1 ih =>
          intro l2 h hu1
          cases l2 with
          | nil => exact h.elim
          | cons v1 l2 =>
            obtain ⟨_, hu2, hp2, _, _⟩ := svok_clean h.1 (hu1 s1 (.head _))
            have hv1 : flane v1 = .ok v1 := by
              cases v1 <;> simp [flane, hasPoison, hasUndef] at hu2 hp2 ⊢ <;> rfl
            simp only [List.mapM_cons, hv1, ih l2 h.2 fun x hx => hu1 x (.tail _ hx)]; rfl
      exact hgen es xs.toList h (hasUnsetList_false hu)
    exact congrArg (Except.map Val.vec) hmap_xs

include hc in
theorem sim_freeze {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {dst line : Nat}
    {note : UInt8} (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.freeze a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_pure fun _ => ?_)
  obtain ⟨hnu, -⟩ := svok_clean ha hua
  unfold Eval.step
  simp only [hci, hnu, Bool.false_eq_true, ↓reduceIte, freezeVal_clean ha hua]
  exact sim_put hr hsteps haux ha _ _ _ _ _

private def selectLane (vcs vas vbs : Array Val) (pz : Val) (i : Nat) : R Val :=
  match vcs[i]!, pz with
  | .int _ b, _ => pure (if b &&& 1 != 0 then vas[i]! else vbs[i]!)
  | .undef _, _ => pure vbs[i]!
  | .poison _, .vec ps => pure ps[i]!
  | _, _ => throw (.unsupported "select condition lane")

private theorem selectVal_vec_ok (vcs vas vbs : Array Val) (pz : Val) (rs : List Val)
    (h1 : vcs.size = vas.size) (h2 : vas.size = vbs.size)
    (hm : (List.range vcs.size).mapM (selectLane vcs vas vbs pz) = .ok rs) :
    selectVal (.vec vcs) (.vec vas) (.vec vbs) pz = .ok (.vec rs.toArray) := by
  simp only [selectVal, h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Array.mapM_eq_mapM_toList]
  have hres : Val.vec <$> (List.toArray <$> (List.range vcs.size).mapM (selectLane vcs vas vbs pz)) =
      .ok (.vec rs.toArray) := by rw [hm]; rfl
  rw [← hres]
  congr 1; congr 1; congr 1
  rw [h1, h2]

include hc in
theorem sim_select {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd a b : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.select cnd a b pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  match sc with
  | .int 1 x =>
    simp only
    refine wp_bind (wp_fetchS e hr a fun sa ha =>
      wp_bind (wp_fetchS e hr b fun sb hb =>
        wp_bind (wp_iteSV e x sa sb ha hb fun r s1 h1s hr1 => wp_pure fun g => ?_)))
    have hcv : fetch regs cnd = _ := hcv
    unfold Eval.step
    have hsel : selectVal (fetch regs cnd) (fetch regs a) (fetch regs b) pz =
        .ok (bif (x.val e.V 1).getLsbD 0 then fetch regs a else fetch regs b) := by
      rw [hcv]; simp only [selectVal, Symb.SymEval.u64_bit]
      cases (x.val e.V 1).getLsbD 0 <;> rfl
    have hu : isUnset (fetch regs cnd) = false := by rw [hcv]; rfl
    simp only [hci, hu, hsel, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps haux (hr1 g) _ _ _ _ _
  | .vec cs =>
    cases hvc : fetch regs cnd <;> rw [hvc] at hcv <;> try exact hcv.elim
    rename_i vcs
    simp only
    refine wp_bind (wp_fetchS e hr a fun sa ha =>
      wp_bind (wp_fetchS e hr b fun sb hb => ?_))
    match sa, sb with
    | .vec xs, .vec ys =>
      cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
      cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
      rename_i vas vbs
      simp only
      have hzip : ∀ (lc lx ly : List SV) (vc vx vy : List Val),
          SVsOK e.V lc vc → SVsOK e.V lx vx → SVsOK e.V ly vy →
          ∀ {s : SS} {Q : List SV → SS → Prop},
          (∀ rs s', SLe s s' → (Good e s' →
            lc.length = lx.length ∧ lx.length = ly.length ∧ rs.length = lc.length ∧
            ∀ i (h1 : i < vc.length) (h2 : i < vx.length) (h3 : i < vy.length) (h4 : i < rs.length),
              ∃ b : UInt64, vc[i] = .int 1 b ∧
                SVOK e.V rs[i] (if b &&& 1 != 0 then vx[i] else vy[i])) → Q rs s') →
          Wp (zipWithM3 (fun c1 x y => do
            let .int 1 cb := c1 | unsup "vector select condition lane"
            iteSV cb x y) lc lx ly) s Q := by
        intro lc
        induction lc with
        | nil =>
          intro lx ly vc vx vy hc hx hy s Q k
          cases lx with
          | cons => unfold zipWithM3; exact wp_unsup
          | nil =>
            cases ly with
            | cons => unfold zipWithM3; exact wp_unsup
            | nil =>
              cases vc <;> try exact hc.elim
              cases vx <;> try exact hx.elim
              cases vy <;> try exact hy.elim
              exact wp_pure (k [] s (SLe.refl s) fun _ => ⟨rfl, rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩)
        | cons c1 lc ih =>
          intro lx ly vc vx vy hc hx hy s Q k
          cases lx with
          | nil => unfold zipWithM3; exact wp_unsup
          | cons x1 lx =>
            cases ly with
            | nil => unfold zipWithM3; exact wp_unsup
            | cons y1 ly =>
              cases vc <;> try exact hc.elim
              cases vx <;> try exact hx.elim
              cases vy <;> try exact hy.elim
              rename_i vc1 vc' vx1 vx' vy1 vy'
              unfold zipWithM3
              cases c1 with
              | int w cb =>
                cases w with
                | zero => exact wp_bind wp_unsup
                | succ m =>
                  cases m with
                  | zero =>
                    have hvc1 : vc1 = .int 1 (u64 (cb.val e.V 1)) := hc.1
                    refine wp_bind (wp_iteSV e cb x1 y1 hx.1 hy.1 fun r1 s1 h1 hr1 =>
                      wp_bind (ih lx ly vc' vx' vy' hc.2 hx.2 hy.2 fun rs s2 h2 hrs =>
                        wp_pure (k (r1 :: rs) s2 (h1.trans h2) fun g => ?_)))
                    obtain ⟨hl1, hl2, hrl, hall⟩ := hrs g
                    refine ⟨by simp [hl1], by simp [hl2], by simp [hrl], fun i hi1 hi2 hi3 hi4 => ?_⟩
                    cases i with
                    | zero =>
                      refine ⟨u64 (cb.val e.V 1), hvc1, ?_⟩
                      have h := hr1 (g.mono h2)
                      rw [Symb.SymEval.u64_bit]
                      cases hb : (cb.val e.V 1).getLsbD 0
                      · rw [hb] at h; simpa using h
                      · rw [hb] at h; simpa using h
                    | succ i =>
                      exact hall i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
                        (Nat.lt_of_succ_lt_succ hi3) (Nat.lt_of_succ_lt_succ hi4)
                  | succ _ => exact wp_bind wp_unsup
              | _ => exact wp_bind wp_unsup
      refine wp_bind (hzip cs xs ys vcs.toList vas.toList vbs.toList hcv ha hb fun res s1 h1s hres =>
        wp_pure fun g => ?_)
      obtain ⟨hcx, hxy, hrl, hall⟩ := hres g
      have hvcsLen : cs.length = vcs.size := by simpa using hcv.length
      have hvasLen : xs.length = vas.size := by simpa using ha.length
      have hvbsLen : ys.length = vbs.size := by simpa using hb.length
      have hsel_lanes : ∃ rs : List Val, rs.length = vcs.size ∧
          (List.range vcs.size).mapM (selectLane vcs vas vbs pz) = .ok rs ∧
          SVsOK e.V res rs := by
        have hgen : ∀ (l : List Nat) (hin : ∀ i ∈ l, i < vcs.size),
            ∃ rs : List Val, rs.length = l.length ∧
              l.mapM (selectLane vcs vas vbs pz) = .ok rs ∧
              ∀ k (h1 : k < l.length) (h2 : k < rs.length),
                SVOK e.V (res[l[k]]'(by have := hin l[k] (List.getElem_mem h1); omega)) rs[k] := by
          intro l
          induction l with
          | nil => intro _; exact ⟨[], rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
          | cons i l ihl =>
            intro hin
            have hi : i < vcs.size := hin i (.head _)
            obtain ⟨b, hvb_eq, hok⟩ := hall i (by simpa using hi) (by simp; omega) (by simp; omega) (by omega)
            have hgetC : vcs[i]! = .int 1 b := by rw [getElem!_pos vcs i hi]; simpa using hvb_eq
            have hgetA : vas[i]! = vas.toList[i]'(by simp; omega) := by rw [getElem!_pos vas i (by omega)]; rfl
            have hgetB : vbs[i]! = vbs.toList[i]'(by simp; omega) := by rw [getElem!_pos vbs i (by omega)]; rfl
            obtain ⟨rs', hrlen, hmap, hrest⟩ := ihl fun x hx => hin x (.tail _ hx)
            refine ⟨(if b &&& 1 != 0 then vas[i]! else vbs[i]!) :: rs', by simp [hrlen],
              by simp only [List.mapM_cons, selectLane, hgetC, hmap]; rfl, fun k h1 h2 => ?_⟩
            cases k with
            | zero => simpa [hgetA, hgetB] using hok
            | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        obtain ⟨rs, hrlen, hmap, hrest⟩ := hgen (List.range vcs.size) (fun i hi => List.mem_range.mp hi)
        refine ⟨rs, by simpa using hrlen, hmap, svsOK_of_getElem (by simp at hrlen; omega) fun i h1 h2 => ?_⟩
        have h1' := hrest i (by simp; omega) h2
        simp only [List.getElem_range] at h1'; exact h1'
      obtain ⟨rs, hrlen, hmap, hrsok⟩ := hsel_lanes
      have hsel : selectVal (.vec vcs) (.vec vas) (.vec vbs) pz = .ok (.vec rs.toArray) :=
        selectVal_vec_ok vcs vas vbs pz rs (by omega) (by omega) hmap
      unfold Eval.step
      simp only [hci, hvc, hva, hvb, isUnset, Bool.false_eq_true, ↓reduceIte, hsel]
      have hrs_sv : SVOK e.V (.vec res) (.vec rs.toArray) := by
        show SVsOK e.V res rs.toArray.toList
        rwa [List.toList_toArray]
      exact sim_put hr hsteps haux hrs_sv _ _ _ _ _
    | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
    | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup
  | .int 0 _ | .int (_ + 2) _ | .flt _ _ | .ptr _ _ _ | .agg _ | .unset => exact wp_unsup

/-- One scalar lane of a non-bitcast `castVal` (`castScalar`). -/
def castLaneFn (cd : Code) (op : CastOp) (fl : Flags) (s d : Ty) : Val → R Val :=
  let f : Val → R Val := match op with
    | .zext | .sext | .trunc => (Concrete.ops cd.L cd.ftz).icast op s d
    | .ptrtoint | .inttoptr | .addrspacecast => (Concrete.ops cd.L cd.ftz).pcast op s d
    | _ => (Concrete.ops cd.L cd.ftz).fcast op fl s d
  fun v => match v with
    | .poison _ => pure (.poison d)
    | _ => f (choose v)

theorem wp_castScalar {cd : Code} {op : CastOp} {src dst : Ty} {x : SV} {v : Val} (hx : SVOK e.V x v)
    (fl : Flags) {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' → ∃ v', castLaneFn cd op fl src dst v = .ok v' ∧
      SVOK e.V sv v') → Q sv s') :
    Wp (castScalar cd op src dst x) s Q := by
  unfold castScalar
  cases op
  all_goals simp only
  case zext =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i w1
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, -⟩, -, hw1⟩ := hw
    refine wp_if_unsupP fun hlt => ?_
    refine wp_bind (wp_zext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_int _ _⟩))
    have hx : v = _ := hx; subst hx
    simp only [castLaneFn, choose]; rw [v1 g]
    exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).zext w0 w1 _ h0 hlt hw1
  case sext =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i w1
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, -⟩, -, hw1⟩ := hw
    refine wp_if_unsupP fun hlt => ?_
    refine wp_bind (wp_sext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_int _ _⟩))
    have hx : v = _ := hx; subst hx
    simp only [castLaneFn, choose]; rw [v1 g]
    exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).sext w0 w1 _ h0 hlt hw1
  case trunc =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i w1
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, hw⟩, h1', hw1⟩ := hw
    refine wp_if_unsupP fun hlt => ?_
    refine wp_bind (wp_extract e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_int _ _⟩))
    have hx : v = _ := hx; subst hx
    simp only [castLaneFn, choose]; rw [v1 g, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt)]
    exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).trunc w0 w1 _ h1' hlt hw
  case fpext =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i ko
    refine wp_if_unsup fun hk => ?_
    cases fkind_beq hk
    simp only [show (CastOp.fpext == CastOp.fpext) = true from rfl, ite_true]
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fpext k1 ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fpext k1 ko cd.ftz) (fkind_bits_le ko) (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) (v1 g)
    simp only [castLaneFn, choose]; rw [hu]; rfl
  case fptrunc =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i ko
    refine wp_if_unsup fun hk => ?_
    cases fkind_beq hk
    simp only [show (CastOp.fptrunc == CastOp.fpext) = false from rfl, Bool.false_eq_true, ite_false]
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fptrunc k1 ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fptrunc k1 ko cd.ftz) (fkind_bits_le ko) (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) (v1 g)
    simp only [castLaneFn, choose]; rw [hu]; rfl
  case sitofp =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i ko
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨rfl, h0, hw⟩ := hw
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.itof (CastOp.sitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .itof (CastOp.sitofp == CastOp.sitofp) w0 ko) (fkind_bits_le ko) hw hw hw (v1 g)
    simp only [castLaneFn, choose]; rw [hu]
    simp only [Concrete.ops, AIRLean.Sem.Concrete.fcast, Concrete.okW, h0, hw, decide_true,
      Bool.and_self, ite_true]
    rfl
  case uitofp =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i ko
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨rfl, h0, hw⟩ := hw
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.itof (CastOp.uitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .itof (CastOp.uitofp == CastOp.sitofp) w0 ko) (fkind_bits_le ko) hw hw hw (v1 g)
    simp only [castLaneFn, choose]; rw [hu]
    simp only [Concrete.ops, AIRLean.Sem.Concrete.fcast, Concrete.okW, h0, hw, decide_true,
      Bool.and_self, ite_true]
    rfl
  case fptosi =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i w
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
    obtain ⟨hk, h0, hw⟩ := hw
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun ok s1 h1 v1 =>
      wp_bind (wp_oblige e fun s2 h2 v2 =>
        wp_bind (wp_opq e fun r s3 h3 v3 =>
          wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ⟨_, ?_, svok_int _ _⟩))))
    have hx : v = _ := hx; subst hx
    have hok1 := v1 (g.mono (h2.trans h3))
    have hok2 : (ok.val e.V 1).getLsbD 0 = true := v2 (g.mono h3)
    have hok_nat : (ok.val e.V 1).toNat = 1 := by
      have hlt := (ok.val e.V 1).isLt
      cases hn : (ok.val e.V 1).toNat with
      | zero => simp [BitVec.getLsbD, hn] at hok2
      | succ m => omega
    simp only [Opq.width, show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hok1
    rw [hok_nat] at hok1
    have hisSome : (Float.fptoi true w k1 (u64 (y.val e.V k1.bits))).isSome = true := by
      cases hs : (Float.fptoi true w k1 (u64 (y.val e.V k1.bits))).isSome
      · simp only [Int.u64] at hs
        simp [Opq.evalA, Opq.eval, Opq.argWidth, hs] at hok1
      · rfl
    obtain ⟨res, hres⟩ : ∃ res, Float.fptoi true w k1 (u64 (y.val e.V k1.bits)) = some res :=
      Option.isSome_iff_exists.mp hisSome
    have hv3 := v3 g
    simp only [show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hv3
    have hu : u64 (r.val e.V w) = Opq.evalA (.ftoi true w k1) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .ftoi true w k1) hw (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) hv3
    simp only [castLaneFn, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
      h0, hw, decide_true, Bool.and_self, ite_true, hres, Option.elim]
    rw [hu]
    simp only [Opq.evalA, Opq.eval, Opq.argWidth]
    change pure (Val.int w res) = Except.ok (Val.int w ((Float.fptoi true w k1 (u64 (y.val e.V k1.bits))).getD 0))
    rw [hres]; rfl
  case fptoui =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i w
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
    obtain ⟨hk, h0, hw⟩ := hw
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun ok s1 h1 v1 =>
      wp_bind (wp_oblige e fun s2 h2 v2 =>
        wp_bind (wp_opq e fun r s3 h3 v3 =>
          wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ⟨_, ?_, svok_int _ _⟩))))
    have hx : v = _ := hx; subst hx
    have hok1 := v1 (g.mono (h2.trans h3))
    have hok2 : (ok.val e.V 1).getLsbD 0 = true := v2 (g.mono h3)
    have hok_nat : (ok.val e.V 1).toNat = 1 := by
      have hlt := (ok.val e.V 1).isLt
      cases hn : (ok.val e.V 1).toNat with
      | zero => simp [BitVec.getLsbD, hn] at hok2
      | succ m => omega
    simp only [Opq.width, show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hok1
    rw [hok_nat] at hok1
    have hisSome : (Float.fptoi false w k1 (u64 (y.val e.V k1.bits))).isSome = true := by
      cases hs : (Float.fptoi false w k1 (u64 (y.val e.V k1.bits))).isSome
      · simp only [Int.u64] at hs
        simp [Opq.evalA, Opq.eval, Opq.argWidth, hs] at hok1
      · rfl
    obtain ⟨res, hres⟩ : ∃ res, Float.fptoi false w k1 (u64 (y.val e.V k1.bits)) = some res :=
      Option.isSome_iff_exists.mp hisSome
    have hv3 := v3 g
    simp only [show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hv3
    have hu : u64 (r.val e.V w) = Opq.evalA (.ftoi false w k1) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .ftoi false w k1) hw (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) hv3
    simp only [castLaneFn, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
      h0, hw, decide_true, Bool.and_self, ite_true, hres, Option.elim]
    rw [hu]
    simp only [Opq.evalA, Opq.eval, Opq.argWidth]
    change pure (Val.int w res) = Except.ok (Val.int w ((Float.fptoi false w k1 (u64 (y.val e.V k1.bits))).getD 0))
    rw [hres]; rfl
  case addrspacecast =>
    split
    case h_2 => exact wp_unsup
    rename_i as al o
    split
    case h_2 => exact wp_unsup
    rename_i as' al'
    refine wp_pure (k _ s (SLe.refl s) fun _ => ⟨_, ?_, svok_ptr _ _ _⟩)
    have hx : v = _ := hx; subst hx; rfl
  all_goals exact wp_unsup

private theorem encodeFlatSM_no_i1 {L : Layout} {ty : Ty} {x : SV} {s s' : SS} {bs : List Arg}
    (h : (encodeFlatSM L ty x).run s = .ok (bs, s')) :
    ∀ n e, L.resolve ty = .vec n e → L.resolve e ≠ .int 1 := by
  intro n e hres he
  unfold encodeFlatSM at h
  rw [hres] at h
  cases x with
  | vec es =>
    simp only [he] at h
    cases h1 : (es.length == n && decide (n > 0)) with
    | false => simp [h1, unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [h1, ↓reduceIte, okW, decide_true, Bool.and_self] at h
      simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem decodeFlatSM_no_i1 {L : Layout} {ty : Ty} {bs : List Arg} {s s' : SS} {sv : SV}
    (h : (decodeFlatSM L ty bs).run s = .ok (sv, s')) :
    ∀ n e, L.resolve ty = .vec n e → L.resolve e ≠ .int 1 := by
  intro n e hres he
  unfold decodeFlatSM at h
  rw [hres] at h
  by_cases h1 : n > 0
  · simp only [h1, ↓reduceIte, he, okW, decide_true, Bool.and_self] at h
    simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp [h1, unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem castS_ne_bitcast (cd : Code) (m : CastOp) (src dst : Ty) (x : SV) (put : SV → SOut)
    (hm : m ≠ .bitcast) :
    castS cd m src dst x put = match x with
      | .vec es => (do
        let rs ← es.mapM (castScalar cd m (laneOf src) (laneOf dst))
        pure (put (.vec rs)))
      | _ => (do pure (put (← castScalar cd m (laneOf src) (laneOf dst) x))) := by
  cases m <;> first | exact absurd rfl hm | (cases x <;> rfl)

private theorem castVal_vec_ne_bitcast (cd : Code) (m : CastOp) (fl : Flags) (src dst : Ty) (pz : Val)
    (xs : Array Val) (hm : m ≠ .bitcast) :
    castVal (Concrete.ops cd.L cd.ftz) m fl src dst pz (.vec xs) =
      lift1 (castLaneFn cd m fl (laneOf src) (laneOf dst)) (.vec xs) := by
  cases m <;> first | exact absurd rfl hm | rfl

private theorem castVal_scalar_ne_bitcast (cd : Code) (m : CastOp) (fl : Flags) (src dst : Ty) (pz val : Val)
    (hm : m ≠ .bitcast) (hnv : ∀ xs, val ≠ .vec xs) (hnp : ∀ t, val ≠ .poison t) :
    castVal (Concrete.ops cd.L cd.ftz) m fl src dst pz val =
      castLaneFn cd m fl (laneOf src) (laneOf dst) val := by
  cases val with
  | vec xs => exact absurd rfl (hnv xs)
  | poison t => exact absurd rfl (hnp t)
  | int _ _ | wide _ _ | flt _ _ | ptr _ _ | agg _ | undef _ =>
    cases m <;> first | exact absurd rfl hm | simp only [castVal, lift1, castLaneFn]

theorem wp_castS {cd : Code} {op : CastOp} {src dst : Ty} {x : SV} {v : Val} (hx : SVOK e.V x v)
    (hu : x.hasUnset = false) (fl : Flags) (pz : Val) {put : SV → SOut} {s : SS}
    {Q : SOut → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' → ∃ v', castVal (Concrete.ops cd.L cd.ftz) op fl src dst pz v = .ok v' ∧
      SVOK e.V sv v') → Q (put sv) s') :
    Wp (castS cd op src dst x put) s Q := by
  by_cases hop : op = .bitcast
  · subst hop
    unfold castS
    simp only
    split
    · rename_i hp
      exact wp_pure (k x s (SLe.refl s) fun _ => ⟨v, by simp [castVal, hp]; rfl, hx⟩)
    · rename_i hp
      split
      · rename_i k' y k0 w
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨hk, rfl⟩ := hw
        have hk : k0 = k' := by revert hk; cases k0 <;> cases k' <;> decide
        subst hk
        have hx : v = _ := hx; subst hx
        refine ⟨_, ?_, svok_int _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        rw [bitcast_fi]
        congr 2; apply UInt64.toNat_inj.mp
        have hk64 : k0.bits ≤ 64 := by cases k0 <;> decide
        have hlt : (y.val e.V k0.bits).toNat < 2 ^ k0.bits := BitVec.isLt _
        have hlt64 : 2 ^ k0.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
        simp only [Int.u64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64)]
      · rename_i w y w0 k'
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hx : v = _ := hx; subst hx
        refine ⟨_, ?_, svok_flt _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        have hb : (u64 (y.val e.V k'.bits)).toNat < 2 ^ k'.bits := by
          simp only [Int.u64, UInt64.toNat_ofNat']
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
        rw [bitcast_if _ _ _ hb]
      · -- general flat bitcast (e.g. vector <-> vector, vector <-> scalar)
        intro res s2 hrun
        simp only [StateT.run_bind] at hrun
        cases h1 : (encodeFlatSM cd.L src x).run s with
        | error err => rw [h1] at hrun; cases hrun
        | ok p1 =>
          rw [h1] at hrun
          obtain ⟨bs, s1⟩ := p1
          simp only [bind, Except.bind, StateT.run_bind] at hrun
          cases h2 : (decodeFlatSM cd.L dst bs).run s1 with
          | error err => rw [h2] at hrun; cases hrun
          | ok p2 =>
            rw [h2] at hrun
            obtain ⟨sv, s2'⟩ := p2
            simp [StateT.run, pure, StateT.pure, Except.bind] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            have hni1 := encodeFlatSM_no_i1 h1
            have hni2 := decodeFlatSM_no_i1 h2
            obtain ⟨hs1, henc⟩ := wp_encodeFlatSM e cd.L src x hx
              (Q := fun bs' s' => SLe s s' ∧ (Good e s' →
                ∃ ti d st, cd.L.info src = .ok ti ∧ ti.size = bs'.length ∧
                  cd.L.encode src v ti.size = .ok (d, st) ∧ d.size = bs'.length ∧ st.size = bs'.length ∧
                  (∀ i (hi : i < bs'.length), (d.get! i).toNat = (bs'[i].val e.V 8).toNat ∧ st.get! i = stInit)))
              (fun _ _ hle h => ⟨hle, h⟩) bs s1 h1
            obtain ⟨hs2, hdec⟩ := wp_decodeFlatSM e cd.L dst bs
              (Q := fun sv' s' => SLe s1 s' ∧ (Good e s' →
                ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
                  (∀ i (hi : i < bs.length), (d.get! i).toNat = (bs[i].val e.V 8).toNat ∧ st.get! i = stInit) →
                  ∃ ti v', cd.L.info dst = .ok ti ∧ ti.size = bs.length ∧
                    cd.L.decode dst d st 0 = .ok v' ∧ SVOK e.V sv' v'))
              (fun _ _ hle h => ⟨hle, h⟩) sv s2 h2
            refine ⟨hs1.trans hs2, k sv s2 (hs1.trans hs2) fun g => ?_⟩
            obtain ⟨tiS, d, st, hinfoS, hszS, hencV, hdSz, hstSz, hbytes⟩ := henc.2 (g.mono hs2)
            obtain ⟨tiD, v', hinfoD, hszD, hdecV, hsv'⟩ := hdec.2 g d st hdSz hstSz hbytes
            obtain ⟨_, _, hpv, _, hch⟩ := svok_clean hx hu
            refine ⟨v', ?_, hsv'⟩
            have hnv : match v with | .poison _ => False | _ => True := by
              cases v <;> simp [hasPoison] at hpv ⊢
            cases v <;> try exact hnv.elim
            all_goals
              simp only [castVal, hp, Bool.false_eq_true, ↓reduceIte, hch]
              show Concrete.bitcast cd.L src dst _ = .ok v'
              simp only [Concrete.bitcast, hinfoS, hinfoD, hszS, hszD, beq_self_eq_true,
                bitcastOk_no_i1 cd.L src dst hni1 hni2, Bool.and_self, ↓reduceIte,
                bind, Except.bind]
              rw [← hszS, hencV]
              exact hdecV
  · rw [castS_ne_bitcast cd op src dst x put hop]
    cases x with
    | vec es =>
      cases v <;> try exact hx.elim
      rename_i xs
      have hxsLen : es.length = xs.size := by simpa using hx.length
      simp only [SV.hasUnset] at hu
      have hmap : ∀ (l : List SV) (vl : List Val), SVsOK e.V l vl →
          ∀ {s : SS} {Q : List SV → SS → Prop},
          (∀ rs s', SLe s s' → (Good e s' → ∃ vs : List Val, vs.length = vl.length ∧
            (∀ i (h1 : i < vl.length) (h2 : i < vs.length),
              castLaneFn cd op fl (laneOf src) (laneOf dst) vl[i] = .ok vs[i]) ∧
            SVsOK e.V rs vs) → Q rs s') →
          Wp (l.mapM (castScalar cd op (laneOf src) (laneOf dst))) s Q := by
        intro l
        induction l with
        | nil =>
          intro vl h s Q k
          cases vl <;> try exact h.elim
          exact wp_pure (k [] s (SLe.refl s) fun _ => ⟨[], rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _), trivial⟩)
        | cons x1 l ih =>
          intro vl h s Q k
          cases vl <;> try exact h.elim
          rename_i v1 vl
          simp only [List.mapM_cons]
          refine wp_bind (wp_castScalar e h.1 fl fun r1 s1 h1 hr1 =>
            wp_bind (ih vl h.2 fun rs s2 h2 hrs =>
              wp_pure (k (r1 :: rs) s2 (h1.trans h2) fun g => ?_)))
          obtain ⟨v1', hv1', hr1'⟩ := hr1 (g.mono h2)
          obtain ⟨vs, hvlen, hstep, hrs'⟩ := hrs g
          refine ⟨v1' :: vs, by simp [hvlen], fun i hi1 hi2 => ?_, ⟨hr1', hrs'⟩⟩
          cases i with
          | zero => exact hv1'
          | succ i => exact hstep i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
      refine wp_bind (hmap es xs.toList hx fun rs s1 h1s hrs => wp_pure (k (.vec rs) s1 h1s fun g => ?_))
      obtain ⟨vs, hvlen, hstep, hrsok⟩ := hrs g
      refine ⟨.vec vs.toArray, ?_, by show SVsOK e.V rs vs.toArray.toList; rwa [List.toList_toArray]⟩
      rw [castVal_vec_ne_bitcast cd op fl src dst pz xs hop]
      exact lift1_vec_ok (by simpa using hvlen) fun i h1 h2 => hstep i (by simpa using h1) h2
    | _ =>
      refine wp_bind (wp_castScalar e hx fl fun sv s1 h1 hsv => wp_pure (k sv s1 h1 fun g => ?_))
      obtain ⟨v', hv', hsv'⟩ := hsv g
      refine ⟨v', ?_, hsv'⟩
      obtain ⟨_, _, hp, _, _⟩ := svok_clean hx hu
      have hnv : ∀ xs, v ≠ .vec xs := by
        intro xs hveq; subst hveq
        simp [SVOK, SV.hasUnset] at hx hu
      have hnp : ∀ t, v ≠ .poison t := by
        intro t hveq; subst hveq; simp [hasPoison] at hp
      rw [castVal_scalar_ne_bitcast cd op fl src dst pz v hop hnv hnp]
      exact hv'

include hc in
theorem sim_cast {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : CastOp} {fl : Flags}
    {src dt : Ty} {a : Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.cast op fl src dt a pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_castS e ha hua fl pz fun sv s1 h1 v1 g => ?_
  obtain ⟨v', hv, hsv⟩ := v1 g
  obtain ⟨hu, hud, -⟩ := svok_clean ha hua
  unfold Eval.step
  simp only [hci, hu, hud, hv, Bool.false_eq_true, ite_false]
  exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_gep {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {src : Ty} {fl : Flags}
    {base : Opnd} {idx : Array Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.gep src fl base idx pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr base fun sb hub hb => ?_)
  split
  · rename_i as al o
    refine wp_if_unsupP fun hsz => ?_
    refine wp_bind (wp_mapM_fetch e hr idx.toList fun svs hsvs hun => ?_)
    have hlen : svs.length ≤ 257 := by
      rw [hsvs.length, List.length_map, Array.length_toList]; exact hsz
    refine wp_bind (wp_gepOff e c.L src svs _ hsvs hlen fun d s1 h1 v1 => ?_)
    refine wp_bind (wp_bin e (by decide) fun r s2 h2 v2 => ?_)
    refine wp_bind (wp_noOvf e (wp_sextE e) (by decide) (F := (· + ·)) (fun _ _ => rfl)
      fun cc s3 h3 v3 => wp_bind (wp_oblige e fun s4 h4 v4 => wp_pure fun g => ?_))
    have g3 := g.mono h4
    have g2 := g3.mono h3
    have g1 := g2.mono h2
    obtain ⟨is, D, hm, hD, hd⟩ := v1 g1
    have hr2 : r.val e.V 64 = o.val e.V 64 + d.val e.V 64 := v2 g2
    have hov := (v3 g3).mp (v4 g)
    rw [hr2] at hov
    have hoff := ptr_add_toInt hd hov
    rw [← hr2] at hoff
    obtain ⟨c1, c2, c3, c4⟩ := svs_clean hsvs hun
    unfold Eval.step
    have hb : fetch regs base = _ := hb
    have e1 : (idx.map (fetch regs)).any isUnset = false := by
      rw [← Array.any_toList, Array.toList_map]; exact c1
    have e2 : (idx.map (fetch regs)).any isPoison = false := by
      rw [← Array.any_toList, Array.toList_map]
      rw [List.any_eq_false] at c2 ⊢
      intro v hv
      have hnp := c2 v hv
      cases v <;> simp [isPoison, hasPoison] at hnp ⊢
    have e3 : (idx.map (fetch regs)).any hasUndef = false := by
      rw [← Array.any_toList, Array.toList_map]; exact c3
    have e4 : (idx.map (fetch regs)).map choose = idx.map (fetch regs) := by
      apply Array.toList_inj.mp
      rw [Array.toList_map, Array.toList_map]; exact c4
    have hg : (Concrete.ops c.L c.ftz).gep src fl (.ptr as ⟨al, (o.val e.V 64).toInt⟩)
        (idx.map (fetch regs)) = .ok (.ptr as ⟨al, (r.val e.V 64).toInt⟩) := by
      simp only [Concrete.ops]
      rw [c_gep (hm := by rw [Array.toList_map]; exact hm), Array.toList_map, hm]
      simp only [bind, Except.bind, hD, pure, Except.pure, hoff]
    simp only [hci, hb, e1, e2, e3, e4, hg, isUnset, isPoison, Bool.false_eq_true, ite_false,
      Bool.or_false]
    exact sim_put hr hsteps haux (svok_ptr _ _ _) _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_load {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {a : Opnd}
    {al : Option Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.load ty a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i as al' o
    split
    · exact wp_unsup
    · rename_i has4
      split
      · rename_i has0
        have has0' : as = 0 := by simpa using has0
        subst has0'
        refine wp_if_unsup fun hnsa => ?_
        have hnsa' : p.sharedAlloc al' = false := by
          rw [← hc.2.2]; simpa using hnsa
        refine wp_pure fun g => ?_
        have ha : fetch regs a = _ := ha
        refine ⟨.ptr 0 ⟨al', (o.val e.V 64).toInt⟩, rfl, haux.priv, fun v sv hld hsv => ?_⟩
        unfold Eval.step
        have hld' : (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al', (o.val e.V 64).toInt⟩) al = .ok v := hld
        simp only [hci]
        simp only [ha, address, pure, Except.pure, Prog.shared, yprog, hnsa', bne_self_eq_false,
          Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hld']
        exact ⟨_, rfl, ⟨rfl, rfl, hr.set hsv dst, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, haux.priv⟩⟩
      · rename_i has0
        have has0' : as ≠ 0 := by simpa using has0
        have has4' : as ≠ 4 := by simpa using has4
        refine wp_pure fun g => ?_
        unfold Eval.step
        have ha : fetch regs a = _ := ha
        simp only [hci]
        have hs : ((as != 0) && (as != 4)) = true := by simp [has0', has4']
        simp only [ha, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, Bool.true_or,
          pure, Except.pure, ite_true]
        exact ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, haux.priv⟩, rfl⟩
  · exact wp_unsup

include hc in
theorem sim_store {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {v a : Opnd}
    {al : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.store ty v a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr v fun sv huv hv => ?_)
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i as al' o
    split
    · exact wp_unsup
    · rename_i has4
      split
      · rename_i has0
        have has0' : as = 0 := by simpa using has0
        subst has0'
        refine wp_if_unsup fun hnsa => ?_
        have hnsa' : p.sharedAlloc al' = false := by
          rw [← hc.2.2]; simpa using hnsa
        refine wp_pure fun g => ?_
        have ha : fetch regs a = _ := ha
        obtain ⟨hu, -⟩ := svok_clean hv huv
        refine ⟨fetch regs v, .ptr 0 ⟨al', (o.val e.V 64).toInt⟩, hv, rfl, haux.priv, fun pm' sp' hst hpr => ?_⟩
        unfold Eval.step
        have hst' : (Concrete.ops c.L c.ftz).store pm ty (fetch regs v) (.ptr 0 ⟨al', (o.val e.V 64).toInt⟩) al = .ok pm' := hst
        simp only [hci]
        simp only [ha, hu, address, pure, Except.pure, Prog.shared, yprog, hnsa', bne_self_eq_false,
          Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hst']
        exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, hpr⟩⟩
      · rename_i has0
        have has0' : as ≠ 0 := by simpa using has0
        have has4' : as ≠ 4 := by simpa using has4
        refine wp_pure fun g => ?_
        unfold Eval.step
        have ha : fetch regs a = _ := ha
        obtain ⟨hu, -⟩ := svok_clean hv huv
        simp only [hci]
        have hs : ((as != 0) && (as != 4)) = true := by simp [has0', has4']
        simp only [ha, hu, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, Bool.true_or,
          Bool.false_eq_true, ite_false, pure, Except.pure, ite_true]
        exact ⟨_, _, _, _, _, rfl, hv, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, haux.priv⟩⟩
  · exact wp_unsup

include hc in
theorem sim_alloca {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {cnt : Option Opnd}
    {algn : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.alloca ty cnt algn, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  have hfinish : ∀ (n : Nat) (hEval : Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
      ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm () =
      match (Concrete.ops c.L c.ftz).alloca pm ty n algn with
      | .ok (m', ptr) => .next ⟨ctx, s.fn, s.pc + 1, regs.setIfInBounds dst ptr,
          ptr :: allocs, s.rdst, stack, s.depth, steps + 1, notes, pend⟩ m' ()
      | .error f => .stop (.fault f line) ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack,
          s.depth, steps + 1, notes, pend⟩ pm ()) {ss1 : SS},
      Wp (match c.L.info ty with
          | .ok info => do
            unless s.priv.allocs.size < Concrete.privMax do unsup "too many allocas in a thread"
            let (priv', al) := s.priv.alloc (info.alloc * n)
            pure (.next { s with
              pc := s.pc + 1, regs := s.regs.setIfInBounds dst (.ptr 0 al (.imm 0)),
              allocs := al :: s.allocs, steps := s.steps + 1, priv := priv' })
          | _ => unsup "alloca layout") ss1
        (Post (c := c) (p := p) e pm
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
    intro n hEval ss1
    split
    · rename_i info hi
      refine wp_if_unsupP fun hmax => wp_pure fun _ => ?_
      obtain ⟨hall, hpr⟩ := priv_alloc_ok (ftz := c.ftz) (al := algn) haux.priv hi hmax
      rw [hEval, hall]
      have hsv : SVOK e.V (.ptr 0 (s.priv.alloc (info.alloc * n)).2 (.imm 0))
          (.ptr 0 ⟨(s.priv.alloc (info.alloc * n)).2, 0⟩) := by
        show Val.ptr 0 _ = Val.ptr 0 _; congr 2
      exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr.set hsv dst, ⟨rfl, haux.allocs⟩, rfl,
        haux.stack, rfl, by simp only; omega, hpr⟩⟩
    · exact wp_unsup
  cases cnt with
  | none =>
    refine wp_bind (wp_pure ?_)
    exact hfinish 1 (by
      unfold Eval.step
      simp only [hci, pure, Except.pure]
      generalize (Concrete.ops c.L c.ftz).alloca pm ty 1 algn = r
      rcases r with f | ⟨m', ptr⟩ <;> rfl)
  | some o =>
    refine wp_bind (wp_fetch e hr o fun sv hu hv => ?_)
    split
    · rename_i w k
      split
      · rename_i hk
        refine wp_bind (wp_pure ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        have hv : fetch regs o = .int w (u64 ((Arg.imm k).val e.V w)) := hv
        have hk64 : (u64 ((Arg.imm k).val e.V w)).toNat = k := by
          have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk.2
          simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt (by omega)]
        exact hfinish k (by
          unfold Eval.step
          simp only [hci, hv, hk64, pure, Except.pure]
          generalize (Concrete.ops c.L c.ftz).alloca pm ty k algn = r
          rcases r with f | ⟨m', ptr⟩ <;> rfl)
      · exact wp_bind wp_unsup
    · exact wp_bind wp_unsup

private theorem regsOK_replicate (V : Nat → PBV) (n : Nat) :
    RegsOK V (Array.replicate n .unset) (Array.replicate n unset) :=
  ⟨by simp, fun i h1 _ => by simp only [Array.getElem_replicate]; trivial⟩

private theorem svs_getD_ok {V : Nat → PBV} :
    ∀ {svs : List SV} {vs : List Val} (_ : SVsOK V svs vs) (i : Nat),
    i < vs.length → SVOK V (svs.getD i .unset) vs[i]!
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | sv :: _, v :: _, h, 0, _ => h.1
  | _ :: _, _ :: _, h, i + 1, hi => svs_getD_ok h.2 i (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

private theorem call_fregs_ok {V : Nat → PBV} {regs : Array Val} {args : Array Opnd} {avs : List SV}
    (havs : SVsOK V avs (args.toList.map (Eval.fetch regs)))
    (l : List Nat) (hl : ∀ i ∈ l, i < args.size)
    {ss : Array SV} {vs : Array Val} (h0 : RegsOK V ss vs) :
    RegsOK V
      (l.foldl (fun r i => r.setIfInBounds (i + 1) (avs.getD i .unset)) ss)
      (l.foldl (fun r i => r.setIfInBounds (i + 1) (Eval.fetch regs args[i]!)) vs) := by
  induction l generalizing ss vs with
  | nil => exact h0
  | cons i l ih =>
    simp only [List.foldl_cons]
    refine ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (h0.set ?_ (i + 1))
    have hi : i < args.size := hl i (List.mem_cons_self ..)
    have h1 := svs_getD_ok havs i (by simp [hi])
    have h2 : (args.toList.map (Eval.fetch regs))[i]! = Eval.fetch regs args[i]! := by
      rw [getElem!_pos _ i (by simp [hi]), List.getElem_map, getElem!_pos _ i hi]
      rfl
    rwa [h2] at h1

include hc in
theorem sim_call {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {g : Nat} {args : Array Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.call g args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_if_unsupP fun hdep => ?_
  refine wp_bind (wp_mapM_fetchS e hr args.toList fun avs havs => wp_pure fun _ => ?_)
  have hlen : avs.length = args.size := by
    rw [havs.length, List.length_map, Array.length_toList]
  have hnotge : ¬ s.depth ≥ (yprog p).maxDepth := by
    show ¬ s.depth ≥ p.maxDepth; rw [← hc.2.1]; omega
  have hcallee : (c.fns.getD g default).nregs = ((yprog p).fns.getD g default).nregs := by
    show (c.fns.getD g default).nregs = (p.fns.getD g default).nregs; rw [hc.1]
  unfold Eval.step
  simp only [hci, hnotge, ↓reduceIte]
  refine Or.inl ⟨_, _, rfl, ⟨rfl, rfl, ?_, trivial, rfl, ⟨⟨rfl, rfl, hr, haux.allocs, rfl⟩, haux.stack⟩,
    rfl, by simp only; omega, haux.priv⟩⟩
  rw [hlen, hcallee]
  exact call_fregs_ok havs (List.range args.size) (fun i hi => List.mem_range.mp hi)
    (regsOK_replicate e.V _)


end Sim

end AIRLean.Prove
