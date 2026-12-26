import AIRLean.Prove.ExecSemCore

/-!
# Prove mode symbolic step simulation: arithmetic, casts, memory, and calls
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

private theorem wpg_udivSafeLane (e : SEnv) (op : BinOp) (sv : SV) :
    WpG e (udivSafeLane op sv) fun _ => True := by
  cases sv with
  | int w x =>
    unfold udivSafeLane; dsimp only
    split
    · split
      · exact (wpg_cmp e (by decide)).seq fun _ => (wpg_oblige e).mono fun _ _ _ => trivial
      · split
        · exact (wpg_cmp e (by decide)).seq fun _ => (wpg_cmp e (by decide)).seq fun _ =>
            (wpg_and1 e).seq fun _ => (wpg_not1 e).seq fun _ => (wpg_oblige e).mono fun _ _ _ _ _ _ => trivial
        · exact WpG.unsup
    · exact WpG.unsup
  | _ => unfold udivSafeLane; exact WpG.unsup

private theorem wpg_udivSafeLanes (e : SEnv) (op : BinOp) : ∀ (xs : List SV),
    WpG e (udivSafeLanes op xs) fun _ => True
  | [] => WpG.pure trivial
  | x :: xs => (wpg_udivSafeLane e op x).seq fun _ => (wpg_udivSafeLanes e op xs).mono fun _ _ _ => trivial

private theorem wpg_checkIbinNote (e : SEnv) (note : UInt8) (op : BinOp) (sx : SV) :
    WpG e (checkIbinNote note op sx) fun _ => True := by
  unfold checkIbinNote; split
  · exact WpG.pure trivial
  · split
    · cases sx with
      | vec xs => exact wpg_udivSafeLanes e op xs
      | _ => exact wpg_udivSafeLane e op _
    · exact WpG.unsup

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

/-! ## Scalar and vector arithmetic, select, and cast -/

private theorem wpg_mapM_vec {fS : SV → SM SV} {fC : Val → R Val}
    (hf : ∀ sx vx, SVOK e.V sx vx → WpG e (fS sx) fun r => ∃ v', fC vx = .ok v' ∧ SVOK e.V r v') :
    ∀ (xs : List SV) (vl : List Val), SVsOK e.V xs vl →
      WpG e (xs.mapM fS) fun zs => ∃ rs : List Val, rs.length = vl.length ∧
        (∀ i (h1 : i < vl.length) (h2 : i < rs.length), fC vl[i] = .ok rs[i]) ∧ SVsOK e.V zs rs
  | [], [], _ => WpG.pure ⟨[], rfl, fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩
  | x :: xs, v :: vl, hx => by
    simp only [List.mapM_cons]
    refine (hf x v hx.1).seq fun z => (wpg_mapM_vec hf xs vl hx.2).seq fun zs =>
      WpG.pure fun ⟨rs, hrl, hstep, hrsok⟩ ⟨v', hv', hzv⟩ =>
        ⟨v' :: rs, by simp [hrl], fun i h1 h2 => ?_, ⟨hzv, hrsok⟩⟩
    cases i with | zero => exact hv' | succ i => exact hstep i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem wpg_mapM_vec_ok {fS : SV → SM SV} {fC : Val → R Val}
    (hf : ∀ sx vx, SVOK e.V sx vx → WpG e (fS sx) fun r => ∃ v', fC vx = .ok v' ∧ SVOK e.V r v')
    {xs : List SV} {vas : Array Val} (ha : SVsOK e.V xs vas.toList) :
    WpG e (xs.mapM fS) fun zs => ∃ v', lift1 fC (.vec vas) = .ok v' ∧ SVOK e.V (.vec zs) v' :=
  (wpg_mapM_vec e hf xs vas.toList ha).mono fun _ ⟨rs, hrl, hstep, hrsok⟩ =>
    ⟨.vec rs.toArray, lift1_vec_ok (by simpa using hrl) fun i h1 h2 => hstep i (by simpa using h1) h2,
      by show SVsOK e.V _ rs.toArray.toList; rwa [List.toList_toArray]⟩

private theorem wpg_zipWithM2_vec {fS : SV → SV → SM SV} {fC : Val → Val → R Val}
    (hf : ∀ sx sy vx vy, SVOK e.V sx vx → SVOK e.V sy vy →
      WpG e (fS sx sy) fun r => ∃ v', fC vx vy = .ok v' ∧ SVOK e.V r v') :
    ∀ (xs ys : List SV) (vl1 vl2 : List Val), SVsOK e.V xs vl1 → SVsOK e.V ys vl2 →
      WpG e (zipWithM2 fS xs ys) fun zs => vl1.length = vl2.length ∧ ∃ rs : List Val, rs.length = vl1.length ∧
        (∀ i (h1 : i < vl1.length) (h2 : i < vl2.length) (h3 : i < rs.length), fC vl1[i] vl2[i] = .ok rs[i]) ∧
        SVsOK e.V zs rs
  | [], [], [], [], _, _ => WpG.pure ⟨rfl, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩
  | x :: xs, y :: ys, v1 :: vl1, v2 :: vl2, hx, hy => by
    unfold zipWithM2
    refine (hf x y v1 v2 hx.1 hy.1).seq fun z => (wpg_zipWithM2_vec hf xs ys vl1 vl2 hx.2 hy.2).seq fun zs =>
      WpG.pure fun ⟨hl12, rs, hrl, hstep, hrsok⟩ ⟨v', hv', hzv⟩ =>
        ⟨by simp [hl12], v' :: rs, by simp [hrl], fun i h1 h2 h3 => ?_, ⟨hzv, hrsok⟩⟩
    cases i with
    | zero => exact hv'
    | succ i => exact hstep i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3)
  | [], _ :: _, _, _, _, _ | _ :: _, [], _, _, _, _ => by unfold zipWithM2; exact WpG.unsup
  | [], [], _ :: _, _, h, _ | [], [], _, _ :: _, _, h
  | _ :: _, _ :: _, [], _, h, _ | _ :: _, _ :: _, _, [], _, h => h.elim

private theorem wpg_zipWithM2_vec_ok {fS : SV → SV → SM SV} {fC : Val → Val → R Val}
    (hf : ∀ sx sy vx vy, SVOK e.V sx vx → SVOK e.V sy vy →
      WpG e (fS sx sy) fun r => ∃ v', fC vx vy = .ok v' ∧ SVOK e.V r v')
    {xs ys : List SV} {vas vbs : Array Val} (ha : SVsOK e.V xs vas.toList) (hb : SVsOK e.V ys vbs.toList) :
    WpG e (zipWithM2 fS xs ys) fun zs => ∃ v', lift2 fC (.vec vas) (.vec vbs) = .ok v' ∧ SVOK e.V (.vec zs) v' :=
  (wpg_zipWithM2_vec e hf xs ys vas.toList vbs.toList ha hb).mono fun _ ⟨hl12, rs, hrl, hstep, hrsok⟩ =>
    ⟨.vec rs.toArray, lift2_vec_ok (by simpa using hl12) (by simpa using hrl)
      fun i h1 h2 h3 => hstep i (by simpa using h1) (by simpa using h2) h3,
      by show SVsOK e.V _ rs.toArray.toList; rwa [List.toList_toArray]⟩

private def isVecVal : Val → Bool | .vec _ => true | _ => false

private theorem wpg_put_lift2 {fS : SV → SV → SM SV} {fC : Val → Val → R Val} {s : STh} {dst : Nat}
    {P : SOut → Prop} {sa sb : SV} {va vb : Val} (ha : SVOK e.V sa va) (hb : SVOK e.V sb vb)
    (hf : ∀ sx sy vx vy, SVOK e.V sx vx → SVOK e.V sy vy →
      WpG e (fS sx sy) fun r => isVecVal vx = false ∧ isVecVal vy = false ∧ ∃ v', fC vx vy = .ok v' ∧ SVOK e.V r v')
    (k : ∀ r v', lift2 fC va vb = .ok v' → SVOK e.V r v' →
      P (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 })) :
    WpG e (match sa, sb with
      | .vec xs, .vec ys => do let zs ← zipWithM2 fS xs ys; pure (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst (.vec zs), steps := s.steps + 1 })
      | x, y => do let r ← fS x y; pure (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 })) P := by
  have hscal : ∀ (sx sy : SV), SVOK e.V sx va → SVOK e.V sy vb →
      WpG e (do let r ← fS sx sy; pure (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 })) P := fun sx sy hxa hxb =>
    (hf sx sy va vb hxa hxb).seq fun r => WpG.pure fun ⟨hna, hnb, v', hv', hrv⟩ =>
      k r v' (by cases va <;> cases vb <;> simp_all [isVecVal, lift2]) hrv
  cases sa with
  | vec xs =>
    cases sb with
    | vec ys =>
      cases va <;> try exact ha.elim
      cases vb <;> try exact hb.elim
      exact (wpg_zipWithM2_vec_ok e (fun sx sy vx vy hx hy => (hf sx sy vx vy hx hy).mono fun _ h => h.2.2)
        ha hb).seq fun zs => WpG.pure fun ⟨v', hv', hrv⟩ => k (.vec zs) v' hv' hrv
    | _ => exact hscal (.vec xs) _ ha hb
  | _ => exact hscal _ sb ha hb

private theorem wpg_put_lift1 {fS : SV → SM SV} {fC : Val → R Val} {s : STh} {dst : Nat}
    {P : SOut → Prop} {sa : SV} {va : Val} (ha : SVOK e.V sa va)
    (hf : ∀ sx vx, SVOK e.V sx vx →
      WpG e (fS sx) fun r => isVecVal vx = false ∧ ∃ v', fC vx = .ok v' ∧ SVOK e.V r v')
    (k : ∀ r v', lift1 fC va = .ok v' → SVOK e.V r v' →
      P (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 })) :
    WpG e (match sa with
      | .vec xs => do let zs ← xs.mapM fS; pure (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst (.vec zs), steps := s.steps + 1 })
      | x => do let r ← fS x; pure (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 })) P := by
  cases sa with
  | vec xs =>
    cases va <;> try exact ha.elim
    exact (wpg_mapM_vec_ok e (fun sx vx hx => (hf sx vx hx).mono fun _ h => h.2) ha).seq fun zs =>
      WpG.pure fun ⟨v', hv', hrv⟩ => k (.vec zs) v' hv' hrv
  | _ =>
    exact (hf _ va ha).seq fun r => WpG.pure fun ⟨hna, v', hv', hrv⟩ =>
      k r v' (by cases va <;> simp_all [isVecVal, lift1]) hrv

private theorem wpg_ibinScalar {op : BinOp} {fl : Flags} {lane : Ty} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) :
    WpG e (ibinScalar op fl sx sy) fun r => isVecVal vx = false ∧ isVecVal vy = false ∧
      ∃ v', ibinLane (Concrete.ops c.L c.ftz) op fl lane vx vy = .ok v' ∧ SVOK e.V r v' := by
  cases sx with
  | int w x =>
    cases sy with
    | int w' y =>
      unfold ibinScalar; refine WpG.if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw; have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      exact (wpg_intBin e h0 hw).seq fun r => WpG.pure fun v1 =>
        ⟨rfl, rfl, .int w (u64 (r.val e.V w)), by simp only [ibinLane, choose, c_ibin h0 hw, v1], svok_int _ _⟩
    | _ => unfold ibinScalar; exact WpG.unsup
  | _ => unfold ibinScalar; exact WpG.unsup

include hc in
theorem sim_ibin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ibin op fl lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_bind ((wpg_checkIbinNote e note op sa).toWp fun _ _ _ _ =>
    wp_bind (wp_fetch e hr b fun sb hub hb => ?_)))
  refine wpg_put_lift2 e ha hb (fun _ _ _ _ hx hy => wpg_ibinScalar (c := c) (op := op) (fl := fl) (lane := lane) e hx hy)
    (fun r v' hv' hrv => ?_) _
  obtain ⟨hu1, -⟩ := svok_clean ha hua; obtain ⟨hu2, -⟩ := svok_clean hb hub
  unfold Eval.step; simp only [hci, hu1, hu2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hv']
  split
  · rename_i w1 b1 w2 b2 h1 h2; rw [h1, h2] at hv'; simp only [lift2, ibinLane, choose] at hv'
    simp only [h1, h2, hv']; exact sim_put hr hsteps haux hrv _ _ _ _ _
  · exact sim_put hr hsteps haux hrv _ _ _ _ _

private theorem wpg_icmpScalar {pr : ICmp} {lane : Ty} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) :
    WpG e (icmpScalar pr sx sy) fun r => isVecVal vx = false ∧ isVecVal vy = false ∧
      ∃ v', icmpLane (Concrete.ops c.L c.ftz) pr lane vx vy = .ok v' ∧ SVOK e.V r v' := by
  cases sx with
  | int w x =>
    cases sy with
    | int w' y =>
      unfold icmpScalar; refine WpG.if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw; have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      exact (wpg_icmpN e).seq fun r => WpG.pure fun v1 =>
        ⟨rfl, rfl, .int 1 (u64 (r.val e.V 1)),
          by simp only [icmpLane, choose]; rw [(Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane w _ _ h0 hw, ← v1],
          svok_int _ _⟩
    | _ => unfold icmpScalar; exact WpG.unsup
  | ptr as1 al1 o1 =>
    cases sy with
    | ptr as2 al2 o2 =>
      unfold icmpScalar; have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine (wpg_ptrAddr e).seq fun a1 => (wpg_ptrAddr e).seq fun a2 => (wpg_icmpN e).seq fun r =>
        WpG.pure fun v3 v2 v1 => ⟨rfl, rfl, .int 1 (u64 (r.val e.V 1)), ?_, svok_int _ _⟩
      simp only [icmpLane, choose, Concrete.ops]; rw [pcmp_of_toAddr v1 v2]
      have hc64 := (Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane 64 (a1.val e.V 64) (a2.val e.V 64) (by decide) (by decide)
      rw [← v3] at hc64
      have hval : Int.V.ofBool (Int.icmp pr 64 (u64 (a1.val e.V 64)) (u64 (a2.val e.V 64))) = .int 1 (u64 (r.val e.V 1)) := by
        simpa [Concrete.ops, Concrete.icmp, Concrete.okW, pure, Except.pure] using hc64
      rw [hval]
    | _ => unfold icmpScalar; exact WpG.unsup
  | _ => unfold icmpScalar; exact WpG.unsup

include hc in
theorem sim_icmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : ICmp}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.icmp pr lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_bind (wp_fetch e hr b fun sb hub hb => ?_))
  refine wpg_put_lift2 e ha hb (fun _ _ _ _ hx hy => wpg_icmpScalar (c := c) (pr := pr) (lane := lane) e hx hy)
    (fun r v' hv' hrv => ?_) _
  obtain ⟨hu1, -⟩ := svok_clean ha hua; obtain ⟨hu2, -⟩ := svok_clean hb hub
  unfold Eval.step; simp only [hci, hu1, hu2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hv']
  split
  · rename_i w1 b1 w2 b2 h1 h2; rw [h1, h2] at hv'; simp only [lift2, icmpLane, choose] at hv'
    simp only [h1, h2, hv']; exact sim_put hr hsteps haux hrv _ _ _ _ _
  · exact sim_put hr hsteps haux hrv _ _ _ _ _

private theorem wpg_fbinScalar {op : BinOp} {fl : Flags} {f : Float.FBin} (hf : Concrete.fbinOf op = some f)
    {k : FKind} {sx sy : SV} {vx vy : Val} (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) :
    WpG e (fbinScalar c f k sx sy) fun r => isVecVal vx = false ∧ isVecVal vy = false ∧
      ∃ v', fbinLane (Concrete.ops c.L c.ftz) op fl k vx vy = .ok v' ∧ SVOK e.V r v' := by
  cases sx with
  | flt k1 x =>
    cases sy with
    | flt k2 y =>
      unfold fbinScalar; refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk; cases fkind_beq hk.1; cases fkind_beq hk.2
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine (wpg_opq e).seq fun r => WpG.pure fun v1 =>
        ⟨rfl, rfl, .flt k (u64 (r.val e.V k.bits)), ?_, svok_flt _ _⟩
      simp only [fbinLane, choose]; change Concrete.fbin c.ftz op k _ _ = _
      simp only [Concrete.fbin, hf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fbin f k c.ftz) e.V x y (.imm 0) :=
        u64_opq_eq (o := .fbin f k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) v1
      rw [hu]; rfl
    | _ => unfold fbinScalar; exact WpG.unsup
  | _ => unfold fbinScalar; exact WpG.unsup

include hc in
theorem sim_fbin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fbin op fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]; refine wp_unless fun _ => ?_
  split
  · rename_i f hf
    refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_bind (wp_fetch e hr b fun sb hub hb => ?_))
    refine wpg_put_lift2 e ha hb (fun _ _ _ _ hx hy => wpg_fbinScalar (c := c) (op := op) (fl := fl) (k := k) e hf hx hy)
      (fun r v' hv' hrv => ?_) _
    obtain ⟨hu1, -⟩ := svok_clean ha hua; obtain ⟨hu2, -⟩ := svok_clean hb hub
    unfold Eval.step; simp only [hci, hu1, hu2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hv']
    split
    · rename_i k1 b1 k2 b2 h1 h2; rw [h1, h2] at hv'; simp only [lift2, fbinLane, choose] at hv'
      simp only [h1, h2, hv']; exact sim_put hr hsteps haux hrv _ _ _ _ _
    · exact sim_put hr hsteps haux hrv _ _ _ _ _
  · exact wp_unsup

private theorem wpg_fnegScalar {fl : Flags} {k : FKind} {sx : SV} {vx : Val} (hx : SVOK e.V sx vx) :
    WpG e (fnegScalar k sx) fun r => isVecVal vx = false ∧ ∃ v',
      ((match vx with | .poison _ => pure (.poison (.float k)) | _ => (Concrete.ops c.L c.ftz).fneg fl k (choose vx)) : R Val) = .ok v' ∧
      SVOK e.V r v' := by
  cases sx with
  | flt k1 x =>
    unfold fnegScalar; refine WpG.if_unsup fun hk => ?_; cases fkind_beq hk
    have hx : vx = _ := hx; subst hx
    exact (wpg_opq e).seq fun r => WpG.pure fun v1 => by
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fneg k) e.V x (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fneg k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) v1
      exact ⟨rfl, _, by rw [hu]; rfl, svok_flt _ _⟩
  | _ => unfold fnegScalar; exact WpG.unsup

include hc in
theorem sim_fneg {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {fl : Flags}
    {k : FKind} {a : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fneg fl k a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]; refine wp_unless fun _ => wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wpg_put_lift1 e ha (fun _ _ hx => wpg_fnegScalar (c := c) (fl := fl) (k := k) e hx)
    (fun r v' hv' hrv => ?_) _
  obtain ⟨hu, -⟩ := svok_clean ha hua
  unfold Eval.step; simp only [hci, hu, Bool.false_eq_true, ↓reduceIte]
  have hv'' : ∀ f : Val → R Val, (∀ x, f x = match x with | .poison _ => pure (.poison (.float k)) | _ => (Concrete.ops c.L c.ftz).fneg fl k (choose x)) →
      lift1 f (fetch regs a) = .ok v' := fun f hf => by rw [← hv']; congr 1; exact funext hf
  rw [hv'' _ fun x => by cases x <;> rfl]; exact sim_put hr hsteps haux hrv _ _ _ _ _

private theorem wpg_fcmpScalar {pr : FCmp} {fl : Flags} {k : FKind} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) :
    WpG e (fcmpScalar c pr k sx sy) fun r => isVecVal vx = false ∧ isVecVal vy = false ∧
      ∃ v', fcmpLane (Concrete.ops c.L c.ftz) pr fl k vx vy = .ok v' ∧ SVOK e.V r v' := by
  cases sx with
  | flt k1 x =>
    cases sy with
    | flt k2 y =>
      unfold fcmpScalar; refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk; cases fkind_beq hk.1; cases fkind_beq hk.2
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      exact (wpg_opq e).seq fun r => WpG.pure fun v1 => by
        have hu : u64 (r.val e.V 1) = if Float.fcmp pr k c.ftz (u64 (x.val e.V k.bits)) (u64 (y.val e.V k.bits)) then 1 else 0 := u64_bool v1
        exact ⟨rfl, rfl, _, by simp only [fcmpLane, choose]; rw [hu]; rfl, svok_int _ _⟩
    | _ => unfold fcmpScalar; exact WpG.unsup
  | _ => unfold fcmpScalar; exact WpG.unsup

include hc in
theorem sim_fcmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : FCmp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fcmp pr fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]; refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_bind (wp_fetch e hr b fun sb hub hb => ?_))
  refine wpg_put_lift2 e ha hb (fun _ _ _ _ hx hy => wpg_fcmpScalar (c := c) (pr := pr) (fl := fl) (k := k) e hx hy)
    (fun r v' hv' hrv => ?_) _
  obtain ⟨hu1, -⟩ := svok_clean ha hua; obtain ⟨hu2, -⟩ := svok_clean hb hub
  unfold Eval.step; simp only [hci, hu1, hu2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hv']
  exact sim_put hr hsteps haux hrv _ _ _ _ _

private theorem list_mapM_ok_map {α β ε : Type} {f : α → Except ε β} {g : α → β} :
    ∀ (l : List α), (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by simp only [List.mapM_cons, h x (.head _), list_mapM_ok_map l fun y hy => h y (.tail _ hy)]; rfl

private theorem freezeValRec_clean {V : Nat → PBV} : ∀ {sv : SV} {v : Val},
    SVOK V sv v → sv.hasUnset = false → freezeValRec v = .ok v
  | .unset, _, _, hu => by simp [SV.hasUnset] at hu
  | .int _ _, _, h, _ | .flt _ _, _, h, _ | .ptr _ _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .vec es, .vec xs, h, hu | .agg es, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu; conv => lhs; unfold freezeValRec
    simp only [Functor.map, Except.map, Array.mapM_eq_mapM_toList]
    have hmap : (xs.attach.toList.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs.toList := by
      have hp : ∀ p ∈ xs.attach.toList, freezeValRec p.1 = .ok p.1 := fun p _ => by
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (by simpa using p.2 : p.1 ∈ xs.toList)
        have hlen := h.length
        have hlt : sizeOf (es[i]'(by omega)) < sizeOf es + 1 := by
          have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length)); omega
        rw [← heq]
        exact freezeValRec_clean (SVsOK.getElem h i (by omega) hi)
          (hasUnsetList_false hu _ (List.getElem_mem (by omega)))
      rw [list_mapM_ok_map (g := Subtype.val) xs.attach.toList hp]; simp [Array.toList_attach]
    rw [hmap]
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ => h.elim
termination_by sv => sizeOf sv
decreasing_by all_goals (simp; omega)

private theorem freezeVal_clean {V : Nat → PBV} {sv : SV} {v : Val}
    (h : SVOK V sv v) (hu : sv.hasUnset = false) : freezeVal v = .ok v := by
  cases sv with
  | unset => simp [SV.hasUnset] at hu
  | int | flt | ptr => cases h; rfl
  | agg fs => cases v with | agg _ => exact freezeValRec_clean h hu | _ => exact h.elim
  | vec es =>
    cases v with
    | vec xs =>
      simp only [SV.hasUnset] at hu
      simp only [freezeVal, Functor.map, Except.map, Array.mapM_eq_mapM_toList]
      rw [show xs.toList.mapM _ = .ok xs.toList from by
        simpa using list_mapM_ok_map (g := id) xs.toList fun v1 hv1 => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv1; have hlen := h.length
          obtain ⟨_, hu2, hp2, _, _⟩ := svok_clean (SVsOK.getElem h i (by omega) hi)
            (hasUnsetList_false hu _ (List.getElem_mem (by omega)))
          simp only [Array.getElem_toList] at hu2 hp2 ⊢
          cases hxi : xs[i] <;> rw [hxi] at hu2 hp2 <;> simp [hasPoison, hasUndef] at hu2 hp2 ⊢ <;> rfl]
    | _ => exact h.elim

include hc in
theorem sim_freeze {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {dst line : Nat}
    {note : UInt8} (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.freeze a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_pure fun _ => ?_)
  obtain ⟨hnu, -⟩ := svok_clean ha hua
  unfold Eval.step; simp only [hci, hnu, Bool.false_eq_true, ↓reduceIte, freezeVal_clean ha hua]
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
  simp only [selectVal, h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte, Array.mapM_eq_mapM_toList]
  have hres : Val.vec <$> (List.toArray <$> (List.range vcs.size).mapM (selectLane vcs vas vbs pz)) = .ok (.vec rs.toArray) := by
    rw [hm]; rfl
  rw [← hres]; congr 1; congr 1; congr 1; rw [h1, h2]

private theorem wpg_select_zip :
    ∀ {cs xs ys : List SV} {vcs vas vbs : List Val},
    SVsOK e.V cs vcs → SVsOK e.V xs vas → SVsOK e.V ys vbs →
    WpG e (zipWithM3 (fun c1 x1 y1 => match c1 with | .int 1 cb => iteSV cb x1 y1 | _ => unsup "vector select condition lane") cs xs ys)
      fun zs => ∃ rs, zs.length = vcs.length ∧ rs.length = vcs.length ∧
        vas.length = vcs.length ∧ vbs.length = vcs.length ∧
        (∀ i (hi : i < vcs.length) (ha : i < vas.length) (hb : i < vbs.length) (hr : i < rs.length),
          ∃ b : UInt64, vcs[i] = .int 1 b ∧ rs[i] = (if b &&& 1 != 0 then vas[i] else vbs[i])) ∧
        SVsOK e.V zs rs
  | [], [], [], [], [], [], _, _, _ =>
    WpG.pure ⟨[], rfl, rfl, rfl, rfl, fun _ hi _ _ _ => (Nat.not_lt_zero _ hi).elim, trivial⟩
  | c1 :: cs, x1 :: xs, y1 :: ys, vc :: vcs, vx :: vas, vy :: vbs, ⟨hc, hcs⟩, ⟨hx, hxs⟩, ⟨hy, hys⟩ => by
    unfold zipWithM3
    cases c1 with
    | int w cb =>
      cases w with
      | succ w' =>
        cases w' with
        | zero =>
          refine (wpg_iteSV e cb x1 y1).seq fun r1 => (wpg_select_zip hcs hxs hys).seq fun rs =>
            WpG.pure fun ⟨vs, hzl, hrl, hal, hbl, hlanes, hvs⟩ hr1 => ?_
          have hvc : vc = .int 1 (u64 (cb.val e.V 1)) := hc
          have hite : SVOK e.V r1 (if u64 (cb.val e.V 1) &&& 1 != 0 then vx else vy) := by
            have := hr1 vx vy hx hy
            rw [Symb.SymEval.u64_bit]; cases hb : (cb.val e.V 1).getLsbD 0 <;> (rw [hb] at this; simpa using this)
          refine ⟨(if u64 (cb.val e.V 1) &&& 1 != 0 then vx else vy) :: vs, by simp [hzl], by simp [hrl],
            by simp [hal], by simp [hbl], ?_, ⟨hite, hvs⟩⟩
          intro i hi ha hb hr; cases i with
          | zero => exact ⟨u64 (cb.val e.V 1), hvc, rfl⟩
          | succ j => exact hlanes j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hr)
        | succ _ => exact fun _ => wp_bind wp_unsup
      | zero => exact fun _ => wp_bind wp_unsup
    | _ => exact fun _ => wp_bind wp_unsup
  | [], [], _ :: _, _, _, _, _, _, _ | [], _ :: _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, _ => by unfold zipWithM3; exact WpG.unsup
  | [], [], [], _ :: _, _, _, h, _, _ | [], [], [], _, _ :: _, _, _, h, _
  | [], [], [], _, _, _ :: _, _, _, h | _ :: _, _ :: _, _ :: _, [], _, _, h, _, _
  | _ :: _, _ :: _, _ :: _, _, [], _, _, h, _ | _ :: _, _ :: _, _ :: _, _, _, [], _, _, h => h.elim

include hc in
theorem sim_select {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd a b : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.select cnd a b pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc _ hcv => ?_)
  match sc with
  | .int 1 x =>
    simp only
    refine wp_bind (wp_fetchS e hr a fun sa ha => wp_bind (wp_fetchS e hr b fun sb hb =>
      wp_bind ((wpg_iteSV e x sa sb).toWp fun r _ _ hr1 => wp_pure fun g => ?_)))
    have hcv : fetch regs cnd = _ := hcv
    have hsel : selectVal (fetch regs cnd) (fetch regs a) (fetch regs b) pz =
        .ok (bif (x.val e.V 1).getLsbD 0 then fetch regs a else fetch regs b) := by
      rw [hcv]; simp only [selectVal, Symb.SymEval.u64_bit]; cases (x.val e.V 1).getLsbD 0 <;> rfl
    have hu : isUnset (fetch regs cnd) = false := by rw [hcv]; rfl
    unfold Eval.step; simp only [hci, hu, hsel, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps haux (hr1 g _ _ ha hb) _ _ _ _ _
  | .vec cs =>
    cases hvc : fetch regs cnd <;> rw [hvc] at hcv <;> try exact hcv.elim
    rename_i vcs; simp only
    refine wp_bind (wp_fetchS e hr a fun sa ha => wp_bind (wp_fetchS e hr b fun sb hb => ?_))
    match sa, sb with
    | .vec xs, .vec ys =>
      cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
      cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
      rename_i vas vbs; simp only
      refine wp_bind ((wpg_select_zip e hcv ha hb).toWp fun res _ _ hres => wp_pure fun g => ?_)
      obtain ⟨rs, _, hrslen, hal, hbl, hlanes, hvs⟩ := hres g
      have hvas : vas.size = vcs.size := by simpa using hal
      have hvbs : vbs.size = vcs.size := by simpa using hbl
      have hmap : (List.range vcs.size).mapM (selectLane vcs vas vbs pz) = .ok rs := by
        obtain ⟨rs', hm, hlen', hget'⟩ := ProofUtil.list_mapM_range_except_ok
          (f := selectLane vcs vas vbs pz) (P := fun i v => ∀ hi : i < rs.length, v = rs[i])
          (fun i hi => by
            obtain ⟨b, hbc, hr_eq⟩ := hlanes i (by simpa using hi) (by simp [hvas]; omega) (by simp [hvbs]; omega) (by simp at hrslen; omega)
            have hgetC : vcs[i]! = .int 1 b := by rw [getElem!_pos vcs i hi]; exact hbc
            refine ⟨if b &&& 1 != 0 then vas[i]! else vbs[i]!, by simp only [selectLane, hgetC]; rfl, fun _ => ?_⟩
            simpa [getElem!_pos vas i (by omega), getElem!_pos vbs i (by omega)] using hr_eq.symm)
        rwa [show rs' = rs from List.ext_getElem (by simpa [hrslen] using hlen') fun i h1 h2 => hget' i (by omega) h2] at hm
      unfold Eval.step
      simp only [hci, hvc, hva, hvb, isUnset, Bool.false_eq_true, ↓reduceIte, selectVal_vec_ok vcs vas vbs pz rs hvas.symm (by omega) hmap]
      exact sim_put hr hsteps haux (by show SVsOK e.V res rs.toArray.toList; simpa using hvs) _ _ _ _ _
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

local macro "split_wpg_unsup" : tactic => `(tactic| (split; case h_2 => exact WpG.unsup))

private theorem wpg_castScalar {cd : Code} {op : CastOp} {src dst : Ty} {x : SV} {v : Val}
    (hx : SVOK e.V x v) (fl : Flags) :
    WpG e (castScalar cd op src dst x) fun sv =>
      ∃ v', castLaneFn cd op fl src dst v = .ok v' ∧ SVOK e.V sv v' := by
  unfold castScalar; cases op; all_goals simp only
  case zext =>
    split_wpg_unsup; rename_i w y; split_wpg_unsup; rename_i w0; split_wpg_unsup; rename_i w1
    refine WpG.if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, -⟩, -, hw1⟩ := hw; have hx : v = _ := hx; subst hx
    exact WpG.if_unsupP fun hlt => (wpg_zext e).seq fun r => WpG.pure fun v1 =>
      ⟨_, by simp only [castLaneFn, choose]; rw [v1]; exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).zext w0 w1 _ h0 hlt hw1, svok_int _ _⟩
  case sext =>
    split_wpg_unsup; rename_i w y; split_wpg_unsup; rename_i w0; split_wpg_unsup; rename_i w1
    refine WpG.if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, -⟩, -, hw1⟩ := hw; have hx : v = _ := hx; subst hx
    exact WpG.if_unsupP fun hlt => (wpg_sext e).seq fun r => WpG.pure fun v1 =>
      ⟨_, by simp only [castLaneFn, choose]; rw [v1]; exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).sext w0 w1 _ h0 hlt hw1, svok_int _ _⟩
  case trunc =>
    split_wpg_unsup; rename_i w y; split_wpg_unsup; rename_i w0; split_wpg_unsup; rename_i w1
    refine WpG.if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, hw⟩, h1', hw1⟩ := hw; have hx : v = _ := hx; subst hx
    exact WpG.if_unsupP fun hlt => (wpg_extract e).seq fun r => WpG.pure fun v1 =>
      ⟨_, by simp only [castLaneFn, choose]; rw [v1, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt)]
             exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).trunc w0 w1 _ h1' hlt hw, svok_int _ _⟩
  case fpext | fptrunc =>
    split_wpg_unsup; rename_i k1 y; split_wpg_unsup; rename_i kk; split_wpg_unsup; rename_i ko
    refine WpG.if_unsup fun hk => ?_; cases fkind_beq hk; have hx : v = _ := hx; subst hx
    first | simp only [show (CastOp.fpext == CastOp.fpext) = true from rfl, ite_true]
          | simp only [show (CastOp.fptrunc == CastOp.fpext) = false from rfl, Bool.false_eq_true, ite_false]
    refine (wpg_opq e).seq fun r => WpG.pure fun hv1 => ⟨_, ?_, svok_flt _ _⟩
    have hu := u64_opq_eq (o := _) (by exact fkind_bits_le ko) (by exact fkind_bits_le k1) (by exact fkind_bits_le k1) (by exact fkind_bits_le k1) hv1
    simp only [Opq.width] at hu; simp only [castLaneFn, choose]; rw [hu]; rfl
  case sitofp | uitofp =>
    split_wpg_unsup; rename_i w y; split_wpg_unsup; rename_i w0; split_wpg_unsup; rename_i ko
    refine WpG.if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨rfl, h0, hw⟩ := hw; have hx : v = _ := hx; subst hx
    refine (wpg_opq e).seq fun r => WpG.pure fun hv1 => ⟨_, ?_, svok_flt _ _⟩
    first | simp only [show (CastOp.sitofp == CastOp.sitofp) = true from rfl] at hv1
          | simp only [show (CastOp.uitofp == CastOp.sitofp) = false from rfl] at hv1
    have hu := u64_opq_eq (o := Opq.itof _ w0 ko) (fkind_bits_le ko) hw hw hw hv1
    simp only [Opq.width] at hu
    simp only [castLaneFn, choose, Concrete.ops, AIRLean.Sem.Concrete.fcast, Concrete.okW,
      h0, hw, decide_true, Bool.and_self, ite_true]; rw [hu]; rfl
  case fptosi | fptoui =>
    split_wpg_unsup; rename_i k1 y; split_wpg_unsup; rename_i kk; split_wpg_unsup; rename_i w
    refine WpG.if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
    obtain ⟨hk, h0, hw⟩ := hw; cases fkind_beq hk; have hx : v = _ := hx; subst hx
    refine (wpg_opq e).seq fun ok => (wpg_oblige e).seq fun _ => (wpg_opq e).seq fun r =>
      WpG.pure fun hv3 hok2 hok1 => ⟨_, ?_, svok_int _ _⟩
    have hok_nat : (ok.val e.V 1).toNat = 1 := by
      have hlt := (ok.val e.V 1).isLt
      cases hn : (ok.val e.V 1).toNat with | zero => simp [holds, BitVec.getLsbD, hn] at hok2 | succ _ => omega
    simp only [Opq.width, hok_nat] at hok1
    first | simp only [show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hok1
          | simp only [show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hok1
    first | simp only [show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hv3
          | simp only [show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hv3
    have hisSome : ∀ sg, (1 : Nat) = ((Opq.ftoiOk sg w k1).evalA e.V y (.imm 0) (.imm 0)).toNat % 2 ^ 1 →
        (Float.fptoi sg w k1 (u64 (y.val e.V k1.bits))).isSome = true := fun sg h => by
      cases hs : (Float.fptoi sg w k1 (u64 (y.val e.V k1.bits))).isSome
      · simp only [Int.u64] at hs; simp [Opq.evalA, Opq.eval, Opq.argWidth, hs] at h
      · rfl
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (hisSome _ hok1)
    have hu := u64_opq_eq (o := Opq.ftoi _ w k1) hw (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) hv3
    simp only [Opq.width] at hu
    first | simp only [show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hu ⊢
          | simp only [show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hu ⊢
    simp only [castLaneFn, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
      h0, hw, decide_true, Bool.and_self, ite_true, hres, Option.elim]; rw [hu]
    simp only [Opq.evalA, Opq.eval, Opq.argWidth, Int.u64] at hres ⊢
    first | simp only [show (CastOp.fptosi == CastOp.fptosi) = true from rfl]
          | simp only [show (CastOp.fptoui == CastOp.fptosi) = false from rfl]
    rw [hres]; rfl
  case addrspacecast =>
    split_wpg_unsup; rename_i as al o; split_wpg_unsup; rename_i as' al'
    have hx : v = _ := hx; subst hx
    exact WpG.pure ⟨_, rfl, svok_ptr _ _ _⟩
  all_goals exact WpG.unsup

private theorem castS_ne_bitcast (cd : Code) (m : CastOp) (src dst : Ty) (x : SV) (put : SV → SOut)
    (hm : m ≠ .bitcast) :
    castS cd m src dst x put = match x with
      | .vec es => (do let rs ← es.mapM (castScalar cd m (laneOf src) (laneOf dst)); pure (put (.vec rs)))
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
  · subst hop; unfold castS; simp only
    split
    · rename_i hp
      exact wp_pure (k x s (SLe.refl s) fun _ => ⟨v, by simp [castVal, hp]; rfl, hx⟩)
    · rename_i hp
      split
      · rename_i k' y k0 w
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw; obtain ⟨hk, rfl⟩ := hw
        subst hk; have hx : v = _ := hx; subst hx
        refine ⟨_, ?_, svok_int _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _; rw [bitcast_fi]; congr 2; apply UInt64.toNat_inj.mp
        have hk64 := fkind_bits_le k0; have hlt := (y.val e.V k0.bits).isLt
        have hlt64 : 2 ^ k0.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
        simp only [Int.u64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64)]
      · rename_i w y w0 k'
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw; obtain ⟨rfl, rfl⟩ := hw
        have hx : v = _ := hx; subst hx
        refine ⟨_, ?_, svok_flt _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        exact bitcast_if _ _ _ (by simp only [Int.u64, UInt64.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _))
      · refine wp_bind ((wpg_encodeFlatSM e cd.L src x hx).toWp fun bs s1 h1 henc =>
          wp_bind ((wpg_decodeFlatSM e cd.L dst bs).toWp fun sv s2 h2 hdec =>
            wp_pure (k sv s2 (h1.trans h2) fun g => ?_)))
        obtain ⟨hni1, tiS, d, st, hinfoS, hszS, hencV, hdSz, hstSz, hbytes⟩ := henc (g.mono h2)
        obtain ⟨hni2, hdec'⟩ := hdec g
        obtain ⟨tiD, v', hinfoD, hszD, hdecV, hsv'⟩ := hdec' d st hdSz hstSz hbytes
        obtain ⟨_, _, hpv, _, hch⟩ := svok_clean hx hu
        refine ⟨v', ?_, hsv'⟩
        have hnv : match v with | .poison _ => False | _ => True := by cases v <;> simp [hasPoison] at hpv ⊢
        cases v <;> try exact hnv.elim
        all_goals
          simp only [castVal, hp, Bool.false_eq_true, ↓reduceIte, hch]
          show Concrete.bitcast cd.L src dst _ = .ok v'
          simp only [Concrete.bitcast, hinfoS, hinfoD, hszS, hszD, beq_self_eq_true,
            bitcastOk_no_i1 cd.L src dst hni1 hni2, Bool.and_self, ↓reduceIte, bind, Except.bind]
          rw [← hszS, hencV]; exact hdecV
  · rw [castS_ne_bitcast cd op src dst x put hop]
    cases x with
    | vec es =>
      cases v <;> try exact hx.elim
      rename_i xs
      exact wp_bind ((wpg_mapM_vec_ok e (fun _ _ h => wpg_castScalar e h fl) hx).toWp fun rs s1 h1s hrs =>
        wp_pure (k (.vec rs) s1 h1s fun g => by rw [castVal_vec_ne_bitcast cd op fl src dst pz xs hop]; exact hrs g))
    | _ =>
      refine wp_bind ((wpg_castScalar e hx fl).toWp fun sv s1 h1 hsv => wp_pure (k sv s1 h1 fun g => ?_))
      obtain ⟨v', hv', hsv'⟩ := hsv g
      obtain ⟨_, _, hp, _, _⟩ := svok_clean hx hu
      have hnv : ∀ xs, v ≠ .vec xs := fun xs hveq => by subst hveq; simp [SVOK, SV.hasUnset] at hx hu
      have hnp : ∀ t, v ≠ .poison t := fun t hveq => by subst hveq; simp [hasPoison] at hp
      exact ⟨v', by rw [castVal_scalar_ne_bitcast cd op fl src dst pz v hop hnv hnp]; exact hv', hsv'⟩

include hc in
theorem sim_cast {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : CastOp} {fl : Flags}
    {src dt : Ty} {a : Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.cast op fl src dt a pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]; refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_castS e ha hua fl pz fun sv _ _ v1 g => ?_
  obtain ⟨v', hv, hsv⟩ := v1 g; obtain ⟨hu, hud, -⟩ := svok_clean ha hua
  unfold Eval.step; simp only [hci, hu, hud, hv, Bool.false_eq_true, ite_false]
  exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_gep {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {src : Ty} {fl : Flags}
    {base : Opnd} {idx : Array Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.gep src fl base idx pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr base fun sb hub hb => ?_)
  split
  · rename_i as al o
    refine wp_if_unsupP fun hsz => wp_bind (wp_mapM_fetch e hr idx.toList fun svs hsvs hun => ?_)
    have hlen : svs.length ≤ 257 := by rw [hsvs.length, List.length_map, Array.length_toList]; exact hsz
    refine ((wpg_gepOff e c.L src svs _ hsvs hlen).seq fun d =>
      (wpg_bin e (by decide)).seq fun r =>
      (wpg_noOvf e (fun _ => wpg_sext e) (by decide) (F := (· + ·)) (fun _ _ => rfl) o d r).seq fun _ =>
      (wpg_oblige e).seq fun _ => WpG.pure fun h4 hov hr2 ⟨is, D, hm, hD, hd⟩ => ?_) _
    have hr2 : r.val e.V 64 = o.val e.V 64 + d.val e.V 64 := hr2
    have hov' := hov.mp h4; rw [hr2] at hov'
    have hoff := ptr_add_toInt hd hov'; rw [← hr2] at hoff
    obtain ⟨c1, c2, c3, c4⟩ := svs_clean hsvs hun
    have hb : fetch regs base = _ := hb
    have e1 : (idx.map (fetch regs)).any isUnset = false := by rw [← Array.any_toList, Array.toList_map]; exact c1
    have e2 : (idx.map (fetch regs)).any isPoison = false := by
      rw [← Array.any_toList, Array.toList_map, List.any_eq_false]
      rw [List.any_eq_false] at c2
      exact fun v hv => by have hnp := c2 v hv; cases v <;> simp [isPoison, hasPoison] at hnp ⊢
    have e3 : (idx.map (fetch regs)).any hasUndef = false := by rw [← Array.any_toList, Array.toList_map]; exact c3
    have e4 : (idx.map (fetch regs)).map choose = idx.map (fetch regs) :=
      Array.toList_inj.mp (by rw [Array.toList_map, Array.toList_map]; exact c4)
    have hg : (Concrete.ops c.L c.ftz).gep src fl (.ptr as ⟨al, (o.val e.V 64).toInt⟩) (idx.map (fetch regs)) =
        .ok (.ptr as ⟨al, (r.val e.V 64).toInt⟩) := by
      simp only [Concrete.ops]; rw [c_gep (hm := by rw [Array.toList_map]; exact hm), Array.toList_map, hm]
      simp only [bind, Except.bind, hD, pure, Except.pure, hoff]
    unfold Eval.step
    simp only [hci, hb, e1, e2, e3, e4, hg, isUnset, isPoison, Bool.false_eq_true, ite_false, Bool.or_false]
    exact sim_put hr hsteps haux (svok_ptr _ _ _) _ _ _ _ _
  · exact wp_unsup

include hc in
private theorem wp_privMem_dispatch {m1 m2 : String} {as al' : Nat} {o : Arg} {ss : SS}
    {Q : SOut → SS → Prop} {fPriv fShared : SV → SOut}
    (hPriv : as = 0 → p.sharedAlloc al' = false → Q (fPriv (.ptr 0 al' o)) ss)
    (hShared : as ≠ 0 → as ≠ 4 → Q (fShared (.ptr as al' o)) ss) :
    Wp (if as == 4 then unsup m1
      else if as == 0 then
        if !c.sharedAlloc al' then pure (fPriv (.ptr as al' o))
        else (unsup m2 : SM Unit) >>= fun _ => pure (fPriv (.ptr as al' o))
      else pure (fShared (.ptr as al' o))) ss Q := by
  split
  · exact wp_unsup
  · rename_i has4; split
    · rename_i has0; have has0' : as = 0 := by simpa using has0
      subst has0'; refine wp_if_unsup fun hnsa => wp_pure (hPriv rfl (by rw [← hc.2.2]; simpa using hnsa))
    · rename_i has0; exact wp_pure (hShared (by simpa using has0) (by simpa using has4))

include hc in
theorem sim_load {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {a : Opnd}
    {al : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.load ty a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]; refine wp_bind (wp_fetch e hr a fun sa _ ha => ?_)
  cases sa with
  | ptr as al' o =>
    refine wp_privMem_dispatch hc
      (fPriv := fun ptr => .pload ty ptr dst { s with pc := s.pc + 1, steps := s.steps + 1 })
      (fShared := fun ptr => .load ty ptr dst { s with pc := s.pc + 1, steps := s.steps + 1 })
      (fun has0 hnsa' => fun _ => ?_) (fun has0' has4' => fun _ => ?_)
    · subst has0; have ha : fetch regs a = _ := ha
      refine ⟨.ptr 0 ⟨al', (o.val e.V 64).toInt⟩, rfl, haux.priv, fun v sv hld hsv => ?_⟩
      unfold Eval.step; have hld' : (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al', (o.val e.V 64).toInt⟩) al = .ok v := hld
      simp only [hci]; simp only [ha, address, pure, Except.pure, Prog.shared, yprog, hnsa', bne_self_eq_false,
        Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hld']
      exact ⟨_, rfl, ⟨rfl, rfl, hr.set hsv dst, haux.allocs, rfl, haux.stack, rfl, Nat.succ_le_succ hsteps, haux.priv⟩⟩
    · have ha : fetch regs a = _ := ha; have hs : ((as != 0) && (as != 4)) = true := by simp [has0', has4']
      unfold Eval.step
      simp only [hci]; simp only [ha, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, Bool.true_or, pure, Except.pure, ite_true]
      exact ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, Nat.succ_le_succ hsteps, haux.priv⟩, rfl⟩
  | _ => exact wp_unsup

include hc in
theorem sim_store {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {v a : Opnd}
    {al : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.store ty v a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr v fun sv huv hv => wp_bind (wp_fetch e hr a fun sa _ ha => ?_))
  obtain ⟨hu, -⟩ := svok_clean hv huv
  cases sa with
  | ptr as al' o =>
    refine wp_privMem_dispatch hc
      (fPriv := fun ptr => .pstore ty sv ptr { s with pc := s.pc + 1, steps := s.steps + 1 })
      (fShared := fun ptr => .store ty sv ptr { s with pc := s.pc + 1, steps := s.steps + 1 })
      (fun has0 hnsa' => fun _ => ?_) (fun has0' has4' => fun _ => ?_)
    · subst has0; have ha : fetch regs a = _ := ha
      refine ⟨fetch regs v, .ptr 0 ⟨al', (o.val e.V 64).toInt⟩, hv, rfl, haux.priv, fun pm' sp' hst hpr => ?_⟩
      unfold Eval.step; have hst' : (Concrete.ops c.L c.ftz).store pm ty (fetch regs v) (.ptr 0 ⟨al', (o.val e.V 64).toInt⟩) al = .ok pm' := hst
      simp only [hci]; simp only [ha, hu, address, pure, Except.pure, Prog.shared, yprog, hnsa', bne_self_eq_false,
        Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hst']
      exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, Nat.succ_le_succ hsteps, hpr⟩⟩
    · have ha : fetch regs a = _ := ha; have hs : ((as != 0) && (as != 4)) = true := by simp [has0', has4']
      unfold Eval.step
      simp only [hci]; simp only [ha, hu, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, Bool.true_or,
        Bool.false_eq_true, ite_false, pure, Except.pure, ite_true]
      exact ⟨_, _, _, _, _, rfl, hv, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, Nat.succ_le_succ hsteps, haux.priv⟩⟩
  | _ => exact wp_unsup

include hc in
theorem sim_alloca {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {cnt : Option Opnd}
    {algn : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.alloca ty cnt algn, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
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
        (Post (c := c) (p := p) e pm ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
    intro n hEval ss1; split
    · rename_i info hi
      refine wp_if_unsupP fun hmax => wp_pure fun _ => ?_
      obtain ⟨hall, hpr⟩ := priv_alloc_ok (ftz := c.ftz) (al := algn) haux.priv hi hmax
      rw [hEval, hall]
      have hsv : SVOK e.V (.ptr 0 (s.priv.alloc (info.alloc * n)).2 (.imm 0))
          (.ptr 0 ⟨(s.priv.alloc (info.alloc * n)).2, 0⟩) := by show Val.ptr 0 _ = Val.ptr 0 _; congr 2
      exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr.set hsv dst, ⟨rfl, haux.allocs⟩, rfl,
        haux.stack, rfl, by simp only; omega, hpr⟩⟩
    · exact wp_unsup
  cases cnt with
  | none =>
    exact wp_bind (wp_pure (hfinish 1 (by
      unfold Eval.step; simp only [hci, pure, Except.pure]
      generalize (Concrete.ops c.L c.ftz).alloca pm ty 1 algn = r; rcases r with f | ⟨m', ptr⟩ <;> rfl)))
  | some o =>
    refine wp_bind (wp_fetch e hr o fun sv hu hv => ?_)
    split
    · rename_i w k; split
      · rename_i hk; refine wp_bind (wp_pure ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        have hv : fetch regs o = .int w (u64 ((Arg.imm k).val e.V w)) := hv
        have hk64 : (u64 ((Arg.imm k).val e.V w)).toNat = k := by
          have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk.2
          simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt (by omega)]
        exact hfinish k (by
          unfold Eval.step; simp only [hci, hv, hk64, pure, Except.pure]
          generalize (Concrete.ops c.L c.ftz).alloca pm ty k algn = r; rcases r with f | ⟨m', ptr⟩ <;> rfl)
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
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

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
      rw [getElem!_pos _ i (by simp [hi]), List.getElem_map, getElem!_pos _ i hi]; rfl
    rwa [h2] at h1

include hc in
theorem sim_call {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {g : Nat} {args : Array Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.call g args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_if_unsupP fun hdep => wp_bind (wp_mapM_fetchS e hr args.toList fun avs havs => wp_pure fun _ => ?_)
  have hlen : avs.length = args.size := by rw [havs.length, List.length_map, Array.length_toList]
  have hnotge : ¬ s.depth ≥ (yprog p).maxDepth := by show ¬ s.depth ≥ p.maxDepth; rw [← hc.2.1]; omega
  have hcallee : (c.fns.getD g default).nregs = ((yprog p).fns.getD g default).nregs := by
    show (c.fns.getD g default).nregs = (p.fns.getD g default).nregs; rw [hc.1]
  unfold Eval.step; simp only [hci, hnotge, ↓reduceIte]
  refine Or.inl ⟨_, _, rfl, ⟨rfl, rfl, ?_, trivial, rfl, ⟨⟨rfl, rfl, hr, haux.allocs, rfl⟩, haux.stack⟩,
    rfl, by simp only; omega, haux.priv⟩⟩
  rw [hlen, hcallee]
  exact call_fregs_ok havs (List.range args.size) (fun i hi => List.mem_range.mp hi) (regsOK_replicate e.V _)

end Sim

end AIRLean.Prove
