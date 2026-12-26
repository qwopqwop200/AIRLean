import AIRLean.Prove.ExecSemCore

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

theorem wpg_clampToWidth (e : SEnv) {vw w2 : Nat} (hw2 : 0 < w2) (hlt : w2 < vw) (ds : Bool) (v : Arg) :
    WpG e (clampToWidth vw w2 ds v) fun r =>
      r.val e.V w2 = BitVec.ofInt w2 (max (if ds then -(2 ^ (w2 - 1) : Int) else 0)
        (min (if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1) (v.val e.V vw).toInt)) := by
  unfold clampToWidth
  refine (wpg_cmp e (by decide)).seq fun _ => (wpg_ite e).seq fun _ =>
    (wpg_cmp e (by decide)).seq fun _ => (wpg_ite e).seq fun _ =>
    (wpg_extract e).mono fun r e5 e4 e3 e2 e1 => ?_
  simp only [Node.sem, setWidth1] at e1 e3
  rw [e5, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt), e4, e3, e2, e1,
    BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
  exact IntObl.clampBits_eq hw2 hlt ds (v.val e.V vw)

theorem isLifetime_split {name : String} (h : isLifetime name = true) :
    name.startsWith "llvm.lifetime" = true ∧ ∃ dir rest, name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest := by
  unfold isLifetime at h; simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩; have h2 := h.2; split at h2
  · exact ⟨_, _, ‹_›⟩
  · cases h2

theorem c_lifetime_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {w as : Nat} {sz : UInt64} {off : Int}
    (h : isLifetime name = true) (has : as = 0 ∨ as = 4) :
    (Concrete.ops L ftz).call ctx name rty #[.int w sz, .ptr as ⟨0, off⟩] pm = .ok (none, pm) := by
  obtain ⟨_, dir, rest, hsp⟩ := isLifetime_split h
  have hval : (#[Val.int w sz, Val.ptr as ⟨0, off⟩]).mapM pm.val = .ok #[.int w sz, Val.ptr 0 ⟨0, off⟩] := by
    have hp : pm.val (.ptr as ⟨0, off⟩) = .ok (.ptr 0 ⟨0, off⟩) := by
      rcases has with rfl | rfl <;> (simp [Concrete.Priv.val, Concrete.Priv.loc, firstId]; rfl)
    rw [Array.mapM_eq_mapM_toList]
    change (List.mapM pm.val [.int w sz, .ptr as ⟨0, off⟩]).map List.toArray = _
    simp only [List.mapM_cons, List.mapM_nil, hp]; rfl
  simp only [Concrete.ops, hval, bind, Except.bind]
  have hcall : Concrete.call L ftz ctx name rty #[.int w sz, .ptr 0 ⟨0, off⟩] pm.mem = .ok (none, pm.mem) := by
    unfold Concrete.call; simp only [hsp]
    have hlife : Concrete.lifetime pm.mem (dir == "start") sz ⟨0, off⟩ = .ok pm.mem := by
      unfold Concrete.lifetime; simp only [Mem.get?, firstId]; rfl
    change (do let x ← Concrete.lifetime pm.mem (dir == "start") sz ⟨0, off⟩; pure (none, x)) = _
    rw [hlife]; rfl
  rw [hcall]; rfl

private abbrev ExtPost (c : Code) (ctx : ThreadCtx) (name : String) (rty : Ty) (svs : List SV)
    (e : SEnv) (pm : Concrete.Priv) (sv : SV) : Prop :=
  svs.all notPtr = true ∧ ∃ v',
    (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
    SVOK e.V sv v'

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
  unfold fltIntr1 at h; split at h <;> try dsimp only at h
  · repeat (split at h; · cases h; exact ⟨rfl, fun _ => rfl⟩)
    cases h
  · repeat (split at h; · cases h; exact ⟨rfl, fun _ => rfl⟩)
    cases h
  · cases h

private theorem fltIntr2_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr2 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr2 at h; split at h <;> try dsimp only at h
  · repeat (split at h; · cases h; exact ⟨rfl, fun _ => rfl⟩)
    cases h
  · repeat (split at h; · cases h; exact ⟨rfl, fun _ => rfl⟩)
    cases h
  · cases h

private theorem fltIntr3_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr3 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr3 at h; split at h <;> try dsimp only at h
  · repeat (split at h; · cases h; exact ⟨rfl, fun _ => rfl⟩)
    cases h
  · cases h

private theorem wpg_if_ext {α : Type} {P : α → Prop} (sg : Bool) (w v : Nat) (a : Arg) {k : Arg → SM α}
    (hk : ∀ r, WpG e (k r) fun res =>
      r.val e.V v = (if sg then (a.val e.V w).signExtend v else (a.val e.V w).setWidth v) → P res) :
    WpG e (if sg then sext w v a >>= k else zext w v a >>= k) P := by
  cases sg
  · exact (wpg_zext e).seq hk
  · exact (wpg_sext e).seq hk

private theorem wpg_if_add1 {α : Type} {P : α → Prop} (rnd : Bool) (v : Nat) (s1 : Arg) {k : Arg → SM α}
    (hk : ∀ s2, WpG e (k s2) fun res =>
      s2.val e.V v = (if rnd then s1.val e.V v + BitVec.ofNat v 1 else s1.val e.V v) → P res) :
    WpG e (if rnd then bin .add v s1 (.imm 1) >>= k else pure s1 >>= k) P := by
  cases rnd
  · exact (WpG.pure (a := s1) (P := fun s2 => s2.val e.V v = s1.val e.V v) rfl).seq hk
  · exact (wpg_bin e (by decide)).seq fun s2 => (hk s2).mono fun _ h e4 => h e4

private theorem convWidth_of_some {t : String} {w : Nat} (h : convWidth? t = some w) :
    convWidth t = w := by simp [convWidth, h]

private theorem wpg_fltOpq {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty} {kf : FKind}
    {o : Opq} {a b d : Arg} {svs : List SV}
    (hw : o.width = kf.bits) (haw : ∀ i, o.argWidth i = kf.bits) (hnp : svs.all notPtr = true)
    (hcall : (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm =
      .ok (some (.flt kf (o.eval (u64 (a.val e.V kf.bits)) (u64 (b.val e.V kf.bits)) (u64 (d.val e.V kf.bits)))), pm)) :
    WpG e (do pure (.flt kf (← opq o a b d))) (ExtPost c ctx name rty svs e pm) :=
  (wpg_opq e).seq fun r => WpG.pure fun v1 => by
    have hu : u64 (r.val e.V kf.bits) = o.evalA e.V a b d := by
      rw [← hw]; exact u64_opq_eq (by rw [hw]; exact fkind_bits_le kf)
        (by rw [haw 0]; exact fkind_bits_le kf) (by rw [haw 1]; exact fkind_bits_le kf) (by rw [haw 2]; exact fkind_bits_le kf) v1
    exact ext_res hnp hcall (by show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits)); rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val])

theorem wpg_extConvertVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {sat : Bool} {dk dt sk : String} {svs : List SV}
    (hconv : convertOf name = some (sat, dk, dt, sk)) :
    WpG e (extConvertVal c rty name sat dk dt sk svs) (ExtPost c ctx name rty svs e pm) := by
  unfold extConvertVal; split
  · rename_i kf y; split
    · rename_i ko hko; refine WpG.if_unsup fun _ => (wpg_opq e).seq fun r => WpG.pure fun v1 => ?_
      have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fconvert kf ko c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fconvert kf ko c.ftz) (fkind_bits_le ko) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) v1
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_ff hconv hko _,
        by show Val.flt ko _ = Val.flt ko (u64 (r.val e.V ko.bits)); rw [hu]; rfl⟩
    · exact WpG.unsup
  · rename_i sg w y; split
    · rename_i ko hko; refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨hsk, h0, hw⟩, _⟩ := hk
      refine (wpg_opq e).seq fun r => WpG.pure fun v1 => ?_
      have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.airItof (sk == "s") w ko c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .airItof (sk == "s") w ko c.ftz) (fkind_bits_le ko) hw hw hw v1
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_if hconv hko hsk h0 hw _,
        by show Val.flt ko _ = Val.flt ko (u64 (r.val e.V ko.bits)); rw [hu]; rfl⟩
    · exact WpG.unsup
  · rename_i kf y _; split
    · rename_i w hwdt; have hwEq : convWidth dt = w := convWidth_of_some hwdt; subst hwEq
      refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨hdk, h0, hw⟩, _⟩ := hk
      refine (wpg_opq e).seq fun r => WpG.pure fun v1 => ?_
      have hu : u64 (r.val e.V (convWidth dt)) = Opq.evalA (.fsatI (dk == "s") (convWidth dt) kf c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fsatI (dk == "s") (convWidth dt) kf c.ftz) hw (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) v1
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_fi hconv hdk hwdt h0 hw _,
        by show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt))); rw [hu]; rfl⟩
    · exact WpG.unsup
  · rename_i w1 y _; split
    · rename_i w2 hwdt; have hwEq : convWidth dt = w2 := convWidth_of_some hwdt; subst hwEq
      refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨⟨hdk, hsk⟩, h01, hw1⟩, h02, hw2⟩, _⟩ := hk
      have hcall := IntObl.call_convert_ii (L := c.L) (ftz := c.ftz) (ctx := ctx)
        (rty := rty) (pm := pm) hconv hdk hsk hwdt h01 hw1 h02 hw2 (y.val e.V w1)
      cases sat
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢; split
        · rename_i heq; simp only [beq_iff_eq] at heq
          refine WpG.pure ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, ?_⟩
          show Val.int (convWidth dt) _ = Val.int (convWidth dt) (u64 (y.val e.V (convWidth dt)))
          subst heq; congr 2; cases sk == "s" <;> simp [IntSpec.ival, BitVec.ofInt_natCast]
        · split
          · rename_i _ hlt
            refine wpg_if_ext e (sk == "s") w1 (convWidth dt) y fun r => WpG.pure fun v1 =>
              ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, ?_⟩
            show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
            rw [v1]; cases sk == "s"
            · simp [IntSpec.ival, BitVec.ofInt_natCast]
            · simp only [IntSpec.ival, ↓reduceIte]; congr 2
          · rename_i hne hlt; simp only [beq_iff_eq] at hne; have hge : convWidth dt ≤ w1 := by omega
            refine (wpg_extract e).seq fun r => WpG.pure fun v1 =>
              ext_res rfl (by simp only [List.map, SV.toVal, List.toArray]; exact hcall) ?_
            show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
            rw [v1, ← BitVec.setWidth_eq_extractLsb' hge]; congr 2
            cases sk == "s"
            · simp [IntSpec.ival, BitVec.ofInt_natCast]
            · simp only [IntSpec.ival, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
              split
              · rw [← Int.natCast_emod, Int.toNat_natCast]
              · have hpow : (2 : Int) ^ convWidth dt ∣ (2 : Int) ^ w1 :=
                  ⟨(2 : Int) ^ (w1 - convWidth dt), by rw [← Int.pow_add, show convWidth dt + (w1 - convWidth dt) = w1 by omega]⟩
                have hmod : (((y.val e.V w1).toNat : Int) - (2 ^ w1 : Nat)) % (2 ^ convWidth dt : Int) =
                    ((y.val e.V w1).toNat : Int) % (2 ^ convWidth dt : Int) := by
                  rw [Int.sub_emod, show ((2 ^ w1 : Nat) : Int) = (2 : Int) ^ w1 by simp,
                    Int.emod_eq_zero_of_dvd hpow, Int.sub_zero, Int.emod_emod]
                rw [show ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt by simp, hmod,
                  ← show ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt by simp,
                  ← Int.natCast_emod, Int.toNat_natCast]
      · simp only [↓reduceIte] at hcall ⊢
        have hlt_vw : convWidth dt < max w1 (convWidth dt) + 1 := by omega
        refine wpg_if_ext e (sk == "s") w1 (max w1 (convWidth dt) + 1) y fun yv =>
          (wpg_clampToWidth e h02 hlt_vw (dk == "s") yv).seq fun r => WpG.pure fun v2 v1 =>
            ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, ?_⟩
        show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
        rw [v2, v1]; cases sk == "s"
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have htoInt : ((y.val e.V w1).setWidth (max w1 (convWidth dt) + 1)).toInt = ((y.val e.V w1).toNat : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth_of_le (by omega)]
            have hylt := (y.val e.V w1).isLt
            have hp : 2 * 2 ^ w1 ≤ 2 ^ (max w1 (convWidth dt) + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm 2]
              exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_max_left ..))
            simp [show 2 * (y.val e.V w1).toNat < 2 ^ (max w1 (convWidth dt) + 1) by omega]
          rw [htoInt]; rfl
        · simp only [↓reduceIte, IntSpec.ival]; rw [BitVec.toInt_signExtend_of_le (by omega)]
    · exact WpG.unsup
  · exact WpG.unsup

theorem wpg_extTailVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty} {svs : List SV} :
    WpG e (extTailVal c rty name svs) (ExtPost c ctx name rty svs e pm) := by
  unfold extTailVal; split
  · rename_i sg mx w x w' y hmm; refine WpG.if_unsup fun hk => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
    obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
    have hcall := IntObl.call_minmax (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmm (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
    rw [IntObl.minmax_ite] at hcall
    cases sg <;> cases mx <;>
      (simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
       exact (wpg_cmp e (by decide)).seq fun _ => (wpg_ite e).seq fun r => WpG.pure fun e2 e1 =>
         ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
           simp only [Node.sem, setWidth1] at e1; show Val.int w _ = Val.int w (u64 (r.val e.V w))
           rw [e2, e1, BitVec.getLsbD_ofBool]; simp only [decide_true, Bool.true_and]⟩)
  · rename_i _ kf x; split
    · rename_i o ho; refine WpG.if_unsup fun hres => ?_
      obtain ⟨hw, haw⟩ := fltIntr1_widths ho
      exact wpg_fltOpq (ctx := ctx) e pm hw haw rfl
        (by simpa [List.map, SV.toVal, List.toArray, Int.u64, Arg.val] using IntObl.call_fltIntr1 (ctx := ctx) (pm := pm) ho (isFloatTy_eq hres) (u64 (x.val e.V kf.bits)))
    · exact WpG.unsup
  · rename_i _ kf x k' y; split
    · rename_i o ho; refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk; cases fkind_beq hk.1
      obtain ⟨hw, haw⟩ := fltIntr2_widths ho
      exact wpg_fltOpq (ctx := ctx) e pm hw haw rfl
        (by simpa [List.map, SV.toVal, List.toArray, Int.u64, Arg.val] using IntObl.call_fltIntr2 (ctx := ctx) (pm := pm) ho (isFloatTy_eq hk.2) (u64 (x.val e.V kf.bits)) (u64 (y.val e.V kf.bits)))
    · exact WpG.unsup
  · rename_i _ kf x k1 y k2 z; split
    · rename_i o ho; refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk; cases fkind_beq hk.1.1; cases fkind_beq hk.1.2
      obtain ⟨hw, haw⟩ := fltIntr3_widths ho
      exact wpg_fltOpq (ctx := ctx) e pm hw haw rfl
        (by simpa [List.map, SV.toVal, List.toArray] using IntObl.call_fltIntr3 (ctx := ctx) (pm := pm) ho (isFloatTy_eq hk.2) (u64 (x.val e.V kf.bits)) (u64 (y.val e.V kf.bits)) (u64 (z.val e.V kf.bits)))
    · exact WpG.unsup
  · exact WpG.unsup

private theorem wpg_mulHi {α : Type} {P : α → Prop} (sg : Bool) {w : Nat} (h0 : 0 < w) (x y : Arg)
    {k : Arg → SM α}
    (hk : ∀ r, WpG e (k r) fun res => r.val e.V w = IntSpec.mulHi sg (x.val e.V w) (y.val e.V w) → P res) :
    WpG e (do
      let xv ← if sg then sext w (2 * w) x else zext w (2 * w) x
      let yv ← if sg then sext w (2 * w) y else zext w (2 * w) y
      let pr ← bin .mul (2 * w) xv yv
      let r ← extract (2 * w) w w pr
      k r) P :=
  wpg_if_ext e sg w (2 * w) x fun _ => wpg_if_ext e sg w (2 * w) y fun _ =>
    (wpg_bin e (by decide)).seq fun _ => (wpg_extract e).seq fun r =>
      (hk r).mono fun _ hres e4 e3 e2 e1 => hres (by
        simp only [Node.sem] at e3; rw [e4, e3, e1, e2]; exact IntObl.mulHi_nodes h0 sg (x.val e.V w) (y.val e.V w))

theorem wpg_extMoreVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty} {svs : List SV} :
    WpG e (extMoreVal c rty name svs) (ExtPost c ctx name rty svs e pm) := by
  unfold extMoreVal; split
  · rename_i sg hm3; split
    · rename_i w x w1 y w2 z; refine WpG.if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
      have hcall := IntObl.call_median3 (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hm3 (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
      have hmed : IntSpec.median3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w) =
          IntObl.minmax sg true (IntObl.minmax sg false (x.val e.V w) (y.val e.V w))
            (IntObl.minmax sg false (IntObl.minmax sg true (x.val e.V w) (y.val e.V w)) (z.val e.V w)) := rfl
      rw [hmed, IntObl.minmax_ite, IntObl.minmax_ite, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
      cases sg <;>
        (simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
         exact (wpg_cmp e (by decide)).seq fun _ => (wpg_ite e).seq fun _ => (wpg_ite e).seq fun _ =>
           (wpg_cmp e (by decide)).seq fun _ => (wpg_ite e).seq fun _ =>
           (wpg_cmp e (by decide)).seq fun _ => (wpg_ite e).seq fun r =>
           WpG.pure fun e7 e6 e5 e4 e3 e2 e1 => ext_res rfl (by simp only [List.map, SV.toVal, List.toArray]; exact hcall) (by
             simp only [Node.sem, setWidth1] at e1 e4 e6
             show Val.int w _ = Val.int w (u64 (r.val e.V w))
             rw [e7, e6, e5, e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
             simp only [decide_true, Bool.true_and]))
    · exact WpG.unsup
  · split
    · rename_i hrot; split
      · rename_i w x w' y; refine WpG.if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
        obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
        exact (wpg_bin e (by decide)).seq fun _ => (wpg_bin e (by decide)).seq fun _ =>
          (wpg_bin e (by decide)).seq fun _ => (wpg_bin e (by decide)).seq fun _ =>
          (wpg_bin e (by decide)).seq fun r => WpG.pure fun e5 e4 e3 e2 e1 =>
            ext_res rfl (by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_rotate h0 hw hrot (isIntTy_eq hres) _ _)
              (by simp only [Node.sem] at e1 e2 e3 e4 e5; show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e5, e3, e4, e2, e1]; simp only [Arg.val]; rw [IntObl.fshl_nodes h0 _ _ _])
      · exact WpG.unsup
    · split
      · rename_i habs; split
        · rename_i w x pv; refine WpG.if_unsup fun hk => ?_
          simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk; obtain ⟨⟨h0, hw⟩, hres⟩ := hk
          have hpv : u64 ((Arg.imm pv).val e.V 1) = if (pv % 2 == 1) then 1 else 0 := by
            apply UInt64.toNat_inj.mp; simp only [Arg.val, Int.u64, BitVec.toNat_ofNat]
            have hlt : pv % 2 < 2 := Nat.mod_lt pv (by omega)
            cases h : pv % 2 with | zero => simp | succ m => simp [show m = 0 by omega]
          have hbody : ∀ (hne : pv % 2 = 1 → x.val e.V w ≠ BitVec.intMin w),
              WpG e (do let neg ← cmp .slt w x (.imm 0); let nx ← bin .sub w (.imm 0) x; pure (.int w (← ite w neg nx x)))
                (ExtPost c ctx name rty [.int w x, .int 1 (.imm pv)] e pm) := fun hne =>
            (wpg_cmp e (by decide)).seq fun _ => (wpg_bin e (by decide)).seq fun _ =>
              (wpg_ite e).seq fun r => WpG.pure fun e3 e2 e1 =>
                ⟨rfl, _, by
                  simp only [List.map, SV.toVal, List.toArray, hpv]
                  exact IntObl.call_llvm_abs h0 hw habs (isIntTy_eq hres) (x.val e.V w) (pv % 2 == 1)
                    (fun h => hne (by simpa using h)), by
                  simp only [Node.sem, setWidth1] at e1 e2
                  have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                  rw [hz] at e1 e2; show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e3, e2, e1, BitVec.getLsbD_ofBool]; simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩
          by_cases hp : pv % 2 = 1
          · simp only [hp, beq_self_eq_true, ↓reduceIte]
            refine (wpg_eqN e).seq fun _ => (wpg_not1 e).seq fun _ => (wpg_oblige e).seq fun _ =>
              (wpg_cmp e (by decide)).seq fun _ => (wpg_bin e (by decide)).seq fun _ =>
              (wpg_ite e).seq fun r => WpG.pure fun e6 e5 e4 h3 h2 h1 =>
                ⟨rfl, _, by
                  have hne : x.val e.V w ≠ BitVec.intMin w := fun hmin =>
                    h2.mp h3 (by rw [h1]; show x.val e.V w = BitVec.ofNat w (2 ^ (w - 1)); rw [hmin, IntObl.intMin_eq_ofNat])
                  simp only [List.map, SV.toVal, List.toArray, hpv, hp, beq_self_eq_true, ↓reduceIte]
                  exact IntObl.call_llvm_abs h0 hw habs (isIntTy_eq hres) (x.val e.V w) true (fun _ => hne), by
                  simp only [Node.sem, setWidth1] at e4 e5
                  have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                  rw [hz] at e4 e5; show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e6, e5, e4, BitVec.getLsbD_ofBool]; simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩
          · have hpb : (pv % 2 == 1) = false := by simp [hp]
            simp only [hpb, Bool.false_eq_true, ↓reduceIte]
            exact hbody (fun h => absurd h hp)
        · exact WpG.unsup
      · split
        · rename_i sg isAdd hsat; split
          · rename_i w x w' y; refine WpG.if_unsup fun hk => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
            obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
            have hcall := IntObl.call_sat_arith (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hsat (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
            cases sg
            · cases isAdd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                exact (wpg_cmp e (by decide)).seq fun _ => (wpg_bin e (by decide)).seq fun _ =>
                  (wpg_ite e).seq fun r => WpG.pure fun e3 e2 e1 =>
                    ext_res rfl (by simp only [List.map, SV.toVal, List.toArray]; exact hcall)
                      (by simp only [Node.sem, setWidth1] at e1 e2; show Val.int w _ = Val.int w (u64 (r.val e.V w))
                          rw [IntObl.usubSat_ite h0, e3, e2, e1, BitVec.getLsbD_ofBool]; simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]; rfl)
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                exact (wpg_bin e (by decide)).seq fun _ => (wpg_cmp e (by decide)).seq fun _ =>
                  (wpg_ite e).seq fun r => WpG.pure fun e3 e2 e1 =>
                    ext_res rfl (by simp only [List.map, SV.toVal, List.toArray]; exact hcall)
                      (by simp only [Node.sem, setWidth1] at e1 e2; show Val.int w _ = Val.int w (u64 (r.val e.V w))
                          rw [IntObl.uaddSat_ite h0, e3, e2, e1, BitVec.getLsbD_ofBool]; simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]; rfl)
            · cases isAdd <;>
                (simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                 exact (wpg_sext e).seq fun _ => (wpg_sext e).seq fun _ =>
                   (wpg_bin e (by decide)).seq fun rv => (wpg_clampToWidth e h0 (by omega) true rv).seq fun r =>
                     WpG.pure fun e4 e3 e2 e1 => ext_res rfl (by simp only [List.map, SV.toVal, List.toArray]; exact hcall) (by
                       simp only [Node.sem] at e3; show Val.int w _ = Val.int w (u64 (r.val e.V w))
                       first | (rw [e4, e3, e1, e2, IntObl.ssubSat_toInt h0]; rfl)
                             | (rw [e4, e3, e1, e2, IntObl.saddSat_toInt h0]; rfl)))
          · exact WpG.unsup
        · split
          · rename_i sg rnd hhadd; split
            · rename_i w x w' y; refine WpG.if_unsup fun hk => ?_
              simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
              obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
              have hcall := IntObl.call_hadd (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hhadd (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
              have hshift1 : (BitVec.ofNat (w + 1) 1).toNat = 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega)]
              refine wpg_if_ext e sg w (w + 1) x fun _ => wpg_if_ext e sg w (w + 1) y fun _ =>
                (wpg_bin e (by decide)).seq fun s1 => wpg_if_add1 e rnd (w + 1) s1 fun _ =>
                (wpg_bin e (by cases sg <;> decide)).seq fun _ => (wpg_extract e).seq fun r =>
                WpG.pure fun e6 e5 e4 e3 e2 e1 => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  have hnod := IntObl.hadd_nodes h0 sg rnd (x.val e.V w) (y.val e.V w)
                  rw [e6, ← BitVec.setWidth_eq_extractLsb' (by omega), e5]
                  cases sg <;> cases rnd <;> (
                    simp only [Node.sem, Bool.false_eq_true, ↓reduceIte] at e1 e2 e3 e4 hnod ⊢
                    rw [e4, e3, e1, e2, ← hnod]; congr 3
                    first | (apply BitVec.eq_of_toNat_eq; simp [Arg.val, hshift1])
                          | (change _ = BitVec.sshiftRight _ (Arg.val e.V (w + 1) (Arg.imm 1)).toNat
                             rw [show (Arg.val e.V (w + 1) (Arg.imm 1)).toNat = 1 from hshift1]; rfl))⟩
            · exact WpG.unsup
          · split
            · rename_i sg isMad hmh; split
              · rename_i w x w' y; refine WpG.if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_mul_hi (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmh (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
                exact wpg_mulHi e sg h0 x y fun r => WpG.pure fun hr =>
                  ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                    by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hr]⟩
              · rename_i w x w1 y w2 z; refine WpG.if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_mad_hi (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmh (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
                exact wpg_mulHi e sg h0 x y fun hi => (wpg_bin e (by decide)).seq fun r =>
                  WpG.pure fun e5 e4 => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                    by simp only [Node.sem] at e5; show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [e5, e4]; rfl⟩
              · exact WpG.unsup
            · split
              · rename_i hnfc; split
                · rename_i w x; refine WpG.if_unsup fun hk => ?_
                  simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk; obtain ⟨⟨h0, hw⟩, hres⟩ := hk
                  refine (wpg_eqN e).seq fun _ => (wpg_not1 e).seq fun nz => (wpg_ite e).seq fun r =>
                    WpG.pure fun e3 e2 e1 => ext_res rfl (by
                      simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_norm_fc h0 hw hnfc (isIntTy_eq hres) _) ?_
                  show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [e3]
                  have hnz : (nz.val e.V 1).getLsbD 0 = true ↔ x.val e.V w ≠ 0 := by show holds e.V nz ↔ _; rw [e2, e1]; rfl
                  by_cases hx0 : x.val e.V w = 0
                  · have h1 : (nz.val e.V 1).getLsbD 0 = false := by
                      cases hb : (nz.val e.V 1).getLsbD 0; rfl; exact absurd hx0 (hnz.mp hb)
                    simp only [ne_eq, hx0, not_true_eq_false, ↓reduceIte, h1, Bool.cond_false]; rfl
                  · simp only [ne_eq, hx0, not_false_eq_true, ↓reduceIte, hnz.mpr hx0, Bool.cond_true]; rfl
                · exact WpG.unsup
              · exact wpg_extTailVal (ctx := ctx) e pm

end Sim

end AIRLean.Prove
