import AIRLean.Prove.ExecSemCore

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

section Sim
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

theorem isLifetimeStart_eq {name dir : String} {rest : List String}
    (hsp : name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest) :
    isLifetimeStart name = (dir == "start") := by
  unfold isLifetimeStart; rw [hsp]; by_cases h : dir = "start" <;> simp [h]

theorem isMemset_split {name : String} (h : isMemset name = true) :
    name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
    ∃ rest, name.splitOn "." = "llvm" :: "memset" :: rest := by
  unfold isMemset at h; simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, notOtherCall_of_bool h.1.2, ?_⟩
  have h2 := h.2; split at h2
  · exact ⟨_, ‹_›⟩
  · cases h2

theorem isMemcpy_split {name : String} (h : isMemcpy name = true) :
    (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
    name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
    ∃ b rest, (b = "memcpy" ∨ b = "memmove") ∧ name.splitOn "." = "llvm" :: b :: rest := by
  unfold isMemcpy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, h.1.1.2, notOtherCall_of_bool h.1.2, ?_⟩
  have h2 := h.2; split at h2
  · exact ⟨"memcpy", _, Or.inl rfl, ‹_›⟩
  · exact ⟨"memmove", _, Or.inr rfl, ‹_›⟩
  · cases h2

private theorem priv_val_ptr0 {pm : Concrete.Priv} {al : Nat} {off : Int} {q : Ptr}
    (h : pm.loc ⟨al, off⟩ = .ok q) : pm.val (.ptr 0 ⟨al, off⟩) = .ok (.ptr 0 q) := by
  simp [Concrete.Priv.val, h]; rfl

theorem c_memset_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {V : Nat → PBV} {al w n : Nat} {off : Int} {bv : UInt64}
    {rest : List SV} {q : Ptr} {m' : Mem}
    (hms : isMemset name = true) (hrest : rest.all notPtr = true) (hn64 : n < 2 ^ 64)
    (hloc : pm.loc ⟨al, off⟩ = .ok q) (hm : Concrete.memset pm.mem q bv.toUInt8 n = .ok m') :
    (Concrete.ops L ftz).call ctx name rty
      ((Val.ptr 0 ⟨al, off⟩ :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) pm =
      .ok (none, { pm with mem := m' }) := by
  obtain ⟨_, _, restNm, hsp⟩ := isMemset_split hms
  have hmap : ((Val.ptr 0 ⟨al, off⟩ :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray).mapM pm.val =
      .ok ((Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, List.mapM_cons, priv_val_ptr0 hloc, mapM_val_self pm V hrest]; rfl
  have hnt := ProofUtil.u64_ofNat_toNat_of_lt (w := 64) (Nat.le_refl _) hn64
  have h0 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[0]? = some (.ptr 0 q) := rfl
  have h1 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[1]? = some (.int 8 bv) := rfl
  have h2 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[2]? = some (.int w (UInt64.ofNat n)) := rfl
  simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
  by_cases hn0 : n = 0
  · subst hn0; have hm0 : m' = pm.mem := (by simp [Concrete.memset, pure, Except.pure] at hm; exact hm.symm); subst hm0
    cases restNm <;> (simp [h0, h1, h2, hnt, pure, Except.pure]; rfl)
  · cases restNm <;> (simp [h0, h1, h2, hnt, hn0, hm, pure, Except.pure]; rfl)

theorem privMemcpyDisjoint_no_overlap {pm : Concrete.Priv} {V : Nat → PBV}
    {alD alS n : Nat} {offD offS : Arg} {qD qS : Ptr}
    (hlocD : pm.loc ⟨alD, (offD.val V 64).toInt⟩ = .ok qD)
    (hlocS : pm.loc ⟨alS, (offS.val V 64).toInt⟩ = .ok qS)
    (hdisj : privMemcpyDisjoint alD offD alS offS n = true) :
    Concrete.rangesOverlap qD.alloc qD.off qS.alloc qS.off n = false := by
  have hloc_spec : ∀ (al : Nat) (off : Int) (q : Ptr), pm.loc ⟨al, off⟩ = .ok q →
      q.off = off ∧ ((al < firstId ∧ q.alloc = al) ∨
        (firstId ≤ al ∧ pm.base ≤ al ∧ al < pm.base + pm.mem.allocs.size ∧ q.alloc = al - pm.base + firstId)) := fun al off q h => by
    unfold Concrete.Priv.loc at h; split at h
    · cases h; exact ⟨rfl, Or.inl ⟨‹_›, rfl⟩⟩
    · split at h
      · rename_i hge hrg; cases h; simp only at hge hrg; exact ⟨rfl, Or.inr ⟨by omega, hrg.1, hrg.2, rfl⟩⟩
      · simp [Concrete.unsup] at h
  obtain ⟨hqDo, hqDa⟩ := hloc_spec alD _ qD hlocD; obtain ⟨hqSo, hqSa⟩ := hloc_spec alS _ qS hlocS
  unfold privMemcpyDisjoint at hdisj; simp only [Bool.or_eq_true, bne_iff_ne] at hdisj
  rcases hdisj with hne | hoffs
  · have hqne : qD.alloc ≠ qS.alloc := by
      rcases hqDa with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> rcases hqSa with ⟨_, _⟩ | ⟨_, _, _, _⟩ <;> omega
    simp [Concrete.rangesOverlap, hqne]
  · cases offD with
    | imm oD =>
      cases offS with
      | imm oS =>
        have himm : ∀ o < 2 ^ 63, ((Arg.imm o).val V 64).toInt = (o : Int) := fun o ho => by
          simp only [Arg.val, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]
          split <;> omega
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hoffs
        rw [himm oD hoffs.1.1] at hqDo; rw [himm oS hoffs.1.2] at hqSo
        simp only [Concrete.rangesOverlap, hqDo, hqSo, Bool.and_eq_false_iff,
          bne_eq_false_iff_eq, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      | _ => simp at hoffs
    | _ => simp at hoffs

theorem c_memcpy_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {V : Nat → PBV} {alD alS w n : Nat} {offD offS : Int}
    {rest : List SV} {qD qS : Ptr} {m' : Mem}
    (hmc : isMemcpy name = true) (hrest : rest.all notPtr = true) (hn64 : n < 2 ^ 64)
    (hlocD : pm.loc ⟨alD, offD⟩ = .ok qD) (hlocS : pm.loc ⟨alS, offS⟩ = .ok qS)
    (hdisj : isMemcpyStrict name = true → n > 0 → Concrete.rangesOverlap qD.alloc qD.off qS.alloc qS.off n = false)
    (hm : Concrete.memcpy pm.mem qD qS n = .ok m') :
    (Concrete.ops L ftz).call ctx name rty
      ((Val.ptr 0 ⟨alD, offD⟩ :: Val.ptr 0 ⟨alS, offS⟩ :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) pm =
      .ok (none, { pm with mem := m' }) := by
  obtain ⟨_, _, _, b, restNm, hb, hsp⟩ := isMemcpy_split hmc
  have hmap : ((Val.ptr 0 ⟨alD, offD⟩ :: Val.ptr 0 ⟨alS, offS⟩ :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray).mapM pm.val =
      .ok ((Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.toList_toArray, List.mapM_cons, priv_val_ptr0 hlocD, priv_val_ptr0 hlocS, mapM_val_self pm V hrest]; rfl
  have hnt := ProofUtil.u64_ofNat_toNat_of_lt (w := 64) (Nat.le_refl _) hn64
  have h0 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[0]? = some (.ptr 0 qD) := rfl
  have h1 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[1]? = some (.ptr 0 qS) := rfl
  have h2 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[2]? = some (.int w (UInt64.ofNat n)) := rfl
  by_cases hn0 : n = 0
  · subst hn0; have hm0 : m' = pm.mem := (by simp [Concrete.memcpy, pure, Except.pure] at hm; exact hm.symm); subst hm0
    rcases hb with rfl | rfl <;>
      (simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]; cases restNm <;> (simp [h0, h1, h2, hnt, pure, Except.pure]; rfl))
  · rcases hb with rfl | rfl
    · have hchk : Concrete.memcpyChecked pm.mem qD qS n = .ok m' := by
        rw [Concrete.memcpyChecked_disjoint (hdisj (by simp [isMemcpyStrict, hsp]) (Nat.pos_of_ne_zero hn0)), hm]
      simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
      cases restNm <;> (simp [h0, h1, h2, hnt, hn0, hchk, pure, Except.pure]; rfl)
    · simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
      cases restNm <;> (simp [h0, h1, h2, hnt, hn0, hm, pure, Except.pure]; rfl)

private theorem s64_ofNat_eq {w n : Nat} (hw : okW w = true) (hn : n < 2 ^ w) :
    (if (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) then ((UInt64.ofNat n).toNat : Int) - 2 ^ 64
     else ((UInt64.ofNat n).toNat : Int)) =
    (if n ≥ (0x8000000000000000 : Nat) then (n : Int) - 2 ^ 64 else (n : Int)) := by
  have ht := ProofUtil.u64_ofNat_toNat_of_lt (by simp [okW] at hw; omega) hn
  have hge : (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) ↔ n ≥ (0x8000000000000000 : Nat) := by
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, ht]; rfl
  rw [ProofUtil.iff_ite_eq hge, ht]

private theorem u64_imm_eq {w n : Nat} (hw : okW w = true) (hn : n < 2 ^ w) (V : Nat → PBV) :
    u64 ((Arg.imm n).val V w) = UInt64.ofNat n := by
  have hw64 : w ≤ 64 := by simp [okW] at hw; omega
  apply UInt64.toNat_inj.mp
  simp only [u64, Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, ProofUtil.u64_ofNat_toNat_of_lt hw64 hn]

private theorem matPairS_ok {V : Nat → PBV} {sv : SV} {vc : Val} {p : Int × Int} {ss ss' : SS}
    (hsv : SVOK V sv vc) (h : (matPairS sv).run ss = .ok (p, ss')) :
    ss' = ss ∧ ∃ w1 w2 a b, vc = .vec #[.int w1 a, .int w2 b] ∧
      ((if a ≥ (0x8000000000000000 : UInt64) then (a.toNat : Int) - 2 ^ 64 else (a.toNat : Int)),
       (if b ≥ (0x8000000000000000 : UInt64) then (b.toNat : Int) - 2 ^ 64 else (b.toNat : Int))) = p := by
  unfold matPairS at h; split at h
  · rename_i w1 a w2 b; dsimp only at h; split at h
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hw1, ha⟩, hw2⟩, hb⟩ := hcond
      obtain ⟨rfl, rfl⟩ := ProofUtil.stateExcept_pure_ok h
      cases vc with
      | vec vcs =>
        rcases vcs with ⟨l⟩
        match l, hsv with
        | [v0, v1], ⟨hv0, hv1, _⟩ =>
          simp only [SVOK] at hv0 hv1
          exact ⟨rfl, w1, w2, UInt64.ofNat a, UInt64.ofNat b,
            by rw [hv0, hv1, u64_imm_eq hw1 ha, u64_imm_eq hw2 hb],
            by rw [s64_ofNat_eq hw1 ha, s64_ofNat_eq hw2 hb]⟩
        | [], h | [_], h | _ :: _ :: _ :: _, h => exact False.elim (by simpa [SVOK, SVsOK] using h)
      | _ => exact hsv.elim
    · exact (ProofUtil.stateExcept_throw_ok h).elim
  · exact (ProofUtil.stateExcept_throw_ok h).elim

private theorem getD_of_toList {α : Type} [Inhabited α] {arr : Array α} {i : Nat} {x : α}
    (h : arr.toList[i]? = some x) : arr.getD i default = x := by
  have hi : i < arr.size := by have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  simp only [Array.getD, hi, ↓reduceDIte]
  rw [List.getElem?_eq_getElem (by simpa using hi), Option.some.injEq] at h; exact h

private theorem matOffsets_transpose_nz {lane esz w wt : Nat} {a : UInt64} {ow1 ow2 : Nat} {oa ob : UInt64}
    {tv : Nat} {restC : Array Val}
    (h0 : restC[0]? = some (.int w a)) (h1 : restC.getD 1 default = .vec #[.int ow1 oa, .int ow2 ob])
    (h2 : restC[2]? = some (.int wt (UInt64.ofNat tv))) (hne : UInt64.ofNat tv ≠ 0) :
    Group.matOffsets lane esz restC =
      .ok (let st := if a ≥ (0x8000000000000000 : UInt64) then (a.toNat : Int) - 2 ^ 64 else (a.toNat : Int)
           let ox := if oa ≥ (0x8000000000000000 : UInt64) then (oa.toNat : Int) - 2 ^ 64 else (oa.toNat : Int)
           let oy := if ob ≥ (0x8000000000000000 : UInt64) then (ob.toNat : Int) - 2 ^ 64 else (ob.toNat : Int)
           let (r, c) := Group.fragCoords lane
           let off := fun k : Nat => (↑(c + k) + oy) * st + (↑r + ox) * 1
           (off 0 * ↑esz, off 1 * ↑esz)) := by
  unfold Group.matOffsets; rw [h0, h1, h2]
  cases huv : UInt64.ofNat tv with
  | ofBitVec bv => rcases bv with ⟨⟨n, hn⟩⟩; cases n with
    | zero => exact absurd huv hne
    | succ _ => dsimp only [bind, Except.bind, pure, Except.pure]; rfl

theorem wp_matOffsetsS (e : SEnv) {lane esz : Nat} {rest : List SV} {restC : Array Val}
    (hrest : SVsOK e.V rest restC.toList) {s : SS} {Q : (Int × Int) → SS → Prop}
    (k : ∀ d0 d1 s', SLe s s' → Group.matOffsets lane esz restC = .ok (d0, d1) → Q (d0, d1) s') :
    Wp (matOffsetsS lane esz rest) s Q := by
  intro ⟨d0, d1⟩ s' h; unfold matOffsetsS at h
  obtain ⟨⟨st, org⟩, s1, hstorg, hret⟩ := ProofUtil.stateExcept_bind_ok h
  obtain ⟨hpair, rfl⟩ := ProofUtil.stateExcept_pure_ok hret; cases hpair
  unfold matStOrgS at hstorg; dsimp only at hstorg; split at hstorg
  · rename_i w ev o wt tv rs3; rcases restC with ⟨vcs⟩
    match vcs, hrest with
    | vc0 :: vc1 :: vc2 :: vcs3, ⟨h0, h1, h2, _⟩ =>
      have hget0 : (⟨vc0 :: vc1 :: vc2 :: vcs3⟩ : Array Val)[0]? = some vc0 := rfl
      have hget1 : (⟨vc0 :: vc1 :: vc2 :: vcs3⟩ : Array Val).getD 1 default = vc1 := getD_of_toList rfl
      have hget2 : (⟨vc0 :: vc1 :: vc2 :: vcs3⟩ : Array Val)[2]? = some vc2 := rfl
      split at hstorg
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hw, hev⟩, hwt⟩, htv⟩ := hcond
        obtain ⟨org0, s1', hp1, htail⟩ := ProofUtil.stateExcept_bind_ok hstorg
        obtain ⟨rfl, ow1, ow2, oa, ob, hvc1, horg⟩ := matPairS_ok h1 hp1
        simp only [SVOK] at h0 h2; split at htail
        · rename_i ht0; have ht0' : tv = 0 := beq_iff_eq.mp ht0; subst ht0'
          obtain ⟨hpr, rfl⟩ := ProofUtil.stateExcept_pure_ok htail; cases hpr
          refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
          unfold Group.matOffsets
          rw [hget0, hget1, hget2, h0, hvc1, h2, u64_imm_eq hw hev, u64_imm_eq hwt htv]
          dsimp only [bind, Except.bind, pure, Except.pure]; rw [← horg, s64_ofNat_eq hw hev]; rfl
        · rename_i htn0; obtain ⟨hpr, rfl⟩ := ProofUtil.stateExcept_pure_ok htail; cases hpr
          refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
          have hne0 : UInt64.ofNat tv ≠ 0 := fun hz => by
            have := congrArg UInt64.toNat hz
            rw [ProofUtil.u64_ofNat_toNat_of_lt (by simp [okW] at hwt; omega) htv] at this
            exact htn0 (beq_iff_eq.mpr this)
          rw [matOffsets_transpose_nz (by rw [hget0, h0, u64_imm_eq hw hev]) (by rw [hget1, hvc1])
            (by rw [hget2, h2, u64_imm_eq hwt htv]) hne0, ← horg, s64_ofNat_eq hw hev]; rfl
      · exact (ProofUtil.stateExcept_throw_ok hstorg).elim
    | [], h | [_], h | [_, _], h => exact False.elim (by simpa [SVsOK] using h)
  · rename_i _ svS svO rs3; rcases restC with ⟨vcs⟩
    match vcs, hrest with
    | vc0 :: vc1 :: vc2 :: vcs3, ⟨h0, h1, h2, _⟩ =>
      cases vc0 with
      | vec elems =>
        have hget0 : (⟨.vec elems :: vc1 :: vc2 :: vcs3⟩ : Array Val)[0]? = some (.vec elems) := rfl
        have hget1 : (⟨.vec elems :: vc1 :: vc2 :: vcs3⟩ : Array Val).getD 1 default = vc1 := getD_of_toList rfl
        have hget2 : (⟨.vec elems :: vc1 :: vc2 :: vcs3⟩ : Array Val).getD 2 default = vc2 := getD_of_toList rfl
        obtain ⟨st0, _, hp1, htail1⟩ := ProofUtil.stateExcept_bind_ok hstorg
        obtain ⟨rfl, sw1, sw2, sa, sb, hvc1, hst⟩ := matPairS_ok h1 hp1
        obtain ⟨org0, _, hp2, htail2⟩ := ProofUtil.stateExcept_bind_ok htail1
        obtain ⟨rfl, ow1, ow2, oa, ob, hvc2, horg⟩ := matPairS_ok h2 hp2
        obtain ⟨hpr, rfl⟩ := ProofUtil.stateExcept_pure_ok htail2; cases hpr
        refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
        unfold Group.matOffsets; rw [hget0, hget1, hget2, hvc1, hvc2]
        dsimp only [bind, Except.bind, pure, Except.pure]; rw [← hst, ← horg]; rfl
      | _ => exact h0.elim
    | [], h | [_], h | [_, _], h => exact False.elim (by simpa [SVsOK] using h)
  · exact (ProofUtil.stateExcept_throw_ok hstorg).elim

theorem wpg_shiftOffS (e : SEnv) (off : Arg) (d : Int) :
    WpG e (shiftOffS off d) fun r => (off.val e.V 64).toInt + d = (r.val e.V 64).toInt := by
  unfold shiftOffS; cases hdi : offImm d with
  | none => exact WpG.unsup
  | some di =>
    simp only [offImm] at hdi; split at hdi
    · rename_i hrange; simp only [Option.some.injEq] at hdi; subst hdi
      refine (wpg_bin e (by decide)).seq fun r =>
        (wpg_noOvf e (fun _ => wpg_sext e) (by decide) (F := (· + ·)) (fun _ _ => rfl) off _ r).seq fun _ =>
        (wpg_oblige e).seq fun _ => WpG.pure fun v3 v2 v1 => ?_
      have hr : r.val e.V 64 = off.val e.V 64 + (Arg.imm (d % (2 ^ 64 : Int)).toNat).val e.V 64 := v1
      have hov := v2.mp v3; rw [hr] at hov
      have hd : (Arg.imm (d % (2 ^ 64 : Int)).toNat).val e.V 64 = BitVec.ofInt 64 d :=
        BitVec.eq_of_toNat_eq (by simp only [Arg.val, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega)
      have htoInt := ptr_add_toInt hd hov; rw [← hr] at htoInt
      have hwrap : Concrete.wrap64 d = d := by unfold Concrete.wrap64; dsimp only; split <;> omega
      rw [hwrap] at htoInt; exact htoInt.symm
    · cases hdi

theorem wp_shiftOffS (e : SEnv) (off : Arg) (d : Int) {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → (off.val e.V 64).toInt + d = (r.val e.V 64).toInt) → Q r s') :
    Wp (shiftOffS off d) s Q :=
  (wpg_shiftOffS e off d).toWp k

private theorem matInitOf_split {name : String} {b : Bool} (h : matInitOf name = some b) :
    ∃ fam r, name.splitOn "." = "air" :: fam :: r ∧ fam.startsWith "simdgroup_matrix_8x8_" = true ∧
      if b then fam = "simdgroup_matrix_8x8_init_filled" ∧ (fam.drop 21).toString = "init_filled"
      else (fam = "simdgroup_matrix_8x8_init_diag" ∧ (fam.drop 21).toString = "init_diag") ∨
           (fam = "simdgroup_matrix_8x8_init_diagonal" ∧ (fam.drop 21).toString = "init_diagonal") := by
  unfold matInitOf at h; split at h
  · rename_i fam r heq; split at h
    · rename_i hsw; dsimp only at h; split at h
      · rename_i hc; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨fam, r, heq, hsw, hc⟩
      · split at h
        · rename_i hc; cases h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨fam, r, heq, hsw, hc⟩
        · cases h
    · cases h
  · cases h

theorem c_matInit_filled {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {n : Nat} {e : Ty} {v : Val} {rest : List Val} {vs : Array Val} {pm : Concrete.Priv}
    (hname : matInitOf name = some true) (hrty : L.resolve rty = .vec n e)
    (hvs : vs.toList = v :: rest) (hm : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm = .ok (some (.vec (Array.replicate n v)), pm) := by
  obtain ⟨_, r, heq, hsw, rfl, hop⟩ := matInitOf_split hname
  have hget0 : vs[0]? = some v := by rw [← Array.getElem?_toList, hvs]; rfl
  simp only [Concrete.ops, hm, bind, Except.bind, AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte,
    hop, Concrete.matrix, hrty, hget0, pure, Except.pure]; rfl

theorem c_matInit_diag {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {n : Nat} {e : Ty} {k : FKind} {v : Val} {rest : List Val} {vs : Array Val} {pm : Concrete.Priv}
    (hname : matInitOf name = some false) (hrty : L.resolve rty = .vec n e) (he : L.resolve e = .float k)
    (hvs : vs.toList = v :: rest) (hm : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm =
      .ok (some (.vec (#[if (Group.fragCoords (ctx.tidx % ctx.simdWidth)).1 == (Group.fragCoords (ctx.tidx % ctx.simdWidth)).2 then v else .flt k 0,
          if (Group.fragCoords (ctx.tidx % ctx.simdWidth)).1 == (Group.fragCoords (ctx.tidx % ctx.simdWidth)).2 + 1 then v else .flt k 0] ++
        Array.replicate (n - 2) (.flt k 0))), pm) := by
  obtain ⟨_, r, heq, hsw, hcond⟩ := matInitOf_split hname
  have hget0 : vs[0]? = some v := by rw [← Array.getElem?_toList, hvs]; rfl
  rcases hcond with ⟨rfl, hop⟩ | ⟨rfl, hop⟩ <;>
    (simp only [Concrete.ops, hm, bind, Except.bind, AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte,
      hop, Concrete.matrix, hrty, he, hget0, pure, Except.pure]; rfl)

end Sim

end AIRLean.Prove
