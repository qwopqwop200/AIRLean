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

theorem wp_matOffsetsS (e : SEnv) {lane esz : Nat} {rest : List SV} {restC : Array Val}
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

theorem wp_shiftOffS (e : SEnv) (off : Arg) (d : Int) {s : SS} {Q : Arg → SS → Prop}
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

theorem c_matInit_filled {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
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

theorem c_matInit_diag {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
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

end Sim

end AIRLean.Prove
