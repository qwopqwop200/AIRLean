import AIRLean.Prove.SimdSemBase

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Group

/-! ## `simdgroup_matrix_8x8_multiply_accumulate` (`symMmaAll`) -/

private theorem nat_fold_eq_foldl {α : Type} (n : Nat) (f : Nat → α → α) (x0 : α) :
    Nat.fold n (fun k _ acc => f k acc) x0 = (List.range n).foldl (fun acc k => f k acc) x0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.fold_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem fragAt_lt_63 : ∀ l < SIMD, fragAt l + 1 < 64 := by
  intro l hl; unfold fragAt fragCoords; dsimp only
  have h1 : (l / 4 &&& 4) ≤ 4 := Nat.and_le_right
  have h2 : (l / 4 &&& 2) ≤ 2 := Nat.and_le_right
  omega

private theorem svsOK_replicate_unset (V : Nat → PBV) :
    ∀ (k : Nat) (vs : List Val), vs.length = k → SVsOK V (List.replicate k SV.unset) vs
  | 0, [], _ => trivial
  | k + 1, _ :: vs, h => ⟨trivial, svsOK_replicate_unset V k vs (by simp at h; omega)⟩
  | 0, _ :: _, h | k + 1, [], h => by simp at h

private theorem symMmaFma_ok {ak : FKind} (hak : ak = .float ∨ ak = .half) (ftz : Bool)
    {a b c r : Arg} {ss ss' : SS} (h : (symMmaFma ak ftz a b c).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      let fz := ftz && ak == .float
      Int.u64 (r.val e.V ak.bits) =
        if ak == .float then fmaF32 fz (Int.u64 (a.val e.V ak.bits)) (Int.u64 (b.val e.V ak.bits)) (Int.u64 (c.val e.V ak.bits))
        else (Float.fma ak fz (Int.u64 (a.val e.V ak.bits)) (Int.u64 (b.val e.V ak.bits)) (Int.u64 (c.val e.V ak.bits))).bits := by
  unfold symMmaFma at h
  rcases hak with rfl | rfl
  · simp only [beq_self_eq_true, Bool.and_true, ↓reduceIte] at h ⊢
    exact sm_opq_u64_ok (o := .mmaFma32 ftz) (by simp [Opq.width]) (by simp [Opq.argWidth]) (by simp [Opq.argWidth]) (by simp [Opq.argWidth]) h
  · simp only [show (FKind.half == .float) = false from rfl, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at h ⊢
    exact sm_opq_u64_ok (o := .fma .half ftz) (by simp [Opq.width, FKind.bits]) (by simp [Opq.argWidth, FKind.bits]) (by simp [Opq.argWidth, FKind.bits]) (by simp [Opq.argWidth, FKind.bits]) h

private theorem symMmaElem_ok {rk ak : FKind} {sv : SV} {r : Arg} {ss ss' : SS}
    (h : (symMmaElem rk ak sv).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' → ∀ vc, SVOK e.V sv vc →
      ∃ k x, vc = .flt k x ∧
        (if k == ak then (pure x : R UInt64)
         else if ak == .float && (k == .half || k == .bfloat) then
           pure (Float.cvtR k .float (Float.roundE .float) x)
         else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")) =
          .ok (Int.u64 (r.val e.V ak.bits)) := by
  unfold symMmaElem at h
  cases sv with
  | flt k a =>
    dsimp only at h
    by_cases hka : (k == ak) = true
    · simp only [hka, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h; obtain rfl := beq_iff_eq.mp hka
      exact ⟨SLe.refl _, fun e _ vc hvc => ⟨k, Int.u64 (r.val e.V k.bits), hvc, by simp [pure, Except.pure]⟩⟩
    · simp only [hka, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpr : (ak == .float && (k == .half || k == .bfloat)) = true
      · simp only [hpr, ↓reduceIte] at h
        obtain rfl : ak = .float := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hpr).1
        have hk64 := fkind_bits_le k
        obtain ⟨hle, hval⟩ := sm_opq_u64_ok (o := .mmaCvtF32 k) (by simp [Opq.width]) hk64 hk64 hk64 h
        refine ⟨hle, fun e hg vc hvc => ⟨k, Int.u64 (a.val e.V k.bits), hvc, ?_⟩⟩
        simp only [hka, Bool.false_eq_true, ↓reduceIte, hpr, pure, Except.pure, FKind.bits]
        exact congrArg Except.ok (hval e hg).symm
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h; exact (sm_unsup_ok h).elim
  | _ => exact (sm_unsup_ok h).elim

private theorem actOK_any_isNone {V : Nat → PBV} {act : Array (Option (Array SV))}
    {actC : Array (Option (Array Val))} (ha : ActOK V act actC)
    (hnone : act.any Option.isNone = false) :
    actC.any Option.isNone = false := by
  obtain ⟨hsz1, hsz2, hlanes⟩ := ha
  rw [Array.any_eq_false] at hnone ⊢
  intro i hi
  have h1 := hnone i (by omega); have hl := hlanes i (by omega)
  rw [getElem!_pos act i (by omega), getElem!_pos actC i hi] at hl
  cases hact : act[i]'(by omega) with
  | none => simp [hact] at h1
  | some _ => cases hactC : actC[i] with | none => simp [hact, hactC] at hl | some _ => simp

private def symMmaLaneStep (rk ak : FKind) (act : Array (Option (Array SV))) (l : Nat)
    (st : Array (Array Arg) × Nat) (i : Nat) : SM (Array (Array Arg) × Nat) := do
  let .vec es ← symArgMsg act l i "simdgroup_matrix multiply_accumulate operands"
    | unsup "simdgroup_matrix operand"
  let n := if i == 2 then es.length else st.2
  let m ← ([0, 1] : List Nat).foldlM (m := SM) (fun m e => do
    match es[e]? with
    | some sv =>
      let x ← symMmaElem rk ak sv
      pure (m.modify i (·.set! (fragAt l + e) x))
    | none => unsup "simdgroup_matrix operand element") st.1
  pure (m, n)

private def mmaLaneStepC (rk ak : FKind) (actC : Array (Option (Array Val))) (l : Nat)
    (st : Array (Array UInt64) × Bool × Bool × Nat) (i : Nat) :
    R (Array (Array UInt64) × Bool × Bool × Nat) := do
  let .vec es ← mmaOpndC actC l i | throw (.unsupported "simdgroup_matrix operand")
  let n := if i == 2 then es.size else st.2.2.2
  let (m, poison, undef) ← ([0, 1] : List Nat).foldlM (fun (m, poison, undef) e =>
    mmaStepE rk ak (fragAt l) i m poison undef es e) (st.1, st.2.1, st.2.2.1)
  pure (m, poison, undef, n)

private theorem mmaAll_eq_foldlM (rk : FKind) (ftz : Bool) (actC : Array (Option (Array Val)))
    (hnone : actC.any Option.isNone = false) :
    let ak : FKind := if rk == .half then .half else .float
    let fz := ftz && ak == .float
    let initM : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
    mmaAll rk ftz actC = (do
      let (m, poison, undef, n) ← (List.range SIMD).foldlM (fun st l =>
        ([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) st) (initM, false, false, 2)
      let d := mma8 ak fz m[0]! m[1]! m[2]!
      let fin := fun (x : UInt64) =>
        if poison then Val.poison (.float rk)
        else if rk == .bfloat then Val.flt rk (Float.cvtR .float .bfloat Float.roundBf x)
        else Val.flt rk x
      let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
      pure ((Array.range SIMD).map fun l =>
        let p0 := fragAt l
        ({ val := .vec ((tail.set! 0 (fin d[p0]!)).set! 1 (fin d[p0 + 1]!)), approx := undef } : Out))) := by
  intro ak fz initM
  unfold mmaAll
  simp only [hnone, Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [forIn_range_except_eq (f := fun l st => ([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) st)]
  intro l st
  rw [show ([0, 1, 2] : List Nat) = List.range 3 from rfl]
  rw [forIn_range_except_eq (f := fun i st => mmaLaneStepC rk ak actC l st i)]
  intro i ⟨m, poison, undef, n⟩
  simp only [mmaLaneStepC, mmaOpndC, cArgMsg, bind_assoc, pure_bind]
  cases actC[l]? with
  | none => rfl
  | some oa => cases oa with
    | none => rfl
    | some a =>
      dsimp only
      cases a[i]? with
      | none => rfl
      | some v => cases v with
        | vec es =>
          have hstep :
              forIn (m := R) [0:2] (m, poison, undef) (fun e x =>
                match es[e]? with
                | some (Val.flt k x_1) =>
                  if (k == ak) = true then pure (.yield (x.1.modify i (·.set! (fragAt l + e) x_1), x.2.1, x.2.2))
                  else if (ak == .float && (k == .half || k == .bfloat)) = true then
                    pure (.yield (x.1.modify i (·.set! (fragAt l + e)
                      (Float.cvtR k .float (Float.roundE .float) x_1)), x.2.1, x.2.2))
                  else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")
                | some (Val.poison _) => pure (.yield (x.1.modify i (·.set! (fragAt l + e) 0), true, x.2.2))
                | some (Val.undef _) => pure (.yield (x.1.modify i (·.set! (fragAt l + e) 0), x.2.1, true))
                | _ => throw (.unsupported "simdgroup_matrix operand element")) =
              ([0, 1] : List Nat).foldlM (fun x e => mmaStepE rk ak (fragAt l) i x.1 x.2.1 x.2.2 es e)
                (m, poison, undef) := by
            rw [show ([0, 1] : List Nat) = List.range 2 from rfl]
            apply forIn_range_except_eq; intro e ⟨m1, p1, u1⟩
            simp only [mmaStepE, pure_bind]
            cases es[e]? with
            | none => rfl
            | some v => cases v with
              | flt k x =>
                by_cases hka : (k == ak) = true <;> simp only [hka, Bool.false_eq_true, ↓reduceIte]
                · rfl
                · by_cases hkb : (ak == .float && (k == .half || k == .bfloat)) = true <;>
                    simp only [hkb, Bool.false_eq_true, ↓reduceIte] <;> rfl
              | _ => rfl
          simp only [bind_assoc, pure_bind]
          by_cases hi2 : (i == 2) = true <;> simp only [hi2, Bool.false_eq_true, ↓reduceIte] <;>
            exact congrArg (fun x => x >>= _) hstep
        | _ => rfl

private abbrev MmaShape (m : Array (Array Arg)) : Prop :=
  m.size = 3 ∧ ∀ k < 3, m[k]!.size = 64

private theorem mmaModSz {arr : Array (Array Arg)} (idx p : Nat) (x : Arg) (hSh : MmaShape arr) :
    MmaShape (arr.modify idx (·.set! p x)) := by
  refine ⟨by simp [hSh.1], fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simp [hSh.1]; omega), Array.getElem_modify]
  split <;> simpa [Array.size_set!, getElem!_pos arr k (by omega)] using hSh.2 k hk

private theorem mmaMOK_modify {ak : FKind} {V : Nat → PBV} {mS : Array (Array Arg)}
    {mC : Array (Array UInt64)} {i p : Nat} (xp : Arg) (hp : p < 64)
    (hM : MmaMOK ak V mS mC) :
    MmaMOK ak V (mS.modify i (·.set! p xp))
      (mC.modify i (·.set! p (Int.u64 (xp.val V ak.bits)))) := by
  obtain ⟨hMS, hMC, hMe⟩ := hM
  refine ⟨by simp [hMS], by simp [hMC], fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simp [hMS]; omega), Array.getElem_modify,
    getElem!_pos _ k (by simp [hMC]; omega), Array.getElem_modify]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]
    obtain ⟨h64S, h64C, hval⟩ := hMe i hk
    have hS : (mS[i]'(by omega)).size = 64 := by simpa [getElem!_pos mS i (by omega)] using h64S
    have hC : (mC[i]'(by omega)).size = 64 := by simpa [getElem!_pos mC i (by omega)] using h64C
    refine ⟨by simp [hS], by simp [hC], fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp; rw [ProofUtil.array_getElem!_set!_self (by omega), ProofUtil.array_getElem!_set!_self (by omega)]
    · rw [ProofUtil.array_getElem!_set!_ne _ hqp, ProofUtil.array_getElem!_set!_ne _ hqp]
      simpa [getElem!_pos mS i (by omega), getElem!_pos mC i (by omega)] using hval q hq
  · simp only [hik, ↓reduceIte]
    simpa [getElem!_pos mS k (by omega), getElem!_pos mC k (by omega)] using hMe k hk

private theorem mmaStepE_ok {rk ak : FKind} {p0 i ei : Nat} {mC : Array (Array UInt64)}
    {esC : Array Val} {k : FKind} {xc out : UInt64}
    (hei : ei < esC.size) (hes : esC[ei] = .flt k xc)
    (hr : (if k == ak then pure xc
      else if ak == .float && (k == .half || k == .bfloat) then
        pure (Float.cvtR k .float (Float.roundE .float) xc)
      else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}") : R UInt64) = .ok out) :
    mmaStepE rk ak p0 i mC false false esC ei = .ok (mC.modify i (·.set! (p0 + ei) out), false, false) := by
  unfold mmaStepE; rw [Array.getElem?_eq_getElem hei, hes]; dsimp only
  by_cases hka : (k == ak) = true <;> simp only [hka, Bool.false_eq_true, ↓reduceIte] at hr ⊢
  · cases hr; rfl
  · by_cases hkb : (ak == .float && (k == .half || k == .bfloat)) = true <;>
      simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · cases hr; rfl
    · cases hr

private theorem symMmaElemLoop_ok {rk ak : FKind} {p0 i : Nat} (hp0 : p0 + 1 < 64) {es : List SV}
    {m0 m1 : Array (Array Arg)} {s0 s1 : SS} (hSh0 : MmaShape m0)
    (hmE : (([0, 1] : List Nat).foldlM (m := SM) (fun m ei =>
      match es[ei]? with
      | some sv => do let x ← symMmaElem rk ak sv; pure (m.modify i (·.set! (p0 + ei) x))
      | none => unsup "simdgroup_matrix operand element") m0).run s0 = .ok (m1, s1)) :
    SLe s0 s1 ∧ MmaShape m1 ∧
    ∀ e esC, Good e s1 → SVsOK e.V es esC.toList →
      ∀ mC0, MmaMOK ak e.V m0 mC0 →
      ∃ mC1, (([0, 1] : List Nat).foldlM (fun (mC, poison, undef) ei =>
        mmaStepE rk ak p0 i mC poison undef esC ei) (mC0, false, false)) = .ok (mC1, false, false) ∧
        MmaMOK ak e.V m1 mC1 := by
  have hsim := sm_foldlM_sim_R ([0, 1] : List Nat)
    (Valid := fun e (esC : Array Val) => SVsOK e.V es esC.toList)
    (Shape := MmaShape)
    (fC := fun esC (st : Array (Array UInt64) × Bool × Bool) ei => mmaStepE rk ak p0 i st.1 st.2.1 st.2.2 esC ei)
    (Rel := fun _ e _ mS stC => stC.2.1 = false ∧ stC.2.2 = false ∧ MmaMOK ak e.V mS stC.1)
    hSh0 hmE fun done ei _ m s m' s' hdone hSh hst => by
      have hei_le : ei ≤ 1 := by
        have hmem : ei ∈ ([0, 1] : List Nat) := hdone ▸ List.mem_append_right _ (.head _); simp at hmem; omega
      cases hes : es[ei]? with
      | none => rw [hes] at hst; exact (sm_unsup_ok hst).elim
      | some sv =>
        rw [hes] at hst
        obtain ⟨x, _, hx, hp⟩ := sm_bind_ok hst; obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
        obtain ⟨hle, vx⟩ := symMmaElem_ok hx
        refine ⟨hle, mmaModSz i (p0 + ei) x hSh, fun e esC hge hesOK ⟨mC_p, p, u⟩ ⟨hp0', hu0', hM_p⟩ => ?_⟩
        subst hp0' hu0'
        have hesLen : es.length = esC.size := by simpa using SVsOK.length hesOK
        have hei_lt : ei < es.length := by
          cases Nat.lt_or_ge ei es.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hes
        have hsv : SVOK e.V sv (esC[ei]'(by omega)) := by
          have h1 := SVsOK.getElem hesOK ei hei_lt (by simpa [hesLen] using hei_lt)
          have he' : es[ei] = sv := by simpa [List.getElem?_eq_getElem hei_lt] using hes
          simpa [he'] using h1
        obtain ⟨k, xc, hxc, hr⟩ := vx e hge (esC[ei]'(by omega)) hsv
        exact ⟨(_, false, false), mmaStepE_ok (by omega) hxc hr, rfl, rfl, mmaMOK_modify x (by omega) hM_p⟩
  refine ⟨hsim.1, hsim.2.1, fun e esC hge hesOK mC0 hm0 => ?_⟩
  obtain ⟨⟨mC1, p, u⟩, hrun, hp, hu, hM1⟩ := hsim.2.2 e esC hge hesOK (mC0, false, false) ⟨rfl, rfl, hm0⟩
  subst hp hu; exact ⟨mC1, hrun, hM1⟩

private theorem symMmaGatherLane_ok {rk ak : FKind} {act : Array (Option (Array SV))}
    {l : Nat} (hl_lt : l < SIMD) {st st1 : Array (Array Arg) × Nat} {s s1 : SS}
    (hSh0 : MmaShape st.1)
    (hst : (([0, 1, 2] : List Nat).foldlM (symMmaLaneStep rk ak act l) st).run s = .ok (st1, s1)) :
    SLe s s1 ∧ MmaShape st1.1 ∧
    ∀ e actC, Good e s1 → ActOK e.V act actC →
      ∀ mC0, MmaMOK ak e.V st.1 mC0 →
      ∃ mC1, (([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) (mC0, false, false, st.2)) =
          .ok (mC1, false, false, st1.2) ∧
        MmaMOK ak e.V st1.1 mC1 := by
  have hp0 : fragAt l + 1 < 64 := fragAt_lt_63 l hl_lt
  have hsim := sm_foldlM_sim_R ([0, 1, 2] : List Nat)
    (Valid := fun e (actC : Array (Option (Array Val))) => ActOK e.V act actC)
    (Shape := fun p : Array (Array Arg) × Nat => MmaShape p.1)
    (fC := fun actC stC i => mmaLaneStepC rk ak actC l stC i)
    (Rel := fun _ e _ stS stC => stC.2.1 = false ∧ stC.2.2.1 = false ∧ stC.2.2.2 = stS.2 ∧ MmaMOK ak e.V stS.1 stC.1)
    hSh0 hst fun _ i _ stI sI stI1 sI1 _ hShI hstI => by
      unfold symMmaLaneStep at hstI
      obtain ⟨v, sIa, hArg, hstI1⟩ := sm_bind_ok hstI
      have hsIa := argMsg_pure_state hArg; subst sIa
      cases v with
      | vec es =>
        dsimp only at hstI1
        obtain ⟨mI1, _, hmE, hpE⟩ := sm_bind_ok hstI1; obtain ⟨rfl, rfl⟩ := sm_pure_ok hpE
        obtain ⟨hleE, hShE, hsemE⟩ := symMmaElemLoop_ok hp0 hShI hmE
        refine ⟨hleE, hShE, fun e actC hge ha ⟨mC_p, p, u, nC⟩ ⟨hp', hu', hn', hMp⟩ => ?_⟩
        subst hp' hu' hn'
        obtain ⟨-, -, -, vc, hopnd, hsv⟩ := sm_argMsg_ok ha hArg
        cases vc with
        | vec esC =>
          have hesLen : es.length = esC.size := by simpa using SVsOK.length hsv
          obtain ⟨mC1, hrunE, hM1⟩ := hsemE e esC hge hsv mC_p hMp
          refine ⟨(mC1, false, false, if i == 2 then es.length else stI.2), ?_, rfl, rfl, rfl, hM1⟩
          simp only [mmaLaneStepC, mmaOpndC, hopnd, r_bind_ok, hrunE, hesLen]; rfl
        | _ => exact hsv.elim
      | _ => exact (sm_unsup_ok hstI1).elim
  refine ⟨hsim.1, hsim.2.1, fun e actC hge ha mC0 hm0 => ?_⟩
  obtain ⟨⟨mC1, p, u, nC⟩, hrun, hp, hu, hn, hM1⟩ := hsim.2.2 e actC hge ha (mC0, false, false, st.2) ⟨rfl, rfl, rfl, hm0⟩
  subst hp hu hn; exact ⟨mC1, hrun, hM1⟩

private theorem symMmaGather_ok {rk ak : FKind} {act : Array (Option (Array SV))}
    {m : Array (Array Arg)} {n : Nat} {ss s1 : SS}
    (hm : ((List.range SIMD).foldlM (m := SM) (fun st l =>
      ([0, 1, 2] : List Nat).foldlM (symMmaLaneStep rk ak act l) st)
      (#[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)], 2)).run ss = .ok ((m, n), s1)) :
    SLe ss s1 ∧ MmaShape m ∧
    ∀ e actC, Good e s1 → ActOK e.V act actC →
      let initMC : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
      ∃ mC, ((List.range SIMD).foldlM (fun st l =>
        ([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) st) (initMC, false, false, 2)) =
          .ok (mC, false, false, n) ∧
        MmaMOK ak e.V m mC := by
  have hinitSh : MmaShape #[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)] :=
    ⟨rfl, fun i hi => by match i with | 0 | 1 | 2 => simp | _ + 3 => omega⟩
  have hsim := sm_foldlM_sim_R (List.range SIMD)
    (Valid := fun e (actC : Array (Option (Array Val))) => ActOK e.V act actC)
    (Shape := fun p : Array (Array Arg) × Nat => MmaShape p.1)
    (fC := fun actC stC l => ([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) stC)
    (Rel := fun _ e _ stS stC => stC.2.1 = false ∧ stC.2.2.1 = false ∧ stC.2.2.2 = stS.2 ∧ MmaMOK ak e.V stS.1 stC.1)
    hinitSh hm fun done l _ st s st1 s1 hdone hSh hst => by
      have hl_lt : l < SIMD := by
        have hlen := congrArg List.length hdone; simp at hlen; have := range_elem hdone; omega
      obtain ⟨hleI, hShI, hsemI⟩ := symMmaGatherLane_ok hl_lt hSh hst
      refine ⟨hleI, hShI, fun e actC hge ha ⟨mC0, p, u, nC⟩ ⟨hp, hu, hn, hM0⟩ => ?_⟩
      subst hp hu hn
      obtain ⟨mC1, hrun1, hM1⟩ := hsemI e actC hge ha mC0 hM0
      exact ⟨(mC1, false, false, st1.2), hrun1, rfl, rfl, rfl, hM1⟩
  refine ⟨hsim.1, hsim.2.1, fun e actC hge ha => ?_⟩
  let initMC : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
  have hinitM : MmaMOK ak e.V #[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)] initMC :=
    ⟨rfl, rfl, fun i hi => by
      match i with
      | 0 | 1 | 2 =>
        refine ⟨by simp, by simp [initMC], fun p hp => ?_⟩
        show Int.u64 ((Array.replicate 64 (Arg.imm 0))[p]!.val e.V ak.bits) = (Array.replicate 64 (0 : UInt64))[p]!
        rw [getElem!_pos (Array.replicate 64 (Arg.imm 0)) p (by simp; omega),
          getElem!_pos (Array.replicate 64 (0 : UInt64)) p (by simp; omega)]
        simp [Int.u64, Arg.val]
      | _ + 3 => omega⟩
  obtain ⟨⟨mC, p, u, nC⟩, hrun, hp, hu, hn, hMC⟩ := hsim.2.2 e actC hge ha (initMC, false, false, 2) ⟨rfl, rfl, rfl, hinitM⟩
  subst hp hu hn; exact ⟨mC, hrun, hMC⟩

private theorem symMmaFmaLoop_ok {ak : FKind} (hak : ak = .float ∨ ak = .half) (ftz : Bool)
    {m : Array (Array Arg)} {d : List Arg} {s1 s2 : SS}
    (hd : ((List.range 64).mapM fun ij =>
      (List.range 8).foldlM (fun acc k =>
        symMmaFma ak ftz m[0]![ij / 8 * 8 + k]! m[1]![k * 8 + ij % 8]! acc) m[2]![ij]!).run s1 = .ok (d, s2)) :
    let fz := ftz && ak == .float
    SLe s1 s2 ∧ d.length = 64 ∧
    ∀ ij (h1 : ij < d.length) (_ : ij < 64), ∀ e, Good e s2 → ∀ mC, MmaMOK ak e.V m mC →
      Int.u64 (d[ij].val e.V ak.bits) = (mma8 ak fz mC[0]! mC[1]! mC[2]!)[ij]! := by
  intro fz
  have hd_ok := sm_mapM_ok hd
    (fun ij r s => ∀ e, Good e s → ∀ mC, MmaMOK ak e.V m mC →
      Int.u64 (r.val e.V ak.bits) =
        (if ak == .float then Nat.fold 8 (fun k _ acc => fmaF32 fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc) mC[2]![ij]!
         else Nat.fold 8 (fun k _ acc => (Float.fma ak fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc).bits) mC[2]![ij]!))
    (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
    (fun ij hij s0 r s1 _ hr => by
      have hij64 : ij < 64 := List.mem_range.mp hij
      have hsim := sm_foldlM_sim_pure (List.range 8)
        (Valid := fun e (mC : Array (Array UInt64)) => MmaMOK ak e.V m mC)
        (Shape := fun _ => True)
        (fC := fun mC acc k =>
          if ak == .float then fmaF32 fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc
          else (Float.fma ak fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc).bits)
        (Rel := fun _ e _ accS accC => Int.u64 (accS.val e.V ak.bits) = accC)
        trivial hr fun done k _ acc s acc1 s1 hdone _ hst => by
          have hk8 : k < 8 := by
            have hlen := congrArg List.length hdone; simp at hlen; have := range_elem hdone; omega
          obtain ⟨hle, hfma⟩ := symMmaFma_ok hak ftz hst
          refine ⟨hle, trivial, fun e mC hge hM accC hacc => ?_⟩
          rw [hfma e hge, hacc, (hM.2.2 0 (by omega)).2.2 (ij / 8 * 8 + k) (by omega),
            (hM.2.2 1 (by omega)).2.2 (k * 8 + ij % 8) (by omega)]
      refine ⟨hsim.1, fun e hge mC hM => ?_⟩
      have hv := hsim.2.2 e mC hge hM mC[2]![ij]! ((hM.2.2 2 (by omega)).2.2 ij hij64)
      rw [hv]; rcases hak with rfl | rfl <;>
        simp only [beq_self_eq_true, show (FKind.half == .float) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, nat_fold_eq_foldl])
  obtain ⟨hle2, hdLen, hdVal⟩ := hd_ok
  simp only [List.length_range] at hdLen
  refine ⟨hle2, hdLen, fun ij h1 h2 e hge mC hM => ?_⟩
  have hdv := hdVal ij h1 (by simpa using h2) e hge mC hM
  simp only [List.getElem_range] at hdv; rw [hdv]; symm; unfold mma8
  rw [getElem!_pos _ ij (by simp; omega), Array.getElem_map, Array.getElem_range]

private theorem symMmaRound_ok {rk : FKind} (hdb : (rk == .double) = false) {ftz : Bool}
    {m : Array (Array Arg)} {d d' : List Arg} {s2 ss' : SS} (hdLen : d.length = 64)
    (hdVal : ∀ ij (h1 : ij < d.length) (_ : ij < 64), ∀ e, Good e s2 → ∀ mC,
      MmaMOK (if rk == .half then FKind.half else FKind.float) e.V m mC →
      Int.u64 (d[ij].val e.V (if rk == .half then FKind.half else FKind.float).bits) =
        (mma8 (if rk == .half then FKind.half else FKind.float)
          (ftz && (if rk == .half then FKind.half else FKind.float) == FKind.float) mC[0]! mC[1]! mC[2]!)[ij]!)
    (hd' : (if rk == .bfloat then d.mapM (fun x => opq .mmaCvtBf x) else pure d).run s2 = .ok (d', ss')) :
    let ak := if rk == .half then .half else .float
    let fz := ftz && ak == .float
    SLe s2 ss' ∧ d'.length = 64 ∧
    ∀ ij (h1 : ij < d'.length) (_ : ij < 64), ∀ e, Good e ss' → ∀ mC, MmaMOK ak e.V m mC →
      SVOK e.V (.flt rk d'[ij])
        (if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf (mma8 ak fz mC[0]! mC[1]! mC[2]!)[ij]!)
         else .flt rk (mma8 ak fz mC[0]! mC[1]! mC[2]!)[ij]!) := by
  intro ak fz
  by_cases hbf : (rk == .bfloat) = true
  · simp only [hbf, ↓reduceIte] at hd' ⊢; obtain rfl : rk = .bfloat := beq_iff_eq.mp hbf
    obtain ⟨hle3, hlen3, hval3⟩ := sm_mapM_ok hd'
      (fun x r s => ∀ e, Good e s →
        Int.u64 (r.val e.V 16) = Float.cvtR .float .bfloat Float.roundBf (Int.u64 (x.val e.V 32)))
      (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
      (fun _ _ _ _ _ _ hr => sm_opq_u64_ok (o := .mmaCvtBf) (by decide) (by decide) (by decide) (by decide) hr)
    refine ⟨hle3, by omega, fun ij h1 h2 e hge mC hM => ?_⟩
    have hv3 := hval3 ij h1 (by omega) e hge
    have hdv := hdVal ij (by omega) h2 e (hge.mono hle3) mC hM
    simp only [SVOK, FKind.bits]; rw [← hdv]; exact congrArg (Val.flt .bfloat) hv3.symm
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hd' ⊢; obtain ⟨rfl, rfl⟩ := sm_pure_ok hd'
    have hrk_ak : rk = ak := by cases rk <;> first | rfl | exact (hbf rfl).elim | cases hdb
    refine ⟨SLe.refl _, hdLen, fun ij h1 h2 e hge mC hM => ?_⟩
    have hdv := hdVal ij h1 h2 e hge mC hM
    simp only [SVOK]; rw [← hdv]; dsimp only [ak] at hrk_ak; rw [← hrk_ak]

private theorem symMmaVecList_eq (rk : FKind) (n : Nat) (v0 v1 : Val) :
    let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
    ((tail.set! 0 v0).set! 1 v1).toList =
      v0 :: v1 :: List.replicate (max n 2 - 2) (.undef (.float rk)) := by
  intro tail
  have hge2 : 2 ≤ max n 2 := Nat.le_max_right n 2
  have hsz_t : tail.size = max n 2 := by simp [tail]
  apply List.ext_getElem (by simp [hsz_t]; omega)
  intro idx h1 _
  simp only [Array.getElem_toList, Array.set!]
  match idx with
  | 0 => rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega), Array.getElem_setIfInBounds (by simp [hsz_t]; omega)]; simp
  | 1 => rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega)]; simp
  | idx + 2 =>
    have hi_lt : idx + 2 < tail.size := by simp [hsz_t] at h1; omega
    rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega), Array.getElem_setIfInBounds hi_lt]; simp [tail]

/-- Soundness of `symMmaAll` against `Combine.mmaAll`. -/
theorem symMmaAll_ok {rk : FKind} {ftz : Bool} {act : Array (Option (Array SV))}
    {outs : Array SV} {ss ss' : SS} (h : (symMmaAll rk ftz act).run ss = .ok (outs, ss')) :
    SLe ss ss' ∧ outs.size = SIMD ∧
    ∀ e, Good e ss' → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∃ outsC : Array Out, mmaAll rk ftz actC = .ok outsC ∧ outsC.size = SIMD ∧
        ∀ l < SIMD, (act[l]!).isSome = true →
          outsC[l]!.inactive = false ∧ outsC[l]!.approx = false ∧
            SVOK e.V outs[l]! outsC[l]!.val := by
  unfold symMmaAll at h
  obtain ⟨_, h⟩ := sm_ite_unsup_ok h
  obtain ⟨hdb', h⟩ := sm_ite_unsup_left_ok h
  obtain ⟨hnone', h⟩ := sm_ite_unsup_left_ok h
  have hdb : (rk == .double) = false := Bool.eq_false_iff.mpr hdb'
  have hnone : act.any Option.isNone = false := Bool.eq_false_iff.mpr hnone'
  let ak : FKind := if rk == .half then .half else .float
  let fz := ftz && ak == .float
  have hak : ak = .float ∨ ak = .half := by
    dsimp only [ak]
    split
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨⟨m, n⟩, s1, hm, h1⟩ := sm_bind_ok h
  obtain ⟨d, s2, hd, h2⟩ := sm_bind_ok h1
  obtain ⟨d', s3, hd', h3⟩ : ∃ d' s3,
      (if rk == .bfloat then d.mapM (fun x => opq .mmaCvtBf x) else pure d).run s2 = .ok (d', s3) ∧
      (pure ((Array.range SIMD).map fun l =>
        let p0 := fragAt l
        SV.vec (.flt rk d'.toArray[p0]! :: .flt rk d'.toArray[p0 + 1]! :: List.replicate (max n 2 - 2) .unset)) : SM (Array SV)).run s3 = .ok (outs, ss') := by
    by_cases hbf : (rk == .bfloat) = true <;> simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> exact sm_bind_ok h2
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h3
  obtain ⟨hle1, _, hgather⟩ := symMmaGather_ok hm
  obtain ⟨hle2, hdLen, hdVal⟩ := symMmaFmaLoop_ok hak ftz hd
  obtain ⟨hle3, hd'Len, hd'Val⟩ := symMmaRound_ok hdb hdLen hdVal hd'
  refine ⟨hle1.trans (hle2.trans hle3), by simp, fun e hge actC ha => ?_⟩
  obtain ⟨mC, hgatherC, hMC⟩ := hgather e actC (hge.mono (hle2.trans hle3)) ha
  let dC := mma8 ak fz mC[0]! mC[1]! mC[2]!
  let fin (x : UInt64) : Val :=
    if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf x) else .flt rk x
  let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
  let outsC : Array Out := (Array.range SIMD).map fun l =>
    let p0 := fragAt l
    { val := .vec ((tail.set! 0 (fin dC[p0]!)).set! 1 (fin dC[p0 + 1]!)), approx := false }
  refine ⟨outsC, ?_, by simp [outsC], fun l hl _ => ?_⟩
  · rw [mmaAll_eq_foldlM rk ftz actC (actOK_any_isNone ha hnone)]; dsimp only; rw [hgatherC]; rfl
  · have hp0 : fragAt l + 1 < 64 := fragAt_lt_63 l hl
    rw [getElem!_pos outsC l (by simp [outsC]; omega), getElem!_pos _ l (by simp; omega)]
    simp only [outsC, Array.getElem_map, Array.getElem_range]
    refine ⟨trivial, trivial, ?_⟩
    simp only [SVOK]
    have hv0 : SVOK e.V (.flt rk d'.toArray[fragAt l]!) (fin dC[fragAt l]!) := by
      rw [getElem!_pos d'.toArray (fragAt l) (by simp [hd'Len]; omega), List.getElem_toArray]
      exact hd'Val (fragAt l) (by omega) (by omega) e hge mC hMC
    have hv1 : SVOK e.V (.flt rk d'.toArray[fragAt l + 1]!) (fin dC[fragAt l + 1]!) := by
      rw [getElem!_pos d'.toArray (fragAt l + 1) (by simp [hd'Len]; omega), List.getElem_toArray]
      exact hd'Val (fragAt l + 1) (by omega) hp0 e hge mC hMC
    rw [symMmaVecList_eq rk n (fin dC[fragAt l]!) (fin dC[fragAt l + 1]!)]
    exact ⟨hv0, hv1, svsOK_replicate_unset e.V (max n 2 - 2) _ (by simp)⟩

end AIRLean.Prove
