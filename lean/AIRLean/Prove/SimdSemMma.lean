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
  intro l hl
  unfold fragAt fragCoords; dsimp only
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

private theorem symMmaElem_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {sv : SV} {r : Arg} {ss ss' : SS} (h : (symMmaElem rk ak sv).run ss = .ok (r, ss')) :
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
    · simp only [hka, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      obtain rfl := beq_iff_eq.mp hka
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
  have h1 := hnone i (by omega)
  have hl := hlanes i (by omega)
  rw [getElem!_pos act i (by omega), getElem!_pos actC i hi] at hl
  cases hact : act[i]'(by omega) with
  | none => simp [hact] at h1
  | some _ => cases hactC : actC[i] with | none => simp [hact, hactC] at hl | some _ => simp

private theorem forIn_except_list {α β : Type} (l : List α) (init : β) (f : β → α → R β) :
    forIn (m := R) l init (fun x acc => do return ForInStep.yield (← f acc x)) = l.foldlM f init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
    cases f init x with | error _ => rfl | ok b => exact ih b

private theorem forIn_list_congr {α β : Type} (l : List α) (init : β) (f g : α → β → R (ForInStep β))
    (h : ∀ x s, f x s = g x s) : forIn (m := R) l init f = forIn (m := R) l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, h x init, bind, Except.bind]
    cases g x init with | error _ => rfl | ok r => cases r with | done _ => rfl | yield b => exact ih b

private def symMmaLaneStep (rk ak : FKind) (act : Array (Option (Array SV))) (l : Nat)
    (st : Array (Array Arg) × Nat) (i : Nat) : SM (Array (Array Arg) × Nat) := do
  let v ← match act[l]? with
    | some (some a) => match a[i]? with
      | some v => pure v
      | none => unsup "simdgroup_matrix multiply_accumulate operands"
    | _ => unsup "operand of an inactive lane"
  let .vec es := v | unsup "simdgroup_matrix operand"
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
  have hrS : List.range' 0 SIMD 1 = List.range SIMD := by decide
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, hrS,
    show List.range' 0 3 1 = [0, 1, 2] from rfl, show List.range' 0 2 1 = [0, 1] from rfl]
  congr 1
  rw [← forIn_except_list]
  apply forIn_list_congr; intro l st
  congr 1
  rw [← forIn_except_list]
  apply forIn_list_congr; intro i ⟨m, poison, undef, n⟩
  have hba : ∀ {α β γ : Type} (x : R α) (f : α → R β) (g : β → R γ),
      Except.bind (Except.bind x f) g = Except.bind x (fun a => Except.bind (f a) g) :=
    fun x _ _ => by cases x <;> rfl
  simp only [mmaLaneStepC, mmaOpndC, bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hba]
  cases actC[l]? with
  | none => rfl
  | some oa =>
    cases oa with
    | none => rfl
    | some a =>
      dsimp only
      cases a[i]? with
      | none => rfl
      | some v =>
        cases v with
        | vec es =>
          simp only [Except.bind]
          have hstep :
              (forIn (m := R) ([0, 1] : List Nat) (m, poison, undef) fun e x =>
                match es[e]? with
                | some (Val.flt k x_1) =>
                  if (k == ak) = true then
                    Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e) x_1), x.2.1, x.2.2))
                  else if (ak == .float && (k == .half || k == .bfloat)) = true then
                    Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e)
                      (Float.cvtR k .float (Float.roundE .float) x_1)), x.2.1, x.2.2))
                  else Except.error (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")
                | some (Val.poison _) => Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e) 0), true, x.2.2))
                | some (Val.undef _) => Except.ok (ForInStep.yield (x.1.modify i (·.set! (fragAt l + e) 0), x.2.1, true))
                | _ => Except.error (.unsupported "simdgroup_matrix operand element")) =
              ([0, 1] : List Nat).foldlM (fun x e => mmaStepE rk ak (fragAt l) i x.1 x.2.1 x.2.2 es e)
                (m, poison, undef) := by
            rw [← forIn_except_list]
            apply forIn_list_congr; intro e ⟨m1, p1, u1⟩
            simp only [mmaStepE, bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
            cases es[e]? with
            | none => rfl
            | some v =>
              cases v with
              | flt k x =>
                by_cases hka : (k == ak) = true <;> simp only [hka, Bool.false_eq_true, ↓reduceIte]
                · rfl
                · by_cases hkb : (ak == .float && (k == .half || k == .bfloat)) = true <;>
                    simp only [hkb, Bool.false_eq_true, ↓reduceIte] <;> rfl
              | _ => rfl
          by_cases hi2 : (i == 2) = true <;> simp only [hi2, Bool.false_eq_true, ↓reduceIte]
          · refine (congrArg (fun x => Except.bind x fun a => Except.ok (ForInStep.yield (a.1, a.2.1, a.2.2, es.size))) hstep).trans ?_
            cases List.foldlM (fun x e => mmaStepE rk ak (fragAt l) i x.1 x.2.1 x.2.2 es e) (m, poison, undef) [0, 1] <;> rfl
          · refine (congrArg (fun x => Except.bind x fun a => Except.ok (ForInStep.yield (a.1, a.2.1, a.2.2, n))) hstep).trans ?_
            cases List.foldlM (fun x e => mmaStepE rk ak (fragAt l) i x.1 x.2.1 x.2.2 es e) (m, poison, undef) [0, 1] <;> rfl
        | _ => rfl

private theorem mmaModSz (arr : Array (Array Arg)) (idx p : Nat) (x : Arg)
    (hA : arr.size = 3) (hA64 : ∀ k < 3, arr[k]!.size = 64) :
    (arr.modify idx (·.set! p x)).size = 3 ∧
    ∀ k < 3, (arr.modify idx (·.set! p x))[k]!.size = 64 := by
  refine ⟨by simp [hA], fun k hk => ?_⟩
  rw [getElem!_pos _ k (by simp [hA]; omega), Array.getElem_modify]
  split <;> simpa [Array.size_set!, getElem!_pos arr k (by omega)] using hA64 k hk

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
    · subst hqp
      rw [ProofUtil.array_getElem!_set!_self (by omega), ProofUtil.array_getElem!_set!_self (by omega)]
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
  unfold mmaStepE
  rw [Array.getElem?_eq_getElem hei, hes]; dsimp only
  by_cases hka : (k == ak) = true <;> simp only [hka, Bool.false_eq_true, ↓reduceIte] at hr ⊢
  · cases hr; rfl
  · by_cases hkb : (ak == .float && (k == .half || k == .bfloat)) = true <;>
      simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · cases hr; rfl
    · cases hr

private theorem symMmaElemLoop_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {p0 i : Nat} (hp0 : p0 + 1 < 64) {es : List SV}
    {m0 m1 : Array (Array Arg)} {s0 s1 : SS}
    (hmSz : m0.size = 3) (hm64 : ∀ k < 3, m0[k]!.size = 64)
    (hmE : (([0, 1] : List Nat).foldlM (m := SM) (fun m ei =>
      match es[ei]? with
      | some sv => do let x ← symMmaElem rk ak sv; pure (m.modify i (·.set! (p0 + ei) x))
      | none => unsup "simdgroup_matrix operand element") m0).run s0 = .ok (m1, s1)) :
    SLe s0 s1 ∧ m1.size = 3 ∧ (∀ k < 3, m1[k]!.size = 64) ∧
    ∀ e, Good e s1 → ∀ esC : Array Val, SVsOK e.V es esC.toList →
      ∀ mC0, MmaMOK ak e.V m0 mC0 →
      ∃ mC1, (([0, 1] : List Nat).foldlM (fun (mC, poison, undef) ei =>
        mmaStepE rk ak p0 i mC poison undef esC ei) (mC0, false, false)) = .ok (mC1, false, false) ∧
        MmaMOK ak e.V m1 mC1 := by
  have hfold := sm_foldlM_ok ([0, 1] : List Nat)
    (fun done m s => m.size = 3 ∧ (∀ k < 3, m[k]!.size = 64) ∧
      ∀ e, Good e s → ∀ esC : Array Val, SVsOK e.V es esC.toList →
        ∀ mC0, MmaMOK ak e.V m0 mC0 →
        ∃ mC1, (done.foldlM (fun (mC, poison, undef) ei =>
          mmaStepE rk ak p0 i mC poison undef esC ei) (mC0, false, false)) = .ok (mC1, false, false) ∧
          MmaMOK ak e.V m mC1)
    (fun done ei rest m s m' s' hdone ⟨hSz, h64, hprev⟩ hst => by
      have hei_le : ei ≤ 1 := by
        have hmem : ei ∈ ([0, 1] : List Nat) := hdone ▸ List.mem_append_right _ (.head _)
        simp at hmem; omega
      cases hes : es[ei]? with
      | none => rw [hes] at hst; exact (sm_unsup_ok hst).elim
      | some sv =>
        rw [hes] at hst
        obtain ⟨x, sX, hx, hp⟩ := sm_bind_ok hst
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
        obtain ⟨hle, vx⟩ := symMmaElem_ok hak hx
        obtain ⟨hSz', h64'⟩ := mmaModSz m i (p0 + ei) x hSz h64
        refine ⟨hle, hSz', h64', fun e hge esC hesOK mC0 hm0 => ?_⟩
        obtain ⟨mC_p, hrun_p, hM_p⟩ := hprev e (hge.mono hle) esC hesOK mC0 hm0
        have hesLen : es.length = esC.size := by simpa using SVsOK.length hesOK
        have hei_lt : ei < es.length := by
          cases Nat.lt_or_ge ei es.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hes
        have hsv : SVOK e.V sv (esC[ei]'(by omega)) := by
          have h1 := SVsOK.getElem hesOK ei hei_lt (by simpa [hesLen] using hei_lt)
          have he' : es[ei] = sv := by simpa [List.getElem?_eq_getElem hei_lt] using hes
          simpa [he'] using h1
        obtain ⟨k, xc, hxc, hr⟩ := vx e hge (esC[ei]'(by omega)) hsv
        have hstC := mmaStepE_ok (rk := rk) (ak := ak) (p0 := p0) (i := i) (mC := mC_p) (by omega) hxc hr
        refine ⟨mC_p.modify i (·.set! (p0 + ei) (Int.u64 (x.val e.V ak.bits))), ?_,
          mmaMOK_modify x (by omega) hM_p⟩
        rw [List.foldlM_append, hrun_p, r_bind_ok, List.foldlM_cons]; dsimp only
        rw [hstC, r_bind_ok]; rfl)
    ([0, 1] : List Nat) [] m0 s0 m1 s1 rfl ⟨hmSz, hm64, fun _ _ _ _ mC0 hm0 => ⟨mC0, rfl, hm0⟩⟩ hmE
  simpa only [List.nil_append] using hfold

private theorem symMmaGatherLane_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {l : Nat} (hl_lt : l < SIMD)
    {st st1 : Array (Array Arg) × Nat} {s s1 : SS}
    (hmSz : st.1.size = 3) (hm64 : ∀ i < 3, st.1[i]!.size = 64)
    (hst : (([0, 1, 2] : List Nat).foldlM (symMmaLaneStep rk ak act l) st).run s = .ok (st1, s1)) :
    SLe s s1 ∧ st1.1.size = 3 ∧ (∀ i < 3, st1.1[i]!.size = 64) ∧
    ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      ∀ mC0, MmaMOK ak e.V st.1 mC0 →
      ∃ mC1, (([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) (mC0, false, false, st.2)) =
          .ok (mC1, false, false, st1.2) ∧
        MmaMOK ak e.V st1.1 mC1 := by
  have hp0 : fragAt l + 1 < 64 := fragAt_lt_63 l hl_lt
  have hinner := sm_foldlM_ok ([0, 1, 2] : List Nat)
    (fun doneI stI sI =>
      stI.1.size = 3 ∧ (∀ i < 3, stI.1[i]!.size = 64) ∧
      ∀ e, Good e sI → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        ∀ mC0, MmaMOK ak e.V st.1 mC0 →
        ∃ mC1, (doneI.foldlM (mmaLaneStepC rk ak actC l) (mC0, false, false, st.2)) =
            .ok (mC1, false, false, stI.2) ∧
          MmaMOK ak e.V stI.1 mC1)
    (fun doneI i restI stI sI stI1 sI1 _ ⟨hISz, hI64, hprevI⟩ hstI => by
      unfold symMmaLaneStep at hstI
      cases hv_eq : act[l]? with
      | none => rw [hv_eq] at hstI; exact (sm_unsup_bind_ok hstI).elim
      | some oa =>
        cases oa with
        | none => rw [hv_eq] at hstI; exact (sm_unsup_bind_ok hstI).elim
        | some a =>
          rw [hv_eq] at hstI; dsimp only at hstI
          cases hai : a[i]? with
          | none => rw [hai] at hstI; exact (sm_unsup_bind_ok hstI).elim
          | some v0 =>
            rw [hai] at hstI; dsimp only at hstI
            obtain ⟨v, sIa, hv, hstI1⟩ := sm_bind_ok hstI
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hv
            cases v with
            | vec es =>
              dsimp only at hstI1
              obtain ⟨mI1, sIb, hmE, hpE⟩ := sm_bind_ok hstI1
              obtain ⟨rfl, rfl⟩ := sm_pure_ok hpE
              obtain ⟨hleE, hSzE, h64E, hsemE⟩ := symMmaElemLoop_ok hak hp0 hISz hI64 hmE
              refine ⟨hleE, hSzE, h64E, fun e hge actC ha mC0 hm0 => ?_⟩
              obtain ⟨mC_prev, hprevRun, hMprev⟩ := hprevI e (hge.mono hleE) actC ha mC0 hm0
              have hactCSz : actC.size = SIMD := ha.2.1
              have hlOK := ha.2.2 l hl_lt
              rw [getElem!_pos act l (by omega), getElem!_pos actC l (by omega)] at hlOK
              have ha_at : act[l]'(by omega) = some a := by
                simpa [Array.getElem?_eq_getElem (by omega : l < act.size)] using hv_eq
              cases hac_at : actC[l]'(by omega) with
              | none => simp [ha_at, hac_at] at hlOK
              | some aC =>
                simp only [ha_at, hac_at] at hlOK
                have hi_a : i < a.size := by
                  cases Nat.lt_or_ge i a.size with | inl h => exact h | inr h => simp [Array.getElem?_eq_none h] at hai
                have haSzEq : a.size = aC.size := by simpa using SVsOK.length hlOK
                have hi_aC : i < aC.size := by omega
                have hsv_i : SVOK e.V (.vec es) aC[i] := by
                  have h1 := SVsOK.getElem hlOK i (by simpa using hi_a) (by simpa using hi_aC)
                  have hv0_eq : a[i] = .vec es := by simpa [Array.getElem?_eq_getElem hi_a] using hai
                  simpa [hv0_eq] using h1
                cases hvecC : aC[i] with
                | vec esC =>
                  rw [hvecC] at hsv_i; simp only [SVOK] at hsv_i
                  have hesLen : es.length = esC.size := by simpa using SVsOK.length hsv_i
                  obtain ⟨mC1, hrunE, hM1⟩ := hsemE e hge esC hsv_i mC_prev hMprev
                  refine ⟨mC1, ?_, hM1⟩
                  have hopnd : mmaOpndC actC l i = .ok (.vec esC) := by
                    unfold mmaOpndC
                    rw [Array.getElem?_eq_getElem (by omega), hac_at]; dsimp only
                    rw [Array.getElem?_eq_getElem hi_aC, hvecC]; rfl
                  rw [List.foldlM_append, hprevRun, r_bind_ok, List.foldlM_cons]
                  dsimp only [mmaLaneStepC]
                  rw [hopnd, r_bind_ok]; dsimp only
                  rw [hrunE, r_bind_ok, pure_bind, List.foldlM_nil, hesLen]; rfl
                | _ => rw [hvecC] at hsv_i; exact hsv_i.elim
            | _ => exact (sm_unsup_ok hstI1).elim)
    ([0, 1, 2] : List Nat) [] st s st1 s1 rfl
    ⟨hmSz, hm64, fun _ _ _ _ mC0 hm0 => ⟨mC0, rfl, hm0⟩⟩ hst
  simpa only [List.nil_append] using hinner

private theorem symMmaGather_ok {rk ak : FKind} (hak : ak = .float ∨ ak = .half)
    {act : Array (Option (Array SV))} (hactSz : act.size = SIMD)
    {m : Array (Array Arg)} {n : Nat} {ss s1 : SS}
    (hm : ((List.range SIMD).foldlM (m := SM) (fun st l =>
      ([0, 1, 2] : List Nat).foldlM (symMmaLaneStep rk ak act l) st)
      (#[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)], 2)).run ss = .ok ((m, n), s1)) :
    SLe ss s1 ∧ m.size = 3 ∧ (∀ i < 3, m[i]!.size = 64) ∧
    ∀ e, Good e s1 → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
      let initMC : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
      ∃ mC, ((List.range SIMD).foldlM (fun st l =>
        ([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) st) (initMC, false, false, 2)) =
          .ok (mC, false, false, n) ∧
        MmaMOK ak e.V m mC := by
  have hm_ok := sm_foldlM_ok (List.range SIMD)
    (fun done st s =>
      st.1.size = 3 ∧ (∀ i < 3, st.1[i]!.size = 64) ∧
      ∀ e, Good e s → ∀ actC : Array (Option (Array Val)), ActOK e.V act actC →
        let initMC : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
        ∃ mC, (done.foldlM (fun stC l =>
          ([0, 1, 2] : List Nat).foldlM (mmaLaneStepC rk ak actC l) stC) (initMC, false, false, 2)) =
            .ok (mC, false, false, st.2) ∧
          MmaMOK ak e.V st.1 mC)
    (fun done l _ st s st1 s1 hdone ⟨hmSz, hm64, hprev⟩ hst => by
      have hl_lt : l < SIMD := by
        have hlen := congrArg List.length hdone; simp at hlen; have := range_elem hdone; omega
      obtain ⟨hleI, hSzI, h64I, hsemI⟩ := symMmaGatherLane_ok hak hactSz hl_lt hmSz hm64 hst
      refine ⟨hleI, hSzI, h64I, fun e hge actC ha => ?_⟩
      obtain ⟨mC0, hrun0, hM0⟩ := hprev e (hge.mono hleI) actC ha
      obtain ⟨mC1, hrun1, hM1⟩ := hsemI e hge actC ha mC0 hM0
      refine ⟨mC1, ?_, hM1⟩
      rw [List.foldlM_append, hrun0, r_bind_ok, List.foldlM_cons]
      simp only [List.foldlM_nil, bind_pure]; exact hrun1)
    (List.range SIMD) [] (#[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0)], 2)
    ss (m, n) s1 rfl
    ⟨rfl, fun i hi => by match i with | 0 | 1 | 2 => simp | _ + 3 => omega, fun e _ _ _ =>
      ⟨#[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0], rfl, rfl, rfl, fun i hi => by
        match i with
        | 0 | 1 | 2 =>
          refine ⟨by simp, by simp, fun p hp => ?_⟩
          show Int.u64 ((Array.replicate 64 (Arg.imm 0))[p]!.val e.V ak.bits) = (Array.replicate 64 (0 : UInt64))[p]!
          rw [getElem!_pos (Array.replicate 64 (Arg.imm 0)) p (by simp; omega),
            getElem!_pos (Array.replicate 64 (0 : UInt64)) p (by simp; omega)]
          simp [Int.u64, Arg.val]
        | _ + 3 => omega⟩⟩
    hm
  simpa only [List.nil_append] using hm_ok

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
      obtain ⟨hle, hv⟩ := sm_foldlM_ok (List.range 8)
        (fun done acc s => ∀ e, Good e s → ∀ mC, MmaMOK ak e.V m mC →
          Int.u64 (acc.val e.V ak.bits) =
            done.foldl (fun acc k =>
              if ak == .float then fmaF32 fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc
              else (Float.fma ak fz mC[0]![ij / 8 * 8 + k]! mC[1]![k * 8 + ij % 8]! acc).bits) mC[2]![ij]!)
        (fun done k _ acc s acc1 s1 hdone hinv hst => by
          have hk8 : k < 8 := by
            have hlen := congrArg List.length hdone; simp at hlen; have := range_elem hdone; omega
          obtain ⟨hle, hfma⟩ := symMmaFma_ok hak ftz hst
          refine ⟨hle, fun e hge mC hM => ?_⟩
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hfma e hge, hinv e (hge.mono hle) mC hM,
            (hM.2.2 0 (by omega)).2.2 (ij / 8 * 8 + k) (by omega),
            (hM.2.2 1 (by omega)).2.2 (k * 8 + ij % 8) (by omega)])
        (List.range 8) [] m[2]![ij]! s0 r s1 rfl
        (fun e _ mC hM => (hM.2.2 2 (by omega)).2.2 ij hij64) hr
      refine ⟨hle, fun e hge mC hM => ?_⟩
      rw [hv e hge mC hM]
      rcases hak with rfl | rfl <;> simp only [beq_self_eq_true, show (FKind.half == .float) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, nat_fold_eq_foldl])
  obtain ⟨hle2, hdLen, hdVal⟩ := hd_ok
  simp only [List.length_range] at hdLen
  refine ⟨hle2, hdLen, fun ij h1 h2 e hge mC hM => ?_⟩
  have hdv := hdVal ij h1 (by simpa using h2) e hge mC hM
  simp only [List.getElem_range] at hdv
  rw [hdv]; symm; unfold mma8
  rw [getElem!_pos _ ij (by simp; omega), Array.getElem_map, Array.getElem_range]

private theorem symMmaRound_ok {rk : FKind} (hdb : (rk == .double) = false) {ftz : Bool}
    {m : Array (Array Arg)} {d d' : List Arg} {s2 ss' : SS}
    (hdLen : d.length = 64)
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
  · simp only [hbf, ↓reduceIte] at hd' ⊢
    obtain rfl : rk = .bfloat := beq_iff_eq.mp hbf
    obtain ⟨hle3, hlen3, hval3⟩ := sm_mapM_ok hd'
      (fun x r s => ∀ e, Good e s →
        Int.u64 (r.val e.V 16) = Float.cvtR .float .bfloat Float.roundBf (Int.u64 (x.val e.V 32)))
      (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
      (fun _ _ _ _ _ _ hr => sm_opq_u64_ok (o := .mmaCvtBf) (by decide) (by decide) (by decide) (by decide) hr)
    refine ⟨hle3, by omega, fun ij h1 h2 e hge mC hM => ?_⟩
    have hv3 := hval3 ij h1 (by omega) e hge
    have hdv := hdVal ij (by omega) h2 e (hge.mono hle3) mC hM
    simp only [SVOK, FKind.bits]
    rw [← hdv]; exact congrArg (Val.flt .bfloat) hv3.symm
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hd' ⊢
    obtain ⟨rfl, rfl⟩ := sm_pure_ok hd'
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
  apply List.ext_getElem
  · simp [hsz_t]; omega
  · intro idx h1 _
    simp only [Array.getElem_toList, Array.set!]
    match idx with
    | 0 =>
      rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega),
        Array.getElem_setIfInBounds (by simp [hsz_t]; omega)]; simp
    | 1 => rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega)]; simp
    | idx + 2 =>
      have hi_lt : idx + 2 < tail.size := by simp [hsz_t] at h1; omega
      rw [Array.getElem_setIfInBounds (by simp [hsz_t]; omega),
        Array.getElem_setIfInBounds hi_lt]; simp [tail]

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
  obtain ⟨hsz, h⟩ := sm_ite_unsup_ok h
  obtain ⟨hdb', h⟩ := sm_ite_unsup_left_ok h
  obtain ⟨hnone', h⟩ := sm_ite_unsup_left_ok h
  have hdb : (rk == .double) = false := Bool.eq_false_iff.mpr hdb'
  have hnone : act.any Option.isNone = false := Bool.eq_false_iff.mpr hnone'
  have hactSz : act.size = SIMD := beq_iff_eq.mp hsz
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
  obtain ⟨hle1, _, _, hgather⟩ := symMmaGather_ok hak hactSz hm
  obtain ⟨hle2, hdLen, hdVal⟩ := symMmaFmaLoop_ok hak ftz hd
  obtain ⟨hle3, hd'Len, hd'Val⟩ := symMmaRound_ok hdb hdLen hdVal hd'
  refine ⟨hle1.trans (hle2.trans hle3), by simp, fun e hge actC ha => ?_⟩
  have hnoneC := actOK_any_isNone ha hnone
  obtain ⟨mC, hgatherC, hMC⟩ := hgather e (hge.mono (hle2.trans hle3)) actC ha
  let dC := mma8 ak fz mC[0]! mC[1]! mC[2]!
  let fin (x : UInt64) : Val :=
    if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf x) else .flt rk x
  let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
  let outsC : Array Out := (Array.range SIMD).map fun l =>
    let p0 := fragAt l
    { val := .vec ((tail.set! 0 (fin dC[p0]!)).set! 1 (fin dC[p0 + 1]!)), approx := false }
  refine ⟨outsC, ?_, by simp [outsC], fun l hl _ => ?_⟩
  · rw [mmaAll_eq_foldlM rk ftz actC hnoneC]; dsimp only; rw [hgatherC]; rfl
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
