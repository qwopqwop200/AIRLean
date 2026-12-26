import AIRLean.Prove.PrecisionGateDefs

/-! Soundness & completeness proofs for static mixed-precision narrowing gate (`PrecisionGateDefs`). -/

namespace AIRLean.Prove
open AIRLean.IR

private theorem lookupTaint_append_some {l1 l2 : List TaintEntry} {x : String} {v : FKind × Nat}
    (h : lookupTaint l1 x = some v) : lookupTaint (l1 ++ l2) x = some v := by
  unfold lookupTaint at h ⊢; obtain ⟨e, he, hveq⟩ := Option.map_eq_some_iff.mp h
  rw [List.find?_append, he]; simp [hveq]

private theorem lookupTaint_propagateTaint_some (fuel : Nat) (instrs : List Instr) :
    ∀ {env : List TaintEntry} {x : String} {v : FKind × Nat},
      lookupTaint env x = some v → lookupTaint (propagateTaint fuel instrs env) x = some v := by
  induction fuel with
  | zero => intro _ _ _ h; exact h
  | succ _ ih => intro _ _ _ h; exact ih (lookupTaint_append_some h)

private theorem lookupTaint_isSome_of_mem {env : List TaintEntry} {e : TaintEntry} (h : e ∈ env) :
    ∃ v, lookupTaint env e.1 = some v := by
  induction env with
  | nil => cases h
  | cons a rest ih =>
    unfold lookupTaint; simp only [List.find?_cons]
    cases heq : (a.1 == e.1)
    · cases h with | head => simp at heq | tail _ hmem => exact ih hmem
    · exact ⟨(a.2.1, a.2.2), rfl⟩

private theorem lookupTaint_propagate_of_seed {fuel : Nat} {instrs : List Instr} {seeds : List TaintEntry} {e : TaintEntry}
    (h : e ∈ seeds) : ∃ v, lookupTaint (propagateTaint fuel instrs seeds) e.1 = some v :=
  let ⟨v, hv⟩ := lookupTaint_isSome_of_mem h; ⟨v, lookupTaint_propagateTaint_some fuel instrs hv⟩

private theorem findSome?_lookupVal_nil (xs : List Value) : xs.findSome? (lookupVal []) = none :=
  List.findSome?_eq_none_iff.mpr fun v _ => by cases v <;> simp [lookupVal, lookupTaint]

private theorem propagateTaint_nil (fuel : Nat) (instrs : List Instr) : propagateTaint fuel instrs [] = [] := by
  induction fuel with
  | zero => rfl
  | succ _ ih =>
    have hstep : stepTaint instrs [] = [] := by
      rw [stepTaint, List.nil_append, List.filterMap_eq_nil_iff]
      intro i _; cases i.res <;> simp [lookupTaint, findSome?_lookupVal_nil]
    simp only [propagateTaint, hstep, ih]

private theorem findSome?_isSome_of_mem {α β : Type} {xs : List α} {f : α → Option β} {a : α} {b : β}
    (ha : a ∈ xs) (hf : f a = some b) : ∃ c, xs.findSome? f = some c := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.findSome?_cons]
    cases hx : f x with
    | some c => exact ⟨c, rfl⟩
    | none => cases ha with | head => rw [hf] at hx; cases hx | tail _ hmem => exact ih hmem

theorem precGateOk_iff_no_findings (fn : Function) (fuel : Nat := defaultFuel) :
    precGateOk fn fuel = true ↔ analyzeFunction fn fuel = [] := by
  simp [precGateOk, List.isEmpty_iff]

private theorem flatMap_filterMap_empty_absurd {α β γ : Type} {xs : List α} {g : α → List β} {f : α → β → Option γ}
    {a : α} {b : β} {c : γ} (hemp : xs.flatMap (fun x => (g x).filterMap (f x)) = [])
    (ha : a ∈ xs) (hb : b ∈ g a) (hc : f a b = some c) : False := by
  have hmem : c ∈ xs.flatMap (fun x => (g x).filterMap (f x)) := List.mem_flatMap.mpr ⟨a, ha, List.mem_filterMap.mpr ⟨b, hb, hc⟩⟩
  rw [hemp] at hmem; cases hmem

theorem precGateOk_clean_no_narrow_loop {fn : Function} {fuel : Nat} (hok : precGateOk fn fuel = true)
    {bTrunc : Block} (hbTrunc : bTrunc ∈ fn.blocks.toList) (hInLoop : blockInLoop fn bTrunc.label = true)
    {iTrunc : Instr} (hiTrunc : iTrunc ∈ bTrunc.instrs.toList) {r : String} {fk : FKind}
    (hres : iTrunc.res = some r) (hcast : isNarrowingCast iTrunc.op = some fk)
    {bPhi : Block} (hbPhi : bPhi ∈ fn.blocks.toList) {iPhi : Instr} (hiPhi : iPhi ∈ bPhi.instrs.toList)
    {inc : List (Value × String)} (hphi : iPhi.op = .phi inc) {ty : Ty} {predLbl : String}
    (hinc : (Value.local r ty, predLbl) ∈ inc) (hback : isBackEdge fn predLbl bPhi.label = true) : False := by
  have hloopEmpty := (List.append_eq_nil_iff.mp ((precGateOk_iff_no_findings fn fuel).mp hok)).1
  have hseedMem : (r, fk, iTrunc.line) ∈ loopTruncSeeds fn :=
    List.mem_flatMap.mpr ⟨bTrunc, hbTrunc, by simp only [hInLoop, ↓reduceIte, seedsInBlock, List.mem_filterMap]; exact ⟨iTrunc, hiTrunc, by simp [hres, hcast]⟩⟩
  obtain ⟨v0, hv1⟩ := lookupTaint_propagate_of_seed (fuel := fuel) (instrs := allInstrs fn) hseedMem
  dsimp only at hv1
  let loopTaint := propagateTaint fuel (allInstrs fn) (loopTruncSeeds fn)
  let fBack : Value × String → Option (FKind × Nat × String) := fun p =>
    if isBackEdge fn p.2 bPhi.label then (lookupVal loopTaint p.1).map (fun x => (x.1, x.2, p.2)) else none
  obtain ⟨⟨fk', tLine', pLbl'⟩, hfs⟩ := findSome?_isSome_of_mem (f := fBack) (b := (v0.1, v0.2, predLbl)) hinc
    (by simp only [fBack, hback, ↓reduceIte, lookupVal, loopTaint, hv1, Option.map_some])
  exact flatMap_filterMap_empty_absurd hloopEmpty hbPhi hiPhi (by
    unfold checkLoopPhiInstr; rw [hphi]; dsimp only
    change (match inc.findSome? fBack with
      | some (fk, tLine, predLbl) => some (PrecisionFinding.mk fn.name bPhi.label iPhi.line .narrowLoopAccum fk tLine
          s!"loop-carried phi from %{predLbl} narrowed to {fkindLabel fk} at line {tLine}")
      | none => none) = _
    rw [hfs])

theorem precGateOk_clean_no_narrow_exp {fn : Function} {fuel : Nat} (hok : precGateOk fn fuel = true)
    {bTrunc : Block} (hbTrunc : bTrunc ∈ fn.blocks.toList) {iTrunc : Instr} (hiTrunc : iTrunc ∈ bTrunc.instrs.toList)
    {r : String} {fk : FKind} (hres : iTrunc.res = some r) (hcast : isNarrowingCast iTrunc.op = some fk)
    {bUse : Block} (hbUse : bUse ∈ fn.blocks.toList) {iUse : Instr} (hiUse : iUse ∈ bUse.instrs.toList)
    {ty : Ty} (harg : Value.local r ty ∈ expOrNormOperands iUse.op) : False := by
  have hexpEmpty := (List.append_eq_nil_iff.mp ((precGateOk_iff_no_findings fn fuel).mp hok)).2
  have hseedMem : (r, fk, iTrunc.line) ∈ allTruncSeeds fn :=
    List.mem_flatMap.mpr ⟨bTrunc, hbTrunc, List.mem_filterMap.mpr ⟨iTrunc, hiTrunc, by simp [hres, hcast]⟩⟩
  obtain ⟨v0, hv1⟩ := lookupTaint_propagate_of_seed (fuel := fuel) (instrs := allInstrs fn) hseedMem
  dsimp only at hv1
  obtain ⟨⟨fk', tLine'⟩, hfs⟩ := findSome?_isSome_of_mem (f := lookupVal (propagateTaint fuel (allInstrs fn) (allTruncSeeds fn))) harg (by simpa [lookupVal] using hv1)
  exact flatMap_filterMap_empty_absurd hexpEmpty hbUse hiUse (by unfold checkExpInstr; rw [hfs])

theorem no_narrow_fptrunc_implies_precGateOk {fn : Function} (fuel : Nat := defaultFuel)
    (hno : ∀ b ∈ fn.blocks.toList, ∀ i ∈ b.instrs.toList, isNarrowingCast i.op = none) :
    precGateOk fn fuel = true := by
  rw [precGateOk_iff_no_findings fn fuel]
  have hseedsNil : ∀ b ∈ fn.blocks.toList, seedsInBlock b = [] := fun b hb =>
    List.filterMap_eq_nil_iff.mpr fun i hi => by simp [hno b hb i hi]
  have hloopNil : loopTruncSeeds fn = [] := List.flatMap_eq_nil_iff.mpr fun b hb => by split; exact hseedsNil b hb; rfl
  have hallNil : allTruncSeeds fn = [] := List.flatMap_eq_nil_iff.mpr hseedsNil
  have h1 : findNarrowLoopAccum fn [] = [] := List.flatMap_eq_nil_iff.mpr fun b _ => List.filterMap_eq_nil_iff.mpr fun i _ => by
    unfold checkLoopPhiInstr; cases i.op with
    | phi inc =>
      have hnone : inc.findSome? (fun p => if isBackEdge fn p.2 b.label then (lookupVal [] p.1).map (fun x => (x.1, x.2, p.2)) else none) = none :=
        List.findSome?_eq_none_iff.mpr fun p _ => by split <;> first | rfl | (cases p.1 <;> simp [lookupVal, lookupTaint])
      simp only [hnone]
    | _ => rfl
  have h2 : findNarrowExpInput fn [] = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => List.filterMap_eq_nil_iff.mpr fun _ _ => by simp only [checkExpInstr, findSome?_lookupVal_nil]
  simp only [analyzeFunction, hloopNil, hallNil, propagateTaint_nil, h1, h2, List.append_nil]

end AIRLean.Prove
