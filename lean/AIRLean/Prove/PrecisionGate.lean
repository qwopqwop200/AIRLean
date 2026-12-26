import AIRLean.Prove.PrecisionGateDefs

/-!
# Static mixed-precision narrowing & loop-accumulator taint gate (`Prove/PrecisionGate.lean`, T1-4a)

LePallas-style static mixed-precision gate over `AIRLean.IR.Function` using a bounded fixed-point
taint pass (`defaultFuel = 8`, zero `partial def`). Flags two high-impact silent-precision-loss
patterns in Apple Metal AIR:

1. `narrowLoopAccum`: `fptrunc` to `half`/`bfloat` (16-bit) inside a CFG loop cycle feeding back
   (directly or transitively through float ops / `fpext`) into a loop-carried `phi` accumulator.
2. `narrowExpInput`: `fptrunc` to `half`/`bfloat` feeding (directly or transitively through `fsub`,
   `fpext`, arithmetic, or `phi`) an `exp`/`exp2`/reciprocal/`fdiv` softmax normalization op.

Pure fp32/fp64 loops (and loops that only narrow to 16-bit on store *after* the loop/softmax) pass
cleanly (`no_narrow_fptrunc_implies_precGateOk`).

## Main results
* `precGateOk_iff_no_findings` — `precGateOk fn fuel = true ↔ analyzeFunction fn fuel = []`
* `precGateOk_clean_no_narrow_loop` — passing `precGateOk` rules out any loop-interior narrowing
  `fptrunc` directly feeding a loop-carried `phi` back-edge
* `precGateOk_clean_no_narrow_exp` — passing `precGateOk` rules out any narrowing `fptrunc`
  directly feeding an `exp`/`exp2`/reciprocal/`fdiv` op
* `no_narrow_fptrunc_implies_precGateOk` — functions without narrowing `fptrunc` always pass
-/

namespace AIRLean.Prove
open AIRLean.IR

/-! ## Soundness & completeness proofs -/

private theorem lookupTaint_append_some {l1 l2 : List TaintEntry} {x : String} {v : FKind × Nat}
    (h : lookupTaint l1 x = some v) : lookupTaint (l1 ++ l2) x = some v := by
  unfold lookupTaint at h ⊢
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, hveq⟩ := h
  rw [List.find?_append, he]
  simp [hveq]

private theorem lookupTaint_stepTaint_some {instrs : List Instr} {env : List TaintEntry}
    {x : String} {v : FKind × Nat}
    (h : lookupTaint env x = some v) : lookupTaint (stepTaint instrs env) x = some v :=
  lookupTaint_append_some h

private theorem lookupTaint_propagateTaint_some (fuel : Nat) (instrs : List Instr) :
    ∀ {env : List TaintEntry} {x : String} {v : FKind × Nat},
      lookupTaint env x = some v →
      lookupTaint (propagateTaint fuel instrs env) x = some v := by
  induction fuel with
  | zero => intro env x v h; exact h
  | succ k ih =>
    intro env x v h
    exact ih (lookupTaint_stepTaint_some h)

private theorem lookupTaint_isSome_of_mem {env : List TaintEntry} {e : TaintEntry} (h : e ∈ env) :
    ∃ v, lookupTaint env e.1 = some v := by
  induction env with
  | nil => cases h
  | cons a rest ih =>
    unfold lookupTaint
    simp only [List.find?_cons]
    by_cases heq : (a.1 == e.1) = true
    · exact ⟨(a.2.1, a.2.2), by simp [heq]⟩
    · have hne : (a.1 == e.1) = false := by cases h1 : (a.1 == e.1) <;> simp_all
      simp only [hne]
      cases h with
      | head => simp at heq
      | tail _ hmem => exact ih hmem

private theorem propagateTaint_nil (fuel : Nat) (instrs : List Instr) :
    propagateTaint fuel instrs [] = [] := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    simp only [propagateTaint]
    have hstep : stepTaint instrs [] = [] := by
      unfold stepTaint
      rw [List.nil_append, List.filterMap_eq_nil_iff]
      intro i _
      have hnone : (propOperands i.op).findSome? (lookupVal []) = none := by
        rw [List.findSome?_eq_none_iff]
        intro v _
        cases v <;> simp [lookupVal, lookupTaint]
      cases hres : i.res with
      | none => rfl
      | some r => simp [lookupTaint, hnone]
    rw [hstep]
    exact ih

private theorem findSome?_isSome_of_mem {α β : Type} {xs : List α} {f : α → Option β}
    {a : α} {b : β} (ha : a ∈ xs) (hf : f a = some b) :
    ∃ c, xs.findSome? f = some c := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.findSome?_cons]
    cases hx : f x with
    | some c => exact ⟨c, rfl⟩
    | none =>
      cases ha with
      | head => rw [hf] at hx; cases hx
      | tail _ hmem => exact ih hmem

/-- `precGateOk fn fuel` is `true` if and only if `analyzeFunction fn fuel` emits no findings. -/
theorem precGateOk_iff_no_findings (fn : Function) (fuel : Nat := defaultFuel) :
    precGateOk fn fuel = true ↔ analyzeFunction fn fuel = [] := by
  simp [precGateOk, List.isEmpty_iff]

/-- **Completeness on direct loop-carried narrowing**: if `precGateOk fn fuel = true`, then no
loop-interior `fptrunc` to `half`/`bfloat` directly feeds a loop-carried `phi` back-edge in `fn`. -/
theorem precGateOk_clean_no_narrow_loop {fn : Function} {fuel : Nat}
    (hok : precGateOk fn fuel = true)
    {bTrunc : Block} (hbTrunc : bTrunc ∈ fn.blocks.toList)
    (hInLoop : blockInLoop fn bTrunc.label = true)
    {iTrunc : Instr} (hiTrunc : iTrunc ∈ bTrunc.instrs.toList)
    {r : String} {fk : FKind}
    (hres : iTrunc.res = some r) (hcast : isNarrowingCast iTrunc.op = some fk)
    {bPhi : Block} (hbPhi : bPhi ∈ fn.blocks.toList)
    {iPhi : Instr} (hiPhi : iPhi ∈ bPhi.instrs.toList)
    {inc : List (Value × String)} (hphi : iPhi.op = .phi inc)
    {ty : Ty} {predLbl : String}
    (hinc : (Value.local r ty, predLbl) ∈ inc)
    (hback : isBackEdge fn predLbl bPhi.label = true) : False := by
  have hempty : analyzeFunction fn fuel = [] := (precGateOk_iff_no_findings fn fuel).mp hok
  unfold analyzeFunction at hempty
  have hloopEmpty :
      findNarrowLoopAccum fn (propagateTaint fuel (allInstrs fn) (loopTruncSeeds fn)) = [] := by
    exact (List.append_eq_nil_iff.mp hempty).1
  have hseedMem : (r, fk, iTrunc.line) ∈ loopTruncSeeds fn := by
    unfold loopTruncSeeds
    rw [List.mem_flatMap]
    refine ⟨bTrunc, hbTrunc, ?_⟩
    simp only [hInLoop, ↓reduceIte, seedsInBlock, List.mem_filterMap]
    exact ⟨iTrunc, hiTrunc, by simp [hres, hcast]⟩
  obtain ⟨v0, hv0⟩ := lookupTaint_isSome_of_mem hseedMem
  have hv1 : lookupTaint (propagateTaint fuel (allInstrs fn) (loopTruncSeeds fn)) r = some v0 :=
    lookupTaint_propagateTaint_some fuel (allInstrs fn) hv0
  let loopTaint := propagateTaint fuel (allInstrs fn) (loopTruncSeeds fn)
  let fBack : Value × String → Option (FKind × Nat × String) := fun p =>
    if isBackEdge fn p.2 bPhi.label then
      (lookupVal loopTaint p.1).map (fun x => (x.1, x.2, p.2))
    else none
  have hval : fBack (Value.local r ty, predLbl) = some (v0.1, v0.2, predLbl) := by
    simp only [fBack, hback, ↓reduceIte, lookupVal, loopTaint, hv1, Option.map_some]
  obtain ⟨⟨fk', tLine', pLbl'⟩, hfs⟩ := findSome?_isSome_of_mem (f := fBack) hinc hval
  have hmem :
      PrecisionFinding.mk fn.name bPhi.label iPhi.line .narrowLoopAccum fk' tLine'
        s!"loop-carried phi from %{pLbl'} narrowed to {fkindLabel fk'} at line {tLine'}"
      ∈ findNarrowLoopAccum fn loopTaint := by
    unfold findNarrowLoopAccum
    rw [List.mem_flatMap]
    refine ⟨bPhi, hbPhi, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨iPhi, hiPhi, ?_⟩
    unfold checkLoopPhiInstr
    rw [hphi]
    change (match inc.findSome? fBack with
      | some (fk, tLine, predLbl) =>
        some (PrecisionFinding.mk fn.name bPhi.label iPhi.line .narrowLoopAccum fk tLine
          s!"loop-carried phi from %{predLbl} narrowed to {fkindLabel fk} at line {tLine}")
      | none => none) = _
    rw [hfs]
  rw [hloopEmpty] at hmem
  cases hmem

/-- **Completeness on direct `exp`/`exp2`/reciprocal/`fdiv` narrowing**: if `precGateOk fn fuel = true`,
then no `fptrunc` to `half`/`bfloat` directly feeds an `exp`/`exp2`/reciprocal/`fdiv` instruction. -/
theorem precGateOk_clean_no_narrow_exp {fn : Function} {fuel : Nat}
    (hok : precGateOk fn fuel = true)
    {bTrunc : Block} (hbTrunc : bTrunc ∈ fn.blocks.toList)
    {iTrunc : Instr} (hiTrunc : iTrunc ∈ bTrunc.instrs.toList)
    {r : String} {fk : FKind}
    (hres : iTrunc.res = some r) (hcast : isNarrowingCast iTrunc.op = some fk)
    {bUse : Block} (hbUse : bUse ∈ fn.blocks.toList)
    {iUse : Instr} (hiUse : iUse ∈ bUse.instrs.toList)
    {ty : Ty}
    (harg : Value.local r ty ∈ expOrNormOperands iUse.op) : False := by
  have hempty : analyzeFunction fn fuel = [] := (precGateOk_iff_no_findings fn fuel).mp hok
  unfold analyzeFunction at hempty
  have hexpEmpty :
      findNarrowExpInput fn (propagateTaint fuel (allInstrs fn) (allTruncSeeds fn)) = [] := by
    exact (List.append_eq_nil_iff.mp hempty).2
  have hseedMem : (r, fk, iTrunc.line) ∈ allTruncSeeds fn := by
    unfold allTruncSeeds
    rw [List.mem_flatMap]
    refine ⟨bTrunc, hbTrunc, ?_⟩
    simp only [seedsInBlock, List.mem_filterMap]
    exact ⟨iTrunc, hiTrunc, by simp [hres, hcast]⟩
  obtain ⟨v0, hv0⟩ := lookupTaint_isSome_of_mem hseedMem
  have hv1 : lookupTaint (propagateTaint fuel (allInstrs fn) (allTruncSeeds fn)) r = some v0 :=
    lookupTaint_propagateTaint_some fuel (allInstrs fn) hv0
  let allTaint := propagateTaint fuel (allInstrs fn) (allTruncSeeds fn)
  have hval : lookupVal allTaint (Value.local r ty) = some v0 := by
    simpa [lookupVal, allTaint] using hv1
  obtain ⟨⟨fk', tLine'⟩, hfs⟩ := findSome?_isSome_of_mem harg hval
  have hmem :
      PrecisionFinding.mk fn.name bUse.label iUse.line .narrowExpInput fk' tLine'
        s!"{match iUse.op with | .call callee _ _ _ => callee | .bin .fdiv _ _ => "fdiv" | _ => "op"} receives value narrowed to {fkindLabel fk'} at line {tLine'}"
      ∈ findNarrowExpInput fn allTaint := by
    unfold findNarrowExpInput
    rw [List.mem_flatMap]
    refine ⟨bUse, hbUse, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨iUse, hiUse, ?_⟩
    unfold checkExpInstr
    rw [hfs]
    rfl
  rw [hexpEmpty] at hmem
  cases hmem

private theorem checkLoopPhiInstr_nil (fn : Function) (blkLbl : String) (i : Instr) :
    checkLoopPhiInstr fn blkLbl [] i = none := by
  unfold checkLoopPhiInstr
  cases i.op with
  | phi inc =>
    have hnone : inc.findSome? (fun p =>
        if isBackEdge fn p.2 blkLbl then
          (lookupVal [] p.1).map (fun x => (x.1, x.2, p.2))
        else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro p _
      split
      · cases p.1 <;> simp [lookupVal, lookupTaint]
      · rfl
    simp only [hnone]
  | _ => rfl

private theorem checkExpInstr_nil (fn : Function) (blkLbl : String) (i : Instr) :
    checkExpInstr fn blkLbl [] i = none := by
  unfold checkExpInstr
  have hnone : (expOrNormOperands i.op).findSome? (lookupVal []) = none := by
    rw [List.findSome?_eq_none_iff]
    intro v _
    cases v <;> simp [lookupVal, lookupTaint]
  simp only [hnone]

/-- **Zero false leads without narrowing casts**: any function containing no `fptrunc` to
`half`/`bfloat` always passes `precGateOk`. -/
theorem no_narrow_fptrunc_implies_precGateOk {fn : Function} (fuel : Nat := defaultFuel)
    (hno : ∀ b ∈ fn.blocks.toList, ∀ i ∈ b.instrs.toList, isNarrowingCast i.op = none) :
    precGateOk fn fuel = true := by
  rw [precGateOk_iff_no_findings fn fuel]
  have hseedsNil : ∀ b ∈ fn.blocks.toList, seedsInBlock b = [] := by
    intro b hb
    unfold seedsInBlock
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    simp [hno b hb i hi]
  have hloopNil : loopTruncSeeds fn = [] := by
    unfold loopTruncSeeds
    rw [List.flatMap_eq_nil_iff]
    intro b hb
    split
    · exact hseedsNil b hb
    · rfl
  have hallNil : allTruncSeeds fn = [] := by
    unfold allTruncSeeds
    rw [List.flatMap_eq_nil_iff]
    exact hseedsNil
  unfold analyzeFunction
  dsimp only
  rw [hloopNil, hallNil, propagateTaint_nil]
  have h1 : findNarrowLoopAccum fn [] = [] := by
    unfold findNarrowLoopAccum
    rw [List.flatMap_eq_nil_iff]
    intro b _
    rw [List.filterMap_eq_nil_iff]
    intro i _
    exact checkLoopPhiInstr_nil fn b.label i
  have h2 : findNarrowExpInput fn [] = [] := by
    unfold findNarrowExpInput
    rw [List.flatMap_eq_nil_iff]
    intro b _
    rw [List.filterMap_eq_nil_iff]
    intro i _
    exact checkExpInstr_nil fn b.label i
  rw [h1, h2]
  rfl

end AIRLean.Prove
