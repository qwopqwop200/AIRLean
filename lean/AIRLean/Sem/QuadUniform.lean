import AIRLean.Sem.QuadUniformDefs

/-!
# Soundness of Quad Uniformity & Post-Discard Derivative Analysis (`AIRLean.Sem.QuadUniform`)

Proves:
1. `findings_sound`: every reported `QuadFinding` corresponds to an actual quad-operation call
   (`air.dfdx*`, `air.dfdy*`, `air.fwidth*`, or implicit-LOD mipmapped `air.sample_texture_*`)
   at a concrete instruction index `idxQ` in a block `b` of a function in the module, and every
   `definite = true` finding (`"quad-derivative-after-discard"`) is strictly in entry block
   `f.blocks[0]` (`b = b0`) with an `air.discard_fragment` instruction at `idxD < idxQ` in `b0`.
2. `no_quad_ops_clean`: any module containing no quad-operation calls produces zero findings.

Zero `sorry`, zero `partial def`, zero `unsafe`, standard axioms only.
-/

namespace AIRLean.Sem.QuadUniform
open AIRLean.IR

/-! ## Semantic Soundness Predicates -/

def HasSameBlockDiscardBefore (b : Block) (idxQ dl : Nat) : Prop :=
  ∃ (idxD : Nat) (iD : Instr), idxD < idxQ ∧ b.instrs[idxD]? = some iD ∧ iD.line = dl ∧
    ∃ dty dargs dattrs, iD.op = .call "air.discard_fragment" dty dargs dattrs

def FunctionFindingHolds (f : Function) (x : QuadFinding) : Prop :=
  f.name = x.function ∧
  ∃ b ∈ f.blocks.toList, ∃ (idxQ : Nat) (iQ : Instr),
    b.instrs[idxQ]? = some iQ ∧
    iQ.line = x.line ∧
    (∃ fnTy args attrs, iQ.op = .call x.callee fnTy args attrs ∧ isQuadOp x.callee args = true) ∧
    (x.definite = true →
      x.kind = "quad-derivative-after-discard" ∧
      ∃ b0, f.blocks[0]? = some b0 ∧ b = b0 ∧
        ∃ dl, x.discardLine = some dl ∧ HasSameBlockDiscardBefore b0 idxQ dl)

def QuadFindingHolds (m : Module) (x : QuadFinding) : Prop :=
  ∃ f ∈ m.functions,
    f.name = x.function ∧
    ∃ b ∈ f.blocks.toList, ∃ (idxQ : Nat) (iQ : Instr),
      b.instrs[idxQ]? = some iQ ∧
      iQ.line = x.line ∧
      (∃ fnTy args attrs, iQ.op = .call x.callee fnTy args attrs ∧ isQuadOp x.callee args = true) ∧
      (x.definite = true →
        x.kind = "quad-derivative-after-discard" ∧
        ∃ b0, f.blocks[0]? = some b0 ∧ b = b0 ∧
          ∃ dl, x.discardLine = some dl ∧ HasSameBlockDiscardBefore b0 idxQ dl)

/-! ## Collection & Deduplication Soundness -/

private theorem mkFinding_sound {f : Function} {b : Block} {idxQ : Nat} {iQ : Instr}
    {callee : String} {fnTy : Ty} {args : List Value} {attrs : List String}
    {isEntry : Bool} {localDisc? entryDisc? : Option Nat} {cfgSt : EntryState} {x : QuadFinding}
    (hb : b ∈ f.blocks.toList) (hidxQ : b.instrs[idxQ]? = some iQ)
    (hop : iQ.op = .call callee fnTy args attrs) (hquad : isQuadOp callee args = true)
    (hentryBlk : isEntry = true → f.blocks[0]? = some b)
    (hlocal : ∀ dl, localDisc? = some dl → HasSameBlockDiscardBefore b idxQ dl)
    (hmk : mkFinding f.name iQ.line callee isEntry localDisc? entryDisc? cfgSt = some x) :
    FunctionFindingHolds f x := by
  unfold mkFinding at hmk
  cases hloc : localDisc? with
  | some dl =>
    simp only [hloc] at hmk
    cases hisE : isEntry with
    | true =>
      simp only [hisE, ↓reduceIte, Option.some.injEq] at hmk
      subst hmk
      refine ⟨rfl, b, hb, idxQ, iQ, hidxQ, rfl, ⟨fnTy, args, attrs, hop, hquad⟩, fun _ => ?_⟩
      exact ⟨rfl, b, hentryBlk hisE, rfl, dl, rfl, hlocal dl hloc⟩
    | false =>
      simp only [hisE, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmk
      subst hmk
      exact ⟨rfl, b, hb, idxQ, iQ, hidxQ, rfl, ⟨fnTy, args, attrs, hop, hquad⟩, fun hdef => by cases hdef⟩
  | none =>
    simp only [hloc] at hmk
    cases hent : entryDisc? with
    | some dl =>
      simp only [hent, Option.some.injEq] at hmk
      subst hmk
      exact ⟨rfl, b, hb, idxQ, iQ, hidxQ, rfl, ⟨fnTy, args, attrs, hop, hquad⟩, fun hdef => by cases hdef⟩
    | none =>
      simp only [hent] at hmk
      cases hqs : cfgSt.1 with
      | afterDiscard =>
        simp only [hqs, Option.some.injEq] at hmk
        subst hmk
        exact ⟨rfl, b, hb, idxQ, iQ, hidxQ, rfl, ⟨fnTy, args, attrs, hop, hquad⟩, fun hdef => by cases hdef⟩
      | nonUniform =>
        simp only [hqs, Option.some.injEq] at hmk
        subst hmk
        exact ⟨rfl, b, hb, idxQ, iQ, hidxQ, rfl, ⟨fnTy, args, attrs, hop, hquad⟩, fun hdef => by cases hdef⟩
      | uniform =>
        simp only [hqs] at hmk
        cases hmk

private theorem localDisc_step_lt {b : Block} {idx : Nat} {localDisc? : Option Nat}
    (hlocal : ∀ dl, localDisc? = some dl → HasSameBlockDiscardBefore b idx dl) :
    ∀ dl, localDisc? = some dl → HasSameBlockDiscardBefore b (idx + 1) dl := by
  intro dl hdl
  obtain ⟨idxD, iD, hlt, hget, hline, hcall⟩ := hlocal dl hdl
  exact ⟨idxD, iD, Nat.lt_succ_of_lt hlt, hget, hline, hcall⟩

private theorem collectInstrsAux_sound {f : Function} {b : Block} {isEntry : Bool}
    {entryDisc? : Option Nat} {cfgSt : EntryState} (hb : b ∈ f.blocks.toList)
    (hentryBlk : isEntry = true → f.blocks[0]? = some b) :
    ∀ (fuel idx : Nat) (localDisc? : Option Nat),
      (∀ dl, localDisc? = some dl → HasSameBlockDiscardBefore b idx dl) →
      ∀ x ∈ collectInstrsAux f.name b.instrs isEntry entryDisc? cfgSt fuel idx localDisc?,
        FunctionFindingHolds f x := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx localDisc? _ x hx
    cases hx
  | succ k ih =>
    intro idx localDisc? hlocal x hx
    unfold collectInstrsAux at hx
    cases hget : b.instrs[idx]? with
    | none =>
      simp [hget] at hx
    | some i =>
      simp only [hget] at hx
      cases hop : i.op with
      | call callee fnTy args attrs =>
        simp only [hop] at hx
        split at hx
        · rename_i hdisc
          have hcal : callee = "air.discard_fragment" := beq_iff_eq.mp hdisc
          subst hcal
          have hnext : ∀ dl, (localDisc?.orElse fun _ => some i.line) = some dl →
              HasSameBlockDiscardBefore b (idx + 1) dl := by
            intro dl hdl
            cases hloc : localDisc? with
            | some dl0 =>
              simp only [hloc, Option.orElse_some, Option.some.injEq] at hdl
              subst hdl
              exact localDisc_step_lt hlocal dl0 hloc
            | none =>
              simp only [hloc, Option.orElse_none, Option.some.injEq] at hdl
              subst hdl
              exact ⟨idx, i, Nat.lt_succ_self idx, hget, rfl, fnTy, args, attrs, hop⟩
          exact ih (idx + 1) _ hnext x hx
        · split at hx
          · rename_i hquad
            cases hmk : mkFinding f.name i.line callee isEntry localDisc? entryDisc? cfgSt with
            | none =>
              simp only [hmk] at hx
              exact ih (idx + 1) localDisc? (localDisc_step_lt hlocal) x hx
            | some finding =>
              simp only [hmk, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact mkFinding_sound hb hget hop hquad hentryBlk hlocal hmk
              · exact ih (idx + 1) localDisc? (localDisc_step_lt hlocal) x hx'
          · exact ih (idx + 1) localDisc? (localDisc_step_lt hlocal) x hx
      | _ =>
        simp only [hop] at hx
        exact ih (idx + 1) localDisc? (localDisc_step_lt hlocal) x hx

private theorem collectBlock_sound {f : Function} {b : Block} {isEntry : Bool}
    {entryDisc? : Option Nat} {cfgSt : EntryState} {x : QuadFinding}
    (hb : b ∈ f.blocks.toList)
    (hentryBlk : isEntry = true → f.blocks[0]? = some b)
    (hx : x ∈ collectBlock f.name isEntry entryDisc? cfgSt b) :
    FunctionFindingHolds f x :=
  collectInstrsAux_sound hb hentryBlk b.instrs.size 0 none (fun _ h => by cases h) x hx

private theorem dedupFindingsAux_mem {seen : List (String × Nat × String × String)}
    {xs : List QuadFinding} {x : QuadFinding} (hx : x ∈ dedupFindingsAux seen xs) :
    x ∈ xs := by
  induction xs generalizing seen with
  | nil => cases hx
  | cons y ys ih =>
    simp only [dedupFindingsAux] at hx
    split at hx
    · exact List.mem_cons_of_mem y (ih hx)
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih hx')

private theorem mem_fst_of_mem_zipIdx_aux {α : Type} :
    ∀ (xs : List α) (n : Nat) (p : α × Nat), p ∈ xs.zipIdx n → p.1 ∈ xs
  | [], _, _, hp => by simp [List.zipIdx] at hp
  | x :: rest, n, p, hp => by
    simp only [List.zipIdx, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_fst_of_mem_zipIdx_aux rest (n + 1) p hp')

private theorem mem_fst_of_mem_zipIdx {α : Type} {xs : List α} {p : α × Nat}
    (hp : p ∈ xs.zipIdx) : p.1 ∈ xs :=
  mem_fst_of_mem_zipIdx_aux xs 0 p hp

private theorem snd_ge_of_mem_zipIdx_aux {α : Type} :
    ∀ (xs : List α) (n : Nat) (p : α × Nat), p ∈ xs.zipIdx n → n ≤ p.2
  | [], _, _, hp => by simp [List.zipIdx] at hp
  | _ :: rest, n, p, hp => by
    simp only [List.zipIdx, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact Nat.le_refl n
    · exact Nat.le_trans (Nat.le_succ n) (snd_ge_of_mem_zipIdx_aux rest (n + 1) p hp')

private theorem getElem?_zero_of_mem_zipIdx_zero {α : Type} {xs : List α} {b : α}
    (hp : (b, 0) ∈ xs.zipIdx) : xs[0]? = some b := by
  cases xs with
  | nil => simp [List.zipIdx] at hp
  | cons b0 rest =>
    simp only [List.zipIdx, List.mem_cons] at hp
    rcases hp with heq | hp'
    · cases heq
      rfl
    · have hge := snd_ge_of_mem_zipIdx_aux rest 1 (b, 0) hp'
      omega

private theorem findingsOfFunction_sound {f : Function} {x : QuadFinding}
    (hx : x ∈ findingsOfFunction f) : FunctionFindingHolds f x := by
  unfold findingsOfFunction at hx
  split at hx
  · cases hx
  · have hxRaw := dedupFindingsAux_mem hx
    obtain ⟨⟨b, bIdx⟩, hmem, hxb⟩ := List.mem_flatMap.mp hxRaw
    have hb : b ∈ f.blocks.toList := mem_fst_of_mem_zipIdx hmem
    dsimp only at hxb
    split at hxb
    · have hentryBlk : (bIdx == 0) = true → f.blocks[0]? = some b := by
        intro hzero
        have hb0 : bIdx = 0 := beq_iff_eq.mp hzero
        subst hb0
        have hl := getElem?_zero_of_mem_zipIdx_zero hmem
        simpa using hl
      exact collectBlock_sound hb hentryBlk hxb
    · cases hxb

/-! ## Headline Theorems -/

theorem findings_sound (m : Module) (x : QuadFinding) (hx : x ∈ findings m) :
    QuadFindingHolds m x := by
  obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp hx
  split at hxf
  · obtain ⟨hname, b, hb, idxQ, iQ, hidxQ, hline, hquad, hdef⟩ := findingsOfFunction_sound hxf
    exact ⟨f, hf, hname, b, hb, idxQ, iQ, hidxQ, hline, hquad, hdef⟩
  · cases hxf

theorem no_quad_ops_clean (m : Module)
    (h : ∀ f ∈ m.functions, ∀ b ∈ f.blocks.toList, ∀ i ∈ b.instrs.toList,
      ∀ c ty args attrs, i.op = .call c ty args attrs → isQuadOp c args = false) :
    findings m = [] := by
  unfold findings
  rw [List.flatMap_eq_nil_iff]
  intro f hf
  split
  · unfold findingsOfFunction
    have hno : hasQuadOpInFunction f = false := by
      unfold hasQuadOpInFunction
      simp only [List.any_eq_false, Bool.not_eq_true]
      intro b hb i hi
      unfold instrIsQuadOp
      cases hop : i.op with
      | call c ty args attrs =>
        exact h f hf b hb i hi c ty args attrs hop
      | _ => rfl
    simp [hno]
  · rfl

end AIRLean.Sem.QuadUniform
