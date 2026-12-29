import AIRLean.Sem.MeshCheckDefs

/-!
# Soundness Proofs for Metal Mesh Shader Checks

Proves that every finding reported by `AIRLean.Sem.MeshCheck.findings` corresponds to an actual
mesh intrinsic call in the unconditional entry block `f.blocks[0]` of a mesh function of the
module, EITHER:
- violating its declared `MeshLimits` bound (`mesh-output-oob`), OR
- performing an unconditional entry-block `air.set_primitive_count_mesh` with an SSA argument `r`
  proven to lie in `entryVarying m f tgX tgY tgZ idx` under `tgX * tgY * tgZ > 1`
  (`mesh-prim-count-race`).

Also proves `non_mesh_module_clean`: modules with no mesh functions produce zero findings.
-/

namespace AIRLean.Sem.MeshCheck
open AIRLean.IR

/-- Exact semantic witness that a mesh output intrinsic call has a constant integer operand
violating the declared `MeshLimits` bound. -/
def MeshOobViolates (lim : MeshLimits) (callee : String) (args : List Value) (v : Int) : Prop :=
  (callee = "air.set_position_mesh" ∧
    ∃ arg, args[1]? = some arg ∧ constUnsignedInt? arg = some v ∧
      (v < 0 ∨ v ≥ (lim.maxVertices : Int))) ∨
  (isVertexDataCallee callee = true ∧
    ∃ arg, args[2]? = some arg ∧ constUnsignedInt? arg = some v ∧
      (v < 0 ∨ v ≥ (lim.maxVertices : Int))) ∨
  (isPrimitiveDataCallee callee = true ∧
    ∃ arg, args[2]? = some arg ∧ constUnsignedInt? arg = some v ∧
      (v < 0 ∨ v ≥ (lim.maxPrimitives : Int))) ∨
  (callee = "air.set_index_mesh" ∧
    ((∃ arg, args[1]? = some arg ∧ constUnsignedInt? arg = some v ∧
        (v < 0 ∨ v ≥ (lim.maxIndices : Int))) ∨
     (∃ arg, args[2]? = some arg ∧ constUnsignedInt? arg = some v ∧
        (v < 0 ∨ v ≥ (lim.maxVertices : Int))))) ∨
  (callee = "air.set_primitive_count_mesh" ∧
    ∃ arg, args[1]? = some arg ∧ constUnsignedInt? arg = some v ∧
      (v < 0 ∨ v > (lim.maxPrimitives : Int)))

/-- Genuine semantic soundness predicate for a `MeshFinding` reported on `(m, tgX, tgY, tgZ)`:
the offending call lies strictly in entry block `f.blocks[0]` at instruction index `idx`, and for
`mesh-prim-count-race`, the local register `r` is in `entryVarying m f tgX tgY tgZ idx`. -/
def MeshFindingHolds (m : Module) (tgX tgY tgZ : Nat) (x : MeshFinding) : Prop :=
  ∃ f ∈ m.functions, f.name = x.function ∧
    ∃ lim, limitsForFunction m f.name = some lim ∧
      ∃ b0, f.blocks[0]? = some b0 ∧
        ∃ (idx : Nat) (i : Instr), b0.instrs[idx]? = some i ∧
          i.line = x.line ∧
          ∃ fnTy args attrs, i.op = .call x.callee fnTy args attrs ∧
            (x.kind = "mesh-output-oob" ∨ x.kind = "mesh-prim-count-race") ∧
            (x.kind = "mesh-output-oob" →
              isMeshOutputIntrinsic x.callee = true ∧
              ∃ v, x.indexVal = some v ∧ MeshOobViolates lim x.callee args v) ∧
            (x.kind = "mesh-prim-count-race" →
              tgX * tgY * tgZ > 1 ∧
              x.callee = "air.set_primitive_count_mesh" ∧
              ∃ r ty, args[1]? = some (.local r ty) ∧
                r ∈ entryVarying m f tgX tgY tgZ idx)

private theorem isOutOfBound_strict_true {v : Int} {bound : Nat}
    (h : isOutOfBound v bound true = true) :
    v < 0 ∨ v ≥ (bound : Int) := by
  simp only [isOutOfBound, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

private theorem isOutOfBound_nonstrict_true {v : Int} {bound : Nat}
    (h : isOutOfBound v bound false = true) :
    v < 0 ∨ v > (bound : Int) := by
  simp only [isOutOfBound, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

private theorem checkBoundArg_mem {fnName : String} {line : Nat} {callee : String}
    {arg? : Option Value} {bound : Nat} {strict : Bool} {label : String} {x : MeshFinding}
    (hx : x ∈ checkBoundArg fnName line callee arg? bound strict label) :
    x.function = fnName ∧
    x.line = line ∧
    x.callee = callee ∧
    x.kind = "mesh-output-oob" ∧
    ∃ arg v, arg? = some arg ∧ constUnsignedInt? arg = some v ∧
      x.indexVal = some v ∧ isOutOfBound v bound strict = true := by
  unfold checkBoundArg at hx
  cases harg : arg? with
  | none =>
    simp [harg] at hx
  | some arg =>
    cases hval : constUnsignedInt? arg with
    | none =>
      simp [harg, hval] at hx
    | some v =>
      simp only [harg, Option.bind_some, hval] at hx
      split at hx
      · next hoob =>
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨rfl, rfl, rfl, rfl, arg, v, rfl, hval, rfl, hoob⟩
      · simp at hx

private theorem checkMeshCallOob_sound {fnName : String} {lim : MeshLimits} {i : Instr}
    {x : MeshFinding} (hx : x ∈ checkMeshCallOob fnName lim i) :
    x.function = fnName ∧
    x.line = i.line ∧
    x.kind = "mesh-output-oob" ∧
    isMeshOutputIntrinsic x.callee = true ∧
    ∃ fnTy args attrs, i.op = .call x.callee fnTy args attrs ∧
      ∃ v, x.indexVal = some v ∧ MeshOobViolates lim x.callee args v := by
  unfold checkMeshCallOob at hx
  cases hop : i.op with
  | call callee fnTy args attrs =>
    simp only [hop] at hx
    by_cases h1 : callee = "air.set_position_mesh"
    · simp only [h1, beq_self_eq_true, ↓reduceIte] at hx
      obtain ⟨hfn, hln, hcal, hkind, arg, v, harg, hcu, hidx, hoob⟩ := checkBoundArg_mem hx
      refine ⟨hfn, hln, hkind, ?_, fnTy, args, attrs, ?_, v, hidx, ?_⟩
      · simp [hcal, isMeshOutputIntrinsic]
      · simp [hcal, h1]
      · exact Or.inl ⟨hcal, arg, harg, hcu, isOutOfBound_strict_true hoob⟩
    · have h1b : (callee == "air.set_position_mesh") = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h2 : isVertexDataCallee callee = true
      · simp only [h2, ↓reduceIte] at hx
        obtain ⟨hfn, hln, hcal, hkind, arg, v, harg, hcu, hidx, hoob⟩ := checkBoundArg_mem hx
        refine ⟨hfn, hln, hkind, ?_, fnTy, args, attrs, ?_, v, hidx, ?_⟩
        · simp [hcal, isMeshOutputIntrinsic, h2]
        · simp [hcal]
        · exact Or.inr (Or.inl ⟨hcal ▸ h2, arg, harg, hcu, isOutOfBound_strict_true hoob⟩)
      · have h2b : isVertexDataCallee callee = false := Bool.eq_false_iff.mpr h2
        simp only [h2b, Bool.false_eq_true, ↓reduceIte] at hx
        by_cases h3 : isPrimitiveDataCallee callee = true
        · simp only [h3, ↓reduceIte] at hx
          obtain ⟨hfn, hln, hcal, hkind, arg, v, harg, hcu, hidx, hoob⟩ := checkBoundArg_mem hx
          refine ⟨hfn, hln, hkind, ?_, fnTy, args, attrs, ?_, v, hidx, ?_⟩
          · simp [hcal, isMeshOutputIntrinsic, h3]
          · simp [hcal]
          · exact Or.inr (Or.inr (Or.inl ⟨hcal ▸ h3, arg, harg, hcu, isOutOfBound_strict_true hoob⟩))
        · have h3b : isPrimitiveDataCallee callee = false := Bool.eq_false_iff.mpr h3
          simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases h4 : callee = "air.set_index_mesh"
          · simp only [h4, beq_self_eq_true, ↓reduceIte, List.mem_append] at hx
            cases hx with
            | inl hslot =>
              obtain ⟨hfn, hln, hcal, hkind, arg, v, harg, hcu, hidx, hoob⟩ := checkBoundArg_mem hslot
              refine ⟨hfn, hln, hkind, ?_, fnTy, args, attrs, ?_, v, hidx, ?_⟩
              · simp [hcal, isMeshOutputIntrinsic]
              · simp [hcal, h4]
              · exact Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hcal, Or.inl ⟨arg, harg, hcu, isOutOfBound_strict_true hoob⟩⟩)))
            | inr hvidx =>
              obtain ⟨hfn, hln, hcal, hkind, arg, v, harg, hcu, hidx, hoob⟩ := checkBoundArg_mem hvidx
              refine ⟨hfn, hln, hkind, ?_, fnTy, args, attrs, ?_, v, hidx, ?_⟩
              · simp [hcal, isMeshOutputIntrinsic]
              · simp [hcal, h4]
              · exact Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hcal, Or.inr ⟨arg, harg, hcu, isOutOfBound_strict_true hoob⟩⟩)))
          · have h4b : (callee == "air.set_index_mesh") = false := beq_false_of_ne h4
            simp only [h4b, Bool.false_eq_true, ↓reduceIte] at hx
            by_cases h5 : callee = "air.set_primitive_count_mesh"
            · simp only [h5, beq_self_eq_true, ↓reduceIte] at hx
              obtain ⟨hfn, hln, hcal, hkind, arg, v, harg, hcu, hidx, hoob⟩ := checkBoundArg_mem hx
              refine ⟨hfn, hln, hkind, ?_, fnTy, args, attrs, ?_, v, hidx, ?_⟩
              · simp [hcal, isMeshOutputIntrinsic]
              · simp [hcal, h5]
              · exact Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨hcal, arg, harg, hcu, isOutOfBound_nonstrict_true hoob⟩)))
            · have h5b : (callee == "air.set_primitive_count_mesh") = false := beq_false_of_ne h5
              simp only [h5b, Bool.false_eq_true, ↓reduceIte] at hx
              simp at hx
  | _ =>
    simp [hop] at hx

private theorem scanEntryOobAux_sound {fnName : String} {lim : MeshLimits}
    {instrs : Array Instr} :
    ∀ (fuel idx : Nat) {x : MeshFinding},
      x ∈ scanEntryOobAux fnName lim instrs fuel idx →
      ∃ (k : Nat) (i : Instr), instrs[k]? = some i ∧ x ∈ checkMeshCallOob fnName lim i := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx x hx
    cases hx
  | succ k ih =>
    intro idx x hx
    unfold scanEntryOobAux at hx
    cases hget : instrs[idx]? with
    | none => simp [hget] at hx
    | some i =>
      simp only [hget] at hx
      split at hx
      · cases hx
      · simp only [List.mem_append] at hx
        rcases hx with hhit | hrest
        · exact ⟨idx, i, hget, hhit⟩
        · exact ih (idx + 1) hrest

private theorem take_succ_of_array_getElem?_eq_some {α : Type} {a : Array α} {idx : Nat} {v : α}
    (h : a[idx]? = some v) :
    a.toList.take (idx + 1) = a.toList.take idx ++ [v] := by
  have hl : a.toList[idx]? = some v := by simpa using h
  rw [List.take_add_one, hl, Option.toList_some]

private theorem scanEntryPrimCountRaceAux_sound {fnName : String} {lim : MeshLimits}
    {totalThreads : Nat} {instrs : Array Instr} {init : List String} :
    ∀ (fuel idx : Nat) (varying : List String),
      varying = (instrs.toList.take idx).foldl updateVarying init →
      ∀ {x : MeshFinding},
        x ∈ scanEntryPrimCountRaceAux fnName lim totalThreads instrs fuel idx varying →
        ∃ k i, instrs[k]? = some i ∧
          x.function = fnName ∧
          i.line = x.line ∧
          x.kind = "mesh-prim-count-race" ∧
          x.callee = "air.set_primitive_count_mesh" ∧
          ∃ fnTy args attrs, i.op = .call "air.set_primitive_count_mesh" fnTy args attrs ∧
            ∃ r ty, args[1]? = some (.local r ty) ∧
              r ∈ (instrs.toList.take k).foldl updateVarying init := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx varying _ x hx
    cases hx
  | succ k ih =>
    intro idx varying hvar x hx
    unfold scanEntryPrimCountRaceAux at hx
    cases hget : instrs[idx]? with
    | none => simp [hget] at hx
    | some i =>
      simp only [hget] at hx
      split at hx
      · cases hx
      · simp only [List.mem_append] at hx
        cases hx with
        | inl hhit =>
          cases hop : i.op with
          | call callee fnTy args attrs =>
            simp only [hop] at hhit
            split at hhit
            · next hcal =>
              have hcalEq : callee = "air.set_primitive_count_mesh" := eq_of_beq hcal
              cases ha1 : args[1]? with
              | none => simp [ha1] at hhit
              | some a1 =>
                cases a1 with
                | «local» r ty =>
                  simp only [ha1] at hhit
                  split at hhit
                  · next hmem =>
                    simp only [List.mem_singleton] at hhit
                    subst hhit
                    have hrMem : r ∈ varying := List.contains_iff_mem.mp hmem
                    rw [hvar] at hrMem
                    exact ⟨idx, i, hget, rfl, rfl, rfl, rfl,
                      fnTy, args, attrs, by simp [hop, hcalEq], r, ty, ha1, hrMem⟩
                  · simp at hhit
                | _ => simp [ha1] at hhit
            · simp at hhit
          | _ => simp [hop] at hhit
        | inr hrest =>
          have hvarNext : updateVarying varying i =
              (instrs.toList.take (idx + 1)).foldl updateVarying init := by
            rw [take_succ_of_array_getElem?_eq_some hget, List.foldl_append, List.foldl_cons,
              List.foldl_nil, ← hvar]
          exact ih (idx + 1) (updateVarying varying i) hvarNext hrest

private theorem checkEntryOob_sound {f : Function} {lim : MeshLimits} {x : MeshFinding}
    (hx : x ∈ checkEntryOob f lim) :
    ∃ b0, f.blocks[0]? = some b0 ∧
      ∃ (idx : Nat) (i : Instr), b0.instrs[idx]? = some i ∧ x ∈ checkMeshCallOob f.name lim i := by
  unfold checkEntryOob at hx
  cases hb0 : f.blocks[0]? with
  | none => simp [hb0] at hx
  | some b0 =>
    simp only [hb0] at hx
    obtain ⟨idx, i, hget, hcall⟩ := scanEntryOobAux_sound b0.instrs.size 0 hx
    exact ⟨b0, rfl, idx, i, hget, hcall⟩

private theorem checkEntryPrimCountRace_sound {m : Module} {f : Function} {lim : MeshLimits}
    {tgX tgY tgZ : Nat} {x : MeshFinding}
    (hx : x ∈ checkEntryPrimCountRace m f lim tgX tgY tgZ) :
    tgX * tgY * tgZ > 1 ∧
    ∃ b0, f.blocks[0]? = some b0 ∧
      ∃ (idx : Nat) (i : Instr), b0.instrs[idx]? = some i ∧
        x.function = f.name ∧
        i.line = x.line ∧
        x.kind = "mesh-prim-count-race" ∧
        x.callee = "air.set_primitive_count_mesh" ∧
        ∃ fnTy args attrs, i.op = .call "air.set_primitive_count_mesh" fnTy args attrs ∧
          ∃ r ty, args[1]? = some (.local r ty) ∧
            r ∈ entryVarying m f tgX tgY tgZ idx := by
  unfold checkEntryPrimCountRace at hx
  dsimp only at hx
  split at hx
  · simp at hx
  · next hgt =>
    have htt : tgX * tgY * tgZ > 1 := Nat.lt_of_not_le hgt
    cases hb0 : f.blocks[0]? with
    | none => simp [hb0] at hx
    | some b0 =>
      simp only [hb0] at hx
      split at hx
      · simp at hx
      · obtain ⟨idx, i, hget, hfn, hln, hkind, hcal, fnTy, args, attrs, hop, r, ty, ha1, hvar⟩ :=
          scanEntryPrimCountRaceAux_sound (init := threadIndexParams m f tgX tgY tgZ)
            b0.instrs.size 0 (threadIndexParams m f tgX tgY tgZ) (by simp) hx
        have hev : entryVarying m f tgX tgY tgZ idx =
            (b0.instrs.toList.take idx).foldl updateVarying (threadIndexParams m f tgX tgY tgZ) := by
          simp [entryVarying, hb0]
        rw [← hev] at hvar
        exact ⟨htt, b0, rfl, idx, i, hget, hfn, hln, hkind, hcal, fnTy, args, attrs, hop,
          r, ty, ha1, hvar⟩

/-- Every finding reported by `findings` is backed by an actual mesh intrinsic call in the
unconditional entry block `f.blocks[0]` of a mesh function of `m` violating its declared
`MeshLimits` or racing unconditionally on `set_primitive_count_mesh` with an SSA value proven
to lie in `entryVarying m f tgX tgY tgZ idx` under `tgX * tgY * tgZ > 1`. -/
theorem findings_sound (m : Module) (tgX tgY tgZ : Nat) (x : MeshFinding)
    (hx : x ∈ findings m tgX tgY tgZ) :
    MeshFindingHolds m tgX tgY tgZ x := by
  unfold findings at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨f, hf, hxf⟩ := hx
  unfold checkFunction at hxf
  cases hlim : limitsForFunction m f.name with
  | none => simp [hlim] at hxf
  | some lim =>
    simp only [hlim, List.mem_append] at hxf
    cases hxf with
    | inl hoob =>
      obtain ⟨b0, hb0, idx, i, hget, hxi⟩ := checkEntryOob_sound hoob
      obtain ⟨hfn, hln, hkind, hintr, fnTy, args, attrs, hop, v, hidx, hviol⟩ :=
        checkMeshCallOob_sound hxi
      refine ⟨f, hf, hfn.symm, lim, hlim, b0, hb0, idx, i, hget, hln.symm, fnTy, args, attrs, hop,
        Or.inl hkind, ?_, ?_⟩
      · intro _
        exact ⟨hintr, v, hidx, hviol⟩
      · intro hcontra
        rw [hkind] at hcontra
        exact absurd hcontra (by decide)
    | inr hrace =>
      obtain ⟨htt, b0, hb0, idx, i, hget, hfn, hln, hkind, hcal, fnTy, args, attrs, hop,
        r, ty, ha1, hvar⟩ := checkEntryPrimCountRace_sound hrace
      refine ⟨f, hf, hfn.symm, lim, hlim, b0, hb0, idx, i, hget, hln, fnTy, args, attrs, ?_,
        Or.inr hkind, ?_, ?_⟩
      · rw [hcal]; exact hop
      · intro hcontra
        rw [hkind] at hcontra
        exact absurd hcontra (by decide)
      · intro _
        exact ⟨htt, hcal, r, ty, ha1, hvar⟩

/-- Modules with no mesh functions (where `limitsForFunction` returns `none` for every function)
always produce an empty findings list. -/
theorem non_mesh_module_clean (m : Module) (tgX tgY tgZ : Nat)
    (h : ∀ f ∈ m.functions, limitsForFunction m f.name = none) :
    findings m tgX tgY tgZ = [] := by
  unfold findings
  rw [List.flatMap_eq_nil_iff]
  intro f hf
  simp [checkFunction, h f hf]

end AIRLean.Sem.MeshCheck
