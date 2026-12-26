import AIRLean.IR.ReduceDefs
import AIRLean.IR.WF
import AIRLean.IR.ProofUtil

/-!
# Lean-Verified AIR Backward-Slice & CFG Delta-Debugger (`IR/Reduce.lean`)
-/

namespace AIRLean.IR.Reduce
open AIRLean.IR AIRLean.IR.WF AIRLean.IR.ProofUtil

private theorem filterInstrsWithIdx_go_toList (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    ∀ rem i acc,
      (filterInstrsWithIdx.go i rem arr keepIdx acc).toList =
        acc.toList ++ (List.range rem).filterMap fun k =>
          if h : i + k < arr.size then if keepIdx (i + k) arr[i + k] then some arr[i + k] else none
          else none
  | 0, _, acc => by simp [filterInstrsWithIdx.go]
  | r + 1, i, acc => by
    unfold filterInstrsWithIdx.go
    by_cases hi : i < arr.size
    · simp only [hi, ↓reduceDIte]
      rw [filterInstrsWithIdx_go_toList arr keepIdx r (i + 1), List.range_succ_eq_map,
        List.filterMap_cons, List.filterMap_map]
      have hcongr :
          (fun k => if h : i + 1 + k < arr.size then if keepIdx (i + 1 + k) arr[i + 1 + k] then some arr[i + 1 + k] else none else none) =
          ((fun k => if h : i + k < arr.size then if keepIdx (i + k) arr[i + k] then some arr[i + k] else none else none) ∘ (· + 1)) := by
        funext k; simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 k]
      rw [hcongr]; cases hk : keepIdx i arr[i] <;> simp [hi, hk, Array.toList_push]
    · simp only [hi, ↓reduceDIte]
      have hnil : (List.range (r + 1)).filterMap (fun k =>
          if h : i + k < arr.size then if keepIdx (i + k) arr[i + k] then some arr[i + k] else none else none) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro k _
        have : ¬ i + k < arr.size := by omega
        simp [this]
      simp [hnil]

private theorem filterInstrsWithIdx_toList (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    (filterInstrsWithIdx arr keepIdx).toList =
      (List.range arr.size).filterMap fun j =>
        if h : j < arr.size then if keepIdx j arr[j] then some arr[j] else none else none := by
  simpa [filterInstrsWithIdx] using filterInstrsWithIdx_go_toList arr keepIdx arr.size 0 #[]

private theorem filterInstrsWithIdx_size_le (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    (filterInstrsWithIdx arr keepIdx).size ≤ arr.size := by
  rw [← Array.length_toList, filterInstrsWithIdx_toList]
  exact Nat.le_trans (List.length_filterMap_le ..) (by simp)

private theorem filterInstrsWithIdx_mem_of_keep (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (j : Nat) (hj : j < arr.size) (hkeep : keepIdx j arr[j] = true) :
    arr[j] ∈ (filterInstrsWithIdx arr keepIdx).toList := by
  rw [filterInstrsWithIdx_toList, List.mem_filterMap]
  exact ⟨j, List.mem_range.mpr hj, by simp [hj, hkeep]⟩

private theorem filterInstrsWithIdx_subset (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (x : Instr) (hx : x ∈ (filterInstrsWithIdx arr keepIdx).toList) :
    x ∈ arr.toList := by
  rw [filterInstrsWithIdx_toList, List.mem_filterMap] at hx
  obtain ⟨j, _, hj⟩ := hx
  split at hj
  · split at hj
    · exact (Option.some.inj hj) ▸ Array.getElem_mem_toList ‹_›
    · cases hj
  · cases hj

private theorem filterInstrsWithIdx_back_eq (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (hne : arr.isEmpty = false)
    (hkeep : keepIdx (arr.size - 1) arr[arr.size - 1]! = true) :
    (filterInstrsWithIdx arr keepIdx).back? = arr.back? := by
  cases hsz : arr.size with
  | zero => simp [Array.isEmpty, hsz] at hne
  | succ m =>
    have hkeep' : keepIdx m arr[m] = true := by
      rw [getElem!_pos arr (arr.size - 1) (by omega)] at hkeep
      simpa [hsz] using hkeep
    rw [← Array.getLast?_toList, filterInstrsWithIdx_toList,
      show List.range arr.size = List.range m ++ [m] by rw [hsz, List.range_succ],
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    simp [hkeep', Array.back?, hsz]

/-- **Theorem `backwardSlice_preserves_target`**: the target instruction at `(targetBlock, targetIdx)`
is always retained in the sliced block. -/
theorem backwardSlice_preserves_target (f : Function) (targetBlock : String) (targetIdx : Nat)
    (bi : Nat) (hbi : bi < f.blocks.size)
    (hlbl : f.blocks[bi].label = targetBlock)
    (htgt : targetIdx < f.blocks[bi].instrs.size) :
    let sliced := backwardSlice f targetBlock targetIdx
    ∃ (hbi' : bi < sliced.blocks.size),
      sliced.blocks[bi].label = targetBlock ∧
      f.blocks[bi].instrs[targetIdx] ∈ sliced.blocks[bi].instrs.toList := by
  refine ⟨by simp [backwardSlice, filterBlocksKeepingLast, hbi], by simp [backwardSlice, filterBlocksKeepingLast, hlbl], ?_⟩
  simp only [backwardSlice, filterBlocksKeepingLast, Array.getElem_map]
  exact filterInstrsWithIdx_mem_of_keep _ _ targetIdx htgt (by simp [hlbl])

private theorem fnInstrCount_map_le (f : Function) (g : Block → Block)
    (hle : ∀ b ∈ f.blocks.toList, (g b).instrs.size ≤ b.instrs.size) :
    fnInstrCount { f with blocks := f.blocks.map g } ≤ fnInstrCount f := by
  unfold fnInstrCount; rw [Array.toList_map, List.foldl_map]
  exact foldl_add_le hle (Nat.le_refl 0)

/-- **Theorem `reduceStep_monotone_size`**: every verified reduction step never increases `fnInstrCount f`. -/
theorem reduceStep_monotone_size (step : ReduceStep) (f : Function) :
    fnInstrCount (reduceStep step f) ≤ fnInstrCount f := by
  cases step with
  | backwardSlice _ _ | elimDead _ =>
    exact fnInstrCount_map_le f _ fun b _ => filterInstrsWithIdx_size_le b.instrs _
  | simplifyBranches => exact fnInstrCount_map_le f _ fun b _ => by simp

private theorem hasBlock_map_same_label (f : Function) (g : Block → Block)
    (hlbl : ∀ b, (g b).label = b.label) (tgt : String) :
    hasBlock { f with blocks := f.blocks.map g } tgt = hasBlock f tgt := by
  simp only [hasBlock, Array.any_map]; congr 1; funext b; simp [hlbl b]

private theorem simplifyInstrBranch_isTerminator (ins : Instr) :
    isTerminator (simplifyInstrBranch ins).op = isTerminator ins.op := by
  unfold simplifyInstrBranch
  cases hop : ins.op <;> simp only [hop] <;> try rfl
  split
  · simp [isTerminator]
  · split <;> simp [isTerminator, hop]

private theorem simplifyInstrBranch_targets_sub (ins : Instr) (tgt : String)
    (h : tgt ∈ targets (simplifyInstrBranch ins).op) :
    tgt ∈ targets ins.op := by
  unfold simplifyInstrBranch at h
  cases hop : ins.op <;> simp only [hop] at h ⊢ <;> try exact h
  split at h
  · simp [targets] at h ⊢; exact Or.inl h
  · split at h
    · split at h <;> simp [targets] at h ⊢ <;> grind
    · simpa [hop] using h

private theorem array_not_empty_of_back?_some {α : Type} {arr : Array α} {x : α}
    (h : arr.back? = some x) : arr.isEmpty = false := by
  cases hemp : arr.isEmpty with
  | false => rfl
  | true => simp [Array.isEmpty_iff.mp hemp, Array.back?] at h

private theorem mapBlocks_preserves_wfCFG (f : Function) (g : Block → Block)
    (hwf : wfCFG f = true) (hlbl : ∀ b, (g b).label = b.label)
    (hblk : ∀ b ∈ f.blocks.toList,
      (∃ last, b.instrs.back? = some last ∧ isTerminator last.op = true) →
      (∀ ins ∈ b.instrs.toList, ∀ tgt ∈ targets ins.op, hasBlock f tgt = true) →
      (∃ last, (g b).instrs.back? = some last ∧ isTerminator last.op = true) ∧
      (∀ ins ∈ (g b).instrs.toList, ∀ tgt ∈ targets ins.op, hasBlock f tgt = true)) :
    wfCFG { f with blocks := f.blocks.map g } = true := by
  have hsound := wfCFG_terminators_sound hwf
  unfold wfCFG; rw [Array.all_eq_true_iff_forall_mem]
  intro b' hb'; rcases Array.mem_map.mp hb' with ⟨b, hb, rfl⟩
  have hbL := Array.mem_toList_iff.mpr hb
  obtain ⟨⟨last', hlast', hterm'⟩, htgts'⟩ := hblk b hbL (hsound b hbL).1 (hsound b hbL).2
  simp only [Bool.and_eq_true, hlast', Option.any_some, hterm',
    Array.all_eq_true_iff_forall_mem, List.all_eq_true, true_and]
  intro ins hins tgt htgt
  rw [hasBlock_map_same_label f g hlbl tgt]
  exact htgts' ins (Array.mem_toList_iff.mpr hins) tgt htgt

private theorem filterBlocksKeepingLast_preserves_wfCFG (f : Function) (keep : Block → Nat → Instr → Bool)
    (hwf : wfCFG f = true) :
    wfCFG (filterBlocksKeepingLast f keep) = true :=
  mapBlocks_preserves_wfCFG f _ hwf (fun _ => rfl) fun b _ ⟨last, hlast, hterm⟩ htgts =>
    ⟨⟨last, by rw [filterInstrsWithIdx_back_eq b.instrs _ (array_not_empty_of_back?_some hlast) (by simp)]; exact hlast, hterm⟩,
     fun ins hins tgt htgt => htgts ins (filterInstrsWithIdx_subset b.instrs _ ins hins) tgt htgt⟩

/-- **Theorem `reduceStep_preserves_wfCFG`**: `IR.WF.wfCFG` is preserved across all reduction steps. -/
theorem reduceStep_preserves_wfCFG (step : ReduceStep) (f : Function)
    (hwf : wfCFG f = true) :
    wfCFG (reduceStep step f) = true := by
  cases step with
  | backwardSlice _ _ | elimDead _ => exact filterBlocksKeepingLast_preserves_wfCFG f _ hwf
  | simplifyBranches =>
    refine mapBlocks_preserves_wfCFG f _ hwf (fun _ => rfl) fun b _ ⟨last, hlast, hterm⟩ htgts => ⟨?_, ?_⟩
    · refine ⟨simplifyInstrBranch last, ?_, by rw [simplifyInstrBranch_isTerminator]; exact hterm⟩
      simp only [Array.back?, Array.size_map, Array.getElem?_map]
      simp only [Array.back?] at hlast; rw [hlast]; rfl
    · intro ins' hins' tgt htgt
      rcases Array.mem_map.mp (Array.mem_toList_iff.mp hins') with ⟨ins, hins, rfl⟩
      exact htgts ins (Array.mem_toList_iff.mpr hins) tgt (simplifyInstrBranch_targets_sub ins tgt htgt)

end AIRLean.IR.Reduce
