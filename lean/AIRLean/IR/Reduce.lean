import AIRLean.IR.ReduceDefs
import AIRLean.IR.WF

/-!
# Lean-Verified AIR Backward-Slice & CFG Delta-Debugger (`IR/Reduce.lean`)

Implements total, fuel-bounded (zero `partial def`) structural reductions on `AIRLean.IR.Function`
used for bug-witness minimization and delta-debugging:
* **Def-use analysis** (`valueUses`, `opUses`, `instrUses`).
* **Backward def-use slicing** (`backwardSlice`): starting from a target instruction `(targetBlock,
  targetIdx)` plus all block terminators (preserving CFG validity), computes the fixpoint of
  transitively required SSA definitions and drops unrelated non-terminator instructions.
* **Dead pure-instruction elimination** (`elimDeadInstrs`): drops unused side-effect-free
  instructions while preserving terminators, memory/atomic/call side effects, and `keepVars`.
* **Constant branch simplification** (`simplifyBranches`): folds `.condbr (.int _ c) t f` to `.br t`
  or `.br f`, and folds `.condbr _ t t` to `.br t`.

## Headline Theorems
* `backwardSlice_preserves_target`: the target instruction at `(targetBlock, targetIdx)` is always
  retained in the sliced block.
* `reduceStep_monotone_size`: every reduction step never increases total instruction count
  (`fnInstrCount (reduceStep step f) ≤ fnInstrCount f`).
* `backwardSlice_preserves_wfCFG`, `simplifyBranches_preserves_wfCFG`, `reduceStep_preserves_wfCFG`:
  structural CFG well-formedness (`IR.WF.wfCFG`) is preserved across all reduction steps.
-/

namespace AIRLean.IR.Reduce

open AIRLean.IR
open AIRLean.IR.WF

private theorem foldl_add_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    ∀ init1 init2, init1 ≤ init2 →
      xs.foldl (fun acc x => acc + f x) init1 ≤ xs.foldl (fun acc x => acc + g x) init2 := by
  induction xs with
  | nil => intro _ _ hi; exact hi
  | cons x rest ih =>
    intro init1 init2 hi
    simp only [List.foldl_cons]
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) (init1 + f x) (init2 + g x) (by omega)

/-! ## Helper Lemmas & Headline Proved Theorems -/

private theorem filterInstrsWithIdx_go_size_le (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    ∀ rem i acc, (filterInstrsWithIdx.go i rem arr keepIdx acc).size ≤ acc.size + rem := by
  intro rem
  induction rem with
  | zero => intro i acc; simp [filterInstrsWithIdx.go]
  | succ r ih =>
    intro i acc
    unfold filterInstrsWithIdx.go
    split
    · rename_i hi
      dsimp only
      split
      · have h := ih (i + 1) (acc.push arr[i])
        simp only [Array.size_push] at h
        omega
      · have h := ih (i + 1) acc
        omega
    · omega

private theorem filterInstrsWithIdx_size_le (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    (filterInstrsWithIdx arr keepIdx).size ≤ arr.size := by
  have h := filterInstrsWithIdx_go_size_le arr keepIdx arr.size 0 #[]
  simpa [filterInstrsWithIdx] using h

private theorem filterInstrsWithIdx_go_mem_of_acc (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (x : Instr) :
    ∀ rem i acc, x ∈ acc.toList →
      x ∈ (filterInstrsWithIdx.go i rem arr keepIdx acc).toList := by
  intro rem
  induction rem with
  | zero => intro i acc hx; exact hx
  | succ r ih =>
    intro i acc hx
    unfold filterInstrsWithIdx.go
    split
    · dsimp only
      split
      · apply ih (i + 1) (acc.push _)
        rw [Array.toList_push, List.mem_append]
        exact Or.inl hx
      · exact ih (i + 1) acc hx
    · exact hx

private theorem filterInstrsWithIdx_go_mem_of_keep (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    ∀ rem i acc (j : Nat) (hj : j < arr.size),
      i ≤ j → j < i + rem → keepIdx j arr[j] = true →
      arr[j] ∈ (filterInstrsWithIdx.go i rem arr keepIdx acc).toList := by
  intro rem
  induction rem with
  | zero => intro i acc j _ h1 h2 _; omega
  | succ r ih =>
    intro i acc j hj hle hlt hkeep
    unfold filterInstrsWithIdx.go
    have hi : i < arr.size := by omega
    simp only [hi, ↓reduceDIte]
    by_cases hij : j = i
    · subst hij
      simp only [hkeep, ↓reduceIte]
      apply filterInstrsWithIdx_go_mem_of_acc
      rw [Array.toList_push, List.mem_append]
      exact Or.inr (List.mem_singleton.mpr rfl)
    · split
      · exact ih (i + 1) (acc.push arr[i]) j hj (by omega) (by omega) hkeep
      · exact ih (i + 1) acc j hj (by omega) (by omega) hkeep

private theorem filterInstrsWithIdx_mem_of_keep (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (j : Nat) (hj : j < arr.size) (hkeep : keepIdx j arr[j] = true) :
    arr[j] ∈ (filterInstrsWithIdx arr keepIdx).toList :=
  filterInstrsWithIdx_go_mem_of_keep arr keepIdx arr.size 0 #[] j hj (Nat.zero_le _) (by omega) hkeep

private theorem filterInstrsWithIdx_go_subset (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    ∀ rem i acc x,
      x ∈ (filterInstrsWithIdx.go i rem arr keepIdx acc).toList →
      x ∈ acc.toList ∨ x ∈ arr.toList := by
  intro rem
  induction rem with
  | zero => intro i acc x hx; exact Or.inl hx
  | succ r ih =>
    intro i acc x hx
    unfold filterInstrsWithIdx.go at hx
    split at hx
    · rename_i hi
      dsimp only at hx
      split at hx
      · rcases ih (i + 1) (acc.push arr[i]) x hx with hacc | harr
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hacc
          rcases hacc with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr (Array.getElem_mem_toList hi)
        · exact Or.inr harr
      · exact ih (i + 1) acc x hx
    · exact Or.inl hx

private theorem filterInstrsWithIdx_subset (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (x : Instr) (hx : x ∈ (filterInstrsWithIdx arr keepIdx).toList) :
    x ∈ arr.toList := by
  rcases filterInstrsWithIdx_go_subset arr keepIdx arr.size 0 #[] x hx with h0 | harr
  · simp at h0
  · exact harr

private theorem filterInstrsWithIdx_go_last (arr : Array Instr) (keepIdx : Nat → Instr → Bool) :
    ∀ rem i acc,
      rem > 0 → i + rem = arr.size →
      keepIdx (arr.size - 1) arr[arr.size - 1]! = true →
      (filterInstrsWithIdx.go i rem arr keepIdx acc).back? = some arr[arr.size - 1]! := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro i acc _ hsum hkeep
    unfold filterInstrsWithIdx.go
    have hi : i < arr.size := by omega
    simp only [hi, ↓reduceDIte]
    cases r with
    | zero =>
      have hiLast : i = arr.size - 1 := by omega
      have hget : arr[i] = arr[arr.size - 1]! := by
        simp [hiLast, getElem!_pos arr (arr.size - 1) (by omega)]
      rw [hget, hiLast, hkeep]
      simp [filterInstrsWithIdx.go, Array.back?_push]
    | succ r' =>
      split
      · exact ih (i + 1) (acc.push arr[i]) (by omega) (by omega) hkeep
      · exact ih (i + 1) acc (by omega) (by omega) hkeep

private theorem filterInstrsWithIdx_back_eq (arr : Array Instr) (keepIdx : Nat → Instr → Bool)
    (hne : arr.isEmpty = false)
    (hkeep : keepIdx (arr.size - 1) arr[arr.size - 1]! = true) :
    (filterInstrsWithIdx arr keepIdx).back? = arr.back? := by
  have hpos : 0 < arr.size := by
    cases hsz : arr.size with
    | zero => simp [Array.isEmpty, hsz] at hne
    | succ _ => omega
  have hgo := filterInstrsWithIdx_go_last arr keepIdx arr.size 0 #[] hpos (by omega) hkeep
  rw [filterInstrsWithIdx, hgo]
  simp [Array.back?, getElem!_pos arr (arr.size - 1) (by omega)]

/-- **Theorem `backwardSlice_preserves_target`**: if block `b` in `f` has label `targetBlock` and
`targetIdx < b.instrs.size`, then the corresponding sliced block in `backwardSlice f targetBlock
targetIdx` still contains the exact target instruction `b.instrs[targetIdx]`. -/
theorem backwardSlice_preserves_target (f : Function) (targetBlock : String) (targetIdx : Nat)
    (bi : Nat) (hbi : bi < f.blocks.size)
    (hlbl : f.blocks[bi].label = targetBlock)
    (htgt : targetIdx < f.blocks[bi].instrs.size) :
    let sliced := backwardSlice f targetBlock targetIdx
    ∃ (hbi' : bi < sliced.blocks.size),
      sliced.blocks[bi].label = targetBlock ∧
      f.blocks[bi].instrs[targetIdx] ∈ sliced.blocks[bi].instrs.toList := by
  intro sliced
  have hsz : sliced.blocks.size = f.blocks.size := by
    simp [sliced, backwardSlice]
  refine ⟨by omega, ?_, ?_⟩
  · simp [sliced, backwardSlice, hlbl]
  · simp only [sliced, backwardSlice, Array.getElem_map]
    apply filterInstrsWithIdx_mem_of_keep _ _ targetIdx htgt
    simp [hlbl]

/-- **Theorem `reduceStep_monotone_size`**: every verified reduction step (`backwardSlice`,
`elimDead`, `simplifyBranches`) is size-monotone — it never increases `fnInstrCount f`. -/
theorem reduceStep_monotone_size (step : ReduceStep) (f : Function) :
    fnInstrCount (reduceStep step f) ≤ fnInstrCount f := by
  cases step with
  | backwardSlice blk idx =>
    unfold reduceStep backwardSlice fnInstrCount
    rw [Array.toList_map, List.foldl_map]
    exact foldl_add_le f.blocks.toList
      (fun b => (filterInstrsWithIdx b.instrs _).size)
      (fun b => b.instrs.size)
      (fun b _ => filterInstrsWithIdx_size_le b.instrs _)
      0 0 (Nat.le_refl 0)
  | elimDead keepVars =>
    unfold reduceStep elimDeadInstrs fnInstrCount
    rw [Array.toList_map, List.foldl_map]
    exact foldl_add_le f.blocks.toList
      (fun b => (filterInstrsWithIdx b.instrs _).size)
      (fun b => b.instrs.size)
      (fun b _ => filterInstrsWithIdx_size_le b.instrs _)
      0 0 (Nat.le_refl 0)
  | simplifyBranches =>
    unfold reduceStep simplifyBranches fnInstrCount
    rw [Array.toList_map, List.foldl_map]
    exact foldl_add_le f.blocks.toList
      (fun b => (b.instrs.map simplifyInstrBranch).size)
      (fun b => b.instrs.size)
      (fun b _ => by simp)
      0 0 (Nat.le_refl 0)

private theorem hasBlock_map_same_label (f : Function) (g : Block → Block)
    (hlbl : ∀ b, (g b).label = b.label) (tgt : String) :
    hasBlock { f with blocks := f.blocks.map g } tgt = hasBlock f tgt := by
  unfold hasBlock
  simp only [Array.any_map]
  congr 1
  funext b
  simp [hlbl b]

private theorem simplifyInstrBranch_isTerminator (ins : Instr) :
    isTerminator (simplifyInstrBranch ins).op = isTerminator ins.op := by
  unfold simplifyInstrBranch
  cases hop : ins.op with
  | condbr c t f =>
    by_cases htf : (t == f) = true
    · simp [htf, isTerminator]
    · simp only [htf, Bool.false_eq_true, ↓reduceIte]
      cases c with
      | int _ v =>
        by_cases hv : (v == 0) = true
        · simp [hv, isTerminator]
        · simp [hv, isTerminator]
      | _ => simp [hop, isTerminator]
  | _ => simp [hop]

private theorem simplifyInstrBranch_targets_sub (ins : Instr) (tgt : String)
    (h : tgt ∈ targets (simplifyInstrBranch ins).op) :
    tgt ∈ targets ins.op := by
  unfold simplifyInstrBranch at h
  cases hop : ins.op with
  | condbr c t f =>
    simp only [hop] at h ⊢
    split at h
    · simp [targets] at h ⊢; exact Or.inl h
    · cases hc : c with
      | int ty v =>
        simp only [hc] at h
        split at h
        · simp [targets] at h ⊢; exact Or.inr h
        · simp [targets] at h ⊢; exact Or.inl h
      | _ =>
        simp only [hc, hop] at h
        exact h
  | _ =>
    simp only [hop] at h ⊢
    exact h

private theorem array_not_empty_of_back?_some {α : Type} {arr : Array α} {x : α}
    (h : arr.back? = some x) : arr.isEmpty = false := by
  cases hemp : arr.isEmpty
  · rfl
  · have hEq : arr = #[] := Array.isEmpty_iff.mp hemp
    subst hEq
    simp [Array.back?] at h

/-- **Theorem `reduceStep_preserves_wfCFG`**: if `f` is CFG-well-formed (`IR.WF.wfCFG f = true`),
then `reduceStep step f` remains CFG-well-formed for every `step : ReduceStep`. -/
theorem reduceStep_preserves_wfCFG (step : ReduceStep) (f : Function)
    (hwf : wfCFG f = true) :
    wfCFG (reduceStep step f) = true := by
  have hsound := wfCFG_terminators_sound hwf
  cases step with
  | backwardSlice blk idx =>
    unfold reduceStep backwardSlice wfCFG
    rw [Array.all_eq_true_iff_forall_mem]
    intro b' hb'
    rw [Array.mem_map] at hb'
    rcases hb' with ⟨b, hb, rfl⟩
    have hbSound := hsound b (Array.mem_toList_iff.mpr hb)
    obtain ⟨⟨last, hlast, hterm⟩, htgts⟩ := hbSound
    have hne : b.instrs.isEmpty = false := array_not_empty_of_back?_some hlast
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact array_not_empty_of_back?_some
        (by rw [filterInstrsWithIdx_back_eq b.instrs _ hne (by simp)]; exact hlast)
    · rw [filterInstrsWithIdx_back_eq b.instrs _ hne (by simp), hlast]
      exact hterm
    · rw [Array.all_eq_true_iff_forall_mem]
      intro ins hins
      rw [List.all_eq_true]
      intro tgt htgt
      have hinsOrig := filterInstrsWithIdx_subset b.instrs _ ins (Array.mem_toList_iff.mpr hins)
      rw [hasBlock_map_same_label f _ (by intro _; rfl) tgt]
      exact htgts ins hinsOrig tgt htgt
  | elimDead keepVars =>
    unfold reduceStep elimDeadInstrs wfCFG
    rw [Array.all_eq_true_iff_forall_mem]
    intro b' hb'
    rw [Array.mem_map] at hb'
    rcases hb' with ⟨b, hb, rfl⟩
    have hbSound := hsound b (Array.mem_toList_iff.mpr hb)
    obtain ⟨⟨last, hlast, hterm⟩, htgts⟩ := hbSound
    have hne : b.instrs.isEmpty = false := array_not_empty_of_back?_some hlast
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact array_not_empty_of_back?_some
        (by rw [filterInstrsWithIdx_back_eq b.instrs _ hne (by simp)]; exact hlast)
    · rw [filterInstrsWithIdx_back_eq b.instrs _ hne (by simp), hlast]
      exact hterm
    · rw [Array.all_eq_true_iff_forall_mem]
      intro ins hins
      rw [List.all_eq_true]
      intro tgt htgt
      have hinsOrig := filterInstrsWithIdx_subset b.instrs _ ins (Array.mem_toList_iff.mpr hins)
      rw [hasBlock_map_same_label f _ (by intro _; rfl) tgt]
      exact htgts ins hinsOrig tgt htgt
  | simplifyBranches =>
    unfold reduceStep simplifyBranches wfCFG
    rw [Array.all_eq_true_iff_forall_mem]
    intro b' hb'
    rw [Array.mem_map] at hb'
    rcases hb' with ⟨b, hb, rfl⟩
    have hbSound := hsound b (Array.mem_toList_iff.mpr hb)
    obtain ⟨⟨last, hlast, hterm⟩, htgts⟩ := hbSound
    have hback : (b.instrs.map simplifyInstrBranch).back? = some (simplifyInstrBranch last) := by
      simp only [Array.back?, Array.size_map, Array.getElem?_map]
      simp only [Array.back?] at hlast
      rw [hlast]
      rfl
    have hne' : (b.instrs.map simplifyInstrBranch).isEmpty = false := array_not_empty_of_back?_some hback
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨hne', ?_⟩, ?_⟩
    · rw [hback]
      dsimp only
      rw [simplifyInstrBranch_isTerminator]
      exact hterm
    · rw [Array.all_eq_true_iff_forall_mem]
      intro ins' hins'
      rw [Array.mem_map] at hins'
      rcases hins' with ⟨ins, hins, rfl⟩
      rw [List.all_eq_true]
      intro tgt htgt
      rw [hasBlock_map_same_label f
        (fun b => { b with instrs := b.instrs.map simplifyInstrBranch }) (fun _ => rfl) tgt]
      exact htgts ins (Array.mem_toList_iff.mpr hins) tgt (simplifyInstrBranch_targets_sub ins tgt htgt)

end AIRLean.IR.Reduce
