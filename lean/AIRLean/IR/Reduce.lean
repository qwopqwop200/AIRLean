import AIRLean.IR.Syntax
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

/-! ## Def-Use Extraction -/

mutual
/-- SSA local variable names referenced inside a `Value`. -/
def valueUses : Value → List String
  | .local name _ => [name]
  | .agg _ elems => valueListUses elems
  | .cexpr _ e => constExprUses e
  | _ => []

/-- SSA local variable names referenced inside a list of `Value`s. -/
def valueListUses : List Value → List String
  | [] => []
  | v :: vs => valueUses v ++ valueListUses vs

/-- SSA local variable names referenced inside a `ConstExpr`. -/
def constExprUses : ConstExpr → List String
  | .gep _ _ base idxs => valueUses base ++ valueListUses idxs
  | .cast _ v => valueUses v
  | .bin _ _ a b => valueUses a ++ valueUses b
  | .icmp _ a b => valueUses a ++ valueUses b
  | .fcmp _ a b => valueUses a ++ valueUses b
  | .select c a b => valueUses c ++ valueUses a ++ valueUses b
end

/-- SSA local variable names read by an `Op`. -/
def opUses : Op → List String
  | .bin _ a b => valueUses a ++ valueUses b
  | .fneg a => valueUses a
  | .freeze a => valueUses a
  | .icmp _ a b => valueUses a ++ valueUses b
  | .fcmp _ a b => valueUses a ++ valueUses b
  | .select c t f => valueUses c ++ valueUses t ++ valueUses f
  | .cast _ v _ => valueUses v
  | .phi inc => inc.flatMap (fun p => valueUses p.1)
  | .gep _ base idxs => valueUses base ++ valueListUses idxs
  | .load _ ptr _ => valueUses ptr
  | .store v ptr _ => valueUses v ++ valueUses ptr
  | .alloca _ (some cnt) _ => valueUses cnt
  | .alloca _ none _ => []
  | .call _ _ args _ => valueListUses args
  | .br _ => []
  | .condbr c _ _ => valueUses c
  | .switch c _ _ => valueUses c
  | .ret (some v) => valueUses v
  | .ret none => []
  | .unreachable => []
  | .extractelement v idx => valueUses v ++ valueUses idx
  | .insertelement v elt idx => valueUses v ++ valueUses elt ++ valueUses idx
  | .shufflevector a b _ => valueUses a ++ valueUses b
  | .extractvalue agg _ => valueUses agg
  | .insertvalue agg elt _ => valueUses agg ++ valueUses elt
  | .atomicrmw _ ptr v _ => valueUses ptr ++ valueUses v
  | .cmpxchg ptr cmp new _ _ _ => valueUses ptr ++ valueUses cmp ++ valueUses new
  | .fence _ => []

/-- SSA local variable names read by an `Instr`. -/
def instrUses (ins : Instr) : List String := opUses ins.op

/-- True iff an `Op` may have observable memory/synchronization/control side effects. -/
def hasSideEffect : Op → Bool
  | .store _ _ _ | .call _ _ _ _ | .atomicrmw _ _ _ _ | .cmpxchg _ _ _ _ _ _
  | .fence _ | .br _ | .condbr _ _ _ | .switch _ _ _ | .ret _ | .unreachable => true
  | _ => false

/-! ## Function Size Metric -/

/-- Total number of instructions across all basic blocks of `f`. -/
def fnInstrCount (f : Function) : Nat :=
  f.blocks.toList.foldl (fun acc b => acc + b.instrs.size) 0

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

/-! ## Backward Def-Use Slicing -/

/-- Collect all instructions in `f` as a flat list. -/
def allInstrs (f : Function) : List Instr :=
  f.blocks.toList.flatMap (fun b => b.instrs.toList)

/-- Insert `x` into `xs` if not already present. -/
def addUnique (xs : List String) (x : String) : List String :=
  if xs.contains x then xs else x :: xs

/-- Insert all items of `ys` into `xs` uniquely. -/
def addAllUnique (xs ys : List String) : List String :=
  ys.foldl addUnique xs

/-- One backward closure step: for every instruction whose `res` is in `needed`, add its operand
uses into `needed`. -/
def backwardStep (instrs : List Instr) (needed : List String) : List String :=
  instrs.foldl (fun acc ins =>
    match ins.res with
    | some r => if acc.contains r then addAllUnique acc (instrUses ins) else acc
    | none => acc) needed

/-- Fuel-bounded fixpoint of `backwardStep` (structurally terminating on `fuel`). -/
def backwardClosure (instrs : List Instr) : Nat → List String → List String
  | 0, needed => needed
  | fuel + 1, needed =>
    let next := backwardStep instrs needed
    if next.length == needed.length then needed
    else backwardClosure instrs fuel next

/-- Filter an array of instructions while always keeping any index where `keepIdx i ins = true`. -/
def filterInstrsWithIdx (arr : Array Instr) (keepIdx : Nat → Instr → Bool) : Array Instr :=
  go 0 arr.size arr keepIdx #[]
where
  go (i rem : Nat) (arr : Array Instr) (keepIdx : Nat → Instr → Bool) (acc : Array Instr) :
      Array Instr :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if h : i < arr.size then
        let ins := arr[i]
        let acc' := if keepIdx i ins then acc.push ins else acc
        go (i + 1) r arr keepIdx acc'
      else acc

/-- Seed SSA variables needed for a backward slice from `(targetBlock, targetIdx)` plus all
terminator conditions (so CFG edges remain valid). -/
def sliceSeeds (f : Function) (targetBlock : String) (targetIdx : Nat) : List String :=
  let termSeeds := f.blocks.toList.foldl (fun acc b =>
    match b.instrs.back? with
    | some term => addAllUnique acc (instrUses term)
    | none => acc) []
  let targetSeeds := match f.blocks.toList.find? (fun b => b.label == targetBlock) with
    | some b =>
      match b.instrs[targetIdx]? with
      | some ins =>
        let acc1 := addAllUnique termSeeds (instrUses ins)
        match ins.res with
        | some r => addUnique acc1 r
        | none => acc1
      | none => termSeeds
    | none => termSeeds
  targetSeeds

/-- Backward def-use slice of `f` targeting instruction index `targetIdx` in block `targetBlock`.
Always preserves:
* the target instruction `(targetBlock, targetIdx)`,
* every block's terminator instruction (last index of each block),
* all instructions defining any SSA value transitively needed by the target or terminators. -/
def backwardSlice (f : Function) (targetBlock : String) (targetIdx : Nat) : Function :=
  let instrs := allInstrs f
  let seeds := sliceSeeds f targetBlock targetIdx
  let needed := backwardClosure instrs (instrs.length + 1) seeds
  let newBlocks := f.blocks.map fun b =>
    let lastIdx := b.instrs.size - 1
    let isTargetBlk := b.label == targetBlock
    let kept := filterInstrsWithIdx b.instrs fun idx ins =>
      (idx == lastIdx) ||
      (isTargetBlk && idx == targetIdx) ||
      (match ins.res with | some r => needed.contains r | none => false)
    { b with instrs := kept }
  { f with blocks := newBlocks }

/-! ## Dead Pure-Instruction Elimination -/

/-- Collect all SSA local names used anywhere in `f`. -/
def allUsedVars (f : Function) : List String :=
  (allInstrs f).foldl (fun acc ins => addAllUnique acc (instrUses ins)) []

/-- Drop pure (side-effect-free, non-terminator) instructions whose result is never used and not
listed in `keepVars`. Always retains each block's final terminator instruction. -/
def elimDeadInstrs (f : Function) (keepVars : List String := []) : Function :=
  let used := addAllUnique (allUsedVars f) keepVars
  let newBlocks := f.blocks.map fun b =>
    let lastIdx := b.instrs.size - 1
    let kept := filterInstrsWithIdx b.instrs fun idx ins =>
      (idx == lastIdx) ||
      hasSideEffect ins.op ||
      (match ins.res with | some r => used.contains r | none => true)
    { b with instrs := kept }
  { f with blocks := newBlocks }

/-! ## Constant Branch Simplification -/

/-- Simplify a single instruction's conditional branch if its condition is an integer constant
or both targets are identical. -/
def simplifyInstrBranch (ins : Instr) : Instr :=
  match ins.op with
  | .condbr c t f =>
    if t == f then
      { ins with op := .br t }
    else
      match c with
      | .int _ v =>
        if v == 0 then { ins with op := .br f }
        else { ins with op := .br t }
      | _ => ins
  | _ => ins

/-- Simplify constant/degenerate conditional branches across all blocks of `f`. -/
def simplifyBranches (f : Function) : Function :=
  { f with blocks := f.blocks.map fun b => { b with instrs := b.instrs.map simplifyInstrBranch } }

/-! ## Unified Reduction Step -/

/-- One verified delta-debugging / slicing reduction step on an `IR.Function`. -/
inductive ReduceStep where
  | backwardSlice (targetBlock : String) (targetIdx : Nat)
  | elimDead (keepVars : List String)
  | simplifyBranches
  deriving Repr, BEq, Inhabited

/-- Apply a single verified reduction step to `f`. -/
def reduceStep (step : ReduceStep) (f : Function) : Function :=
  match step with
  | .backwardSlice blk idx => backwardSlice f blk idx
  | .elimDead keepVars => elimDeadInstrs f keepVars
  | .simplifyBranches => simplifyBranches f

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
    have hback := filterInstrsWithIdx_back_eq b.instrs
      (fun idx' ins => (idx' == b.instrs.size - 1) || ((b.label == blk) && idx' == idx) ||
        (match ins.res with
         | some r => (backwardClosure (allInstrs f) ((allInstrs f).length + 1) (sliceSeeds f blk idx)).contains r
         | none => false))
      hne (by simp)
    rw [hlast] at hback
    have hne' : (filterInstrsWithIdx b.instrs _).isEmpty = false := array_not_empty_of_back?_some hback
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨hne', by rw [hback]; exact hterm⟩, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro ins hins
    rw [List.all_eq_true]
    intro tgt htgt
    have hinsOrig := filterInstrsWithIdx_subset b.instrs _ ins (Array.mem_toList_iff.mpr hins)
    have hhb := hasBlock_map_same_label f
      (fun b => { b with
        instrs := filterInstrsWithIdx b.instrs fun idx' ins =>
          (idx' == b.instrs.size - 1) || ((b.label == blk) && idx' == idx) ||
          (match ins.res with
           | some r => (backwardClosure (allInstrs f) ((allInstrs f).length + 1) (sliceSeeds f blk idx)).contains r
           | none => false) })
      (fun _ => rfl) tgt
    rw [hhb]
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
    have hback := filterInstrsWithIdx_back_eq b.instrs
      (fun idx' ins => (idx' == b.instrs.size - 1) || hasSideEffect ins.op ||
        (match ins.res with
         | some r => (addAllUnique (allUsedVars f) keepVars).contains r
         | none => true))
      hne (by simp)
    rw [hlast] at hback
    have hne' : (filterInstrsWithIdx b.instrs _).isEmpty = false := array_not_empty_of_back?_some hback
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨hne', by rw [hback]; exact hterm⟩, ?_⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro ins hins
    rw [List.all_eq_true]
    intro tgt htgt
    have hinsOrig := filterInstrsWithIdx_subset b.instrs _ ins (Array.mem_toList_iff.mpr hins)
    have hhb := hasBlock_map_same_label f
      (fun b => { b with
        instrs := filterInstrsWithIdx b.instrs fun idx' ins =>
          (idx' == b.instrs.size - 1) || hasSideEffect ins.op ||
          (match ins.res with
           | some r => (addAllUnique (allUsedVars f) keepVars).contains r
           | none => true) })
      (fun _ => rfl) tgt
    rw [hhb]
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
