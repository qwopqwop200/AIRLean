import AIRLean.IR.Syntax
import AIRLean.IR.CFG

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

/-- Default fixed-point iteration bound (total, zero `partial def`). -/
def defaultFuel : Nat := 8

/-- High-impact silent-precision-loss patterns flagged by `PrecisionGate`. -/
inductive PrecisionPattern where
  | narrowLoopAccum
  | narrowExpInput
  deriving Repr, BEq, DecidableEq, Inhabited

def PrecisionPattern.code : PrecisionPattern → String
  | .narrowLoopAccum => "narrow-loop-accum"
  | .narrowExpInput => "narrow-exp-input"

def fkindLabel : FKind → String
  | .half => "half"
  | .bfloat => "bfloat"
  | .float => "float"
  | .double => "double"

/-- One static mixed-precision narrowing finding inside a function. -/
structure PrecisionFinding where
  function : String
  block : String
  line : Nat
  pattern : PrecisionPattern
  fkind : FKind
  truncLine : Nat
  detail : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Float precision classification -/

/-- Narrow (16-bit) floating-point kind of scalar or vector type `ty`, if any. -/
def narrowKind? : Ty → Option FKind
  | .float .half => some .half
  | .float .bfloat => some .bfloat
  | .vec _ (.float .half) => some .half
  | .vec _ (.float .bfloat) => some .bfloat
  | _ => none

/-- Whether `ty` is a 16-bit float scalar or vector (`half` or `bfloat`). -/
def isNarrowFloatTy (ty : Ty) : Bool := (narrowKind? ty).isSome

/-- Whether `op` is a narrowing `fptrunc` into `half` or `bfloat`. -/
def isNarrowingCast : Op → Option FKind
  | .cast .fptrunc _ dst => narrowKind? dst
  | _ => none

/-- Whether a callee is an `exp`, `exp2`, `exp10`, `recip`, or `rsqrt` intrinsic (exponential or
softmax normalization). -/
def isExpOrNormCallee (callee : String) : Bool :=
  callee.startsWith "air.exp." || callee.startsWith "air.fast_exp." ||
  callee.startsWith "air.exp2." || callee.startsWith "air.fast_exp2." ||
  callee.startsWith "air.exp10." || callee.startsWith "air.fast_exp10." ||
  callee.startsWith "llvm.exp." || callee.startsWith "llvm.exp2." ||
  callee.startsWith "llvm.exp10." ||
  callee.startsWith "air.recip." || callee.startsWith "air.fast_recip." ||
  callee.startsWith "air.rsqrt." || callee.startsWith "air.fast_rsqrt." ||
  callee == "air.exp" || callee == "air.fast_exp" ||
  callee == "air.exp2" || callee == "air.fast_exp2" ||
  callee == "llvm.exp" || callee == "llvm.exp2" ||
  callee == "air.recip" || callee == "air.fast_recip" ||
  callee == "exp" || callee == "exp2" || callee == "recip"

/-- Operands of an `exp`/`exp2`/reciprocal/`fdiv` normalization instruction. -/
def expOrNormOperands : Op → List Value
  | .call callee _ args _ => if isExpOrNormCallee callee then args else []
  | .bin .fdiv a b => [a, b]
  | _ => []

/-- Callees whose outputs preserve precision-narrowing taint from their float arguments. -/
def isFloatPropCallee (callee : String) : Bool :=
  isExpOrNormCallee callee ||
  callee.startsWith "air.fma." || callee.startsWith "llvm.fma." ||
  callee.startsWith "llvm.fmuladd." ||
  callee.startsWith "air.fmax." || callee.startsWith "air.fmin." ||
  callee.startsWith "llvm.maxnum." || callee.startsWith "llvm.minnum." ||
  callee.startsWith "llvm.maximum." || callee.startsWith "llvm.minimum." ||
  callee.startsWith "air.fabs." || callee.startsWith "llvm.fabs." ||
  callee.startsWith "air.simd_" || callee.startsWith "air.quad_" ||
  callee.startsWith "air.sqrt." || callee.startsWith "air.fast_sqrt." ||
  callee.startsWith "air.log." || callee.startsWith "air.fast_log." ||
  callee.startsWith "air.log2." || callee.startsWith "air.fast_log2."

/-- Operands through which narrowing taint propagates (note: `fpext` does NOT clear narrowing
taint because widening cannot recover mantissa precision already lost by `fptrunc`). -/
def propOperands : Op → List Value
  | .bin .fadd a b | .bin .fsub a b | .bin .fmul a b | .bin .fdiv a b | .bin .frem a b => [a, b]
  | .fneg a | .freeze a => [a]
  | .select _ t f => [t, f]
  | .cast .fpext a _ | .cast .fptrunc a _ | .cast .bitcast a _ => [a]
  | .phi inc => inc.map (·.1)
  | .extractelement v _ | .extractvalue v _ => [v]
  | .insertelement v elt _ | .insertvalue v elt _ => [v, elt]
  | .shufflevector a b _ => [a, b]
  | .call callee _ args _ => if isFloatPropCallee callee then args else []
  | _ => []

/-! ## Bounded CFG loop & back-edge analysis (`AIRLean.IR.CFG`, zero `partial def`) -/

/-- One frontier expansion step on a boolean reachability array over `g`. -/
def stepReach (g : CFG.Graph) (vis : Array Bool) : Array Bool :=
  (List.range g.size).foldl (fun acc u =>
    if acc[u]?.getD false then
      (g[u]?.getD #[]).foldl (fun acc' v =>
        if v < acc'.size then acc'.set! v true else acc') acc
    else acc) vis

/-- Bounded reachability iteration (`steps` rounds, total recursion on `Nat`). -/
def iterReach (g : CFG.Graph) : Nat → Array Bool → Array Bool
  | 0, vis => vis
  | k + 1, vis => iterReach g k (stepReach g vis)

/-- Blocks reachable from `start` via one or more directed CFG edges in `g`. -/
def reachableFrom1 (g : CFG.Graph) (start : Nat) : Array Bool :=
  let init0 := Array.replicate g.size false
  let init := (g[start]?.getD #[]).foldl (fun acc v =>
    if v < acc.size then acc.set! v true else acc) init0
  iterReach g g.size init

/-- True when block index `b` lies on a directed cycle in `g`. -/
def inLoopIdx (g : CFG.Graph) (b : Nat) : Bool :=
  (reachableFrom1 g b)[b]?.getD false

/-- True when `(pred → hdr)` is a CFG edge closing a directed loop cycle (`hdr` reaches `pred`
in zero or more steps). -/
def isBackEdgeIdx (g : CFG.Graph) (pred hdr : Nat) : Bool :=
  hdr < g.size && pred < g.size &&
  ((g[pred]?.getD #[]).contains hdr) &&
  (pred == hdr || (reachableFrom1 g hdr)[pred]?.getD false)

/-- True when block `blkLbl` lies on a directed cycle in `fn`'s CFG. -/
def blockInLoop (fn : Function) (blkLbl : String) : Bool :=
  match CFG.graph fn with
  | none => false
  | some g =>
    match (CFG.labelIndex fn).get? blkLbl with
    | none => false
    | some idx => inLoopIdx g idx

/-- True when `(predLbl → hdrLbl)` is a loop back-edge in `fn`'s CFG. -/
def isBackEdge (fn : Function) (predLbl hdrLbl : String) : Bool :=
  match CFG.graph fn with
  | none => false
  | some g =>
    let ix := CFG.labelIndex fn
    match ix.get? predLbl, ix.get? hdrLbl with
    | some pIdx, some hIdx => isBackEdgeIdx g pIdx hIdx
    | _, _ => false

/-! ## Bounded fixed-point narrowing taint pass -/

/-- `(localName, narrowKind, truncLine)` taint entry. -/
abbrev TaintEntry := String × FKind × Nat

/-- Look up narrowing taint for SSA local `name`. -/
def lookupTaint (env : List TaintEntry) (name : String) : Option (FKind × Nat) :=
  (env.find? (fun e => e.1 == name)).map (fun e => (e.2.1, e.2.2))

/-- Look up narrowing taint for an IR `Value`. -/
def lookupVal (env : List TaintEntry) : Value → Option (FKind × Nat)
  | .local n _ => lookupTaint env n
  | _ => none

/-- All instructions of `fn` in block order. -/
def allInstrs (fn : Function) : List Instr :=
  fn.blocks.toList.flatMap (·.instrs.toList)

/-- Narrowing `fptrunc` seeds inside a single block. -/
def seedsInBlock (blk : Block) : List TaintEntry :=
  blk.instrs.toList.filterMap fun i =>
    match i.res, isNarrowingCast i.op with
    | some r, some fk => some (r, fk, i.line)
    | _, _ => none

/-- Narrowing `fptrunc` seeds occurring inside CFG loop blocks of `fn`. -/
def loopTruncSeeds (fn : Function) : List TaintEntry :=
  fn.blocks.toList.flatMap fun blk =>
    if blockInLoop fn blk.label then seedsInBlock blk else []

/-- All narrowing `fptrunc` seeds occurring anywhere in `fn`. -/
def allTruncSeeds (fn : Function) : List TaintEntry :=
  fn.blocks.toList.flatMap seedsInBlock

/-- One monotonic taint-propagation pass over `instrs`: preserves all existing entries in `env`
at the front and appends newly tainted SSA locals. -/
def stepTaint (instrs : List Instr) (env : List TaintEntry) : List TaintEntry :=
  let additions := instrs.filterMap fun i =>
    match i.res with
    | none => none
    | some r =>
      if (lookupTaint env r).isSome then none
      else
        match (propOperands i.op).findSome? (lookupVal env) with
        | some (fk, tLine) => some (r, fk, tLine)
        | none => none
  env ++ additions

/-- Bounded fixed-point taint propagation (`fuel` rounds, total recursion on `Nat`). -/
def propagateTaint (fuel : Nat) (instrs : List Instr) (env : List TaintEntry) : List TaintEntry :=
  match fuel with
  | 0 => env
  | fuel' + 1 => propagateTaint fuel' instrs (stepTaint instrs env)

/-- Check one instruction for Pattern (a): loop-carried `phi` back-edge fed by a loop-interior
narrowing `fptrunc`. -/
def checkLoopPhiInstr (fn : Function) (blkLbl : String) (loopTaint : List TaintEntry)
    (i : Instr) : Option PrecisionFinding :=
  match i.op with
  | .phi inc =>
    match inc.findSome? (fun (v, predLbl) =>
      if isBackEdge fn predLbl blkLbl then
        (lookupVal loopTaint v).map (fun (fk, tLine) => (fk, tLine, predLbl))
      else none) with
    | some (fk, tLine, predLbl) =>
      some {
        function := fn.name
        block := blkLbl
        line := i.line
        pattern := .narrowLoopAccum
        fkind := fk
        truncLine := tLine
        detail := s!"loop-carried phi from %{predLbl} narrowed to {fkindLabel fk} at line {tLine}"
      }
    | none => none
  | _ => none

/-- Pattern (a): loop-carried `phi` back-edge fed by a loop-interior narrowing `fptrunc`. -/
def findNarrowLoopAccum (fn : Function) (loopTaint : List TaintEntry) : List PrecisionFinding :=
  fn.blocks.toList.flatMap fun blk =>
    blk.instrs.toList.filterMap (checkLoopPhiInstr fn blk.label loopTaint)

/-- Check one instruction for Pattern (b): narrowing `fptrunc` feeding `exp`/`exp2`/reciprocal/`fdiv`. -/
def checkExpInstr (fn : Function) (blkLbl : String) (allTaint : List TaintEntry)
    (i : Instr) : Option PrecisionFinding :=
  match (expOrNormOperands i.op).findSome? (lookupVal allTaint) with
  | some (fk, tLine) =>
    let opDesc := match i.op with
      | .call callee _ _ _ => callee
      | .bin .fdiv _ _ => "fdiv"
      | _ => "op"
    some {
      function := fn.name
      block := blkLbl
      line := i.line
      pattern := .narrowExpInput
      fkind := fk
      truncLine := tLine
      detail := s!"{opDesc} receives value narrowed to {fkindLabel fk} at line {tLine}"
    }
  | none => none

/-- Pattern (b): narrowing `fptrunc` feeding `exp`/`exp2`/reciprocal/`fdiv` normalization. -/
def findNarrowExpInput (fn : Function) (allTaint : List TaintEntry) : List PrecisionFinding :=
  fn.blocks.toList.flatMap fun blk =>
    blk.instrs.toList.filterMap (checkExpInstr fn blk.label allTaint)

/-- Run the bounded static mixed-precision narrowing taint analysis over `fn`. -/
def analyzeFunction (fn : Function) (fuel : Nat := defaultFuel) : List PrecisionFinding :=
  let xs := allInstrs fn
  let loopTaint := propagateTaint fuel xs (loopTruncSeeds fn)
  let allTaint := propagateTaint fuel xs (allTruncSeeds fn)
  findNarrowLoopAccum fn loopTaint ++ findNarrowExpInput fn allTaint

/-- Decidable gate: `true` iff `analyzeFunction fn fuel` emits zero mixed-precision narrowing
findings. -/
def precGateOk (fn : Function) (fuel : Nat := defaultFuel) : Bool :=
  (analyzeFunction fn fuel).isEmpty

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
