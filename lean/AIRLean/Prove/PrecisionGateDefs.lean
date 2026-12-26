import AIRLean.IR.Syntax
import AIRLean.IR.CFG

/-!
# Runtime Definitions for `AIRLean.Prove.PrecisionGate`

Lightweight static mixed-precision narrowing & loop-accumulator taint gate runtime definitions
decoupled from the soundness/completeness proofs in `AIRLean.Prove.PrecisionGate`.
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

end AIRLean.Prove
