import AIRLean.IR.Syntax
import AIRLean.IR.CFG

namespace AIRLean.Prove
open AIRLean.IR

def defaultFuel : Nat := 8

inductive PrecisionPattern where
  | narrowLoopAccum | narrowExpInput
  deriving Repr, BEq, DecidableEq, Inhabited

def PrecisionPattern.code : PrecisionPattern → String
  | .narrowLoopAccum => "narrow-loop-accum" | .narrowExpInput => "narrow-exp-input"

def fkindLabel : FKind → String
  | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"

structure PrecisionFinding where
  function : String
  block : String
  line : Nat
  pattern : PrecisionPattern
  fkind : FKind
  truncLine : Nat
  detail : String
  deriving Repr, BEq, DecidableEq, Inhabited

def narrowKind? : Ty → Option FKind
  | .float .half | .vec _ (.float .half) => some .half
  | .float .bfloat | .vec _ (.float .bfloat) => some .bfloat
  | _ => none

def isNarrowingCast : Op → Option FKind
  | .cast .fptrunc _ dst => narrowKind? dst
  | _ => none

def isExpOrNormCallee (callee : String) : Bool :=
  ["air.exp.", "air.fast_exp.", "air.exp2.", "air.fast_exp2.", "air.exp10.", "air.fast_exp10.",
   "llvm.exp.", "llvm.exp2.", "llvm.exp10.", "air.recip.", "air.fast_recip.",
   "air.rsqrt.", "air.fast_rsqrt."].any (callee.startsWith ·) ||
  ["air.exp", "air.fast_exp", "air.exp2", "air.fast_exp2", "llvm.exp", "llvm.exp2",
   "air.recip", "air.fast_recip", "exp", "exp2", "recip"].contains callee

def expOrNormOperands : Op → List Value
  | .call callee _ args _ => if isExpOrNormCallee callee then args else []
  | .bin .fdiv a b => [a, b]
  | _ => []

def isFloatPropCallee (callee : String) : Bool :=
  isExpOrNormCallee callee ||
  ["air.fma.", "llvm.fma.", "llvm.fmuladd.", "air.fmax.", "air.fmin.", "llvm.maxnum.",
   "llvm.minnum.", "llvm.maximum.", "llvm.minimum.", "air.fabs.", "llvm.fabs.", "air.simd_",
   "air.quad_", "air.sqrt.", "air.fast_sqrt.", "air.log.", "air.fast_log.", "air.log2.",
   "air.fast_log2."].any (callee.startsWith ·)

def propOperands : Op → List Value
  | .bin .fadd a b | .bin .fsub a b | .bin .fmul a b | .bin .fdiv a b | .bin .frem a b => [a, b]
  | .fneg a | .freeze a | .cast .fpext a _ | .cast .fptrunc a _ | .cast .bitcast a _
  | .extractelement a _ | .extractvalue a _ => [a]
  | .select _ a b | .insertelement a b _ | .insertvalue a b _ | .shufflevector a b _ => [a, b]
  | .phi inc => inc.map (·.1)
  | .call callee _ args _ => if isFloatPropCallee callee then args else []
  | _ => []

def stepReach (g : CFG.Graph) (vis : Array Bool) : Array Bool :=
  (List.range g.size).foldl (fun acc u =>
    if acc[u]?.getD false then
      (g[u]?.getD #[]).foldl (fun acc' v => if v < acc'.size then acc'.set! v true else acc') acc
    else acc) vis

def iterReach (g : CFG.Graph) : Nat → Array Bool → Array Bool
  | 0, vis => vis
  | k + 1, vis => iterReach g k (stepReach g vis)

def reachableFrom1 (g : CFG.Graph) (start : Nat) : Array Bool :=
  let init := (g[start]?.getD #[]).foldl (fun acc v =>
    if v < acc.size then acc.set! v true else acc) (Array.replicate g.size false)
  iterReach g g.size init

def inLoopIdx (g : CFG.Graph) (b : Nat) : Bool := (reachableFrom1 g b)[b]?.getD false

def isBackEdgeIdx (g : CFG.Graph) (pred hdr : Nat) : Bool :=
  hdr < g.size && pred < g.size && ((g[pred]?.getD #[]).contains hdr) &&
  (pred == hdr || (reachableFrom1 g hdr)[pred]?.getD false)

def blockInLoop (fn : Function) (blkLbl : String) : Bool :=
  match CFG.graph fn with
  | some g => match (CFG.labelIndex fn).get? blkLbl with | some idx => inLoopIdx g idx | none => false
  | none => false

def isBackEdge (fn : Function) (predLbl hdrLbl : String) : Bool :=
  match CFG.graph fn with
  | some g =>
    let ix := CFG.labelIndex fn
    match ix.get? predLbl, ix.get? hdrLbl with | some p, some h => isBackEdgeIdx g p h | _, _ => false
  | none => false

abbrev TaintEntry := String × FKind × Nat

def lookupTaint (env : List TaintEntry) (name : String) : Option (FKind × Nat) :=
  (env.find? (fun e => e.1 == name)).map (fun e => (e.2.1, e.2.2))

def lookupVal (env : List TaintEntry) : Value → Option (FKind × Nat)
  | .local n _ => lookupTaint env n | _ => none

def allInstrs (fn : Function) : List Instr := fn.blocks.toList.flatMap (·.instrs.toList)

def seedsInBlock (blk : Block) : List TaintEntry :=
  blk.instrs.toList.filterMap fun i =>
    match i.res, isNarrowingCast i.op with | some r, some fk => some (r, fk, i.line) | _, _ => none

def loopTruncSeeds (fn : Function) : List TaintEntry :=
  fn.blocks.toList.flatMap fun blk => if blockInLoop fn blk.label then seedsInBlock blk else []

def allTruncSeeds (fn : Function) : List TaintEntry := fn.blocks.toList.flatMap seedsInBlock

def stepTaint (instrs : List Instr) (env : List TaintEntry) : List TaintEntry :=
  env ++ instrs.filterMap fun i =>
    match i.res with
    | none => none
    | some r =>
      if (lookupTaint env r).isSome then none
      else ((propOperands i.op).findSome? (lookupVal env)).map fun (fk, tLine) => (r, fk, tLine)

def propagateTaint (fuel : Nat) (instrs : List Instr) (env : List TaintEntry) : List TaintEntry :=
  match fuel with | 0 => env | fuel' + 1 => propagateTaint fuel' instrs (stepTaint instrs env)

def checkLoopPhiInstr (fn : Function) (blkLbl : String) (loopTaint : List TaintEntry)
    (i : Instr) : Option PrecisionFinding :=
  match i.op with
  | .phi inc =>
    match inc.findSome? fun (v, predLbl) =>
      if isBackEdge fn predLbl blkLbl then (lookupVal loopTaint v).map fun (fk, tLine) => (fk, tLine, predLbl)
      else none with
    | some (fk, tLine, predLbl) =>
      some { function := fn.name, block := blkLbl, line := i.line, pattern := .narrowLoopAccum,
             fkind := fk, truncLine := tLine,
             detail := s!"loop-carried phi from %{predLbl} narrowed to {fkindLabel fk} at line {tLine}" }
    | none => none
  | _ => none

def findNarrowLoopAccum (fn : Function) (loopTaint : List TaintEntry) : List PrecisionFinding :=
  fn.blocks.toList.flatMap fun blk => blk.instrs.toList.filterMap (checkLoopPhiInstr fn blk.label loopTaint)

def checkExpInstr (fn : Function) (blkLbl : String) (allTaint : List TaintEntry)
    (i : Instr) : Option PrecisionFinding :=
  match (expOrNormOperands i.op).findSome? (lookupVal allTaint) with
  | some (fk, tLine) =>
    let opDesc := match i.op with | .call callee _ _ _ => callee | .bin .fdiv _ _ => "fdiv" | _ => "op"
    some { function := fn.name, block := blkLbl, line := i.line, pattern := .narrowExpInput,
           fkind := fk, truncLine := tLine,
           detail := s!"{opDesc} receives value narrowed to {fkindLabel fk} at line {tLine}" }
  | none => none

def findNarrowExpInput (fn : Function) (allTaint : List TaintEntry) : List PrecisionFinding :=
  fn.blocks.toList.flatMap fun blk => blk.instrs.toList.filterMap (checkExpInstr fn blk.label allTaint)

def analyzeFunction (fn : Function) (fuel : Nat := defaultFuel) : List PrecisionFinding :=
  let xs := allInstrs fn
  findNarrowLoopAccum fn (propagateTaint fuel xs (loopTruncSeeds fn)) ++
  findNarrowExpInput fn (propagateTaint fuel xs (allTruncSeeds fn))

def precGateOk (fn : Function) (fuel : Nat := defaultFuel) : Bool :=
  (analyzeFunction fn fuel).isEmpty

end AIRLean.Prove
