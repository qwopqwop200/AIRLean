import AIRLean.IR.Syntax

/-! # Upfront per-engine applicability bitmask (`FeatureCheck`) -/

namespace AIRLean.Verdict.FeatureCheck
open AIRLean.IR

structure EngineSupport where
  stageB : Bool
  stageC : Bool
  prove : Bool
  overflow : Bool
  nan : Bool
  disqualifiers : List (String × String)
  deriving Repr, BEq, DecidableEq, Inhabited

def EngineSupport.allSupported (s : EngineSupport) : Bool :=
  s.stageB && s.stageC && s.prove && s.overflow && s.nan

inductive FeatureIssue where
  | indirectCall (callee : String)
  | inlineAsm (callee : String)
  | unsupportedAddrSpace (as : Nat)
  | nonExactTranscendental (callee : String)
  | opaqueType (name : String)
  | varargFunc
  | pointerProvenanceCast (op : CastOp)
  | unsupportedKernelArg (kind : ArgKind)
  deriving Repr, BEq, DecidableEq, Inhabited

def FeatureIssue.tag : FeatureIssue → String
  | .indirectCall _ => "indirect-call"
  | .inlineAsm _ => "inline-asm"
  | .unsupportedAddrSpace _ => "unsupported-addrspace"
  | .nonExactTranscendental _ => "non-exact-transcendental"
  | .opaqueType _ => "opaque-type"
  | .varargFunc => "vararg-func"
  | .pointerProvenanceCast _ => "pointer-provenance-cast"
  | .unsupportedKernelArg _ => "unsupported-kernel-arg"

def FeatureIssue.reason : FeatureIssue → String
  | .indirectCall c => s!"indirect call target '{c}' is unmodeled"
  | .inlineAsm c => s!"inline assembly call '{c}' is unmodeled"
  | .unsupportedAddrSpace as => s!"address space {as} is outside supported Metal spaces 0..3"
  | .nonExactTranscendental c => s!"non-exact transcendental intrinsic '{c}' disqualifies exact proof"
  | .opaqueType n => s!"opaque struct type '{n}' has unknown layout"
  | .varargFunc => "variadic function signature is unmodeled"
  | .pointerProvenanceCast .inttoptr => "inttoptr breaks pointer provenance"
  | .pointerProvenanceCast .addrspacecast => "addrspacecast crosses address spaces"
  | .pointerProvenanceCast _ => "unsupported pointer provenance cast"
  | .unsupportedKernelArg .raytracing => "raytracing kernel argument is unmodeled"
  | .unsupportedKernelArg .texture => "texture kernel argument disqualifies exact proof/symbolic"
  | .unsupportedKernelArg .sampler => "sampler kernel argument disqualifies exact proof/symbolic"
  | .unsupportedKernelArg _ => "unsupported kernel argument kind"

def FeatureIssue.engineMask : FeatureIssue → Bool × Bool × Bool × Bool × Bool
  | .indirectCall _ | .inlineAsm _ | .unsupportedAddrSpace _ | .varargFunc => (true, true, true, true, true)
  | .unsupportedKernelArg .raytracing => (true, true, true, false, true)
  | .pointerProvenanceCast _ => (false, true, true, true, false)
  | .nonExactTranscendental _ | .opaqueType _ | .unsupportedKernelArg _ => (false, true, true, false, false)

def FeatureIssue.blocksStageB (k : FeatureIssue) : Bool := k.engineMask.1
def FeatureIssue.blocksStageC (k : FeatureIssue) : Bool := k.engineMask.2.1
def FeatureIssue.blocksProve (k : FeatureIssue) : Bool := k.engineMask.2.2.1
def FeatureIssue.blocksOverflow (k : FeatureIssue) : Bool := k.engineMask.2.2.2.1
def FeatureIssue.blocksNan (k : FeatureIssue) : Bool := k.engineMask.2.2.2.2

theorem FeatureIssue.blocks_some_engine (k : FeatureIssue) :
    k.blocksStageB = true ∨ k.blocksStageC = true ∨ k.blocksProve = true ∨
    k.blocksOverflow = true ∨ k.blocksNan = true := by
  cases k with
  | unsupportedKernelArg a => cases a <;> simp [blocksStageB, blocksStageC, blocksProve, blocksOverflow, blocksNan, engineMask]
  | _ => simp [blocksStageB, blocksStageC, blocksProve, blocksOverflow, blocksNan, engineMask]

def EngineSupport.ofIssues (issues : List FeatureIssue) : EngineSupport :=
  { stageB := !issues.any FeatureIssue.blocksStageB
    stageC := !issues.any FeatureIssue.blocksStageC
    prove := !issues.any FeatureIssue.blocksProve
    overflow := !issues.any FeatureIssue.blocksOverflow
    nan := !issues.any FeatureIssue.blocksNan
    disqualifiers := issues.map fun k => (k.tag, k.reason) }

/-! ## Total structural AIR module feature scanners -/

def isSupportedAddrSpace (as : AddrSpace) : Bool := decide (as ≤ 3)
def isIndirectCallee (callee : String) : Bool := callee.isEmpty || callee.startsWith "%" || callee == "indirect"
def isInlineAsmCallee (callee : String) : Bool := callee == "asm" || callee.startsWith "asm " || callee.startsWith "inlineasm"

def nonExactTranscendentalPrefixes : List String :=
  ["air.fast_", "air.sin.", "air.cos.", "air.tan.", "air.asin.", "air.acos.",
   "air.atan", "air.exp", "air.log", "air.pow", "air.rsqrt",
   "air.precise.sin", "air.precise.cos", "air.precise.tan",
   "air.precise.exp", "air.precise.log", "air.precise.pow",
   "llvm.sin.", "llvm.cos.", "llvm.exp", "llvm.log", "llvm.pow"]

def isNonExactTranscendental (callee : String) : Bool :=
  nonExactTranscendentalPrefixes.any (callee.startsWith ·)

def isCleanArgKind : ArgKind → Bool
  | .buffer | .builtin | .threadgroup => true
  | .texture | .sampler | .raytracing | .other => false

def collectTyIssues : Ty → List FeatureIssue
  | .ptr pointee as => (if isSupportedAddrSpace as then [] else [.unsupportedAddrSpace as]) ++ collectTyIssues pointee
  | .vec _ elem | .arr _ elem => collectTyIssues elem
  | .struct fields _ => collectTyListIssues fields
  | .func ret params vararg => (if vararg then [.varargFunc] else []) ++ collectTyIssues ret ++ collectTyListIssues params
  | _ => []
where
  collectTyListIssues : List Ty → List FeatureIssue
    | [] => []
    | t :: ts => collectTyIssues t ++ collectTyListIssues ts

def collectValueIssues : Value → List FeatureIssue
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t | .cexpr t _ => collectTyIssues t
  | .agg t elems => collectTyIssues t ++ collectValueListIssues elems
  | .md _ => []
where
  collectValueListIssues : List Value → List FeatureIssue
    | [] => []
    | v :: vs => collectValueIssues v ++ collectValueListIssues vs

def collectOpIssues : Op → List FeatureIssue
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .extractelement a b | .shufflevector a b _
  | .insertvalue a b _ | .atomicrmw _ a b _ | .store a b _ => collectValueIssues a ++ collectValueIssues b
  | .fneg a | .freeze a | .extractvalue a _ | .condbr a _ _ | .switch a _ _ | .ret (some a) => collectValueIssues a
  | .select c t f | .insertelement c t f | .cmpxchg c t f _ _ _ =>
    collectValueIssues c ++ collectValueIssues t ++ collectValueIssues f
  | .cast op v dst =>
    (match op with | .inttoptr | .addrspacecast => [.pointerProvenanceCast op] | _ => []) ++
      collectValueIssues v ++ collectTyIssues dst
  | .phi inc => inc.flatMap (collectValueIssues ·.1)
  | .gep srcTy base idx => collectTyIssues srcTy ++ collectValueIssues base ++ idx.flatMap collectValueIssues
  | .load ty ptr _ => collectTyIssues ty ++ collectValueIssues ptr
  | .alloca allocTy count _ => collectTyIssues allocTy ++ (count.map collectValueIssues).getD []
  | .call callee fnTy args _ =>
    (if isInlineAsmCallee callee then [.inlineAsm callee]
     else if isIndirectCallee callee then [.indirectCall callee]
     else if isNonExactTranscendental callee then [.nonExactTranscendental callee]
     else []) ++ collectTyIssues fnTy ++ args.flatMap collectValueIssues
  | .ret none | .br _ | .unreachable | .fence _ => []

def collectInstrIssues (ins : Instr) : List FeatureIssue := collectTyIssues ins.ty ++ collectOpIssues ins.op
def collectBlockIssues (blk : Block) : List FeatureIssue := blk.instrs.toList.flatMap collectInstrIssues
def collectFuncIssues (fn : Function) : List FeatureIssue :=
  collectTyIssues fn.ret ++ fn.params.flatMap (collectTyIssues ·.ty) ++ fn.blocks.toList.flatMap collectBlockIssues
def collectGlobalIssues (g : GlobalVar) : List FeatureIssue :=
  (if isSupportedAddrSpace g.as then [] else [.unsupportedAddrSpace g.as]) ++
    collectTyIssues g.ty ++ (g.init.map collectValueIssues).getD []
def collectKernelArgIssues (ka : KernelArg) : List FeatureIssue :=
  (if isCleanArgKind ka.kind then [] else [.unsupportedKernelArg ka.kind]) ++
    match ka.addressSpace with
    | some as => if isSupportedAddrSpace as then [] else [.unsupportedAddrSpace as]
    | none => []
def collectKernelIssues (ki : KernelInfo) : List FeatureIssue := ki.args.flatMap collectKernelArgIssues

def collectModuleIssues (m : Module) : List FeatureIssue :=
  m.opaqueTypes.map .opaqueType ++ m.types.flatMap (collectTyIssues ·.2) ++
    m.globals.flatMap collectGlobalIssues ++ m.kernels.flatMap collectKernelIssues ++
    m.functions.flatMap collectFuncIssues

def checkModuleFeatures (m : Module) : EngineSupport := EngineSupport.ofIssues (collectModuleIssues m)
def isClean (m : Module) : Bool := (collectModuleIssues m).isEmpty

/-! ## Soundness & biconditional theorems -/

theorem ofIssues_disqualifiers_nonempty_iff_restricted (issues : List FeatureIssue) :
    (EngineSupport.ofIssues issues).disqualifiers ≠ [] ↔
      (EngineSupport.ofIssues issues).allSupported = false := by
  unfold EngineSupport.ofIssues EngineSupport.allSupported
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true]
  cases issues with
  | nil => simp
  | cons k ks =>
    simp only [List.map_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    rcases k.blocks_some_engine with h | h | h | h | h <;> grind

theorem disqualifiers_nonempty_iff_restricted (m : Module) :
    (checkModuleFeatures m).disqualifiers ≠ [] ↔
      (checkModuleFeatures m).allSupported = false :=
  ofIssues_disqualifiers_nonempty_iff_restricted (collectModuleIssues m)

theorem disqualifiers_empty_iff_allSupported (m : Module) :
    (checkModuleFeatures m).disqualifiers = [] ↔
      (checkModuleFeatures m).allSupported = true := by
  have h := disqualifiers_nonempty_iff_restricted m
  cases ha : (checkModuleFeatures m).allSupported <;> simp [ha] at h ⊢ <;> exact h

theorem clean_module_supports_all (m : Module) (h : isClean m = true) :
    let s := checkModuleFeatures m
    s.stageB = true ∧ s.stageC = true ∧ s.prove = true ∧
    s.overflow = true ∧ s.nan = true ∧ s.disqualifiers = [] := by
  simp [checkModuleFeatures, EngineSupport.ofIssues, List.isEmpty_iff.mp h]

end AIRLean.Verdict.FeatureCheck
