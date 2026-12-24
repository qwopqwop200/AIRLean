import AIRLean.IR.Syntax

/-!
# Upfront per-engine applicability bitmask (`FeatureCheck`)

Port of UPPAAL `FeatureChecker.cpp`: inspects an AIR `Module` upfront before running any
analysis engine (`stageB`, `stageC`, `prove`, `overflow`, `nan`) and returns an `EngineSupport`
applicability bitmask together with explicit `(tag, reason)` disqualifiers for every unmodeled
or disqualifying IR construct:
* indirect calls (local `%fn` callee or empty callee);
* inline assembly (`asm` / `inlineasm` calls);
* unsupported address spaces (`as > 3`, outside Metal's 0=thread, 1=device, 2=constant, 3=threadgroup);
* non-exact transcendental intrinsics (`air.fast_*`, `air.{sin,cos,tan,exp,log,pow,atan,rsqrt}.*`,
  `llvm.{sin,cos,exp,log,pow}.*`);
* opaque named struct types (`Module.opaqueTypes`);
* vararg function types (`Ty.func _ _ true`);
* pointer-provenance casts (`inttoptr`, `addrspacecast`);
* raytracing / texture / sampler kernel arguments (`ArgKind.raytracing`, `.texture`, `.sampler`).

## Main results
* `clean_module_supports_all` — any clean module (`m.isClean = true`) has all 5 engines enabled
  and `disqualifiers = []`.
* `disqualifiers_nonempty_iff_restricted` — `disqualifiers ≠ []` holds if and only if at least
  one engine in `EngineSupport` is disabled (`allSupported = false`).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Verdict.FeatureCheck
open AIRLean.IR

/-- Per-engine upfront applicability bitmask and human-readable `(tag, reason)` disqualifiers. -/
structure EngineSupport where
  stageB : Bool
  stageC : Bool
  prove : Bool
  overflow : Bool
  nan : Bool
  disqualifiers : List (String × String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether all five analysis engines are supported for this module. -/
def EngineSupport.allSupported (s : EngineSupport) : Bool :=
  s.stageB && s.stageC && s.prove && s.overflow && s.nan

/-- Structured classification of IR constructs that restrict one or more analysis engines. -/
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

/-- Short machine tag for each `FeatureIssue`. -/
def FeatureIssue.tag : FeatureIssue → String
  | .indirectCall _ => "indirect-call"
  | .inlineAsm _ => "inline-asm"
  | .unsupportedAddrSpace _ => "unsupported-addrspace"
  | .nonExactTranscendental _ => "non-exact-transcendental"
  | .opaqueType _ => "opaque-type"
  | .varargFunc => "vararg-func"
  | .pointerProvenanceCast _ => "pointer-provenance-cast"
  | .unsupportedKernelArg _ => "unsupported-kernel-arg"

/-- Human-readable disqualifier explanation. -/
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

/-- Whether `issue` disables Stage B concrete replay. -/
def FeatureIssue.blocksStageB : FeatureIssue → Bool
  | .indirectCall _ | .inlineAsm _ | .unsupportedAddrSpace _ | .varargFunc => true
  | .unsupportedKernelArg .raytracing => true
  | _ => false

/-- Whether `issue` disables Stage C symbolic search. -/
def FeatureIssue.blocksStageC : FeatureIssue → Bool
  | .indirectCall _ | .inlineAsm _ | .unsupportedAddrSpace _ | .nonExactTranscendental _
  | .opaqueType _ | .varargFunc | .pointerProvenanceCast _ | .unsupportedKernelArg _ => true

/-- Whether `issue` disables exact Lean `prove`. -/
def FeatureIssue.blocksProve : FeatureIssue → Bool
  | .indirectCall _ | .inlineAsm _ | .unsupportedAddrSpace _ | .nonExactTranscendental _
  | .opaqueType _ | .varargFunc | .pointerProvenanceCast _ | .unsupportedKernelArg _ => true

/-- Whether `issue` disables `overflow` analysis. -/
def FeatureIssue.blocksOverflow : FeatureIssue → Bool
  | .indirectCall _ | .inlineAsm _ | .unsupportedAddrSpace _ | .varargFunc
  | .pointerProvenanceCast _ => true
  | _ => false

/-- Whether `issue` disables `nan` analysis. -/
def FeatureIssue.blocksNan : FeatureIssue → Bool
  | .indirectCall _ | .inlineAsm _ | .unsupportedAddrSpace _ | .varargFunc => true
  | .unsupportedKernelArg .raytracing => true
  | _ => false

/-- Every `FeatureIssue` restricts at least one engine (guarantees no spurious disqualifiers). -/
theorem FeatureIssue.blocks_some_engine (k : FeatureIssue) :
    k.blocksStageB = true ∨ k.blocksStageC = true ∨ k.blocksProve = true ∨
    k.blocksOverflow = true ∨ k.blocksNan = true := by
  cases k <;> simp [blocksStageB, blocksStageC, blocksProve, blocksOverflow, blocksNan]

/-- Build an `EngineSupport` bitmask directly from a list of collected `FeatureIssue`s. -/
def EngineSupport.ofIssues (issues : List FeatureIssue) : EngineSupport :=
  { stageB := !issues.any FeatureIssue.blocksStageB
  , stageC := !issues.any FeatureIssue.blocksStageC
  , prove := !issues.any FeatureIssue.blocksProve
  , overflow := !issues.any FeatureIssue.blocksOverflow
  , nan := !issues.any FeatureIssue.blocksNan
  , disqualifiers := issues.map (fun k => (k.tag, k.reason))
  }

/-! ## Total structural AIR module feature scanners -/

/-- Whether an address space is in Metal's modeled range `{0, 1, 2, 3}`. -/
def isSupportedAddrSpace (as : AddrSpace) : Bool :=
  decide (as ≤ 3)

/-- Whether a callee name denotes an indirect call. -/
def isIndirectCallee (callee : String) : Bool :=
  callee.isEmpty || callee.startsWith "%" || callee == "indirect"

/-- Whether a callee name denotes inline assembly. -/
def isInlineAsmCallee (callee : String) : Bool :=
  callee == "asm" || callee.startsWith "asm " || callee.startsWith "inlineasm"

/-- Prefixes of non-exact transcendental math intrinsics. -/
def nonExactTranscendentalPrefixes : List String :=
  [ "air.fast_"
  , "air.sin."
  , "air.cos."
  , "air.tan."
  , "air.asin."
  , "air.acos."
  , "air.atan"
  , "air.exp"
  , "air.log"
  , "air.pow"
  , "air.rsqrt"
  , "air.precise.sin"
  , "air.precise.cos"
  , "air.precise.tan"
  , "air.precise.exp"
  , "air.precise.log"
  , "air.precise.pow"
  , "llvm.sin."
  , "llvm.cos."
  , "llvm.exp"
  , "llvm.log"
  , "llvm.pow"
  ]

/-- Whether a callee name is a non-exact transcendental intrinsic. -/
def isNonExactTranscendental (callee : String) : Bool :=
  nonExactTranscendentalPrefixes.any (fun p => callee.startsWith p)

/-- Whether a kernel argument kind is supported across all engines without restriction. -/
def isCleanArgKind : ArgKind → Bool
  | .buffer | .builtin | .threadgroup => true
  | .texture | .sampler | .raytracing | .other => false

/-- Collect feature issues from a `Ty` (structurally recursive, total). -/
def collectTyIssues : Ty → List FeatureIssue
  | .ptr pointee as =>
    (if isSupportedAddrSpace as then [] else [.unsupportedAddrSpace as]) ++
      collectTyIssues pointee
  | .vec _ elem => collectTyIssues elem
  | .arr _ elem => collectTyIssues elem
  | .struct fields _ => collectTyListIssues fields
  | .func ret params vararg =>
    (if vararg then [.varargFunc] else []) ++
      collectTyIssues ret ++ collectTyListIssues params
  | _ => []
where
  collectTyListIssues : List Ty → List FeatureIssue
    | [] => []
    | t :: ts => collectTyIssues t ++ collectTyListIssues ts

/-- Collect feature issues from a `Value` (inspecting embedded types). -/
def collectValueIssues : Value → List FeatureIssue
  | .local _ t | .global _ t | .int t _ | .float t _ | .null t | .undef t | .poison t
  | .zero t => collectTyIssues t
  | .agg t elems => collectTyIssues t ++ collectValueListIssues elems
  | .cexpr t _ => collectTyIssues t
  | .md _ => []
where
  collectValueListIssues : List Value → List FeatureIssue
    | [] => []
    | v :: vs => collectValueIssues v ++ collectValueListIssues vs

/-- Collect feature issues from a single instruction `Op`. -/
def collectOpIssues : Op → List FeatureIssue
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .extractelement a b | .shufflevector a b _
  | .insertvalue a b _ | .atomicrmw _ a b _ =>
    collectValueIssues a ++ collectValueIssues b
  | .fneg a | .freeze a | .extractvalue a _ => collectValueIssues a
  | .select c t f | .insertelement c t f | .cmpxchg c t f _ _ _ =>
    collectValueIssues c ++ collectValueIssues t ++ collectValueIssues f
  | .cast op v dst =>
    (match op with
      | .inttoptr | .addrspacecast => [.pointerProvenanceCast op]
      | _ => []) ++ collectValueIssues v ++ collectTyIssues dst
  | .phi inc => inc.flatMap (fun p => collectValueIssues p.1)
  | .gep srcTy base idx =>
    collectTyIssues srcTy ++ collectValueIssues base ++ idx.flatMap collectValueIssues
  | .load ty ptr _ => collectTyIssues ty ++ collectValueIssues ptr
  | .store v ptr _ => collectValueIssues v ++ collectValueIssues ptr
  | .alloca allocTy count _ =>
    collectTyIssues allocTy ++ (match count with | some c => collectValueIssues c | none => [])
  | .call callee fnTy args _ =>
    (if isInlineAsmCallee callee then [.inlineAsm callee]
     else if isIndirectCallee callee then [.indirectCall callee]
     else if isNonExactTranscendental callee then [.nonExactTranscendental callee]
     else []) ++ collectTyIssues fnTy ++ args.flatMap collectValueIssues
  | .condbr c _ _ | .switch c _ _ => collectValueIssues c
  | .ret (some v) => collectValueIssues v
  | .ret none | .br _ | .unreachable | .fence _ => []

/-- Collect feature issues from an `Instr`. -/
def collectInstrIssues (ins : Instr) : List FeatureIssue :=
  collectTyIssues ins.ty ++ collectOpIssues ins.op

/-- Collect feature issues from a `Block`. -/
def collectBlockIssues (blk : Block) : List FeatureIssue :=
  blk.instrs.toList.flatMap collectInstrIssues

/-- Collect feature issues from a `Function`. -/
def collectFuncIssues (fn : Function) : List FeatureIssue :=
  collectTyIssues fn.ret ++
    fn.params.flatMap (fun p => collectTyIssues p.ty) ++
    fn.blocks.toList.flatMap collectBlockIssues

/-- Collect feature issues from a `GlobalVar`. -/
def collectGlobalIssues (g : GlobalVar) : List FeatureIssue :=
  (if isSupportedAddrSpace g.as then [] else [.unsupportedAddrSpace g.as]) ++
    collectTyIssues g.ty ++
    (match g.init with | some v => collectValueIssues v | none => [])

/-- Collect feature issues from a `KernelArg`. -/
def collectKernelArgIssues (ka : KernelArg) : List FeatureIssue :=
  (if isCleanArgKind ka.kind then [] else [.unsupportedKernelArg ka.kind]) ++
    (match ka.addressSpace with
      | some as => if isSupportedAddrSpace as then [] else [.unsupportedAddrSpace as]
      | none => [])

/-- Collect feature issues from a `KernelInfo`. -/
def collectKernelIssues (ki : KernelInfo) : List FeatureIssue :=
  ki.args.flatMap collectKernelArgIssues

/-- Collect all feature issues across an entire AIR `Module` (total). -/
def collectModuleIssues (m : Module) : List FeatureIssue :=
  m.opaqueTypes.map FeatureIssue.opaqueType ++
    m.types.flatMap (fun p => collectTyIssues p.2) ++
    m.globals.flatMap collectGlobalIssues ++
    m.kernels.flatMap collectKernelIssues ++
    m.functions.flatMap collectFuncIssues

/-- **Upfront per-engine applicability checker (`checkModuleFeatures`)**:
inspects an AIR `Module` for unmodeled/disqualifying constructs and returns the per-engine
support bitmask plus explicit `(tag, reason)` disqualifiers. -/
def checkModuleFeatures (m : Module) : EngineSupport :=
  EngineSupport.ofIssues (collectModuleIssues m)

/-- Decidable cleanliness predicate: `m` contains no disqualifying features for any engine. -/
def isClean (m : Module) : Bool :=
  (collectModuleIssues m).isEmpty

/-! ## Soundness & biconditional theorems -/

/-- For any issue list, `disqualifiers ≠ []` iff at least one engine is restricted. -/
theorem ofIssues_disqualifiers_nonempty_iff_restricted (issues : List FeatureIssue) :
    (EngineSupport.ofIssues issues).disqualifiers ≠ [] ↔
      (EngineSupport.ofIssues issues).allSupported = false := by
  unfold EngineSupport.ofIssues EngineSupport.allSupported
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true]
  constructor
  · intro hne
    cases issues with
    | nil => exact absurd rfl hne
    | cons k ks =>
      rcases k.blocks_some_engine with hB | hC | hP | hO | hN
      · left; left; left; left; exact ⟨k, by simp, hB⟩
      · left; left; left; right; exact ⟨k, by simp, hC⟩
      · left; left; right; exact ⟨k, by simp, hP⟩
      · left; right; exact ⟨k, by simp, hO⟩
      · right; exact ⟨k, by simp, hN⟩
  · intro hres hnil
    have his : issues = [] := List.map_eq_nil_iff.mp hnil
    subst his
    rcases hres with (((⟨_, hm, _⟩ | ⟨_, hm, _⟩) | ⟨_, hm, _⟩) | ⟨_, hm, _⟩) | ⟨_, hm, _⟩ <;>
      cases hm

/-- **Exact biconditional (`disqualifiers_nonempty_iff_restricted`)**:
`(checkModuleFeatures m).disqualifiers ≠ []` holds if and only if at least one engine in
`checkModuleFeatures m` is disabled (`allSupported = false`). -/
theorem disqualifiers_nonempty_iff_restricted (m : Module) :
    (checkModuleFeatures m).disqualifiers ≠ [] ↔
      (checkModuleFeatures m).allSupported = false :=
  ofIssues_disqualifiers_nonempty_iff_restricted (collectModuleIssues m)

/-- Equivalent positive form: `disqualifiers = []` iff all 5 engines are enabled. -/
theorem disqualifiers_empty_iff_allSupported (m : Module) :
    (checkModuleFeatures m).disqualifiers = [] ↔
      (checkModuleFeatures m).allSupported = true := by
  have h := disqualifiers_nonempty_iff_restricted m
  cases ha : (checkModuleFeatures m).allSupported <;> simp [ha] at h ⊢
  · exact h
  · exact h

/-- **Clean module theorem (`clean_module_supports_all`)**:
any clean AIR module (`isClean m = true`) supports all 5 engines (`stageB`, `stageC`, `prove`,
`overflow`, `nan`) with `disqualifiers = []`. -/
theorem clean_module_supports_all (m : Module) (h : isClean m = true) :
    let s := checkModuleFeatures m
    s.stageB = true ∧ s.stageC = true ∧ s.prove = true ∧
    s.overflow = true ∧ s.nan = true ∧ s.disqualifiers = [] := by
  unfold isClean at h
  have hnil : collectModuleIssues m = [] := List.isEmpty_iff.mp h
  simp [checkModuleFeatures, EngineSupport.ofIssues, hnil]

/-- The empty default module `{}` is clean and supports all 5 engines. -/
theorem empty_module_supports_all :
    let s := checkModuleFeatures {}
    s.stageB = true ∧ s.stageC = true ∧ s.prove = true ∧
    s.overflow = true ∧ s.nan = true ∧ s.disqualifiers = [] :=
  clean_module_supports_all {} rfl

/-- Monotonicity: adding more issues can never re-enable an already disabled engine. -/
theorem ofIssues_append_mono (xs ys : List FeatureIssue) :
    let s1 := EngineSupport.ofIssues xs
    let s2 := EngineSupport.ofIssues (xs ++ ys)
    (s2.stageB = true → s1.stageB = true) ∧
    (s2.stageC = true → s1.stageC = true) ∧
    (s2.prove = true → s1.prove = true) ∧
    (s2.overflow = true → s1.overflow = true) ∧
    (s2.nan = true → s1.nan = true) := by
  simp only [EngineSupport.ofIssues, Bool.not_eq_true', List.any_append, Bool.or_eq_false_iff]
  exact ⟨fun h => h.1, fun h => h.1, fun h => h.1, fun h => h.1, fun h => h.1⟩

end AIRLean.Verdict.FeatureCheck
