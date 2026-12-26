import AIRLean.IR.Syntax
import AIRLean.Sem.Layout

/-! # High-Impact MSL Undefined Behavior Verdict Rules (`AIRLean.Verdict.MslUbLint`) -/

namespace AIRLean.Verdict.MslUbLint
open AIRLean.IR AIRLean.Sem

def U16_MAX : Nat := 65535
def CONSTANT_AS_LIMIT : Nat := 65536
def MUL24_SMIN : Int := -8388608
def MUL24_SMAX : Int := 8388607
def MUL24_UMAX : Int := 16777215

inductive MslUbFinding where
  | clampInvertedBounds (fnName : String) (line : Nat)
  | smoothstepInvertedEdges (fnName : String) (line : Nat)
  | vectorLaneOob (fnName : String) (line : Nat) (width : Nat) (laneIdx : Nat)
  | gridAttrTruncation (fnName : String) (attrBits : Nat) (maxGridDim : Nat)
  | constantAddrspace64k (symbolName : String) (byteSize : Nat)
  | mul24Truncation (fnName : String) (line : Nat) (isSigned : Bool) (lhs : Int) (rhs : Int)
  | recursiveCallCycle (entryFn : String) (cyclePath : List String)
  deriving Repr, DecidableEq, Inhabited

def MslUbFinding.ruleId : MslUbFinding → String
  | .clampInvertedBounds .. => "msl-clamp-inverted-bounds"
  | .smoothstepInvertedEdges .. => "msl-smoothstep-inverted-edges"
  | .vectorLaneOob .. => "vector-lane-oob"
  | .gridAttrTruncation .. => "grid-attr-truncation"
  | .constantAddrspace64k .. => "constant-addrspace-64k"
  | .mul24Truncation .. => "mul24-truncation"
  | .recursiveCallCycle .. => "msl-recursive-call-cycle"

/-! ## IEEE-754 f32 Exact Non-NaN Ordering -/

def f32IsNaN (bits : Nat) : Bool :=
  let b := bits &&& 0xFFFFFFFF
  ((b >>> 23) &&& 0xFF) == 0xFF && (b &&& 0x7FFFFF) != 0

def f32OrderKey (bits : Nat) : Int :=
  let b := bits &&& 0xFFFFFFFF; let mag := b &&& 0x7FFFFFFF
  if mag == 0 then 0 else if (b >>> 31) == 1 then -(Int.ofNat mag) else Int.ofNat mag

private def f32Cmp (rel : Int → Int → Prop) [DecidableRel rel] (aBits bBits : Nat) : Bool :=
  !f32IsNaN aBits && !f32IsNaN bBits && decide (rel (f32OrderKey aBits) (f32OrderKey bBits))

def f32Gt (aBits bBits : Nat) : Bool := f32Cmp (· > ·) aBits bBits
def f32Ge (aBits bBits : Nat) : Bool := f32Cmp (· ≥ ·) aBits bBits

private theorem emitIf_sound {p : Prop} [Decidable p] {v f : MslUbFinding}
    (h : (if p then some v else none) = some f) : f = v ∧ p := by
  split at h <;> first | exact ⟨(Option.some.inj h).symm, ‹_›⟩ | cases h

private theorem emitIfBool_sound {b : Bool} {v f : MslUbFinding}
    (h : (if b then some v else none) = some f) : f = v ∧ b = true := by cases b <;> simp_all [eq_comm]

private theorem f32Cmp_sound {rel : Int → Int → Prop} [DecidableRel rel] {a b : Nat} {v f : MslUbFinding}
    (h : (if f32Cmp rel a b then some v else none) = some f) :
    f = v ∧ f32IsNaN a = false ∧ f32IsNaN b = false ∧ rel (f32OrderKey a) (f32OrderKey b) := by
  obtain ⟨hf, hc⟩ := emitIfBool_sound h
  simp only [f32Cmp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  exact ⟨hf, hc.1.1, hc.1.2, hc.2⟩

/-! ## 1–2. `clamp` and `smoothstep` bounds -/

def checkClampInt (fnName : String) (line : Nat) (lo hi : Int) : Option MslUbFinding :=
  if lo > hi then some (.clampInvertedBounds fnName line) else none

def checkClampF32 (fnName : String) (line : Nat) (loBits hiBits : Nat) : Option MslUbFinding :=
  if f32Gt loBits hiBits then some (.clampInvertedBounds fnName line) else none

theorem checkClampInt_sound (fnName : String) (line : Nat) (lo hi : Int) (f : MslUbFinding)
    (h : checkClampInt fnName line lo hi = some f) :
    f = .clampInvertedBounds fnName line ∧ lo > hi := emitIf_sound h

theorem checkClampF32_sound (fnName : String) (line : Nat) (loBits hiBits : Nat) (f : MslUbFinding)
    (h : checkClampF32 fnName line loBits hiBits = some f) :
    f = .clampInvertedBounds fnName line ∧ f32IsNaN loBits = false ∧ f32IsNaN hiBits = false ∧
    f32OrderKey loBits > f32OrderKey hiBits := f32Cmp_sound h

def checkSmoothstepInt (fnName : String) (line : Nat) (edge0 edge1 : Int) : Option MslUbFinding :=
  if edge0 ≥ edge1 then some (.smoothstepInvertedEdges fnName line) else none

def checkSmoothstepF32 (fnName : String) (line : Nat) (e0Bits e1Bits : Nat) : Option MslUbFinding :=
  if f32Ge e0Bits e1Bits then some (.smoothstepInvertedEdges fnName line) else none

theorem checkSmoothstepInt_sound (fnName : String) (line : Nat) (edge0 edge1 : Int) (f : MslUbFinding)
    (h : checkSmoothstepInt fnName line edge0 edge1 = some f) :
    f = .smoothstepInvertedEdges fnName line ∧ edge0 ≥ edge1 := emitIf_sound h

theorem checkSmoothstepF32_sound (fnName : String) (line : Nat) (e0Bits e1Bits : Nat) (f : MslUbFinding)
    (h : checkSmoothstepF32 fnName line e0Bits e1Bits = some f) :
    f = .smoothstepInvertedEdges fnName line ∧ f32IsNaN e0Bits = false ∧ f32IsNaN e1Bits = false ∧
    f32OrderKey e0Bits ≥ f32OrderKey e1Bits := f32Cmp_sound h

/-! ## 3. `vector-lane-oob` -/

def checkVectorLaneOob (fnName : String) (line width laneIdx : Nat) : Option MslUbFinding :=
  if laneIdx ≥ width then some (.vectorLaneOob fnName line width laneIdx) else none

def vecWidthOfValue : Value → Option Nat
  | .local _ (.vec n _) | .global _ (.vec n _) | .undef (.vec n _)
  | .poison (.vec n _) | .zero (.vec n _) | .agg (.vec n _) _ => some n
  | _ => none

def constNatOfValue : Value → Option Nat
  | .int _ v => if v ≥ 0 then some v.toNat else none
  | .zero (.int _) => some 0
  | _ => none

def checkVecInstr (fnName : String) (i : Instr) : Option MslUbFinding :=
  match i.op with
  | .extractelement vec idx | .insertelement vec _ idx =>
    match vecWidthOfValue vec, constNatOfValue idx with
    | some w, some lane => checkVectorLaneOob fnName i.line w lane | _, _ => none
  | _ => none

def scanVectorLaneOob (m : Module) : List MslUbFinding :=
  m.functions.flatMap fun f => f.blocks.toList.flatMap fun blk => blk.instrs.toList.filterMap (checkVecInstr f.name)

theorem checkVectorLaneOob_sound (fnName : String) (line width laneIdx : Nat) (f : MslUbFinding)
    (h : checkVectorLaneOob fnName line width laneIdx = some f) :
    f = .vectorLaneOob fnName line width laneIdx ∧ laneIdx ≥ width := emitIf_sound h

theorem scanVectorLaneOob_sound (m : Module) (f : MslUbFinding) (h : f ∈ scanVectorLaneOob m) :
    ∃ fn ∈ m.functions, ∃ blk ∈ fn.blocks.toList, ∃ i ∈ blk.instrs.toList,
      ∃ w lane, f = .vectorLaneOob fn.name i.line w lane ∧ lane ≥ w := by
  simp only [scanVectorLaneOob, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨fn, hfn, blk, hblk, i, hi, hchk⟩ := h; unfold checkVecInstr at hchk
  split at hchk <;> try cases hchk
  all_goals (split at hchk <;> try cases hchk)
  all_goals
    obtain ⟨hf, hge⟩ := checkVectorLaneOob_sound fn.name i.line _ _ f hchk
    exact ⟨fn, hfn, blk, hblk, i, hi, _, _, hf, hge⟩

/-! ## 4–6. `grid-attr-truncation`, `constant-addrspace-64k`, `mul24-truncation` -/

def checkGridAttrTruncation (fnName : String) (attrBits gridX gridY gridZ : Nat) : Option MslUbFinding :=
  let maxDim := max gridX (max gridY gridZ)
  if attrBits == 16 && maxDim > U16_MAX then some (.gridAttrTruncation fnName attrBits maxDim) else none

theorem checkGridAttrTruncation_sound (fnName : String) (attrBits gx gy gz : Nat) (f : MslUbFinding)
    (h : checkGridAttrTruncation fnName attrBits gx gy gz = some f) :
    f = .gridAttrTruncation fnName 16 (max gx (max gy gz)) ∧ attrBits = 16 ∧
    (gx > 65535 ∨ gy > 65535 ∨ gz > 65535) := by
  unfold checkGridAttrTruncation at h; dsimp +zetaHave only at h
  obtain ⟨hf, hc⟩ := emitIfBool_sound h
  simp only [U16_MAX, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨rfl, hgt⟩ := hc; exact ⟨hf, rfl, by simp [decide_eq_true_eq] at hgt; omega⟩

def checkConstantAddrspace64k (symbolName : String) (addrSpace : AddrSpace) (byteSize : Nat) : Option MslUbFinding :=
  if addrSpace == 2 && byteSize > CONSTANT_AS_LIMIT then some (.constantAddrspace64k symbolName byteSize) else none

def scanModuleConstantAddrspace (m : Module) : List MslUbFinding :=
  let L := Layout.ofModule m
  m.globals.filterMap fun g =>
    if g.as == 2 then (L.info g.ty).toOption.bind fun info => checkConstantAddrspace64k g.name g.as info.alloc
    else none

theorem checkConstantAddrspace64k_sound (symbolName : String) (addrSpace : AddrSpace)
    (byteSize : Nat) (f : MslUbFinding)
    (h : checkConstantAddrspace64k symbolName addrSpace byteSize = some f) :
    f = .constantAddrspace64k symbolName byteSize ∧ addrSpace = 2 ∧ byteSize > 65536 := by
  obtain ⟨hf, hc⟩ := emitIfBool_sound h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact ⟨hf, hc.1, by simpa [CONSTANT_AS_LIMIT] using hc.2⟩

def mul24OutOfRange (isSigned : Bool) (v : Int) : Bool :=
  if isSigned then decide (v < MUL24_SMIN || v > MUL24_SMAX) else decide (v < 0 || v > MUL24_UMAX)

def checkMul24Truncation (fnName : String) (line : Nat) (isSigned : Bool) (lhs rhs : Int) : Option MslUbFinding :=
  if mul24OutOfRange isSigned lhs || mul24OutOfRange isSigned rhs then
    some (.mul24Truncation fnName line isSigned lhs rhs) else none

theorem checkMul24Truncation_sound (fnName : String) (line : Nat) (isSigned : Bool)
    (lhs rhs : Int) (f : MslUbFinding)
    (h : checkMul24Truncation fnName line isSigned lhs rhs = some f) :
    f = .mul24Truncation fnName line isSigned lhs rhs ∧
    (if isSigned then (lhs < -8388608 ∨ lhs > 8388607) ∨ (rhs < -8388608 ∨ rhs > 8388607)
     else (lhs < 0 ∨ lhs > 16777215) ∨ (rhs < 0 ∨ rhs > 16777215)) := by
  obtain ⟨hf, hc⟩ := emitIfBool_sound h
  refine ⟨hf, ?_⟩
  cases isSigned <;> (simp_all [mul24OutOfRange, MUL24_SMIN, MUL24_SMAX, MUL24_UMAX]; try grind)

/-! ## 7. Recursive Call-Graph Cycles -/

abbrev CallGraph := List (String × List String)

def calleesOf (cg : CallGraph) (fn : String) : List String := (cg.find? (·.1 == fn)).map (·.2) |>.getD []

def extractCallGraph (m : Module) : CallGraph :=
  m.functions.filterMap fun f =>
    if f.isDecl then none
    else some (f.name, f.blocks.toList.flatMap fun blk =>
      blk.instrs.toList.filterMap fun i => match i.op with | .call callee _ _ _ => some callee | _ => none)

inductive CallPath (cg : CallGraph) : String → String → Prop where
  | edge {u v : String} : v ∈ calleesOf cg u → CallPath cg u v
  | step {u w v : String} : w ∈ calleesOf cg u → CallPath cg w v → CallPath cg u v

def findPathTo (cg : CallGraph) : Nat → String → String → List String → Option (List String)
  | 0, _, _, _ => none
  | fuel + 1, target, cur, visited =>
    let nexts := calleesOf cg cur
    if nexts.contains target then some [cur, target]
    else if visited.contains cur then none
    else nexts.findSome? fun nxt => (findPathTo cg fuel target nxt (cur :: visited)).map (cur :: ·)

def findCallCycleFrom (cg : CallGraph) (start : String) : Option MslUbFinding :=
  (findPathTo cg (cg.length + 1) start start []).map (.recursiveCallCycle start)

def findRecursiveCycles (cg : CallGraph) : List MslUbFinding :=
  cg.filterMap fun (fn, _) => findCallCycleFrom cg fn

private theorem findPathTo_sound (cg : CallGraph) :
    ∀ (fuel : Nat) (target cur : String) (visited path : List String),
      findPathTo cg fuel target cur visited = some path → CallPath cg cur target
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, target, cur, visited, path, h => by
    simp only [findPathTo] at h; split at h
    · exact CallPath.edge (List.contains_iff_mem.mp ‹_›)
    · split at h; · cases h
      obtain ⟨nxt, hnxtMem, hnxtRes⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨rest, hsub, _⟩ := Option.map_eq_some_iff.mp hnxtRes
      exact CallPath.step hnxtMem (findPathTo_sound cg fuel target nxt (cur :: visited) rest hsub)

theorem findCallCycleFrom_sound (cg : CallGraph) (start : String) (f : MslUbFinding)
    (h : findCallCycleFrom cg start = some f) :
    (∃ path, f = .recursiveCallCycle start path) ∧ CallPath cg start start := by
  obtain ⟨path, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨⟨path, rfl⟩, findPathTo_sound cg (cg.length + 1) start start [] path hp⟩

end AIRLean.Verdict.MslUbLint
