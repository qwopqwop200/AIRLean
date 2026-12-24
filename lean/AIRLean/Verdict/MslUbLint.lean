import AIRLean.IR.Syntax
import AIRLean.Sem.Layout

/-!
# High-Impact MSL Undefined Behavior Verdict Rules

Pure Lean 4 decidable checkers and soundness proofs for high-impact Metal Shading Language (MSL)
undefined behavior classes:
1. `clamp(x, lo, hi)` with inverted bounds (`lo > hi`) — MSL 6.2.
2. `smoothstep(edge0, edge1, x)` with `edge0 >= edge1` — MSL 6.2.
3. `vector-lane-oob`: dynamic or constant vector subscript `idx >= width`.
4. `grid-attr-truncation`: `ushort`/`uint16_t` grid position attribute when dispatched grid dim > 65535.
5. `constant-addrspace-64k`: `constant` address space (`addrspace(2)`) allocation > 65536 bytes.
6. `mul24-truncation`: 24-bit integer multiply operand outside signed `[-2^23, 2^23-1]` or unsigned `[0, 2^24-1]`.
7. `recursive-call-cycle`: recursive call-graph cycle in linked AIR (disallowed by MSL).

## Proved Soundness Theorems
* `checkClampInt_sound`, `checkClampF32_sound`
* `checkSmoothstepInt_sound`, `checkSmoothstepF32_sound`
* `checkVectorLaneOob_sound`, `scanVectorLaneOob_sound`
* `checkGridAttrTruncation_sound`
* `checkConstantAddrspace64k_sound`
* `checkMul24Truncation_sound`
* `findCallCycleFrom_sound`
-/

namespace AIRLean.Verdict.MslUbLint
open AIRLean.IR AIRLean.Sem

/-- Maximum value representable in an unsigned 16-bit grid attribute (`ushort` / `uint16_t`). -/
def U16_MAX : Nat := 65535

/-- Maximum byte size for a `constant` (`addrspace(2)`) parameter/buffer on Apple GPUs (64 KiB). -/
def CONSTANT_AS_LIMIT : Nat := 65536

/-- Signed 24-bit `mul24` minimum operand (`-2^23`). -/
def MUL24_SMIN : Int := -8388608

/-- Signed 24-bit `mul24` maximum operand (`2^23 - 1`). -/
def MUL24_SMAX : Int := 8388607

/-- Unsigned 24-bit `mul24` maximum operand (`2^24 - 1`). -/
def MUL24_UMAX : Int := 16777215

/-- High-impact MSL undefined behavior finding. -/
inductive MslUbFinding where
  | clampInvertedBounds (fnName : String) (line : Nat)
  | smoothstepInvertedEdges (fnName : String) (line : Nat)
  | vectorLaneOob (fnName : String) (line : Nat) (width : Nat) (laneIdx : Nat)
  | gridAttrTruncation (fnName : String) (attrBits : Nat) (maxGridDim : Nat)
  | constantAddrspace64k (symbolName : String) (byteSize : Nat)
  | mul24Truncation (fnName : String) (line : Nat) (isSigned : Bool) (lhs : Int) (rhs : Int)
  | recursiveCallCycle (entryFn : String) (cyclePath : List String)
  deriving Repr, DecidableEq, Inhabited

/-- Canonical rule identifier string for each MSL UB finding. -/
def MslUbFinding.ruleId : MslUbFinding → String
  | .clampInvertedBounds .. => "msl-clamp-inverted-bounds"
  | .smoothstepInvertedEdges .. => "msl-smoothstep-inverted-edges"
  | .vectorLaneOob .. => "vector-lane-oob"
  | .gridAttrTruncation .. => "grid-attr-truncation"
  | .constantAddrspace64k .. => "constant-addrspace-64k"
  | .mul24Truncation .. => "mul24-truncation"
  | .recursiveCallCycle .. => "msl-recursive-call-cycle"

/-! ## IEEE-754 f32 Exact Non-NaN Ordering -/

/-- True iff 32-bit IEEE pattern `bits` is NaN (exponent 0xFF and nonzero mantissa). -/
def f32IsNaN (bits : Nat) : Bool :=
  let b := bits &&& 0xFFFFFFFF
  ((b >>> 23) &&& 0xFF) == 0xFF && (b &&& 0x7FFFFF) != 0

/-- Order-preserving integer key for non-NaN IEEE-754 f32 values (`+0.0` and `-0.0` both map to `0`). -/
def f32OrderKey (bits : Nat) : Int :=
  let b := bits &&& 0xFFFFFFFF
  let mag := b &&& 0x7FFFFFFF
  if mag == 0 then
    0
  else if (b >>> 31) == 1 then
    -(Int.ofNat mag)
  else
    Int.ofNat mag

/-- Exact IEEE-754 `a > b` predicate on f32 bit patterns (false if either is NaN). -/
def f32Gt (aBits bBits : Nat) : Bool :=
  !f32IsNaN aBits && !f32IsNaN bBits && decide (f32OrderKey aBits > f32OrderKey bBits)

/-- Exact IEEE-754 `a >= b` predicate on f32 bit patterns (false if either is NaN). -/
def f32Ge (aBits bBits : Nat) : Bool :=
  !f32IsNaN aBits && !f32IsNaN bBits && decide (f32OrderKey aBits ≥ f32OrderKey bBits)

/-! ## 1. `clamp(x, lo, hi)` with `lo > hi` -/

/-- Check integer `clamp(x, lo, hi)` bounds: UB when `lo > hi`. -/
def checkClampInt (fnName : String) (line : Nat) (lo hi : Int) : Option MslUbFinding :=
  if lo > hi then some (.clampInvertedBounds fnName line) else none

/-- Check f32 `clamp(x, lo, hi)` bounds: UB when non-NaN `lo > hi`. -/
def checkClampF32 (fnName : String) (line : Nat) (loBits hiBits : Nat) : Option MslUbFinding :=
  if f32Gt loBits hiBits then some (.clampInvertedBounds fnName line) else none

theorem checkClampInt_sound (fnName : String) (line : Nat) (lo hi : Int) (f : MslUbFinding)
    (h : checkClampInt fnName line lo hi = some f) :
    f = .clampInvertedBounds fnName line ∧ lo > hi := by
  unfold checkClampInt at h
  split at h
  · rename_i hgt
    injection h with hf
    exact ⟨hf.symm, hgt⟩
  · cases h

theorem checkClampF32_sound (fnName : String) (line : Nat) (loBits hiBits : Nat) (f : MslUbFinding)
    (h : checkClampF32 fnName line loBits hiBits = some f) :
    f = .clampInvertedBounds fnName line ∧
    f32IsNaN loBits = false ∧ f32IsNaN hiBits = false ∧
    f32OrderKey loBits > f32OrderKey hiBits := by
  unfold checkClampF32 at h
  split at h
  · rename_i hgt
    injection h with hf
    unfold f32Gt at hgt
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgt
    exact ⟨hf.symm, hgt.1.1, hgt.1.2, hgt.2⟩
  · cases h

/-! ## 2. `smoothstep(edge0, edge1, x)` with `edge0 >= edge1` -/

/-- Check integer `smoothstep` edges: UB when `edge0 >= edge1`. -/
def checkSmoothstepInt (fnName : String) (line : Nat) (edge0 edge1 : Int) : Option MslUbFinding :=
  if edge0 ≥ edge1 then some (.smoothstepInvertedEdges fnName line) else none

/-- Check f32 `smoothstep(edge0, edge1, x)` edges: UB when non-NaN `edge0 >= edge1`. -/
def checkSmoothstepF32 (fnName : String) (line : Nat) (e0Bits e1Bits : Nat) : Option MslUbFinding :=
  if f32Ge e0Bits e1Bits then some (.smoothstepInvertedEdges fnName line) else none

theorem checkSmoothstepInt_sound (fnName : String) (line : Nat) (edge0 edge1 : Int) (f : MslUbFinding)
    (h : checkSmoothstepInt fnName line edge0 edge1 = some f) :
    f = .smoothstepInvertedEdges fnName line ∧ edge0 ≥ edge1 := by
  unfold checkSmoothstepInt at h
  split at h
  · rename_i hge
    injection h with hf
    exact ⟨hf.symm, hge⟩
  · cases h

theorem checkSmoothstepF32_sound (fnName : String) (line : Nat) (e0Bits e1Bits : Nat) (f : MslUbFinding)
    (h : checkSmoothstepF32 fnName line e0Bits e1Bits = some f) :
    f = .smoothstepInvertedEdges fnName line ∧
    f32IsNaN e0Bits = false ∧ f32IsNaN e1Bits = false ∧
    f32OrderKey e0Bits ≥ f32OrderKey e1Bits := by
  unfold checkSmoothstepF32 at h
  split at h
  · rename_i hge
    injection h with hf
    unfold f32Ge at hge
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hge
    exact ⟨hf.symm, hge.1.1, hge.1.2, hge.2⟩
  · cases h

/-! ## 3. `vector-lane-oob`: Vector Subscript >= Width -/

/-- Check a single vector subscript against its vector width `width`. -/
def checkVectorLaneOob (fnName : String) (line width laneIdx : Nat) : Option MslUbFinding :=
  if laneIdx ≥ width then some (.vectorLaneOob fnName line width laneIdx) else none

/-- Extract the vector width of an IR `Value` if its type is `.vec n _`. -/
def vecWidthOfValue : Value → Option Nat
  | .local _ (.vec n _) | .global _ (.vec n _) | .undef (.vec n _)
  | .poison (.vec n _) | .zero (.vec n _) | .agg (.vec n _) _ => some n
  | _ => none

/-- Extract a non-negative integer constant from an IR `Value`. -/
def constNatOfValue : Value → Option Nat
  | .int _ v => if v ≥ 0 then some v.toNat else none
  | .zero (.int _) => some 0
  | _ => none

/-- Check an AIR `extractelement` or `insertelement` instruction for constant out-of-range lane index. -/
def checkVecInstr (fnName : String) (i : Instr) : Option MslUbFinding :=
  match i.op with
  | .extractelement vec idx | .insertelement vec _ idx =>
    match vecWidthOfValue vec, constNatOfValue idx with
    | some w, some lane => checkVectorLaneOob fnName i.line w lane
    | _, _ => none
  | _ => none

/-- Scan an AIR `Module` for out-of-bounds vector lane accesses. -/
def scanVectorLaneOob (m : Module) : List MslUbFinding :=
  m.functions.flatMap fun f =>
    f.blocks.toList.flatMap fun blk =>
      blk.instrs.toList.filterMap (checkVecInstr f.name)

theorem checkVectorLaneOob_sound (fnName : String) (line width laneIdx : Nat) (f : MslUbFinding)
    (h : checkVectorLaneOob fnName line width laneIdx = some f) :
    f = .vectorLaneOob fnName line width laneIdx ∧ laneIdx ≥ width := by
  unfold checkVectorLaneOob at h
  split at h
  · rename_i hge
    injection h with hf
    exact ⟨hf.symm, hge⟩
  · cases h

theorem scanVectorLaneOob_sound (m : Module) (f : MslUbFinding) (h : f ∈ scanVectorLaneOob m) :
    ∃ fn ∈ m.functions, ∃ blk ∈ fn.blocks.toList, ∃ i ∈ blk.instrs.toList,
      ∃ w lane, f = .vectorLaneOob fn.name i.line w lane ∧ lane ≥ w := by
  unfold scanVectorLaneOob at h
  rw [List.mem_flatMap] at h
  obtain ⟨fn, hfn, hblk⟩ := h
  rw [List.mem_flatMap] at hblk
  obtain ⟨blk, hblkMem, hi⟩ := hblk
  rw [List.mem_filterMap] at hi
  obtain ⟨i, hiMem, hchk⟩ := hi
  unfold checkVecInstr at hchk
  cases hop : i.op with
  | extractelement vec idx =>
    simp only [hop] at hchk
    cases hw : vecWidthOfValue vec with
    | none => simp [hw] at hchk
    | some w =>
      cases hl : constNatOfValue idx with
      | none => simp [hw, hl] at hchk
      | some lane =>
        simp only [hw, hl] at hchk
        obtain ⟨hf, hge⟩ := checkVectorLaneOob_sound fn.name i.line w lane f hchk
        exact ⟨fn, hfn, blk, hblkMem, i, hiMem, w, lane, hf, hge⟩
  | insertelement vec elt idx =>
    simp only [hop] at hchk
    cases hw : vecWidthOfValue vec with
    | none => simp [hw] at hchk
    | some w =>
      cases hl : constNatOfValue idx with
      | none => simp [hw, hl] at hchk
      | some lane =>
        simp only [hw, hl] at hchk
        obtain ⟨hf, hge⟩ := checkVectorLaneOob_sound fn.name i.line w lane f hchk
        exact ⟨fn, hfn, blk, hblkMem, i, hiMem, w, lane, hf, hge⟩
  | _ => simp [hop] at hchk

/-! ## 4. `grid-attr-truncation`: `ushort`/`uint16_t` Grid Dim > 65535 -/

/-- Check whether a kernel grid position attribute of bit width `attrBits` (e.g. 16 for `ushort`)
silently truncates a dispatched 3D grid `(gridX, gridY, gridZ)`. -/
def checkGridAttrTruncation (fnName : String) (attrBits gridX gridY gridZ : Nat) :
    Option MslUbFinding :=
  let maxDim := max gridX (max gridY gridZ)
  if attrBits == 16 && maxDim > U16_MAX then
    some (.gridAttrTruncation fnName attrBits maxDim)
  else
    none

theorem checkGridAttrTruncation_sound (fnName : String) (attrBits gx gy gz : Nat) (f : MslUbFinding)
    (h : checkGridAttrTruncation fnName attrBits gx gy gz = some f) :
    f = .gridAttrTruncation fnName 16 (max gx (max gy gz)) ∧
    attrBits = 16 ∧
    (gx > 65535 ∨ gy > 65535 ∨ gz > 65535) := by
  unfold checkGridAttrTruncation at h
  dsimp +zetaHave only at h
  split at h
  · rename_i hcond
    injection h with hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hbits, hgt⟩
    subst hbits
    unfold U16_MAX at hgt
    exact ⟨hf.symm, rfl, by omega⟩
  · cases h

/-! ## 5. `constant-addrspace-64k`: `addrspace(2)` > 65536 Bytes -/

/-- Check whether a `constant` address-space (`addrspace(2)`) object exceeds the 64 KiB hardware cap. -/
def checkConstantAddrspace64k (symbolName : String) (addrSpace : AddrSpace) (byteSize : Nat) :
    Option MslUbFinding :=
  if addrSpace == 2 && byteSize > CONSTANT_AS_LIMIT then
    some (.constantAddrspace64k symbolName byteSize)
  else
    none

/-- Scan all `addrspace(2)` globals of an AIR `Module` using `AIRLean.Sem.Layout`. -/
def scanModuleConstantAddrspace (m : Module) : List MslUbFinding :=
  let L := Layout.ofModule m
  m.globals.filterMap fun g =>
    if g.as == 2 then
      match L.info g.ty with
      | .ok info => checkConstantAddrspace64k g.name g.as info.alloc
      | .error _ => none
    else
      none

theorem checkConstantAddrspace64k_sound (symbolName : String) (addrSpace : AddrSpace)
    (byteSize : Nat) (f : MslUbFinding)
    (h : checkConstantAddrspace64k symbolName addrSpace byteSize = some f) :
    f = .constantAddrspace64k symbolName byteSize ∧ addrSpace = 2 ∧ byteSize > 65536 := by
  unfold checkConstantAddrspace64k at h
  split at h
  · rename_i hcond
    injection h with hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    unfold CONSTANT_AS_LIMIT at hcond
    exact ⟨hf.symm, hcond.1, hcond.2⟩
  · cases h

/-! ## 6. `mul24-truncation`: 24-Bit Operand Overflow -/

/-- True iff `v` lies outside the representable 24-bit range for `mul24`. -/
def mul24OutOfRange (isSigned : Bool) (v : Int) : Bool :=
  if isSigned then
    decide (v < MUL24_SMIN || v > MUL24_SMAX)
  else
    decide (v < 0 || v > MUL24_UMAX)

/-- Check `mul24(lhs, rhs)` operands for silent 24-bit truncation UB. -/
def checkMul24Truncation (fnName : String) (line : Nat) (isSigned : Bool) (lhs rhs : Int) :
    Option MslUbFinding :=
  if mul24OutOfRange isSigned lhs || mul24OutOfRange isSigned rhs then
    some (.mul24Truncation fnName line isSigned lhs rhs)
  else
    none

theorem checkMul24Truncation_sound (fnName : String) (line : Nat) (isSigned : Bool)
    (lhs rhs : Int) (f : MslUbFinding)
    (h : checkMul24Truncation fnName line isSigned lhs rhs = some f) :
    f = .mul24Truncation fnName line isSigned lhs rhs ∧
    (if isSigned then
      (lhs < -8388608 ∨ lhs > 8388607) ∨ (rhs < -8388608 ∨ rhs > 8388607)
     else
      (lhs < 0 ∨ lhs > 16777215) ∨ (rhs < 0 ∨ rhs > 16777215)) := by
  unfold checkMul24Truncation at h
  split at h
  · rename_i hcond
    injection h with hf
    refine ⟨hf.symm, ?_⟩
    simp only [Bool.or_eq_true] at hcond
    cases isSigned with
    | true =>
      simp only [↓reduceIte]
      unfold mul24OutOfRange MUL24_SMIN MUL24_SMAX at hcond
      simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hcond
      exact hcond
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold mul24OutOfRange MUL24_UMAX at hcond
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hcond
      exact hcond
  · cases h

/-! ## 7. Recursive Call-Graph Cycles in Linked AIR -/

/-- Direct call graph represented as an adjacency list `(caller, callees)`. -/
abbrev CallGraph := List (String × List String)

/-- Direct callees of `fn` in `cg`. -/
def calleesOf (cg : CallGraph) (fn : String) : List String :=
  match cg.find? (fun e => e.1 == fn) with
  | some (_, cs) => cs
  | none => []

/-- Extract the direct call graph of all defined functions in an AIR `Module`. -/
def extractCallGraph (m : Module) : CallGraph :=
  m.functions.filterMap fun f =>
    if f.isDecl then none
    else
      let cs := f.blocks.toList.flatMap fun blk =>
        blk.instrs.toList.filterMap fun i =>
          match i.op with
          | .call callee _ _ _ => some callee
          | _ => none
      some (f.name, cs)

/-- Semantic non-empty directed path in `cg`: `u` can call `v` in one or more steps. -/
inductive CallPath (cg : CallGraph) : String → String → Prop where
  | edge {u v : String} : v ∈ calleesOf cg u → CallPath cg u v
  | step {u w v : String} : w ∈ calleesOf cg u → CallPath cg w v → CallPath cg u v

/-- Fuel-bounded DFS checking whether `cur` can reach `target` in one or more call steps.
Returns the concrete witness call path `[cur, ..., target]` on success. -/
def findPathTo (cg : CallGraph) : Nat → String → String → List String → Option (List String)
  | 0, _, _, _ => none
  | fuel + 1, target, cur, visited =>
    let nexts := calleesOf cg cur
    if nexts.contains target then
      some [cur, target]
    else if visited.contains cur then
      none
    else
      let visited' := cur :: visited
      nexts.findSome? fun nxt =>
        match findPathTo cg fuel target nxt visited' with
        | some rest => some (cur :: rest)
        | none => none

/-- Check whether `start` lies on a recursive call-graph cycle in `cg`. -/
def findCallCycleFrom (cg : CallGraph) (start : String) : Option MslUbFinding :=
  match findPathTo cg (cg.length + 1) start start [] with
  | some path => some (.recursiveCallCycle start path)
  | none => none

/-- Scan every function in `cg` for recursive call cycles. -/
def findRecursiveCycles (cg : CallGraph) : List MslUbFinding :=
  cg.filterMap fun (fn, _) => findCallCycleFrom cg fn

private theorem findPathTo_sound (cg : CallGraph) :
    ∀ (fuel : Nat) (target cur : String) (visited path : List String),
      findPathTo cg fuel target cur visited = some path →
      CallPath cg cur target
  | 0, _, _, _, _, h => by simp [findPathTo] at h
  | fuel + 1, target, cur, visited, path, h => by
    unfold findPathTo at h
    dsimp +zetaHave only at h
    split at h
    · rename_i hmem
      exact CallPath.edge (List.contains_iff_mem.mp hmem)
    · split at h
      · cases h
      · have hsome := List.exists_of_findSome?_eq_some h
        obtain ⟨nxt, hnxtMem, hnxtRes⟩ := hsome
        cases hrec : findPathTo cg fuel target nxt (cur :: visited) with
        | none => simp [hrec] at hnxtRes
        | some rest =>
          exact CallPath.step hnxtMem (findPathTo_sound cg fuel target nxt (cur :: visited) rest hrec)

/-- Soundness of `findCallCycleFrom`: every reported recursive cycle finding witnesses a genuine
non-empty call cycle `CallPath cg start start`. -/
theorem findCallCycleFrom_sound (cg : CallGraph) (start : String) (f : MslUbFinding)
    (h : findCallCycleFrom cg start = some f) :
    (∃ path, f = .recursiveCallCycle start path) ∧ CallPath cg start start := by
  unfold findCallCycleFrom at h
  cases hp : findPathTo cg (cg.length + 1) start start [] with
  | none => simp [hp] at h
  | some path =>
    simp only [hp, Option.some.injEq] at h
    exact ⟨⟨path, h.symm⟩, findPathTo_sound cg (cg.length + 1) start start [] path hp⟩

end AIRLean.Verdict.MslUbLint
