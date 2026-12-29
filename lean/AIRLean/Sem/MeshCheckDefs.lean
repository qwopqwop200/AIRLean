import AIRLean.IR.Syntax

/-!
# Metal Mesh Shader Output Bounds & Primitive-Count Race Definitions

Lightweight definitions for checking Apple Metal 3 AIR mesh shader invariants
(`air.set_position_mesh`, `air.set_vertex_data_mesh.*`, `air.set_primitive_data_mesh.*`,
`air.set_index_mesh`, and `air.set_primitive_count_mesh`).

Empirical Apple Metal 32023.922 AIR signatures (`xcrun metal -std=metal3.1 -S -emit-llvm`):
* `air.set_position_mesh(mesh, vidx, pos)` — `args[1]` is `vidx` (`0 ≤ vidx < maxVertices`).
* `air.set_vertex_data_mesh.<ty>(mesh, attrIdx, vidx, val)` — `args[1]` is `attrIdx`, `args[2]` is `vidx` (`0 ≤ vidx < maxVertices`).
* `air.set_primitive_data_mesh.<ty>(mesh, attrIdx, pidx, val)` — `args[1]` is `attrIdx`, `args[2]` is `pidx` (`0 ≤ pidx < maxPrimitives`).
* `air.set_index_mesh(mesh, slot, vidx)` — `args[1]` is `slot` (`0 ≤ slot < maxPrimitives * vertsPerPrim`), `args[2]` is `vidx` (`0 ≤ vidx < maxVertices`, emitted as `i8` for `uint8_t`).
* `air.set_primitive_count_mesh(mesh, count)` — `args[1]` is `count` (`0 ≤ count ≤ maxPrimitives`).

Zero-FP invariants:
* `limitsForFunction` resolves limits ONLY from the function's own kernel arguments / metadata
  references (never falls back to unrelated metadata in the module).
* Static `DEFINITE mesh-output-oob` checks are restricted strictly to the unconditional entry block
  `f.blocks[0]` before its terminator (never conditional, dead, or function-constant blocks).
* Scalar `air.thread_position_in_threadgroup` / `air.thread_position_in_grid` (the X coordinate)
  is treated as strictly thread-varying ONLY when `tgX > 1`; linear thread indices
  (`air.thread_index_in_threadgroup`, `air.thread_index_in_simdgroup`) vary when `tgX * tgY * tgZ > 1`.
-/

namespace AIRLean.Sem.MeshCheck
open AIRLean.IR

/-- Declared output limits of a Metal `mesh<V, P, maxVertices, maxPrimitives, topology>` parameter. -/
structure MeshLimits where
  maxVertices : Nat
  maxPrimitives : Nat
  vertsPerPrim : Nat := 3
  deriving Repr, DecidableEq, Inhabited

/-- Maximum number of output index slots (`maxPrimitives * vertsPerPrim`). -/
def MeshLimits.maxIndices (l : MeshLimits) : Nat :=
  l.maxPrimitives * l.vertsPerPrim

/-- A mesh-shader output bounds or primitive-count race finding. -/
structure MeshFinding where
  function : String
  line : Nat
  callee : String
  kind : String
  rule : String
  indexVal : Option Int := none
  limit : Nat
  message : String
  deriving Repr, DecidableEq, Inhabited

private def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def trimChars (cs : List Char) : List Char :=
  ((cs.dropWhile isSpaceChar).reverse.dropWhile isSpaceChar).reverse

private def stripQuotesAndBang (s : String) : String :=
  let cs := trimChars s.toList
  let cs := match cs with | '!' :: rest => rest | _ => cs
  let cs := match cs with | '"' :: rest => rest | _ => cs
  let cs := match cs.reverse with | '"' :: rest => rest.reverse | _ => cs
  String.ofList (trimChars cs)

/-- Parse a decimal `Nat` with optional C++/MSL integer suffix (`u`, `U`, `l`, `L`). -/
private def parseNatToken (s : String) : Option Nat :=
  let cs := trimChars s.toList
  let digits := cs.takeWhile Char.isDigit
  let rest := cs.dropWhile Char.isDigit
  if digits.isEmpty then none
  else if rest.all fun c => c == 'u' || c == 'U' || c == 'l' || c == 'L' then
    (String.ofList digits).toNat?
  else none

/-- Parse a Metal mesh topology name (`triangle`, `line`, `point`, with optional `air.` or `::` prefix). -/
def parseTopology (s : String) : Option Nat :=
  let t := stripQuotesAndBang s
  if t == "triangle" || t == "air.triangle" || t.endsWith "::triangle" then some 3
  else if t == "line" || t == "air.line" || t.endsWith "::line" then some 2
  else if t == "point" || t == "air.point" || t.endsWith "::point" then some 1
  else none

/-- Locate the first token-boundary `"mesh<"` and return the trailing characters after `'<'`. -/
private def dropToMeshArgs (prevBoundary : Bool) : List Char → Option (List Char)
  | [] => none
  | 'm' :: 'e' :: 's' :: 'h' :: '<' :: rest =>
    if prevBoundary then some rest
    else dropToMeshArgs false ('e' :: 's' :: 'h' :: '<' :: rest)
  | c :: rest =>
    dropToMeshArgs (!(c.isAlphanum || c == '_')) rest

/-- Split the template arguments inside `mesh<...>` at nesting depth 0 up to the matching `'>'`. -/
private def splitTopLevelAngle : Nat → List Char → List String → List Char → Option (List String)
  | _, [], _, _ => none
  | 0, '>' :: _, acc, cur =>
    some (acc ++ [String.ofList (trimChars cur.reverse)])
  | 0, ',' :: rest, acc, cur =>
    splitTopLevelAngle 0 rest (acc ++ [String.ofList (trimChars cur.reverse)]) []
  | depth, '<' :: rest, acc, cur =>
    splitTopLevelAngle (depth + 1) rest acc ('<' :: cur)
  | depth + 1, '>' :: rest, acc, cur =>
    splitTopLevelAngle depth rest acc ('>' :: cur)
  | depth, c :: rest, acc, cur =>
    splitTopLevelAngle depth rest acc (c :: cur)

/-- Parse a Metal mesh parameter type name such as
`"mesh<MVert, MPrim, 4, 2, triangle>"` or `"metal::mesh<MVert, void, 4, 2, topology::line>"`. -/
def parseMeshTypeName (s : String) : Option MeshLimits := do
  let after ← dropToMeshArgs true s.toList
  let args ← splitTopLevelAngle 0 after [] []
  match args.reverse with
  | topo :: prims :: verts :: _ =>
    let maxVertices ← parseNatToken verts
    let maxPrimitives ← parseNatToken prims
    let vertsPerPrim ← parseTopology topo
    some { maxVertices, maxPrimitives, vertsPerPrim }
  | _ => none

/-- Split top-level comma-separated items inside `!{ ... }`. -/
private def splitMdTuple (s : String) : Option (List String) :=
  let cs := trimChars s.toList
  let body? := match cs with
    | '!' :: '{' :: rest =>
      match rest.reverse with
      | '}' :: revBody => some revBody.reverse
      | _ => none
    | _ => none
  body?.map fun body =>
    let rec go (inQuote : Bool) (acc : List String) (cur : List Char) : List Char → List String
      | [] => acc ++ [String.ofList (trimChars cur.reverse)]
      | '"' :: rest => go (!inQuote) acc ('"' :: cur) rest
      | ',' :: rest =>
        if inQuote then go inQuote acc (',' :: cur) rest
        else go false (acc ++ [String.ofList (trimChars cur.reverse)]) [] rest
      | c :: rest => go inQuote acc (c :: cur) rest
    go false [] [] body

/-- Parse the trailing integer token from an LLVM typed integer item like `"i32 4"`. -/
private def parseTypedMdNat (s : String) : Option Nat :=
  let parts := (s.splitOn " ").filter (!·.isEmpty)
  match parts.reverse with
  | tok :: _ => parseNatToken tok
  | [] => none

/-- Parse an `!air.mesh_type_info` metadata node:
`!{!"air.mesh_type_info", !verts, !prims, i32 maxVerts, i32 maxPrims, !"air.triangle"}`. -/
def parseMeshTypeInfoMd (raw : String) : Option MeshLimits := do
  let items ← splitMdTuple raw
  match items with
  | head :: _ =>
    if stripQuotesAndBang head != "air.mesh_type_info" then none
    else
      match items.reverse with
      | topo :: prims :: verts :: _ =>
        let maxVertices ← parseTypedMdNat verts
        let maxPrimitives ← parseTypedMdNat prims
        let vertsPerPrim ← parseTopology topo
        some { maxVertices, maxPrimitives, vertsPerPrim }
      | _ => none
  | [] => none

private def isMeshKernelArg (ka : KernelArg) : Bool :=
  ka.builtin == some "air.mesh" || ka.raw.contains "air.mesh"

private def limitsFromMetaRefs (m : Module) (refs : List String) : Option MeshLimits :=
  refs.findSome? fun ref =>
    if ref.startsWith "!" then
      (m.metadata.find? (·.1 == ref)).bind fun (_, raw) => parseMeshTypeInfoMd raw
    else none

/-- Look up declared `MeshLimits` for function `fnName` strictly from its own `KernelInfo`
mesh parameter (`air.arg_type_name` or referenced `!air.mesh_type_info` metadata).
Fails closed (`none`) if the function's own kernel args / metadata refs do not identify limits. -/
def limitsForFunction (m : Module) (fnName : String) : Option MeshLimits :=
  match m.kernels.find? (·.name == fnName) with
  | none => none
  | some ki =>
    match ki.args.findSome? (fun ka => if isMeshKernelArg ka then parseMeshTypeName ka.typeName else none) with
    | some lim => some lim
    | none =>
      ki.args.findSome? fun ka =>
        if isMeshKernelArg ka then limitsFromMetaRefs m ka.raw else none

/-- Extract a raw compile-time integer constant from an AIR `Value`. -/
def constInt? : Value → Option Int
  | .int _ v => some v
  | .zero (.int _) => some 0
  | _ => none

/-- Unsigned two's-complement interpretation of a constant integer operand (`i8 -56` → `200`,
`i32 -1` → `4294967295`), matching Metal's unsigned `uint` / `uint8_t` mesh intrinsic parameters
so valid `uint8_t` vertex indices in `[128, 255]` (emitted as negative `i8` in AIR) do not cause
false positives. -/
def constUnsignedInt? : Value → Option Int
  | .int (.int w) v =>
    if v < 0 && 1 ≤ w && w ≤ 64 then some (Int.emod v ((2 : Int) ^ w))
    else some v
  | .int _ v => some v
  | .zero (.int _) => some 0
  | _ => none

def isVertexDataCallee (callee : String) : Bool :=
  callee == "air.set_vertex_data_mesh" || callee.startsWith "air.set_vertex_data_mesh."

def isPrimitiveDataCallee (callee : String) : Bool :=
  callee == "air.set_primitive_data_mesh" || callee.startsWith "air.set_primitive_data_mesh."

def isMeshOutputIntrinsic (callee : String) : Bool :=
  callee == "air.set_position_mesh" ||
  isVertexDataCallee callee ||
  isPrimitiveDataCallee callee ||
  callee == "air.set_index_mesh" ||
  callee == "air.set_primitive_count_mesh"

/-- Check whether `val` violates `[0, bound)` (`strict = true`) or `[0, bound]` (`strict = false`). -/
def isOutOfBound (val : Int) (bound : Nat) (strict : Bool) : Bool :=
  if strict then val < 0 || val ≥ (bound : Int)
  else val < 0 || val > (bound : Int)

def checkBoundArg (fnName : String) (line : Nat) (callee : String)
    (arg? : Option Value) (bound : Nat) (strict : Bool) (label : String) : List MeshFinding :=
  match arg?.bind constUnsignedInt? with
  | none => []
  | some v =>
    if isOutOfBound v bound strict then
      let msg :=
        if strict then s!"{label} {v} out of bounds [0, {bound})"
        else s!"{label} {v} out of bounds [0, {bound}]"
      [{ function := fnName
         line := line
         callee := callee
         kind := "mesh-output-oob"
         rule := "mesh-output-oob"
         indexVal := some v
         limit := bound
         message := msg }]
    else []

/-- Check a single instruction for compile-time constant out-of-bounds mesh output writes. -/
def checkMeshCallOob (fnName : String) (lim : MeshLimits) (i : Instr) : List MeshFinding :=
  match i.op with
  | .call callee _ args _ =>
    if callee == "air.set_position_mesh" then
      checkBoundArg fnName i.line callee args[1]? lim.maxVertices true "mesh vertex position index"
    else if isVertexDataCallee callee then
      checkBoundArg fnName i.line callee args[2]? lim.maxVertices true "mesh vertex data index"
    else if isPrimitiveDataCallee callee then
      checkBoundArg fnName i.line callee args[2]? lim.maxPrimitives true "mesh primitive data index"
    else if callee == "air.set_index_mesh" then
      checkBoundArg fnName i.line callee args[1]? lim.maxIndices true "mesh index slot" ++
      checkBoundArg fnName i.line callee args[2]? lim.maxVertices true "mesh vertex index"
    else if callee == "air.set_primitive_count_mesh" then
      checkBoundArg fnName i.line callee args[1]? lim.maxPrimitives false "mesh primitive count"
    else []
  | _ => []

/-- Linear thread-index builtins that vary whenever `tgX * tgY * tgZ > 1`. -/
def isLinearThreadIndexArg (ka : KernelArg) : Bool :=
  (ka.kind == .builtin &&
    match ka.builtin with
    | some b => b == "air.thread_index_in_threadgroup" || b == "air.thread_index_in_simdgroup"
    | none => false) ||
  ka.raw.any fun s =>
    s == "air.thread_index_in_threadgroup" ||
    s == "thread_index_in_threadgroup" ||
    s == "air.thread_index_in_simdgroup"

/-- Scalar X-axis position builtins (`uint` `thread_position_in_threadgroup` /
`thread_position_in_grid`) that vary ONLY when `tgX > 1`. -/
def isXAxisThreadPosArg (ka : KernelArg) : Bool :=
  (ka.kind == .builtin &&
    match ka.builtin with
    | some b => b == "air.thread_position_in_threadgroup" || b == "air.thread_position_in_grid"
    | none => false) ||
  ka.raw.any fun s =>
    s == "air.thread_position_in_threadgroup" ||
    s == "thread_position_in_threadgroup" ||
    s == "air.thread_position_in_grid"

/-- True iff kernel argument `ka` is strictly thread-varying within a `(tgX, tgY, tgZ)` threadgroup. -/
def isThreadIndexArg (tgX tgY tgZ : Nat) (ka : KernelArg) : Bool :=
  (tgX * tgY * tgZ > 1 && isLinearThreadIndexArg ka) ||
  (tgX > 1 && isXAxisThreadPosArg ka)

/-- SSA local names of strictly thread-varying index parameters of function `f` under `(tgX, tgY, tgZ)`. -/
def threadIndexParams (m : Module) (f : Function) (tgX tgY tgZ : Nat) : List String :=
  match m.kernels.find? (·.name == f.name) with
  | none => []
  | some ki =>
    ki.args.filterMap fun ka =>
      if isThreadIndexArg tgX tgY tgZ ka then
        (f.params[ka.index]?).map (·.name)
      else none

private def isLocalIn (varying : List String) : Value → Bool
  | .local r _ => varying.contains r
  | _ => false

private def isConstVal (v : Value) : Bool :=
  (constInt? v).isSome

private def isTerminator : Op → Bool
  | .br _ | .condbr _ _ _ | .switch _ _ _ | .ret _ | .unreachable => true
  | _ => false

/-- Update the set of strictly thread-varying SSA locals across bijective/injective operations
(`add`/`sub`/`xor` with a compile-time constant, `zext`/`sext`/`bitcast`, and `freeze`). -/
def updateVarying (varying : List String) (i : Instr) : List String :=
  match i.res with
  | none => varying
  | some r =>
    let keepsInjectivity : Bool :=
      match i.op with
      | .bin .add a b | .bin .sub a b | .bin .xor a b =>
        (isLocalIn varying a && isConstVal b) || (isConstVal a && isLocalIn varying b)
      | .cast .zext v _ | .cast .sext v _ | .cast .bitcast v _ =>
        isLocalIn varying v
      | .freeze v =>
        isLocalIn varying v
      | _ => false
    if keepsInjectivity then r :: varying
    else varying.filter (· != r)

/-- Computed set of strictly thread-varying SSA locals at instruction index `idx` of `f`'s
entry block `f.blocks[0]`, derived from `threadIndexParams m f tgX tgY tgZ`. -/
def entryVarying (m : Module) (f : Function) (tgX tgY tgZ : Nat) (idx : Nat) : List String :=
  match f.blocks[0]? with
  | none => []
  | some b0 => (b0.instrs.toList.take idx).foldl updateVarying (threadIndexParams m f tgX tgY tgZ)

/-- Scan the entry block instructions sequentially (stopping at the block terminator) for
unconditional compile-time OOB mesh output writes. -/
def scanEntryOobAux (fnName : String) (lim : MeshLimits) (instrs : Array Instr) :
    Nat → Nat → List MeshFinding
  | 0, _ => []
  | fuel + 1, idx =>
    match instrs[idx]? with
    | none => []
    | some i =>
      if isTerminator i.op then []
      else checkMeshCallOob fnName lim i ++ scanEntryOobAux fnName lim instrs fuel (idx + 1)

/-- Check `f`'s unconditional entry block `f.blocks[0]` for compile-time OOB mesh output writes. -/
def checkEntryOob (f : Function) (lim : MeshLimits) : List MeshFinding :=
  match f.blocks[0]? with
  | none => []
  | some b0 => scanEntryOobAux f.name lim b0.instrs b0.instrs.size 0

/-- Scan the entry block instructions sequentially (stopping at the block terminator) for
unconditional thread-varying `air.set_primitive_count_mesh` calls. -/
def scanEntryPrimCountRaceAux (fnName : String) (lim : MeshLimits) (totalThreads : Nat)
    (instrs : Array Instr) : Nat → Nat → List String → List MeshFinding
  | 0, _, _ => []
  | fuel + 1, idx, varying =>
    match instrs[idx]? with
    | none => []
    | some i =>
      if isTerminator i.op then []
      else
        let hit : List MeshFinding :=
          match i.op with
          | .call callee _ args _ =>
            if callee == "air.set_primitive_count_mesh" then
              match (args[1]? : Option Value) with
              | some (.local r _) =>
                if varying.contains r then
                  [{ function := fnName
                     line := i.line
                     callee := "air.set_primitive_count_mesh"
                     kind := "mesh-prim-count-race"
                     rule := "mesh-prim-count-race"
                     indexVal := none
                     limit := lim.maxPrimitives
                     message := s!"unconditional thread-varying set_primitive_count_mesh (%{r}) in entry block across {totalThreads} threads" }]
                else []
              | _ => []
            else []
          | _ => []
        hit ++ scanEntryPrimCountRaceAux fnName lim totalThreads instrs fuel (idx + 1) (updateVarying varying i)

/-- Check `f`'s entry block for unconditional thread-varying `air.set_primitive_count_mesh` races
when launched with threadgroup dimensions `(tgX, tgY, tgZ)` (`tgX * tgY * tgZ > 1`). -/
def checkEntryPrimCountRace (m : Module) (f : Function) (lim : MeshLimits)
    (tgX tgY tgZ : Nat) : List MeshFinding :=
  let totalThreads := tgX * tgY * tgZ
  if totalThreads ≤ 1 then []
  else
    match f.blocks[0]? with
    | none => []
    | some b0 =>
      let initVarying := threadIndexParams m f tgX tgY tgZ
      if initVarying.isEmpty then []
      else scanEntryPrimCountRaceAux f.name lim totalThreads b0.instrs b0.instrs.size 0 initVarying

/-- Run all mesh checks on a single function. -/
def checkFunction (m : Module) (tgX tgY tgZ : Nat) (f : Function) : List MeshFinding :=
  match limitsForFunction m f.name with
  | none => []
  | some lim =>
    let oob := checkEntryOob f lim
    let race := checkEntryPrimCountRace m f lim tgX tgY tgZ
    oob ++ race

/-- Run all mesh shader checks across every function in module `m` for threadgroup dimensions
`(tgX, tgY, tgZ)` (default `1 × 1 × 1`). -/
def findings (m : Module) (tgX tgY tgZ : Nat := 1) : List MeshFinding :=
  m.functions.flatMap (checkFunction m tgX tgY tgZ)

end AIRLean.Sem.MeshCheck
