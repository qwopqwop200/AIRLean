import AIRLean.IR.Syntax

/-!
# Quad Uniformity & Post-Discard Derivative Analysis Definitions (`AIRLean.Sem.QuadUniformDefs`)

Lightweight definitions for detecting fragment-shader quad-operation hazards in Apple Metal AIR:
1. `quad-derivative-after-discard` (`definite := true`): a quad derivative (`air.dfdx*`,
   `air.dfdy*`, `air.fwidth*`) or implicit-LOD mipmapped texture sample (`air.sample_texture_2d.*`,
   `air.sample_texture_3d.*`, `air.sample_texture_2d_array.*`, `air.sample_texture_cube.*`,
   `air.sample_texture_cube_array.*` without `_grad` and with `has_explicit_lod == false`)
   executing unconditionally in entry block `f.blocks[0]` strictly after `air.discard_fragment`.
2. `quad-derivative-divergent` (`definite := false`): a quad operation executing under divergent
   (non-uniform) quad control flow or in a non-entry block after a discard.

Restricted to fragment entry functions (using `!air.fragment` / kernel metadata when present so
uncalled `[[noinline]]` helpers are never scanned, falling back to fragment-only intrinsics only
on synthetic metadata-free modules) so compute kernels and dead helpers are never flagged.

Zero `sorry`, zero `partial def`, zero `unsafe`, standard axioms only.
-/

namespace AIRLean.Sem.QuadUniform
open AIRLean.IR

/-! ## Substring & Metal AIR Intrinsic Predicates -/

def infixChars (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | c :: cs => pat.isPrefixOf (c :: cs) || infixChars pat cs

def hasSubstr (s pat : String) : Bool :=
  infixChars pat.toList s.toList

def isDiscardCall (callee : String) : Bool :=
  callee == "air.discard_fragment"

def isDerivativeCall (callee : String) : Bool :=
  callee.startsWith "air.dfdx" ||
  callee.startsWith "air.dfdy" ||
  callee.startsWith "air.fwidth"

/-- Per-texture-type `has_explicit_lod` (`i1`) argument index for Apple Metal AIR
`air.sample_texture_*` intrinsics (empirically verified on Apple Metal 32023.922).
1D textures (`air.sample_texture_1d.*`) never support mipmaps or implicit quad derivatives,
and explicit-gradient `_grad` samples never compute implicit derivatives. -/
def implicitLodArgIdx? (callee : String) : Option Nat :=
  if hasSubstr callee "_grad" then none
  else if callee.startsWith "air.sample_texture_2d." || callee.startsWith "air.sample_texture_3d." then
    some 5
  else if callee.startsWith "air.sample_texture_2d_array." then
    some 6
  else if callee.startsWith "air.sample_texture_cube." then
    some 3
  else if callee.startsWith "air.sample_texture_cube_array." then
    some 4
  else
    none

/-- Implicit-LOD texture sample in Apple Metal AIR: excludes 1D textures and `_grad` variants,
and checks the exact per-texture-type `has_explicit_lod` operand is `i1 0` / `zero (i1)`. -/
def isImplicitLodSample (callee : String) (args : List Value) : Bool :=
  match implicitLodArgIdx? callee with
  | none => false
  | some idx =>
    match args[idx]? with
    | some (.int (.int 1) 0) => true
    | some (.zero (.int 1)) => true
    | _ => false

def isQuadOp (callee : String) (args : List Value) : Bool :=
  isDerivativeCall callee || isImplicitLodSample callee args

/-! ## Fragment-Function Identification -/

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$' || c == '.'

private def startsWithIdentBound (pat : List Char) (cs : List Char) : Bool :=
  pat.isPrefixOf cs &&
    match cs.drop pat.length with
    | [] => true
    | c :: _ => !isIdentChar c

private def hasAtSymbolChars (pat : List Char) : List Char → Bool
  | [] => false
  | '@' :: rest =>
    startsWithIdentBound pat rest || hasAtSymbolChars pat rest
  | _ :: rest => hasAtSymbolChars pat rest

private def hasGlobalSymbol (raw fnName : String) : Bool :=
  hasAtSymbolChars fnName.toList raw.toList ||
  hasSubstr raw ("@\"" ++ fnName ++ "\"")

private def takeDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if c.isDigit then
      let (ds, tl) := takeDigits rest
      (c :: ds, tl)
    else ([], c :: rest)

private def extractMdRefsChars : Nat → List Char → List String
  | 0, _ => []
  | _, [] => []
  | fuel + 1, '!' :: rest =>
    let (ds, tl) := takeDigits rest
    if ds.isEmpty then extractMdRefsChars fuel rest
    else ("!" ++ String.ofList ds) :: extractMdRefsChars fuel tl
  | fuel + 1, _ :: rest => extractMdRefsChars fuel rest

def extractMdRefs (s : String) : List String :=
  extractMdRefsChars (s.length + 1) s.toList

def isFragmentInMetadata (m : Module) (fnName : String) : Bool :=
  m.metadata.toList.any fun (k, v) =>
    k == "!air.fragment" &&
      (hasGlobalSymbol v fnName ||
        (extractMdRefs v).any fun ref =>
          match m.metadata.find? (·.1 == ref) with
          | some (_, nodeRaw) => hasGlobalSymbol nodeRaw fnName
          | none => false)

def isFragmentKernelArg (ka : KernelArg) : Bool :=
  (match ka.builtin with
   | some b =>
     b.startsWith "air.fragment_input" ||
     b == "air.position" ||
     b.startsWith "air.color" ||
     b == "air.sample_id" ||
     b == "air.front_facing" ||
     b == "air.barycentric_coord" ||
     b == "air.point_coord"
   | none => false) ||
  ka.raw.any fun s =>
    s.startsWith "air.fragment_input" ||
    s == "air.position" ||
    s.startsWith "air.color"

def hasFragmentKernelArgs (m : Module) (fnName : String) : Bool :=
  match m.kernels.find? (·.name == fnName) with
  | none => false
  | some ki => ki.args.any isFragmentKernelArg

def hasFragmentIntrinsic (f : Function) : Bool :=
  f.blocks.toList.any fun b =>
    b.instrs.toList.any fun i =>
      match i.op with
      | .call callee _ _ _ => isDiscardCall callee || isDerivativeCall callee
      | _ => false

/-- True iff `f` is a fragment shader entry point. When `!air.fragment` metadata or parsed
entry-point `m.kernels` are present (as in all real Metal `.ll` modules), requires `f` to be
declared in `!air.fragment` or carry fragment-stage kernel arguments so uncalled `[[noinline]]`
helpers are never scanned. Falls back to `hasFragmentIntrinsic` only for synthetic metadata-free
modules. -/
def isFragmentFunction (m : Module) (f : Function) : Bool :=
  if m.metadata.toList.any (fun (k, _) => k == "!air.fragment") || !m.kernels.isEmpty then
    isFragmentInMetadata m f.name || hasFragmentKernelArgs m f.name
  else
    hasFragmentIntrinsic f

/-! ## Quad-Uniformity Lattice & Findings -/

inductive QuadState where
  | uniform
  | nonUniform
  | afterDiscard
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lattice join with `.uniform < .nonUniform < .afterDiscard`. -/
def QuadState.join : QuadState → QuadState → QuadState
  | .afterDiscard, _ => .afterDiscard
  | _, .afterDiscard => .afterDiscard
  | .nonUniform, _ => .nonUniform
  | _, .nonUniform => .nonUniform
  | .uniform, .uniform => .uniform

structure QuadFinding where
  function : String
  line : Nat
  callee : String
  definite : Bool
  kind : String
  rule : String
  discardLine : Option Nat := none
  message : String
  deriving Repr, DecidableEq, Inhabited

/-! ## CFG Reachability From Entry Block -/

def addUnique (xs : List String) (s : String) : List String :=
  if xs.contains s then xs else s :: xs

def blockSuccs (b : Block) : List String :=
  match b.instrs.back? with
  | some i =>
    match i.op with
    | .br target => [target]
    | .condbr _ t e => [t, e]
    | .switch _ dflt cases => dflt :: cases.map Prod.snd
    | _ => []
  | none => []

def reachableStep (f : Function) (seen : List String) : List String :=
  f.blocks.toList.foldl (fun acc b =>
    if acc.contains b.label then (blockSuccs b).foldl addUnique acc
    else acc) seen

def reachableLoop (f : Function) : Nat → List String → List String
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := reachableStep f seen
    if next.length == seen.length then next
    else reachableLoop f fuel next

/-- Block labels reachable from `f.blocks[0]` in at most `f.blocks.size + 1` steps. -/
def reachableLabels (f : Function) : List String :=
  match f.blocks[0]? with
  | none => []
  | some b0 => reachableLoop f (f.blocks.size + 1) [b0.label]

/-! ## Varying-Value Propagation -/

def isUniformAddrSpaceParam (p : Param) : Bool :=
  match p.ty with
  | .ptr _ 2 => true
  | _ => false

def isVaryingIntrinsic (callee : String) : Bool :=
  callee.startsWith "air.fragment_input" ||
  callee.startsWith "air.position" ||
  callee.startsWith "air.sample_id" ||
  callee.startsWith "air.front_facing" ||
  callee.startsWith "air.barycentric_coord" ||
  callee.startsWith "air.point_coord" ||
  callee.startsWith "air.simd_lane_id" ||
  isDerivativeCall callee

mutual
def valueUsesVarying (varying : List String) : Value → Bool
  | .local name _ => varying.contains name
  | .agg _ elems => valueListUsesVarying varying elems
  | .cexpr _ e => constExprUsesVarying varying e
  | _ => false

def valueListUsesVarying (varying : List String) : List Value → Bool
  | [] => false
  | v :: vs => valueUsesVarying varying v || valueListUsesVarying varying vs

def constExprUsesVarying (varying : List String) : ConstExpr → Bool
  | .gep _ _ base idx => valueUsesVarying varying base || valueListUsesVarying varying idx
  | .cast _ v => valueUsesVarying varying v
  | .bin _ _ a b => valueUsesVarying varying a || valueUsesVarying varying b
  | .icmp _ a b => valueUsesVarying varying a || valueUsesVarying varying b
  | .fcmp _ a b => valueUsesVarying varying a || valueUsesVarying varying b
  | .select c a b =>
    valueUsesVarying varying c || valueUsesVarying varying a || valueUsesVarying varying b
end

def opUsesVarying (varying : List String) : Op → Bool
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .extractelement a b | .shufflevector a b _ =>
    valueUsesVarying varying a || valueUsesVarying varying b
  | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .extractvalue a _ =>
    valueUsesVarying varying a
  | .select c a b | .insertelement c a b | .cmpxchg c a b _ _ _ =>
    valueUsesVarying varying c || valueUsesVarying varying a || valueUsesVarying varying b
  | .phi incoming => incoming.any fun (v, _) => valueUsesVarying varying v
  | .gep _ base idx => valueUsesVarying varying base || valueListUsesVarying varying idx
  | .store v ptr _ | .atomicrmw _ ptr v _ | .insertvalue ptr v _ =>
    valueUsesVarying varying v || valueUsesVarying varying ptr
  | .call callee _ args _ =>
    isVaryingIntrinsic callee || valueListUsesVarying varying args
  | .alloca _ (some cnt) _ => valueUsesVarying varying cnt
  | _ => false

def stepVarying (varying : List String) (i : Instr) : List String :=
  let v1 :=
    match i.op with
    | .store val (.local p _) _ =>
      if valueUsesVarying varying val then addUnique varying p else varying
    | _ => varying
  match i.res with
  | some r => if opUsesVarying v1 i.op then addUnique v1 r else v1
  | none => v1

def initVarying (f : Function) : List String :=
  (f.params.filter fun p => !isUniformAddrSpaceParam p).map (·.name)

def varyingOnce (f : Function) (reachable : List String) (varying : List String) : List String :=
  f.blocks.toList.foldl (fun acc b =>
    if reachable.contains b.label then b.instrs.toList.foldl stepVarying acc
    else acc) varying

def varyingLoop (f : Function) (reachable : List String) : Nat → List String → List String
  | 0, v => v
  | fuel + 1, v =>
    let v' := varyingOnce f reachable v
    if v'.length == v.length then v' else varyingLoop f reachable fuel v'

def computeVarying (f : Function) (reachable : List String) : List String :=
  varyingLoop f reachable (f.blocks.size + 1) (initVarying f)

/-! ## CFG Dataflow Propagation -/

/-- Per-block entry state paired with an optional `air.discard_fragment` witness line. -/
abbrev EntryState := QuadState × Option Nat

/-- Association list mapping block labels to entry states. -/
abbrev StateMap := List (String × EntryState)

def joinEntry (a b : EntryState) : EntryState :=
  match a.1, a.2, b.1, b.2 with
  | .afterDiscard, some d, _, _ => (.afterDiscard, some d)
  | _, _, .afterDiscard, some d => (.afterDiscard, some d)
  | s1, d1, s2, d2 => (QuadState.join s1 s2, d1.orElse fun _ => d2)

def lookupState (m : StateMap) (lbl : String) : EntryState :=
  match m.find? fun p => p.1 == lbl with
  | some (_, st) => st
  | none => (.uniform, none)

def joinStateAt (m : StateMap) (lbl : String) (st : EntryState) : StateMap :=
  match m with
  | [] => [(lbl, st)]
  | (k, v) :: rest =>
    if k == lbl then (k, joinEntry v st) :: rest
    else (k, v) :: joinStateAt rest lbl st

def stepInstrState (st : EntryState) (i : Instr) : EntryState :=
  match i.op with
  | .call callee _ _ _ =>
    if isDiscardCall callee then (.afterDiscard, some i.line) else st
  | _ => st

def stepBlockExit (st : EntryState) (b : Block) : EntryState :=
  b.instrs.toList.foldl stepInstrState st

def blockEdges (varying : List String) (b : Block) (exitSt : EntryState) :
    List (String × EntryState) :=
  match b.instrs.back? with
  | some i =>
    match i.op with
    | .br target => [(target, exitSt)]
    | .condbr cond t e =>
      let edgeSt :=
        if valueUsesVarying varying cond then joinEntry exitSt (.nonUniform, none)
        else exitSt
      [(t, edgeSt), (e, edgeSt)]
    | .switch cond dflt cases =>
      let edgeSt :=
        if valueUsesVarying varying cond then joinEntry exitSt (.nonUniform, none)
        else exitSt
      (dflt, edgeSt) :: cases.map fun (_, lbl) => (lbl, edgeSt)
    | _ => []
  | none => []

def propagateBlock (varying : List String) (m : StateMap) (b : Block) : StateMap :=
  let entrySt := lookupState m b.label
  let exitSt := stepBlockExit entrySt b
  (blockEdges varying b exitSt).foldl (fun acc (tgt, est) => joinStateAt acc tgt est) m

def propagateOnce (varying : List String) (reachable : List String) (f : Function)
    (m : StateMap) : StateMap :=
  f.blocks.toList.foldl (fun acc b =>
    if reachable.contains b.label then propagateBlock varying acc b else acc) m

def propagateLoop (varying : List String) (reachable : List String) (f : Function) :
    Nat → StateMap → StateMap
  | 0, m => m
  | fuel + 1, m =>
    let m' := propagateOnce varying reachable f m
    if m' == m then m' else propagateLoop varying reachable f fuel m'

/-! ## Entry-Block Discard Witness & Finding Collection -/

def firstDiscardInInstrs : List Instr → Option Nat
  | [] => none
  | i :: rest =>
    match i.op with
    | .call callee _ _ _ =>
      if isDiscardCall callee then some i.line else firstDiscardInInstrs rest
    | _ => firstDiscardInInstrs rest

/-- Returns the line of an unconditional `air.discard_fragment` call in entry block `f.blocks[0]`,
if any. -/
def entryBlockDiscard (f : Function) : Option Nat :=
  match f.blocks[0]? with
  | none => none
  | some b0 => firstDiscardInInstrs b0.instrs.toList

def instrIsQuadOp (i : Instr) : Bool :=
  match i.op with
  | .call callee _ args _ => isQuadOp callee args
  | _ => false

def hasQuadOpInFunction (f : Function) : Bool :=
  f.blocks.toList.any fun b => b.instrs.toList.any instrIsQuadOp

/-- Construct a `QuadFinding`:
- `definite := true` (`"quad-derivative-after-discard"`) ONLY in the entry block (`isEntry = true`)
  when a discard appeared strictly earlier in the same entry block (`localDisc? = some dl`).
- For all non-entry blocks (`isEntry = false`), even after a local or entry-block discard, and for
  cross-block conditional `afterDiscard` / `.nonUniform` CFG states, always emit `SUSPECT`
  (`definite := false`, `"quad-derivative-divergent"`). -/
def mkFinding (fn : String) (line : Nat) (callee : String) (isEntry : Bool)
    (localDisc? entryDisc? : Option Nat) (cfgSt : EntryState) : Option QuadFinding :=
  match localDisc? with
  | some dl =>
    if isEntry then
      some {
        function := fn
        line := line
        callee := callee
        definite := true
        kind := "quad-derivative-after-discard"
        rule := "quad-derivative-after-discard"
        discardLine := some dl
        message := s!"quad operation `{callee}` at line {line} executes after `air.discard_fragment` (line {dl})"
      }
    else
      some {
        function := fn
        line := line
        callee := callee
        definite := false
        kind := "quad-derivative-divergent"
        rule := "quad-derivative-divergent"
        discardLine := some dl
        message := s!"quad operation `{callee}` at line {line} executes after `air.discard_fragment` (line {dl}) in a non-entry block"
      }
  | none =>
    match entryDisc? with
    | some dl =>
      some {
        function := fn
        line := line
        callee := callee
        definite := false
        kind := "quad-derivative-divergent"
        rule := "quad-derivative-divergent"
        discardLine := some dl
        message := s!"quad operation `{callee}` at line {line} executes after entry-block `air.discard_fragment` (line {dl}) in a non-entry block"
      }
    | none =>
      match cfgSt.1 with
      | .afterDiscard =>
        some {
          function := fn
          line := line
          callee := callee
          definite := false
          kind := "quad-derivative-divergent"
          rule := "quad-derivative-divergent"
          discardLine := cfgSt.2
          message := s!"quad operation `{callee}` at line {line} may execute after conditional `air.discard_fragment`"
        }
      | .nonUniform =>
        some {
          function := fn
          line := line
          callee := callee
          definite := false
          kind := "quad-derivative-divergent"
          rule := "quad-derivative-divergent"
          discardLine := none
          message := s!"quad operation `{callee}` at line {line} executes in non-uniform quad control flow"
        }
      | .uniform => none

def collectInstrsAux (fn : String) (instrs : Array Instr) (isEntry : Bool)
    (entryDisc? : Option Nat) (cfgSt : EntryState) : Nat → Nat → Option Nat → List QuadFinding
  | 0, _, _ => []
  | fuel + 1, idx, localDisc? =>
    match instrs[idx]? with
    | none => []
    | some i =>
      match i.op with
      | .call callee _ args _ =>
        if isDiscardCall callee then
          let nextDisc := localDisc?.orElse fun _ => some i.line
          collectInstrsAux fn instrs isEntry entryDisc? cfgSt fuel (idx + 1) nextDisc
        else if isQuadOp callee args then
          let rest := collectInstrsAux fn instrs isEntry entryDisc? cfgSt fuel (idx + 1) localDisc?
          match mkFinding fn i.line callee isEntry localDisc? entryDisc? cfgSt with
          | some finding => finding :: rest
          | none => rest
        else
          collectInstrsAux fn instrs isEntry entryDisc? cfgSt fuel (idx + 1) localDisc?
      | _ =>
        collectInstrsAux fn instrs isEntry entryDisc? cfgSt fuel (idx + 1) localDisc?

def collectBlock (fn : String) (isEntry : Bool) (entryDisc? : Option Nat) (cfgSt : EntryState)
    (b : Block) : List QuadFinding :=
  collectInstrsAux fn b.instrs isEntry entryDisc? cfgSt b.instrs.size 0 none

def findingKey (x : QuadFinding) : String × Nat × String × String :=
  (x.function, x.line, x.callee, x.kind)

def dedupFindingsAux (seen : List (String × Nat × String × String)) :
    List QuadFinding → List QuadFinding
  | [] => []
  | x :: xs =>
    let k := findingKey x
    if seen.contains k then dedupFindingsAux seen xs
    else x :: dedupFindingsAux (k :: seen) xs

def dedupFindings (xs : List QuadFinding) : List QuadFinding :=
  dedupFindingsAux [] xs

def findingsOfFunction (f : Function) : List QuadFinding :=
  if f.blocks.isEmpty || !hasQuadOpInFunction f then []
  else
    let reachable := reachableLabels f
    let varying := computeVarying f reachable
    let entryMap := propagateLoop varying reachable f (f.blocks.size + 1) []
    let entryDisc? := entryBlockDiscard f
    let raw := (f.blocks.toList.zipIdx).flatMap fun (b, bIdx) =>
      if reachable.contains b.label then
        let isEntry := bIdx == 0
        let eDisc := if isEntry then none else entryDisc?
        collectBlock f.name isEntry eDisc (lookupState entryMap b.label) b
      else []
    dedupFindings raw

def findings (m : Module) : List QuadFinding :=
  m.functions.flatMap fun f =>
    if isFragmentFunction m f then findingsOfFunction f else []

end AIRLean.Sem.QuadUniform
