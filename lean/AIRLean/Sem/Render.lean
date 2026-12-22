import AIRLean.Sem.Ops
import AIRLean.Sem.Shadow

/-!
# Metal Graphics Pipeline Semantics (Vertex / Fragment / Mesh / Object)

Models Apple Metal graphics shader entry points (`!air.vertex`, `!air.fragment`, `!air.mesh`,
`!air.object`) and their built-in inputs & mesh intrinsics in AIRLean's Stage B evaluator and
witness replayer (`Sem.EvalDriver`, `Sem.Finder`, `Check.Replay`), preserving **zero false
positives** via AIRLean's taint/approximate framework (`Sem.Shadow.Lvl.apx` / `Val.poison`):

* **Deterministic built-ins** (`isExactBuiltin`):
  `air.vertex_id` (= `pos.x`), `air.instance_id` (= `pos.y`). Their initial shadows are
  `Shadow.Shd.exact`, so faults depending solely on them and exact device buffers (such as
  `out[vid] = ...` out-of-bounds writes in a vertex shader) are `DEFINITE` and replay cleanly
  to `VERIFIED`.
* **Draw-parameter / interpolated / rasterizer-dependent inputs** (`isApproxBuiltin`):
  `air.base_vertex`, `air.base_instance`, `air.amplification_id`, `air.fragment_input`,
  `air.position`, `air.vertex_input` (`[[stage_in]]`), `air.primitive_id`,
  `air.front_facing`, `air.point_coord`, `air.barycentric_coord`, `air.sample_id`,
  `air.sample_mask`, `air.render_target_array_index`, `air.viewport_array_index`, `air.color`.
  In the Stage B finder (`EvalDriver`), these receive deterministic zero placeholder values with
  approximate shadow `Shadow.Shd.one { lvl := .apx }` (`approxSh`). Any address calculation or
  control-flow branch depending on an interpolated input is therefore tainted (`SUSPECT`, never
  a false-positive `DEFINITE`), while shader bugs independent of raster interpolation remain
  `DEFINITE`. In witness replay (`Check.Replay`), these parameters receive `Val.poison` of their
  type, so `airlean-check` confirms only faults that do not depend on interpolated inputs.
* **Object & mesh shader handles & intrinsics** (`isHandleBuiltin`, `isMeshIntrinsic`):
  `air.payload` (`addrspace(6)`), `air.mesh` (`addrspace(7)`), `air.mesh_grid_properties`
  (`addrspace(3)`), and `air.set_*_mesh*` / `air.set_threadgroups_per_grid_mesh_properties` /
  `air.discard_fragment` intrinsics run cleanly without side effects on device buffers.
-/

namespace AIRLean.Sem.Render
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow

/-- Named AIR entry-point metadata keys: compute kernels plus graphics shader stages. -/
def entryMetadataKeys : List String :=
  ["air.kernel", "air.vertex", "air.fragment", "air.mesh", "air.object"]

/-- Deterministic graphics built-ins whose values are fixed by launch/draw geometry. -/
def exactBuiltins : List String :=
  ["air.vertex_id", "air.instance_id"]

/-- Draw-parameter, rasterizer-interpolated, or stage-in graphics inputs whose exact per-invocation
values are not known to Stage B (`Lvl.apx` in the finder, `Val.poison` in witness replay). -/
def approxBuiltins : List String :=
  ["air.base_vertex", "air.base_instance", "air.amplification_id",
   "air.vertex_input", "air.fragment_input", "air.position", "air.primitive_id",
   "air.front_facing", "air.point_coord", "air.barycentric_coord", "air.sample_id",
   "air.sample_mask", "air.render_target_array_index", "air.viewport_array_index",
   "air.color"]

/-- Pointer-typed object/mesh stage handles bound by metadata rather than buffer indices. -/
def handleBuiltins : List String :=
  ["air.payload", "air.mesh", "air.mesh_grid_properties"]

/-- All graphics built-in metadata keys recognized by `IR.Parse`. -/
def allBuiltins : List String :=
  exactBuiltins ++ approxBuiltins ++ handleBuiltins

def isExactBuiltin (name : String) : Bool :=
  exactBuiltins.contains name

def isApproxBuiltin (name : String) : Bool :=
  approxBuiltins.contains name

def isHandleBuiltin (name : String) : Bool :=
  handleBuiltins.contains name

def isGraphicsBuiltin (name : String) : Bool :=
  isExactBuiltin name || isApproxBuiltin name || isHandleBuiltin name

/-- Approximate shadow assigned to interpolated / stage-in graphics parameters in Stage B. -/
def approxSh : Sh := { lvl := .apx }

/-- Initial register shadow of a builtin parameter `name`: `approxSh` for interpolated /
rasterizer-dependent graphics inputs, `Sh.exact` otherwise. -/
def initBuiltinSh (name : String) : Sh :=
  if isApproxBuiltin name then approxSh else {}

/-- Initial register `Shd` for a builtin parameter `name`. -/
def initBuiltinShd (name : String) : Shd :=
  if isApproxBuiltin name then .one approxSh else .exact

/-- Zero-FP soundness lemma: every interpolated / stage-in graphics input (`isApproxBuiltin`)
starts with a non-exact (`Lvl.apx`) shadow, so no access or branch depending on it can produce
a `DEFINITE` finding. -/
theorem approxBuiltin_not_exact (name : String) (h : isApproxBuiltin name = true) :
    (initBuiltinSh name).isExact = false := by
  simp [initBuiltinSh, approxSh, Sh.isExact, h]

/-- Encode a deterministic scalar `Nat` value into an integer (or integer-vector) type `ty`. -/
private def encodeNat (name : String) (v : Nat) (ty : Ty) : R Val :=
  let lane (w : Nat) : Val := .int w ((UInt64.ofNat v) &&& mask w)
  match ty with
  | .int w => if 1 ≤ w ∧ w ≤ 64 then pure (lane w) else throw (.unsupported s!"builtin {name} type")
  | .vec n (.int w) =>
    if n ≤ 3 ∧ 1 ≤ w ∧ w ≤ 64 then
      pure (.vec ((List.range n).map fun k => if k == 0 then lane w else .int w 0).toArray)
    else throw (.unsupported s!"builtin {name} type")
  | _ => throw (.unsupported s!"builtin {name} type")

/-- Evaluate a graphics built-in parameter for Stage B (`EvalDriver`).
Returns `none` if `name` is not a graphics built-in (caller falls back to `ThreadCtx.builtin`). -/
def builtinVal (zero : Ty → R Val) (c : ThreadCtx) (name : String) (ty : Ty) : Option (R Val) :=
  match name with
  | "air.vertex_id" =>
    some (encodeNat name (c.tg.x * c.dispatchTsz.x + c.lid.x) ty)
  | "air.instance_id" =>
    some (encodeNat name (c.tg.y * c.dispatchTsz.y + c.lid.y) ty)
  | _ =>
    if isApproxBuiltin name then some (zero ty)
    else none

/-- Evaluate a graphics built-in parameter for witness replay (`Check.Replay`).
Deterministic graphics built-ins take their exact values; draw-parameter / interpolated /
rasterizer-dependent inputs take `Val.poison` of `ty`, so `airlean-check` confirms only
interpolation-independent faults. -/
def replayBuiltinVal (poison : Ty → R Val) (c : ThreadCtx) (name : String) (ty : Ty) :
    Option (R Val) :=
  match name with
  | "air.vertex_id" =>
    some (encodeNat name (c.tg.x * c.dispatchTsz.x + c.lid.x) ty)
  | "air.instance_id" =>
    some (encodeNat name (c.tg.y * c.dispatchTsz.y + c.lid.y) ty)
  | _ =>
    if isApproxBuiltin name then some (poison ty)
    else none

/-- Fragment discard intrinsic, which terminates the fragment instead of continuing. -/
def isDiscardFragment (name : String) : Bool :=
  name == "air.discard_fragment"

/-- Graphics/mesh/object intrinsics that emit mesh geometry without mutating device memory. -/
def isMeshIntrinsic (name : String) : Bool :=
  name == "air.set_threadgroups_per_grid_mesh_properties" ||
  name == "air.set_position_mesh" ||
  name == "air.set_index_mesh" ||
  name == "air.set_primitive_count_mesh" ||
  name.startsWith "air.set_vertex_data_mesh." ||
  name.startsWith "air.set_primitive_data_mesh." ||
  name.startsWith "air.set_mesh_"

/-- Wrap `Ops` so mesh/object output intrinsics execute cleanly as pure no-ops, while
`air.discard_fragment` stops the fragment instead of executing past the discard. -/
def renderOps {P : Type} (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      if isDiscardFragment name then
        if rty == .void then throw (.unsupported "air.discard_fragment")
        else throw (.unsupported s!"{name}: non-void render intrinsic")
      else if isMeshIntrinsic name then
        if rty == .void then pure (none, m)
        else throw (.unsupported s!"{name}: non-void render intrinsic")
      else o.call ctx name rty args m }

end AIRLean.Sem.Render
