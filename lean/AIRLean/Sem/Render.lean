import AIRLean.Sem.Ops
import AIRLean.Sem.Shadow

/-! Metal Graphics Pipeline Semantics (Vertex / Fragment / Mesh / Object, Zero-FP). -/

namespace AIRLean.Sem.Render
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow

def approxBuiltins : List String :=
  ["air.base_vertex", "air.base_instance", "air.amplification_id",
   "air.vertex_input", "air.fragment_input", "air.position", "air.primitive_id",
   "air.front_facing", "air.point_coord", "air.barycentric_coord", "air.sample_id",
   "air.sample_mask", "air.render_target_array_index", "air.viewport_array_index", "air.color"]

def handleBuiltins : List String := ["air.payload", "air.mesh", "air.mesh_grid_properties"]

def isApproxBuiltin (name : String) : Bool := approxBuiltins.contains name
def isHandleBuiltin (name : String) : Bool := handleBuiltins.contains name
def approxSh : Sh := { lvl := .apx }
def initBuiltinSh (name : String) : Sh := if isApproxBuiltin name then approxSh else {}

theorem approxBuiltin_not_exact (name : String) (h : isApproxBuiltin name = true) :
    (initBuiltinSh name).isExact = false := by
  simp [initBuiltinSh, approxSh, Sh.isExact, h]

private def encodeNat (name : String) (v : Nat) (ty : Ty) : R Val :=
  let lane (w : Nat) : Val := .int w ((UInt64.ofNat v) &&& mask w)
  let err : R Val := throw (.unsupported s!"builtin {name} type")
  match ty with
  | .int w => if 1 ≤ w ∧ w ≤ 64 then pure (lane w) else err
  | .vec n (.int w) =>
    if n ≤ 3 ∧ 1 ≤ w ∧ w ≤ 64 then
      pure (.vec ((List.range n).map fun k => if k == 0 then lane w else .int w 0).toArray)
    else err
  | _ => err

def builtinVal (fallback : Ty → R Val) (c : ThreadCtx) (name : String) (ty : Ty) : Option (R Val) :=
  match name with
  | "air.vertex_id" => some (encodeNat name (c.tg.x * c.dispatchTsz.x + c.lid.x) ty)
  | "air.instance_id" => some (encodeNat name (c.tg.y * c.dispatchTsz.y + c.lid.y) ty)
  | _ => if isApproxBuiltin name then some (fallback ty) else none

abbrev replayBuiltinVal := builtinVal

def isDiscardFragment (name : String) : Bool := name == "air.discard_fragment"

private def meshExact : List String :=
  ["air.set_threadgroups_per_grid_mesh_properties", "air.set_position_mesh",
   "air.set_index_mesh", "air.set_primitive_count_mesh"]
private def meshPrefixes : List String :=
  ["air.set_vertex_data_mesh.", "air.set_primitive_data_mesh.", "air.set_mesh_"]

def isMeshIntrinsic (name : String) : Bool :=
  meshExact.contains name || meshPrefixes.any (name.startsWith ·)

def renderOps {P : Type} (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      let isDisc := isDiscardFragment name
      if !isDisc && !isMeshIntrinsic name then o.call ctx name rty args m
      else if rty != .void then throw (.unsupported s!"{name}: non-void render intrinsic")
      else if isDisc then throw (.unsupported "air.discard_fragment")
      else pure (none, m) }

end AIRLean.Sem.Render
