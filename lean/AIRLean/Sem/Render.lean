import AIRLean.Sem.Ops
import AIRLean.Sem.Shadow

/-! Metal Graphics Pipeline Semantics (Vertex / Fragment / Mesh / Object, Zero-FP). -/

namespace AIRLean.Sem.Render
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow

def approxBuiltins : List String :=
  ["air.base_vertex", "air.base_instance", "air.amplification_id",
   "air.vertex_input", "air.fragment_input", "air.position", "air.primitive_id",
   "air.front_facing", "air.point_coord", "air.barycentric_coord", "air.sample_id",
   "air.sample_mask", "air.sample_mask_in", "air.depth", "air.stencil",
   "air.render_target_array_index", "air.viewport_array_index", "air.color",
   "air.origin", "air.direction", "air.min_distance", "air.max_distance", "air.ray_flags",
   "air.geometry_id", "air.user_instance_id", "air.object_to_world_transform",
   "air.world_to_object_transform", "air.ray_data"]

def handleBuiltins : List String := ["air.payload", "air.mesh", "air.mesh_grid_properties"]

def isApproxBuiltin (name : String) : Bool := approxBuiltins.contains name
def isHandleBuiltin (name : String) : Bool := handleBuiltins.contains name
def approxSh : Sh := { lvl := .apx }
def initBuiltinSh (name : String) : Sh := if isApproxBuiltin name then approxSh else {}

theorem approxBuiltin_not_exact (name : String) (h : isApproxBuiltin name = true) :
    (initBuiltinSh name).isExact = false := by
  simp [initBuiltinSh, approxSh, Sh.isExact, h]

private def intBitsRender (w : Nat) (v : Int) : UInt64 :=
  (if v ≥ 0 then UInt64.ofNat v.toNat else 0 - UInt64.ofNat (-v).toNat) &&& mask w

private def encodeIntAux (name : String) (v : Int) (ty : Ty) : R Val :=
  let lane (w : Nat) : Val := .int w (intBitsRender w v)
  let err : R Val := throw (.unsupported s!"builtin {name} type")
  match ty with
  | .int w => if 1 ≤ w ∧ w ≤ 64 then pure (lane w) else err
  | .vec n (.int w) =>
    if n ≤ 3 ∧ 1 ≤ w ∧ w ≤ 64 then
      pure (.vec ((List.range n).map fun k => if k == 0 then lane w else .int w 0).toArray)
    else err
  | _ => err

def encodeInt (name : String) (v : Int) (ty : Ty) : R Val := encodeIntAux name v ty

private def encodeNat (name : String) (v : Nat) (ty : Ty) : R Val :=
  encodeIntAux name (Int.ofNat v) ty

/-- Render draw parameters governing `vertex_id`, `instance_id`, and primitive restart. -/
structure DrawCtx where
  indexed : Bool := false
  vertexStart : Nat := 0
  baseVertex : Int := 0
  baseInstance : Nat := 0
  indexType : Nat := 1
  indexBuf? : Option (ByteArray × Bool) := none
  vertexIdTainted : Bool := false
  deriving Inhabited

/-- Metal primitive-restart sentinel (`0xFFFF` for UInt16, `0xFFFFFFFF` for UInt32). -/
def isPrimitiveRestart (indexType : Nat) (rawIndex : Nat) : Bool :=
  if indexType == 0 then rawIndex == 0xFFFF else rawIndex == 0xFFFFFFFF

/-- Little-endian unsigned integer of `n` bytes at `off` in `bs`. -/
def leNatAt (bs : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldr (fun i acc =>
    let b := if off + i < bs.size then bs.get! (off + i) else 0
    (acc <<< 8) ||| b.toNat) 0

/-- Resolve `vertex_id` for linear vertex index `rawIdx`:
- `none`: primitive restart sentinel (thread is inactive / skipped)
- `some (some vid, false)`: exact vertex ID
- `some (none, true)`: tainted / unknown vertex ID (approx) -/
def vertexIdOf (dc : DrawCtx) (rawIdx : Nat) : Option (Option Int × Bool) :=
  if dc.vertexIdTainted then some (none, true)
  else if dc.indexed then
    match dc.indexBuf? with
    | some (ibBytes, true) =>
      let esz := if dc.indexType == 0 then 2 else 4
      let boff := rawIdx * esz
      if boff + esz ≤ ibBytes.size then
        let idxVal := leNatAt ibBytes boff esz
        if isPrimitiveRestart dc.indexType idxVal then none
        else some (some ((idxVal : Int) + dc.baseVertex), false)
      else some (none, true)
    | _ => some (none, true)
  else some (some (Int.ofNat (dc.vertexStart + rawIdx)), false)

def builtinValWithDraw (dc : DrawCtx) (fallback : Ty → R Val) (c : ThreadCtx) (name : String) (ty : Ty) :
    Option (R Val) :=
  match name with
  | "air.vertex_id" =>
    let rawIdx := c.tg.x * c.dispatchTsz.x + c.lid.x
    match vertexIdOf dc rawIdx with
    | some (some vid, false) => some (encodeInt name vid ty)
    | _ => some (fallback ty)
  | "air.instance_id" =>
    some (encodeNat name (dc.baseInstance + (c.tg.y * c.dispatchTsz.y + c.lid.y)) ty)
  | _ => if isApproxBuiltin name then some (fallback ty) else none

def builtinVal (fallback : Ty → R Val) (c : ThreadCtx) (name : String) (ty : Ty) : Option (R Val) :=
  builtinValWithDraw {} fallback c name ty

abbrev replayBuiltinVal := builtinVal

def isDiscardFragment (name : String) : Bool := name == "air.discard_fragment"

private def meshExact : List String :=
  ["air.set_threadgroups_per_grid_mesh_properties", "air.set_position_mesh",
   "air.set_index_mesh", "air.set_primitive_count_mesh",
   "air.set_primitive_culled_mesh", "air.set_clip_distance_mesh", "air.set_primitive_id_mesh",
   "air.set_point_size_mesh", "air.set_render_target_array_index_mesh",
   "air.set_viewport_array_index_mesh"]
private def meshPrefixes : List String :=
  ["air.set_vertex_data_mesh.", "air.set_primitive_data_mesh.", "air.set_mesh_",
   "air.set_clip_distance_mesh."]

def isMeshIntrinsic (name : String) : Bool :=
  meshExact.contains name || meshPrefixes.any (name.startsWith ·)

def isQuadDerivIntrinsic (name : String) : Bool :=
  name.startsWith "air.dfdx" || name.startsWith "air.dfdy" || name.startsWith "air.fwidth"

private def zeroFloatOrPoison (rty : Ty) (args : Array Val) : Option Val :=
  let hasP := args.any fun | .poison _ => true | .vec xs => xs.any (· matches .poison _) | _ => false
  match rty with
  | .float k => some (if hasP then .poison (.float k) else .flt k 0)
  | .vec n (.float k) => some (.vec (Array.replicate n (if hasP then .poison (.float k) else .flt k 0)))
  | _ => none

def renderOps {P : Type} (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      if isQuadDerivIntrinsic name then
        match zeroFloatOrPoison rty args with
        | some v => pure (some v, m)
        | none => throw (.unsupported s!"{name}: quad derivative return type")
      else
      let isDisc := isDiscardFragment name
      if !isDisc && !isMeshIntrinsic name then o.call ctx name rty args m
      else if rty != .void then throw (.unsupported s!"{name}: non-void render intrinsic")
      else if isDisc then throw (.unsupported "air.discard_fragment")
      else pure (none, m) }

end AIRLean.Sem.Render
