/-!
# Checked Mesh-Output & Object-Shader State Machine (`AIRLean.Sem.MeshState`)

Models Apple Metal 3/4 mesh shaders (`set_primitive_count`, `set_vertex`, `set_index`,
`set_position`) and object shaders (`mesh_grid_properties::set_threadgroups_per_grid`)
with a **Zero-FP** per-threadgroup state machine:

* Tracks `maxVertices`, `maxPrimitives`, `topologyArity ∈ {1, 2, 3}`, `primCount?`,
  and written vertex/position/index slots.
* Flags `set_primitive_count(n)` when `n > maxPrimitives` (`primCountOverflow`).
* Flags conflicting multi-thread `set_primitive_count` writes when two threads write
  *different* counts (`primCountRace`), while **allowing benign uniform identical writes**
  (multiple threads calling `set_primitive_count(k)` with the same `k ≤ maxPrimitives`)
  so Zero-FP is preserved on real Metal shaders.
* Flags out-of-bounds vertex, position, and index writes (`oobVertex`, `oobPosition`,
  `oobIndex`, `oobIndexTarget`).
* Flags object shaders that fail to set `mesh_grid_properties` (`objectGridUnset`) or
  exceed Apple GPU threadgroup-per-grid limits (`objectGridLimitExceeded`).
-/

namespace AIRLean.Sem.MeshState

/-- Output primitive topology of a Metal mesh shader. -/
inductive Topology where
  | point
  | line
  | triangle
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Number of vertex indices per primitive (`1`, `2`, or `3`). -/
def Topology.arity : Topology → Nat
  | .point => 1
  | .line => 2
  | .triangle => 3

theorem topology_arity_range (t : Topology) :
    t.arity = 1 ∨ t.arity = 2 ∨ t.arity = 3 := by
  cases t <;> simp [Topology.arity]

/-- Hardware limits for Apple Silicon object/mesh pipelines (MTLFeatureSet / Apple7+). -/
structure MeshLimits where
  maxOutputVertices : Nat := 256
  maxOutputPrimitives : Nat := 512
  maxObjectGridX : Nat := 1024
  maxObjectGridY : Nat := 1024
  maxObjectGridZ : Nat := 1024
  maxObjectTotalThreadgroups : Nat := 1024
  deriving Repr, DecidableEq, Inhabited

/-- Static configuration of a `metal::mesh<V, P, maxV, maxP, topology>` output object. -/
structure MeshConfig where
  maxVertices : Nat
  maxPrimitives : Nat
  topology : Topology
  deriving Repr, DecidableEq, Inhabited

/-- Maximum valid index slot count (`maxPrimitives * topologyArity`). -/
def MeshConfig.maxIndices (cfg : MeshConfig) : Nat :=
  cfg.maxPrimitives * cfg.topology.arity

/-- Deterministic findings raised by the mesh/object state machine. -/
inductive MeshFinding where
  | primCountOverflow (tid count maxPrimitives : Nat)
  | primCountRace (tid1 tid2 count1 count2 : Nat)
  | oobVertex (tid vIdx maxVertices : Nat)
  | oobPosition (tid vIdx maxVertices : Nat)
  | oobIndex (tid idxSlot maxIndices : Nat)
  | oobIndexTarget (tid idxSlot targetVert maxVertices : Nat)
  | objectGridUnset
  | objectGridLimitExceeded (gx gy gz total maxTotal : Nat)
  deriving Repr, DecidableEq, BEq

/-- Per-threadgroup mesh-output state. -/
structure MeshState where
  cfg : MeshConfig
  /-- First valid `set_primitive_count` observed: `(count, writerTid)`. -/
  primCount? : Option (Nat × Nat) := none
  /-- Vertex indices written via `set_vertex`. -/
  writtenVertices : List Nat := []
  /-- Vertex indices whose clip-space position was written via `set_position`. -/
  writtenPositions : List Nat := []
  /-- Index slots written via `set_index`: `(idxSlot, targetVertex)`. -/
  writtenIndices : List (Nat × Nat) := []
  /-- Accumulated findings. -/
  findings : List MeshFinding := []
  deriving Repr, DecidableEq

/-- Create an empty per-threadgroup mesh state for configuration `cfg`. -/
def MeshState.init (cfg : MeshConfig) : MeshState :=
  { cfg := cfg }

/-- Execute `mesh.set_primitive_count(count)` from thread `tid`.
Benign uniform identical writes (`prev == count`) record no finding (Zero-FP). -/
def MeshState.setPrimitiveCount (st : MeshState) (tid count : Nat) : MeshState :=
  if count > st.cfg.maxPrimitives then
    { st with findings := .primCountOverflow tid count st.cfg.maxPrimitives :: st.findings }
  else
    match st.primCount? with
    | none =>
      { st with primCount? := some (count, tid) }
    | some (prev, prevTid) =>
      if prev == count then
        st
      else
        { st with findings := .primCountRace prevTid tid prev count :: st.findings }

/-- Execute `mesh.set_vertex(vIdx, ...)` from thread `tid`. -/
def MeshState.setVertex (st : MeshState) (tid vIdx : Nat) : MeshState :=
  if vIdx ≥ st.cfg.maxVertices then
    { st with findings := .oobVertex tid vIdx st.cfg.maxVertices :: st.findings }
  else
    { st with writtenVertices := vIdx :: st.writtenVertices }

/-- Execute `mesh.set_position(vIdx, ...)` from thread `tid`. -/
def MeshState.setPosition (st : MeshState) (tid vIdx : Nat) : MeshState :=
  if vIdx ≥ st.cfg.maxVertices then
    { st with findings := .oobPosition tid vIdx st.cfg.maxVertices :: st.findings }
  else
    { st with writtenPositions := vIdx :: st.writtenPositions }

/-- Execute `mesh.set_index(idxSlot, targetVert)` from thread `tid`. -/
def MeshState.setIndex (st : MeshState) (tid idxSlot targetVert : Nat) : MeshState :=
  let maxIdx := st.cfg.maxIndices
  if idxSlot ≥ maxIdx then
    { st with findings := .oobIndex tid idxSlot maxIdx :: st.findings }
  else if targetVert ≥ st.cfg.maxVertices then
    { st with findings := .oobIndexTarget tid idxSlot targetVert st.cfg.maxVertices :: st.findings }
  else
    { st with writtenIndices := (idxSlot, targetVert) :: st.writtenIndices }

/-- Mesh output intrinsic event in a threadgroup trace. -/
inductive MeshOp where
  | setPrimitiveCount (tid count : Nat)
  | setVertex (tid vIdx : Nat)
  | setPosition (tid vIdx : Nat)
  | setIndex (tid idxSlot targetVert : Nat)
  deriving Repr, DecidableEq

/-- Step a single `MeshOp` on `MeshState`. -/
def MeshState.step (st : MeshState) : MeshOp → MeshState
  | .setPrimitiveCount tid count => st.setPrimitiveCount tid count
  | .setVertex tid vIdx => st.setVertex tid vIdx
  | .setPosition tid vIdx => st.setPosition tid vIdx
  | .setIndex tid idxSlot targetVert => st.setIndex tid idxSlot targetVert

/-- Replay a list of mesh output operations for one threadgroup. -/
def runMeshOps (cfg : MeshConfig) (ops : List MeshOp) : MeshState :=
  ops.foldl MeshState.step (MeshState.init cfg)

/-- Per-threadgroup object-shader `mesh_grid_properties` state. -/
structure ObjectGridState where
  limits : MeshLimits := {}
  grid? : Option (Nat × Nat × Nat) := none
  findings : List MeshFinding := []
  deriving Repr, DecidableEq

/-- Execute `mesh_grid_properties::set_threadgroups_per_grid(uint3(gx, gy, gz))`. -/
def ObjectGridState.setThreadgroupsPerGrid (st : ObjectGridState) (gx gy gz : Nat) :
    ObjectGridState :=
  let total := gx * gy * gz
  let overAxis :=
    gx > st.limits.maxObjectGridX ||
    gy > st.limits.maxObjectGridY ||
    gz > st.limits.maxObjectGridZ
  let overTotal := total > st.limits.maxObjectTotalThreadgroups
  let st' := { st with grid? := some (gx, gy, gz) }
  if overAxis || overTotal then
    { st' with
      findings :=
        .objectGridLimitExceeded gx gy gz total st.limits.maxObjectTotalThreadgroups :: st'.findings }
  else
    st'

/-- Finalize an object shader threadgroup: if no thread ever called
`set_threadgroups_per_grid`, flag `objectGridUnset`. -/
def ObjectGridState.finalize (st : ObjectGridState) : ObjectGridState :=
  match st.grid? with
  | none => { st with findings := .objectGridUnset :: st.findings }
  | some _ => st

/-! ## Soundness & Zero-FP Theorems -/

/-- **Zero-FP benign uniform write**: two (or more) threads calling `set_primitive_count` with
the *same* valid count `n ≤ maxPrimitives` produce no findings. -/
theorem mesh_benign_uniform_primCount_safe
    (cfg : MeshConfig) (tid1 tid2 count : Nat) (hle : count ≤ cfg.maxPrimitives) :
    (((MeshState.init cfg).setPrimitiveCount tid1 count).setPrimitiveCount tid2 count).findings = [] := by
  have hnotgt : ¬ (count > cfg.maxPrimitives) := Nat.not_lt.mpr hle
  simp [MeshState.init, MeshState.setPrimitiveCount, hnotgt]

/-- **OOB vertex detection**: any `set_vertex` call with `vIdx ≥ maxVertices` records an
`oobVertex` finding. -/
theorem mesh_oob_vertex_detected
    (st : MeshState) (tid vIdx : Nat) (hoob : vIdx ≥ st.cfg.maxVertices) :
    MeshFinding.oobVertex tid vIdx st.cfg.maxVertices ∈ (st.setVertex tid vIdx).findings := by
  simp [MeshState.setVertex, hoob]

/-- **Primitive-count overflow detection**: any `set_primitive_count(count)` with
`count > maxPrimitives` records a `primCountOverflow` finding. -/
theorem mesh_primCount_overflow_detected
    (st : MeshState) (tid count : Nat) (hovf : count > st.cfg.maxPrimitives) :
    MeshFinding.primCountOverflow tid count st.cfg.maxPrimitives ∈
      (st.setPrimitiveCount tid count).findings := by
  simp [MeshState.setPrimitiveCount, hovf]

/-- **Conflicting primitive-count race detection**: two threads calling `set_primitive_count`
with distinct valid counts `c1 ≠ c2` record a `primCountRace` finding. -/
theorem mesh_conflicting_primCount_detected
    (cfg : MeshConfig) (tid1 tid2 c1 c2 : Nat)
    (h1 : c1 ≤ cfg.maxPrimitives) (h2 : c2 ≤ cfg.maxPrimitives) (hne : c1 ≠ c2) :
    MeshFinding.primCountRace tid1 tid2 c1 c2 ∈
      (((MeshState.init cfg).setPrimitiveCount tid1 c1).setPrimitiveCount tid2 c2).findings := by
  have h1' : ¬ (c1 > cfg.maxPrimitives) := Nat.not_lt.mpr h1
  have h2' : ¬ (c2 > cfg.maxPrimitives) := Nat.not_lt.mpr h2
  have hbeq : (c1 == c2) = false := beq_false_of_ne hne
  simp [MeshState.init, MeshState.setPrimitiveCount, h1', h2', hbeq]

/-- **OOB index detection**: any `set_index` with `idxSlot ≥ maxPrimitives * topology.arity`
records an `oobIndex` finding. -/
theorem mesh_oob_index_detected
    (st : MeshState) (tid idxSlot targetVert : Nat) (hoob : idxSlot ≥ st.cfg.maxIndices) :
    MeshFinding.oobIndex tid idxSlot st.cfg.maxIndices ∈
      (st.setIndex tid idxSlot targetVert).findings := by
  simp [MeshState.setIndex, hoob]

/-- **Unset object grid detection**: finalizing an object shader that never called
`set_threadgroups_per_grid` records `objectGridUnset`. -/
theorem object_unset_grid_detected (limits : MeshLimits) :
    MeshFinding.objectGridUnset ∈ (ObjectGridState.finalize { limits := limits }).findings := by
  simp [ObjectGridState.finalize]

end AIRLean.Sem.MeshState
