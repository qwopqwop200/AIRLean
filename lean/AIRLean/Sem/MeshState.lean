/-! Checked Mesh-Output & Object-Shader State Machine (`AIRLean.Sem.MeshState`, Zero-FP). -/

namespace AIRLean.Sem.MeshState

inductive Topology where
  | point | line | triangle
  deriving Repr, DecidableEq, BEq, Inhabited

def Topology.arity : Topology → Nat
  | .point => 1 | .line => 2 | .triangle => 3

theorem topology_arity_range (t : Topology) : t.arity = 1 ∨ t.arity = 2 ∨ t.arity = 3 := by
  cases t <;> simp [Topology.arity]

structure MeshLimits where
  maxObjectGridX : Nat := 1024
  maxObjectGridY : Nat := 1024
  maxObjectGridZ : Nat := 1024
  maxObjectTotalThreadgroups : Nat := 1024
  deriving Repr, DecidableEq, Inhabited

structure MeshConfig where
  maxVertices : Nat
  maxPrimitives : Nat
  topology : Topology
  deriving Repr, DecidableEq, Inhabited

def MeshConfig.maxIndices (cfg : MeshConfig) : Nat := cfg.maxPrimitives * cfg.topology.arity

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

structure MeshState where
  cfg : MeshConfig
  primCount? : Option (Nat × Nat) := none
  findings : List MeshFinding := []
  deriving Repr, DecidableEq

def MeshState.init (cfg : MeshConfig) : MeshState := { cfg := cfg }

def MeshState.setPrimitiveCount (st : MeshState) (tid count : Nat) : MeshState :=
  if count > st.cfg.maxPrimitives then
    { st with findings := .primCountOverflow tid count st.cfg.maxPrimitives :: st.findings }
  else match st.primCount? with
    | none => { st with primCount? := some (count, tid) }
    | some (prev, prevTid) =>
      if prev == count then st
      else { st with findings := .primCountRace prevTid tid prev count :: st.findings }

def MeshState.setVertex (st : MeshState) (tid vIdx : Nat) : MeshState :=
  if vIdx ≥ st.cfg.maxVertices then { st with findings := .oobVertex tid vIdx st.cfg.maxVertices :: st.findings } else st

def MeshState.setPosition (st : MeshState) (tid vIdx : Nat) : MeshState :=
  if vIdx ≥ st.cfg.maxVertices then { st with findings := .oobPosition tid vIdx st.cfg.maxVertices :: st.findings } else st

def MeshState.setIndex (st : MeshState) (tid idxSlot targetVert : Nat) : MeshState :=
  let maxIdx := st.cfg.maxIndices
  if idxSlot ≥ maxIdx then { st with findings := .oobIndex tid idxSlot maxIdx :: st.findings }
  else if targetVert ≥ st.cfg.maxVertices then
    { st with findings := .oobIndexTarget tid idxSlot targetVert st.cfg.maxVertices :: st.findings }
  else st

inductive MeshOp where
  | setPrimitiveCount (tid count : Nat)
  | setVertex (tid vIdx : Nat)
  | setPosition (tid vIdx : Nat)
  | setIndex (tid idxSlot targetVert : Nat)
  deriving Repr, DecidableEq

def MeshState.step (st : MeshState) : MeshOp → MeshState
  | .setPrimitiveCount tid count => st.setPrimitiveCount tid count
  | .setVertex tid vIdx => st.setVertex tid vIdx
  | .setPosition tid vIdx => st.setPosition tid vIdx
  | .setIndex tid idxSlot targetVert => st.setIndex tid idxSlot targetVert

def runMeshOps (cfg : MeshConfig) (ops : List MeshOp) : MeshState :=
  ops.foldl MeshState.step (MeshState.init cfg)

structure ObjectGridState where
  limits : MeshLimits := {}
  grid? : Option (Nat × Nat × Nat) := none
  findings : List MeshFinding := []
  deriving Repr, DecidableEq

def ObjectGridState.setThreadgroupsPerGrid (st : ObjectGridState) (gx gy gz : Nat) : ObjectGridState :=
  let total := gx * gy * gz
  let over := gx > st.limits.maxObjectGridX || gy > st.limits.maxObjectGridY ||
    gz > st.limits.maxObjectGridZ || total > st.limits.maxObjectTotalThreadgroups
  let st' := { st with grid? := some (gx, gy, gz) }
  if over then { st' with findings := .objectGridLimitExceeded gx gy gz total st.limits.maxObjectTotalThreadgroups :: st'.findings }
  else st'

def ObjectGridState.finalize (st : ObjectGridState) : ObjectGridState :=
  match st.grid? with | none => { st with findings := .objectGridUnset :: st.findings } | some _ => st

theorem mesh_benign_uniform_primCount_safe (cfg : MeshConfig) (tid1 tid2 count : Nat) (hle : count ≤ cfg.maxPrimitives) :
    (((MeshState.init cfg).setPrimitiveCount tid1 count).setPrimitiveCount tid2 count).findings = [] := by
  simp [MeshState.init, MeshState.setPrimitiveCount, Nat.not_lt.mpr hle]

theorem mesh_oob_vertex_detected (st : MeshState) (tid vIdx : Nat) (hoob : vIdx ≥ st.cfg.maxVertices) :
    MeshFinding.oobVertex tid vIdx st.cfg.maxVertices ∈ (st.setVertex tid vIdx).findings := by
  simp [MeshState.setVertex, hoob]

theorem mesh_primCount_overflow_detected (st : MeshState) (tid count : Nat) (hovf : count > st.cfg.maxPrimitives) :
    MeshFinding.primCountOverflow tid count st.cfg.maxPrimitives ∈ (st.setPrimitiveCount tid count).findings := by
  simp [MeshState.setPrimitiveCount, hovf]

theorem mesh_conflicting_primCount_detected (cfg : MeshConfig) (tid1 tid2 c1 c2 : Nat)
    (h1 : c1 ≤ cfg.maxPrimitives) (h2 : c2 ≤ cfg.maxPrimitives) (hne : c1 ≠ c2) :
    MeshFinding.primCountRace tid1 tid2 c1 c2 ∈
      (((MeshState.init cfg).setPrimitiveCount tid1 c1).setPrimitiveCount tid2 c2).findings := by
  simp [MeshState.init, MeshState.setPrimitiveCount, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, beq_false_of_ne hne]

theorem mesh_oob_index_detected (st : MeshState) (tid idxSlot targetVert : Nat) (hoob : idxSlot ≥ st.cfg.maxIndices) :
    MeshFinding.oobIndex tid idxSlot st.cfg.maxIndices ∈ (st.setIndex tid idxSlot targetVert).findings := by
  simp [MeshState.setIndex, hoob]

theorem object_unset_grid_detected (limits : MeshLimits) :
    MeshFinding.objectGridUnset ∈ (ObjectGridState.finalize { limits := limits }).findings := by
  simp [ObjectGridState.finalize]

end AIRLean.Sem.MeshState
