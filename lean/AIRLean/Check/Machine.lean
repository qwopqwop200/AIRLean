import AIRLean.Sem.Concrete

/-!
# Witness replay memory-model interface (`AIRLean.Check.Machine`)

Generic over thread-private memory `P` (`Ops P`) and shared memory `M` (`Group.Mem M`, `Codec`).
`concrete` wraps `Sem.Concrete` with strict uninitialized-read checks (`strictOps`, `strictBytes`)
plus `lax` byte-state loads and `fresh` threadgroup resets.
-/

namespace AIRLean.Check
open AIRLean.IR AIRLean.Sem

structure Machine (P M : Type) where
  ops : Ops P
  priv : Nat → P
  bytes : Group.Mem M
  /-- Shared memory returning data followed by byte states for uninitialized bytes (`Concrete.bytes`). -/
  lax : Group.Mem M
  /-- Reset threadgroup allocation `a` to uninitialized for a new threadgroup. -/
  fresh : M → Nat → M
  codec : GroupEval.Codec
  empty : M
  alloc : M → AddrSpace → Nat → Option ByteArray → M × Ptr
  isPrivate : Nat → Bool
  probe : M → Ptr → Nat → Bool → Option Fault
  allocSize : M → Nat → Option Nat
  measured : Bool := false
  measuredExp2 : Bool := true
  measuredTableFtz : Bool := true
  measuredRcp : Bool := false
  ftz : Bool := true
  nax : Bool := false
  naxCoopVerified : Bool := false
  naxConvVerified : Bool := false

namespace Machine
open Concrete

/-- The first private allocation id (`LeanEval.thread`). -/
def privBase : Nat := 2 ^ 23

/-- `Sem.Concrete.ops` with uninitialized private leaves returned as `undef`. -/
def strictOps (L : Layout) (ftz : Bool) : Ops Priv :=
  { Concrete.ops L ftz with
    load := fun pm ty v _ => match v with
      | .ptr _ p => do
        let q ← pm.loc p
        let (x, uninit) ← (Mem.load L pm.mem ty q).mapError pm.fault
        if !uninit then return x
        let n := (← L.info ty).size
        let (k, off) ← (pm.mem.access q n false).mapError pm.fault
        let a := pm.mem.allocs[k]!
        let st : ByteArray :=
          ⟨(a.state.extract off (off + n)).data.map fun s => if s == stUninit then stUndef else s⟩
        L.decode ty (a.data.extract off (off + n)) st 0
      | _ => unsup "load address" }

/-- Shared memory as bytes; a read of bytes never written is unsupported. -/
def strictBytes : Group.Mem Mem where
  load m l n := do
    let bs ← Concrete.bytes.load m l n
    if n < bs.size && anyEq bs n stUninit n then unsup "a read of shared bytes never written"
    pure bs
  store := Concrete.bytes.store

/-- The concrete machine for module `mod`. -/
def concrete (mod : IR.Module) (ftz? : Option Bool := none) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) : Machine Priv Mem :=
  let L := Layout.ofModule mod
  let ftz := ftz?.getD (mod.compileOptions.contains "air.compile.denorms_disable")
  { ops := strictOps L ftz
    priv := fun j => { base := privBase + privMax * j }
    bytes := strictBytes
    lax := Concrete.bytes
    fresh := fun m a =>
      (Concrete.setBytes m (a - firstId) (fun d => zeros d.size) (fun st => zeros st.size) (some true)).toOption.getD m
    codec := Concrete.codec L ftz
    empty := {}
    alloc := fun m as size init =>
      m.alloc (if as = 3 then .threadgroup else if as = 2 then .constant else .global) as size init
    isPrivate := (privBase ≤ ·)
    probe := fun m p n w => match m.access p n w with
      | .ok _ => if w && (m.get? p.alloc).any (·.as == 2) then some (.constWrite p.alloc p.off n) else none
      | .error f => some f
    allocSize := fun m a => (m.get? a).map (·.size)
    ftz, nax, naxCoopVerified, naxConvVerified }

end Machine

end AIRLean.Check
