import AIRLean.Sem.Concrete

/-!
# What the witness replay needs of a memory model

`Check/Replay.lean` runs the evaluator's threads under the threadgroup scheduler
(`Sem/GroupEval.lean`), so it is generic over two memory states: each thread's private memory
`P` (allocas, through the evaluator's primitives `Ops P`) and the threadgroup's shared memory
`M` (device, constant and threadgroup buffers, as bytes through `Group.Mem M`, values through a
`GroupEval.Codec`). Private memory must fault on a pointer to an allocation it did not create.

`concrete` is the machine `airlean-check` uses: `Sem.Concrete`'s primitives and codec (the ones
`leaneval` runs against the interpreter, `docs/developer.md`), made stricter where it reads bytes
never written (`Sem.Concrete` reads them as zero, the GPU as anything): a private load of them
gives `undef` in the leaves holding them, whose every use is a noted choice, and a shared load of
them (as the byte states `Concrete.bytes` answers with say) is `Fault.unsupported`. Both can only
turn a verdict into "cannot check".

`lax` is shared memory that answers bytes never written with their byte states (as
`Sem.Concrete.bytes`), for the replays that decide what such a read leads to (`Check/Replay.lean`:
faults and races read it as poison, an uninitialised-read claim as two different fills). `fresh` makes a
threadgroup allocation uninitialised again, for the next threadgroup of a replay.

`probe` gives the fault of a shared access without making it and `allocSize` a shared
allocation's size (for `GroupEval.Codec.allocSize`): shared allocations neither grow nor die
while a threadgroup runs, so the memory as the launch set it up answers both exactly.
-/

namespace AIRLean.Check
open AIRLean.IR AIRLean.Sem

structure Machine (P M : Type) where
  /-- Thread-private memory: the primitives and thread `j`'s empty state. -/
  ops : Ops P
  priv : Nat → P
  /-- Shared memory: bytes, the value codec and the empty state. -/
  bytes : Group.Mem M
  /-- Shared memory whose loads of bytes never written answer the data followed by the byte
  states (`Sem.Concrete.bytes`). -/
  lax : Group.Mem M
  /-- Allocation `a` as a new threadgroup finds its threadgroup memory: uninitialised. -/
  fresh : M → Nat → M
  codec : GroupEval.Codec
  empty : M
  /-- A new shared allocation of `size` bytes in address space `as`: with contents `init`
  (all initialised), or uninitialised. The pointer to its first byte. -/
  alloc : M → AddrSpace → Nat → Option ByteArray → M × Ptr
  /-- Is allocation id `a` (as a fault names it) private memory's? -/
  isPrivate : Nat → Bool
  /-- The fault of an access of `n` bytes through `p` (`write` or not) to shared memory `m`, or
  none if `bytes` would make it. -/
  probe : M → Ptr → Nat → Bool → Option Fault
  /-- The size of shared allocation `a` of memory `m`, if it has one. -/
  allocSize : M → Nat → Option Nat
  /-- The GPU's measured math: `ops` computes the tabled functions from its
  tables (`Sem.MathTab`), and `simdgroup_matrix` products are its fma chain. -/
  measured : Bool := false
  /-- Whether `measured` includes `exp2`/`fast_exp`/`fast_exp10` (`AIRLMT01`/`AIRLMT03` = true,
  `AIRLMT02` = false). -/
  measuredExp2 : Bool := true
  /-- Whether `measured` fp32 tables were measured under FTZ (`AIRLMT01`/`AIRLMT02` = true,
  `AIRLMT03` = false). -/
  measuredTableFtz : Bool := true
  /-- Whether the GPU's fast fp32 reciprocal table (`--rcp`, `Sem.FastDiv`) is attached to `ops`. -/
  measuredRcp : Bool := false
  /-- Whether fp32/bf16 hardware flushes subnormals to zero (`true` on Apple7–Apple9,
  `false` on Apple11 M6 even when `air.compile.denorms_disable` is present). -/
  ftz : Bool := true
  /-- True on Neural Accelerator GPUs (Apple10+/Apple11 M6). -/
  nax : Bool := false
  /-- True only when the running NAX GPU has a verified `matmul2d`/`cooperative_tensor` NAX layout profile. -/
  naxCoopVerified : Bool := false
  /-- True only when the running NAX GPU has a verified `convolution2d` NAX layout profile. -/
  naxConvVerified : Bool := false

namespace Machine
open Concrete

/-- The first private allocation id (`LeanEval.thread`). -/
def privBase : Nat := 2 ^ 23

/-- `Sem.Concrete`'s operations, except that a private load of bytes never written gives
`undef` in each leaf (scalar or vector lane) holding one: the GPU may hold anything there, and
every use of undef that does not pass it on unchanged is a noted choice (`Eval.noteUndef`). The
other leaves are exact: a struct's padding never written leaves its fields exact, and a copy of
it to shared memory keeps each byte's state (`Replay.copyUndefPoison`). -/
def strictOps (L : Layout) (ftz : Bool) : Ops Priv :=
  let o := Concrete.ops L ftz
  { o with
    load := fun pm ty v _ => (match v with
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
      | _ => unsup "load address") }

/-- Shared memory as bytes; a read of bytes never written is unsupported. -/
def strictBytes : Group.Mem Mem where
  load m l n := do
    let bs ← Concrete.bytes.load m l n
    if n < bs.size && anyEq bs n stUninit n then unsup "a read of shared bytes never written"
    pure bs
  store := Concrete.bytes.store

/-- The concrete machine for module `mod` (fp32 denormals flushed as `ftz?` or its compile
options say, as `Machine.ftz`). -/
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
      let kind : AllocKind := if as = 3 then .threadgroup else if as = 2 then .constant else .global
      m.alloc kind as size init
    isPrivate := (privBase ≤ ·)
    probe := fun m p n w => match m.access p n w with
      | .ok _ => if w && (m.get? p.alloc).any (·.as == 2) then some (.constWrite p.alloc p.off n) else none
      | .error f => some f
    allocSize := fun m a => (m.get? a).map (·.size)
    ftz
    nax
    naxCoopVerified
    naxConvVerified }

end Machine

end AIRLean.Check
