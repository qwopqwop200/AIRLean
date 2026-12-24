import AIRLean.Sem.Eval
import AIRLean.Sem.Layout
import AIRLean.Sem.Mem
import AIRLean.Sem.Rules

/-!
# The taint monitor run alongside the evaluator

`mstep` is one step of a thread with its shadows: it runs `Eval.step` unchanged (with the unit
hook, so the plain run is the same by `Eval.step_hook_irrelevant`) and updates, next to the
evaluator's registers and memory, a shadow per register (`TSh`) and per byte (`MemShs`), from
the instruction it ran (read before the step) and the values the step produced. At a fault, and
at every use of a poison-like value, it reports a `Finding` whose tier is the one
`AIRLean.Sem.Rules` gives for the fault and the shadows that decide it.

**By construction.** A `Finding` carries its `Basis` (the path and the deciding shadow) and a
proof that a DEFINITE tier implies the basis holds: the path was untainted and the shadow that
decides the fault exact (`Basis.Holds`). These are the conditions under which
`TaintNIFull.mstep` flags a fault DEFINITE, so `Rules.ni_join` applies to the fault the evaluator
reached, provided the shadows the monitor kept are at least as tainted as the proof's levels.
For scalar operations that is `scalarSh_refines_join` (the result is exact only when the proof's
`joinMon` level is); for the rest (vectors, memory, regions) it is tested by the differential
test against `tests/sem_ref/machine.py` (`lake exe airlean-bin monitorcheck`, `tests/lean/test_lean_monitor.py`).

**What is mirrored from `tests/sem_ref/machine.py`.** Out-of-bounds, null and dead accesses
(`check_access`): a non-exact address or a tainted path is SUSPECT; an address with a
poison-like value other than `gep-oob` is reported as that value's use and the access is
SUSPECT; a pointer that left its object by an `inbounds` GEP and came back in bounds is SUSPECT
`gep-roundtrip`. Division (`report_div`), `unreachable` (`report_unreachable`), poison-like values
at an address, a divisor, a branch condition or a store to device or constant memory
(`report_bad`, `branch_shadow`). Tainted branches start a region (`Path.branch`): its registers
and may-write bytes are tainted (`FnInfo.regionRegs`, `FnInfo.regionWrites`) and every write is
raised until the junction (`Path.arrive`) or the frame's return. A store through a non-exact
address taints the allocations its pointer may be based on (`taint_line_writes`). Calls that
write memory (`llvm.memset`, `llvm.memcpy`/`memmove`, `air.frexp`'s exponent) write the value's
or the source bytes' shadows (`callWrites`; `Machine.memset`, `memcpy`), and `fma`/`fmuladd`
take the product's shadow `mulSh` gives (`intrinsics._fma`).

The value a function returns is raised when the path was tainted in that frame: a region that
lasts until the return can return different values (`Machine.do_ret` does the same since this
monitor's differential test found it did not).

**Model choices** (the Lean side is the more tainted one, except division):
* a division by an exact zero is DEFINITE whatever the dividend (`Rules.divTier`; Python also
  taints it by the dividend);
* `ptrtoint` is not exact (the interpreter's addresses are not the GPU's; Python keeps the bits
  an MTLBuffer's base alignment fixes and differences within one allocation);
* a pointer comparison across allocations is not exact;
* a fast-math `fdiv` is exact only where the run marks it (`FastDiv`: the measured reciprocal
  table, an index path); everywhere else it is approximate.

**Decided by the run, not one thread.** A use of an uninitialised read of threadgroup memory is
a finding only if no other thread of the threadgroup wrote, or read while it wrote, a word of the
bytes read in the same barrier interval (else it is a race symptom: `Machine.finalize_uninit`).
The monitor reports it like any poison-like use; the run holds it back (`Finding.tgUninit?`) and
decides at the end of the threadgroup from the accesses it recorded (`Races`).
-/

namespace AIRLean.Sem.Monitor
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules

/-! ## Findings -/

/-- What decides a fault: the path and the shadows `Rules` reads. -/
inductive Basis where
  | access (p : Path) (addr : Sh)
  | div (p : Path) (d : Sh)
  | divOverflow (p : Path) (a d : Sh)
  | unreachable (p : Path)
  | use (p : Path) (s : Sh) (u : Use)
  | unknown

/-- The basis of a DEFINITE fault: an untainted path, and the deciding shadow exact (no
generated or approximate data, no poison-like value other than an untainted `gep-oob`). -/
def Basis.Holds : Basis → Prop
  | .access p a => p.high = false ∧ a.isExact = true ∧
      ∀ b, a.bad = some b → b.kind = .gepOob ∧ b.taint = false
  | .div p d => p.high = false ∧ d.isExact = true ∧ d.bad = none
  | .divOverflow p a d => p.high = false ∧ a.bitsExact = true ∧ d.bitsExact = true
  | .unreachable p => p.high = false
  | .use p s _ => p.high = false ∧ ∃ b, s.bad = some b ∧ b.taint = false
  | .unknown => False

/-- A finding as Python reports it (`Finding.kind`, line, tier), with the proof that a DEFINITE
one rests on an untainted path and exact shadows. -/
structure Finding where
  kind : String
  line : Nat
  tier : Tier
  basis : Basis
  sound : tier = .definite → basis.Holds

/-- The tier of an out-of-bounds, null or dead access (`Machine.check_access`). -/
def accessTier (p : Path) (a : Sh) : Tier :=
  match a.bad with
  | none => oobTier p a false
  | some b => if b.kind == .gepOob && !b.taint then oobTier p a false else .suspect

theorem accessTier_definite {p : Path} {a : Sh} (h : accessTier p a = .definite) :
    (Basis.access p a).Holds := by
  unfold accessTier at h
  split at h
  · next hb =>
    obtain ⟨-, h1, h2⟩ := oobTier_definite h
    exact ⟨h1, h2, fun b e => by simp [hb] at e⟩
  · next b hb =>
    split at h
    · next hk =>
      obtain ⟨-, h1, h2⟩ := oobTier_definite h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
      refine ⟨h1, h2, fun b' e => ?_⟩
      rw [hb] at e; cases e; exact hk
    · cases h

def Finding.access (kind : String) (line : Nat) (p : Path) (a : Sh) : Finding :=
  ⟨kind, line, accessTier p a, .access p a, accessTier_definite⟩

/-- Division by zero: a divisor holding a poison-like value is reported as that value's use. -/
def divTier' (p : Path) (d : Sh) : Tier := if d.bad.isNone then divTier p d else .suspect

theorem divTier'_definite {p : Path} {d : Sh} (h : divTier' p d = .definite) :
    (Basis.div p d).Holds := by
  unfold divTier' at h
  split at h
  · next hb => exact ⟨(divTier_definite h).1, (divTier_definite h).2, by simpa using hb⟩
  · cases h

def Finding.div (line : Nat) (p : Path) (d : Sh) : Finding :=
  ⟨"div-by-zero", line, divTier' p d, .div p d, divTier'_definite⟩

def Finding.divOverflow (line : Nat) (p : Path) (a d : Sh) : Finding :=
  ⟨"div-by-zero", line, divOverflowTier p a d, .divOverflow p a d,
    fun h => divOverflowTier_definite h⟩

def Finding.unreachable (line : Nat) (p : Path) : Finding :=
  ⟨"undef-use", line, unreachableTier p, .unreachable p, fun h => unreachableTier_definite h⟩

def Finding.suspect (kind : String) (line : Nat) : Finding :=
  ⟨kind, line, .suspect, .unknown, fun h => by cases h⟩

/-- The same finding, SUSPECT. -/
def Finding.weaken (f : Finding) : Finding := ⟨f.kind, f.line, .suspect, f.basis, fun h => by cases h⟩

/-- Python's finding kind for a poison-like value (`Machine.BAD_KIND`). -/
def findingKind : Kind → String
  | .overflow => "int-overflow" | .undef => "undef-use" | .uninit => "uninit-read"
  | .inactive => "inactive-lane-read" | .gepOob => "undef-use" | .stale => "oob-tensor"
  | .race => "race"

/-- Kinds reported at the line where the value was made (`report_bad`). -/
def atOrigin : Kind → Bool
  | .overflow | .uninit | .inactive | .stale => true
  | _ => false

theorem badUse_sound {p : Path} {s : Sh} {u : Use} {t : Tier} (h : badUseTier p s u = some t) :
    t = .definite → (Basis.use p s u).Holds := by
  rintro rfl
  obtain ⟨h1, b, hb, ht, -⟩ := badUseTier_definite h
  exact ⟨h1, b, hb, ht⟩

/-- A poison-like value with shadow `s` used at `line` as `u` (`report_bad`); `none` when it is
not reported. -/
def Finding.use? (line : Nat) (p : Path) (s : Sh) (u : Use) : Option Finding :=
  match h : badUseTier p s u, s.bad with
  | some t, some b =>
    some ⟨findingKind b.kind, if atOrigin b.kind && b.line != 0 then b.line else line, t,
      .use p s u, badUse_sound h⟩
  | _, _ => none

/-- Every DEFINITE finding rests on an untainted path and exact shadows. -/
theorem finding_definite_holds (f : Finding) (h : f.tier = .definite) : f.basis.Holds :=
  f.sound h

/-! ## Scalar shadows and the proof's level monitor -/

/-- `markNew` on a scalar result. -/
def markNew1 (line : Nat) (x : Sh) (v : Val) : Sh :=
  match x.bad, kindOf v with
  | none, some k => { x with bad := some { kind := k, line, taint := x.lvl != .exact } }
  | _, _ => x

/-- The shadow of a scalar result computed from operands with shadows `args` (`opSh` on
scalars): their join, approximate when the operation is. -/
def scalarSh (line : Nat) (args : Array Sh) (res : Val) (approx : Bool) : Sh :=
  let j := args.foldl Sh.join {}
  markNew1 line (if approx then j.approx else j) res

theorem markNew1_isExact (line : Nat) (x : Sh) (v : Val) :
    (markNew1 line x v).isExact = x.isExact := by
  unfold markNew1; split <;> rfl

theorem foldl_join_isExact (l : List Sh) (init : Sh) (h : (l.foldl Sh.join init).isExact = true) :
    init.isExact = true ∧ ∀ a ∈ l, a.isExact = true := by
  induction l generalizing init with
  | nil => simpa using h
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    obtain ⟨h3, h4⟩ := Sh.join_isExact h1
    exact ⟨h3, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h4, h2⟩⟩

/-- A scalar result is exact only when every operand is and the operation is not
approximate. -/
theorem scalarSh_exact {line : Nat} {args : Array Sh} {res : Val} {ap : Bool}
    (h : (scalarSh line args res ap).isExact = true) :
    ap = false ∧ ∀ a ∈ args.toList, a.isExact = true := by
  unfold scalarSh at h
  rw [markNew1_isExact] at h
  cases ap
  · simp only [Bool.false_eq_true, ite_false] at h
    rw [← Array.foldl_toList] at h
    exact ⟨rfl, (foldl_join_isExact _ _ h).2⟩
  · simp [Sh.approx_not_exact] at h

/-- The monitor refines the proof's level monitor `Rules.joinMon` on scalar operations: when its
result is exact, so is `joinMon`'s (`TaintNIFull.Mon.rsh`), for any semantics, provided the
operations the semantics leaves undetermined (approximate ones, freeze of undef) are the ones the
evaluator marks approximate. -/
theorem scalarSh_refines_join {V B K F : Type} (S : TaintNIFull.Sem V B K F) (cls : K → Lvl)
    (k : K) (vs : List V) {line : Nat} {args : Array Sh} {res : Val} {ap : Bool}
    (hdet : det (S.sem k vs) = false → ap = true)
    (h : (scalarSh line args res ap).isExact = true) :
    (joinMon S cls).rsh k (args.toList.map (·.lvl)) vs = .exact := by
  obtain ⟨hap, hall⟩ := scalarSh_exact h
  have hd : det (S.sem k vs) = true := by
    cases hc : det (S.sem k vs)
    · exact absurd (hdet hc) (by simp [hap])
    · rfl
  simp only [joinMon, hd, ite_true]
  apply lvlAll_exact.2
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  simpa [Sh.isExact] using hall a ha

/-- A write under a tainted path is never exact (`Path.write` on a scalar). An exact vector
is written as the uniform `Shd.exact` (no allocation, and cheaper operations on it). -/
def writeSh (p : Path) (s : Shd) : Shd :=
  match s with
  | .one x => if p.high then .one x.raise else s
  | .many _ => if !p.high && s.clean then .exact else p.write s

theorem writeSh_high {p : Path} (h : p.high = true) (x : Sh) :
    writeSh p (.one x) = .one x.raise := by simp [writeSh, h]

/-! ## What the monitor knows about the program -/

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- `air.sincos`, `air.fast_sincos`, `air.precise_sincos`. -/
def isSincos (name : String) : Bool :=
  ["air.sincos.", "air.fast_sincos.", "air.precise_sincos."].any fun (p : String) => name.startsWith p

/-- `air.frexp` and its Metal 4.0 helper form `___metal_frexp_*`. -/
def isFrexp (name : String) : Bool :=
  name.startsWith "air.frexp" || name.startsWith "___metal_frexp_"

/-- Python `FnCompiler._may_write_device`. -/
def mayWriteDevice (m : Module) (i : Instr) : Bool :=
  let dev (p : Value) := match m.resolve (Shadow.valTy p) with
    | .ptr _ as => as == 1 || as == 0
    | _ => true
  match i.op with
  | .store _ p _ => dev p
  | .atomicrmw _ p _ _ => dev p
  | .cmpxchg p .. => dev p
  | .call n _ args _ =>
    if !(n.startsWith "air." || n.startsWith "llvm.") then true
    else n.startsWith "air.atomic.global" || n.startsWith "air.atomic.generic" ||
      n.startsWith "air.store.system_coherent." || n.startsWith "air.store.device_coherent." ||
      ((hasSub n "memcpy" || hasSub n "memmove" || hasSub n "memset") && (hasSub n ".p1" || hasSub n ".p0")) ||
      ((isFrexp n || isSincos n) && (hasSub n ".p1" || hasSub n ".p0" || (args[1]?).any dev)) ||
      (hasSub n "simdgroup_matrix" && hasSub n "store" && (hasSub n ".p1" || hasSub n ".p0")) ||
      (hasSub n "texture" && !texRead n)
  | _ => false
where
  texRead (n : String) : Bool :=
    ["air.read_texture", "air.sample_texture", "air.gather_texture", "air.is_null_texture",
     "air.fence_texture", "air.atomic_load_explicit_texture",
     "air.read_depth", "air.sample_depth", "air.sample_compare_depth",
     "air.gather_depth", "air.gather_compare_depth", "air.is_null_depth", "air.fence_depth"].any (n.startsWith ·) ||
      (n.startsWith "air.get_" && (hasSub n "_texture" || hasSub n "_depth"))

/-- One defined function: its `FnInfo`, the block of each pc of `Eval.prepare`'s layout, and for
each block ending in a conditional branch the region's registers (in `Eval` numbering), its
may-write descriptors and whether it may write device memory (`ctl_dev_store`). -/
structure MFn where
  info : FnInfo
  nparams : Nat
  blockOf : Array Nat
  devStores : Array Bool
  rregs : Array (Array Nat)
  rwrites : Array (Array Desc)
  /-- The `ptrtoint` results (`Eval` registers): the pointer's register and the width
  (`FnCompiler._ptrtoint_src`). -/
  ptrSrc : Std.HashMap Nat (Nat × Nat) := {}
  /-- The pc of each `Eval` register's instruction. -/
  defPc : Std.HashMap Nat Nat := {}
  deriving Inhabited

def MFn.build (m : Module) (f : Function) : Option MFn := do
  let fi ← FnInfo.build f
  let mut blockOf : Array Nat := #[]
  for h : bi in [0:f.blocks.size] do
    let b := f.blocks[bi]
    let nph := (b.instrs.toList.takeWhile (isPhi ·.op)).length
    let n := b.instrs.size - nph + (if b.instrs.back?.any (isTerm ·.op) then 0 else 1)
    blockOf := blockOf ++ Array.replicate n bi
  let wr := f.blocks.map fun b => b.instrs.any (mayWriteDevice m)
  let mut dev := #[]
  let mut rregs := #[]
  let mut rwrites := #[]
  for bi in [0:f.blocks.size] do
    if (fi.graph[bi]?.getD #[]).size ≥ 2 then
      let inR := (fi.regions[bi]!).1
      dev := dev.push ((List.range inR.size).any fun x => inR[x]! && wr[x]!)
      rregs := rregs.push ((fi.regionRegs bi).map (· + 1))
      rwrites := rwrites.push (fi.regionWrites m f bi)
    else
      dev := dev.push false
      rregs := rregs.push #[]
      rwrites := rwrites.push #[]
  let mut ptrSrc := {}
  let mut defPc := {}
  let mut pc := 0
  for b in f.blocks do
    for i in b.instrs do
      if let (some d, .cast .ptrtoint (.local p _) (.int w)) := (i.res, i.op) then
        if let (some d, some p) := (fi.regs.get? d, fi.regs.get? p) then
          ptrSrc := ptrSrc.insert (d + 1) (p + 1, w)
      if !isPhi i.op then
        if let some d := i.res.bind fi.regs.get? then defPc := defPc.insert (d + 1) pc
        pc := pc + 1
    if !b.instrs.back?.any (isTerm ·.op) then pc := pc + 1
  return { info := fi, nparams := f.params.length, blockOf, devStores := dev, rregs, rwrites,
           ptrSrc, defPc }

/-- The monitor's view of a prepared program: one entry per defined function, in
`Eval.prepare`'s order (`none`: no CFG; the monitor then refuses to run it). -/
structure MProg where
  fns : Array (Option MFn)

def MProg.build (m : Module) : MProg :=
  ⟨(m.functions.filter (!·.isDecl)).toArray.map (MFn.build m)⟩

/-- What the monitor asks of the memory: the layout, the size and address space of a live
allocation, and the address of a global. -/
structure Env (σ : Type) where
  layout : Layout
  alloc? : σ → Nat → Option (Nat × AddrSpace)
  global? : String → Option Val
  /-- Whether a result is approximate, from the function, the pc and the registers before the
  step, where the instruction alone does not show it; `none`: as `Ops.approx` says (asked
  before the run). -/
  approxAt : Nat → Nat → Array Val → Option Bool := fun _ _ _ => none
  /-- The storage extent of the tensors bound in a device allocation (`Alloc.ext_any`). -/
  extent? : Nat → Option (Nat × Nat) := fun _ => none
  /-- Of a shared allocation: the interpreter's kind (`buffer`, `bytes`, `global`, `tg`) and its
  MTLBuffer if known (`Alloc.store_id`: allocations of one MTLBuffer share it, others have their
  own); `none`: not known (address shadows stay tainted). -/
  store? : Nat → Option (String × Option Nat) := fun _ => none
  /-- Base byte offset of an allocation within its underlying `MTLBuffer` (`Alloc.abase`);
  `none`: not known (low pointer bits stay tainted). -/
  abase? : Nat → Option Nat := fun _ => none
  /-- Whether a raw GPU address lies in an MTLBuffer not made resident (`Machine.nonres`). -/
  nonres : Int → Bool := fun _ => false

/-! ## Shadow state -/

/-- Shadows of one thread: the current frame's registers (`Eval` numbering), the callers' and
the path taint. -/
structure TSh where
  regs : Array Shd
  stack : List (Array Shd) := []
  path : Path := {}
  /-- The strongest may-write taint the thread made (`Machine.mw_fallback`): 1 whole
  allocations, 2 every allocation. -/
  mw : UInt8 := 0
  deriving Inhabited

def TSh.start (nregs : Nat) : TSh := { regs := Array.replicate nregs Shd.exact }

def TSh.raiseMw (ts : TSh) (l : UInt8) : TSh := if l > ts.mw then { ts with mw := l } else ts

/-- An allocation id as a hash map key. `Hashable Nat` is the identity, and the bucket index
takes the low bits: a thread's private allocations are `privMax` ids apart from the next
thread's, so they would share a few buckets (a long chain walked at every access). -/
structure AId where
  id : Nat
  deriving BEq

instance : Hashable AId := ⟨fun a => UInt64.ofNat a.id * 0x9E3779B97F4A7C15⟩

/-- Byte shadows of every allocation, by id, with its address space. -/
structure MemShs where
  m : Std.HashMap AId (MemSh × AddrSpace) := {}
  deriving Inhabited

@[inline] def MemShs.get? (ms : MemShs) (id : Nat) : Option (MemSh × AddrSpace) := ms.m.get? ⟨id⟩

@[inline] def MemShs.insert (ms : MemShs) (id : Nat) (v : MemSh × AddrSpace) : MemShs :=
  ⟨ms.m.insert ⟨id⟩ v⟩

@[inline] def MemShs.modify (ms : MemShs) (id : Nat) (f : MemSh × AddrSpace → MemSh × AddrSpace) :
    MemShs :=
  ⟨ms.m.modify ⟨id⟩ f⟩

@[inline] def MemShs.fold {δ : Type} (f : δ → Nat → MemSh × AddrSpace → δ) (init : δ)
    (ms : MemShs) : δ :=
  ms.m.fold (fun acc k v => f acc k.id v) init

/-- Taint a whole allocation (`Machine._taint_whole`), and the may-write fallback that is: 1 when
the allocation is writable. -/
def taintWhole (ms : MemShs) (id : Nat) : MemShs × UInt8 :=
  match ms.get? id with
  | some (c, as) => if as == 2 || c.size == 0 then (ms, 0)
    else (ms.modify id fun (s, as) => (s.taintAll, as), 1)
  | none => (ms, 0)

/-- A write anywhere (`Machine._taint_all`): every writable allocation. Collects writable ids first
so `ms.modify` updates each `MemSh` linearly (RC=1) without retaining a second reference to `ms`. -/
def taintEverything (ms : MemShs) : MemShs :=
  let ids := ms.fold (fun acc id (_, as) => if as == 2 then acc else acc.push id) #[]
  ids.foldl (fun acc id => acc.modify id fun (s, as) => (s.taintAll, as)) ms

def taintRange (ms : MemShs) (id off n : Nat) : MemShs :=
  match ms.get? id with
  | some (_, as) => if as == 2 then ms else ms.modify id fun (s, as) => (s.taint off n, as)
  | none => ms

/-- Shadow of a constant operand: undef and poison are a poison-like `undef` (Python
`Machine` constants, line 0: reported at the use). -/
def constSh : Val → Shd
  | .undef _ | .poison _ => .one { bad := some { kind := .undef, line := 0 } }
  | .vec es =>
    let ud := fun (e : Val) => match e with | .undef _ | .poison _ => true | _ => false
    -- every element undef or poison (a `shufflevector`'s unused operand): the uniform shadow
    if es.size > 0 && es.all ud then .one { bad := some { kind := .undef, line := 0 } }
    else if es.any ud then .many (es.attach.map fun ⟨e, _⟩ => constSh e) else .exact
  | .agg es => if es.attach.any (fun ⟨e, _⟩ => !(constSh e).isExact || (constSh e).summary.bad.isSome)
      then .many (es.attach.map fun ⟨e, _⟩ => constSh e) else .exact
  | _ => .exact

@[inline] def shOf (regs : Array Shd) : Opnd → Shd
  | .reg i => regs.getD i .exact
  | .const v => constSh v

def isScalarVal : Val → Bool
  | .vec _ | .agg _ => false
  | _ => true

/-- `opSh`, with the scalar case computed by `scalarSh` (the case `scalarSh_refines_join` is
about). -/
def resSh (line : Nat) (args : Array Shd) (res : Val) (approx : Bool) : Shd :=
  -- exact operands (the usual case): the shared exact shadow, unless the result is poison-like
  if !approx && args.all (fun | .one x => x.isExact && x.bad.isNone | _ => false) &&
      (match res with | .vec _ | .agg _ | .poison _ | .undef _ => false | _ => true) then .exact
  else if isScalarVal res && args.all (fun | .one _ => true | _ => false) then
    .one (scalarSh line (args.map fun | .one x => x | _ => {}) res approx)
  else opSh line args res approx

def ptrOf? : Val → Option Ptr
  | .ptr _ p => some p
  | _ => none

/-! ## Memory shadows of loads and stores -/

/-- The scalar leaves of a type as a tree: offset, size and whether it is an integer. -/
inductive LTree where
  | leaf (off size : Nat) (int : Bool)
  | node (xs : Array LTree)
  /-- The `n` leaves `.leaf (off + i * stride) size int` of a vector or array of scalars (`n > 0`),
  without building them. -/
  | run (off n stride size : Nat) (int : Bool)
  deriving Inhabited

/-- The children of a node or run. -/
def LTree.elems : LTree → Array LTree
  | .leaf .. => #[]
  | .node xs => xs
  | .run o n st sz int => Array.ofFn (n := n) fun i => .leaf (o + i.val * st) sz int

/-- The tree with every offset moved by `d`. -/
def LTree.shift (d : Nat) : LTree → LTree
  | .leaf o n int => .leaf (o + d) n int
  | .node xs => .node (xs.attach.map fun ⟨x, _⟩ => LTree.shift d x)
  | .run o n st sz int => .run (o + d) n st sz int

/-- The bytes `[lo, hi)` the leaves of a tree cover when they tile them in order (each leaf
starts where the one before ends); none otherwise. -/
def LTree.span : LTree → Option (Nat × Nat)
  | .leaf o n _ => some (o, o + n)
  | .run o n st sz _ => if st == sz then some (o, o + n * sz) else none
  | .node xs =>
    if h : 0 < xs.size then
      xs.attach.foldl (fun acc ⟨x, _⟩ => match acc, x.span with
        | some (lo, hi), some (lo', hi') => if hi == lo' then some (lo, hi') else none
        | _, _ => none) (xs[0].span.map fun (lo, _) => (lo, lo))
    else none

/-- `n` elements of tree `x` `s` bytes apart from `o`: a run when they are scalars. -/
def LTree.rep (x : LTree) (n s o : Nat) : LTree :=
  match x with
  | .leaf 0 sz int => if n > 0 then .run o n s sz int else .node #[]
  | _ => .node (Array.ofFn (n := n) fun i => x.shift (o + i.val * s))

def ltree (L : Layout) : Nat → Ty → Nat → Option LTree
  | 0, _, _ => none
  | f + 1, t, o => match L.resolve t with
    | .int w => some (.leaf o ((w + 7) / 8) true)
    | .float k => some (.leaf o (k.bits / 8) false)
    | .ptr .. => some (.leaf o 8 false)
    | t@(.vec n e) => match L.resolve e with
      | .int 1 => some (.leaf o ((n + 7) / 8) true)
      | _ => do
        -- the elements: the first one's tree, moved (`ltree L f e o` is `(ltree L f e 0).shift o`)
        let s ← (L.stride t).toOption
        return (← ltree L f e 0).rep n s o
    | t@(.arr n e) => do
      let s ← (L.stride t).toOption
      return (← ltree L f e 0).rep n s o
    | .struct fs packed => do
      let offs ← (L.fieldOffsets fs packed).toOption
      let es ← (fs.zip offs).mapM fun (ft, fo) => ltree L f ft (o + fo)
      return .node es.toArray
    | _ => none

/-- `loadSh` of a leaf of `n` bytes at `off`, in the two cases a vector of thread memory mostly
has (a `simdgroup_matrix` fragment: exact elements and undef ones), as `MemSh.load` gives them:
every byte initialised and none poison-like or stale (the level of the bytes), or every byte
poison-like (the first byte's value); none otherwise. -/
def leafFast (ms : MemSh) (off n : Nat) : Option Shd :=
  if n == 0 then none else
  let acc := ms.scan off (off + n) 0xFF00
  let any := acc.toUInt8
  let all := (acc >>> 8).toUInt8
  if any &&& fBad == 0 && any &&& fStale != 0 then none else
  let lvl := (if any &&& fGen != 0 then Lvl.gen else .exact).join
    (if any &&& fApx != 0 then .apx else .exact)
  if any &&& fBad == 0 then
    if all &&& fInit != 0 then
      some (match lvl with
        | .exact => .exact
        | .apx => .one { lvl := .apx }
        | .gen => .one { lvl := .gen }
        | .both => .one { lvl := .both })
    else none
  else if all &&& fBad != 0 then
    match ms.bads.get? off with
    | some x => some (.one { lvl, bad := some (if x.part.isNone then x else { x with part := none }) })
    | none => none
  else none

/-- `loadSh`'s elements of a run of scalars, from element `i` on (`out`: those before; `prev`:
the last one, reused when the next is equal: the undef elements of a fragment share one). -/
def runLoad (ms : MemSh) (base o n st sz : Nat) (slow : Nat → Shd) (i : Nat) (prev : Shd)
    (out : Array Shd) : Array Shd :=
  if i < n then
    let off := o + i * st
    let x := match leafFast ms (base + off) sz with
      | some x => match x, prev with
        | .one a, .one b => if a.bad.isSome && a == b then prev else x
        | _, _ => x
      | none => slow off
    runLoad ms base o n st sz slow (i + 1) x (out.push x)
  else out
termination_by n - i

/-- The shadow of a load at `base` of allocation `id` (`_leaf_shadow`): an uninitialised or stale
value read here records the bytes it came from (`Bad.loc`). -/
def loadSh (ms : MemSh) (id base line : Nat) : LTree → Shd
  | .leaf o n int => leaf o n int
  | t@(.node xs) =>
    -- every byte initialised and exact (a vector of thread memory, usually): the exact shadow
    match t.span with
    | some (lo, hi) => if lo < hi && ms.exactIn (base + lo) (hi - lo) then .exact
      else .many (xs.attach.map fun ⟨x, _⟩ => match x with
        | .leaf o n int => elemAt o n int
        | _ => loadSh ms id base line x)
    | none => .many (xs.attach.map fun ⟨x, _⟩ => match x with
        | .leaf o n int => elemAt o n int
        | _ => loadSh ms id base line x)
  | t@(.run o n st sz int) =>
    match t.span with
    | some (lo, hi) => if lo < hi && ms.exactIn (base + lo) (hi - lo) then .exact
      else .many (runLoad ms base o n st sz (leaf · sz int) 0 .exact (Array.mkEmpty n))
    | none => .many (runLoad ms base o n st sz (leaf · sz int) 0 .exact (Array.mkEmpty n))
where
  leaf (o n : Nat) (int : Bool) : Shd :=
    let s := ms.load (base + o) n line int
    .one (if ms.anyIn (base + o) n fBad then s
      else { s with bad := s.bad.map fun b => { b with loc := some (id, base + o, n) } })
  /-- A scalar element: `leafFast`, else as a leaf. -/
  elemAt (o n : Nat) (int : Bool) : Shd := (leafFast ms (base + o) n).getD (leaf o n int)

/-- The leaves of a stored value's shadow with their offsets and sizes; a shadow kept for a
whole element covers each of its leaves (`Machine._flat_shadow`). -/
def leafShs (s : Shd) : LTree → Array (Sh × Nat × Nat)
  | .leaf o n _ => #[(s.summary, o, n)]
  | .node xs =>
    let rec go (i : Nat) (acc : Array (Sh × Nat × Nat)) : List LTree → Array (Sh × Nat × Nat)
      | [] => acc
      | x :: rest => go (i + 1) (acc ++ leafShs (s.get i) x) rest
    go 0 #[] xs.toList
  | .run o count stride n _ =>
    (Array.range count).map fun i => ((s.get i).summary, o + i * stride, n)

/-- `Machine._reportable_bad` for a store at `base` of `n` bytes to device or constant memory
(space `sp`, tensor extent `ext`): the leaf whose poison-like value is reported and whether the
destination's extent is unknown; `none` when stale bytes only land in allocator slack. A shadow
kept for the whole value is one part. -/
def reportable (ext : Option (Nat × Nat)) (sp : AddrSpace) (base : Int) (n : Nat) (s : Shd)
    (lt : LTree) : Option (Sh × Bool) := Id.run do
  let parts := match s with
    | .one x => #[(x, 0, n)]
    | .many _ => leafShs s lt
  let mut unknown : Option Sh := none
  for (x, o, k) in parts do
    let some b := x.bad | continue
    if b.kind != .stale then return some (x, false)
    match (if sp == 1 then ext else none) with
    | none => if unknown.isNone then unknown := some x
    | some (lo, hi) =>
      let a := base + o
      if !(a ≥ hi || a + k ≤ lo) then return some (x, false)
  return unknown.map (·, true)

/-- Store one scalar leaf shadow `s` at `[off, off + n)`.
When `s` carries a partial-init byte mask `part = some (u, t)` from an integer load of a
partly initialised object (such as Clang's type-punned `load i64` / `store i64` copy of a
padded struct), write each byte according to its own mask so initialised fields stay clean
while uninitialised padding bytes retain their `uninit` Bad. -/
def storeLeaf (ms : MemSh) (off n : Nat) (s : Sh) : MemSh :=
  match s.bad with
  | some b =>
    match b.kind, b.part with
    | .uninit, some (u, t) =>
      if n ≤ 8 then
        (List.range n).foldl (fun m i =>
          let mask : UInt64 := (0xFF : UInt64) <<< (8 * i).toUInt64
          if u &&& mask != 0 then
            m.store (off + i) 1 { lvl := s.lvl, bad := some { b with part := none } }
          else
            let lvl := if t &&& mask != 0 || b.taint then s.lvl else .exact
            m.store (off + i) 1 { lvl, bad := none }) ms
      else ms.store off n s
    | _, _ => ms.store off n s
  | none => ms.store off n s

/-- Scalar elements: a store for each run of equal shadows (`storeSh`). -/
def storeLeafRuns (base : Nat) (ms : MemSh) (xs : Array LTree) (ys : Array Shd) : MemSh :=
  let (ms, run) := (xs.zip ys).foldl (init := (ms, (none : Option (Nat × Nat × Sh))))
    fun (ms, run) (x, y) => match x with
      | .leaf o n _ =>
        let sh := y.summary
        match run with
        | some (a, k, r) =>
          if r == sh && r.bad.all (·.part.isNone) then (ms, some (a, k + n, r))
          else (storeLeaf ms (base + a) k r, some (o, n, sh))
        | none => (ms, some (o, n, sh))
      | _ => (ms, run)
  match run with
  | some (a, k, r) => storeLeaf ms (base + a) k r
  | none => ms

def storeSh (s : Shd) (base : Nat) (ms : MemSh) : LTree → MemSh
  | .leaf o n _ => storeLeaf ms (base + o) n s.summary
  | t@(.run _ _ _ _ _) =>
    -- one shadow for every leaf and the leaves tile their bytes: one store
    match s, t.span with
    | .one x, some (lo, hi) =>
      if x.bad.all (·.part.isNone) then storeLeaf ms (base + lo) (hi - lo) x
      else
        let xs := t.elems
        (xs.zipIdx).foldl (fun m (y, i) => match y with
          | .leaf o' n' _ => storeLeaf m (base + o') n' (s.get i).summary
          | _ => m) ms
    | .many ys, some _ =>
      let xs := t.elems
      if ys.size == xs.size && xs.all (· matches .leaf ..) then storeLeafRuns base ms xs ys
      else (xs.zipIdx).foldl (fun m (x, i) => match x with
        | .leaf o' n' _ => storeLeaf m (base + o') n' (s.get i).summary
        | _ => m) ms
    | _, _ =>
      let xs := t.elems
      (xs.zipIdx).foldl (fun m (x, i) => match x with
        | .leaf o' n' _ => storeLeaf m (base + o') n' (s.get i).summary
        | _ => m) ms
  | t@(.node xs) =>
    match s, t.span with
    | .one x, some (lo, hi) =>
      if x.bad.all (·.part.isNone) then storeLeaf ms (base + lo) (hi - lo) x
      else (xs.attach.zipIdx).foldl (fun m (⟨y, _⟩, i) => storeSh (s.get i) base m y) ms
    | .many ys, some _ =>
      if ys.size == xs.size && xs.all (· matches .leaf ..) then storeLeafRuns base ms xs ys
      else (xs.attach.zipIdx).foldl (fun m (⟨x, _⟩, i) => storeSh (s.get i) base m x) ms
    | _, _ => (xs.attach.zipIdx).foldl (fun m (⟨x, _⟩, i) => storeSh (s.get i) base m x) ms

/-! ## One monitored step -/

section
variable {σ : Type} (env : Env σ) (ops : Ops σ) (p : Prog) (mp : MProg)

/-- The roots a register or constant pointer operand may be based on (`FnCompiler.line_roots`):
`none` for unknown. -/
def opndRoots (mf : MFn) : Opnd → Option (Array Root)
  | .reg r => if r = 0 then none
      else if r - 1 < mf.nparams then some #[.param (r - 1)] else (mf.info.roots[r - 1]?).getD none
  | .const _ => none

/-- Taint what writes through roots `rs` may write (`Machine.taint_writes` without an exact
address): the allocations the roots point to, or everything; with the may-write fallback that is
(`TSh.mw`). -/
def taintRoots (regs : Array Val) (sh : Array Shd) (ms : MemShs) :
    Option (Array Root) → MemShs × UInt8
  | none => (taintEverything ms, 2)
  | some rs => Id.run do
    let mut ms := ms
    let mut l : UInt8 := 0
    for r in rs do
      let (v, s) := match r with
        | .param i => (regs.getD (i + 1) unset, sh.getD (i + 1) .exact)
        | .global g => ((env.global? g).getD unset, .exact)
      match ptrOf? v with
      | some q =>
        if s.isExact then
          let (ms', l') := taintWhole ms q.alloc
          ms := ms'
          l := max l l'
        else return (taintEverything ms, 2)
      | none => return (taintEverything ms, 2)
    return (ms, l)

/-- The exact target of a write `d` of a tainted region (`taint_writes`' `ex`): its pointer and
size, when the pointer and the registers it is computed from are exact. `scratch`: the registers
after running the descriptor's `chain` (`Machine._scratch_eval`). -/
def descExact (mf : MFn) (regs : Array Val) (sh : Array Shd)
    (scratch : Array Nat → Option (Array Val)) (d : Desc) : Option (Ptr × Nat) :=
  let clean (r : Nat) : Bool := (sh.getD (r + 1) .exact).clean
  match d.exactOK, d.bytes, d.ptr with
  | true, some n, some v =>
    let vs : Option (Val × Bool) := match v with
      | .local nm _ => (mf.info.regs.get? nm).bind fun r =>
        if d.chain.isEmpty then some (regs.getD (r + 1) unset, clean r)
        else (scratch d.chain).map fun rs => (rs.getD (r + 1) unset, d.leaves.all clean)
      | .global g _ => (env.global? g).map (·, true)
      | _ => none
    match vs with
    | some (pv, true) => (ptrOf? pv).map (·, n)
    | _ => none
  | _, _, _ => none

/-- Entry of a tainted region (`Machine.taint_region`): the may-write bytes of its writes.
`scratch`: the registers after running a descriptor's `chain` (`Machine._scratch_eval`). With
the may-write fallback (`TSh.mw`). -/
def taintDescs (mf : MFn) (regs : Array Val) (sh : Array Shd) (ms : MemShs) (ds : Array Desc)
    (scratch : Array Nat → Option (Array Val)) : MemShs × UInt8 := Id.run do
  let mut ms := ms
  let mut l : UInt8 := 0
  for d in ds do
    match descExact env mf regs sh scratch d with
    | some (q, n) =>
      -- an exact target: only those bytes (out-of-range parts are no write); a raw address
      -- may be any allocation's
      if q.alloc == 0 then
        let (ms', l') := taintRoots env regs sh ms d.roots
        ms := ms'
        l := max l l'
      else if 0 ≤ q.off then ms := taintRange ms q.alloc q.off.toNat n
      else if 0 < q.off + n then ms := taintRange ms q.alloc 0 (q.off + n).toNat
    | none =>
      match d.ptr with
      | none => return (taintEverything ms, 2)
      | some _ =>
        let (ms', l') := taintRoots env regs sh ms d.roots
        ms := ms'
        l := max l l'
  return (ms, l)

/-- The prefix of the `simdgroup_matrix` intrinsics, whose values the check does not compute. -/
def simdMatrix : String := "air.simdgroup_matrix_8x8_"

/-- The result shadow of `simdgroup_matrix` intrinsic `name` with first operand shadow `s`
(`intrinsics._simdgroup_matrix`): `init_filled` gives every element `s` (exact: exact),
`init_diag` gives `s`. A load of thread memory is not checked lane by lane here (the finder
stops there): its value is approximate; the shape operands (extent, stride, origin) do not reach
it (the extent is ignored), so an undef shape operand is no undef value: only the pointer's
shadow `s` goes in. -/
def matrixSh (line : Nat) (name : String) (s : Shd) (res : Val) : Shd :=
  if hasSub name "_init_filled" then
    match res with
    | .vec es => if s.clean then .exact
        else .many (Array.replicate es.size (.one s.summary))
    | _ => s
  else if hasSub name "_init_diag" then .one s.summary
  else resSh line #[s] res true

/-- `n` byte shadows of `src` at `o1` copied to `dst` at `o2` (`Machine.memcpy`; `src` is read
as it was before, so overlapping ranges of one allocation copy right). Extracts `dst.bads` first
so both `bads` and `d.st` update in place (RC=1). -/
def copyBytes (src : MemSh) (o1 : Nat) (dst : MemSh) (o2 n : Nat) : MemSh := Id.run do
  let mut bads := dst.bads
  let mut d := { dst with bads := {} }
  for i in [0:n] do
    let (a, b) := (o1 + i, o2 + i)
    let x := src.byte a
    bads := match src.bads.get? a with
      | some y => if x &&& fBad != 0 then bads.insert b y else bads.erase b
      | none => bads.erase b
    d := d.setRange b (b + 1) 0 x
  return { d with bads }

/-- Byte count stored through the output pointer of `frexp` (4 per lane). -/
def frexpStoreBytes : Val → Nat
  | .vec es => es.size * 4
  | _ => 4

/-- Byte count stored through the output pointer of `sincos` (`k.bits / 8` per lane). -/
def sincosStoreBytes : Val → Nat
  | .flt k _ => k.bits / 8
  | .vec es => match (es[0]? : Option Val) with
    | some (.flt k _) => es.size * (k.bits / 8)
    | _ => es.size * 4
  | _ => 4

/-- True if float bits `b` of format `k` are infinity, NaN, or subnormal. -/
def frexpNonNormalBits (k : FKind) (b : UInt64) : Bool :=
  let (e, mant, top) : UInt64 × UInt64 × UInt64 := match k with
    | .half => ((b >>> 10) &&& 0x1F, b &&& 0x3FF, 0x1F)
    | .bfloat => ((b >>> 7) &&& 0xFF, b &&& 0x7F, 0xFF)
    | .float => ((b >>> 23) &&& 0xFF, b &&& 0x7FFFFF, 0xFF)
    | .double => ((b >>> 52) &&& 0x7FF, b &&& 0xFFFFFFFFFFFFF, 0x7FF)
  e == top || (e == 0 && mant != 0)

/-- True if any float lane of `v` is infinity, NaN, or subnormal (where `frexp` is approximate). -/
def frexpNonNormal : Val → Bool
  | .flt k b => frexpNonNormalBits k b
  | .vec es => es.any fun
    | .flt k b => frexpNonNormalBits k b
    | _ => true
  | _ => true

/-- Byte shadows after a call that writes memory through its operands (`Machine.memset`,
`Machine.memcpy`, `air.frexp`'s exponent, `air.sincos`'s cosine; a `simdgroup_matrix` store, whose values are not
computed, makes its pointer's allocations unknown): the destination bytes get the value's shadow or the
source bytes' shadows, tainted under a tainted path; a destination or length that is not exact
taints what the destination may be based on. Other calls write no memory (`Concrete.call`). -/
def callWrites (mf : MFn) (regs : Array Val) (sh : Array Shd) (pa : Path) (name : String)
    (args : Array Opnd) (ms : MemShs) : MemShs × UInt8 :=
  let arg (i : Nat) : Opnd := args.getD i (.const unset)
  let sa (i : Nat) : Sh := (shOf sh (arg i)).summary
  let exact (i : Nat) : Bool := (sa i).isExact && (sa i).bad.isNone
  let len (i : Nat) : Option Nat := match fetch regs (arg i) with
    | .int _ v => some v.toNat
    | _ => none
  let cell (i : Nat) : Option (Ptr × MemSh × AddrSpace) := do
    let q ← ptrOf? (fetch regs (arg i))
    let (c, sp) ← ms.get? q.alloc
    if q.off < 0 then none else some (q, c, sp)
  -- the destination (operand 0, or 1 for frexp) gets `f`, unless its address is not exact
  let write (d : Nat) (exactOps : Bool) (f : Ptr → MemSh → MemSh) : MemShs × UInt8 :=
    if !(exact d && exactOps) then taintRoots env regs sh ms (opndRoots mf (arg d))
    else match cell d with
      | some (q, _, _) => (ms.modify q.alloc fun (c, sp) => (f q c, sp), 0)
      | none => (taintEverything ms, 2)
  if name.startsWith "llvm.memset" then
    match len 2 with
    | some n => write 0 (exact 2) fun q c =>
        let v := sa 1
        let c := c.store q.off.toNat n (if v.bad.isSome then { lvl := .both } else v)
        if pa.high then c.taint q.off.toNat n else c
    | none => (taintEverything ms, 2)
  else if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
    match len 2, cell 1 with
    | some n, some (q1, src, _) => write 0 (exact 1 && exact 2) fun q c =>
        let c := copyBytes src q1.off.toNat c q.off.toNat n
        if pa.high then c.taint q.off.toNat n else c
    | _, _ => (taintEverything ms, 2)
  else if name.startsWith simdMatrix && hasSub name "_store" then
    -- not computed: what the pointer may be based on becomes unknown
    taintRoots env regs sh ms (opndRoots mf (arg 1))
  else if isFrexp name then
    let v0 := fetch regs (arg 0)
    let n := frexpStoreBytes v0
    let s := if frexpNonNormal v0 then (sa 0).approx else sa 0
    write 1 true fun q c =>
      let c := c.store q.off.toNat n s
      if pa.high then c.taint q.off.toNat n else c
  else if isSincos name then
    -- cos(x), approximate (`intrinsics._sincos`)
    let n := sincosStoreBytes (fetch regs (arg 0))
    write 1 true fun q c =>
      let c := c.store q.off.toNat n (sa 0).approx
      if pa.high then c.taint q.off.toNat n else c
  else (ms, 0)

/-- Is `q` inside its allocation, or one past its end (`gep` in `compile.py`)? `none`: the
allocation is unknown. A raw GPU address (`Machine.gep_oob`) never left its allocation: unknown,
or inside when in an MTLBuffer not made resident (the address stays exact). -/
def inside (m : σ) (q : Ptr) : Option Bool :=
  if q.alloc = 0 then
    if (2 ^ 32 : Int) ≤ q.off ∧ q.off < 2 ^ 48 then (if env.nonres q.off then some true else none)
    else some false
  else (env.alloc? m q.alloc).map fun (size, _) => decide (0 ≤ q.off ∧ q.off ≤ size)

def isZeroF : Val → Bool
  | .flt k b => b &&& (mask k.bits >>> 1) == 0
  | _ => false

/-- `llvm.fma`, `llvm.fmuladd`, `air.fma` and their fast forms (`intrinsics._fma`). -/
def isFma (name : String) : Bool :=
  match name.splitOn "." with
  | _ :: b :: _ => b == "fma" || b == "fmuladd" || b == "fast_fma" || b == "precise_fma"
  | _ => false

/-- The shadow of `a * b + c`, lane by lane: the product's is `mulSh` (garbage times an exact
zero is tainted), joined with the addend's (`intrinsics._fma`). -/
def fmaSh (sa sb sc : Shd) (a b : Val) : Shd :=
  let lane (i : Nat) (x y : Val) : Shd :=
    .one ((mulSh ((sa.get i).summary) ((sb.get i).summary) (isZeroF x) (isZeroF y)).join
      (sc.get i).summary)
  match a, b with
  | .vec xs, .vec ys => .many ((xs.zip ys).zipIdx.map fun ((x, y), i) => lane i x y)
  | _, _ => match sa, sb, sc with
    | .one x, .one y, .one z => .one ((mulSh x y (isZeroF a) (isZeroF b)).join z)
    | _, _, _ => lane 0 a b

/-- The phi moves of an edge, read in parallel, written under path `pa`. -/
def moveSh (pa : Path) (regs : Array Shd) (moves : List (Nat × Opnd)) : Array Shd :=
  let vs := moves.map fun (d, s) => (d, writeSh pa (shOf regs s))
  vs.foldl (fun r (d, s) => r.setIfInBounds d s) regs

/-- The edge a branch took: the one whose target is the new pc. -/
def takenEdge (es : List Edge) (pc : Nat) : Option Edge := es.find? (·.pc == pc)

/-- Findings of a load or store through an address with shadow `a` that did not fault: a
poison-like address is reported as its use, a `gep-oob` one that came back in bounds as
`gep-roundtrip`; `true` when the access is tainted by the address. -/
def addrUse (write : Bool) (line : Nat) (pa : Path) (a : Sh) (out : Array Finding) :
    Array Finding × Bool :=
  match a.bad with
  | some b =>
    if b.kind == Kind.gepOob then
      (out.push (Finding.suspect (if write then "oob-write" else "oob-read") line), true)
    else
      ((match Finding.use? line pa a .address with
        | some f => out.push f
        | none => out), true)
  | none => (out, !a.isExact)

/-- A store through an address with shadow `a` outside a tainted region taints what the pointer
may be based on (`taint_line_writes`). -/
def addrTaint (mf : MFn) (regs : Array Val) (sh : Array Shd) (pa : Path) (ptr : Opnd) (a : Sh)
    (ms : MemShs) : MemShs × UInt8 :=
  let gepOk := match a.bad with
    | some b => b.kind == Kind.gepOob && !b.taint
    | none => false
  if pa.high || (a.isExact && a.bad.isNone) || (gepOk && a.isExact) then (ms, 0)
  else taintRoots env regs sh ms (opndRoots mf ptr)

/-- The finding of a fault at the instruction `op` with shadows `sh` before it. -/
def faultFinding (pa : Path) (sh : Array Shd) (op : POp) (f : Fault) (line : Nat) :
    Array Finding :=
  let use (o : Opnd) (u : Use) : Array Finding :=
    match Finding.use? line pa (shOf sh o).summary u with
    | some x => #[x]
    | none => #[Finding.suspect "undef-use" line]
  match op, f with
  | .load _ a _, .poisonUse _ => use a .address
  | .store _ _ a _, .poisonUse _ => use a .address
  | .load _ a _, .oob .. | .load _ a _, .nullDeref _ | .load _ a _, .dead .. =>
    access "oob-read" a
  | .store _ _ a _, .oob .. | .store _ _ a _, .nullDeref _ | .store _ _ a _, .dead ..
  | .store _ _ a _, .constWrite .. =>
    access "oob-write" a
  | .ibin _ _ _ _ b, .poisonUse _ => use b .divisor
  | .ibin _ _ _ _ b, .divByZero =>
    let d := (shOf sh b).summary
    if d.bad.isSome then use b .divisor else #[Finding.div line pa d]
  | .ibin _ _ _ a b, .divOverflow =>
    #[Finding.divOverflow line pa (shOf sh a).summary (shOf sh b).summary]
  | .condbr c .., .poisonUse _ => use c (.branch true)
  | .switch c .., .poisonUse _ => use c (.branch true)
  | .fault _, .unreachable => #[Finding.unreachable line pa]
  | .ext name _ args, .nullDeref false =>
    if name == "airlean.function_table_entry_not_set" then
      #[Finding.access "oob-read" line pa {}]
    else if name == "airlean.indirect_call" then
      access "oob-read" (args.getD 0 (.const unset))
    else #[Finding.suspect "fault" line]
  | .ext _ _ _, .poisonUse "overlapping llvm.memcpy" => #[]
  | _, .unsupported _ | _, .budget => #[]
  | _, _ => #[Finding.suspect "fault" line]
where
  access (kind : String) (a : Opnd) : Array Finding :=
    let s := (shOf sh a).summary
    let pre := match s.bad with
      | some b => if b.kind == Kind.gepOob then #[] else
          match Finding.use? line pa s .address with
          | some x => #[x]
          | none => #[]
      | none => #[]
    pre.push (Finding.access kind line pa s)

/-- `compile._addr_exact`: comparing addresses `p` and `q` (`eq`: for equality only) in memory
`m` gives the GPU's answer whatever the GPU addresses of the allocations: both in one
allocation, both raw values, a small raw value (null) against a pointer into a buffer, or, for
equality, pointers inside two allocations of different MTLBuffers. -/
def addrExact (m : σ) (p q : Ptr) (eq : Bool) : Bool :=
  let (p, q) := if p.alloc > q.alloc then (q, p) else (p, q)
  if q.alloc < firstId || p.alloc == q.alloc then true else
  if eq && q.alloc ≥ Eval.unlinkedFnAlloc && p.alloc == 0 && p.off == 0 then true else
  match env.alloc? m q.alloc, env.store? q.alloc with
  | some (bsize, bsp), some (bkind, bstore) =>
    if p.alloc < firstId then
      p.off < 2 ^ 32 && ["buffer", "bytes", "global"].contains bkind && (bsp == 1 || bsp == 2) &&
        0 ≤ q.off && q.off ≤ bsize
    else eq && match env.alloc? m p.alloc, env.store? p.alloc with
      | some (asize, _), some (_, some astore) =>
        bstore.any (· != astore) && 0 ≤ p.off && p.off < asize && 0 ≤ q.off && q.off < bsize
      | _, _ => false
  | _, _ => false

/-- The shadow of level `l` without a poison-like value, shared. -/
def lvlSh : Lvl → Shd
  | .exact => .exact
  | .apx => .one { lvl := .apx }
  | .gen => .one { lvl := .gen }
  | .both => .one { lvl := .both }

/-- Level codes: `Lvl.join` is their bitwise or (`lvlCode_join`); 4 and above: no level. -/
@[inline] def lvlCode : Lvl → UInt8
  | .exact => 0 | .apx => 1 | .gen => 2 | .both => 3

@[inline] def codeLvl (c : UInt8) : Lvl :=
  if c == 0 then .exact else if c == 1 then .apx else if c == 2 then .gen else .both

theorem lvlCode_join (a b : Lvl) : lvlCode (a.join b) = lvlCode a ||| lvlCode b := by
  cases a <;> cases b <;> decide

theorem codeLvl_lvlCode (a : Lvl) : codeLvl (lvlCode a) = a := by
  cases a <;> decide

/-- The level code of an operand's shadow without a poison-like value (4: none). -/
@[inline] def opndCode (regs : Array Shd) (x : Opnd) : UInt8 :=
  match x with
  | .reg i => match regs[i]? with
    | some (.one s) => if s.bad.isNone then lvlCode s.lvl else 4
    | some (.many _) => 4
    | none => 0
  | .const v => match v with
    | .undef _ | .poison _ => 4
    | .vec _ | .agg _ => match constSh v with
      | .one s => if s.bad.isNone then lvlCode s.lvl else 4
      | .many _ => 4
    | _ => 0

/-- Not a `ptrtoint` result (`MFn.ptrSrc`). -/
@[inline] def notPtr (mf : MFn) (x : Opnd) : Bool := match x with
  | .reg r => mf.ptrSrc.isEmpty || !mf.ptrSrc.contains r
  | .const _ => true

/-- `mstep`'s fast case: an instruction whose result shadow is the join of its operands' levels
(and `apx` if approximate) when no operand holds a poison-like value, the path is not tainted and
no address is involved; that join's code (`lvlCode`; 4 and above: not the fast case). The other
operand of a `select` is not read. -/
def fastLvl (mf : MFn) (regs : Array Val) (ts : TSh) (op : POp) : UInt8 :=
  if ts.path.high then 4 else
  let sh := ts.regs
  match op with
  | .ibin bop _ _ a b =>
    match bop with
    | .and | .sub => if notPtr mf a && notPtr mf b then opndCode sh a ||| opndCode sh b else 4
    | _ => opndCode sh a ||| opndCode sh b
  | .fbin _ _ _ a b | .fcmp _ _ _ a b => opndCode sh a ||| opndCode sh b
  | .icmp _ _ a b =>
    -- addresses compared: `_addr_exact`
    let int (x : Opnd) := notPtr mf x && match fetch regs x with
      | .ptr .. | .vec _ => false
      | _ => true
    if int a && int b then opndCode sh a ||| opndCode sh b else 4
  | .fneg _ _ a => opndCode sh a
  | .cast op _ _ _ a _ => match op with
    | .ptrtoint => 4
    | _ => opndCode sh a
  | .gep _ _ base idx _ => idx.foldl (fun c x => c ||| opndCode sh x) (opndCode sh base)
  | .select c _ _ _ => opndCode sh c
  | _ => 4

/-- A step's outcome with the thread's shadows, the byte shadows and the findings: one record
(not nested pairs), one allocation per step. -/
structure MRes (σ : Type) where
  o : Out σ Unit
  ts : TSh
  ms : MemShs
  out : Array Finding

/-- `mstep` for an instruction `fastLvl` gives level `l` for: its arm's result shadow without
the general machinery (`resSh`'s and `selectSh`'s cases without poison-like values). -/
def mfast (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) (ins : PI)
    (l : Lvl) : MRes σ :=
  let approx := (env.approxAt t.fn t.pc t.regs).getD (ins.note &&& noteApprox != 0)
  let o := step ops p (fun _ _ _ _ => ()) t m ()
  match o with
  | .stop (.fault f fl) .. => ⟨o, ts, ms, out ++ faultFinding ts.path ts.regs ins.op f fl⟩
  | .stop .. => ⟨o, ts, ms, out⟩
  | .next t' m' _ =>
    let res := t'.regs.getD ins.dst unset
    let regs := t'.regs
    let sh := ts.regs
    let ts := { ts with regs := #[] }
    let s : Shd := match ins.op with
      | .fbin .fmul _ _ _ _ => lvlSh (if approx then l.join .apx else l)
      | .ibin .. | .fbin .. | .fcmp .. | .icmp .. | .fneg .. | .cast .. =>
        -- a result with a poison or undef element its operands did not have is marked
        if fresh res then markNew ins.line (lvlSh (if approx then l.join .apx else l)) res
        else lvlSh (if approx then l.join .apx else l)
      | .gep _ fl base idx _ =>
        let s := if fresh res then markNew ins.line (lvlSh (if approx then l.join .apx else l)) res
          else lvlSh (if approx then l.join .apx else l)
        match res, fetch regs base with
        | .ptr _ q, .ptr _ q0 =>
          let moved := q.off != q0.off || idx.any (fun | .reg _ => true | _ => false)
          if fl.contains "inbounds" && moved && s.summary.bad.isNone then
            match inside env m' q with
            | some true => s
            | some false =>
              .one { lvl := s.summary.lvl,
                     bad := some ({ kind := .gepOob, line := ins.line, taint := !s.isExact } : Bad) }
            | none => s.raise
          else s
        | _, _ => s
      | .select c a b _ => match fetch regs c, shOf sh (match fetch regs c with
          | .int _ x => if x != 0 then a else b
          | _ => a) with
        | .int _ _, .one x => .one (x.join { lvl := l })
        | _, _ => selectSh (shOf sh c) (shOf sh a) (shOf sh b) (fetch regs c)
      | _ => resSh ins.line #[] res approx
    ⟨o, { ts with regs := sh.setIfInBounds ins.dst (writeSh ts.path s) }, ms, out⟩
where
  fresh (v : Val) : Bool := match v with
    | .poison _ | .undef _ => true
    | .vec es | .agg es => es.any fun | .poison _ | .undef _ => true | _ => false
    | _ => false

/-- What `mpre` gives: the thread, `ms` with what a tainted region entered may write and the
may-write level of that, and what `mstep` reads of the thread before the step. One record (not
nested pairs): one allocation per step. -/
structure Pre where
  t : Thread
  ms : MemShs
  pc : Nat
  depth : Nat
  dst : Nat
  /-- At a branch: the condition's shadow, the path after it, whether that enters a tainted
  region. -/
  cs : Sh
  pa' : Path
  approx : Bool
  enter : Bool
  mw : UInt8

/-- The registers of thread `t` after running a tainted region's pure instructions `chain` ahead
on a copy (`Machine._scratch_eval`); none where one stops, or where an inbounds GEP leaves its
allocation (`c_getelementptr` gives a poison-like shadow there: the target is not exact,
`taint_writes`). -/
def scratchRegs (mf : MFn) (t : Thread) (m : σ) (chain : Array Nat) : Option (Array Val) := Id.run do
  let mut u := t
  for r in chain do
    let some pc := mf.defPc.get? (r + 1) | return none
    match step ops p (fun _ _ _ _ => ()) { u with pc } m () with
    | .next u' .. =>
      let ins := (p.fns.getD u.fn default).code.getD pc default
      if let .gep _ fl base idx _ := ins.op then
        if fl.contains "inbounds" then
          match u'.regs.getD ins.dst unset, fetch u.regs base with
          | .ptr _ q, .ptr _ q0 =>
            let moved := q.off != q0.off || idx.any (fun | .reg _ => true | _ => false)
            if moved && inside env m q != some true then return none
          | _, _ => pure ()
      u := u'
    | .stop .. => return none
  return some u.regs

/-- What `mstep` reads of thread `t` before the step: whether the instruction approximates,
the pc, depth and return register, and at a branch the condition's shadow, the path after it,
whether that enters a tainted region, and `ms` with what the region may write. Apart (and not
inlined) so that nothing reads `t` after the step, which then updates the registers in place:
after it, an operand is read from the new registers (the same, the IR being SSA). -/
@[noinline] def mpre (mf : MFn) (t : Thread) (m : σ) (ins : PI) (ts : TSh) (ms : MemShs) : Pre :=
  let approx := (env.approxAt t.fn t.pc t.regs).getD (ins.note &&& noteApprox != 0)
  let c? := match ins.op with
    | .condbr c .. | .switch c .. => some c
    | _ => none
  match c? with
  | some c =>
    let bb := mf.blockOf.getD t.pc 0
    let cs := (shOf ts.regs c).summary
    let (pa', enter) := ts.path.branch mf.info t.depth bb cs
    let (ms, mw) := if enter
      then taintDescs env mf t.regs ts.regs ms (mf.rwrites.getD bb #[]) (scratchRegs env ops p mf t m)
      else (ms, 0)
    { t, ms, pc := t.pc, depth := t.depth, dst := t.dst, cs, pa', approx, enter, mw }
  | none => { t, ms, pc := t.pc, depth := t.depth, dst := t.dst, cs := {}, pa' := ts.path, approx,
              enter := false, mw := 0 }

/-- `mstep` past its fast case: `ctl` for a branch or a return (`mpre` reads the thread first);
otherwise the instruction's approximation is read after the step, from the new registers (its
operands are the same, the IR being SSA; its pc is the one before the new pc). -/
@[inline] def mslow (ctl : Bool) (mf : MFn) (t : Thread) (m : σ) (ts : TSh) (ms : MemShs)
    (out : Array Finding) (ins : PI) : MRes σ :=
  let ⟨t, ms, pc, depth, dst, cs, pa', approx0, enter, mw⟩ := match ctl with
    | true => mpre env ops p mf t m ins ts ms
    | false => ({ t, ms, pc := 0, depth := 0, dst := 0, cs := {}, pa' := ts.path,
                  approx := false, enter := false, mw := 0 } : Pre)
  let ts := ts.raiseMw mw
  let o := step ops p (fun _ _ _ _ => ()) t m ()
  -- the registers after the step: an operand's value (SSA), or the frame's before a fault
  let regs := match o with
    | .next t' .. | .stop _ t' .. => t'.regs
  let pa := ts.path
  let sh := ts.regs
  let line := ins.line
  let setD (ts : TSh) (s : Shd) : TSh := { ts with regs := ts.regs.setIfInBounds ins.dst (writeSh ts.path s) }
  let res (t' : Thread) : Val := t'.regs.getD ins.dst unset
  -- (the registers are taken out of `ts` first, to be updated in place)
  let jump (t' : Thread) (e? : Option Edge) (ts : TSh) : TSh :=
    let (regs, path) := (ts.regs, ts.path)
    let ts := { ts with regs := #[] }
    let regs := match e? with
      | some e => moveSh path regs e.moves
      | none => regs
    { ts with regs, path := path.arrive depth (mf.blockOf.getD t'.pc 0) }
  let branch (t' : Thread) (es : List Edge) : MRes σ :=
    let bb := mf.blockOf.getD pc 0
    let out := match cs.bad with
      | some _ => match Finding.use? line pa cs (.branch (mf.devStores.getD bb true)) with
        | some f => out.push f
        | none => out
      | none => out
    let regs := ts.regs
    let ts := { ts with regs := #[] }
    let regs := if enter then (mf.rregs.getD bb #[]).foldl (fun r x => r.modify x Shd.raise) regs
      else regs
    ⟨o, jump t' (takenEdge es t'.pc) { ts with regs, path := pa' }, ms, out⟩
  match o with
  | .stop (.fault f fl) _ _ _ =>
    let (ms, mw) := match ins.op with
      | .store _ _ a _ => addrTaint env mf regs sh pa a (shOf sh a).summary ms
      | _ => (ms, 0)
    ⟨o, ts.raiseMw mw, ms, out ++ faultFinding pa sh ins.op f fl⟩
  | .stop _ _ _ _ => ⟨o, ts, ms, out⟩
  | .next t' m' _ =>
    let approx := match ctl with
      | true => approx0
      | false => (env.approxAt t'.fn (t'.pc - 1) t'.regs).getD (ins.note &&& noteApprox != 0)
    match ins.op with
    | .ibin op _ _ a b =>
      let sb := (shOf sh b).summary
      if isDiv op && sb.bad.isSome then
        let out := match Finding.use? line pa sb .divisor with
          | some f => out.push f
          | none => out
        ⟨o, setD ts (.one { lvl := .both }), ms, out⟩
      else
      let s := resSh line #[shOf sh a, shOf sh b] (res t') approx
      -- address bits the GPU shares with the interpreter's layout (`FnCompiler._addr_bits`): the
      -- low bits of a pointer into a buffer, the distance of two pointers into one allocation;
      -- they have the pointers' shadows instead of the `ptrtoint` taint
      let src (x : Opnd) : Option Nat := match x with
        | .reg r => (mf.ptrSrc.get? r).map (·.1)
        | .const _ => none
      let ptrAt (r : Nat) : Option Ptr := ptrOf? (fetch regs (.reg r))
      let s := if s.summary.bad.isSome || !isScalarVal (res t') then s else
        match op, src a, src b, b with
        | .and, some pa, _, .const (.int _ y) =>
          match ptrAt pa with
          | some q => if y < 16 && q.alloc ≥ firstId &&
              (env.store? q.alloc).any (·.1 == "buffer") &&
              (env.abase? q.alloc).any (· % 16 == 0) then shOf sh (.reg pa) else s
          | none => s
        | .sub, some pa, some pb, _ =>
          match ptrAt pa, ptrAt pb with
          | some p, some q => if p.alloc == q.alloc && p.alloc ≥ firstId
              then (shOf sh (.reg pa)).join (shOf sh (.reg pb)) else s
          | _, _ => s
        | _, _, _, _ => s
      ⟨o, setD ts s, ms, out⟩
    | .fbin op _ _ a b =>
      let (x, y) := (fetch regs a, fetch regs b)
      let s := match op, shOf sh a, shOf sh b with
        | .fmul, sa, sb =>
          -- the product's shadow, then the approximation (`approx_when` wraps `mul_shadow`),
          -- lane by lane on vectors (mirroring `fmaSh`)
          let one (u v : Val) (su sv : Sh) : Shd :=
            let m := mulSh su sv (isZeroF u) (isZeroF v)
            .one (if approx then m.approx else m)
          match x, y with
          | .vec xs, .vec ys =>
            .many ((xs.zip ys).zipIdx.map fun ((u, v), i) =>
              one u v (sa.get i).summary (sb.get i).summary)
          | _, _ => match sa, sb with
            | .one su, .one sv => one x y su sv
            | _, _ => one x y (sa.get 0).summary (sb.get 0).summary
        | _, sa, sb => resSh line #[sa, sb] (res t') approx
      ⟨o, setD ts s, ms, out⟩
    | .icmp pr _ a b =>
      -- the pointers compared (`FnCompiler._addr_operands`): pointer operands, or full-width
      -- `ptrtoint`s and integer constants; their shadows, tainted unless the comparison gives the
      -- GPU's answer (`_addr_exact`)
      let side (x : Opnd) : Option Opnd := match x with
        | .reg r => (mf.ptrSrc.get? r).bind fun (q, w) => if w ≥ 64 then some (.reg q) else none
        | .const (.int ..) => some x
        | .const _ => none
      let ops? : Option (Opnd × Opnd) := match fetch regs a, fetch regs b with
        | .ptr .., .ptr .. => some (a, b)
        | .vec _, _ | _, .vec _ => none
        | _, _ => match side a, side b with
          | some pa, some pb => if a matches .reg _ || b matches .reg _ then some (pa, pb) else none
          | _, _ => none
      let addr (v : Val) : Option Ptr := match v with
        | .ptr _ q => some q
        | .int _ x => some ⟨0, x.toNat⟩
        | _ => none
      let s := match ops? with
        | some (pa, pb) =>
          let s := resSh line #[shOf sh pa, shOf sh pb] (res t') approx
          match addr (fetch regs pa), addr (fetch regs pb) with
          | some x, some y =>
            if addrExact env m' x y (pr == .eq || pr == .ne) then s else s.join (.one { lvl := .gen })
          | _, _ => s.join (.one { lvl := .gen })
        | none =>
          -- pointer vectors: the interpreter's addresses, tainted (`c_icmp`)
          let s := resSh line #[shOf sh a, shOf sh b] (res t') approx
          match fetch regs a with
          | .vec es => if es.any (· matches .ptr ..) then s.join (.one { lvl := .gen }) else s
          | _ => s
      ⟨o, setD ts s, ms, out⟩
    | .fcmp _ _ _ a b => ⟨o, setD ts (resSh line #[shOf sh a, shOf sh b] (res t') approx), ms, out⟩
    | .fneg _ _ a => ⟨o, setD ts (resSh line #[shOf sh a] (res t') approx), ms, out⟩
    | .freeze a => ⟨o, setD ts (freezeSh (shOf sh a)), ms, out⟩
    | .select c a b _ =>
      ⟨o, setD ts (selectSh (shOf sh c) (shOf sh a) (shOf sh b) (fetch regs c)), ms, out⟩
    | .cast op _ _ _ a _ =>
      let s := resSh line #[shOf sh a] (res t') approx
      -- the interpreter's addresses are not the GPU's (a raw value is)
      let hasAllocPtr : Val → Bool
        | .ptr _ q => q.alloc ≥ firstId
        | .vec es => es.any fun | .ptr _ q => q.alloc ≥ firstId | _ => false
        | _ => false
      let s := if op == .ptrtoint && hasAllocPtr (fetch regs a)
        then s.join (.one { lvl := .gen }) else s
      ⟨o, setD ts s, ms, out⟩
    | .gep _ fl base idx _ =>
      let s := resSh line (#[shOf sh base] ++ idx.map (shOf sh)) (res t') approx
      let s := match res t', fetch regs base with
        | .ptr _ q, .ptr _ q0 =>
          let moved := q.off != q0.off || idx.any (fun | .reg _ => true | _ => false)
          if fl.contains "inbounds" && moved && s.summary.bad.isNone then
            match inside env m' q with
            | some true => s
            | some false =>
              .one { lvl := s.summary.lvl,
                     bad := some ({ kind := .gepOob, line, taint := !s.isExact || pa.high } : Bad) }
            | none => s.raise
          else s
        | _, _ => s
      ⟨o, setD ts s, ms, out⟩
    | .load ty a _ =>
      let as := (shOf sh a).summary
      let (out, taint) := addrUse false line pa as out
      let s : Shd := match ptrOf? (fetch regs a), ltree env.layout 64 ty 0 with
        | some q, some lt => match ms.get? q.alloc with
          | some (cell, _) => loadSh cell q.alloc q.off.toNat line lt
          | none => .one { lvl := .both }
        | _, _ => .one { lvl := .both }
      let s := if taint then s.raise else s
      ⟨o, setD ts s, ms, out⟩
    | .store ty v a _ =>
      let as := (shOf sh a).summary
      let (ms, mw) := addrTaint env mf regs sh pa a as ms
      let ts := ts.raiseMw mw
      let (out, taint) := addrUse true line pa as out
      let sv := shOf sh v
      let sv := if taint || pa.high then sv.raise else sv
      match ptrOf? (fetch regs a), ltree env.layout 64 ty 0 with
      | some q, some lt => match ms.get? q.alloc with
        | some (_, sp) =>
          let size := match env.layout.info ty with | .ok i => i.size | .error _ => 0
          let rep := if (sp == 1 || sp == 2) && sv.summary.bad.isSome then
              reportable (env.extent? q.alloc) sp q.off size sv lt else none
          let (out, sv) := match rep with
            | some (s, unknown) =>
              -- an unknown extent: the value may land in allocator slack only
              let f := (Finding.use? line pa s .store).map fun f => if unknown then f.weaken else f
              ((match f with | some f => out.push f | none => out), Shd.one { lvl := .both })
            | none => (out, sv)
          ⟨o, ts, ms.modify q.alloc (fun (cell, sp) => (storeSh sv q.off.toNat cell lt, sp)), out⟩
        | none => ⟨o, ts, ms, out⟩
      | _, _ => ⟨o, ts, taintEverything ms, out⟩
    | .alloca .. =>
      let ms := match res t' with
        | .ptr _ q => match env.alloc? m' q.alloc with
          | some (size, sp) => ms.insert q.alloc (MemSh.new size false false, sp)
          | none => ms
        | _ => ms
      ⟨o, setD ts .exact, ms, out⟩
    | .call _ args =>
      let callee := p.fns.getD t'.fn default
      let regs := (List.range args.size).foldl
        (fun r i => r.setIfInBounds (i + 1) (shOf sh args[i]!))
        (Array.replicate callee.nregs Shd.exact)
      ⟨o, { ts with regs, stack := sh :: ts.stack }, ms, out⟩
    | .ext name _ args =>
      if name == "airlean.indirect_call" then
        let callee := p.fns.getD t'.fn default
        let fpSh := (shOf sh (args.getD 0 (.const unset))).summary
        let callArgs := args.extract 1 args.size
        let taintedPtr := !fpSh.isExact || fpSh.bad.isSome
        let (pa', ms, mw) : Path × MemShs × UInt8 :=
          if taintedPtr then
            let pa' := if pa.high then pa else { pc := some (t'.depth, none) }
            (pa', taintEverything ms, 2)
          else (pa, ms, 0)
        let regs := (List.range callArgs.size).foldl
          (fun r i =>
            let s := shOf sh callArgs[i]!
            r.setIfInBounds (i + 1) (if taintedPtr then s.raise else s))
          (Array.replicate callee.nregs Shd.exact)
        ⟨o, ({ ts with regs, stack := sh :: ts.stack, path := pa' }).raiseMw mw, ms, out⟩
      else
      let (ms, mw) := callWrites env mf regs sh pa name args ms
      let ts := ts.raiseMw mw
      if ins.dst == 0 then ⟨o, ts, ms, out⟩
      else if isFma name && args.size == 3 then
        let s := fmaSh (shOf sh args[0]!) (shOf sh args[1]!) (shOf sh args[2]!)
          (fetch regs args[0]!) (fetch regs args[1]!)
        ⟨o, setD ts (if approx then s.approx else s), ms, out⟩
      else if name.startsWith simdMatrix then
        ⟨o, setD ts (matrixSh line name ((args[0]?.map (shOf sh)).getD .exact) (res t')), ms, out⟩
      else ⟨o, setD ts (resSh line (args.map (shOf sh)) (res t') approx), ms, out⟩
    | .br e => ⟨o, jump t' (some e) ts, ms, out⟩
    | .condbr _ te fe => branch t' [te, fe]
    | .switch _ d cs => branch t' (d :: cs.toList.map (·.2))
    | .ret v =>
      -- return to the caller: the value is raised when the path was tainted in this frame
      let s := (v.map (shOf sh)).getD .exact
      let s := if pa.high then s.raise else s
      let pa' := pa.ret depth
      match ts.stack with
      | caller :: rest =>
        let caller := if dst == 0 then caller else caller.setIfInBounds dst (writeSh pa' s)
        ⟨o, { regs := caller, stack := rest, path := pa' }, ms, out⟩
      | [] => ⟨o, { ts with path := pa' }, ms, out⟩
    | .extractelement v i _ =>
      let n := match fetch regs v with | .vec es => es.size | _ => 0
      ⟨o, setD ts (extractElementSh line (shOf sh v) (shOf sh i) n (fetch regs i)), ms, out⟩
    | .insertelement v e i _ =>
      let n := match fetch regs v with | .vec es => es.size | _ => 0
      ⟨o, setD ts (insertElementSh line (shOf sh v) (shOf sh e) (shOf sh i) n (fetch regs i)),
        ms, out⟩
    | .shufflevector a b mask _ =>
      let n := match fetch regs a with | .vec es => es.size | _ => 0
      ⟨o, setD ts (shuffleSh line (shOf sh a) (shOf sh b) n mask), ms, out⟩
    | .extractvalue a idx => ⟨o, setD ts (extractValueSh (shOf sh a) idx), ms, out⟩
    | .insertvalue a e idx =>
      ⟨o, setD ts (insertValueSh (shOf sh a) (shOf sh e) (fetch regs a) idx), ms, out⟩
    | _ => ⟨o, ts, ms, out⟩

/-- One step of thread `t` with its shadows `ts`, the byte shadows `ms` and the findings so
far. The evaluator's outcome is `Eval.step`'s (with the unit hook). -/
def mstep (t : Thread) (m : σ) (ts : TSh) (ms : MemShs) (out : Array Finding) :
    MRes σ :=
  let ins := (p.fns.getD t.fn default).code.getD t.pc default
  match (mp.fns[t.fn]?).getD none with
  | none => ⟨.stop (.fault (.unsupported "monitor: a function without a CFG") ins.line) t m (),
      ts, ms, out⟩
  | some mf =>
  let c := fastLvl mf t.regs ts ins.op
  if c < 4 then mfast env ops p t m ts ms out ins (codeLvl c) else
  match ins.op with
  | .br _ | .condbr .. | .switch .. | .ret _ => mslow env ops p true mf t m ts ms out ins
  | _ => mslow env ops p false mf t m ts ms out ins

end

/-! ## Uninitialised threadgroup reads (`Machine.finalize_uninit`) -/

/-- A finding the run holds back to the end of the threadgroup: the use of an uninitialised read
of threadgroup memory (`tg`: an allocation is threadgroup memory), with the bytes read. -/
def Finding.tgUninit? (tg : Nat → Bool) (f : Finding) : Option (Nat × Nat × Nat) :=
  match f.basis with
  | .use _ s _ => match s.bad with
    | some b => if b.kind == .uninit then b.loc.filter (tg ·.1) else none
    | none => none
  | _ => none

/-- The threadgroup memory a load, store, `memset` or `memcpy` accesses (allocation, offset,
bytes, write). -/
def tgAccess? (L : Layout) (ms : MemShs) (regs : Array Val) : POp → Array (Nat × Nat × Nat × Bool)
  | .load ty a _ => (go a ((L.info ty).toOption.map (·.size)) false).toArray
  | .store ty _ a _ => (go a ((L.info ty).toOption.map (·.size)) true).toArray
  | .ext name _ as =>
    let n : Option Nat := match fetch regs (as.getD 2 (.const unset)) with
      | .int _ v => some v.toNat
      | _ => none
    if name.startsWith "llvm.memset" then (go (as.getD 0 (.const unset)) n true).toArray
    else if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" then
      (go (as.getD 1 (.const unset)) n false).toArray ++ (go (as.getD 0 (.const unset)) n true).toArray
    else #[]
  | _ => #[]
where
  go (a : Opnd) (n : Option Nat) (w : Bool) : Option (Nat × Nat × Nat × Bool) := do
    let q ← ptrOf? (fetch regs a)
    let (_, sp) ← ms.get? q.alloc
    let n ← n
    if sp != 3 || q.off < 0 || n == 0 then none else some (q.alloc, q.off.toNat, n, w)

/-- Accesses to threadgroup memory by 4-byte word (`Machine.rec`, `TGState.raced`): those of
the current barrier interval (thread, bytes, write), and the words two threads accessed in one
interval, one of them writing. -/
structure Races where
  cur : Std.HashMap (Nat × Nat) (Array (Nat × Nat × Bool)) := {}
  raced : Std.HashSet (Nat × Nat) := {}
  deriving Inhabited

def Races.access (r : Races) (th id off n : Nat) (w : Bool) : Races := Id.run do
  if n == 0 then return r
  let ⟨cur, raced⟩ := r
  let mut cur := cur
  let mut raced := raced
  for wd in [off / 4 : (off + n - 1) / 4 + 1] do
    let lo := max off (wd * 4)
    let hi := min (off + n) (wd * 4 + 4)
    let m := (2 ^ (hi - lo) - 1) * 2 ^ (lo - wd * 4)
    let es := cur.getD (id, wd) #[]
    cur := cur.erase (id, wd)
    if es.any fun (t, m', w') => t != th && m &&& m' != 0 && (w || w') then
      raced := raced.insert (id, wd)
    let es := match es.findIdx? fun (t, _, w') => t == th && w' == w with
      | some i => es.modify i fun (t, m', w') => (t, m' ||| m, w')
      | none => es.push (th, m, w)
    cur := cur.insert (id, wd) es
  return ⟨cur, raced⟩

/-- A barrier ends the interval. -/
def Races.barrier (r : Races) : Races := { r with cur := {} }

/-- Did two threads access a word of these bytes in one interval? -/
def Races.hit (r : Races) (id off n : Nat) : Bool :=
  if n == 0 then false
  else (List.range ((off + n - 1) / 4 + 1 - off / 4)).any fun i => r.raced.contains (id, off / 4 + i)

end AIRLean.Sem.Monitor
