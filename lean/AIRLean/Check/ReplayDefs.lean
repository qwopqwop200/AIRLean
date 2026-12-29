import AIRLean.Rec.Cert
import AIRLean.IR.Parse
import AIRLean.Sem.GroupEval
import AIRLean.Check.Machine
import AIRLean.Check.Race
import AIRLean.Check.SyncRaceDefs
import AIRLean.Sem.GroupTableDefs
import AIRLean.Check.GpuAddr
import AIRLean.Sem.MemDefs
import AIRLean.Sem.ApproxRules
import AIRLean.Check.Texture
import AIRLean.Sem.MathTab
import AIRLean.Sem.FastDiv
import AIRLean.Check.PoisonBranch
import AIRLean.Sem.Tensor
import AIRLean.Sem.SpecUlpDefs
import AIRLean.Sem.Raytracing
import AIRLean.Sem.Render
import AIRLean.Hazard.HeapAlias
import AIRLean.JsonUtil

/-!
# Replaying a stage-B witness (`AIRLean.Check.ReplayDefs`)

Runtime engine for `airlean-check` (`lean/Cmd/AirCheck.lean`): parses claims (`claimOf`),
constructs launches (`setup`, `storedPointers`, `linkHeapAliases`, `gaTable`), executes
witness threadgroups under `Sem.GroupEval` (`rgo`, `replayLoop`, `replayPort`), and evaluates
fault, race, barrier, texture, misalignment, differential, tensor, non-resident, and
infinite-loop verdicts (`judge*`, `replay`, `hook`). Proofs live in `AIRLean.Check.Replay`.
-/

namespace AIRLean.Check.Replay
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec AIRLean.Rec.Cert AIRLean.JsonUtil

/-! ## The claim -/

inductive Expect where
  | oob (write : Bool) (off : Int) (bytes size : Nat) (alloc : String)
  | null (write : Bool)
  | dead (write : Bool)
  | constWrite
  | divZero
  | divOverflow
  | unreachable
  | poison (use : String)
  | undefStore
  | race (alloc : String) (other : Option (Array Nat × Array Nat × Nat))
  | texRace (texIdx : Nat) (coord : Array Nat) (lod slice : Nat)
  | barrier
  | simdBarrier
  | misaligned (align : Nat)
  | inactive
  | uninit
  | stale
  | tensorScope (scopeSgs launchSgs : Nat)
  | tensorUniform
  | nonResident
  | infiniteLoop
  deriving Repr, BEq

structure Claim where
  expect : Expect
  line : Nat
  tg : Array Nat
  lid : Array Nat

private def simpleRuleSpecs : List (String × List String × Expect) :=
  [("constant-write", ["oob-write"], .constWrite),
   ("div-by-zero", ["div-by-zero"], .divZero),
   ("sdiv-overflow", ["div-by-zero"], .divOverflow),
   ("unreachable", ["undef-use"], .unreachable),
   ("barrier-divergence", ["barrier-divergence"], .barrier),
   ("simdgroup-barrier-divergence", ["barrier-divergence"], .simdBarrier),
   ("inactive-lane-use", ["inactive-lane-read"], .inactive),
   ("uninit-use", ["uninit-read"], .uninit),
   ("stale-tensor-use", ["oob-tensor", "oob-annotated"], .stale),
   ("tensor-op-uniform", ["barrier-divergence"], .tensorUniform),
   ("non-resident", ["non-resident"], .nonResident),
   ("infinite-loop", ["infinite-loop"], .infiniteLoop)]

/-- Parse finding `f` into a replayable `Claim`, or explain why Lean does not replay it. -/
def claimOf (f : Json) : Except String Claim := do
  let fact := jGet f "fact"
  let fs k := jStr? fact k
  let fn k := (jGet? fact k).bind natOf
  let natsOf (j : Json) : Option (Array Nat) := (asArr? j).bind (·.toArray.mapM natOf)
  let some kind := jStr? f "kind" | throw "the finding has no kind"
  let some line := (jGet? f "line").bind natOf | throw "the finding has no line"
  let some [tgJ, lidJ] := jArr? f "thread" | throw "the finding has no witness thread"
  let (some tg, some lid) := (natsOf tgJ, natsOf lidJ) | throw "the witness thread is malformed"
  let (tg, lid) := (pad3 tg, pad3 lid)
  let rule := (fs "rule").getD ""
  let oob := kind == "oob-read" || kind == "oob-write"
  let write := kind == "oob-write"
  let mk (e : Expect) (l : Nat := line) : Except String Claim := pure ⟨e, l, tg, lid⟩
  let need (ok : Bool) (c : Except String Claim) : Except String Claim :=
    if ok then c else throw s!"{kind} with rule {rule}"
  if let some (_, kinds, exp) := simpleRuleSpecs.find? (·.1 == rule) then
    return ← need (kinds.contains kind) (mk exp)
  match rule with
  | "out-of-bounds" => need oob do
    match (jGet? fact "offset").bind intOf, fn "bytes", fn "size", fs "alloc" with
    | some o, some n, some size, some a => mk (.oob write o n size a)
    | _, _, _, _ => throw "the out-of-bounds fact is incomplete"
  | "null-access" => need oob (mk (.null write))
  | "dead-object" => need oob (mk (.dead write))
  | "poison-use" =>
    let use := (fs "use").getD ""
    let some at_ := fn "use_line" | throw "the poison-use fact names no use line"
    match use with
    | "memory address" => mk (.poison "address") at_
    | "divisor" | "overlapping llvm.memcpy" | "cmpxchg compare operand"
    | "memory intrinsic length" | "memory intrinsic pointer" => mk (.poison use) at_
    | _ =>
      if use.startsWith "branch condition" then mk (.poison "branch") at_
      else if kind == "undef-use" && use.startsWith "value stored" then mk .undefStore at_
      else throw s!"poison used as {use}: not a fault of the evaluator"
  | "race-threadgroup" | "race-device" | "race-relaxed-flag" => need (kind == "race") do
    let some addr := jStr? f "address" | throw "the race names no address"
    let alloc := ((addr.splitOn " (size ").head?).getD addr
    let other ← match jArr? f "other_thread", fn "other_line" with
      | some [g, l], some ol => match natsOf g, natsOf l with
        | some g, some l => pure (some (pad3 g, pad3 l, ol))
        | _, _ => throw "the other thread is malformed"
      | _, _ => pure none
    mk (.race alloc other)
  | "race-texture" => need (kind == "race") do
    match fn "texture", (jGet? fact "coord").bind natsOf, fn "lod", fn "slice" with
    | some idx, some cs, some lod, some sl => mk (.texRace idx cs lod sl)
    | _, _, _, _ => throw "the race-texture fact is incomplete"
  | "misaligned" => need (kind == "misaligned") do
    match fn "align" with
    | some a => if a == 0 then throw "align 0" else mk (.misaligned a)
    | none => throw "the misaligned fact names no align"
  | "tensor-op-scope" => need (kind == "launch-limit") do
    match fn "scope_simdgroups", fn "launch_simdgroups" with
    | some ss, some ls => mk (.tensorScope ss ls)
    | _, _ => throw "the tensor-op-scope fact is incomplete"
  | _ => throw s!"Lean does not replay {kind} findings (rule {rule})"

/-! ## The launch -/

/-- The bytes the interpreter got for a binding: its data and the bytes before its offset;
`exact` when the recording says they are what the kernel read (else the interpreter used them
as unknown, generated data). -/
structure Bytes where
  data : Option ByteArray
  before : Option ByteArray
  exact : Bool := true

/-- Thread count limit of the bytes the replay allocates (default 256 MiB). -/
def maxBytes : Nat := 256 * 1024 * 1024

/-- Per-thread step budget (`run_dispatch`'s `max_steps_per_thread`, default 2,000,000). -/
def stepCap : Nat := 2000000

/-- Scheduler moves of the threadgroup (default 2^28). -/
def moveCap : Nat := 1 <<< 28

/-- Configurable resource limits of a witness replay (`airlean-check --max-*`). -/
structure Limits where
  maxBytes : Nat := maxBytes
  stepCap : Nat := stepCap
  moveCap : Nat := moveCap
  traceCap : Nat := 1 <<< 20
  releaseCap : Nat := 1024
  deriving Repr, Inhabited

/-- Allocation `view` of `size` bytes whose bytes in bounds are those of allocation `base` (in
address space `space`) from offset `at_` on (`aliasMem`). -/
structure Alias where
  view : Nat
  size : Nat
  base : Nat
  at_ : Nat
  space : AddrSpace

/-- A kernel argument bound to memory: its binding index, whether by `setBytes`, its MTLBuffer
(`""` for `setBytes`), whether its allocation is the whole MTLBuffer, and the pointer the kernel
gets. -/
structure Bound where
  index : Int
  bytes : Bool
  buffer : String
  whole : Bool
  ptr : Ptr
  space : AddrSpace

/-- Spin-wait release cap: up to `releaseCap` earlier threadgroups may run to completion under A-OBE. -/
def releaseCap : Nat := 1024

def parkedText : String :=
  "the threadgroup spin-waits on memory that the threadgroups launched before it do not release (one launched after it has no forward-progress guarantee)"

structure Launch (M : Type) where
  mem : M
  args : Array (Option Val)
  builtins : Array (Nat × String × Ty)
  names : Array (Nat × String)
  globals : List (String × Val)
  gen : Bool
  alias : Array Alias := #[]
  slots : Array (Nat × Nat × ByteArray) := #[]
  ga : Array GA := #[]
  allocs : Array (AddrSpace × Nat × Nat) := #[]
  abase : Array (Nat × Nat) := #[]
  texs : Array Texture.Tex := #[]
  nonres : Array (Int × Int) := #[]
  fcDefined : Std.HashMap Nat Bool := {}
  rtHandles : Std.HashSet Nat := {}
  inexactHeapAlias : Bool := false

/-- The fills of the bytes the recording does not give (`runopts.FILLS`). -/
def fills : List String := ["zero", "ones", "max"]

/-- `n` little-endian bytes of `x`. -/
def leN (n : Nat) (x : Nat) : ByteArray := ⟨(Array.range n).map fun i => (x / 256 ^ i % 256).toUInt8⟩

/-- One element of fill `fill` for an element of type `tn` and `es` bytes
(`machine._fill_unit`). -/
def fillUnit (fill tn : String) (es : Nat) : ByteArray :=
  if fill == "zero" then ⟨#[0]⟩
  else if fill == "ones" then ⟨#[0xff]⟩
  else if tn.startsWith "float" then leN 4 0x7F7FFFFF
  else if tn.startsWith "half" then leN 2 0x7BFF
  else if tn.startsWith "bfloat" then leN 2 0x7F7F
  else if tn == "bool" then ⟨#[1]⟩
  else leN es (2 ^ (8 * es - 1) - 1)

/-- `n` generated bytes under fill `fill` for elements of type `tn`, `es` bytes each
(`machine._gen_fill`: whole elements from the start, zero after the last). -/
def fillBytes (fill tn : String) (es n : Nat) : ByteArray :=
  if fill == "zero" then zeros n else
  let u := fillUnit fill tn.trimAscii.toString (if es = 1 ∨ es = 2 ∨ es = 4 ∨ es = 8 then es else 4)
  let k := n / u.size
  (List.replicate k u).foldl (· ++ ·) .empty ++ zeros (n - k * u.size)

/-- Do the ranges `[lo, hi)` cover `[0, n)`? -/
def covers (rs : List (Nat × Nat)) (n : Nat) : Bool :=
  let rs := (rs.filter fun r => r.1 < r.2).toArray.qsort (fun a b => a.1 < b.1)
  rs.foldl (fun at_ r => if r.1 ≤ at_ then max at_ r.2 else at_) 0 ≥ n

def copyAt (dst : ByteArray) (at_ : Nat) (src : ByteArray) : ByteArray :=
  let n := min src.size (dst.size - min at_ dst.size)
  src.copySlice 0 dst at_ n

def threadgroupLength (line : Json) (idx : Nat) : Option Nat :=
  ((get? line "threadgroup_memory").bind (get? · (toString idx))).bind natOf

/-- A JSON number or one of the recorder's strings as a binary64 bit pattern. -/
def f64Bits : Json → Except String UInt64
  | .num n => pure n.toFloat.toBits
  | .bool b => pure (if b then (1.0 : Float).toBits else 0)
  | .str "inf" => pure 0x7FF0000000000000
  | .str "-inf" => pure 0xFFF0000000000000
  | .str "nan" => pure 0x7FF8000000000000
  | _ => throw "a function constant value"

def fcValueFuel (L : Layout) : Nat → Ty → Json → Except String Val
  | 0, _, _ => throw "function constant type nesting limit"
  | fuel + 1, t, v => do
    let mkInt (w : Nat) (x : Int) : Except String Val :=
      if okWide w then pure (wideOfInt w x)
      else if 1 ≤ w ∧ w ≤ 64 then pure (.int w (Sem.Float.intBits w x))
      else throw s!"a function constant integer width i{w}"
    match L.resolve t, v with
    | .int w, .bool b => mkInt w (if b then 1 else 0)
    | .int w, .num n =>
      if n.exponent = 0 then mkInt w n.mantissa
      else throw "a non-integral function constant for an integer"
    | .float k, _ =>
      let b ← f64Bits v
      pure (.flt k (if k == .double then b else Sem.Float.cvtR .double k (Sem.Float.rndFor k) b))
    | .vec n e, .arr xs =>
      let xs := (xs.toList ++ List.replicate n (Json.num 0)).take n
      pure (.vec (← xs.toArray.mapM (fcValueFuel L fuel e)))
    | .vec n e, x => pure (.vec (Array.replicate n (← fcValueFuel L fuel e x)))
    | _, _ => throw "a function constant type"

def fcValue (L : Layout) (t : Ty) (v : Json) : Except String Val :=
  fcValueFuel L 64 t v

/-- The names `!"..."` in metadata text `t`, in order (`re.findall(r'!"([^"]+)"', t)`). -/
def mdNames (t : String) : List String :=
  ((t.splitOn "!\"").drop 1).filterMap fun seg =>
    match seg.splitOn "\"" with
    | n :: _ :: _ => if n.isEmpty then none else some n
    | _ => none

/-- `Machine._fc_arg_disabled` for kernel argument `ka` with the launch's function constants
`fcs`: `none` if no function constant guards it, `some (some off)` if a given one does (`off`:
its value is false or 0), `some none` if the guarding constant is not given. -/
def fcGuard (mod : IR.Module) (fcs : Json) (ka : KernelArg) : Option (Option Bool) :=
  match ka.raw.dropWhile (· != "air.function_constant") with
  | [] => none
  | _ :: rest =>
    let text := (rest.head?.bind fun r => (mod.metadata.find? (·.1 == r)).map (·.2)).getD ""
    let name := (mdNames text).getLast?
    let idx := (mod.functionConstants.find? (·.name == name)).bind (·.index)
    match idx.bind fun i => (fcs.getObjVal? (toString i)).toOption with
    | none => some none
    | some fc => some (some (match fc.getObjVal? "value" with
      | .ok (.bool false) => true
      | .ok (.num n) => n.mantissa == 0
      | _ => false))

/-- `dereferenceable(N)` among a parameter's attributes (`machine._deref_size`). -/
def derefSize (attrs : List String) : Option Nat :=
  (attrs.find? fun a => a.startsWith "dereferenceable(" && a.endsWith ")").bind fun a =>
    ((a.drop "dereferenceable(".length).dropEnd 1).toNat?

private def checkByteCap (total sz byteCap : Nat) : Except String Nat :=
  let total' := total + sz
  if total' > byteCap then throw s!"more than {byteCap} bytes of memory" else pure total'

private def bindingSpan (b : Binding) (dataSz : Nat := 0) : Nat :=
  max (b.allocLength.getD 0) (b.offset + max b.length dataSz)

private def fillSnapshots (fill tn : String) (es size : Nat) (views : List (Nat × Bytes)) :
    ByteArray × Bool := Id.run do
  let mut data := fillBytes fill tn es size
  let mut known : List (Nat × Nat) := []
  let mut gen := false
  for (off, x) in views do
    if !x.exact then gen := true
    if !x.exact && fill != "zero" then continue
    if let some bf := x.before then
      if off > 0 then
        data := copyAt data 0 (bf.extract 0 off)
        if x.exact then known := (0, min bf.size off) :: known
    if let some dd := x.data then
      data := copyAt data off dd
      if x.exact then known := (off, off + dd.size) :: known
  return (data, gen || !covers known size)

section
variable {P M : Type} (mach : Machine P M) (mod : IR.Module) (L : Layout)

private def gpuBase? (b : Binding) : Option Nat := do
  let a ← b.gpuAddress
  if a == 0 || a < b.offset then none else pure (a - b.offset)

private def pushUnique {α : Type} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

private def recordedAt? (bytesOf : Binding → Bytes) (b : Binding) (off : Nat) : Option ByteArray :=
  let x := bytesOf b
  if off ≥ b.offset then
    let rel := off - b.offset
    x.data.bind fun d => if rel + 8 ≤ d.size then some (d.extract rel (rel + 8)) else none
  else
    match x.before with
    | some bf =>
      if off + 8 ≤ bf.size then some (bf.extract off (off + 8))
      else if bf.size == b.offset then
        x.data.bind fun d =>
          let need := off + 8 - bf.size
          if need ≤ d.size then some (bf.extract off bf.size ++ d.extract 0 need) else none
      else none
    | none => none

/-- Wire host-stored pointer fixups (`Dispatch.pointer_fixups`) into launch `la`. -/
def storedPointers (fill : String) (d : Dispatch) (bytesOf : Binding → Bytes) (binds : Array Bound)
    (total : Nat) (la : Launch M) (allowNonRes : Bool := false) (byteCap : Nat := maxBytes) :
    Except String (Launch M) := do
  if d.fixups.isEmpty then return la
  let mut la := la
  let mut total := total
  let mut targets : List (String × Ptr × AddrSpace) := []
  let allocTarget (bid : String) (la : Launch M) (total : Nat) (targets : List (String × Ptr × AddrSpace)) :
      Except String ((Ptr × AddrSpace) × Launch M × Nat × List (String × Ptr × AddrSpace)) := do
    if let some t := targets.lookup bid then return (t, la, total, targets)
    let (t, la, total) ← match binds.find? (·.buffer == bid) with
      | some bd =>
        if !bd.whole then throw "a stored pointer into an MTLBuffer bound as views with logical lengths"
        pure (((⟨bd.ptr.alloc, 0⟩ : Ptr), bd.space), la, total)
      | none =>
        let some r := d.pointerTargets.find? (·.bufferId == bid) <|> d.resources.find? (·.bufferId == bid)
          | throw "a stored pointer into a buffer the recording does not give"
        if r.resident == some "none" then throw "a stored pointer into a buffer not made resident"
        let x := bytesOf r
        let size := bindingSpan r ((x.data.map (·.size)).getD 0)
        let total ← checkByteCap total size byteCap
        let (data, g) := fillSnapshots fill "" 4 size [(r.offset, x)]
        let (m', p) := mach.alloc la.mem 1 size (some data)
        let la := { la with mem := m', gen := la.gen || g,
                            names := la.names.push (p.alloc, s!"resource {r.bufferId}"),
                            allocs := la.allocs.push (1, p.alloc, size) }
        pure ((p, (1 : AddrSpace)), la, total)
    pure (t, la, total, (bid, t) :: targets)
  for fx in d.fixups do
    let some f := fx | throw "a pointer fixup the reader cannot read"
    if allowNonRes && (binds.find? (·.buffer == f.target)).isNone &&
        (d.pointerTargets.find? (·.bufferId == f.target)).any (·.resident == some "none") then continue
    let ((base, sp), la', total', targets') ← allocTarget f.target la total targets
    la := la'; total := total'; targets := targets'
    let (hAlloc, hSpace, pos, want?) ←
      if f.inResource then do
        let ((hBase, hSp), la', total', targets') ← allocTarget f.buffer la total targets
        la := la'; total := total'; targets := targets'
        let rec8? := if f.offset < 0 then none else
          ((d.resources.filter (·.bufferId == f.buffer)).findSome? (recordedAt? bytesOf · f.offset.toNat)) <|>
          ((d.buffers.filter (·.bufferId == f.buffer)).findSome? (recordedAt? bytesOf · f.offset.toNat))
        pure (hBase.alloc, hSp, hBase.off + f.offset, rec8?)
      else do
        let some bd := binds.find? fun bd => bd.index == f.index && bd.bytes == f.inBytes
          | throw "a stored pointer in memory the launch does not bind"
        let recData := if f.inBytes then (d.bytesArgs.find? (·.1 == f.index)).map (·.2)
          else (d.buffer? f.index).bind fun b => (bytesOf b).data
        let rec8? := if f.offset < 0 then none else
          recData.bind fun bs =>
            if f.offset.toNat + 8 ≤ bs.size then some (bs.extract f.offset.toNat (f.offset.toNat + 8)) else none
        pure (bd.ptr.alloc, bd.space, bd.ptr.off + f.offset, rec8?)
    if la.alias.any fun a => a.view == hAlloc || a.base == hAlloc then
      throw "a stored pointer in an MTLBuffer bound more than once"
    let some want := want?
      | throw "a stored pointer outside the recorded bytes"
    if pos < 0 || f.offset < 0 || want.size != 8 then throw "a stored pointer outside the recorded bytes"
    let l : Group.Loc := ⟨hSpace, hAlloc, pos.toNat⟩
    let cur ← (mach.bytes.load la.mem l 8).mapError fun _ => "a stored pointer outside its holder"
    if cur.data != want.data then continue
    let bs ← (mach.codec.enc (.ptr (.int 8) sp) (.ptr sp ⟨base.alloc, f.targetOffset⟩)).mapError
      fun _ => "a stored pointer the replay cannot encode"
    let m ← (mach.bytes.store la.mem l bs).mapError fun _ => "a stored pointer outside its holder"
    la := { la with mem := m, slots := la.slots.push (hAlloc, pos.toNat, want) }
  return la

/-- Wire bindless `texture_fixups` into launch `la`, verifying 8-byte snapshot match against `rid`
before patching each slot with a synthetic texture handle (ZFP-2). -/
def storedTexFixups (fill : String) (d : Dispatch) (bytesOf : Binding → Bytes) (binds : Array Bound)
    (views : Array (String × Nat × AddrSpace × Int × Nat)) (fixed : String → Bool)
    (total : Nat) (la : Launch M) (byteCap : Nat := maxBytes) : Except String (Launch M) := do
  if d.texFixups.isEmpty then return la
  let mut la := la
  let mut total := total
  let mut resMap : List (String × Ptr × AddrSpace) := []
  for (aid, nm) in la.names do
    if nm.startsWith "resource " then
      resMap := ((nm.drop 9).toString, (⟨aid, 0⟩, (1 : AddrSpace))) :: resMap
  for (tf, ti) in d.texFixups.zipIdx do
    if tf.rid == 0 || tf.offset < 0 then continue
    let ridBytes : ByteArray := ⟨(Array.range 8).map fun i => ((tf.rid >>> (8 * i)) &&& 0xFF).toUInt8⟩
    let holder? : Option (Nat × AddrSpace × Int × Option ByteArray × Launch M × Nat × List (String × Ptr × AddrSpace)) ←
      if tf.inResource then
        match binds.find? (fun bd => !bd.bytes && bd.buffer == tf.buffer && bd.whole) with
        | some bd =>
          let want? := (d.buffers.filter (·.bufferId == tf.buffer)).findSome? (recordedAt? bytesOf · tf.offset.toNat)
          pure (some (bd.ptr.alloc, bd.space, tf.offset, want?, la, total, resMap))
        | none =>
          match resMap.lookup tf.buffer with
          | some (p, sp) =>
            let want? := ((d.resources.filter (·.bufferId == tf.buffer)).findSome? (recordedAt? bytesOf · tf.offset.toNat)) <|>
              ((d.buffers.filter (·.bufferId == tf.buffer)).findSome? (recordedAt? bytesOf · tf.offset.toNat))
            pure (some (p.alloc, sp, p.off + tf.offset, want?, la, total, resMap))
          | none =>
            match d.resources.find? (·.bufferId == tf.buffer) with
            | none => pure none
            | some r =>
              if r.resident == some "none" then pure none
              else
                let x := bytesOf r
                let size := bindingSpan r ((x.data.map (·.size)).getD 0)
                let total' ← checkByteCap total size byteCap
                let (data, g) := fillSnapshots fill "" 4 size [(r.offset, x)]
                let (m', p) := mach.alloc la.mem 1 size (some data)
                let la' := { la with mem := m', gen := la.gen || g,
                                     names := la.names.push (p.alloc, s!"resource {r.bufferId}"),
                                     allocs := la.allocs.push (1, p.alloc, size) }
                pure (some (p.alloc, 1, p.off + tf.offset, recordedAt? bytesOf r tf.offset.toNat, la', total', (tf.buffer, (p, 1)) :: resMap))
      else
        match binds.find? fun bd => bd.index == tf.index && bd.bytes == tf.inBytes with
        | none => pure none
        | some bd =>
          let recData := if tf.inBytes then (d.bytesArgs.find? (·.1 == tf.index)).map (·.2)
            else (d.buffer? tf.index).bind fun b => (bytesOf b).data
          let want? := recData.bind fun bs =>
            if tf.offset.toNat + 8 ≤ bs.size then some (bs.extract tf.offset.toNat (tf.offset.toNat + 8)) else none
          pure (some (bd.ptr.alloc, bd.space, bd.ptr.off + tf.offset, want?, la, total, resMap))
    let some (hAlloc, hSpace, pos, want?, la', total', resMap') := holder? | continue
    la := la'; total := total'; resMap := resMap'
    if pos < 0 || la.alias.any (fun a => a.view == hAlloc || a.base == hAlloc) then continue
    let some want := want? | continue
    if want.size != 8 || want.data != ridBytes.data then continue
    let l : Group.Loc := ⟨hSpace, hAlloc, pos.toNat⟩
    let .ok cur := mach.bytes.load la.mem l 8 | continue
    if cur.data != ridBytes.data then continue
    let (m', texPtr) := mach.alloc la.mem 1 0 (some .empty)
    let bs ← (mach.codec.enc (.ptr (.int 8) 1) (.ptr 1 texPtr)).mapError
      fun _ => "a bindless texture handle the replay cannot encode"
    let m'' ← (mach.bytes.store m' l bs).mapError fun _ => "a bindless texture slot outside its holder"
    let n (k : String) (dflt : Nat) : Nat := ((get? tf.tex k).bind natOf).getD dflt
    let type? := (get? tf.tex "type").bind natOf
    let tname := (jStrNE? tf.tex "name").getD s!"bindless_texture({ti})"
    let t0 : Texture.Tex := {
      alloc := texPtr.alloc, idx := 0, name := tname, bound := true, described := type?.isSome,
      type := type?.getD 0, fmt := n "pixel_format" 0,
      size := #[n "width" 0, n "height" 0, n "depth" 0],
      mips := n "mipmap_levels" 1, slices := n "array_length" 1, samples := n "sample_count" 1,
      writable := false }
    let tex : Texture.Tex := match jStrNE? tf.tex "buffer" with
      | none => t0
      | some bid =>
        match Texture.format? t0.fmt, (get? tf.tex "bytes_per_row").bind natOf, (get? tf.tex "buffer_offset").bind natOf with
        | some fmt, some bpr, some off =>
          let (w, h) := (t0.size[0]!, t0.size[1]!)
          if t0.type != 2 || t0.mips != 1 || h == 0 || bpr == 0 || fixed bid ||
              (get? tf.tex "swizzle").isSome || n "base_level" 0 != 0 || n "base_slice" 0 != 0 then t0
          else
            let span := (h - 1) * bpr + w * fmt.bpp
            match views.find? fun (b, _, _, base, size) => b == bid && 0 ≤ base + off && base + off + span ≤ size with
            | some (_, a, sp, base, _) => { t0 with back := some (⟨sp, a, (base + off).toNat⟩, bpr, .empty) }
            | none => t0
        | _, _, _ => t0
    la := { la with mem := m'', slots := la.slots.push (hAlloc, pos.toNat, ridBytes), texs := la.texs.push tex }
  return la

def nonresTable (d : Dispatch) : Array (Int × Int) :=
  d.resources.filterMap fun r => do
    if r.resident != some "none" then none
    let lo : Int := (← gpuBase? r)
    some (lo, lo + (bindingSpan r : Int))

def gaTable (d : Dispatch) (binds : Array Bound) (names : Array (Nat × String)) : Array GA := Id.run do
  let recs := (d.buffers ++ d.resources).filterMap fun b =>
    if b.bufferId == "" then none else (gpuBase? b).map fun lo => (b.bufferId, lo, bindingSpan b)
  let mut ranges : Array (String × Nat × Nat) := #[]
  for (bid, lo, _) in recs do
    if ranges.any (·.1 == bid) then continue
    let mine := recs.filter (·.1 == bid)
    if mine.all (·.2.1 == lo) then ranges := ranges.push (bid, lo, lo + mine.foldl (fun h r => max h r.2.2) 0)
  if ranges.any fun (b, lo, hi) => ranges.any fun (c, lo', hi') => b != c && lo < hi' && lo' < hi then return #[]
  let mut out : Array GA := #[]
  for (bid, lo, hi) in ranges do
    let allocs := (binds.filter fun bd => bd.buffer == bid && bd.whole).map (fun bd => (bd.ptr.alloc, bd.space)) ++
      (names.filter (·.2 == s!"resource {bid}")).map (·.1, (1 : AddrSpace))
    for (a, sp) in allocs do
      if !out.any (·.alloc == a) then out := out.push { lo, hi, alloc := a, space := sp }
  return out

def jsonHeapMeta (line : Json) (bid : String) : Nat × Nat × Nat × Bool :=
  (jArr line "buffers" ++ jArr line "resources").foldl (fun (huid, htype, hoff, al) e =>
    if jStr? e "buffer_id" != some bid then (huid, htype, hoff, al) else
    let getN (cur : Nat) (k : String) := if cur != 0 then cur else ((jGet? e k).bind natOf).getD 0
    let al' := al || match jGet? e "aliasable" with
      | some (.bool true) => true
      | some (.num n) => n.exponent == 0 && n.mantissa != 0
      | _ => false
    (getN huid "heap_uid", getN htype "heap_type", getN hoff "heap_offset", al')) (0, 0, 0, false)

def heapRangesOf (d : Dispatch) (line : Json) (binds : Array Bound) (names : Array (Nat × String))
    (allocs : Array (AddrSpace × Nat × Nat)) : Array (String × HeapAlias.BufRange) := Id.run do
  let mut bids : Array String := #[]
  for bd in binds do if !bd.bytes && bd.buffer != "" then bids := pushUnique bids bd.buffer
  for (_, nm) in names do
    if nm.startsWith "resource " then
      let bid := (nm.drop 9).toString; if bid != "" then bids := pushUnique bids bid
  let allRecs := d.buffers ++ d.resources
  bids.mapIdx fun i bid =>
    let recs := allRecs.filter (·.bufferId == bid)
    let addrs := recs.filterMap gpuBase?
    let addr := match addrs[0]? with | some lo => if addrs.all (· == lo) then lo else 0 | none => 0
    let len0 := recs.foldl (fun h b => max h (bindingSpan b)) 0
    let len := binds.foldl (fun h bd =>
      if !bd.bytes && bd.buffer == bid then
        match allocs.find? (·.2.1 == bd.ptr.alloc) with | some (_, _, sz) => max h sz | none => h
      else h) len0
    let (huid, htype, hoff, aliasable) := jsonHeapMeta line bid
    (bid, { uid := i + 1, heapUid := huid, heapType := htype, addr, heapOff := hoff, len, aliasable, untracked := false })

def heapPairOverlap (r1 r2 : HeapAlias.BufRange) : Option HeapAlias.AliasOverlap :=
  if r1.heapUid != 0 || r2.heapUid != 0 then HeapAlias.aliasOverlap r1 r2
  else if r1.addr != 0 && r2.addr != 0 then HeapAlias.aliasOverlap { r1 with heapUid := 1 } { r2 with heapUid := 1 }
  else none

def linkHeapAliases (d : Dispatch) (line : Json) (binds : Array Bound) (total : Nat)
    (la : Launch M) (byteCap : Nat := maxBytes) : Except String (Launch M) := do
  let ranges := heapRangesOf d line binds la.names la.allocs
  if ranges.size < 2 then return la
  let mut edges : Array (Nat × Nat) := #[]
  let mut inexact := false
  for i in [0:ranges.size] do
    for j in [i + 1:ranges.size] do
      if let some ov := heapPairOverlap ranges[i]!.2 ranges[j]!.2 then
        if ov.exact then edges := edges.push (i, j) else inexact := true
  if inexact then return { la with inexactHeapAlias := true }
  if edges.isEmpty then return la
  let mut compId : Array Nat := Array.range ranges.size
  for _ in [0:ranges.size] do
    for (u, v) in edges do
      let (cu, cv) := (compId[u]!, compId[v]!)
      if cu != cv then compId := compId.map fun c => if c == max cu cv then min cu cv else c
  let mut la := la
  let mut total := total
  let mut visited : Array Nat := #[]
  for root in compId do
    if visited.contains root then continue
    visited := visited.push root
    let members := (Array.range ranges.size).filter (compId[·]! == root)
    if members.size < 2 then continue
    let useAddr := members.all fun k => ranges[k]!.2.addr != 0
    if !useAddr && !members.all (fun k => ranges[k]!.2.heapType == 1) then
      return { la with inexactHeapAlias := true }
    let baseOf (k : Nat) : Nat := if useAddr then ranges[k]!.2.addr else ranges[k]!.2.heapOff
    let lo := members.foldl (fun acc k => min acc (baseOf k)) (baseOf members[0]!)
    let hi := members.foldl (fun acc k => max acc (baseOf k + ranges[k]!.2.len)) lo
    let span := hi - lo
    total ← checkByteCap total span byteCap
    let mut compAllocs : Array (Nat × AddrSpace × Nat × Nat) := #[]
    let addAlloc (ca : Array (Nat × AddrSpace × Nat × Nat)) (aid : Nat) (sp : AddrSpace) (pOff : Nat) :=
      if ca.any (·.1 == aid) then ca else
      match la.allocs.find? (·.2.1 == aid) with | some (_, _, sz) => ca.push (aid, sp, sz, pOff) | none => ca
    for k in members do
      let bid := ranges[k]!.1; let bOff := baseOf k - lo
      for bd in binds do
        if !bd.bytes && bd.buffer == bid then
          let vOff := if bd.whole then 0 else ((d.buffer? bd.index).map (·.offset)).getD 0
          compAllocs := addAlloc compAllocs bd.ptr.alloc bd.space (bOff + vOff)
      for (aid, nm) in la.names do
        if nm == s!"resource {bid}" then compAllocs := addAlloc compAllocs aid 1 bOff
    if compAllocs.isEmpty then continue
    let touchedIds := compAllocs.map (·.1)
    if la.slots.any fun s => touchedIds.contains s.1 || la.alias.any (fun a => touchedIds.contains a.view && a.base == s.1) then
      throw "a stored pointer in an aliased MTLHeap buffer"
    let baseSp : AddrSpace := if compAllocs.any (·.2.1 == 1) then 1 else (compAllocs[0]?.map (·.2.1)).getD 1
    let mut data := zeros span
    let readMem (m : M) (l : Group.Loc) (n : Nat) : R ByteArray :=
      match la.alias.find? (·.view == l.alloc) with
      | some a => if l.off + n ≤ a.size then mach.lax.load m ⟨a.space, a.base, a.at_ + l.off⟩ n else mach.lax.load m l n
      | none => mach.lax.load m l n
    for (aid, sp, sz, pOff) in compAllocs do
      if let .ok bs := readMem la.mem ⟨sp, aid, 0⟩ sz then data := copyAt data pOff (bs.extract 0 sz)
    let (m', hbase) := mach.alloc la.mem baseSp span (some data)
    let newAlias := la.alias.map (fun a =>
      match compAllocs.find? (·.1 == a.view) with
      | some (_, _, sz, pOff) => ⟨a.view, sz, hbase.alloc, pOff, baseSp⟩ | none => a)
    let newAlias := compAllocs.foldl (fun acc (aid, _, sz, pOff) =>
      if acc.any (·.view == aid) then acc else acc.push ⟨aid, sz, hbase.alloc, pOff, baseSp⟩) newAlias
    la := { la with mem := m', alias := newAlias, allocs := la.allocs.push (baseSp, hbase.alloc, span) }
  return la

/-- Build the launch's memory and kernel arguments (`Machine.setup`) under fill `fill`. -/
def setup (fill : String) (d : Dispatch) (line : Json) (bytesOf : Binding → Bytes) (f : Function)
    (ki : KernelInfo) (allowNonRes : Bool := false) (byteCap : Nat := maxBytes) : Except String (Launch M) := do
  let mut m := mach.empty
  let mut total := 0
  let mut gen := false
  let mut names : Array (Nat × String) := #[]
  let mut alias : Array Alias := #[]
  let mut binds : Array Bound := #[]
  let mut viewBufs : Array (String × AddrSpace × String × Nat) := #[]
  let mut pending : Array (Nat × Nat × String × AddrSpace × Nat) := #[]
  let mut allocs : Array (AddrSpace × Nat × Nat) := #[]
  let mut abase : Array (Nat × Nat) := #[]
  let mut texArgs : Array (KernelArg × Nat) := #[]
  let mut fcDefined : Std.HashMap Nat Bool := {}
  let mut rtHandles : Std.HashSet Nat := {}
  let gs := mod.globals.toArray.qsort fun a b => a.line < b.line || (a.line == b.line && a.name < b.name)
  let mut gptr : List (GlobalVar × Ptr) := []
  for g in gs do
    if g.name.startsWith "llvm." || (mod.resolve g.ty matches .func ..) then continue
    let .ok i := L.info g.ty | continue
    total ← checkByteCap total i.alloc byteCap
    let (m', p) := mach.alloc m g.as i.alloc none
    m := m'; allocs := allocs.push (g.as, p.alloc, i.alloc)
    names := names.push (p.alloc, if g.as = 3 then s!"threadgroup global @{g.name}" else s!"global @{g.name}")
    gptr := gptr ++ [(g, p)]
  let globals := gptr.map fun (g, p) => (g.name, Val.ptr g.as p)
  let fcs := (get? line "function_constants").getD (.obj {})
  for (g, p) in gptr do
    if g.as = 3 then continue
    let lift {α} (x : R α) : Except String α := x.mapError fun e => s!"global @{g.name}: {repr e}"
    let fc := mod.functionConstants.find? (·.global == some g.name)
    let isFc := fc.isSome || g.externallyInitialized
    let given := if isFc then (fc.bind (·.index)).bind fun i => (fcs.getObjVal? (toString i)).toOption else none
    if isFc then fcDefined := fcDefined.insert p.alloc given.isSome
    if let some (Except.ok r) := given.map (fun e : Json => e.getObjVal? "raw") then
      let bs ← match r with
        | .str t => Codec.base64 t
        | .arr xs => do pure ⟨← xs.mapM fun x => match x.getNat? with
            | .ok k => if k < 256 then pure k.toUInt8 else throw "a raw function constant byte"
            | .error _ => throw "a raw function constant byte"⟩
        | _ => throw "a raw function constant"
      let n ← lift (do pure (← L.info g.ty).alloc)
      m ← lift (mach.bytes.store m ⟨g.as, p.alloc, 0⟩ (copyAt (zeros n) 0 (bs.extract 0 n)))
      continue
    if isFc && given.isNone then
      gen := true
      let n ← lift (do pure (← L.info g.ty).alloc)
      m ← lift (mach.bytes.store m ⟨g.as, p.alloc, 0⟩ (fillBytes fill "" n n))
      continue
    let v ← if isFc then
        match given with | none => throw "a function constant" | some e => fcValue L g.ty ((e.getObjVal? "value").toOption.getD e)
      else match g.init with | some init => lift (Eval.constVal mach.ops mod (globals.lookup ·) 64 init) | none => continue
    m ← lift (mach.bytes.store m ⟨g.as, p.alloc, 0⟩ (← lift (mach.codec.enc g.ty v)))
  let params := f.params.toArray
  let mut args : Array (Option Val) := Array.replicate params.size none
  let mut builtins : Array (Nat × String × Ty) := #[]
  let bound := (ki.args.filter (·.kind == .buffer)).filterMap fun ka => do
    let b ← d.buffer? (Int.ofNat (← ka.location))
    if b.bufferId == "" then none else some b
  let mut shared : List ((String × Nat) × Ptr) := []
  let isImgBlkArg (ka : KernelArg) : Bool :=
    let hit (s : String) := s == "air.imageblock" || s == "air.imageblock_data" ||
      s == "air.explicit_imageblock" || s == "air.implicit_imageblock"
    ka.builtin.any hit || ka.raw.any hit
  let ibScanMaxStride : Nat := Id.run do
    let tyBytes (t : Ty) : Nat :=
      match L.resolve t with
      | .int 8 | .void => 0
      | rt => match (L.info rt).toOption with
        | some info => max info.alloc info.size
        | none => 0
    let mut best : Nat := 64
    for fn in mod.functions do
      for blk in fn.blocks do
        for ins in blk.instrs do
          match ins.op with
          | .call callee _ args _ =>
            if callee == "air.imageblock_data" || callee.startsWith "air.imageblock_data." then
              match L.resolve ins.ty with
              | .ptr elem _ => best := max best (tyBytes elem)
              | _ => pure ()
            else if callee.startsWith "air.load.implicit_imageblock." then
              best := max best (tyBytes ins.ty)
            else if callee.startsWith "air.store.implicit_imageblock." then
              for a in args do
                match L.resolve (Eval.valTy a) with
                | .ptr .. => pure ()
                | t => best := max best (tyBytes t)
          | _ => pure ()
    return best
  let ibSizeFor (ka : KernelArg) (pty : Ty) : Nat :=
    let pixels :=
      if d.tpt.isEmpty then 1024
      else
        let t := pad3 d.tpt
        max 1 (t[0]! * t[1]! * max 1 t[2]!)
    let argStride := match ka.typeSize with
      | some n => if n > 0 then n else 64
      | none => match pty with
        | .ptr elem _ =>
          match L.resolve elem with
          | .int 8 | .void => 64
          | rt => ((L.info rt).toOption.map (·.alloc)).filter (· > 0) |>.getD 64
        | _ => 64
    let minNeeded := max 1 (pixels * max argStride ibScanMaxStride)
    match jNat? line "imageblock_size" <|> ka.bufferSize with
    | some sz => if sz > 0 then max sz minNeeded else max 16384 minNeeded
    | none => minNeeded
  for ka in ki.args do
    let some p := params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
    let pty := mod.resolve p.ty
    let zero : Except String Val := match Eval.zeroLeaf pty with
      | some z => pure z | none => throw s!"an unused argument of type {repr pty}"
    let guard := fcGuard mod fcs ka
    if guard.isSome && ka.kind != .buffer then throw "a function-constant argument other than a buffer"
    let off := guard == some (some true)
    match ka.kind with
    | .builtin =>
      let some nm := ka.builtin | throw "a builtin argument without a name"
      if isImgBlkArg ka then
        let size := ibSizeFor ka pty
        total ← checkByteCap total size byteCap
        let (m', ptr) := mach.alloc m 3 size (some (ByteArray.mk (Array.replicate size 0)))
        m := m'; allocs := allocs.push (3, ptr.alloc, size)
        names := names.push (ptr.alloc, s!"{nm}({ka.index})")
        let argVal ← match pty with
          | .ptr _ _ => pure (.ptr 3 ptr)
          | _ => (Eval.build mod Eval.zeroLeaf 32 pty).mapError fun _ => s!"an imageblock argument of type {repr pty}"
        args := args.set! ka.index (some argVal)
      else if Render.isHandleBuiltin nm then
        let as : AddrSpace := if nm == "air.payload" then 3 else match pty with | .ptr _ s => s | _ => 3
        let size := if nm == "air.payload" then ka.typeSize.getD 64 else 0
        let (m', ptr) := mach.alloc m as size (some (ByteArray.mk (Array.replicate size 0)))
        m := m'; allocs := allocs.push (as, ptr.alloc, size)
        names := names.push (ptr.alloc, s!"{nm}({ka.index})"); args := args.set! ka.index (some (.ptr as ptr))
      else builtins := builtins.push (ka.index, nm, pty)
    | .threadgroup =>
      let some idx := ka.location | throw "a threadgroup argument without an index"
      let len := threadgroupLength line idx
      if ka.unused && len.isNone then args := args.set! ka.index (some (← zero))
      else
        let size := len.getD 0
        total ← checkByteCap total size byteCap
        let (m', ptr) := mach.alloc m 3 size none
        m := m'; allocs := allocs.push (3, ptr.alloc, size)
        names := names.push (ptr.alloc, s!"threadgroup({idx})"); args := args.set! ka.index (some (.ptr 3 ptr))
    | .buffer =>
      let some idx := ka.location | throw "a buffer argument without an index"
      let as : AddrSpace := match pty with | .ptr _ s => s | _ => ka.addressSpace.getD 1
      match if off then none else d.buffer? (Int.ofNat idx) with
      | none =>
        match if off then none else d.bytesArgs.find? (·.1 == Int.ofNat idx) with
        | some (_, bs) =>
          total ← checkByteCap total bs.size byteCap
          let (m', ptr) := mach.alloc m 2 bs.size (some bs)
          m := m'; allocs := allocs.push (2, ptr.alloc, bs.size); names := names.push (ptr.alloc, s!"setBytes({idx})")
          args := args.set! ka.index (some (.ptr as ptr)); binds := binds.push ⟨Int.ofNat idx, true, "", false, ptr, 2⟩
        | none =>
          if ka.unused then args := args.set! ka.index (some (← zero))
          else if guard.isSome then
            let size := [derefSize p.attrs, ka.bufferSize].findSome? (·.filter (· != 0)) |>.getD 4096
            total ← checkByteCap total size byteCap; gen := true
            let (m', ptr) := mach.alloc m as size (some (fillBytes fill ka.typeName (ka.typeSize.getD 4) size))
            m := m'; allocs := allocs.push (as, ptr.alloc, size)
            names := names.push (ptr.alloc, s!"absent buffer({idx})"); args := args.set! ka.index (some (.ptr as ptr))
          else if d.nilBuffers.contains (Int.ofNat idx) then args := args.set! ka.index (some (.ptr as Ptr.null))
          else
            let (m', ptr) := mach.alloc m as 0 (some .empty)
            m := m'; allocs := allocs.push (as, ptr.alloc, 0)
            names := names.push (ptr.alloc, s!"unbound buffer({idx})"); args := args.set! ka.index (some (.ptr as ptr))
      | some b =>
        let mine := bytesOf b
        let dsize := (mine.data.map (·.size)).getD 0
        let views := if b.bufferId == "" then [b] else bound.filter (·.bufferId == b.bufferId)
        if views.all (·.logicalLength.isNone) && b.bufferId != "" then
          let ptr ← match shared.lookup (b.bufferId, as) with
            | some ptr => pure ptr
            | none =>
              let hi := views.foldl (fun h v => max h (bindingSpan v (((bytesOf v).data.map (·.size)).getD 0))) 0
              total ← checkByteCap total hi byteCap
              let ptr ← match shared.find? (·.1.1 == b.bufferId) with
                | some ((_, sp0), p0) =>
                  let (m', ptr) := mach.alloc m as hi none
                  m := m'; alias := alias.push ⟨ptr.alloc, hi, p0.alloc, 0, sp0⟩; pure ptr
                | none =>
                  let (data, g) := fillSnapshots fill ka.typeName (ka.typeSize.getD 4) hi (views.map fun v => (v.offset, bytesOf v))
                  if g then gen := true
                  let (m', ptr) := mach.alloc m as hi (some data); m := m'; pure ptr
              allocs := allocs.push (as, ptr.alloc, hi); shared := ((b.bufferId, as), ptr) :: shared; pure ptr
          let p : Ptr := ⟨ptr.alloc, b.offset⟩
          names := names.push (ptr.alloc, s!"buffer({idx})"); args := args.set! ka.index (some (.ptr as p))
          binds := binds.push ⟨b.index, false, b.bufferId, true, p, as⟩
        else
          let size ← match b.logicalLength with
            | none => pure b.length
            | some l => if l < 0 then throw s!"buffer({idx}): a negative logical length" else pure l.toNat
          if size > max b.length dsize then throw s!"buffer({idx}): a logical length past its bytes"
          total ← checkByteCap total size byteCap
          let given := (mine.data.getD .empty).extract 0 size
          if !mine.exact || given.size < size then gen := true
          let ptr ← if views.length > 1 then
              if views.any (fun v => !(bytesOf v).exact) then gen := true
              if !viewBufs.any (fun x => x.1 == b.bufferId && x.2.1 == as) then
                viewBufs := viewBufs.push (b.bufferId, as, ka.typeName, ka.typeSize.getD 4)
              let (m', p) := mach.alloc m as size none
              m := m'; pending := pending.push (p.alloc, size, b.bufferId, as, b.offset); pure p
            else
              let base := fillBytes fill ka.typeName (ka.typeSize.getD 4) size
              let (m', p) := mach.alloc m as size (some (if mine.exact || fill == "zero" then copyAt base 0 given else base))
              m := m'; pure p
          allocs := allocs.push (as, ptr.alloc, size); abase := abase.push (ptr.alloc, b.offset)
          names := names.push (ptr.alloc, s!"buffer({idx})"); args := args.set! ka.index (some (.ptr as ptr))
          binds := binds.push ⟨b.index, false, b.bufferId, false, ptr, as⟩
    | k =>
      if ka.unused then args := args.set! ka.index (some (← zero)) else
      match k with
      | .raytracing =>
        let .ptr _ as := pty | throw s!"a raytracing argument of type {repr pty}"
        let (m', ptr) := mach.alloc m as 0 (some .empty); m := m'
        allocs := allocs.push (as, ptr.alloc, 0); names := names.push (ptr.alloc, s!"raytracing({ka.location.getD 0})")
        if ka.raw.any fun s => s == "air.primitive_acceleration_structure" || s == "air.instance_acceleration_structure" then
          rtHandles := rtHandles.insert ptr.alloc
        args := args.set! ka.index (some (.ptr as ptr))
      | .texture | .sampler =>
        let .ptr _ as := pty | throw s!"a texture or sampler argument of type {repr pty}"
        let (m', ptr) := mach.alloc m as 0 (some .empty); m := m'
        texArgs := texArgs.push (ka, ptr.alloc); args := args.set! ka.index (some (.ptr as ptr))
      | _ =>
        if isImgBlkArg ka then
          let size := ibSizeFor ka pty
          total ← checkByteCap total size byteCap
          let (m', ptr) := mach.alloc m 3 size (some (ByteArray.mk (Array.replicate size 0)))
          m := m'; allocs := allocs.push (3, ptr.alloc, size)
          names := names.push (ptr.alloc, s!"imageblock({ka.index})")
          let argVal ← match pty with
            | .ptr _ _ => pure (.ptr 3 ptr)
            | _ => (Eval.build mod Eval.zeroLeaf 32 pty).mapError fun _ => s!"an imageblock argument of type {repr pty}"
          args := args.set! ka.index (some argVal)
        else throw s!"kernel argument kind {repr k} ({ka.name})"
  let mut viewBase : List (String × Nat × AddrSpace × Nat) := []
  for (bid, sp, tn, es) in viewBufs do
    let (baseAlloc, baseSp, lo0) ← match viewBase.lookup bid with
      | some info => pure info
      | none =>
        let vs := bound.filter (·.bufferId == bid)
        let lo := vs.foldl (fun l v => min l v.offset) ((vs.head?.map (·.offset)).getD 0)
        let hi := vs.foldl (fun h v => max h (v.offset + max v.length (((bytesOf v).data.map (·.size)).getD 0))) lo
        total ← checkByteCap total (hi - lo) byteCap
        let put (data : ByteArray) (v : Binding) : ByteArray :=
          let x := bytesOf v
          match x.data with | some dd => if x.exact || fill == "zero" then copyAt data (v.offset - lo) dd else data | none => data
        let data := vs.foldl (fun d v => if (bytesOf v).exact then put d v else d) (vs.foldl put (fillBytes fill tn es (hi - lo)))
        let baseSp : AddrSpace := if pending.any (fun x => x.2.2.1 == bid && x.2.2.2.1 == 1) then 1 else sp
        let (m', base) := mach.alloc m baseSp (hi - lo) (some data); m := m'
        allocs := allocs.push (baseSp, base.alloc, hi - lo)
        viewBase := (bid, (base.alloc, baseSp, lo)) :: viewBase; pure (base.alloc, baseSp, lo)
    for (a, size, b, vsp, o) in pending do
      if b == bid && vsp == sp then alias := alias.push ⟨a, size, baseAlloc, o - lo0, baseSp⟩
  let views := binds.filterMap fun bd => if bd.bytes then none else do
    let (_, _, size) ← allocs.find? (·.2.1 == bd.ptr.alloc)
    let off := if bd.whole then 0 else ((d.buffer? bd.index).map (·.offset)).getD 0
    pure (bd.buffer, bd.ptr.alloc, bd.space, -(off : Int), size)
  let reached (b : String) : Bool := binds.any (·.buffer == b) || d.pointerTargets.any (·.bufferId == b)
  let fixed (b : String) : Bool := d.fixups.any fun
    | some f => (f.inResource && f.buffer == b) || (!f.inBytes && !f.inResource && (d.buffer? f.index).any (·.bufferId == b))
    | none => true
  let texs ← Texture.make line texArgs views reached fixed
  let la ← storedPointers mach fill d bytesOf binds total
    { mem := m, args, builtins, names, globals, gen, alias, allocs, abase, texs, fcDefined, rtHandles } allowNonRes byteCap
  let la ← storedTexFixups mach fill d bytesOf binds views fixed total la byteCap
  let la ← linkHeapAliases mach d line binds total la byteCap
  return { la with ga := gaTable d binds la.names, nonres := nonresTable d }

end

/-! ## The run -/

/-- The line of an event (0 for a return). -/
def evLine : ThreadEvent → Nat
  | .barrier _ _ _ l | .simd _ _ _ _ _ l | .load _ _ _ l | .store _ _ _ _ l | .call _ _ _ l
  | .atomic _ _ _ _ l | .fence _ _ l | .fault _ l => l
  | .done _ => 0

/-- Does any leaf of `v` (vector lanes and aggregate elements included) satisfy `p`? -/
def anyValLeaf (p : Val → Bool) : Val → Bool
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => anyValLeaf p e
  | v => p v

/-- Map `f` over every leaf of `v`, preserving `.vec` and `.agg` structure. -/
def mapValLeaves (f : Val → Val) : Val → Val
  | .vec es => .vec (es.attach.map fun ⟨e, _⟩ => mapValLeaves f e)
  | .agg es => .agg (es.attach.map fun ⟨e, _⟩ => mapValLeaves f e)
  | v => f v

/-- Does `v` hold undef anywhere (vector lanes and aggregate elements included)? -/
def deepUndef : Val → Bool := anyValLeaf (· matches .undef _)

/-- Does `v` hold poison anywhere? -/
def deepPoison : Val → Bool := anyValLeaf (· matches .poison _)

/-! ## Unknown values (`freeze`, approximate results, value-dependent `approxOps`) -/

def noteUnknown : UInt8 := 4
def noteSpecUlp : UInt8 := 8

def instrsByLine (mod : IR.Module) : Std.HashMap Nat Instr :=
  mod.functions.foldl (fun m f => f.blocks.foldl (fun m b => b.instrs.foldl (fun m i => m.insert i.line i) m) m) {}

def resultOnly (i : Instr) : Bool :=
  match i.op with
  | .call _ _ args _ => i.ty != .void && args.all fun a => !(Eval.valTy a matches .ptr ..)
  | .bin .. | .cast .. => true
  | _ => false

def unknowns (mod : IR.Module) (p : Eval.Prog) : Eval.Prog :=
  let byLine := instrsByLine mod
  let pz1 : Eval.Opnd := .const (.poison (.int 1))
  let rewriteApprox (i : Eval.PI) : Eval.PI :=
    match byLine.get? i.line with
    | some ins =>
      match resultOnly ins, Eval.poisonOf mod ins.ty with
      | true, .ok pz => { i with op := .select pz1 pz1 pz1 pz, note := noteUnknown }
      | _, _ => i
    | none => i
  { p with fns := p.fns.map fun f => { f with code := f.code.map fun i =>
    match i.op with
    | .freeze a => { i with op := .select (.const (.int 1 1)) a a (.poison .void), note := noteUnknown }
    | .sync .. => i
    | .ext name rty _ =>
      if Raytracing.isLocalApprox name then
        match Eval.poisonOf mod rty with
        | .ok pz => { i with op := .select pz1 pz1 pz1 pz, note := noteUnknown } | .error _ => i
      else if i.note &&& Eval.noteApprox == 0 then i else
      match rty with
      | .float k =>
        if (SpecUlp.specUlp name k (i.note &&& Eval.noteFastMath != 0)).isSome then
          { i with note := (i.note &&& ~~~Eval.noteApprox) ||| noteSpecUlp }
        else rewriteApprox i
      | _ => i
    | _ => if i.note &&& Eval.noteApprox == 0 then i else rewriteApprox i } }

def unknownHook : Eval.Hook Bool := fun acc _ v n => acc || (n &&& noteUnknown != 0 && deepPoison v)

def laneOf : Ty → Ty | .vec _ e => e | t => t
def hasSub (name sub : String) : Bool := Monitor.hasSub name sub

def coarseApprox : Eval.POp → Bool
  | .cast .fptrunc _ _ dst _ _ => (laneOf dst matches .float .half | .float .bfloat)
  | .ext name rty _ =>
    (name.startsWith "air.convert.f." && hasSub ((name.splitOn ".").getD 3 "") "f16") ||
    hasSub name "sqrt" ||
    ((laneOf rty matches .float _) &&
      ["fmin", "fmax", "clamp", "minnum", "maxnum", "minimum", "maximum"].any (hasSub name ·))
  | _ => false

def isReplayApproxExt (name : String) : Bool :=
  name.startsWith "air.dfdx" || name.startsWith "air.dfdy" || name.startsWith "air.fwidth" ||
  name.startsWith "air.load.implicit_imageblock." || name == "air.imageblock_data" ||
  name.startsWith "air.imageblock_data." || name.startsWith "air.get_imageblock_"

def valueApprox : Eval.POp → Bool
  | .ibin .udiv _ (.int w) .. | .ibin .urem _ (.int w) .. => w == 32 || w == 64
  | .fbin _ _ .float .. | .cast .bitcast .. | .load .. | .cast .ptrtoint .. => true
  | .icmp _ lane .. => (laneOf lane matches .ptr ..)
  | .ext name _ _ => hasSub name "mad_sat" || hasSub name "popcount" || hasSub name "ctpop" ||
      Monitor.isFrexp name || Monitor.isSincos name || isReplayApproxExt name
  | _ => false

def alwaysApprox (folds : Eval.Opnd → Bool) (r : Option ApproxRules.ARule) (op : Eval.POp) : Bool :=
  coarseApprox op || match r, op with
    | some .always, .fbin o _ .float a _ => o == .fdiv && folds a
    | some .always, _ => true
    | _, _ => false

def approxNotes (p : Eval.Prog) (tab : Option (Bool × Bool × Bool) := none) (rcp : Bool := false) : Eval.Prog :=
  { p with fns := p.fns.map fun f =>
    let (rs, folds) := ApproxRules.rules f
    let f := if rcp then FastDiv.mark folds f else f
    let dec := match tab with | some (ftz, hasExp2, tableFtz) => MathTab.decided ftz f hasExp2 tableFtz | none => #[]
    { f with code := f.code.mapIdx fun pc i =>
      let isFastDiv := rcp && match i.op with | .fbin .fdiv fl .float _ _ => fl.contains FastDiv.fastFlag | _ => false
      if isFastDiv then { i with note := i.note ||| noteUnknown }
      else if dec.getD pc false then { i with note := i.note &&& ~~~Eval.noteApprox }
      else if tab.isSome && (match i.op with | .ext n _ _ => n.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" | _ => false) then i
      else if alwaysApprox folds rs[pc]? i.op then { i with note := i.note ||| Eval.noteApprox }
      else if valueApprox i.op then { i with note := i.note ||| noteUnknown }
      else i } }

def anyLane (q : Val → Bool) : Val → Bool
  | .vec es => es.attach.any fun ⟨e, _⟩ => anyLane q e
  | v => q v

def arithNaN : Val → Bool
  | .flt k b => Sem.Float.isNaN k b && (k == .double || b &&& Sem.Float.absMask k == Sem.Float.qnan k)
  | _ => false

def nanPoison : Val → Val :=
  mapValLeaves fun v => match v with | .flt k b => if arithNaN (.flt k b) then .poison (.float k) else v | _ => v

/-- Primitives `o` with the value-dependent approximate results poison (see above). -/
def approxOps {P : Type} (o : Ops P) (poisonOf : Ty → Option Val) (nanStores : Bool := true) : Ops P :=
  let unknown (t : Ty) : R Val := match poisonOf t with
    | some u => pure u
    | none => throw (.unsupported "an approximate value of a type without poison")
  { o with
    ibin := fun op fl lane x y => do
      let r ← o.ibin op fl lane x y
      match op, lane, x with
      | .udiv, .int w, .int _ v | .urem, .int w, .int _ v =>
        if (w == 32 || w == 64) && ApproxRules.udivWrongFrom ≤ v && v < ApproxRules.two32 then
          pure (.poison lane)
        else pure r
      | _, _, _ => pure r
    fbin := fun op fl k x y => do
      let r ← o.fbin op fl k x y
      match k, x, y, Concrete.fbinOf op with
      | .float, .flt _ a, .flt _ b, some f =>
        if Sem.Float.isSub .float a || Sem.Float.isSub .float b ||
            Sem.Float.isSub .float (Sem.Float.binop f .float false a b).bits then pure (.poison (.float .float))
        else pure r
      | _, _, _, _ => pure r
    bitcast := fun src dst x => do
      let r ← o.bitcast src dst x
      if anyLane arithNaN x then unknown dst else pure r
    store := fun pm ty v ptr al => o.store pm ty (if nanStores then nanPoison v else v) ptr al
    call := fun ctx name rty args m => do
      let (r, m') ← o.call ctx name rty args m
      let zero : Val → Bool := fun | .int w 0 => w == 16 || w == 32 | _ => false
      let ones : Val → Bool := fun
        | .int w v => v == (if w ≥ 64 then UInt64.ofNat (2 ^ 64 - 1) else (1 <<< w.toUInt64) - 1)
        | _ => false
      if r.isSome && ((hasSub name "mad_sat" && (args.extract 0 2).any (anyLane zero)) ||
          ((hasSub name "popcount" || hasSub name "ctpop") && (args[0]?).any (anyLane ones))) then
        pure (some (← unknown rty), m')
      else if r.isSome && Monitor.isFrexp name && (args[0]?).any Monitor.frexpNonNormal then
        let ety := match (args[0]? : Option Val) with
          | some (.vec es) => Ty.vec es.size (.int 32)
          | _ => Ty.int 32
        let m'' ← match (args[1]? : Option Val), poisonOf ety with
          | some p@(.ptr 0 _), some pz => o.store m' ety pz p none
          | _, _ => pure m'
        pure (some (← unknown rty), m'')
      else if r.isSome && Monitor.isSincos name then
        let pz ← unknown rty
        let m'' ← match (args[1]? : Option Val) with
          | some (.ptr as q) => if as == 0 || as == 4 then o.store m' rty pz (.ptr as q) none else pure m'
          | _ => pure m'
        pure (some pz, m'')
      else pure (r, m') }

/-- Event `e` with the NaN of a store's value poison, and whether it had any. -/
def storeNanPoison (e : ThreadEvent) : ThreadEvent × Bool :=
  match e with
  | .store ty v ptr al line =>
    if anyLane arithNaN v then (.store ty (nanPoison v) ptr al line, true)
    else (e, false)
  | _ => (e, false)

/-! ## Dropped stores, thread state, aliasing, stored pointers, and `simdgroup_matrix` -/

def wildStore (f : Fault) (ptr : Val) : Bool :=
  f matches .poisonUse "address" && (match ptr with | .poison (.ptr _ as) => as != 0 | _ => false)

def wildAt {P : Type} (p : Eval.Prog) (th : GroupEval.Th P) (f : Fault) : Bool :=
  match ((p.fns.getD th.t.fn default).code.getD th.t.pc default).op with
  | .store _ _ ptr _ => wildStore f (Eval.fetch th.t.regs ptr) | _ => false

def droppedAt {P : Type} (p : Eval.Prog) (th : GroupEval.Th P) (e : ThreadEvent) : Bool :=
  match e with
  | .store .. => true
  | .fault .. => (((p.fns.getD th.t.fn default).code.getD th.t.pc default).op matches .store ..)
  | _ => false

def unknownLoads {P : Type} (o : Ops P) (poisonOf : Ty → Option Val) : Ops P :=
  { o with
    load := fun pm ty v al => do
      let _ ← o.load pm ty v al
      match poisonOf ty with
      | some u => pure u
      | none => throw (.unsupported "a load of memory a dropped store may have written")
    call := fun ctx name rty args m =>
      if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" ||
          name.startsWith "air.simdgroup_matrix_8x8_load" then
        throw (.unsupported "a call reading memory a dropped store may have written")
      else o.call ctx name rty args m }

def unknownMemAt (unk : Nat → Bool) (poisonOf : Ty → Option Val) (e : ThreadEvent) : Option (Except String Val) :=
  let hit : Val → Bool | .ptr _ q => unk q.alloc | _ => false
  match e with
  | .load ty ptr _ _ =>
    if !hit ptr then none else some (match poisonOf ty with
      | some u => .ok u | none => .error "a load of memory a dropped store may have written")
  | .call _ _ args _ => if args.any hit then some (.error "a call on memory a dropped store may have written") else none
  | _ => none

def unknownAtomic (unk : Nat → Bool) : ThreadEvent → Bool
  | .atomic _ _ (.ptr _ q) _ _ => unk q.alloc | _ => false

structure TensorWait where
  name : String
  rty : Ty
  args : Array Val
  line : Nat
  isRun : Bool
  whole : Bool
  scopeN : Nat

structure RTh (P : Type) where
  th : GroupEval.Th P
  idx : Nat
  past : Array (Fault × Nat) := #[]
  chose : Bool := false
  undefShared : Bool := false
  dropped : Bool := false
  nanExact : Bool := false
  seen : Nat := 0
  hits : Nat := 0
  marks : Nat := 0
  ivs : Std.HashMap Nat SpecUlp.Interval := {}
  orders : Nat := 0
  devOrders : Nat := 0
  tens : Option TensorWait := none
  tscope : Option (Nat × Nat × Nat) := none
  tuniform : Option (Nat × Bool) := none
  sgbar : Array Nat := #[]
  sgSync : Bool := false
  texEpoch : Nat := 0
  texEvs : Array Texture.TexEvent := #[]
  texUnknown : Bool := false
  texChose : Bool := false

instance {P : Type} [Inhabited P] : Inhabited (RTh P) := ⟨{ th := default, idx := 0 }⟩

def RTh.markChose {P : Type} (rt : RTh P) (c : Bool := true) : RTh P :=
  if c then { rt with chose := true, texChose := true } else rt

def choices {P : Type} (ths : Array (RTh P)) (notes : Array Group.Note) : Option String :=
  if ths.any (·.th.t.notes &&& Eval.noteUndef != 0) then some "a thread chose a value for undef"
  else if ths.any (·.th.t.notes &&& Eval.noteApprox != 0) then some "a thread computed an approximate value"
  else if ths.any (fun r => !r.th.inactive.isEmpty || !r.th.approx.isEmpty) then
    some "a collective read an inactive lane or was not computed"
  else if ths.any (·.undefShared) then
    some "a thread stored undef to shared or device memory or passed it to the scheduler (kept as zero bytes)"
  else if ths.any (!·.th.uninit.isEmpty) then
    some "a thread read shared bytes never written, or an atomic read bytes not initialised"
  else if notes.any (!· matches .exitBeforeBarrier ..) then some "the threads diverged at barriers or collectives"
  else none

inductive After (P : Type) where
  | cont (th : GroupEval.Th P) (chose : Bool)
  | exit
  | select (th : GroupEval.Th P)
  | stop

def accessFault : Fault → Bool | .oob .. | .nullDeref _ | .dead .. | .constWrite .. => true | _ => false
def divFault : Fault → Bool | .divByZero | .divOverflow | .poisonUse "divisor" => true | _ => false

def undefPoison : Val → Val := mapValLeaves fun | .undef t => .poison t | v => v

def storeUndefPoison : ThreadEvent → ThreadEvent × Bool
  | e@(.store ty v ptr al line) => if deepUndef v then (.store ty (undefPoison v) ptr al line, true) else (e, false)
  | e => (e, false)

def atomicAccess {P M : Type} (probe : Ptr → Nat → Bool → Option Fault) (e : ThreadEvent) :
    Group.Yield (GroupEval.Th P) M → Option Fault
  | .atomic l n .. =>
    if !(e matches .atomic ..) || l.space == 0 then none
    else (probe ⟨l.alloc, l.off⟩ n (GroupEval.atomicWrites e)).filter accessFault
  | .fault f _ _ => if e matches .atomic .. && accessFault f then some f else none
  | _ => none

def pastAtomic {P : Type} (p : Eval.Prog) (poisonOf : Ty → Option Val) (th : GroupEval.Th P) :
    Option (GroupEval.Th P) :=
  let ins := (p.fns.getD th.t.fn default).code.getD (th.t.pc - 1) default
  let ty? : Option Ty := match ins.op with
    | .atomicrmw _ _ ty .. | .cmpxchg _ _ _ ty .. | .sync (.atomic _) ty .. => some ty | _ => none
  match ty? with
  | some .void => some (GroupEval.resumed th none)
  | some ty => (poisonOf ty).map fun u => GroupEval.resumed th (some u)
  | none => none

def aliasLoc (al : Array Alias) (l : Group.Loc) (n : Nat) : Group.Loc :=
  match al.find? (·.view == l.alloc) with
  | some a => if 0 ≤ l.off ∧ l.off + n ≤ a.size then ⟨if l.space ≥ 4 then a.space + 4 else a.space, a.base, a.at_ + l.off⟩ else l
  | none => l

def aliasPtr (al : Array Alias) (p : Ptr) (n : Nat) : Ptr :=
  match al.find? (·.view == p.alloc) with
  | some a => if 0 ≤ p.off ∧ p.off + (n : Int) ≤ (a.size : Int) then ⟨a.base, (a.at_ : Int) + p.off⟩ else p
  | none => p

def aliasMem {M : Type} (al : Array Alias) (mm : Group.Mem M) : Group.Mem M :=
  if al.isEmpty then mm else
  { load := fun m l n => mm.load m (aliasLoc al l n) n
    store := fun m l bs => mm.store m (aliasLoc al l bs.size) bs }

def aliasItem (al : Array Alias) : Race.Item → Race.Item
  | .acc a => .acc { a with loc := aliasLoc al a.loc a.size }
  | it => it

def attachScopes (its : Array Race.Item) (sev : Array Group.SyncEv) (syncTrunc : Bool) : Array Race.Item :=
  if syncTrunc then its else
  let accs := sev.filterMap fun | .acc tg th line loc size _ atomic _ _ sc _ => some (tg, th, line, loc, size, atomic, sc) | _ => none
  (its.foldl (fun (out, k) it => match it with
    | .bar g fl => (out.push (.bar g fl), k)
    | .acc a => match accs[k]? with
      | some (tg, th, line, loc, size, atomic, sc) =>
        if tg == a.tg && th == a.th && line == a.line && loc == a.loc && size == a.size && atomic == a.atomic then
          (out.push (.acc { a with scope := if atomic then sc else 2 }), k + 1)
        else (out.push (.acc a), k)
      | none => (out.push (.acc a), k)) (Array.mkEmpty its.size, 0)).1

def rmwLinesOf (p : Eval.Prog) : Std.HashSet Nat :=
  p.fns.foldl (fun s fn => fn.code.foldl (fun s ins =>
    let isRmw := match ins.op with
      | .atomicrmw .. | .cmpxchg .. => true
      | .sync (.atomic name) .. =>
        !GroupEval.isCoherentLoad name && !GroupEval.isCoherentStore name &&
          (let op := (name.splitOn ".")[3]?.getD ""; op != "load" && op != "store")
      | _ => false
    if isRmw then s.insert ins.line else s) s) {}

def syncItemOf (al : Array Alias) (rmwLines : Std.HashSet Nat := {}) : Group.SyncEv → SyncRace.SyncItem
  | .acc tg th line loc size write atomic val ord sc isRmw =>
    .acc { tg, th, line, loc := aliasLoc al loc size, size, write, atomic, val, via := loc.alloc,
           scope := if atomic then sc else 2 } ord
      (SyncRace.SyncScope.fromNat sc) (isRmw || (atomic && write && rmwLines.contains line))
  | .fence tg th ord sc flags => .fence tg th ord (SyncRace.SyncScope.fromNat sc) flags
  | .bar tg flags part => .bar tg flags part
  | .sgBar tg sg flags isMemBar laneMask => .sgBar tg sg flags isMemBar laneMask

def memcpyStrictOps {P : Type} (o : Ops P) : Ops P :=
  { o with
    call := fun ctx name rty args m =>
      if name.startsWith "llvm.memcpy" then
        match (args[0]? : Option Val), (args[1]? : Option Val), GroupEval.natArg args[2]? with
        | some (.ptr _ dst), some (.ptr _ src), some n =>
          if Concrete.rangesOverlap dst.alloc dst.off src.alloc src.off n then
            .error (.poisonUse "overlapping llvm.memcpy")
          else o.call ctx name rty args m
        | _, _, _ => o.call ctx name rty args m
      else o.call ctx name rty args m }

def slotOver (slots : Array (Nat × Nat × ByteArray)) (q : Ptr) (n : Nat) : Bool :=
  slots.any fun s => q.alloc == s.1 && q.off < ((s.2.1 + 8 : Nat) : Int) && (s.2.1 : Int) < q.off + n

def slotStart (slots : Array (Nat × Nat × ByteArray)) (q : Ptr) : Bool :=
  slots.any fun s => q.alloc == s.1 && q.off == (s.2.1 : Int)

def slotHolder (slots : Array (Nat × Nat × ByteArray)) : Val → Bool
  | .ptr _ q => slots.any (·.1 == q.alloc) | _ => false

def slotBytes (slots : Array (Nat × Nat × ByteArray)) (q : Ptr) (n : Nat) : Option ByteArray :=
  (slots.find? fun s => q.alloc == s.1 && (s.2.1 : Int) ≤ q.off && q.off + n ≤ ((s.2.1 + 8 : Nat) : Int)).map
    fun s => s.2.2.extract (q.off.toNat - s.2.1) (q.off.toNat - s.2.1 + n)

def slotAt (cd : GroupEval.Codec) (poisonOf : Ty → Option Val) (slots : Array (Nat × Nat × ByteArray))
    (e : ThreadEvent) : Option (Except String Val) :=
  match e with
  | .load ty (.ptr _ q) _ _ =>
    if !slotOver slots q (cd.size ty) then none
    else if ty matches .ptr .. && slotStart slots q then none
    else some (match (if ty matches .ptr .. then none else slotBytes slots q (cd.size ty)).bind
        (fun bs => (cd.dec ty bs).toOption), poisonOf ty with
      | some v, _ => .ok v | none, some u => .ok u | none, none => .error "a load of a pointer the host stored")
  | .store ty _ (.ptr _ q) _ _ =>
    if slotOver slots q (cd.size ty) then some (.error "a store to a pointer the host stored") else none
  | .atomic _ _ ptr _ _ =>
    if slotHolder slots ptr then some (.error "an atomic on memory holding pointers the host stored") else none
  | .call _ _ args _ =>
    if args.any (slotHolder slots) then some (.error "a call on memory holding pointers the host stored") else none
  | _ => none

def mmaName : String := "air.simdgroup_matrix_8x8_multiply_accumulate"
def matrixStore : String := "air.simdgroup_matrix_8x8_store"

def mmaLines (mod : IR.Module) : Std.HashSet Nat :=
  mod.functions.foldl (fun s f => f.blocks.foldl (fun s b => b.instrs.foldl (fun s i =>
    match i.op with | .call c .. => if c.startsWith mmaName then s.insert i.line else s | _ => s) s) s) {}

def unknownElem : Val → Val | .flt k _ => .poison (.float k) | e => e

def mmaUnknown (o : Group.Out) : Group.Out :=
  match o.val with
  | .vec es => { o with val := .vec (es.mapIdx fun i e => if i < 2 then unknownElem e else e) }
  | _ => o

def matrixUndef (args : Array Val) : Bool :=
  match (args[0]? : Option Val) with
  | some (.vec es) => (es.extract 0 2).any deepUndef || (args.extract 1 args.size).any deepUndef
  | _ => args.any deepUndef

def matrixPoisonStore {P : Type} (cd : GroupEval.Codec) (th : GroupEval.Th P) (e : ThreadEvent) :
    Option (List (Group.Loc × ByteArray)) :=
  match e with
  | .call name _ args _ =>
    if !name.startsWith matrixStore then none else
    match (args[0]? : Option Val) with
    | some (.vec es) =>
      if !(es.extract 0 2).any deepPoison then none else do
      let ety ← es[0]? >>= Group.leafTy
      let n := cd.size ety; let p := args[1]?.getD default
      let (d0, d1) ← (Group.matOffsets (th.t.ctx.tidx % Group.SIMD) n (args.extract 2 args.size)).toOption
      let one (d : Int) (k : Nat) : Option (List (Group.Loc × ByteArray)) :=
        match GroupEval.locAt cd (GroupEval.offsetPtr p d) n true, cd.enc ety (es.getD k default) with
        | .ok l, .ok bs => if l.space != 3 then some (GroupEval.storesOf l n bs) else none | _, _ => none
      pure ((← one d0 0) ++ (← one d1 1))
    | _ => none
  | _ => none

def uninitPoison (n : Nat) (bs : ByteArray) : ByteArray :=
  if n < bs.size then
    bs.extract 0 n ++ ⟨(bs.extract n bs.size).data.map fun x => if x == stUninit then stPoison else x⟩
  else bs

structure Hooks where
  load : Nat → Nat → Nat → ByteArray → ByteArray := fun _ _ _ bs => bs
  coll : Nat → Nat → Group.Out → Group.Out := fun _ _ o => o
  watch : Nat → ThreadEvent → Nat := fun _ _ => 0
  unknownAt : Nat → Bool := fun _ => false
  loadAt : Nat → Nat → Group.Loc → Nat → ByteArray → ByteArray := fun _ _ _ _ bs => bs
  tex : ThreadEvent → Option Texture.Answer := fun _ => none
  texEv : ThreadEvent → Option (Option (Nat × Array Nat × Nat × Nat × Bool × Option ByteArray × Bool)) := fun _ => none
  uninitUnknown : Bool := false
  tprios : Std.HashMap Nat Nat := {}
  privMisaligned : Option (Nat × Nat × Nat) := none
  fcDefined : Std.HashMap Nat Bool := {}
  rtHandles : Std.HashSet Nat := {}
  alias : Array Alias := #[]
  inexactHeapAlias : Bool := false
  ibW : Nat := 0
  ibH : Nat := 0

def atomicStore : ThreadEvent → Bool
  | .atomic (.air name) .. => GroupEval.isCoherentStore name || (name.splitOn ".")[3]? == some "store"
  | _ => false

def notedAtomic {P M : Type} : Group.Yield (GroupEval.Th P) M → Group.Yield (GroupEval.Th P) M
  | .atomic l n u o sc line th k => .atomic l n u o sc line th fun th bs =>
    let th := k th bs
    if n < bs.size && (bs.extract n bs.size).data.any (· != stInit) then { th with uninit := th.uninit.push line } else th
  | y => y

def liftY {P M : Type} (hk : Hooks) (rt : RTh P) : Group.Yield (GroupEval.Th P) M → Group.Yield (RTh P) M
  | .load l n line s k => .load l n line { rt with th := s } fun r bs =>
    let bs := hk.load r.idx line n bs
    let u := hk.uninitUnknown && n < bs.size && anyEq bs n stUninit n
    { r.markChose u with th := k r.th (hk.loadAt r.idx line l n (if u then uninitPoison n bs else bs)) }
  | .store l b line s => .store l b line { rt with th := s }
  | .atomic l n u o sc line s k =>
    let rt := if o == .monotonic then rt
      else { rt with orders := rt.orders + 1, devOrders := if sc ≤ 1 then rt.devOrders else rt.devOrders + 1 }
    .atomic l n u o sc line { rt with th := s } fun r bs => { r with th := k r.th bs }
  | .fence fl o sc s =>
    .fence fl o sc { rt with th := s, orders := rt.orders + 1, devOrders := if sc ≤ 1 then rt.devOrders else rt.devOrders + 1 }
  | .coll site prio c args s k =>
    .coll site prio c args { rt with th := s } fun r o =>
      if hk.unknownAt site then { r.markChose with th := k r.th (hk.coll r.idx site (mmaUnknown o)) }
      else { r with th := k r.th (hk.coll r.idx site o) }
  | .barrier site prio fl s => .barrier site prio fl { rt with th := s }
  | .spin l v line s => .spin l v line { rt with th := s }
  | .done s => .done { rt with th := s }
  | .fault f line s => .fault f line { rt with th := s }

section
variable {P M : Type} (ops : Ops P) (p : Eval.Prog) (cd : GroupEval.Codec) (cap : Nat)
  (poisonOf : Ty → Option Val) (probe : Ptr → Nat → Bool → Option Fault)
  (want : Nat → Nat → Fault → Bool) (unknownMem : Nat → Bool)
  (slots : Array (Nat × Nat × ByteArray)) (ga : Array GA) (hk : Hooks)

def skip (th : GroupEval.Th P) (v : Option Val) : GroupEval.Th P :=
  let t := th.t
  let ins := (p.fns.getD t.fn default).code.getD t.pc default
  { th with t := { t with pc := t.pc + 1, regs := match v with | some x => t.regs.setIfInBounds ins.dst x | none => t.regs } }

def afterFault (th : GroupEval.Th P) (f : Fault) : After P :=
  let t := th.t
  let ins := (p.fns.getD t.fn default).code.getD t.pc default
  match ins.op with
  | .load ty .. =>
    if accessFault f || f matches .poisonUse "address" then
      match poisonOf ty with | some u => .cont (skip p th (some u)) true | none => .stop
    else .stop
  | .store .. =>
    if accessFault f then .cont (skip p th none) false
    else if wildAt p th f then .cont (skip p th none) true
    else .stop
  | .ibin _ _ lane a _ =>
    if divFault f then
      let u := match Eval.fetch t.regs a with | .vec es => Val.vec (es.map fun _ => .poison lane) | _ => .poison lane
      .cont (skip p th (some u)) true
    else .stop
  | .fault .unreachable => if f matches .unreachable then .exit else .stop
  | .ext name _ _ =>
    if (f matches .nullDeref false && (name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call")) ||
        (f matches .unsupported "air.discard_fragment" && Render.isDiscardFragment name) then .exit else .stop
  | .condbr .. =>
    if f matches .poisonUse "branch condition" then
      match PoisonBranch.merge ops p t th.pm noteSpecUlp with | some t' => .select { th with t := t' } | none => .stop
    else .stop
  | _ => .stop

def sharedAfter (th : GroupEval.Th P) (e : ThreadEvent) : Option (Fault × After P) :=
  match e with
  | .load ty (.ptr _ q) _ _ => (probe q (cd.size ty) false).map fun f =>
    (f, if accessFault f then (poisonOf ty).map (fun u => .cont (GroupEval.resumed th (some u)) true) |>.getD .stop else .stop)
  | .store ty _ (.ptr _ q) _ _ => (probe q (cd.size ty) true).map fun f =>
    (f, if accessFault f then .cont (GroupEval.resumed th none) false else .stop)
  | _ => none

private def privCopyBytes (th : GroupEval.Th P) (name : String) (args : Array Val) : Option (Nat × Val × Val) :=
  let (dst, src) := (args[0]?.getD default, args[1]?.getD default)
  if (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove") && GroupEval.isShared dst && !GroupEval.isShared src then
    (GroupEval.natArg args[2]?).bind fun n => (ops.load th.pm (GroupEval.bytesTy n) src none).toOption.map (n, dst, ·)
  else none

def storesUndef (th : GroupEval.Th P) : ThreadEvent → Bool
  | .store _ v _ _ _ => deepUndef v
  | .atomic _ _ _ vals _ | .barrier _ vals _ _ | .fence _ vals _ => vals.any deepUndef
  | .call name _ args _ =>
    (if name.startsWith matrixStore then matrixUndef args else args.any deepUndef) ||
    (privCopyBytes ops th name args).any fun (_, _, v) => deepUndef v
  | _ => false

def copyUndefPoison (th : GroupEval.Th P) (e : ThreadEvent) : ThreadEvent × Bool :=
  match e with
  | .call name _ args line =>
    match privCopyBytes ops th name args with
    | some (n, dst, v) => if deepUndef v then (.store (GroupEval.bytesTy n) (undefPoison v) dst none line, true) else (e, false)
    | none => (e, false)
  | _ => (e, false)

def poisonStore : ThreadEvent → Option (List (Group.Loc × ByteArray))
  | .store ty v ptr _ _ =>
    if !deepPoison v then none else
    match GroupEval.locAt cd ptr (cd.size ty) true, cd.enc ty v with
    | .ok l, .ok bs => if l.space != 3 then some (GroupEval.storesOf l (cd.size ty) bs) else none
    | _, _ => none
  | _ => none

def tensorPrios (mod : IR.Module) : Std.HashMap Nat Nat := Id.run do
  let isRunOp : Op → Bool | .call c .. => c.startsWith (Tensor.MM ++ "run") || c.startsWith (Tensor.CONV ++ "run_") | _ => false
  let mut m : Std.HashMap Nat Nat := {}
  for f in mod.functions do
    if !f.blocks.any (fun b => b.instrs.any (fun i => isRunOp i.op)) then continue
    let mut labels : Std.HashMap String Nat := {}
    for h : bi in [0:f.blocks.size] do labels := labels.insert f.blocks[bi].label bi
    let rpo := Eval.rpoOf (f.blocks.map fun b => ((b.instrs.back?.map (Eval.succLabels ·.op)).getD []).filterMap labels.get?)
    for h : bi in [0:f.blocks.size] do
      let rp := rpo.getD bi 0
      for i in f.blocks[bi].instrs do if isRunOp i.op then m := m.insert i.line (Eval.prioOf rp i.line)
  return m

def tensorCallOf {P : Type} (p : Eval.Prog) (ga : Array GA) (th : GroupEval.Th P) :
    ThreadEvent → Option (String × Ty × Array Val × Nat × GroupEval.Th P)
  | .call name rty args line => if Tensor.isTensor name then some (name, rty, args, line, th) else none
  | .fault (.unsupported _) line =>
    let t := th.t
    let ins := (p.fns.getD t.fn default).code.getD t.pc default
    match ins.op with
    | .ext name rty opnds =>
      if Tensor.isTensor name then
        some (name, rty, opnds.map fun o => gaPtr ga (Eval.fetch t.regs o), line, { th with t := { t with pc := t.pc + 1, pending := ins.dst } })
      else none
    | _ => none
  | _ => none

def watchRTh {P : Type} (hk : Hooks) (rt : RTh P) (e : ThreadEvent) : RTh P :=
  match hk.watch rt.idx e with
  | 0 => rt
  | 1 => { rt with seen := rt.seen + 1 }
  | 3 => { rt with marks := rt.marks + 1 }
  | _ => { rt with seen := rt.seen + 1, hits := rt.hits + 1 }

/-- Outgoing CFG edges of a terminator `POp`. -/
def edgeList : Eval.POp → List Eval.Edge
  | .br e => [e]
  | .condbr _ t f => [t, f]
  | .switch _ d cs => d :: cs.toList.map (·.2)
  | _ => []

/-- Whether byte address `addr` for an access of type `ty` violates alignment `align` (a vector
access whose elements are naturally aligned is not counted). -/
def isMisalignedAddr (cd : GroupEval.Codec) (ty : Ty) (addr : Int) (align : Nat) : Bool :=
  let elem : Int := match ty with | .vec _ e => cd.size e | _ => 0
  addr % align != 0 && !(0 < elem && elem < align && addr % elem == 0)

def runEventSpecUlp {P : Type} (ops : Ops P) (q : Eval.Prog) (ftz : Bool) (fuel : Nat)
    (t0 : Eval.Thread) (pm0 : P) (ivs0 : Std.HashMap Nat SpecUlp.Interval) :
    ThreadEvent × Eval.Thread × P × Bool × Std.HashMap Nat SpecUlp.Interval := Id.run do
  let mut t := t0; let mut pm := pm0; let mut u := false; let mut ivs := ivs0; let mut k := fuel
  while k > 0 do
    k := k - 1
    let ins := (q.fns.getD t.fn default).code.getD t.pc default
    let ivOf : Eval.Opnd → Option SpecUlp.Interval
      | .reg r => ivs.get? r |>.orElse fun _ => match Eval.fetch t.regs (.reg r) with | .flt fk b => SpecUlp.point fk b | _ => none
      | .const (.flt fk b) => SpecUlp.point fk b
      | _ => none
    let hasIv : Eval.Opnd → Bool | .reg r => ivs.contains r | .const _ => false
    let commit (v : Val) (iv? : Option SpecUlp.Interval) (u' : Bool := false) :=
      let regs' := if ins.dst != 0 then t.regs.setIfInBounds ins.dst v else t.regs
      let ivs' := if ins.dst != 0 then (match iv? with | some iv => ivs.insert ins.dst iv | none => ivs.erase ins.dst) else ivs
      ({ t with pc := t.pc + 1, regs := regs', steps := t.steps + 1 }, u', ivs')
    let evalFptoi (signed : Bool) (w : Nat) (x : Eval.Opnd) :=
      if !hasIv x then none else (ivOf x).bind (SpecUlp.fptoiIv signed w) |>.map fun bits => commit (.int w bits) none
    let binIv {α} (x y : Eval.Opnd) (f : SpecUlp.Interval → SpecUlp.Interval → Option α) :=
      if !(hasIv x || hasIv y) then none else (ivOf x).bind fun ix => (ivOf y).bind (f ix)
    if ins.note &&& noteSpecUlp != 0 then
      if let .ext name rty args := ins.op then
        let vals := args.map (Eval.fetch t.regs)
        let iv? := if vals.any (fun v => deepPoison v || deepUndef v) then none
          else SpecUlp.evalCall name ftz rty vals (ins.note &&& Eval.noteFastMath != 0)
        let (t', u', ivs') := commit (Val.poison rty) iv? iv?.isNone
        t := t'; u := u || u'; ivs := ivs'; continue
    let handled : Option (Eval.Thread × Bool × Std.HashMap Nat SpecUlp.Interval) :=
      if ivs.isEmpty then none else
      match ins.op with
      | .fneg _ fk x =>
        if !hasIv x then none else (ivOf x).bind SpecUlp.fnegIv |>.map fun iv => commit (.poison (.float fk)) (some iv)
      | .fbin op fl fk x y =>
        binIv x y (fun ix iy => SpecUlp.fbinIv op ftz ix iy fl) |>.map fun iv => commit (.poison (.float fk)) (some iv)
      | .fcmp pred _ _ x y =>
        binIv x y (SpecUlp.fcmpIv pred) |>.map fun bres => commit (.int 1 (if bres then 1 else 0)) none
      | .cast op _ (.float _) (.int w) x _ =>
        if op == .fptosi || op == .fptoui then evalFptoi (op == .fptosi) w x else none
      | .ext name rty args =>
        match SpecUlp.airConvertInt? name, rty, args.toList with
        | some (signed, w), .int w', [x] => if w == w' then evalFptoi signed w x else none
        | _, .float fk, [xa, xb, xc] =>
          if !SpecUlp.isFmaName name || !(hasIv xa || hasIv xb || hasIv xc) then none else
          (ivOf xa).bind fun ia => (ivOf xb).bind fun ib => (ivOf xc).bind fun ic =>
            (SpecUlp.fmaIv ftz ia ib ic).map fun iv => commit (.poison (.float fk)) (some iv)
        | _, _, _ => none
      | _ => none
    if let some (t', u', ivs') := handled then t := t'; u := u || u'; ivs := ivs'; continue
    let clearIvs (m : Std.HashMap Nat SpecUlp.Interval) :=
      if m.isEmpty then m
      else if ins.op matches .call .. || ins.op matches .ret .. ||
          (match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false) then {}
      else
        let m1 := if ins.dst != 0 then m.erase ins.dst else m
        (edgeList ins.op).foldl (fun acc e => e.moves.foldl (fun a (d, _) => a.erase d) acc) m1
    match Eval.step ops q unknownHook t pm u with
    | .next t' pm' u' =>
      let fellBack := !ivs.isEmpty && ins.dst != 0 && (t'.regs[ins.dst]?.any deepPoison)
      t := t'; pm := pm'; u := u' || fellBack; ivs := clearIvs ivs
    | .stop e t' pm' u' => return (e, t', pm', u', clearIvs ivs)
  return (.fault .budget 0, t, pm, u, ivs)

def runEventPrivMis {P : Type} (ops : Ops P) (q : Eval.Prog) (cd : GroupEval.Codec)
    (watchLine align fuel : Nat) (t0 : Eval.Thread) (pm0 : P) :
    ThreadEvent × Eval.Thread × P × Bool × Nat × Nat := Id.run do
  let mut t := t0; let mut pm := pm0; let mut u := false; let mut seen := 0; let mut hits := 0; let mut k := fuel
  while k > 0 do
    k := k - 1
    let ins := (q.fns.getD t.fn default).code.getD t.pc default
    let privAccess : Option (Ty × Int × Nat) :=
      if ins.line != watchLine || 16 < align then none
      else match ins.op with
        | .load ty a (some al) | .store ty _ a (some al) =>
          if al != align then none else match Eval.fetch t.regs a with | .ptr 0 ptr => some (ty, ptr.off, al) | _ => none
        | _ => none
    match Eval.step ops q unknownHook t pm u with
    | .next t' pm' u' =>
      if let some (ty, off, al) := privAccess then
        seen := seen + 1; if isMisalignedAddr cd ty off al then hits := hits + 1
      t := t'; pm := pm'; u := u'
    | .stop e t' pm' u' => return (e, t', pm', u', seen, hits)
  return (.fault .budget 0, t, pm, u, seen, hits)

/-- Thread `rt` up to its next scheduler request (`GroupEval.next`), going past faults unless `want` stops there. -/
def rgo (q : Eval.Prog) (hasSpecUlp : Bool := false) : Nat → RTh P → Group.Yield (RTh P) M
  | 0, rt => .fault .budget 0 rt
  | k + 1, rt =>
    let cont := rgo q hasSpecUlp k
    let handleAtomic (rt : RTh P) (e : ThreadEvent) (line : Nat) (y : Group.Yield (GroupEval.Th P) M) :
        Group.Yield (RTh P) M :=
      match atomicAccess probe e y, pastAtomic p poisonOf rt.th with
      | some f, some th =>
        if want rt.idx line f then .fault f line rt
        else cont { rt.markChose with th, past := rt.past.push (f, line), dropped := true }
      | none, some th =>
        if unknownAtomic unknownMem e then cont { rt.markChose with th }
        else liftY hk rt (if atomicStore e then y else notedAtomic y)
      | _, _ => liftY hk rt (if atomicStore e then y else notedAtomic y)
    if rt.th.spinning then liftY hk rt (notedAtomic (GroupEval.next (M := M) ops p cd cap rt.th)) else
    match rt.th.stage with
    | .run =>
      let budget := (match rt.th.stepCap with | some c => min c cap | none => cap) - rt.th.t.steps
      let (e, t, pm, u, ivs', pSeen, pHits) :=
        match hk.privMisaligned.filter (fun (witIdx, _, _) => rt.idx == witIdx && !hasSpecUlp) with
        | some (_, wLine, wAlign) =>
          let (e, t, pm, u, ps, ph) := runEventPrivMis ops q cd wLine wAlign budget rt.th.t rt.th.pm
          (e, t, pm, u, rt.ivs, ps, ph)
        | none =>
          if hasSpecUlp then
            let (e, t, pm, u, ivs') := runEventSpecUlp ops q cd.ftz budget rt.th.t rt.th.pm rt.ivs
            (e, t, pm, u, ivs', 0, 0)
          else
            let (e, t, pm, u) := Eval.runEvent ops q unknownHook budget rt.th.t rt.th.pm false
            (e, t, pm, u, rt.ivs, 0, 0)
      let e := gaEvent ga e
      let rt := rt.markChose u
      let rt := watchRTh hk { rt with th := { rt.th with t, pm }, ivs := ivs', seen := rt.seen + pSeen, hits := rt.hits + pHits } e
      let line := evLine e
      if let some (name, rty, args, tline, th) := tensorCallOf p ga rt.th e then
        if args.any deepUndef then .fault (.unsupported s!"undef tensor operand at line {tline}") tline rt
        else if args.any deepPoison then .fault (.unsupported s!"poison tensor operand at line {tline}") tline rt
        else
        let conv := name.startsWith (Tensor.CONV ++ "run_")
        if !(conv || name.startsWith (Tensor.MM ++ "run")) then
          .fence 0 .monotonic 0 { rt with th, tens := some ⟨name, rty, args, tline, false, false, 0⟩ }
        else
          let ctx := th.t.ctx
          let ntg := ctx.dispatchTsz.x * ctx.dispatchTsz.y * ctx.dispatchTsz.z
          let sgs := (ntg + Tensor.SIMD - 1) / Tensor.SIMD
          let n := match Tensor.runScopeArg? name args with | some (.int _ b) => b.toNat | _ => 0
          let model := if conv then (Tensor.convRun? name args.size).isSome else (Tensor.runSlots name args.size).isSome
          if n > Tensor.SIMD && n % Tensor.SIMD == 0 && n / Tensor.SIMD != sgs then
            .fault (.unsupported "tensor-op-scope") tline { rt with th, tscope := some (tline, n / Tensor.SIMD, sgs) }
          else if !model then .fault (.unsupported s!"intrinsic {name}") tline { rt with th }
          else if n == 0 || n % Tensor.SIMD != 0 || ntg % Tensor.SIMD != 0 ||
              (n > Tensor.SIMD && ctx.tsz.x * ctx.tsz.y * ctx.tsz.z != n) || (conv && n != ntg) then
            .fault (.unsupported s!"tensor operation: run with a scope of {n} threads in a threadgroup of {ntg}") tline { rt with th }
          else
            .coll tline ((hk.tprios.get? tline).getD tline) { kind := .sync } #[]
              { rt with th, tens := some ⟨name, rty, args, tline, true, conv || n > Tensor.SIMD, n⟩ } (fun r _ => r)
      else
      let after : Option (Fault × After P) := match e with
        | .fault f _ => some (f, afterFault ops p poisonOf rt.th f)
        | _ => sharedAfter cd poisonOf probe rt.th e
      match after with
      | some (f, a) =>
        if want rt.idx line f then .fault f line rt else
        let gone := rt.past.push (f, line)
        match a with
        | .cont th c => cont { rt.markChose c with th, past := gone, dropped := rt.dropped || droppedAt p rt.th e }
        | .exit => .done { rt with past := gone }
        | .select th => cont { rt.markChose with th, ivs := {} }
        | .stop => .fault f line rt
      | none =>
        -- Handle special intrinsics: `air.is_function_constant_defined`, discard/mesh, raytracing handles.
        let specialCall : Option (Except String (Option (Option Val × Bool))) := match e with
          | .call name rty args _ =>
            if name.startsWith "air.is_function_constant_defined" then
              some (match (args[0]? : Option Val) with
                | some (.ptr _ q) => match hk.fcDefined.get? q.alloc with
                  | some b => .ok (some (some (.int 1 (if b then 1 else 0)), false))
                  | none => .error s!"{name}: unknown function constant"
                | _ => .error s!"{name}: operand")
            else if name == "air.discard_fragment" then
              some (if rty == .void then .ok none else .error s!"{name}: non-void render intrinsic")
            else if Render.isMeshIntrinsic name then
              some (if rty == .void then .ok (some (none, false)) else .error s!"{name}: non-void render intrinsic")
            else if Raytracing.isHandleCall name then
              some (do
                Raytracing.checkNoCustomIft hk.rtHandles name args
                if name.startsWith "air.reset_intersection_query." then pure (some (none, false))
                else match poisonOf rty with
                  | some pz => pure (some (some pz, true))
                  | none => throw s!"{name}: result type without poison")
            else if name.startsWith "air.store.implicit_imageblock." || name.startsWith "air.write_imageblock." then
              some (if rty == .void then .ok (some (none, true)) else .error s!"{name}: non-void intrinsic")
            else if name.startsWith "air.load.implicit_imageblock." || name == "air.imageblock_data" ||
                name.startsWith "air.imageblock_data." then
              some (if rty == .void then .ok (some (none, false))
                else match poisonOf rty with
                  | some pz => .ok (some (some pz, true))
                  | none => .error s!"{name}: approx result of type without poison")
            else if name == "air.get_imageblock_width" then
              some (match rty with
                | .int w =>
                  if hk.ibW > 0 && 1 ≤ w && w ≤ 64 then .ok (some (some (.int w (UInt64.ofNat hk.ibW &&& mask w)), false))
                  else match poisonOf rty with | some pz => .ok (some (some pz, true)) | none => .error s!"{name}: return type"
                | _ => match poisonOf rty with | some pz => .ok (some (some pz, true)) | none => .error s!"{name}: return type")
            else if name == "air.get_imageblock_height" then
              some (match rty with
                | .int w =>
                  if hk.ibH > 0 && 1 ≤ w && w ≤ 64 then .ok (some (some (.int w (UInt64.ofNat hk.ibH &&& mask w)), false))
                  else match poisonOf rty with | some pz => .ok (some (some pz, true)) | none => .error s!"{name}: return type"
                | _ => match poisonOf rty with | some pz => .ok (some (some pz, true)) | none => .error s!"{name}: return type")
            else if name.startsWith "air.get_imageblock_" then
              some (if rty == .void then .ok (some (none, false))
                else match poisonOf rty with
                  | some pz => .ok (some (some pz, true))
                  | none => .error s!"{name}: approx result of type without poison")
            else none
          | _ => none
        match specialCall with
        | some (.ok none) => .done rt
        | some (.ok (some (v, ch))) => cont { rt.markChose ch with th := GroupEval.resumed rt.th v }
        | some (.error w) => .fault (.unsupported w) line rt
        | none =>
        match hk.tex e with
        | some ans =>
          let rt := match hk.texEv e with
            | some (some (tidx, coord, lod, sl, write, val, isAtomic)) =>
              { rt with texEvs := rt.texEvs.push ⟨tidx, coord, lod, sl, write, rt.idx, line, rt.texEpoch, val, isAtomic⟩ }
            | some none => { rt with texUnknown := true }
            | none => rt
          match ans with
          | .now v u => cont { rt with th := GroupEval.resumed rt.th v, chose := rt.chose || u }
          | .load l n u f =>
            if unknownMem l.alloc then cont { rt with th := GroupEval.resumed rt.th (some u), chose := true } else
            .load l n line rt fun r bs => match f bs with
              | some v => { r with th := GroupEval.resumed r.th (some v) }
              | none => { r with th := GroupEval.resumed r.th (some u), chose := true }
          | .store l bs => .store l bs line { rt with th := GroupEval.resumed rt.th none }
          | .fail w => .fault (.unsupported w) line rt
        | none =>
        if let some r := (unknownMemAt unknownMem poisonOf e).orElse fun _ => slotAt cd poisonOf slots e then
          match r with
          | .ok u => cont { rt.markChose (deepPoison u) with th := GroupEval.resumed rt.th (some u) }
          | .error w => .fault (.unsupported w) line rt
        else
        let (e, uk) := storeUndefPoison e
        let (e, ck) := copyUndefPoison ops rt.th e
        let (e, nk) := if rt.nanExact then (e, false) else storeNanPoison e
        let rt := if storesUndef ops rt.th e then { rt with undefShared := true } else rt
        let (e, fk) := match e with
          | .call name _ args line =>
            if Monitor.isFrexp name && (args[0]?).any Monitor.frexpNonNormal then
              (ThreadEvent.fault (.unsupported "frexp of an infinity, NaN or denormal") line, true)
            else (e, false)
          | _ => (e, false)
        let rt := rt.markChose (uk || ck || nk || fk)
        let sincosRes : Option (Except Fault (List (Group.Loc × ByteArray) × Val)) := match e with
          | .call name rty args _ =>
            if !Monitor.isSincos name then none else
            let okTy := match rty with | .float _ | .vec _ (.float _) => true | _ => false
            some (do
              if !okTy || args.size < 2 then throw (.unsupported s!"{name}: operands")
              let some pz := poisonOf rty | throw (.unsupported s!"{name}: approximate result of type without poison")
              let l ← GroupEval.locAt cd (args.getD 1 default) (cd.size rty) true
              let bs ← cd.enc rty pz
              pure (GroupEval.storesOf l (cd.size rty) bs, pz))
          | _ => none
        match sincosRes with
        | some (.error f) => .fault f line rt
        | some (.ok (ss, pz)) =>
          match GroupEval.storesYRet (M := M) rt.th line (some pz) ss with
          | .inl y => liftY hk rt.markChose y
          | .inr th => cont { rt.markChose with th }
        | none =>
        match (poisonStore cd e).orElse fun _ => matrixPoisonStore cd rt.th e with
        | some ss =>
          match GroupEval.storesY (M := M) rt.th line ss with
          | .inl y => liftY hk { rt with chose := true } y
          | .inr th => cont { rt with th, chose := true }
        | none =>
          match (match e with | .call name _ args _ => GroupEval.checkMemcpyOverlap (aliasLoc hk.alias) cd name args | _ => .ok ()) with
          | .error f => .fault f line rt
          | .ok () =>
          match GroupEval.request (M := M) ops cd rt.th e with
          | .inl y =>
            let y := match e, y with
              | .barrier true args _ _, .coll site prio c _ s k => .coll site prio c args s k
              | _, y => y
            handleAtomic rt e line y
          | .inr th => cont { rt with th }
    | .mload ety n _ [] got =>
      cont { rt with th := GroupEval.resumed rt.th (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety)))) }
    | .cas l w _ _ _ _ _ line =>
      handleAtomic rt (.atomic (.air "air.atomic.cas") (.int w) (.ptr l.space ⟨l.alloc, (l.off : Int)⟩) #[] line) line
        (GroupEval.next (M := M) ops p cd cap rt.th)
    | .casF l fk _ _ _ _ _ line =>
      handleAtomic rt (.atomic (.air "air.atomic.cas") (.float fk) (.ptr l.space ⟨l.alloc, (l.off : Int)⟩) #[] line) line
        (GroupEval.next (M := M) ops p cd cap rt.th)
    | _ => liftY hk rt (notedAtomic (GroupEval.next (M := M) ops p cd cap rt.th))

end

inductive Outcome where
  | confirmed (why : String)
  | refuted (why : String)
  | unsupported (why : String)

def Outcome.text : Outcome → String
  | .confirmed w | .refuted w | .unsupported w => w

def rw (write : Bool) : String := if write then "write" else "read"

def faultText (f : Fault) : String :=
  match f with
  | .oob _ o n s w => s!"{rw w} of {n} bytes at offset {o} of an allocation of {s} bytes"
  | .nullDeref w => s!"{rw w} through a null pointer"
  | .dead _ w => s!"{rw w} of a dead allocation"
  | .constWrite _ o n => s!"write of {n} bytes to read-only constant memory at offset {o}"
  | .divByZero => "division by zero"
  | .divOverflow => "signed division overflow"
  | .unreachable => "unreachable executed"
  | .poisonUse w => s!"poison or undef used as {w}"
  | .uninit _ o n => s!"read of {n} uninitialised bytes at offset {o}"
  | .unsupported w => s!"unsupported: {w}"
  | .budget => "limit: out of steps"

def stopText : Group.Stop → String
  | .fault _ _ line f => s!"{faultText f} at line {line}"
  | .badChoice .. => "the scheduler refused its schedule"

def expectText : Expect → String
  | .oob w o n s a => s!"{rw w} of {n} bytes at offset {o} of {a}, size {s}"
  | .null w => s!"{rw w} through a null pointer"
  | .dead w => s!"{rw w} of a dead allocation"
  | .constWrite => "write to read-only constant memory"
  | .divZero => "division by zero"
  | .divOverflow => "signed division overflow"
  | .unreachable => "unreachable executed"
  | .poison u => s!"poison or undef used as {if u == "branch" then "a branch condition" else u}"
  | .race a _ => s!"race on {a}"
  | .texRace idx coord lod sl => s!"texture race on texture({idx}) at coord {coord.toList}, mip {lod}, slice {sl}"
  | .barrier => "barrier divergence"
  | .simdBarrier => "SIMD-group barrier divergence"
  | .misaligned a => s!"access misaligned for align {a}"
  | .undefStore => "undef or poison constant stored to device memory"
  | .inactive => "use of a value read from an inactive lane"
  | .uninit => "use of threadgroup bytes never written"
  | .stale => "use of bytes read outside the bound tensor's storage"
  | .tensorScope ss ls => s!"tensor operation built for {ss} SIMD-groups in a launch of {ls} SIMD-groups"
  | .tensorUniform => "non-uniform entry into a tensor operation"
  | .nonResident => "access through a non-resident GPU address"
  | .infiniteLoop => "proven infinite loop"

/-- Does `nm` (a binding name of the replay, `buffer(0)`) name the interpreter's allocation `a`
(`buffer(0) 'x'`, `buffer(0) 'x' = buffer(1) 'y'`)? -/
def nameIs (a nm : String) : Bool := a.startsWith (nm ++ " ") || a == nm

/-- The binding names of the allocation an out-of-bounds fault is in. -/
def allocText (names : Array (Nat × String)) : Fault → String
  | .oob al .. => match (names.filter (·.1 == al)).map (·.2) with
    | #[] => ""
    | ns => s!" ({", ".intercalate ns.toList})"
  | _ => ""

/-- Does fault `f` match the claim? `names`: the binding names of each shared allocation;
`priv a`: allocation `a` is private (an `alloca`, which the interpreter names by its
instruction: the line and the fault's arithmetic stand for it). -/
def same (names : Array (Nat × String)) (priv : Nat → Bool) (e : Expect) (f : Fault) : Bool :=
  match e, f with
  | .oob w o n s a, .oob al o' n' s' w' =>
    w == w' && o == o' && n == n' && s == s' &&
      (if priv al then a.startsWith "alloca "
       else names.any fun (id, nm) => id == al && nameIs a nm)
  | .null w, .nullDeref w' => w == w'
  | .dead w, .dead _ w' => w == w'
  | .constWrite, .constWrite .. => true
  | .divZero, .divByZero | .divOverflow, .divOverflow | .unreachable, .unreachable => true
  | .poison u, .poisonUse w =>
    u == w || (u == "branch" && (w == "branch condition" || w == "switch condition"))
  | _, _ => false

/-- The verdict on the end of the witness threadgroup's run: `ths` the threads' states at their
last request, `notes` the scheduler's, `stop` why the run stopped. -/
def judge {P : Type} (names : Array (Nat × String)) (priv : Nat → Bool) (c : Claim) (wit : Nat)
    (ths : Array (RTh P)) (notes : Array Group.Note) (stop : Option Group.Stop) : Outcome :=
  let place := s!"thread {c.lid.toList} of threadgroup {c.tg.toList}"
  let chose := ths.any (·.chose)
  let gone := ths.foldl (· + ·.past.size) 0
  let after := if gone == 0 then "" else s!" (after {gone} faults gone past as the interpreter does)"
  match stop, choices ths notes with
  | _, some why => .unsupported s!"{why} in the witness threadgroup"
  | none, none =>
    if chose then
      .unsupported s!"the witness threadgroup runs to its end without the claimed fault, past faults whose results the replay does not know{after}"
    else
    -- the witness's faults gone past at the claimed line, if any
    match (((ths[wit]?.map (·.past)).getD #[]).find? (·.2 == c.line)) with
    | some (f, _) =>
      .refuted s!"{place} faults at line {c.line} with a {faultText f}, not a {expectText c.expect}{after}"
    | none => .refuted s!"the witness threadgroup runs to its end without the claimed fault{after}"
  | some (.badChoice ..), _ => .unsupported "the scheduler refused its schedule"
  | some (.fault _ none _ f), _ =>
    .unsupported (if f matches .budget then s!"limit: the threadgroup ran out of its {moveCap} scheduler moves"
      else s!"a collective faulted: {faultText f}")
  | some (.fault _ (some j) line f), none =>
    match f with
    | .unsupported w =>
      .unsupported (if w.startsWith "call depth above" then s!"limit: {w} at line {line}"
        else s!"the evaluator does not model {w}")
    | .budget => .unsupported s!"limit: a thread ran out of its {stepCap} steps"
    | _ =>
      if j != wit then
        .unsupported s!"thread index {j} stops at line {line} ({faultText f}): the interpreter goes on there in a way the evaluator does not follow"
      else if line != c.line then
        .unsupported s!"the witness thread stops earlier at line {line} ({faultText f}): the interpreter goes on there in a way the evaluator does not follow"
      else if !same names priv c.expect f then
        if chose then
          .unsupported s!"{place} faults at line {c.line} with a {faultText f}, past faults whose results the replay does not know"
        else .refuted s!"{place} faults at line {c.line} with a {faultText f}, not a {expectText c.expect}"
      else if chose && f matches .poisonUse _ then
        .unsupported s!"{place} uses poison or undef at line {c.line}, which may be the unknown result of a fault gone past"
      else .confirmed s!"{place} faults at line {c.line}: {faultText f}{allocText names f}{after}"

/-! ## Judges of the claims that are not faults -/

def knownValues {P : Type} (ths : Array (RTh P)) : Option String :=
  (choices ths #[]).orElse fun _ =>
    if ths.any (·.dropped) then some "a thread went past a store the replay drops" else none

def valueChoices {P : Type} (ths : Array (RTh P)) : Option String :=
  (knownValues ths).orElse fun _ =>
    if ths.any (·.chose) then some "a thread computed or stored a value the replay does not know" else none

def divergesAt (line : Nat) : Group.Note → Bool
  | .barrierDivergence _ _ sites => sites.contains line && 2 ≤ sites.eraseDups.length
  | _ => false

def isDivergence : Group.Note → Bool
  | .barrierDivergence .. => true
  | _ => false

def judgeBarrier {P : Type} (c : Claim) (ths : Array (RTh P)) (notes : Array Group.Note) (finished : Bool) : Outcome :=
  match knownValues ths with
  | some why => .unsupported s!"{why} in the witness threadgroup"
  | none =>
    if notes.any (divergesAt c.line) then
      .confirmed s!"the threads of threadgroup {c.tg.toList} wait at different barriers, one of them at line {c.line}"
    else if finished && !notes.any isDivergence then
      .refuted "the threads of the witness threadgroup reach every barrier at one site"
    else .unsupported s!"no barrier divergence at line {c.line} in the part of the run replayed"

def withWitnessThread {P : Type} (wit : Nat) (ths : Array (RTh P)) (k : RTh P → Outcome) : Outcome :=
  match knownValues ths, ths[wit]? with
  | some why, _ => .unsupported s!"{why} in the witness threadgroup"
  | none, none => .unsupported "the witness thread is not in its threadgroup"
  | none, some r => k r

def judgeSimdBarrier {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P)) (finished : Bool) : Outcome :=
  withWitnessThread wit ths fun r =>
    if r.sgbar.contains c.line then
      .confirmed s!"lanes of thread {c.lid.toList}'s SIMD group in threadgroup {c.tg.toList} diverge at simdgroup_barrier at line {c.line}"
    else if finished && !ths.any (·.chose) && !ths.any (!·.sgbar.isEmpty) then
      .refuted "every SIMD group in the witness threadgroup reaches every simdgroup_barrier uniformly"
    else if finished && !ths.any (·.chose) then
      .refuted s!"no SIMD-group barrier divergence at line {c.line} for thread {c.lid.toList} of threadgroup {c.tg.toList}"
    else .unsupported s!"no SIMD-group barrier divergence at line {c.line} in the part of the run replayed"

private def sameTexelEpoch (a b : Texture.TexEvent) : Bool :=
  a.texIdx == b.texIdx && a.coord == b.coord && a.lod == b.lod && a.slice == b.slice && a.epoch == b.epoch

private def isPlainWritePair (a b : Texture.TexEvent) : Bool :=
  a.write && b.write && !a.isAtomic && !b.isAtomic

def isLastTexWrite (evs : Array Texture.TexEvent) (finished : Bool) (idx : Nat) : Bool :=
  finished && match evs[idx]? with
  | none => false
  | some a =>
    !(List.range' (idx + 1) (evs.size - (idx + 1))).any fun j =>
      (evs[j]?.map fun c => c.thread == a.thread && c.write && sameTexelEpoch c a).getD false

def texConflict (a b : Texture.TexEvent) : Bool :=
  sameTexelEpoch a b && a.thread != b.thread && !(a.isAtomic && b.isAtomic) && (a.write || b.write) &&
  if isPlainWritePair a b then match a.val, b.val with | some x, some y => x.data != y.data | _, _ => false
  else true

def texMaybeConflict (a b : Texture.TexEvent) : Bool :=
  sameTexelEpoch a b && a.thread != b.thread && isPlainWritePair a b && (a.val.isNone || b.val.isNone)

def judgeTexRace {P : Type} (c : Claim) (wit texIdx : Nat) (coord : Array Nat) (lod slice : Nat)
    (ths : Array (RTh P)) (notes : Array Group.Note) (syncs : Nat) (finished : Bool) : Outcome :=
  match knownValues ths with
  | some why => .unsupported s!"{why} in the witness threadgroup"
  | none =>
    if notes.any isDivergence then .unsupported "the threads diverged at barriers in the witness threadgroup"
    else if syncs != 0 || ths.any (fun r => r.orders != 0 || r.sgSync) then
      .unsupported "the witness threadgroup has atomics, fences, spin-waits or simdgroup_barrier"
    else
      let evs := ths.foldl (fun acc r => acc ++ r.texEvs) #[]
      let hasWit (e : Texture.TexEvent) : Bool :=
        e.thread == wit && e.line == c.line && e.texIdx == texIdx &&
        e.coord == coord && e.lod == lod && e.slice == slice
      let pairOk (i j : Nat) : Bool := match evs[i]?, evs[j]? with
        | some a, some b =>
          hasWit a && texConflict a b &&
          (!isPlainWritePair a b || (isLastTexWrite evs finished i && isLastTexWrite evs finished j))
        | _, _ => false
      if (List.range evs.size).any (fun i => (List.range evs.size).any (pairOk i)) then
        .confirmed s!"thread {c.lid.toList} of threadgroup {c.tg.toList} races on texture({texIdx}) at coord {coord.toList}, mip {lod}, slice {slice} at line {c.line} without threadgroup_barrier(mem_texture)"
      else if finished && !notes.any (· matches .exitBeforeBarrier ..) &&
          !ths.any (fun r => r.texUnknown || r.texChose) &&
          !evs.any (fun a => hasWit a && evs.any (texMaybeConflict a)) then
        .refuted s!"no unsynchronized texture race on texture({texIdx}) at coord {coord.toList}, mip {lod}, slice {slice} at line {c.line}"
      else .unsupported s!"no texture race at line {c.line} in the part of the run replayed"

def judgeMisaligned {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P)) (finished : Bool) : Outcome :=
  withWitnessThread wit ths fun r =>
    if 0 < r.hits then
      .confirmed s!"thread {c.lid.toList} of threadgroup {c.tg.toList} accesses memory at line {c.line} at an address that is not a multiple of its align"
    else if finished && 0 < r.seen then .refuted s!"the witness's {r.seen} accesses at line {c.line} are aligned"
    else .unsupported s!"the witness makes no access of shared memory at line {c.line} in the part of the run replayed"

def judgeTensorScope {P : Type} (c : Claim) (wit ss ls : Nat) (ths : Array (RTh P)) (finished : Bool) : Outcome :=
  withWitnessThread wit ths fun r =>
    match r.tscope with
    | some (line, gotSs, gotLs) =>
      if line == c.line && gotSs == ss && gotLs == ls then
        .confirmed s!"thread {c.lid.toList} of threadgroup {c.tg.toList} reaches a tensor operation at line {c.line} built for {ss} SIMD-groups in a launch of {ls} SIMD-groups"
      else if !ths.any (·.chose) then
        .refuted s!"thread {c.lid.toList} of threadgroup {c.tg.toList} reaches a scope mismatch ({gotSs} vs {gotLs} SIMD-groups) at line {line}, not {ss} vs {ls} at line {c.line}"
      else .unsupported s!"scope mismatch differs at line {line}, past unknown values"
    | none =>
      if finished && !ths.any (·.chose) then
        .refuted "the witness threadgroup runs to its end with no tensor operation scope mismatch"
      else .unsupported s!"no tensor operation scope mismatch at line {c.line} in the part of the run replayed"

def judgeTensorUniform {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P)) (finished : Bool) : Outcome :=
  withWitnessThread wit ths fun r =>
    match r.tuniform with
    | some (site, true) =>
      if site == c.line then
        .confirmed s!"threads of threadgroup {c.tg.toList} enter the tensor operation at line {c.line} non-uniformly while other live threads of its execution scope wait elsewhere"
      else if !ths.any (·.chose) then .refuted s!"non-uniform tensor operation entry occurs at line {site}, not line {c.line}"
      else .unsupported s!"non-uniform tensor operation entry occurs at line {site}, past unknown values"
    | some (site, false) =>
      .unsupported s!"the other threads of the tensor operation's execution scope at line {site} have returned (unverified on hardware)"
    | none =>
      if finished && !ths.any (·.chose) then
        .refuted "every tensor operation in the witness threadgroup is entered uniformly by its execution scope"
      else .unsupported s!"no non-uniform tensor operation entry at line {c.line} in the part of the run replayed"

def judgeDiffWith (what values : String) (a b : Except String (Array (Array UInt8))) : Outcome :=
  match a, b with
  | .ok x, .ok y =>
    if x != y then .confirmed s!"the device memory the threadgroup leaves differs between runs that give {what} {values}"
    else .unsupported s!"the device memory the threadgroup leaves is the same in runs that give {what} {values}"
  | .error w, _ | _, .error w => .unsupported w

def judgeDiff (what : String) (a b : Except String (Array (Array UInt8))) : Outcome :=
  judgeDiffWith what "all zero bits and all one bits" a b

def initReads (trace : Array Group.Event) (log : Array Group.Row) : Bool := Id.run do
  let mut r := 0
  for e in trace do
    if e.kind == .barrier then continue
    let some row := log[r]? | return false
    r := r + 1
    if e.kind == .load && e.read.size != row.size then return false
  return r == log.size

def everyText {P M : Type} (st : Group.St (RTh P) M) (aliased : Bool) : Option String :=
  if st.syncs != 0 then some "the run has atomics, fences or spin-waits"
  else if st.notes.any (· matches .exitBeforeBarrier ..) then some "a thread returned before a threadgroup barrier"
  else if !st.notes.isEmpty then some "the scheduler noted a barrier divergence or a partial collective"
  else if st.ths.any (·.state.chose) then some "a thread computed a value the replay does not know"
  else if aliased then some "an MTLBuffer is accessed through two views"
  else if st.log.any (·.loc.space ≥ 4) then some "byte states of poison were stored"
  else if !initReads st.trace st.log then some "a load read bytes never written"
  else if !Group.tableExclB st.log then some "a byte one thread writes is accessed by another thread in one barrier interval"
  else none

def intraHiddenBar (t : Array Race.Item) (p : Race.Pair) : Bool :=
  match t[p.i]?, t[p.k]? with
  | some (.acc a), some (.acc b) => a.tg == b.tg && Race.hasAnyBarBetween t a.tg p.i p.k
  | _, _ => false

private def fmtRaceAcc (a : Race.Acc) : String :=
  s!"thread {a.th} of threadgroup {a.tg} {if a.write then "writes" else "reads"} at line {a.line}"

def judgeRaceWith (t : Array Race.Item) (res : Race.Outcome) (syncNote : String)
    (exact : Option String) (complete : Bool) (every : Unit → Option String) : Outcome :=
  match exact with
  | some why => .unsupported s!"{why} in a replayed threadgroup"
  | none =>
    match res with
    | .confirmed p =>
      if intraHiddenBar t p then
        .unsupported "separated by a threadgroup barrier whose mem_flags do not cover the accessed address space (hardware-dependent visibility; not confirmed, not refuted)"
      else
        let one (i : Nat) := match t[i]? with | some (.acc a) => fmtRaceAcc a | _ => "?"
        .confirmed s!"{one p.i} and {one p.k}, byte {p.x.off} of allocation {p.x.alloc}, with no barrier between ({syncNote})"
    | .none why =>
      if !complete then .unsupported s!"{why} in the part of the run replayed" else
      match every () with
      | some w => .unsupported s!"{why} in the schedule replayed; other schedules are not covered: {w}"
      | none => .refuted why
    | .noAccess why | .benign why | .unsupported why => .unsupported why

def judgeRaceScoped (t : Array Race.Item) (orders devOrders : Nat) (rc : Race.Claim)
    (exact : Option String) (complete : Bool) (every : Unit → Option String) : Outcome :=
  let syncNote := if orders == 0 then "the run has no fence and relaxed atomics only"
    else "the run has threadgroup-scoped sync only, which cannot order distinct threadgroups"
  judgeRaceWith t (Race.judgeScoped t orders devOrders complete rc) syncNote exact complete every

def pctSchedules (n : Nat) : List (List Group.Choice) :=
  if n < 2 then [] else
    let m := min n 64; let mid := m / 2; let t1 := max 1 (m / 3); let t2 := max (t1 + 1) ((2 * m) / 3)
    let mk (xs : List Nat) := xs.map Group.Choice.run
    let k1 := mk (List.range mid ++ [m - 1] ++ (List.range (m - 1 - mid)).map (· + mid))
    [mk (List.range m).reverse,
     mk ((List.range (m - mid)).map (· + mid) ++ List.range mid), k1,
     if t2 < m then mk (List.range t1 ++ [m - 1] ++ (List.range (t2 - t1)).map (· + t1) ++
       [t2] ++ (List.range (m - 1 - t2)).map (· + t2 + 1)) else k1]

def judgeRace (t : Array Race.Item) (orders : Nat) (rc : Race.Claim) (exact : Option String)
    (complete : Bool) (every : Unit → Option String) : Outcome :=
  judgeRaceWith t (Race.judge t orders complete rc) "the run has no fence and relaxed atomics only" exact complete every

def relaxMemFlags (u : Array SyncRace.SyncItem) : Array SyncRace.SyncItem :=
  u.map fun
    | .bar tg _ part => .bar tg 3 part
    | .fence tg th o sc _ => .fence tg th o sc 3
    | .sgBar tg sg _ imb mask => .sgBar tg sg 3 imb mask
    | it => it

def judgeRaceSync (t : Array Race.Item) (u : Array SyncRace.SyncItem) (orders : Nat)
    (rc : Race.Claim) (exact : Option String) (complete allDone syncTrunc : Bool)
    (every : Unit → Option String) : Outcome :=
  if orders == 0 then judgeRace t 0 rc exact complete every
  else match exact with
    | some why => .unsupported s!"{why} in a replayed threadgroup"
    | none =>
      if !allDone then .unsupported "a replayed threadgroup stopped before completion (cannot check fences or atomics that are not relaxed)"
      else if syncTrunc then .unsupported "the sync trace reached its limit (cannot check fences or atomics that are not relaxed)"
      else match SyncRace.judgeSync u complete rc with
        | .confirmed p =>
          match SyncRace.judgeSync (relaxMemFlags u) complete rc with
          | .confirmed _ =>
            let one (i : Nat) := match u[i]? with | some (.acc a _ _ _) => fmtRaceAcc a | _ => "?"
            .confirmed s!"{one p.i} and {one p.k}, byte {p.x.off} of allocation {p.x.alloc}, unordered by barriers, fences and ordered atomics across all valid reads-from relations"
          | _ => .unsupported s!"the conflicting accesses at line {rc.line} are ordered by barriers, fences or atomics if mem_flags are relaxed (hardware-unverified mem_flags mismatch)"
        | .ordered why => .unsupported why
        | .noAccess why | .benign why | .none why => .unsupported s!"{why} (the run has fences or atomics that are not relaxed)"

/-! ## Tensor extents -/

structure TExt where
  alloc : Nat
  space : AddrSpace
  size : Nat
  inp : Option (Nat × Nat)
  any : Option (Nat × Nat)

def exactExtents : List String := ["torch-input", "kernel-arg", "annotation"]

def hull (a : Option (Nat × Nat)) (lo hi : Nat) : Option (Nat × Nat) :=
  some (match a with | some (l, h) => (min l lo, max h hi) | none => (lo, hi))

def tensorExtents (d : Dispatch) (ki : KernelInfo) (names : Array (Nat × String))
    (allocs : Array (AddrSpace × Nat × Nat)) : Array TExt :=
  let bound := (ki.args.filter (·.kind == .buffer)).filterMap fun ka => do
    let b ← d.buffer? (Int.ofNat (← ka.location))
    if b.bufferId == "" then none else some b
  allocs.filterMap fun (sp, a, size) => do
    let idx ← names.findSome? fun (id, nm) => if id == a then bufferOf nm else none
    let b ← d.buffer? (Int.ofNat idx)
    let group := bound.filter (·.bufferId == b.bufferId)
    if b.bufferId == "" || group.any (·.logicalLength.isSome) then none else
    let (inp, any) := group.foldl (fun (inp, any) x => match x.extent with
      | some (lo, hi) =>
        if lo < 0 || hi < lo then (inp, any) else
        (if exactExtents.contains (x.extentSrc.getD "") then hull inp lo.toNat hi.toNat else inp,
         hull any lo.toNat hi.toNat)
      | none => (inp, any)) (none, none)
    some { alloc := a, space := sp, size, any,
           inp := inp.filter fun (lo, hi) => hi ≤ size && !(lo == 0 && hi == size) }

def TExt.slack (t : TExt) (p : Nat) : Bool :=
  match t.inp with | some (lo, hi) => (p < lo || hi ≤ p) && p < t.size | none => false

def staleFill (exts : Array TExt) (b : UInt8) (l : Group.Loc) (n : Nat) (bs : ByteArray) : ByteArray :=
  if 4 ≤ l.space then bs else
  match exts.find? (fun t => t.space == l.space && t.alloc == l.alloc) with
  | none => bs
  | some t => ⟨bs.data.mapIdx fun i x =>
      if i < n && t.slack (l.off + i) && (bs.size ≤ n || bs.get! (n + i) == stInit) then b else x⟩

def slackAt (exts : Array TExt) (as : AddrSpace) (a : Nat) (o : Int) (n : Nat) : Option Bool := do
  let t ← exts.find? fun t => t.space == as && t.alloc == a && t.inp.isSome
  pure (0 ≤ o && (List.range n).any (t.slack <| o.toNat + ·))

def staleWatch (cd : GroupEval.Codec) (exts : Array TExt) (line : Nat) : ThreadEvent → Nat
  | .load ty (.ptr as q) _ l =>
    if l != line || as == 3 then 0 else
    match slackAt exts as q.alloc q.off (cd.size ty) with | some true => 2 | some false => 1 | none => 3
  | .store ty _ (.ptr as q) _ _ | .atomic _ ty (.ptr as q) _ _ =>
    if (slackAt exts as q.alloc q.off (cd.size ty)).getD false then 3 else 0
  | .call name _ args _ =>
    if name.startsWith "air.simdgroup_matrix_8x8_load" then 0
    else if args.any (fun | .ptr as q => (slackAt exts as q.alloc 0 0).isSome | _ => false) then 3 else 0
  | _ => 0

def judgeStale (a b : Except String (Array (Array UInt8) × Nat × Nat)) : Outcome :=
  match a, b with
  | .ok (x, seen, hits), .ok (y, _, _) =>
    if hits == 0 then
      if 0 < seen then .refuted s!"the {seen} loads at the line read only the bound tensors' storage"
      else .unsupported "no load at the line reads a binding with a known input tensor extent"
    else if x != y then
      .confirmed "the tensor storage the threadgroup leaves differs between runs that read the slack past the bound tensor's storage as all zero bits and all one bits"
    else .unsupported "the tensor storage the threadgroup leaves is the same whatever the slack read at the line holds"
  | .error w, _ | _, .error w => .unsupported w

/-! ## Answers the claims change -/

def traceCap : Nat := 1 <<< 20

def uninitFill (fill : UInt8) (n : Nat) (bs : ByteArray) : ByteArray :=
  if n < bs.size && (bs.extract n bs.size).data.all (fun x => x == stUninit || x == stInit) then
    ⟨(Array.range n).map fun i => if bs.get! (n + i) == stUninit then fill else bs.get! i⟩
  else bs

def fillVal (ones : Bool) : Val → Option Val
  | .int w _ => some (.int w (if ones then mask w else 0))
  | .wide w _ _ => some (.wide w (if ones then 0xFFFFFFFFFFFFFFFF else 0) (if ones then mask (w - 64) else 0))
  | .flt k _ => some (.flt k (if ones then mask k.bits else 0))
  | .vec es => (es.attach.mapM fun x => fillVal ones x.1).map .vec
  | .agg es => (es.attach.mapM fun x => fillVal ones x.1).map .agg
  | _ => none
decreasing_by
  all_goals (simp_wf; have := Array.sizeOf_lt_of_mem x.2; omega)

def altLeaf : Ty → Option Val
  | .int w =>
    if 1 ≤ w ∧ w ≤ 64 then some (.int w (0x3f3f3f3f3f3f3f3f &&& mask w))
    else if 64 < w ∧ w ≤ 128 then some (.wide w 0x3f3f3f3f3f3f3f3f (0x3f3f3f3f3f3f3f3f &&& mask (w - 64)))
    else none
  | .float fk => some (.flt fk (0x3f3f3f3f3f3f3f3f &&& mask fk.bits))
  | _ => none

/-- Concretize literal scalar `.undef` / `.poison` constants in an IR constant `Val` to either
all-zero (`alt = false`) or finite non-zero (`alt = true`), leaving non-scalar/pointer/metadata
constants unchanged. -/
def concretizeVal (alt : Bool) : Val → Val :=
  mapValLeaves fun
    | v@(.undef t) | v@(.poison t) => (if alt then altLeaf t else Eval.zeroLeaf t).getD v
    | v => v

def concretizeOpnd (alt : Bool) : Eval.Opnd → Eval.Opnd
  | .const v => .const (concretizeVal alt v)
  | o => o

def concretizeEdge (alt : Bool) (e : Eval.Edge) : Eval.Edge :=
  { e with moves := e.moves.map fun (d, o) => (d, concretizeOpnd alt o) }

/-- Replace literal IR `undef` / `poison` constant operands in `op` before `unknowns` runs,
preserving `.freeze` (handled by `unknowns`) and instruction fallback `pz`/`ud` values. -/
def concretizePOp (alt : Bool) (op : Eval.POp) : Eval.POp :=
  let f := concretizeOpnd alt
  let fe := concretizeEdge alt
  match op with
  | .ibin op fl lane a b => .ibin op fl lane (f a) (f b)
  | .fbin op fl k a b => .fbin op fl k (f a) (f b)
  | .fneg fl k a => .fneg fl k (f a)
  | .icmp p lane a b => .icmp p lane (f a) (f b)
  | .fcmp p fl k a b => .fcmp p fl k (f a) (f b)
  | .freeze a => .freeze a
  | .select c t fr pz => .select (f c) (f t) (f fr) pz
  | .cast op fl src dst a pz => .cast op fl src dst (f a) pz
  | .gep srcTy fl base idx pz => .gep srcTy fl (f base) (idx.map f) pz
  | .load ty p align => .load ty (f p) align
  | .store ty v p align => .store ty (f v) (f p) align
  | .alloca ty cnt align => .alloca ty (cnt.map f) align
  | .call fn args => .call fn (args.map f)
  | .ext nm ret args => .ext nm ret (args.map f)
  | .sync k ret args prio => .sync k ret (args.map f) prio
  | .br e => .br (fe e)
  | .condbr c t fr => .condbr (f c) (fe t) (fe fr)
  | .switch c d cs => .switch (f c) (fe d) (cs.map fun (k, e) => (k, fe e))
  | .ret v => .ret (v.map f)
  | .extractelement v i pz => .extractelement (f v) (f i) pz
  | .insertelement v e i pz => .insertelement (f v) (f e) (f i) pz
  | .shufflevector a b mask ud => .shufflevector (f a) (f b) mask ud
  | .extractvalue a idx => .extractvalue (f a) idx
  | .insertvalue a e idx => .insertvalue (f a) (f e) idx
  | .atomicrmw op ord ty p v => .atomicrmw op ord ty (f p) (f v)
  | .cmpxchg succ fail weak ty p c n => .cmpxchg succ fail weak ty (f p) (f c) (f n)
  | .fence _ | .fault _ => op

def concretizeUndef (alt : Bool) (p : Eval.Prog) : Eval.Prog :=
  { p with fns := p.fns.map fun f => { f with code := f.code.map fun i => { i with op := concretizePOp alt i.op } } }

/-- Access byte width and type of an atomic `ThreadEvent` (matching `Finder.fnextAtomic`). -/
def atomicAlignInfo (cd : GroupEval.Codec) (op : AtomicOp) (ty : Ty) (vals : Array Val) : Nat × Ty :=
  match op with
  | .rmw .. => (cd.size ty, ty)
  | .cmpxchg .. =>
    let w := match (vals[0]? : Option Val) with
      | some (.int w _) => w
      | some (.flt k _) => k.bits
      | _ => 0
    (w / 8, .void)
  | .air name =>
    let cohTy : Option Ty :=
      if GroupEval.isCoherentLoad name then some ty
      else if GroupEval.isCoherentStore name then GroupEval.valTyOf (vals.getD 0 default)
      else (GroupEval.vecAtomicTy? ((name.splitOn ".").getLastD "")).map fun (vn, ety) => .vec vn ety
    match cohTy with
    | some ct => (cd.size ct, ct)
    | none =>
      let last := (name.splitOn ".").getLastD ""
      let w := match GroupEval.fkindOf last with
        | some k => k.bits
        | none => ((last.drop 1).toString.toNat?).getD 0
      (w / 8, .void)

/-- Whether shared access `e` (load, store, or atomic) misses alignment `align` (`none`: not an
access of that align): its address is its offset plus its allocation's offset in its `MTLBuffer`
(`abase`), whose base is assumed aligned to 16 bytes, as `Machine.check_access` assumes; a vector
access whose elements are all naturally aligned is not counted (the interpreter's SUSPECT). -/
def misalignedAt (cd : GroupEval.Codec) (abase : Array (Nat × Nat)) (align : Nat)
    (e : ThreadEvent) : Option Bool :=
  let check (q : Ptr) (ty : Ty) (a : Nat) : Option Bool :=
    let base : Int := ((abase.find? (·.1 == q.alloc)).map (·.2)).getD 0
    some (isMisalignedAddr cd ty (base + q.off) a)
  match e with
  | .load ty (.ptr _ q) (some a) _ | .store ty _ (.ptr _ q) (some a) _ =>
    if a != align || 16 < a then none else check q ty a
  | .atomic op ty (.ptr _ q) vals _ =>
    let (n, misTy) := atomicAlignInfo cd op ty vals
    if n != align || n ≤ 1 || 16 < n then none else check q misTy n
  | _ => none

/-! ## Non-resident GPU address accesses and proven infinite loops -/

/-- `Hooks.watch` for `non-resident`: at `line` for thread `wit`, a load/store/atomic through a
raw GPU address (`q.alloc == 0`) inside a recorded non-resident range `nonres` is a hit (2);
any other access at `line` is seen (1). -/
def nonresWatch (nonres : Array (Int × Int)) (wit line : Nat) (j : Nat) (e : ThreadEvent) : Nat :=
  if j != wit || evLine e != line then 0 else
  match e with
  | .load _ (.ptr _ q) _ _ | .store _ _ (.ptr _ q) _ _ | .atomic _ _ (.ptr _ q) _ _ =>
    if q.alloc == 0 && nonres.any (fun (lo, hi) => lo ≤ q.off && q.off < hi) then 2 else 1
  | _ => 0

/-- Verdict for `non-resident`: confirmed when the witness thread hits a non-resident GPU address
at the claimed line with no choices or earlier faults gone past; refuted when the threadgroup
terminates cleanly without hitting one. -/
def judgeNonResident {P : Type} (c : Claim) (wit : Nat) (ths : Array (RTh P))
    (notes : Array Group.Note) (fin : Bool) : Outcome :=
  if let some why := choices ths notes then .unsupported s!"{why} in the witness threadgroup"
  else if ths.any (!·.past.isEmpty) then .unsupported "a thread went past a fault in the witness threadgroup"
  else match ths[wit]? with
  | none => .unsupported "the witness thread is missing"
  | some w =>
    if 0 < w.hits then
      .confirmed s!"thread {wit} accesses a non-resident GPU address at line {c.line}"
    else if fin then
      .refuted s!"thread {wit} completed without accessing a non-resident GPU address at line {c.line}"
    else
      .unsupported s!"the witness threadgroup stopped before thread {wit} accessed a non-resident address at line {c.line}"

/-- Value equality for loop-cycle detection (floats by bits, pointers by address space and address,
integers/wide ints by width and bits, poison/undef by type). -/
def replayValEq : Val → Val → Bool
  | .int w1 a, .int w2 b => w1 == w2 && a == b
  | .wide w1 l1 h1, .wide w2 l2 h2 => w1 == w2 && l1 == l2 && h1 == h2
  | .flt k1 a, .flt k2 b => k1 == k2 && a == b
  | .ptr as1 p, .ptr as2 q => as1 == as2 && p == q
  | .poison t1, .poison t2 => t1 == t2
  | .undef t1, .undef t2 => t1 == t2
  | .vec xs, .vec ys | .agg xs, .agg ys =>
    if h : xs.size = ys.size then
      xs.attach.zipIdx.all fun (⟨x, _⟩, i) =>
        if hi : i < ys.size then replayValEq x ys[i] else false
    else false
  | _, _ => false

/-- Lines of `volatile` loads in function `f`. -/
def replayVolatileLines (f : Function) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for b in f.blocks do
    for i in b.instrs do
      if i.op matches .load .. && i.flags.contains "volatile" then
        out := out.insert i.line
  return out

/-- Substrings of impure intrinsics that prevent a pure loop-cycle proof (`Finder.impure`). -/
def replayImpure : List String :=
  ["barrier", "fence", "simd", "quad", "atomic", "wg.", "texture", "sample", "read", "write",
   "get_", "tensor", "matrix", "printf", "trap", "imageblock"]

/-- Canonical backing allocation id for `id` under view aliases `al`. -/
def canonAlloc (al : Array Alias) (id : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, cur => cur
    | n + 1, cur =>
      match al.find? (·.view == cur) with
      | some a => if a.base == cur then cur else go n a.base
      | none => cur
  go al.size id

def replayWrittenAllocs (mod : IR.Module) (f : Function) (fn : Eval.PFn) (regs : Array Val)
    (texs : Array Texture.Tex) (al : Array Alias := #[]) (ga : Array GA := #[]) : Option (Std.HashSet Nat) := Id.run do
  let resolveRaw (as : AddrSpace) (q : Ptr) : Option Nat :=
    if q.alloc != 0 then some q.alloc
    else if q.off == 0 then some 0
    else match gaPtr ga (.ptr as q) with
      | .ptr _ q' => if q'.alloc != 0 then some q'.alloc else none
      | _ => none
  let mut callPtrArgs : Std.HashMap Nat (Array Bool) := {}
  for blk in f.blocks do
    for i in blk.instrs do
      if let .call _ _ args _ := i.op then
        let cur := args.toArray.map fun a => mod.resolve (Eval.valTy a) matches .ptr ..
        let merged := match callPtrArgs.get? i.line with
          | none => cur
          | some prev =>
            Array.ofFn (n := max prev.size cur.size) fun k =>
              prev.getD k.val false || cur.getD k.val false
        callPtrArgs := callPtrArgs.insert i.line merged
  let mut defOf : Std.HashMap Nat Eval.PI := {}
  let mut phiIn : Std.HashMap Nat (Array Eval.Opnd) := {}
  for ins in fn.code do
    if ins.dst != 0 then defOf := defOf.insert ins.dst ins
    for e in edgeList ins.op do
      phiIn := e.moves.foldl (fun acc (d, s) => acc.insert d ((acc.getD d #[]).push s)) phiIn
  let traceRoots (start : Eval.Opnd) : Option (Array Nat) := Id.run do
    let mut out : Array Nat := #[]; let mut seen : Std.HashSet Nat := {}
    let mut stack : List Eval.Opnd := [start]; let mut fuel := fn.code.size + 1024
    while fuel > 0 do
      fuel := fuel - 1
      match stack with
      | [] => return some out
      | x :: rest =>
        stack := rest
        match x with
        | .const (.ptr as q) =>
          match resolveRaw as q with
          | some a => out := out.push a
          | none => return none
        | .const (.undef _) | .const (.poison _) => out := out.push 0
        | .reg r =>
          if seen.contains r then continue
          seen := seen.insert r
          let phiSrcs := phiIn.get? r
          if let some srcs := phiSrcs then
            for s in srcs do stack := s :: stack
          match defOf.get? r with
          | none =>
            if phiSrcs.isNone then
              match regs[r]? with
              | some (v@(.ptr as q)) =>
                if let some tx := Texture.handle? texs v then
                  match tx.back with | some (l, _, _) => out := out.push l.alloc | none => return none
                else match resolveRaw as q with
                  | some a => out := out.push a
                  | none => return none
              | _ => return none
          | some ins =>
            match ins.op with
            | .alloca .. =>
              match regs[r]? with
              | some (.ptr as q) =>
                match resolveRaw as q with
                | some a => out := out.push a
                | none => return none
              | _ => return none
            | .gep _ _ b _ _ => stack := b :: stack
            | .cast .bitcast _ _ _ a _ | .cast .addrspacecast _ _ _ a _ => stack := a :: stack
            | .select _ a b _ => stack := a :: b :: stack
            | _ => return none
        | _ => return none
    return none
  let mut wkeys : Std.HashSet Nat := {}
  let addPtr (op : Eval.Opnd) (wk : Std.HashSet Nat) : Option (Std.HashSet Nat) :=
    (traceRoots op).map (·.foldl (fun s a => (s.insert a).insert (canonAlloc al a)) wk)
  for ins in fn.code do
    match ins.op with
    | .store _ _ p _ | .atomicrmw _ _ _ p _ | .cmpxchg _ _ _ _ p _ _ =>
      let some wk := addPtr p wkeys | return none
      wkeys := wk
    | .call _ _ => return none
    | .sync (.atomic name) _ args _ =>
      if !(name.splitOn ".").any (· == "load") then
        let ptrIdx := if name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent." then 1 else 0
        let some p0 := args[ptrIdx]? | return none
        let some wk := addPtr p0 wkeys | return none
        wkeys := wk
        let some ps := callPtrArgs.get? ins.line | return none
        for idx in [0:args.size] do
          if idx != ptrIdx && (ps.getD idx false || (Eval.fetch regs args[idx]! matches .ptr ..)) then
            let some wk := addPtr args[idx]! wkeys | return none
            wkeys := wk
    | .ext name _ args =>
      if name == Parse.indirectCallee then return none
      if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" || name.startsWith "llvm.memset" then
        let some dst := args[0]? | return none
        let some wk := addPtr dst wkeys | return none
        wkeys := wk
      else
        let hasPtrArg := ((callPtrArgs.get? ins.line).map (·.any id) |>.getD !args.isEmpty) ||
          args.any (fun a => Eval.fetch regs a matches .ptr ..)
        if hasPtrArg then
          let isTexRead := name.startsWith "air.read_texture" || name.startsWith "air.sample_texture" ||
            name.startsWith "air.gather_texture" || name.startsWith "air.is_null_texture" ||
            (name.startsWith "air.get_" && hasSub name "_texture")
          let isNoop := name.startsWith "llvm.lifetime" || name.startsWith "llvm.dbg." ||
            name == "llvm.assume" || name == "llvm.experimental.noalias.scope.decl"
          if !isTexRead && !isNoop then return none
    | _ => pure ()
  return some wkeys

structure CycleSt (P : Type) where
  t : Eval.Thread
  pm : P
  started : Bool := false
  snapFn : Nat := 0
  snapPc : Nat := 0
  snap : Array Val := #[]
  power : Nat := 1
  lam : Nat := 1
  entries : Nat := 0
  steps : Nat := 0
  loaded : Std.HashSet Nat := {}
  stored : Std.HashSet Nat := {}

def proveCyclePure (ga : Array GA) (al : Array Alias) (vol wkeys : Std.HashSet Nat)
    (t : Eval.Thread) (ins : Eval.PI) (loaded stored : Std.HashSet Nat) :
    Except String (Std.HashSet Nat × Std.HashSet Nat) :=
  match ins.op with
  | .atomicrmw .. | .cmpxchg .. | .fence _ | .alloca .. | .sync .. | .call .. | .ret _ | .fault _ =>
    .error s!"infinite-loop replay: impure or control instruction at line {ins.line}"
  | .ext name _ args =>
    if (name.startsWith "air." || name.startsWith "llvm.") && !replayImpure.any (hasSub name ·) &&
        !args.any (fun a => anyValLeaf (· matches .ptr ..) (Eval.fetch t.regs a)) then .ok (loaded, stored)
    else .error s!"infinite-loop replay: impure call {name} at line {ins.line}"
  | .load _ p _ =>
    if vol.contains ins.line then .error s!"infinite-loop replay: volatile load at line {ins.line}"
    else match gaPtr ga (Eval.fetch t.regs p) with
      | .ptr as ptr =>
        if ptr.alloc == 0 then .error s!"infinite-loop replay: raw or null load at line {ins.line}"
        else if as == 0 then .ok (loaded.insert ptr.alloc, stored)
        else if wkeys.contains ptr.alloc || wkeys.contains (canonAlloc al ptr.alloc) then
          .error s!"infinite-loop replay: load of writable memory at line {ins.line}"
        else .ok (loaded, stored)
      | _ => .error s!"infinite-loop replay: non-pointer load at line {ins.line}"
  | .store _ _ p _ =>
    match gaPtr ga (Eval.fetch t.regs p) with
    | .ptr as ptr =>
      if ptr.alloc == 0 then .error s!"infinite-loop replay: raw or null store at line {ins.line}"
      else if as == 0 then .ok (loaded, stored.insert ptr.alloc)
      else .ok (loaded, stored)
    | _ => .error s!"infinite-loop replay: non-pointer store at line {ins.line}"
  | _ => .ok (loaded, stored)

def cycleBadDst (ins : Eval.PI) (regs : Array Val) : Bool :=
  ins.dst != 0 && (regs[ins.dst]?.map fun v => deepPoison v || deepUndef v).getD false

def cycleIsBranch : Eval.POp → Bool
  | .br .. | .condbr .. | .switch .. => true
  | _ => false

def proveCycleLoop {P M : Type} (ops : Ops P) (q : Eval.Prog) (bytes : Group.Mem M)
    (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias) (vol wkeys : Std.HashSet Nat)
    (mem0 : M) (line wit maxEntries : Nat) : Nat → CycleSt P → Outcome
  | 0, _ => .unsupported "infinite-loop replay: cycle search step limit reached"
  | fuel + 1, st =>
    let next := proveCycleLoop ops q bytes cd ga al vol wkeys mem0 line wit maxEntries fuel
    let (t, pm) := (st.t, st.pm)
    let ins := (q.fns.getD t.fn default).code.getD t.pc default
    match proveCyclePure ga al vol wkeys t ins st.loaded st.stored with
    | .error msg => .unsupported msg
    | .ok (loaded, stored) =>
      let oldNotes := t.notes
      let bump := if st.started then st.steps + 1 else st.steps
      match Eval.step ops q unknownHook t pm false with
      | .next t' pm' u =>
        if u || t'.notes != oldNotes then .unsupported s!"infinite-loop replay: undef/approx choice at line {ins.line}"
        else if cycleBadDst ins t'.regs then .unsupported s!"infinite-loop replay: poison/undef value at line {ins.line}"
        else if cycleIsBranch ins.op then
          if !st.started then
            if !t'.stack.isEmpty then .unsupported "infinite-loop replay: call stack became non-empty"
            else next { t := t', pm := pm', started := true, snapFn := t'.fn, snapPc := t'.pc, snap := t'.regs,
                        power := 1, lam := 1, entries := st.entries, steps := 0, loaded := {}, stored := {} }
          else
            let entries := st.entries + 1
            if t'.fn == st.snapFn && t'.stack.isEmpty && t'.pc == st.snapPc && t'.regs.size == st.snap.size &&
                (List.range st.snap.size).all (fun i => replayValEq t'.regs[i]! st.snap[i]!) then
              if loaded.toList.any stored.contains then .unsupported "infinite-loop replay: cycle reads a private slot it also writes"
              else .confirmed s!"thread {wit} repeats its loop state at line {line} (period {st.lam} block entries, {bump} steps)"
            else if entries ≥ maxEntries then .unsupported "infinite-loop replay: block-entry cycle limit reached"
            else if st.power == st.lam then
              if !t'.stack.isEmpty then .unsupported "infinite-loop replay: call stack became non-empty"
              else next { t := t', pm := pm', started := true, snapFn := t'.fn, snapPc := t'.pc, snap := t'.regs,
                          power := 2 * st.power, lam := 1, entries, steps := 0, loaded := {}, stored := {} }
            else next { st with t := t', pm := pm', started := true, lam := st.lam + 1, entries, steps := bump, loaded, stored }
        else next { st with t := t', pm := pm', steps := bump, loaded, stored }
      | .stop ev t' pm' u =>
        if u || t'.notes != oldNotes then .unsupported s!"infinite-loop replay: undef/approx choice at line {ins.line}"
        else match gaEvent ga ev with
          | .load ty (.ptr as ptr) _ l =>
            if vol.contains l || ptr.alloc == 0 || wkeys.contains ptr.alloc || wkeys.contains (canonAlloc al ptr.alloc) then
              .unsupported s!"infinite-loop replay: load of writable or unknown address at line {l}"
            else if ptr.off < 0 then .unsupported s!"infinite-loop replay: negative load offset at line {l}"
            else
              let n := cd.size ty
              match bytes.load mem0 ⟨as, ptr.alloc, ptr.off.toNat⟩ n with
              | .error _ => .unsupported s!"infinite-loop replay: memory load fault at line {l}"
              | .ok bs =>
                if n < bs.size && (bs.extract n bs.size).data.any (· != stInit) then
                  .unsupported s!"infinite-loop replay: uninitialised or poison load at line {l}"
                else match cd.dec ty (bs.extract 0 n) with
                  | .error _ => .unsupported s!"infinite-loop replay: load decode error at line {l}"
                  | .ok v =>
                    if deepPoison v || deepUndef v then .unsupported s!"infinite-loop replay: poison/undef load at line {l}"
                    else
                      let loaded' := if as == 0 then loaded.insert ptr.alloc else loaded
                      next { st with t := Eval.resume t' (some v), pm := pm', steps := bump, loaded := loaded', stored }
          | .store ty _ (.ptr as ptr) _ l =>
            if as == 2 || cd.allocSpace ptr.alloc == some 2 || cd.allocSpace (canonAlloc al ptr.alloc) == some 2 ||
                ptr.alloc == 0 || ptr.off < 0 then
              .unsupported s!"infinite-loop replay: invalid shared store at line {l}"
            else match bytes.load mem0 ⟨as, ptr.alloc, ptr.off.toNat⟩ (cd.size ty) with
              | .error _ => .unsupported s!"infinite-loop replay: out-of-bounds shared store at line {l}"
              | .ok _ =>
                let stored' := if as == 0 then stored.insert ptr.alloc else stored
                next { st with t := Eval.resume t' none, pm := pm', steps := bump, loaded, stored := stored' }
          | _ => .unsupported s!"infinite-loop replay: thread stopped at line {ins.line}"

def proveCycleReplay {P M : Type} (ops : Ops P) (q : Eval.Prog) (bytes : Group.Mem M)
    (cd : GroupEval.Codec) (ga : Array GA) (al : Array Alias) (f : Function)
    (wkeys : Std.HashSet Nat) (t0 : Eval.Thread) (pm0 : P) (mem0 : M) (line wit : Nat) : Outcome :=
  if !t0.stack.isEmpty then .unsupported "infinite-loop replay: witness thread is inside a called function"
  else proveCycleLoop ops q bytes cd ga al (replayVolatileLines f) wkeys mem0 line wit (1 <<< 16) (1 <<< 18) { t := t0, pm := pm0 }

/-! ## Metal 4 tensor operations in the replay -/

structure TensorSt (P M : Type) where
  rts : Std.HashMap Nat (RTh P)
  st : Group.St (RTh P) M
  hit : Option (Nat × Nat × Fault) := none

def Yield.withState {σ M : Type} (s : σ) : Group.Yield σ M → Group.Yield σ M
  | .load l n line _ k => .load l n line s k
  | .store l b line _ => .store l b line s
  | .atomic l n u o sc line _ k => .atomic l n u o sc line s k
  | .fence fl o sc _ => .fence fl o sc s
  | .coll site prio c args _ k => .coll site prio c args s k
  | .barrier site prio fl _ => .barrier site prio fl s
  | .spin l v line _ => .spin l v line s
  | .done _ => .done s
  | .fault f line _ => .fault f line s

def putRts {P M : Type} (st : Group.St (RTh P) M) (rts : Std.HashMap Nat (RTh P)) : Group.St (RTh P) M :=
  { st with ths := rts.fold (fun ths j rt => ths.modify j (Yield.withState rt)) st.ths }

def replayPort {P M : Type} (ops : Ops P) (cd : GroupEval.Codec) (bytes : Group.Mem M)
    (poisonOf : Ty → Option Val) (probe : Ptr → Nat → Bool → Option Fault)
    (want : Nat → Nat → Fault → Bool) (unknownMem : Nat → Bool)
    (slots : Array (Nat × Nat × ByteArray)) (isPrivate : Nat → Bool)
    (allocs : Array (AddrSpace × Nat × Nat)) (hk : Hooks) (nax : Bool := false)
    (naxCoopVerified : Bool := false) (naxConvVerified : Bool := false) : Tensor.Port (TensorSt P M) :=
  let failOrHit {α} (s : TensorSt P M) (rt : RTh P) (j line : Nat) (f : Fault) (msg : String) : Tensor.TM (TensorSt P M) α := do
    if want j line f then set { s with rts := s.rts.insert j rt, hit := some (j, line, f) }; Tensor.fb "hit"
    else Tensor.fb s!"{msg} at line {line}: {faultText f}"
  let apxZeroOrFail (s : TensorSt P M) (rt : RTh P) (j : Nat) (ty : Ty) (msg : String) : Tensor.TM (TensorSt P M) (Val × Shadow.Sh) :=
    match ty, Eval.zeroLeaf ty with
    | .float _, some z => do set { s with rts := s.rts.insert j rt.markChose }; pure (z, { lvl := .apx })
    | _, _ => Tensor.fb msg
  let spaceOf (q : Ptr) : AddrSpace := ((allocs.find? (·.2.1 == q.alloc)).map (·.1)).getD 1
  let resolveTarget (j line : Nat) (p : Val) (sp : Shadow.Sh) (opName : String) : Tensor.TM (TensorSt P M) (TensorSt P M × RTh P × Ptr) := do
    let s ← get
    let some rt := s.rts.get? j | Tensor.fb "a tensor operation's thread"
    let .ptr _ q := p | Tensor.fb s!"a tensor address at line {line}"
    if Tensor.isSet sp then Tensor.fb s!"a tensor {opName} with an unknown address or unmeasured layout at line {line}"
    pure (s, rt, q)
  { nax, naxCoopVerified, naxConvVerified
    ld := fun j line p sp ty => do
      let (s, rt, q) ← resolveTarget j line p sp "read"
      let n := cd.size ty
      if isPrivate q.alloc then
        match ops.load rt.th.pm ty (.ptr 0 q) none with
        | .error f => failOrHit s rt j line f "a tensor read of thread memory"
        | .ok v =>
          if deepUndef v then Tensor.fb s!"a tensor read of uninitialised thread memory at line {line}"
          else if deepPoison v then apxZeroOrFail s rt j ty s!"a tensor read of an unknown value at line {line}"
          else pure (v, {})
      else
        let as := spaceOf q
        if unknownMem q.alloc then apxZeroOrFail s rt j ty s!"a tensor load of memory a dropped store may have written at line {line}"
        else if slotOver slots q n then Tensor.fb s!"a tensor load of a pointer the host stored at line {line}"
        else
          let rt := watchRTh hk rt (.load ty (.ptr as q) (some 1) line)
          match probe q n false with
          | some f =>
            if want j line f then failOrHit s rt j line f "a tensor read fault"
            else if accessFault f && (as != 2 || (ty matches .float _)) then
              match Eval.zeroLeaf ty with
              | some z => set { s with rts := s.rts.insert j { rt.markChose with past := rt.past.push (f, line) } }; pure (z, { lvl := .apx })
              | none => Tensor.fb s!"a tensor read fault at line {line}: {faultText f}"
            else Tensor.fb s!"a tensor read fault at line {line}: {faultText f}"
          | none =>
            let loc : Group.Loc := ⟨as, q.alloc, q.off.toNat⟩
            match bytes.load s.st.mem loc n with
            | .error f => failOrHit s rt j line f "a tensor load fault"
            | .ok bs =>
              let bs := hk.load j line n bs
              let u := hk.uninitUnknown && n < bs.size && anyEq bs n stUninit n
              let bs := hk.loadAt j line loc n (if u then uninitPoison n bs else bs)
              let st := ((s.st.row j loc n .r .empty).sev (.acc s.st.tg j line loc n false false .empty .notatomic 0)).ev (some j) .load loc bs .empty line
              match cd.dec ty bs with
              | .error f => Tensor.fb s!"a tensor decode error at line {line}: {faultText f}"
              | .ok v =>
                if deepUndef v then Tensor.fb s!"a tensor load of undef at line {line}"
                else if deepPoison v then apxZeroOrFail { s with st } rt j ty s!"a tensor load of an unknown value at line {line}"
                else set { s with st, rts := s.rts.insert j (rt.markChose u) }; pure (v, if u then { lvl := .apx } else {})
    st := fun j line p sp ty v sv => do
      let (s, rt, q) ← resolveTarget j line p sp "store"
      let (v', ch) ←
        if Tensor.isSet sv then
          match poisonOf ty with
          | some pz => pure (pz, true)
          | none => Tensor.fb s!"an approximate tensor value of a type without poison at line {line}"
        else if !rt.nanExact && anyLane arithNaN v then pure (nanPoison v, true)
        else pure (v, false)
      let rt := rt.markChose ch
      if isPrivate q.alloc then
        match ops.store rt.th.pm ty v' (.ptr 0 q) none with
        | .ok pm => set { s with rts := s.rts.insert j { rt with th := { rt.th with pm } } }
        | .error f => failOrHit s rt j line f "a tensor store to thread memory"
      else
        let (as, n) := (spaceOf q, cd.size ty)
        if slotOver slots q n then Tensor.fb s!"a tensor store to a pointer the host stored at line {line}"
        else
          let rt := watchRTh hk rt (.store ty v' (.ptr as q) (some 1) line)
          match probe q n true with
          | some f =>
            if want j line f then failOrHit s rt j line f "a tensor store fault"
            else if accessFault f then set { s with rts := s.rts.insert j { rt with past := rt.past.push (f, line), dropped := true } }
            else Tensor.fb s!"a tensor store fault at line {line}: {faultText f}"
          | none =>
            match cd.enc ty v' with
            | .error f => Tensor.fb s!"a tensor encode error at line {line}: {faultText f}"
            | .ok bs =>
              let mut st := s.st
              for (l, b) in GroupEval.storesOf ⟨as, q.alloc, q.off.toNat⟩ n bs do
                match bytes.store st.mem l b with
                | .ok m' => st := (({ st with mem := m' }.row j l b.size .w b).sev (.acc st.tg j line l b.size true false b .notatomic 0)).ev (some j) .store l .empty b line
                | .error f => failOrHit { s with st } rt j line f "a tensor store fault"
              set { s with st, rts := s.rts.insert j rt }
    edge := fun _ _ _ => pure () }

def checkSimdBar {P M : Type} [Inhabited P] (ths : Array (Group.Yield (RTh P) M)) : Array (Group.Yield (RTh P) M) := Id.run do
  let mut ths := ths
  let n := ths.size
  for g in [0:(n + Tensor.SIMD - 1) / Tensor.SIMD] do
    let lanes := Group.sgLanes n g
    let syncs := lanes.filter fun j => match ths[j]! with
      | .coll _ _ c args s _ => (c.kind matches .sync) && !Group.isMatSyncColl c args && s.tens.isNone
      | _ => false
    if syncs.isEmpty then continue
    for j in syncs do ths := ths.modify j fun y => Yield.withState { y.state with sgSync := true } y
    let collSites := lanes.foldl (fun (acc : List Nat) j => match ths[j]! with
      | .coll s _ _ _ _ _ => if acc.contains s then acc else acc ++ [s] | _ => acc) []
    if collSites.length > 1 || lanes.any (fun j => ths[j]! matches .barrier ..) then
      for j in syncs do
        ths := ths.modify j fun y => match y with
          | .coll site _ _ _ s _ => Yield.withState { s with sgbar := if s.sgbar.contains site then s.sgbar else s.sgbar.push site } y
          | _ => y
  return ths

def stepTexBar {P M : Type} (ths : Array (Group.Yield (RTh P) M)) : Array (Group.Yield (RTh P) M) :=
  if ths.any (·.isColl) || ths.any (·.isSpin) || ths.all (·.isDone) then ths
  else
    let waiting := ths.filter (·.isBar)
    if !waiting.isEmpty && waiting.all (fun | .barrier _ _ fl _ => fl &&& 4 != 0 | _ => false) then
      ths.map fun | .barrier s p fl rt => .barrier s p fl { rt with texEpoch := rt.texEpoch + 1 } | y => y
    else ths

def replayLoop {P M : Type} [Inhabited P] [Inhabited M] (next : RTh P → Group.Yield (RTh P) M)
    (bytes : Group.Mem M) (port : Tensor.Port (TensorSt P M)) (poisonOf : Ty → Option Val) :
    Nat → Group.St (RTh P) M → (sch : List Group.Choice := []) → (maxEpoch : Option Nat := none) →
    Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M × Bool)
  | 0, st, _, _ => .error (.fault st.tg none 0 .budget, st)
  | fuel + 1, st, sch, maxEpoch =>
    if maxEpoch.isSome && st.ths.any (·.state.dropped) then .ok (st, false) else
    let cont st' s := replayLoop next bytes port poisonOf fuel st' s maxEpoch
    let liftTensorErr (j line : Nat) (e : Tensor.Err) (ts : TensorSt P M) : Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M) :=
      let st' := putRts ts.st ts.rts
      match ts.hit with
      | some (fj, fline, f) => .error (.fault st'.tg (some fj) fline f, st')
      | none => match e with
        | .fallback w => .error (.fault st'.tg (some j) line (.unsupported w), st')
        | .stop w => .error (.fault st'.tg (some j) line (.unsupported s!"tensor operation: {w}"), st')
    let stepOnce (st : Group.St (RTh P) M) :=
      let mv := if sch.isEmpty then Group.move next bytes st []
        else match Group.move next bytes st sch with | .error (.badChoice .., st') => Group.move next bytes st' [] | r => r
      match mv with | .error e => .error e | .ok (.stop st' b) => .ok (st', b) | .ok (.step st' sch') => cont st' sch'
    let stepNonTensor (st : Group.St (RTh P) M) :=
      let hasColl := st.ths.any (·.isColl)
      if !hasColl && !st.ths.any (·.isSpin) && !st.ths.all (·.isDone) && maxEpoch.any (st.epoch ≥ ·) then .ok (st, false)
      else stepOnce { st with ths := if hasColl then checkSimdBar st.ths else stepTexBar st.ths }
    let runCall (st : Group.St (RTh P) M) (j : Nat) (rt : RTh P) (tw : TensorWait) :
        Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M) :=
      let ctx := rt.th.t.ctx
      let call : Tensor.Call :=
        { name := tw.name, args := tw.args, shs := Array.replicate tw.args.size {}, rty := tw.rty,
          lane := ctx.tidx % Tensor.SIMD, tidx := ctx.tidx, line := tw.line }
      match (Tensor.anyCall port j call).run { rts := ({} : Std.HashMap Nat (RTh P)).insert j rt, st } with
      | .ok v? ts =>
        let rt' := ts.rts.getD j rt
        let finish (v : Option Val) (ch : Bool) : Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M) :=
          .ok { ts.st with ths := ts.st.ths.set! j (next { rt'.markChose ch with th := GroupEval.resumed rt'.th v, tens := none }), cur := j }
        match v? with
        | none => finish none false
        | some (v, sv) =>
          if !Tensor.isSet sv then finish (some v) false
          else match poisonOf tw.rty with
            | some pz => finish (some pz) true
            | none => .error (.fault ts.st.tg (some j) tw.line (.unsupported "an approximate tensor result of a type without poison"), putRts ts.st ts.rts)
      | .error e ts => liftTensorErr j tw.line e ts
    let checkUniform (st : Group.St (RTh P) M) (js scope : List Nat) (site : Nat) : Option (Group.Stopped (RTh P) M) :=
      let out := scope.filter (!js.contains ·)
      if out.isEmpty then none else
      let away := out.filter (!st.ths[·]!.isDone)
      if away.any (st.ths[·]!.isSpin) then
        some (.fault st.tg none site (.unsupported "tensor operation: run while a thread of its scope spin-waits"), st)
      else
        let ths := js.foldl (fun a j => a.modify j fun y => Yield.withState { y.state with tuniform := some (site, !away.isEmpty) } y) st.ths
        some (.fault st.tg (some js.head!) site (.unsupported "tensor-op-uniform"), { st with ths })
    let runGroup (st : Group.St (RTh P) M) (js : List Nat) (site : Nat) :=
      let rts := js.foldl (fun m j => m.insert j st.ths[j]!.state) ({} : Std.HashMap Nat (RTh P))
      let ls := js.toArray.map fun j =>
        let s := st.ths[j]!.state
        let tw := s.tens.getD ⟨"", .void, #[], site, true, false, 0⟩
        ({ j, lane := s.th.t.ctx.tidx % Tensor.SIMD, tidx := s.th.t.ctx.tidx,
           args := tw.args, shs := Array.replicate tw.args.size {} } : Tensor.Lane)
      let name := (st.ths[js.head!]!.state.tens.map (·.name)).getD ""
      let act? : Option (Tensor.TM (TensorSt P M) Unit) :=
        match Tensor.convRun? name ls[0]!.args.size, Tensor.runSlots name ls[0]!.args.size with
        | some (ta, tw, td, coop), _ => some (Tensor.runConv port ta tw td coop site ls)
        | none, some (ops, slots, v2) => some (Tensor.runMatmul port ops slots v2 site ls)
        | none, none => none
      match act? with
      | none => .error (.fault st.tg (some js.head!) site (.unsupported s!"tensor run {name}"), st)
      | some act => match act.run { rts, st } with
        | .ok () ts =>
          let ths := js.foldl (fun a j =>
            let rt := ts.rts.getD j default
            a.set! j (next { rt with th := GroupEval.resumed rt.th none, tens := none })) ts.st.ths
          .ok { ts.st with ths, syncs := ts.st.syncs + 1, cur := 0 }
        | .error e ts => liftTensorErr js.head! site e ts
    match Group.firstFrom st.ths st.cur with
    | some j => match st.ths[j]! with
      | .fence _ _ _ rt => match rt.tens with
        | some tw => match runCall st j rt tw with | .ok st' => cont st' sch | .error e => .error e
        | none => stepOnce st
      | _ => stepOnce st
    | none => match Group.wake next bytes st with
      | some st' => cont st' sch
      | none =>
      if !st.ths.any (fun y => y.isColl && y.state.tens.isSome) then stepNonTensor st else
      let n := st.ths.size
      let colls := (List.range n).filter (st.ths[·]!.isColl)
      let whole := colls.filter fun j => (st.ths[j]!.state.tens.map (·.whole)).getD false
      if !whole.isEmpty then
        if whole.length != colls.length then
          .error (.fault st.tg none 0 (.unsupported "a threadgroup tensor run while SIMD-group collectives wait"), st)
        else
          let prio (j : Nat) := match st.ths[j]! with | .coll site p .. => (p, site) | _ => (0, 0)
          let site := (prio (whole.foldl (fun b j => if (prio j).1 < (prio b).1 then j else b) whole.head!)).2
          let js := whole.filter fun j => (prio j).2 == site
          match checkUniform st js (List.range n) site with
          | some err => .error err
          | none => match runGroup st js site with | .ok st' => cont st' sch | .error e => .error e
      else
        let stepSgs : Except (Group.Stopped (RTh P) M) (Option (Group.St (RTh P) M)) := do
          let mut st := st; let mut any := false; let mut other := false
          for g in [0:(n + Tensor.SIMD - 1) / Tensor.SIMD] do
            let lanes := Group.sgLanes n g
            let some site := Group.bestSite st.ths lanes | continue
            let js := (Group.collLanes st.ths lanes site).map (·.1)
            if !js.all (fun j => (st.ths[j]!.state.tens.map (·.isRun)).getD false) then other := true; continue
            if other then throw (.fault st.tg none site (.unsupported "a tensor run and another collective fire in one round"), st)
            any := true
            if let some err := checkUniform st js lanes site then throw err
            st ← runGroup st js site
          pure (if any then some st else none)
        match stepSgs with | .error e => .error e | .ok (some st') => cont st' sch | .ok none => stepNonTensor st

section
variable {P M : Type} [Inhabited P] [Inhabited M] (mach : Machine P M) (mod : IR.Module)

private def replayExtraOps {P : Type} (poisonOf : Ty → Option Val) (ibW ibH : Nat) (o : Ops P) : Ops P :=
  let approxRes (name : String) (rty : Ty) (m : P) : R (Option Val × P) :=
    if rty == .void then pure (none, m)
    else match poisonOf rty with
      | some pz => pure (some pz, m)
      | none => throw (.unsupported s!"{name}: approx result of type without poison")
  let isNullTex (name : String) : Bool :=
    name == "air.get_null_texture_2d" || name.startsWith "air.get_null_texture_" || name.startsWith "air.get_null_depth_"
  let isMeshVoid (name : String) : Bool :=
    name == "air.set_primitive_culled_mesh" || name == "air.set_primitive_id_mesh" ||
    name == "air.set_clip_distance_mesh" || name.startsWith "air.set_clip_distance_mesh."
  let isImgStore (name : String) : Bool :=
    name.startsWith "air.store.implicit_imageblock." || name.startsWith "air.write_imageblock."
  let isDeriv (name : String) : Bool :=
    name.startsWith "air.dfdx" || name.startsWith "air.dfdy" || name.startsWith "air.fwidth"
  let isImgLoad (name : String) : Bool :=
    name.startsWith "air.load.implicit_imageblock." || name == "air.imageblock_data" || name.startsWith "air.imageblock_data."
  { o with call := fun ctx name rty args m =>
      if name == "llvm.experimental.noalias.scope.decl" || isMeshVoid name || isImgStore name then
        if rty == .void then pure (none, m) else throw (.unsupported s!"{name}: non-void intrinsic")
      else if isNullTex name then
        let as : AddrSpace := match rty with | .ptr _ s => s | _ => 1
        pure (some (.ptr as Ptr.null), m)
      else if isDeriv name || isImgLoad name then
        approxRes name rty m
      else if name == "air.get_imageblock_width" then
        match rty with
        | .int w =>
          if ibW > 0 && 1 ≤ w && w ≤ 64 then pure (some (.int w (UInt64.ofNat ibW &&& mask w)), m)
          else approxRes name rty m
        | _ => approxRes name rty m
      else if name == "air.get_imageblock_height" then
        match rty with
        | .int w =>
          if ibH > 0 && 1 ≤ w && w ≤ 64 then pure (some (.int w (UInt64.ofNat ibH &&& mask w)), m)
          else approxRes name rty m
        | _ => approxRes name rty m
      else if name.startsWith "air.get_imageblock_" then
        approxRes name rty m
      else o.call ctx name rty args m }

private def encodeReplayInt (name : String) (v : Int) (ty : Ty) : R Val :=
  let lane (w : Nat) : Val := .int w (Sem.Float.intBits w v)
  let err : R Val := throw (.unsupported s!"builtin {name} type")
  match ty with
  | .int w => if 1 ≤ w ∧ w ≤ 64 then pure (lane w) else err
  | .vec n (.int w) =>
    if n ≤ 3 ∧ 1 ≤ w ∧ w ≤ 64 then
      pure (.vec ((List.range n).map fun k => if k == 0 then lane w else .int w 0).toArray)
    else err
  | _ => err

private def rtApproxBuiltins : List String :=
  ["air.origin", "air.direction", "air.min_distance", "air.max_distance", "air.ray_flags",
   "air.geometry_id", "air.user_instance_id", "air.object_to_world_transform",
   "air.world_to_object_transform", "air.ray_data"]

/-- Replay claim `c` on launch `d` (`line`: its recording line, `bytesOf`: the interpreter's
bytes per binding index) with the unknown bytes under fill `fill`; and whether the launch has
unknown bytes (otherwise every fill gives this run). -/
def replay (fill : String) (d : Dispatch) (line : Json) (bytesOf : Binding → Bytes) (c : Claim)
    (lim : Limits := {}) :
    Outcome × Bool := Id.run do
  let L := Layout.ofModule mod
  let some f := mod.function? d.kernel | return (.unsupported s!"the AIR has no function {d.kernel}", false)
  let some ki := mod.kernels.find? (·.name == d.kernel)
    | return (.unsupported s!"{d.kernel} is not a kernel", false)
  if !(d.dispatchKind == "threads" || d.dispatchKind == "threadgroups" ||
       d.dispatchKind == "render" || d.dispatchKind == "tile") then
    return (.unsupported s!"a {d.dispatchKind} dispatch", false)
  let la ← match setup mach mod L fill d line bytesOf f ki (c.expect matches .nonResident) lim.maxBytes with
    | .ok la => pure la
    | .error w => return (.unsupported s!"the launch has {w}", false)
  if la.inexactHeapAlias then
    return (.unsupported "the launch binds aliasable MTLHeap buffers without exact physical addresses", la.gen)
  let renderObj := (get? line "render").getD (.obj {})
  let drawKind := d.drawKind.getD (jStr renderObj "draw_kind")
  let vertexStart : Nat := ((jNat? renderObj "vertex_start").orElse fun () => jNat? line "vertex_start").getD 0
  let baseVertex : Int := ((jInt? renderObj "base_vertex").orElse fun () => jInt? line "base_vertex").getD 0
  let baseInstance : Nat := ((jNat? renderObj "base_instance").orElse fun () => jNat? line "base_instance").getD 0
  let indexType : Nat := ((jNat? renderObj "index_type").orElse fun () => jNat? line "index_type").getD 1
  let indexBuf? : Option (ByteArray × Bool) :=
    ((get? renderObj "index_buffer").orElse fun () => get? line "index_buffer").bind fun ib =>
      let valid := jBool ib "data_valid"
      let clamp (bs : ByteArray) : ByteArray :=
        match jNat? ib "length" with
        | some len => bs.extract 0 (min bs.size len)
        | none => bs
      match jStr? ib "data" with
      | some b64 => match Codec.base64 b64 with | .ok bs => some (clamp bs, valid) | .error _ => none
      | none =>
        match parseBinding "index_buffer" true ib with
        | .ok b =>
          let got := bytesOf b
          got.data.map fun bs => (clamp bs, valid && got.exact)
        | .error _ =>
          let b : Binding := { index := (jInt? ib "index").getD (-1), length := jNat ib "length" 0,
                               offset := jNat ib "offset" 0, bufferId := jStr ib "buffer_id", valid }
          let got := bytesOf b
          got.data.map fun bs => (clamp bs, valid && got.exact)
  let indexedDraw := drawKind == "indexed"
  let drawCtx : Render.DrawCtx := {
    indexed := indexedDraw, vertexStart, baseVertex, baseInstance, indexType, indexBuf?,
    vertexIdTainted := jBool renderObj "vertex_id_tainted" || jBool line "vertex_id_tainted"
  }
  let T := pad3 d.tpt
  let ibW : Nat := ((jNat? renderObj "imageblock_width").orElse fun () => jNat? line "imageblock_width").getD
    (if d.dispatchKind == "tile" then T[0]! else 0)
  let ibH : Nat := ((jNat? renderObj "imageblock_height").orElse fun () => jNat? line "imageblock_height").getD
    (if d.dispatchKind == "tile" then T[1]! else 0)
  -- views of one MTLBuffer read and write its bytes
  let poisonOf (t : Ty) : Option Val := (Eval.poisonOf mod t).toOption
  -- views of one MTLBuffer read and write its bytes; addresses as numbers are the GPU's
  let mach := { mach with bytes := aliasMem la.alias mach.bytes, lax := aliasMem la.alias mach.lax,
                          ops := memcpyStrictOps (gaOps la.ga poisonOf (replayExtraOps poisonOf ibW ibH (Render.renderOps (Raytracing.rtOps (fun ty => Eval.build mod Eval.zeroLeaf 32 ty) (Texture.samplerOps mach.ops))))) }
  let texs := la.texs.map (Texture.snapshot mach.lax la.mem)
  let un (w : String) : Outcome × Bool := (.unsupported w, la.gen)
  let ftz := mach.ftz
  let gv (n : String) : Option Val :=
    la.globals.lookup n <|> (if (mod.function? n).isSome then some (.ptr 0 ⟨Eval.unlinkedFnAlloc, 0⟩) else none)
  let rawProg := approxNotes (Eval.prepare mach.ops mod gv)
    (if mach.measured then some (ftz, mach.measuredExp2, mach.measuredTableFtz) else none)
    (ftz && mach.measuredRcp)
  let prog := unknowns mod rawProg
  let some fi := prog.find? d.kernel | return un "the kernel was not compiled"
  let (genericSet, sharedSet, spaceMap) : Std.HashSet Nat × Std.HashSet Nat × Std.HashMap Nat AddrSpace :=
    la.allocs.foldl (fun (g, sh, sp) (as, a, _) =>
      (if as == 0 then g.insert a else g, sh.insert a, sp.insert a as)) ({}, {}, {})
  let generic (a : Nat) : Bool := genericSet.contains a
  let q : Eval.Prog := { prog with yieldShared := true, sharedAlloc := sharedSet.contains }
  -- shared allocations neither grow nor die during the run: probe them as set up, and give
  -- their sizes (an access at a negative offset is out of bounds)
  let probeOf (allowConst : Bool) (ptr : Ptr) (n : Nat) (w : Bool) : Option Fault :=
    match mach.probe la.mem ptr n w with
    | some (.constWrite ..) => if allowConst then none else some (.constWrite ptr.alloc ptr.off n)
    | f => f
  let probe := probeOf false
  let roCheck (bm : Group.Mem M) : Group.Mem M :=
    { load := bm.load
      store := fun m l bs =>
        if l.space < 4 then
          match probe ⟨l.alloc, l.off⟩ bs.size true with
          | some f@(.constWrite ..) => throw f
          | _ => bm.store m l bs
        else bm.store m l bs }
  let cd := { mach.codec with allocSize := mach.allocSize la.mem, generic, allocSpace := spaceMap.get? }
  let ops := approxOps mach.ops poisonOf
  -- `simdgroup_matrix` products are unknown, except on a GPU whose fma chain was measured
  let mma := if mach.measured then {} else mmaLines mod
  let tprios := tensorPrios mod
  let hasSpecUlp := q.fns.any fun fn => fn.code.any fun ins => ins.note &&& noteSpecUlp != 0
  let goOn (p0 q0 : Eval.Prog) (hsu : Bool) (ops : Ops P) (prb : Ptr → Nat → Bool → Option Fault)
      (want : Nat → Nat → Fault → Bool) (unk : Nat → Bool) (hk : Hooks) (rt : RTh P) : Group.Yield (RTh P) M :=
    rgo (M := M) ops p0 cd lim.stepCap poisonOf prb want unk la.slots la.ga
      { hk with unknownAt := mma.contains, tex := Texture.answer texs poisonOf,
                texEv := Texture.event? texs, tprios, fcDefined := la.fcDefined,
                rtHandles := la.rtHandles, alias := la.alias, ibW, ibH }
      q0 hsu (lim.stepCap + 1) rt
  let go := goOn prog q hasSpecUlp
  -- static initialisers: one thread each, to their end (Machine.run_static_inits)
  let mut mem := la.mem
  for name in mod.staticInits do
    let some sfi := prog.find? name | continue
    let one : Dim3 := ⟨1, 1, 1⟩
    let ctx : ThreadCtx :=
      { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz := one, dispatchTsz := one, tgs := one, grid := one, tidx := 0 }
    let .ok t := Eval.start prog ctx sfi #[] | return un s!"static initialiser {name} cannot start"
    let nx := go ops (probeOf true) (fun _ _ _ => false) (fun _ => false) {}
    let .ok (st, true) := Group.loop nx mach.bytes lim.moveCap
        (Group.start nx (fun _ => { th := { t, pm := mach.priv 0, prioAt := prog.prioAt }, idx := 0 }) 1 0 mem) []
      | return un s!"static initialiser {name} does not finish"
    let fin := st.ths.map (·.state)
    if let some w := choices fin st.notes then return un s!"static initialiser {name}: {w}"
    if fin.any (fun r => !r.past.isEmpty || r.chose) then return un s!"static initialiser {name} faults"
    mem := st.mem
  let G := pad3 d.threadsPerGrid
  let tpg := pad3 d.threadgroupsPerGrid
  -- the threads of threadgroup `tg` (it may be cut by the grid), a thread's index, the
  -- threadgroup's linear index
  let tszOf (tg : Array Nat) : Array Nat := if d.isThreadsGrid then
      (List.range 3).toArray.map fun k => min T[k]! (G[k]! - min G[k]! (tg[k]! * T[k]!))
    else T
  let idxOf (tg lid : Array Nat) : Nat :=
    let tsz := tszOf tg
    lid[0]! + tsz[0]! * (lid[1]! + tsz[1]! * lid[2]!)
  let tgLinOf (tg : Array Nat) : Nat := tg[0]! + tpg[0]! * (tg[1]! + tpg[1]! * tg[2]!)
  let d3 (a : Array Nat) : Dim3 := ⟨a[0]!, a[1]!, a[2]!⟩
  let threadsOf (p0 : Eval.Prog) (tg : Array Nat) : Except String (Array (RTh P)) := do
    let tsz := tszOf tg
    let n := tsz[0]! * tsz[1]! * tsz[2]!
    if n == 0 then throw "the witness threadgroup has no threads"
    let mut ths : Array (RTh P) := #[]
    for j in [0:n] do
      let lid : Dim3 := ⟨j % tsz[0]!, (j / tsz[0]!) % tsz[1]!, j / (tsz[0]! * tsz[1]!)⟩
      let ctx : ThreadCtx :=
        { tg := d3 tg, lid, tsz := d3 tsz, dispatchTsz := d3 T, tgs := d3 tpg, grid := d3 G, tidx := j }
      let mut args : Array Val := la.args.map (·.getD default)
      let rawIdx := ctx.tg.x * ctx.dispatchTsz.x + ctx.lid.x
      if indexedDraw && (Render.vertexIdOf drawCtx rawIdx).isNone then
        match Eval.start p0 ctx fi args with
        | .ok t => ths := ths.push { th := { t, pm := mach.priv j, stage := .skip, prioAt := p0.prioAt }, idx := j, chose := false }
        | .error e => throw s!"the kernel cannot start: {faultText e}"
        continue
      let mut argChose := false
      for (i, nm, ty) in la.builtins do
        let (r, ch) : R Val × Bool :=
          if nm == "air.vertex_id" then
            match Render.vertexIdOf drawCtx rawIdx with
            | some (some vid, false) => (encodeReplayInt nm vid ty, false)
            | _ => (Eval.poisonOf mod ty, true)
          else if nm == "air.instance_id" then
            (encodeReplayInt nm (Int.ofNat (baseInstance + (ctx.tg.y * ctx.dispatchTsz.y + ctx.lid.y))) ty, false)
          else if rtApproxBuiltins.contains nm then
            (Eval.poisonOf mod ty, true)
          else
            let isApx := Render.isApproxBuiltin nm
            ((Render.replayBuiltinVal (Eval.poisonOf mod) ctx nm ty).getD (ctx.builtin nm ty), isApx)
        match r with
        | .ok v => args := args.set! i v; if ch then argChose := true
        | .error e => throw s!"builtin {nm}: {faultText e}"
      match Eval.start p0 ctx fi args with
      | .ok t => ths := ths.push { th := { t, pm := mach.priv j, prioAt := p0.prioAt }, idx := j, chose := argChose }
      | .error e => throw s!"the kernel cannot start: {faultText e}"
    pure ths
  let runOnce (bytes : Group.Mem M) (want : Nat → Nat → Fault → Bool) (unk : Nat → Bool)
      (hk : Hooks) (cap : Nat) (tg : Array Nat) (m : M)
      (p0 : Eval.Prog := prog) (ops0 : Ops P := ops) (nanExact : Bool := false) (sch : List Group.Choice := []) :
      Except String (Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M × Bool)) := do
    let q0 : Eval.Prog := { p0 with yieldShared := true, sharedAlloc := sharedSet.contains }
    let hsu := q0.fns.any fun fn => fn.code.any fun ins => ins.note &&& noteSpecUlp != 0
    let bytes := roCheck bytes
    let ths := (← threadsOf p0 tg).map ({ · with nanExact })
    let nx := goOn p0 q0 hsu ops0 probe want unk hk
    let port := replayPort ops0 cd bytes poisonOf probe want unk la.slots mach.isPrivate la.allocs hk
      mach.nax mach.naxCoopVerified mach.naxConvVerified
    let st := Group.start nx (fun j => ths.getD j default) ths.size (tgLinOf tg) m
    pure (replayLoop nx bytes port poisonOf lim.moveCap { st with traceCap := cap } sch)
  let tgAllocs := (la.allocs.filter (·.1 == 3)).map (·.2.1)
  let freshTg (m : M) : M := tgAllocs.foldl mach.fresh m
  let coordOf (lin : Nat) : Array Nat := #[lin % tpg[0]!, lin / tpg[0]! % tpg[1]!, lin / (tpg[0]! * tpg[1]!)]
  let runTg (bytes : Group.Mem M) (want : Nat → Nat → Fault → Bool) (unk : Nat → Bool)
      (hk : Hooks) (cap : Nat) (tg : Array Nat) (m : M)
      (p0 : Eval.Prog := prog) (ops0 : Ops P := ops) (nanExact : Bool := false) (relHk : Hooks := {}) :
      Except String (Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M × Bool)) := do
    let r ← runOnce bytes want unk hk cap tg m p0 ops0 nanExact
    let .ok (_, false) := r | pure r
    if tgLinOf tg == 0 then return r
    if tgLinOf tg > lim.releaseCap then
      throw s!"cannot check (limit): the threadgroup spin-waits, and the {tgLinOf tg} threadgroups launched before it are more than the replay runs to release it ({lim.releaseCap})"
    let mut m := m
    for lin in [0:tgLinOf tg] do
      let other := coordOf lin
      let rs ← match ← runOnce bytes (fun _ _ _ => false) unk relHk 0 other m p0 ops0 nanExact with
        | .ok (rs, true) => pure rs
        | _ => throw s!"threadgroup {other.toList}, launched before the spin-waiting threadgroup {tg.toList}, does not run to its end alone"
      let fin := rs.ths.map (·.state)
      if (choices fin rs.notes).isSome || fin.any (fun r => r.chose || r.dropped || !r.past.isEmpty) then
        throw s!"threadgroup {other.toList}, launched before the spin-waiting threadgroup {tg.toList}, makes a choice, computes a value the replay does not know or goes past a fault"
      m := freshTg rs.mem
    runOnce bytes want unk hk cap tg m p0 ops0 nanExact
  let wit := idxOf c.tg c.lid
  let never (_ _ : Nat) (_ : Fault) : Bool := false
  let known (_ : Nat) : Bool := false
  let outs (m : M) : Array (Array UInt8) :=
    (la.allocs.filter (·.1 == 1)).map fun (sp, a, n) =>
      match mach.lax.load m ⟨sp, a, 0⟩ n with | .ok bs => bs.data | .error _ => #[]
  let checkCleanFin (r : Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M × Bool)) :
      Except String (Group.St (RTh P) M × Array (RTh P)) := match r with
    | .ok (st, true) => do
      let fin := st.ths.map (·.state)
      if let some why := valueChoices fin then throw s!"{why} in the witness threadgroup"
      if fin.any (!·.past.isEmpty) then throw "a thread went past a fault in the witness threadgroup"
      pure (st, fin)
    | .ok (_, false) => throw parkedText
    | .error (e, _) => throw s!"the witness threadgroup stops: {stopText e}"
  let diffRun (bytes : Group.Mem M) (hk : Hooks) (p0 : Eval.Prog := prog) : Except String (Array (Array UInt8)) := do
    let ops0 := approxOps mach.ops poisonOf (nanStores := false)
    let (st, _) ← checkCleanFin (← runTg bytes never known hk 0 c.tg mem p0 ops0 true hk)
    pure (outs st.mem)
  let runSimple (bytes : Group.Mem M) (hk : Hooks) (parkErr : Bool := true)
      (judgeFn : Group.St (RTh P) M → Bool → Outcome) : Outcome × Bool :=
    match runTg bytes never known hk 0 c.tg mem with
    | .error w => un w
    | .ok (.ok (st, fin)) => if parkErr && !fin then un parkedText else (judgeFn st fin, la.gen)
    | .ok (.error (_, st)) => (judgeFn st false, la.gen)
  match c.expect with
  | .race alloc other =>
    let order := match other with | some (g, _, _) => if g != c.tg then [g, c.tg] else [c.tg] | none => [c.tg]
    let rc : Race.Claim :=
      { tg := tgLinOf c.tg, th := wit, line := c.line,
        alloc := fun a => la.names.any fun (id, nm) => id == a && nameIs alloc nm,
        other := other.map fun (g, l, ol) => (idxOf g l, tgLinOf g, ol) }
    let hk : Hooks := { load := fun _ _ n bs => uninitPoison n bs }
    let rmwLines := rmwLinesOf q
    let evalOrder (ord : List (Array Nat)) (sch : List Group.Choice) : Except String (Outcome × Nat × Nat) := do
      let mut m := mem; let mut items : Array Race.Item := #[]; let mut syncItems : Array SyncRace.SyncItem := #[]
      let mut orders := 0; let mut syncs := 0; let mut nTh := 0
      let mut exact : Option String := none; let mut alone : Option (Group.St (RTh P) M) := none
      let mut complete := other.isSome; let mut allDone := true; let mut syncTrunc := false; let mut first := true
      for tg in ord do
        if !first then m := freshTg m
        first := false
        let r ← runOnce mach.lax never known hk lim.traceCap tg m (sch := sch)
        let (st, done) := match r with | .ok (st, fin) => (st, fin) | .error (_, st) => (st, false)
        if !done then complete := false; allDone := false
        if st.trace.size ≥ lim.traceCap then complete := false
        if st.syncTrace.size ≥ lim.traceCap then syncTrunc := true
        let fin := st.ths.map (·.state)
        nTh := max nTh fin.size; syncs := syncs + st.syncs
        if exact.isNone then
          exact := (knownValues fin).orElse fun _ =>
            if fin.any (!·.past.isEmpty) then some "a thread went past a fault"
            else if st.notes.any (fun n => isDivergence n || (n matches .partialColl ..)) then some "the threads diverged at barriers or collectives"
            else none
        orders := fin.foldl (· + ·.orders) orders
        if ord.length == 1 then alone := some st
        let some its := Race.items st.trace st.log | throw "the trace and the access log of the run differ"
        let its := attachScopes its st.syncTrace (st.syncTrace.size ≥ lim.traceCap)
        items := items ++ its.map (aliasItem la.alias)
        syncItems := syncItems ++ st.syncTrace.map (syncItemOf la.alias rmwLines)
        match r with | .ok (_, true) => m := st.mem | _ => break
      let every (_ : Unit) := match alone with
        | some st => everyText st !la.alias.isEmpty | none => some "the race is claimed between two threadgroups"
      pure (judgeRaceSync items syncItems orders rc exact complete allDone syncTrunc every, syncs, nTh)
    let (primary, syncs, nTh) ← match evalOrder order [] with | .ok res => pure res | .error w => return un w
    if primary matches .confirmed _ then return (primary, la.gen)
    if let [g, tgW] := order then
      if let .ok (revRes, _, _) := evalOrder [tgW, g] [] then if revRes matches .confirmed _ then return (revRes, la.gen)
    if order.length == 1 && syncs > 0 then
      for sch in pctSchedules nTh do
        if let .ok (altRes, _, _) := evalOrder order sch then if altRes matches .confirmed _ then return (altRes, la.gen)
    return (primary, la.gen)
  | .texRace texIdx coord lod slice =>
    return runSimple mach.lax { uninitUnknown := true } true fun st fin =>
      judgeTexRace c wit texIdx coord lod slice (st.ths.map (·.state)) st.notes st.syncs fin
  | .barrier => return runSimple mach.bytes {} true fun st fin => judgeBarrier c (st.ths.map (·.state)) st.notes fin
  | .simdBarrier => return runSimple mach.bytes {} true fun st fin => judgeSimdBarrier c wit (st.ths.map (·.state)) fin
  | .misaligned align =>
    let accessOk : ThreadEvent → Bool
      | .load ty (.ptr _ q) _ _ => (probe q (cd.size ty) false).isNone
      | .store ty _ (.ptr _ q) _ _ => (probe q (cd.size ty) true).isNone
      | e@(.atomic op ty (.ptr _ q) vals _) => (probe q (atomicAlignInfo cd op ty vals).1 (GroupEval.atomicWrites e)).isNone
      | _ => false
    let watch (j : Nat) (e : ThreadEvent) : Nat :=
      if j != wit || evLine e != c.line || !accessOk e then 0
      else match misalignedAt cd la.abase align e with | some true => 2 | some false => 1 | none => 0
    return runSimple mach.bytes { watch, privMisaligned := some (wit, c.line, align) } false fun st fin =>
      judgeMisaligned c wit (st.ths.map (·.state)) fin
  | .undefStore =>
    let (p0, p1) := (unknowns mod (concretizeUndef false rawProg), unknowns mod (concretizeUndef true rawProg))
    return (judgeDiffWith s!"an undef/poison constant reaching the store at line {c.line}"
      "zero and finite non-zero values" (diffRun mach.bytes {} p0) (diffRun mach.bytes {} p1), la.gen)
  | .inactive =>
    let fillOut (ones : Bool) (_ site : Nat) (o : Group.Out) : Group.Out :=
      if site == c.line && o.inactive then (fillVal ones o.val).map (fun v => { o with val := v, inactive := false }) |>.getD o else o
    return (judgeDiff s!"the value read from an inactive lane at line {c.line}"
      (diffRun mach.bytes { coll := fillOut false }) (diffRun mach.bytes { coll := fillOut true }), la.gen)
  | .uninit =>
    let fillLoad (b : UInt8) (_ l n : Nat) (bs : ByteArray) := if l == c.line then uninitFill b n bs else bs
    return (judgeDiff s!"the bytes never written that line {c.line} reads"
      (diffRun mach.lax { load := fillLoad 0 }) (diffRun mach.lax { load := fillLoad 0xff }), la.gen)
  | .stale =>
    let exts := tensorExtents d ki la.names la.allocs
    let tensorOuts (m : M) : Array (Array UInt8) := exts.filterMap fun t => do
      let (lo, hi) ← t.any; let hi := min hi t.size
      if t.space != 1 || hi ≤ lo then none
      else pure (match mach.lax.load m ⟨1, t.alloc, lo⟩ (hi - lo) with | .ok bs => bs.data | .error _ => #[])
    let staleRun (b : UInt8) : Except String (Array (Array UInt8) × Nat × Nat) := do
      let hk : Hooks :=
        { loadAt := fun _ l at_ n bs => if l == c.line then staleFill exts b at_ n bs else bs
          watch := fun _ e => staleWatch cd exts c.line e }
      let (st, fin) ← checkCleanFin (← runOnce mach.bytes never known hk 0 c.tg mem (ops0 := approxOps mach.ops poisonOf (nanStores := false)) (nanExact := true))
      if fin.any (0 < ·.marks) then
        throw s!"a thread of the witness threadgroup may write past a bound tensor's storage, or line {c.line} reads a buffer with no known input tensor extent"
      pure (tensorOuts st.mem, fin.foldl (· + ·.seen) 0, fin.foldl (· + ·.hits) 0)
    return (judgeStale (staleRun 0) (staleRun 0xff), la.gen)
  | .tensorScope ss ls => return runSimple mach.lax { uninitUnknown := true } true fun st fin => judgeTensorScope c wit ss ls (st.ths.map (·.state)) fin
  | .tensorUniform => return runSimple mach.lax { uninitUnknown := true } true fun st fin => judgeTensorUniform c wit (st.ths.map (·.state)) fin
  | .nonResident =>
    return runSimple mach.lax { watch := nonresWatch la.nonres wit c.line, uninitUnknown := true } true fun st fin =>
      judgeNonResident c wit (st.ths.map (·.state)) st.notes fin
  | .infiniteLoop =>
    match runTg mach.bytes never known {} 0 c.tg mem with
    | .error w => return un w
    | .ok (.ok (st, fin)) =>
      let ths := st.ths.map (·.state)
      if !fin then return un parkedText
      if let some why := choices ths st.notes then return un s!"{why} in the witness threadgroup"
      if ths.any (!·.past.isEmpty) then return un "a thread went past a fault in the witness threadgroup"
      return (.refuted s!"thread {wit} terminated cleanly", la.gen)
    | .ok (.error (stop, st)) =>
      let ths := st.ths.map (·.state)
      if let some why := choices ths st.notes then return un s!"{why} in the witness threadgroup"
      if ths.any (fun r => !r.past.isEmpty || r.dropped) then return un "a thread went past a fault in the witness threadgroup"
      match stop with
      | .fault _ (some j) _ .budget =>
        if j != wit then return un s!"thread {j} hit the step budget before witness thread {wit}"
        let some rw := ths[wit]? | return un "the witness thread is missing"
        match replayWrittenAllocs mod f (q.fns.getD rw.th.t.fn default) rw.th.t.regs texs la.alias la.ga with
        | none => return un "infinite-loop replay: kernel has a write with unknown roots"
        | some wkeys => return (proveCycleReplay ops q mach.bytes cd la.ga la.alias f wkeys rw.th.t rw.th.pm st.mem c.line wit, la.gen)
      | _ => return un s!"the witness threadgroup stopped before the step budget: {stopText stop}"
  | _ =>
  if let .oob _ _ _ _ a := c.expect then
    if la.names.any fun (_, nm) => nm.startsWith "unbound buffer(" && nameIs a nm then
      return un "the claimed access is of a buffer the launch does not bind, whose contents Metal does not define"
  let want (j l : Nat) (e : Fault) : Bool := j == wit && l == c.line && same la.names mach.isPrivate c.expect e
  let loop (ops0 : Ops P) (unk : Nat → Bool) := runTg mach.lax want unk { uninitUnknown := true } 0 c.tg mem (ops0 := ops0)
  let verdictOf : Except (Group.Stopped (RTh P) M) (Group.St (RTh P) M × Bool) → Outcome
    | .ok (st, true) => judge la.names mach.isPrivate c wit (st.ths.map (·.state)) st.notes none
    | .ok (_, false) => .unsupported parkedText
    | .error (e, st) =>
      let e := match e with
        | .fault tg (some j) line f => .fault tg (some j) line (match st.ths[j]? with
            | some (.atomic _ _ _ _ _ _ r _) => if r.th.atomicW then GroupEval.atomicFault.asWrite f else f | _ => f)
        | e => e
      judge la.names mach.isPrivate c wit (st.ths.map (·.state)) st.notes (some e)
  let r ← match loop ops (fun _ => false) with | .ok r => pure r | .error w => return un w
  let o := verdictOf r
  let dropped := match r with | .ok (st, _) | .error (_, st) => st.ths.any (·.state.dropped)
  if !(dropped && o matches .confirmed _) then return (o, la.gen)
  match (loop (unknownLoads ops poisonOf) (fun _ => true)).map verdictOf with
  | .error w => return un w
  | .ok (.confirmed w) => return (.confirmed w, la.gen)
  | .ok o => return un s!"with every load unknown after a store the replay drops: {o.text}"

end

/-! ## The certificate hook -/

def hook {P M : Type} [Inhabited P] [Inhabited M] (mach : IR.Module → Machine P M) (cert : Json) (r : Recording) (d : Dispatch)
    (raw : ByteArray) (air : String) (lim : Limits := {}) : CheckM Unit := do
  if (jGet? cert "schema_version").bind intOf != some 2 then unchecked "replay: needs a version-2 certificate"
  let d ← match (jGet? cert "dispatch").bind (jGet? · "renamed_to") with
    | none | some .null => pure d
    | some (.str k) =>
      let h := (k.drop (d.kernel.length + 2)).toString
      if k.startsWith (d.kernel ++ "__") && h.length == 10 && h.all (fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f'))
      then pure { d with kernel := k }
      else unchecked "replay: the certificate renames the kernel otherwise than the target driver"
    | some _ => unchecked "the certificate is malformed"
  let c ← match claimOf (jGet cert "finding") with | .ok c => pure c | .error w => unchecked s!"replay: {w}"
  let fs : List String ← match (jGet? cert "witness").bind (jGet? · "fill") with
    | some (.str s) => pure [s]
    | some (.arr a) => match a.toList.mapM asStr? with
      | some ss => pure ss
      | none => unchecked s!"replay: the certificate's fill of the generated bytes is not one of {fills}"
    | _ => pure []
  if fs.isEmpty || fs.any (!fills.contains ·) then
    unchecked s!"replay: the certificate's fill of the generated bytes is not one of {fills}"
  let text ← (IO.FS.readBinFile air : IO _)
  if some (Sha256.hex (Sha256.hash text)) != jStr? cert "air_sha256" then unchecked "the AIR differs from the certificate's"
  let mod ← match Parse.parseModule text with | .ok m => pure m | .error e => unchecked s!"replay: the AIR does not parse (line {e.line}: {e.msg})"
  let line ← match parseLine raw with | .ok j => pure j | .error e => unchecked s!"replay: the recording line does not parse: {e}"
  let mut got : Array ((Int × String × Nat × Nat) × Bytes) := #[]
  for (x, b) in (jArr cert "inputs").toArray.zip (bindings d) do
    let n := (jGet? x "bytes").bind natOf
    let data ← if jStr? x "from" == some "unknown" then
      if (b.data.isSome || b.before.isSome) && b.valid then
        unchecked s!"input buffer({b.index}) {b.bufferId}: the certificate marks recorded snapshot bytes as unknown"
      pure none
    else match b.data with | some s => pure (some ((← (r.bytes s : IO _)).extract 0 (n.getD s.size))) | none => pure none
    let before ← match jStr? x "before_sha256", b.before with
      | some _, some s => pure (some (← (r.bytes s : IO _))) | _, _ => pure none
    got := got.push ((b.index, b.bufferId, b.offset, b.length), ⟨data, before, b.valid⟩)
  let renderObj := (get? line "render").getD (.obj {})
  if let some ib@(.obj _) := (get? renderObj "index_buffer").orElse fun () => get? line "index_buffer" then
    if (jStr? ib "data").isNone then
      match parseBinding "index_buffer" r.store.isSome ib with
      | .ok b =>
        let data ← match b.data with
          | some s => pure (some (← (r.bytes s : IO _)))
          | none =>
            match jStr? ib "data_blob" with
            | some bid => match r.store with
              | some st => pure (some (← (st.read bid 0 (← st.size bid) : IO _)))
              | none => pure none
            | none => pure none
        if let some bs := data then
          got := got.push ((b.index, b.bufferId, b.offset, b.length), ⟨some bs, none, b.valid⟩)
      | .error _ =>
        let idx := (jInt? ib "index").getD (-1)
        let bufId := jStr ib "buffer_id"
        let valid := jBool ib "data_valid"
        let offset := jNat ib "offset" 0
        let reqLen := jNat ib "length" 0
        if let some st := r.store then
          if let some bid := jStr? ib "data_blob" then
            let bs ← (st.read bid 0 (← st.size bid) : IO _)
            got := got.push ((idx, bufId, offset, reqLen), ⟨some bs, none, valid⟩)
          else if let some bo@(.obj _) := get? ib "blob" then
            if let (some bid, some start, some n) := (jStr? bo "id", jNat? bo "start", jNat? bo "len") then
              if start ≤ offset && offset ≤ start + n then
                let avail := start + n - offset
                let wantLen := match jNat? ib "length" with | some len => min len avail | none => avail
                let bs ← (st.read bid (offset - start) wantLen : IO _)
                got := got.push ((idx, bufId, offset, reqLen), ⟨some bs, none, valid⟩)
  let bytesOf (b : Binding) : Bytes :=
    let exact? := (got.find? (·.1 == (b.index, b.bufferId, b.offset, b.length))).map (·.2)
    let fallback? := exact? <|>
      (if b.index >= 0 then
        (got.find? fun ((i, bid, off, _), _) => i == b.index && bid == b.bufferId && off == b.offset).map (·.2)
       else none)
    fallback?.getD ⟨none, none, true⟩
  let mut outs : Array (String × Outcome) := #[]; let mut usedGen := false
  for fl in fs do
    let (o, gen) := replay (mach mod) mod fl d line bytesOf c lim
    outs := outs.push (fl, o)
    if gen then usedGen := true else break
  let under (fl : String) := if outs.size > 1 then s!" ({fl} fill)" else ""
  if let some (fl, o) := outs.find? (·.2 matches .refuted _) then stop .refuted s!"replay{under fl}: {o.text}"
  if let some (fl, o) := outs.find? (·.2 matches .unsupported _) then unchecked s!"replay{under fl}: {o.text}"
  if usedGen && fills.any (!fs.contains ·) then
    unchecked s!"replay: the certificate's fills {fs} do not cover all required fills {fills} of the unknown bytes"
  let gens := if outs.size > 1 then s!"; the same under the fills {outs.toList.map (·.1)} of the unknown bytes" else ""
  stop .verified s!"replay: {(outs[0]?.map (·.2.text)).getD ""}{gens}"

end AIRLean.Check.Replay
