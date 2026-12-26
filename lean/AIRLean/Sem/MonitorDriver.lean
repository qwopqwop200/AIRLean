import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.Sem.MemDefs
import AIRLean.Sem.IntDefs
import AIRLean.Sem.Float
import AIRLean.Sem.MonitorCore
import AIRLean.Sem.FastDiv
import AIRLean.Sem.Concrete
import AIRLean.Sem.GroupEval
import AIRLean.Sem.ApproxRules
import AIRLean.Sem.CollSh
import AIRLean.Sem.MathTab
import AIRLean.Check.Texture
import AIRLean.Sem.MonitorAddr
import AIRLean.Rec.Case

/-!
# Taint monitor driver (`monitorcheck`)

`lake exe airlean-bin monitorcheck < LAUNCHES`: the taint monitor (`AIRLean.Sem.Monitor`) on the evaluator,
the check behind every DEFINITE finding of a monitored kind (`airlean/lean/monitor.py`, which asks
it the tier of each finding of the interpreter's run).

Input: one directory per line, either a launch (launch.json, `airlean.lean.monitor.write_launch`: the
AIR, the dispatch line as the recording writes it, the threadgroups to run, the seed, the step
budget and the options; `Rec.Case.build` makes the case memory from it as the interpreter's setup
does) or an `tests/leandiff.py` case (`case.json`, docs/developer.md; `tests/lean/test_lean_monitor.py`
compares the findings and shadow tags with the interpreter's on the committed ones).

`--rcp FILE`: the reciprocal table of the GPU (2^23 signed bytes, `airlean/lean/monitor.py` writes
it from `tests/sem_ref/fastdiv.py`'s); without it fast-math division is approximate everywhere.
`--math FILE`: the GPU's math tables (`Sem.MathTab`, `tests/sem_ref/mathtab.py`); without them the
tabled functions are approximate. `--fdiv FILE` instead reads lines `x y` (fp32 bits) and prints
`FastDiv.fdiv` of each. `--case` instead writes the case of each launch to DIR/case/ (for
`tests/lean/test_lean_case.py`, which compares it with the interpreter's setup).

Output per directory: one JSON line, `{"case", "status"}` with `status` `ok`, `unsupported` (with
`reason`: the case cannot be set up) or `error` (the directory cannot be read); for `ok`,
`findings` (`kind`, `line`, `tier`; one per kind and line, a DEFINITE one replacing a SUSPECT
one), `trace` (the trace thread: `[line]` or `[line, tag]` per executed instruction, the tag as
`leandiff._shadow_tag` gives it, the result's shadow once the instruction finished; `!` where the
thread stopped), `cut` (null, or the construct the run stopped at: its findings are those of a
prefix of the interpreter's run) and `unknown` (null, or values the run went on without
computing: a float SIMD reduction's or a texel's, zero and unknown here; an atomic's; a
`simdgroup_matrix` product without `--math`).

The run (`Machine.run_tg`): threadgroups in the case's order, threads in index order, each until
it ends or waits; then the SIMD-group collectives (per SIMD group, the lanes waiting at the site
of the smallest key take part; `fireCollectives`), and when none is left, a threadgroup barrier
that every live thread waits at releases them. After an out-of-bounds load or store a thread goes
on as Python's does (`afterOob`); another fault ends it. Atomics are computed in this order,
their results and allocations unknown (`atomicDo`); views of one MTLBuffer share their bytes
(`Peers`); pointers the host stored are stored in this run's encoding, other reads of their
bytes read the host's (`Slots`); raw GPU addresses in a recorded range are accessed at their
allocation (`MonitorAddr.gaSubst`); `simdgroup_matrix` loads and stores run element by element
(`matRun`), products are `Combine`'s with the GPU's tables (`--math`); texture calls
are answered as the replay answers them (`texAnswer`). Constructs `Sem.Concrete` does not cover
end the run (`cut`). The use of an uninitialised threadgroup read is
reported at the end of the threadgroup unless two threads accessed a word of it in one barrier
interval (`Monitor.Races`).

The primitives (`ops`) are a concrete `Ops Mem` over `Sem.Int`, `Sem.Float`, `Sem.Mem` and
`Sem.Layout`, with `Sem.Concrete.call` for calls.
-/

open Lean (Json)
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules
open AIRLean.Sem.Monitor AIRLean.Sem.ApproxRules AIRLean.Sem.MonitorAddr

namespace MonitorCheck

/-! ## Primitives -/

def unsup {α : Type} (w : String) : R α := .error (.unsupported w)

def iflags (fl : Flags) : IntSpec.IntFlags :=
  { nsw := fl.contains "nsw", nuw := fl.contains "nuw", exact := fl.contains "exact" }

def fkindOf : Ty → Option FKind
  | .float k => some k
  | .vec _ (.float k) => some k
  | _ => none

def idxOf : Val → R (Nat × UInt64)
  | .int w b => pure (w, b)
  | .wide w lo _ => if okWide w then pure (64, lo) else unsup s!"gep index i{w}"
  | _ => unsup "gep index"

/-- Is the call's result approximate (`intrinsics.approx`): a float intrinsic not exact on the
GPU. -/
def callApprox (name : String) (k : FKind) : Bool :=
  match name.splitOn "." with
  | "air" :: "convert" :: _ => false
  | "air" :: fam :: _ => !Float.exactAir fam k
  | "llvm" :: base :: _ => !Float.exactLlvm base
  | _ => true

/-! ## Views of one MTLBuffer -/

/-- Allocations that share bytes (`Machine._link_views`): views of one MTLBuffer with logical
lengths, or one MTLBuffer bound in two address spaces. Each is an allocation of its own size here
(its accesses are checked against it); for each, the other allocations of its MTLBuffer with the
distance `d` that makes its byte `o` their byte `o + d`. Every write to one is passed on to the
others, bytes (`syncBytes`) and byte shadows (`syncShs`), so that they hold what the
interpreter's one shared array holds. -/
abbrev Peers := Std.HashMap Nat (Array (Nat × Int))

/-- The part of bytes `[o, o + n)` of an allocation of `size` bytes that is in a peer of `size'`
bytes at distance `d`: its offset there, the peer's offset and the length. -/
def overlap (size o n : Nat) (d : Int) (size' : Nat) : Option (Nat × Nat × Nat) :=
  let a : Int := max (o : Int) (max 0 (-d))
  let b : Int := min ((o + n : Nat) : Int) (min (size : Int) ((size' : Int) - d))
  if a < b then some (a.toNat, (a + d).toNat, (b - a).toNat) else none

/-- Bytes `[o, o + n)` of allocation `id` (data and states) copied to its peers. -/
def Peers.syncBytes (ps : Peers) (m : Mem) (id o n : Nat) : Mem := Id.run do
  let some qs := ps.get? id | return m
  let some a := m.get? id | return m
  let mut m := m
  for (q, d) in qs do
    let some b := m.get? q | continue
    let some (x, y, k) := overlap a.size o n d b.size | continue
    let b' := b.put y (a.data.extract x (x + k)) (a.state.extract x (x + k)) k
    m := { allocs := m.allocs.set! (q - firstId) b' }
  return m

/-- Does call `name` write memory (`Concrete.call`: `llvm.memcpy`, `memmove`, `memset`, the
exponent of `frexp`, the cosine of `sincos`, a `simdgroup_matrix` store)? -/
def writesMem (name : String) : Bool :=
  hasSub name "memcpy" || hasSub name "memmove" || hasSub name "memset" || hasSub name "frexp" ||
    isSincos name || hasSub name "simdgroup_matrix_8x8_store"

/-- After a call that wrote `m0` into `m`: each allocation with peers whose bytes changed passes
them on (a call writes one destination). -/
def Peers.syncCall (ps : Peers) (m0 m : Mem) : Mem :=
  ps.fold (fun m id _ => match m0.get? id, m.get? id with
    | some a, some b => if a.data == b.data && a.state == b.state then m else ps.syncBytes m id 0 b.size
    | _, _ => m) m

def sameBad (x y : Bad) : Bool :=
  x.kind == y.kind && x.line == y.line && x.taint == y.taint && x.part == y.part && x.loc == y.loc

def sameSh (a b : MemSh) : Bool :=
  a.size == b.size && a.st == b.st && a.bads.size == b.bads.size && a.bads.fold (fun ok k x => ok && (b.bads.get? k).any (sameBad x)) true

/-- Byte shadows `[o, o + n)` of allocation `id` copied to its peers. -/
def Peers.syncShs (ps : Peers) (ms : MemShs) (id o n : Nat) : MemShs := Id.run do
  let some qs := ps.get? id | return ms
  let some (a, _) := ms.get? id | return ms
  let mut ms := ms
  for (q, d) in qs do
    let some (b, sp) := ms.get? q | continue
    let some (x, y, k) := overlap a.size o n d b.size | continue
    ms := ms.insert q (copyBytes a x b y k, sp)
  return ms

/-- After a step that may have changed the byte shadows of any allocation (`ms0` before it): each
allocation with peers whose shadows changed passes them on. When two of one MTLBuffer changed,
the copy would lose what one of them got: all of them become unknown (`MemSh.taintAll`). -/
def Peers.syncChanged (ps : Peers) (ms0 ms : MemShs) : MemShs := Id.run do
  let changed := ps.fold (fun acc id _ => match ms0.get? id, ms.get? id with
    | some (a, _), some (b, _) => if sameSh a b then acc else acc.push id
    | _, _ => acc) #[]
  let mut ms := ms
  for id in changed do
    let qs := (ps.get? id).getD #[]
    if qs.any fun (q, _) => changed.contains q then
      for k in (qs.map (·.1)).push id do
        ms := ms.modify k fun (c, sp) => (c.taintAll, sp)
    else
      ms := ps.syncShs ms id 0 (((ms.get? id).map (·.1.size)).getD 0)
  return ms

/-- What a step of `op` may change of the byte shadows of allocations with peers (`TSh` and the
registers before it; `Monitor.mstep`): `none` nothing; `some (some (id, o, n))` those bytes only
(a store through an exact address: `addrTaint` taints nothing); `some none` anything (a store
through another address, a call, an atomic, a branch into a tainted region: `syncChanged`). -/
def shWrites (L : Layout) (ps : Peers) (regs : Array Val) (sh : TSh) : POp → Option (Option (Nat × Nat × Nat))
  | .store ty _ a _ =>
    let s := (shOf sh.regs a).summary
    match ptrOf? (fetch regs a), L.info ty with
    | some q, .ok i =>
      if !(s.isExact && s.bad.isNone) then some none
      else if ps.contains q.alloc && q.off ≥ 0 then some (some (q.alloc, q.off.toNat, i.size))
      else none
    | _, _ => some none
  | .condbr c .. | .switch c .. =>
    let s := (shOf sh.regs c).summary
    if sh.path.high || (s.isExact && s.bad.isNone) then none else some none
  | .ext .. | .atomicrmw .. | .cmpxchg .. | .sync .. => some none
  | _ => none

/-! ## Pointers the host stored -/

/-- Where the setup stored pointers (argument buffers, `Machine._setup_pointer_targets`; the
case's `slots`): per allocation, the offsets of their 8 bytes, which hold this run's encoding of
the pointer (`Ptr.toAddr?`, `putPtr`). A load of a pointer at one of them reads it with the
holder's shadow; any other load that touches one reads bytes that are not the GPU's (the
interpreter's encoding of a pointer is not the GPU address): its result is unknown, as in the
replay (`Check/Replay.lean`, `storedPointers`). -/
abbrev Slots := Std.HashMap Nat (Array (Nat × Option ByteArray))

def slotTouched (sl : Slots) (q : Ptr) (n : Nat) : Bool :=
  (sl.get? q.alloc).any fun ps => ps.any fun (s, _) => q.off < ((s + 8 : Nat) : Int) && (s : Int) < q.off + n

/-- Does a load of `ty` through `q` read stored-pointer bytes other than as that pointer? -/
def slotData (L : Layout) (sl : Slots) (q : Ptr) (ty : Ty) : Bool :=
  match L.info ty with
  | .ok i => slotTouched sl q i.size &&
      !(ty matches .ptr .. && i.size == 8 && (sl.get? q.alloc).any (·.any (·.1 == q.off.toNat)) && q.off ≥ 0)
  | .error _ => slotTouched sl q 1

/-- The value a load of `ty` (not a pointer) through `q` reads when its bytes all lie in one slot
whose recorded bytes the case gives (the case's fifth number): the host's bytes, the GPU address
it stored, as the replay reads them (`Check.slotBytes`, `slotAt`). -/
def slotValue (L : Layout) (sl : Slots) (q : Ptr) (ty : Ty) : Option Val := do
  if ty matches .ptr .. then none
  let n ← (L.info ty).toOption.map (·.size)
  let (s, bs?) ← (sl.get? q.alloc).bind (·.find? fun (s, _) =>
    (s : Int) ≤ q.off && q.off + n ≤ ((s + 8 : Nat) : Int))
  let bs ← bs?
  let o := q.off.toNat - s
  (L.decode ty (bs.extract o (o + n)) (ByteArray.mk (Array.replicate n stInit)) 0).toOption

/-- Does `v` point into an allocation holding pointers the host stored? -/
def slotHolder (sl : Slots) (v : Val) : Bool :=
  match v with
  | .ptr _ q => sl.contains q.alloc
  | _ => false

/-- Memory `m` with the pointer `⟨tgt, off⟩` stored at byte `pos` of allocation `id`. -/
def putPtr (m : Mem) (id pos tgt : Nat) (off : Int) : Option Mem := do
  let a ← m.get? id
  let x ← (⟨tgt, off⟩ : Ptr).toAddr?
  if pos + 8 > a.size then none else
  let bs := ByteArray.mk ((List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8).toArray
  some { allocs := m.allocs.set! (id - firstId) (a.put pos bs (ByteArray.mk (Array.replicate 8 stInit)) 8) }

/-! ## Textures -/

abbrev Tex := AIRLean.Check.Texture.Tex

/-- The answer to a texture call (`Check/Texture.lean`, as the replay answers it; a value it
does not know is zero here, `zeroOf`): the result, whether it is unknown, and the bytes an exact
read of a buffer texture's texel loaded (their byte shadows decide whether it is unknown). -/
def texAnswer (texs : Array Tex) (zeroOf : Ty → Option Val) (name : String) (ty : Ty)
    (args : Array Val) (m : Mem) : Except String (Option Val × Bool × Option (Group.Loc × Nat)) :=
  match AIRLean.Check.Texture.call texs zeroOf name ty args with
  | .fail w => .error w
  | .now v unk => pure (v, unk, none)
  | .load l n u k => match Concrete.bytes.load m l n with
    | .ok bs => match k bs with
      | some v => pure (some v, false, some (l, n))
      | none => pure (some u, true, none)
    | .error _ => pure (some u, true, none)
  | .store .. => .error "aliased buffer texture write"

/-- Does a call with operands `args` name a texture or sampler handle? -/
def texCall (texs : Array Tex) (args : Array Val) : Bool :=
  !texs.isEmpty && args.any fun a => (AIRLean.Check.Texture.handle? texs a).isSome

def ops (L : Layout) (ftz : Bool) (rcp? : Option ByteArray := none) (peers : Peers := {})
    (texs : Array Tex := #[]) (zeroOf : Ty → Option Val := fun _ => none) :
    Ops Mem where
  ibin op fl _ x y :=
    if Int.Wide.isWide x || Int.Wide.isWide y then Int.Wide.binop op (iflags fl) x y
    else Int.V.binop op (iflags fl) x y
  icmp p _ x y :=
    if Int.Wide.isWide x || Int.Wide.isWide y then Int.Wide.icmpV p x y
    else Int.V.icmpV p x y
  fbin op fl k x y := match Concrete.fbinOf op, x, y, rcp? with
    | some .div, .flt _ a, .flt _ b, some t =>
      if fl.contains FastDiv.fastFlag then pure (.flt k (FastDiv.fdiv t a b))
      else pure (.flt k (Float.binop .div k ftz a b).bits)
    | some o, .flt _ a, .flt _ b, _ => pure (.flt k (Float.binop o k ftz a b).bits)
    | _, _, _, _ => unsup "fbin"
  fneg _ k x := match x with
    | .flt _ a => pure (.flt k (Float.fneg k a))
    | _ => unsup "fneg"
  fcmp p _ k x y := match x, y with
    | .flt _ a, .flt _ b => pure (.int 1 (if Float.fcmp p k ftz a b then 1 else 0))
    | _, _ => unsup "fcmp"
  icast op _ d x := match d with
    | .int w =>
      if okWide w || Int.Wide.isWide x then Int.Wide.cast op w x
      else Int.V.cast op w x
    | _ => unsup "icast"
  fcast op _ s d x := match op, s, d, x with
    | .fpext, .float k, .float ko, .flt _ a => pure (.flt ko (Float.fpext k ko ftz a))
    | .fptrunc, .float k, .float ko, .flt _ a => pure (.flt ko (Float.fptrunc k ko ftz a))
    | .sitofp, .int w, .float ko, .int _ a => pure (.flt ko (Float.itof true w ko a).bits)
    | .uitofp, .int w, .float ko, .int _ a => pure (.flt ko (Float.itof false w ko a).bits)
    | .sitofp, .int w, .float ko, .wide _ lo hi =>
      if okWide w then pure (.flt ko (Float.itofWide true w ko lo hi).bits) else unsup "fcast"
    | .uitofp, .int w, .float ko, .wide _ lo hi =>
      if okWide w then pure (.flt ko (Float.itofWide false w ko lo hi).bits) else unsup "fcast"
    | .fptosi, .float k, .int w, .flt _ a =>
      if okWide w then pure ((Float.fptoiWide true w k a).getD (.poison (.int w)))
      else pure ((Float.fptoi true w k a).elim (.poison (.int w)) (.int w))
    | .fptoui, .float k, .int w, .flt _ a =>
      if okWide w then pure ((Float.fptoiWide false w k a).getD (.poison (.int w)))
      else pure ((Float.fptoi false w k a).elim (.poison (.int w)) (.int w))
    | _, _, _, _ => unsup "fcast"
  pcast op _ d x := match op, d, x with
    | .ptrtoint, .int w, .ptr _ p => match p.toAddr? with
      | some a =>
        if okWide w then pure (wideOfNat w a.toNat)
        else pure (.int w (a &&& mask w))
      | none => unsup "ptrtoint"
    | .inttoptr, .ptr _ as, .int _ a => pure (.ptr as (Ptr.ofAddr a))
    | .inttoptr, .ptr _ as, .wide _ lo _ => pure (.ptr as (Ptr.ofAddr lo))
    | .addrspacecast, .ptr _ as, .ptr as0 p => pure (.ptr (if p.alloc == 0 then as else as0) p)
    | _, _, _ => unsup "pcast"
  bitcast s d x := match s, d, x with
    | .int w, .float k, .int _ b => if w == k.bits then pure (.flt k b) else unsup "bitcast"
    | .float k, .int w, .flt _ b => if w == k.bits then pure (.int w b) else unsup "bitcast"
    | .int w, .int w', v => if w == w' then pure v else unsup "bitcast"
    | .float k, .float k', v => if k == k' then pure v else unsup "bitcast"
    | _, _, _ => do     -- through the bytes (a poison or undef lane spoils the bytes it covers)
      let n := (← L.info s).size
      if n != (← L.info d).size || !Concrete.bitcastOk L s d then unsup "bitcast" else
      let (b, st) ← L.encode s x n
      L.decode d b st 0
  pcmp p x y := match x, y with
    | .ptr _ a, .ptr _ b => match a.toAddr?, b.toAddr? with
      | some u, some v => pure (.int 1 (if Int.icmp p 64 u v then 1 else 0))
      | _, _ => unsup "pointer compare"
    | _, _ => unsup "pointer compare"
  gep src _ b idx := match b with
    | .ptr as p => do
      let is ← idx.toList.mapM idxOf
      let off ← L.gepOffset src is
      -- address arithmetic wraps at 64 bits
      let q := (p.off + off) % (2 ^ 64 : Int)
      pure (.ptr as ⟨p.alloc, if q ≥ 2 ^ 63 then q - 2 ^ 64 else q⟩)
    | _ => unsup "gep base"
  alloca m ty n _ := do
    let sz := (← L.info ty).alloc * n
    let (m', p) := m.alloc .alloca 0 sz
    pure (m', .ptr 0 p)
  free m v := match v with
    | .ptr _ p => m.kill p.alloc
    | _ => m
  load m ty v _ := match v with
    | .ptr _ p => do pure (← Mem.load L m ty p).1
    | _ => unsup "load address"
  store m ty v x _ := match x with
    | .ptr _ p => do
      let m' ← Mem.store L m ty v p
      if peers.isEmpty then pure m' else
      pure (peers.syncBytes m' p.alloc p.off.toNat (← L.info ty).size)
    | _ => unsup "store address"
  call ctx name rty args m :=
    if name.startsWith "llvm.experimental.noalias" then pure (none, m)
    else if texCall texs args then match texAnswer texs zeroOf name rty args m with
      | .ok (v, _, _) => pure (v, m)
      | .error w => unsup w
    -- the interpreter's 0 (`texture.make`)
    else if name == "air.get_read_sampler" && args.isEmpty then pure (some (.ptr 2 Ptr.null), m)
    else if peers.isEmpty || !writesMem name then Concrete.call L ftz ctx name rty args m
    else do
      let (v, m') ← Concrete.call L ftz ctx name rty args m
      pure (v, peers.syncCall m m')
  approx i := match i.op with
    | .bin .fdiv _ _ => match fkindOf i.ty with
      | some k => Float.rcpDivision .div i.flags k
      | none => false
    | .call n _ _ _ =>
      if PackedFloat.isPackedNumeric n then false
      else if Concrete.isApproxGeomOrPack n then true
      else match fkindOf i.ty with
      | some k => callApprox n k
      | none => false
    | _ => false

/-! ## Cases -/

abbrev M := ExceptT String IO

/-- Standard base64 (`base64.b64decode`); `none` on a character outside the alphabet. -/
def base64? (t : String) : Option ByteArray := Id.run do
  let digit (c : Char) : Option Nat :=
    if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
    else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
    else if c == '+' then some 62 else if c == '/' then some 63 else none
  let mut out := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for c in t.toList do
    if c == '=' then break
    let some v := digit c | return none
    acc := (acc <<< 6 ||| v) % 2 ^ 14
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      out := out.push (acc >>> bits).toUInt8
  return some out

private def fcValueAux (fuel : Nat) (L : Layout) (t : Ty) (v : Json) : M Val := do
  match fuel with
  | 0 => throw "unsupported: function constant nesting depth exceeded"
  | fuel + 1 =>
    match L.resolve t, v with
    | .int w, .bool b =>
      if 1 ≤ w ∧ w ≤ 64 then pure (.int w (if b then 1 else 0))
      else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w (if b then 1 else 0))
      else throw s!"unsupported: function constant integer width i{w}"
    | .int w, .num n =>
      if n.exponent = 0 then
        if 1 ≤ w ∧ w ≤ 64 then pure (.int w (Float.intBits w n.mantissa))
        else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w n.mantissa)
        else throw s!"unsupported: function constant integer width i{w}"
      else throw "unsupported: non-integral function constant for an integer"
    | .float k, .num n => pure (.flt k (Float.cvtR .double k (Float.rndFor k) n.toFloat.toBits))
    | .float k, .bool b => pure (.flt k (Float.cvtR .double k (Float.rndFor k) (if b then (1.0 : _root_.Float) else 0).toBits))
    | .vec n e, .arr xs =>
      let xs := (xs.toList ++ List.replicate n (Json.num 0)).take n
      pure (.vec (← xs.toArray.mapM (fcValueAux fuel L e)))
    | .vec n e, x => pure (.vec (Array.replicate n (← fcValueAux fuel L e x)))
    | _, _ => throw "unsupported: function constant type"

/-- The value of function constant `v` for a global of type `t` (`Machine._init_function_constant`
`conv`; `LeanEval.fcValue`). -/
def fcValue (L : Layout) (t : Ty) (v : Json) : M Val := fcValueAux 1024 L t v

def jget (j : Json) (k : String) : M Json := match j.getObjVal? k with
  | .ok v => pure v
  | .error e => throw e

def jnat (j : Json) : M Nat := match j.getNat? with
  | .ok v => pure v
  | .error e => throw e

def jarr (j : Json) : M (Array Json) := match j.getArr? with
  | .ok v => pure v
  | .error e => throw e

def jstr (j : Json) : M String := match j.getStr? with
  | .ok v => pure v
  | .error e => throw e

def dim3 (j : Json) : M Dim3 := do
  let a ← jarr j
  pure ⟨← jnat a[0]!, ← jnat a[1]!, ← jnat a[2]!⟩

def ranges (j : Json) : M (Array (Nat × Nat)) := do
  (← jarr j).mapM fun r => do
    let a ← jarr r
    pure (← jnat a[0]!, ← jnat a[1]!)

/-- Python's shadow tag (`leandiff._shadow_tag`). -/
def tagSh (s : Sh) : String :=
  match s.bad with
  | some b => match b.kind with
    | .overflow => "int-overflow" | .undef => "undef" | .gepOob => "gep-oob"
    | .uninit => "uninit" | .inactive => "inactive" | .stale => "stale" | .race => "race"
  | none => match s.lvl with
    | .exact => "" | .apx => "a" | _ => "t"

private def tagAux (fuel : Nat) (s : Shd) : String :=
  match fuel with
  | 0 => "t"
  | fuel + 1 =>
    match s with
    | .one x => tagSh x
    | .many xs =>
      let ts := xs.map fun x => match tagAux fuel x with | "" => "0" | t => t
      if ts.all (· == "0") then "" else ",".intercalate ts.toList

def tag (s : Shd) : String := tagAux 10000 s

structure Run where
  findings : Std.HashMap (String × Nat) Tier := {}
  order : Array (String × Nat) := #[]
  trace : Array (Nat × String) := #[]
  /-- Why the run ended early: a construct the check does not cover. The findings are those of
  the run so far, a prefix of the interpreter's run. -/
  cut : Option String := none
  /-- What the run did not compute (a float SIMD reduction's value: Lean goes on with zero,
  unknown, so what depends on it is SUSPECT here whatever Python says), or a thread it stopped
  at a fault where the interpreter's goes on. -/
  unknown : Option String := none

def Run.add (r : Run) (f : Finding) : Run :=
  match r.findings.get? (f.kind, f.line) with
  | some .definite => r
  | some .suspect => if f.tier == .definite then { r with findings := r.findings.insert (f.kind, f.line) f.tier } else r
  | none => { r with findings := r.findings.insert (f.kind, f.line) f.tier, order := r.order.push (f.kind, f.line) }

/-- A thread waiting at a SIMD-group collective or barrier (`coll = none`), with what the
collective needs: its site `(function, line)` and scheduling key, this lane's operands and their
shadows, the result's type and register, and the trace entry of the call (if traced). -/
structure Wait where
  site : Nat × Nat
  prio : Nat
  coll : Option Group.Coll
  ty : Ty
  args : Array Val
  shs : Array Shd
  dst : Nat
  line : Nat
  entry : Option Nat
  deriving Inhabited

inductive TState where
  | ready | barrier | done
  | coll (w : Wait)
  deriving Inhabited

structure TH where
  t : Thread
  sh : TSh
  st : TState
  /-- Trace entries waiting for a callee's return, innermost first. -/
  pend : List Nat := []
  deriving Inhabited

/-- The thread after an out-of-bounds load or store or a scalar integer division by zero `ins`
it stopped at, and the shadow of the result (`none`: a store); `none` for another instruction. -/
def afterOob (L : Layout) (ins : PI) (t : Thread) : Option (Thread × Option Shd) :=
  match ins.op with
  | .ibin op _ _ a _ =>
    -- a scalar division by zero or `INT_MIN / -1` (`compile.py`'s integer division): zero, or
    -- the dividend for an overflowing `sdiv`, unknown
    match fetch t.regs a with
    | .int w x =>
      let v : Val := .int w (if op == .sdiv && x == (1 : UInt64) <<< (w - 1).toUInt64 then x else 0)
      some ({ t with pc := t.pc + 1, regs := t.regs.setIfInBounds ins.dst v, steps := t.steps + 1 },
            some (.one { lvl := .gen }))
    | .wide w lo hi =>
      let v : Val := if op == .sdiv && wideToInt w lo hi == -(2 ^ (w - 1) : Int) then .wide w lo hi else .wide w 0 0
      some ({ t with pc := t.pc + 1, regs := t.regs.setIfInBounds ins.dst v, steps := t.steps + 1 },
            some (.one { lvl := .gen }))
    | _ => none
  | .load ty _ _ => do
    let i ← (L.info ty).toOption
    let v ← (L.decode ty (zeros i.size) (zeros i.size) 0).toOption
    let t' := { t with pc := t.pc + 1, regs := t.regs.setIfInBounds ins.dst v, steps := t.steps + 1 }
    some (t', some (.one { lvl := .gen }))
  | .store .. => some ({ t with pc := t.pc + 1, steps := t.steps + 1 }, none)
  | _ => none

/-- The memory an atomic `op` accesses: its address operand, bytes, whether it writes, and the
expected value's pointer of an `air.atomic` compare-exchange (`intrinsics._air_atomic`). -/
def atomicAccess (L : Layout) (regs : Array Val) : POp → Option (Opnd × Nat × Bool × Option Opnd)
  | .atomicrmw _ _ ty a _ => (L.info ty).toOption.map fun i => (a, i.size, true, none)
  | .cmpxchg _ _ _ _ a c _ => match fetch regs c with
    | .int w _ => some (a, w / 8, true, none)
    | .flt k _ => some (a, k.bits / 8, true, none)
    | _ => none
  | .sync (.atomic name) _ as _ => do
    let isCohStore := name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent."
    let a ← if isCohStore then as[1]? else as[0]?
    let last ← (name.splitOn ".").getLast?
    let bytes ← match GroupEval.fkindOf last, GroupEval.vecAtomicTy? last with
      | some k, _ => some (k.bits / 8)
      | _, some (vn, .float k) => some (vn * (k.bits / 8))
      | _, some (vn, .int w) => some (vn * (w / 8))
      | _, _ => ((last.drop 1).toString.toNat?).map (· / 8)
    let cas := hasSub name ".cmpxchg"
    some (a, bytes, !hasSub name ".load", if cas then as[1]? else none)
  | _ => none

/-- The type of the value atomic `op` (`Eval`'s `.atomic` stop, `vals` its operands) accesses:
an `atomicrmw`'s, a `cmpxchg`'s compared value's, the suffix of an `air.atomic` name. -/
def atomicTy (op : AtomicOp) (ty : Ty) (vals : Array Val) : Option Ty :=
  match op with
  | .rmw .. => some ty
  | .cmpxchg .. => match (vals[0]? : Option Val) with
    | some (.int w _) => some (.int w)
    | some (.flt k _) => some (.float k)
    | _ => none
  | .air name =>
    let s := (name.splitOn ".").getLastD ""
    match GroupEval.fkindOf s, GroupEval.vecAtomicTy? s with
    | some k, _ => some (.float k)
    | _, some (vn, ety) => some (.vec vn ety)
    | none, none => if s.startsWith "i" then (s.drop 1).toString.toNat?.map .int else none

/-- Is `x` a result of atomic `op` of type `ty`? -/
def fits (op : AtomicOp) (ty : Ty) (x : Val) : Bool :=
  match ty, x, op with
  | .int w, .int w' _, _ => w == w'
  | .float k, .flt k' _, _ => k == k'
  | .vec n _, .vec es, _ => es.size == n
  | _, .agg _, .cmpxchg .. => true
  | _, _, _ => false

/-- Atomic `op` on the value `old` at its location, as the interpreter computes it
(`intrinsics._air_atomic`, `make_llvm_atomicrmw`; `GroupEval.atomicY` without the scheduler):
the value it writes there (`none`: none) and its result; `exp` is an `air` compare-exchange's
expected value. `none`: not computed here. -/
def atomicDo (op : AtomicOp) (vals : Array Val) (old : Val) (exp : Option Val) :
    Option (Option Val × Option Val) :=
  match op, old with
  | .rmw o _, .int w x => do
    let .int _ v ← vals[0]? | none
    let y ← (GroupEval.rmw o w x v).toOption
    some (some (.int w y), some old)
  | .rmw o _, .flt k x => do
    let .flt _ v ← vals[0]? | none
    let y ← (GroupEval.rmwF o k x v).toOption
    some (some (.flt k y), some old)
  | .cmpxchg .., .int w x => do
    let .int _ c ← vals[0]? | none
    let .int _ nv ← vals[1]? | none
    some (if x == c then some (.int w nv) else none, some (.agg #[old, .int 1 (if x == c then 1 else 0)]))
  | .cmpxchg .., .flt k x => do
    let .flt _ c ← vals[0]? | none
    let .flt _ nv ← vals[1]? | none
    some (if x == c then some (.flt k nv) else none, some (.agg #[old, .int 1 (if x == c then 1 else 0)]))
  | .air name, _ =>
    let parts := name.splitOn "."
    let signed := (parts.drop 4).dropLast.contains "s"
    match parts[3]?.getD "", old with
    | "load", _ => some (none, some old)
    | "store", _ => vals[0]?.map fun v => (some v, none)
    | "cmpxchg", .int w x => do
      let .int _ e ← exp | none
      let .int _ nv ← vals[1]? | none
      some (if x == e then some (.int w nv) else none, some old)
    | "cmpxchg", .flt k x => do
      let .flt _ e ← exp | none
      let .flt _ nv ← vals[1]? | none
      some (if x == e then some (.flt k nv) else none, some old)
    | op, .int w x => do
      let o ← GroupEval.airRmw op signed
      let .int _ v ← vals[0]? | none
      let y ← (GroupEval.rmw o w x v).toOption
      some (some (.int w y), some old)
    | op, .flt k x => do
      let o ← GroupEval.airRmwF op
      let .flt _ v ← vals[0]? | none
      let y ← (GroupEval.rmwF o k x v).toOption
      some (some (.flt k y), some old)
    | _, _ => none
  | _, _ => none

/-- A thread stopped at its fault at `line` where the interpreter's may go on: later findings of
the interpreter's are not decided here (`unknown`). -/
def stopped (r : Run) (line : Nat) : Run :=
  if r.unknown.isSome then r else { r with unknown := some s!"a thread stopped at its fault at line {line}" }

/-- The run cut short at the instruction of trace entry `k` (marked `!` when traced). -/
def cutAt (r : Run) (tr : Bool) (k : Nat) (why : Option String) : Run :=
  { r with cut := why, trace := if tr then r.trace.modify k fun (l, _) => (l, "!") else r.trace }

/-- Zero in place of the `undef` of an approximate collective result. -/
def zeroOf : Val → Val
  | .undef (.float k) => .flt k 0
  | .undef (.vec n (.float k)) => .vec (Array.replicate n (.flt k 0))
  | v => v

/-- Fire the collective of each SIMD group whose lanes wait at one (`Machine.run_tg`,
`intrinsics.fire_collective`): the lanes at the site with the smallest scheduling key take part.
An error is why the run stops there. The last component: what was not computed (a float
reduction's result; a `simdgroup_matrix` product unless `measured`, the GPU's math tables given). -/
def fireCollectives (ths : Array TH) (measured : Bool) :
    Except String (Array TH × Array (Nat × Shd) × Option String) := do
  let mut ths := ths
  let mut unk : Option String := none
  let mut tags : Array (Nat × Shd) := #[]
  let tidx (th : TH) := th.t.ctx.tidx
  let sgs := (ths.filterMap fun th => match th.st with
    | .coll _ => some (tidx th / Group.SIMD) | _ => none).toList.eraseDups
  for sg in sgs do
    let waiting := (ths.zipIdx.filter fun (th, _) =>
      tidx th / Group.SIMD == sg && th.st matches .coll _).toList
    let ws := waiting.filterMap fun (th, i) => match th.st with
      | .coll w => some (i, th, w) | _ => none
    let some (_, _, best) := ws.foldl (fun b x => match b with
      | some (_, _, bw) => if x.2.2.prio < bw.prio then some x else b
      | none => some x) none | continue
    let lanes := (ws.filter fun (_, _, w) => w.site == best.site).toArray.qsort
      fun (_, a, _) (_, b, _) => tidx a < tidx b
    let release (ths : Array TH) (i : Nat) (th : TH) (w : Wait) (v : Option Val) (s : Shd) :
        Array TH :=
      let sh := if w.dst == 0 then th.sh
        else { th.sh with regs := th.sh.regs.setIfInBounds w.dst (writeSh th.sh.path s) }
      ths.set! i { th with t := resume th.t v, sh, st := .ready }
    match best.coll with
    | none => for (i, th, w) in lanes do ths := release ths i th w none .exact
    | some c =>
      let cs := lanes.toList.map fun (_, th, w) => (tidx th, (c, w.args))
      let outs ← match Group.combine cs with
        | .ok o => pure o
        | .error (.unsupported w) => throw s!"unsupported: {w}"
        | .error _ => throw "unsupported: collective operands"
      -- a float reduction or scan: the value is not computed here (`Group.collAll`); zero,
      -- unknown
      let unknown := outs.any (·.approx)
      let outs := outs.map fun o => if o.approx then { o with val := zeroOf o.val } else o
      if unknown && unk.isNone then unk := some "float SIMD reduction"
      -- a product without the GPU's measured fma chain: not computed (the replay's `mmaUnknown`)
      let mmaUnk := !measured && c.kind matches .mma _
      if mmaUnk && unk.isNone then unk := some "simdgroup_matrix"
      -- where each lane's result comes from (data movement)
      let ids ← if !CollSh.moves c.kind then pure #[] else match CollSh.srcIds cs with
        | .ok o => pure o
        | .error _ => throw "unsupported: collective operands"
      let act : Array (Option (Array Shd × Bool)) := lanes.foldl (fun a (_, th, w) =>
        a.set! (tidx th % Group.SIMD) (some (w.shs, th.sh.path.high))) (Array.replicate Group.SIMD none)
      let vlen := match best.ty with | .vec n _ => some n | _ => none
      let shs := CollSh.collShs c best.line vlen act ids
      -- the value's bits are unknown here; a poison-like operand still makes it one
      let shs := if unknown || mmaUnk then shs.map (·.map unknownSh) else shs
      for (i, th, w) in lanes do
        let o := outs.getD (tidx th % Group.SIMD) default
        let s := shs.getD (tidx th % Group.SIMD) .exact
        ths := release ths i th w (if w.ty == .void then none else some o.val) s
        if let some k := w.entry then tags := tags.push (k, writeSh th.sh.path s)
  return (ths, tags, unk)

/-- `simdgroup_matrix` access `a` (`matAccess`) at `ins` with operands `args` run as the
interpreter runs it (`intrinsics._simdgroup_matrix`: `Machine.load_slow` or `store_slow` for each of
the lane's two elements; `Finder.elemLoad`, `elemStore`): an element in bounds is read with the
shadow of its bytes (`loadSh`), raised when the address is not exact (`addrUse`), or written with
its shadow as a store writes it (`addrTaint`, `reportable`, `storeSh`; its bytes passed to the
peers); one out of bounds is reported through the address shadow (after a poison-like address's
use) and reads zero, unknown, or writes nothing. A load's other lanes are undef. The thread, the
memory, its shadows and the findings after it; `none` (the evaluator's step instead) when the
element type has no layout or an element's access fails otherwise. -/
def matRun (env : Env Mem) (mf : MFn) (peers : Peers) (t : Thread) (m : Mem) (sh0 : TSh)
    (ms0 : MemShs) (ins : PI) (a : Bool × Opnd × Ty × Nat × Ptr × Ptr) (args : Array Opnd) :
    Option (Thread × Mem × TSh × MemShs × Array Finding) := do
  let (store, pop, e, esz, p0, p1) := a
  let L := env.layout
  let regs := t.regs
  let pa := sh0.path
  let line := ins.line
  let lt ← ltree L 64 e 0
  let ops := args.extract (if store then 1 else 0) args.size
  let asSh := matAddrSh sh0.regs ops ((fetch regs (ops.getD 1 (.const unset))) matches .int ..)
  let kind := if store then "oob-write" else "oob-read"
  -- an element out of bounds: a poison-like address's use, then the access (`check_access`)
  let oob : Array Finding :=
    (match asSh.bad with
      | some b => if b.kind == Kind.gepOob then #[] else (Finding.use? line pa asSh .address).toArray
      | none => #[]).push (Finding.access kind line pa asSh)
  let next (t : Thread) : Thread := { t with pc := t.pc + 1, steps := t.steps + 1 }
  if !store then
    let (out, taint) := addrUse false line pa asSh #[]
    let elem (q : Ptr) : Option (Val × Shd × Array Finding) :=
      match m.access q esz false with
      | .ok _ => do
        let v ← (Mem.load L m e q).toOption.map (·.1)
        let s := match ms0.get? q.alloc with
          | some (cell, _) => loadSh cell q.alloc q.off.toNat line lt
          | none => .one { lvl := .both }
        pure (v, if taint then s.raise else s, out)
      | .error (.oob ..) | .error (.nullDeref _) | .error (.dead ..) => do
        let z ← (L.decode e (zeros esz) (zeros esz) 0).toOption
        pure (z, .one { lvl := .gen }, oob)
      | .error _ => none
    let (v0, s0, f0) ← elem p0
    let (v1, s1, f1) ← elem p1
    let n ← match ins.op with
      | .ext _ ty _ => match L.resolve ty with | .vec n _ => some n | _ => none
      | _ => none
    let v : Val := .vec (#[v0, v1] ++ Array.replicate (n - 2) (.undef e))
    let s : Shd := .many (#[s0, s1] ++
      Array.replicate (n - 2) (.one { bad := some { kind := .undef, line } }))
    pure (next { t with regs := t.regs.setIfInBounds ins.dst v }, m,
      { sh0 with regs := sh0.regs.setIfInBounds ins.dst (writeSh pa s) }, ms0, f0 ++ f1)
  else
    let (ms, mw) := addrTaint env mf regs sh0.regs pa pop asSh ms0
    let (out, taint) := addrUse true line pa asSh #[]
    let .vec vs := fetch regs (args.getD 0 (.const unset)) | none
    let sv := shOf sh0.regs (args.getD 0 (.const unset))
    let one (st : Mem × MemShs × Array Finding) (k : Nat) (q : Ptr) : Option (Mem × MemShs × Array Finding) :=
      let (m, ms, fs) := st
      match m.access q esz true with
      | .ok _ => do
        let m ← (Mem.store L m e (vs.getD k default) q).toOption
        let m := if peers.isEmpty then m else peers.syncBytes m q.alloc q.off.toNat esz
        let s := sv.get k
        let s := if taint || pa.high then s.raise else s
        match ms.get? q.alloc with
        | some (_, sp) =>
          -- a poison-like value stored to device or constant memory (`store_value`)
          let rep := if (sp == 1 || sp == 2) && s.summary.bad.isSome then
              reportable (env.extent? q.alloc) sp q.off esz s lt else none
          let (fs, s) := match rep with
            | some (x, unknown) =>
              let f := (Finding.use? line pa x .store).map fun f => if unknown then f.weaken else f
              (fs ++ f.toArray, Shd.one { lvl := .both })
            | none => (fs, s)
          pure (m, ms.modify q.alloc fun (cell, sp) => (storeSh s q.off.toNat cell lt, sp), fs)
        | none => pure (m, taintEverything ms, fs)
      | .error (.oob ..) | .error (.nullDeref _) | .error (.dead ..) | .error (.constWrite ..) => pure (m, ms, fs ++ oob)
      | .error _ => none
    let st ← one (m, ms, #[]) 0 p0
    let (m, ms, fs) ← one st 1 p1
    pure (next t, m, sh0.raiseMw mw, ms, out ++ fs)

/-- Run every thread of one threadgroup. -/
def runGroup (env : Env Mem) (o : Ops Mem) (p : Prog) (mp : MProg) (budget : Nat)
    (traced : Option Nat) (ths : Array TH) (m : Mem) (ms : MemShs) (r : Run)
    (annotated : Nat → Bool := fun _ => false) (unbound : Nat → Nat → Bool := fun _ _ => false)
    (anyUnbound : Bool := false)
    (ftz : Bool := true) (peers : Peers := {}) (slots : Slots := {})
    (texs : Array Tex := #[]) (zeroOf : Ty → Option Val := fun _ => none)
    (measured : Bool := false) (ga : Array AIRLean.Check.GA := #[]) :
    Except String (Mem × MemShs × Run) := do
  let mut ths := ths
  let mut m := m
  let mut ms := ms
  let mut r := r
  let mut races : Races := {}
  let mut held : Array (Finding × Nat × Nat × Nat) := #[]
  repeat
    for i in [0:ths.size] do
      let mut th := ths[i]!
      if !(th.st matches .ready) then continue
      let tr := traced == some i
      repeat
        if th.t.steps ≥ budget then return (m, ms, cutAt r false 0 <| some "step budget")
        let ins := (p.fns.getD th.t.fn default).code.getD th.t.pc default
        let n0 := r.trace.size
        if tr then r := { r with trace := r.trace.push (ins.line, "") }
        -- raw GPU addresses the step accesses memory through, at what they map to (`gaSubst`)
        let (t0, subs) := gaSubst ga ins.op th.t
        th := { th with t := t0 }
        let mat := matAccess env.layout th.t.regs (th.t.ctx.tidx % Group.SIMD) ins.op
        let acc := tgAccess? env.layout ms th.t.regs ins.op ++ match mat with
          | some (w, _, _, n, p0, p1) =>
            -- a `simdgroup_matrix` access of threadgroup memory: its two elements
            if (ms.get? p0.alloc).any (·.2 == 3) && p0.off ≥ 0 && p1.off ≥ 0 then
              #[(p0.alloc, p0.off.toNat, n, w), (p1.alloc, p1.off.toNat, n, w)] else #[]
          | none => #[]
        -- an access of an unbound buffer (a null pointer here, as on the GPU) is SUSPECT
        -- (`Machine.check_access`): the address is null and may come from such a parameter
        -- (`unbound`; with roots it cannot name, whenever the launch has one: `anyUnbound`)
        let checkUnbound (a : Opnd) : Bool :=
          match ((mp.fns[th.t.fn]?).getD none).bind (opndRoots · a) with
          | some rs => rs.any fun | .param i => unbound th.t.fn i | _ => false
          | none => true
        let viaUnbound := anyUnbound && match ins.op with
          | .load _ a _ | .store _ _ a _ | .atomicrmw _ _ _ a _ | .cmpxchg _ _ _ _ a _ _ =>
            (ptrOf? (fetch th.t.regs a)).any (·.alloc == 0) && checkUnbound a
          | .sync (.atomic _) _ _ _ =>
            match atomicAccess env.layout th.t.regs ins.op with
            | some (a, _, _, _) => (ptrOf? (fetch th.t.regs a)).any (·.alloc == 0) && checkUnbound a
            | none => false
          | _ => match mat with
            | some (_, pop, _, _, p0, _) => p0.alloc == 0 && checkUnbound pop
            | none => false
        let w? := if peers.isEmpty then none else shWrites env.layout peers th.t.regs th.sh ins.op
        let ms0 : MemShs := if w? matches some none then ms else {}
        -- stored-pointer bytes read as data, or copied (`Slots`)
        let slotRead := !slots.isEmpty && match ins.op with
          | .load ty a _ => (ptrOf? (fetch th.t.regs a)).any (slotData env.layout slots · ty)
          | _ => false
        -- the host's bytes of a slot read as data (`slotValue`)
        let slotVal := if !slotRead then none else match ins.op with
          | .load ty a _ => (ptrOf? (fetch th.t.regs a)).bind (slotValue env.layout slots · ty)
          | _ => none
        -- a store, an atomic or a call on stored pointers is not modelled (the replay's `slotAt`)
        if !slots.isEmpty then
          let why : Option String := match ins.op with
            | .store ty _ a _ =>
              if (ptrOf? (fetch th.t.regs a)).any fun q =>
                  slotTouched slots q (((env.layout.info ty).toOption.map (·.size)).getD 1)
              then some "a store to a pointer the host stored" else none
            | .atomicrmw .. | .cmpxchg .. | .sync (.atomic _) .. =>
              if (addrOpnds ins.op).any (slotHolder slots <| fetch th.t.regs ·)
              then some "an atomic on memory holding pointers the host stored" else none
            | .ext _ _ args =>
              if args.any (slotHolder slots <| fetch th.t.regs ·)
              then some "a call on memory holding pointers the host stored" else none
            | _ => none
          if let some w := why then return (m, ms, cutAt r tr n0 <| some s!"unsupported: {w}")
        -- a texture call's result the replay does not know, or a texel whose bytes are not exact
        let texUnk := match ins.op with
          | .ext name ty args =>
            let vs := args.map (fetch th.t.regs)
            if !texCall texs vs then false else
            match texAnswer texs zeroOf name ty vs m with
            | .ok (_, unk, some (l, n)) => unk || !((ms.get? l.alloc).any fun (c, _) =>
                let x := c.load l.off n ins.line
                x.isExact && x.bad.isNone)
            | .ok (_, unk, none) => unk
            | .error _ => false
          | _ => false
        -- a `simdgroup_matrix` load or store element by element (`matRun`)
        let run? := match mat, ins.op, (mp.fns[th.t.fn]?).getD none with
          | some a, .ext _ _ args, some mf => matRun env mf peers th.t m th.sh ms ins a args
          | _, _, _ => none
        let ⟨out, sh, ms', fs⟩ := match run? with
          | some (t', m', sh', ms', fs) => (⟨.next t' m' (), sh', ms', fs⟩ : MRes Mem)
          | none => mstep env o p mp th.t m th.sh ms #[]
        let out := match out, slotVal with
          | .next t m' u, some v => Eval.Out.next { t with regs := t.regs.setIfInBounds ins.dst v } m' u
          | out, _ => out
        let out := if subs.isEmpty then out else match out with
          | .next t m' u => .next (restore subs t) m' u
          | .stop e t m' u => .stop e (restore subs t) m' u
        let slotUnk := slotRead && slotVal.isNone
        let sh := if slotUnk || texUnk then { sh with regs := sh.regs.modify ins.dst Shd.raise } else sh
        if slotUnk && r.unknown.isNone then r := { r with unknown := some "a stored pointer read as data" }
        if texUnk && r.unknown.isNone then r := { r with unknown := some "a texture value" }
        let tg (id : Nat) : Bool := (ms.get? id).any (·.2 == 3)
        ms := match w? with
          | some (some (id, off, n)) => peers.syncShs ms' id off n
          | some none => peers.syncChanged ms0 ms'
          | none => ms'
        for f in fs do
          -- a stale value from an allocation whose extent the program declared
          let f := match f.basis, f.kind with
            | .use _ s _, "oob-tensor" =>
              if (s.bad.bind (·.loc)).any (annotated ·.1) then { f with kind := "oob-annotated" } else f
            | _, _ => f
          let f := if viaUnbound && (f.kind == "oob-read" || f.kind == "oob-write") then f.weaken
            else f
          match f.tgUninit? tg with
          | some (id, off, n) => held := held.push (f, id, off, n)
          | none => r := r.add f
        if out matches .next .. then
          for (id, off, n, w) in acc do races := races.access i id off n w
        let setTag (r : Run) (k : Nat) (s : Shd) : Run :=
          { r with trace := r.trace.modify k fun (l, _) => (l, tag s) }
        match out with
        | .next t m' _ =>
          m := m'
          if tr then
            if t.depth > th.t.depth then th := { th with pend := n0 :: th.pend }
            else if t.depth < th.t.depth then
              match th.pend with
              | k :: rest =>
                if th.t.dst != 0 then r := setTag r k (sh.regs.getD th.t.dst .exact)
                th := { th with pend := rest }
              | [] => pure ()
            else if ins.dst != 0 && t.depth == th.t.depth then
              r := setTag r n0 (sh.regs.getD ins.dst .exact)
          th := { th with t, sh }
        | .stop e t m' _ =>
          m := m'
          th := { th with t, sh }
          match e with
          | .done _ => th := { th with st := .done }; break
          | .fault (.unsupported w) _ => return (m, ms, cutAt r tr n0 <| some s!"unsupported: {w}")
          | .fault .budget _ => return (m, ms, cutAt r tr n0 <| some "step budget")
          | .fault (.oob ..) _ | .fault .divByZero _ | .fault .divOverflow _ =>
            -- an out-of-bounds access or a division by zero: the thread goes on as the
            -- interpreter's does (`Machine.load_slow`, `store_slow`, `report_div`): a load or a
            -- division gives an unknown value, a store writes nothing
            match afterOob env.layout ins t with
            | some (t', s?) =>
              let sh := match s? with
                | some d => { sh with regs := sh.regs.setIfInBounds ins.dst (writeSh sh.path d) }
                | none => sh
              if tr && ins.dst != 0 then r := setTag r n0 (sh.regs.getD ins.dst .exact)
              th := { th with t := t', sh }
            | none =>
              if tr then r := { r with trace := r.trace.modify n0 fun (l, _) => (l, "!") }
              r := stopped r ins.line
              th := { th with st := .done }; break
          | .fault .unreachable _ =>
            -- the interpreter's thread exits there too (`report_unreachable`)
            if tr then r := { r with trace := r.trace.modify n0 fun (l, _) => (l, "!") }
            th := { th with st := .done }; break
          | .fault _ _ =>
            -- the faulting instruction produced nothing; the interpreter's thread may go on
            if tr then r := { r with trace := r.trace.modify n0 fun (l, _) => (l, "!") }
            r := stopped r ins.line
            th := { th with st := .done }; break
          | .barrier false .. => th := { th with t := resume t none, st := .barrier }; break
          | .barrier true _ prio line =>
            -- a simdgroup barrier: a collective with no result (`_coll_noop`)
            let w : Wait := { site := (t.fn, line), prio := prio, coll := none, ty := .void,
                              args := #[], shs := #[], dst := 0, line := line, entry := none }
            th := { th with t, sh, st := .coll w }; break
          | .simd name ty vs consts prio line =>
            match GroupEval.collOf name ty consts ftz with
            | .ok c =>
              let shs := match ins.op with
                | .sync _ _ as _ => as.map (shOf sh.regs)
                | _ => #[]
              let w : Wait := { site := (t.fn, line), prio := prio, coll := some c, ty := ty,
                                args := vs, shs := shs, dst := ins.dst, line := line,
                                entry := if tr then some n0 else none }
              th := { th with t, sh, st := .coll w }
              break
            | .error (.unsupported w) => return (m, ms, cutAt r tr n0 <| some s!"unsupported: {w}")
            | .error _ => return (m, ms, cutAt r tr n0 <| some s!"unsupported: collective {name}")
          | .fence .. => th := { th with t := resume t none }
          | .atomic aop ty ptr vals _ =>
            -- computed in this run's order, as the interpreter computes it (where `atomicDo`
            -- does not: zero), but unknown: the result and the allocation's bytes are tainted
            -- (an atomic's value depends on the schedule, `Machine.atomic_access`); the access
            -- is checked as there
            match ptrOf? ptr, atomicAccess env.layout t.regs ins.op with
            | some q, some (a, n, write, exp?) =>
              let mut v := if ty == .void then none else
                (env.layout.info ty).toOption.bind fun i =>
                  (env.layout.decode ty (zeros i.size) (zeros i.size) 0).toOption
              match m.access q n write with
              | .ok _ =>
                if let some vt := atomicTy aop ty vals then
                  let expAt := if exp?.isSome then vals[0]? else none
                  let exp := expAt.bind fun e => (o.load m vt e none).toOption
                  if let .ok old := o.load m vt ptr none then
                    if let some (w?, res?) := atomicDo aop vals old exp then
                      let m1 := match w? with
                        | some x => (o.store m vt x ptr none).toOption
                        | none => some m
                      -- a failed compare-exchange writes the value it found to the expected one
                      let m1 := match m1, expAt, w?, aop with
                        | some m1, some e, none, .air _ => (o.store m1 vt old e none).toOption
                        | m1, _, _, _ => m1
                      if let some m1 := m1 then
                        m := m1
                        if ty != .void then
                          if let some x := res? then
                            if fits aop ty x then v := some x
                let ms0 := ms
                if let some (c, sp) := ms.get? q.alloc then ms := ms.insert q.alloc (c.taintAll, sp)
                -- (the expected value's pointer as the step fetched it: `gaSubst` may have mapped it)
                if exp?.isSome then
                  if let some qe := vals[0]?.bind ptrOf? then
                    if let some (c, sp) := ms.get? qe.alloc then
                      ms := ms.insert qe.alloc (c.taintAll, sp)
                if !peers.isEmpty then ms := peers.syncChanged ms0 ms
              | .error _ =>
                let f := Finding.access (if write then "oob-write" else "oob-read") ins.line
                  th.sh.path (shOf th.sh.regs a).summary
                r := r.add (if viaUnbound then f.weaken else f)
              let sh := if ins.dst == 0 then sh
                else { sh with regs := sh.regs.setIfInBounds ins.dst (.one { lvl := .both }) }
              if tr && ins.dst != 0 then r := setTag r n0 (sh.regs.getD ins.dst .exact)
              if r.unknown.isNone then r := { r with unknown := some "atomic" }
              th := { th with t := resume t v, sh }
            | _, _ => return (m, ms, cutAt r tr n0 <| some "unsupported: atomic")
          | .load .. | .store .. | .call .. =>
            return (m, ms, cutAt r tr n0 <| some "unsupported: shared-memory event")
      ths := ths.set! i th
    -- SIMD-group collectives first (`Machine.run_tg`): in each SIMD group, the lanes waiting at
    -- the site of the smallest key
    if ths.any (·.st matches .coll _) then
      match fireCollectives ths measured with
      | .ok (ths', tags, unk) =>
        ths := ths'
        if unk.isSome && r.unknown.isNone then r := { r with unknown := unk }
        for (k, s) in tags do
          r := { r with trace := r.trace.modify k fun (l, _) => (l, tag s) }
        continue
      | .error w =>
        let es := ths.filterMap fun th => match th.st with | .coll w => w.entry | _ => none
        return (m, ms, es.foldl (fun r k => cutAt r true k (some w)) r)
    -- every live thread waits at a barrier: release them
    let live := ths.filter fun th => !(th.st matches .done)
    if live.isEmpty then break
    if live.all (·.st matches .barrier) then
      ths := ths.map fun th => if th.st matches .barrier then { th with st := .ready } else th
      races := races.barrier
    else break
  -- uninitialised threadgroup reads that are not race symptoms
  for (f, id, off, n) in held do
    if !races.hit id off n then r := r.add f
  return (m, ms, r)

/-- What `kernel` uses of the AIR file `path` (`Kernel.parseKernel`). -/
def parseKernel (path : System.FilePath) (kernel : String) : M Module := do
  let b ← IO.FS.readBinFile path
  match AIRLean.IR.Kernel.parseKernel b kernel with
  | .ok m => pure m
  | .error e => throw s!"unsupported: parse error {e.line}: {e.msg}"

/-- `ops` with the tabled math functions computed from the GPU's tables `math?` (`Sem.MathTab`). -/
def opsM (L : Layout) (ftz : Bool) (rcp? : Option ByteArray) (math? : Option MathTab.Tab)
    (peers : Peers := {}) (texs : Array Tex := #[]) (zeroOf : Ty → Option Val := fun _ => none) :
    Ops Mem :=
  match math? with
  | some t => MathTab.ops t ftz (ops L ftz rcp? peers texs zeroOf)
  | none => ops L ftz rcp? peers texs zeroOf

private def resolveAirPath (dir : System.FilePath) (s : String) : M System.FilePath := do
  let p : System.FilePath := s
  if p.isAbsolute then pure p
  else pure (dir / (← AIRLean.Rec.Case.safeRelPath "air" s))

/-- The case in `dir`, its files and its module: a launch directory (launch.json: the case is
built from the launch, `Rec.Case.build`) or a case directory (`case.json`, docs/developer.md). -/
def loadCase (dir : System.FilePath) : M (Json × (String → M ByteArray) × Module) := do
  if ← (dir / "launch.json").pathExists then
    let run ← match Json.parse (← IO.FS.readFile (dir / "launch.json")) with
      | .ok j => pure j
      | .error e => throw s!"launch.json: {e}"
    let airPath ← resolveAirPath dir (← jstr (← jget run "air"))
    let mod ← parseKernel airPath (← jstr (← jget run "kernel"))
    -- a launch the setup or the case cannot take is "unsupported"; one the reader cannot read is
    -- an error
    match ← (AIRLean.Rec.Case.build dir mod).toBaseIO with
    | .ok (.ok (c, files)) =>
      let file (k : String) : M ByteArray := match files.find? (·.1 == k) with
        | some (_, b) => pure b
        | none => throw s!"no case file {k}"
      return (c, file, mod)
    | .ok (.error e) => throw s!"unsupported: {e}"
    | .error e => throw s!"cannot read the launch: {e}"
  let c ← match Json.parse (← IO.FS.readFile (dir / "case.json")) with
    | .ok j => pure j
    | .error e => throw e
  let airPath ← resolveAirPath dir (← jstr (← jget c "air"))
  let mod ← parseKernel airPath (← jstr (← jget c "kernel"))
  return (c, fun k => do
    let p ← AIRLean.Rec.Case.safeRelPath "file" k
    pure (← IO.FS.readBinFile (dir / p)), mod)

/-- Materialise a launch or case directory into `dir / "case"` for `monitorcheck --case`. -/
def writeCase (dir : System.FilePath) : M Unit := do
  let (c, file, _) ← loadCase dir
  IO.FS.createDirAll (dir / "case")
  IO.FS.writeFile (dir / "case" / "case.json") c.compress
  for a in (c.getObjValD "allocs").getArr?.toOption.getD #[] do
    let f ← jstr (← jget a "file")
    let fpath ← AIRLean.Rec.Case.safeRelPath "alloc" f
    IO.FS.writeBinFile (dir / "case" / fpath) (← file f)

def runCase (rcp? : Option ByteArray) (dir : System.FilePath) (math? : Option MathTab.Tab := none) :
    M Run := do
  let (c, file, mod) ← loadCase dir
  let kname ← jstr (← jget c "kernel")
  let L := Layout.ofModule mod
  let opts ← jget c "options"
  let ftz := (opts.getObjValAs? Bool "ftz").toOption.getD true
  let fcs ← jget c "function_constants"
  -- the case's allocations, ids 256, 257, ... in order
  let mut mem : Mem := {}
  let mut ms : MemShs := {}
  let allocs ← jarr (← jget c "allocs")
  -- the allocations of a shared MTLBuffer: (MTLBuffer, id, offset of the first byte in it)
  let mut shared : Array (String × Nat × Nat) := #[]
  for a in allocs do
    -- an absent buffer (`[[function_constant]]` argument not bound): generated contents, as
    -- the interpreter's setup made them (its `generated` ranges)
    let sp ← jnat (← jget a "space")
    let data ← file (← jstr (← jget a "file"))
    let (m', ptr) := mem.alloc (if sp == 2 then .constant else .buffer 0) sp data.size (some data)
    mem := m'
    let mut s := MemSh.new data.size true false
    for (lo, hi) in ← ranges (← jget a "generated") do
      s := s.setBits lo (hi - lo) fGen true
    for (lo, hi) in ← ranges (← jget a "stale") do
      s := s.setBits lo (hi - lo) fStale true
    ms := ms.insert ptr.alloc (s, sp)
    if let .ok st := a.getObjValAs? String "store" then
      shared := shared.push (st, ptr.alloc, (a.getObjValAs? Nat "sbase").toOption.getD 0)
  let peers : Peers := shared.foldl (fun ps (st, id, b) =>
    let qs := shared.filterMap fun (st', id', b') =>
      if st' == st && id' != id then some (id', (b : Int) - b') else none
    if qs.isEmpty then ps else ps.insert id qs) {}
  -- the pointers the setup stored: this run's encoding of them
  let mut slots : Slots := {}
  for sj in (c.getObjValD "slots").getArr?.toOption.getD #[] do
    let some (k, pos, j, off) := (do
        let a ← sj.getArr?.toOption
        pure (← (a[0]?.bind (·.getNat?.toOption)), ← (a[1]?.bind (·.getNat?.toOption)),
              ← (a[2]?.bind (·.getNat?.toOption)), ← (a[3]?.bind (·.getInt?.toOption))))
      | throw "a slot of four numbers"
    -- the 8 bytes the host stored there (a fifth number, little-endian), when the case gives them
    let host : Option ByteArray := ((sj.getArrVal? 4).toOption.bind (·.getNat?.toOption)).bind fun x =>
      if x < 2 ^ 64 then some (ByteArray.mk ((List.range 8).map fun i => (x >>> (8 * i)).toUInt8).toArray)
      else none
    if peers.contains (firstId + k) then throw "unsupported: a stored pointer in a view of a shared MTLBuffer"
    let some m' := putPtr mem (firstId + k) pos (firstId + j) off
      | throw "unsupported: a stored pointer outside its holder or its target's address window"
    mem := m'
    slots := slots.insert (firstId + k) (((slots.get? (firstId + k)).getD #[]).push (pos, host))
  -- the recorded GPU address ranges of whole MTLBuffers (`Machine.ga_table`: lo, hi, allocation,
  -- the allocation's first byte in the MTLBuffer), those of buffers not made resident
  -- (`Machine.nonres`); raw addresses map only into allocations that start at their MTLBuffer's
  -- first byte (`GA`, `gaSubst`)
  let rows (k : String) : Array (Array Int) := ((c.getObjValD k).getArr?.toOption.getD #[]).filterMap
    fun r => (r.getArr?.toOption.bind fun a => a.mapM (·.getInt?.toOption))
  let gaRows := rows "gpu_addresses"
  let mut ga : Array AIRLean.Check.GA := #[]
  for g in gaRows do
    let (some lo, some hi, some k, some st) := (g[0]?, g[1]?, g[2]?, g[3]?) | continue
    let some aj := allocs[k.toNat]? | continue
    if st != 0 || lo < 0 || hi < lo || k < 0 then continue
    ga := ga.push { lo := lo.toNat, hi := hi.toNat, alloc := firstId + k.toNat,
                    space := (aj.getObjValAs? Nat "space").toOption.getD 1 }
  let inRows (rs : Array (Array Int)) (x : Int) : Bool :=
    rs.any fun r => match r[0]?, r[1]? with
      | some lo, some hi => lo ≤ x && x < hi
      | _, _ => false
  let nonresRows := rows "non_resident"
  -- `Monitor.inside` keeps an `inbounds` step from a raw address exact there (`Machine.gep_oob`)
  let rawExact (x : Int) : Bool := inRows nonresRows x || inRows gaRows x
  -- constant and device globals with an initialiser
  let mut gtab : Std.HashMap String Val := {}
  let mut tgGlobals : Array GlobalVar := #[]
  for g in mod.globals do
    if g.name.startsWith "llvm." then continue
    if g.as == 3 then tgGlobals := tgGlobals.push g; continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if fc.isSome || g.externallyInitialized then
      -- a function constant (`Machine._init_function_constant`): the case's value, exact; one
      -- the host did not give, or a float one (its JSON decimal is not read exactly here), is
      -- unknown
      let size ← match L.info g.ty with
        | .ok i => pure i.size
        | .error _ => throw s!"unsupported: global @{g.name} layout"
      let v? := (fc.bind (·.index)).bind fun i => (fcs.getObjVal? (toString i)).toOption
      let (dc, known) ← match v? with
        | none => pure (ByteArray.mk (Array.replicate size 0), false)
        | some e =>
          match (e.getObjVal? "raw").toOption with
          | some (.str r) =>
            -- given as bytes (`Machine._init_function_constant`): exact
            let some b := base64? r | throw s!"unsupported: function constant @{g.name}: raw bytes"
            let b := (b.toList ++ List.replicate size 0).take size
            pure (ByteArray.mk b.toArray, true)
          | some .null | none =>
            let val ← fcValue L g.ty ((e.getObjVal? "value").toOption.getD e)
            match L.encode g.ty val size with
            | .ok (dc, _) => pure (dc, !(L.resolve g.ty matches .float _ | .vec _ (.float _)))
            | .error _ => throw s!"unsupported: function constant @{g.name}"
          | some _ => throw s!"unsupported: function constant @{g.name}: raw bytes"
      let (m', ptr) := mem.alloc .global g.as size (some dc)
      mem := m'
      ms := ms.insert ptr.alloc (MemSh.new size true !known, g.as)
      gtab := gtab.insert g.name (.ptr g.as ptr)
      continue
    match g.init with
    | some v =>
      let o := opsM L ftz rcp? math?
      let gt := gtab
      let val ← match constVal o mod (gt.get? ·) 64 v with
        | .ok x => pure x
        | .error e => throw s!"unsupported: global @{g.name}: {repr e}"
      let size ← match L.info g.ty with
        | .ok i => pure i.size
        | .error _ => throw s!"unsupported: global @{g.name} layout"
      let (dc, _) ← match L.encode g.ty val size with
        | .ok x => pure x
        | .error _ => throw s!"unsupported: global @{g.name} encoding"
      let (m', ptr) := mem.alloc .global g.as size (some dc)
      mem := m'
      ms := ms.insert ptr.alloc (MemSh.new size true false, g.as)
      gtab := gtab.insert g.name (.ptr g.as ptr)
    | none => pure ()
  -- kernel arguments
  let some f := mod.functions.find? (·.name == kname) | throw s!"kernel {kname} not found"
  let some ki := mod.kernels.find? (·.name == kname) | throw s!"kernel {kname}: no metadata"
  let bindings ← jarr (← jget c "bindings")
  -- tensor extents of whole MTLBuffers (`machine._storage_extent`): their union, and whether the
  -- program declared one (`oob-annotated`)
  let mut extents : Std.HashMap Nat (Nat × Nat) := {}
  let mut annotated : Std.HashSet Nat := {}
  for b in bindings do
    let some k := (b.getObjValAs? Nat "alloc").toOption | continue
    if !((b.getObjValAs? Bool "whole").toOption.getD false) then continue
    let some e := (b.getObjValAs? (Array Int) "extent").toOption | continue
    let (some lo, some hi) := (e[0]?, e[1]?) | continue
    if lo < 0 || hi < lo then continue
    let (lo, hi) := (lo.toNat, hi.toNat)
    let id := firstId + k
    extents := extents.insert id (match extents.get? id with
      | some (a, b) => (min a lo, max b hi)
      | none => (lo, hi))
    if (b.getObjValAs? String "extent_src").toOption == some "annotation" then
      annotated := annotated.insert id
  -- buffer arguments without a binding (`Machine._setup_args`): a null pointer (an unbound
  -- buffer is at address 0 on the GPU and compares equal to null); accesses through one of
  -- them are SUSPECT unless the argument is unused
  let mut unbound : Std.HashMap Nat Val := {}
  let mut unboundParams : Std.HashSet Nat := {}
  for a in ki.args do
    if !(a.kind matches .buffer) then continue
    let loc := a.location.getD 0
    if bindings.any (fun b => (b.getObjValAs? Nat "index").toOption == some loc) then continue
    let as := match f.params[a.index]? with
      | some prm => match mod.resolve prm.ty with | .ptr _ as => as | _ => 1
      | none => 1
    unbound := unbound.insert loc (.ptr as ⟨0, 0⟩)
    if !a.unused then unboundParams := unboundParams.insert a.index
  -- texture and sampler arguments: handles, allocations of no bytes, and the textures as the
  -- replay makes them (`Texture.make`) from the case's `textures` (the recording's entries)
  let mut handles : Std.HashMap Nat Val := {}
  let mut texArgs : Array (KernelArg × Nat) := #[]
  for a in ki.args do
    if !(a.kind matches .texture | .sampler | .raytracing) then continue
    let some (.ptr _ as) := f.params[a.index]?.map (mod.resolve ·.ty)
      | throw s!"unsupported: a texture, sampler or raytracing argument that is not a pointer"
    let (m', ptr) := mem.alloc (.buffer 0) as 0 (some .empty)
    mem := m'
    handles := handles.insert a.index (.ptr as ptr)
    if a.kind != .raytracing then texArgs := texArgs.push (a, ptr.alloc)
  let mut texs0 : Array Tex := #[]
  if !texArgs.isEmpty then
    -- the bound MTLBuffers (buffer id, allocation, address space, where the buffer's byte 0 is
    -- in the allocation, its size), and those that may hold pointers the host stored
    let mut views : Array (String × Nat × AddrSpace × Int × Nat) := #[]
    let mut fixed : Array String := #[]
    for b in bindings do
      let some k := (b.getObjValAs? Nat "alloc").toOption | continue
      let some aj := allocs[k]? | continue
      let some st := (aj.getObjValAs? String "store").toOption | continue
      if (b.getObjValAs? String "kind").toOption != some "buffer" then continue
      let off := (b.getObjValAs? Nat "offset").toOption.getD 0
      let mtl := if (b.getObjValAs? Bool "whole").toOption.getD false then off
        else (aj.getObjValAs? Nat "abase").toOption.getD 0
      views := views.push (st, firstId + k, (aj.getObjValAs? Nat "space").toOption.getD 1,
        (off : Int) - mtl, (aj.getObjValAs? Nat "size").toOption.getD 0)
      let fx := (c.getObjValD "pointer_fixups").getArr?.toOption.getD #[]
      if fx.any fun x => (x.getObjValAs? String "in").toOption != some "bytes" &&
          (x.getObjValAs? Nat "index").toOption == (b.getObjValAs? Nat "index").toOption then
        fixed := fixed.push st
    let stores := allocs.filterMap fun aj => (aj.getObjValAs? String "store").toOption
    texs0 ← match AIRLean.Check.Texture.make c texArgs views stores.contains fixed.contains with
      | .ok ts => pure ts
      | .error w => throw s!"unsupported: {w}"
  let tgmem ← jget c "threadgroup_memory"
  let disp ← jstr (← jget c "dispatch")
  let grid ← dim3 (← jget c "grid")
  let tsz ← dim3 (← jget c "threadgroup_size")
  let tgs ← dim3 (← jget c "threadgroups_per_grid")
  let gridT : Dim3 := if disp == "threads" then grid else ⟨grid.x * tsz.x, grid.y * tsz.y, grid.z * tsz.z⟩
  let budget ← jnat (← jget c "max_steps_per_thread")
  let traceTh : Option (Dim3 × Dim3) ← match c.getObjValD "trace_thread" with
    | .null => pure none
    | j => do let a ← jarr j; pure (some (← dim3 a[0]!, ← dim3 a[1]!))
  let mp := MProg.build mod
  let mut run : Run := {}
  -- static initialisers, once, as one thread (`Machine.setup`)
  if !mod.staticInits.isEmpty then
    let o := opsM L ftz rcp? math?
    let gt := gtab
    let (p, ars) := withRules (prepare o mod (gt.get? ·)) (ftz && rcp?.isSome)
    let p := match math? with
      | some t => MathTab.markProg ftz p t.hasExp2 t.tableFtz
      | none => p
    let env : Env Mem := { layout := L, global? := (gt.get? ·), approxAt := approxAt ftz ars,
                           alloc? := fun m id => (m.get? id).bind fun a =>
                             if a.live then some (a.size, a.as) else none }
    for nm in mod.staticInits do
      let some fi := p.find? nm | throw s!"unsupported: static initialiser {nm}"
      let ctx : ThreadCtx := { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz := tsz, dispatchTsz := tsz,
                               tgs, grid := gridT, tidx := 0 }
      let t ← match start p ctx fi #[] with
        | .ok t => pure t
        | .error e => throw s!"unsupported: static initialiser {repr e}"
      match runGroup env o p mp budget none #[{ t, sh := TSh.start (p.fns[fi]!).nregs, st := .ready }] mem ms run
          (ftz := ftz) with
      | .ok (m', ms', r') =>
        mem := m'; ms := ms'; run := r'
        if let some w := r'.cut then throw w
      | .error e => throw e
  -- the bytes of the buffer textures' texels at the launch's start
  let texs := texs0.map (AIRLean.Check.Texture.snapshot Concrete.bytes mem)
  let zeroOf (ty : Ty) : Option Val := (Eval.build mod Eval.zeroLeaf 32 ty).toOption
  for tgj in ← jarr (← jget c "threadgroups") do
    let tg ← dim3 tgj
    let clip (g t i : Nat) := if disp == "threads" then min t (g - i * t) else t
    let asz : Dim3 := ⟨clip grid.x tsz.x tg.x, clip grid.y tsz.y tg.y, clip grid.z tsz.z tg.z⟩
    -- threadgroup memory: globals and arguments, fresh for each threadgroup
    let mut gt := gtab
    for g in tgGlobals do
      let size ← match L.info g.ty with
        | .ok i => pure i.size
        | .error _ => throw s!"unsupported: global @{g.name} layout"
      let (m', ptr) := mem.alloc .threadgroup 3 size
      mem := m'
      ms := ms.insert ptr.alloc (MemSh.new size false false, 3)
      gt := gt.insert g.name (.ptr 3 ptr)
    let mut tgArgs : Std.HashMap Nat Val := {}
    for a in ki.args do
      if a.kind == .threadgroup then
        let loc := a.location.getD 0
        let size ← match tgmem.getObjValD (toString loc) with
          | .null => pure 0
          | j => jnat j
        let (m', ptr) := mem.alloc .threadgroup 3 size
        mem := m'
        ms := ms.insert ptr.alloc (MemSh.new size false false, 3)
        tgArgs := tgArgs.insert a.index (.ptr 3 ptr)
    let o := opsM L ftz rcp? math? peers texs zeroOf
    let gt' := gt
    let (p, ars) := withRules (prepare o mod (gt'.get? ·)) (ftz && rcp?.isSome)
    let p := match math? with
      | some t => MathTab.markProg ftz p t.hasExp2 t.tableFtz
      | none => p
    let env : Env Mem := { layout := L, global? := (gt'.get? ·), approxAt := approxAt ftz ars,
                           extent? := (extents.get? ·), nonres := rawExact,
                           alloc? := fun m id => (m.get? id).bind fun a =>
                             if a.live then some (a.size, a.as) else none }
    let some fi := p.find? kname | throw "kernel not prepared"
    let mut ths : Array TH := #[]
    let mut traced : Option Nat := none
    for z in [0:asz.z] do
      for y in [0:asz.y] do
        for x in [0:asz.x] do
          let lid : Dim3 := ⟨x, y, z⟩
          let ctx : ThreadCtx := { tg, lid, tsz := asz, dispatchTsz := tsz, tgs, grid := gridT,
                                   tidx := x + y * asz.x + z * asz.x * asz.y }
          let mut args : Array Val := #[]
          for (prm, i) in f.params.zipIdx do
            let some a := ki.args.find? (·.index == i) | throw s!"unsupported: argument {i}"
            let v ← match a.kind with
              | .builtin => match ctx.builtin (a.builtin.getD "") (mod.resolve prm.ty) with
                | .ok v => pure v
                | .error _ => throw s!"unsupported: builtin {a.builtin}"
              | .threadgroup => match tgArgs.get? i with
                | some v => pure v
                | none => throw "unsupported: threadgroup argument"
              | .buffer =>
                let loc := a.location.getD 0
                let some b := bindings.find? (fun b => (b.getObjValAs? Nat "index").toOption == some loc)
                  | match unbound.get? loc with
                    | some v => pure v
                    | none => throw s!"unsupported: unbound buffer {loc}"
                let bk ← jstr (← jget b "kind")
                if bk == "nil" then
                  -- `setBuffer:nil`: a null pointer
                  pure (.ptr (match mod.resolve prm.ty with | .ptr _ as => as | _ => 1) ⟨0, 0⟩)
                else do
                  if bk != "buffer" && bk != "bytes" && bk != "absent" then
                    throw s!"unsupported: binding {bk}"
                  let k ← jnat (← jget b "alloc")
                  let whole := (b.getObjValAs? Bool "whole").toOption.getD false
                  let off := if whole then (b.getObjValAs? Nat "offset").toOption.getD 0 else 0
                  let as := match mod.resolve prm.ty with | .ptr _ as => as | _ => 1
                  pure (.ptr as ⟨firstId + k, off⟩)
              | .texture | .sampler | .raytracing => match handles.get? i with
                | some v => pure v
                | none => throw "unsupported: handle argument"
              | _ => match a.unused, Eval.zeroLeaf (mod.resolve prm.ty) with
                -- a table the calls through it were made direct for (lean/AIRLean/IR/Devirt.lean)
                | true, some z => pure z
                | _, _ => throw s!"unsupported: argument kind {repr a.kind}"
            args := args.push v
          let t ← match start p ctx fi args with
            | .ok t => pure t
            | .error e => throw s!"unsupported: start {repr e}"
          if traceTh == some (tg, lid) then traced := some ths.size
          ths := ths.push { t, sh := TSh.start (p.fns[fi]!).nregs, st := .ready }
    let tr := run.trace
    match runGroup env o p mp budget traced ths mem ms { run with trace := if traced.isSome then #[] else tr }
        annotated.contains (fun fn i => fn != fi || unboundParams.contains i) (!unboundParams.isEmpty)
        ftz peers slots texs zeroOf
        math?.isSome ga with
    | .ok (m', ms', r') =>
      mem := m'; ms := ms'
      run := if traced.isSome then r' else { r' with trace := tr }
      if run.cut.isSome then return run
    | .error e => throw e
  return run

def jsonOf (dir : String) (r : Except String Run) : Json :=
  match r with
  | .ok run =>
    Json.mkObj [("case", dir), ("status", "ok"),
      ("findings", Json.arr (run.order.map fun (k, l) =>
        Json.mkObj [("kind", k), ("line", l),
          ("tier", match run.findings.get? (k, l) with
            | some .definite => "definite" | _ => "suspect")])),
      ("trace", Json.arr (run.trace.map fun (l, t) =>
        if t.isEmpty then Json.arr #[l] else Json.arr #[l, t])),
      ("cut", match run.cut with | some w => Json.str w | none => Json.null),
      ("unknown", match run.unknown with | some w => Json.str w | none => Json.null)]
  | .error e =>
    if e.startsWith "unsupported: " || e == "step budget" then
      Json.mkObj [("case", dir), ("status", "unsupported"), ("reason", e)]
    else Json.mkObj [("case", dir), ("status", "error"), ("reason", e)]

/-- `Run.add` never downgrades an existing DEFINITE finding. -/
theorem run_add_definite_mono (r : Run) (f : Finding) (k : String × Nat)
    (h : r.findings.get? k = some .definite) :
    (r.add f).findings.get? k = some .definite := by
  unfold Run.add
  cases hcur : r.findings.get? (f.kind, f.line) with
  | none =>
    simp only
    have hne : ((f.kind, f.line) == k) = false := by
      apply beq_false_of_ne
      intro heq; subst heq; rw [hcur] at h; cases h
    simpa [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne] using h
  | some t =>
    cases t with
    | definite => exact h
    | suspect =>
      simp only
      split
      · next _ =>
        have hne : ((f.kind, f.line) == k) = false := by
          apply beq_false_of_ne
          intro heq; subst heq; rw [hcur] at h; cases h
        simpa [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne] using h
      · exact h

/-- `Run.add` records a DEFINITE finding at `k` only if `k` was already DEFINITE or the newly
added finding itself has `f.tier = .definite` at `k`. -/
theorem run_add_definite_requires_definite (r : Run) (f : Finding) (k : String × Nat)
    (h : (r.add f).findings.get? k = some .definite) :
    r.findings.get? k = some .definite ∨ (k = (f.kind, f.line) ∧ f.tier = .definite) := by
  unfold Run.add at h
  cases hcur : r.findings.get? (f.kind, f.line) with
  | none =>
    simp only [hcur, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
    by_cases hkeq : (f.kind, f.line) = k
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨rfl, h⟩
    · have hne : ((f.kind, f.line) == k) = false := beq_false_of_ne hkeq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inl (by simpa [Std.HashMap.get?_eq_getElem?] using h)
  | some t =>
    cases t with
    | definite =>
      simp only [hcur] at h
      exact Or.inl h
    | suspect =>
      simp only [hcur] at h
      split at h
      · next hdef =>
        have hft : f.tier = .definite := by simpa using hdef
        by_cases hkeq : (f.kind, f.line) = k
        · exact Or.inr ⟨hkeq.symm, hft⟩
        · have hne : ((f.kind, f.line) == k) = false := beq_false_of_ne hkeq
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hne,
            Bool.false_eq_true, ↓reduceIte] at h
          exact Or.inl (by simpa [Std.HashMap.get?_eq_getElem?] using h)
      · exact Or.inl h

/-- Status tag emitted by `jsonOf` for an errored or unsupported monitor run. -/
def errorStatus (e : String) : String :=
  if e.startsWith "unsupported: " || e == "step budget" then "unsupported" else "error"

theorem errorStatus_ne_ok (e : String) : errorStatus e ≠ "ok" := by
  unfold errorStatus
  split <;> decide

private theorem status_of_error_obj (dir s e : String) :
    (Json.mkObj [("case", dir), ("status", s), ("reason", e)]).getObjValAs? String "status" = .ok s :=
  rfl

/-- An errored or unsupported monitor run never reports `"status": "ok"`. -/
theorem jsonOf_error_not_ok (dir e : String) :
    (jsonOf dir (.error e)).getObjValAs? String "status" ≠ .ok "ok" := by
  simp only [jsonOf]
  split
  · rw [status_of_error_obj]; simp
  · rw [status_of_error_obj]; simp

end MonitorCheck

