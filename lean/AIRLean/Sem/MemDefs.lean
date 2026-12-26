import AIRLean.Sem.Layout

/-!
# Memory (runtime definitions)

Runtime definitions for `AIRLean.Sem.Mem`, decoupled from the byte-level and load-after-store
proofs in `AIRLean.Sem.Mem` so `airlean-bin` does not import proof-heavy modules.
-/

namespace AIRLean.Sem
open AIRLean.IR

inductive AllocKind where
  /-- A device or constant buffer bound at index `binding`. -/
  | buffer (binding : Nat)
  | constant
  | threadgroup
  | alloca
  | global
  deriving Repr, BEq, DecidableEq, Inhabited

def stUninit : UInt8 := 0
def stInit : UInt8 := 1
def stUndef : UInt8 := 2
def stPoison : UInt8 := 3

/-- First byte state reserved for CompCert-style pointer fragment provenance (`16..255`).
Each stored 8-byte pointer gets a 5-bit tag `ptrFragTag x ∈ [0, 30)` and marks byte `k ∈ [0, 8)`
with `stPtrFrag tag k = 16 + tag * 8 + k`. Non-pointer stores (`int`, `float`, `undef`, `poison`,
`memset`) write `stInit`/`stUndef`/`stPoison` (`< 16`), clearing overwritten bytes' fragment tags. -/
def stPtrBase : UInt8 := 16

@[inline] def ptrFragTag (x : UInt64) : UInt8 :=
  let h := x ^^^ (x >>> 40) ^^^ (x >>> 24) ^^^ (x >>> 16) ^^^ (x >>> 8)
  (h.toNat % 30).toUInt8

@[inline] def stPtrFrag (tag : UInt8) (k : Nat) : UInt8 :=
  stPtrBase + (tag % 30) * 8 + k.toUInt8

@[inline] def isPtrFrag (b : UInt8) : Bool := stPtrBase ≤ b

structure Alloc where
  kind : AllocKind
  as : AddrSpace
  data : ByteArray
  /-- One state byte per data byte. -/
  state : ByteArray
  live : Bool := true
  name : String := ""
  wf : state.size = data.size

instance : Inhabited Alloc := ⟨⟨.alloca, 0, .empty, .empty, false, "", rfl⟩⟩

@[inline] def Alloc.size (a : Alloc) : Nat := a.data.size

/-- Allocation `id` is `allocs[id - firstId]`. -/
structure Mem where
  allocs : Array Alloc := #[]
  deriving Inhabited

/-- The first allocation id (`state.RAW_UIDS` in Python). -/
def firstId : Nat := 256

@[inline] def Mem.get? (m : Mem) (id : Nat) : Option Alloc :=
  if id < firstId then none else m.allocs[id - firstId]?

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- A new allocation: `init` gives its contents (all bytes initialised), else it is `size`
zero bytes, uninitialised. Returns the pointer to its first byte. -/
def Mem.alloc (m : Mem) (kind : AllocKind) (as : AddrSpace) (size : Nat)
    (init : Option ByteArray := none) (name : String := "") : Mem × Ptr :=
  let a : Alloc := match init with
    | some d => ⟨kind, as, d, ⟨Array.replicate d.size stInit⟩, true, name, Array.size_replicate⟩
    | none => ⟨kind, as, zeros size, zeros size, true, name, rfl⟩
  ({ allocs := m.allocs.push a }, ⟨firstId + m.allocs.size, 0⟩)

/-- End the lifetime of allocation `id` (a returned `alloca`). -/
def Mem.kill (m : Mem) (id : Nat) : Mem :=
  if id < firstId then m
  else { allocs := m.allocs.modify (id - firstId) fun a => { a with live := false } }

/-! ## Bytes -/

/-- Write the low `n` bytes of `x` at `o`, least significant first. -/
@[inline] def putLE (d : ByteArray) (o : Nat) (x : UInt64) : Nat → ByteArray
  | 0 => d
  | n + 1 => putLE (d.set! o x.toUInt8) (o + 1) (x / 256) n

/-- Read `n ≤ 8` bytes at `o` as a little-endian number. -/
@[inline] def getLE (d : ByteArray) (o : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (d.get! o).toUInt64 + getLE d (o + 1) n * 256

/-- Set `n` bytes from `o` on to `c`. -/
def fill (d : ByteArray) (o : Nat) (c : UInt8) : Nat → ByteArray
  | 0 => d
  | n + 1 => fill (d.set! o c) (o + 1) c n

/-- Some byte of the `n` from `o` on equals `c`. -/
def anyEq (d : ByteArray) (o : Nat) (c : UInt8) : Nat → Bool
  | 0 => false
  | n + 1 => d.get! o == c || anyEq d (o + 1) c n

/-- Copy bytes `i, i+1, ...` (`n` of them) of `c` to `o + i, ...` of `d`. -/
def copyIn (d : ByteArray) (o : Nat) (c : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => d
  | n + 1 => copyIn (d.set! (o + i) (c.get! i)) o c (i + 1) n

/-- Write pointer fragment provenance tags `(tag, 0..n-1)` into `s` starting at `o`. -/
def putPtrFragGo (s : ByteArray) (o : Nat) (tag : UInt8) : Nat → ByteArray
  | 0 => s
  | n + 1 => putPtrFragGo (s.set! (o + n) (stPtrFrag tag n)) o tag n

/-- Tag the 8 bytes at `o` as intact pointer fragments for address `x`. -/
def putPtrFrag (s : ByteArray) (o : Nat) (x : UInt64) : ByteArray :=
  putPtrFragGo s o (ptrFragTag x) 8

/-- Is any of the `n` bytes in `s` from `o` on a pointer fragment tag? -/
def anyPtrFrag (s : ByteArray) (o : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => isPtrFrag (s.get! o) || anyPtrFrag s (o + 1) n

/-- Do the `n` bytes `s[o .. o+n)` carry matching intact pointer fragment tags `(tag, 0..n-1)`? -/
def allPtrFrag (s : ByteArray) (o : Nat) (tag : UInt8) : Nat → Bool
  | 0 => true
  | n + 1 => s.get! (o + n) == stPtrFrag tag n && allPtrFrag s o tag n

/-- Pointer fragment provenance check on `.ptr` load at offset `o`:
if any of the 8 bytes carries a pointer fragment tag (`≥ stPtrBase`), ALL 8 bytes must carry
intact matching fragment tags `(ptrFragTag (getLE d o 8), 0..7)`. Bytes with no fragment tags
(e.g., untouched initial host/argbuf `stInit` bytes or `stUninit` bytes before `strictOps`) pass. -/
def ptrFragOk (d s : ByteArray) (o : Nat) : Bool :=
  !anyPtrFrag s o 8 || allPtrFrag s o (ptrFragTag (getLE d o 8)) 8

theorem size_copyIn (d : ByteArray) (o : Nat) (c : ByteArray) (i n : Nat) :
    (copyIn d o c i n).size = d.size := by
  induction n generalizing d i with
  | zero => rfl
  | succ n ih => simp [copyIn, ih]

/-! ## Pointer addresses -/

/-- The address a pointer has in memory (see the module comment), if it has one. -/
def Ptr.toAddr? (p : Ptr) : Option UInt64 :=
  if p.alloc = 0 then
    if 0 ≤ p.off ∧ p.off < 2 ^ 48 then some (UInt64.ofNat p.off.toNat) else none
  else if firstId ≤ p.alloc ∧ p.alloc < 2 ^ 24 ∧ -2 ^ 39 ≤ p.off ∧ p.off < 2 ^ 39 then
    some (UInt64.ofNat (p.alloc * 2 ^ 40 + (2 ^ 39 + p.off).toNat))
  else none

/-- The pointer at address `x`: an allocation id from the top 24 bits, or id 0 (null or a raw
GPU address) when they are below `firstId`. -/
def Ptr.ofAddr (x : UInt64) : Ptr :=
  let u := (x >>> 40).toNat
  if u < firstId then ⟨0, x.toNat⟩ else ⟨u, (x.toNat : Int) - (u * 2 ^ 40 + 2 ^ 39)⟩

/-! ## Values to bytes -/

/-- The bits a scalar leaf stores, or `none` if the value does not fit the type. -/
def leafBits (t : Ty) (v : Val) : R UInt64 :=
  match t, v with
  | .int w, .int w' b =>
    if w = w' ∧ w ≤ 64 then pure (b &&& mask w)
    else .error (.unsupported "store: integer value of another width")
  | .float k, .flt k' b =>
    if k = k' then pure b else .error (.unsupported "store: float value of another format")
  | .ptr .., .ptr _ p =>
    match p.toAddr? with
    | some x => pure x
    | none => .error (.unsupported "store: pointer outside its allocation's address window")
  | _, _ => .error (.unsupported "store: value does not match its type")

/-- Does byte `b` of `<N x i1>` mix defined lanes with `poison`/`undef` lanes? -/
private def vecI1ByteMixed (es : Array Val) (b : Nat) : Bool :=
  let (hasInit, hasBad) := (List.range 8).foldl (init := (false, false)) fun (hi, hb) k =>
    match es[b * 8 + k]? with
    | some (.int 1 _) => (true, hb)
    | some (.poison _) | some (.undef _) => (hi, true)
    | _ => (hi, hb)
  hasInit && hasBad

/-- Pack up to 8 lanes of `<N x i1>` starting at lane `b * 8` into one `(byte, state)` pair. -/
def packVecI1Byte (es : Array Val) (b : Nat) : R (UInt8 × UInt8) :=
  if vecI1ByteMixed es b then
    .error (.unsupported "store: <N x i1> byte mixes defined and poison/undef lanes")
  else
    (8 : Nat).foldM (init := ((0 : UInt8), stInit)) fun k _ acc =>
      let i := b * 8 + k
      if h : i < es.size then
        match es[i] with
        | .int 1 v => pure (acc.1 ||| (((v &&& 1).toUInt8) <<< k.toUInt8), acc.2)
        | .poison _ => pure (0, stPoison)
        | .undef _ => pure (0, if acc.2 == stPoison then stPoison else stUndef)
        | _ => .error (.unsupported "store: value does not match <N x i1>")
      else pure acc

/-- Write value `v` of type `t` into the chunk `(d, s)` (data, states) at offset `o`. -/
def Layout.writeF (L : Layout) : Nat → Ty → Val → ByteArray → ByteArray → Nat →
    R (ByteArray × ByteArray)
  | 0, _, _, _, _, _ => .error (.unsupported "store: type nesting too deep")
  | fuel + 1, t, v, d, s, o =>
    match v with
    | .undef _ => do let n := (← L.info t).size; pure (fill d o 0 n, fill s o stUndef n)
    | .poison _ => do let n := (← L.info t).size; pure (fill d o 0 n, fill s o stPoison n)
    | _ =>
      match L.resolve t with
      | .int w =>
        match v with
        | .wide w' lo hi =>
          if w = w' ∧ 64 < w ∧ w ≤ 128 then
            let n := (w + 7) / 8
            let d1 := putLE d o lo 8
            let d2 := putLE d1 (o + 8) (hi &&& mask (w - 64)) (n - 8)
            pure (d2, fill s o stInit n)
          else .error (.unsupported "store: wide integer value of another width")
        | _ => do
          let x ← leafBits (.int w) v
          let n := (w + 7) / 8
          pure (putLE d o x n, fill s o stInit n)
      | .float k => do
        let x ← leafBits (.float k) v
        let n := k.bits / 8
        pure (putLE d o x n, fill s o stInit n)
      | .ptr pt sp => do
        let x ← leafBits (.ptr pt sp) v
        pure (putLE d o x 8, putPtrFrag s o x)
      | .vec n e =>
        match L.resolve e, v with
        | .int 1, .vec es => do
          if es.size ≠ n then .error (.unsupported "store: vector length")
          ((n + 7) / 8).foldM (init := (d, s)) fun b _ ds => do
            let (byte, st) ← packVecI1Byte es b
            let bv := if st == stInit then byte else 0
            pure (ds.1.set! (o + b) bv, ds.2.set! (o + b) st)
        | _, .vec es => do
          if es.size ≠ n then .error (.unsupported "store: vector length")
          let st := (← L.info e).size
          es.size.foldM (init := (d, s)) fun i _ ds => L.writeF fuel e es[i] ds.1 ds.2 (o + i * st)
        | _, _ => .error (.unsupported "store: value does not match its vector type")
      | .arr n e =>
        match v with
        | .agg es => do
          if es.size ≠ n then .error (.unsupported "store: array length")
          let st := (← L.info e).alloc
          es.size.foldM (init := (d, s)) fun i _ ds => L.writeF fuel e es[i] ds.1 ds.2 (o + i * st)
        | _ => .error (.unsupported "store: value does not match its array type")
      | .struct fs packed =>
        match v with
        | .agg es => do
          if es.size ≠ fs.length then .error (.unsupported "store: struct arity")
          let offs ← L.fieldOffsets fs packed
          (fs.zip (offs.zip es.toList)).foldlM (init := (d, s)) fun ds (f, fo, e) =>
            L.writeF fuel f e ds.1 ds.2 (o + fo)
        | _ => .error (.unsupported "store: value does not match its struct type")
      | t' => .error (.unsupported s!"memory codec for {repr t'}")

/-- The `n`-byte encoding of `v : t` and its byte states. Padding bytes are `undef` (LLVM leaves
them undefined; Python keeps their old bytes and marks them initialised). -/
def Layout.encode (L : Layout) (t : Ty) (v : Val) (n : Nat) : R (ByteArray × ByteArray) :=
  L.writeF layoutFuel t v (zeros n) ⟨Array.replicate n stUndef⟩ 0

/-- The scalar leaf `t` at `o` from bytes `d` (states already checked). -/
def readLeaf (t : Ty) (d : ByteArray) (o : Nat) : R Val :=
  match t with
  | .int w =>
    if w ≤ 64 then pure (.int w (getLE d o ((w + 7) / 8) &&& mask w))
    else if w ≤ 128 then
      let n := (w + 7) / 8
      let lo := getLE d o 8
      let hi := getLE d (o + 8) (n - 8) &&& mask (w - 64)
      pure (.wide w lo hi)
    else .error (.unsupported "load: integer wider than 128 bits")
  | .float k => pure (.flt k (getLE d o (k.bits / 8)))
  | .ptr _ sp => pure (.ptr sp (Ptr.ofAddr (getLE d o 8)))
  | _ => .error (.unsupported "load: not a scalar")

/-- Store size of a scalar leaf. -/
def leafSize : Ty → Nat
  | .int w => (w + 7) / 8
  | .float k => k.bits / 8
  | _ => 8

/-- Read a value of type `t` at `o` from data `d` with states `s`. -/
def Layout.readF (L : Layout) : Nat → Ty → ByteArray → ByteArray → Nat → R Val
  | 0, _, _, _, _ => .error (.unsupported "load: type nesting too deep")
  | fuel + 1, t, d, s, o =>
    match L.resolve t with
    | .vec n e =>
      match L.resolve e with
      | .int 1 =>
        let es := (Array.range n).map fun i =>
          let bi := o + i / 8
          let st := s.get! bi
          if st == stPoison then .poison (.int 1)
          else if st == stUndef then .undef (.int 1)
          else .int 1 (UInt64.ofNat (((d.get! bi).toNat >>> (i % 8)) &&& 1))
        pure (.vec es)
      | _ => do
        let st := (← L.info e).size
        let es ← (Array.range n).mapM fun i => L.readF fuel e d s (o + i * st)
        pure (.vec es)
    | .arr n e => do
      let st := (← L.info e).alloc
      let es ← (Array.range n).mapM fun i => L.readF fuel e d s (o + i * st)
      pure (.agg es)
    | .struct fs packed => do
      let offs ← L.fieldOffsets fs packed
      let es ← (fs.zip offs).mapM fun (f, fo) => L.readF fuel f d s (o + fo)
      pure (.agg es.toArray)
    | .int w =>
      let n := leafSize (.int w)
      if anyEq s o stPoison n then pure (.poison (.int w))
      else if anyEq s o stUndef n then pure (.undef (.int w))
      else readLeaf (.int w) d o
    | .float k =>
      let n := leafSize (.float k)
      if anyEq s o stPoison n then pure (.poison (.float k))
      else if anyEq s o stUndef n then pure (.undef (.float k))
      else readLeaf (.float k) d o
    | .ptr pt sp =>
      let n := leafSize (.ptr pt sp)
      if anyEq s o stPoison n then pure (.poison (.ptr pt sp))
      else if anyEq s o stUndef n then pure (.undef (.ptr pt sp))
      else if ptrFragOk d s o then readLeaf (.ptr pt sp) d o
      else .error (.unsupported "partially overwritten pointer")
    | t' => readLeaf t' d o

def Layout.decode (L : Layout) (t : Ty) (d s : ByteArray) (o : Nat) : R Val :=
  L.readF layoutFuel t d s o

/-! ## Access -/

/-- Check an access of `n` bytes through `p`: the index of its allocation in `Mem.allocs` and
the byte offset, or the fault. -/
def Mem.access (m : Mem) (p : Ptr) (n : Nat) (write : Bool) : R (Nat × Nat) :=
  if p.alloc = 0 then
    if p.off < 2 ^ 32 then .error (.nullDeref write)
    else .error (.unsupported "access through a raw GPU address")
  else
    match m.get? p.alloc with
    | none => .error (.unsupported "access through a pointer to no allocation")
    | some a =>
      if !a.live then .error (.dead p.alloc write)
      else if 0 ≤ p.off ∧ p.off + n ≤ a.size then pure (p.alloc - firstId, p.off.toNat)
      else .error (.oob p.alloc p.off n a.size write)

/-- A load: the value and whether any of its bytes is uninitialised. -/
def Mem.load (L : Layout) (m : Mem) (t : Ty) (p : Ptr) : R (Val × Bool) := do
  let n := (← L.info t).size
  let (k, o) ← m.access p n false
  let a := m.allocs[k]!
  let v ← L.decode t a.data a.state o
  pure (v, anyEq a.state o stUninit n)

/-- A store. -/
def Mem.store (L : Layout) (m : Mem) (t : Ty) (v : Val) (p : Ptr) : R Mem := do
  let n := (← L.info t).size
  let (k, o) ← m.access p n true
  let (dc, sc) ← L.encode t v n
  let a := m.allocs[k]!
  let allocs := m.allocs.set! k default
  let ⟨kind, sp, data, state, live, name, wf⟩ := a
  let a' := Alloc.mk kind sp (copyIn data o dc 0 n) (copyIn state o sc 0 n) live name
    (by rw [size_copyIn, size_copyIn, wf])
  pure { allocs := allocs.set! k a' }

/-- The allocation `p` points into after a store of the chunk `(dc, sc)` of `n` bytes. -/
def Alloc.put (a : Alloc) (o : Nat) (dc sc : ByteArray) (n : Nat) : Alloc :=
  ⟨a.kind, a.as, copyIn a.data o dc 0 n, copyIn a.state o sc 0 n, a.live, a.name,
    by rw [size_copyIn, size_copyIn, a.wf]⟩

theorem size_fill (d : ByteArray) (o : Nat) (c : UInt8) (n : Nat) :
    (fill d o c n).size = d.size := by
  induction n generalizing d o with
  | zero => rfl
  | succ n ih => simp [fill, ih]

end AIRLean.Sem
