import AIRLean.Sem.Layout

/-!
# Memory

Byte-addressed memory per allocation: device buffers (bindings), constant data, threadgroup
memory, thread-private `alloca`s and global variables. An allocation has an id, an address
space, its bytes (`ByteArray`), a per-byte state and a liveness flag. Pointers (`Ptr`) are an
allocation id and a signed byte offset; id 0 is the null pointer and never an allocation.

Typed loads and stores convert `Val` to and from little-endian bytes as
`tests/sem_ref/layout.py` (`Codec.encode`, `Codec.decode`) does; `tests/lean/test_lean_mem.py` compares
the bytes through `lake exe airlean-test memcheck`.

Byte states (not the codes of Python's `Alloc.state`, which also carry taint):
`0` uninitialised, `1` initialised, `2` part of an `undef` value, `3` part of a `poison` value.
Reading uninitialised bytes is not a fault: `Mem.load` returns the bytes and a flag (the
uninitialised-use rule is a monitor). A scalar with a poison (undef) byte loads as poison
(undef).

**Pointers in memory.** A stored pointer is the address the Python interpreter gives it
(`runopts.PTR_SHIFT`, `runopts.PTR_CENTER`): `id · 2^40 + 2^39 + off` for allocation `id`, and the
plain number `off` for id 0 (null, or a raw GPU address the recording could not map). Ids 1 to
255 are never allocations (`state.RAW_UIDS`: their address range is where real GPU addresses
live), so a raw address decodes to id 0. A pointer whose offset leaves its allocation's window
(`|off| ≥ 2^39`) has no such address: storing it is `Fault.unsupported` (Python makes it
`WILD`).

**Faults** are raised on access only: null (id 0 with an address below `2^32`, as Python's null
region), dead allocation, out of bounds (`off < 0` or `off + n > size`). An access through a raw
GPU address or an unknown id is `Fault.unsupported` (Python: SUSPECT `unresolved-pointer`).
Alignment and aliasing views of one `MTLBuffer` are not modelled here.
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

def Alloc.size (a : Alloc) : Nat := a.data.size

/-- Allocation `id` is `allocs[id - firstId]`. -/
structure Mem where
  allocs : Array Alloc := #[]
  deriving Inhabited

/-- The first allocation id (`state.RAW_UIDS` in Python). -/
def firstId : Nat := 256

def Mem.get? (m : Mem) (id : Nat) : Option Alloc :=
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
def putLE (d : ByteArray) (o : Nat) (x : UInt64) : Nat → ByteArray
  | 0 => d
  | n + 1 => putLE (d.set! o x.toUInt8) (o + 1) (x / 256) n

/-- Read `n ≤ 8` bytes at `o` as a little-endian number. -/
def getLE (d : ByteArray) (o : Nat) : Nat → UInt64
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

/-! ## Byte lemmas -/

theorem size_set! (d : ByteArray) (i : Nat) (b : UInt8) : (d.set! i b).size = d.size := by
  cases d; simp [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds]

theorem get!_set! (d : ByteArray) (i j : Nat) (b : UInt8) :
    (d.set! i b).get! j = if i = j ∧ i < d.size then b else d.get! j := by
  cases d with
  | mk a =>
    simp only [ByteArray.set!, ByteArray.get!, ByteArray.size, Array.set!_eq_setIfInBounds,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases h : i = j <;> by_cases h' : i < a.size
    · subst h; simp [h']
    · subst h; simp [h']
    · simp [h]
    · simp [h]

theorem size_putLE (d : ByteArray) (o : Nat) (x : UInt64) (n : Nat) :
    (putLE d o x n).size = d.size := by
  induction n generalizing d o x with
  | zero => rfl
  | succ n ih => simp [putLE, ih]

theorem get!_putLE_out (d : ByteArray) (o : Nat) (x : UInt64) (n j : Nat)
    (h : j < o ∨ o + n ≤ j) : (putLE d o x n).get! j = d.get! j := by
  induction n generalizing d o x with
  | zero => rfl
  | succ n ih =>
    simp only [putLE]; rw [ih _ _ _ (by omega), get!_set!]
    simp; omega

theorem size_fill (d : ByteArray) (o : Nat) (c : UInt8) (n : Nat) :
    (fill d o c n).size = d.size := by
  induction n generalizing d o with
  | zero => rfl
  | succ n ih => simp [fill, ih]

theorem get!_fill (d : ByteArray) (o : Nat) (c : UInt8) (n j : Nat) :
    (fill d o c n).get! j = if o ≤ j ∧ j < o + n ∧ j < d.size then c else d.get! j := by
  induction n generalizing d o with
  | zero => simp [fill]; omega
  | succ n ih =>
    simp only [fill]; rw [ih, get!_set!, size_set!]
    by_cases h1 : o = j
    · subst h1; simp; intros; omega
    · by_cases h2 : o + 1 ≤ j ∧ j < o + 1 + n ∧ j < d.size
      · simp [h2]; omega
      · simp [h1, h2]; omega

theorem size_copyIn (d : ByteArray) (o : Nat) (c : ByteArray) (i n : Nat) :
    (copyIn d o c i n).size = d.size := by
  induction n generalizing d i with
  | zero => rfl
  | succ n ih => simp [copyIn, ih]

theorem get!_copyIn (d : ByteArray) (o : Nat) (c : ByteArray) (i n j : Nat) :
    (copyIn d o c i n).get! j =
      if o + i ≤ j ∧ j < o + i + n ∧ j < d.size then c.get! (j - o) else d.get! j := by
  induction n generalizing d i with
  | zero => simp [copyIn]; omega
  | succ n ih =>
    simp only [copyIn]; rw [ih, get!_set!, size_set!]
    by_cases h1 : o + i = j
    · subst h1; simp; intros; omega
    · by_cases h2 : o + (i + 1) ≤ j ∧ j < o + (i + 1) + n ∧ j < d.size
      · simp [h2]; omega
      · simp [h1, h2]; omega

/-- `getLE` reads only its `n` bytes. -/
theorem getLE_congr (d d' : ByteArray) (o o' n : Nat)
    (h : ∀ j, j < n → d.get! (o + j) = d'.get! (o' + j)) : getLE d o n = getLE d' o' n := by
  induction n generalizing o o' with
  | zero => rfl
  | succ n ih =>
    simp only [getLE]
    have h0 := h 0 (by omega); simp at h0
    rw [h0, ih (o + 1) (o' + 1) (fun j hj => by
      have := h (j + 1) (by omega); rwa [show o + (j + 1) = o + 1 + j by omega,
        show o' + (j + 1) = o' + 1 + j by omega] at this)]

theorem anyEq_congr (d d' : ByteArray) (o o' : Nat) (c : UInt8) (n : Nat)
    (h : ∀ j, j < n → d.get! (o + j) = d'.get! (o' + j)) : anyEq d o c n = anyEq d' o' c n := by
  induction n generalizing o o' with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq]
    have h0 := h 0 (by omega); simp at h0
    rw [h0, ih (o + 1) (o' + 1) (fun j hj => by
      have := h (j + 1) (by omega); rwa [show o + (j + 1) = o + 1 + j by omega,
        show o' + (j + 1) = o' + 1 + j by omega] at this)]

theorem anyEq_fill (d : ByteArray) (o : Nat) (c c' : UInt8) (n : Nat) (h : o + n ≤ d.size) :
    anyEq (fill d o c n) o c' n = (n ≠ 0 && c == c') := by
  have : ∀ k, k ≤ n → anyEq (fill d o c n) (o + (n - k)) c' k = (k ≠ 0 && c == c') := by
    intro k hk
    induction k with
    | zero => simp [anyEq]
    | succ k ih =>
      simp only [anyEq]; rw [get!_fill, ite_eq_left (by omega)]
      rw [show o + (n - (k + 1)) + 1 = o + (n - k) by omega, ih (by omega)]
      cases k <;> simp
  simpa using this n (Nat.le_refl n)

theorem toNat_mask (w : Nat) (hw : w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  unfold mask
  by_cases h : w ≥ 64
  · have : w = 64 := by omega
    subst this; rfl
  · have hlt : 2 ^ w < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hs : ((1 : UInt64) <<< w.toUInt64).toNat = 2 ^ w := by
      rw [UInt64.toNat_shiftLeft]
      simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show w < 64 by omega)]
      exact hlt
    rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, hs]; exact Nat.one_le_two_pow), hs]
    rfl

theorem toNat_and_mask (x : UInt64) (w : Nat) (hw : w ≤ 64) :
    (x &&& mask w).toNat = x.toNat % 2 ^ w := by
  rw [UInt64.toNat_and, toNat_mask w hw, Nat.and_two_pow_sub_one_eq_mod]

/-- Little-endian bytes read back as written: the low `8 n` bits. -/
theorem getLE_putLE (d : ByteArray) (o : Nat) (x : UInt64) (n : Nat) (hn : n ≤ 8)
    (h : o + n ≤ d.size) : (getLE (putLE d o x n) o n).toNat = x.toNat % 2 ^ (8 * n) := by
  induction n generalizing d o x with
  | zero => simp [getLE, Nat.mod_one]
  | succ n ih =>
    simp only [putLE, getLE]
    rw [get!_putLE_out _ _ _ _ _ (by omega), get!_set!, ite_eq_left (by omega)]
    have ih' := ih (d.set! o x.toUInt8) (o + 1) (x / 256) (by omega) (by rw [size_set!]; omega)
    have hd : (x / 256).toNat = x.toNat / 256 := by rw [UInt64.toNat_div]; rfl
    rw [hd] at ih'
    have hp : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : x.toNat / 256 % 2 ^ (8 * n) < 2 ^ (8 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h8 : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [UInt64.toNat_add, UInt64.toNat_mul, ih', UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, h8,
      Nat.mod_mul]
    have h256 : (256 : UInt64).toNat = 256 := rfl
    rw [h256]
    have hx : x.toNat % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (show x.toNat / 256 % 2 ^ (8 * n) * 256 < 2 ^ 64 by
      have : (2:Nat) ^ 64 = 2 ^ 56 * 256 := by decide
      omega)]
    rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 8 + x.toNat / 256 % 2 ^ (8 * n) * 256 < 2 ^ 64 by
      have : (2:Nat) ^ 64 = 2 ^ 56 * 256 := by decide
      omega)]
    have : (2:Nat) ^ 8 = 256 := rfl
    rw [this]; omega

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
        pure (putLE d o x 8, fill s o stInit 8)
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
      else readLeaf (.ptr pt sp) d o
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

/-! ## Pointer round trip -/

theorem ofAddr_toAddr (p : Ptr) (x : UInt64) (h : p.toAddr? = some x) : Ptr.ofAddr x = p := by
  obtain ⟨a, off⟩ := p
  unfold Ptr.toAddr? at h
  unfold Ptr.ofAddr
  simp only at h
  split at h
  · split at h
    · obtain ⟨h1, h2⟩ := ‹_ ∧ _›
      cases h; subst ‹a = 0›
      have hx : (UInt64.ofNat off.toNat).toNat = off.toNat := by
        simp; omega
      have hu : ((UInt64.ofNat off.toNat) >>> 40).toNat = off.toNat / 2 ^ 40 := by
        simp [UInt64.toNat_shiftRight, hx, Nat.shiftRight_eq_div_pow]
      rw [hu, ite_eq_left (by simp [firstId]; omega), hx]
      simp; omega
    · cases h
  · split at h
    · obtain ⟨h1, h2, h3, h4⟩ := ‹_ ∧ _›
      cases h
      have hx : (UInt64.ofNat (a * 2 ^ 40 + (2 ^ 39 + off).toNat)).toNat =
          a * 2 ^ 40 + (2 ^ 39 + off).toNat := by
        simp [UInt64.toNat_ofNat]; omega
      have hu : ((UInt64.ofNat (a * 2 ^ 40 + (2 ^ 39 + off).toNat)) >>> 40).toNat = a := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
      rw [hu, ite_eq_right (by simp [firstId] at h1 ⊢; omega), hx]
      simp; omega
    · cases h

/-! ## Access faults -/

theorem get?_some {m : Mem} {id : Nat} {a : Alloc} (h : m.get? id = some a) :
    firstId ≤ id ∧ m.allocs[id - firstId]? = some a := by
  unfold Mem.get? at h; split at h
  · cases h
  · exact ⟨by omega, h⟩

/-- An access through a live allocation succeeds exactly when its bytes lie within `[0, size)`,
and faults `oob` otherwise. -/
theorem access_live (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (a : Alloc)
    (ha : m.get? p.alloc = some a) (hl : a.live = true) :
    m.access p n w = if 0 ≤ p.off ∧ p.off + n ≤ a.size then .ok (p.alloc - firstId, p.off.toNat)
      else .error (.oob p.alloc p.off n a.size w) := by
  have h0 : p.alloc ≠ 0 := by have := (get?_some ha).1; simp [firstId] at this; omega
  simp [Mem.access, h0, ha, hl, pure, Except.pure]

/-- `oob` iff the access is not within `[0, size)`. -/
theorem access_oob_iff (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (a : Alloc)
    (ha : m.get? p.alloc = some a) (hl : a.live = true) :
    m.access p n w = .error (.oob p.alloc p.off n a.size w) ↔
      ¬(0 ≤ p.off ∧ p.off + n ≤ a.size) := by
  rw [access_live m p n w a ha hl]; split <;> simp_all

theorem access_dead (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (a : Alloc)
    (ha : m.get? p.alloc = some a) (hl : a.live = false) :
    m.access p n w = .error (.dead p.alloc w) := by
  have h0 : p.alloc ≠ 0 := by have := (get?_some ha).1; simp [firstId] at this; omega
  simp [Mem.access, h0, ha, hl]

theorem access_null (m : Mem) (p : Ptr) (n : Nat) (w : Bool) (h : p.alloc = 0)
    (ho : p.off < 2 ^ 32) : m.access p n w = .error (.nullDeref w) := by
  unfold Mem.access; rw [ite_eq_left h, ite_eq_left ho]

theorem access_ok {m : Mem} {p : Ptr} {n : Nat} {w : Bool} {k o : Nat}
    (h : m.access p n w = .ok (k, o)) :
    ∃ a, m.get? p.alloc = some a ∧ a.live = true ∧ 0 ≤ p.off ∧ p.off + n ≤ a.size ∧
      k = p.alloc - firstId ∧ o = p.off.toNat := by
  by_cases h0 : p.alloc = 0
  · unfold Mem.access at h; rw [ite_eq_left h0] at h; split at h <;> cases h
  cases ha : m.get? p.alloc with
  | none => unfold Mem.access at h; rw [ite_eq_right h0, ha] at h; cases h
  | some a =>
    cases hl : a.live
    · rw [access_dead m p n w a ha hl] at h; cases h
    · rw [access_live m p n w a ha hl] at h
      split at h
      · rename_i hb
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a, rfl, hl, hb.1, hb.2, rfl, rfl⟩
      · cases h

/-! ## Stores -/

/-- The allocation `p` points into after a store of the chunk `(dc, sc)` of `n` bytes. -/
def Alloc.put (a : Alloc) (o : Nat) (dc sc : ByteArray) (n : Nat) : Alloc :=
  ⟨a.kind, a.as, copyIn a.data o dc 0 n, copyIn a.state o sc 0 n, a.live, a.name,
    by rw [size_copyIn, size_copyIn, a.wf]⟩

set_option maxRecDepth 4096 in
/-- What a successful store did: the allocation `p` points into (live, the access in bounds)
got the encoded chunk at `p.off`; every other allocation is unchanged. -/
theorem store_ok {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') :
    ∃ (i : Info) (dc sc : ByteArray) (a : Alloc), L.info t = .ok i ∧ L.encode t v i.size = .ok (dc, sc) ∧
      m.get? p.alloc = some a ∧ a.live = true ∧ 0 ≤ p.off ∧ p.off + i.size ≤ a.size ∧
      ∀ id, m'.get? id =
        if id = p.alloc then some (a.put p.off.toNat dc sc i.size) else m.get? id := by
  unfold Mem.store at h
  cases hi : L.info t with
  | error e => simp [hi, bind, Except.bind] at h
  | ok i =>
    cases hac : m.access p i.size true with
    | error e => simp [hi, hac, bind, Except.bind] at h
    | ok ko =>
      obtain ⟨k, o⟩ := ko
      cases he : L.encode t v i.size with
      | error e => simp [hi, hac, he, bind, Except.bind] at h
      | ok cs =>
        obtain ⟨dc, sc⟩ := cs
        obtain ⟨a, ha, hl, h1, h2, hk, ho⟩ := access_ok hac
        obtain ⟨hf, hak⟩ := get?_some ha
        subst hk
        subst ho
        have hsz : p.alloc - firstId < m.allocs.size := by
          rcases Nat.lt_or_ge (p.alloc - firstId) m.allocs.size with hc | hc
          · exact hc
          · rw [Array.getElem?_eq_none hc] at hak; cases hak
        have hget : m.allocs[p.alloc - firstId]! = a := by
          simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hak]
        simp only [hi, hac, he, bind, Except.bind, pure, Except.pure, hget, Except.ok.injEq] at h
        refine ⟨i, dc, sc, a, rfl, he, ha, hl, h1, h2, fun id => ?_⟩
        subst h
        unfold Mem.get?
        by_cases hid : id < firstId
        · have : id ≠ p.alloc := by omega
          simp [hid, this]
        · simp only [hid, ite_false, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
            Array.size_setIfInBounds]
          by_cases he' : id = p.alloc
          · subst he'; simp [hsz, Alloc.put]
          · have : p.alloc - firstId ≠ id - firstId := by omega
            simp [he', this]

/-- A store changes no byte (data or state) outside `[p.off, p.off + size)` of `p`'s
allocation, and no allocation's size or liveness. -/
theorem store_frame {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr} {i : Info}
    (h : m.store L t v p = .ok m') (hi : L.info t = .ok i) (id j : Nat)
    (hd : id ≠ p.alloc ∨ (j : Int) < p.off ∨ p.off + i.size ≤ j) :
    (m'.get? id).map (fun a => (a.data.get! j, a.state.get! j)) =
      (m.get? id).map (fun a => (a.data.get! j, a.state.get! j)) := by
  obtain ⟨i', dc, sc, a, hi', _, ha, _, h1, _, hm⟩ := store_ok h
  rw [hi] at hi'; cases hi'
  rw [hm id]
  split
  · subst id
    simp only [ha, Option.map_some, Alloc.put, get!_copyIn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

theorem store_shape {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') (id : Nat) :
    (m'.get? id).map (fun a => (a.size, a.live)) = (m.get? id).map (fun a => (a.size, a.live)) := by
  obtain ⟨_, _, _, a, _, _, ha, _, _, _, hm⟩ := store_ok h
  rw [hm id]; split
  · subst id; simp [ha, Alloc.put, Alloc.size, size_copyIn]
  · rfl

/-! ## Load after store -/

theorem getElem!_of_getElem? {xs : Array Alloc} {k : Nat} {a : Alloc} (h : xs[k]? = some a) :
    xs[k]! = a := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, h]

/-- A load after a store at the same pointer reads the stored chunk. -/
theorem load_store {L : Layout} {m m' : Mem} {t t' : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') :
    ∃ (i : Info) (dc sc : ByteArray) (a : Alloc), L.info t = .ok i ∧ L.encode t v i.size = .ok (dc, sc) ∧
      0 ≤ p.off ∧ p.off + i.size ≤ a.size ∧
      (L.info t' = .ok i →
        m'.load L t' p = (do
          let r ← L.decode t' (a.put p.off.toNat dc sc i.size).data
            (a.put p.off.toNat dc sc i.size).state p.off.toNat
          pure (r, anyEq (a.put p.off.toNat dc sc i.size).state p.off.toNat stUninit i.size))) := by
  obtain ⟨i, dc, sc, a, hi, he, ha, hl, h1, h2, hm⟩ := store_ok h
  refine ⟨i, dc, sc, a, hi, he, h1, h2, fun hi' => ?_⟩
  have ha' : m'.get? p.alloc = some (a.put p.off.toNat dc sc i.size) := by simp [hm]
  have hacc := access_live m' p i.size false _ ha' hl
  have hsz : (a.put p.off.toNat dc sc i.size).size = a.size := by
    simp [Alloc.put, Alloc.size, size_copyIn]
  rw [hsz, ite_eq_left ⟨h1, h2⟩] at hacc
  have hk := getElem!_of_getElem? (get?_some ha').2
  simp [Mem.load, hi', hacc, bind, Except.bind, hk]

theorem anyEq_put (s c : ByteArray) (o n : Nat) (x : UInt8) (h : o + n ≤ s.size) :
    anyEq (copyIn s o c 0 n) o x n = anyEq c 0 x n :=
  anyEq_congr _ _ _ _ _ _ fun j hj => by rw [get!_copyIn, ite_eq_left (by omega)]; simp

theorem getLE_put (d c : ByteArray) (o n : Nat) (h : o + n ≤ d.size) :
    getLE (copyIn d o c 0 n) o n = getLE c 0 n :=
  getLE_congr _ _ _ _ _ fun j hj => by rw [get!_copyIn, ite_eq_left (by omega)]; simp

/-- Load after store of a scalar leaf `t` whose encoding is `x` on `n ≤ 8` bytes: the load
decodes bytes whose little-endian value is `x mod 2^(8 n)`, and none is uninitialised. -/
theorem load_store_leaf {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr} {i : Info}
    {n : Nat} {x : UInt64} (hn : n ≤ 8) (h : m.store L t v p = .ok m')
    (hi : L.info t = .ok i) (hin : i.size = n)
    (he : L.encode t v n = .ok (putLE (zeros n) 0 x n, fill ⟨Array.replicate n stUndef⟩ 0 stInit n))
    (hd : ∀ d s o, L.decode t d s o = if anyEq s o stPoison n then pure (.poison t)
      else if anyEq s o stUndef n then pure (.undef t) else readLeaf t d o) :
    ∃ d : ByteArray, (getLE d p.off.toNat n).toNat = x.toNat % 2 ^ (8 * n) ∧
      m'.load L t p = (do let r ← readLeaf t d p.off.toNat; pure (r, false)) := by
  obtain ⟨i', dc, sc, a, hi', he', h1, h2, hl⟩ := load_store (t' := t) h
  rw [hi] at hi'; cases hi'; subst hin
  rw [he] at he'; cases he'
  have hsz : p.off.toNat + i.size ≤ a.data.size := by simp [Alloc.size] at h2; omega
  have hss : p.off.toNat + i.size ≤ a.state.size := by rw [a.wf]; exact hsz
  have hfill : ∀ c, anyEq (fill ⟨Array.replicate i.size stUndef⟩ 0 stInit i.size) 0 c i.size =
      (i.size ≠ 0 && stInit == c) := fun c => anyEq_fill _ _ _ _ _ (by simp [ByteArray.size])
  refine ⟨copyIn a.data p.off.toNat (putLE (zeros i.size) 0 x i.size) 0 i.size, ?_, ?_⟩
  · rw [getLE_put _ _ _ _ hsz, getLE_putLE _ _ _ _ hn (by simp [zeros, ByteArray.size])]
  · rw [hl hi, hd]
    simp only [Alloc.put, anyEq_put _ _ _ _ _ hss, hfill]
    simp [stInit, stPoison, stUndef, stUninit]

theorem decode_leaf (L : Layout) (t : Ty) (d s : ByteArray) (o : Nat)
    (ht : (∃ w, t = .int w) ∨ (∃ k, t = .float k) ∨ (∃ pt sp, t = .ptr pt sp)) :
    L.decode t d s o = if anyEq s o stPoison (leafSize t) then pure (.poison t)
      else if anyEq s o stUndef (leafSize t) then pure (.undef t) else readLeaf t d o := by
  rcases ht with ⟨w, rfl⟩ | ⟨k, rfl⟩ | ⟨pt, sp, rfl⟩ <;>
    simp [Layout.decode, layoutFuel, Layout.readF, Layout.resolve, pure, Except.pure]

/-- Load after store, integers (`i1` to `i64`): the stored value comes back, initialised. -/
theorem load_store_int (L : Layout) (m m' : Mem) (p : Ptr) (w : Nat) (b : UInt64)
    (hw : w ≤ 64) (hb : b.toNat < 2 ^ w) (h : m.store L (.int w) (.int w b) p = .ok m') :
    m'.load L (.int w) p = .ok (.int w b, false) := by
  have hn : (w + 7) / 8 ≤ 8 := by omega
  obtain ⟨d, hg, hl⟩ := load_store_leaf (x := b &&& mask w)
    (i := ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩) hn h
    (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl
    (by simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hw, bind,
      Except.bind, pure, Except.pure])
    (decode_leaf L _ · · · (.inl ⟨w, rfl⟩))
  rw [hl]
  have hw8 : 2 ^ w ≤ 2 ^ (8 * ((w + 7) / 8)) := Nat.pow_le_pow_right (by omega) (by omega)
  have : getLE d p.off.toNat ((w + 7) / 8) &&& mask w = b := by
    apply UInt64.toNat_inj.mp
    rw [toNat_and_mask _ _ hw, hg, toNat_and_mask _ _ hw, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (show b.toNat < 2 ^ (8 * ((w + 7) / 8)) by omega), Nat.mod_eq_of_lt hb]
  simp [readLeaf, hw, this, bind, Except.bind, pure, Except.pure]

/-- Load after store, floats (`half`, `bfloat`, `float`, `double`): the bit pattern comes back,
NaN payloads included. -/
theorem load_store_float (L : Layout) (m m' : Mem) (p : Ptr) (k : FKind) (b : UInt64)
    (hb : b.toNat < 2 ^ k.bits) (h : m.store L (.float k) (.flt k b) p = .ok m') :
    m'.load L (.float k) p = .ok (.flt k b, false) := by
  have h8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
  obtain ⟨d, hg, hl⟩ := load_store_leaf (x := b) (n := k.bits / 8) (i := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩) (by cases k <;> decide) h
    (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl
    (by simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, bind,
      Except.bind, pure, Except.pure])
    (decode_leaf L _ · · · (.inr (.inl ⟨k, rfl⟩)))
  rw [hl]
  have : getLE d p.off.toNat (k.bits / 8) = b := by
    apply UInt64.toNat_inj.mp; rw [hg, h8, Nat.mod_eq_of_lt hb]
  simp [readLeaf, this, bind, Except.bind, pure, Except.pure]

/-- Load after store, pointers: a pointer that could be stored (it has an address) comes back
as the same allocation and offset, in the loaded type's address space. -/
theorem load_store_ptr (L : Layout) (m m' : Mem) (p q : Ptr) (pt : Ty) (sp : AddrSpace)
    (h : m.store L (.ptr pt sp) (.ptr sp q) p = .ok m') :
    m'.load L (.ptr pt sp) p = .ok (.ptr sp q, false) := by
  cases hq : q.toAddr? with
  | none =>
    obtain ⟨_, _, _, _, _, he, _⟩ := store_ok h
    simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hq, bind,
      Except.bind] at he
  | some x =>
    obtain ⟨d, hg, hl⟩ := load_store_leaf (x := x) (n := 8) (i := ⟨8, 8, 8⟩) (by decide) h
      (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl
      (by simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hq, bind,
        Except.bind, pure, Except.pure])
      (decode_leaf L _ · · · (.inr (.inr ⟨pt, sp, rfl⟩)))
    rw [hl]
    have : getLE d p.off.toNat 8 = x := by
      apply UInt64.toNat_inj.mp; rw [hg, Nat.mod_eq_of_lt (UInt64.toNat_lt x)]
    simp [readLeaf, this, ofAddr_toAddr q x hq, bind, Except.bind, pure, Except.pure]

end AIRLean.Sem
