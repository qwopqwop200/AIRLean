import AIRLean.Sem.Paged
import AIRLean.Sem.PyRandom
import AIRLean.Sem.Shadow
import AIRLean.Sem.Concrete

/-!
# Sparse buffers in the Lean finder

A buffer the interpreter models sparsely (`machine.Sparse`: an `MTLBuffer` span of `SPARSE_FROM`
bytes or more) is a `Paged` store here, for its data, its byte states (`Mem`'s: all initialised
at first) and its shadow (`Shadow.MemSh.pg`). A page's first contents are `Machine._fill_page`'s:

* where the store is generated (`Spec.gen`), the whole page holds `_gen_fill`'s values from
  `random.Random(f"{seed}:{key}:{k}")` (`Sem.PyRandom`), or the multi-fill pattern (`fill`);
* the snapshot windows (`windows`: offset, bytes, state) are copied over it in order;
* Python's byte states: 2 where generated, the window's state in a window, 4 (stale) outside the
  tensor's storage extent (`ext`).

`pageData` and `pageState` are tested byte for byte against `_fill_page` (`tests/lean/test_lean_sparse.py`
through `memcheck page`).

**Accesses.** `load` and `store` are `Concrete.bytes` on the pages: a load answers the data
bytes, followed by their states when one is not initialised; a store writes data bytes (initialised)
or, through address space `s + 4`, states. `load_eq` and `flat_store`, `flat_fill` prove them equal
to `Concrete.bytes`' operations on the flat bytes (`Paged.flat`).
-/

namespace AIRLean.Sem.Sparse
open AIRLean.Sem AIRLean.Sem.PyRandom

/-- A sparse buffer as the interpreter set it up (`machine.Sparse`). -/
structure Spec where
  size : Nat
  page : Nat := 65536
  /-- `f"{seed}:{key}:"`: the page's generator seed is this and the page number. -/
  seed : String
  typeName : String := ""
  typeSize : Nat := 4
  /-- The multi-fill pattern (`zero`, `ones`, `max`); empty: seeded values. -/
  fill : String := ""
  gen : Array (Nat × Nat) := #[]
  windows : Array (Nat × ByteArray × UInt8) := #[]
  ext : Option (Nat × Nat) := none
  deriving Inhabited

/-- Bytes `[lo, hi)` of page `k`. -/
def Spec.bounds (sp : Spec) (k : Nat) : Nat × Nat :=
  let lo := k * sp.page
  (lo, min (lo + sp.page) sp.size)

/-- `n` bytes `x`. -/
def bytesOf (n : Nat) (x : UInt8) : ByteArray := ⟨Array.replicate n x⟩

/-- One element of the multi-fill pattern (`machine._fill_unit`). -/
def fillUnit (fill tn : String) (es : Nat) : ByteArray :=
  let le (x : Nat) (n : Nat) : ByteArray := ⟨(Array.range n).map fun i => (x / 256 ^ i % 256).toUInt8⟩
  if fill == "zero" then bytesOf 1 0
  else if fill == "ones" then bytesOf 1 0xff
  else if tn.startsWith "float" then le 0x7F7FFFFF 4
  else if tn.startsWith "half" then le 0x7BFF 2
  else if tn.startsWith "bfloat" then le 0x7F7F 2
  else if tn == "bool" then bytesOf 1 1
  else le (2 ^ (8 * es - 1) - 1) es

/-- `_gen_fill` of `n` bytes with generator `g` (`_py_gen_fill`, or `_np_gen_fill`'s same
stream), and the generator after them. -/
def genFillG (sp : Spec) (n : Nat) (g : MT) : ByteArray × MT := Id.run do
  let tn := sp.typeName.trimAscii.toString
  let es := if sp.typeSize ∈ [1, 2, 4, 8] then sp.typeSize else 4
  let mut out := ByteArray.emptyWithCapacity n
  if sp.fill != "" then
    let u := fillUnit sp.fill tn es
    let full := n / u.size * u.size
    if full > 0 then
      out := out ++ u
      while out.size < full do
        out := out.copySlice 0 out out.size (min out.size (full - out.size))
    let tail := n - out.size
    return (if tail == 0 then out else out ++ bytesOf tail 0, g)
  let ⟨mt0, idx0⟩ := g
  let mut mt := mt0
  let mut idx := idx0
  -- (bytes, significand bits, `max 0 (emin + 52)` for the least normal exponent `emin`, bias,
  -- width) of a float element (`roundBits`)
  let fmt : Option (Nat × UInt64 × UInt64 × UInt64 × UInt64) :=
    if tn.startsWith "float" then some (4, 24, 0, 127, 32)
    else if tn.startsWith "half" then some (2, 11, 38, 15, 16)
    else if tn.startsWith "bfloat" then some (2, 8, 0, 127, 16)
    else none
  match fmt with
  | some (w, p, mlo, bias, bits) =>
    if w == 4 then
      for _ in [0:n / 4] do
        if idx ≥ PyRandom.N then mt := twist mt; idx := 0
        let a := temper mt[idx]!
        idx := idx + 1
        if idx ≥ PyRandom.N then mt := twist mt; idx := 0
        let b := temper mt[idx]!
        idx := idx + 1
        let k := ((a >>> 5).toUInt64 <<< 26) ||| (b >>> 6).toUInt64
        let x := uniformBits k p mlo bias bits
        out := out.push x.toUInt8 |>.push (x >>> 8).toUInt8
          |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8
    else
      for _ in [0:n / 2] do
        if idx ≥ PyRandom.N then mt := twist mt; idx := 0
        let a := temper mt[idx]!
        idx := idx + 1
        if idx ≥ PyRandom.N then mt := twist mt; idx := 0
        let b := temper mt[idx]!
        idx := idx + 1
        let k := ((a >>> 5).toUInt64 <<< 26) ||| (b >>> 6).toUInt64
        let x := uniformBits k p mlo bias bits
        out := out.push x.toUInt8 |>.push (x >>> 8).toUInt8
  | none =>
    if tn == "bool" then
      for _ in [0:n] do
        let mut r : UInt32 := 2
        while r ≥ 2 do
          if idx ≥ PyRandom.N then mt := twist mt; idx := 0
          r := temper mt[idx]! >>> 30
          idx := idx + 1
        out := out.push r.toUInt8
    else
      for _ in [0:n / es] do
        let mut r : UInt32 := 8
        while r ≥ 8 do
          if idx ≥ PyRandom.N then mt := twist mt; idx := 0
          r := temper mt[idx]! >>> 28
          idx := idx + 1
        out := out.push r.toUInt8
        for _ in [1:es] do
          out := out.push 0
  let tail := n - out.size
  return (if tail == 0 then out else out ++ bytesOf tail 0, { mt, idx })

/-- `_gen_fill` of `n` bytes with generator `g` (a page is at most 64 KiB). -/
def genFill (sp : Spec) (n : Nat) (g : MT) : ByteArray := (genFillG sp n g).1

/-- Does page `k` meet a generated range? -/
def Spec.generated (sp : Spec) (k : Nat) : Bool :=
  let (lo, hi) := sp.bounds k
  sp.gen.any fun (g0, g1) => max lo g0 < min hi g1

/-- Page `k`'s data as `_fill_page` makes it. -/
def pageData (sp : Spec) (k : Nat) : ByteArray := Id.run do
  let (lo, hi) := sp.bounds k
  let n := hi - lo
  let mut d := if sp.generated k then genFill sp n (ofString s!"{sp.seed}{k}") else bytesOf n 0
  for (w0, snap, _) in sp.windows do
    let a0 := max lo w0
    let a1 := min hi (w0 + snap.size)
    if a0 < a1 then
      d := snap.copySlice (a0 - w0) d (a0 - lo) (a1 - a0)
  return d

/-- Page `k`'s byte states as `_fill_page` makes them (Python's codes: 1 exact, 2 generated, 4
stale). -/
def pageState (sp : Spec) (k : Nat) : ByteArray := Id.run do
  let (lo, hi) := sp.bounds k
  let n := hi - lo
  let mut s := bytesOf n 0
  let span (s : ByteArray) (a0 a1 : Nat) (x : UInt8) : ByteArray :=
    if a0 < a1 then (bytesOf (a1 - a0) x).copySlice 0 s (a0 - lo) (a1 - a0) else s
  for (g0, g1) in sp.gen do
    s := span s (max lo g0) (min hi g1) 2
  for (w0, snap, st) in sp.windows do
    s := span s (max lo w0) (min hi (w0 + snap.size)) st
  if let some (e0, e1) := sp.ext then
    s := span s lo (min e0 hi) 4
    s := span s (max lo e1) hi 4
  return s

/-- The shadow bits of Python's state codes (`LeanEval`'s case setup: initialised, generated,
stale). -/
def shadowOf (x : UInt8) : UInt8 :=
  if x == 1 then Shadow.fInit
  else if x == 2 then Shadow.fInit ||| Shadow.fGen
  else if x == 4 then Shadow.fInit ||| Shadow.fStale
  else 0

/-- The stores of a sparse buffer: data, `Mem` byte states, shadow. `limit`: the pages the
interpreter may fill (`max_buffer_bytes` less the dense buffers, two bytes per byte). -/
def data (sp : Spec) (limit : Nat) : Paged := Paged.new sp.size sp.page limit (pageData sp)

def states (sp : Spec) (limit : Nat) : Paged :=
  Paged.new sp.size sp.page limit fun k => bytesOf (let (lo, hi) := sp.bounds k; hi - lo) stInit

def shadow (sp : Spec) (limit : Nat) : Shadow.MemSh :=
  { size := sp.size, st := .empty,
    pg := some (Paged.new sp.size sp.page limit fun k => ⟨(pageState sp k).data.map shadowOf⟩) }

/-- Does a materialized shadow page meet a generated range (the interpreter's `generated` flag,
which a filled page with generated bytes sets)? -/
def touchedGenerated (sp : Spec) (sh : Shadow.MemSh) : Bool :=
  match sh.pg with
  | some p => (List.range p.pages.size).any fun k => p.isIn k && sp.generated k
  | none => false

/-! ## Data accesses -/

/-- Bytes `c[i, i + n)` written from `o + i` on (`Mem.copyIn`). -/
def storeGo (p : Paged) (o : Nat) (c : ByteArray) (i : Nat) : Nat → Paged
  | 0 => p
  | n + 1 => storeGo (p.setByte (o + i) (c.get! i)) o c (i + 1) n

/-- `n` bytes `x` from `o` on (`Mem.fill`). -/
def fillGo (p : Paged) (o : Nat) (x : UInt8) : Nat → Paged
  | 0 => p
  | n + 1 => fillGo (p.setByte o x) (o + 1) x n

/-- `n` bytes from `o` on. -/
def extract (p : Paged) (o n : Nat) : ByteArray := ⟨(Array.range n).map fun t => p.get (o + t)⟩

/-- Are the `n` states from `o` on all initialised (`Concrete.allInit`)? -/
def allInit (s : Paged) (o : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => s.get o == stInit && allInit s (o + 1) n

/-- Materialize the pages of bytes `[o, o + n)` (the interpreter's `touch`). -/
def touch (p : Paged) (o n : Nat) : Paged :=
  ((Paged.segs p.page o (min (o + n) p.size)).map (·.1)).foldl Paged.touch p

/-- `Concrete.bytes.load` of `n` bytes at `o`. -/
def load (d s : Paged) (o n : Nat) : ByteArray :=
  let x := extract d o n
  if allInit s o n then x else x ++ extract s o n

/-- `Concrete.bytes.store` of `bs` at `o` (`st`: of states, address space `s + 4`). -/
def store (d s : Paged) (o : Nat) (bs : ByteArray) (st : Bool) : Paged × Paged :=
  if st then (d, storeGo s o bs 0 bs.size)
  else (storeGo d o bs 0 bs.size, fillGo s o stInit bs.size)

/-! ## Proofs: the pages refine the flat bytes -/

theorem storeGo_wf (p : Paged) (h : p.WF) (o : Nat) (c : ByteArray) (i n : Nat) :
    (storeGo p o c i n).WF ∧ (storeGo p o c i n).size = p.size := by
  induction n generalizing p i with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih _ (Paged.setByte_wf p h _ _) (i + 1)
    exact ⟨h1, by rw [storeGo, h2, Paged.setByte_size]⟩

theorem flat_storeGo (p : Paged) (h : p.WF) (o : Nat) (c : ByteArray) (i n : Nat) :
    (storeGo p o c i n).flat = copyIn p.flat o c i n := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [storeGo, copyIn, ih _ (Paged.setByte_wf p h _ _), Paged.flat_setByte p h]

theorem flat_fillGo (p : Paged) (h : p.WF) (o : Nat) (x : UInt8) (n : Nat) :
    (fillGo p o x n).flat = fill p.flat o x n := by
  induction n generalizing p o with
  | zero => rfl
  | succ n ih =>
    rw [fillGo, fill, ih _ (Paged.setByte_wf p h _ _), Paged.flat_setByte p h]

/-- A store is `Concrete.bytes.store`'s update of the flat data and states. -/
theorem flat_store (d s : Paged) (hd : d.WF) (hs : s.WF) (o : Nat) (bs : ByteArray) (st : Bool) :
    let r := store d s o bs st
    (r.1.flat, r.2.flat) = if st then (d.flat, copyIn s.flat o bs 0 bs.size)
      else (copyIn d.flat o bs 0 bs.size, fill s.flat o stInit bs.size) := by
  unfold store
  cases st <;> simp [flat_storeGo _ hd, flat_storeGo _ hs, flat_fillGo _ hs]

theorem extract_eq (p : Paged) (o n : Nat) (h : o + n ≤ p.size) :
    extract p o n = p.flat.extract o (o + n) := by
  apply ByteArray.ext
  simp only [extract, Paged.flat, ByteArray.data_extract]
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp at h1
    simp [Array.getElem_extract]

theorem getElem!_eq (b : ByteArray) (i : Nat) : b[i]! = b.get! i := by
  obtain ⟨a⟩ := b
  by_cases h : i < a.size
  · rw [getElem!_pos (ByteArray.mk a) i h, ByteArray.get!, getElem!_pos a i h]; rfl
  · rw [getElem!_neg (ByteArray.mk a) i h, ByteArray.get!, getElem!_neg a i h]

theorem allInit_eq (s : Paged) (o n : Nat) : allInit s o n = Concrete.allInit s.flat o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [allInit, Concrete.allInit, ih, ← Paged.flat_get, getElem!_eq]

/-- A load is `Concrete.bytes.load`'s answer on the flat data and states. -/
theorem load_eq (d s : Paged) (o n : Nat) (hd : o + n ≤ d.size) (hs : o + n ≤ s.size) :
    load d s o n = let x := d.flat.extract o (o + n)
      if Concrete.allInit s.flat o n then x else x ++ s.flat.extract o (o + n) := by
  simp only [load, extract_eq d o n hd, extract_eq s o n hs, allInit_eq]

/-- Materializing pages changes no byte. -/
theorem get_touch (p : Paged) (o n j : Nat) : (touch p o n).get j = p.get j := by
  unfold touch
  generalize (Paged.segs p.page o (min (o + n) p.size)).map (·.1) = ks
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih, Paged.get_touch]


/-! ## The paged shadow against the flat one

A sparse buffer's shadow (`shadow`) reads, scans and takes the monitor's updates as the flat
`MemSh` of the same states (64-byte rounded, the bytes past the end without bits). -/

private def flatSh (m : Shadow.MemSh) : Shadow.MemSh :=
  match m.pg with
  | some p => { m with pg := none, st := p.flat ++ bytesOf ((m.size + 63) / 64 * 64 - m.size) 0 }
  | none => m

private def agree (a b : Shadow.MemSh) : Bool :=
  (List.range a.size).all (fun i => a.byte i == b.byte i) && a.bads.size == b.bads.size &&
  [(0, 1), (3, 70), (60, 130), (0, a.size), (a.size - 5, a.size + 3), (a.size, a.size + 40),
    (100, 100)].all fun (lo, hi) => a.scan lo hi 0xFF00 == b.scan lo hi 0xFF00

private def testSpec : Spec where
  size := 300
  page := 64
  seed := "1:2:"
  typeName := "float"
  gen := #[(0, 300)]
  windows := #[(10, bytesOf 50 7, 1), (200, bytesOf 30 0, 2)]
  ext := some (5, 280)

#guard
  let p := shadow testSpec 100
  let bad : Shadow.Sh := { bad := some { kind := .undef, line := 3 } }
  let ops : List (Shadow.MemSh → Shadow.MemSh) := [(·.store 40 8 bad), (·.setBits 3 70 Shadow.fApx true),
    (·.taint 50 100), (·.setBits 0 300 Shadow.fInit false), (·.withExtent 20 250), (·.taintAll),
    (·.store 296 4 {})]
  (ops.foldl (fun (ok, a, b) f => (ok && agree (f a) (f b), f a, f b)) (agree p (flatSh p), p, flatSh p)).1

end AIRLean.Sem.Sparse
