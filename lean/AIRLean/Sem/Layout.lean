import AIRLean.IR.Syntax
import AIRLean.Sem.Value

/-!
# Type layout and GEP offsets

Sizes, alignments and field offsets of `AIRLean.IR.Ty` under AIR's datalayout, and the byte
offset a `getelementptr` adds. This mirrors `tests/sem_ref/layout.py` (`Layout.info`,
`Layout.field_offsets`) and `Machine.gep_terms` exactly; `tests/lean/test_lean_mem.py` compares them
through `lake exe airlean-test memcheck` on every type of the test kernels and regression fixtures and on
random types.

The rules (LLVM 14 `DataLayout`, as `layout.py` implements them):
* `iN`: store size `⌈N/8⌉` bytes; ABI alignment from the datalayout's `iB:A` entries, the entry
  of width `N`, else the smallest listed width above `N`, else the largest listed one;
* `half`, `bfloat`, `float`, `double`: size = alignment = `bits / 8` (`f` entries are ignored);
* pointers and function types: 8 bytes, aligned to 8;
* `<n x T>`: `n` times `T`'s store size (`<n x i1>` is `⌈n/8⌉` bytes); alignment from the
  datalayout's `vB:A` entry for the vector's bit size, else its size rounded up to a power of
  two; the element stride is `T`'s store size;
* `[n x T]`: `n` times `T`'s allocation size, aligned as `T`;
* structs: each field at the next multiple of its alignment (1 in a packed struct), the size
  rounded up to the largest alignment;
* the allocation size is the store size rounded up to the alignment.

Layout is computed once per type (the evaluator caches it), so it uses `Nat`. A named type is
resolved through `Layout.types`; recursion is bounded by `fuel` so that a cyclic named type is
`Fault.unsupported`, not a loop.
-/

namespace AIRLean.Sem
open AIRLean.IR

/-- Store size, ABI alignment and allocation size of a type, in bytes. -/
structure Info where
  size : Nat
  align : Nat
  alloc : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The datalayout's alignment tables (bit width ↦ ABI alignment in bytes) and the module's
named types. The defaults are AIR's own lists (`Layout.__init__` in `layout.py`). -/
structure Layout where
  intAlign : List (Nat × Nat) := [(1, 1), (8, 1), (16, 2), (32, 4), (64, 8)]
  vecAlign : List (Nat × Nat) :=
    [(16, 2), (24, 4), (32, 4), (48, 8), (64, 8), (96, 16), (128, 16), (192, 32), (256, 32),
     (512, 64), (1024, 128)]
  types : List (String × Ty) := []
  deriving Inhabited

/-- Replace (or add) the entry of width `bits`. -/
def setAlign (tbl : List (Nat × Nat)) (bits abi : Nat) : List (Nat × Nat) :=
  (bits, abi) :: tbl.filter (·.1 != bits)

/-- The layout of a module with datalayout string `dl`: every `iB:A...` and `vB:A...` part sets
the ABI alignment of width `B` to `max 1 (A / 8)` bytes; other parts and unparsable ones are ignored. -/
def Layout.parse (dl : String) (types : List (String × Ty) := []) : Layout :=
  (dl.splitOn "-").foldl (init := { types }) fun L part =>
    match part.toList with
    | c :: rest =>
      if (c == 'i' || c == 'v') && rest.contains ':' then
        match (String.ofList rest).splitOn ":" with
        | b :: a :: _ =>
          match b.toNat?, a.toNat? with
          | some b, some a =>
            if c == 'i' then { L with intAlign := setAlign L.intAlign b (max 1 (a / 8)) }
            else { L with vecAlign := setAlign L.vecAlign b (max 1 (a / 8)) }
          | _, _ => L
        | _ => L
      else L
    | [] => L

def Layout.ofModule (m : Module) : Layout := Layout.parse m.datalayout m.types

/-- Integer alignment: the entry of width `bits`, else the smallest wider one, else the widest. -/
def alignFor (tbl : List (Nat × Nat)) (bits : Nat) : Nat :=
  match tbl.filter (·.1 ≥ bits) with
  | e :: es => (es.foldl (fun m x => if x.1 < m.1 then x else m) e).2
  | [] =>
    match tbl with
    | e :: es => (es.foldl (fun m x => if x.1 > m.1 then x else m) e).2
    | [] => 1

/-- `o` rounded up to a multiple of `a`. -/
def roundUp (o a : Nat) : Nat := (o + a - 1) / a * a

/-- `1 << (n - 1).bit_length()` in Python: the least power of two `≥ n` (2 for `n = 0`). -/
def pow2Ceil (n : Nat) : Nat := if n = 0 then 2 else n.nextPowerOfTwo

/-- A field's alignment inside a struct (at least 1, so `roundUp` is well defined). -/
def fieldAlign (packed : Bool) (f : Info) : Nat := if packed then 1 else max 1 f.align

/-- Offsets of the fields from `o` on, the end of the last field and the largest alignment. -/
def structGo (packed : Bool) : Nat → Nat → List Info → List Nat × Nat × Nat
  | o, m, [] => ([], o, m)
  | o, m, f :: fs =>
    let o' := roundUp o (fieldAlign packed f)
    let r := structGo packed (o' + f.alloc) (max m (fieldAlign packed f)) fs
    (o' :: r.1, r.2.1, r.2.2)

/-- The layout of a struct with fields of layouts `fs`, and its field offsets. -/
def structLayout (packed : Bool) (fs : List Info) : Info × List Nat :=
  let r := structGo packed 0 1 fs
  let size := roundUp r.2.1 r.2.2
  (⟨size, r.2.2, size⟩, r.1)

def Layout.resolve (L : Layout) : Ty → Ty
  | .named n => (L.types.lookup n).getD (.named n)
  | t => t

/-- Nesting bound for layout recursion (AIR types nest a few levels deep). -/
def layoutFuel : Nat := 256

def Layout.infoF (L : Layout) : Nat → Ty → R Info
  | 0, _ => .error (.unsupported "layout: type nesting too deep")
  | fuel + 1, t =>
    match t with
    | .int b =>
      let n := (b + 7) / 8
      let a := alignFor L.intAlign b
      pure ⟨n, a, roundUp n a⟩
    | .float k => let n := k.bits / 8; pure ⟨n, n, n⟩
    | .ptr .. | .func .. => pure ⟨8, 8, 8⟩
    | .vec n e => do
      let sz ← match L.resolve e with
        | .int 1 => pure ((n + 7) / 8, n)
        | e' => do let es := (← L.infoF fuel e').size; pure (es * n, es * n * 8)
      let a := (L.vecAlign.lookup sz.2).getD (pow2Ceil sz.1)
      pure ⟨sz.1, a, roundUp sz.1 a⟩
    | .arr n e => do
      let i ← L.infoF fuel e
      pure ⟨i.alloc * n, i.align, i.alloc * n⟩
    | .struct fs packed => do
      let is ← fs.mapM (L.infoF fuel)
      pure (structLayout packed is).1
    | .named nm =>
      match L.types.lookup nm with
      | some t' => L.infoF fuel t'
      | none => .error (.unsupported s!"layout of unknown type %{nm}")
    | .void => pure ⟨0, 1, 0⟩
    | .label | .metadata => .error (.unsupported "layout of label or metadata")

def Layout.info (L : Layout) (t : Ty) : R Info := L.infoF layoutFuel t

/-- Field offsets of a struct type. -/
def Layout.fieldOffsets (L : Layout) (fs : List Ty) (packed : Bool) : R (List Nat) := do
  let is ← fs.mapM L.info
  pure (structLayout packed is).2

/-- The element stride of an array (`T`'s allocation size) or vector (`T`'s store size):
element `i` is at `i * stride` (`Layout.field_offsets` in `layout.py`). -/
def Layout.stride (L : Layout) : Ty → R Nat
  | .arr _ e => return (← L.info e).alloc
  | .vec _ e =>
    match L.resolve e with
    | .int 1 => .error (.unsupported "stride of bit-packed <n x i1> vector")
    | _ => return (← L.info e).size
  | t => .error (.unsupported s!"stride of a non-sequential type {repr t}")

/-- The signed value of an index of width `w` (`w ≤ 64`; bits above `w` are ignored). -/
def sextIdx (w : Nat) (b : UInt64) : Int :=
  let x := (b &&& mask w).toNat
  if w ≠ 0 ∧ x ≥ 2 ^ (w - 1) then (x : Int) - 2 ^ w else x

/-- The byte offset of the indices after the first of a GEP into type `t`: a struct index
selects a field (its value read unsigned), an array or vector index is sign-extended and scaled
by the element stride. -/
def Layout.gepRest (L : Layout) : Nat → Ty → List (Nat × UInt64) → R Int
  | _, _, [] => pure 0
  | 0, _, _ => .error (.unsupported "GEP: type nesting too deep")
  | fuel + 1, t, (w, b) :: rest =>
    match L.resolve t with
    | .struct fs packed => do
      let k := (b &&& mask w).toNat
      match fs[k]? with
      | some f => do
        let offs ← L.fieldOffsets fs packed
        let o := offs.getD k 0
        return o + (← L.gepRest fuel f rest)
      | none => .error (.unsupported s!"GEP: struct index {k} out of range")
    | .arr _ e => do
      let s := (← L.info e).alloc
      return sextIdx w b * s + (← L.gepRest fuel e rest)
    | .vec _ e =>
      match L.resolve e with
      | .int 1 => .error (.unsupported "GEP into bit-packed <n x i1> vector")
      | _ => do
        let s := (← L.info e).size
        return sextIdx w b * s + (← L.gepRest fuel e rest)
    | t' => .error (.unsupported s!"GEP into non-aggregate {repr t'}")

/-- The byte offset `getelementptr srcTy, base, idx...` adds to `base`. Indices are
`(width, bits)` integers; the first one steps over whole `srcTy` objects (its allocation size).
Offsets are exact integers: leaving an allocation is not a fault here (an `inbounds` violation
is the monitor's GEP shadow, `Monitor.inside`; faults are raised on access). Vector GEPs are not
modelled. -/
def Layout.gepOffset (L : Layout) (srcTy : Ty) : List (Nat × UInt64) → R Int
  | [] => pure 0
  | (w, b) :: rest => do
    let s := (← L.info srcTy).alloc
    return sextIdx w b * s + (← L.gepRest layoutFuel srcTy rest)

/-! ## Layout facts

For every struct layout, each field ends within the struct, and in a non-packed struct each
field's offset is a multiple of its alignment (at least 1). -/

theorem roundUp_ge (o a : Nat) (ha : 1 ≤ a) : o ≤ roundUp o a := by
  unfold roundUp
  have h := Nat.lt_mul_div_succ (o + a - 1) (show 0 < a by omega)
  rw [Nat.mul_comm] at h
  have : (o + a - 1) / a * a + a = ((o + a - 1) / a + 1) * a := by rw [Nat.succ_mul]
  omega

theorem dvd_roundUp (o a : Nat) : a ∣ roundUp o a := Nat.dvd_mul_left a _

theorem fieldAlign_pos (packed : Bool) (f : Info) : 1 ≤ fieldAlign packed f := by
  unfold fieldAlign; split <;> omega

/-- Every field starts at or after `o`, ends at or before the end, and (not packed) its offset
is a multiple of its alignment; the end is at least `o`, the maximal alignment at least `m`. -/
theorem structGo_spec (packed : Bool) :
    ∀ (fs : List Info) (o m : Nat),
      o ≤ (structGo packed o m fs).2.1 ∧ m ≤ (structGo packed o m fs).2.2 ∧
      (structGo packed o m fs).1.length = fs.length ∧
      ∀ i (hi : i < fs.length),
        ∃ off, (structGo packed o m fs).1[i]? = some off ∧
          off + fs[i].alloc ≤ (structGo packed o m fs).2.1 ∧
          fieldAlign packed fs[i] ≤ (structGo packed o m fs).2.2 ∧
          fieldAlign packed fs[i] ∣ off
  | [], o, m => by simp [structGo]
  | f :: fs, o, m => by
    have ih := structGo_spec packed fs (roundUp o (fieldAlign packed f) + f.alloc)
      (max m (fieldAlign packed f))
    have hr := roundUp_ge o _ (fieldAlign_pos packed f)
    simp only [structGo, List.length_cons]
    refine ⟨by omega, by omega, by simp [ih.2.2.1], ?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨_, rfl, by simp; omega, by simp; omega, dvd_roundUp _ _⟩
    | succ j =>
      obtain ⟨off, h1, h2, h3, h4⟩ := ih.2.2.2 j (by simpa using hi)
      exact ⟨off, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

/-- Field `i` of a struct fits: its offset plus its allocation size is at most the struct's
size. -/
theorem struct_field_fits (packed : Bool) (fs : List Info) (i : Nat) (hi : i < fs.length) :
    ∃ off, (structLayout packed fs).2[i]? = some off ∧
      off + fs[i].alloc ≤ (structLayout packed fs).1.size := by
  obtain ⟨off, h1, h2, _, _⟩ := (structGo_spec packed fs 0 1).2.2.2 i hi
  have hm := (structGo_spec packed fs 0 1).2.1
  refine ⟨off, h1, ?_⟩
  have := roundUp_ge (structGo packed 0 1 fs).2.1 _ (by omega)
  simp only [structLayout]; omega

/-- In a non-packed struct every field offset is a multiple of the field's alignment, which is
at most the struct's alignment. -/
theorem struct_field_aligned (fs : List Info) (i : Nat) (hi : i < fs.length) :
    ∃ off, (structLayout false fs).2[i]? = some off ∧ max 1 fs[i].align ∣ off ∧
      max 1 fs[i].align ≤ (structLayout false fs).1.align := by
  obtain ⟨off, h1, _, h3, h4⟩ := (structGo_spec false fs 0 1).2.2.2 i hi
  exact ⟨off, h1, by simpa [fieldAlign] using h4, by simpa [fieldAlign, structLayout] using h3⟩

/-- The struct's size is a multiple of its alignment (so arrays of it keep every field
aligned). -/
theorem struct_size_aligned (packed : Bool) (fs : List Info) :
    (structLayout packed fs).1.align ∣ (structLayout packed fs).1.size := by
  simp only [structLayout]; exact dvd_roundUp _ _

end AIRLean.Sem
