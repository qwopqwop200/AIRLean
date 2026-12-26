import AIRLean.Sem.GroupEval
import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat
import AIRLean.Sem.Shadow
import AIRLean.Sem.MemDefs

/-!
# Metal 4 tensor operations (`tests/sem_ref/tensorops.py`)

The interpreter's model of tensor descriptors and MetalPerformancePrimitives `matmul2d` and
`convolution2d` for the finder (`Sem.Finder`): what each call reads and writes, the values `run`
computes, the shadows they get, and where the interpreter stops the launch (`Err.stop`, its
`tensor operation: ...` text). Memory goes through a `Port`, which the finder implements with
its own checks of thread and shared memory; whatever the model here does not cover is
`Err.fallback` (the launch runs in the interpreter), never a guess.

Descriptors live in thread memory as the interpreter keeps them: `+0` i64 base address, `+8` i16
rank, `+10` i8 element type, `+11` i8 address space, `+16` i32 extents then i32 strides.
-/

namespace AIRLean.Sem.Tensor

open AIRLean.IR
open AIRLean.Sem.Shadow (Sh Lvl)

/-! ## Element types -/

inductive DT where
  | f32 | f16 | bf16 | i8 | u8 | i16 | u16 | i32 | u32
  | int2b | uint2b | int4b | uint4b | fp4e2m1 | fp8e4m3 | fp8e5m2 | ue8m0
  deriving BEq, Repr, Inhabited

/-- Bit width of one element (sub-byte formats are 2 or 4 bits). -/
def DT.bits : DT → Nat
  | .f32 | .i32 | .u32 => 32
  | .f16 | .bf16 | .i16 | .u16 => 16
  | .i8 | .u8 | .fp8e4m3 | .fp8e5m2 | .ue8m0 => 8
  | .int4b | .uint4b | .fp4e2m1 => 4
  | .int2b | .uint2b => 2

def DT.size : DT → Nat
  | .f32 | .i32 | .u32 => 4
  | .f16 | .bf16 | .i16 | .u16 => 2
  | _ => 1

def DT.ty : DT → Ty
  | .f32 => .float .float | .f16 => .float .half | .bf16 => .float .bfloat
  | .i8 | .u8 | .fp8e4m3 | .fp8e5m2 | .ue8m0 | .int4b | .uint4b | .fp4e2m1 | .int2b | .uint2b => .int 8
  | .i16 | .u16 => .int 16 | .i32 | .u32 => .int 32

def DT.fk? : DT → Option FKind
  | .f32 => some .float | .f16 => some .half | .bf16 => some .bfloat
  | _ => none

def DT.signed : DT → Bool
  | .i8 | .i16 | .i32 | .int4b | .int2b => true
  | _ => false

/-- The interpreter's names (its stop texts print them). -/
def DT.name : DT → String
  | .f32 => "f32" | .f16 => "f16" | .bf16 => "bf16" | .i8 => "i8" | .u8 => "u8"
  | .i16 => "i16" | .u16 => "u16" | .i32 => "i32" | .u32 => "u32"
  | .int2b => "int2b" | .uint2b => "uint2b" | .int4b => "int4b" | .uint4b => "uint4b"
  | .fp4e2m1 => "fp4e2m1" | .fp8e4m3 => "fp8e4m3" | .fp8e5m2 => "fp8e5m2" | .ue8m0 => "ue8m0"

/-- `TENSOR_DTYPE`: the element type code of `air.init_strided_private_tensor` (measured on Metal 4.1). -/
def ofCode : Nat → Option DT
  | 0 => some .f32 | 1 => some .f16 | 2 => some .bf16 | 3 => some .i8 | 4 => some .u8
  | 5 => some .i16 | 6 => some .u16 | 7 => some .i32 | 8 => some .u32
  | 16 => some .int2b | 17 => some .uint2b | 20 => some .int4b | 21 => some .uint4b
  | 22 => some .fp4e2m1 | 25 => some .fp8e4m3 | 26 => some .fp8e5m2 | 27 => some .ue8m0
  | _ => none

def DT.code : DT → Nat
  | .f32 => 0 | .f16 => 1 | .bf16 => 2 | .i8 => 3 | .u8 => 4
  | .i16 => 5 | .u16 => 6 | .i32 => 7 | .u32 => 8
  | .int2b => 16 | .uint2b => 17 | .int4b => 20 | .uint4b => 21
  | .fp4e2m1 => 22 | .fp8e4m3 => 25 | .fp8e5m2 => 26 | .ue8m0 => 27

/-- `MPP_DTYPE`: MetalPerformancePrimitives data type codes. -/
def ofMpp : Nat → Option DT
  | 0x10000020 => some .f32 | 0x10000010 => some .f16 | 0x90000010 => some .bf16
  | 0x10000008 => some .fp8e4m3 | 0x90000008 => some .fp8e5m2 | 0x10000004 => some .fp4e2m1
  | 0x20000008 => some .i8 | 8 => some .u8 | 0x20000010 => some .i16 | 16 => some .u16
  | 0x20000020 => some .i32 | 32 => some .u32
  | 0x50000008 => some .ue8m0 | _ => none

/-- `NAME_DTYPE`: type tokens of the function names. -/
def ofName : String → Option DT
  | "f32" => some .f32 | "f16" => some .f16 | "b16" | "bf" => some .bf16 | "i8" => some .i8
  | "ui8" => some .u8 | "i32" => some .i32
  | "fp8e4m3" => some .fp8e4m3 | "fp8e5m2" => some .fp8e5m2 | "fp4e2m1" => some .fp4e2m1
  | _ => none

def DT.isPackedFloat : DT → Bool
  | .fp8e4m3 | .fp8e5m2 | .fp4e2m1 => true
  | _ => false

/-- `EXACT_TYPES`: (left, right, destination) of `matmul2d` compared bit for bit with the GPU
(M4 Pro Apple9, both `relaxed_precision = false` and `true`). -/
def exactTypes : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.f16, .f16, .f32), (.f16, .f16, .f16), (.bf16, .bf16, .f32),
   (.bf16, .bf16, .bf16), (.f32, .f16, .f32), (.f16, .f32, .f32),
   (.f32, .bf16, .f32), (.bf16, .f32, .f32), (.f16, .bf16, .f32), (.bf16, .f16, .f32),
   (.i8, .i8, .i32), (.u8, .u8, .i32)]

/-- `exactTypesNax`: (left, right, destination) of `matmul2d` verified bit-exact on Apple11 NAX
(Apple M6): half/bfloat→f32 and half→half use NAX accumulation and are approximate. -/
def exactTypesNax : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.bf16, .bf16, .bf16), (.f32, .f16, .f32), (.f16, .f32, .f32),
   (.f32, .bf16, .f32), (.bf16, .f32, .f32), (.i8, .i8, .i32), (.u8, .u8, .i32)]

def exactTypesFor (nax : Bool) : List (DT × DT × DT) :=
  if nax then exactTypesNax else exactTypes

/-! ## Cooperative tensor layout (`layout`) -/

def SIMD : Nat := 32

def frag (lane : Nat) : Nat × Nat :=
  let q := lane >>> 2
  ((q &&& 4) + (lane >>> 1) % 4, (q &&& 2) * 2 + (lane &&& 1) * 2)

/-- `GRIDS`: (rows, cols, SIMD-groups) → (grid rows, grid cols), MEASURED. -/
def grids : List ((Nat × Nat × Nat) × (Nat × Nat)) :=
  [((16, 64, 2), (1, 2)), ((32, 64, 2), (1, 2)), ((16, 128, 2), (1, 2)), ((32, 128, 2), (1, 2)),
   ((64, 64, 2), (2, 1)), ((16, 32, 2), (1, 2)), ((32, 16, 2), (2, 1)), ((64, 32, 2), (2, 1)),
   ((64, 16, 2), (2, 1)), ((32, 32, 2), (2, 1)), ((128, 128, 2), (2, 1)),
   ((64, 64, 4), (2, 2)), ((64, 32, 4), (2, 2)), ((64, 16, 4), (4, 1)), ((32, 32, 4), (2, 2)),
   ((16, 64, 4), (1, 4)), ((32, 64, 4), (2, 2)), ((64, 128, 4), (2, 2)), ((128, 128, 4), (2, 2)),
   ((16, 256, 4), (1, 4)), ((256, 16, 4), (4, 1)),
   ((64, 256, 8), (2, 4)), ((64, 128, 8), (2, 4)), ((128, 64, 8), (4, 2)), ((128, 128, 8), (4, 2)),
   ((32, 256, 8), (1, 8)), ((128, 32, 8), (2, 4))]

/-- `_guess_grid`: split the larger side first. -/
def guessGrid (R C nsg : Nat) : Nat × Nat := Id.run do
  let mut (gr, gc, step) := (1, 1, 0)
  for _ in [0:64] do
    if gr * gc ≥ nsg then break
    let (a, b) := (R / gr, C / gc)
    if a > b || (a == b && step % 2 == 0) then gr := gr * 2 else gc := gc * 2
    step := step + 1
  return (gr, gc)

/-- `a, a + s, ...` below `b` (Python `range(a, b, s)`, `s > 0`). -/
def stepRange (a b s : Nat) : List Nat :=
  if s == 0 || a ≥ b then [] else (List.range ((b - a + s - 1) / s)).map (a + s * ·)

def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `layout`: (row, col) of each element of thread `t` (index in the execution scope) of a
cooperative `R × C` operand over `nsg` SIMD-groups, and whether the layout is MEASURED. -/
def layout (R C nsg t : Nat) : Option (Array (Nat × Nat) × Bool) :=
  let g := if nsg == 1 then some (1, 1) else grids.lookup (R, C, nsg)
  let (gr, gc) := g.getD (guessGrid R C nsg)
  if gr == 0 || gc == 0 || R % (8 * gr) != 0 || C % (8 * gc) != 0 || gr * gc != nsg then none
  else
    let s := t / SIMD
    let (sr, sc) := (s / gc, s % gc)
    let (fr, fc) := frag (t % SIMD)
    let out := (stepRange sr (R / 8) gr).foldl (fun acc br =>
      (stepRange sc (C / 8) gc).foldl (fun acc bc =>
        acc.push (br * 8 + fr, bc * 8 + fc) |>.push (br * 8 + fr, bc * 8 + fc + 1)) acc) #[]
    some (out, g.isSome)

/-- NAX (Apple10+) 16×16 tile base fragment offset `(fr, fc)` for `lane ∈ [0, 32)`.
Each 16×16 block contributes 8 elements per lane: `dr ∈ {0, 8}` and `dc ∈ {0, 1, 2, 3}`,
covering `fr + dr ∈ [0, 16)` and `fc + dc ∈ [0, 16)`. MEASURED on Apple M5 Pro (Apple10, 26C91). -/
def fragNax (lane : Nat) : Nat × Nat :=
  let q := lane >>> 2
  ((q &&& 4) + (lane >>> 1) % 4, (q &&& 2) * 4 + (lane &&& 1) * 4)

/-- `GRIDS_NAX`: (rows, cols, SIMD-groups) → (grid rows, grid cols) on Apple10 NAX 16×16 tiles,
MEASURED on Apple M5 Pro (Apple10, macOS 27.3 26C91) across all 27 cooperative tensor cases. -/
def gridsNax : List ((Nat × Nat × Nat) × (Nat × Nat)) :=
  [((16, 32, 2), (1, 2)), ((32, 16, 2), (2, 1)), ((32, 32, 2), (2, 1)),
   ((32, 64, 2), (1, 2)), ((64, 32, 2), (2, 1)), ((64, 64, 2), (2, 1)),
   ((16, 64, 4), (1, 4)), ((64, 16, 4), (4, 1)), ((32, 32, 4), (2, 2)),
   ((32, 64, 4), (2, 2)), ((64, 32, 4), (2, 2)), ((64, 64, 4), (2, 2)),
   ((32, 64, 8), (2, 4)), ((64, 32, 8), (2, 4)), ((64, 64, 8), (2, 4)),
   ((64, 128, 8), (2, 4)), ((128, 64, 8), (4, 2))]

/-- NAX 16×16 cooperative tensor layout: returns per-slot `Option (row, col)` (`none` for invalid
slots on idle SIMD groups, e.g. `64×32` over `8` SIMD groups where `(gr, gc) = (2, 4)` leaves
SIMD groups 2, 3, 6, 7 with `capacity = 16` invalid slots) and whether the grid is MEASURED. -/
def layoutNax (R C nsg t : Nat) : Option (Array (Option (Nat × Nat)) × Bool) :=
  if R == 0 || C == 0 || R % 16 != 0 || C % 16 != 0 || nsg == 0 then none
  else
    let g := if nsg == 1 then some (1, 1) else gridsNax.lookup (R, C, nsg)
    let (gr, gc) := g.getD (guessGrid (R / 16) (C / 16) nsg)
    if gr == 0 || gc == 0 || gr * gc != nsg then none
    else
      let (rb, cb) := (R / 16, C / 16)
      let cap := cdiv rb gr * cdiv cb gc * 8
      let s := t / SIMD
      let (sr, sc) := (s / gc, s % gc)
      let (fr, fc) := fragNax (t % SIMD)
      let valid := (stepRange sr rb gr).foldl (fun acc br =>
        (stepRange sc cb gc).foldl (fun acc bc =>
          #[0, 8].foldl (fun acc dr =>
            #[0, 1, 2, 3].foldl (fun acc dc =>
              acc.push (some (br * 16 + fr + dr, bc * 16 + fc + dc))) acc) acc) acc) #[]
      let out :=
        if valid.size < cap then valid ++ Array.replicate (cap - valid.size) none
        else valid
      some (out, g.isSome)

/-- Cooperative tensor tiling mode selected by hardware (`nax`) and operand element types `(lt, rt, dt)`.
On non-NAX GPUs (Apple7–Apple9), every dtype uses Apple9's 8×8 `simdgroup_matrix` tiling (`tile8`).
On NAX GPUs (Apple10+), all 13 `matmul2d` destination dtype triples are MEASURED on Apple M5 Pro
(`Apple10`, `26C91`):
- 8×8 `simdgroup_matrix` (`tile8`) when either input is `f32` (`f32×f32→f32`, `f32×f16→f32`,
  `f16×f32→f32`, `f32×bf16→f32`, `bf16×f32→f32`);
- 16×16 NAX (`tile16Nax`) for low-precision inputs (`f16×f16→{f32,f16}`, `bf16×bf16→{f32,bf16}`,
  `f16×bf16→f32`, `bf16×f16→f32`, `i8×i8→i32`, `u8×u8→i32`);
- unmeasured dtype triples (e.g. packed FP8/FP4) or cooperative inputs (`op < 2`) stay
  `unmeasuredNax` (fail-closed `exact = false`). -/
inductive LayoutMode where
  | tile8
  | tile16Nax
  | unmeasuredNax
  deriving BEq, Repr, Inhabited

def naxLayoutMode (nax : Bool) (op : Nat) (lt rt dt : DT) (verified : Bool := true) : LayoutMode :=
  if !nax then .tile8
  else if !verified then .unmeasuredNax
  else if op > 2 then .unmeasuredNax
  else match (lt, rt, dt) with
    | (.f16, .f16, .f32) | (.f16, .f16, .f16)
    | (.bf16, .bf16, .f32) | (.bf16, .bf16, .bf16)
    | (.f16, .bf16, .f32) | (.bf16, .f16, .f32)
    | (.i8, .i8, .i32) | (.u8, .u8, .i32) => .tile16Nax
    | (.fp8e4m3, .fp8e4m3, .f32) | (.fp8e5m2, .fp8e5m2, .f32) | (.fp4e2m1, .fp4e2m1, .f32) =>
      if op == 2 then .tile16Nax else .unmeasuredNax
    | (.f32, .f32, .f32) | (.f32, .f16, .f32) | (.f16, .f32, .f32)
    | (.f32, .bf16, .f32) | (.bf16, .f32, .f32) => .tile8
    | _ => .unmeasuredNax

/-- Layout mode for `cooperative_tensor_num_elements`, which carries `(op, lt, rt)` without `dt`. -/
def naxNumElemMode (nax : Bool) (op : Nat) (lt rt : DT) (verified : Bool := true) : LayoutMode :=
  if !nax then .tile8
  else if !verified then .unmeasuredNax
  else if op > 2 then .unmeasuredNax
  else match (lt, rt) with
    | (.f16, .f16) | (.bf16, .bf16) | (.f16, .bf16) | (.bf16, .f16)
    | (.i8, .i8) | (.u8, .u8) => .tile16Nax
    | (.fp8e4m3, .fp8e4m3) | (.fp8e5m2, .fp8e5m2) | (.fp4e2m1, .fp4e2m1) =>
      if op == 2 then .tile16Nax else .unmeasuredNax
    | (.f32, .f32) | (.f32, .f16) | (.f16, .f32)
    | (.f32, .bf16) | (.bf16, .f32) => .tile8
    | _ => .unmeasuredNax

/-- All 9 `convolution2d` cooperative destination dtype triples MEASURED on Apple M5 Pro (`26C91`):
`f32×f32→f32` uses 8×8 (`tile8`); all 8 low-precision float/int8 triples use 16×16 NAX (`tile16Nax`). -/
def convNaxLayoutMode (nax : Bool) (ta tw td : DT) (verified : Bool := true) : LayoutMode :=
  if !nax then .tile8
  else if !verified then .unmeasuredNax
  else match (ta, tw, td) with
    | (.f16, .f16, .f32) | (.f16, .f16, .f16)
    | (.bf16, .bf16, .f32) | (.bf16, .bf16, .bf16)
    | (.i8, .i8, .i32) | (.u8, .i8, .i32)
    | (.u8, .u8, .i32) | (.i8, .u8, .i32) => .tile16Nax
    | (.f32, .f32, .f32) => .tile8
    | _ => .unmeasuredNax

/-- Dispatch cooperative tensor layout according to `LayoutMode`. -/
def layoutFor (mode : LayoutMode) (R C nsg t : Nat) : Option (Array (Option (Nat × Nat)) × Bool) :=
  match mode with
  | .tile8 => (layout R C nsg t).map fun (l, ex) => (l.map some, ex)
  | .tile16Nax => layoutNax R C nsg t
  | .unmeasuredNax => (layout R C nsg t).map fun (l, _) => (l.map some, false)

/-- `_index`: the tensor index (innermost first) of logical (row, col). -/
def index (rc : Nat × Nat) (trans : Bool) : Array Int :=
  if trans then #[rc.1, rc.2] else #[rc.2, rc.1]

/-! ## Outcomes and memory -/

inductive Err where
  /-- Not modelled here: the launch runs in the interpreter. -/
  | fallback (why : String)
  /-- The interpreter stops the launch (`_stop`): `tensor operation: ` + this. -/
  | stop (what : String)
  deriving Inhabited

/-- The executor: the state `σ` of the port, kept when it stops (the findings made before an
interpreter stop are the interpreter's too). -/
abbrev TM (σ α : Type) := EStateM Err σ α

def fb {m : Type → Type} [MonadExceptOf Err m] {α : Type} (why : String) : m α :=
  throw (.fallback why)

def stp {m : Type → Type} [MonadExceptOf Err m] {α : Type} (what : String) : m α :=
  throw (.stop what)

/-- The memory of the threads (`_ld`, `_st`: `load_slow` and `store_slow` with alignment 1):
state `σ`, the thread whose memory or turn it is, the line, the address and its shadow, the type
(a store: the value and its shadow). A load out of bounds answers zero with a generated shadow;
a store out of bounds is dropped (the port reports both). -/
structure Port (σ : Type) where
  ld : Nat → Nat → Val → Sh → Ty → TM σ (Val × Sh)
  st : Nat → Nat → Val → Sh → Ty → Val → Sh → TM σ Unit
  /-- `_conv_edge`'s SUSPECT `oob-write` of thread `j` at the line: what writes outside its
  destination. -/
  edge : Nat → Nat → String → TM σ Unit
  /-- True on Neural Accelerator GPUs (Apple10+/Apple11 M6): cooperative tensor tiles differ from
  Apple9's 8×8 `simdgroup_matrix` layout and half/bfloat `matmul2d`/`convolution2d` accumulation is
  not bit-exact, so coordinates and low-precision products stay approximate unless the running
  hardware profile has verified NAX layout tables. -/
  nax : Bool := false
  /-- True only when the running NAX GPU has a verified `matmul2d`/`cooperative_tensor` NAX
  layout profile (fail-closed `false` on unverified NAX GPUs such as Apple M6 before full dump). -/
  naxCoopVerified : Bool := false
  /-- True only when the running NAX GPU has a verified `convolution2d` NAX layout profile
  (fail-closed `false` on unverified NAX GPUs such as Apple M6 before full dump). -/
  naxConvVerified : Bool := false

/-- Free-monad program over the three `Port` primitives (`ld`, `st`, `edge`). Executing via
`TProg.exec P` runs tail-recursively on `EStateM Err σ` while supporting structural induction over
all port calls (`TProg.exec_preserves`). -/
inductive TProg (α : Type) where
  | pure (a : α)
  | throw (e : Err)
  | ld (j line : Nat) (p : Val) (sp : Sh) (ty : Ty) (k : Val × Sh → TProg α)
  | st (j line : Nat) (p : Val) (sp : Sh) (ty : Ty) (v : Val) (sv : Sh) (k : Unit → TProg α)
  | edge (j line : Nat) (what : String) (k : Unit → TProg α)

def TProg.bind {α β : Type} : TProg α → (α → TProg β) → TProg β
  | .pure a, f => f a
  | .throw e, _ => .throw e
  | .ld j l p sp ty k, f => .ld j l p sp ty fun r => (k r).bind f
  | .st j l p sp ty v sv k, f => .st j l p sp ty v sv fun r => (k r).bind f
  | .edge j l w k, f => .edge j l w fun r => (k r).bind f

instance : Monad TProg where
  pure := TProg.pure
  bind := TProg.bind

instance : MonadExceptOf Err TProg where
  throw := TProg.throw
  tryCatch m h := match m with
    | .throw e => h e
    | other => other

/-- Tail-recursive execution of a `TProg` on any `Port σ`. -/
def TProg.exec {σ α : Type} (P : Port σ) : TProg α → TM σ α
  | .pure a, s => .ok a s
  | .throw e, s => .error e s
  | .ld j l p sp ty k, s =>
    match P.ld j l p sp ty s with
    | .ok r s' => TProg.exec P (k r) s'
    | .error e s' => .error e s'
  | .st j l p sp ty v sv k, s =>
    match P.st j l p sp ty v sv s with
    | .ok r s' => TProg.exec P (k r) s'
    | .error e s' => .error e s'
  | .edge j l w k, s =>
    match P.edge j l w s with
    | .ok r s' => TProg.exec P (k r) s'
    | .error e s' => .error e s'

/-- State-invariant and preorder-monotonicity outcome of an `EStateM` execution. -/
def ResPres {σ α : Type} (I : σ → Prop) (R : σ → σ → Prop) (s : σ) :
    EStateM.Result Err σ α → Prop
  | .ok _ s' | .error _ s' => I s' ∧ R s s'

/-- Universal state-invariant and preorder-monotonicity preservation for `TProg.exec`: if every
`Port` primitive preserves invariant `I` and advances state along a reflexive, transitive relation
`R`, then executing any `TProg` through `P` preserves `I` and `R` (on both `.ok` and `.error`). -/
theorem TProg.exec_preserves {σ α : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s)) :
    ∀ (prog : TProg α) (s : σ), I s → ResPres I R s ((prog.exec P).run s)
  | .pure _, s, hs => ⟨hs, hrefl s hs⟩
  | .throw _, s, hs => ⟨hs, hrefl s hs⟩
  | .ld j l p sp ty k, s, hs => by
    simp only [TProg.exec, EStateM.run]
    have h1 := hld j l p sp ty s hs
    simp only [EStateM.run] at h1
    cases hres : P.ld j l p sp ty s with
    | error e s' => rw [hres] at h1; exact h1
    | ok r s' =>
      rw [hres] at h1
      have h2 := exec_preserves I R hrefl htrans P hld hst hedge (k r) s' h1.1
      simp only [EStateM.run] at h2
      dsimp only
      cases hk : TProg.exec P (k r) s' with
      | ok a s'' => rw [hk] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩
      | error e s'' => rw [hk] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩
  | .st j l p sp ty v sv k, s, hs => by
    simp only [TProg.exec, EStateM.run]
    have h1 := hst j l p sp ty v sv s hs
    simp only [EStateM.run] at h1
    cases hres : P.st j l p sp ty v sv s with
    | error e s' => rw [hres] at h1; exact h1
    | ok r s' =>
      rw [hres] at h1
      have h2 := exec_preserves I R hrefl htrans P hld hst hedge (k r) s' h1.1
      simp only [EStateM.run] at h2
      dsimp only
      cases hk : TProg.exec P (k r) s' with
      | ok a s'' => rw [hk] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩
      | error e s'' => rw [hk] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩
  | .edge j l w k, s, hs => by
    simp only [TProg.exec, EStateM.run]
    have h1 := hedge j l w s hs
    simp only [EStateM.run] at h1
    cases hres : P.edge j l w s with
    | error e s' => rw [hres] at h1; exact h1
    | ok r s' =>
      rw [hres] at h1
      have h2 := exec_preserves I R hrefl htrans P hld hst hedge (k r) s' h1.1
      simp only [EStateM.run] at h2
      dsimp only
      cases hk : TProg.exec P (k r) s' with
      | ok a s'' => rw [hk] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩
      | error e s'' => rw [hk] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩

private structure PPort where
  ld : Nat → Nat → Val → Sh → Ty → TProg (Val × Sh)
  st : Nat → Nat → Val → Sh → Ty → Val → Sh → TProg Unit
  edge : Nat → Nat → String → TProg Unit

private def progPort : PPort where
  ld j l p sp ty := .ld j l p sp ty .pure
  st j l p sp ty v sv := .st j l p sp ty v sv .pure
  edge j l w := .edge j l w .pure

section

/-- Python `comb` of scalar shadows without poison-like values (the finder's ports refuse
those). -/
@[inline] def comb (a b : Sh) : Sh := a.join b

@[inline] def isSet (s : Sh) : Bool := !s.isExact || s.bad.isSome

def bitsOf : Val → TProg UInt64
  | .int _ b => pure b
  | _ => fb "a tensor operand that is no integer"

def natOf (v : Val) : TProg Nat := (·.toNat) <$> bitsOf v

def sext (w : Nat) (b : UInt64) : Int :=
  let x := b.toNat % 2 ^ w
  if x ≥ 2 ^ (w - 1) then (x : Int) - 2 ^ w else x

def i32Of (v : Val) : TProg Int := sext 32 <$> bitsOf v

/-- The interpreter's integer address of a pointer (`Ptr.toAddr?`), 0 for null. -/
def addrOf : Val → TProg Int
  | .ptr _ p => match Ptr.toAddr? p with
    | some a => pure a.toNat
    | none => fb "a tensor pointer without an address"
  | .int _ b => pure b.toNat
  | _ => fb "a tensor pointer operand"

/-- Python's `str` of a list of integers. -/
def pyList (xs : Array Int) : String := "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

/-- Parse an index integer width token (`i8`, `i16`, `i32`, `i64`) into bit width. -/
def idxBitsOf : String → Option Nat
  | "i8" => some 8 | "i16" => some 16 | "i32" => some 32 | "i64" => some 64
  | _ => none

/-- Parse a signedness token (`s` or `u`). -/
def signedOf : String → Option Bool
  | "s" => some true | "u" => some false
  | _ => none

/-- Parse a Metal AIR tensor address-space token (`global`=1, `constant`=2, `local`=3, `private`=0). -/
def spaceOf : String → Option Nat
  | "global" => some 1 | "constant" => some 2 | "local" => some 3 | "private" => some 0
  | _ => none

/-- Decode a `w`-bit integer payload as signed (`signed = true`) or unsigned (`signed = false`). -/
def idxInt (w : Nat) (signed : Bool) (b : UInt64) : Int :=
  if signed then sext w b
  else if w ≥ 64 then (b.toNat : Int)
  else ((b.toNat % 2 ^ w : Nat) : Int)

/-- True when pointer value `v` is the null pointer (`alloc = 0, off = 0` or integer `0`). -/
def isNullPtr : Val → Bool
  | .ptr _ p => p.alloc == 0 && p.off == 0
  | .int _ b => b == 0
  | _ => false

/-- Parse `air.init_strided_private_tensor.<idx>.<space>` -> `(idxBits, space)`. -/
def parseInitTensor? (name : String) : Option (Nat × Nat) := do
  let pre := "air.init_strided_private_tensor."
  if !name.startsWith pre then none
  match ((name.drop pre.length).toString).splitOn "." with
  | [idxTok, spTok] => pure (← idxBitsOf idxTok, ← spaceOf spTok)
  | _ => none

/-- Parse `air.get_extent_private_tensor.<idx>` -> `idxBits`. -/
def parseGetExtent? (name : String) : Option Nat :=
  let pre := "air.get_extent_private_tensor."
  if !name.startsWith pre then none
  else idxBitsOf (name.drop pre.length).toString

/-- Parse `air.slice_private_tensor_private_tensor.<s|u>.<idx>` -> `(signed, idxBits)`. -/
def parseSliceTensor? (name : String) : Option (Bool × Nat) := do
  let pre := "air.slice_private_tensor_private_tensor."
  if !name.startsWith pre then none
  match ((name.drop pre.length).toString).splitOn "." with
  | [sgnTok, idxTok] => pure (← signedOf sgnTok, ← idxBitsOf idxTok)
  | _ => none

/-- Parse `air.get_data_pointer_private_tensor.<s|u>.<idx>.<space>` -> `(signed, idxBits, space)`. -/
def parseDataPtrTensor? (name : String) : Option (Bool × Nat × Nat) := do
  let pre := "air.get_data_pointer_private_tensor."
  if !name.startsWith pre then none
  match ((name.drop pre.length).toString).splitOn "." with
  | [sgnTok, idxTok, spTok] => pure (← signedOf sgnTok, ← idxBitsOf idxTok, ← spaceOf spTok)
  | _ => none

/-- Parse `air.(load|store)_private_tensor.<s|u>.<idx>.<space>.<elem...>` -> `(signed, idxBits, space)`. -/
def parseLoadStoreTensor? (pre name : String) : Option (Bool × Nat × Nat) := do
  if !name.startsWith pre then none
  match ((name.drop pre.length).toString).splitOn "." with
  | sgnTok :: idxTok :: spTok :: _ :: _ =>
    pure (← signedOf sgnTok, ← idxBitsOf idxTok, ← spaceOf spTok)
  | _ => none

/-- Check that shifting a tensor descriptor base address from `oldBase` to `newBase` stays within
the unsigned 64-bit address range `[0, 2^64)` and preserves allocation slot identity under
`Ptr.ofAddr`: a tracked `Mem` allocation (`alloc ≥ firstId`) never crosses a `2^40` slot boundary
into `alloc = 0` or an adjacent buffer, and an untracked/null base never forges a tracked
allocation. -/
def sliceBaseOk (oldBase newBase : Int) : Bool :=
  if oldBase < 0 || oldBase ≥ 2 ^ 64 || newBase < 0 || newBase ≥ 2 ^ 64 then false
  else
    let oldPtr := Ptr.ofAddr (UInt64.ofNat oldBase.toNat)
    let newPtr := Ptr.ofAddr (UInt64.ofNat newBase.toNat)
    if oldPtr.alloc ≥ firstId then newPtr.alloc == oldPtr.alloc
    else newPtr.alloc < firstId

/-- The pointer at an interpreter address (its space is the allocation's: the port's business). -/
def ptrAt (a : Int) (sp : Nat := 1) : TProg Val :=
  if a < 0 || a ≥ 2 ^ 64 then fb "a tensor address outside 64 bits"
  else pure (.ptr sp (Ptr.ofAddr a.toNat.toUInt64))

/-! ## Descriptors -/

structure Desc where
  base : Int
  rank : Nat
  dt : DT
  space : Nat
  ext : Array Int
  strides : Array Int
  sh : Sh
  scaleBase : Int := 0
  blockSize : Nat := 0
  scaleDt : Option DT := none
  idxBytes : Nat := 4
  deriving Inhabited

def Desc.isMultiplane (d : Desc) : Bool := d.blockSize > 0 && d.scaleDt.isSome

abbrev DescKey := Int × Nat × Nat × List Int × List Int × Nat × Int × Nat × Option Nat

def Desc.key (d : Desc) : DescKey :=
  (d.base, d.rank, d.dt.code, d.ext.toList, d.strides.toList,
   d.space, d.scaleBase, d.blockSize, d.scaleDt.map (·.code))

section
variable (P : PPort)

def ld (j line : Nat) (p : Val) (off : Int) (sp : Sh) (ty : Ty) : TProg (Val × Sh) :=
  P.ld j line (GroupEval.offsetPtr p off) sp ty

def st (j line : Nat) (p : Val) (off : Int) (sp : Sh) (ty : Ty) (v : Val) (sv : Sh) : TProg Unit :=
  P.st j line (GroupEval.offsetPtr p off) sp ty v sv

/-- `read_desc`: the descriptor at `p` (shadow `sp`) in thread `j`'s memory. -/
def readDesc (j line : Nat) (p : Val) (sp : Sh) : TProg Desc := do
  let (b, s1) ← ld P j line p 0 sp (.int 64)
  let (r, s2) ← ld P j line p 8 sp (.int 16)
  let (code, s3) ← ld P j line p 10 sp (.int 8)
  let (space, _) ← ld P j line p 11 sp (.int 8)
  let (flags, s4) ← ld P j line p 12 sp (.int 8)
  let (ibv, s4b) ← ld P j line p 13 sp (.int 8)
  let mut sh := comb (comb (comb (comb (comb sp s1) s2) s3) s4) s4b
  let rank ← natOf r
  let baseNat := (← bitsOf b).toNat
  let ibRaw ← natOf ibv
  let idxBytes := if ibRaw == 1 || ibRaw == 2 || ibRaw == 4 || ibRaw == 8 then ibRaw else 4
  let idxBits := 8 * idxBytes
  let some dt := ofCode (← natOf code) | stp s!"tensor descriptor without a known element type or rank (line {line})"
  if !(rank ≤ 8 && (0 < rank || baseNat == 0)) then
    stp s!"tensor descriptor without a known element type or rank (line {line})"
  let mut xs : Array Int := #[]
  for i in [0:2 * rank] do
    let (v, si) ← ld P j line p (16 + idxBytes * i) sp (.int idxBits)
    xs := xs.push (sext idxBits (← bitsOf v))
    sh := comb sh si
  let mut scaleBase : Int := 0
  let mut blockSize : Nat := 0
  let mut scaleDt : Option DT := none
  if (← natOf flags) == 1 then
    let tail := (16 + 2 * idxBytes * rank : Int)
    let (sb, s5) ← ld P j line p tail sp (.int 64)
    let (bs, s6) ← ld P j line p (tail + 8) sp (.int 32)
    let (sc, s7) ← ld P j line p (tail + 12) sp (.int 8)
    scaleBase := (← bitsOf sb).toNat
    blockSize := (← natOf bs)
    scaleDt := ofCode (← natOf sc)
    sh := comb (comb (comb sh s5) s6) s7
  pure { base := baseNat, rank, dt, space := (← natOf space),
         ext := xs.extract 0 rank, strides := xs.extract rank (2 * rank), sh,
         scaleBase, blockSize, scaleDt, idxBytes }

/-- `write_desc`. -/
def writeDesc (j line : Nat) (p : Val) (sp : Sh) (d : Desc) : TProg Unit := do
  let sv := d.sh
  let ib := if d.idxBytes == 1 || d.idxBytes == 2 || d.idxBytes == 4 || d.idxBytes == 8 then d.idxBytes else 4
  let idxBits := 8 * ib
  let w (n : Nat) (x : Int) : Val := .int n (UInt64.ofNat (x % (2 ^ n : Int)).toNat)
  st P j line p 0 sp (.int 64) (w 64 d.base) sv
  st P j line p 8 sp (.int 16) (w 16 d.rank) sv
  st P j line p 10 sp (.int 8) (w 8 d.dt.code) sv
  st P j line p 11 sp (.int 8) (w 8 d.space) sv
  st P j line p 12 sp (.int 8) (w 8 (if d.isMultiplane then 1 else 0)) sv
  st P j line p 13 sp (.int 8) (w 8 ib) sv
  for (x, i) in (d.ext ++ d.strides).zipIdx do
    st P j line p (16 + ib * i) sp (.int idxBits) (w idxBits x) sv
  if d.isMultiplane then
    let tail := (16 + 2 * ib * d.rank : Int)
    st P j line p tail sp (.int 64) (w 64 d.scaleBase) sv
    st P j line p (tail + 8) sp (.int 32) (w 32 d.blockSize) sv
    st P j line p (tail + 12) sp (.int 8) (w 8 ((d.scaleDt.map (·.code)).getD 0xFF)) sv

end

/-- `_addr`: the address of the element at tensor index `idx`, none outside the extents
(dimensions in `free` are not checked). Supports sub-byte packed formats (`dt.bits < 8`). -/
def Desc.addr (d : Desc) (idx : Array Int) (line : Nat) (free : List Nat := []) : TProg (Option Int) := do
  let mut off : Int := 0
  for h : i in [0:idx.size] do
    let x := idx[i]
    if !(0 ≤ x && x < d.ext.getD i 0) && !free.contains i then return none
    off := off + x * d.strides.getD i 0
  let totalBits := off * d.dt.bits
  if totalBits % 8 != 0 then
    stp s!"sub-byte tensor element at non-byte-aligned bit offset {totalBits} (line {line})"
  let b := totalBits / 8
  if !(-(2 ^ 31) ≤ b && b < 2 ^ 31) then
    stp s!"tensor element offset beyond 2^31 bytes: address width not measured (line {line})"
  let nextBase := d.base + b
  if !sliceBaseOk d.base nextBase then
    fb s!"tensor element address escapes allocation pointer window (line {line})"
  pure (some nextBase)

/-- Scale-plane address for a multi-plane `tensor_blockwise` descriptor (plane 1).
Block size applies to dimension 0 (`blockSizes = (blockSize, 1, ..., 1)` per Metal 4.1). -/
def Desc.scaleAddr (d : Desc) (idx : Array Int) (line : Nat) : TProg (Option Int) := do
  let some sdt := d.scaleDt | stp s!"scale-plane access on single-plane tensor (line {line})"
  if d.blockSize == 0 then stp s!"scale-plane access with zero block size (line {line})"
  let bs : Int := d.blockSize
  if d.ext.getD 0 0 % bs != 0 then
    stp s!"scale-plane access with dim-0 extent {d.ext.getD 0 0} not divisible by block size {bs} (line {line})"
  let mut off : Int := 0
  for h : i in [0:idx.size] do
    let x := idx[i]
    let lim := if i == 0 then d.ext.getD 0 0 / bs else d.ext.getD i 0
    if !(0 ≤ x && x < lim) then return none
    let st ← if i == 0 then pure (1 : Int) else do
      let s := d.strides.getD i 0
      if s % bs != 0 then
        stp s!"scale-plane access with dim-{i} stride {s} not divisible by block size {bs} (line {line})"
      pure (s / bs)
    off := off + x * st
  let b := off * sdt.size
  if !(-(2 ^ 31) ≤ b && b < 2 ^ 31) then
    stp s!"tensor scale-plane offset beyond 2^31 bytes (line {line})"
  let nextScale := d.scaleBase + b
  if !sliceBaseOk d.scaleBase nextScale then
    fb s!"tensor scale-plane address escapes allocation pointer window (line {line})"
  pure (some nextScale)

/-! ## Values

Float elements are computed as fp32 bit patterns; NaN operands and results are not modelled
(the interpreter keeps NumPy's payloads), and fall back. -/

def f32Of : Val → TProg UInt64
  | .flt k b =>
    let x := match k with
      | .float => b
      | .bfloat => b <<< 16
      | k => Float.cvtR k .float (Float.roundE .float) b
    if Float.isNaN .float x then fb "a NaN tensor element" else pure x
  | _ => fb "a tensor element that is no float"

/-- An element the interpreter copies through a Python value: a NaN (its payload) or a bfloat
denormal (flushed by the bfloat encoding) may change, so neither is modelled. -/
def copyable (v : Val) : TProg Val := match v with
  | .flt k b =>
    if Float.isNaN k b || (k == .bfloat && Float.isSub k b) then fb "a NaN or denormal tensor element"
    else pure v
  | v => pure v

def intOf (d : DT) : Val → TProg Int
  | .int w b => pure (if d.signed then sext w b else (b.toNat % 2 ^ w : Nat))
  | _ => fb "a tensor element that is no integer"

/-- `ROUND[dt]` of an fp32 result (flushed, so never an fp32 denormal). -/
def roundTo (k : FKind) (x : UInt64) : TProg Val :=
  if Float.isNaN .float x then fb "a NaN tensor result" else
  match k with
  | .float => pure (.flt .float x)
  | k => pure (.flt k (Float.cvtR .float k (Float.roundE k) x))

/-- One fp32 multiply-add of flushed operands as `fma32z` gives it: flushed on its exact value
(`Float.tinyFix`). -/
@[inline] def fma32 (a b c : UInt64) : UInt64 :=
  Float.tinyFix .float (Float.flush .float (Float.fmaR .float (Float.roundE .float) a b c))
    fun _ => Float.tinyFma .float a b c

/-! ## `matmul2d` cooperative tensors -/

/-- `_prefix`: (operand, m, n, k, transpose_left, transpose_right). -/
def prefixOf (a : Array Val) : TProg (Nat × Int × Int × Int × Bool × Bool) := do
  pure (← natOf a[0]!, ← i32Of a[1]!, ← i32Of a[2]!, ← i32Of a[3]!,
    (← bitsOf a[4]!) &&& 1 == 1, (← bitsOf a[5]!) &&& 1 == 1)

def dynamic (k : Int) : Bool := k == -1 || k == 0x7FFFFFFF

/-- `_operand`: (rows, cols, transposed, element type, SIMD-groups). -/
def operand (a : Array Val) (types : Nat × Nat × Nat) (nsgArg : Option Nat) (line : Nat) :
    TProg (Nat × Nat × Bool × DT × Nat) := do
  let (op, m, n, k, tl, tr) ← prefixOf a
  let dims : Option (Int × Int × Bool) := match op with
    | 0 => some (m, k, tl) | 1 => some (k, n, tr) | 2 => some (m, n, false) | _ => none
  let some (r, c, tr') := dims | stp s!"cooperative tensor of operand {op} with m, n, k = {m}, {n}, {k} (line {line})"
  if (op < 2 && dynamic k) || min m n ≤ 0 then
    stp s!"cooperative tensor of operand {op} with m, n, k = {m}, {n}, {k} (line {line})"
  let ti := match op with | 0 => types.1 | 1 => types.2.1 | _ => types.2.2
  let code ← natOf a[ti]!
  let some dt := ofMpp code | stp s!"cooperative tensor element type {hex code} (line {line})"
  if r ≤ 0 || c ≤ 0 then fb "a cooperative tensor without rows or columns"
  let nsg ← match nsgArg with
    | none => pure 1
    | some i =>
      let t ← natOf a[i]!
      if t == 0 || t % SIMD != 0 then stp s!"execution scope of {t} threads (line {line})"
      pure (t / SIMD)
  pure (r.toNat, c.toNat, tr', dt, nsg)
where
  hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Determine `LayoutMode` from a `matmul2d` cooperative-tensor helper's `(op, lt, rt, dt)` args. -/
def operandMode (a : Array Val) (types : Nat × Nat × Nat) (nax : Bool) (verified : Bool := false) : TProg LayoutMode := do
  if !nax then return .tile8
  if !verified then return .unmeasuredNax
  let op ← natOf a[0]!
  match ofMpp (← natOf a[types.1]!), ofMpp (← natOf a[types.2.1]!), ofMpp (← natOf a[types.2.2]!) with
  | some lt, some rt, some dt => pure (naxLayoutMode true op lt rt dt true)
  | _, _, _ => pure .unmeasuredNax

def layoutOf (R C nsg t line : Nat) (mode : LayoutMode := .tile8) :
    TProg (Array (Option (Nat × Nat)) × Bool) :=
  match layoutFor mode R C nsg t with
  | some (l, exact) => pure (l, exact)
  | none => stp s!"cooperative tensor of {R} x {C} over {nsg} SIMD-groups (line {line})"

/-- `_scope_index`. -/
def scopeIndex (lane tidx nsg : Nat) : Nat := if nsg == 1 then lane else tidx

/-- A call of a tensor operation that is no `run`: its arguments (values, shadows), its result
type, the thread's lane and index in the threadgroup. -/
structure Call where
  name : String
  args : Array Val
  shs : Array Sh
  rty : Ty
  lane : Nat
  tidx : Nat
  line : Nat

def intRes (ty : Ty) (x : Int) : TProg Val := match ty with
  | .int w => pure (.int w (UInt64.ofNat (x % (2 ^ w : Int)).toNat))
  | _ => fb "a tensor result that is no integer"

/-- The interpreter's names of the matmul2d helpers with their argument counts. -/
def mmHelpers : List (String × Nat) :=
  [("cooperative_tensor_init", 13), ("cooperative_tensor_data_size", 12),
   ("cooperative_tensor_num_elements", 12), ("cooperative_tensor_get_element_pointer", 13),
   ("cooperative_tensor_is_valid_element", 14), ("cooperative_tensor_get_coordinate", 16)]

def MM : String := "__tensorops_impl_matmul2d_op_"

/-- `PREFIXES`: the calls the interpreter handles as tensor operations. -/
def prefixes : List String :=
  [MM, "__tensorops_impl_convolution2d_op_", "__tensorops_impl_conv2d_cooperative_destination_",
   "air.get_descriptor_size_tensor", "air.init_strided_private_tensor",
   "air.get_extent_private_tensor", "air.get_stride_private_tensor",
   "air.get_stride_bytes_private_tensor", "air.is_null_private_tensor",
   "air.slice_private_tensor_private_tensor",
   "air.get_data_pointer_private_tensor", "air.load_private_tensor",
   "air.store_private_tensor", "air.pack.f.pn", "air.unpack.f.pn"]

def isTensor (name : String) : Bool := prefixes.any (name.startsWith ·)

/-- `cooperative_tensor_(load|store)_(dv|tg)_<type>`: (load, element type). -/
def ctLoadStore? (rest : String) : Option (Bool × DT) :=
  let parts := rest.splitOn "_"
  match parts with
  | ["cooperative", "tensor", ls, sp, t] =>
    if (ls == "load" || ls == "store") && (sp == "dv" || sp == "tg") then
      (ofName t).map (ls == "load", ·)
    else none
  | _ => none

section
variable (P : PPort)

def zero (d : DT) : TProg Val := match d.fk? with
  | some k => pure (.flt k 0)
  | none => intRes d.ty 0

def zeroOfTy : Ty → TProg Val
  | .int w => pure (.int w 0)
  | .float k => pure (.flt k 0)
  | .vec n elem => do
    let z ← zeroOfTy elem
    pure (.vec (Array.replicate n z))
  | _ => fb "unsupported tensor zero type"

def scalarValTy : Val → TProg Ty
  | .int w _ => pure (.int w)
  | .flt k _ => pure (.float k)
  | _ => fb "unsupported scalar value in tensor store"

def valTy : Val → TProg Ty
  | .int w _ => pure (.int w)
  | .flt k _ => pure (.float k)
  | .vec xs => do
    let some x0 := xs[0]? | fb "empty vector in tensor store"
    let et ← scalarValTy x0
    pure (.vec xs.size et)
  | _ => fb "unsupported value in tensor store"

/-- Check Xcode 27.3+ `matmul2d_v3` trailing `__matmul2d_ext` (`{i8, i8, i8, i8, i8, [123 x i8]}`):
default kernels zero bytes 1..4; stop conservatively if any non-zero extension flag is set. -/
def checkMatmulExt (j line : Nat) (p : Val) (sp : Sh) : TProg Unit := do
  for off in [1, 2, 3, 4] do
    let (v, sv) ← ld P j line p off sp (.int 8)
    if isSet sv then stp s!"matmul2d_v3 with unknown extension flag at byte {off} (line {line})"
    let b := (← bitsOf v) &&& 0xFF
    if b != 0 then stp s!"matmul2d_v3 with non-default extension flag byte {off} = {b} (line {line})"

/-- A tensor operation that is no `run`, in thread `j` (`make`): the result, if the call has
one. -/
def call (j : Nat) (c : Call) (nax : Bool := false) (coopVerified : Bool := false) : TProg (Option (Val × Sh)) := do
  let a := c.args
  let S := c.shs
  let line := c.line
  let name := c.name
  let n := a.size
  if PackedFloat.isPackedNumeric name then
    let some res := PackedFloat.evalPackUnpack name a S | fb s!"packed numeric intrinsic {name}"
    return some res
  if name.startsWith "air.get_descriptor_size_tensor" then
    if n != 2 then fb s!"{name} with {n} arguments"
    let v ← intRes c.rty (32 + 2 * (← natOf a[0]!) * (← natOf a[1]!))
    return some (v, comb S[0]! S[1]!)
  if let some (idxBits, spVal) := parseInitTensor? name then
    if n != 6 && n != 9 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let mut scaleBase : Int := 0
    let mut blockSize : Nat := 0
    let mut scaleDt : Option DT := none
    let mut extraSh : Sh := {}
    if n == 9 then     -- (a `←` in a condition runs whether or not the condition needs it)
      let sb ← addrOf a[6]!
      let bs ← natOf a[7]!
      let sc ← natOf a[8]!
      if sb != 0 || bs != 0 || sc != 0xFF then
        match ofCode sc with
        | some sdt =>
          if bs == 0 then stp s!"multi-plane tensor descriptor with zero block size (line {line})"
          scaleBase := sb
          blockSize := bs
          scaleDt := some sdt
          extraSh := comb (comb S[6]! S[7]!) S[8]!
        | none =>
          stp s!"tensor descriptor with unsupported scale plane type {sc} (line {line})"
    let rank ← natOf a[1]!
    let baseAddr ← addrOf a[2]!
    let code ← natOf a[5]!
    let some dt := ofCode code | stp s!"tensor element type {code} or rank {rank} (line {line})"
    if !(rank ≤ 8 && (0 < rank || baseAddr == 0)) then
      stp s!"tensor element type {code} or rank {rank} (line {line})"
    let mut sh := comb (comb (comb S[1]! S[2]!) S[5]!) extraSh
    let mut xs : Array Int := #[]
    for arr in [3, 4] do
      for k in [0:rank] do
        let (v, sk) ← ld P j line a[arr]! (idxBytes * k) S[arr]! (.int idxBits)
        xs := xs.push (sext idxBits (← bitsOf v))
        sh := comb sh sk
    let d : Desc := { base := baseAddr, rank, dt, space := spVal,
                      ext := xs.extract 0 rank, strides := xs.extract rank (2 * rank), sh,
                      scaleBase, blockSize, scaleDt, idxBytes }
    writeDesc P j line a[0]! S[0]! d
    return none
  if let some idxBits := parseGetExtent? name then
    if n != 3 && n != 4 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let plane ← if n == 4 then natOf a[3]! else pure 0
    let dim ← natOf a[2]!
    if dim ≥ (← natOf a[1]!) then stp s!"get_extent of dimension {dim} (line {line})"
    if plane == 0 then
      let (v, sv) ← ld P j line a[0]! (16 + idxBytes * dim) S[0]! (.int idxBits)
      return some (v, comb sv S[2]!)
    else if plane == 1 then
      let desc ← readDesc P j line a[0]! S[0]!
      if !desc.isMultiplane then stp s!"get_extent of scale plane on single-plane tensor (line {line})"
      let bs : Int := desc.blockSize
      let extVal ← if dim == 0 then do
        let e0 := desc.ext.getD 0 0
        if e0 % bs != 0 then
          stp s!"get_extent of scale plane with dim-0 extent {e0} not divisible by block size {bs} (line {line})"
        pure (e0 / bs)
      else pure (desc.ext.getD dim 0)
      return some (← intRes c.rty extVal, comb (comb desc.sh S[2]!) S[3]!)
    else
      stp s!"get_extent of plane {plane} (line {line})"
  if (name.startsWith "air.get_stride_private_tensor." ||
      name.startsWith "air.get_stride_bytes_private_tensor.") && (n == 3 || n == 4) then
    let isBytes := name.startsWith "air.get_stride_bytes_private_tensor."
    let plane ← if n == 4 then natOf a[3]! else pure 0
    let dim ← natOf a[2]!
    if dim ≥ (← natOf a[1]!) then stp s!"get_stride of dimension {dim} (line {line})"
    let desc ← readDesc P j line a[0]! S[0]!
    let sh := comb (comb desc.sh S[2]!) (if n == 4 then S[3]! else {})
    if plane == 0 then
      let st := desc.strides.getD dim 0
      let outVal ← if isBytes then
        let totalBits := st * (desc.dt.bits : Int)
        if totalBits % 8 != 0 then
          stp s!"get_stride_bytes of sub-byte tensor with non-byte-aligned bit stride {totalBits} (line {line})"
        pure (totalBits / 8)
      else
        pure st
      return some (← intRes c.rty outVal, sh)
    else if plane == 1 then
      if !desc.isMultiplane then stp s!"get_stride of scale plane on single-plane tensor (line {line})"
      let bs : Int := desc.blockSize
      let st ← if dim == 0 then pure (1 : Int) else do
        let s := desc.strides.getD dim 0
        if s % bs != 0 then
          stp s!"get_stride of scale plane with dim-{dim} stride {s} not divisible by block size {bs} (line {line})"
        pure (s / bs)
      let ssz : Int := (desc.scaleDt.map (·.size)).getD 1
      let outVal := if isBytes then st * ssz else st
      return some (← intRes c.rty outVal, sh)
    else
      stp s!"get_stride of plane {plane} (line {line})"
  if name == "air.is_null_private_tensor" && n == 1 then
    let (b, sb) ← ld P j line a[0]! 0 S[0]! (.int 64)
    let isNull : Int := if (← bitsOf b) == 0 then 1 else 0
    return some (← intRes c.rty isNull, comb sb S[0]!)
  if let some (signed, idxBits) := parseSliceTensor? name then
    if n != 5 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let d ← readDesc P j line a[1]! S[1]!
    let argRank ← natOf a[2]!
    if argRank != d.rank then
      stp s!"slice of rank {d.rank} tensor with rank {argRank} (line {line})"
    let nullOff := isNullPtr a[3]!
    let nullExt := isNullPtr a[4]!
    let mut sh := comb d.sh S[2]!
    if nullOff then sh := comb sh S[3]!
    if nullExt then sh := comb sh S[4]!
    let mut off : Int := 0
    let mut offs : Array Int := #[]
    let mut ext := d.ext
    for i in [0:d.rank] do
      let oi ← if nullOff then pure (0 : Int) else do
        let (o, s1) ← ld P j line a[3]! (idxBytes * i) S[3]! (.int idxBits)
        sh := comb sh s1
        pure (idxInt idxBits signed (← bitsOf o))
      let ei ← if nullExt then pure (d.ext.getD i 0 - oi) else do
        let (e, s2) ← ld P j line a[4]! (idxBytes * i) S[4]! (.int idxBits)
        sh := comb sh s2
        pure (idxInt idxBits signed (← bitsOf e))
      offs := offs.push oi
      off := off + oi * d.strides.getD i 0
      ext := ext.set! i ei
    let totalBits := off * d.dt.bits
    if totalBits % 8 != 0 then
      stp s!"slice of sub-byte tensor at non-byte-aligned bit offset {totalBits} (line {line})"
    let newBase := d.base + totalBits / 8
    if !sliceBaseOk d.base newBase then
      fb s!"tensor slice base address escapes allocation pointer window (line {line})"
    let mut scaleBase := d.scaleBase
    if d.isMultiplane then
      let bs : Int := d.blockSize
      let o0 := offs.getD 0 0
      if o0 % bs != 0 then
        stp s!"slice of multi-plane tensor with unaligned dim-0 offset {o0} (block {bs}, line {line})"
      let mut soff : Int := o0 / bs
      for i in [1:d.rank] do
        let s := d.strides.getD i 0
        if s % bs != 0 then
          stp s!"slice of multi-plane tensor with dim-{i} stride {s} not divisible by block size {bs} (line {line})"
        soff := soff + offs.getD i 0 * (s / bs)
      let ssz := (d.scaleDt.map (·.size)).getD 1
      let newScaleBase := scaleBase + soff * ssz
      if !sliceBaseOk scaleBase newScaleBase then
        fb s!"tensor slice scale-plane base address escapes allocation pointer window (line {line})"
      scaleBase := newScaleBase
    writeDesc P j line a[0]! S[0]! { d with base := newBase, ext, sh, scaleBase }
    return none
  if let some (signed, idxBits, spVal) := parseDataPtrTensor? name then
    if n != 5 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let desc ← readDesc P j line a[0]! S[0]!
    let code ← natOf a[3]!
    let plane ← natOf a[4]!
    let expectedDt := if plane == 0 then some desc.dt else if plane == 1 then desc.scaleDt else none
    if expectedDt.isNone || ofCode code != expectedDt then
      stp s!"tensor element pointer of another element type or plane {plane} (line {line})"
    let mut sh := desc.sh
    let mut idx : Array Int := #[]
    for i in [0:desc.rank] do
      let (v, s) ← ld P j line a[2]! (idxBytes * i) S[2]! (.int idxBits)
      idx := idx.push (idxInt idxBits signed (← bitsOf v))
      sh := comb sh s
    let addr? ← if plane == 0 then desc.addr idx line else desc.scaleAddr idx line
    let some addr := addr?
      | stp s!"tensor element {pyList idx} outside the extents {pyList desc.ext} (line {line})"
    let sp := match c.rty with
      | .ptr _ as => as
      | _ => spVal
    return some (← ptrAt addr sp, sh)
  if let some (signed, idxBits, spVal) := parseLoadStoreTensor? "air.load_private_tensor." name then
    if n != 7 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let desc ← readDesc P j line a[0]! S[0]!
    let plane ← natOf a[6]!
    if plane > 1 then stp s!"tensor load from plane {plane} (line {line})"
    let mut sh := comb desc.sh S[6]!
    let mut idx : Array Int := #[]
    for i in [0:desc.rank] do
      let (v, s) ← ld P j line a[2]! (idxBytes * i) S[2]! (.int idxBits)
      idx := idx.push (idxInt idxBits signed (← bitsOf v))
      sh := comb sh s
    let addr? ← if plane == 0 then desc.addr idx line else desc.scaleAddr idx line
    match addr? with
    | some addr =>
      let (v, sv) ← P.ld j line (← ptrAt addr spVal) sh c.rty
      return some (← copyable v, sv)
    | none =>
      let z ← zeroOfTy c.rty
      return some (z, if plane == 1 then sh.approx else sh)
  if let some (signed, idxBits, spVal) := parseLoadStoreTensor? "air.store_private_tensor." name then
    if n != 8 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let desc ← readDesc P j line a[0]! S[0]!
    let plane ← natOf a[7]!
    if plane > 1 then stp s!"tensor store to plane {plane} (line {line})"
    let mut sh := comb desc.sh S[7]!
    let mut idx : Array Int := #[]
    for i in [0:desc.rank] do
      let (v, s) ← ld P j line a[2]! (idxBytes * i) S[2]! (.int idxBits)
      idx := idx.push (idxInt idxBits signed (← bitsOf v))
      sh := comb sh s
    let addr? ← if plane == 0 then desc.addr idx line else desc.scaleAddr idx line
    if let some addr := addr? then
      let ty ← valTy a[5]!
      P.st j line (← ptrAt addr spVal) sh ty (← copyable a[5]!) S[5]!
    return none
  if !name.startsWith MM then fb s!"tensor operation {name}"
  let rest := (name.drop MM.length).toString
  let v3 := rest.endsWith "_v3"
  let baseRest := if v3 then (rest.dropEnd 3).toString else rest
  if let some (_, k) := mmHelpers.find? (·.1 == baseRest) then
    if n != k + (if v3 then 1 else 0) then fb s!"{name} with {n} arguments"
    if v3 then checkMatmulExt P j line a[k]! S[k]!
    match baseRest with
    | "cooperative_tensor_init" =>
      let (R, C, _, _, nsg) ← operand a (9, 10, 11) (some 12) line
      let mode ← operandMode a (9, 10, 11) nax coopVerified
      let _ ← layoutOf R C nsg 0 line mode
      return none
    | "cooperative_tensor_data_size" =>
      let (R, C, _, dt, nsg) ← operand a (8, 9, 10) (some 11) line
      let mode ← operandMode a (8, 9, 10) nax coopVerified
      let (lay, exact) ← layoutOf R C nsg 0 line mode
      let sh : Sh := if exact then {} else ({} : Sh).approx
      return some (← intRes c.rty (lay.size * dt.size), sh)
    | "cooperative_tensor_num_elements" =>
      let (op, m, n', k, _, _) ← prefixOf a
      let dims : Option (Int × Int) := match op with
        | 0 => some (m, k) | 1 => some (k, n') | 2 => some (m, n') | _ => none
      let t ← natOf a[11]!
      let some (r, c') := dims | stp s!"num_elements of operand {op} (line {line})"
      if min r c' ≤ 0 || t == 0 || t % SIMD != 0 then stp s!"num_elements of operand {op} (line {line})"
      let mode ← if !nax then pure LayoutMode.tile8
        else if !coopVerified then pure LayoutMode.unmeasuredNax
        else do
          match ofMpp (← natOf a[9]!), ofMpp (← natOf a[10]!) with
          | some lt, some rt => pure (naxNumElemMode true op lt rt true)
          | _, _ => pure .unmeasuredNax
      let (lay, exact) ← layoutOf r.toNat c'.toNat (t / SIMD) 0 line mode
      let sh : Sh := if exact then {} else ({} : Sh).approx
      return some (← intRes c.rty lay.size, sh)
    | "cooperative_tensor_get_element_pointer" =>
      let (_, _, _, dt, _) ← operand a (10, 11, 12) none line
      let i ← natOf a[9]!
      return some (GroupEval.offsetPtr a[8]! (if i == 0xFFFF then 0 else i * dt.size), comb S[8]! S[9]!)
    | "cooperative_tensor_is_valid_element" =>
      let (R, C, _, _, nsg) ← operand a (10, 11, 12) (some 13) line
      let mode ← operandMode a (10, 11, 12) nax coopVerified
      let (lay, exact) ← layoutOf R C nsg (scopeIndex c.lane c.tidx nsg) line mode
      let i ← natOf a[9]!
      let valid := match lay[i]? with | some (some _) => true | _ => false
      let sh := if exact then S[9]! else S[9]!.approx
      return some (← intRes c.rty (if valid then 1 else 0), sh)
    | _ =>   -- cooperative_tensor_get_coordinate
      let (R, C, trans, _, nsg) ← operand a (13, 14, 15) (some 12) line
      let mode ← operandMode a (13, 14, 15) nax coopVerified
      let code ← natOf a[11]!
      let ct ← match ofMpp code with
        | some d@(.i32) | some d@(.u32) | some d@(.i16) | some d@(.u16) => pure d
        | _ => stp s!"coordinate type {operand.hex code} (line {line})"
      let (lay, exact) ← layoutOf R C nsg (scopeIndex c.lane c.tidx nsg) line mode
      let i ← natOf a[9]!
      let some (some rc) := lay[i]? | stp s!"coordinate of element {i} of {lay.size} (line {line})"
      let sh := if exact then S[9]! else S[9]!.approx
      for (x, k) in (index rc trans).zipIdx do
        st P j line a[10]! (k * ct.size) S[10]! ct.ty (← intRes ct.ty x) sh
      return none
  let some (load, tdt) := ctLoadStore? baseRest | fb s!"tensor operation {name}"
  let baseN := if load then 16 else 15
  if n != baseN + (if v3 then 1 else 0) then fb s!"{name} with {n} arguments"
  if v3 then checkMatmulExt P j line a[baseN]! S[baseN]!
  -- `_ct_load_store`: each thread moves its own elements
  let t0 := if load then 12 else 11
  let (R, C, trans, dt, nsg) ← operand a (t0, t0 + 1, t0 + 2) (some (t0 + 3)) line
  let mode ← operandMode a (t0, t0 + 1, t0 + 2) nax coopVerified
  let what := if load then "load" else "store"
  let kind ← natOf a[10]!
  if kind != 2 || !(dt == tdt) then
    stp s!"cooperative {what} of a {tdt.name} tensor of kind {kind} into {dt.name} elements (line {line})"
  let desc ← readDesc P j line a[9]! S[9]!
  if desc.rank != 2 || !(desc.dt == tdt) then
    stp s!"cooperative {what} with a rank {desc.rank} {desc.dt.name} tensor (line {line})"
  let (lay, exact) ← layoutOf R C nsg (scopeIndex c.lane c.tidx nsg) line mode
  let ty := dt.ty
  let sp := if exact then desc.sh else desc.sh.approx
  let store := a[8]!
  for (rc?, i) in lay.zipIdx do
    if let some rc := rc? then
      let addr ← desc.addr (index rc trans) line
      if load then
        let (v, sv) ← match addr with
          | none => do pure (← zero dt, sp)
          | some x => do P.ld j line (← ptrAt x) sp ty
        st P j line store (i * dt.size) S[8]! ty (← copyable v) sv
      else if let some x := addr then
        let (v, sv) ← ld P j line store (i * dt.size) S[8]! ty
        P.st j line (← ptrAt x) sp ty (← copyable v) sv
  return none

end

/-! ## `matmul2d` run -/

inductive K where
  | dv | tg | ct
  deriving BEq, Inhabited

/-- `_parse_run`: (kind, element type) of left, right, destination, and the `_v2`/`_v3` form.
Supports both cooperative destination (`run_cooperative_...`) and non-cooperative `dv`/`tg`
destination (`run_<lk>_<lt>_<rk>_<rt>_<dk>_<dt>[_v2|_v3]`). -/
def parseRun (name : String) : Option (Array (K × DT) × Bool) := do
  let (coop, pre) :=
    if name.startsWith (MM ++ "run_cooperative_") then (true, MM ++ "run_cooperative_")
    else if name.startsWith (MM ++ "run_") then (false, MM ++ "run_")
    else (false, "")
  if pre.isEmpty then none
  let body := (name.drop pre.length).toString
  let v2 := body.length > 3 && (body.endsWith "_v2" || body.endsWith "_v3")
  let body := if v2 then (body.dropEnd 3).toString else body
  if body.isEmpty then none
  let mut toks : List String := body.splitOn "_"
  let mut ops : Array (K × DT) := #[]
  for _ in [0:3] do
    let some t := toks.head? | break
    let allowSpace := ops.size < 2 || !coop
    let kind : K :=
      if allowSpace && (t == "dv" || t == "tg") then (if t == "dv" then .dv else .tg) else .ct
    if kind != K.ct then toks := toks.drop 1
    let some d := toks.head?.bind ofName | none
    toks := toks.drop 1
    ops := ops.push (kind, d)
  if !toks.isEmpty || ops.size != 3 then none
  if coop && ops[2]!.1 != .ct then none
  if !coop && ops[2]!.1 == .ct then none
  pure (ops, v2)

/-- `_run`: the operands and the argument index of each operand's pointer; none when the
interpreter has no model (`impl` None: it stops at the call). -/
def runSlots (name : String) (nargs : Nat) : Option (Array (K × DT) × Array Nat × Bool) := do
  let v3 := name.endsWith "_v3"
  let (ops, v2) ← parseRun name
  let mut (slots, i) := (#[], 1)
  for h : idx in [0:ops.size] do
    let (k, _) := ops[idx]
    slots := slots.push i
    let extra :=
      if k == .ct then 0
      else if v2 then (if idx < 2 then 6 else 3)
      else 1
    i := i + 1 + extra
  if i + (if v3 then 2 else 1) != nargs then none
  pure (ops, slots, v2)

/-- A thread of a `run`: its index in the threadgroup, lane, arguments and their shadows. -/
structure Lane where
  j : Nat
  lane : Nat
  tidx : Nat
  args : Array Val
  shs : Array Sh
  deriving Inhabited

section
variable (P : PPort)

/-- `operand` of `_run_impl`: the values (row-major), the shadows that are set, whether the
layout is MEASURED, and the descriptor. -/
def mmOperand (ls : Array Lane) (slot : Nat) (kind : K) (et : DT) (rows cols : Nat)
    (trans v2 : Bool) (line : Nat) (ctMode : LayoutMode := .tile8) :
    TProg (Array Val × Std.HashMap Nat Sh × Bool × Option Desc) := do
  let mut vals := Array.replicate (rows * cols) (← zero et)
  let mut shs : Std.HashMap Nat Sh := {}
  if kind == .ct then
    let mut exact := true
    for t in ls do
      let (lay, ex) ← layoutOf rows cols 1 t.lane line ctMode
      exact := exact && ex
      for (rc?, i) in lay.zipIdx do
        if let some (r, c) := rc? then
          let (v, sv) ← ld P t.j line t.args[slot]! (i * et.size) t.shs[slot]! et.ty
          vals := vals.set! (r * cols + c) v
          if isSet sv then shs := shs.insert (r * cols + c) sv
    return (vals, shs, exact, none)
  let t0 := ls[0]!
  let kd ← natOf t0.args[slot + 1]!
  let mut scaleCode : Int := 0
  let mut scaleBs0 : Int := 0
  let mut scaleBs1 : Int := 0
  let mut statExt0 : Int := -1
  let mut statExt1 : Int := -1
  if v2 then
    scaleCode ← i32Of t0.args[slot + 2]!
    scaleBs0 ← i32Of t0.args[slot + 3]!
    scaleBs1 ← i32Of t0.args[slot + 4]!
    statExt0 ← i32Of t0.args[slot + 5]!
    statExt1 ← i32Of t0.args[slot + 6]!
  let scaled := v2 && (scaleCode != 0 || scaleBs0 != 0 || scaleBs1 != 0)
  if kd != 2 || (v2 && ((statExt0 != -1 && statExt0 ≤ 0) || (statExt1 != -1 && statExt1 ≤ 0))) then
    stp s!"run with a tensor operand of descriptor kind {kd} or invalid static extents (line {line})"
  let mut keys : Array DescKey := #[]
  for t in ls do
    let d ← readDesc P t.j line t.args[slot]! t.shs[slot]!
    if !keys.contains d.key then keys := keys.push d.key
  let desc ← readDesc P t0.j line t0.args[slot]! t0.shs[slot]!
  if keys.size != 1 || desc.rank != 2 || !(desc.dt == et) then
    stp s!"run with tensor operands that differ across the scope, or of rank {desc.rank} / type {desc.dt.name} (line {line})"
  if scaled || et.isPackedFloat then
    if scaled && (!et.isPackedFloat || !desc.isMultiplane || desc.scaleDt != some .ue8m0 ||
        scaleBs0 != (desc.blockSize : Int) || scaleBs1 != 1) then
      stp s!"run with unsupported blockwise scale parameters ({scaleCode}, {scaleBs0}, {scaleBs1}) (line {line})"
    let mut fvals := Array.replicate (rows * cols) (Val.flt .float 0)
    for r in [0:rows] do
      for c in [0:cols] do
        let idx := index (r, c) trans
        let x0 := idx[0]!
        let x1 := idx[1]!
        if 0 ≤ x0 && x0 < desc.ext.getD 0 0 && 0 ≤ x1 && x1 < desc.ext.getD 1 0 then
          let off := x0 * desc.strides.getD 0 0 + x1 * desc.strides.getD 1 0
          let totalBits := off * desc.dt.bits
          let byteOff := totalBits / 8
          let bitShift := (totalBits % 8).toNat
          if !(-(2 ^ 31) ≤ byteOff && byteOff < 2 ^ 31) then
            stp s!"tensor element offset beyond 2^31 bytes (line {line})"
          let (dv, dsv) ← P.ld t0.j line (← ptrAt (desc.base + byteOff) desc.space) desc.sh (.int 8)
          let rawByte := UInt8.ofNat ((← bitsOf dv).toNat &&& 0xFF)
          let elemBits : UInt64 := match et with
            | .fp8e4m3 => PackedFloat.fp8E4M3ToF32 rawByte
            | .fp8e5m2 => PackedFloat.fp8E5M2ToF32 rawByte
            | .fp4e2m1 => PackedFloat.fp4E2M1ToF32 (UInt8.ofNat ((rawByte.toNat >>> bitShift) &&& 0xF))
            | _ => 0
          let mut scaledBits := elemBits
          let mut sv := dsv
          if scaled then
            let sIdx : Array Int := #[x0 / (desc.blockSize : Int), x1]
            let some sa ← desc.scaleAddr sIdx line
              | stp s!"scale-plane element {pyList sIdx} outside scale-plane extents (line {line})"
            let (scv, scsv) ← P.ld t0.j line (← ptrAt sa desc.space) desc.sh (.int 8)
            sv := comb sv scsv
            let scByte := UInt8.ofNat ((← bitsOf scv).toNat &&& 0xFF)
            let scBits := PackedFloat.fp8UE8M0ToF32 scByte
            scaledBits := (Float.binop .mul .float true elemBits scBits).bits
          fvals := fvals.set! (r * cols + c) (.flt .float scaledBits)
          if isSet sv then shs := shs.insert (r * cols + c) sv
    return (fvals, shs, false, some desc)
  for r in [0:rows] do
    for c in [0:cols] do
      if let some a ← desc.addr (index (r, c) trans) line then
        let (v, sv) ← P.ld t0.j line (← ptrAt a desc.space) desc.sh et.ty
        vals := vals.set! (r * cols + c) v
        if isSet sv then shs := shs.insert (r * cols + c) sv
  return (vals, shs, !et.isPackedFloat, some desc)

/-- Convert a float `Val` to binary64 `Float` for shadow-precision reference accumulation. -/
def valToF64 : Val → _root_.Float
  | .flt .double b => _root_.Float.ofBits b
  | .flt k b => _root_.Float.ofBits (Float.cvtR k .double (Float.roundE .double) b)
  | _ => 0.0

/-- Binary64 reference values of `C + A @ B` for shadow-precision comparison (`ShadowRun`). -/
def matmulF64 (A B Cm : Array Val) (m n k : Nat) : Array _root_.Float := Id.run do
  let a := A.map valToF64
  let b := B.map valToF64
  let mut out : Array _root_.Float := #[]
  for r in [0:m] do
    for c in [0:n] do
      let mut acc := valToF64 (Cm.getD (r * n + c) (.flt .float 0))
      for kk in [0:k] do
        acc := acc + a.getD (r * k + kk) 0.0 * b.getD (kk * n + c) 0.0
      out := out.push acc
  return out

/-- `_matmul`: the destination values of `acc = C + A @ B` as the GPU computes them. -/
def matmul (A B Cm : Array Val) (m n k : Nat) (lt rt dt : DT) : TProg (Array Val) := do
  match dt.fk? with
  | some fk =>
    if lt.fk?.isNone || rt.fk?.isNone then fb "matmul2d of integer operands into floats"
    let fl (v : Val) : TProg UInt64 := Float.flush .float <$> f32Of v
    let a ← A.mapM fl
    let b ← B.mapM fl
    let mut out := #[]
    for r in [0:m] do
      for c in [0:n] do
        let mut acc ← fl Cm[r * n + c]!
        for kk in [0:k] do
          acc := fma32 a[r * k + kk]! b[kk * n + c]! acc
        out := out.push (← roundTo fk acc)
    pure out
  | none =>
    if !(dt == .i32 || dt == .u32) || lt.fk?.isSome || rt.fk?.isSome then
      fb s!"matmul2d into {dt.name}"
    let a ← A.mapM (intOf lt)
    let b ← B.mapM (intOf rt)
    let cm ← Cm.mapM (intOf dt)
    let mut out := #[]
    for r in [0:m] do
      for c in [0:n] do
        let mut acc := cm[r * n + c]!
        for kk in [0:k] do
          acc := acc + a[r * k + kk]! * b[kk * n + c]!
        out := out.push (← intRes (.int 32) acc)
    pure out

/-- `_do_run` after `_uniform` (the caller checks that every thread of the scope is there). -/
private def runMatmulProg (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool) (line : Nat)
    (ls : Array Lane) (nax : Bool := false) (coopVerified : Bool := false) : TProg (Array (Val × _root_.Float)) := do
  let t0 := ls[0]!
  let (lk, lt) := ops[0]!
  let (rk, rt) := ops[1]!
  let (dk, dt) := ops[2]!
  let nsgSlot := slots[2]! + (if dk == .ct then 1 else if v2 then 4 else 2)
  let hasExt := t0.args.size == nsgSlot + 2
  if hasExt then
    for t in ls do
      checkMatmulExt P t.j line t.args[nsgSlot + 1]! t.shs[nsgSlot + 1]!
  let nArg (t : Lane) : TProg Nat := natOf t.args[nsgSlot]!
  let nsg := (← nArg t0) / SIMD
  let mut same := true
  for t in ls do same := same && (← nArg t) == (← nArg t0)
  if !same || (nsg > 1 && (lk == .ct || rk == .ct)) then
    stp s!"run with different scopes across threads, or cooperative inputs over {nsg} SIMD-groups (line {line})"
  let readMatmulDesc (t : Lane) : TProg (Int × Int × Int × Bool × Bool × Bool × Nat) := do
    let (dp, dsp) := (t.args[0]!, t.shs[0]!)
    let mut md : Array Val := #[]
    for (off, ty) in [(0, Ty.int 32), (4, .int 32), (8, .int 32), (12, .int 8), (13, .int 8),
                      (14, .int 8), (16, .int 32)] do
      let (v, sv) ← ld P t.j line dp off dsp ty
      if isSet sv then stp s!"run with an unknown matmul2d descriptor (line {line})"
      md := md.push v
    let m ← i32Of md[0]!
    let n ← i32Of md[1]!
    let k ← i32Of md[2]!
    let tl := (← bitsOf md[3]!) &&& 1 == 1
    let tr := (← bitsOf md[4]!) &&& 1 == 1
    let rp := (← bitsOf md[5]!) &&& 1 == 1
    let mode ← natOf md[6]!
    pure (m, n, k, tl, tr, rp, mode)
  let desc0 ← readMatmulDesc t0
  for t in ls.extract 1 ls.size do
    let desc1 ← readMatmulDesc t
    if desc1 != desc0 then
      stp s!"run with matmul2d descriptors that differ across the scope (line {line})"
  let (m, n, k0, tl, tr, _, mode) := desc0
  let mut k := k0
  if m ≤ 0 || n ≤ 0 || mode > 1 then
    stp s!"matmul2d descriptor m, n, mode = {m}, {n}, {mode} (line {line})"
  let mut approx := !(exactTypesFor nax).contains (lt, rt, dt)
  if dynamic k then
    if lk == .ct && rk == .ct then stp s!"dynamic k with cooperative operands (line {line})"
    let mut ka : Option Int := none
    let mut kb : Option Int := none
    if lk != .ct then
      let d ← readDesc P t0.j line t0.args[slots[0]!]! t0.shs[slots[0]!]!
      if d.rank < 2 then fb "a rank 1 matmul2d operand"
      ka := some (max 0 (if tl then d.ext[1]! else d.ext[0]!))
    if rk != .ct then
      let d ← readDesc P t0.j line t0.args[slots[1]!]! t0.shs[slots[1]!]!
      if d.rank < 2 then fb "a rank 1 matmul2d operand"
      kb := some (max 0 (if tr then d.ext[0]! else d.ext[1]!))
    k := (ka <|> kb).getD 0
    approx := approx || (ka.isSome && kb.isSome && ka != kb)
  if k ≤ 0 then stp s!"matmul2d with k = {k} (line {line})"
  let (m, n, kn) := (m.toNat, n.toNat, k.toNat)
  let (A, ash, ea, da) ← mmOperand P ls slots[0]! lk lt m kn tl v2 line (naxLayoutMode nax 0 lt rt dt coopVerified)
  let (B, bsh, eb, db) ← mmOperand P ls slots[1]! rk rt kn n tr v2 line (naxLayoutMode nax 1 lt rt dt coopVerified)
  approx := approx || !(ea && eb)
  let ltEff := if lt.isPackedFloat then DT.f32 else lt
  let rtEff := if rt.isPackedFloat then DT.f32 else rt
  -- the destination: cooperative tensor (per-thread elements) or non-cooperative `dv`/`tg` tensor
  let mut Cm := Array.replicate (m * n) (← zero dt)
  let mut csh : Std.HashMap Nat Sh := {}
  let mut places : Array (Lane × Array (Option (Nat × Nat))) := #[]
  let mut dc? : Option Desc := none
  if dk == .ct then
    let dstMode := naxLayoutMode nax 2 lt rt dt coopVerified
    for t in ls do
      let (lay, ex) ← layoutOf m n nsg (scopeIndex t.lane t.tidx nsg) line dstMode
      approx := approx || !ex
      places := places.push (t, lay)
      if mode == 1 then
        for (rc?, i) in lay.zipIdx do
          if let some (r, c) := rc? then
            let (v, sv) ← ld P t.j line t.args[slots[2]!]! (i * dt.size) t.shs[slots[2]!]! dt.ty
            Cm := Cm.set! (r * n + c) v
            if isSet sv then csh := csh.insert (r * n + c) sv
  else
    let slot := slots[2]!
    let kd ← natOf t0.args[slot + 1]!
    let se0 ← if v2 then i32Of t0.args[slot + 2]! else pure (-1)
    let se1 ← if v2 then i32Of t0.args[slot + 3]! else pure (-1)
    if kd != 2 || (v2 && ((se0 != -1 && se0 ≤ 0) || (se1 != -1 && se1 ≤ 0))) then
      stp s!"run with a destination tensor operand of descriptor kind {kd} (line {line})"
    let mut keys : Array DescKey := #[]
    for t in ls do
      let d ← readDesc P t.j line t.args[slot]! t.shs[slot]!
      if !keys.contains d.key then keys := keys.push d.key
    let dc ← readDesc P t0.j line t0.args[slot]! t0.shs[slot]!
    if keys.size != 1 || dc.rank != 2 || !(dc.dt == dt) then
      stp s!"run with destination tensor operands that differ across the scope, or of rank {dc.rank} / type {dc.dt.name} (line {line})"
    dc? := some dc
    -- Conservative: non-cooperative `dv`/`tg` destination values stay approximate unless measured
    approx := true
    if mode == 1 then
      for r in [0:m] do
        for c in [0:n] do
          if let some a ← dc.addr (index (r, c) false) line then
            let (v, sv) ← P.ld t0.j line (← ptrAt a dc.space) dc.sh dt.ty
            Cm := Cm.set! (r * n + c) v
            if isSet sv then csh := csh.insert (r * n + c) sv
  let out ← matmul A B Cm m n kn ltEff rtEff dt
  let refs := matmulF64 A B Cm m n kn
  -- shadows: row r of A and column c of B reach (r, c); the descriptors' reach all
  let mut rsh := Array.replicate m ({} : Sh)
  let mut csb := Array.replicate n ({} : Sh)
  for (x, sv) in ash.toList do rsh := rsh.modify (x / kn) (comb · sv)
  for (x, sv) in bsh.toList do csb := csb.modify (x % n) (comb · sv)
  let mut allsh : Sh := {}
  for d in [da, db, dc?] do
    if let some d := d then allsh := comb allsh d.sh
  let mut pairs : Array (Val × _root_.Float) := #[]
  if dk == .ct then
    for (t, lay) in places do
      for (rc?, i) in lay.zipIdx do
        if let some (r, c) := rc? then
          let sv := comb (comb (comb rsh[r]! csb[c]!) (csh.getD (r * n + c) {})) allsh
          let sv := if approx then sv.approx else sv
          let ov := out[r * n + c]!
          pairs := pairs.push (ov, refs.getD (r * n + c) 0.0)
          st P t.j line t.args[slots[2]!]! (i * dt.size) t.shs[slots[2]!]! dt.ty ov sv
  else if let some dc := dc? then
    for r in [0:m] do
      for c in [0:n] do
        if let some a ← dc.addr (index (r, c) false) line then
          let sv := comb (comb (comb rsh[r]! csb[c]!) (csh.getD (r * n + c) {})) allsh
          let sv := if approx then sv.approx else sv
          let ov := out[r * n + c]!
          pairs := pairs.push (ov, refs.getD (r * n + c) 0.0)
          P.st t0.j line (← ptrAt a dc.space) dc.sh dt.ty ov sv
  return pairs

end

/-! ## `convolution2d` (`tensorops.py`, MEASURED on M4 Pro) -/

def CONV : String := "__tensorops_impl_convolution2d_op_"
def CONVCT : String := "__tensorops_impl_conv2d_cooperative_destination_"

/-- The execution-scope thread-count operand of a `matmul2d` / `convolution2d` `run` call:
the penultimate argument for `convolution2d` (before the offsets) and for `matmul2d` `_v3`
(before the trailing `__matmul2d_ext*` pointer), otherwise the last argument. -/
def runScopeArg? {α : Type} (name : String) (args : Array α) : Option α :=
  let need := if name.startsWith (CONV ++ "run_") || name.endsWith "_v3" then 2 else 1
  if args.size < need then none else args[args.size - need]?

/-- `CONV_EXACT`: (activation, weights, destination) compared bit for bit with the GPU. -/
def convExact : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.f16, .f16, .f16), (.f16, .f16, .f32), (.bf16, .bf16, .bf16),
   (.bf16, .bf16, .f32), (.i8, .i8, .i32), (.u8, .i8, .i32), (.u8, .u8, .i32),
   (.i8, .u8, .i32)]

def convExactNax : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.bf16, .bf16, .bf16), (.i8, .i8, .i32), (.u8, .i8, .i32),
   (.u8, .u8, .i32), (.i8, .u8, .i32)]

def convExactFor (nax : Bool) : List (DT × DT × DT) :=
  if nax then convExactNax else convExact

/-- A `convolution2d_descriptor` (`Conv`): destination (O, W, H, N) and source (C, W, H, N)
dimensions, kernel, strides and dilations (x, y), mode. -/
structure Conv where
  dst : Array Int
  src : Array Int
  k : Array Int
  st : Array Int
  dl : Array Int
  mode : Int
  deriving Inhabited

def Conv.key (c : Conv) : List Int := (c.dst ++ c.src ++ c.k ++ c.st ++ c.dl).toList ++ [c.mode]

/-- `conv_layout`: (o, x, y, n, valid) of each element of thread `t` (index in the threadgroup) of
the cooperative destination of an (O, W, H, N) convolution over `nsg` SIMD-groups; none when
`nsg` is not a power of two. -/
def convLayout (O W H N nsg t : Nat) : Option (Array (Nat × Nat × Nat × Nat × Bool)) := Id.run do
  if nsg &&& (nsg - 1) != 0 || nsg == 0 || t ≥ nsg * SIMD || W == 0 then return none
  let pw := 2 ^ (Nat.log2 (min W 8))
  let ph := 8 / pw
  let (bx, by_) := (cdiv W pw, cdiv H ph)
  let gx := min nsg bx
  let gy := min (nsg / gx) by_
  if gy == 0 then return none
  let gx := cdiv nsg gy
  let (sx, sy) := ((t / SIMD) / gy, (t / SIMD) % gy)
  let (cx, cy) := (cdiv bx gx, cdiv by_ gy)
  let (tx, ty) := if cx ≥ 2 then (2, min 2 by_) else (1, min 4 cy)
  if tx == 0 || ty == 0 then return none
  let (nxt, nyt) := (cdiv (cdiv bx tx) gx, cdiv (cdiv by_ ty) gy)
  let (r, c) := frag (t % SIMD)
  let mut out := #[]
  for n in [0:N] do
    for ky in [0:nyt] do
      for kx in [0:nxt] do
        for yy in [0:ty] do
          for xx in [0:tx] do
            let x := ((kx * gx + sx) * tx + xx) * pw + r % pw
            let y := ((ky * gy + sy) * ty + yy) * ph + r / pw
            for o in stepRange c (cdiv O 8 * 8) 8 do
              for j in [0:2] do
                out := out.push (o + j, x, y, n, x < W && y < H && o + j < O)
  return some out

/-- NAX (Apple10+) 16×16 cooperative destination layout for `convolution2d`: uses 16-element
spatial blocks (`pw = 2 ^ log2(min W 16)`, `ph = 16 / pw`), `dr ∈ {0, 8}`, and 16-channel output
tiles (`step 16`, `4` contiguous channels per lane). MEASURED 10/10 bit-exact on Apple M5 Pro
(Apple10, macOS 27.3 26C91). -/
def convLayoutNax (O W H N nsg t : Nat) : Option (Array (Nat × Nat × Nat × Nat × Bool)) := Id.run do
  if nsg &&& (nsg - 1) != 0 || nsg == 0 || t ≥ nsg * SIMD || W == 0 then return none
  let pw := 2 ^ (Nat.log2 (min W 16))
  let ph := 16 / pw
  let (bx, by_) := (cdiv W pw, cdiv H ph)
  let gx := min nsg bx
  let gy := min (nsg / gx) by_
  if gy == 0 then return none
  let gx := cdiv nsg gy
  let (sx, sy) := ((t / SIMD) / gy, (t / SIMD) % gy)
  let (cx, cy) := (cdiv bx gx, cdiv by_ gy)
  let (tx, ty) := if cx ≥ 2 then (2, min 2 by_) else (1, min 4 cy)
  if tx == 0 || ty == 0 then return none
  let (nxt, nyt) := (cdiv (cdiv bx tx) gx, cdiv (cdiv by_ ty) gy)
  let (fr, fc) := fragNax (t % SIMD)
  let mut out := #[]
  for n in [0:N] do
    for ky in [0:nyt] do
      for kx in [0:nxt] do
        for yy in [0:ty] do
          for xx in [0:tx] do
            for dr in [0, 8] do
              let r := fr + dr
              let x := ((kx * gx + sx) * tx + xx) * pw + r % pw
              let y := ((ky * gy + sy) * ty + yy) * ph + r / pw
              for o in stepRange fc (cdiv O 16 * 16) 16 do
                for j in [0:4] do
                  out := out.push (o + j, x, y, n, x < W && y < H && o + j < O)
  return some out

def convLayoutFor (mode : LayoutMode) (O W H N nsg t : Nat) :
    Option (Array (Nat × Nat × Nat × Nat × Bool)) :=
  match mode with
  | .tile16Nax => convLayoutNax O W H N nsg t
  | .tile8 | .unmeasuredNax => convLayout O W H N nsg t

/-- `conv_sg_kinds`: whether some SIMD-group's positions are all inside W × H ("in"), all outside
("out") or both ("mixed"). -/
def convKindsFor (mode : LayoutMode) (O W H N nsg : Nat) : List String := Id.run do
  let mut kinds := []
  for sg in [0:nsg] do
    let mut (i, o) := (false, false)
    for t in [sg * SIMD:(sg + 1) * SIMD] do
      for (_, x, y, _, _) in (convLayoutFor mode O W H N nsg t).getD #[] do
        if x < W && y < H then i := true else o := true
    kinds := kinds ++ [if i && o then "mixed" else if i then "in" else "out"]
  return kinds

def convKinds (O W H N nsg : Nat) : List String := convKindsFor .tile8 O W H N nsg

section
variable (P : PPort)

/-- `read_conv`. -/
def readConv (j line : Nat) (p : Val) (sp : Sh) : TProg Conv := do
  let mut v : Array Int := #[]
  for (off, w) in (List.range 17).map (fun i => (4 * i, 32)) ++ [(68, 8), (72, 32)] do
    let (x, sx) ← ld P j line p off sp (.int w)
    if isSet sx then stp s!"convolution2d with an unknown descriptor (line {line})"
    v := v.push (sext w (← bitsOf x))
  let c : Conv := { dst := v.extract 0 4, src := v.extract 4 8, k := v.extract 8 10,
                    st := v.extract 12 14, dl := v.extract 14 16, mode := v[18]! }
  let m := (c.dst ++ c.k ++ c.st ++ c.dl).foldl min v[0]!
  if v[10]! != 0 || v[11]! != 0 || v[16]! != 1 || !(c.mode == 0 || c.mode == 1) || m ≤ 0 then
    stp s!"convolution2d descriptor {pyList v} (line {line})"
  pure c

/-- `_conv_layout_of`: thread `t`'s layout; stops when it is not known or a SIMD-group is of kind
`bad`. -/
def convLayoutOf (cv : Conv) (threads t line : Nat) (bad : Option String := none)
    (mode : LayoutMode := .tile8) :
    TProg (Array (Nat × Nat × Nat × Nat × Bool) × Bool) := do
  let d := cv.dst.map Int.toNat
  let lay := if threads % SIMD == 0 then convLayoutFor mode d[0]! d[1]! d[2]! d[3]! (threads / SIMD) t else none
  let msg := s!"convolution2d destination {pyList cv.dst} over {threads} threads (line {line})"
  match lay with
  | some l =>
    if bad.any (convKindsFor mode d[0]! d[1]! d[2]! d[3]! (threads / SIMD)).contains then stp msg
    else pure (l, mode != .unmeasuredNax)
  | none => stp msg

/-- `_conv_edge`: the SUSPECT finding, then the stop. -/
def convEdge {α : Type} (j line : Nat) (what : String) : TProg α := do
  P.edge j line what
  stp s!"convolution2d {what} (line {line})"

/-- The cooperative destination helpers, loads and stores of `convolution2d` (`_conv_make`). -/
def convCall (j : Nat) (c : Call) (nax : Bool := false) (convVerified : Bool := false) : TProg (Option (Val × Sh)) := do
  let a := c.args
  let S := c.shs
  let line := c.line
  let n := a.size
  let R (i : Nat) : TProg Nat := natOf a[i]!
  let hex := operand.hex
  let convMode (td : DT) : TProg LayoutMode := do
    if !nax then return .tile8
    if !convVerified then return .unmeasuredNax
    match ofMpp (← R (n - 3)), ofMpp (← R (n - 2)) with
    | some ta, some tw => pure (convNaxLayoutMode true ta tw td true)
    | _, _ => pure .unmeasuredNax
  if c.name.startsWith CONVCT then
    let what := (c.name.drop CONVCT.length).toString
    let helpers := [("data_size", 5), ("tensor_init", 6), ("tensor_num_elements", 6),
      ("tensor_elements", 4), ("tensor_get_coordinate", 10), ("tensor_is_valid_element", 8),
      ("tensor_destory", 3), ("tensor_copy", 7), ("tensor_move", 7)]
    if helpers.lookup what != some n then fb s!"tensor operation {c.name}"
    if what == "tensor_elements" then
      let some dt := ofMpp (← R 2) | stp s!"cooperative destination element type {hex (← R 2)} (line {line})"
      let i := (← R 1) &&& 0xFFFF
      return some (GroupEval.offsetPtr a[0]! (if i == 0xFFFF then 0 else i * dt.size), comb S[0]! S[1]!)
    if what == "tensor_destory" then return none
    let di := match what with
      | "tensor_init" => 1 | "tensor_copy" | "tensor_move" => 2 | _ => 0
    let cv ← readConv P j line a[di]! S[di]!
    let dt ← match ofMpp (← R (n - 4)) with
      | some d@(.f32) | some d@(.f16) | some d@(.bf16) | some d@(.i32) => pure d
      | _ => stp s!"cooperative destination element type {hex (← R (n - 4))} (line {line})"
    let mode ← convMode dt
    let (lay, exact) ← convLayoutOf cv (← R (n - 1)) c.tidx line none mode
    match what with
    | "data_size" =>
      return some (← intRes c.rty (lay.size * dt.size), if exact then {} else ({} : Sh).approx)
    | "tensor_num_elements" =>
      return some (← intRes c.rty lay.size, if exact then {} else ({} : Sh).approx)
    | "tensor_is_valid_element" =>
      let i ← R 2
      let sh := if exact then S[2]! else S[2]!.approx
      return some (← intRes c.rty (if (lay[i]?.map (·.2.2.2.2)).getD false then 1 else 0), sh)
    | "tensor_get_coordinate" =>
      let i ← R 2
      let ct := ofMpp (← R 5)
      let some (o, x, y, nn, _) := lay[i]? | stp s!"coordinate {i} of {lay.size} as type {hex (← R 5)} (line {line})"
      let ct ← match ct with
        | some d@(.i32) | some d@(.u32) | some d@(.i16) | some d@(.u16) => pure d
        | _ => stp s!"coordinate {i} of {lay.size} as type {hex (← R 5)} (line {line})"
      let sh := if exact then S[2]! else S[2]!.approx
      for (x, k) in [o, x, y, nn].zipIdx do
        st P j line a[4]! (k * ct.size) S[4]! ct.ty (← intRes ct.ty x) sh
      return none
    | "tensor_copy" | "tensor_move" =>
      for i in [0:lay.size] do
        let (v, sv) ← ld P j line a[1]! (i * dt.size) S[1]! dt.ty
        st P j line a[0]! (i * dt.size) S[0]! dt.ty (← copyable v) (if exact then sv else sv.approx)
      return none
    | _ => return none          -- tensor_init
  -- `_conv_load_store`
  let rest := (c.name.drop CONV.length).toString
  let ls? : Option (Bool × DT) := match rest.splitOn "_" with
    | ["cooperative", "destination", "tensor", ls, sp, t] =>
      if (ls == "load" || ls == "store") && (sp == "dv" || sp == "tg") then (ofName t).map (ls == "load", ·)
      else none
    | _ => none
  let some (load, tdt) := ls? | fb s!"tensor operation {c.name}"
  if n != (if load then 9 else 8) then fb s!"tensor operation {c.name}"
  let what := if load then "load" else "store"
  let cv ← readConv P j line a[0]! S[0]!
  if (← R 3) != 2 || (load && (← R 4) != 4) || !(ofMpp (← R (n - 4)) == some tdt) then
    stp s!"cooperative destination {what} of kind {← R 3}, rank or element type not modelled (line {line})"
  let desc ← readDesc P j line a[2]! S[2]!
  if desc.rank != 4 || !(desc.dt == tdt) then
    stp s!"cooperative destination {what} with a rank {desc.rank} {desc.dt.name} tensor (line {line})"
  let threads ← R (n - 1)
  let mode ← convMode tdt
  let (lay, exact) ← convLayoutOf cv threads c.tidx line (if load then some "out" else none) mode
  let d := cv.dst.map Int.toNat
  if !load && (convKindsFor mode d[0]! d[1]! d[2]! d[3]! (threads / SIMD)).contains "out" then
    convEdge P j line s!"cooperative store over {threads / SIMD} SIMD-groups, some holding no position of {pyList cv.dst}"
  let (ty, esz) := (tdt.ty, tdt.size)
  let sp := if exact then desc.sh else desc.sh.approx
  for ((o, x, y, nn, valid), i) in lay.zipIdx do
    let addr ← if valid then desc.addr #[o, x, y, nn] line [3] else pure none
    if load then
      let (v, sv) ← match addr with
        | none => do pure (← zero tdt, sp)
        | some ad => do P.ld j line (← ptrAt ad) sp ty
      st P j line a[1]! (i * esz) S[1]! ty (← copyable v) sv
    else if let some ad := addr then
      let (v, sv) ← ld P j line a[1]! (i * esz) S[1]! ty
      P.st j line (← ptrAt ad) sp ty (← copyable v) sv
  return none

end

/-- `_conv_run`: (activation, weights, destination) element types and whether the destination is
cooperative; none when the interpreter has no model (it stops at the call). -/
def convRun? (name : String) (nargs : Nat) : Option (DT × DT × DT × Bool) := do
  let pre := CONV ++ "run_"
  if !name.startsWith pre then none
  let toks := ((name.drop pre.length).toString).splitOn "_"
  let (coop, toks) := if toks.head? == some "cooperative" then (true, toks.drop 1) else (false, toks)
  let kind (t : String) : Bool := t == "dv" || t == "tg"
  let tok (t : String) : Bool := !t.isEmpty && t.toList.all fun ch => ch.isLower || ch.isDigit
  let (k1, t1, k2, t2, k3, t3) ← match toks with
    | [k1, t1, k2, t2, t3] => some (k1, t1, k2, t2, none, t3)
    | [k1, t1, k2, t2, k3, t3] => some (k1, t1, k2, t2, some k3, t3)
    | _ => none
  if !(kind k1 && kind k2 && tok t1 && tok t2 && tok t3 && k3.all kind) then none
  if coop != k3.isNone || nargs != (if coop then 8 else 9) then none
  pure (← ofName t1, ← ofName t2, ← ofName t3, coop)

section
variable (P : PPort)

/-- `_act_addr`: a batch past the extent reads from the element after the tensor's last one. -/
def actAddr (act : Desc) (idx : Array Int) (line : Nat) : TProg Int := do
  if idx[3]! < act.ext[3]! then
    let some a ← act.addr idx line | fb "an activation element outside its extents"
    return a
  let fin := (act.ext.zip act.strides).foldl (fun s (e, st) => s + (e - 1) * st) 0 + 1
  let some a ← act.addr (idx.set! 3 0) line | fb "an activation element outside its extents"
  return a + fin * act.dt.size

/-- `_conv_sum`: the values as stored for n < nb, o < ob over W × H (index `((n·H + y)·W + x)·ob
+ o`), the combined shadow of every input read, and binary64 reference values for `ShadowRun`. -/
def convSum (j : Nat) (cv : Conv) (off : Array Int) (act wt : Desc) (nb ob : Nat)
    (cvals : Std.HashMap (Nat × Nat × Nat × Nat) Val) (coop : Bool) (td : DT) (line : Nat) :
    TProg (Array Val × Sh × Array _root_.Float) := do
  let (W, H) := (cv.dst[1]!.toNat, cv.dst[2]!.toNat)
  if act.ext.foldl min act.ext[0]! ≤ 0 then stp s!"convolution2d with an empty tensor (line {line})"
  let (KX, KY) := (cv.k[0]!.toNat, cv.k[1]!.toNat)
  let lim := (List.range 3).map fun i => let (sz, e) := (cv.src[i]!, act.ext[i]!); if sz < 0 then e else min sz e
  let cb := lim[0]!.toNat
  if nb * H * W * max ob 1 * KX * KY * max cb 1 > 2 ^ 26 then
    stp s!"convolution2d of {pyList cv.dst} over {KX} x {KY} x {cb} taps: too large to model (line {line})"
  if nb * H * W * max ob 1 * KX * KY * max cb 1 > 2 ^ 20 then fb "a convolution2d too large for the finder"
  let integer := td.fk?.isNone
  if integer != act.dt.fk?.isNone || integer != wt.dt.fk?.isNone then
    fb "convolution2d of integer and float elements"
  let mut sh := comb act.sh wt.sh
  -- the activation rows and columns each tap reaches (none: outside, counts as 0)
  let axis (k nOut : Nat) (st dl o b : Int) : Array Int × Array (Array (Option Nat)) := Id.run do
    let idx : List (List Int) := (List.range k).map fun (kk : Nat) => (List.range nOut).map
      fun (y : Nat) => (y : Int) * st + (kk : Int) * dl + o - ((k / 2 : Nat) : Int) * dl
    let used := ((idx.flatten.filter fun v => 0 ≤ v && v < b).mergeSort (· ≤ ·)).eraseDups.toArray
    (used, (idx.map fun row => (row.map fun v => used.findIdx? (· == v)).toArray).toArray)
  let (ys, yi) := axis KY H cv.st[1]! cv.dl[1]! off[1]! lim[2]!
  let (xs, xi) := axis KX W cv.st[0]! cv.dl[0]! off[0]! lim[1]!
  let z ← zero td
  let za ← zero act.dt
  -- A[n][i][jx][c], the activations read
  let mut A : Array Val := #[]
  for n in [0:nb] do
    for y in ys do
      for x in xs do
        for c in [0:cb] do
          let (v, sv) ← P.ld j line (← ptrAt (← actAddr act #[c, x, y, n] line)) act.sh act.dt.ty
          A := A.push v
          sh := comb sh sv
  let mut Wv : Array Val := Array.replicate (KY * KX * cb * ob) (← zero wt.dt)
  for ky in [0:KY] do
    for kx in [0:KX] do
      for c in [0:cb] do
        for o in [0:min ob wt.ext[0]!.toNat] do
          let some ad ← wt.addr #[o, c, kx, ky] line [1, 2, 3] | fb "a weight outside its extents"
          let (v, sv) ← P.ld j line (← ptrAt ad) wt.sh wt.dt.ty
          Wv := Wv.set! (((ky * KX + kx) * cb + c) * ob + o) v
          sh := comb sh sv
  let ix (n y x o : Nat) : Nat := ((n * H + y) * W + x) * ob + o
  let size := nb * H * W * ob
  let cOf (n y x o : Nat) : Val := (cvals.get? (n, y, x, o)).getD z
  if integer then
    let iA ← A.mapM (intOf act.dt)
    let iW ← Wv.mapM (intOf wt.dt)
    let mut acc := Array.replicate size (0 : Int)
    if coop then
      for ((n, y, x, o), v) in cvals.toList do
        if n < nb && y < H && x < W && o < ob then acc := acc.set! (ix n y x o) (← intOf td v)
    for ky in [0:KY] do
      for kx in [0:KX] do
        for c in [0:cb] do
          for n in [0:nb] do
            for y in [0:H] do
              for x in [0:W] do
                let av := match yi[ky]![y]!, xi[kx]![x]! with
                  | some i, some jx => iA[((n * ys.size + i) * xs.size + jx) * cb + c]!
                  | _, _ => 0
                for o in [0:ob] do
                  acc := acc.modify (ix n y x o) (· + av * iW[((ky * KX + kx) * cb + c) * ob + o]!)
    if !coop then
      for ((n, y, x, o), v) in cvals.toList do
        if n < nb && y < H && x < W && o < ob then
          let cv ← intOf td v
          acc := acc.modify (ix n y x o) (· + cv)
    return (← acc.mapM (intRes td.ty), sh, Array.replicate size 0.0)
  let fl (v : Val) : TProg UInt64 := Float.flush .float <$> f32Of v
  let fA ← A.mapM fl
  let fW ← Wv.mapM fl
  let rA := A.map valToF64
  let rW := Wv.map valToF64
  let zero32 ← fl za
  let mut acc := Array.replicate size (0 : UInt64)
  let mut acc64 := Array.replicate size (0.0 : _root_.Float)
  if coop then
    for ((n, y, x, o), v) in cvals.toList do
      if n < nb && y < H && x < W && o < ob then
        acc := acc.set! (ix n y x o) (← fl v)
        acc64 := acc64.set! (ix n y x o) (valToF64 v)
  for ky in [0:KY] do
    for kx in [0:KX] do
      for c in [0:cb] do
        for n in [0:nb] do
          for y in [0:H] do
            for x in [0:W] do
              let (av, av64) := match yi[ky]![y]!, xi[kx]![x]! with
                | some i, some jx =>
                  let idx := ((n * ys.size + i) * xs.size + jx) * cb + c
                  (fA[idx]!, rA[idx]!)
                | _, _ => (zero32, 0.0)
              for o in [0:ob] do
                let widx := ((ky * KX + kx) * cb + c) * ob + o
                acc := acc.modify (ix n y x o) (fma32 av fW[widx]! ·)
                acc64 := acc64.modify (ix n y x o) (· + av64 * rW[widx]!)
  if !coop && !cvals.isEmpty then
    let one := Float.one .float
    for n in [0:nb] do
      for y in [0:H] do
        for x in [0:W] do
          for o in [0:ob] do
            let cmv := cOf n y x o
            let cm ← fl cmv
            acc := acc.modify (ix n y x o) (fma32 one · cm)
            acc64 := acc64.modify (ix n y x o) (· + valToF64 cmv)
  let some fk := td.fk? | fb "convolution2d destination"
  return (← acc.mapM (roundTo fk), sh, acc64)

end

section
variable (P : PPort)

/-- `_conv_impl` after `_uniform` (the caller checks that the whole threadgroup is there). -/
private def runConvProg (ta tw td : DT) (coop : Bool) (line : Nat) (ls : Array Lane)
    (nax : Bool := false) (convVerified : Bool := false) :
    TProg (Array (Val × _root_.Float)) := do
  let convMode := convNaxLayoutMode nax ta tw td convVerified
  let mut exact := (convExactFor nax).contains (ta, tw, td) && (convMode != .unmeasuredNax)
  let (ty, esz) := (td.ty, td.size)
  let operands (t : Lane) : TProg (Conv × Array Int × Array Desc × Sh) := do
    let (R, S) := (t.args, t.shs)
    let (k2, k4) := (← natOf R[2]!, ← natOf R[4]!)
    let k6 ← if coop then pure 2 else natOf R[6]!
    if k2 != 2 || k4 != 2 || k6 != 2 then
      stp s!"convolution2d with tensor descriptor kinds {k2}, {k4} (line {line})"
    let cv ← readConv P t.j line R[0]! S[0]!
    let mut (off, sh) : Array Int × Sh := (#[], {})
    for i in [0:2] do
      let (v, sv) ← ld P t.j line R.back! (4 * i) S.back! (.int 32)
      off := off.push (sext 32 (← bitsOf v))
      sh := comb sh sv
    let mut ds := #[]
    for i in (if coop then [1, 3] else [1, 3, 5]) do ds := ds.push (← readDesc P t.j line R[i]! S[i]!)
    pure (cv, off, ds, sh)
  let t0 := ls[0]!
  let (cv, off, ds, osh) ← operands t0
  let key (cv : Conv) (off : Array Int) (ds : Array Desc) := (cv.key, off.toList, (ds.map (·.key)).toList)
  for t in ls.extract 1 ls.size do
    let (c1, o1, d1, _) ← operands t
    if key c1 o1 d1 != key cv off ds then
      stp s!"convolution2d with operands that differ across the threadgroup (line {line})"
  let (act, wt) := (ds[0]!, ds[1]!)
  if act.rank != 4 || wt.rank != 4 || !(act.dt == ta) || !(wt.dt == tw) then
    stp s!"convolution2d with {act.dt.name} / {wt.dt.name} tensors of rank {act.rank} / {wt.rank} (line {line})"
  let d := cv.dst.map Int.toNat
  let (O, W, H, N) := (d[0]!, d[1]!, d[2]!, d[3]!)
  let mut sh := osh
  let mut places : Array (Lane × Val × Sh × Option (Nat × Nat × Nat × Nat)) := #[]
  let mut ob := O
  if coop then
    for t in ls do
      let (lay, ex) ← convLayoutOf cv ls.size t.tidx line none convMode
      exact := exact && ex
      for ((o, x, y, n, valid), i) in lay.zipIdx do
        places := places.push (t, GroupEval.offsetPtr t.args[5]! (i * esz), t.shs[5]!,
          if valid then some (n, y, x, o) else none)
  else
    let dst := ds[2]!
    let _ ← convLayoutOf cv ls.size 0 line none convMode
    if dst.rank != 4 || !(dst.dt == td) then
      stp s!"convolution2d into a rank {dst.rank} {dst.dt.name} tensor (line {line})"
    if (convKindsFor convMode O W H N (ls.size / SIMD)).contains "mixed" then
      convEdge P t0.j line s!"run into a tensor: tiles of {ls.size / SIMD} SIMD-groups straddle the edge of {pyList cv.dst}"
    if (List.range 3).any fun i => dst.ext[i + 1]! < cv.dst[i + 1]! then
      convEdge P t0.j line s!"run into a tensor of extents {pyList dst.ext} for dimensions {pyList cv.dst}"
    ob := (min cv.dst[0]! dst.ext[0]!).toNat
    for n in [0:N] do
      for y in [0:H] do
        for x in [0:W] do
          for o in [0:ob] do
            let some a ← dst.addr #[o, x, y, n] line | fb "a destination element outside its extents"
            places := places.push (t0, ← ptrAt a, dst.sh, some (n, y, x, o))
  let mut cvals : Std.HashMap (Nat × Nat × Nat × Nat) Val := {}
  if cv.mode == 1 then
    for (t, a, sp, idx) in places do
      if let some i := idx then
        let (v, sv) ← P.ld t.j line a sp ty
        cvals := cvals.insert i v
        sh := comb sh sv
  let (out, s, refs) ← convSum P t0.j cv off act wt N ob cvals coop td line
  sh := comb sh s
  if !exact then sh := sh.approx
  let mut pairs : Array (Val × _root_.Float) := #[]
  for (t, a, sp, idx) in places do
    match idx with
    | none => P.st t.j line a sp ty (← zero td) sh.approx
    | some (n, y, x, o) =>
      let idx1 := ((n * H + y) * W + x) * ob + o
      let ov := out[idx1]!
      pairs := pairs.push (ov, refs.getD idx1 0.0)
      P.st t.j line a sp ty ov sh
  return pairs

/-- A tensor operation that is no `run` (`make`). -/
private def anyCallProg (j : Nat) (c : Call) (nax : Bool := false)
    (coopVerified : Bool := false) (convVerified : Bool := false) : TProg (Option (Val × Sh)) :=
  if c.name.startsWith CONV || c.name.startsWith CONVCT then convCall P j c nax convVerified
  else call P j c nax coopVerified

end

end

/-- Execute `_do_run` (`matmul2d`) on `P : Port σ`. -/
def runMatmul {σ : Type} (P : Port σ) (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool)
    (line : Nat) (ls : Array Lane) : TM σ Unit :=
  ((runMatmulProg progPort ops slots v2 line ls P.nax P.naxCoopVerified).bind fun _ => pure ()).exec P

/-- Execute `matmul2d` and return `(gpuOutputVal, f64Reference)` pairs for `Nan.ShadowRun`. -/
def runMatmulWithRef {σ : Type} (P : Port σ) (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool)
    (line : Nat) (ls : Array Lane) : TM σ (Array (Val × _root_.Float)) :=
  (runMatmulProg progPort ops slots v2 line ls P.nax P.naxCoopVerified).exec P

/-- Execute `_conv_impl` (`convolution2d`) on `P : Port σ`. -/
def runConv {σ : Type} (P : Port σ) (ta tw td : DT) (coop : Bool) (line : Nat)
    (ls : Array Lane) : TM σ Unit :=
  ((runConvProg progPort ta tw td coop line ls P.nax P.naxConvVerified).bind fun _ => pure ()).exec P

/-- Execute `convolution2d` and return `(gpuOutputVal, f64Reference)` pairs for `Nan.ShadowRun`. -/
def runConvWithRef {σ : Type} (P : Port σ) (ta tw td : DT) (coop : Bool) (line : Nat)
    (ls : Array Lane) : TM σ (Array (Val × _root_.Float)) :=
  (runConvProg progPort ta tw td coop line ls P.nax P.naxConvVerified).exec P

/-- Execute a non-`run` tensor operation (`make`) on `P : Port σ`. -/
def anyCall {σ : Type} (P : Port σ) (j : Nat) (c : Call) : TM σ (Option (Val × Sh)) :=
  (anyCallProg progPort j c P.nax P.naxCoopVerified P.naxConvVerified).exec P

/-- `anyCall` preserves any invariant `I` and reflexive-transitive relation `R` preserved by `P`. -/
theorem anyCall_preserves {σ : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s))
    (j : Nat) (c : Call) (s : σ) (hs : I s) :
    ResPres I R s ((anyCall P j c).run s) :=
  TProg.exec_preserves I R hrefl htrans P hld hst hedge
    (anyCallProg progPort j c P.nax P.naxCoopVerified P.naxConvVerified) s hs

/-- `runMatmul` preserves any invariant `I` and reflexive-transitive relation `R` preserved by `P`. -/
theorem runMatmul_preserves {σ : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s))
    (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool) (line : Nat) (ls : Array Lane)
    (s : σ) (hs : I s) :
    ResPres I R s ((runMatmul P ops slots v2 line ls).run s) :=
  TProg.exec_preserves I R hrefl htrans P hld hst hedge
    ((runMatmulProg progPort ops slots v2 line ls P.nax P.naxCoopVerified).bind fun _ => pure ()) s hs

/-- `runConv` preserves any invariant `I` and reflexive-transitive relation `R` preserved by `P`. -/
theorem runConv_preserves {σ : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c)
    (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s))
    (ta tw td : DT) (coop : Bool) (line : Nat) (ls : Array Lane) (s : σ) (hs : I s) :
    ResPres I R s ((runConv P ta tw td coop line ls).run s) :=
  TProg.exec_preserves I R hrefl htrans P hld hst hedge
    ((runConvProg progPort ta tw td coop line ls P.nax P.naxConvVerified).bind fun _ => pure ()) s hs

end AIRLean.Sem.Tensor
