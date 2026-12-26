import AIRLean.Sem.GroupEval
import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat
import AIRLean.Sem.Shadow
import AIRLean.Sem.MemDefs

/-!
# Metal 4 tensor operations (`tests/sem_ref/tensorops.py`)

Model of tensor descriptors and MetalPerformancePrimitives `matmul2d`/`convolution2d` for `Sem.Finder`:
memory goes through `Port`, unmodelled cases return `Err.fallback`, and runtime stops return `Err.stop`.
Descriptors in thread memory: `+0` i64 base, `+8` i16 rank, `+10` i8 dtype, `+11` i8 space,
`+12` i8 flags, `+13` i8 idxBytes, `+16` extents then strides (optional multiplane tail).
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

def DT.size (d : DT) : Nat := max 1 (d.bits / 8)

def DT.fk? : DT → Option FKind
  | .f32 => some .float | .f16 => some .half | .bf16 => some .bfloat | _ => none

def DT.ty (d : DT) : Ty := match d.fk? with
  | some k => .float k | none => .int (d.size * 8)

def DT.signed : DT → Bool
  | .i8 | .i16 | .i32 | .int4b | .int2b => true | _ => false

def DT.isPackedFloat : DT → Bool
  | .fp8e4m3 | .fp8e5m2 | .fp4e2m1 => true | _ => false

private def dtTable : List (DT × String × Nat × Option Nat × List String) :=
  [(.f32, "f32", 0, some 0x10000020, ["f32"]), (.f16, "f16", 1, some 0x10000010, ["f16"]),
   (.bf16, "bf16", 2, some 0x90000010, ["b16", "bf"]), (.i8, "i8", 3, some 0x20000008, ["i8"]),
   (.u8, "u8", 4, some 8, ["ui8"]), (.i16, "i16", 5, some 0x20000010, []),
   (.u16, "u16", 6, some 16, []), (.i32, "i32", 7, some 0x20000020, ["i32"]),
   (.u32, "u32", 8, some 32, []), (.int2b, "int2b", 16, none, []),
   (.uint2b, "uint2b", 17, none, []), (.int4b, "int4b", 20, none, []),
   (.uint4b, "uint4b", 21, none, []), (.fp4e2m1, "fp4e2m1", 22, some 0x10000004, ["fp4e2m1"]),
   (.fp8e4m3, "fp8e4m3", 25, some 0x10000008, ["fp8e4m3"]),
   (.fp8e5m2, "fp8e5m2", 26, some 0x90000008, ["fp8e5m2"]),
   (.ue8m0, "ue8m0", 27, some 0x50000008, [])]

/-- The interpreter's names (its stop texts print them). -/
def DT.name (d : DT) : String := ((dtTable.find? (·.1 == d)).map (·.2.1)).getD ""
/-- `TENSOR_DTYPE`: the element type code of `air.init_strided_private_tensor` (measured on Metal 4.1). -/
def ofCode (c : Nat) : Option DT := (dtTable.find? (·.2.2.1 == c)).map (·.1)
def DT.code (d : DT) : Nat := ((dtTable.find? (·.1 == d)).map (·.2.2.1)).getD 0
/-- `MPP_DTYPE`: MetalPerformancePrimitives data type codes. -/
def ofMpp (c : Nat) : Option DT := (dtTable.find? (·.2.2.2.1 == some c)).map (·.1)
/-- `NAME_DTYPE`: type tokens of the function names. -/
def ofName (s : String) : Option DT := (dtTable.find? (·.2.2.2.2.contains s)).map (·.1)

/-- `EXACT_TYPES`: (left, right, destination) of `matmul2d` bit-exact on Apple9. -/
def exactTypes : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.f16, .f16, .f32), (.f16, .f16, .f16), (.bf16, .bf16, .f32),
   (.bf16, .bf16, .bf16), (.f32, .f16, .f32), (.f16, .f32, .f32),
   (.f32, .bf16, .f32), (.bf16, .f32, .f32), (.f16, .bf16, .f32), (.bf16, .f16, .f32),
   (.i8, .i8, .i32), (.u8, .u8, .i32)]

/-- `exactTypesNax`: (left, right, destination) of `matmul2d` bit-exact on NAX GPUs. -/
def exactTypesNax : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.bf16, .bf16, .bf16), (.f32, .f16, .f32), (.f16, .f32, .f32),
   (.f32, .bf16, .f32), (.bf16, .f32, .f32), (.i8, .i8, .i32), (.u8, .u8, .i32)]

def exactTypesFor (nax : Bool) : List (DT × DT × DT) := if nax then exactTypesNax else exactTypes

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

/-- `layout`: (row, col) of each element of thread `t` in an `R × C` operand over `nsg` SIMD-groups,
and whether the grid is MEASURED. -/
def layout (R C nsg t : Nat) : Option (Array (Nat × Nat) × Bool) :=
  let g := if nsg == 1 then some (1, 1) else grids.lookup (R, C, nsg)
  let (gr, gc) := g.getD (guessGrid R C nsg)
  if gr == 0 || gc == 0 || R % (8 * gr) != 0 || C % (8 * gc) != 0 || gr * gc != nsg then none
  else
    let (sr, sc) := ((t / SIMD) / gc, (t / SIMD) % gc)
    let (fr, fc) := frag (t % SIMD)
    let out := (stepRange sr (R / 8) gr).foldl (fun acc br =>
      (stepRange sc (C / 8) gc).foldl (fun acc bc =>
        acc.push (br * 8 + fr, bc * 8 + fc) |>.push (br * 8 + fr, bc * 8 + fc + 1)) acc) #[]
    some (out, g.isSome)

/-- NAX (Apple10+) 16×16 tile base fragment offset `(fr, fc)` for `lane ∈ [0, 32)`. -/
def fragNax (lane : Nat) : Nat × Nat :=
  let q := lane >>> 2
  ((q &&& 4) + (lane >>> 1) % 4, (q &&& 2) * 4 + (lane &&& 1) * 4)

/-- `GRIDS_NAX`: (rows, cols, SIMD-groups) → (grid rows, grid cols) on Apple10 NAX 16×16 tiles. -/
def gridsNax : List ((Nat × Nat × Nat) × (Nat × Nat)) :=
  [((16, 32, 2), (1, 2)), ((32, 16, 2), (2, 1)), ((32, 32, 2), (2, 1)),
   ((32, 64, 2), (1, 2)), ((64, 32, 2), (2, 1)), ((64, 64, 2), (2, 1)),
   ((16, 64, 4), (1, 4)), ((64, 16, 4), (4, 1)), ((32, 32, 4), (2, 2)),
   ((32, 64, 4), (2, 2)), ((64, 32, 4), (2, 2)), ((64, 64, 4), (2, 2)),
   ((32, 64, 8), (2, 4)), ((64, 32, 8), (2, 4)), ((64, 64, 8), (2, 4)),
   ((64, 128, 8), (2, 4)), ((128, 64, 8), (4, 2))]

/-- NAX 16×16 cooperative tensor layout: per-slot `Option (row, col)` and whether MEASURED. -/
def layoutNax (R C nsg t : Nat) : Option (Array (Option (Nat × Nat)) × Bool) :=
  if R == 0 || C == 0 || R % 16 != 0 || C % 16 != 0 || nsg == 0 then none
  else
    let g := if nsg == 1 then some (1, 1) else gridsNax.lookup (R, C, nsg)
    let (gr, gc) := g.getD (guessGrid (R / 16) (C / 16) nsg)
    if gr == 0 || gc == 0 || gr * gc != nsg then none
    else
      let (rb, cb) := (R / 16, C / 16)
      let cap := cdiv rb gr * cdiv cb gc * 8
      let (sr, sc) := ((t / SIMD) / gc, (t / SIMD) % gc)
      let (fr, fc) := fragNax (t % SIMD)
      let valid := (stepRange sr rb gr).foldl (fun acc br =>
        (stepRange sc cb gc).foldl (fun acc bc =>
          #[0, 8].foldl (fun acc dr =>
            #[0, 1, 2, 3].foldl (fun acc dc =>
              acc.push (some (br * 16 + fr + dr, bc * 16 + fc + dc))) acc) acc) acc) #[]
      some (if valid.size < cap then valid ++ Array.replicate (cap - valid.size) none else valid, g.isSome)

/-- Cooperative tensor tiling mode selected by hardware (`nax`) and operand dtypes. -/
inductive LayoutMode where
  | tile8 | tile16Nax | unmeasuredNax
  deriving BEq, Repr, Inhabited

/-- Layout mode for `cooperative_tensor_num_elements`, carrying `(op, lt, rt)` without `dt`. -/
def naxNumElemMode (nax : Bool) (op : Nat) (lt rt : DT) (verified : Bool := true) : LayoutMode :=
  if !nax then .tile8
  else if !verified || op > 2 then .unmeasuredNax
  else match (lt, rt) with
    | (.f16, .f16) | (.bf16, .bf16) | (.f16, .bf16) | (.bf16, .f16) | (.i8, .i8) | (.u8, .u8) => .tile16Nax
    | (.fp8e4m3, .fp8e4m3) | (.fp8e5m2, .fp8e5m2) | (.fp4e2m1, .fp4e2m1) =>
      if op == 2 then .tile16Nax else .unmeasuredNax
    | (.f32, .f32) | (.f32, .f16) | (.f16, .f32) | (.f32, .bf16) | (.bf16, .f32) => .tile8
    | _ => .unmeasuredNax

def naxLayoutMode (nax : Bool) (op : Nat) (lt rt dt : DT) (verified : Bool := true) : LayoutMode :=
  if !nax then .tile8
  else
    let dtOk : Bool := match lt, rt with
      | .f16, .f16 => dt == .f32 || dt == .f16
      | .bf16, .bf16 => dt == .f32 || dt == .bf16
      | .i8, .i8 | .u8, .u8 => dt == .i32
      | _, _ => dt == .f32
    if dtOk then naxNumElemMode true op lt rt verified else .unmeasuredNax

/-- `convolution2d` cooperative destination NAX layout mode. -/
def convNaxLayoutMode (nax : Bool) (ta tw td : DT) (verified : Bool := true) : LayoutMode :=
  if !nax then .tile8
  else if !verified then .unmeasuredNax
  else match (ta, tw, td) with
    | (.f16, .f16, .f32) | (.f16, .f16, .f16) | (.bf16, .bf16, .f32) | (.bf16, .bf16, .bf16)
    | (.i8, .i8, .i32) | (.u8, .i8, .i32) | (.u8, .u8, .i32) | (.i8, .u8, .i32) => .tile16Nax
    | (.f32, .f32, .f32) => .tile8
    | _ => .unmeasuredNax

/-- Dispatch cooperative tensor layout according to `LayoutMode`. -/
def layoutFor (mode : LayoutMode) (R C nsg t : Nat) : Option (Array (Option (Nat × Nat)) × Bool) :=
  match mode with
  | .tile8 => (layout R C nsg t).map fun (l, ex) => (l.map some, ex)
  | .tile16Nax => layoutNax R C nsg t
  | .unmeasuredNax => (layout R C nsg t).map fun (l, _) => (l.map some, false)

/-- `_index`: the tensor index (innermost first) of logical (row, col). -/
def index (rc : Nat × Nat) (trans : Bool) : Array Int := if trans then #[rc.1, rc.2] else #[rc.2, rc.1]

/-! ## Outcomes and memory -/

inductive Err where
  | fallback (why : String)
  | stop (what : String)
  deriving Inhabited

abbrev TM (σ α : Type) := EStateM Err σ α
def fb {m : Type → Type} [MonadExceptOf Err m] {α : Type} (why : String) : m α := throw (.fallback why)
def stp {m : Type → Type} [MonadExceptOf Err m] {α : Type} (what : String) : m α := throw (.stop what)

/-- Memory port (`ld`, `st`, `edge`) and NAX verification flags for tensor execution. -/
structure Port (σ : Type) where
  ld : Nat → Nat → Val → Sh → Ty → TM σ (Val × Sh)
  st : Nat → Nat → Val → Sh → Ty → Val → Sh → TM σ Unit
  edge : Nat → Nat → String → TM σ Unit
  nax : Bool := false
  naxCoopVerified : Bool := false
  naxConvVerified : Bool := false

/-- Free-monad program over the three `Port` primitives (`ld`, `st`, `edge`). -/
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
  tryCatch m h := match m with | .throw e => h e | other => other

private abbrev execStep {σ α β : Type} (step : EStateM.Result Err σ β)
    (f : β → σ → EStateM.Result Err σ α) : EStateM.Result Err σ α :=
  match step with | .ok r s' => f r s' | .error e s' => .error e s'

/-- Tail-recursive execution of a `TProg` on any `Port σ`. -/
def TProg.exec {σ α : Type} (P : Port σ) : TProg α → TM σ α
  | .pure a, s => .ok a s
  | .throw e, s => .error e s
  | .ld j l p sp ty k, s => execStep (P.ld j l p sp ty s) fun r s' => TProg.exec P (k r) s'
  | .st j l p sp ty v sv k, s => execStep (P.st j l p sp ty v sv s) fun r s' => TProg.exec P (k r) s'
  | .edge j l w k, s => execStep (P.edge j l w s) fun r s' => TProg.exec P (k r) s'

/-- State-invariant and preorder-monotonicity outcome of an `EStateM` execution. -/
def ResPres {σ α : Type} (I : σ → Prop) (R : σ → σ → Prop) (s : σ) :
    EStateM.Result Err σ α → Prop
  | .ok _ s' | .error _ s' => I s' ∧ R s s'

private theorem execBindOk {σ α β : Type} {I : σ → Prop} {R : σ → σ → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) {s : σ} {step : EStateM.Result Err σ β}
    {f : β → σ → EStateM.Result Err σ α} (h1 : ResPres I R s step)
    (hcont : ∀ r s', I s' → ResPres I R s' (f r s')) : ResPres I R s (execStep step f) := by
  cases step with
  | error _ _ => exact h1
  | ok r s' =>
    dsimp only [execStep]
    have h2 := hcont r s' h1.1
    cases hres : f r s' with
    | ok _ s'' => rw [hres] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩
    | error _ s'' => rw [hres] at h2; exact ⟨h2.1, htrans s s' s'' h1.2 h2.2⟩

/-- Universal state-invariant and preorder-monotonicity preservation for `TProg.exec`. -/
theorem TProg.exec_preserves {σ α : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c) (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s)) :
    ∀ (prog : TProg α) (s : σ), I s → ResPres I R s ((prog.exec P).run s)
  | .pure _, s, hs | .throw _, s, hs => ⟨hs, hrefl s hs⟩
  | .ld j l p sp ty k, s, hs =>
    execBindOk (f := fun r s' => TProg.exec P (k r) s') htrans (hld j l p sp ty s hs)
      fun r s' => exec_preserves I R hrefl htrans P hld hst hedge (k r) s'
  | .st j l p sp ty v sv k, s, hs =>
    execBindOk (f := fun r s' => TProg.exec P (k r) s') htrans (hst j l p sp ty v sv s hs)
      fun r s' => exec_preserves I R hrefl htrans P hld hst hedge (k r) s'
  | .edge j l w k, s, hs =>
    execBindOk (f := fun r s' => TProg.exec P (k r) s') htrans (hedge j l w s hs)
      fun r s' => exec_preserves I R hrefl htrans P hld hst hedge (k r) s'

private structure PPort where
  ld : Nat → Nat → Val → Sh → Ty → TProg (Val × Sh)
  st : Nat → Nat → Val → Sh → Ty → Val → Sh → TProg Unit
  edge : Nat → Nat → String → TProg Unit

private def progPort : PPort where
  ld j l p sp ty := .ld j l p sp ty .pure
  st j l p sp ty v sv := .st j l p sp ty v sv .pure
  edge j l w := .edge j l w .pure

section

@[inline] def comb (a b : Sh) : Sh := a.join b
@[inline] def isSet (s : Sh) : Bool := !s.isExact || s.bad.isSome
@[inline] private def exactSh (exact : Bool) (s : Sh := {}) : Sh := if exact then s else s.approx

def bitsOf : Val → TProg UInt64
  | .int _ b => pure b | _ => fb "a tensor operand that is no integer"

def natOf (v : Val) : TProg Nat := (·.toNat) <$> bitsOf v

def sext (w : Nat) (b : UInt64) : Int :=
  let x := b.toNat % 2 ^ w
  if x ≥ 2 ^ (w - 1) then (x : Int) - 2 ^ w else x

def i32Of (v : Val) : TProg Int := sext 32 <$> bitsOf v

/-- The interpreter's integer address of a pointer (`Ptr.toAddr?`), 0 for null. -/
def addrOf : Val → TProg Int
  | .ptr _ p => match Ptr.toAddr? p with
    | some a => pure a.toNat | none => fb "a tensor pointer without an address"
  | .int _ b => pure b.toNat
  | _ => fb "a tensor pointer operand"

def pyList (xs : Array Int) : String := "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

def idxBitsOf : String → Option Nat
  | "i8" => some 8 | "i16" => some 16 | "i32" => some 32 | "i64" => some 64 | _ => none

def signedOf : String → Option Bool
  | "s" => some true | "u" => some false | _ => none

def spaceOf : String → Option Nat
  | "global" => some 1 | "constant" => some 2 | "local" => some 3 | "private" => some 0 | _ => none

def idxInt (w : Nat) (signed : Bool) (b : UInt64) : Int :=
  if signed then sext w b else if w ≥ 64 then (b.toNat : Int) else ((b.toNat % 2 ^ w : Nat) : Int)

def isNullPtr : Val → Bool
  | .ptr _ p => p.alloc == 0 && p.off == 0 | .int _ b => b == 0 | _ => false

private def stripSplit? (pre name : String) : Option (List String) :=
  if name.startsWith pre then some ((name.drop pre.length).toString.splitOn ".") else none

def parseInitTensor? (name : String) : Option (Nat × Nat) := do
  let [i, s] ← stripSplit? "air.init_strided_private_tensor." name | none
  pure (← idxBitsOf i, ← spaceOf s)

def parseGetExtent? (name : String) : Option Nat :=
  let pre := "air.get_extent_private_tensor."
  if name.startsWith pre then idxBitsOf (name.drop pre.length).toString else none

def parseSliceTensor? (name : String) : Option (Bool × Nat) := do
  let [g, i] ← stripSplit? "air.slice_private_tensor_private_tensor." name | none
  pure (← signedOf g, ← idxBitsOf i)

def parseDataPtrTensor? (name : String) : Option (Bool × Nat × Nat) := do
  let [g, i, s] ← stripSplit? "air.get_data_pointer_private_tensor." name | none
  pure (← signedOf g, ← idxBitsOf i, ← spaceOf s)

def parseLoadStoreTensor? (pre name : String) : Option (Bool × Nat × Nat) := do
  let g :: i :: s :: _ :: _ ← stripSplit? pre name | none
  pure (← signedOf g, ← idxBitsOf i, ← spaceOf s)

/-- Check that shifting a tensor descriptor base stays in `[0, 2^64)` and preserves `Ptr.ofAddr` slot identity. -/
def sliceBaseOk (oldBase newBase : Int) : Bool :=
  if oldBase < 0 || oldBase ≥ 2 ^ 64 || newBase < 0 || newBase ≥ 2 ^ 64 then false
  else
    let oldPtr := Ptr.ofAddr (UInt64.ofNat oldBase.toNat)
    let newPtr := Ptr.ofAddr (UInt64.ofNat newBase.toNat)
    if oldPtr.alloc ≥ firstId then newPtr.alloc == oldPtr.alloc else newPtr.alloc < firstId

def ptrAt (a : Int) (sp : Nat := 1) : TProg Val :=
  if a < 0 || a ≥ 2 ^ 64 then fb "a tensor address outside 64 bits"
  else pure (.ptr sp (Ptr.ofAddr a.toNat.toUInt64))

private def checkDescTypeRank (code rank : Nat) (baseAddr : Int) (msg : String) : TProg DT := do
  let some dt := ofCode code | stp msg
  if !(rank ≤ 8 && (0 < rank || baseAddr == 0)) then stp msg
  pure dt

private def checkAlignedBits (totalBits : Int) (msg : String) : TProg Int :=
  if totalBits % 8 != 0 then stp msg else pure (totalBits / 8)

private def checkDiv (x bs : Int) (msg : String) : TProg Int :=
  if x % bs != 0 then stp msg else pure (x / bs)

private def checkI32Range (b : Int) (msg : String) : TProg Unit :=
  if !(-(2 ^ 31) ≤ b && b < 2 ^ 31) then stp msg else pure ()

private def checkBaseShift (base byteOff : Int) (line : Nat) (what : String)
    (i32Msg? : Option String := none) : TProg Int := do
  if let some m := i32Msg? then checkI32Range byteOff m
  let nb := base + byteOff
  if !sliceBaseOk base nb then fb s!"{what} escapes allocation pointer window (line {line})"
  pure nb

private def resolveNaxMode (nax verified : Bool) (k : TProg LayoutMode) : TProg LayoutMode :=
  if !nax then pure .tile8 else if !verified then pure .unmeasuredNax else k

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

private def normIdxBytes (ib : Nat) : Nat := if ib == 1 || ib == 2 || ib == 4 || ib == 8 then ib else 4

private def readIdxVec (j line : Nat) (p : Val) (sp : Sh) (off0 step count idxBits : Nat)
    (signed : Bool) (sh0 : Sh) : TProg (Array Int × Sh) := do
  let mut sh := sh0
  let mut xs : Array Int := #[]
  for i in [0:count] do
    let (v, si) ← ld P j line p (off0 + step * i) sp (.int idxBits)
    xs := xs.push (idxInt idxBits signed (← bitsOf v))
    sh := comb sh si
  pure (xs, sh)

/-- `read_desc`: the descriptor at `p` (shadow `sp`) in thread `j`'s memory. -/
def readDesc (j line : Nat) (p : Val) (sp : Sh) : TProg Desc := do
  let (b, s1) ← ld P j line p 0 sp (.int 64)
  let (r, s2) ← ld P j line p 8 sp (.int 16)
  let (code, s3) ← ld P j line p 10 sp (.int 8)
  let (space, _) ← ld P j line p 11 sp (.int 8)
  let (flags, s4) ← ld P j line p 12 sp (.int 8)
  let (ibv, s4b) ← ld P j line p 13 sp (.int 8)
  let (rank, baseNat, idxBytes) := (← natOf r, (← bitsOf b).toNat, normIdxBytes (← natOf ibv))
  let dt ← checkDescTypeRank (← natOf code) rank baseNat
    s!"tensor descriptor without a known element type or rank (line {line})"
  let sh0 := comb (comb (comb (comb (comb sp s1) s2) s3) s4) s4b
  let (xs, sh1) ← readIdxVec P j line p sp 16 idxBytes (2 * rank) (8 * idxBytes) true sh0
  let mut (scaleBase, blockSize, scaleDt, sh) : Int × Nat × Option DT × Sh := (0, 0, none, sh1)
  if (← natOf flags) == 1 then
    let tail := (16 + 2 * idxBytes * rank : Int)
    let (sb, s5) ← ld P j line p tail sp (.int 64)
    let (bs, s6) ← ld P j line p (tail + 8) sp (.int 32)
    let (sc, s7) ← ld P j line p (tail + 12) sp (.int 8)
    (scaleBase, blockSize, scaleDt) := ((← bitsOf sb).toNat, ← natOf bs, ofCode (← natOf sc))
    sh := comb (comb (comb sh s5) s6) s7
  pure { base := baseNat, rank, dt, space := (← natOf space),
         ext := xs.extract 0 rank, strides := xs.extract rank (2 * rank), sh,
         scaleBase, blockSize, scaleDt, idxBytes }

/-- `write_desc`. -/
def writeDesc (j line : Nat) (p : Val) (sp : Sh) (d : Desc) : TProg Unit := do
  let (sv, ib) := (d.sh, normIdxBytes d.idxBytes)
  let idxBits := 8 * ib
  let put (off : Int) (w : Nat) (x : Int) : TProg Unit :=
    st P j line p off sp (.int w) (.int w (UInt64.ofNat (x % (2 ^ w : Int)).toNat)) sv
  for (off, w, x) in [(0, 64, d.base), (8, 16, d.rank), (10, 8, d.dt.code), (11, 8, d.space),
                      (12, 8, if d.isMultiplane then 1 else 0), (13, 8, ib)] do put off w x
  for (x, i) in (d.ext ++ d.strides).zipIdx do put (16 + ib * i) idxBits x
  if d.isMultiplane then
    let tail := (16 + 2 * ib * d.rank : Int)
    for (off, w, x) in [(tail, 64, d.scaleBase), (tail + 8, 32, d.blockSize),
                        (tail + 12, 8, (d.scaleDt.map (·.code)).getD 0xFF)] do put off w x

end

private def Desc.scaleStride (d : Desc) (dim line : Nat) (ctx : String) : TProg Int :=
  if dim == 0 then pure 1
  else let s := d.strides.getD dim 0; checkDiv s d.blockSize
    s!"{ctx} with dim-{dim} stride {s} not divisible by block size {d.blockSize} (line {line})"

/-- `_addr`: element address at `idx`, `none` outside extents (`free` dims unchecked). -/
def Desc.addr (d : Desc) (idx : Array Int) (line : Nat) (free : List Nat := []) : TProg (Option Int) := do
  let mut off : Int := 0
  for h : i in [0:idx.size] do
    let x := idx[i]
    if !(0 ≤ x && x < d.ext.getD i 0) && !free.contains i then return none
    off := off + x * d.strides.getD i 0
  let totalBits := off * d.dt.bits
  let b ← checkAlignedBits totalBits
    s!"sub-byte tensor element at non-byte-aligned bit offset {totalBits} (line {line})"
  some <$> checkBaseShift d.base b line "tensor element address"
    (some s!"tensor element offset beyond 2^31 bytes: address width not measured (line {line})")

/-- Scale-plane address for a multi-plane `tensor_blockwise` descriptor (plane 1). -/
def Desc.scaleAddr (d : Desc) (idx : Array Int) (line : Nat) : TProg (Option Int) := do
  let some sdt := d.scaleDt | stp s!"scale-plane access on single-plane tensor (line {line})"
  if d.blockSize == 0 then stp s!"scale-plane access with zero block size (line {line})"
  let bs : Int := d.blockSize
  let e0 := d.ext.getD 0 0
  let lim0 ← checkDiv e0 bs s!"scale-plane access with dim-0 extent {e0} not divisible by block size {bs} (line {line})"
  let mut off : Int := 0
  for h : i in [0:idx.size] do
    let x := idx[i]
    if !(0 ≤ x && x < if i == 0 then lim0 else d.ext.getD i 0) then return none
    off := off + x * (← d.scaleStride i line "scale-plane access")
  some <$> checkBaseShift d.scaleBase (off * sdt.size) line "tensor scale-plane address"
    (some s!"tensor scale-plane offset beyond 2^31 bytes (line {line})")

/-! ## Values -/

def f32Of : Val → TProg UInt64
  | .flt k b =>
    let x := match k with
      | .float => b | .bfloat => b <<< 16 | k => Float.cvtR k .float (Float.roundE .float) b
    if Float.isNaN .float x then fb "a NaN tensor element" else pure x
  | _ => fb "a tensor element that is no float"

def copyable : Val → TProg Val
  | v@(.flt k b) =>
    if Float.isNaN k b || (k == .bfloat && Float.isSub k b) then fb "a NaN or denormal tensor element"
    else pure v
  | v => pure v

def intOf (d : DT) : Val → TProg Int
  | .int w b => pure (if d.signed then sext w b else (b.toNat % 2 ^ w : Nat))
  | _ => fb "a tensor element that is no integer"

def roundTo (k : FKind) (x : UInt64) : TProg Val :=
  if Float.isNaN .float x then fb "a NaN tensor result" else
  match k with
  | .float => pure (.flt .float x)
  | k => pure (.flt k (Float.cvtR .float k (Float.roundE k) x))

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
  let bad := s!"cooperative tensor of operand {op} with m, n, k = {m}, {n}, {k} (line {line})"
  let some (r, c, tr') := dims | stp bad
  if (op < 2 && dynamic k) || min m n ≤ 0 then stp bad
  let code ← natOf a[match op with | 0 => types.1 | 1 => types.2.1 | _ => types.2.2]!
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

def operandMode (a : Array Val) (types : Nat × Nat × Nat) (nax : Bool) (verified : Bool := false) : TProg LayoutMode :=
  resolveNaxMode nax verified do
    let op ← natOf a[0]!
    match ofMpp (← natOf a[types.1]!), ofMpp (← natOf a[types.2.1]!), ofMpp (← natOf a[types.2.2]!) with
    | some lt, some rt, some dt => pure (naxLayoutMode true op lt rt dt true)
    | _, _, _ => pure .unmeasuredNax

def layoutOf (R C nsg t line : Nat) (mode : LayoutMode := .tile8) :
    TProg (Array (Option (Nat × Nat)) × Bool) :=
  match layoutFor mode R C nsg t with
  | some p => pure p
  | none => stp s!"cooperative tensor of {R} x {C} over {nsg} SIMD-groups (line {line})"

def scopeIndex (lane tidx nsg : Nat) : Nat := if nsg == 1 then lane else tidx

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

def mmHelpers : List (String × Nat) :=
  [("cooperative_tensor_init", 13), ("cooperative_tensor_data_size", 12),
   ("cooperative_tensor_num_elements", 12), ("cooperative_tensor_get_element_pointer", 13),
   ("cooperative_tensor_is_valid_element", 14), ("cooperative_tensor_get_coordinate", 16)]

def MM : String := "__tensorops_impl_matmul2d_op_"

def prefixes : List String :=
  [MM, "__tensorops_impl_convolution2d_op_", "__tensorops_impl_conv2d_cooperative_destination_",
   "air.get_descriptor_size_tensor", "air.init_strided_private_tensor",
   "air.get_extent_private_tensor", "air.get_stride_private_tensor",
   "air.get_stride_bytes_private_tensor", "air.is_null_private_tensor",
   "air.slice_private_tensor_private_tensor", "air.get_data_pointer_private_tensor",
   "air.load_private_tensor", "air.store_private_tensor", "air.pack.f.pn", "air.unpack.f.pn"]

def isTensor (name : String) : Bool := prefixes.any (name.startsWith ·)

private def ctLoadStoreWith? (pfx : List String) (rest : String) : Option (Bool × DT) :=
  let parts := rest.splitOn "_"
  if parts.take pfx.length == pfx then
    match parts.drop pfx.length with
    | [ls, sp, t] =>
      if (ls == "load" || ls == "store") && (sp == "dv" || sp == "tg") then (ofName t).map (ls == "load", ·)
      else none
    | _ => none
  else none

/-- `cooperative_tensor_(load|store)_(dv|tg)_<type>`: (load, element type). -/
def ctLoadStore? (rest : String) : Option (Bool × DT) := ctLoadStoreWith? ["cooperative", "tensor"] rest

private def coordDt (code : Nat) (errMsg : String) : TProg DT :=
  match ofMpp code with
  | some d@(.i32) | some d@(.u32) | some d@(.i16) | some d@(.u16) => pure d
  | _ => stp errMsg

section
variable (P : PPort)

def zero (d : DT) : TProg Val := match d.fk? with
  | some k => pure (.flt k 0) | none => intRes d.ty 0

def zeroOfTy : Ty → TProg Val
  | .int w => pure (.int w 0)
  | .float k => pure (.flt k 0)
  | .vec n elem => (.vec <| Array.replicate n ·) <$> zeroOfTy elem
  | _ => fb "unsupported tensor zero type"

def scalarValTy : Val → TProg Ty
  | .int w _ => pure (.int w) | .flt k _ => pure (.float k)
  | _ => fb "unsupported scalar value in tensor store"

def valTy : Val → TProg Ty
  | .vec xs => do
    let some x0 := xs[0]? | fb "empty vector in tensor store"
    pure (.vec xs.size (← scalarValTy x0))
  | v => match v with
    | .int w _ => pure (.int w) | .flt k _ => pure (.float k)
    | _ => fb "unsupported value in tensor store"

private def readTensorIdxAddr (j line : Nat) (desc : Desc) (idxPtr : Val) (idxSh : Sh)
    (idxBits : Nat) (signed : Bool) (plane : Nat) (sh0 : Sh) :
    TProg (Array Int × Option Int × Sh) := do
  let (idx, sh) ← readIdxVec P j line idxPtr idxSh 0 (idxBits / 8) desc.rank idxBits signed sh0
  let addr? ← if plane == 0 then desc.addr idx line else desc.scaleAddr idx line
  pure (idx, addr?, sh)

private def writeCoords (j line : Nat) (outPtr : Val) (outSh : Sh) (ct : DT)
    (coords : List Int) (sh : Sh) : TProg Unit :=
  for (x, k) in coords.zipIdx do st P j line outPtr (k * ct.size) outSh ct.ty (← intRes ct.ty x) sh

private def transferCoopElem (j line : Nat) (load : Bool) (dt : DT) (store : Val) (storeSh : Sh)
    (i : Nat) (sp : Sh) (addr : Option Int) : TProg Unit := do
  let ty := dt.ty
  if load then
    let (v, sv) ← match addr with
      | none => pure (← zero dt, sp)
      | some x => P.ld j line (← ptrAt x) sp ty
    st P j line store (i * dt.size) storeSh ty (← copyable v) sv
  else if let some x := addr then
    let (v, sv) ← ld P j line store (i * dt.size) storeSh ty
    P.st j line (← ptrAt x) sp ty (← copyable v) sv

/-- Check Xcode 27.3+ `matmul2d_v3` trailing `__matmul2d_ext` bytes 1..4 are zero. -/
def checkMatmulExt (j line : Nat) (p : Val) (sp : Sh) : TProg Unit := do
  for off in [1, 2, 3, 4] do
    let (v, sv) ← ld P j line p off sp (.int 8)
    if isSet sv then stp s!"matmul2d_v3 with unknown extension flag at byte {off} (line {line})"
    let b := (← bitsOf v) &&& 0xFF
    if b != 0 then stp s!"matmul2d_v3 with non-default extension flag byte {off} = {b} (line {line})"

/-- A tensor operation that is no `run`, in thread `j` (`make`). -/
def call (j : Nat) (c : Call) (nax : Bool := false) (coopVerified : Bool := false) : TProg (Option (Val × Sh)) := do
  let (a, S, line, name, n) := (c.args, c.shs, c.line, c.name, c.args.size)
  if PackedFloat.isPackedNumeric name then
    let some res := PackedFloat.evalPackUnpack name a S | fb s!"packed numeric intrinsic {name}"
    return some res
  if name.startsWith "air.get_descriptor_size_tensor" then
    if n != 2 then fb s!"{name} with {n} arguments"
    return some (← intRes c.rty (32 + 2 * (← natOf a[0]!) * (← natOf a[1]!)), comb S[0]! S[1]!)
  if let some (idxBits, spVal) := parseInitTensor? name then
    if n != 6 && n != 9 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let mut (scaleBase, blockSize, scaleDt, extraSh) : Int × Nat × Option DT × Sh := (0, 0, none, {})
    if n == 9 then
      let (sb, bs, sc) := (← addrOf a[6]!, ← natOf a[7]!, ← natOf a[8]!)
      if sb != 0 || bs != 0 || sc != 0xFF then
        let some sdt := ofCode sc | stp s!"tensor descriptor with unsupported scale plane type {sc} (line {line})"
        if bs == 0 then stp s!"multi-plane tensor descriptor with zero block size (line {line})"
        (scaleBase, blockSize, scaleDt, extraSh) := (sb, bs, some sdt, comb (comb S[6]! S[7]!) S[8]!)
    let (rank, baseAddr, code) := (← natOf a[1]!, ← addrOf a[2]!, ← natOf a[5]!)
    let dt ← checkDescTypeRank code rank baseAddr s!"tensor element type {code} or rank {rank} (line {line})"
    let sh0 := comb (comb (comb S[1]! S[2]!) S[5]!) extraSh
    let (ext, sh1) ← readIdxVec P j line a[3]! S[3]! 0 idxBytes rank idxBits true sh0
    let (strides, sh) ← readIdxVec P j line a[4]! S[4]! 0 idxBytes rank idxBits true sh1
    writeDesc P j line a[0]! S[0]! { base := baseAddr, rank, dt, space := spVal, ext, strides, sh,
                                     scaleBase, blockSize, scaleDt, idxBytes }
    return none
  if let some idxBits := parseGetExtent? name then
    if n != 3 && n != 4 then fb s!"{name} with {n} arguments"
    let (plane, dim) := (← if n == 4 then natOf a[3]! else pure 0, ← natOf a[2]!)
    if dim ≥ (← natOf a[1]!) then stp s!"get_extent of dimension {dim} (line {line})"
    if plane == 0 then
      let (v, sv) ← ld P j line a[0]! (16 + (idxBits / 8) * dim) S[0]! (.int idxBits)
      return some (v, comb sv S[2]!)
    else if plane == 1 then
      let desc ← readDesc P j line a[0]! S[0]!
      if !desc.isMultiplane then stp s!"get_extent of scale plane on single-plane tensor (line {line})"
      let extVal ← if dim == 0 then
        let e0 := desc.ext.getD 0 0
        checkDiv e0 desc.blockSize s!"get_extent of scale plane with dim-0 extent {e0} not divisible by block size {desc.blockSize} (line {line})"
      else pure (desc.ext.getD dim 0)
      return some (← intRes c.rty extVal, comb (comb desc.sh S[2]!) S[3]!)
    else stp s!"get_extent of plane {plane} (line {line})"
  if (name.startsWith "air.get_stride_private_tensor." ||
      name.startsWith "air.get_stride_bytes_private_tensor.") && (n == 3 || n == 4) then
    let isBytes := name.startsWith "air.get_stride_bytes_private_tensor."
    let (plane, dim) := (← if n == 4 then natOf a[3]! else pure 0, ← natOf a[2]!)
    if dim ≥ (← natOf a[1]!) then stp s!"get_stride of dimension {dim} (line {line})"
    let desc ← readDesc P j line a[0]! S[0]!
    let sh := comb (comb desc.sh S[2]!) (if n == 4 then S[3]! else {})
    if plane == 0 then
      let st := desc.strides.getD dim 0
      let outVal ← if isBytes then
        let totalBits := st * (desc.dt.bits : Int)
        checkAlignedBits totalBits s!"get_stride_bytes of sub-byte tensor with non-byte-aligned bit stride {totalBits} (line {line})"
      else pure st
      return some (← intRes c.rty outVal, sh)
    else if plane == 1 then
      if !desc.isMultiplane then stp s!"get_stride of scale plane on single-plane tensor (line {line})"
      let st ← desc.scaleStride dim line "get_stride of scale plane"
      return some (← intRes c.rty (if isBytes then st * (desc.scaleDt.map (·.size)).getD 1 else st), sh)
    else stp s!"get_stride of plane {plane} (line {line})"
  if name == "air.is_null_private_tensor" && n == 1 then
    let (b, sb) ← ld P j line a[0]! 0 S[0]! (.int 64)
    return some (← intRes c.rty (if (← bitsOf b) == 0 then 1 else 0), comb sb S[0]!)
  if let some (signed, idxBits) := parseSliceTensor? name then
    if n != 5 then fb s!"{name} with {n} arguments"
    let idxBytes := idxBits / 8
    let (d, argRank) := (← readDesc P j line a[1]! S[1]!, ← natOf a[2]!)
    if argRank != d.rank then stp s!"slice of rank {d.rank} tensor with rank {argRank} (line {line})"
    let (nullOff, nullExt) := (isNullPtr a[3]!, isNullPtr a[4]!)
    let mut sh := comb (comb (comb d.sh S[2]!) (if nullOff then S[3]! else {})) (if nullExt then S[4]! else {})
    let rdOpt (isNull : Bool) (ai i : Nat) (defv : Int) : TProg (Int × Sh) :=
      if isNull then pure (defv, {}) else do
        let (v, sv) ← ld P j line a[ai]! (idxBytes * i) S[ai]! (.int idxBits)
        pure (idxInt idxBits signed (← bitsOf v), sv)
    let mut (off, offs, ext) : Int × Array Int × Array Int := (0, #[], d.ext)
    for i in [0:d.rank] do
      let (oi, s1) ← rdOpt nullOff 3 i 0
      let (ei, s2) ← rdOpt nullExt 4 i (d.ext.getD i 0 - oi)
      sh := comb (comb sh s1) s2
      offs := offs.push oi; off := off + oi * d.strides.getD i 0; ext := ext.set! i ei
    let totalBits := off * d.dt.bits
    let byteOff ← checkAlignedBits totalBits s!"slice of sub-byte tensor at non-byte-aligned bit offset {totalBits} (line {line})"
    let newBase ← checkBaseShift d.base byteOff line "tensor slice base address"
    let mut scaleBase := d.scaleBase
    if d.isMultiplane then
      let (bs, o0) : Int × Int := (d.blockSize, offs.getD 0 0)
      let mut soff ← checkDiv o0 bs s!"slice of multi-plane tensor with unaligned dim-0 offset {o0} (block {bs}, line {line})"
      for i in [1:d.rank] do
        soff := soff + offs.getD i 0 * (← d.scaleStride i line "slice of multi-plane tensor")
      let ssz := (d.scaleDt.map (·.size)).getD 1
      scaleBase ← checkBaseShift scaleBase (soff * ssz) line "tensor slice scale-plane base address"
    writeDesc P j line a[0]! S[0]! { d with base := newBase, ext, sh, scaleBase }
    return none
  if let some (signed, idxBits, spVal) := parseDataPtrTensor? name then
    if n != 5 then fb s!"{name} with {n} arguments"
    let (desc, code, plane) := (← readDesc P j line a[0]! S[0]!, ← natOf a[3]!, ← natOf a[4]!)
    let expectedDt := if plane == 0 then some desc.dt else if plane == 1 then desc.scaleDt else none
    if expectedDt.isNone || ofCode code != expectedDt then
      stp s!"tensor element pointer of another element type or plane {plane} (line {line})"
    let (idx, addr?, sh) ← readTensorIdxAddr P j line desc a[2]! S[2]! idxBits signed plane desc.sh
    let some addr := addr? | stp s!"tensor element {pyList idx} outside the extents {pyList desc.ext} (line {line})"
    return some (← ptrAt addr (match c.rty with | .ptr _ as => as | _ => spVal), sh)
  if let some (signed, idxBits, spVal) := parseLoadStoreTensor? "air.load_private_tensor." name then
    if n != 7 then fb s!"{name} with {n} arguments"
    let (desc, plane) := (← readDesc P j line a[0]! S[0]!, ← natOf a[6]!)
    if plane > 1 then stp s!"tensor load from plane {plane} (line {line})"
    let (_, addr?, sh) ← readTensorIdxAddr P j line desc a[2]! S[2]! idxBits signed plane (comb desc.sh S[6]!)
    match addr? with
    | some addr => let (v, sv) ← P.ld j line (← ptrAt addr spVal) sh c.rty; return some (← copyable v, sv)
    | none => return some (← zeroOfTy c.rty, exactSh (plane != 1) sh)
  if let some (signed, idxBits, spVal) := parseLoadStoreTensor? "air.store_private_tensor." name then
    if n != 8 then fb s!"{name} with {n} arguments"
    let (desc, plane) := (← readDesc P j line a[0]! S[0]!, ← natOf a[7]!)
    if plane > 1 then stp s!"tensor store to plane {plane} (line {line})"
    let (_, addr?, sh) ← readTensorIdxAddr P j line desc a[2]! S[2]! idxBits signed plane (comb desc.sh S[7]!)
    if let some addr := addr? then
      P.st j line (← ptrAt addr spVal) sh (← valTy a[5]!) (← copyable a[5]!) S[5]!
    return none
  if !name.startsWith MM then fb s!"tensor operation {name}"
  let rest := (name.drop MM.length).toString
  let v3 := rest.endsWith "_v3"
  let baseRest := if v3 then (rest.dropEnd 3).toString else rest
  let opLayout (types : Nat × Nat × Nat) (nsgArg : Nat) (useScope : Bool) :
      TProg (Bool × DT × Array (Option (Nat × Nat)) × Bool) := do
    let (R, C, trans, dt, nsg) ← operand a types (some nsgArg) line
    let mode ← operandMode a types nax coopVerified
    let (lay, exact) ← layoutOf R C nsg (if useScope then scopeIndex c.lane c.tidx nsg else 0) line mode
    pure (trans, dt, lay, exact)
  if let some (_, k) := mmHelpers.find? (·.1 == baseRest) then
    if n != k + (if v3 then 1 else 0) then fb s!"{name} with {n} arguments"
    if v3 then checkMatmulExt P j line a[k]! S[k]!
    match baseRest with
    | "cooperative_tensor_init" => let _ ← opLayout (9, 10, 11) 12 false; return none
    | "cooperative_tensor_data_size" =>
      let (_, dt, lay, exact) ← opLayout (8, 9, 10) 11 false
      return some (← intRes c.rty (lay.size * dt.size), exactSh exact)
    | "cooperative_tensor_num_elements" =>
      let (op, m, n', k, _, _) ← prefixOf a
      let dims := match op with | 0 => some (m, k) | 1 => some (k, n') | 2 => some (m, n') | _ => none
      let t ← natOf a[11]!
      let some (r, c') := dims | stp s!"num_elements of operand {op} (line {line})"
      if min r c' ≤ 0 || t == 0 || t % SIMD != 0 then stp s!"num_elements of operand {op} (line {line})"
      let mode ← resolveNaxMode nax coopVerified do
        match ofMpp (← natOf a[9]!), ofMpp (← natOf a[10]!) with
        | some lt, some rt => pure (naxNumElemMode true op lt rt true)
        | _, _ => pure .unmeasuredNax
      let (lay, exact) ← layoutOf r.toNat c'.toNat (t / SIMD) 0 line mode
      return some (← intRes c.rty lay.size, exactSh exact)
    | "cooperative_tensor_get_element_pointer" =>
      let (_, _, _, dt, _) ← operand a (10, 11, 12) none line
      let i ← natOf a[9]!
      return some (GroupEval.offsetPtr a[8]! (if i == 0xFFFF then 0 else i * dt.size), comb S[8]! S[9]!)
    | "cooperative_tensor_is_valid_element" =>
      let (_, _, lay, exact) ← opLayout (10, 11, 12) 13 true
      let valid := match lay[← natOf a[9]!]? with | some (some _) => true | _ => false
      return some (← intRes c.rty (if valid then 1 else 0), exactSh exact S[9]!)
    | _ =>
      let (R, C, trans, _, nsg) ← operand a (13, 14, 15) (some 12) line
      let mode ← operandMode a (13, 14, 15) nax coopVerified
      let code ← natOf a[11]!
      let ct ← coordDt code s!"coordinate type {operand.hex code} (line {line})"
      let (lay, exact) ← layoutOf R C nsg (scopeIndex c.lane c.tidx nsg) line mode
      let i ← natOf a[9]!
      let some (some rc) := lay[i]? | stp s!"coordinate of element {i} of {lay.size} (line {line})"
      writeCoords P j line a[10]! S[10]! ct (index rc trans).toList (exactSh exact S[9]!)
      return none
  let some (load, tdt) := ctLoadStore? baseRest | fb s!"tensor operation {name}"
  let baseN := if load then 16 else 15
  if n != baseN + (if v3 then 1 else 0) then fb s!"{name} with {n} arguments"
  if v3 then checkMatmulExt P j line a[baseN]! S[baseN]!
  let t0 := if load then 12 else 11
  let (R, C, trans, dt, nsg) ← operand a (t0, t0 + 1, t0 + 2) (some (t0 + 3)) line
  let mode ← operandMode a (t0, t0 + 1, t0 + 2) nax coopVerified
  let (what, kind) := (if load then "load" else "store", ← natOf a[10]!)
  if kind != 2 || !(dt == tdt) then
    stp s!"cooperative {what} of a {tdt.name} tensor of kind {kind} into {dt.name} elements (line {line})"
  let desc ← readDesc P j line a[9]! S[9]!
  if desc.rank != 2 || !(desc.dt == tdt) then
    stp s!"cooperative {what} with a rank {desc.rank} {desc.dt.name} tensor (line {line})"
  let (lay, exact) ← layoutOf R C nsg (scopeIndex c.lane c.tidx nsg) line mode
  let sp := exactSh exact desc.sh
  for (rc?, i) in lay.zipIdx do
    if let some rc := rc? then
      transferCoopElem P j line load dt a[8]! S[8]! i sp (← desc.addr (index rc trans) line)
  return none

end

/-! ## `matmul2d` run -/

inductive K where | dv | tg | ct deriving BEq, Inhabited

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
  let mut (toks, ops) : List String × Array (K × DT) := (body.splitOn "_", #[])
  for _ in [0:3] do
    let some t := toks.head? | break
    let kind : K :=
      if (ops.size < 2 || !coop) && (t == "dv" || t == "tg") then (if t == "dv" then .dv else .tg) else .ct
    if kind != K.ct then toks := toks.drop 1
    let some d := toks.head?.bind ofName | none
    toks := toks.drop 1; ops := ops.push (kind, d)
  if !toks.isEmpty || ops.size != 3 || (coop != (ops[2]!.1 == .ct)) then none
  pure (ops, v2)

def runSlots (name : String) (nargs : Nat) : Option (Array (K × DT) × Array Nat × Bool) := do
  let (ops, v2) ← parseRun name
  let mut (slots, i) := (#[], 1)
  for h : idx in [0:ops.size] do
    slots := slots.push i
    let extra := if ops[idx].1 == .ct then 0 else if v2 then (if idx < 2 then 6 else 3) else 1
    i := i + 1 + extra
  if i + (if name.endsWith "_v3" then 2 else 1) != nargs then none
  pure (ops, slots, v2)

structure Lane where
  j : Nat
  lane : Nat
  tidx : Nat
  args : Array Val
  shs : Array Sh
  deriving Inhabited

section
variable (P : PPort)

private def readUniform {α β : Type} [BEq β] (ls : Array Lane) (rd : Lane → TProg α)
    (key : α → β) (errMsg : String) : TProg α := do
  let v0 ← rd ls[0]!
  let k0 := key v0
  for t in ls.extract 1 ls.size do if key (← rd t) != k0 then stp errMsg
  pure v0

private def readUniformAll {α β : Type} [BEq β] (ls : Array Lane) (rd : Lane → TProg α)
    (key : α → β) : TProg (α × Bool) := do
  let v0 ← rd ls[0]!
  let mut same := true
  for t in ls.extract 1 ls.size do same := same && key (← rd t) == key v0
  pure (v0, same)

private def readExactFields (j line : Nat) (p : Val) (sp : Sh) (spec : List (Int × Nat))
    (errMsg : String) : TProg (Array Val) := do
  let mut out : Array Val := #[]
  for (off, w) in spec do
    let (v, sv) ← ld P j line p off sp (.int w)
    if isSet sv then stp errMsg
    out := out.push v
  pure out

private def readUniformDesc (ls : Array Lane) (slot rank : Nat) (et : DT) (line : Nat)
    (label : String) : TProg Desc := do
  let (desc, same) ← readUniformAll ls (fun t => readDesc P t.j line t.args[slot]! t.shs[slot]!) (·.key)
  if !same || desc.rank != rank || !(desc.dt == et) then
    stp s!"run with {label} that differ across the scope, or of rank {desc.rank} / type {desc.dt.name} (line {line})"
  pure desc

private def loadCtTile (t : Lane) (slot cols line : Nat) (et : DT) (lay : Array (Option (Nat × Nat)))
    (vals : Array Val) (shs : Std.HashMap Nat Sh) : TProg (Array Val × Std.HashMap Nat Sh) := do
  let mut (vals, shs) := (vals, shs)
  for (rc?, i) in lay.zipIdx do
    if let some (r, c) := rc? then
      let (v, sv) ← ld P t.j line t.args[slot]! (i * et.size) t.shs[slot]! et.ty
      vals := vals.set! (r * cols + c) v
      if isSet sv then shs := shs.insert (r * cols + c) sv
  pure (vals, shs)

private def checkMmStaticExt (kd : Nat) (v2 : Bool) (se0 se1 : Int) (msg : String) : TProg Unit :=
  if kd != 2 || (v2 && ((se0 != -1 && se0 ≤ 0) || (se1 != -1 && se1 ≤ 0))) then stp msg else pure ()

private def loadDescTile (j line rows cols : Nat) (desc : Desc) (et : DT) (trans : Bool)
    (vals : Array Val) (shs : Std.HashMap Nat Sh) : TProg (Array Val × Std.HashMap Nat Sh) := do
  let mut (vals, shs) := (vals, shs)
  for r in [0:rows] do
    for c in [0:cols] do
      if let some a ← desc.addr (index (r, c) trans) line then
        let (v, sv) ← P.ld j line (← ptrAt a desc.space) desc.sh et.ty
        vals := vals.set! (r * cols + c) v
        if isSet sv then shs := shs.insert (r * cols + c) sv
  pure (vals, shs)

/-- `operand` of `_run_impl`: values (row-major), set shadows, layout-measured flag, descriptor. -/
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
      (vals, shs) ← loadCtTile P t slot cols line et lay vals shs
    return (vals, shs, exact, none)
  let t0 := ls[0]!
  let kd ← natOf t0.args[slot + 1]!
  let (scaleCode, scaleBs0, scaleBs1, statExt0, statExt1) ←
    if v2 then pure (← i32Of t0.args[slot + 2]!, ← i32Of t0.args[slot + 3]!, ← i32Of t0.args[slot + 4]!,
                     ← i32Of t0.args[slot + 5]!, ← i32Of t0.args[slot + 6]!)
    else pure ((0 : Int), (0 : Int), (0 : Int), (-1 : Int), (-1 : Int))
  let scaled := v2 && (scaleCode != 0 || scaleBs0 != 0 || scaleBs1 != 0)
  checkMmStaticExt kd v2 statExt0 statExt1
    s!"run with a tensor operand of descriptor kind {kd} or invalid static extents (line {line})"
  let desc ← readUniformDesc P ls slot 2 et line "tensor operands"
  if scaled || et.isPackedFloat then
    if scaled && (!et.isPackedFloat || !desc.isMultiplane || desc.scaleDt != some .ue8m0 ||
        scaleBs0 != (desc.blockSize : Int) || scaleBs1 != 1) then
      stp s!"run with unsupported blockwise scale parameters ({scaleCode}, {scaleBs0}, {scaleBs1}) (line {line})"
    let mut fvals := Array.replicate (rows * cols) (Val.flt .float 0)
    for r in [0:rows] do
      for c in [0:cols] do
        let idx := index (r, c) trans
        let (x0, x1) := (idx[0]!, idx[1]!)
        if 0 ≤ x0 && x0 < desc.ext.getD 0 0 && 0 ≤ x1 && x1 < desc.ext.getD 1 0 then
          let totalBits := (x0 * desc.strides.getD 0 0 + x1 * desc.strides.getD 1 0) * desc.dt.bits
          let (byteOff, bitShift) := (totalBits / 8, (totalBits % 8).toNat)
          checkI32Range byteOff s!"tensor element offset beyond 2^31 bytes (line {line})"
          let (dv, dsv) ← P.ld t0.j line (← ptrAt (desc.base + byteOff) desc.space) desc.sh (.int 8)
          let rawByte := UInt8.ofNat ((← bitsOf dv).toNat &&& 0xFF)
          let mut scaledBits : UInt64 := match et with
            | .fp8e4m3 => PackedFloat.fp8E4M3ToF32 rawByte
            | .fp8e5m2 => PackedFloat.fp8E5M2ToF32 rawByte
            | .fp4e2m1 => PackedFloat.fp4E2M1ToF32 (UInt8.ofNat ((rawByte.toNat >>> bitShift) &&& 0xF))
            | _ => 0
          let mut sv := dsv
          if scaled then
            let sIdx : Array Int := #[x0 / (desc.blockSize : Int), x1]
            let some sa ← desc.scaleAddr sIdx line
              | stp s!"scale-plane element {pyList sIdx} outside scale-plane extents (line {line})"
            let (scv, scsv) ← P.ld t0.j line (← ptrAt sa desc.space) desc.sh (.int 8)
            sv := comb sv scsv
            let scBits := PackedFloat.fp8UE8M0ToF32 (UInt8.ofNat ((← bitsOf scv).toNat &&& 0xFF))
            scaledBits := (Float.binop .mul .float true scaledBits scBits).bits
          fvals := fvals.set! (r * cols + c) (.flt .float scaledBits)
          if isSet sv then shs := shs.insert (r * cols + c) sv
    return (fvals, shs, false, some desc)
  (vals, shs) ← loadDescTile P t0.j line rows cols desc et trans vals shs
  return (vals, shs, !et.isPackedFloat, some desc)

def valToF64 : Val → _root_.Float
  | .flt .double b => _root_.Float.ofBits b
  | .flt k b => _root_.Float.ofBits (Float.cvtR k .double (Float.roundE .double) b)
  | _ => 0.0

def matmulF64 (A B Cm : Array Val) (m n k : Nat) : Array _root_.Float := Id.run do
  let (a, b) := (A.map valToF64, B.map valToF64)
  let mut out : Array _root_.Float := #[]
  for r in [0:m] do
    for c in [0:n] do
      let mut acc := valToF64 (Cm.getD (r * n + c) (.flt .float 0))
      for kk in [0:k] do acc := acc + a.getD (r * k + kk) 0.0 * b.getD (kk * n + c) 0.0
      out := out.push acc
  return out

private def matmulCore {α : Type} [Inhabited α] (m n k : Nat) (a b : Array α)
    (initAt : Nat → TProg α) (fma : α → α → α → α) (finish : α → TProg Val) : TProg (Array Val) := do
  let mut out := #[]
  for r in [0:m] do
    for c in [0:n] do
      let mut acc ← initAt (r * n + c)
      for kk in [0:k] do acc := fma a[r * k + kk]! b[kk * n + c]! acc
      out := out.push (← finish acc)
  pure out

def matmul (A B Cm : Array Val) (m n k : Nat) (lt rt dt : DT) : TProg (Array Val) := do
  match dt.fk? with
  | some fk =>
    if lt.fk?.isNone || rt.fk?.isNone then fb "matmul2d of integer operands into floats"
    let fl (v : Val) : TProg UInt64 := Float.flush .float <$> f32Of v
    matmulCore m n k (← A.mapM fl) (← B.mapM fl) (fun i => fl Cm[i]!) fma32 (roundTo fk)
  | none =>
    if !(dt == .i32 || dt == .u32) || lt.fk?.isSome || rt.fk?.isSome then fb s!"matmul2d into {dt.name}"
    let cm ← Cm.mapM (intOf dt)
    matmulCore m n k (← A.mapM (intOf lt)) (← B.mapM (intOf rt)) (fun i => pure cm[i]!)
      (fun av bv acc => acc + av * bv) (intRes (.int 32))

private def runMatmulProg (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool) (line : Nat)
    (ls : Array Lane) (nax : Bool := false) (coopVerified : Bool := false) : TProg (Array (Val × _root_.Float)) := do
  let (t0, (lk, lt), (rk, rt), (dk, dt)) := (ls[0]!, ops[0]!, ops[1]!, ops[2]!)
  let nsgSlot := slots[2]! + (if dk == .ct then 1 else if v2 then 4 else 2)
  if t0.args.size == nsgSlot + 2 then
    for t in ls do checkMatmulExt P t.j line t.args[nsgSlot + 1]! t.shs[nsgSlot + 1]!
  let (n0, same) ← readUniformAll ls (fun t => natOf t.args[nsgSlot]!) id
  let nsg := n0 / SIMD
  if !same || (nsg > 1 && (lk == .ct || rk == .ct)) then
    stp s!"run with different scopes across threads, or cooperative inputs over {nsg} SIMD-groups (line {line})"
  let readMatmulDesc (t : Lane) : TProg (Int × Int × Int × Bool × Bool × Bool × Nat) := do
    let md ← readExactFields P t.j line t.args[0]! t.shs[0]!
      [(0, 32), (4, 32), (8, 32), (12, 8), (13, 8), (14, 8), (16, 32)]
      s!"run with an unknown matmul2d descriptor (line {line})"
    pure (← i32Of md[0]!, ← i32Of md[1]!, ← i32Of md[2]!, (← bitsOf md[3]!) &&& 1 == 1,
          (← bitsOf md[4]!) &&& 1 == 1, (← bitsOf md[5]!) &&& 1 == 1, ← natOf md[6]!)
  let (m, n, k0, tl, tr, _, mode) ← readUniform ls readMatmulDesc id
    s!"run with matmul2d descriptors that differ across the scope (line {line})"
  let mut k := k0
  if m ≤ 0 || n ≤ 0 || mode > 1 then stp s!"matmul2d descriptor m, n, mode = {m}, {n}, {mode} (line {line})"
  let mut approx := !(exactTypesFor nax).contains (lt, rt, dt)
  if dynamic k then
    if lk == .ct && rk == .ct then stp s!"dynamic k with cooperative operands (line {line})"
    let dynK (kind : K) (sl : Nat) (dim : Nat) : TProg (Option Int) :=
      if kind == .ct then pure none else do
        let d ← readDesc P t0.j line t0.args[sl]! t0.shs[sl]!
        if d.rank < 2 then fb "a rank 1 matmul2d operand"
        pure (some (max 0 d.ext[dim]!))
    let (ka, kb) := (← dynK lk slots[0]! (if tl then 1 else 0), ← dynK rk slots[1]! (if tr then 0 else 1))
    k := (ka <|> kb).getD 0
    approx := approx || (ka.isSome && kb.isSome && ka != kb)
  if k ≤ 0 then stp s!"matmul2d with k = {k} (line {line})"
  let (m, n, kn) := (m.toNat, n.toNat, k.toNat)
  let (A, ash, ea, da) ← mmOperand P ls slots[0]! lk lt m kn tl v2 line (naxLayoutMode nax 0 lt rt dt coopVerified)
  let (B, bsh, eb, db) ← mmOperand P ls slots[1]! rk rt kn n tr v2 line (naxLayoutMode nax 1 lt rt dt coopVerified)
  approx := approx || !(ea && eb)
  let (ltEff, rtEff) := (if lt.isPackedFloat then DT.f32 else lt, if rt.isPackedFloat then DT.f32 else rt)
  let mut (Cm, csh, places, dc?) : Array Val × Std.HashMap Nat Sh × Array (Lane × Array (Option (Nat × Nat))) × Option Desc :=
    (Array.replicate (m * n) (← zero dt), {}, #[], none)
  if dk == .ct then
    let dstMode := naxLayoutMode nax 2 lt rt dt coopVerified
    for t in ls do
      let (lay, ex) ← layoutOf m n nsg (scopeIndex t.lane t.tidx nsg) line dstMode
      approx := approx || !ex
      places := places.push (t, lay)
      if mode == 1 then (Cm, csh) ← loadCtTile P t slots[2]! n line dt lay Cm csh
  else
    let slot := slots[2]!
    let (kd, se0, se1) := (← natOf t0.args[slot + 1]!, ← if v2 then i32Of t0.args[slot + 2]! else pure (-1),
                           ← if v2 then i32Of t0.args[slot + 3]! else pure (-1))
    checkMmStaticExt kd v2 se0 se1 s!"run with a destination tensor operand of descriptor kind {kd} (line {line})"
    let dc ← readUniformDesc P ls slot 2 dt line "destination tensor operands"
    dc? := some dc; approx := true
    if mode == 1 then (Cm, csh) ← loadDescTile P t0.j line m n dc dt false Cm csh
  let (out, refs) := (← matmul A B Cm m n kn ltEff rtEff dt, matmulF64 A B Cm m n kn)
  let mut (rsh, csb, allsh) := (Array.replicate m ({} : Sh), Array.replicate n ({} : Sh), ({} : Sh))
  for (x, sv) in ash.toList do rsh := rsh.modify (x / kn) (comb · sv)
  for (x, sv) in bsh.toList do csb := csb.modify (x % n) (comb · sv)
  for d in [da, db, dc?] do if let some d := d then allsh := comb allsh d.sh
  let mut pairs : Array (Val × _root_.Float) := #[]
  let emit (r c : Nat) : Val × Sh × _root_.Float :=
    let sv := comb (comb (comb rsh[r]! csb[c]!) (csh.getD (r * n + c) {})) allsh
    (out[r * n + c]!, exactSh (!approx) sv, refs.getD (r * n + c) 0.0)
  if dk == .ct then
    for (t, lay) in places do
      for (rc?, i) in lay.zipIdx do
        if let some (r, c) := rc? then
          let (ov, sv, rv) := emit r c
          pairs := pairs.push (ov, rv)
          st P t.j line t.args[slots[2]!]! (i * dt.size) t.shs[slots[2]!]! dt.ty ov sv
  else if let some dc := dc? then
    for r in [0:m] do
      for c in [0:n] do
        if let some a ← dc.addr (index (r, c) false) line then
          let (ov, sv, rv) := emit r c
          pairs := pairs.push (ov, rv)
          P.st t0.j line (← ptrAt a dc.space) dc.sh dt.ty ov sv
  return pairs

end

/-! ## `convolution2d` (`tensorops.py`, MEASURED on M4 Pro) -/

def CONV : String := "__tensorops_impl_convolution2d_op_"
def CONVCT : String := "__tensorops_impl_conv2d_cooperative_destination_"

def runScopeArg? {α : Type} (name : String) (args : Array α) : Option α :=
  let need := if name.startsWith (CONV ++ "run_") || name.endsWith "_v3" then 2 else 1
  if args.size < need then none else args[args.size - need]?

def convExact : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.f16, .f16, .f16), (.f16, .f16, .f32), (.bf16, .bf16, .bf16),
   (.bf16, .bf16, .f32), (.i8, .i8, .i32), (.u8, .i8, .i32), (.u8, .u8, .i32), (.i8, .u8, .i32)]

def convExactNax : List (DT × DT × DT) :=
  [(.f32, .f32, .f32), (.bf16, .bf16, .bf16), (.i8, .i8, .i32), (.u8, .i8, .i32),
   (.u8, .u8, .i32), (.i8, .u8, .i32)]

def convExactFor (nax : Bool) : List (DT × DT × DT) := if nax then convExactNax else convExact

structure Conv where
  dst : Array Int
  src : Array Int
  k : Array Int
  st : Array Int
  dl : Array Int
  mode : Int
  deriving Inhabited

def Conv.key (c : Conv) : List Int := (c.dst ++ c.src ++ c.k ++ c.st ++ c.dl).toList ++ [c.mode]

private def convLayoutCore (tileDim : Nat) (fragFn : Nat → Nat × Nat) (drOffs : List Nat)
    (chanPack : Nat) (O W H N nsg t : Nat) : Option (Array (Nat × Nat × Nat × Nat × Bool)) := Id.run do
  if nsg &&& (nsg - 1) != 0 || nsg == 0 || t ≥ nsg * SIMD || W == 0 then return none
  let pw := 2 ^ (Nat.log2 (min W tileDim))
  let ph := tileDim / pw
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
  let (fr, fc) := fragFn (t % SIMD)
  let mut out := #[]
  for n in [0:N] do
    for ky in [0:nyt] do
      for kx in [0:nxt] do
        for yy in [0:ty] do
          for xx in [0:tx] do
            for dr in drOffs do
              let r := fr + dr
              let (x, y) := (((kx * gx + sx) * tx + xx) * pw + r % pw, ((ky * gy + sy) * ty + yy) * ph + r / pw)
              for o in stepRange fc (cdiv O tileDim * tileDim) tileDim do
                for j in [0:chanPack] do out := out.push (o + j, x, y, n, x < W && y < H && o + j < O)
  return some out

def convLayout (O W H N nsg t : Nat) : Option (Array (Nat × Nat × Nat × Nat × Bool)) :=
  convLayoutCore 8 frag [0] 2 O W H N nsg t

def convLayoutNax (O W H N nsg t : Nat) : Option (Array (Nat × Nat × Nat × Nat × Bool)) :=
  convLayoutCore 16 fragNax [0, 8] 4 O W H N nsg t

def convLayoutFor (mode : LayoutMode) (O W H N nsg t : Nat) :
    Option (Array (Nat × Nat × Nat × Nat × Bool)) :=
  match mode with | .tile16Nax => convLayoutNax O W H N nsg t | _ => convLayout O W H N nsg t

def convKindsFor (mode : LayoutMode) (O W H N nsg : Nat) : List String := Id.run do
  let mut kinds := []
  for sg in [0:nsg] do
    let mut (i, o) := (false, false)
    for t in [sg * SIMD:(sg + 1) * SIMD] do
      for (_, x, y, _, _) in (convLayoutFor mode O W H N nsg t).getD #[] do
        if x < W && y < H then i := true else o := true
    kinds := kinds ++ [if i && o then "mixed" else if i then "in" else "out"]
  return kinds

section
variable (P : PPort)

def readConv (j line : Nat) (p : Val) (sp : Sh) : TProg Conv := do
  let spec : List (Int × Nat) := (List.range 17).map (fun (i : Nat) => ((4 * i : Int), 32)) ++ [(68, 8), (72, 32)]
  let raw ← readExactFields P j line p sp spec s!"convolution2d with an unknown descriptor (line {line})"
  let v ← (raw.zip spec.toArray).mapM fun (x, (_, w)) => sext w <$> bitsOf x
  let c : Conv := { dst := v.extract 0 4, src := v.extract 4 8, k := v.extract 8 10,
                    st := v.extract 12 14, dl := v.extract 14 16, mode := v[18]! }
  let m := (c.dst ++ c.k ++ c.st ++ c.dl).foldl min v[0]!
  if v[10]! != 0 || v[11]! != 0 || v[16]! != 1 || !(c.mode == 0 || c.mode == 1) || m ≤ 0 then
    stp s!"convolution2d descriptor {pyList v} (line {line})"
  pure c

def convLayoutOf (cv : Conv) (threads t line : Nat) (bad : Option String := none)
    (mode : LayoutMode := .tile8) : TProg (Array (Nat × Nat × Nat × Nat × Bool) × Bool) := do
  let d := cv.dst.map Int.toNat
  let lay := if threads % SIMD == 0 then convLayoutFor mode d[0]! d[1]! d[2]! d[3]! (threads / SIMD) t else none
  let msg := s!"convolution2d destination {pyList cv.dst} over {threads} threads (line {line})"
  match lay with
  | some l =>
    if bad.any (convKindsFor mode d[0]! d[1]! d[2]! d[3]! (threads / SIMD)).contains then stp msg
    else pure (l, mode != .unmeasuredNax)
  | none => stp msg

def convEdge {α : Type} (j line : Nat) (what : String) : TProg α := do
  P.edge j line what; stp s!"convolution2d {what} (line {line})"

/-- Cooperative destination helpers, loads and stores of `convolution2d` (`_conv_make`). -/
def convCall (j : Nat) (c : Call) (nax : Bool := false) (convVerified : Bool := false) : TProg (Option (Val × Sh)) := do
  let (a, S, line, n) := (c.args, c.shs, c.line, c.args.size)
  let (R, hex) := (fun i => natOf a[i]!, operand.hex)
  let convMode (td : DT) : TProg LayoutMode := resolveNaxMode nax convVerified do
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
    let di := match what with | "tensor_init" => 1 | "tensor_copy" | "tensor_move" => 2 | _ => 0
    let cv ← readConv P j line a[di]! S[di]!
    let dt ← match ofMpp (← R (n - 4)) with
      | some d@(.f32) | some d@(.f16) | some d@(.bf16) | some d@(.i32) => pure d
      | _ => stp s!"cooperative destination element type {hex (← R (n - 4))} (line {line})"
    let (lay, exact) ← convLayoutOf cv (← R (n - 1)) c.tidx line none (← convMode dt)
    match what with
    | "data_size" => return some (← intRes c.rty (lay.size * dt.size), exactSh exact)
    | "tensor_num_elements" => return some (← intRes c.rty lay.size, exactSh exact)
    | "tensor_is_valid_element" =>
      return some (← intRes c.rty (if (lay[← R 2]?.map (·.2.2.2.2)).getD false then 1 else 0), exactSh exact S[2]!)
    | "tensor_get_coordinate" =>
      let (i, code) := (← R 2, ← R 5)
      let bad := s!"coordinate {i} of {lay.size} as type {hex code} (line {line})"
      let some (o, x, y, nn, _) := lay[i]? | stp bad
      let ct ← coordDt code bad
      writeCoords P j line a[4]! S[4]! ct [o, x, y, nn] (exactSh exact S[2]!)
      return none
    | "tensor_copy" | "tensor_move" =>
      for i in [0:lay.size] do
        let (v, sv) ← ld P j line a[1]! (i * dt.size) S[1]! dt.ty
        st P j line a[0]! (i * dt.size) S[0]! dt.ty (← copyable v) (exactSh exact sv)
      return none
    | _ => return none
  let some (load, tdt) := ctLoadStoreWith? ["cooperative", "destination", "tensor"] (c.name.drop CONV.length).toString
    | fb s!"tensor operation {c.name}"
  if n != (if load then 9 else 8) then fb s!"tensor operation {c.name}"
  let (what, cv) := (if load then "load" else "store", ← readConv P j line a[0]! S[0]!)
  if (← R 3) != 2 || (load && (← R 4) != 4) || !(ofMpp (← R (n - 4)) == some tdt) then
    stp s!"cooperative destination {what} of kind {← R 3}, rank or element type not modelled (line {line})"
  let desc ← readDesc P j line a[2]! S[2]!
  if desc.rank != 4 || !(desc.dt == tdt) then
    stp s!"cooperative destination {what} with a rank {desc.rank} {desc.dt.name} tensor (line {line})"
  let (threads, mode) := (← R (n - 1), ← convMode tdt)
  let (lay, exact) ← convLayoutOf cv threads c.tidx line (if load then some "out" else none) mode
  let d := cv.dst.map Int.toNat
  if !load && (convKindsFor mode d[0]! d[1]! d[2]! d[3]! (threads / SIMD)).contains "out" then
    convEdge P j line s!"cooperative store over {threads / SIMD} SIMD-groups, some holding no position of {pyList cv.dst}"
  let sp := exactSh exact desc.sh
  for ((o, x, y, nn, valid), i) in lay.zipIdx do
    let addr ← if valid then desc.addr #[o, x, y, nn] line [3] else pure none
    transferCoopElem P j line load tdt a[1]! S[1]! i sp addr
  return none

end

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

def actAddr (act : Desc) (idx : Array Int) (line : Nat) : TProg Int := do
  if idx[3]! < act.ext[3]! then
    let some a ← act.addr idx line | fb "an activation element outside its extents"
    return a
  let fin := (act.ext.zip act.strides).foldl (fun s (e, st) => s + (e - 1) * st) 0 + 1
  let some a ← act.addr (idx.set! 3 0) line | fb "an activation element outside its extents"
  return a + fin * act.dt.size

private def convAccumCore {α : Type} (KY KX cb nb H W ob ysSz xsSz : Nat)
    (yi xi : Array (Array (Option Nat))) (zeroA : α) (actAt : Nat → α)
    (step : Nat → α → Nat → Array α → Array α) (init : Array α) : Array α := Id.run do
  let mut acc := init
  for ky in [0:KY] do
    for kx in [0:KX] do
      for c in [0:cb] do
        for n in [0:nb] do
          for y in [0:H] do
            for x in [0:W] do
              let av := match yi[ky]![y]!, xi[kx]![x]! with
                | some i, some jx => actAt (((n * ysSz + i) * xsSz + jx) * cb + c)
                | _, _ => zeroA
              for o in [0:ob] do
                acc := step (((n * H + y) * W + x) * ob + o) av (((ky * KX + kx) * cb + c) * ob + o) acc
  return acc

/-- `_conv_sum`: values for `n < nb, o < ob` over `W × H`, combined shadow, and binary64 refs. -/
def convSum (j : Nat) (cv : Conv) (off : Array Int) (act wt : Desc) (nb ob : Nat)
    (cvals : Std.HashMap (Nat × Nat × Nat × Nat) Val) (coop : Bool) (td : DT) (line : Nat) :
    TProg (Array Val × Sh × Array _root_.Float) := do
  let (W, H, KX, KY) := (cv.dst[1]!.toNat, cv.dst[2]!.toNat, cv.k[0]!.toNat, cv.k[1]!.toNat)
  if act.ext.foldl min act.ext[0]! ≤ 0 then stp s!"convolution2d with an empty tensor (line {line})"
  let lim := (List.range 3).map fun i => let (sz, e) := (cv.src[i]!, act.ext[i]!); if sz < 0 then e else min sz e
  let cb := lim[0]!.toNat
  let taps := nb * H * W * max ob 1 * KX * KY * max cb 1
  if taps > 2 ^ 26 then
    stp s!"convolution2d of {pyList cv.dst} over {KX} x {KY} x {cb} taps: too large to model (line {line})"
  if taps > 2 ^ 20 then fb "a convolution2d too large for the finder"
  let integer := td.fk?.isNone
  if integer != act.dt.fk?.isNone || integer != wt.dt.fk?.isNone then fb "convolution2d of integer and float elements"
  let mut sh := comb act.sh wt.sh
  let axis (k nOut : Nat) (st dl o b : Int) : Array Int × Array (Array (Option Nat)) :=
    let idx := (List.range k).map fun (kk : Nat) => (List.range nOut).map
      fun (y : Nat) => (y : Int) * st + (kk : Int) * dl + o - ((k / 2 : Nat) : Int) * dl
    let used := ((idx.flatten.filter fun v => 0 ≤ v && v < b).mergeSort (· ≤ ·)).eraseDups.toArray
    (used, (idx.map fun row => (row.map fun v => used.findIdx? (· == v)).toArray).toArray)
  let ((ys, yi), (xs, xi)) := (axis KY H cv.st[1]! cv.dl[1]! off[1]! lim[2]!, axis KX W cv.st[0]! cv.dl[0]! off[0]! lim[1]!)
  let (z, za) := (← zero td, ← zero act.dt)
  let mut A : Array Val := #[]
  for n in [0:nb] do
    for y in ys do
      for x in xs do
        for c in [0:cb] do
          let (v, sv) ← P.ld j line (← ptrAt (← actAddr act #[c, x, y, n] line)) act.sh act.dt.ty
          A := A.push v; sh := comb sh sv
  let mut Wv : Array Val := Array.replicate (KY * KX * cb * ob) (← zero wt.dt)
  for ky in [0:KY] do
    for kx in [0:KX] do
      for c in [0:cb] do
        for o in [0:min ob wt.ext[0]!.toNat] do
          let some ad ← wt.addr #[o, c, kx, ky] line [1, 2, 3] | fb "a weight outside its extents"
          let (v, sv) ← P.ld j line (← ptrAt ad) wt.sh wt.dt.ty
          Wv := Wv.set! (((ky * KX + kx) * cb + c) * ob + o) v; sh := comb sh sv
  let (ix, size) := (fun n y x o => ((n * H + y) * W + x) * ob + o, nb * H * W * ob)
  let foldCvals {α : Type} (init : Array α) (upd : Nat → Val → Array α → TProg (Array α)) : TProg (Array α) := do
    let mut out := init
    for ((n, y, x, o), v) in cvals.toList do
      if n < nb && y < H && x < W && o < ob then out ← upd (ix n y x o) v out
    pure out
  if integer then
    let (iA, iW) := (← A.mapM (intOf act.dt), ← Wv.mapM (intOf wt.dt))
    let mut acc := Array.replicate size (0 : Int)
    if coop then acc ← foldCvals acc fun k v a => a.set! k <$> intOf td v
    acc := convAccumCore KY KX cb nb H W ob ys.size xs.size yi xi 0 (iA[·]!)
      (fun k av widx a => a.modify k (· + av * iW[widx]!)) acc
    if !coop then acc ← foldCvals acc fun k v a => do pure (a.modify k (· + (← intOf td v)))
    return (← acc.mapM (intRes td.ty), sh, Array.replicate size 0.0)
  let fl (v : Val) : TProg UInt64 := Float.flush .float <$> f32Of v
  let (fA, fW, rA, rW, zero32) := (← A.mapM fl, ← Wv.mapM fl, A.map valToF64, Wv.map valToF64, ← fl za)
  let mut acc : Array (UInt64 × _root_.Float) := Array.replicate size (0, 0.0)
  if coop then acc ← foldCvals acc fun k v a => do pure (a.set! k (← fl v, valToF64 v))
  acc := convAccumCore KY KX cb nb H W ob ys.size xs.size yi xi (zero32, 0.0) (fun i => (fA[i]!, rA[i]!))
    (fun k (av, av64) widx a => a.modify k fun (u, u64) => (fma32 av fW[widx]! u, u64 + av64 * rW[widx]!)) acc
  if !coop && !cvals.isEmpty then
    let one := Float.one .float
    for n in [0:nb] do
      for y in [0:H] do
        for x in [0:W] do
          for o in [0:ob] do
            let cmv := (cvals.get? (n, y, x, o)).getD z
            let cm ← fl cmv
            acc := acc.modify (ix n y x o) fun (u, u64) => (fma32 one u cm, u64 + valToF64 cmv)
  let some fk := td.fk? | fb "convolution2d destination"
  return (← acc.mapM (fun p => roundTo fk p.1), sh, acc.map (·.2))

private def runConvProg (ta tw td : DT) (coop : Bool) (line : Nat) (ls : Array Lane)
    (nax : Bool := false) (convVerified : Bool := false) : TProg (Array (Val × _root_.Float)) := do
  let convMode := convNaxLayoutMode nax ta tw td convVerified
  let mut exact := (convExactFor nax).contains (ta, tw, td) && (convMode != .unmeasuredNax)
  let (ty, esz, t0) := (td.ty, td.size, ls[0]!)
  let operands (t : Lane) : TProg (Conv × Array Int × Array Desc × Sh) := do
    let (R, S) := (t.args, t.shs)
    let (k2, k4, k6) := (← natOf R[2]!, ← natOf R[4]!, ← if coop then pure 2 else natOf R[6]!)
    if k2 != 2 || k4 != 2 || k6 != 2 then
      stp s!"convolution2d with tensor descriptor kinds {k2}, {k4} (line {line})"
    let cv ← readConv P t.j line R[0]! S[0]!
    let (off, sh) ← readIdxVec P t.j line R.back! S.back! 0 4 2 32 true {}
    let ds ← (if coop then #[1, 3] else #[1, 3, 5]).mapM fun i => readDesc P t.j line R[i]! S[i]!
    pure (cv, off, ds, sh)
  let (cv, off, ds, osh) ← readUniform ls operands
    (fun (c, o, d, _) => (c.key, o.toList, (d.map Desc.key).toList))
    s!"convolution2d with operands that differ across the threadgroup (line {line})"
  let (act, wt) := (ds[0]!, ds[1]!)
  if act.rank != 4 || wt.rank != 4 || !(act.dt == ta) || !(wt.dt == tw) then
    stp s!"convolution2d with {act.dt.name} / {wt.dt.name} tensors of rank {act.rank} / {wt.rank} (line {line})"
  let d := cv.dst.map Int.toNat
  let (O, W, H, N) := (d[0]!, d[1]!, d[2]!, d[3]!)
  let mut (sh, places, ob) : Sh × Array (Lane × Val × Sh × Option (Nat × Nat × Nat × Nat)) × Nat := (osh, #[], O)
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
        cvals := cvals.insert i v; sh := comb sh sv
  let (out, s, refs) ← convSum P t0.j cv off act wt N ob cvals coop td line
  sh := exactSh exact (comb sh s)
  let mut pairs : Array (Val × _root_.Float) := #[]
  for (t, a, sp, idx) in places do
    match idx with
    | none => P.st t.j line a sp ty (← zero td) sh.approx
    | some (n, y, x, o) =>
      let idx1 := ((n * H + y) * W + x) * ob + o
      pairs := pairs.push (out[idx1]!, refs.getD idx1 0.0)
      P.st t.j line a sp ty out[idx1]! sh
  return pairs

private def anyCallProg (j : Nat) (c : Call) (nax : Bool := false)
    (coopVerified : Bool := false) (convVerified : Bool := false) : TProg (Option (Val × Sh)) :=
  if c.name.startsWith CONV || c.name.startsWith CONVCT then convCall P j c nax convVerified
  else call P j c nax coopVerified

end

end

def runMatmul {σ : Type} (P : Port σ) (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool)
    (line : Nat) (ls : Array Lane) : TM σ Unit :=
  ((runMatmulProg progPort ops slots v2 line ls P.nax P.naxCoopVerified).bind fun _ => pure ()).exec P

def runMatmulWithRef {σ : Type} (P : Port σ) (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool)
    (line : Nat) (ls : Array Lane) : TM σ (Array (Val × _root_.Float)) :=
  (runMatmulProg progPort ops slots v2 line ls P.nax P.naxCoopVerified).exec P

def runConv {σ : Type} (P : Port σ) (ta tw td : DT) (coop : Bool) (line : Nat)
    (ls : Array Lane) : TM σ Unit :=
  ((runConvProg progPort ta tw td coop line ls P.nax P.naxConvVerified).bind fun _ => pure ()).exec P

def runConvWithRef {σ : Type} (P : Port σ) (ta tw td : DT) (coop : Bool) (line : Nat)
    (ls : Array Lane) : TM σ (Array (Val × _root_.Float)) :=
  (runConvProg progPort ta tw td coop line ls P.nax P.naxConvVerified).exec P

def anyCall {σ : Type} (P : Port σ) (j : Nat) (c : Call) : TM σ (Option (Val × Sh)) :=
  (anyCallProg progPort j c P.nax P.naxCoopVerified P.naxConvVerified).exec P

theorem anyCall_preserves {σ : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c) (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s))
    (j : Nat) (c : Call) (s : σ) (hs : I s) : ResPres I R s ((anyCall P j c).run s) :=
  TProg.exec_preserves I R hrefl htrans P hld hst hedge
    (anyCallProg progPort j c P.nax P.naxCoopVerified P.naxConvVerified) s hs

theorem runMatmul_preserves {σ : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c) (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s))
    (ops : Array (K × DT)) (slots : Array Nat) (v2 : Bool) (line : Nat) (ls : Array Lane)
    (s : σ) (hs : I s) : ResPres I R s ((runMatmul P ops slots v2 line ls).run s) :=
  TProg.exec_preserves I R hrefl htrans P hld hst hedge
    ((runMatmulProg progPort ops slots v2 line ls P.nax P.naxCoopVerified).bind fun _ => pure ()) s hs

theorem runConv_preserves {σ : Type} (I : σ → Prop) (R : σ → σ → Prop)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b c, R a b → R b c → R a c) (P : Port σ)
    (hld : ∀ j l p sp ty s, I s → ResPres I R s ((P.ld j l p sp ty).run s))
    (hst : ∀ j l p sp ty v sv s, I s → ResPres I R s ((P.st j l p sp ty v sv).run s))
    (hedge : ∀ j l w s, I s → ResPres I R s ((P.edge j l w).run s))
    (ta tw td : DT) (coop : Bool) (line : Nat) (ls : Array Lane) (s : σ) (hs : I s) :
    ResPres I R s ((runConv P ta tw td coop line ls).run s) :=
  TProg.exec_preserves I R hrefl htrans P hld hst hedge
    ((runConvProg progPort ta tw td coop line ls P.nax P.naxConvVerified).bind fun _ => pure ()) s hs

end AIRLean.Sem.Tensor
