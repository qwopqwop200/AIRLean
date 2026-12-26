import AIRLean.Sem.Eval
import AIRLean.Sem.IntDefs
import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat
import AIRLean.Sem.MemDefs
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Raytracing

/-!
# The concrete primitives of the evaluator

`Concrete.ops L ftz : Ops Priv` instantiates `AIRLean.Sem.Eval` with the merged components:
integers from `Sem.Int`, floats from `Sem.Float` (the Apple layer, fp32 denormals flushed when
`ftz`), layout and GEP offsets from `Sem.Layout`, memory from `Sem.Mem`. Under the threadgroup
scheduler (`Sem.Group`, `Sem.GroupEval`) the ops see only a thread's private memory (`Priv`);
shared memory is a `Mem` too, which the scheduler reads and writes as bytes (`bytes`) through
`codec`. Values stay `UInt64` bit patterns and `ByteArray`s throughout.

Model choices (each fails closed, `Fault.unsupported`, where it cannot decide):
* `getelementptr` adds the offset modulo `2^64` (signed), as the GPU's address arithmetic does
  (`compile._gep_far`); `inbounds` is not checked here (`Ops.gep` sees no memory): a pointer that
  leaves its allocation is a fault when it is used, not poison when it is formed;
* pointers compare and convert to integers through the interpreter's address encoding
  (`Ptr.toAddr?`, `runopts.PTR_SHIFT`), so `ptrtoint` values equal the Python interpreter's when
  allocations are created in the same order;
* `fmin`/`fmax`/`fmedian3`/`minnum`/`maxnum` return the second operand on a tie (`Float.minmax`);
  a call whose first operand is a constant and the second not is approximate, since the back end
  swaps those operands (`intrinsics._hw_minmax`);
* calls: integer intrinsics (`Int.V.intrinsic`), float intrinsics (`Float.airFloat`,
  `Float.llvmFloat`, lane by lane), `air.convert`, `air.frexp`, `air.sincos`, `air.dot` (`dot`, as
  `intrinsics._dot`: one product rounded, then fused multiply-adds; exact for float and half
  vectors of 2 to 4 elements, approximate otherwise), `air.simdgroup_matrix_8x8_*` on private
  memory (`matrix`: fills, loads and stores of the lane's fragment, `Combine.fragAt`; the
  multiply-accumulate is a collective, `Combine.mmaAll`), `llvm.memcpy/memmove/memset`,
  `llvm.lifetime`, `llvm.assume`, `llvm.dbg`, and a few AIR queries; anything else is
  unsupported;
* shared memory keeps `Sem.Mem`'s byte states (`bytes`, `codec`): a load answers the data
  bytes, followed by their states when one is not initialised; a store to address space
  `space + 4` writes the states (`GroupEval.stateLoc`). So poison stored to threadgroup memory
  stays poison when it is read back, and a read of bytes never written is visible
  (`codec.uninit`, `LeanEval`'s `uninit` reason, `Check.Machine`'s cannot check). `bytes` is
  `Lawful` only on memory whose bytes are all initialised;
* a fault of private memory names the allocation by the id the program sees (`Priv.fault`).

**Approximate results.** `approx` (asked once per instruction) is a conservative static bound: an
instruction is approximate when `Sem.Float` classifies its operation as not exact
(`exactAir`, `exactLlvm`, `rcpDivision`) or when its result *can* be approximate for some
operands (binary64 results, `copysign`, `frexp`, conversions to binary64, signed 64-bit integers
to half), and every `fadd`/`fsub` with contraction flags (the back end may fuse a product into
it). Context rules of the Python interpreter that need def-use information (a folded constant
operand, a dividend that is not loaded, `x / c` in half, nested min/max that become a saturate)
are not covered here.
-/

namespace AIRLean.Sem.Concrete
open AIRLean.IR AIRLean.Sem

@[inline] def unsup {α : Type} (what : String) : R α := .error (.unsupported what)

/-- The integer flags of an instruction. -/
@[inline] def intFlags (fl : Flags) : IntSpec.IntFlags :=
  if fl.isEmpty then {} else
  { nsw := fl.contains "nsw", nuw := fl.contains "nuw", exact := fl.contains "exact" }

def fbinOf : BinOp → Option Float.FBin
  | .fadd => some .add | .fsub => some .sub | .fmul => some .mul | .fdiv => some .div
  | .frem => some .rem
  | _ => none

@[inline] def okW (w : Nat) : Bool := 0 < w && w ≤ 64

/-! ## Pointers -/

/-- Wrap an offset change to a signed 64-bit number (the GPU adds addresses modulo `2^64`). -/
def wrap64 (d : Int) : Int :=
  let m := d % (2 ^ 64 : Int)
  if m ≥ 2 ^ 63 then m - 2 ^ 64 else m

def addrOf (p : Ptr) : R UInt64 :=
  match p.toAddr? with
  | some x => pure x
  | none => unsup "pointer without an address (outside its allocation's window)"

/-! ## Memory as bytes (the scheduler's view) -/

/-- Are the `n` states from `o` on all initialised? -/
def allInit (s : ByteArray) (o : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => s[o]! == stInit && allInit s (o + 1) n

/-- Shared memory for the scheduler, with byte states (`GroupEval.Codec`): a load answers the
data bytes, followed by their states when one is not initialised; a store writes data bytes
(initialised), and a store to address space `s + 4` (`GroupEval.stateLoc`) the states of the
bytes of space `s`. -/
def bytes : Group.Mem Mem where
  load m l n := do
    let (k, o) ← m.access ⟨l.alloc, l.off⟩ n false
    let a := m.allocs[k]!
    let d := a.data.extract o (o + n)
    if allInit a.state o n then pure d else pure (d ++ a.state.extract o (o + n))
  store m l bs := do
    let (k, o) ← m.access ⟨l.alloc, l.off⟩ bs.size true
    let a := m.allocs[k]!
    let allocs := m.allocs.set! k default
    let ⟨kind, sp, data, state, live, name, wf⟩ := a
    if 4 ≤ l.space then
      let a' := Alloc.mk kind sp data (copyIn state o bs 0 bs.size) live name
        (by rw [size_copyIn, wf])
      return { allocs := allocs.set! k a' }
    let a' := Alloc.mk kind sp (copyIn data o bs 0 bs.size)
      (fill state o stInit bs.size) live name
      (by rw [size_copyIn, size_fill, wf])
    pure { allocs := allocs.set! k a' }

/-- Replace allocation `k`'s data and states (same size). -/
def setBytes (m : Mem) (k : Nat) (f : ByteArray → ByteArray) (g : ByteArray → ByteArray)
    (live : Option Bool := none) : R Mem := do
  let a := m.allocs[k]!
  let allocs := m.allocs.set! k default
  let ⟨kind, sp, data, state, lv, name, _⟩ := a
  let d := f data
  let s := g state
  if h : s.size = d.size then
    pure { allocs := allocs.set! k ⟨kind, sp, d, s, live.getD lv, name, h⟩ }
  else unsup "memory update of another size"

/-- Do two `n`-byte ranges `(a1, [o1, o1 + n))` and `(a2, [o2, o2 + n))` overlap on the same
non-null allocation? -/
def rangesOverlap (a1 : Nat) (o1 : Int) (a2 : Nat) (o2 : Int) (n : Nat) : Bool :=
  a1 != 0 && a1 == a2 && n > 0 && o1 < o2 + (n : Int) && o2 < o1 + (n : Int)

/-- `llvm.memcpy` / `llvm.memmove` of `n` bytes (the source is read before anything is written,
so overlapping ranges are fine for `llvm.memmove`). -/
def memcpy (m : Mem) (dst src : Ptr) (n : Nat) : R Mem := do
  if n = 0 then return m
  let (ks, os) ← m.access src n false
  let (kd, od) ← m.access dst n true
  let a := m.allocs[ks]!
  let d := a.data.extract os (os + n)
  let s := a.state.extract os (os + n)
  setBytes m kd (fun x => copyIn x od d 0 n) (fun x => copyIn x od s 0 n)

/-- `llvm.memcpy` with overlap-UB checking (LLVM LangRef `llvm.memcpy`): overlapping source and
destination ranges on the same non-null allocation fault with `.poisonUse "overlapping llvm.memcpy"`;
disjoint copies and zero-length copies delegate to `memcpy`. -/
def memcpyChecked (m : Mem) (dst src : Ptr) (n : Nat) : R Mem :=
  if rangesOverlap dst.alloc dst.off src.alloc src.off n then
    .error (.poisonUse "overlapping llvm.memcpy")
  else memcpy m dst src n

theorem memcpyChecked_overlap_err {m : Mem} {dst src : Ptr} {n : Nat}
    (h : rangesOverlap dst.alloc dst.off src.alloc src.off n = true) :
    memcpyChecked m dst src n = .error (.poisonUse "overlapping llvm.memcpy") := by
  simp [memcpyChecked, h]

theorem memcpyChecked_disjoint {m : Mem} {dst src : Ptr} {n : Nat}
    (h : rangesOverlap dst.alloc dst.off src.alloc src.off n = false) :
    memcpyChecked m dst src n = memcpy m dst src n := by
  simp [memcpyChecked, h]

def memset (m : Mem) (dst : Ptr) (v : UInt8) (n : Nat) : R Mem := do
  if n = 0 then return m
  let (kd, od) ← m.access dst n true
  setBytes m kd (fun x => fill x od v n) (fun x => fill x od stInit n)

/-- `llvm.memset` with a poison fill byte: writes `n` poison bytes (`stPoison`). -/
def memsetPoison (m : Mem) (dst : Ptr) (n : Nat) : R Mem := do
  if n = 0 then return m
  let (kd, od) ← m.access dst n true
  setBytes m kd (fun x => fill x od 0 n) (fun x => fill x od stPoison n)

/-- `llvm.lifetime.start` (the bytes become uninitialised, the allocation live) and `.end` (dead)
of an `alloca` (`Machine.lifetime`); other allocations are left alone. -/
def lifetime (m : Mem) (start : Bool) (sz : UInt64) (p : Ptr) : R Mem := do
  match m.get? p.alloc with
  | some a =>
    if a.kind != .alloca then return m
    let k := p.alloc - firstId
    if !start then return { allocs := m.allocs.modify k fun a => { a with live := false } }
    let n : Int := if sz ≥ 0x8000000000000000 then (a.size : Int) - p.off else sz.toNat
    if 0 ≤ p.off ∧ p.off + n ≤ a.size then
      setBytes m k id (fun s => fill s p.off.toNat stUninit n.toNat) (some true)
    else setBytes m k id id (some true)
  | none => return m

/-! ## Scalar operations -/

def ibin (op : BinOp) (fl : Flags) (x y : Val) : R Val :=
  match x, y with
  | .int w a, .int w' b =>
    if w == w' && okW w then Int.V.binS op (intFlags fl) w a b
    else unsup "integer operands of different widths"
  | .wide w lo1 hi1, .wide w' lo2 hi2 =>
    if w == w' && okWide w then Int.Wide.binS op (intFlags fl) w lo1 hi1 lo2 hi2
    else unsup "integer operands of different widths"
  | _, _ => unsup "integer operation on non-integers"

def icmp (p : ICmp) (x y : Val) : R Val :=
  match x, y with
  | .int w a, .int w' b =>
    if w == w' && okW w then pure (Int.V.ofBool (Int.icmp p w a b))
    else unsup "icmp of different widths"
  | .wide w lo1 hi1, .wide w' lo2 hi2 =>
    if w == w' && okWide w then pure (Int.V.ofBool (Int.Wide.icmp p w lo1 hi1 lo2 hi2))
    else unsup "icmp of different widths"
  | _, _ => unsup "icmp operands"

def fbin (ftz : Bool) (op : BinOp) (k : FKind) (x y : Val) : R Val :=
  match x, y, fbinOf op with
  | .flt k1 a, .flt k2 b, some f =>
    if k1 == k && k2 == k then pure (.flt k (Float.binop f k ftz a b).bits)
    else unsup "float operands of another format"
  | _, _, _ => unsup "float operation operands"

def fcmp (ftz : Bool) (p : FCmp) (k : FKind) (x y : Val) : R Val :=
  match x, y with
  | .flt _ a, .flt _ b => pure (Int.V.ofBool (Float.fcmp p k ftz a b))
  | _, _ => unsup "fcmp operands"

def icast (op : CastOp) (src dst : Ty) (x : Val) : R Val :=
  match src, dst, x with
  | .int w, .int v, .int w' a =>
    if w == w' && okW w && okW v then
      match op with
      | .zext => if w < v then pure (.int v a) else unsup "zext widths"
      | .sext => if w < v then pure (.int v (Int.sext w v a)) else unsup "sext widths"
      | .trunc => if v < w then pure (.int v (Int.trunc v a)) else unsup "trunc widths"
      | _ => unsup "integer cast"
    else if w == w' && okW w && okWide v then Int.Wide.cast1 op w v x
    else unsup "integer cast widths"
  | .int w, .int v, .wide w' _ _ =>
    if w == w' && okWide w then Int.Wide.cast1 op w v x
    else unsup "integer cast widths"
  | _, _, _ => unsup "integer cast operands"

def fcast (ftz : Bool) (op : CastOp) (src dst : Ty) (x : Val) : R Val :=
  match op, src, dst, x with
  | .fpext, .float k, .float ko, .flt _ a => pure (.flt ko (Float.fpext k ko ftz a))
  | .fptrunc, .float k, .float ko, .flt _ a => pure (.flt ko (Float.fptrunc k ko ftz a))
  | .fptosi, .float k, .int w, .flt _ a =>
    if okW w then pure ((Float.fptoi true w k a).elim (.poison (.int w)) (.int w))
    else if okWide w then pure ((Float.fptoiWide true w k a).getD (.poison (.int w)))
    else unsup s!"fptosi to i{w}"
  | .fptoui, .float k, .int w, .flt _ a =>
    if okW w then pure ((Float.fptoi false w k a).elim (.poison (.int w)) (.int w))
    else if okWide w then pure ((Float.fptoiWide false w k a).getD (.poison (.int w)))
    else unsup s!"fptoui to i{w}"
  | .sitofp, .int w, .float ko, .int _ a =>
    if okW w then pure (.flt ko (Float.itof true w ko a).bits) else unsup s!"sitofp of i{w}"
  | .uitofp, .int w, .float ko, .int _ a =>
    if okW w then pure (.flt ko (Float.itof false w ko a).bits) else unsup s!"uitofp of i{w}"
  | .sitofp, .int w, .float ko, .wide _ lo hi =>
    if okWide w then pure (.flt ko (Float.itofWide true w ko lo hi).bits) else unsup s!"sitofp of i{w}"
  | .uitofp, .int w, .float ko, .wide _ lo hi =>
    if okWide w then pure (.flt ko (Float.itofWide false w ko lo hi).bits) else unsup s!"uitofp of i{w}"
  | _, _, _, _ => unsup "float cast operands"

def pcast (op : CastOp) (dst : Ty) (x : Val) : R Val :=
  match op, dst, x with
  | .ptrtoint, .int w, .ptr _ p => do
    if okW w then pure (.int w ((← addrOf p) &&& mask w))
    else if okWide w then pure (wideOfNat w (← addrOf p).toNat)
    else unsup s!"ptrtoint to i{w}"
  | .inttoptr, .ptr _ as, .int _ a => pure (.ptr as (Ptr.ofAddr a))
  | .inttoptr, .ptr _ as, .wide _ lo _ => pure (.ptr as (Ptr.ofAddr lo))
  | .addrspacecast, .ptr _ as, .ptr as0 p => pure (.ptr (if p.alloc == 0 then as else as0) p)
  | _, _, _ => unsup "pointer cast operands"

def pcmp (p : ICmp) (x y : Val) : R Val :=
  match x, y with
  | .ptr _ a, .ptr _ b => do
    if a == b then pure (Int.V.ofBool (Int.icmp p 64 0 0)) else
    if (p == .eq || p == .ne) && (a.alloc ≥ Eval.unlinkedFnAlloc || b.alloc ≥ Eval.unlinkedFnAlloc) then
      if (a.alloc == 0 && a.off == 0) || (b.alloc == 0 && b.off == 0) ||
          (a.alloc ≥ Eval.fnPtrBase && b.alloc ≥ Eval.fnPtrBase) then
        pure (Int.V.ofBool (p == .ne))
      else
        pure (Int.V.ofBool (Int.icmp p 64 (← addrOf a) (← addrOf b)))
    else
      pure (Int.V.ofBool (Int.icmp p 64 (← addrOf a) (← addrOf b)))
  | _, _ => unsup "pointer compare operands"

/-- Check whether `bitcast` between `src` and `dst` disagrees on bit width for `<N x i1>`. -/
def bitcastOk (L : Layout) (src dst : Ty) : Bool :=
  match L.resolve src, L.resolve dst with
  | .vec n e, .int w | .int w, .vec n e =>
    match L.resolve e with
    | .int 1 => n == w
    | _ => true
  | _, _ => true

/-- `bitcast` through the memory encoding of both types. -/
def bitcast (L : Layout) (src dst : Ty) (x : Val) : R Val := do
  let n := (← L.info src).size
  unless n == (← L.info dst).size && bitcastOk L src dst do
    unsup "bitcast between types of different sizes"
  let (d, s) ← L.encode src x n
  L.decode dst d s 0

/-- Scalar `getelementptr`: one base pointer and scalar integer indices. -/
def gep1 (L : Layout) (src : Ty) (b : Val) (idx : Array Val) : R Val := do
  let .ptr as p := b | unsup "getelementptr base"
  let is ← idx.toList.mapM fun
    | .int w x => if okW w then pure (w, x) else unsup s!"GEP index i{w}"
    | .wide w lo _ => if okWide w then pure (64, lo) else unsup s!"GEP index i{w}"
    | _ => unsup "vector or non-integer GEP index"
  let d ← L.gepOffset src is
  pure (.ptr as ⟨p.alloc, p.off + wrap64 d⟩)

/-- Lift a scalar GEP evaluator `f` to handle scalar or vector base/index operands. -/
def gepWith (f : Ty → Val → Array Val → R Val) (src : Ty) (b : Val) (idx : Array Val) : R Val :=
  match Int.V.vecLen (#[b] ++ idx) with
  | none => f src b idx
  | some n =>
    match (#[b] ++ idx).mapM (Int.V.lanes n) with
    | none => unsup "vector GEP operands of different lengths"
    | some ls => do
      let mut out := #[]
      for i in [0:n] do
        let lane := ls.map (·[i]!)
        let lb := lane[0]!
        let li := lane.extract 1 lane.size
        let v ← match lb with
          | .poison t => pure (.poison t)
          | .undef t =>
            if li.any (fun | .poison _ => true | _ => false) then pure (.poison t)
            else pure (.undef t)
          | .ptr as _ =>
            if li.any (fun | .poison _ => true | _ => false) then pure (.poison (.ptr src as))
            else f src lb li
          | _ => f src lb li
        out := out.push v
      return .vec out

/-- `getelementptr`, supporting both scalar and vector base/index operands (broadcasting scalars
to the vector length per LLVM IR LangRef). -/
def gep (L : Layout) (src : Ty) (b : Val) (idx : Array Val) : R Val :=
  gepWith (gep1 L) src b idx

/-! ## Intrinsics -/

/-- The lanes of the operands (scalars are repeated), or the operands themselves when none is a
vector. -/
def lanesOf (args : Array Val) : Option (Option (Array (Array Val))) :=
  match Int.V.vecLen args with
  | none => some none
  | some n => (args.mapM (Int.V.lanes n)).map fun ls =>
    some ((Array.range n).map fun i => ls.map (·[i]!))

/-- Apply `f` to one lane's operands, lane by lane. -/
def perLane (f : Array Val → R Val) (args : Array Val) : R Val :=
  match lanesOf args with
  | none => unsup "vector operands of different lengths"
  | some none => f args
  | some (some ls) => .vec <$> ls.mapM f

def fbits (k : FKind) : Val → Option UInt64
  | .flt k' b => if k' == k then some b else none
  | .int _ b => some b
  | _ => none

/-- One lane of a float intrinsic: poison in, poison out. -/
def floatLane (k : FKind) (f : Array UInt64 → Option Float.FRes) (what : String)
    (args : Array Val) : R Val :=
  if args.any (fun | .poison _ => true | _ => false) then pure (.poison (.float k)) else
  match args.mapM (fbits k) with
  | none => unsup s!"{what}: operands"
  | some xs => match f xs with
    | some r => pure (.flt k r.bits)
    | none => unsup what

/-- `air.frexp.f*(x, i32* e)` on one scalar: the mantissa in `[0.5, 1)` and the exponent. -/
def frexp (k : FKind) (x : UInt64) : UInt64 × UInt64 :=
  if Float.isNaN k x || Float.isInf k x || Float.isZero k x then (x, 0) else
  let m := Float.mant k x
  let t : Int := m.log2.toNat + 1
  let e := Float.expo k x + t
  (Float.roundE k (Float.neg k x) m (-t) false, Float.intBits 32 e)

/-- `air.convert[.sat].<dk>.<dt>.<sk>.<st>` on one lane. -/
def convert (ftz : Bool) (p : List String) (x : Val) : R Val := do
  let (sat, p) := match p with
    | "sat" :: rest => (true, rest)
    | rest => (false, rest)
  let [dk, dt, sk, _] := p | unsup "air.convert name"
  let ty (t : String) : String := (t.dropWhile fun c => c == 'v' || c.isDigit).toString
  let kindOf (t : String) : Option FKind := match ty t with
    | "f32" => some .float | "f16" => some .half | "bf16" => some .bfloat | "f64" => some .double
    | _ => none
  let width (t : String) : Option Nat :=
    let s := ty t
    if s.startsWith "i" then (s.drop 1).toString.toNat? else none
  if let .poison _ := x then
    if dk == "f" then
      let some ko := kindOf dt | unsup "air.convert type"
      return .poison (.float ko)
    else
      let some w := width dt | unsup "air.convert target"
      unless okW w do unsup "air.convert target"
      return .poison (.int w)
  match dk, sk, x with
  | "f", "f", .flt k a => do
    let some ko := kindOf dt | unsup "air.convert type"
    pure (.flt ko (Float.convertF k ko ftz a).bits)
  | "f", s, .int w a => do
    let some ko := kindOf dt | unsup "air.convert type"
    unless (s == "s" || s == "u") && okW w do unsup "air.convert source"
    pure (.flt ko (Float.fz32 ko ftz (Float.itof (s == "s") w ko a).bits))
  | d, "f", .flt k a => do
    let some w := width dt | unsup "air.convert target"
    unless (d == "s" || d == "u") && okW w do unsup "air.convert target"
    pure (.int w (Float.fsat (d == "s") w k ftz a))
  | d, s, .int w1 a => do
    unless (d == "s" || d == "u") && (s == "s" || s == "u") do unsup "air.convert kind"
    let some w2 := width dt | unsup "air.convert widths"
    unless okW w2 && okW w1 do unsup "air.convert widths"
    let v := Int.ival (s == "s") w1 a
    let v := if sat then
        let lo : Int := if d == "s" then -(2 ^ (w2 - 1) : Int) else 0
        let hi : Int := if d == "s" then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1
        max lo (min hi v)
      else v
    pure (.int w2 (Int.ofInt w2 v))
  | _, _, _ => unsup "air.convert operands"

/-- `air.frexp` / `___metal_frexp_*` on scalar or vector float `x`: returns `(mantissa, expTy, expVal)`. -/
def frexpVal (L : Layout) (name : String) (rty : Ty) (x : Val) : R (Val × Ty × Val) :=
  match L.resolve rty, x with
  | .float k, .flt k' b =>
    if k != k' then unsup name else
    let (mv, e) := frexp k b
    pure (.flt k mv, .int 32, .int 32 e)
  | .vec n (.float k), .vec xs =>
    if xs.size != n then unsup s!"{name}: operands" else do
    let pairs ← xs.mapM fun
      | .flt k' b => if k == k' then pure (frexp k b) else unsup name
      | _ => unsup s!"{name}: operands"
    pure (.vec (pairs.map fun (mv, _) => .flt k mv), .vec n (.int 32), .vec (pairs.map fun (_, e) => .int 32 e))
  | _, _ => unsup s!"{name}: operands"

/-- `air.sincos` / `fast_sincos` / `precise_sincos` on scalar or vector float `x`: returns `(sinVal, cosTy, cosVal)`. -/
def sincosVal (L : Layout) (ftz : Bool) (name : String) (rty : Ty) (x : Val) : R (Val × Ty × Val) :=
  let one (k : FKind) (b : UInt64) : R (Val × Val) := do
    let some rs := Float.airFloat "sin" k ftz #[b] | unsup name
    let some rc := Float.airFloat "cos" k ftz #[b] | unsup name
    pure (.flt k rs.bits, .flt k rc.bits)
  match L.resolve rty, x with
  | .float k, .flt k' b =>
    if k != k' then unsup name else do
    let (s, c) ← one k b
    pure (s, .float k, c)
  | .vec n (.float k), .vec xs =>
    if xs.size != n then unsup s!"{name}: operands" else do
    let pairs ← xs.mapM fun
      | .flt k' b => if k == k' then one k b else unsup name
      | _ => unsup s!"{name}: operands"
    pure (.vec (pairs.map (·.1)), .vec n (.float k), .vec (pairs.map (·.2)))
  | _, _ => unsup s!"{name}: operands"

/-- `air.dot` of two float vectors of format `k` (`intrinsics._dot`): the forward chain
`fma(x[n-1], y[n-1], ... fma(x[1], y[1], x[0] · y[0]))` in the element type, every step
flushed for fp32 when the module flushes (docs/apple-gpu.md 4.14, MEASURED for float and half
vectors of 2 to 4 elements; other formats and lengths are approximate, `callApprox`). A poison
element gives poison. -/
def dot (ftz : Bool) (k : FKind) (x y : Val) : R Val := do
  let .vec xs := x | unsup "air.dot operands"
  let .vec ys := y | unsup "air.dot operands"
  unless xs.size == ys.size && 0 < xs.size do unsup "air.dot operands"
  let es := xs ++ ys
  if es.any (fun | .poison _ => true | _ => false) then return .poison (.float k)
  let some bs := es.mapM (fbits k) | unsup "air.dot operands"
  let n := xs.size
  -- `fz`: fp32 flushes; bfloat is computed in fp32 without flushing its inputs (`_dot`)
  let fz := ftz && k == .float
  let acc := (Float.binop .mul k fz bs[0]! bs[n]!).bits
  pure (.flt k ((List.range' 1 (n - 1)).foldl
    (fun acc i => (Float.fma k fz bs[i]! bs[n + i]! acc).bits) acc))

/-- `air.simdgroup_matrix_8x8_<op>` on thread-private memory and values (`intrinsics.
_simdgroup_matrix`): `init_filled` (every element the operand), `init_diag[onal]` (the lane's
two elements of the diagonal matrix), `load` and `store` of the lane's two elements
(`Group.matOffsets`; the other elements of a loaded vector are undef). `multiply_accumulate` is
a collective (`Group.collAll`). -/
def matrix (L : Layout) (lane : Nat) (op : String) (rty : Ty) (args : Array Val) (m : Mem) :
    R (Option Val × Mem) := do
  let arg (i : Nat) : R Val := match args[i]? with
    | some v => pure v
    | none => unsup s!"simdgroup_matrix_8x8_{op}: operands"
  let ptr (i : Nat) : R Ptr := do
    let .ptr _ p ← arg i | unsup s!"simdgroup_matrix_8x8_{op}: pointer"
    pure p
  let shift (p : Ptr) (d : Int) : Ptr := ⟨p.alloc, p.off + d⟩
  match op, L.resolve rty with
  | "init_filled", .vec n _ => pure (some (.vec (Array.replicate n (← arg 0))), m)
  | "init_diag", .vec n e | "init_diagonal", .vec n e =>
    let .float k := L.resolve e | unsup s!"simdgroup_matrix_8x8_{op}: type"
    let v ← arg 0
    let (r, c) := Group.fragCoords lane
    let z : Val := .flt k 0
    pure (some (.vec (#[if r == c then v else z, if r == c + 1 then v else z] ++
      Array.replicate (n - 2) z)), m)
  | "load", .vec n e =>
    let e := L.resolve e
    let p ← ptr 0
    let (d0, d1) ← Group.matOffsets lane (← L.info e).size (args.extract 1 args.size)
    let v0 := (← Mem.load L m e (shift p d0)).1
    let v1 := (← Mem.load L m e (shift p d1)).1
    pure (some (.vec (#[v0, v1] ++ Array.replicate (n - 2) (.undef e))), m)
  | "store", _ =>
    let .vec es ← arg 0 | unsup "simdgroup_matrix_8x8_store: value"
    let some e := es[0]? >>= Group.leafTy | unsup "simdgroup_matrix_8x8_store: value"
    let p ← ptr 1
    let (d0, d1) ← Group.matOffsets lane (← L.info e).size (args.extract 2 args.size)
    let m ← Mem.store L m e (es.getD 0 default) (shift p d0)
    pure (none, ← Mem.store L m e (es.getD 1 default) (shift p d1))
  | _, _ => unsup s!"air.simdgroup_matrix_8x8_{op}"

/-- Geometry and packing AIR intrinsics modelled as approximate (`APPROX`):
their results are always tainted `.apx`, so custom kernels using them do not stop with
`unsupported` while no DEFINITE verdict can rest on their approximate bits. -/
def isGeomOrPackFam (fam : String) : Bool :=
  let nm := Float.stripPrec fam
  nm == "pack" || nm == "unpack" ||
  nm == "length" || nm == "length_squared" ||
  nm == "distance" || nm == "distance_squared" ||
  nm == "normalize" || nm == "cross" ||
  nm == "reflect" || nm == "refract" || nm == "faceforward"

/-- True when AIR intrinsic `name` is a geometry or packing builtin modelled as APPROX. -/
def isApproxGeomOrPack (name : String) : Bool :=
  if PackedFloat.isPackedNumeric name then false
  else match name.splitOn "." with
  | "air" :: fam :: _ => isGeomOrPackFam fam
  | _ => false

/-- True if any scalar or vector lane in `args` is poison. -/
private def anyPoisonVal (args : Array Val) : Bool :=
  args.any fun
    | .poison _ => true
    | .vec xs => xs.any fun | .poison _ => true | _ => false
    | _ => false

/-- Approximate result value of the exact AIR return type `rty` for APPROX-modelled geometry
and packing intrinsics (poison-propagating). -/
private def approxResultVal (L : Layout) (rty : Ty) (args : Array Val) : R Val := do
  let ty := L.resolve rty
  if anyPoisonVal args then
    match ty with
    | .float k => pure (.poison (.float k))
    | .int w => pure (.poison (.int w))
    | .vec n (.float k) => pure (.vec (Array.replicate n (.poison (.float k))))
    | .vec n (.int w) => pure (.vec (Array.replicate n (.poison (.int w))))
    | _ => unsup "approximate intrinsic return type"
  else
    match ty with
    | .float k => pure (.flt k 0)
    | .int w => pure (.int w 0)
    | .vec n (.float k) => pure (.vec (Array.replicate n (.flt k 0)))
    | .vec n (.int w) => pure (.vec (Array.replicate n (.int w 0)))
    | _ => unsup "approximate intrinsic return type"

/-- The scalar (lane) type of a type. -/
def laneTy : Ty → Ty
  | .vec _ e => e
  | t => t

/-- `llvm.powi`: float (scalar or vector) raised to a signed integer power. -/
def llvmPowi (L : Layout) (ftz : Bool) (name : String) (rty : Ty) (args : Array Val) : R Val := do
  let rt := L.resolve rty
  let some a0 := args[0]? | unsup s!"{name}: operands"
  let some e0 := args[1]? | unsup s!"{name}: operands"
  if anyPoisonVal #[a0, e0] then
    match rt with
    | .float k => return .poison (.float k)
    | .vec n (.float k) => return .vec (Array.replicate n (.poison (.float k)))
    | _ => unsup s!"{name}: type"
  let .int ew eb := e0 | unsup s!"{name}: exponent"
  let exp := Int.ival true ew eb
  let one (k : FKind) (x : UInt64) : Val :=
    .flt k (Float.ofF64 k ftz (Float.fpowi (Float.toF64 k (Float.fz32 k ftz x)) exp))
  match rt, a0 with
  | .float k, .flt k' x =>
    if k == k' then pure (one k x) else unsup s!"{name}: operand"
  | .vec n (.float k), .vec xs =>
    if xs.size != n then unsup s!"{name}: operands" else do
    let ys ← xs.mapM fun
      | .flt k' x => if k == k' then pure (one k x) else unsup s!"{name}: operand"
      | _ => unsup s!"{name}: operand"
    pure (.vec ys)
  | _, _ => unsup s!"{name}: operands"

/-- `llvm.vector.reduce.<op>` on integer and float vectors. -/
def vectorReduce (L : Layout) (ftz : Bool) (name op : String) (rty : Ty) (args : Array Val) : R Val := do
  let rt := L.resolve rty
  let intFold (w : Nat) (f : UInt64 → UInt64 → UInt64) (v : Val) : R Val := do
    let .vec xs := v | unsup s!"{name}: operand"
    if xs.isEmpty then unsup s!"{name}: empty vector"
    if xs.any (fun | .poison _ => true | _ => false) then return .poison (.int w)
    let m := AIRLean.Sem.mask w
    let bs ← xs.mapM fun
      | .int w' x => if w' == w then pure (x &&& m) else unsup s!"{name}: lane"
      | _ => unsup s!"{name}: lane"
    let acc := bs.extract 1 bs.size |>.foldl f bs[0]!
    pure (.int w (acc &&& m))
  let fltFold (k : FKind) (start : Option Val) (f : UInt64 → UInt64 → UInt64) (v : Val) : R Val := do
    let .vec xs := v | unsup s!"{name}: operand"
    if xs.isEmpty then unsup s!"{name}: empty vector"
    let sPoison := match start with | some (.poison _) => true | _ => false
    if sPoison || xs.any (fun | .poison _ => true | _ => false) then return .poison (.float k)
    let bs ← xs.mapM fun
      | .flt k' x => if k' == k then pure x else unsup s!"{name}: lane"
      | _ => unsup s!"{name}: lane"
    let acc ← match start with
      | some (.flt k' s0) =>
        if k' == k then pure (bs.foldl f s0) else unsup s!"{name}: start"
      | some _ => unsup s!"{name}: start"
      | none => pure (bs.extract 1 bs.size |>.foldl f bs[0]!)
    pure (.flt k acc)
  match rt, op with
  | .int w, "add" => intFold w (Int.addE w) (args.getD 0 default)
  | .int w, "mul" => intFold w (Int.mulE w) (args.getD 0 default)
  | .int w, "and" => intFold w (· &&& ·) (args.getD 0 default)
  | .int w, "or" => intFold w (· ||| ·) (args.getD 0 default)
  | .int w, "xor" => intFold w (· ^^^ ·) (args.getD 0 default)
  | .int w, "smin" => intFold w (fun a b => if Int.ival true w a ≤ Int.ival true w b then a else b) (args.getD 0 default)
  | .int w, "smax" => intFold w (fun a b => if Int.ival true w a ≥ Int.ival true w b then a else b) (args.getD 0 default)
  | .int w, "umin" => intFold w (fun a b => if a ≤ b then a else b) (args.getD 0 default)
  | .int w, "umax" => intFold w (fun a b => if a ≥ b then a else b) (args.getD 0 default)
  | .float k, "fadd" => fltFold k (some (args.getD 0 default)) (fun a b => (Float.binop .add k ftz a b).bits) (args.getD 1 default)
  | .float k, "fmul" => fltFold k (some (args.getD 0 default)) (fun a b => (Float.binop .mul k ftz a b).bits) (args.getD 1 default)
  | .float k, "fmin" => fltFold k none (Float.minmax false false k ftz) (args.getD 0 default)
  | .float k, "fmax" => fltFold k none (Float.minmax true false k ftz) (args.getD 0 default)
  | .float k, "fminimum" => fltFold k none (Float.minmaxNaN false k ftz) (args.getD 0 default)
  | .float k, "fmaximum" => fltFold k none (Float.minmaxNaN true k ftz) (args.getD 0 default)
  | _, _ => unsup name

/-- Is `fam` a program-scope global built-in getter (`__METAL_GLOBAL_BUILTINS__`, e.g.,
`air.get_global_id.i32`, `air.get_local_id.i16`, `air.get_group_id.i32`, ...)? -/
def isGetBuiltinFam (fam : String) : Bool :=
  fam ∈ ["get_global_id", "get_local_id", "get_group_id", "get_local_size",
         "get_dispatch_local_size", "get_global_size", "get_num_groups",
         "get_local_linear_id", "get_simdgroup_index_in_threadgroup",
         "get_simdgroups_per_threadgroup", "get_dispatch_simdgroups_per_threadgroup",
         "get_thread_index_in_quadgroup", "get_quadgroup_index_in_threadgroup",
         "get_quadgroups_per_threadgroup", "get_dispatch_quadgroups_per_threadgroup"]

/-- Evaluate a program-scope global built-in getter (`air.get_*`) from `ctx`. Axis getters take
axis `0 | 1 | 2` as `args[0]` (returning 0 for out-of-range axis); scalar getters take 0 args. -/
def getBuiltin (ctx : ThreadCtx) (fam : String) (rty : Ty) (args : Array Val) : R Val := do
  let axisDim : Option Dim3 := match fam with
    | "get_global_id" => some ⟨ctx.tg.x * ctx.dispatchTsz.x + ctx.lid.x,
        ctx.tg.y * ctx.dispatchTsz.y + ctx.lid.y, ctx.tg.z * ctx.dispatchTsz.z + ctx.lid.z⟩
    | "get_local_id" => some ctx.lid
    | "get_group_id" => some ctx.tg
    | "get_local_size" => some ctx.tsz
    | "get_dispatch_local_size" => some ctx.dispatchTsz
    | "get_global_size" => some ctx.grid
    | "get_num_groups" => some ctx.tgs
    | _ => none
  let n := ctx.tsz.x * ctx.tsz.y * ctx.tsz.z
  let nd := ctx.dispatchTsz.x * ctx.dispatchTsz.y * ctx.dispatchTsz.z
  let w := ctx.simdWidth
  let ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
  let val ← match axisDim with
    | some d =>
      let k ← match (args[0]? : Option Val) with
        | some (.int _ a) => pure a.toNat
        | some (.poison _) => return .poison rty
        | _ => unsup s!"air.{fam}: axis operand"
      pure (match k with | 0 => d.x | 1 => d.y | 2 => d.z | _ => 0)
    | none =>
      match fam with
      | "get_local_linear_id" => pure ctx.tidx
      | "get_simdgroup_index_in_threadgroup" => pure (ctx.tidx / w)
      | "get_simdgroups_per_threadgroup" => pure (ceilDiv n w)
      | "get_dispatch_simdgroups_per_threadgroup" => pure (ceilDiv nd w)
      | "get_thread_index_in_quadgroup" => pure (ctx.tidx % 4)
      | "get_quadgroup_index_in_threadgroup" => pure (ctx.tidx / 4)
      | "get_quadgroups_per_threadgroup" => pure (ceilDiv n 4)
      | "get_dispatch_quadgroups_per_threadgroup" => pure (ceilDiv nd 4)
      | _ => unsup s!"air.{fam}"
  match rty with
  | .int bw =>
    if 1 ≤ bw ∧ bw ≤ 64 then pure (.int bw ((UInt64.ofNat val) &&& mask bw))
    else unsup s!"air.{fam}: type"
  | _ => unsup s!"air.{fam}: type"

/-- Calls of declared functions (`Ops.call`). -/
def call (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (name : String) (rty : Ty)
    (args : Array Val) (m : Mem) : R (Option Val × Mem) := do
  let parts := name.splitOn "."
  let ret (v : Val) : R (Option Val × Mem) := pure (some v, m)
  let ptrArg (i : Nat) : R Ptr := match args[i]? with
    | some (.ptr _ p) => pure p
    | _ => unsup s!"{name}: pointer operand"
  let natArg (i : Nat) : R UInt64 := match args[i]? with
    | some (.int _ x) => pure x
    | _ => unsup s!"{name}: integer operand"
  match parts with
  | "llvm" :: "lifetime" :: dir :: _ =>
    return (none, ← lifetime m (dir == "start") (← natArg 0) (← ptrArg 1))
  | "llvm" :: b :: rest =>
    if b == "memcpy" || b == "memmove" || b == "memset" then
      let n ← match (args[2]? : Option Val) with
        | some (.int _ x) => pure x.toNat
        | some (.poison _) => .error (.poisonUse "memory intrinsic length")
        | _ => unsup s!"{name}: integer operand"
      if n = 0 then return (none, m)
      if (args[0]? : Option Val) matches some (.poison _) then
        return ← .error (.poisonUse "memory intrinsic pointer")
      if b == "memset" then
        match (args[1]? : Option Val) with
        | some (.int _ x) => return (none, ← memset m (← ptrArg 0) x.toUInt8 n)
        | some (.poison _) => return (none, ← memsetPoison m (← ptrArg 0) n)
        | _ => return ← unsup s!"{name}: integer operand"
      if (args[1]? : Option Val) matches some (.poison _) then
        return ← .error (.poisonUse "memory intrinsic pointer")
      if b == "memcpy" then
        return (none, ← memcpyChecked m (← ptrArg 0) (← ptrArg 1) n)
      return (none, ← memcpy m (← ptrArg 0) (← ptrArg 1) n)
    if b == "assume" || b == "dbg" then return (none, m)
    if b == "powi" then
      return ← ret (← llvmPowi L ftz name rty args)
    if b == "vector" && rest.head? == some "reduce" then
      return ← ret (← vectorReduce L ftz name (rest[1]?.getD "") rty args)
    match laneTy (L.resolve rty) with
    | .float k =>
      ret (← perLane (floatLane k (Float.llvmFloat b k ftz) name) args)
    | _ =>
      match Int.V.intrinsic name args with
      | .ok v => ret v
      | .error e => if Int.Wide.hasWide args then ret (← Int.Wide.intrinsic name args) else .error e
  | "air" :: fam :: rest =>
    match fam with
    | "convert" => ret (← perLane (fun xs => convert ftz rest xs[0]!) (args.extract 0 1))
    | "get_simdgroup_size" | "get_threads_per_simdgroup" =>
      match rty with
      | .int w =>
        if 1 ≤ w ∧ w ≤ 64 then ret (.int w (UInt64.ofNat ctx.simdWidth &&& mask w)) else unsup name
      | _ => unsup name
    | "get_thread_index_in_simdgroup" =>
      match rty with
      | .int w =>
        if 1 ≤ w ∧ w ≤ 64 then ret (.int w (UInt64.ofNat (ctx.tidx % ctx.simdWidth) &&& mask w)) else unsup name
      | _ => unsup name
    | "is_uniform" => ret (.int 1 1)
    | "any" | "all" =>
      -- of a bool vector (`intrinsics._make`: all / any)
      match (args[0]? : Option Val) with
      | some (.vec es) =>
        if es.any (fun | .int 1 _ => false | _ => true) then
          if es.all (fun | .int 1 _ | .poison _ => true | _ => false) then ret (.poison (.int 1))
          else unsup s!"{name}: operand"
        else
          let bs := es.map fun | .int _ b => b != 0 | _ => false
          ret (Int.V.ofBool (if fam == "any" then bs.any id else bs.all id))
      | _ => unsup s!"{name}: operand"
    | "normalize_function_constant_predicate" =>
      match rty, (args[0]? : Option Val) with
      | .int w, some (.int _ x) => ret (.int w (if x != 0 then 1 else 0))
      | .int w, some (.poison _) => ret (.poison (.int w))
      | _, _ => unsup name
    | "frexp" =>
      let (mv, ety, ev) ← frexpVal L name rty (args.getD 0 default)
      let m' ← Mem.store L m ety ev (← ptrArg 1)
      pure (some mv, m')
    | "sincos" | "fast_sincos" | "precise_sincos" =>
      -- sin(x), cos(x) stored through the second operand (`intrinsics._sincos`)
      let (sv, cty, cv) ← sincosVal L ftz name rty (args.getD 0 default)
      let m' ← Mem.store L m cty cv (← ptrArg 1)
      pure (some sv, m')
    | "dot" =>
      match laneTy (L.resolve rty) with
      | .float k => ret (← dot ftz k (args.getD 0 default) (args.getD 1 default))
      | _ => unsup s!"{name}: type"
    | _ =>
      if fam.startsWith "simdgroup_matrix_8x8_" then
        return ← matrix L (ctx.tidx % ctx.simdWidth) ((fam.drop 21).toString) rty args m
      if fam.startsWith "simdgroup_matrix" then unsup name
      if isGeomOrPackFam fam then
        if PackedFloat.isPackedNumeric name then
          match PackedFloat.evalPackUnpack name args #[] with
          | some (v, _) => ret v
          | none => unsup name
        else
          ret (← approxResultVal L rty args)
      else match laneTy (L.resolve rty) with
      | .float k =>
        ret (← perLane (floatLane k (Float.airFloat fam k ftz) name) args)
      | .int _ =>
        if isGetBuiltinFam fam then ret (← getBuiltin ctx fam rty args)
        else ret (← Int.V.intrinsic name args)
      | _ => unsup name
  | _ =>
    if name.startsWith "___metal_frexp_" then
      let (mv, ety, ev) ← frexpVal L name rty (args.getD 0 default)
      let m' ← Mem.store L m ety ev (← ptrArg 1)
      pure (some mv, m')
    else unsup s!"call of @{name}"

/-! ## Approximate results -/

/-- The float format of a type's lanes. -/
def kindOf? (t : Ty) : Option FKind :=
  match laneTy t with
  | .float k => some k
  | _ => none

/-- Is a call a float min/max whose first operand is a constant and the second not? The back
end then swaps them, and a tie (`+0`/`-0`, a flushed denormal and a zero) returns the other
operand than `Float.minmax` (`intrinsics._hw_minmax`). -/
def swapsTie (name : String) (args : List Value) : Bool :=
  let nm := match name.splitOn "." with
    | "air" :: fam :: _ => Float.stripPrec fam
    | "llvm" :: b :: _ => b
    | _ => ""
  (nm == "fmin" || nm == "fmax" || nm == "fmedian3" || nm == "minnum" || nm == "maxnum") &&
    match args with
    | a :: .local .. :: _ => !(a matches .local ..)
    | _ => false

/-- Can the result of a call of `name` with result type `rty` be approximate? -/
def callApprox (name : String) (rty : Ty) : Bool :=
  if Raytracing.isApproxCall name then true else
  if PackedFloat.isPackedNumeric name then false else
  if isApproxGeomOrPack name then true else
  match name.splitOn ".", kindOf? rty with
  | "air" :: "convert" :: rest, _ =>
    -- to binary64 (NaN sign), signed 64-bit to half (Float.itof)
    rest.any (·.endsWith "f64") || (rest.getLast?.any (·.endsWith "i64") && rest.any (·.endsWith "f16"))
  | "air" :: "dot" :: ts, some k =>
    -- exact for float and half vectors of 2 to 4 elements (`intrinsics._make`)
    match (((ts.headD "").drop 1).takeWhile Char.isDigit |>.toString).toNat? with
    | some n => !((k == .float || k == .half) && 2 ≤ n && n ≤ 4)
    | none => true
  | "air" :: fam :: _, some k =>
    if fam.startsWith "simdgroup_matrix_8x8_" then false else
    !Float.exactAir fam k || k == .double || Float.stripPrec fam == "copysign" ||
      ((k == .half || k == .bfloat) && Float.stripPrec fam == "fract")
  | "llvm" :: b :: _, some k => !Float.exactLlvm b || k == .double || b == "copysign"
  | _, some k => name.startsWith "___metal_frexp_" && k == .double
  | _, _ => false

def approx (ins : Instr) : Bool :=
  match ins.op with
  | .bin op a _ =>
    match fbinOf op, kindOf? (Eval.valTy a) with
    | some f, some k =>
      k == .double || Float.rcpDivision f ins.flags k ||
        ((op == .fadd || op == .fsub) &&
          ins.flags.any fun x => x == "contract" || x == "fast" || x == "reassoc")
    | _, _ => false
  | .cast .sitofp v dst =>
    match laneTy (Eval.valTy v), kindOf? dst with
    | .int 64, some .half => true
    | _, _ => false
  | .cast op _ dst => (op == .fpext || op == .fptrunc) && kindOf? dst == some .double
  | .call callee _ args _ => callApprox callee ins.ty || swapsTie callee args
  | _ => false

/-! ## The instance -/

/-- Store size of a type (0 for one without a layout): the access log's sizes. -/
def size (L : Layout) (t : Ty) : Nat := ((L.info t).toOption.map (·.size)).getD 0

/-! ## Thread-private memory -/

/-- A thread's private memory (`alloca`s): a `Mem` whose allocation `firstId + i` is seen by the
program as id `base + i`. `base` keeps private ids apart from the shared allocations' and from
the other threads' (`LeanEval` gives thread `j` of a threadgroup `2^23 + 2^10 * j`). -/
structure Priv where
  base : Nat
  mem : Mem := {}
  deriving Inhabited

/-- Allocations a thread may make (its id range). -/
def privMax : Nat := 2 ^ 10

/-- `p` as a pointer into `pm.mem`: null and raw addresses as they are, a private allocation of
this thread translated; any other allocation (shared memory, another thread's) is a fault, never
an alias. -/
def Priv.loc (pm : Priv) (p : Ptr) : R Ptr :=
  if p.alloc < firstId then pure p
  else if pm.base ≤ p.alloc ∧ p.alloc < pm.base + pm.mem.allocs.size then
    pure ⟨p.alloc - pm.base + firstId, p.off⟩
  else unsup "private access of memory the thread did not allocate"

/-- A fault of `pm.mem` with the allocation id the program sees (`base` on), not its index in
`pm.mem`, which is also a shared allocation's id. -/
def Priv.fault (pm : Priv) : Fault → Fault
  | .oob a o n s w => .oob (a - firstId + pm.base) o n s w
  | .dead a w => .dead (a - firstId + pm.base) w
  | .constWrite a o n => .constWrite (a - firstId + pm.base) o n
  | .uninit a o n => .uninit (a - firstId + pm.base) o n
  | f => f

def Priv.val (pm : Priv) : Val → R Val
  | .ptr 0 p | .ptr 4 p => (.ptr 0 ·) <$> pm.loc p
  | v => pure v

def ops (L : Layout) (ftz : Bool) : Ops Priv where
  ibin op fl _ x y := ibin op fl x y
  icmp p _ x y := icmp p x y
  fbin op _ k x y := fbin ftz op k x y
  fneg _ k x := match x with
    | .flt _ a => pure (.flt k (Float.fneg k a))
    | _ => unsup "fneg operand"
  fcmp p _ k x y := fcmp ftz p k x y
  icast op src dst x := icast op src dst x
  fcast op _ src dst x := fcast ftz op src dst x
  pcast op _ dst x := pcast op dst x
  bitcast src dst x := bitcast L src dst x
  pcmp p x y := pcmp p x y
  gep src _ b idx := gep L src b idx
  alloca pm ty n _ := do
    let i ← L.info ty
    if pm.mem.allocs.size ≥ privMax then unsup s!"more than {privMax} allocas in a thread"
    let (m, p) := pm.mem.alloc .alloca 0 (i.alloc * n)
    pure ({ pm with mem := m }, .ptr 0 ⟨p.alloc - firstId + pm.base, 0⟩)
  free pm v := match v with
    | .ptr _ p => match pm.loc p with
      | .ok q => { pm with mem := pm.mem.kill q.alloc }
      | .error _ => pm
    | _ => pm
  load pm ty v _ := match v with
    | .ptr _ p => do pure (← (Mem.load L pm.mem ty (← pm.loc p)).mapError pm.fault).1
    | _ => unsup "load address"
  store pm ty v p _ := match p with
    | .ptr _ q => do pure { pm with mem := ← (Mem.store L pm.mem ty v (← pm.loc q)).mapError pm.fault }
    | _ => unsup "store address"
  call ctx name rty args pm := do
    let (r, m) ← (call L ftz ctx name rty (← args.mapM pm.val) pm.mem).mapError pm.fault
    pure (r, { pm with mem := m })
  approx := approx

/-- Shared-memory values as bytes for `Sem.GroupEval` (`GroupEval.Codec`): the memory
encoding. A value with a poison byte gives its data bytes and their states (the scheduler keeps
them in threadgroup memory and refuses them in device memory, `GroupEval.storeOf`); an undef
leaf and padding are stored as initialised zero bytes. A load's answer with states decodes
poison and undef bytes to poison and undef leaves and uninitialised bytes to their data
(`uninit` says that one was read). -/
def codec (L : Layout) (ftz : Bool) : GroupEval.Codec where
  size := size L
  enc t v := do
    let n := size L t
    let (d, s) ← L.encode t v n
    if anyEq s 0 stPoison n then pure (d ++ ⟨s.data.map fun x => if x == stUndef then stInit else x⟩)
    else pure d
  dec t bs :=
    let n := size L t
    if n < bs.size then L.decode t (bs.extract 0 n) (bs.extract n bs.size) 0
    else L.decode t bs ⟨Array.replicate bs.size stInit⟩ 0
  uninit n bs := n < bs.size && anyEq bs n stUninit n
  ftz

end AIRLean.Sem.Concrete
