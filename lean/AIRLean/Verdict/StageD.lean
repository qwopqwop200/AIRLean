import AIRLean.Verdict.AirFacts
import AIRLean.Verdict.Diffexec
import AIRLean.Rec.Launches

/-!
# Stage D's comparison of bytes (`airlean/gpu/diffexec.py`)

Stage D compares the GPU's output bytes with Lean's reference run on the same AIR (module
docstring of `airlean/gpu/diffexec.py`). Python runs the GPU and the reference runs and writes their
bytes to files; everything a verdict rests on is decided here, from those bytes, the `.ll` file
and the reference runs' own answers:

* the bytes compared (`exactMismatches`): an element is compared when every written byte of it
  is exact in the reference run (class 1) and the same in every GPU run (`detMask`), and it
  differs when a written byte differs (two NaNs of a whole element excepted);
* the element types: the buffer arguments' MSL types (`AirFacts.bufferTypes`) and, for
  `device char*` bindings, the float type of every device store when the written bytes form
  whole elements of it (`AirFacts.deviceStoreKind`, `wholeElements`);
* which aliasing bindings are compared (`reportOrder`: each written MTLBuffer byte once);
* the approximate path: the candidates outside the floor tolerance (`approxCandidates`) and the
  Monte-Carlo tolerance of the perturbed runs (`mcJudge`, `mcTolerance`), in binary64 as Python
  computes them;
* the caps (`caps`): atomics and tensor operations read from the module, the pointer fixups the
  replay applies, and the reference run's tainted branch or store address, stopped thread and
  findings;
* the merged-load models (`modelStats`, `misConfirmed`) and, last, each finding's tier
  (`Verdict.decide`).

Proved: `exact_element` (every element reported on the exact path is one whose written bytes are
exact and deterministic and differ), `confirmed_caps` (a CONFIRMED exact finding has no cap, so
the kernel's code has no atomics, `AirFacts.atomicsOf_false`, and every threadgroup ran).
`tests/lean/test_lean_premises.py` compares the comparisons with the former Python functions
(`tests/stage_d_ref.py`) on random bytes.
-/

namespace AIRLean.Verdict.StageD
open AIRLean.IR AIRLean.Verdict.AirFacts

/-- One binding's bytes in a reference run: the values and, per byte, the class (0 not written,
1 exact, 2 approximate only, 3 otherwise; `LeanEval.dxViews`). -/
structure View where
  data : ByteArray
  cls : ByteArray

def View.size (v : View) : Nat := v.data.size

def View.wr (v : View) (i : Nat) : Bool := v.cls.get! i != 0

def View.exact (v : View) (i : Nat) : Bool := v.cls.get! i == 1

/-- `stage_d_ref._det_mask`: 1 for the bytes identical in every GPU run; `none` when a run has
fewer than `n` bytes. -/
def detMask (outs : Array ByteArray) (n : Nat) : Option ByteArray := Id.run do
  let some base := outs[0]? | return none
  if base.size < n || outs.any (·.size < n) then return none
  let mut det := ByteArray.mk (Array.replicate n 1)
  for o in outs[1:] do
    for i in [0:n] do
      if o.get! i != base.get! i then det := det.set! i 0
  return some det

/-- Little-endian value of bytes `[a, b)`. -/
def le (d : ByteArray) (a b : Nat) : Nat := Id.run do
  let mut x := 0
  for k in [0:b - a] do
    x := x + (d.get! (a + k)).toNat * 256 ^ k
  return x

/-- The element `[e0, e1)` is compared and differs on the exact path: every written byte is
exact and deterministic, some byte is written, and a written byte differs. -/
def exactDiffers (v : View) (g det : ByteArray) (e0 e1 : Nat) : Bool :=
  (List.range (e1 - e0)).all (fun k => let i := e0 + k; !v.wr i || (v.exact i && det.get! i == 1)) &&
  (List.range (e1 - e0)).any (fun k => v.wr (e0 + k)) &&
  (List.range (e1 - e0)).any (fun k => let i := e0 + k; v.wr i && v.data.get! i != g.get! i)

def Fk.toFmt : Fk → Fmt
  | .float => .float | .half => .half | .bfloat => .bfloat

/-- `stage_d_ref._exact_mismatches`: the bytes compared (written bytes of compared elements) and the
elements `(e0, e1, whole)` that differ, of `esz`-byte elements (a partial tail element last).
Every byte of a whole element is written; two NaNs in a whole element are no mismatch. -/
def exactCore (v : View) (g det : ByteArray) (esz : Nat) (fmt : Option Fmt := none) : Nat × List (Nat × Nat × Bool) :=
  Id.run do
    let n := v.size
    let full := n / esz * esz
    let mut compared := 0
    let mut bad : Array (Nat × Nat) := #[]
    let elems := (List.range (full / esz)).map (fun k => (k * esz, k * esz + esz)) ++
      (if full < n then [(full, n)] else [])
    for (e0, e1) in elems do
      let mut ok := true
      let mut wr := 0
      let mut neq := false
      for i in [e0:e1] do
        let w := v.wr i
        if w then
          wr := wr + 1
          if v.data.get! i != g.get! i then neq := true
        if w && !(v.exact i && det.get! i == 1) then ok := false
      if ok && wr > 0 then
        compared := compared + wr
        if neq then bad := bad.push (e0, e1)
    let out := bad.toList.filterMap fun (e0, e1) =>
      let whole := (List.range (e1 - e0)).all (fun k => v.wr (e0 + k)) && e1 - e0 == esz
      if whole && isNanPair fmt (e1 - e0) (le v.data e0 e1) (le g e0 e1) then none
      else some (e0, e1, whole)
    return (compared, out)

/-- `exactCore`, each element checked again by `exactDiffers` (`exact_element`). -/
def exactMismatches (v : View) (g det : ByteArray) (esz : Nat) (fmt : Option Fmt := none) : Nat × List (Nat × Nat × Bool) :=
  let r := exactCore v g det esz fmt
  (r.1, r.2.filter fun (e0, e1, _) => exactDiffers v g det e0 e1)

/-- Whether a single-byte mismatch at `pos` inside a mixed-dtype `device char*` binding belongs
to a whole, naturally aligned float element (of one of the float kinds `fks` written to the
binding) where both reference `v` and GPU `g` hold NaNs in that float format. -/
def isMixedNanByte (v : View) (g : ByteArray) (fks : List Fk) (pos : Nat) : Bool :=
  fks.any fun k =>
    let sz := k.size
    let e0 := pos / sz * sz
    let e1 := e0 + sz
    e1 ≤ v.size && e1 ≤ g.size &&
    (List.range sz).all (fun j => v.wr (e0 + j)) &&
    isNanPair (some (Fk.toFmt k)) sz (le v.data e0 e1) (le g e0 e1)

/-- Whether `pos` lies inside any (possibly unaligned) whole float span `[e0, e0 + sz)` of a
written float kind `k ∈ fks` where both `v` and `g` decode as NaN in `k`. -/
def hasUnalignedMixedNan (v : View) (g : ByteArray) (fks : List Fk) (pos : Nat) : Bool :=
  fks.any fun k =>
    let sz := k.size
    (List.range sz).any fun off =>
      if off ≤ pos then
        let e0 := pos - off
        let e1 := e0 + sz
        e1 ≤ v.size && e1 ≤ g.size &&
        (List.range sz).all (fun j => v.wr (e0 + j)) &&
        isNanPair (some (Fk.toFmt k)) sz (le v.data e0 e1) (le g e0 e1)
      else false

/-- Filter aligned quiet-NaN payload byte differences out of single-byte mismatches on a
mixed-dtype `device char*` binding that receives float stores of kinds `fks`. -/
def filterMixedNan (v : View) (g : ByteArray) (fks : List Fk) (es : List (Nat × Nat × Bool)) :
    List (Nat × Nat × Bool) :=
  es.filter fun (e0, e1, _) => !(e1 == e0 + 1 && isMixedNanByte v g fks e0)

/-- `stage_d_ref._whole_elements`: every element is written entirely or not at all. -/
def wholeElements (v : View) (esz : Nat) : Bool :=
  let n := v.size / esz * esz
  (List.range (v.size - n)).all (fun k => !v.wr (n + k)) &&
  (List.range (n / esz)).all fun e =>
    let ws := (List.range esz).map fun k => v.wr (e * esz + k)
    ws.all id || ws.all (!·)

/-! ## Floats (binary64, as Python's `float`) -/

def pow2 (e : Int) : Float := Float.scaleB 1.0 e

/-- `diffexec._decode`. -/
def decode (k : Fk) (b : Nat) : Float :=
  match k with
  | .float => (Float32.ofBits b.toUInt32).toFloat
  | .bfloat => (Float32.ofBits (b * 65536).toUInt32).toFloat
  | .half =>
    let s : Float := if b / 32768 % 2 == 1 then -1.0 else 1.0
    let e := b / 1024 % 32
    let m := b % 1024
    if e == 31 then (if m == 0 then s / 0.0 else 0.0 / 0.0)
    else if e == 0 then s * Float.ofNat m * pow2 (-24)
    else s * Float.ofNat (1024 + m) * pow2 (Int.ofNat e - 25)

def finite (x : Float) : Bool := !x.isNaN && !x.isInf

/-- `stage_d_ref._ulp`. -/
def ulp (k : Fk) (v : Float) : Float :=
  let (p, emin) : Int × Int := match k with
    | .float => (24, -126) | .half => (11, -14) | .bfloat => (8, -126)
  if !finite v then 1.0 / 0.0
  else
    let a := v.abs
    let e : Int := if a == 0.0 then emin else (a.frExp.2 - 1)
    pow2 (max e emin - (p - 1))

/-- `stage_d_ref._ABS_FLOOR`. -/
def absFloor : Fk → Float
  | .float => pow2 (-100) | .half => pow2 (-24) | .bfloat => pow2 (-100)

/-- `stage_d_ref._MAX`: the largest finite value. -/
def maxFinite : Fk → Float
  | .float => Float.ofNat (2 ^ 24 - 1) * pow2 104
  | .half => 65504.0
  | .bfloat => Float.ofNat 255 * pow2 120

/-- Stage D's tolerances (`DiffOptions.tol_spread`, `tol_ulps`, `tol_rel`). -/
structure Tol where
  spread : Float
  ulps : Float
  rel : Float

def fmax (a b : Float) : Float := if a < b then b else a

/-- Base tolerance for reference value `a` and Monte-Carlo spread `spread`. -/
def mcTolBase (o : Tol) (k : Fk) (a spread : Float) : Float :=
  let aMag := if a.isInf then maxFinite k else a
  fmax (fmax (o.spread * spread) (o.ulps * ulp k aMag)) (fmax (o.rel * aMag.abs) (absFloor k))

/-- Stage D Monte-Carlo tolerance check (neither `a` nor `g` is NaN).
Mirrors `Bounds/FormatBounds.lean:inf_accept`:
* finite vs finite: outside when `|g - a| > tol`;
* Inf vs Inf: accepted iff same sign (`a == g`); opposite-sign Inf is always rejected;
* Inf vs finite: accepted ONLY when a perturbed MC run also crossed the overflow boundary
  (`mcOverflow = true`) OR the finite value matches the Inf sign and `|fin| + tol >= maxFinite k`
  with finite `spread`. -/
def mcTolerance (o : Tol) (k : Fk) (a g spread : Float) (mcOverflow : Bool := false) : Option Float :=
  let tol := mcTolBase o k a spread
  if a.isInf && g.isInf then
    if a == g then none else some tol
  else if a.isInf != g.isInf then
    if mcOverflow then none
    else
      let sameSign := (a > 0.0 && g > 0.0) || (a < 0.0 && g < 0.0)
      let fin := if a.isInf then g else a
      if sameSign && !spread.isInf && fin.abs + tol >= maxFinite k then none
      else some tol
  else
    if (g - a).abs > tol then some tol else none

/-- `stage_d_ref._approx_candidates`: the elements compared on the approximate path (every byte
written and approximate in the strict run `a`, exact in the `noapprox` run `b`, deterministic)
and those whose GPU value is outside the floor tolerance. -/
def approxCandidates (o : Tol) (a b : View) (g det : ByteArray) (k : Fk) : Nat × List Nat := Id.run do
  let esz := k.size
  let n := a.size / esz * esz
  let mut compared := 0
  let mut out : Array Nat := #[]
  for e in [0:n / esz] do
    let e0 := e * esz
    let ok := (List.range esz).all fun j => let i := e0 + j
      a.wr i && det.get! i == 1 && a.cls.get! i ≥ 2 && b.cls.get! i == 1
    if !ok then continue
    compared := compared + 1
    if (List.range esz).all fun j => a.data.get! (e0 + j) == g.get! (e0 + j) then continue
    let ai := le a.data e0 (e0 + esz)
    let gi := le g e0 (e0 + esz)
    if isNanPair (some (Fk.toFmt k)) esz ai gi then continue
    let A := decode k ai
    let G := decode k gi
    if A == G then continue
    if finite A && finite G then
      let floor := fmax (fmax (o.ulps * ulp k A) (o.rel * A.abs)) (absFloor k)
      if (G - A).abs ≤ floor then continue
    out := out.push e0
  return (compared, out.toList)

/-- One element outside the Monte-Carlo tolerance: offset, the spread of the perturbed runs and
the tolerance (NaN for a NaN on one side only). -/
structure ApproxBad where
  e0 : Nat
  spread : Float
  tol : Float

/-- Monte-Carlo spread and overflow-crossing indicator across perturbed runs `mcs` for element `e0`.
Returns `(spread, mcOverflow)` where `mcOverflow = true` when a perturbed run crossed between
finite and `G`'s infinity sign (or could not be read / flipped NaN). -/
def mcStats (k : Fk) (A G : Float) (mcs : List (Option View)) (e0 : Nat) : Float × Bool := Id.run do
  let esz := k.size
  let inf : Float := 1.0 / 0.0
  let mut spread : Float := 0.0
  let mut mcOverflow : Bool := false
  for c in mcs do
    match c with
    | none => spread := inf; mcOverflow := true; break
    | some cv =>
      if !(List.range esz).all (fun j => cv.wr (e0 + j)) then
        spread := inf; mcOverflow := true; break
      let C := decode k (le cv.data e0 (e0 + esz))
      if C.isNaN != A.isNaN then
        spread := inf; mcOverflow := true; break
      if !C.isNaN && !A.isNaN then
        if A.isInf != C.isInf then
          if (!A.isInf && G.isInf && C == G) || (A.isInf && !G.isInf && !C.isInf) then
            mcOverflow := true
        let d := if !(C.isInf || A.isInf) then (C - A).abs else if C == A then 0.0 else inf
        spread := fmax spread d
  return (spread, mcOverflow)

/-- Judge a single candidate element `e0` against perturbed runs `mcs`. -/
def mcJudgeElem (o : Tol) (k : Fk) (a : View) (g : ByteArray) (mcs : List (Option View)) (e0 : Nat) :
    Option ApproxBad :=
  let esz := k.size
  let A := decode k (le a.data e0 (e0 + esz))
  let G := decode k (le g e0 (e0 + esz))
  let (spread, mcOverflow) := mcStats k A G mcs e0
  if A.isNaN || G.isNaN then
    if spread == 0.0 && A.isNaN != G.isNaN then some ⟨e0, spread, 0.0 / 0.0⟩ else none
  else
    match mcTolerance o k A G spread mcOverflow with
    | some tol => some ⟨e0, spread, tol⟩
    | none => none

/-- `stage_d_ref.mc_judge` for one binding: of the candidates `cand`, those outside the tolerance the
perturbed runs `mcs` (this binding's view in each, `none` when a run has none) give. -/
def mcJudge (o : Tol) (k : Fk) (a : View) (g : ByteArray) (mcs : List (Option View)) (cand : List Nat) :
    List ApproxBad :=
  if mcs.isEmpty then [] else cand.filterMap (mcJudgeElem o k a g mcs)

/-! ## The launch -/

/-- A finding of a reference run, as far as the caps read it (`leanstageb._finding`). -/
structure RunFinding where
  kind : String
  tier : String
  benign : Bool
  /-- `details.element_aligned` (0: not given) and `details.align` of a misaligned load. -/
  elementAligned : Nat
  align : Nat

/-- What a reference run answered besides its bytes (`diffexec.InterpRun`). -/
structure RunFacts where
  branch : Option Nat
  dst : Option Nat
  nonterminating : Bool
  findings : List RunFinding
  /-- Distinct threadgroups it ran. -/
  tgsRun : Nat
  /-- Loads the merged-load model moved, and whether one would leave its allocation. -/
  rounded : Nat := 0
  roundFailed : Bool := false

/-- `stage_d_ref._elem_aligned_misaligned`. -/
def RunFinding.elemAligned (f : RunFinding) : Bool :=
  f.kind == "misaligned" && f.tier == SUSPECT && f.elementAligned != 0

/-- What the kernel's module says (`AirFacts`). -/
structure Code where
  /-- `none`: the Lean parser rejects the module or the kernel is not in it. -/
  atomics : Option Bool
  tensorOps : Bool
  /-- Binding index to (float type, element size) from the MSL type names. -/
  types : List (Nat × Option Fk × Nat)
  /-- `device char*` bindings and the float type of every device store (`none`: not one type). -/
  bytes : List Nat
  storeKind : Option Fk
  /-- Per-binding inferred float store summary (`AirFacts.bindingStoreKinds`). -/
  bindingStoreKinds : List (Nat × BindingStoreInfo) := []

def Code.ofModule (m : Module) (kernel : String) : Code :=
  let fs := kernelFunctions m kernel
  if (m.kernels.find? (·.name == kernel)).isNone then
    { atomics := none, tensorOps := false, types := [], bytes := [], storeKind := none, bindingStoreKinds := [] }
  else
    { atomics := atomicsOf m fs, tensorOps := AirFacts.tensorOps fs, types := bufferTypes m kernel,
      bytes := byteBindings m kernel, storeKind := deviceStoreKind fs,
      bindingStoreKinds := AirFacts.bindingStoreKinds m kernel }

/-- `stage_d_ref._caps`: why the run cannot CONFIRM a mismatch. `fixups`: pointer fixups the replay
applies; `ignoreMis`: leave out the element-aligned misaligned findings. -/
def caps (c : Code) (fixups : Nat) (r : RunFacts) (ignoreMis : Bool) : List String :=
  let bad := r.findings.filter fun f =>
    !(f.kind == "race" && f.benign) && !(f.kind == "int-overflow" && f.tier == SUSPECT) &&
      !(ignoreMis && f.elemAligned)
  let kinds := (bad.map fun f => s!"{f.kind}/{f.tier}").toArray.qsort (· < ·) |>.toList.eraseDups
  (match c.atomics with
    | some false => []
    | some true => ["atomics: final values may depend on the order of atomic operations"]
    | none => ["atomics: not all of the kernel's code is known (it may use atomics)"]) ++
  (if fixups > 0 then ["pointer fixups: memory reached through recorded GPU pointers is only " ++
    "partly snapshotted"] else []) ++
  (match r.branch with
    | some l => [s!"tainted branch controls device stores (line {l}): the GPU may take the other side"]
    | none => []) ++
  (match r.dst with | some l => [s!"store through a tainted address (line {l})"] | none => []) ++
  (if r.nonterminating then ["interpreter stopped a nonterminating thread"] else []) ++
  (if c.tensorOps then ["tensor operations: preview model (lean/AIRLean/Sem/Tensor.lean)"] else []) ++
  (if kinds.isEmpty then [] else ["interpreter findings: " ++ ", ".intercalate kinds])

/-- One buffer binding of the launch (the recording). -/
structure Binding where
  index : Nat
  offset : Nat
  bufferId : String

/-- `stage_d_ref._report_order`: the bindings to compare (of `cand`), each written MTLBuffer byte once.
Of aliasing bindings (one MTLBuffer) the one with the largest offset is kept, then another only
if it has written bytes not seen yet. -/
def reportOrder (bs : List Binding) (views : Nat → Option View) (cand : List Nat) : List Nat := Id.run do
  let start (i : Nat) := ((bs.find? (·.index == i)).map (·.offset)).getD 0
  let sorted := (cand.toArray.qsort fun i j => start i > start j || (start i == start j && i < j)).toList
  let mut seen : Std.HashMap String ByteArray := {}
  let mut order : Array Nat := #[]
  for idx in sorted do
    match bs.find? (·.index == idx), views idx with
    | some b, some v =>
      if b.bufferId.isEmpty then order := order.push idx; continue
      let size := bs.foldl (fun m x => if x.bufferId == b.bufferId then
        max m (x.offset + ((views x.index).map View.size).getD 0) else m) 0
      let got := (seen.get? b.bufferId).getD (ByteArray.mk (Array.replicate size 0))
      let ws := (List.range v.size).filter v.wr
      if !ws.isEmpty && ws.all (fun i => got.get! (b.offset + i) == 1) then continue
      if ws.isEmpty && order.any (fun j => match bs.find? (·.index == j) with
          | some x => x.offset == b.offset && x.bufferId == b.bufferId
          | none => false) then continue
      seen := seen.insert b.bufferId (ws.foldl (fun g i => g.set! (b.offset + i) 1) got)
      order := order.push idx
    | _, _ => order := order.push idx
  return (order.qsort (· < ·)).toList

/-- A launch as stage D sees it: its code, bindings, threadgroups, the pointer fixups the replay
applies, the GPU runs' outputs per binding and the tolerances. -/
structure Launch where
  code : Code
  bindings : List Binding
  tgTotal : Nat
  fixups : Nat
  gpu : Array (Nat → Option ByteArray)
  tol : Tol

/-- A reference run: its views per binding and its answer. -/
structure Run where
  views : Nat → Option View
  facts : RunFacts
  indices : List Nat

def Run.full (L : Launch) (r : Run) : Bool := r.facts.tgsRun ≥ L.tgTotal

/-- The deterministic-byte masks of the bindings `r` viewed whose GPU output has its length
(`diffexec_dets`). -/
def dets (L : Launch) (r : Run) : List (Nat × ByteArray) :=
  r.indices.filterMap fun i => do
    let v ← r.views i
    let g ← L.gpu[0]? >>= (· i)
    if g.size != v.size then none
    let det ← detMask (L.gpu.filterMap (· i)) v.size
    if (L.gpu.filterMap (· i)).size != L.gpu.size then none
    pure (i, det)

def gpu0 (L : Launch) (i : Nat) : ByteArray := ((L.gpu[0]? >>= (· i))).getD .empty

/-- The classification of one run (`diff_dispatch.classify`): float types (inferred ones apart),
the bindings compared, the exact mismatches, and the bytes counted. -/
structure Classified where
  kinds : List (Nat × Fk)
  inferred : List (Nat × Fk)
  order : List Nat
  exactBytes : Nat
  nondetBytes : Nat
  exact : List (Nat × List (Nat × Nat × Bool))

def classify (L : Launch) (r : Run) : Classified := Id.run do
  let ds := dets L r
  let det (i : Nat) := ((ds.lookup i)).getD .empty
  let base := L.code.types.filterMap fun (i, k, _) => k.map (i, ·)
  let mut kinds := base
  let mut inferred := []
  for i in L.code.bytes do
    if (kinds.lookup i).isNone then
      let inferredKind? : Option Fk := match L.code.bindingStoreKinds.lookup i with
        | some info =>
          match info.singleKind? with
          | some k => some k
          | none => if info.floatKinds.isEmpty && !info.hasOther then L.code.storeKind else none
        | none => L.code.storeKind
      if let some k := inferredKind? then
        if let some v := r.views i then
          if wholeElements v k.size then
            kinds := kinds ++ [(i, k)]
            inferred := inferred ++ [(i, k)]
  let order := reportOrder L.bindings r.views (ds.map (·.1))
  let nondet := ds.foldl (fun s (i, d) => s + match r.views i with
    | some v => (List.range v.size).countP fun j => v.wr j && d.get! j != 1
    | none => 0) 0
  let mut exactBytes := 0
  let mut exact := []
  for i in order do
    let some v := r.views i | continue
    let fk := kinds.lookup i
    let esz := match fk with
      | some k => k.size
      | none => match (L.code.types.find? (·.1 == i)) with
        | some (_, _, s) => s
        | none => if v.size % 4 == 0 then 4 else 1
    let (c, bad0) := exactMismatches v (gpu0 L i) (det i) esz (fk.map Fk.toFmt)
    let bad :=
      if fk.isNone && L.code.bytes.contains i then
        let fks := (L.code.bindingStoreKinds.lookup i).map (·.floatKinds) |>.getD []
        if fks.isEmpty then bad0 else filterMixedNan v (gpu0 L i) fks bad0
      else bad0
    exactBytes := exactBytes + c
    if !bad.isEmpty then exact := exact ++ [(i, bad)]
  return { kinds, inferred, order, exactBytes, nondetBytes := nondet, exact }

/-- Tainted bytes that differ (`diff_dispatch`'s `need_b`): whether the `noapprox` run can tell
which are approximate only, and the tainted bytes that are equal. -/
def tainted (L : Launch) (r : Run) (cl : Classified) : Bool × Nat := Id.run do
  let ds := dets L r
  let mut need := false
  let mut equal := 0
  for i in cl.order do
    let some v := r.views i | continue
    let det := (ds.lookup i).getD .empty
    let g := gpu0 L i
    let mut tb := 0
    let mut neq := 0
    for j in [0:v.size] do
      if v.wr j && v.cls.get! j ≥ 2 && det.get! j == 1 then
        tb := tb + 1
        if v.data.get! j != g.get! j then neq := neq + 1
    equal := equal + (tb - neq)
    if neq > 0 && (cl.kinds.lookup i).isSome then need := true
  return (need, equal)

/-- The approximate path of run `a` with its `noapprox` run `b` (per binding: candidates) and,
with perturbed runs `mcs`, the elements outside their tolerance. -/
def approx (L : Launch) (a : Run) (cl : Classified) (b : Run) :
    Nat × List (Nat × List Nat) := Id.run do
  let ds := dets L a
  let mut elems := 0
  let mut cands := []
  for i in cl.order do
    let some k := cl.kinds.lookup i | continue
    let some av := a.views i | continue
    let some bv := b.views i | continue
    let (c, cand) := approxCandidates L.tol av bv (gpu0 L i) ((ds.lookup i).getD .empty) k
    elems := elems + c
    if !cand.isEmpty then cands := cands ++ [(i, cand)]
  return (elems, cands)

def judge (L : Launch) (a : Run) (cl : Classified) (cands : List (Nat × List Nat)) (mcs : List Run) :
    List (Nat × List ApproxBad) :=
  cands.filterMap fun (i, cand) => do
    let k ← cl.kinds.lookup i
    let av ← a.views i
    match mcJudge L.tol k av (gpu0 L i) (mcs.map (·.views i)) cand with
    | [] => none
    | bad => some (i, bad)

/-- The merged-load models' candidate roundings: 4, 8 and the vector alignments seen, each above an
element alignment and at most the vector alignment of some element-aligned misaligned load. -/
def rounds (r : RunFacts) : List Nat :=
  let pairs := (r.findings.filter RunFinding.elemAligned).map fun f => (f.align, f.elementAligned)
  let cs := [4, 8] ++ pairs.map (·.1)
  (cs.eraseDups.filter fun R => pairs.any fun (al, e) => e < R && R ≤ al).toArray.qsort (· < ·) |>.toList

/-- Why no merged-load model can confirm (`blocked`). -/
def blocked (L : Launch) (a : Run) (cl : Classified) : List String :=
  (if a.full L then [] else ["interpreter sampled threadgroups"]) ++
  (if cl.nondetBytes > 0 then ["GPU output not deterministic"] else []) ++
  (match caps L.code L.fixups a.facts true with
    | [] => []
    | cs => ["other caps: " ++ "; ".intercalate cs])

/-- One merged-load model: the strict run `x`, its `noapprox` run `y` and perturbed runs `mcs`. -/
structure ModelRuns where
  roundTo : Nat
  x : Run
  y : Option Run
  mcs : Option (List Run)

/-- A model run's comparison (one record of the merged-load models): why it cannot match, or the bytes and
elements it compares, its mismatches, whether it compares every element that differed in `a`,
and whether it has approximate candidates (whose perturbed runs it needs, `mcs`). -/
structure ModelStats where
  roundTo : Nat
  why : Option String
  exactBytes : Nat := 0
  approxElems : Nat := 0
  mismatches : Option Nat := none
  covered : Bool := false
  needMc : Bool := false

def ModelStats.model (s : ModelStats) : Model :=
  { roundTo := s.roundTo, mismatches := s.mismatches, covered := s.covered,
    compared := s.exactBytes + s.approxElems }

def modelStats (L : Launch) (a : Run) (cl : Classified) (approxBad : List (Nat × List ApproxBad))
    (rs : List Nat) (m : ModelRuns) : ModelStats := Id.run do
  let x := m.x
  if !rs.contains m.roundTo then
    return { roundTo := m.roundTo, why := some "rounding is not a candidate for this launch" }
  if !x.full L then
    return { roundTo := m.roundTo, why := some "model run sampled threadgroups" }
  if x.facts.rounded == 0 then return { roundTo := m.roundTo, why := some "no load moved" }
  if x.facts.roundFailed then
    return { roundTo := m.roundTo, why := some "a rounded load would leave its allocation" }
  if !(caps L.code L.fixups x.facts true).isEmpty then
    return { roundTo := m.roundTo, why := some "caps in the model run" }
  let ds := dets L a
  let mut nExact := 0
  let mut nApprox := 0
  let mut bad := 0
  let mut cand : List (Nat × List Nat) := []
  let mut covered := true
  for i in cl.order do
    let some v := x.views i | covered := false; continue
    let det := (ds.lookup i).getD .empty
    let g := gpu0 L i
    let k := cl.kinds.lookup i
    let esz := match k with
      | some k => k.size
      | none => match (L.code.types.find? (·.1 == i)) with
        | some (_, _, s) => s
        | none => if v.size % 4 == 0 then 4 else 1
    let (c, be) := exactMismatches v g det esz (k.map Fk.toFmt)
    nExact := nExact + c
    bad := bad + be.length
    if let some k := k then
      if let some y := m.y then
        if let some yv := y.views i then
          let (c2, cl2) := approxCandidates L.tol v yv g det k
          nApprox := nApprox + c2
          if !cl2.isEmpty then cand := cand ++ [(i, cl2)]
    let exactAt (e0 e1 : Nat) := (List.range (e1 - e0)).all fun j => v.exact (e0 + j)
    for (e0, e1, _) in (cl.exact.lookup i).getD [] do
      if !exactAt e0 e1 then covered := false
    for ab in (approxBad.lookup i).getD [] do
      let e1 := ab.e0 + (k.map Fk.size).getD 1
      let ap := match m.y >>= (·.views i) with
        | some yv => (List.range (e1 - ab.e0)).all fun j => let p := ab.e0 + j
            v.wr p && v.cls.get! p ≥ 2 && yv.exact p
        | none => false
      if !(exactAt ab.e0 e1 || ap) then covered := false
  let mut needMc := false
  if !cand.isEmpty && bad == 0 then
    match m.mcs with
    | some mcs =>
      if mcs.isEmpty then
        needMc := true; bad := bad + 1
      else
        for (i, cs) in cand do
          if let some k := cl.kinds.lookup i then
            if let some v := x.views i then
              bad := bad + (mcJudge L.tol k v (gpu0 L i) (mcs.map (·.views i)) cs).length
    | none => needMc := true; bad := bad + 1
  return { roundTo := m.roundTo, why := none, exactBytes := nExact, approxElems := nApprox,
           mismatches := some bad, covered, needMc }

/-- A finding stage D reports: binding, path, its elements (`(e0, e1, whole)`; on the approximate
path with spread and tolerance), tier, rule and per-element signatures. -/
structure Found where
  index : Nat
  approx : Bool
  kind : Option Fk
  elems : List (Nat × Nat × Bool)
  bad : List ApproxBad
  tier : String
  rule : Option String
  sigs : List (Option String)

/-- The tier of one finding (`Verdict.decide` over its elements). -/
def found (L : Launch) (a : Run) (caps : List String) (mis : Bool) (i : Nat) (approx : Bool)
    (k : Option Fk) (elems : List (Nat × Nat × Bool)) (bad : List ApproxBad) : Found :=
  let av := (a.views i).getD ⟨.empty, .empty⟩
  let g := gpu0 L i
  let es := elems.map fun (e0, e1, whole) =>
    ({ size := e1 - e0, expect := le av.data e0 e1, got := le g e0 e1, whole } : Elem)
  let fk := k.map Fk.toFmt
  let (tier, rule) := decide approx fk caps (a.full L) es mis
  { index := i, approx, kind := k, elems, bad, tier, rule, sigs := es.map (sigOf fk) }

/-- Everything stage D has run so far for a launch, and what it concludes. -/
structure Input where
  launch : Launch
  a : Run
  b : Option Run
  mcs : Option (List Run)
  models : List ModelRuns

structure Output where
  cl : Classified
  caps : List String
  needB : Bool
  taintedEqual : Nat
  approxElems : Nat
  cands : List (Nat × List Nat)
  approxBad : List (Nat × List ApproxBad)
  /-- The merged-load models: whether they apply, `blocked`, the roundings to try, each run's
  comparison, and whether one confirms. -/
  misaligned : Bool
  blocked : List String
  rounds : List Nat
  models : List ModelStats
  mis : Bool
  found : List Found

def run (inp : Input) : Output := Id.run do
  let L := inp.launch
  let a := inp.a
  let cl := classify L a
  let (needB, taintedEqual) := tainted L a cl
  let (approxElems, cands) := match inp.b with
    | some b => approx L a cl b
    | none => (0, [])
  let approxBad := match inp.mcs with
    | some mcs => if mcs.isEmpty then [] else judge L a cl cands mcs
    | none => []
  let misaligned := (!cl.exact.isEmpty || !approxBad.isEmpty) && a.facts.findings.any RunFinding.elemAligned
  let bl := if misaligned then blocked L a cl else []
  let rs := if misaligned then rounds a.facts else []
  let models := if misaligned && bl.isEmpty then inp.models.map (modelStats L a cl approxBad rs) else []
  let mis := misaligned && misConfirmed (!bl.isEmpty) (models.map ModelStats.model)
  let cs := caps L.code L.fixups a.facts mis
  let exactCapsFor (i : Nat) (es : List (Nat × Nat × Bool)) : List String :=
    if (cl.kinds.lookup i).isNone && L.code.bytes.contains i then
      let fks := (L.code.bindingStoreKinds.lookup i).map (·.floatKinds) |>.getD []
      if !fks.isEmpty then
        match a.views i with
        | some v =>
          if es.any (fun (e0, e1, _) => e1 == e0 + 1 && hasUnalignedMixedNan v (gpu0 L i) fks e0) then
            cs ++ ["mixed-dtype device char* binding: unaligned NaN-payload ambiguity"]
          else cs
        | none => cs
      else cs
    else cs
  let fs := cl.exact.map (fun (i, es) => found L a (exactCapsFor i es) mis i false (cl.kinds.lookup i) es []) ++
    approxBad.map fun (i, bad) =>
      let k := cl.kinds.lookup i
      let esz := (k.map Fk.size).getD 1
      found L a cs mis i true k (bad.map fun x => (x.e0, x.e0 + esz, true)) bad
  return { cl, caps := cs, needB, taintedEqual, approxElems, cands, approxBad, misaligned,
           blocked := bl, rounds := rs, models, mis, found := fs }

/-! ## Theorems -/

/-- Every element `exactMismatches` reports is compared and differs: each written byte is exact in
the reference run and deterministic on the GPU, some byte is written, and a written byte
differs. -/
theorem exact_element {v : View} {g det : ByteArray} {esz e0 e1 : Nat} {whole : Bool}
    {k : Option Fmt}
    (h : (e0, e1, whole) ∈ (exactMismatches v g det esz k).2) : exactDiffers v g det e0 e1 = true := by
  simp only [exactMismatches, List.mem_filter] at h
  exact h.2

/-- No cap: the module is known and has no atomics nor tensor operations, the replay applies no
pointer fixup, and the reference run has no tainted branch or store address and stopped no
thread. -/
theorem caps_nil {c : Code} {fixups : Nat} {r : RunFacts} {ig : Bool} (h : caps c fixups r ig = []) :
    c.atomics = some false ∧ fixups = 0 ∧ r.branch = none ∧ r.dst = none ∧ r.nonterminating = false ∧
      c.tensorOps = false := by
  unfold caps at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, hf⟩, hb⟩, hd⟩, hn⟩, ht⟩, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · revert ha; cases c.atomics with
    | none => simp
    | some x => cases x <;> simp
  · revert hf; split <;> simp_all
  · revert hb; cases r.branch <;> simp
  · revert hd; cases r.dst <;> simp
  · revert hn; cases r.nonterminating <;> simp
  · revert ht; cases c.tensorOps <;> simp

theorem atomics_cap_blocks {c : Code} {fixups : Nat} {r : RunFacts} {ig : Bool}
    (h : sigCaps (caps c fixups r ig) = []) : c.atomics = some false := by
  unfold caps sigCaps at h
  simp only [List.filter_append, List.append_eq_nil_iff] at h
  have h1 := h.1.1.1.1.1.1
  revert h1
  cases c.atomics with
  | none => decide
  | some x => cases x <;> decide

/-- A CONFIRMED stage-D finding rests on a module without atomics (`AirFacts.atomicsOf` over the
functions the kernel reaches, `AirFacts.atomicsOf_false`), unless it is an approximate-path
finding confirmed by a merged-load model (whose runs `blocked` already requires to have no other
cap). On the exact path through `gpu-interp-mismatch` there is no cap at all and every
threadgroup ran. -/
theorem found_confirmed {L : Launch} {a : Run} {c : Code} {fixups : Nat} {r : RunFacts} {ig mis : Bool}
    {i : Nat} {ap : Bool} {k : Option Fk} {elems : List (Nat × Nat × Bool)} {bad : List ApproxBad}
    (h : (found L a (caps c fixups r ig) mis i ap k elems bad).tier = CONFIRMED) :
    c.atomics = some false ∨ (ap = true ∧ mis = true) := by
  unfold found at h
  rcases decide_confirmed h with h1 | h2 | h3
  · exact .inl (caps_nil h1.2.1).1
  · exact .inl (atomics_cap_blocks h2.2.2)
  · exact .inr h3

theorem found_exact {L : Launch} {a : Run} {cs : List String} {mis : Bool} {i : Nat}
    {k : Option Fk} {elems : List (Nat × Nat × Bool)} {bad : List ApproxBad}
    (h : (found L a cs mis i false k elems bad).rule = some "gpu-interp-mismatch") :
    cs = [] ∧ a.full L = true := by
  unfold found decide at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff] at hc
    exact ⟨hc.1.1.1, hc.1.1.2⟩
  · split at h
    · simp at h
    · simp at h

/-- Aligned quiet-NaN payload byte differences in mixed-dtype `device char*` bindings are never
kept by `filterMixedNan`. -/
theorem filterMixedNan_drops_aligned_nan {v : View} {g : ByteArray} {fks : List Fk}
    {es : List (Nat × Nat × Bool)} {e0 : Nat} {whole : Bool}
    (hnan : isMixedNanByte v g fks e0 = true) :
    (e0, e0 + 1, whole) ∉ filterMixedNan v g fks es := by
  intro hmem
  simp only [filterMixedNan, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff] at hmem
  rcases hmem.2 with hne | hf
  · simp at hne
  · rw [hnan] at hf; cases hf

/-- A non-boundary `Inf`-vs-finite mismatch (no perturbed MC overflow, and either opposite sign
or `|fin| + tol < maxFinite k` or infinite spread) is never accepted by `mcTolerance`. -/
theorem mcTolerance_rejects_spurious_inf {o : Tol} {k : Fk} {a g spread : Float} {mcOverflow : Bool}
    (hdiff : a.isInf ≠ g.isInf)
    (hnoOv : mcOverflow = false)
    (hnonBnd : (((a > 0.0 && g > 0.0) || (a < 0.0 && g < 0.0)) &&
      !spread.isInf && (if a.isInf then g else a).abs + mcTolBase o k a spread >= maxFinite k) = false) :
    (mcTolerance o k a g spread mcOverflow).isSome = true := by
  unfold mcTolerance
  have h1 : (a.isInf && g.isInf) = false := by
    cases ha : a.isInf <;> cases hg : g.isInf <;> simp_all
  have h2 : (a.isInf != g.isInf) = true := by
    cases ha : a.isInf <;> cases hg : g.isInf <;> simp_all
  simp [h1, h2, hnoOv, hnonBnd]

/-- Opposite-sign infinities (`+Inf` vs `-Inf`) are never accepted by `mcTolerance`. -/
theorem mcTolerance_rejects_inf_sign_mismatch {o : Tol} {k : Fk} {a g spread : Float}
    {mcOverflow : Bool}
    (ha : a.isInf = true) (hg : g.isInf = true) (hne : (a == g) = false) :
    (mcTolerance o k a g spread mcOverflow).isSome = true := by
  unfold mcTolerance
  simp [ha, hg, hne]

/-- Non-boundary `Inf`-vs-finite mismatches are never silently accepted by `mcJudge`:
when `mcs` is non-empty, `e0 ∈ cand`, neither `A` nor `G` is NaN, `A.isInf ≠ G.isInf`,
no perturbed MC run crossed the overflow boundary, and the finite side is not within `tol`
of `maxFinite k` with matching sign, `mcJudge` reports `e0`. -/
theorem mcJudge_rejects_spurious_inf {o : Tol} {k : Fk} {a : View} {g : ByteArray}
    {mcs : List (Option View)} {cand : List Nat} {e0 : Nat}
    (hmcs : mcs ≠ [])
    (he0 : e0 ∈ cand)
    (hAnan : (decode k (le a.data e0 (e0 + k.size))).isNaN = false)
    (hGnan : (decode k (le g e0 (e0 + k.size))).isNaN = false)
    (hdiff : (decode k (le a.data e0 (e0 + k.size))).isInf ≠ (decode k (le g e0 (e0 + k.size))).isInf)
    (hnoOv : (mcStats k (decode k (le a.data e0 (e0 + k.size))) (decode k (le g e0 (e0 + k.size))) mcs e0).2 = false)
    (hnonBnd :
      let A := decode k (le a.data e0 (e0 + k.size))
      let G := decode k (le g e0 (e0 + k.size))
      let spread := (mcStats k A G mcs e0).1
      (((A > 0.0 && G > 0.0) || (A < 0.0 && G < 0.0)) &&
        !spread.isInf && (if A.isInf then G else A).abs + mcTolBase o k A spread >= maxFinite k) = false) :
    ∃ bad ∈ mcJudge o k a g mcs cand, bad.e0 = e0 := by
  have hempty : mcs.isEmpty = false := by cases mcs with | nil => exact absurd rfl hmcs | cons _ _ => rfl
  let A := decode k (le a.data e0 (e0 + k.size))
  let G := decode k (le g e0 (e0 + k.size))
  let st := mcStats k A G mcs e0
  have htol := mcTolerance_rejects_spurious_inf (o := o) (k := k) (a := A) (g := G)
    (spread := st.1) (mcOverflow := st.2) hdiff hnoOv hnonBnd
  cases hres : mcTolerance o k A G st.1 st.2 with
  | none => simp [hres] at htol
  | some tol =>
    refine ⟨⟨e0, st.1, tol⟩, ?_, rfl⟩
    simp only [mcJudge, hempty, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
    refine ⟨e0, he0, ?_⟩
    simp only [mcJudgeElem, A, G, st] at hAnan hGnan hres ⊢
    simp [hAnan, hGnan, hres]

end AIRLean.Verdict.StageD
