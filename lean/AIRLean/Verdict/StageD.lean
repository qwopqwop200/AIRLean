import AIRLean.Verdict.AirFacts
import AIRLean.Verdict.Diffexec

/-! # Stage D's comparison of bytes (`AIRLean.Native.Pipeline` / `lean/ffi/metal_host.m`) -/

namespace AIRLean.Verdict.StageD
open AIRLean.IR AIRLean.Verdict.AirFacts

/-- One binding's bytes in a reference run: values and per-byte class (0 unwritten, 1 exact, 2 approx, 3 other). -/
structure View where
  data : ByteArray
  cls : ByteArray

def View.size (v : View) : Nat := v.data.size
def View.wr (v : View) (i : Nat) : Bool := v.cls.get! i != 0
def View.exact (v : View) (i : Nat) : Bool := v.cls.get! i == 1

private def allSpan (lo len : Nat) (p : Nat → Bool) : Bool := (List.range len).all fun k => p (lo + k)
private def anySpan (lo len : Nat) (p : Nat → Bool) : Bool := (List.range len).any fun k => p (lo + k)
private def detOf (ds : List (Nat × ByteArray)) (i : Nat) : ByteArray := (ds.lookup i).getD .empty
private def guardMsgs (gs : List (Bool × String)) : List String := gs.filterMap fun (c, m) => if c then some m else none

/-- 1 for the bytes identical in every GPU run; `none` when a run has fewer than `n` bytes. -/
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
  for k in [0:b - a] do x := x + (d.get! (a + k)).toNat * 256 ^ k
  return x

/-- Element `[e0, e1)` is compared and differs on the exact path. -/
def exactDiffers (v : View) (g det : ByteArray) (e0 e1 : Nat) : Bool :=
  allSpan e0 (e1 - e0) (fun i => !v.wr i || (v.exact i && det.get! i == 1)) &&
  anySpan e0 (e1 - e0) v.wr &&
  anySpan e0 (e1 - e0) (fun i => v.wr i && v.data.get! i != g.get! i)

def Fk.toFmt : Fk → Fmt
  | .float => .float | .half => .half | .bfloat => .bfloat

/-- Bytes compared and differing elements `(e0, e1, whole)` of `esz`-byte elements (two NaNs in a whole element excepted). -/
def exactCore (v : View) (g det : ByteArray) (esz : Nat) (fmt : Option Fmt := none) : Nat × List (Nat × Nat × Bool) :=
  let n := v.size; let full := n / esz * esz
  let elems := (List.range (full / esz)).map (fun k => (k * esz, k * esz + esz)) ++
    (if full < n then [(full, n)] else [])
  let (compared, bad) := elems.foldl (init := (0, (#[] : Array (Nat × Nat × Bool)))) fun (cmp, bad) (e0, e1) =>
    let len := e1 - e0
    let wr := (List.range len).countP fun k => v.wr (e0 + k)
    if wr > 0 && allSpan e0 len (fun i => !v.wr i || (v.exact i && det.get! i == 1)) then
      let neq := anySpan e0 len fun i => v.wr i && v.data.get! i != g.get! i
      let whole := wr == len && len == esz
      let bad' := if neq && !(whole && isNanPair fmt len (le v.data e0 e1) (le g e0 e1))
        then bad.push (e0, e1, whole) else bad
      (cmp + wr, bad')
    else (cmp, bad)
  (compared, bad.toList)

/-- `exactCore`, each element checked again by `exactDiffers` (`exact_element`). -/
def exactMismatches (v : View) (g det : ByteArray) (esz : Nat) (fmt : Option Fmt := none) : Nat × List (Nat × Nat × Bool) :=
  let r := exactCore v g det esz fmt
  (r.1, r.2.filter fun (e0, e1, _) => exactDiffers v g det e0 e1)

private def isNanSpan (v : View) (g : ByteArray) (k : Fk) (e0 : Nat) : Bool :=
  let sz := k.size; let e1 := e0 + sz
  e1 ≤ v.size && e1 ≤ g.size && allSpan e0 sz v.wr &&
    isNanPair (some (Fk.toFmt k)) sz (le v.data e0 e1) (le g e0 e1)

def isMixedNanByte (v : View) (g : ByteArray) (fks : List Fk) (pos : Nat) : Bool :=
  fks.any fun k => isNanSpan v g k (pos / k.size * k.size)

def hasUnalignedMixedNan (v : View) (g : ByteArray) (fks : List Fk) (pos : Nat) : Bool :=
  fks.any fun k => (List.range k.size).any fun off => off ≤ pos && isNanSpan v g k (pos - off)

def filterMixedNan (v : View) (g : ByteArray) (fks : List Fk) (es : List (Nat × Nat × Bool)) :
    List (Nat × Nat × Bool) :=
  es.filter fun (e0, e1, _) => !(e1 == e0 + 1 && isMixedNanByte v g fks e0)

/-- Every element is written entirely or not at all. -/
def wholeElements (v : View) (esz : Nat) : Bool :=
  let n := v.size / esz * esz
  allSpan n (v.size - n) (!v.wr ·) &&
  (List.range (n / esz)).all fun e => allSpan (e * esz) esz v.wr || allSpan (e * esz) esz (!v.wr ·)

/-! ## Floats (IEEE 754 binary64) -/

def pow2 (e : Int) : Float := Float.scaleB 1.0 e

def decode (k : Fk) (b : Nat) : Float :=
  match k with
  | .float => (Float32.ofBits b.toUInt32).toFloat
  | .bfloat => (Float32.ofBits (b * 65536).toUInt32).toFloat
  | .half =>
    let s : Float := if b / 32768 % 2 == 1 then -1.0 else 1.0
    let e := b / 1024 % 32; let m := b % 1024
    if e == 31 then (if m == 0 then s / 0.0 else 0.0 / 0.0)
    else if e == 0 then s * Float.ofNat m * pow2 (-24)
    else s * Float.ofNat (1024 + m) * pow2 (Int.ofNat e - 25)

def finite (x : Float) : Bool := !x.isNaN && !x.isInf

def ulp (k : Fk) (v : Float) : Float :=
  let (p, emin) : Int × Int := match k with | .float => (24, -126) | .half => (11, -14) | .bfloat => (8, -126)
  if !finite v then 1.0 / 0.0
  else let a := v.abs; pow2 (max (if a == 0.0 then emin else a.frExp.2 - 1) emin - (p - 1))

def absFloor : Fk → Float
  | .float => pow2 (-100) | .half => pow2 (-24) | .bfloat => pow2 (-100)

def maxFinite : Fk → Float
  | .float => Float.ofNat (2 ^ 24 - 1) * pow2 104 | .half => 65504.0 | .bfloat => Float.ofNat 255 * pow2 120

structure Tol where
  spread : Float
  ulps : Float
  rel : Float

def fmax (a b : Float) : Float := if a < b then b else a

def mcTolBase (o : Tol) (k : Fk) (a spread : Float) : Float :=
  let aMag := if a.isInf then maxFinite k else a
  fmax (fmax (o.spread * spread) (o.ulps * ulp k aMag)) (fmax (o.rel * aMag.abs) (absFloor k))

def mcTolerance (o : Tol) (k : Fk) (a g spread : Float) (mcOverflow : Bool := false) : Option Float :=
  let tol := mcTolBase o k a spread
  if a.isInf && g.isInf then if a == g then none else some tol
  else if a.isInf != g.isInf then
    if mcOverflow then none
    else
      let sameSign := (a > 0.0 && g > 0.0) || (a < 0.0 && g < 0.0)
      let fin := if a.isInf then g else a
      if sameSign && !spread.isInf && fin.abs + tol >= maxFinite k then none else some tol
  else if (g - a).abs > tol then some tol else none

def approxCandidates (o : Tol) (a b : View) (g det : ByteArray) (k : Fk) : Nat × List Nat := Id.run do
  let esz := k.size; let n := a.size / esz * esz
  let mut compared := 0; let mut out : Array Nat := #[]
  for e in [0:n / esz] do
    let e0 := e * esz
    if !allSpan e0 esz (fun i => a.wr i && det.get! i == 1 && a.cls.get! i ≥ 2 && b.cls.get! i == 1) then continue
    compared := compared + 1
    if allSpan e0 esz (fun i => a.data.get! i == g.get! i) then continue
    let ai := le a.data e0 (e0 + esz); let gi := le g e0 (e0 + esz)
    if isNanPair (some (Fk.toFmt k)) esz ai gi then continue
    let A := decode k ai; let G := decode k gi
    if A == G then continue
    if finite A && finite G && (G - A).abs ≤ fmax (fmax (o.ulps * ulp k A) (o.rel * A.abs)) (absFloor k) then continue
    out := out.push e0
  return (compared, out.toList)

structure ApproxBad where
  e0 : Nat
  spread : Float
  tol : Float

def mcStats (k : Fk) (A G : Float) (mcs : List (Option View)) (e0 : Nat) : Float × Bool := Id.run do
  let esz := k.size; let inf : Float := 1.0 / 0.0
  let mut spread : Float := 0.0; let mut mcOverflow : Bool := false
  for c in mcs do
    let some cv := c | return (inf, true)
    if !allSpan e0 esz cv.wr then return (inf, true)
    let C := decode k (le cv.data e0 (e0 + esz))
    if C.isNaN != A.isNaN then return (inf, true)
    if !C.isNaN && !A.isNaN then
      if A.isInf != C.isInf && ((!A.isInf && G.isInf && C == G) || (A.isInf && !G.isInf && !C.isInf)) then
        mcOverflow := true
      spread := fmax spread (if !(C.isInf || A.isInf) then (C - A).abs else if C == A then 0.0 else inf)
  return (spread, mcOverflow)

def mcJudgeElem (o : Tol) (k : Fk) (a : View) (g : ByteArray) (mcs : List (Option View)) (e0 : Nat) :
    Option ApproxBad :=
  let esz := k.size
  let A := decode k (le a.data e0 (e0 + esz)); let G := decode k (le g e0 (e0 + esz))
  let (spread, mcOverflow) := mcStats k A G mcs e0
  if A.isNaN || G.isNaN then
    if spread == 0.0 && A.isNaN != G.isNaN then some ⟨e0, spread, 0.0 / 0.0⟩ else none
  else (mcTolerance o k A G spread mcOverflow).map fun tol => ⟨e0, spread, tol⟩

def mcJudge (o : Tol) (k : Fk) (a : View) (g : ByteArray) (mcs : List (Option View)) (cand : List Nat) :
    List ApproxBad :=
  if mcs.isEmpty then [] else cand.filterMap (mcJudgeElem o k a g mcs)

/-! ## The launch -/

structure RunFinding where
  kind : String
  tier : String
  benign : Bool
  elementAligned : Nat
  align : Nat

structure RunFacts where
  branch : Option Nat
  dst : Option Nat
  nonterminating : Bool
  findings : List RunFinding
  tgsRun : Nat
  rounded : Nat := 0
  roundFailed : Bool := false

def RunFinding.elemAligned (f : RunFinding) : Bool :=
  f.kind == "misaligned" && f.tier == SUSPECT && f.elementAligned != 0

structure Code where
  atomics : Option Bool
  tensorOps : Bool
  types : List (Nat × Option Fk × Nat)
  bytes : List Nat
  storeKind : Option Fk
  bindingStoreKinds : List (Nat × BindingStoreInfo) := []

def Code.ofModule (m : Module) (kernel : String) : Code :=
  let fs := kernelFunctions m kernel
  if (m.kernels.find? (·.name == kernel)).isNone then
    { atomics := none, tensorOps := false, types := [], bytes := [], storeKind := none, bindingStoreKinds := [] }
  else
    { atomics := atomicsOf m fs, tensorOps := AirFacts.tensorOps fs, types := bufferTypes m kernel,
      bytes := byteBindings m kernel, storeKind := deviceStoreKind fs,
      bindingStoreKinds := AirFacts.bindingStoreKinds m kernel }

def caps (c : Code) (fixups : Nat) (r : RunFacts) (ignoreMis : Bool) : List String :=
  let bad := r.findings.filter fun f =>
    !(f.kind == "race" && f.benign) && !(f.kind == "int-overflow" && f.tier == SUSPECT) &&
      !(ignoreMis && f.elemAligned)
  let kinds := (bad.map fun f => s!"{f.kind}/{f.tier}").toArray.qsort (· < ·) |>.toList.eraseDups
  (match c.atomics with
    | some false => []
    | some true => ["atomics: final values may depend on the order of atomic operations"]
    | none => ["atomics: not all of the kernel's code is known (it may use atomics)"]) ++
  guardMsgs [
    (fixups > 0, "pointer fixups: memory reached through recorded GPU pointers is only partly snapshotted"),
    (r.branch.isSome, s!"tainted branch controls device stores (line {r.branch.getD 0}): the GPU may take the other side"),
    (r.dst.isSome, s!"store through a tainted address (line {r.dst.getD 0})"),
    (r.nonterminating, "interpreter stopped a nonterminating thread"),
    (c.tensorOps, "tensor operations: preview model (lean/AIRLean/Sem/Tensor.lean)"),
    (!kinds.isEmpty, "interpreter findings: " ++ ", ".intercalate kinds)]

structure Binding where
  index : Nat
  offset : Nat
  bufferId : String

def reportOrder (bs : List Binding) (views : Nat → Option View) (cand : List Nat) : List Nat := Id.run do
  let start (i : Nat) := ((bs.find? (·.index == i)).map (·.offset)).getD 0
  let sorted := (cand.toArray.qsort fun i j => start i > start j || (start i == start j && i < j)).toList
  let mut seen : Std.HashMap String ByteArray := {}; let mut order : Array Nat := #[]
  for idx in sorted do
    match bs.find? (·.index == idx), views idx with
    | some b, some v =>
      if b.bufferId.isEmpty then order := order.push idx; continue
      let size := bs.foldl (fun m x => if x.bufferId == b.bufferId then
        max m (x.offset + ((views x.index).map View.size).getD 0) else m) 0
      let got := (seen.get? b.bufferId).getD (ByteArray.mk (Array.replicate size 0))
      let ws := (List.range v.size).filter v.wr
      if !ws.isEmpty && ws.all (fun i => got.get! (b.offset + i) == 1) then continue
      if ws.isEmpty && order.any (fun j => (bs.find? (·.index == j)).any fun x =>
          x.offset == b.offset && x.bufferId == b.bufferId) then continue
      seen := seen.insert b.bufferId (ws.foldl (fun g i => g.set! (b.offset + i) 1) got)
      order := order.push idx
    | _, _ => order := order.push idx
  return (order.qsort (· < ·)).toList

structure Launch where
  code : Code
  bindings : List Binding
  tgTotal : Nat
  fixups : Nat
  gpu : Array (Nat → Option ByteArray)
  tol : Tol

structure Run where
  views : Nat → Option View
  facts : RunFacts
  indices : List Nat

def Run.full (L : Launch) (r : Run) : Bool := r.facts.tgsRun ≥ L.tgTotal

def dets (L : Launch) (r : Run) : List (Nat × ByteArray) :=
  r.indices.filterMap fun i => do
    let v ← r.views i
    let g ← L.gpu[0]? >>= (· i)
    if g.size != v.size then none
    let outs := L.gpu.filterMap (· i)
    if outs.size != L.gpu.size then none
    let det ← detMask outs v.size
    pure (i, det)

def gpu0 (L : Launch) (i : Nat) : ByteArray := ((L.gpu[0]? >>= (· i))).getD .empty

structure Classified where
  kinds : List (Nat × Fk)
  inferred : List (Nat × Fk)
  order : List Nat
  exactBytes : Nat
  nondetBytes : Nat
  exact : List (Nat × List (Nat × Nat × Bool))

private def elemSizeFor (L : Launch) (fk : Option Fk) (i vSize : Nat) : Nat :=
  match fk with
  | some k => k.size
  | none => match L.code.types.find? (·.1 == i) with
    | some (_, _, s) => s | none => if vSize % 4 == 0 then 4 else 1

private def mixedFloatKinds (L : Launch) (kinds : List (Nat × Fk)) (i : Nat) : List Fk :=
  if (kinds.lookup i).isNone && L.code.bytes.contains i then
    (L.code.bindingStoreKinds.lookup i).map (·.floatKinds) |>.getD []
  else []

def classify (L : Launch) (r : Run) : Classified := Id.run do
  let ds := dets L r
  let mut kinds := L.code.types.filterMap fun (i, k, _) => k.map (i, ·)
  let mut inferred := []
  for i in L.code.bytes do
    if (kinds.lookup i).isNone then
      let inferredKind? := match L.code.bindingStoreKinds.lookup i with
        | some info => info.singleKind? <|> if info.floatKinds.isEmpty && !info.hasOther then L.code.storeKind else none
        | none => L.code.storeKind
      if let some k := inferredKind? then
        if let some v := r.views i then
          if wholeElements v k.size then kinds := kinds ++ [(i, k)]; inferred := inferred ++ [(i, k)]
  let order := reportOrder L.bindings r.views (ds.map (·.1))
  let nondet := ds.foldl (fun s (i, d) => s + ((r.views i).map fun v =>
    (List.range v.size).countP fun j => v.wr j && d.get! j != 1).getD 0) 0
  let mut exactBytes := 0; let mut exact := []
  for i in order do
    let some v := r.views i | continue
    let fk := kinds.lookup i
    let (c, bad0) := exactMismatches v (gpu0 L i) (detOf ds i) (elemSizeFor L fk i v.size) (fk.map Fk.toFmt)
    let fks := mixedFloatKinds L kinds i
    let bad := if fks.isEmpty then bad0 else filterMixedNan v (gpu0 L i) fks bad0
    exactBytes := exactBytes + c
    if !bad.isEmpty then exact := exact ++ [(i, bad)]
  return { kinds, inferred, order, exactBytes, nondetBytes := nondet, exact }

def tainted (L : Launch) (r : Run) (cl : Classified) : Bool × Nat := Id.run do
  let ds := dets L r; let mut need := false; let mut equal := 0
  for i in cl.order do
    let some v := r.views i | continue
    let det := detOf ds i; let g := gpu0 L i
    let mut tb := 0; let mut neq := 0
    for j in [0:v.size] do
      if v.wr j && v.cls.get! j ≥ 2 && det.get! j == 1 then
        tb := tb + 1; if v.data.get! j != g.get! j then neq := neq + 1
    equal := equal + (tb - neq)
    if neq > 0 && (cl.kinds.lookup i).isSome then need := true
  return (need, equal)

def approx (L : Launch) (a : Run) (cl : Classified) (b : Run) : Nat × List (Nat × List Nat) := Id.run do
  let ds := dets L a; let mut elems := 0; let mut cands := []
  for i in cl.order do
    let some k := cl.kinds.lookup i | continue
    let some av := a.views i | continue
    let some bv := b.views i | continue
    let (c, cand) := approxCandidates L.tol av bv (gpu0 L i) (detOf ds i) k
    elems := elems + c
    if !cand.isEmpty then cands := cands ++ [(i, cand)]
  return (elems, cands)

def judge (L : Launch) (a : Run) (cl : Classified) (cands : List (Nat × List Nat)) (mcs : List Run) :
    List (Nat × List ApproxBad) :=
  cands.filterMap fun (i, cand) => do
    let k ← cl.kinds.lookup i; let av ← a.views i
    match mcJudge L.tol k av (gpu0 L i) (mcs.map (·.views i)) cand with
    | [] => none | bad => some (i, bad)

def rounds (r : RunFacts) : List Nat :=
  let pairs := (r.findings.filter RunFinding.elemAligned).map fun f => (f.align, f.elementAligned)
  let cs := [4, 8] ++ pairs.map (·.1)
  (cs.eraseDups.filter fun R => pairs.any fun (al, e) => e < R && R ≤ al).toArray.qsort (· < ·) |>.toList

def blocked (L : Launch) (a : Run) (cl : Classified) : List String :=
  let cs := caps L.code L.fixups a.facts true
  guardMsgs [(!a.full L, "interpreter sampled threadgroups"),
    (cl.nondetBytes > 0, "GPU output not deterministic"),
    (!cs.isEmpty, "other caps: " ++ "; ".intercalate cs)]

structure ModelRuns where
  roundTo : Nat
  x : Run
  y : Option Run
  mcs : Option (List Run)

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
  let guards : List (Bool × String) := [
    (!rs.contains m.roundTo, "rounding is not a candidate for this launch"),
    (!x.full L, "model run sampled threadgroups"),
    (x.facts.rounded == 0, "no load moved"),
    (x.facts.roundFailed, "a rounded load would leave its allocation"),
    (!(caps L.code L.fixups x.facts true).isEmpty, "caps in the model run")]
  if let some (_, why) := guards.find? (·.1) then return { roundTo := m.roundTo, why := some why }
  let ds := dets L a
  let mut nExact := 0; let mut nApprox := 0; let mut bad := 0
  let mut cand : List (Nat × List Nat) := []; let mut covered := true
  for i in cl.order do
    let some v := x.views i | covered := false; continue
    let det := detOf ds i; let g := gpu0 L i; let k := cl.kinds.lookup i
    let (c, be) := exactMismatches v g det (elemSizeFor L k i v.size) (k.map Fk.toFmt)
    nExact := nExact + c; bad := bad + be.length
    if let (some k, some yv) := (k, m.y >>= (·.views i)) then
      let (c2, cl2) := approxCandidates L.tol v yv g det k
      nApprox := nApprox + c2; if !cl2.isEmpty then cand := cand ++ [(i, cl2)]
    let exactAt (e0 e1 : Nat) := allSpan e0 (e1 - e0) v.exact
    for (e0, e1, _) in (cl.exact.lookup i).getD [] do if !exactAt e0 e1 then covered := false
    for ab in (approxBad.lookup i).getD [] do
      let e1 := ab.e0 + (k.map Fk.size).getD 1
      let ap := (m.y >>= (·.views i)).any fun yv =>
        allSpan ab.e0 (e1 - ab.e0) fun p => v.wr p && v.cls.get! p ≥ 2 && yv.exact p
      if !(exactAt ab.e0 e1 || ap) then covered := false
  let mut needMc := false
  if !cand.isEmpty && bad == 0 then
    match m.mcs with
    | some mcs =>
      if mcs.isEmpty then needMc := true; bad := bad + 1
      else for (i, cs) in cand do
        if let (some k, some v) := (cl.kinds.lookup i, x.views i) then
          bad := bad + (mcJudge L.tol k v (gpu0 L i) (mcs.map (·.views i)) cs).length
    | none => needMc := true; bad := bad + 1
  return { roundTo := m.roundTo, why := none, exactBytes := nExact, approxElems := nApprox,
           mismatches := some bad, covered, needMc }

structure Found where
  index : Nat
  approx : Bool
  kind : Option Fk
  elems : List (Nat × Nat × Bool)
  bad : List ApproxBad
  tier : String
  rule : Option String
  sigs : List (Option String)

def found (L : Launch) (a : Run) (caps : List String) (mis : Bool) (i : Nat) (approx : Bool)
    (k : Option Fk) (elems : List (Nat × Nat × Bool)) (bad : List ApproxBad) : Found :=
  let av := (a.views i).getD ⟨.empty, .empty⟩; let g := gpu0 L i
  let es := elems.map fun (e0, e1, whole) =>
    ({ size := e1 - e0, expect := le av.data e0 e1, got := le g e0 e1, whole } : Elem)
  let fk := k.map Fk.toFmt
  let (tier, rule) := decide approx fk caps (a.full L) es mis
  { index := i, approx, kind := k, elems, bad, tier, rule, sigs := es.map (sigOf fk) }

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
  misaligned : Bool
  blocked : List String
  rounds : List Nat
  models : List ModelStats
  mis : Bool
  found : List Found

def run (inp : Input) : Output := Id.run do
  let L := inp.launch; let a := inp.a
  let cl := classify L a
  let (needB, taintedEqual) := tainted L a cl
  let (approxElems, cands) := (inp.b.map (approx L a cl)).getD (0, [])
  let approxBad := (inp.mcs.map fun mcs => if mcs.isEmpty then [] else judge L a cl cands mcs).getD []
  let misaligned := (!cl.exact.isEmpty || !approxBad.isEmpty) && a.facts.findings.any RunFinding.elemAligned
  let bl := if misaligned then blocked L a cl else []
  let rs := if misaligned then rounds a.facts else []
  let models := if misaligned && bl.isEmpty then inp.models.map (modelStats L a cl approxBad rs) else []
  let mis := misaligned && misConfirmed (!bl.isEmpty) (models.map ModelStats.model)
  let cs := caps L.code L.fixups a.facts mis
  let exactCapsFor (i : Nat) (es : List (Nat × Nat × Bool)) : List String :=
    let fks := mixedFloatKinds L cl.kinds i
    if !fks.isEmpty && (a.views i).any (fun v => es.any fun (e0, e1, _) =>
        e1 == e0 + 1 && hasUnalignedMixedNan v (gpu0 L i) fks e0) then
      cs ++ ["mixed-dtype device char* binding: unaligned NaN-payload ambiguity"]
    else cs
  let fs := cl.exact.map (fun (i, es) => found L a (exactCapsFor i es) mis i false (cl.kinds.lookup i) es []) ++
    approxBad.map fun (i, bad) =>
      let k := cl.kinds.lookup i; let esz := (k.map Fk.size).getD 1
      found L a cs mis i true k (bad.map fun x => (x.e0, x.e0 + esz, true)) bad
  return { cl, caps := cs, needB, taintedEqual, approxElems, cands, approxBad, misaligned,
           blocked := bl, rounds := rs, models, mis, found := fs }

/-! ## Theorems -/

theorem exact_element {v : View} {g det : ByteArray} {esz e0 e1 : Nat} {whole : Bool} {k : Option Fmt}
    (h : (e0, e1, whole) ∈ (exactMismatches v g det esz k).2) : exactDiffers v g det e0 e1 = true := by
  simp only [exactMismatches, List.mem_filter] at h; exact h.2

theorem caps_nil {c : Code} {fixups : Nat} {r : RunFacts} {ig : Bool} (h : caps c fixups r ig = []) :
    c.atomics = some false ∧ fixups = 0 ∧ r.branch = none ∧ r.dst = none ∧ r.nonterminating = false ∧
      c.tensorOps = false := by
  unfold caps guardMsgs at h
  simp only [List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.mem_cons, List.not_mem_nil, or_false] at h
  have h0 := h.1
  have h1 := h.2 _ (.inl rfl)
  have h2 := h.2 _ (.inr (.inl rfl))
  have h3 := h.2 _ (.inr (.inr (.inl rfl)))
  have h4 := h.2 _ (.inr (.inr (.inr (.inl rfl))))
  have h5 := h.2 _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  cases ha : c.atomics <;> cases hb : r.branch <;> cases hd : r.dst <;>
    cases hn : r.nonterminating <;> cases ht : c.tensorOps <;> simp_all
  all_goals cases ‹Bool› <;> simp_all

theorem atomics_cap_blocks {c : Code} {fixups : Nat} {r : RunFacts} {ig : Bool}
    (h : sigCaps (caps c fixups r ig) = []) : c.atomics = some false := by
  unfold caps sigCaps at h
  simp only [List.filter_append, List.append_eq_nil_iff] at h
  have h1 := h.1; revert h1; cases c.atomics with | none => decide | some x => cases x <;> decide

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
    cs = [] ∧ a.full L = true := by unfold found decide at h; grind

theorem filterMixedNan_drops_aligned_nan {v : View} {g : ByteArray} {fks : List Fk}
    {es : List (Nat × Nat × Bool)} {e0 : Nat} {whole : Bool}
    (hnan : isMixedNanByte v g fks e0 = true) :
    (e0, e0 + 1, whole) ∉ filterMixedNan v g fks es := by simp [filterMixedNan, hnan]

theorem mcTolerance_rejects_spurious_inf {o : Tol} {k : Fk} {a g spread : Float} {mcOverflow : Bool}
    (hdiff : a.isInf ≠ g.isInf) (hnoOv : mcOverflow = false)
    (hnonBnd : (((a > 0.0 && g > 0.0) || (a < 0.0 && g < 0.0)) &&
      !spread.isInf && (if a.isInf then g else a).abs + mcTolBase o k a spread >= maxFinite k) = false) :
    (mcTolerance o k a g spread mcOverflow).isSome = true := by
  unfold mcTolerance; cases ha : a.isInf <;> cases hg : g.isInf <;> simp_all

theorem mcTolerance_rejects_inf_sign_mismatch {o : Tol} {k : Fk} {a g spread : Float} {mcOverflow : Bool}
    (ha : a.isInf = true) (hg : g.isInf = true) (hne : (a == g) = false) :
    (mcTolerance o k a g spread mcOverflow).isSome = true := by simp [mcTolerance, ha, hg, hne]

theorem mcJudge_rejects_spurious_inf {o : Tol} {k : Fk} {a : View} {g : ByteArray}
    {mcs : List (Option View)} {cand : List Nat} {e0 : Nat}
    (hmcs : mcs ≠ []) (he0 : e0 ∈ cand)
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
  obtain ⟨tol, hres⟩ := Option.isSome_iff_exists.mp (mcTolerance_rejects_spurious_inf hdiff hnoOv hnonBnd)
  refine ⟨⟨e0, (mcStats k (decode k (le a.data e0 (e0 + k.size))) (decode k (le g e0 (e0 + k.size))) mcs e0).1, tol⟩, ?_, rfl⟩
  simp only [mcJudge, List.isEmpty_eq_false_iff.mpr hmcs, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
  exact ⟨e0, he0, by simp [mcJudgeElem, hAnan, hGnan, hres]⟩

end AIRLean.Verdict.StageD
