import AIRLean.Rec.Codec
import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat

/-!
# NaN and Inf among a snapshot's elements (`nan._observe`)

The origin rule's observations (`Nan/Origin.lean` `Bind`, `Out`) count the NaN and Inf elements
of a binding's bytes: the snapshot before the launch, or the bytes a later snapshot shows after
it, then only the elements whose bits changed. Python reads the snapshots and sends the bytes;
`count` classifies every element by `Sem.Float.isNaN` and `isInf` of its format, little-endian,
a trailing partial element ignored (numpy's `frombuffer` over whole elements), and names the
first counted element's bits after and before. `countPacked` handles Metal 4.1 OCP packed float
formats (`fp8_e4m3`, `fp8_e5m2`, `fp8_ue8m0`, `fp4_e2m1`). `nancheck`'s `nonfinite` request.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)
open AIRLean.Sem.Float

/-- Metal 4.1 OCP packed float buffer element formats. -/
inductive PFKind where
  | e4m3 | e5m2 | ue8m0 | e2m1
  deriving DecidableEq, Repr

def PFKind.name : PFKind → String
  | .e4m3 => "fp8_e4m3" | .e5m2 => "fp8_e5m2" | .ue8m0 => "fp8_ue8m0" | .e2m1 => "fp4_e2m1"

def PFKind.ofString? : String → Option PFKind
  | "fp8_e4m3" => some .e4m3
  | "fp8_e5m2" => some .e5m2
  | "fp8_ue8m0" => some .ue8m0
  | "fp4_e2m1" => some .e2m1
  | _ => none

/-- NaN predicate for a 1-byte OCP packed float value (`w < 256`). -/
def PFKind.isNaN : PFKind → UInt64 → Bool
  | .e4m3, w => (w &&& 0x7F) == 0x7F
  | .e5m2, w => (w &&& 0x7F) > 0x7C
  | .ue8m0, w => (w &&& 0xFF) == 0xFF
  | .e2m1, _ => false

/-- Inf predicate for a 1-byte OCP packed float value (`w < 256`). -/
def PFKind.isInf : PFKind → UInt64 → Bool
  | .e5m2, w => (w &&& 0x7F) == 0x7C
  | _, _ => false

/-- Element `i` of `b` in a `w`-byte little-endian format. -/
@[inline] def elemAt (b : ByteArray) (w i : Nat) : UInt64 :=
  let o := i * w
  let g (k : Nat) : UInt64 := (b.get! (o + k)).toUInt64 <<< (8 * k).toUInt64
  if w == 2 then g 0 ||| g 1
  else if w == 4 then g 0 ||| g 1 ||| g 2 ||| g 3
  else (List.range w).foldl (fun v k => v ||| g k) 0

/-- (NaN count, Inf count, first counted element's bits, its bits before) among the elements of
`raw` in format `k`; with `before`, only the elements (up to the shorter length) whose bits
differ from it. -/
def count (k : FKind) (raw : ByteArray) (before : Option ByteArray) :
    Nat × Nat × Option UInt64 × Option UInt64 := Id.run do
  let w := k.bits / 8
  let n := raw.size / w
  let n := match before with
    | some o => min n (o.size / w)
    | none => n
  let mut nan := 0
  let mut inf := 0
  let mut first : Option (UInt64 × Option UInt64) := none
  for i in [0:n] do
    let v := elemAt raw w i
    let old := before.map (elemAt · w i)
    let bad := (isNaN k v || isInf k v) && old != some v
    if bad then
      if isNaN k v then nan := nan + 1 else inf := inf + 1
      if first.isNone then first := some (v, old)
  return (nan, inf, first.map (·.1), first.bind (·.2))

/-- (NaN count, Inf count, first counted element's bits, its bits before) for OCP packed float
formats (`fp8_e4m3`, `fp8_e5m2`, `fp8_ue8m0`, `fp4_e2m1`). -/
def countPacked (pk : PFKind) (raw : ByteArray) (before : Option ByteArray) :
    Nat × Nat × Option UInt64 × Option UInt64 := Id.run do
  if pk == .e2m1 then return (0, 0, none, none)
  let n := match before with
    | some o => min raw.size o.size
    | none => raw.size
  let mut nan := 0
  let mut inf := 0
  let mut first : Option (UInt64 × Option UInt64) := none
  for i in [0:n] do
    let v := (raw.get! i).toUInt64
    let old := before.map fun o => (o.get! i).toUInt64
    let isN := pk.isNaN v
    let isI := pk.isInf v
    if (isN || isI) && old != some v then
      if isN then nan := nan + 1 else inf := inf + 1
      if first.isNone then first := some (v, old)
  return (nan, inf, first.map (·.1), first.bind (·.2))

end AIRLean.Nan
