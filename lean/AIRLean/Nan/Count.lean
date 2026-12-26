import AIRLean.Sem.Float

/-!
# NaN and Inf among a snapshot's elements (`nan._observe`)

Counts NaN and Inf elements in snapshot bytes for IEEE float formats (`count`) and Metal 4.1 OCP
packed float formats (`countPacked`), recording the first changed element's bits.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)
open AIRLean.Sem.Float

inductive PFKind where
  | e4m3 | e5m2 | ue8m0 | e2m1
  deriving DecidableEq, Repr

def PFKind.name : PFKind → String
  | .e4m3 => "fp8_e4m3" | .e5m2 => "fp8_e5m2" | .ue8m0 => "fp8_ue8m0" | .e2m1 => "fp4_e2m1"

def PFKind.ofString? : String → Option PFKind
  | "fp8_e4m3" => some .e4m3 | "fp8_e5m2" => some .e5m2
  | "fp8_ue8m0" => some .ue8m0 | "fp4_e2m1" => some .e2m1 | _ => none

def PFKind.isNaN : PFKind → UInt64 → Bool
  | .e4m3, w => (w &&& 0x7F) == 0x7F
  | .e5m2, w => (w &&& 0x7F) > 0x7C
  | .ue8m0, w => (w &&& 0xFF) == 0xFF
  | .e2m1, _ => false

def PFKind.isInf : PFKind → UInt64 → Bool
  | .e5m2, w => (w &&& 0x7F) == 0x7C
  | _, _ => false

@[inline] def elemAt (b : ByteArray) (w i : Nat) : UInt64 :=
  if w == 1 then (b.get! i).toUInt64
  else
    let o := i * w
    let g (k : Nat) : UInt64 := (b.get! (o + k)).toUInt64 <<< (8 * k).toUInt64
    if w == 2 then g 0 ||| g 1
    else if w == 4 then g 0 ||| g 1 ||| g 2 ||| g 3
    else (List.range w).foldl (fun v k => v ||| g k) 0

private def countLoop (w : Nat) (isN isI : UInt64 → Bool) (raw : ByteArray) (before : Option ByteArray) :
    Nat × Nat × Option UInt64 × Option UInt64 := Id.run do
  let n := match before with | some o => min (raw.size / w) (o.size / w) | none => raw.size / w
  let mut nan := 0; let mut inf := 0
  let mut first : Option (UInt64 × Option UInt64) := none
  for i in [0:n] do
    let v := elemAt raw w i
    let old := before.map (elemAt · w i)
    let isN' := isN v
    if (isN' || isI v) && old != some v then
      if isN' then nan := nan + 1 else inf := inf + 1
      if first.isNone then first := some (v, old)
  return (nan, inf, first.map (·.1), first.bind (·.2))

def count (k : FKind) (raw : ByteArray) (before : Option ByteArray) :
    Nat × Nat × Option UInt64 × Option UInt64 :=
  countLoop (k.bits / 8) (isNaN k) (isInf k) raw before

def countPacked (pk : PFKind) (raw : ByteArray) (before : Option ByteArray) :
    Nat × Nat × Option UInt64 × Option UInt64 :=
  if pk == .e2m1 then (0, 0, none, none) else countLoop 1 pk.isNaN pk.isInf raw before

end AIRLean.Nan
