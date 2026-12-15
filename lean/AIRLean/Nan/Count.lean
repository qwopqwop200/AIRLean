import AIRLean.Rec.Codec
import AIRLean.Sem.Float

/-!
# NaN and Inf among a snapshot's elements (`nan._observe`)

The origin rule's observations (`Nan/Origin.lean` `Bind`, `Out`) count the NaN and Inf elements
of a binding's bytes: the snapshot before the launch, or the bytes a later snapshot shows after
it, then only the elements whose bits changed. Python reads the snapshots and sends the bytes;
`count` classifies every element by `Sem.Float.isNaN` and `isInf` of its format, little-endian,
a trailing partial element ignored (numpy's `frombuffer` over whole elements), and names the
first counted element's bits after and before. `nancheck`'s `nonfinite` request.
-/

namespace AIRLean.Nan
open AIRLean.IR (FKind)
open AIRLean.Sem.Float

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

end AIRLean.Nan
