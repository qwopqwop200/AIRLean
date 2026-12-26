import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Hazard.HazardConflictDefs
import AIRLean.Hazard.IvsDefs
import AIRLean.Sem.Float

/-!
# The comparisons of an unwritten-read (`hazardcheck` `unwritten_gap`, `unwritten_read`)

Native comparisons over access sets and snapshots (`gapIvs`, `pre`, `sees`, `post`, `answers`)
feeding `HazardRules.unwrittenTier`.
-/

namespace AIRLean.HazardUnwritten
open Lean AIRLean.JsonUtil AIRLean.HazardConflict AIRLean.HazardRules

def mask (n : Nat) (f : Nat → Bool) : ByteArray := Id.run do
  let mut m := ByteArray.emptyWithCapacity n
  for i in [0:n] do m := m.push (if f i then 1 else 0)
  return m

def bit (m : ByteArray) (i : Nat) : Bool := at? (some m) i != 0
def gb (m : ByteArray) (i : Nat) : UInt8 := if h : i < m.size then m[i] else 0

def anyUpTo (n : Nat) (f : Nat → Bool) : Bool := Id.run do
  for i in [0:n] do if f i then return true
  return false

def runs (m : ByteArray) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut start : Option Nat := none
  for i in [0:m.size] do
    if gb m i != 0 then start := start <|> some i
    else if let some lo := start then out := out.push (lo, i); start := none
  if let some lo := start then out := out.push (lo, m.size)
  return out

def ofRuns (n : Nat) (rs : Array (Nat × Nat)) : ByteArray :=
  let ivs := AIRLean.Hazard.Ivs.ofRuns rs
  mask n fun i => AIRLean.Hazard.Ivs.contains ivs i

/-- Bytes in `[lo, hi)` that producer `p` wrote neither plainly nor atomically. -/
def gapIvs (p : Side) (lo hi : Nat) : Option AIRLean.Hazard.Ivs.Ivs :=
  if !p.complete || anyTwo p.w || anyTwo p.x then none else
  let subMask (acc : AIRLean.Hazard.Ivs.Ivs) : Option ByteArray → AIRLean.Hazard.Ivs.Ivs
    | none => acc
    | some m => (runs m).foldl (fun a (s, e) => AIRLean.Hazard.Ivs.subtract a s e) acc
  some (subMask (subMask (AIRLean.Hazard.Ivs.singleton lo hi) p.w) p.x)

structure Pre where
  gap : ByteArray
  qd : ByteArray
  qv : ByteArray
  both : ByteArray
  shift : Int
  qgap : ByteArray

def pre (g0 : ByteArray) (pin qin : ByteArray × ByteArray) (via : Option (Nat × Nat × Nat)) :
    Option Pre := do
  let n := g0.size
  let (pd, pv) := pin
  let (qd, qv, shift, g1) ← match via with
    | none => pure (qin.1, qin.2, (0 : Int), g0)
    | some (s, e, off) =>
      let e := min e (min n (s + (qin.1.size - off)))
      let qd := mask n fun _ => false
      let pick (z : ByteArray) : ByteArray := Id.run do
        let mut m := qd
        for i in [s:e] do m := m.set! i (gb z (off + (i - s)))
        return m
      let g := mask n fun i => s ≤ i && i < e && bit g0 i
      if !(runs g).isEmpty then pure (pick qin.1, pick qin.2, (off : Int) - s, g) else none
  let k := min pd.size qd.size
  let g := mask n fun i => i < qd.size && bit g1 i
  let both := mask n fun i => i < k && at? (some pv) i == 1 && at? (some qv) i == 1
  if anyUpTo k fun i => bit g i && bit both i && gb pd i != gb qd i then none
  let lo := shift.toNat
  let qgap := mask (n + lo) fun i => lo ≤ i && bit g (((i : Int) - shift).toNat) && (i : Int) - shift ≥ 0
  return { gap := g, qd, qv, both, shift, qgap }

def elem (ty : String) : Nat × Option IR.FKind :=
  match ty.trimAscii.toString with
  | "float" => (4, some .float) | "half" => (2, some .half) | "bfloat" => (2, some .bfloat)
  | "int" | "uint" => (4, none) | "short" | "ushort" => (2, none) | "long" | "ulong" => (8, none)
  | _ => (1, none)

def isclose (a b : Float) : Bool :=
  if a.isNaN && b.isNaN then true
  else if a.isFinite && b.isFinite then (a - b).abs ≤ 1e-6 + 1e-3 * b.abs
  else a == b

def sees (p : Side) (lo hi : Nat) (ty : String) (qd qv : ByteArray) : Option Bool := do
  let w ← p.w
  let (fd, fs) ← fin p
  let (es, fk) := elem ty
  let top := min hi (min w.size (min qd.size (min qv.size (min fd.size fs.size))))
  let k := if top ≤ lo then 0 else (top - lo) / es
  if k == 0 then none
  let row (m : ByteArray) (j : Nat) (f : UInt8 → Bool) : Bool :=
    (List.range es).all fun c => f (gb m (lo + j * es + c))
  let val (m : ByteArray) (j : Nat) : UInt64 :=
    (List.range es).foldr (fun c acc => (acc <<< 8) ||| (gb m (lo + j * es + c)).toUInt64) 0
  let sel : Array Nat := Id.run do
    let mut out := #[]
    for j in [0:k] do
      if row w j (· == 1) && row qv j (· == 1) &&
          (row fs j (· == 1) || (fk.isSome && row fs j (fun b => b == 1 || b == 2))) then
        out := out.push j
    return out
  if sel.isEmpty then none
  let ok := sel.all fun j =>
    val fd j == val qd j || (match fk with
      | some f => !row fs j (· == 1) && isclose (Sem.Float.toF64 f (val fd j)) (Sem.Float.toF64 f (val qd j))
      | none => false)
  if !ok then return false
  let j0 := sel[0]!
  if sel.any (fun j => val fd j != val fd j0) then return true else none

def tainted? (u : Json) : Bool := ((u.getArrVal? 3).toOption.bind (·.getBool?.toOption)).getD true

structure Post where
  obs : Unwritten
  why : List String
  bytes : Array (Nat × Nat)
  use : Nat

def post (p q : Side) (lo hi : Nat) (ty : String) (x : Pre) (uses : Array Json)
    (generated saturated : Bool) : Post :=
  let hold := !anyUpTo x.gap.size fun i => bit x.gap i && !bit x.both i
  let seen := sees p lo hi ty x.qd x.qv
  let rwMask : Option ByteArray → Bool
    | some m => anyUpTo (min m.size x.qgap.size) fun i => bit x.qgap i && gb m i > 0
    | none => false
  let rw := rwMask q.w || rwMask q.x
  let clean := uses.findIdx? (!tainted? ·)
  let why := [
    (!hold, "the snapshots do not hold every unwritten byte as both launches saw it"),
    (seen == some false, "the reader does not see the values the producer wrote (the buffer may hold another array by then)"),
    (seen.isNone, "no distinct value the producer wrote shows that the reader reads its output"),
    (generated, "the reader's run read generated bytes"),
    (saturated, "the reader's run tainted too many bytes"),
    (rw, "the reader itself writes some of these bytes"),
    (clean.isNone, "the use depends on unknown data")
  ].filterMap fun (cond, msg) => if cond then some msg else none
  let read := mask x.qgap.size fun i => bit x.qgap i && (q.r.map (gb · i != 0)).getD true
  let rs := if (runs read).isEmpty then runs x.qgap else runs read
  let back (v : Nat) : Nat := ((v : Int) - x.shift).toNat
  { obs := ⟨hold, seen, generated, saturated, rw, clean.isSome⟩, why,
    bytes := rs.map fun (a, b) => (back a, back b), use := clean.getD 0 }

/-! ## The questions -/

def rangesOf (j : Json) : Except String (Array (Nat × Nat)) := do
  (← j.getArr?).mapM fun r => do pure (← (← r.getArrVal? 0).getNat?, ← (← r.getArrVal? 1).getNat?)

def gapRow (r : Json) : IO Json := do
  let some p ← readSide (← IO.ofExcept (r.getArrVal? 0)) | return .null
  let lo ← IO.ofExcept ((r.getArrVal? 1) >>= (·.getNat?))
  let hi ← IO.ofExcept ((r.getArrVal? 2) >>= (·.getNat?))
  return match gapIvs p lo hi with
    | some ivs => rangesJson (AIRLean.Hazard.Ivs.toRuns ivs)
    | none => .null

def readRow (r : Json) : IO Json := do
  let get {α : Type} [FromJson α] (k : String) : IO α := IO.ofExcept (r.getObjValAs? α k)
  let some p ← readSide (r.getObjValD "p") | throw (IO.userError "no producer side")
  let some q ← readSide (r.getObjValD "q") | throw (IO.userError "no reader side")
  let lo ← get (α := Nat) "lo"; let hi ← get (α := Nat) "hi"
  let g0 := ofRuns hi (← IO.ofExcept (rangesOf (r.getObjValD "gap")))
  let ty := jStr r "ty"
  let via ← match r.getObjValD "via" with
    | .null => pure none
    | v => do
      let a ← IO.ofExcept (fromJson? (α := Array Nat) v)
      if h : a.size = 3 then pure (some (a[0], a[1], a[2]))
      else throw (IO.userError s!"via must have 3 elements, got {a.size}")
  let none' := (ByteArray.empty, ByteArray.empty)
  let some x := pre g0 (p.input.getD none') (q.input.getD none') via | return Json.mkObj [("drop", true)]
  match r.getObjValD "run" with
  | .null => return Json.mkObj [("qgap", rangesJson (runs x.qgap)), ("len", x.qgap.size)]
  | run =>
    let uses ← IO.ofExcept (run.getObjValAs? (Array Json) "uses")
    if uses.isEmpty then return Json.mkObj [("drop", true)]
    let y := post p q lo hi ty x uses (← IO.ofExcept (run.getObjValAs? Bool "generated"))
      (← IO.ofExcept (run.getObjValAs? Bool "saturated"))
    let o := y.obs
    return Json.mkObj [
      ("obs", Json.arr #[o.hold, jOptBool o.sees, o.generated, o.saturated, o.readerWrites, o.clean]),
      ("tier", tierName (unwrittenTier o)), ("why", jStrArr y.why),
      ("bytes", rangesJson y.bytes), ("use", y.use)]

def answers (j : Json) : IO (List (String × Json)) := do
  return (← rowAnswers j "unwritten_gap" gapRow) ++ (← rowAnswers j "unwritten_read" readRow)

end AIRLean.HazardUnwritten
