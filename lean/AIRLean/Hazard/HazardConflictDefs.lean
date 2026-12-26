import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Hazard.HazardRules

/-!
# The conflict between two access sets (`hazardcheck` `conflict`) — runtime definitions

Lightweight runtime definitions decoupled from the proofs in `AIRLean.Hazard.HazardConflict`.
-/

namespace AIRLean.HazardConflict
open Lean AIRLean.JsonUtil AIRLean.HazardRules

/-- One operation's access set of a buffer: masks, final `(data, state)`, and input `(data, valid)`. -/
structure Side where
  complete : Bool
  error : String := ""
  tgs : Nat × Nat := (0, 0)
  mayWrite : Option Bool := none
  r : Option ByteArray := none
  w : Option ByteArray := none
  x : Option ByteArray := none
  final : Option (ByteArray × ByteArray) := none
  input : Option (ByteArray × ByteArray) := none

@[inline] def gb (x : ByteArray) (i : Nat) : Nat := if h : i < x.size then x[i].toNat else 0

/-- Byte `i` of an optional mask or byte array; 0 past end or absent. -/
def at? : Option ByteArray → Nat → Nat
  | some b, i => gb b i
  | none, _ => 0

/-- Byte `i` of state/valid array paired with data `d`; 0 past either end. -/
@[inline] def gbs (d s : ByteArray) (i : Nat) : Nat :=
  if i < d.size then gb s i else 0

def pairS? : Option (ByteArray × ByteArray) → Nat → Nat
  | some (d, s), i => gbs d s i
  | none, _ => 0

/-- Final bytes only of a complete run. -/
def fin (s : Side) : Option (ByteArray × ByteArray) := if s.complete then s.final else none

/-- Arrays `byteAt` reads, unpacked once for `scan`'s loop. -/
structure View where
  ar : ByteArray
  aw : ByteArray
  ax : ByteArray
  br : ByteArray
  bw : ByteArray
  bx : ByteArray
  fa : Bool
  fb : Bool
  fad : ByteArray
  fas : ByteArray
  fbd : ByteArray
  fbs : ByteArray
  aid : ByteArray
  aiv : ByteArray
  bid : ByteArray
  biv : ByteArray

def view (a b : Side) : View :=
  let e := ByteArray.empty
  let fa := fin a
  let fb := fin b
  ⟨a.r.getD e, a.w.getD e, a.x.getD e, b.r.getD e, b.w.getD e, b.x.getD e, fa.isSome, fb.isSome,
    (fa.map (·.1)).getD e, (fa.map (·.2)).getD e, (fb.map (·.1)).getD e, (fb.map (·.2)).getD e,
    (a.input.map (·.1)).getD e, (a.input.map (·.2)).getD e, (b.input.map (·.1)).getD e,
    (b.input.map (·.2)).getD e⟩

/-- Byte `i` read from `view a b`. -/
@[inline] def byteV (v : View) (i : Nat) : Byte :=
  ⟨gb v.ar i, gb v.aw i, gb v.ax i, gb v.br i, gb v.bw i, gb v.bx i, v.fa, v.fb,
    gb v.fad i, gbs v.fad v.fas i, gb v.fbd i, gbs v.fbd v.fbs i,
    gb v.aid i, gbs v.aid v.aiv i, gb v.bid i, gbs v.bid v.biv i⟩

/-- Byte `i` of the buffer as the two access sets show it. -/
def byteAt (a b : Side) (i : Nat) : Byte := byteV (view a b) i

/-- Bitmask of exact conflict kinds at a byte. -/
def kindBits (x : Byte) : Nat :=
  (if x.aw == 1 && x.br == 1 then 1 else 0) ||| (if x.aw == 1 && x.bw == 1 then 2 else 0) |||
    (if x.aw == 1 && x.bx == 1 then 4 else 0) ||| (if x.ar == 1 && x.bw == 1 then 8 else 0) |||
    (if x.ax == 1 && x.bw == 1 then 16 else 0) ||| (if x.ax == 1 && x.br == 1 then 32 else 0) |||
    (if x.ar == 1 && x.bx == 1 then 64 else 0)

def kindNames : List String :=
  ["write/read", "write/write", "write/atomic", "read/write", "atomic/write", "atomic/read", "read/atomic"]

def anyc (x : Byte) : Bool :=
  (x.aw > 0 && (x.br > 0 || x.bw > 0 || x.bx > 0)) || (x.ar > 0 && (x.bw > 0 || x.bx > 0)) ||
    (x.ax > 0 && (x.bw > 0 || x.br > 0))

def differs (x : Byte) : Bool := x.writes && x.seen x.dir true != x.seen x.dir false

def dirIdx : Dir → Nat
  | .raw => 0 | .war => 1 | .waw => 2

structure Scan where
  kinds : Nat := 0
  anyc : Bool := false
  ranges : Array (Nat × Nat) := #[]
  start : Option Nat := none
  known : Bool := true
  same : Bool := true
  first : Array (Option Nat) := #[none, none, none]

@[inline] def closeAt (s : Scan) (i : Nat) : Scan :=
  match s.start with
  | some lo => { s with ranges := s.ranges.push (lo, i), start := none }
  | none => s

@[inline] def stepHit (s : Scan) (i kinds : Nat) (dir : Dir) (kn d : Bool) : Scan :=
  let s := if s.kinds ||| kinds != s.kinds then { s with kinds := s.kinds ||| kinds } else s
  let s := if s.start.isNone then { s with start := some i } else s
  let s := if s.known && !kn then { s with known := false } else s
  let s := if s.same && d then { s with same := false } else s
  if kn && d then
    let j := dirIdx dir
    if s.first[j]!.isNone then { s with first := s.first.set! j (some i) } else s
  else s

/-- One byte of `scan`, from byte `i` of `view a b`. -/
@[inline] def step (v : View) (s : Scan) (i : Nat) : Scan :=
  if (gb v.ar i == 0 && gb v.aw i == 0 && gb v.ax i == 0) ||
      (gb v.br i == 0 && gb v.bw i == 0 && gb v.bx i == 0) then closeAt s i
  else
    let x := byteV v i
    let s := if !s.anyc && anyc x then { s with anyc := true } else s
    if x.hit then stepHit s i (kindBits x) x.dir x.known (differs x) else closeAt s i

/-! ## The scan by mask classes -/

structure Cls where
  touch : Bool
  hit : Bool
  kinds : Nat
  anc : Bool
  dir : Dir
  wr : Bool
  kbase : Bool
  nfa : Bool
  nfb : Bool
  nai : Bool
  nbi : Bool

def maskByte (ar aw ax br bw bx : Nat) : Byte :=
  ⟨ar, aw, ax, br, bw, bx, false, false, 0, 0, 0, 0, 0, 0, 0, 0⟩

def clsOf (ar aw ax br bw bx : Nat) : Cls :=
  let x := maskByte ar aw ax br bw bx
  { touch := !((ar == 0 && aw == 0 && ax == 0) || (br == 0 && bw == 0 && bx == 0)),
    hit := x.hit, kinds := kindBits x, anc := anyc x, dir := x.dir, wr := x.writes,
    kbase := aw != 2 && bw != 2, nfa := aw != 0, nfb := bw != 0,
    nai := aw != 0 && bw == 0, nbi := bw != 0 && aw == 0 }

def code (ar aw ax br bw bx : Nat) : Nat := ar + 3 * aw + 9 * ax + 27 * br + 81 * bw + 243 * bx

def table : Array Cls := Array.ofFn (n := 729) fun c =>
  let c := c.val
  clsOf (c % 3) (c / 3 % 3) (c / 9 % 3) (c / 27 % 3) (c / 81 % 3) (c / 243 % 3)

@[inline] def seenV (v : View) (d : Dir) (i : Nat) : Nat × Nat :=
  match d with
  | .raw => (gb v.fad i, gb v.aid i)
  | .war => (gb v.bid i, gb v.fbd i)
  | .waw => (gb v.fbd i, gb v.fad i)

/-- `step` from the class of the byte's masks. -/
@[inline] def stepC (v : View) (e : Cls) (s : Scan) (i : Nat) : Scan :=
  if !e.touch then closeAt s i
  else
    let s := if !s.anyc && e.anc then { s with anyc := true } else s
    if e.hit then
      let kn := e.kbase && (!e.nfa || (v.fa && gbs v.fad v.fas i == 1)) &&
        (!e.nfb || (v.fb && gbs v.fbd v.fbs i == 1)) &&
        (!e.nai || gbs v.aid v.aiv i == 1) && (!e.nbi || gbs v.bid v.biv i == 1)
      let (t, f) := seenV v e.dir i
      stepHit s i e.kinds e.dir kn (e.wr && t != f)
    else closeAt s i

@[inline] def stepT (v : View) (s : Scan) (i : Nat) : Scan :=
  let ar := gb v.ar i; let aw := gb v.aw i; let ax := gb v.ax i
  let br := gb v.br i; let bw := gb v.bw i; let bx := gb v.bx i
  if (ar == 0 && aw == 0 && ax == 0) || (br == 0 && bw == 0 && bx == 0) then closeAt s i
  else if ar < 3 && aw < 3 && ax < 3 && br < 3 && bw < 3 && bx < 3 then
    if h : code ar aw ax br bw bx < table.size then stepC v table[code ar aw ax br bw bx] s i
    else step v s i
  else step v s i

private def scanWith (f : View → Scan → Nat → Scan) (a b : Side) (n : Nat) : Scan := Id.run do
  let v := view a b
  let mut s : Scan := {}
  for i in [0:n] do s := f v s i
  return closeAt s n

def scanSpec (a b : Side) (n : Nat) : Scan := scanWith (fun v s i => step v s i) a b n
def scan (a b : Side) (n : Nat) : Scan := scanWith (fun v s i => stepT v s i) a b n

structure Verdict where
  tier : Tier
  what : String := ""
  bytes : Array (Nat × Nat) := #[]
  reason : String := ""
  wit : List (Dir × Nat) := []

def anyTwo : Option ByteArray → Bool
  | some b => b.foldl (fun t v => t || v == 2) false
  | none => false

def tainted (s : Side) : Bool := anyTwo s.r || anyTwo s.w || anyTwo s.x
def len? (m : Option ByteArray) : Nat := (m.map (·.size)).getD 0

def known? (s : Option Side) : Option Side :=
  s.bind fun x => if !x.complete && len? x.r == 0 && len? x.w == 0 && len? x.x == 0 then none else some x

def width (a b : Side) : Nat := [a.r, a.w, a.x, b.r, b.w, b.x].foldl (fun m x => max m (len? x)) 0

def unknownV (a b : Option Side) : Verdict :=
  let err (s : Option Side) : String := (s.map (·.error)).getD ""
  let why := if !(err a).isEmpty then err a else if !(err b).isEmpty then err b else "kernel not analysed"
  { tier := .suspect, what := "buffer", reason := s!"access sets unknown ({why})" }

def disjointV (a b : Side) (s : Scan) : Verdict :=
  if s.anyc then
    { tier := .suspect, what := "tainted",
      reason := "overlap only through accesses whose address or path depends on unknown data" }
  else if a.complete && b.complete && !tainted a && !tainted b then
    { tier := .none, reason := "disjoint bytes (complete, exact access sets)" }
  else
    let why := [("first", a), ("second", b)].filterMap fun (side, x) =>
      if !x.complete then
        some (s!"{side}: {x.tgs.1} of {x.tgs.2} threadgroups ran" ++
          (if x.error.isEmpty then "" else s!", {x.error}"))
      else if tainted x then some s!"{side}: some addresses depend on bytes the recording does not hold"
      else none
    { tier := .suspect, what := "buffer",
      reason := "no overlap among the accesses the interpreter saw, but they are not all known (" ++
        "; ".intercalate why ++ ")" }

def witnesses (a b : Side) (s : Scan) : List (Dir × Nat) :=
  ([Dir.raw, .war, .waw].filterMap fun d => (s.first[dirIdx d]!).map (d, ·)).filter
    fun (d, i) => (byteAt a b i).backs == some d

def exactV (a b : Side) (s : Scan) : Verdict :=
  let what := "/".intercalate ((kindNames.zipIdx.filterMap fun (k, i) =>
    if s.kinds &&& (1 <<< i) != 0 then some k else none).mergeSort (fun x y => decide (x ≤ y)))
  let wit := witnesses a b s
  if !wit.isEmpty then { tier := .definite, what, bytes := s.ranges, wit }
  else if s.known && s.same then
    { tier := .suspect, what, bytes := s.ranges,
      reason := "benign: every conflicting write stores the value the other side sees anyway" }
  else { tier := .suspect, what, bytes := s.ranges, reason := "written or previous values not known exactly" }

def conflict (a? b? : Option Side) (inputs : Bool) : Nat ⊕ Verdict :=
  match known? a?, known? b? with
  | some a, some b =>
    if a.mayWrite == some false && b.mayWrite == some false then
      .inr { tier := .none, reason := "read/read (both bindings are read-only in the AIR)" }
    else
      let n := width a b
      if n == 0 && a.complete && b.complete then .inr { tier := .none, reason := "buffer not accessed" } else
      let s := scan a b n
      if s.ranges.isEmpty then .inr (disjointV a b s)
      else if !inputs then .inl n
      else .inr (exactV a b s)
  | _, _ => .inr (unknownV a? b?)

/-! ## The `conflict` question -/

def readSide (j : Json) : IO (Option Side) := do
  if j.isNull then return none
  let get {α : Type} [FromJson α] (k : String) : IO α := IO.ofExcept (j.getObjValAs? α k)
  let dir : System.FilePath := ← get (α := String) "dir"
  let file (f : String) : IO ByteArray := IO.FS.readBinFile (dir / f)
  let opt (b : Bool) (f : String) : IO (Option ByteArray) := if b then some <$> file f else pure none
  let pair (b : Bool) (f g : String) : IO (Option (ByteArray × ByteArray)) := do
    if !b then return none
    let d ← file f; let s ← file g
    if d.size != s.size then throw (IO.userError s!"{f} ({d.size} bytes) and {g} ({s.size} bytes) have different sizes")
    return some (d, s)
  let masks ← get (α := Array Bool) "masks"
  let tgs ← get (α := Array Nat) "tgs"
  if h_tgs : tgs.size < 2 then throw (IO.userError s!"tgs must have at least 2 elements, got {tgs.size}")
  else if h_masks : masks.size < 3 then throw (IO.userError s!"masks must have at least 3 elements, got {masks.size}")
  else return some { complete := ← get "complete", error := ← get "error",
                     tgs := (tgs[0]'(by omega), tgs[1]'(by omega)), mayWrite := jBool? j "may_write",
                     r := ← opt (masks[0]'(by omega)) "r.bin", w := ← opt (masks[1]'(by omega)) "w.bin",
                     x := ← opt (masks[2]'(by omega)) "x.bin",
                     final := ← pair (← get "final") "d.bin" "s.bin",
                     input := ← pair (← get "input") "i.bin" "v.bin" }

def tierName : Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

def dirName : Dir → String
  | .raw => "RAW" | .war => "WAR" | .waw => "WAW"

def rangesJson (rs : Array (Nat × Nat)) : Json :=
  Json.arr (rs.map fun (a, b) => Json.arr #[toJson a, toJson b])

def byteJson (x : Byte) (i : Nat) : Json :=
  Json.arr #[x.ar, x.aw, x.ax, x.br, x.bw, x.bx, x.ac, x.bc, x.faD, x.faS, x.fbD, x.fbS, x.aiD, x.aiV,
    x.biD, x.biV, i]

private def arrElem (r : Json) (i : Nat) : IO Json := IO.ofExcept (r.getArrVal? i)

def answerRow (r : Json) : IO Json := do
  let a ← readSide (← arrElem r 0)
  let b ← readSide (← arrElem r 1)
  let inputs ← IO.ofExcept ((← arrElem r 2).getBool?)
  match conflict a b inputs with
  | .inl n => return Json.mkObj [("need", n)]
  | .inr v =>
    let wit : List Json := match known? a, known? b with
      | some sa, some sb => v.wit.map fun (p : Dir × Nat) => byteJson (byteAt sa sb p.2) p.2
      | _, _ => []
    return Json.mkObj [("tier", tierName v.tier), ("what", v.what), ("bytes", rangesJson v.bytes),
      ("reason", v.reason), ("directions", jStrArr (v.wit.map (dirName ∘ (·.1)))),
      ("witness", Json.arr wit.toArray)]

def hostObs (s : Side) (off : Nat) (write : Bool) : Option Json := do
  let s ← known? (some s)
  let r := at? s.r off
  let w := max (at? s.w off) (at? s.x off)
  let (c, fd) := match fin s with
    | some (d, st) => if gbs d st off == 1 then (true, gb d off) else (false, 0)
    | none => (false, 0)
  let hit : Nat := if write then max r w else w
  return Json.mkObj [("hit", hit), ("w", w), ("exact_set", s.complete && !tainted s),
    ("complete", c), ("fin", fd), ("fin_s", (if c then 1 else 0 : Nat))]

def hostRow (r : Json) : IO Json := do
  let some s ← readSide (← arrElem r 0) | return .null
  return (hostObs s (← IO.ofExcept ((← arrElem r 1).getNat?)) (← IO.ofExcept ((← arrElem r 2).getBool?))).getD .null

/-- Shared per-key row dispatcher returning `"!why"` on row IO/JSON errors. -/
def rowAnswers (j : Json) (k : String) (f : Json → IO Json) : IO (List (String × Json)) := do
  match j.getObjValD k with
  | .arr rs => return [(k, Json.arr (← rs.mapM fun r => do
      try f r catch e => pure (Json.str s!"!{e}")))]
  | _ => return []

def answers (j : Json) : IO (List (String × Json)) := do
  return (← rowAnswers j "conflict" answerRow) ++ (← rowAnswers j "host_obs" hostRow)

end AIRLean.HazardConflict
