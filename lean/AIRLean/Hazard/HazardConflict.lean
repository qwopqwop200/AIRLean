import Lean.Data.Json
import AIRLean.Hazard.HazardRules

/-!
# The conflict between two access sets (`hazardcheck` `conflict`)

`hazard_ref.decide` (formerly `access.decide`): the conflict on one MTLBuffer between an earlier operation `a`
and a later one `b`, from their access sets (the Lean finder's, `Finder.Hz`, or a blit's ranges):
the read, write and atomic masks (0 not accessed, 1 exact, 2 at an address or on a path that
depends on unknown data), whether each run covered every threadgroup, the final bytes each wrote
(state 1 exact) and the bytes each saw before it ran (valid 1). The native pipeline
(`AIRLean.Native.Pipeline` / `Cmd.HazardCheck`) provides the access files; every comparison is here.

* No finding: both bindings read-only in the AIR, the buffer not accessed, or disjoint bytes in
  complete access sets with no access that depends on unknown data.
* SUSPECT: an access set unknown, an overlap only through such accesses, disjoint bytes in sets
  that are not all known, same-value writes, or values not known exactly.
* A DEFINITE candidate: some byte (`HazardRules.Byte` at its offset, `byteAt`) is an exact
  conflict with a write whose values in the two orders are known and differ (`Byte.backs`); its
  first byte in each direction is the witness the `race` question decides the tier from
  (`raceTier`, which checks `backs` again). `conflict_definite`: every witness is the byte at
  its offset and backs its direction.
-/

namespace AIRLean.HazardConflict
open Lean AIRLean.HazardRules

/-- One operation's access set of the buffer (`access.Access` for one buffer id): the masks it
has (`none`: the key is absent), the final bytes (data, state) and the bytes before it (data,
valid). -/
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

/-- Byte `i` of a mask or byte file; 0 past its end or without one (`access._vec`). -/
def at? : Option ByteArray → Nat → Nat
  | some b, i => if h : i < b.size then b[i].toNat else 0
  | none, _ => 0

/-- Byte `i` of a state/valid array paired with its data array `d`; 0 past either end so a
short data array never fabricates data byte `0`. -/
@[inline] def gbs (d s : ByteArray) (i : Nat) : Nat :=
  if i < d.size then if h : i < s.size then s[i].toNat else 0 else 0

/-- `gbs` lifted to an optional `(data, state)` pair. -/
def pairS? : Option (ByteArray × ByteArray) → Nat → Nat
  | some (d, s), i => gbs d s i
  | none, _ => 0

/-- The final bytes, only of a run that covered every threadgroup (`hazard_ref._final`): a
threadgroup it skipped may overwrite what the others wrote. -/
def fin (s : Side) : Option (ByteArray × ByteArray) := if s.complete then s.final else none

/-- Byte `i` of the buffer as the two access sets show it. -/
def byteAt (a b : Side) (i : Nat) : Byte :=
  let fa := fin a
  let fb := fin b
  ⟨at? a.r i, at? a.w i, at? a.x i, at? b.r i, at? b.w i, at? b.x i, fa.isSome, fb.isSome,
    at? (fa.map (·.1)) i, pairS? fa i, at? (fb.map (·.1)) i, pairS? fb i,
    at? (a.input.map (·.1)) i, pairS? a.input i, at? (b.input.map (·.1)) i,
    pairS? b.input i⟩

/-- The kinds of exact conflict at a byte, one bit per pair of `decide` in its order. -/
def kindBits (x : Byte) : Nat :=
  (if x.aw == 1 && x.br == 1 then 1 else 0) ||| (if x.aw == 1 && x.bw == 1 then 2 else 0) |||
    (if x.aw == 1 && x.bx == 1 then 4 else 0) ||| (if x.ar == 1 && x.bw == 1 then 8 else 0) |||
    (if x.ax == 1 && x.bw == 1 then 16 else 0) ||| (if x.ax == 1 && x.br == 1 then 32 else 0) |||
    (if x.ar == 1 && x.bx == 1 then 64 else 0)

def kindNames : List String :=
  ["write/read", "write/write", "write/atomic", "read/write", "atomic/write", "atomic/read",
    "read/atomic"]

/-- A conflict of any accesses, exact or not, at a byte. -/
def anyc (x : Byte) : Bool :=
  (x.aw > 0 && (x.br > 0 || x.bw > 0 || x.bx > 0)) || (x.ar > 0 && (x.bw > 0 || x.bx > 0)) ||
    (x.ax > 0 && (x.bw > 0 || x.br > 0))

/-- A byte whose values in the two orders differ (with `hit` and `known`, `backs`). -/
def differs (x : Byte) : Bool := x.writes && x.seen x.dir true != x.seen x.dir false

def dirIdx : Dir → Nat
  | .raw => 0 | .war => 1 | .waw => 2

/-- What one pass over the bytes gathers: the kinds of exact conflict, any conflict, the runs of
exact conflicts, whether every exact conflict's values are known and the same, and the first
byte of each direction known to differ. -/
structure Scan where
  kinds : Nat := 0
  anyc : Bool := false
  ranges : Array (Nat × Nat) := #[]
  start : Option Nat := none
  known : Bool := true
  same : Bool := true
  first : Array (Option Nat) := #[none, none, none]

/-- The arrays `byteAt` reads, looked up once (empty where there is none) for `scan`'s loop. -/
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

@[inline] def gb (x : ByteArray) (i : Nat) : Nat := if h : i < x.size then x[i].toNat else 0

/-- `byteAt a b i` read from `view a b` (`byteV_eq`). -/
@[inline] def byteV (v : View) (i : Nat) : Byte :=
  ⟨gb v.ar i, gb v.aw i, gb v.ax i, gb v.br i, gb v.bw i, gb v.bx i, v.fa, v.fb,
    gb v.fad i, gbs v.fad v.fas i, gb v.fbd i, gbs v.fbd v.fbs i,
    gb v.aid i, gbs v.aid v.aiv i, gb v.bid i, gbs v.bid v.biv i⟩

theorem gb_getD (o : Option ByteArray) (i : Nat) : gb (o.getD .empty) i = at? o i := by
  cases o with
  | none =>
    unfold gb
    split
    · rename_i h; exact absurd h (Nat.not_lt_zero _)
    · rfl
  | some b => rfl

theorem gbs_getD (o : Option (ByteArray × ByteArray)) (i : Nat) :
    gbs ((o.map (·.1)).getD .empty) ((o.map (·.2)).getD .empty) i = pairS? o i := by
  cases o with
  | none =>
    unfold gbs pairS?
    split
    · rename_i h; exact absurd h (Nat.not_lt_zero _)
    · rfl
  | some p => rfl

theorem byteV_eq (a b : Side) (i : Nat) : byteV (view a b) i = byteAt a b i := by
  simp only [byteV, view, byteAt, gb_getD, gbs_getD]

/-- One byte of `scan`, from byte `i` of `view a b`. -/
@[inline] def step (v : View) (s : Scan) (i : Nat) : Scan :=
  -- a byte only one side touches is neither an exact nor any conflict (`kindBits`, `anyc`)
  if (gb v.ar i == 0 && gb v.aw i == 0 && gb v.ax i == 0) ||
      (gb v.br i == 0 && gb v.bw i == 0 && gb v.bx i == 0) then
    match s.start with
    | some lo => { s with ranges := s.ranges.push (lo, i), start := none }
    | none => s
  else
    let x := byteV v i
    let s := if !s.anyc && anyc x then { s with anyc := true } else s
    if x.hit then
      let k := kindBits x
      let d := differs x
      let s := if s.kinds ||| k != s.kinds then { s with kinds := s.kinds ||| k } else s
      let s := if s.start.isNone then { s with start := some i } else s
      let s := if s.known && !x.known then { s with known := false } else s
      let s := if s.same && d then { s with same := false } else s
      if x.known && d then
        let j := dirIdx x.dir
        if s.first[j]!.isNone then { s with first := s.first.set! j (some i) } else s
      else s
    else match s.start with
      | some lo => { s with ranges := s.ranges.push (lo, i), start := none }
      | none => s

/-! ## The scan by mask classes

`scanSpec` builds a `Byte` per byte; `scan` computes the same (`scan_eq`) from a table of the 729
combinations of the six access masks (`Cls`, `table`): what `step` reads from them is looked up
once per byte, and only the final values and the bytes before are read per byte. A mask byte
above 2 (not a state) takes `step` itself. -/

/-- What `step` reads from a byte's six masks. -/
structure Cls where
  touch : Bool       -- both sides access the byte
  hit : Bool
  kinds : Nat
  anc : Bool
  dir : Dir
  wr : Bool
  kbase : Bool       -- no write at an unknown address
  nfa : Bool         -- `a` writes: its final value must be exact
  nfb : Bool
  nai : Bool         -- only `a` writes: the byte before it must be known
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

@[inline] def closeAt (s : Scan) (i : Nat) : Scan :=
  match s.start with
  | some lo => { s with ranges := s.ranges.push (lo, i), start := none }
  | none => s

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
      let d := e.wr && t != f
      let s := if s.kinds ||| e.kinds != s.kinds then { s with kinds := s.kinds ||| e.kinds } else s
      let s := if s.start.isNone then { s with start := some i } else s
      let s := if s.known && !kn then { s with known := false } else s
      let s := if s.same && d then { s with same := false } else s
      if kn && d then
        let j := dirIdx e.dir
        if s.first[j]!.isNone then { s with first := s.first.set! j (some i) } else s
      else s
    else closeAt s i

@[inline] def stepT (v : View) (s : Scan) (i : Nat) : Scan :=
  let ar := gb v.ar i
  let aw := gb v.aw i
  let ax := gb v.ax i
  let br := gb v.br i
  let bw := gb v.bw i
  let bx := gb v.bx i
  if (ar == 0 && aw == 0 && ax == 0) || (br == 0 && bw == 0 && bx == 0) then closeAt s i
  else if ar < 3 && aw < 3 && ax < 3 && br < 3 && bw < 3 && bx < 3 then
    if h : code ar aw ax br bw bx < table.size then stepC v table[code ar aw ax br bw bx] s i
    else step v s i
  else step v s i

theorem table_size : table.size = 729 := Array.size_ofFn

theorem table_get {ar aw ax br bw bx : Nat} (h1 : ar < 3) (h2 : aw < 3) (h3 : ax < 3) (h4 : br < 3)
    (h5 : bw < 3) (h6 : bx < 3) (h : code ar aw ax br bw bx < table.size) :
    table[code ar aw ax br bw bx] = clsOf ar aw ax br bw bx := by
  simp only [table, Array.getElem_ofFn]
  congr 1 <;> unfold code <;> omega

theorem seenV_fst (v : View) (d : Dir) (i : Nat) : (seenV v d i).1 = (byteV v i).seen d true := by
  cases d <;> rfl

theorem seenV_snd (v : View) (d : Dir) (i : Nat) : (seenV v d i).2 = (byteV v i).seen d false := by
  cases d <;> rfl

theorem stepC_eq (v : View) (s : Scan) (i : Nat)
    (ht : ((gb v.ar i == 0 && gb v.aw i == 0 && gb v.ax i == 0) ||
      (gb v.br i == 0 && gb v.bw i == 0 && gb v.bx i == 0)) = false) :
    stepC v (clsOf (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) s i =
      step v s i := by
  have hk : (gb v.aw i != 2 && gb v.bw i != 2 && (!(gb v.aw i != 0) || (v.fa && gbs v.fad v.fas i == 1)) &&
      (!(gb v.bw i != 0) || (v.fb && gbs v.fbd v.fbs i == 1)) && (!(gb v.aw i != 0 && gb v.bw i == 0) ||
        gbs v.aid v.aiv i == 1) && (!(gb v.bw i != 0 && gb v.aw i == 0) || gbs v.bid v.biv i == 1)) =
      (byteV v i).known := by
    simp only [Byte.known, byteV, bne, Bool.not_not]
  have hd : ((byteV v i).writes && (seenV v (byteV v i).dir i).1 != (seenV v (byteV v i).dir i).2) =
      differs (byteV v i) := by
    rw [seenV_fst, seenV_snd]; rfl
  have hh : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).hit =
      (byteV v i).hit := rfl
  have hb : kindBits (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) =
      kindBits (byteV v i) := rfl
  have ha : anyc (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) =
      anyc (byteV v i) := rfl
  have hr : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).dir =
      (byteV v i).dir := rfl
  have hw : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).writes =
      (byteV v i).writes := rfl
  simp only [stepC, step, clsOf, ht, Bool.not_false, closeAt, hh, hb, ha, hr, hw, hk, hd]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem stepT_eq (v : View) (s : Scan) (i : Nat) : stepT v s i = step v s i := by
  unfold stepT
  dsimp only
  split
  · rename_i h
    simp only [step, h, ↓reduceIte, closeAt]
  · rename_i h0
    split
    · rename_i hlt
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hlt
        rw [table_get h1 h2 h3 h4 h5 h6 hc]
        exact stepC_eq v s i (by simpa using h0)
      · rfl
    · rfl

/-- `scan` by the per-byte `step`, the definition the verdict is stated on. -/
def scanSpec (a b : Side) (n : Nat) : Scan := Id.run do
  let v := view a b
  let mut s : Scan := {}
  for i in [0:n] do
    s := step v s i
  if let some lo := s.start then
    s := { s with ranges := s.ranges.push (lo, n), start := none }
  return s

def scan (a b : Side) (n : Nat) : Scan := Id.run do
  let v := view a b
  let mut s : Scan := {}
  for i in [0:n] do
    s := stepT v s i
  if let some lo := s.start then
    s := { s with ranges := s.ranges.push (lo, n), start := none }
  return s

theorem scan_eq (a b : Side) (n : Nat) : scan a b n = scanSpec a b n := by
  simp only [scan, scanSpec, stepT_eq]

/-- The conflict's verdict (`access.Verdict`): `tier` none (no finding), SUSPECT or DEFINITE
(a candidate the `race` question decides), the kinds (`what`), the runs of bytes in exact
conflict, why it is not DEFINITE, and the witness bytes (direction, offset). -/
structure Verdict where
  tier : Tier
  what : String := ""
  bytes : Array (Nat × Nat) := #[]
  reason : String := ""
  wit : List (Dir × Nat) := []

def anyTwo : Option ByteArray → Bool
  | some b => b.foldl (fun t v => t || v == 2) false
  | none => false

/-- An access of the side depends on unknown data (`hazard_ref._tainted`). -/
def tainted (s : Side) : Bool := anyTwo s.r || anyTwo s.w || anyTwo s.x

def len? (m : Option ByteArray) : Nat := (m.map (·.size)).getD 0

/-- The side, unless its access set is unknown (`hazard_ref._unknown`: no run, or a run that did
not cover every threadgroup and saw no access of the buffer). -/
def known? (s : Option Side) : Option Side :=
  s.bind fun x => if !x.complete && len? x.r == 0 && len? x.w == 0 && len? x.x == 0 then none else some x

/-- The bytes the masks cover. -/
def width (a b : Side) : Nat := [a.r, a.w, a.x, b.r, b.w, b.x].foldl (fun m x => max m (len? x)) 0

/-- The verdict when an access set is unknown. -/
def unknownV (a b : Option Side) : Verdict :=
  let err (s : Option Side) : String := (s.map (·.error)).getD ""
  let why := if !(err a).isEmpty then err a else if !(err b).isEmpty then err b
    else "kernel not analysed"
  { tier := .suspect, what := "buffer", reason := s!"access sets unknown ({why})" }

/-- The verdict when no byte is in exact conflict. -/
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

/-- The first byte of each direction known to differ, each checked to back its direction. -/
def witnesses (a b : Side) (s : Scan) : List (Dir × Nat) :=
  ([Dir.raw, .war, .waw].filterMap fun d => (s.first[dirIdx d]!).map (d, ·)).filter
    fun (d, i) => (byteAt a b i).backs == some d

/-- The verdict of an exact conflict. -/
def exactV (a b : Side) (s : Scan) : Verdict :=
  let what := "/".intercalate ((kindNames.zipIdx.filterMap fun (k, i) =>
    if s.kinds &&& (1 <<< i) != 0 then some k else none).mergeSort (fun x y => decide (x ≤ y)))
  let wit := witnesses a b s
  if !wit.isEmpty then { tier := .definite, what, bytes := s.ranges, wit }
  else if s.known && s.same then
    { tier := .suspect, what, bytes := s.ranges,
      reason := "benign: every conflicting write stores the value the other side sees anyway" }
  else { tier := .suspect, what, bytes := s.ranges, reason := "written or previous values not known exactly" }

/-- `hazard_ref.decide`: `.inl n` when the verdict needs the bytes each side saw before it ran (the
first `n`) and `inputs` says they were not sent; `.inr` the verdict. -/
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

theorem disjointV_tier (a b : Side) (s : Scan) : (disjointV a b s).tier ≠ .definite := by
  unfold disjointV; split
  · simp
  · split <;> simp

theorem witnesses_backs (a b : Side) (s : Scan) :
    ∀ p ∈ witnesses a b s, (byteAt a b p.2).backs = some p.1 := by
  intro p hp
  unfold witnesses at hp
  simpa using (List.mem_filter.mp hp).2

theorem exactV_definite (a b : Side) (s : Scan) (hd : (exactV a b s).tier = .definite) :
    (exactV a b s).wit ≠ [] ∧ ∀ p ∈ (exactV a b s).wit, (byteAt a b p.2).backs = some p.1 := by
  unfold exactV at *
  dsimp only at hd ⊢
  by_cases hw : witnesses a b s = []
  · exfalso
    simp only [hw, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
    split at hd <;> cases hd
  · have : (!(witnesses a b s).isEmpty) = true := by simpa [List.isEmpty_iff] using hw
    simp only [this, ↓reduceIte]
    exact ⟨hw, witnesses_backs a b s⟩

/-- **A DEFINITE candidate's witnesses.** Every witness of a DEFINITE conflict is the byte the
two access sets show at its offset, and it backs its direction (an exact conflict with a write
whose values in the two orders are known and differ); there is at least one. -/
theorem conflict_definite {a? b? : Option Side} {k : Bool} {v : Verdict}
    (h : conflict a? b? k = .inr v) (hd : v.tier = .definite) :
    v.wit ≠ [] ∧ ∃ a b, known? a? = some a ∧ known? b? = some b ∧
      ∀ p ∈ v.wit, (byteAt a b p.2).backs = some p.1 := by
  unfold conflict at h
  split at h
  · rename_i a b ha hb
    simp only [] at h
    split at h
    · cases h; cases hd
    split at h
    · cases h; cases hd
    split at h
    · cases h; exact absurd hd (disjointV_tier a b _)
    split at h
    · cases h
    · cases h
      exact ⟨(exactV_definite a b _ hd).1, a, b, ha, hb, (exactV_definite a b _ hd).2⟩
  · cases h; simp [unknownV] at hd

/-! ## The `conflict` question -/

/-- A side as `hazardcheck` reads it: `null` (no access set), or `{"dir", "complete", "error",
"tgs": [run, total], "may_write": b | null, "masks": [r, w, x], "final": b, "input": b}`, the
masks and bytes in the files `r.bin`, `w.bin`, `x.bin`, `d.bin` and `s.bin` (final data and
state), `i.bin` and `v.bin` (the bytes before it, data and valid) of `dir`. -/
def readSide (j : Json) : IO (Option Side) := do
  if j.isNull then return none
  let get {α : Type} [FromJson α] (k : String) : IO α := IO.ofExcept (j.getObjValAs? α k)
  let dir : System.FilePath := ← get (α := String) "dir"
  let file (f : String) : IO ByteArray := IO.FS.readBinFile (dir / f)
  let opt (b : Bool) (f : String) : IO (Option ByteArray) := if b then some <$> file f else pure none
  let pair (b : Bool) (f g : String) : IO (Option (ByteArray × ByteArray)) :=
    if b then do
      let d ← file f
      let s ← file g
      if d.size != s.size then
        throw (IO.userError s!"{f} ({d.size} bytes) and {g} ({s.size} bytes) have different sizes")
      pure (some (d, s))
    else pure none
  let masks ← get (α := Array Bool) "masks"
  let tgs ← get (α := Array Nat) "tgs"
  if h_tgs : 2 ≤ tgs.size then
    if h_masks : 3 ≤ masks.size then
      let mw := match j.getObjValD "may_write" with
        | .bool v => some v
        | _ => none
      return some { complete := ← get "complete", error := ← get "error",
                    tgs := (tgs[0]'(by omega), tgs[1]'(by omega)),
                    mayWrite := mw, r := ← opt (masks[0]'(by omega)) "r.bin",
                    w := ← opt (masks[1]'(by omega)) "w.bin",
                    x := ← opt (masks[2]'(by omega)) "x.bin",
                    final := ← pair (← get "final") "d.bin" "s.bin",
                    input := ← pair (← get "input") "i.bin" "v.bin" }
    else
      throw (IO.userError s!"masks must have at least 3 elements, got {masks.size}")
  else
    throw (IO.userError s!"tgs must have at least 2 elements, got {tgs.size}")

def tierName : Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

def dirName : Dir → String
  | .raw => "RAW" | .war => "WAR" | .waw => "WAW"

/-- A witness byte as the `race` question reads it (`HazardRules.Byte`'s 16 fields, then the
offset). -/
def byteJson (x : Byte) (i : Nat) : Json :=
  Json.arr #[x.ar, x.aw, x.ax, x.br, x.bw, x.bx, x.ac, x.bc, x.faD, x.faS, x.fbD, x.fbS, x.aiD, x.aiV,
    x.biD, x.biV, i]

/-- The answer to a `conflict` row `[a, b, inputs sent]`. -/
def answerRow (r : Json) : IO Json := do
  let elem (i : Nat) : IO Json := IO.ofExcept (r.getArrVal? i)
  let a ← readSide (← elem 0)
  let b ← readSide (← elem 1)
  let inputs ← IO.ofExcept ((← elem 2).getBool?)
  match conflict a b inputs with
  | .inl n => return Json.mkObj [("need", n)]
  | .inr v =>
    let wit : List Json := match known? a, known? b with
      | some sa, some sb => v.wit.map fun (p : Dir × Nat) => byteJson (byteAt sa sb p.2) p.2
      | _, _ => []
    return Json.mkObj [("tier", tierName v.tier), ("what", v.what),
      ("bytes", Json.arr (v.bytes.map fun (lo, hi) => Json.arr #[toJson lo, toJson hi])), ("reason", v.reason),
      ("directions", Json.arr (v.wit.map (Json.str ∘ dirName ∘ (·.1))).toArray),
      ("witness", Json.arr wit.toArray)]

/-- A host trap's observations of an operation's access set (`host._finding`, the fields of
`HazardRules.Trap` it reads from the access set) at byte `off`: the GPU's write there (0 none,
1 exact, 2 depends on unknown data; atomics count as writes), the conflicting access (a CPU
write conflicts with any GPU access, a read with a GPU write), whether the access set is
complete and exact, and the final value of a run of every threadgroup (data, state 1 exact).
`none`: the access set is unknown. -/
def hostObs (s : Side) (off : Nat) (write : Bool) : Option Json := do
  let s ← known? (some s)
  let r := at? s.r off
  let w := max (at? s.w off) (at? s.x off)
  let (c, fd) := match fin s with
    | some (d, st) => if gbs d st off == 1 then (true, at? (some d) off) else (false, 0)
    | none => (false, 0)
  let hit : Nat := if write then max r w else w
  return Json.mkObj [("hit", hit), ("w", w), ("exact_set", s.complete && !tainted s),
    ("complete", c), ("fin", fd), ("fin_s", (if c then 1 else 0 : Nat))]

/-- The answer to a `host_obs` row `[side, off, write]` (null: the access set is unknown). -/
def hostRow (r : Json) : IO Json := do
  let elem (i : Nat) : IO Json := IO.ofExcept (r.getArrVal? i)
  let some s ← readSide (← elem 0) | return .null
  return (hostObs s (← IO.ofExcept ((← elem 1).getNat?)) (← IO.ofExcept ((← elem 2).getBool?))).getD .null

/-- The answers to the `conflict` and `host_obs` rows of request `j` (`"!why"` for a row whose
files cannot be read). -/
def answers (j : Json) : IO (List (String × Json)) := do
  let each (k : String) (f : Json → IO Json) : IO (List (String × Json)) := do
    match j.getObjValD k with
    | .arr rs => return [(k, Json.arr (← rs.mapM fun r => do
        try f r catch e => pure (Json.str s!"!{e}")))]
    | _ => return []
  return (← each "conflict" answerRow) ++ (← each "host_obs" hostRow)

end AIRLean.HazardConflict
