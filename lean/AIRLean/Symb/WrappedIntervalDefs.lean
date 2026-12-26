/-!
# Runtime Wrapped Interval definitions (`Symb/WrappedIntervalDefs.lean`)

Runtime definitions for `WInt` (clockwise modular arcs over `BitVec w`) and its lattice,
arithmetic, join/meet, disjointness, and limit-crossing operations, decoupled from the
soundness proofs in `AIRLean.Symb.WrappedInterval`.
-/

namespace AIRLean.Symb

/-- Wrapped interval (clockwise modular arc) over `BitVec w`. -/
structure WInt (w : Nat) where
  start : BitVec w
  stop : BitVec w
  isBot : Bool := false
  isTop : Bool := false
  deriving DecidableEq, Repr, BEq

namespace WInt

/-- Top element covering every `x : BitVec w`. -/
def top (w : Nat) : WInt w := ⟨0#w, 0#w, false, true⟩

/-- Bottom (empty) element containing no `x : BitVec w`. -/
def bot (w : Nat) : WInt w := ⟨0#w, 0#w, true, false⟩

/-- Exact singleton wrapped interval `[c, c]`. -/
def const {w : Nat} (c : BitVec w) : WInt w := ⟨c, c, false, false⟩

/-- Non-empty clockwise arc `[a, b]` on `BitVec w`. -/
def mkArc {w : Nat} (a b : BitVec w) : WInt w := ⟨a, b, false, false⟩

/-- Clockwise modular arc containment predicate. -/
def mem {w : Nat} (iv : WInt w) (x : BitVec w) : Prop :=
  if iv.isBot then False
  else if iv.isTop then True
  else (x - iv.start).toNat ≤ (iv.stop - iv.start).toNat

/-- Decidable boolean membership check for `WInt`. -/
def memB {w : Nat} (iv : WInt w) (x : BitVec w) : Bool :=
  if iv.isBot then false
  else if iv.isTop then true
  else decide ((x - iv.start).toNat ≤ (iv.stop - iv.start).toNat)

/-- Span `(stop - start).toNat` of a non-bot, non-top arc (`0` for singleton, `2^w - 1` for full). -/
def span {w : Nat} (iv : WInt w) : Nat :=
  (iv.stop - iv.start).toNat

/-- Exact cardinality (number of elements) of a wrapped interval. -/
def card {w : Nat} (iv : WInt w) : Nat :=
  if iv.isBot then 0
  else if iv.isTop then 2 ^ w
  else iv.span + 1

/-- Exact arc-containment condition: if `(inner.start - outer.start).toNat + inner.span ≤ outer.span`,
    then every element of `inner` belongs to `outer`. -/
def arcCoversB {w : Nat} (outer inner : WInt w) : Bool :=
  decide ((inner.start - outer.start).toNat + (inner.stop - inner.start).toNat ≤
          (outer.stop - outer.start).toNat)

/-- Sound wrapped-interval addition (`[a1, a2] + [b1, b2] = [a1 + b1, a2 + b2]` when spans do not
    overflow the circle, otherwise `top`). -/
def add {w : Nat} (a b : WInt w) : WInt w :=
  if a.isBot || b.isBot then bot w
  else if a.isTop || b.isTop then top w
  else
    let la := (a.stop - a.start).toNat
    let lb := (b.stop - b.start).toNat
    if la + lb + 1 < 2 ^ w then
      mkArc (a.start + b.start) (a.stop + b.stop)
    else
      top w

/-- Sound wrapped-interval unary negation (`-[a1, a2] = [-a2, -a1]`). -/
def neg {w : Nat} (a : WInt w) : WInt w :=
  if a.isBot then bot w
  else if a.isTop then top w
  else mkArc (-a.stop) (-a.start)

/-- Sound wrapped-interval subtraction (`a - b = a + (-b)`). -/
def sub {w : Nat} (a b : WInt w) : WInt w :=
  a.add b.neg

/-- Candidate selector for `WInt.join`: picks `cand` if it covers both `a` and `b` with strictly
    shorter span than `best` (or when `best` is `top`). -/
def pickShorter {w : Nat} (a b : WInt w) (cand best : WInt w) : WInt w :=
  if arcCoversB cand a && arcCoversB cand b then
    if best.isTop || cand.span < best.span then cand else best
  else
    best

/-- Sound wrapped-interval join: selects the minimum-span clockwise arc among
    `{a, b, [a.start, b.stop], [b.start, a.stop]}` covering both `a` and `b`,
    falling back to `top w` if no proper arc covers both. -/
def join {w : Nat} (a b : WInt w) : WInt w :=
  if a.isBot then b
  else if b.isBot then a
  else if a.isTop || b.isTop then top w
  else
    let c1 := a
    let c2 := b
    let c3 := mkArc a.start b.stop
    let c4 := mkArc b.start a.stop
    let r1 := pickShorter a b c1 (top w)
    let r2 := pickShorter a b c2 r1
    let r3 := pickShorter a b c3 r2
    let r4 := pickShorter a b c4 r3
    if !r4.isTop && r4.span + 1 == 2 ^ w then top w else r4

/-- Decidable disjointness test for wrapped intervals.
    Two non-empty, non-top arcs are disjoint iff neither contains the other's start point. -/
def disjointB {w : Nat} (a b : WInt w) : Bool :=
  if a.isBot || b.isBot then true
  else if a.isTop || b.isTop then false
  else !(a.memB b.start) && !(b.memB a.start)

/-- Exact intersection of two wrapped intervals, returning 0, 1, or 2 disjoint clockwise arcs
    whose union equals `a ∩ b`. -/
def exactMeet {w : Nat} (a b : WInt w) : List (WInt w) :=
  if a.isBot || b.isBot then []
  else if a.isTop then [b]
  else if b.isTop then [a]
  else if arcCoversB b a then [a]
  else if arcCoversB a b then [b]
  else
    let bInA := a.memB b.start
    let aInB := b.memB a.start
    if bInA && aInB then
      [mkArc a.start b.stop, mkArc b.start a.stop]
    else if aInB then
      [mkArc a.start b.stop]
    else if bInA then
      [mkArc b.start a.stop]
    else
      []

/-- Sound single-interval meet over-approximating `a ∩ b` (exact in all cases except 2-arc
    overlap, where it picks the smaller of `a` and `b`). -/
def meet {w : Nat} (a b : WInt w) : WInt w :=
  match a.exactMeet b with
  | [] => bot w
  | [iv] => iv
  | _ => if a.span ≤ b.span then a else b

/-- Returns `true` iff `iv` crosses the unsigned wrap boundary `2^w - 1 -> 0` (or is `top`).
    When `false` and `!iv.isBot`, `iv` is a contiguous unsigned interval `[start.toNat, stop.toNat]`. -/
def crossUnsignedLimitB {w : Nat} (iv : WInt w) : Bool :=
  if iv.isBot then false
  else if iv.isTop then true
  else decide (iv.stop.toNat < iv.start.toNat)

/-- Returns `true` iff `iv` crosses the signed wrap boundary `2^(w-1) - 1 -> -2^(w-1)` (or is `top`).
    When `false` and `!iv.isBot`, `iv` is a contiguous signed interval `[start.toInt, stop.toInt]`. -/
def crossSignedLimitB {w : Nat} (iv : WInt w) : Bool :=
  if iv.isBot then false
  else if iv.isTop then true
  else decide (iv.stop.toInt < iv.start.toInt)

end WInt

end AIRLean.Symb
