/-!
# Runtime Wrapped Interval definitions (`Symb/WrappedIntervalDefs.lean`)

Clockwise modular arcs `WInt` over `BitVec w` and lattice/arithmetic/join/meet/disjointness
operations, decoupled from the soundness proofs in `AIRLean.Symb.WrappedInterval`.
-/

namespace AIRLean.Symb

structure WInt (w : Nat) where
  start : BitVec w
  stop : BitVec w
  isBot : Bool := false
  isTop : Bool := false
  deriving DecidableEq, Repr, BEq

namespace WInt

def top (w : Nat) : WInt w := ⟨0#w, 0#w, false, true⟩
def bot (w : Nat) : WInt w := ⟨0#w, 0#w, true, false⟩
def const {w : Nat} (c : BitVec w) : WInt w := ⟨c, c, false, false⟩
def mkArc {w : Nat} (a b : BitVec w) : WInt w := ⟨a, b, false, false⟩

def mem {w : Nat} (iv : WInt w) (x : BitVec w) : Prop :=
  if iv.isBot then False else if iv.isTop then True else (x - iv.start).toNat ≤ (iv.stop - iv.start).toNat

def memB {w : Nat} (iv : WInt w) (x : BitVec w) : Bool :=
  if iv.isBot then false else if iv.isTop then true else decide ((x - iv.start).toNat ≤ (iv.stop - iv.start).toNat)

def span {w : Nat} (iv : WInt w) : Nat := (iv.stop - iv.start).toNat

def arcCoversB {w : Nat} (outer inner : WInt w) : Bool :=
  decide ((inner.start - outer.start).toNat + (inner.stop - inner.start).toNat ≤ (outer.stop - outer.start).toNat)

def add {w : Nat} (a b : WInt w) : WInt w :=
  if a.isBot || b.isBot then bot w else if a.isTop || b.isTop then top w
  else if (a.stop - a.start).toNat + (b.stop - b.start).toNat + 1 < 2 ^ w then mkArc (a.start + b.start) (a.stop + b.stop)
  else top w

def neg {w : Nat} (a : WInt w) : WInt w :=
  if a.isBot then bot w else if a.isTop then top w else mkArc (-a.stop) (-a.start)

def sub {w : Nat} (a b : WInt w) : WInt w := a.add b.neg

def pickShorter {w : Nat} (a b cand best : WInt w) : WInt w :=
  if arcCoversB cand a && arcCoversB cand b then (if best.isTop || cand.span < best.span then cand else best) else best

def join {w : Nat} (a b : WInt w) : WInt w :=
  if a.isBot then b else if b.isBot then a else if a.isTop || b.isTop then top w
  else
    let r := [a, b, mkArc a.start b.stop, mkArc b.start a.stop].foldl (fun best c => pickShorter a b c best) (top w)
    if !r.isTop && r.span + 1 == 2 ^ w then top w else r

def disjointB {w : Nat} (a b : WInt w) : Bool :=
  if a.isBot || b.isBot then true else if a.isTop || b.isTop then false else !(a.memB b.start) && !(b.memB a.start)

def exactMeet {w : Nat} (a b : WInt w) : List (WInt w) :=
  if a.isBot || b.isBot then [] else if a.isTop then [b] else if b.isTop then [a]
  else if arcCoversB b a then [a] else if arcCoversB a b then [b]
  else match a.memB b.start, b.memB a.start with
    | true, true => [mkArc a.start b.stop, mkArc b.start a.stop]
    | false, true => [mkArc a.start b.stop]
    | true, false => [mkArc b.start a.stop]
    | false, false => []

def meet {w : Nat} (a b : WInt w) : WInt w := match a.exactMeet b with
  | [] => bot w | [iv] => iv | _ => if a.span ≤ b.span then a else b

def crossUnsignedLimitB {w : Nat} (iv : WInt w) : Bool :=
  if iv.isBot then false else if iv.isTop then true else decide (iv.stop.toNat < iv.start.toNat)

def crossSignedLimitB {w : Nat} (iv : WInt w) : Bool :=
  if iv.isBot then false else if iv.isTop then true else decide (iv.stop.toInt < iv.start.toInt)

end WInt
end AIRLean.Symb
