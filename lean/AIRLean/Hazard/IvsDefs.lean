/-!
# Sorted disjoint interval sets (`V53a`) — runtime definitions

Canonical sorted, disjoint, coalesced sets of non-empty half-open byte intervals `[lo, hi)`
(`Ivs`). Proof obligations (`wf_*`, `mem_*`, `contains_iff`, `overlaps_iff`) live in
`AIRLean.Hazard.Ivs`.
-/

namespace AIRLean.Hazard.Ivs

/-- A half-open byte interval `[lo, hi)`. -/
abbrev Iv := Nat × Nat

/-- Sorted, disjoint, non-adjacent non-empty half-open intervals `[lo, hi)`. -/
abbrev Ivs := List Iv

/-- Well-formedness from lower bound `bound`: every `(lo, hi)` has `bound ≤ lo < hi`, and
consecutive intervals are strictly separated (`hi + 1 ≤ nextLo`, so neither overlapping nor
adjacent). -/
def WFFrom (bound : Nat) : Ivs → Prop
  | [] => True
  | (lo, hi) :: rest => bound ≤ lo ∧ lo < hi ∧ WFFrom (hi + 1) rest

/-- Canonical interval-set invariant. -/
def WF (xs : Ivs) : Prop := WFFrom 0 xs

/-- Semantic membership of byte offset `x` in interval set `xs`. -/
def mem (x : Nat) (xs : Ivs) : Prop :=
  ∃ iv ∈ xs, iv.1 ≤ x ∧ x < iv.2

/-! ## Constructors and membership -/

def empty : Ivs := []

def singleton (lo hi : Nat) : Ivs :=
  if lo < hi then [(lo, hi)] else []

def contains (xs : Ivs) (x : Nat) : Bool :=
  xs.any fun iv => decide (iv.1 ≤ x ∧ x < iv.2)

/-! ## Insert (with coalescing) -/

def insertAux (lo hi : Nat) : Ivs → Ivs
  | [] => [(lo, hi)]
  | (a, b) :: rest =>
    if hi < a then (lo, hi) :: (a, b) :: rest
    else if b < lo then (a, b) :: insertAux lo hi rest
    else insertAux (min lo a) (max hi b) rest

/-- Insert half-open interval `[lo, hi)` into `xs`, preserving canonical order and coalescing
overlapping or adjacent intervals. -/
def insert (xs : Ivs) (lo hi : Nat) : Ivs :=
  if lo < hi then insertAux lo hi xs else xs

/-! ## Subtract -/

def subtractAux (lo hi : Nat) : Ivs → Ivs
  | [] => []
  | (a, b) :: rest =>
    if hi ≤ a then (a, b) :: rest
    else if b ≤ lo then (a, b) :: subtractAux lo hi rest
    else
      let tail := if hi < b then (hi, b) :: rest else subtractAux lo hi rest
      if a < lo then (a, lo) :: tail else tail

/-- Remove half-open interval `[lo, hi)` from `xs`. -/
def subtract (xs : Ivs) (lo hi : Nat) : Ivs :=
  if lo < hi then subtractAux lo hi xs else xs

/-! ## Union, Overlap, and Intersection -/

/-- Set union of two interval sets. -/
def union (xs ys : Ivs) : Ivs :=
  ys.foldl (fun acc iv => insert acc iv.1 iv.2) xs

/-- Linear-time overlap check between two canonical interval sets. -/
def overlaps : Ivs → Ivs → Bool
  | [], _ => false
  | _, [] => false
  | (a, b) :: xs, (c, d) :: ys =>
    if b ≤ c then overlaps xs ((c, d) :: ys)
    else if d ≤ a then overlaps ((a, b) :: xs) ys
    else true

/-- Linear-time intersection of two canonical interval sets. -/
def inter : Ivs → Ivs → Ivs
  | [], _ => []
  | _, [] => []
  | (a, b) :: xs, (c, d) :: ys =>
    if b ≤ c then inter xs ((c, d) :: ys)
    else if d ≤ a then inter ((a, b) :: xs) ys
    else
      let lo := max a c
      let hi := min b d
      let rest := if b ≤ d then inter xs ((c, d) :: ys) else inter ((a, b) :: xs) ys
      if lo < hi then (lo, hi) :: rest else rest

/-! ## Conversion helpers for `HazardUnwritten` -/

/-- Build a canonical `Ivs` from an array of `[lo, hi)` runs. -/
def ofRuns (rs : Array (Nat × Nat)) : Ivs :=
  rs.foldl (fun acc (lo, hi) => insert acc lo hi) []

/-- Convert a canonical `Ivs` to an array of `[lo, hi)` runs. -/
def toRuns (xs : Ivs) : Array (Nat × Nat) := xs.toArray

/-- Shift every interval in `xs` by signed offset `delta`, dropping any part below 0. -/
def shift (xs : Ivs) (delta : Int) : Ivs :=
  xs.foldl (fun acc (lo, hi) =>
    let lo' := max 0 ((lo : Int) + delta)
    let hi' := max 0 ((hi : Int) + delta)
    insert acc lo'.toNat hi'.toNat) []

end AIRLean.Hazard.Ivs
