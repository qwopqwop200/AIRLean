/-!
# Runtime Definitions for `AIRLean.Prove.SweepDisjoint`

Lightweight O(N log N) sweep-line byte-span disjointness runtime checker (`SpanItem`, `spanLe`,
`splitList`, `mergeSpans`, `sortSpans`, `Top2`, `scanSortedSpansAux`, `scanSortedSpans`,
`allDisjointSweep`) decoupled from the soundness proofs in `AIRLean.Prove.SweepDisjoint`.
-/

namespace AIRLean.Prove.SweepDisjoint

/-- A concrete byte interval `[lo, hi)` in allocation `alloc`, accessed by `owner` (e.g., a
thread or threadgroup ID), flagged with `isWrite`. -/
structure SpanItem where
  alloc   : Nat
  lo      : Nat
  hi      : Nat
  owner   : Nat
  isWrite : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lexicographic preorder on `(alloc, lo)`. -/
def spanLe (a b : SpanItem) : Bool :=
  a.alloc < b.alloc || (a.alloc == b.alloc && a.lo ≤ b.lo)

/-! ## Total O(N log N) merge sort (`sortSpans`) -/

/-- Split a list into two alternating halves of strictly smaller length (for lists of length ≥ 2). -/
def splitList {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let p := splitList rest
    (x :: p.1, y :: p.2)

private theorem splitList_length_le_aux {α : Type} :
    ∀ xs : List α, (splitList xs).1.length ≤ xs.length ∧ (splitList xs).2.length ≤ xs.length
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | [_] => ⟨Nat.le_refl 1, Nat.zero_le 1⟩
  | _ :: _ :: rest => by
    have ⟨h1, h2⟩ := splitList_length_le_aux rest
    simp only [splitList, List.length_cons]
    omega

/-- Merge two `spanLe`-sorted lists in linear time. -/
def mergeSpans : List SpanItem → List SpanItem → List SpanItem
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if spanLe x y then x :: mergeSpans xs (y :: ys)
    else y :: mergeSpans (x :: xs) ys
termination_by a b => a.length + b.length

/-- Total O(N log N) merge sort for `List SpanItem` ordered by `spanLe` (`(alloc, lo)`). -/
def sortSpans : List SpanItem → List SpanItem
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    let p := splitList (x :: y :: rest)
    mergeSpans (sortSpans p.1) (sortSpans p.2)
termination_by xs => xs.length
decreasing_by
  · have h := (splitList_length_le_aux rest).1
    simp only [splitList, List.length_cons]
    omega
  · have h := (splitList_length_le_aux rest).2
    simp only [splitList, List.length_cons]
    omega

/-! ## O(1)-per-span distinct-owner `Top2` endpoint tracker -/

/-- Tracks the largest `hi` endpoint overall (`fst = some (h1, o1)`) and the largest `hi` endpoint
among spans from any owner `≠ o1` (`snd = some (h2, o2)`). -/
structure Top2 where
  fst : Option (Nat × Nat) := none
  snd : Option (Nat × Nat) := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Check in O(1) whether every tracked `(h, o)` with `o ≠ owner` satisfies `h ≤ lo`. -/
def Top2.okFor (t : Top2) (lo owner : Nat) : Bool :=
  match t.fst with
  | none => true
  | some (h1, o1) =>
    if owner != o1 then
      decide (h1 ≤ lo)
    else
      match t.snd with
      | none => true
      | some (h2, _) => decide (h2 ≤ lo)

/-- Update `Top2` with a new `(hi, owner)` observation in O(1). -/
def Top2.insert (t : Top2) (hi owner : Nat) : Top2 :=
  match t.fst with
  | none => { fst := some (hi, owner), snd := none }
  | some (h1, o1) =>
    if owner == o1 then
      { fst := some (max h1 hi, o1), snd := t.snd }
    else if h1 < hi then
      { fst := some (hi, owner), snd := some (h1, o1) }
    else
      match t.snd with
      | none => { fst := some (h1, o1), snd := some (hi, owner) }
      | some (h2, _) =>
        if h2 < hi then { fst := some (h1, o1), snd := some (hi, owner) }
        else t

/-! ## O(N) linear sweep over sorted spans (`scanSortedSpans`) -/

/-- Auxiliary single-pass sweep over a `spanLe`-sorted list of spans.
Checks that every span satisfies `lo ≤ hi` and that no two spans in the same `alloc` with
distinct `owner`s (where at least one has `isWrite = true`) overlap. -/
def scanSortedSpansAux (curAlloc : Option Nat) (allTop writeTop : Top2) : List SpanItem → Bool
  | [] => true
  | s :: rest =>
    if s.hi < s.lo then false
    else
      let (allT, writeT) :=
        if curAlloc == some s.alloc then (allTop, writeTop)
        else ({}, {})
      let ok :=
        if s.isWrite then allT.okFor s.lo s.owner
        else writeT.okFor s.lo s.owner
      if !ok then false
      else
        let allT' := allT.insert s.hi s.owner
        let writeT' := if s.isWrite then writeT.insert s.hi s.owner else writeT
        scanSortedSpansAux (some s.alloc) allT' writeT' rest

/-- Single-pass O(N) sweep-line checker on a `spanLe`-sorted list of `SpanItem`s. -/
def scanSortedSpans (xs : List SpanItem) : Bool :=
  scanSortedSpansAux none {} {} xs

/-- Full O(N log N) sweep-line byte-span disjointness checker on an arbitrary unsorted list of
`SpanItem`s. -/
def allDisjointSweep (xs : List SpanItem) : Bool :=
  scanSortedSpans (sortSpans xs)

end AIRLean.Prove.SweepDisjoint
