namespace AIRLean.Prove.SweepDisjoint

structure SpanItem where
  alloc   : Nat
  lo      : Nat
  hi      : Nat
  owner   : Nat
  isWrite : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def spanLe (a b : SpanItem) : Bool := a.alloc < b.alloc || (a.alloc == b.alloc && a.lo ≤ b.lo)

def splitList {α : Type} : List α → List α × List α
  | [] => ([], []) | [x] => ([x], [])
  | x :: y :: rest => let p := splitList rest; (x :: p.1, y :: p.2)

private theorem splitList_length_le_aux {α : Type} :
    ∀ xs : List α, (splitList xs).1.length ≤ xs.length ∧ (splitList xs).2.length ≤ xs.length
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | [_] => ⟨Nat.le_refl 1, Nat.zero_le 1⟩
  | _ :: _ :: rest => by
    have ⟨h1, h2⟩ := splitList_length_le_aux rest; simp only [splitList, List.length_cons]; omega

def mergeSpans : List SpanItem → List SpanItem → List SpanItem
  | [], ys => ys | xs, [] => xs
  | x :: xs, y :: ys => if spanLe x y then x :: mergeSpans xs (y :: ys) else y :: mergeSpans (x :: xs) ys
termination_by a b => a.length + b.length

def sortSpans : List SpanItem → List SpanItem
  | [] => [] | [x] => [x]
  | x :: y :: rest => let p := splitList (x :: y :: rest); mergeSpans (sortSpans p.1) (sortSpans p.2)
termination_by xs => xs.length
decreasing_by
  · have := (splitList_length_le_aux rest).1; simp only [splitList, List.length_cons]; omega
  · have := (splitList_length_le_aux rest).2; simp only [splitList, List.length_cons]; omega

structure Top2 where
  fst : Option (Nat × Nat) := none
  snd : Option (Nat × Nat) := none
  deriving Repr, BEq, DecidableEq, Inhabited

def Top2.okFor (t : Top2) (lo owner : Nat) : Bool :=
  match t.fst with
  | none => true
  | some (h1, o1) =>
    if owner != o1 then decide (h1 ≤ lo)
    else match t.snd with | none => true | some (h2, _) => decide (h2 ≤ lo)

def Top2.insert (t : Top2) (hi owner : Nat) : Top2 :=
  match t.fst with
  | none => { fst := some (hi, owner), snd := none }
  | some (h1, o1) =>
    if owner == o1 then { fst := some (max h1 hi, o1), snd := t.snd }
    else if h1 < hi then { fst := some (hi, owner), snd := some (h1, o1) }
    else match t.snd with
      | none => { fst := some (h1, o1), snd := some (hi, owner) }
      | some (h2, _) => if h2 < hi then { fst := some (h1, o1), snd := some (hi, owner) } else t

def scanSortedSpansAux (curAlloc : Option Nat) (allTop writeTop : Top2) : List SpanItem → Bool
  | [] => true
  | s :: rest =>
    if s.hi < s.lo then false
    else
      let (allT, writeT) := if curAlloc == some s.alloc then (allTop, writeTop) else ({}, {})
      if !(if s.isWrite then allT.okFor s.lo s.owner else writeT.okFor s.lo s.owner) then false
      else
        scanSortedSpansAux (some s.alloc) (allT.insert s.hi s.owner)
          (if s.isWrite then writeT.insert s.hi s.owner else writeT) rest

def scanSortedSpans (xs : List SpanItem) : Bool := scanSortedSpansAux none {} {} xs
def allDisjointSweep (xs : List SpanItem) : Bool := scanSortedSpans (sortSpans xs)

end AIRLean.Prove.SweepDisjoint
