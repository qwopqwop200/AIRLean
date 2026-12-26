/-! Persistent symbolic slice-write tree with O(1) disjoint frame-skip (`SliceMap`). -/

namespace AIRLean.Prove.SliceMap

inductive SliceNode where
  | base
  | writeRange (lo len : Nat) (val : Nat) (prev : SliceNode)
  | copyRange (dstLo srcLo len : Nat) (prev : SliceNode)
  deriving Repr, BEq, DecidableEq, Inhabited

def readAt (init : Nat → Nat) : SliceNode → Nat → Nat
  | .base, addr => init addr
  | .writeRange lo len val prev, addr => if lo ≤ addr ∧ addr < lo + len then val else readAt init prev addr
  | .copyRange dstLo srcLo len prev, addr =>
    if dstLo ≤ addr ∧ addr < dstLo + len then readAt init prev (srcLo + (addr - dstLo)) else readAt init prev addr

def DisjointRanges (lo1 len1 lo2 len2 : Nat) : Prop := len1 = 0 ∨ len2 = 0 ∨ lo1 + len1 ≤ lo2 ∨ lo2 + len2 ≤ lo1

def disjointRangesB (lo1 len1 lo2 len2 : Nat) : Bool :=
  (len1 == 0) || (len2 == 0) || decide (lo1 + len1 ≤ lo2) || decide (lo2 + len2 ≤ lo1)

theorem disjointRangesB_iff (lo1 len1 lo2 len2 : Nat) :
    disjointRangesB lo1 len1 lo2 len2 = true ↔ DisjointRanges lo1 len1 lo2 len2 := by
  simp only [disjointRangesB, DisjointRanges, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

def writesDisjointFromB : SliceNode → Nat → Nat → Bool
  | .base, _, _ => true
  | .writeRange lo len _ prev, qLo, qLen | .copyRange lo _ len prev, qLo, qLen =>
    disjointRangesB lo len qLo qLen && writesDisjointFromB prev qLo qLen

def SliceNode.depth : SliceNode → Nat
  | .base => 0
  | .writeRange _ _ _ prev | .copyRange _ _ _ prev => prev.depth + 1

theorem readAt_disjoint_writeRange (init : Nat → Nat) (lo len val : Nat) (prev : SliceNode)
    (addr : Nat) (hdisj : addr < lo ∨ lo + len ≤ addr) :
    readAt init (.writeRange lo len val prev) addr = readAt init prev addr := by
  simp [readAt, show ¬ (lo ≤ addr ∧ addr < lo + len) by omega]

theorem readAt_hit_writeRange (init : Nat → Nat) (lo len val : Nat) (prev : SliceNode)
    (addr : Nat) (hhit : lo ≤ addr ∧ addr < lo + len) :
    readAt init (.writeRange lo len val prev) addr = val := by simp [readAt, hhit]

theorem readAt_disjoint_copyRange (init : Nat → Nat) (dstLo srcLo len : Nat) (prev : SliceNode)
    (addr : Nat) (hdisj : addr < dstLo ∨ dstLo + len ≤ addr) :
    readAt init (.copyRange dstLo srcLo len prev) addr = readAt init prev addr := by
  simp [readAt, show ¬ (dstLo ≤ addr ∧ addr < dstLo + len) by omega]

theorem readAt_hit_copyRange (init : Nat → Nat) (dstLo srcLo len : Nat) (prev : SliceNode)
    (addr : Nat) (hhit : dstLo ≤ addr ∧ addr < dstLo + len) :
    readAt init (.copyRange dstLo srcLo len prev) addr = readAt init prev (srcLo + (addr - dstLo)) := by
  simp only [readAt, hhit, and_self, ↓reduceIte]

theorem sliceMap_frame_preserved (init : Nat → Nat) (node : SliceNode) (qLo qLen : Nat)
    (h : writesDisjointFromB node qLo qLen = true) (addr : Nat) (haddr : qLo ≤ addr ∧ addr < qLo + qLen) :
    readAt init node addr = init addr := by
  induction node with
  | base => rfl
  | writeRange lo len val prev ih =>
    simp only [writesDisjointFromB, Bool.and_eq_true, disjointRangesB_iff, DisjointRanges] at h
    rw [readAt_disjoint_writeRange init lo len val prev addr (by omega)]; exact ih h.2
  | copyRange dstLo srcLo len prev ih =>
    simp only [writesDisjointFromB, Bool.and_eq_true, disjointRangesB_iff, DisjointRanges] at h
    rw [readAt_disjoint_copyRange init dstLo srcLo len prev addr (by omega)]; exact ih h.2

theorem sliceMap_compose_frame_preserved (init : Nat → Nat) (node : SliceNode) (qLo qLen : Nat)
    (h : writesDisjointFromB node qLo qLen = true) :
    ∀ addr, qLo ≤ addr → addr < qLo + qLen → readAt init node addr = init addr :=
  fun addr h1 h2 => sliceMap_frame_preserved init node qLo qLen h addr ⟨h1, h2⟩

end AIRLean.Prove.SliceMap
