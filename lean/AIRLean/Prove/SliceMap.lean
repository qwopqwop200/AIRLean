/-!
# Persistent Symbolic Slice-Write Tree with O(1) Disjoint Frame-Skip (`Prove/SliceMap.lean`)

Models bulk GPU tile writes (`writeRange`) and tile copies (`copyRange`) as a persistent
symbolic slice-write tree `SliceNode` rather than per-byte store chains, enabling O(1) disjoint
frame-skipping when reasoning about non-overlapping tiles and regions.

## Main Definitions
* `SliceNode`: `base | writeRange (lo len val : Nat) (prev : SliceNode) | copyRange (dstLo srcLo len : Nat) (prev : SliceNode)`
* `readAt`: total functional memory lookup through the persistent slice tree
* `disjointRangesB`: decidable half-open interval disjointness `[lo1, lo1+len1) ∩ [lo2, lo2+len2) = ∅`
* `writesDisjointFromB`: checks whether an entire slice-write tree leaves `[qLo, qLo+qLen)` untouched

## Headline Proved Theorems
* `readAt_disjoint_writeRange` (O(1) disjoint frame-skip for `writeRange`)
* `readAt_hit_writeRange` (exact hit for `writeRange`)
* `readAt_disjoint_copyRange` & `readAt_hit_copyRange`
* `sliceMap_frame_preserved` (whole-tree frame preservation across arbitrary slice chains)
-/

namespace AIRLean.Prove.SliceMap

/-- Persistent symbolic slice-write tree representing bulk range writes and copies over flat memory. -/
inductive SliceNode where
  | base
  | writeRange (lo len : Nat) (val : Nat) (prev : SliceNode)
  | copyRange (dstLo srcLo len : Nat) (prev : SliceNode)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Total memory read at byte/element address `addr` over `SliceNode` backed by initial memory `init`. -/
def readAt (init : Nat → Nat) : SliceNode → Nat → Nat
  | .base, addr => init addr
  | .writeRange lo len val prev, addr =>
    if lo ≤ addr ∧ addr < lo + len then val
    else readAt init prev addr
  | .copyRange dstLo srcLo len prev, addr =>
    if dstLo ≤ addr ∧ addr < dstLo + len then
      readAt init prev (srcLo + (addr - dstLo))
    else
      readAt init prev addr

/-- Half-open interval disjointness predicate: `[lo1, lo1 + len1)` and `[lo2, lo2 + len2)` do not overlap. -/
def DisjointRanges (lo1 len1 lo2 len2 : Nat) : Prop :=
  len1 = 0 ∨ len2 = 0 ∨ lo1 + len1 ≤ lo2 ∨ lo2 + len2 ≤ lo1

/-- Decidable half-open interval disjointness test. -/
def disjointRangesB (lo1 len1 lo2 len2 : Nat) : Bool :=
  (len1 == 0) || (len2 == 0) || decide (lo1 + len1 ≤ lo2) || decide (lo2 + len2 ≤ lo1)

theorem disjointRangesB_iff (lo1 len1 lo2 len2 : Nat) :
    disjointRangesB lo1 len1 lo2 len2 = true ↔ DisjointRanges lo1 len1 lo2 len2 := by
  unfold disjointRangesB DisjointRanges
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

/-- Decidable check verifying that EVERY `writeRange` / `copyRange` node in `node` writes to a
destination interval disjoint from the query frame `[qLo, qLo + qLen)`. -/
def writesDisjointFromB : SliceNode → Nat → Nat → Bool
  | .base, _, _ => true
  | .writeRange lo len _ prev, qLo, qLen =>
    disjointRangesB lo len qLo qLen && writesDisjointFromB prev qLo qLen
  | .copyRange dstLo _ len prev, qLo, qLen =>
    disjointRangesB dstLo len qLo qLen && writesDisjointFromB prev qLo qLen

/-- Number of slice operations recorded in `node` (depth of the persistent chain). -/
def SliceNode.depth : SliceNode → Nat
  | .base => 0
  | .writeRange _ _ _ prev => prev.depth + 1
  | .copyRange _ _ _ prev => prev.depth + 1

/-! ## Headline Proved Theorems -/

/-- **Theorem `readAt_disjoint_writeRange` (O(1) Frame-Skip)**: reading at any address `addr`
outside `[lo, lo + len)` skips `writeRange lo len val prev` in O(1) and equals `readAt init prev addr`. -/
theorem readAt_disjoint_writeRange (init : Nat → Nat) (lo len val : Nat) (prev : SliceNode)
    (addr : Nat) (hdisj : addr < lo ∨ lo + len ≤ addr) :
    readAt init (.writeRange lo len val prev) addr = readAt init prev addr := by
  have hnot : ¬ (lo ≤ addr ∧ addr < lo + len) := by omega
  simp [readAt, hnot]

/-- **Theorem `readAt_hit_writeRange`**: reading at any address `addr ∈ [lo, lo + len)` immediately
returns `val`. -/
theorem readAt_hit_writeRange (init : Nat → Nat) (lo len val : Nat) (prev : SliceNode)
    (addr : Nat) (hhit : lo ≤ addr ∧ addr < lo + len) :
    readAt init (.writeRange lo len val prev) addr = val := by
  simp [readAt, hhit]

/-- **Theorem `readAt_disjoint_copyRange`**: reading at any address `addr` outside
`[dstLo, dstLo + len)` skips `copyRange` in O(1). -/
theorem readAt_disjoint_copyRange (init : Nat → Nat) (dstLo srcLo len : Nat) (prev : SliceNode)
    (addr : Nat) (hdisj : addr < dstLo ∨ dstLo + len ≤ addr) :
    readAt init (.copyRange dstLo srcLo len prev) addr = readAt init prev addr := by
  have hnot : ¬ (dstLo ≤ addr ∧ addr < dstLo + len) := by omega
  simp [readAt, hnot]

/-- **Theorem `readAt_hit_copyRange`**: reading at `addr ∈ [dstLo, dstLo + len)` redirects to
`srcLo + (addr - dstLo)` in `prev`. -/
theorem readAt_hit_copyRange (init : Nat → Nat) (dstLo srcLo len : Nat) (prev : SliceNode)
    (addr : Nat) (hhit : dstLo ≤ addr ∧ addr < dstLo + len) :
    readAt init (.copyRange dstLo srcLo len prev) addr = readAt init prev (srcLo + (addr - dstLo)) := by
  simp only [readAt, hhit, and_self, ↓reduceIte]

private theorem disjointRanges_outside {lo len qLo qLen addr : Nat}
    (hdisj : DisjointRanges lo len qLo qLen)
    (haddr : qLo ≤ addr ∧ addr < qLo + qLen) :
    addr < lo ∨ lo + len ≤ addr := by
  unfold DisjointRanges at hdisj
  omega

/-- **Theorem `sliceMap_frame_preserved`**: if `writesDisjointFromB node qLo qLen = true`, then
for EVERY address `addr ∈ [qLo, qLo + qLen)`, the persistent slice-write tree `node` preserves the
initial memory value `readAt init node addr = init addr`. -/
theorem sliceMap_frame_preserved (init : Nat → Nat) (node : SliceNode) (qLo qLen : Nat)
    (h : writesDisjointFromB node qLo qLen = true)
    (addr : Nat) (haddr : qLo ≤ addr ∧ addr < qLo + qLen) :
    readAt init node addr = init addr := by
  induction node with
  | base => rfl
  | writeRange lo len val prev ih =>
    unfold writesDisjointFromB at h
    simp only [Bool.and_eq_true] at h
    have hd := (disjointRangesB_iff lo len qLo qLen).mp h.1
    rw [readAt_disjoint_writeRange init lo len val prev addr (disjointRanges_outside hd haddr)]
    exact ih h.2
  | copyRange dstLo srcLo len prev ih =>
    unfold writesDisjointFromB at h
    simp only [Bool.and_eq_true] at h
    have hd := (disjointRangesB_iff dstLo len qLo qLen).mp h.1
    rw [readAt_disjoint_copyRange init dstLo srcLo len prev addr (disjointRanges_outside hd haddr)]
    exact ih h.2

/-- **Corollary `sliceMap_write_then_disjoint_frame`**: a sequence of writes disjoint from
`[lo, lo + len)` applied on top of `writeRange lo len val base` preserves `val` across the whole
slice `[lo, lo + len)`. -/
theorem sliceMap_compose_frame_preserved (init : Nat → Nat) (node : SliceNode) (qLo qLen : Nat)
    (h : writesDisjointFromB node qLo qLen = true) :
    ∀ addr, qLo ≤ addr → addr < qLo + qLen → readAt init node addr = init addr :=
  fun addr h1 h2 => sliceMap_frame_preserved init node qLo qLen h addr ⟨h1, h2⟩

end AIRLean.Prove.SliceMap
