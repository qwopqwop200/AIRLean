import AIRLean.IR.WTODefs
import AIRLean.Symb.WrappedInterval
import AIRLean.Overflow.KnownBits

/-!
# Verified Bourdoncle Weak Topological Ordering & Loop-Invariant Certificate Checker (`IR/WTO.lean`)

Soundness proofs for Bourdoncle's Weak Topological Ordering (`checkWtoB_backedge_to_head`) and
the wrapped-interval + known-bits loop-invariant certificate checker (`AbsVal.leB_sound`,
`LoopStepOp.absEval_sound`, `checkLoopInvCertB_sound`). Runtime definitions live in
`AIRLean.IR.WTODefs`.
-/

namespace AIRLean.IR.WTO

open AIRLean.IR.CFG
open AIRLean.Symb
open AIRLean

/-- Predicate: `h` is an enclosing component head of `b` in `wto`. -/
def IsEnclosingHead (wto : List WtoElem) (b h : Nat) : Prop :=
  h ∈ enclosingHeads wto b

/-! ## WTO Soundness Theorems (`checkWtoB_backedge_to_head`) -/

private theorem collectHeads_map_fst_eq_flatten :
    ∀ (e : WtoElem) (enc : List Nat),
      (e.collectHeads enc).map Prod.fst = e.flatten
  | .vertex b, _ => rfl
  | .comp head body, enc => by
    simp only [WtoElem.collectHeads, WtoElem.flatten, List.map_cons]
    congr 1
    exact collectHeadsList_map_fst_eq_flatten body (head :: enc)
where
  collectHeadsList_map_fst_eq_flatten :
      ∀ (es : List WtoElem) (enc : List Nat),
        (collectHeadsList enc es).map Prod.fst = flattenList es
    | [], _ => rfl
    | e :: es, enc => by
      simp only [collectHeadsList, flattenList, List.map_append]
      rw [collectHeads_map_fst_eq_flatten e enc, collectHeadsList_map_fst_eq_flatten es enc]

private theorem allUniqueInBoundsB_go_nodup (n : Nat) :
    ∀ (xs seen : List Nat),
      allUniqueInBoundsB.go n xs seen = true →
      xs.Nodup ∧ (∀ x ∈ xs, x < n ∧ x ∉ seen)
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | x :: rest, seen, h => by
    unfold allUniqueInBoundsB.go at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hxLt, hxNotSeenB⟩, hrest⟩ := h
    have hxNotSeen : x ∉ seen := by
      intro hmem
      have ht := List.contains_iff_mem.mpr hmem
      rw [ht] at hxNotSeenB
      cases hxNotSeenB
    obtain ⟨hnd, hall⟩ := allUniqueInBoundsB_go_nodup n rest (x :: seen) hrest
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hxMem
      exact (hall x hxMem).2 (List.mem_cons_self ..)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact ⟨hxLt, hxNotSeen⟩
      · obtain ⟨hyLt, hyNot⟩ := hall y hyr
        exact ⟨hyLt, fun hIn => hyNot (List.mem_cons_of_mem x hIn)⟩

private theorem find?_eq_some_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (hnd : (xs.map Prod.fst).Nodup) {a : α} {b : β}
    (hmem : (a, b) ∈ xs) :
    xs.find? (fun p => p.1 == a) = some (a, b) := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hne : p.1 ≠ a := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map.mpr ⟨(a, b), hrest, rfl⟩
      have hbeq : (p.1 == a) = false := beq_false_of_ne hne
      simp [List.find?, hbeq, ih hnd.2 hrest]

private theorem indexOf?_go_some_of_mem (xs : List Nat) (b : Nat) :
    ∀ k, b ∈ xs → ∃ i, indexOf?.go b xs k = some i := by
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro k h
    unfold indexOf?.go
    by_cases hx : x = b
    · subst hx; simp
    · have hbeq : (x == b) = false := beq_false_of_ne hx
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hr
      · exact absurd rfl hx
      · exact ih (k + 1) hr

/-- **Theorem `checkWtoB_backedge_to_head`**: if `checkWtoB g reachable wto = true`, then:
1. `flattenList wto` has no duplicates (`Nodup`) and contains every reachable block `b < g.size`
   (so every reachable block appears **exactly once**).
2. For EVERY CFG edge `u → v` where `u ∈ flattenList wto` with positions `pu` and `pv`:
   if `pv ≤ pu` (a back-edge in the topological order), then `v` is an **enclosing component head**
   of `u` (`IsEnclosingHead wto u v`). -/
theorem checkWtoB_backedge_to_head (g : Graph) (reachable : Array Bool) (wto : List WtoElem)
    (h : checkWtoB g reachable wto = true) :
    (flattenList wto).Nodup ∧
    (∀ b < g.size, reachable[b]?.getD false = true → b ∈ flattenList wto) ∧
    (∀ u (_hu : u < g.size) (v : Nat),
      u ∈ flattenList wto →
      v ∈ (g[u]!).toList →
      ∃ pu pv,
        indexOf? (flattenList wto) u = some pu ∧
        indexOf? (flattenList wto) v = some pv ∧
        (pu < pv ∨ IsEnclosingHead wto u v)) := by
  unfold checkWtoB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨huniq, _⟩, hcover⟩, hedges⟩ := h
  have hnd : (flattenList wto).Nodup := (allUniqueInBoundsB_go_nodup g.size (flattenList wto) [] huniq).1
  refine ⟨hnd, ?_, ?_⟩
  · intro b hbLt hbReach
    have hcb := (allBelow_iff g.size _).mp hcover b hbLt
    simp only [hbReach, Bool.not_true, Bool.false_or] at hcb
    exact List.contains_iff_mem.mp hcb
  · intro u huLt v huMem hvMem
    have hmap := collectHeads_map_fst_eq_flatten.collectHeadsList_map_fst_eq_flatten wto []
    have hmemMap : u ∈ (collectHeadsList [] wto).map Prod.fst := by rw [hmap]; exact huMem
    rcases List.mem_map.mp hmemMap with ⟨⟨u', enc⟩, hpairMem, huEq⟩
    dsimp only at huEq
    subst huEq
    unfold checkEdgesAnnotatedB at hedges
    have huAll := (List.all_eq_true.mp hedges) (u', enc) hpairMem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at huAll
    have hvAll := (List.all_eq_true.mp huAll.2) v hvMem
    cases hpu : indexOf? (flattenList wto) u' with
    | none => simp [hpu] at hvAll
    | some pu =>
      cases hpv : indexOf? (flattenList wto) v with
      | none => simp [hpu, hpv] at hvAll
      | some pv =>
        refine ⟨pu, pv, rfl, rfl, ?_⟩
        simp only [hpu, hpv] at hvAll
        by_cases hlt : pu < pv
        · exact Or.inl hlt
        · right
          simp only [hlt, ↓reduceIte] at hvAll
          unfold IsEnclosingHead enclosingHeads
          have hndAnn : ((collectHeadsList [] wto).map Prod.fst).Nodup := by rw [hmap]; exact hnd
          rw [find?_eq_some_of_nodup (collectHeadsList [] wto) hndAnn hpairMem]
          exact List.contains_iff_mem.mp hvAll

/-! ## Wrapped-Interval + KnownBits Fixpoint Post-Condition Soundness -/

/-- Concretization `γ : AbsVal w → Set (BitVec w)`: `x` satisfies both the wrapped interval and
the known-bits masks. -/
def AbsVal.mem {w : Nat} (a : AbsVal w) (x : BitVec w) : Prop :=
  a.wint.mem x ∧ a.kb.Sound x

private theorem bv_and_zero_of_submask {w : Nat} {x m1 m2 : BitVec w}
    (h1 : (x &&& m1) = 0#w) (hsub : (m1 &&& m2) = m2) : (x &&& m2) = 0#w := by
  calc
    x &&& m2 = x &&& (m1 &&& m2) := by rw [hsub]
    _ = (x &&& m1) &&& m2 := by rw [BitVec.and_assoc]
    _ = 0#w &&& m2 := by rw [h1]
    _ = 0#w := by simp

private theorem bv_and_eq_of_submask {w : Nat} {x m1 m2 : BitVec w}
    (h1 : (x &&& m1) = m1) (hsub : (m1 &&& m2) = m2) : (x &&& m2) = m2 := by
  calc
    x &&& m2 = x &&& (m1 &&& m2) := by rw [hsub]
    _ = (x &&& m1) &&& m2 := by rw [BitVec.and_assoc]
    _ = m1 &&& m2 := by rw [h1]
    _ = m2 := hsub

/-- Soundness of `AbsVal.leB`: if `a.leB b = true` and `a.mem x`, then `b.mem x`. -/
theorem AbsVal.leB_sound {w : Nat} {a b : AbsVal w}
    (h : a.leB b = true) {x : BitVec w} (hx : a.mem x) : b.mem x := by
  unfold AbsVal.leB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hw, hzMask, hoMask⟩ := h
  constructor
  · rcases hw with haBot | ⟨hbBot, hbTop | ⟨haTop, hcov⟩⟩
    · have h1 := hx.1
      unfold WInt.mem at h1
      simp [haBot] at h1
    · unfold WInt.mem
      simp [hbBot, hbTop]
    · cases haBot : a.wint.isBot with
      | true =>
        have h1 := hx.1
        unfold WInt.mem at h1
        simp [haBot] at h1
      | false =>
        cases hbTop : b.wint.isTop with
        | true =>
          unfold WInt.mem
          simp [hbBot, hbTop]
        | false => exact WInt.arcCoversB_sound hbBot hbTop haBot haTop hcov hx.1
  · exact ⟨bv_and_zero_of_submask hx.2.1 hzMask, bv_and_eq_of_submask hx.2.2 hoMask⟩

theorem LoopStepOp.absEval_sound {w : Nat} (op : LoopStepOp w) (a : AbsVal w) (x : BitVec w)
    (hx : a.mem x) : (op.absEval a).mem (op.eval x) := by
  cases op with
  | addConst c =>
    exact ⟨WInt.mem_add hx.1 ((WInt.mem_const c c).mpr rfl),
           KnownBits.sound_add hx.2 (KnownBits.sound_const c)⟩
  | subConst c =>
    exact ⟨WInt.mem_sub hx.1 ((WInt.mem_const c c).mpr rfl),
           KnownBits.sound_sub hx.2 (KnownBits.sound_const c)⟩
  | andConst c =>
    exact ⟨WInt.mem_top _, KnownBits.sound_and hx.2 (KnownBits.sound_const c)⟩
  | orConst c =>
    exact ⟨WInt.mem_top _, KnownBits.sound_or hx.2 (KnownBits.sound_const c)⟩
  | id => exact hx

/-- **Theorem `checkLoopInvCertB_sound`**: if `checkLoopInvCertB cert = true`, then for ANY
initial concrete value `x0` satisfying `cert.initAbs.mem x0` and ANY finite trace of `k` loop
iterations choosing arbitrary back-edge transitions from `cert.bodyOps`, the resulting value
satisfies BOTH the loop invariant `cert.invAbs.mem` AND the exit post-condition `cert.postAbs.mem`. -/
theorem checkLoopInvCertB_sound {w : Nat} (cert : LoopInvCert w)
    (h : checkLoopInvCertB cert = true)
    (trace : Nat → BitVec w)
    (hinit : cert.initAbs.mem (trace 0))
    (hsteps : ∀ k, ∃ op ∈ cert.bodyOps, trace (k + 1) = op.eval (trace k)) :
    ∀ k, cert.invAbs.mem (trace k) ∧ cert.postAbs.mem (trace k) := by
  unfold checkLoopInvCertB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, _⟩, hInitLe⟩, hBodyAll⟩, hPostLe⟩ := h
  have hInv : ∀ k, cert.invAbs.mem (trace k) := by
    intro k
    induction k with
    | zero => exact AbsVal.leB_sound hInitLe hinit
    | succ k ih =>
      obtain ⟨op, hopMem, htr⟩ := hsteps k
      have hopLe := (List.all_eq_true.mp hBodyAll) op hopMem
      rw [htr]
      exact AbsVal.leB_sound hopLe (op.absEval_sound cert.invAbs (trace k) ih)
  intro k
  exact ⟨hInv k, AbsVal.leB_sound hPostLe (hInv k)⟩

end AIRLean.IR.WTO
