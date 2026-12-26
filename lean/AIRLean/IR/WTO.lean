import AIRLean.IR.WTODefs
import AIRLean.Symb.WrappedInterval
import AIRLean.Overflow.KnownBits

/-!
# Verified Bourdoncle Weak Topological Ordering & Loop-Invariant Certificate Checker (`IR/WTO.lean`)
-/

namespace AIRLean.IR.WTO
open AIRLean.IR.CFG AIRLean.Symb AIRLean

def IsEnclosingHead (wto : List WtoElem) (b h : Nat) : Prop := h ∈ enclosingHeads wto b

private theorem collectHeads_map_fst_eq_flatten :
    ∀ (e : WtoElem) (enc : List Nat), (e.collectHeads enc).map Prod.fst = e.flatten
  | .vertex _, _ => rfl
  | .comp head body, enc => by
    simp only [WtoElem.collectHeads, WtoElem.flatten, List.map_cons]
    exact congrArg (head :: ·) (collectHeadsList_map_fst_eq_flatten body (head :: enc))
where
  collectHeadsList_map_fst_eq_flatten :
      ∀ (es : List WtoElem) (enc : List Nat), (collectHeadsList enc es).map Prod.fst = flattenList es
    | [], _ => rfl
    | e :: es, enc => by
      simp only [collectHeadsList, flattenList, List.map_append,
        collectHeads_map_fst_eq_flatten e enc, collectHeadsList_map_fst_eq_flatten es enc]

private theorem allUniqueInBoundsB_go_nodup (n : Nat) :
    ∀ (xs seen : List Nat), allUniqueInBoundsB.go n xs seen = true →
      xs.Nodup ∧ (∀ x ∈ xs, x < n ∧ x ∉ seen)
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | x :: rest, seen, h => by
    unfold allUniqueInBoundsB.go at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨hxLt, hxNotSeen⟩, hrest⟩ := h
    obtain ⟨hnd, hall⟩ := allUniqueInBoundsB_go_nodup n rest (x :: seen) hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hxMem => (hall x hxMem).2 (List.mem_cons_self ..), hnd⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hyr
    · exact ⟨hxLt, hxNotSeen⟩
    · exact ⟨(hall y hyr).1, fun hIn => (hall y hyr).2 (List.mem_cons_of_mem x hIn)⟩

private theorem find?_eq_some_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (hnd : (xs.map Prod.fst).Nodup) {a : α} {b : β}
    (hmem : (a, b) ∈ xs) : xs.find? (·.1 == a) = some (a, b) := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hne : p.1 ≠ a := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(a, b), hrest, rfl⟩)
      simp [List.find?, beq_false_of_ne hne, ih hnd.2 hrest]

theorem checkWtoB_backedge_to_head (g : Graph) (reachable : Array Bool) (wto : List WtoElem)
    (h : checkWtoB g reachable wto = true) :
    (flattenList wto).Nodup ∧
    (∀ b < g.size, reachable[b]?.getD false = true → b ∈ flattenList wto) ∧
    (∀ u (_hu : u < g.size) (v : Nat), u ∈ flattenList wto → v ∈ (g[u]!).toList →
      ∃ pu pv, indexOf? (flattenList wto) u = some pu ∧ indexOf? (flattenList wto) v = some pv ∧
        (pu < pv ∨ IsEnclosingHead wto u v)) := by
  unfold checkWtoB at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨huniq, _⟩, hcover⟩, hedges⟩ := h
  have hnd : (flattenList wto).Nodup := (allUniqueInBoundsB_go_nodup g.size (flattenList wto) [] huniq).1
  refine ⟨hnd, ?_, ?_⟩
  · intro b hbLt hbReach
    have hcb := (allBelow_iff g.size _).mp hcover b hbLt
    simpa [hbReach, List.contains_iff_mem] using hcb
  · intro u _ v huMem hvMem
    have hmap := collectHeads_map_fst_eq_flatten.collectHeadsList_map_fst_eq_flatten wto []
    rcases List.mem_map.mp (hmap ▸ huMem) with ⟨⟨u', enc⟩, hpairMem, rfl⟩
    have huAll := (List.all_eq_true.mp hedges) (u', enc) hpairMem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at huAll
    have hvAll := (List.all_eq_true.mp huAll.2) v hvMem
    cases hpu : indexOf? (flattenList wto) u' <;> cases hpv : indexOf? (flattenList wto) v <;> simp [hpu, hpv] at hvAll
    rename_i pu pv
    refine ⟨pu, pv, rfl, rfl, ?_⟩
    by_cases hlt : pu < pv
    · exact Or.inl hlt
    · right
      simpa only [hlt, ↓reduceIte, false_or, IsEnclosingHead, enclosingHeads,
        find?_eq_some_of_nodup (collectHeadsList [] wto) (hmap ▸ hnd) hpairMem, Option.map_some, Option.getD_some] using hvAll

/-! ## Wrapped-Interval + KnownBits Fixpoint Post-Condition Certificate Checker & Soundness -/

structure AbsVal (w : Nat) where
  wint : WInt w
  kb : KnownBits w
  deriving Repr, DecidableEq

def AbsVal.leB {w : Nat} (a b : AbsVal w) : Bool :=
  (a.wint.isBot || (!b.wint.isBot && (b.wint.isTop || (!a.wint.isTop && WInt.arcCoversB b.wint a.wint)))) &&
  ((a.kb.zeroMask &&& b.kb.zeroMask) == b.kb.zeroMask) &&
  ((a.kb.oneMask &&& b.kb.oneMask) == b.kb.oneMask)

inductive LoopStepOp (w : Nat) where
  | addConst (c : BitVec w) | subConst (c : BitVec w) | andConst (c : BitVec w) | orConst (c : BitVec w) | id
  deriving Repr, DecidableEq

def LoopStepOp.eval {w : Nat} (op : LoopStepOp w) (x : BitVec w) : BitVec w :=
  match op with
  | .addConst c => x + c | .subConst c => x - c | .andConst c => x &&& c | .orConst c => x ||| c | .id => x

def LoopStepOp.absEval {w : Nat} (op : LoopStepOp w) (a : AbsVal w) : AbsVal w :=
  match op with
  | .addConst c => { wint := a.wint.add (WInt.const c), kb := KnownBits.add a.kb (KnownBits.const c) }
  | .subConst c => { wint := a.wint.sub (WInt.const c), kb := KnownBits.sub a.kb (KnownBits.const c) }
  | .andConst c => { wint := WInt.top w, kb := KnownBits.and a.kb (KnownBits.const c) }
  | .orConst c => { wint := WInt.top w, kb := KnownBits.or a.kb (KnownBits.const c) }
  | .id => a

structure LoopInvCert (w : Nat) where
  g : Graph
  reachable : Array Bool
  wto : List WtoElem
  headBlock : Nat
  initAbs : AbsVal w
  invAbs : AbsVal w
  postAbs : AbsVal w
  bodyOps : List (LoopStepOp w)
  deriving Repr

def checkLoopInvCertB {w : Nat} (cert : LoopInvCert w) : Bool :=
  checkWtoB cert.g cert.reachable cert.wto && (flattenList cert.wto).contains cert.headBlock &&
  cert.initAbs.leB cert.invAbs && cert.bodyOps.all (fun op => (op.absEval cert.invAbs).leB cert.invAbs) &&
  cert.invAbs.leB cert.postAbs

def AbsVal.mem {w : Nat} (a : AbsVal w) (x : BitVec w) : Prop := a.wint.mem x ∧ a.kb.Sound x

private theorem bv_and_of_submask {w : Nat} {x m1 m2 r : BitVec w}
    (h1 : (x &&& m1) = r) (hsub : (m1 &&& m2) = m2) : (x &&& m2) = (r &&& m2) := by
  rw [← h1, BitVec.and_assoc, hsub]

theorem AbsVal.leB_sound {w : Nat} {a b : AbsVal w}
    (h : a.leB b = true) {x : BitVec w} (hx : a.mem x) : b.mem x := by
  unfold AbsVal.leB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hw, hzMask⟩, hoMask⟩ := h
  refine ⟨?_, by simpa using bv_and_of_submask hx.2.1 hzMask, by simpa [hoMask] using bv_and_of_submask hx.2.2 hoMask⟩
  cases haBot : a.wint.isBot
  · cases hbTop : b.wint.isTop
    · rcases hw with h | ⟨hbBot, h | ⟨haTop, hcov⟩⟩ <;> try simp_all
      exact WInt.arcCoversB_sound hbBot hbTop haBot haTop hcov hx.1
    · rcases hw with h | ⟨hbBot, _⟩ <;> simp_all [WInt.mem]
  · have := hx.1; simp [WInt.mem, haBot] at this

theorem LoopStepOp.absEval_sound {w : Nat} (op : LoopStepOp w) (a : AbsVal w) (x : BitVec w)
    (hx : a.mem x) : (op.absEval a).mem (op.eval x) := by
  cases op with
  | addConst c => exact ⟨WInt.mem_add hx.1 ((WInt.mem_const c c).mpr rfl), KnownBits.sound_add hx.2 (KnownBits.sound_const c)⟩
  | subConst c => exact ⟨WInt.mem_sub hx.1 ((WInt.mem_const c c).mpr rfl), KnownBits.sound_sub hx.2 (KnownBits.sound_const c)⟩
  | andConst c => exact ⟨WInt.mem_top _, KnownBits.sound_and hx.2 (KnownBits.sound_const c)⟩
  | orConst c => exact ⟨WInt.mem_top _, KnownBits.sound_or hx.2 (KnownBits.sound_const c)⟩
  | id => exact hx

theorem checkLoopInvCertB_sound {w : Nat} (cert : LoopInvCert w)
    (h : checkLoopInvCertB cert = true) (trace : Nat → BitVec w)
    (hinit : cert.initAbs.mem (trace 0))
    (hsteps : ∀ k, ∃ op ∈ cert.bodyOps, trace (k + 1) = op.eval (trace k)) :
    ∀ k, cert.invAbs.mem (trace k) ∧ cert.postAbs.mem (trace k) := by
  unfold checkLoopInvCertB at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, _⟩, hInitLe⟩, hBodyAll⟩, hPostLe⟩ := h
  have hInv : ∀ k, cert.invAbs.mem (trace k) := fun k => by
    induction k with
    | zero => exact AbsVal.leB_sound hInitLe hinit
    | succ k ih =>
      obtain ⟨op, hopMem, htr⟩ := hsteps k
      exact htr ▸ AbsVal.leB_sound (List.all_eq_true.mp hBodyAll op hopMem) (op.absEval_sound cert.invAbs (trace k) ih)
  exact fun k => ⟨hInv k, AbsVal.leB_sound hPostLe (hInv k)⟩

end AIRLean.IR.WTO
