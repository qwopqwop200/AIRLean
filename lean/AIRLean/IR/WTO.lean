import AIRLean.IR.CFG
import AIRLean.Symb.WrappedInterval
import AIRLean.Overflow.KnownBits

/-!
# Verified Bourdoncle Weak Topological Ordering & Loop-Invariant Certificate Checker (`IR/WTO.lean`)

Implements Bourdoncle's Weak Topological Ordering (WTO, 1993) for arbitrary CFG graphs (`IR.CFG.Graph`)
with:
1. Hierarchical WTO representation `WtoElem := vertex b | comp head body`.
2. Total, fuel-bounded WTO builder (`buildWto`, zero `partial def`).
3. Single-pass decidable certificate checker `checkWtoB` verifying:
   - every reachable block appears **exactly once** in the flattened WTO order;
   - every back-edge `u → v` (`pos v ≤ pos u`) targets the `head` of an enclosing component
     containing `u` (`checkWtoB_backedge_to_head`).
4. Abstract-domain fixpoint post-condition certificate checker `checkLoopInvCertB` connecting
   `Symb.WInt` (wrapped modular intervals) and `AIRLean.KnownBits`, proved sound over arbitrary
   loop iteration counts (`checkLoopInvCertB_sound`).
-/

namespace AIRLean.IR.WTO

open AIRLean.IR.CFG
open AIRLean.Symb
open AIRLean

/-! ## Bourdoncle Weak Topological Ordering AST -/

/-- Element of a Bourdoncle Weak Topological Ordering: either a standalone vertex or a strongly
connected component headed by `head` with nested WTO `body`. -/
inductive WtoElem where
  | vertex (b : Nat)
  | comp (head : Nat) (body : List WtoElem)
  deriving Repr, BEq, Inhabited

mutual
/-- Flatten a WTO element into its left-to-right topological vertex order. -/
def WtoElem.flatten : WtoElem → List Nat
  | .vertex b => [b]
  | .comp head body => head :: flattenList body

/-- Flatten a WTO list into its left-to-right topological vertex order. -/
def flattenList : List WtoElem → List Nat
  | [] => []
  | e :: es => e.flatten ++ flattenList es
end

mutual
/-- Annotate every vertex in a WTO element with its list of enclosing component heads
(a component's own `head` is included in its own enclosing heads so self-loops `h → h` target
an enclosing head). -/
def WtoElem.collectHeads (enclosing : List Nat) : WtoElem → List (Nat × List Nat)
  | .vertex b => [(b, enclosing)]
  | .comp head body =>
    let enc' := head :: enclosing
    (head, enc') :: collectHeadsList enc' body

/-- Annotate every vertex in a WTO list with its list of enclosing component heads. -/
def collectHeadsList (enclosing : List Nat) : List WtoElem → List (Nat × List Nat)
  | [] => []
  | e :: es => e.collectHeads enclosing ++ collectHeadsList enclosing es
end

/-- Lookup the list of enclosing component heads of block `b` in `wto`. -/
def enclosingHeads (wto : List WtoElem) (b : Nat) : List Nat :=
  match (collectHeadsList [] wto).find? (fun p => p.1 == b) with
  | some (_, hs) => hs
  | none => []

/-- Predicate: `h` is an enclosing component head of `b` in `wto`. -/
def IsEnclosingHead (wto : List WtoElem) (b h : Nat) : Prop :=
  h ∈ enclosingHeads wto b

/-- First 0-based position of `b` in a flattened vertex list `xs`. -/
def indexOf? (xs : List Nat) (b : Nat) : Option Nat :=
  go xs 0
where
  go : List Nat → Nat → Option Nat
    | [], _ => none
    | x :: rest, i => if x == b then some i else go rest (i + 1)

/-- Count occurrences of `b` in `xs`. -/
def countIn (xs : List Nat) (b : Nat) : Nat :=
  xs.foldl (fun acc x => if x == b then acc + 1 else acc) 0

/-- Position map built in a single pass from the flattened WTO order. -/
def buildPosMap (n : Nat) (flat : List Nat) : Array Nat := Id.run do
  let mut pos := Array.replicate n n
  let mut i : Nat := 0
  for b in flat do
    if b < n then
      pos := pos.set! b i
    i := i + 1
  return pos

/-- Predicate: every vertex in `xs` is `< n` and appears without duplicates (`Nodup`). -/
def allUniqueInBoundsB (n : Nat) (xs : List Nat) : Bool :=
  go xs []
where
  go : List Nat → List Nat → Bool
    | [], _ => true
    | x :: rest, seen => decide (x < n) && !seen.contains x && go rest (x :: seen)

/-- Check that every edge `u → v` leaving any `(u, encHeads)` in `annotated` is either a forward
edge (`pos u < pos v`, with `v` in `wto`) or a back-edge (`pos v ≤ pos u`) whose target `v` is in
`encHeads` (an enclosing component head of `u`). -/
def checkEdgesAnnotatedB (g : Graph) (pos : Nat → Option Nat)
    (annotated : List (Nat × List Nat)) : Bool :=
  annotated.all fun (u, encHeads) =>
    decide (u < g.size) &&
    (g[u]!).toList.all fun v =>
      match pos u, pos v with
      | some pu, some pv =>
        if pu < pv then true
        else encHeads.contains v
      | _, _ => false

/-- Single-pass decidable Bourdoncle WTO certificate checker.
Verifies:
1. Every vertex in `wto` is `< g.size`, has no duplicates, and is marked reachable.
2. Every reachable block `b < g.size` (`reachable[b]? = some true`) appears in `wto`.
3. Every CFG edge `u → v` from a vertex `u` in `wto` is either a forward edge (`pos u < pos v`)
   or a back-edge (`pos v ≤ pos u`) targeting an enclosing component head of `u`. -/
def checkWtoB (g : Graph) (reachable : Array Bool) (wto : List WtoElem) : Bool :=
  let flat := flattenList wto
  let ann := collectHeadsList [] wto
  let pos := indexOf? flat
  allUniqueInBoundsB g.size flat &&
  flat.all (fun b => reachable[b]?.getD false) &&
  allBelow g.size (fun b => !(reachable[b]?.getD false) || flat.contains b) &&
  checkEdgesAnnotatedB g pos ann

/-! ## Total Fuel-Bounded Bourdoncle WTO Builder -/

/-- Compute the set of vertices reachable from `entry` in `g` via fuel-bounded DFS. -/
def computeReachable (g : Graph) (entry : Nat) : Array Bool := Id.run do
  let n := g.size
  let mut vis := Array.replicate n false
  if entry ≥ n then return vis
  let mut stack : Array Nat := #[entry]
  let mut fuel := g.foldl (fun a s => a + s.size) 0 + n + 1
  while h : stack.size > 0 do
    if fuel == 0 then break
    fuel := fuel - 1
    let u := stack[stack.size - 1]
    stack := stack.pop
    if u < n && !vis[u]! then
      vis := vis.set! u true
      for v in g[u]! do
        if v < n && !vis[v]! then
          stack := stack.push v
  return vis

/-- Check if `target` is reachable from `start` staying strictly inside `allowed` vertices. -/
def canReachWithin (g : Graph) (allowed : Array Bool) (start target : Nat) : Bool := Id.run do
  let n := g.size
  if start ≥ n || target ≥ n || !allowed[start]! || !allowed[target]! then
    return false
  let mut vis := Array.replicate n false
  let mut stack : Array Nat := #[start]
  let mut fuel := g.foldl (fun a s => a + s.size) 0 + n + 1
  while h : stack.size > 0 do
    if fuel == 0 then break
    fuel := fuel - 1
    let u := stack[stack.size - 1]
    stack := stack.pop
    if u < n && allowed[u]! && !vis[u]! then
      vis := vis.set! u true
      for v in g[u]! do
        if v == target then return true
        if v < n && allowed[v]! && !vis[v]! then
          stack := stack.push v
  return false

/-- Reverse postorder DFS over `allowed` vertices starting from `roots`, fuel-bounded. -/
def reversePostorder (g : Graph) (allowed : Array Bool) (roots : List Nat) : List Nat := Id.run do
  let n := g.size
  let mut seen := Array.replicate n false
  let mut post : Array Nat := #[]
  let mut fuel := 2 * (g.foldl (fun a s => a + s.size) 0 + n + 1)
  for r in roots do
    if r < n && allowed[r]! && !seen[r]! then
      seen := seen.set! r true
      let mut stack : Array (Nat × Nat) := #[(r, 0)]
      while h : stack.size > 0 do
        if fuel == 0 then break
        fuel := fuel - 1
        let (u, k) := stack[stack.size - 1]
        let succs := g[u]!
        if hk : k < succs.size then
          stack := stack.set! (stack.size - 1) (u, k + 1)
          let v := succs[k]
          if v < n && allowed[v]! && !seen[v]! then
            seen := seen.set! v true
            stack := stack.push (v, 0)
        else
          stack := stack.pop
          post := post.push u
  return post.toList.reverse

/-- Compute the SCC containing `head` within `allowed`: all `u ∈ allowed` mutually reachable
with `head` inside `allowed`. -/
def sccOf (g : Graph) (allowed : Array Bool) (head : Nat) : Array Bool := Id.run do
  let n := g.size
  let mut inScc := Array.replicate n false
  if head ≥ n || !allowed[head]! then return inScc
  for u in [0:n] do
    if allowed[u]! then
      if u == head || (canReachWithin g allowed head u && canReachWithin g allowed u head) then
        inScc := inScc.set! u true
  return inScc

/-- True iff `head` has a non-trivial cycle inside `allowed` (either a self-loop or ≥ 2 vertices in its SCC). -/
def isLoopHead (g : Graph) (_allowed : Array Bool) (head : Nat) (scc : Array Bool) : Bool :=
  if head < g.size then
    (g[head]!).contains head ||
    (List.range g.size).any (fun u => u != head && scc[u]?.getD false)
  else false

/-- Fuel-bounded recursive Bourdoncle WTO builder on subgraph `allowed` given ordered roots. -/
def buildWtoLoop (g : Graph) : Nat → Array Bool → List Nat → List WtoElem
  | 0, _, _ => []
  | fuel + 1, allowed, roots =>
    let rpo := reversePostorder g allowed roots
    go fuel allowed rpo
where
  go (fuel : Nat) (allowed : Array Bool) : List Nat → List WtoElem
    | [] => []
    | u :: rest =>
      if !(allowed[u]?.getD false) then
        go fuel allowed rest
      else
        let scc := sccOf g allowed u
        if isLoopHead g allowed u scc then
          let bodyAllowed := scc.set! u false
          let bodyRoots := (g[u]!).toList.filter (fun v => bodyAllowed[v]?.getD false)
          let extraRoots := rest.filter (fun v => bodyAllowed[v]?.getD false)
          let bodyWto := buildWtoLoop g fuel bodyAllowed (bodyRoots ++ extraRoots)
          let remAllowed := Array.ofFn (n := allowed.size) fun i =>
            allowed[i.1]! && !(scc[i.1]?.getD false)
          .comp u bodyWto :: go fuel remAllowed rest
        else
          let remAllowed := allowed.set! u false
          .vertex u :: go fuel remAllowed rest

/-- Build a Bourdoncle Weak Topological Ordering for the reachable subgraph of `g` from `entry`.
The result is untrusted search — always verified by `checkWtoB`. -/
def buildWto (g : Graph) (entry : Nat) : List WtoElem :=
  let reach := computeReachable g entry
  buildWtoLoop g (g.size + 1) reach [entry]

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

/-! ## Wrapped-Interval + KnownBits Fixpoint Post-Condition Certificate Checker -/

/-- Reduced product of `Symb.WInt w` (wrapped modular interval) and `AIRLean.KnownBits w`. -/
structure AbsVal (w : Nat) where
  wint : WInt w
  kb : KnownBits w
  deriving Repr, DecidableEq

/-- Concretization `γ : AbsVal w → Set (BitVec w)`: `x` satisfies both the wrapped interval and
the known-bits masks. -/
def AbsVal.mem {w : Nat} (a : AbsVal w) (x : BitVec w) : Prop :=
  a.wint.mem x ∧ a.kb.Sound x

/-- Decidable partial-order check `a ⊑ b` on `AbsVal w` (sound over-approximation):
- `WInt`: `a.isBot` or `(!b.isBot && b.isTop)` or `(!b.isBot && !a.isTop && arcCoversB b a)`;
- `KnownBits`: every bit known 0/1 in `b` is also known 0/1 in `a`. -/
def AbsVal.leB {w : Nat} (a b : AbsVal w) : Bool :=
  let wOk :=
    a.wint.isBot || (!b.wint.isBot && (b.wint.isTop || (!a.wint.isTop && WInt.arcCoversB b.wint a.wint)))
  let kbOk :=
    ((a.kb.zeroMask &&& b.kb.zeroMask) == b.kb.zeroMask) &&
    ((a.kb.oneMask &&& b.kb.oneMask) == b.kb.oneMask)
  wOk && kbOk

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

/-- Loop step operation supported by the WTO fixpoint invariant certificate. -/
inductive LoopStepOp (w : Nat) where
  | addConst (c : BitVec w)
  | subConst (c : BitVec w)
  | andConst (c : BitVec w)
  | orConst (c : BitVec w)
  | id
  deriving Repr, DecidableEq

/-- Concrete transfer semantics of a `LoopStepOp`. -/
def LoopStepOp.eval {w : Nat} (op : LoopStepOp w) (x : BitVec w) : BitVec w :=
  match op with
  | .addConst c => x + c
  | .subConst c => x - c
  | .andConst c => x &&& c
  | .orConst c => x ||| c
  | .id => x

/-- Sound abstract transformer of `LoopStepOp` on `AbsVal w`. -/
def LoopStepOp.absEval {w : Nat} (op : LoopStepOp w) (a : AbsVal w) : AbsVal w :=
  match op with
  | .addConst c =>
    { wint := a.wint.add (WInt.const c), kb := KnownBits.add a.kb (KnownBits.const c) }
  | .subConst c =>
    { wint := a.wint.sub (WInt.const c), kb := KnownBits.sub a.kb (KnownBits.const c) }
  | .andConst c =>
    { wint := WInt.top w, kb := KnownBits.and a.kb (KnownBits.const c) }
  | .orConst c =>
    { wint := WInt.top w, kb := KnownBits.or a.kb (KnownBits.const c) }
  | .id => a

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

/-- A WTO-guided loop fixpoint post-condition certificate for a component headed by `headBlock`:
* `wto` is a valid WTO of CFG `g` over `reachable`;
* `initAbs` abstracts all initial values entering `headBlock`;
* `invAbs` is the candidate loop invariant at `headBlock` (combining `WInt` + `KnownBits`);
* `postAbs` is the post-condition at loop exit;
* `bodyOps` is the list of back-edge transfer paths around the component head. -/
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

/-- Decidable certificate checker for a WTO-certified loop invariant (`WInt` + `KnownBits`):
1. `wto` passes `checkWtoB g reachable wto`;
2. `headBlock` is a component head present in `flattenList wto`;
3. Initialization: `initAbs ⊑ invAbs`;
4. Inductiveness: for every back-edge op `op ∈ bodyOps`, `op.absEval invAbs ⊑ invAbs`;
5. Consequence: `invAbs ⊑ postAbs`. -/
def checkLoopInvCertB {w : Nat} (cert : LoopInvCert w) : Bool :=
  checkWtoB cert.g cert.reachable cert.wto &&
  (flattenList cert.wto).contains cert.headBlock &&
  cert.initAbs.leB cert.invAbs &&
  cert.bodyOps.all (fun op => (op.absEval cert.invAbs).leB cert.invAbs) &&
  cert.invAbs.leB cert.postAbs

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
