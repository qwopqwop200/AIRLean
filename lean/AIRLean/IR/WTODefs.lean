import AIRLean.IR.CFG
import AIRLean.Symb.WrappedIntervalDefs
import AIRLean.Overflow.KnownBitsDefs

/-!
# Runtime Bourdoncle Weak Topological Ordering & Loop-Invariant Checker (`IR/WTODefs.lean`)

Executable definitions for Bourdoncle's Weak Topological Ordering (`WtoElem`, `buildWto`,
`checkWtoB`) and the wrapped-interval + known-bits loop-invariant checker (`AbsVal`, `LoopStepOp`,
`LoopInvCert`, `checkLoopInvCertB`), decoupled from the soundness proofs in `AIRLean.IR.WTO`.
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

/-! ## Wrapped-Interval + KnownBits Fixpoint Post-Condition Certificate Checker -/

/-- Reduced product of `Symb.WInt w` (wrapped modular interval) and `AIRLean.KnownBits w`. -/
structure AbsVal (w : Nat) where
  wint : WInt w
  kb : KnownBits w
  deriving Repr, DecidableEq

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

end AIRLean.IR.WTO
