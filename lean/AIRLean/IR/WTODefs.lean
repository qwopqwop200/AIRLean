import AIRLean.IR.CFG

/-!
# Runtime Bourdoncle Weak Topological Ordering (`IR/WTODefs.lean`)
-/

namespace AIRLean.IR.WTO
open AIRLean.IR.CFG

inductive WtoElem where
  | vertex (b : Nat)
  | comp (head : Nat) (body : List WtoElem)
  deriving Repr, BEq, Inhabited

mutual
def WtoElem.flatten : WtoElem → List Nat
  | .vertex b => [b]
  | .comp head body => head :: flattenList body

def flattenList : List WtoElem → List Nat
  | [] => []
  | e :: es => e.flatten ++ flattenList es
end

mutual
def WtoElem.collectHeads (enclosing : List Nat) : WtoElem → List (Nat × List Nat)
  | .vertex b => [(b, enclosing)]
  | .comp head body => let enc' := head :: enclosing; (head, enc') :: collectHeadsList enc' body

def collectHeadsList (enclosing : List Nat) : List WtoElem → List (Nat × List Nat)
  | [] => []
  | e :: es => e.collectHeads enclosing ++ collectHeadsList enclosing es
end

def enclosingHeads (wto : List WtoElem) (b : Nat) : List Nat :=
  ((collectHeadsList [] wto).find? (·.1 == b)).map (·.2) |>.getD []

def indexOf? (xs : List Nat) (b : Nat) : Option Nat := go xs 0
where
  go : List Nat → Nat → Option Nat
    | [], _ => none
    | x :: rest, i => if x == b then some i else go rest (i + 1)

def allUniqueInBoundsB (n : Nat) (xs : List Nat) : Bool := go xs []
where
  go : List Nat → List Nat → Bool
    | [], _ => true
    | x :: rest, seen => decide (x < n) && !seen.contains x && go rest (x :: seen)

def checkEdgesAnnotatedB (g : Graph) (pos : Nat → Option Nat)
    (annotated : List (Nat × List Nat)) : Bool :=
  annotated.all fun (u, encHeads) =>
    decide (u < g.size) &&
    (g[u]!).toList.all fun v =>
      match pos u, pos v with
      | some pu, some pv => if pu < pv then true else encHeads.contains v
      | _, _ => false

def checkWtoB (g : Graph) (reachable : Array Bool) (wto : List WtoElem) : Bool :=
  let flat := flattenList wto
  allUniqueInBoundsB g.size flat &&
  flat.all (fun b => reachable[b]?.getD false) &&
  allBelow g.size (fun b => !(reachable[b]?.getD false) || flat.contains b) &&
  checkEdgesAnnotatedB g (indexOf? flat) (collectHeadsList [] wto)

private def dfsWithin (g : Graph) (allowed : Option (Array Bool)) (start : Nat)
    (stopAt : Option Nat := none) : Array Bool × Bool := Id.run do
  let n := g.size
  let ok (u : Nat) := u < n && match allowed with | some a => a[u]! | none => true
  let mut vis := Array.replicate n false
  if !ok start then return (vis, false)
  if let some t := stopAt then if !ok t then return (vis, false)
  let mut stack : Array Nat := #[start]
  let mut fuel := g.foldl (fun a s => a + s.size) 0 + n + 1
  while h : stack.size > 0 do
    if fuel == 0 then break
    fuel := fuel - 1
    let u := stack[stack.size - 1]; stack := stack.pop
    if ok u && !vis[u]! then
      vis := vis.set! u true
      for v in g[u]! do
        if stopAt == some v then return (vis, true)
        if ok v && !vis[v]! then stack := stack.push v
  return (vis, false)

def computeReachable (g : Graph) (entry : Nat) : Array Bool := (dfsWithin g none entry).1

def canReachWithin (g : Graph) (allowed : Array Bool) (start target : Nat) : Bool :=
  (dfsWithin g (some allowed) start (some target)).2

def reversePostorder (g : Graph) (allowed : Array Bool) (roots : List Nat) : List Nat := Id.run do
  let n := g.size
  let mut seen := Array.replicate n false; let mut post : Array Nat := #[]
  let mut fuel := 2 * (g.foldl (fun a s => a + s.size) 0 + n + 1)
  for r in roots do
    if r < n && allowed[r]! && !seen[r]! then
      seen := seen.set! r true
      let mut stack : Array (Nat × Nat) := #[(r, 0)]
      while h : stack.size > 0 do
        if fuel == 0 then break
        fuel := fuel - 1
        let (u, k) := stack[stack.size - 1]; let succs := g[u]!
        if hk : k < succs.size then
          stack := stack.set! (stack.size - 1) (u, k + 1)
          let v := succs[k]
          if v < n && allowed[v]! && !seen[v]! then seen := seen.set! v true; stack := stack.push (v, 0)
        else stack := stack.pop; post := post.push u
  return post.toList.reverse

def sccOf (g : Graph) (allowed : Array Bool) (head : Nat) : Array Bool := Id.run do
  let n := g.size; let mut inScc := Array.replicate n false
  if head ≥ n || !allowed[head]! then return inScc
  for u in [0:n] do
    if allowed[u]! && (u == head || (canReachWithin g allowed head u && canReachWithin g allowed u head)) then
      inScc := inScc.set! u true
  return inScc

def isLoopHead (g : Graph) (_allowed : Array Bool) (head : Nat) (scc : Array Bool) : Bool :=
  head < g.size && ((g[head]!).contains head || (List.range g.size).any fun u => u != head && scc[u]?.getD false)

def buildWtoLoop (g : Graph) : Nat → Array Bool → List Nat → List WtoElem
  | 0, _, _ => []
  | fuel + 1, allowed, roots => go fuel allowed (reversePostorder g allowed roots)
where
  go (fuel : Nat) (allowed : Array Bool) : List Nat → List WtoElem
    | [] => []
    | u :: rest =>
      if !(allowed[u]?.getD false) then go fuel allowed rest
      else
        let scc := sccOf g allowed u
        if isLoopHead g allowed u scc then
          let bodyAllowed := scc.set! u false
          let bodyRoots := ((g[u]!).toList ++ rest).filter fun v => bodyAllowed[v]?.getD false
          let bodyWto := buildWtoLoop g fuel bodyAllowed bodyRoots
          let remAllowed := Array.ofFn (n := allowed.size) fun i => allowed[i.1]! && !(scc[i.1]?.getD false)
          .comp u bodyWto :: go fuel remAllowed rest
        else .vertex u :: go fuel (allowed.set! u false) rest

def buildWto (g : Graph) (entry : Nat) : List WtoElem :=
  buildWtoLoop g (g.size + 1) (computeReachable g entry) [entry]

end AIRLean.IR.WTO
