import AIRLean.IR.Syntax
import Std.Data.HashMap

/-!
# Control-flow graphs, post-dominators and branch regions

The hybrid taint monitor (`AIRLean.Sem.Shadow`, proved in `AIRLean.TaintNIFull`) needs, for each
block ending in a branch, the *region* the branch controls and the *junction* where the path
taint ends: as in `tests/sem_ref/compile.py` (`compute_ipdom`, `FnCompiler.region`), the junction
is the immediate post-dominator and the region is every block reachable from the branch's
successors without passing it.

The post-dominator computation is untrusted search: soundness needs only that the region is
*closed* (`Closed`): every successor of the branch block and of every region block is in the
region or is the junction, and no region block returns when there is a junction. `closedB`
checks that and is proved equal to it (`closedB_iff`); a region that fails the check is
replaced by the trivial closed one (every block, no junction), which only costs precision.

Blocks are numbered by their position in `Function.blocks`; the virtual exit is not a block.
-/

namespace AIRLean.IR.CFG
open AIRLean.IR

/-- Successors of each block, by index. -/
abbrev Graph := Array (Array Nat)

/-- `x < n` and `p x` for all of them, as a loop. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  go 0 (n - 0)
where
  go (x : Nat) : Nat → Bool
    | 0 => true
    | k + 1 => p x && go (x + 1) k

theorem allBelow_go (p : Nat → Bool) : ∀ k x,
    allBelow.go p x k = true ↔ ∀ y, x ≤ y → y < x + k → p y = true := by
  intro k
  induction k with
  | zero => intro x; simp [allBelow.go]; intro y h1 h2; omega
  | succ k ih =>
    intro x
    simp only [allBelow.go, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h⟩ y h1 h2
      by_cases hy : y = x
      · subst hy; exact h0
      · exact h y (by omega) (by omega)
    · intro h
      exact ⟨h x (Nat.le_refl _) (by omega), fun y h1 h2 => h y (by omega) (by omega)⟩

theorem allBelow_iff (n : Nat) (p : Nat → Bool) : allBelow n p = true ↔ ∀ x < n, p x = true := by
  simp only [allBelow, Nat.sub_zero, allBelow_go]
  exact ⟨fun h x hx => h x (Nat.zero_le _) (by omega), fun h y _ hy => h y (by omega)⟩

/-! ## Closed regions -/

/-- The region `inR` with junction `J` (none: the function's end) covers everything the branch at
the end of block `bb` controls: no path from the branch leaves the region except through `J`, and
with a junction no region block returns (`exits`). -/
def Closed (succ : Nat → List Nat) (exits : Nat → Bool) (bb : Nat) (inR : Nat → Bool)
    (J : Option Nat) : Prop :=
  (∀ t ∈ succ bb, inR t = true ∨ J = some t) ∧
  ∀ x, inR x = true → (∀ t ∈ succ x, inR t = true ∨ J = some t) ∧ (J.isSome → exits x = false)

/-- The check of `Closed` for a function of `n` blocks (blocks `≥ n` have no successors and do
not return). -/
def closedB (n : Nat) (succ : Nat → List Nat) (exits : Nat → Bool) (bb : Nat) (inR : Nat → Bool)
    (J : Option Nat) : Bool :=
  let ok := fun t => inR t || J == some t
  (succ bb).all ok &&
    allBelow n fun x => !inR x || ((succ x).all ok && (J.isNone || !exits x))

theorem closedB_iff {n : Nat} {succ : Nat → List Nat} {exits : Nat → Bool} {bb : Nat}
    {inR : Nat → Bool} {J : Option Nat} (hn : ∀ x, n ≤ x → succ x = [] ∧ exits x = false) :
    closedB n succ exits bb inR J = true ↔ Closed succ exits bb inR J := by
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    allBelow_iff, Closed]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    by_cases hxn : x < n
    · have := h2 x hxn
      simp only [hx, Bool.not_true, Bool.false_eq_true, false_or] at this
      refine ⟨this.1, fun hJ => ?_⟩
      cases hJ' : J
      · simp [hJ'] at hJ
      · simpa [hJ'] using this.2
    · have := hn x (by omega)
      exact ⟨by simp [this.1], fun _ => this.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x _ => ?_⟩
    cases hx : inR x
    · simp
    · have := h2 x hx
      simp only [Bool.not_true, Bool.false_eq_true, false_or]
      refine ⟨this.1, ?_⟩
      cases hJ : J
      · simp
      · simp [this.2 (by simp [hJ])]

/-! ## Graphs of AIR functions -/

/-- Index of each block label. -/
def labelIndex (f : Function) : Std.HashMap String Nat := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for h : i in [0:f.blocks.size] do
    m := m.insert f.blocks[i].label i
  return m

/-- Successor labels of a terminator (as `FnCompiler.succs`). -/
def termTargets : Op → List String
  | .br t => [t]
  | .condbr _ t f => [t, f]
  | .switch _ d cs => d :: cs.map (·.2)
  | _ => []

/-- The successor graph of a function; `none` if a branch names a label that is not a block
(the parser should have rejected it). -/
def graph (f : Function) : Option Graph := do
  let ix := labelIndex f
  let mut g : Graph := #[]
  for b in f.blocks do
    let ts := match b.instrs.back? with
      | some i => termTargets i.op
      | none => []
    let mut out : Array Nat := #[]
    for t in ts do
      out := out.push (← ix.get? t)
    g := g.push out
  return g

/-- Blocks whose terminator returns (`ret`); `unreachable` is a fault, not a return. -/
def exits (f : Function) : Array Bool :=
  f.blocks.map fun b => match b.instrs.back? with
    | some i => match i.op with | .ret _ => true | _ => false
    | none => false

/-! ## Immediate post-dominators

Cooper, Harvey and Kennedy, "A simple, fast dominance algorithm" (2001), on the reverse graph
with a virtual exit `n` whose reverse successors are the blocks without successors (as
`tests/sem_ref/compile.py`'s `succ2`). A block that cannot reach the exit has no immediate post-dominator. -/

/-- `ipdom[b]`: the immediate post-dominator of block `b`, `none` for the function's exit (or no
path to it). -/
def ipdoms (g : Graph) : Array (Option Nat) := Id.run do
  let n := g.size
  -- reverse edges: rpred[x] = CFG successors of x, or the exit
  let mut rsucc : Array (Array Nat) := Array.replicate (n + 1) #[]   -- CFG predecessors
  for h : x in [0:n] do
    let ss := g[x]
    if ss.isEmpty then
      rsucc := rsucc.modify n (·.push x)
    for t in ss do
      if t < n then rsucc := rsucc.modify t (·.push x)
  -- postorder of the reverse graph from the exit (iterative DFS)
  let mut seen := Array.replicate (n + 1) false
  let mut post : Array Nat := #[]
  let mut stack : Array (Nat × Nat) := #[(n, 0)]
  seen := seen.set! n true
  let mut fuel := 2 * (n + 1) + g.foldl (fun a s => a + s.size) 0 + 1
  while h : stack.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let (x, k) := stack[stack.size - 1]
    let ps := rsucc[x]!
    if hk : k < ps.size then
      stack := stack.set! (stack.size - 1) (x, k + 1)
      let y := ps[k]
      if !seen[y]! then
        seen := seen.set! y true
        stack := stack.push (y, 0)
    else
      stack := stack.pop
      post := post.push x
  let mut num := Array.replicate (n + 1) (n + 1)   -- postorder number; n + 1: not reached
  for h : i in [0:post.size] do
    num := num.set! post[i] i
  let undef := n + 1
  let mut dom := Array.replicate (n + 1) undef
  dom := dom.set! n n
  let mut changed := true
  let mut rounds := n + 3
  while changed && rounds > 0 do
    changed := false
    rounds := rounds - 1
    -- reverse postorder, skipping the exit (last in postorder)
    for h : j in [0:post.size] do
      let x := post[post.size - 1 - j]!
      if x == n then continue
      let mut nd := undef
      for p in (if x < n then g[x]! else #[]) ++ (if g[x]!.isEmpty then #[n] else #[]) do
        if p ≤ n && dom[p]! != undef then
          if nd == undef then nd := p
          else
            -- intersect
            let mut a := p
            let mut b := nd
            let mut f := 2 * (n + 1) + 2
            while a != b && f > 0 do
              f := f - 1
              while num[a]! < num[b]! && f > 0 do
                f := f - 1
                a := dom[a]!
              while num[b]! < num[a]! && f > 0 do
                f := f - 1
                b := dom[b]!
            nd := a
      if nd != undef && dom[x]! != nd then
        dom := dom.set! x nd
        changed := true
  return (Array.range n).map fun x =>
    let d := dom[x]!
    if d < n then some d else none

/-- The region a branch at the end of `bb` controls: blocks reachable from its successors
without passing the junction `J` (`FnCompiler.region`). -/
def region (g : Graph) (bb : Nat) (J : Option Nat) : Array Bool := Id.run do
  let n := g.size
  let mut inR := Array.replicate n false
  let mut stack : Array Nat := (g[bb]?.getD #[]).filter (some · != J)
  let mut fuel := g.foldl (fun a s => a + s.size) 0 + n + 1
  while h : stack.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := stack[stack.size - 1]
    stack := stack.pop
    if x < n && !inR[x]! then
      inR := inR.set! x true
      for t in g[x]! do
        if some t != J && t < n && !inR[t]! then stack := stack.push t
  return inR

/-- Region and junction of every block, each checked closed (`closedB`); a block without a
conditional branch, or whose region fails the check, gets the trivial region (every block, no
junction), which is closed. -/
def regions (g : Graph) (ex : Array Bool) : Array (Array Bool × Option Nat) := Id.run do
  let n := g.size
  let ip := ipdoms g
  let succ := fun x => (g[x]?.getD #[]).toList
  let exf := fun x => ex[x]?.getD false
  let all := Array.replicate n true
  let mut out := #[]
  for bb in [0:n] do
    let J := ip[bb]!
    let r := region g bb J
    if (g[bb]!).size ≥ 2 && closedB n succ exf bb (fun x => r[x]?.getD false) J then
      out := out.push (r, J)
    else
      out := out.push (all, none)
  return out

theorem trivial_closed (succ : Nat → List Nat) (exits : Nat → Bool) (bb : Nat) :
    Closed succ exits bb (fun _ => true) none := by
  simp [Closed]

end AIRLean.IR.CFG
