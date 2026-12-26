import AIRLean.IR.Syntax
import Std.Data.HashMap

/-!
# Control-flow graphs, post-dominators and branch regions
-/

namespace AIRLean.IR.CFG
open AIRLean.IR

/-- Successors of each block, by index. -/
abbrev Graph := Array (Array Nat)

/-- `x < n` and `p x` for all of them, as a loop. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := go 0 n
where
  go (x : Nat) : Nat → Bool
    | 0 => true
    | k + 1 => p x && go (x + 1) k

theorem allBelow_go (p : Nat → Bool) : ∀ k x,
    allBelow.go p x k = true ↔ ∀ y, x ≤ y → y < x + k → p y = true := by
  intro k; induction k with
  | zero => intro x; simp [allBelow.go]; omega
  | succ k ih =>
    intro x; simp only [allBelow.go, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h0, h⟩ y h1 h2 => if hy : y = x then hy ▸ h0 else h y (by omega) (by omega),
      fun h => ⟨h x (Nat.le_refl _) (by omega), fun y h1 h2 => h y (by omega) (by omega)⟩⟩

theorem allBelow_iff (n : Nat) (p : Nat → Bool) : allBelow n p = true ↔ ∀ x < n, p x = true := by
  simp only [allBelow, allBelow_go]; exact ⟨fun h x hx => h x (Nat.zero_le _) (by omega), fun h y _ hy => h y (by omega)⟩

/-- Region `inR` with junction `J` covers everything controlled by the branch at `bb`. -/
def Closed (succ : Nat → List Nat) (exits : Nat → Bool) (bb : Nat) (inR : Nat → Bool)
    (J : Option Nat) : Prop :=
  (∀ t ∈ succ bb, inR t = true ∨ J = some t) ∧
  ∀ x, inR x = true → (∀ t ∈ succ x, inR t = true ∨ J = some t) ∧ (J.isSome → exits x = false)

/-- Decidable check of `Closed` for a function of `n` blocks. -/
def closedB (n : Nat) (succ : Nat → List Nat) (exits : Nat → Bool) (bb : Nat) (inR : Nat → Bool)
    (J : Option Nat) : Bool :=
  let ok := fun t => inR t || J == some t
  (succ bb).all ok && allBelow n fun x => !inR x || ((succ x).all ok && (J.isNone || !exits x))

theorem closedB_iff {n : Nat} {succ : Nat → List Nat} {exits : Nat → Bool} {bb : Nat}
    {inR : Nat → Bool} {J : Option Nat} (hn : ∀ x, n ≤ x → succ x = [] ∧ exits x = false) :
    closedB n succ exits bb inR J = true ↔ Closed succ exits bb inR J := by
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, allBelow_iff, Closed]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun x hx => ?_⟩
    by_cases hxn : x < n
    · have h := h2 x hxn; simp only [hx, Bool.not_true, Bool.false_eq_true, false_or] at h
      exact ⟨h.1, fun hJ => by cases J <;> simp_all⟩
    · have := hn x (by omega); exact ⟨by simp [this.1], fun _ => this.2⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun x _ => ?_⟩
    cases hx : inR x
    · simp
    · have h := h2 x hx; simp only [Bool.not_true, Bool.false_eq_true, false_or]
      exact ⟨h.1, by cases J <;> simp_all⟩

/-- Index of each block label. -/
def labelIndex (f : Function) : Std.HashMap String Nat := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for h : i in [0:f.blocks.size] do m := m.insert f.blocks[i].label i
  return m

/-- Successor labels of a terminator. -/
def termTargets : Op → List String
  | .br t => [t] | .condbr _ t f => [t, f] | .switch _ d cs => d :: cs.map (·.2) | _ => []

/-- The successor graph of a function; `none` if a branch names an unknown label. -/
def graph (f : Function) : Option Graph := do
  let ix := labelIndex f
  let mut g : Graph := #[]
  for b in f.blocks do
    let ts := (b.instrs.back?.map (termTargets ·.op)).getD []
    let mut out : Array Nat := #[]
    for t in ts do out := out.push (← ix.get? t)
    g := g.push out
  return g

/-- Blocks whose terminator returns (`ret`). -/
def exits (f : Function) : Array Bool :=
  f.blocks.map fun b => b.instrs.back?.any fun i => i.op matches .ret _

/-- `ipdom[b]`: immediate post-dominator of block `b` (Cooper-Harvey-Kennedy on reverse graph). -/
def ipdoms (g : Graph) : Array (Option Nat) := Id.run do
  let n := g.size
  let mut rsucc : Array (Array Nat) := Array.replicate (n + 1) #[]
  for h : x in [0:n] do
    let ss := g[x]
    if ss.isEmpty then rsucc := rsucc.modify n (·.push x)
    for t in ss do if t < n then rsucc := rsucc.modify t (·.push x)
  let mut seen := (Array.replicate (n + 1) false).set! n true
  let mut post : Array Nat := #[]
  let mut stack : Array (Nat × Nat) := #[(n, 0)]
  let mut fuel := 2 * (n + 1) + g.foldl (fun a s => a + s.size) 0 + 1
  while h : stack.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let (x, k) := stack[stack.size - 1]; let ps := rsucc[x]!
    if hk : k < ps.size then
      stack := stack.set! (stack.size - 1) (x, k + 1)
      let y := ps[k]
      if !seen[y]! then seen := seen.set! y true; stack := stack.push (y, 0)
    else stack := stack.pop; post := post.push x
  let mut num := Array.replicate (n + 1) (n + 1)
  for h : i in [0:post.size] do num := num.set! post[i] i
  let undef := n + 1
  let mut dom := (Array.replicate (n + 1) undef).set! n n
  let mut changed := true; let mut rounds := n + 3
  while changed && rounds > 0 do
    changed := false; rounds := rounds - 1
    for h : j in [0:post.size] do
      let x := post[post.size - 1 - j]!
      if x == n then continue
      let mut nd := undef
      let ss := g[x]!
      for p in (if ss.isEmpty then #[n] else ss) do
        if p ≤ n && dom[p]! != undef then
          if nd == undef then nd := p
          else
            let mut a := p; let mut b := nd; let mut f := 2 * (n + 1) + 2
            while a != b && f > 0 do
              f := f - 1
              while num[a]! < num[b]! && f > 0 do f := f - 1; a := dom[a]!
              while num[b]! < num[a]! && f > 0 do f := f - 1; b := dom[b]!
            nd := a
      if nd != undef && dom[x]! != nd then dom := dom.set! x nd; changed := true
  return (Array.range n).map fun x => let d := dom[x]!; if d < n then some d else none

/-- Blocks reachable from `bb`'s successors without passing junction `J`. -/
def region (g : Graph) (bb : Nat) (J : Option Nat) : Array Bool := Id.run do
  let n := g.size
  let mut inR := Array.replicate n false
  let mut stack : Array Nat := (g[bb]?.getD #[]).filter (some · != J)
  let mut fuel := g.foldl (fun a s => a + s.size) 0 + n + 1
  while h : stack.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := stack[stack.size - 1]; stack := stack.pop
    if x < n && !inR[x]! then
      inR := inR.set! x true
      for t in g[x]! do
        if some t != J && t < n && !inR[t]! then stack := stack.push t
  return inR

/-- Region and junction of every block, each checked closed (`closedB`). -/
def regions (g : Graph) (ex : Array Bool) : Array (Array Bool × Option Nat) := Id.run do
  let n := g.size; let ip := ipdoms g; let all := Array.replicate n true
  let succ x := (g[x]?.getD #[]).toList
  let exf x := ex[x]?.getD false
  return (Array.range n).map fun bb =>
    let J := ip[bb]!; let r := region g bb J
    if (g[bb]!).size ≥ 2 && closedB n succ exf bb (fun x => r[x]?.getD false) J then (r, J)
    else (all, none)

theorem trivial_closed (succ : Nat → List Nat) (exits : Nat → Bool) (bb : Nat) :
    Closed succ exits bb (fun _ => true) none := by
  simp [Closed]

end AIRLean.IR.CFG
