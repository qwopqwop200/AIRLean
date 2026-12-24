/-!
# Difference-Bound Constraint Negative-Cycle UNSAT Checker (`Symb/DiffBound.lean`)

UPPAAL / Muntac-style certified difference-bound matrix (DBM) negative-cycle UNSAT checker over
integer difference constraints `env lhs - env rhs ≤ bound`:

* **Trusted checker**: `checkNegCycleB (cs : Array DiffConstraint) (cert : DiffCycleCert) : Bool`
  verifies that `cert` is a non-empty list of valid indices into `cs` whose consecutive endpoints
  chain (`cs[i].rhs == cs[j].lhs`), whose endpoints close into a cycle (`last.rhs == first.lhs`),
  and whose total bound sum is strictly negative (`< 0`).
* **Soundness theorem (`checkNegCycleB_unsat`)**: whenever `checkNegCycleB cs cert = true`, no
  valuation `env : Nat → Int` can simultaneously satisfy every constraint in `cs`.
* **Untrusted search (`findNegCycle?`)**: total, fuel-bounded Bellman-Ford negative-cycle search
  (zero `partial def`) whose candidate cycle is verified by `checkNegCycleB`, giving a certified
  UNSAT proof via `findNegCycle?_unsat`.
-/

namespace AIRLean.Symb

/-- An integer difference constraint representing `env lhs - env rhs ≤ bound`. -/
structure DiffConstraint where
  lhs : Nat
  rhs : Nat
  bound : Int
  deriving DecidableEq, Repr, BEq

/-- Semantics of a single difference constraint under valuation `env`. -/
def DiffConstraint.sat (env : Nat → Int) (c : DiffConstraint) : Prop :=
  env c.lhs - env c.rhs ≤ c.bound

/-- A negative-cycle certificate: a finite list of edge indices into the constraint array
    forming a closed chain `v_0 -> v_1 -> ... -> v_k = v_0`. -/
abbrev DiffCycleCert := List Nat

/-- Walk a list of constraint indices starting at variable `cur` with accumulated weight `acc`.
    Checks every index is in range and chains `c.lhs == cur`, returning `some (endVar, total)`
    on success or `none` if any index is out of bounds or disconnected. -/
def checkChain (cs : Array DiffConstraint) (cur : Nat) (acc : Int) :
    List Nat → Option (Nat × Int)
  | [] => some (cur, acc)
  | idx :: rest =>
    if h : idx < cs.size then
      let c := cs[idx]
      if c.lhs == cur then
        checkChain cs c.rhs (acc + c.bound) rest
      else
        none
    else
      none

/-- Total decidable negative-cycle checker for integer difference constraints.
    Accepts `cert` iff `cert` is non-empty, every index is in range of `cs`, consecutive edges
    chain (`cs[i].rhs == cs[j].lhs`), the last edge closes back to the first edge's `lhs`,
    and the sum of edge bounds is strictly `< 0`. -/
def checkNegCycleB (cs : Array DiffConstraint) (cert : DiffCycleCert) : Bool :=
  match cert with
  | [] => false
  | idx :: rest =>
    if h : idx < cs.size then
      let c0 := cs[idx]
      match checkChain cs c0.rhs c0.bound rest with
      | some (endVar, total) => endVar == c0.lhs && decide (total < 0)
      | none => false
    else
      false

/-- Telescoping bound along any valid chain of difference constraints. -/
theorem checkChain_sound (cs : Array DiffConstraint) (env : Nat → Int)
    (hsat : ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound) :
    ∀ (idxs : List Nat) (cur : Nat) (acc : Int) (endVar : Nat) (total : Int),
      checkChain cs cur acc idxs = some (endVar, total) →
      env cur - env endVar ≤ total - acc := by
  intro idxs
  induction idxs with
  | nil =>
    intro cur acc endVar total h
    simp only [checkChain, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    omega
  | cons idx rest ih =>
    intro cur acc endVar total h
    simp only [checkChain] at h
    split at h
    · next hlt =>
      split at h
      · next hEq =>
        have hCur : cs[idx].lhs = cur := beq_iff_eq.mp hEq
        have hMem : cs[idx] ∈ cs.toList := Array.getElem_mem_toList hlt
        have hEdge : env cs[idx].lhs - env cs[idx].rhs ≤ cs[idx].bound := hsat _ hMem
        have hRest := ih cs[idx].rhs (acc + cs[idx].bound) endVar total h
        rw [hCur] at hEdge
        omega
      · cases h
    · cases h

/-- **Soundness of the DBM negative-cycle checker**:
    if `checkNegCycleB cs cert = true`, then no valuation `env : Nat → Int` satisfies all
    constraints in `cs`. -/
theorem checkNegCycleB_unsat (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : checkNegCycleB cs cert = true) :
    ¬ ∃ env : Nat → Int, ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound := by
  rintro ⟨env, hsat⟩
  cases cert with
  | nil =>
    simp [checkNegCycleB] at h
  | cons idx rest =>
    simp only [checkNegCycleB] at h
    split at h
    · next hlt =>
      have hMem0 : cs[idx] ∈ cs.toList := Array.getElem_mem_toList hlt
      have hEdge0 : env cs[idx].lhs - env cs[idx].rhs ≤ cs[idx].bound := hsat _ hMem0
      cases hChain : checkChain cs cs[idx].rhs cs[idx].bound rest with
      | none =>
        rw [hChain] at h
        cases h
      | some p =>
        rcases p with ⟨endVar, total⟩
        rw [hChain] at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨hClose, hNeg⟩
        have hRest := checkChain_sound cs env hsat rest cs[idx].rhs cs[idx].bound endVar total hChain
        rw [hClose] at hRest
        omega
    · cases h

/-- Equivalent universally-quantified form of `checkNegCycleB_unsat`. -/
theorem checkNegCycleB_not_sat (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : checkNegCycleB cs cert = true) (env : Nat → Int) :
    ¬ ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound :=
  fun hsat => checkNegCycleB_unsat cs cert h ⟨env, hsat⟩

/-! ## Untrusted Total Bellman-Ford Negative-Cycle Finder

Searches for a negative cycle in `cs` with super-source initialization (`dist[v] = 0` for every
variable `v`), using explicit structural fuel (zero `partial def`). Every candidate cycle returned
by `findNegCycle?` is verified by `checkNegCycleB` before returning, so soundness depends only on
`checkNegCycleB_unsat`.
-/

/-- Strict upper bound on variable indices appearing in `cs`. -/
def numVars (cs : Array DiffConstraint) : Nat :=
  cs.foldl (fun m c => max m (max c.lhs c.rhs + 1)) 0

/-- One Bellman-Ford relaxation pass over all edges in `cs`.
    Since each constraint is `env lhs ≤ env rhs + bound`, relaxing edge `idx` updates `dist[lhs]`
    from `dist[rhs] + bound` and records `pred[lhs] := some idx`. Following `pred` therefore walks
    edges in forward cycle order `c_0.rhs = c_1.lhs`. -/
def relaxPass (cs : Array DiffConstraint) (dist : Array Int) (pred : Array (Option Nat)) :
    Array Int × Array (Option Nat) × Option Nat :=
  let rec go (i : Nat) (dist : Array Int) (pred : Array (Option Nat)) (upd : Option Nat) :
      Array Int × Array (Option Nat) × Option Nat :=
    if h : i < cs.size then
      let c := cs[i]
      if hL : c.lhs < dist.size then
        if hR : c.rhs < dist.size then
          let cand := dist[c.rhs] + c.bound
          if cand < dist[c.lhs] then
            let dist' := dist.set c.lhs cand hL
            let pred' := if hP : c.lhs < pred.size then pred.set c.lhs (some i) hP else pred
            go (i + 1) dist' pred' (some c.lhs)
          else
            go (i + 1) dist pred upd
        else
          go (i + 1) dist pred upd
      else
        go (i + 1) dist pred upd
    else
      (dist, pred, upd)
  termination_by cs.size - i
  go 0 dist pred none

/-- Run `rounds` passes of Bellman-Ford relaxation, returning the final `(dist, pred, lastUpd)`. -/
def bellmanFordRounds (cs : Array DiffConstraint) :
    Nat → Array Int → Array (Option Nat) → Option Nat →
    Array Int × Array (Option Nat) × Option Nat
  | 0, dist, pred, upd => (dist, pred, upd)
  | r + 1, dist, pred, _ =>
    let (dist', pred', upd') := relaxPass cs dist pred
    match upd' with
    | none => (dist', pred', none)
    | some _ => bellmanFordRounds cs r dist' pred' upd'

/-- Follow `pred` pointers `steps` times from `cur` to enter a cycle of the predecessor graph. -/
def walkIntoCycle (cs : Array DiffConstraint) (pred : Array (Option Nat)) :
    Nat → Nat → Option Nat
  | 0, cur => some cur
  | k + 1, cur =>
    match pred[cur]? with
    | some (some idx) =>
      if h : idx < cs.size then
        walkIntoCycle cs pred k cs[idx].rhs
      else
        none
    | _ => none

/-- Extract the closed cycle of edge indices starting and ending at `anchor`, bounded by `fuel`. -/
def collectCycle (cs : Array DiffConstraint) (pred : Array (Option Nat)) (anchor : Nat) :
    Nat → Nat → List Nat → Option DiffCycleCert
  | 0, _, _ => none
  | fuel + 1, cur, accRev =>
    match pred[cur]? with
    | some (some idx) =>
      if h : idx < cs.size then
        let next := cs[idx].rhs
        let accRev' := idx :: accRev
        if next == anchor then
          some accRev'.reverse
        else
          collectCycle cs pred anchor fuel next accRev'
      else
        none
    | _ => none

/-- Total Bellman-Ford negative-cycle finder whose output is always verified by `checkNegCycleB`. -/
def findNegCycle? (cs : Array DiffConstraint) : Option DiffCycleCert :=
  let n := numVars cs
  if n == 0 then
    none
  else
    let dist0 := Array.replicate n (0 : Int)
    let pred0 := Array.replicate n (none : Option Nat)
    let (_, pred, lastUpd) := bellmanFordRounds cs n dist0 pred0 none
    match lastUpd with
    | none => none
    | some start =>
      match walkIntoCycle cs pred n start with
      | none => none
      | some anchor =>
        match collectCycle cs pred anchor (n + 1) anchor [] with
        | none => none
        | some cyc =>
          if checkNegCycleB cs cyc then some cyc else none

/-- Every certificate returned by `findNegCycle?` passes `checkNegCycleB`. -/
theorem findNegCycle?_check (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : findNegCycle? cs = some cert) :
    checkNegCycleB cs cert = true := by
  unfold findNegCycle? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next hChk =>
            cases h
            exact hChk
          · cases h

/-- End-to-end certified UNSAT theorem for `findNegCycle?`. -/
theorem findNegCycle?_unsat (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : findNegCycle? cs = some cert) :
    ¬ ∃ env : Nat → Int, ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound :=
  checkNegCycleB_unsat cs cert (findNegCycle?_check cs cert h)

end AIRLean.Symb
