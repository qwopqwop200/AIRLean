/-!
# Difference-Bound Constraint Negative-Cycle UNSAT Checker (`Symb/DiffBound.lean`)

Certified DBM negative-cycle UNSAT checker (`checkNegCycleB`, `checkNegCycleB_unsat`) over
`env lhs - env rhs ≤ bound`, plus total Bellman-Ford negative-cycle finder (`findNegCycle?`,
`findNegCycle?_unsat`).
-/

namespace AIRLean.Symb

structure DiffConstraint where
  lhs : Nat
  rhs : Nat
  bound : Int
  deriving DecidableEq, Repr, BEq

def DiffConstraint.sat (env : Nat → Int) (c : DiffConstraint) : Prop :=
  env c.lhs - env c.rhs ≤ c.bound

abbrev DiffCycleCert := List Nat

def checkChain (cs : Array DiffConstraint) (cur : Nat) (acc : Int) : List Nat → Option (Nat × Int)
  | [] => some (cur, acc)
  | idx :: rest =>
    if h : idx < cs.size then
      let c := cs[idx]
      if c.lhs == cur then checkChain cs c.rhs (acc + c.bound) rest else none
    else none

def checkNegCycleB (cs : Array DiffConstraint) (cert : DiffCycleCert) : Bool :=
  match cert with
  | [] => false
  | idx :: rest =>
    if h : idx < cs.size then
      let c0 := cs[idx]
      match checkChain cs c0.rhs c0.bound rest with
      | some (endVar, total) => endVar == c0.lhs && decide (total < 0)
      | none => false
    else false

theorem checkChain_sound (cs : Array DiffConstraint) (env : Nat → Int)
    (hsat : ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound) :
    ∀ (idxs : List Nat) (cur : Nat) (acc : Int) (endVar : Nat) (total : Int),
      checkChain cs cur acc idxs = some (endVar, total) → env cur - env endVar ≤ total - acc
  | [], _, _, _, _, h => by simp only [checkChain] at h; grind
  | idx :: rest, cur, acc, endVar, total, h => by
    simp only [checkChain] at h
    split at h <;> try cases h
    split at h <;> try cases h
    have := hsat _ (Array.getElem_mem_toList ‹_›)
    have := checkChain_sound cs env hsat rest cs[idx].rhs (acc + cs[idx].bound) endVar total h
    grind

theorem checkNegCycleB_unsat (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : checkNegCycleB cs cert = true) :
    ¬ ∃ env : Nat → Int, ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound := by
  rintro ⟨env, hsat⟩
  cases cert with
  | nil => simp [checkNegCycleB] at h
  | cons idx rest =>
    simp only [checkNegCycleB] at h
    split at h <;> try cases h
    have := hsat _ (Array.getElem_mem_toList ‹_›)
    cases hChain : checkChain cs cs[idx].rhs cs[idx].bound rest with
    | none => rw [hChain] at h; cases h
    | some p =>
      have := checkChain_sound cs env hsat rest cs[idx].rhs cs[idx].bound p.1 p.2 hChain
      grind

theorem checkNegCycleB_not_sat (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : checkNegCycleB cs cert = true) (env : Nat → Int) :
    ¬ ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound :=
  fun hsat => checkNegCycleB_unsat cs cert h ⟨env, hsat⟩

/-! ## Untrusted Total Bellman-Ford Negative-Cycle Finder -/

def numVars (cs : Array DiffConstraint) : Nat :=
  cs.foldl (fun m c => max m (max c.lhs c.rhs + 1)) 0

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
            let pred' := if hP : c.lhs < pred.size then pred.set c.lhs (some i) hP else pred
            go (i + 1) (dist.set c.lhs cand hL) pred' (some c.lhs)
          else go (i + 1) dist pred upd
        else go (i + 1) dist pred upd
      else go (i + 1) dist pred upd
    else (dist, pred, upd)
  termination_by cs.size - i
  go 0 dist pred none

def bellmanFordRounds (cs : Array DiffConstraint) :
    Nat → Array Int → Array (Option Nat) → Option Nat → Array Int × Array (Option Nat) × Option Nat
  | 0, dist, pred, upd => (dist, pred, upd)
  | r + 1, dist, pred, _ =>
    let (dist', pred', upd') := relaxPass cs dist pred
    match upd' with | none => (dist', pred', none) | some _ => bellmanFordRounds cs r dist' pred' upd'

def walkIntoCycle (cs : Array DiffConstraint) (pred : Array (Option Nat)) : Nat → Nat → Option Nat
  | 0, cur => some cur
  | k + 1, cur => match pred[cur]? with
    | some (some idx) => if h : idx < cs.size then walkIntoCycle cs pred k cs[idx].rhs else none
    | _ => none

def collectCycle (cs : Array DiffConstraint) (pred : Array (Option Nat)) (anchor : Nat) :
    Nat → Nat → List Nat → Option DiffCycleCert
  | 0, _, _ => none
  | fuel + 1, cur, accRev => match pred[cur]? with
    | some (some idx) =>
      if h : idx < cs.size then
        let (next, accRev') := (cs[idx].rhs, idx :: accRev)
        if next == anchor then some accRev'.reverse else collectCycle cs pred anchor fuel next accRev'
      else none
    | _ => none

def findNegCycle? (cs : Array DiffConstraint) : Option DiffCycleCert := do
  let n := numVars cs
  guard (n != 0)
  let (_, pred, lastUpd) := bellmanFordRounds cs n (Array.replicate n (0 : Int)) (Array.replicate n none) none
  let anchor ← walkIntoCycle cs pred n (← lastUpd)
  let cyc ← collectCycle cs pred anchor (n + 1) anchor []
  if checkNegCycleB cs cyc then some cyc else none

theorem findNegCycle?_check (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : findNegCycle? cs = some cert) : checkNegCycleB cs cert = true := by
  unfold findNegCycle? at h
  simp only [bind, Option.bind, guard, Option.guard] at h
  grind

theorem findNegCycle?_unsat (cs : Array DiffConstraint) (cert : DiffCycleCert)
    (h : findNegCycle? cs = some cert) :
    ¬ ∃ env : Nat → Int, ∀ c ∈ cs.toList, env c.lhs - env c.rhs ≤ c.bound :=
  checkNegCycleB_unsat cs cert (findNegCycle?_check cs cert h)

end AIRLean.Symb
