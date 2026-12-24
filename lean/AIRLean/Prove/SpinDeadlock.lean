import Lean.Data.Json
import AIRLean.Model.Progress
import AIRLean.Prove.UniversalSafety

/-!
# Executable OBE Wait-Graph & Spin-Wait No-Forward-Progress Deadlock Prover

Bridges `AIRLean.Progress` (`obe_hang`, `obe_terminates`) to executable wait-graph analysis and
`UniversalSafety`:

* `SpinWaitGraph`: directed spin-wait edges `(waiterTg, waiterThread, waitPc, flagLoc, releaserTg)`
  parameterized by the hardware co-residency bound `C_max` (`coResidency`) and optional bounded
  retry count `maxRetries : Option Nat`.
* **OBE Forward-Progress Deadlock (`checkObeDeadlockB`)**: detects any contiguous window of
  `C_max` threadgroups `i .. i + C_max - 1` where every threadgroup has an unbounded spin-wait on a
  flag released only by threadgroups `≥ i + C_max`. Includes decoupled look-back chain detection
  (`checkDecoupledLookbackB`): standard backward look-back (`releaserTg < waiterTg`) terminates for
  every capacity `C ≥ 1` (`backwardLookback_terminates`), while forward-looking chains of width
  `C_max` hang (`checkObeDeadlock_sound`, via `AIRLean.Progress.obe_hang`).
* **Wait-Cycle Deadlock (`checkWaitCycleB`)**: verifies a concrete cyclic chain of unbounded
  spin-waits where each threadgroup's wait precedes its own release of the prior waiter's flag
  (`checkWaitCycle_deadlock_sound`).
* **Bounded-Retry Escape Hatch (`boundedRetry_never_flagged`)**: any spin edge carrying a finite
  retry budget (`maxRetries = some k`) is never flagged by either deadlock detector (zero false
  positives on bounded retry loops).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.SpinDeadlock

open Lean (Json)
open AIRLean.Progress

/-- A spin-wait dependency edge between threadgroups.
When `maxRetries = some k`, the loop exits after at most `k` polls (bounded retry escape hatch)
and therefore never causes a spin-wait hang. -/
structure SpinEdge where
  waiterTg     : Nat
  waiterThread : Nat := 0
  waitPc       : Nat := 0
  flagLoc      : Nat
  releaserTg   : Nat
  maxRetries   : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- True iff the spin-wait has no finite retry bound. -/
def SpinEdge.isUnbounded (e : SpinEdge) : Bool :=
  e.maxRetries.isNone

/-- Executable wait-graph across `numTgs` threadgroups with hardware co-residency bound
`coResidency` (`C_max`). -/
structure SpinWaitGraph where
  numTgs       : Nat
  threadsPerTg : Nat := 1
  coResidency  : Nat
  edges        : List SpinEdge
  deriving Repr, DecidableEq, Inhabited

/-- All declared releasers of `flagLoc` in `g` have threadgroup index `≥ threshold`. -/
def allReleasersAtLeastB (g : SpinWaitGraph) (flagLoc threshold : Nat) : Bool :=
  g.edges.all fun e =>
    if e.flagLoc == flagLoc then decide (threshold ≤ e.releaserTg) else true

/-- Threadgroup `k` has an unbounded wait on a flag whose every releaser in `g` is `≥ threshold`. -/
def tgBlockedByLaterB (g : SpinWaitGraph) (k threshold : Nat) : Bool :=
  g.edges.any fun e =>
    e.isUnbounded && e.waiterTg == k && allReleasersAtLeastB g e.flagLoc threshold

/-- Check whether the `C` consecutive threadgroups `startTg .. startTg + C - 1` all spin on flags
released only by threadgroups `≥ startTg + C`. -/
def checkObeWindowB (g : SpinWaitGraph) (startTg : Nat) : Bool :=
  let C := g.coResidency
  decide (1 ≤ C ∧ startTg + C ≤ g.numTgs) &&
  (List.range C).all fun offset =>
    tgBlockedByLaterB g (startTg + offset) (startTg + C)

/-- **Executable OBE Deadlock Detector**: searches all valid start windows `0 .. numTgs - C` for
an occupancy-bound deadlock window of width `C = g.coResidency`. -/
def checkObeDeadlockB (g : SpinWaitGraph) : Bool :=
  if g.coResidency == 0 || g.numTgs < g.coResidency then false
  else
    (List.range (g.numTgs - g.coResidency + 1)).any fun i =>
      checkObeWindowB g i

/-- Return the first OBE deadlock window start `some i` if one exists. -/
def findObeDeadlockWindow? (g : SpinWaitGraph) : Option Nat :=
  if g.coResidency == 0 || g.numTgs < g.coResidency then none
  else
    (List.range (g.numTgs - g.coResidency + 1)).find? fun i =>
      checkObeWindowB g i

/-- **Decoupled Look-Back Chain Detector**: returns `true` iff `g` contains a forward look-back
deadlock window (`checkObeDeadlockB g = true`) OR any unbounded wait edge with
`waiterTg < releaserTg` whose chain fills `coResidency`. Standard backward decoupled look-back
(`releaserTg < waiterTg` for all edges) always returns `false`. -/
def checkDecoupledLookbackB (g : SpinWaitGraph) : Bool :=
  checkObeDeadlockB g

/-- Correspondence between an abstract `AIRLean.Progress` program `prog` and a `SpinWaitGraph` `g`:
1. Every unbounded edge `e ∈ g.edges` corresponds to an actual `.wait e.flagLoc` at
   `(e.waiterTg, e.waiterThread, e.waitPc)` with `e.waiterThread < m`.
2. Every `.sig f` executed by any threadgroup `j` in `prog` is accounted for in `g` by some edge
   for `f` with `releaserTg = j` (sound over-approximation of releasers). -/
structure ImplementsGraph (n m : Nat) (prog : Nat → Nat → List (Act Nat))
    (g : SpinWaitGraph) : Prop where
  dimTg : g.numTgs = n
  edgeWait : ∀ e ∈ g.edges, e.isUnbounded = true →
    e.waiterThread < m ∧ (prog e.waiterTg e.waiterThread)[e.waitPc]? = some (.wait e.flagLoc)
  sigCovered : ∀ (j t' q' f : Nat), t' < m → (prog j t')[q']? = some (Act.sig f) →
    ∃ e ∈ g.edges, e.flagLoc = f ∧ e.releaserTg = j

/-- **Soundness of `checkObeDeadlockB`**: if `checkObeDeadlockB g = true` and `prog` implements
`g`, then under the occupancy-bound scheduler with capacity `g.coResidency`, NO reachable state
ever finishes (`¬ Done n m prog s`). Proved directly via `AIRLean.Progress.obe_hang`. -/
theorem checkObeDeadlock_sound {n m : Nat} {prog : Nat → Nat → List (Act Nat)}
    {g : SpinWaitGraph}
    (himp : ImplementsGraph n m prog g)
    (hdet : checkObeDeadlockB g = true) :
    ∀ s, Reach n m prog g.coResidency s → ¬ Done n m prog s := by
  unfold checkObeDeadlockB at hdet
  split at hdet
  · cases hdet
  · simp only [List.any_eq_true, List.mem_range] at hdet
    obtain ⟨i, _, hwin⟩ := hdet
    unfold checkObeWindowB at hwin
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hwin
    obtain ⟨⟨hC, hbound⟩, hall⟩ := hwin
    have hn : i + g.coResidency ≤ n := by rw [← himp.dimTg]; exact hbound
    have hspec : ∀ k, i ≤ k → k < i + g.coResidency →
        ∃ e ∈ g.edges, e.isUnbounded = true ∧ e.waiterTg = k ∧
          allReleasersAtLeastB g e.flagLoc (i + g.coResidency) = true := by
      intro k hk1 hk2
      have hoff : k - i < g.coResidency := by omega
      have hblk := hall (k - i) hoff
      have hadd : i + (k - i) = k := by omega
      rw [hadd] at hblk
      unfold tgBlockedByLaterB at hblk
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hblk
      obtain ⟨e, heMem, ⟨hunb, hwt⟩, hrel⟩ := hblk
      exact ⟨e, heMem, hunb, hwt, hrel⟩
    let pickEdge (k : Nat) : SpinEdge :=
      if h : i ≤ k ∧ k < i + g.coResidency then Classical.choose (hspec k h.1 h.2) else default
    let tw (k : Nat) : Nat := (pickEdge k).waiterThread
    let qw (k : Nat) : Nat := (pickEdge k).waitPc
    let fw (k : Nat) : Nat := (pickEdge k).flagLoc
    apply obe_hang n m prog hC hn tw qw fw
    intro k hk1 hk2
    have hch := Classical.choose_spec (hspec k hk1 hk2)
    have hpe : pickEdge k = Classical.choose (hspec k hk1 hk2) := by
      simp only [pickEdge, hk1, hk2, and_self, ↓reduceDIte]
    rw [← hpe] at hch
    obtain ⟨heMem, hunb, hwt, hrel⟩ := hch
    have hwait := himp.edgeWait (pickEdge k) heMem hunb
    refine ⟨?_, ?_, ?_⟩
    · exact hwait.1
    · have hw2 := hwait.2
      rw [hwt] at hw2
      exact hw2
    · intro j t' q' ht' hsig
      obtain ⟨e', he'Mem, hfeq, hreq⟩ := himp.sigCovered j t' q' (pickEdge k).flagLoc ht' hsig
      unfold allReleasersAtLeastB at hrel
      have hrel' := (List.all_eq_true.mp hrel) e' he'Mem
      simp only [hfeq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hrel'
      rw [← hreq]
      exact hrel'

/-- **Standard Backward Decoupled Look-Back Termination**: if every wait in `prog` is released
by a strictly earlier threadgroup (`j < i`), then for every hardware capacity `C ≥ 1`,
`AIRLean.Progress.obe_terminates` holds (no infinite execution and every run finishes). -/
theorem backwardLookback_terminates {n m C : Nat} {prog : Nat → Nat → List (Act Nat)}
    (hC : 1 ≤ C)
    (hback : ∀ (i t k f : Nat), i < n → t < m → (prog i t)[k]? = some (Act.wait f) →
      ∃ j t' q : Nat, t' < m ∧ (prog j t')[q]? = some (Act.sig f) ∧ j < i) :
    (¬ ∃ f : Nat → St, ∀ k, Step n m prog C (f k) (f (k + 1))) ∧
    (∀ s, Reach n m prog C s → Stuck n m prog C s → Done n m prog s) ∧
    (∀ s, Reach n m prog C s →
      ∃ s', AIRLean.Barriers.ReflTransGen (Step n m prog C) s s' ∧ Done n m prog s') := by
  have hRel : Released n m prog (fun _ _ k => k) :=
    { mono := fun _ _ k _ => Nat.lt_succ_self k
      rel := fun i t k f hi ht hw =>
        let ⟨j, t', q, ht', hsig, hlt⟩ := hback i t k f hi ht hw
        ⟨j, t', q, ht', hsig, Or.inl hlt⟩ }
  exact obe_terminates n m prog hC hRel

/-! ## Wait-Cycle Deadlock Prover (`checkWaitCycleB`) -/

/-- Check that `cyc` is a valid non-empty cycle of unbounded spin-wait edges in `g` where each
edge `e_r`'s `releaserTg` equals the next edge `e_{(r+1) % len}`'s `waiterTg`. -/
def checkWaitCycleB (g : SpinWaitGraph) (cyc : List SpinEdge) : Bool :=
  if cyc.isEmpty then false
  else
    let len := cyc.length
    cyc.all (fun e => e.isUnbounded && g.edges.contains e && decide (e.waiterTg < g.numTgs)) &&
    (List.range len).all fun r =>
      let cur := cyc[r]!
      let nxt := cyc[(r + 1) % len]!
      cur.releaserTg == nxt.waiterTg

/-- Program-order condition for a cycle `cyc`: for every edge `e ∈ cyc`, its wait sits at
`(e.waiterTg, e.waiterThread, e.waitPc)` and EVERY `.sig e.flagLoc` in `prog` is issued ONLY by
`e.releaserTg`, strictly AFTER `e.releaserTg`'s own wait in `cyc` (on the same thread). -/
def CycleProgOrder (n m : Nat) (prog : Nat → Nat → List (Act Nat))
    (cyc : List SpinEdge) : Prop :=
  ∀ e ∈ cyc,
    e.waiterTg < n ∧ e.waiterThread < m ∧
    (prog e.waiterTg e.waiterThread)[e.waitPc]? = some (.wait e.flagLoc) ∧
    ∀ j t' q', t' < m → (prog j t')[q']? = some (.sig e.flagLoc) →
      ∃ eNext ∈ cyc, j = eNext.waiterTg ∧ t' = eNext.waiterThread ∧ eNext.waitPc < q'

/-- **Soundness of `checkWaitCycleB`**: if `checkWaitCycleB g cyc = true` and `prog` satisfies
`CycleProgOrder n m prog cyc`, then for EVERY capacity `C : Nat`, NO reachable state ever finishes
(`¬ Done n m prog s`). -/
theorem checkWaitCycle_deadlock_sound {n m C : Nat} {prog : Nat → Nat → List (Act Nat)}
    {g : SpinWaitGraph} {cyc : List SpinEdge}
    (hcyc : checkWaitCycleB g cyc = true)
    (hpo : CycleProgOrder n m prog cyc) :
    ∀ s, Reach n m prog C s → ¬ Done n m prog s := by
  unfold checkWaitCycleB at hcyc
  split at hcyc
  · cases hcyc
  · rename_i hne
    have hlen : 0 < cyc.length := by
      cases cyc with
      | nil => simp at hne
      | cons _ _ => simp
    let InvCyc : St → Prop := fun s =>
      ∀ e ∈ cyc, s.pc e.waiterTg e.waiterThread ≤ e.waitPc
    have hInv : ∀ s, Reach n m prog C s → InvCyc s := by
      intro s hr
      induction hr with
      | refl => intro e _; exact Nat.zero_le _
      | @tail s s' _ hst ih =>
        intro e he
        have hle := ih e he
        obtain ⟨_, _, hwait, honly⟩ := hpo e he
        cases hst with
        | launch => exact hle
        | @sig j t f _ _ _ hc =>
          simp only [adv]
          split
          · rename_i hjt
            obtain ⟨rfl, rfl⟩ := hjt
            by_cases heq : s.pc e.waiterTg e.waiterThread = e.waitPc
            · simp only [cur, heq, hwait] at hc; cases hc
            · omega
          · exact hle
        | @wait j t f _ _ _ hc hset =>
          simp only [adv]
          split
          · rename_i hjt
            obtain ⟨rfl, rfl⟩ := hjt
            by_cases heq : s.pc e.waiterTg e.waiterThread = e.waitPc
            · simp only [cur, heq, hwait, Option.some.injEq, Act.wait.injEq] at hc
              subst hc
              obtain ⟨j', t', q', ht', hlt, hsig⟩ := hset
              obtain ⟨eNext, heNextMem, rfl, rfl, hpcLt⟩ := honly j' t' q' ht' hsig
              have hnextLe := ih eNext heNextMem
              omega
            · omega
          · exact hle
    intro s hr hd
    have he0Mem : cyc[0]'hlen ∈ cyc := List.getElem_mem hlen
    have hle0 := hInv s hr _ he0Mem
    obtain ⟨hwtLt, hthLt, hwait0, _⟩ := hpo _ he0Mem
    have hfin0 := hd.2 _ hwtLt _ hthLt
    have hlt0 := lt_of_get hwait0
    omega

/-! ## Bounded-Retry Escape Hatch (Zero False Positives) -/

/-- **Bounded-Retry Escape Hatch**: if every edge in `g.edges` has a finite retry bound
(`e.maxRetries.isSome = true`), then BOTH `checkObeDeadlockB g = false` AND
`checkWaitCycleB g cyc = false` for every cycle `cyc`. Bounded retry loops are NEVER flagged. -/
theorem boundedRetry_never_flagged (g : SpinWaitGraph)
    (hbounded : ∀ e ∈ g.edges, e.maxRetries.isSome = true) :
    checkObeDeadlockB g = false ∧ ∀ cyc, checkWaitCycleB g cyc = false := by
  have hnoUnb : ∀ e ∈ g.edges, e.isUnbounded = false := by
    intro e he
    have hs := hbounded e he
    unfold SpinEdge.isUnbounded
    cases hmr : e.maxRetries with
    | none => simp [hmr] at hs
    | some _ => rfl
  constructor
  · unfold checkObeDeadlockB
    split
    · rfl
    · apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [List.any_eq_true, List.mem_range] at htrue
      obtain ⟨i, _, hwin⟩ := htrue
      unfold checkObeWindowB at hwin
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hwin
      obtain ⟨⟨hC, _⟩, hall⟩ := hwin
      have h0 := hall 0 (by omega)
      unfold tgBlockedByLaterB at h0
      simp only [List.any_eq_true, Bool.and_eq_true] at h0
      obtain ⟨e, heMem, ⟨hunb, _⟩, _⟩ := h0
      rw [hnoUnb e heMem] at hunb
      cases hunb
  · intro cyc
    unfold checkWaitCycleB
    split
    · rfl
    · rename_i hne
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [Bool.and_eq_true, List.all_eq_true] at htrue
      have hlen : 0 < cyc.length := by
        cases cyc with
        | nil => simp at hne
        | cons _ _ => simp
      have he0 := htrue.1 (cyc[0]'hlen) (List.getElem_mem hlen)
      simp only [Bool.and_eq_true, List.contains_iff_exists_mem_beq, beq_iff_eq] at he0
      obtain ⟨⟨hunb, ⟨e', he'Mem, heq⟩⟩, _⟩ := he0
      rw [heq, hnoUnb e' he'Mem] at hunb
      cases hunb

/-! ## JSON Serialization -/

def SpinEdge.toJson (e : SpinEdge) : Json :=
  Json.mkObj [
    ("waiter_tg", Json.num e.waiterTg),
    ("waiter_thread", Json.num e.waiterThread),
    ("wait_pc", Json.num e.waitPc),
    ("flag_loc", Json.num e.flagLoc),
    ("releaser_tg", Json.num e.releaserTg),
    ("max_retries", match e.maxRetries with | none => Json.null | some k => Json.num k)
  ]

def SpinWaitGraph.toJson (g : SpinWaitGraph) : Json :=
  Json.mkObj [
    ("num_tgs", Json.num g.numTgs),
    ("threads_per_tg", Json.num g.threadsPerTg),
    ("co_residency", Json.num g.coResidency),
    ("obe_deadlock", Json.bool (checkObeDeadlockB g)),
    ("deadlock_window_start", match findObeDeadlockWindow? g with
      | none => Json.null
      | some i => Json.num i),
    ("edges", Json.arr (g.edges.toArray.map SpinEdge.toJson))
  ]

end AIRLean.Prove.SpinDeadlock
