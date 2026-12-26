import AIRLean.Prove.SpinDeadlockDefs
import AIRLean.Model.Progress

/-!
# Executable OBE Wait-Graph & Spin-Wait No-Forward-Progress Deadlock Prover

Soundness proofs bridging `AIRLean.Progress` (`obe_hang`, `obe_terminates`) to the executable
wait-graph detectors in `AIRLean.Prove.SpinDeadlockDefs`:

* `checkObeDeadlock_sound` -- via `AIRLean.Progress.obe_hang`.
* `backwardLookback_terminates` -- standard backward look-back terminates for every capacity `C ≥ 1`.
* `checkWaitCycle_deadlock_sound` -- cyclic unbounded spin-waits deadlock for every capacity `C`.
* `boundedRetry_never_flagged` -- bounded retry loops (`maxRetries = some k`) are never flagged.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.SpinDeadlock

open AIRLean.Progress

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

end AIRLean.Prove.SpinDeadlock
