import AIRLean.Prove.SpinDeadlockDefs
import AIRLean.Model.Progress

/-! Soundness proofs bridging `AIRLean.Progress` to `SpinDeadlockDefs`. -/

namespace AIRLean.Prove.SpinDeadlock
open AIRLean.Progress

structure ImplementsGraph (n m : Nat) (prog : Nat → Nat → List (Act Nat)) (g : SpinWaitGraph) : Prop where
  dimTg : g.numTgs = n
  edgeWait : ∀ e ∈ g.edges, e.isUnbounded = true →
    e.waiterThread < m ∧ (prog e.waiterTg e.waiterThread)[e.waitPc]? = some (.wait e.flagLoc)
  sigCovered : ∀ (j t' q' f : Nat), t' < m → (prog j t')[q']? = some (Act.sig f) →
    ∃ e ∈ g.edges, e.flagLoc = f ∧ e.releaserTg = j

private theorem checkObeDeadlockB_spec {g : SpinWaitGraph} (hdet : checkObeDeadlockB g = true) :
    ∃ i, 1 ≤ g.coResidency ∧ i + g.coResidency ≤ g.numTgs ∧
      ∀ k, i ≤ k → k < i + g.coResidency →
        ∃ e ∈ g.edges, e.isUnbounded = true ∧ e.waiterTg = k ∧ allReleasersAtLeastB g e.flagLoc (i + g.coResidency) = true := by
  unfold checkObeDeadlockB at hdet; split at hdet; · cases hdet
  simp only [List.any_eq_true, List.mem_range, checkObeWindowB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdet
  obtain ⟨i, _, ⟨hC, hbound⟩, hall⟩ := hdet
  refine ⟨i, hC, hbound, fun k hk1 hk2 => ?_⟩
  have hblk := hall (k - i) (by omega); rw [show i + (k - i) = k by omega] at hblk
  simp only [tgBlockedByLaterB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hblk
  obtain ⟨e, heMem, ⟨hunb, hwt⟩, hrel⟩ := hblk; exact ⟨e, heMem, hunb, hwt, hrel⟩

theorem checkObeDeadlock_sound {n m : Nat} {prog : Nat → Nat → List (Act Nat)} {g : SpinWaitGraph}
    (himp : ImplementsGraph n m prog g) (hdet : checkObeDeadlockB g = true) :
    ∀ s, Reach n m prog g.coResidency s → ¬ Done n m prog s := by
  obtain ⟨i, hC, hbound, hspec⟩ := checkObeDeadlockB_spec hdet
  let pickEdge (k : Nat) : SpinEdge := if h : i ≤ k ∧ k < i + g.coResidency then Classical.choose (hspec k h.1 h.2) else default
  apply obe_hang n m prog hC (himp.dimTg ▸ hbound)
    (fun k => (pickEdge k).waiterThread) (fun k => (pickEdge k).waitPc) (fun k => (pickEdge k).flagLoc)
  intro k hk1 hk2
  have hch := Classical.choose_spec (hspec k hk1 hk2)
  rw [← show pickEdge k = Classical.choose (hspec k hk1 hk2) by simp [pickEdge, hk1, hk2]] at hch
  obtain ⟨heMem, hunb, hwt, hrel⟩ := hch
  have hwait := himp.edgeWait (pickEdge k) heMem hunb
  refine ⟨hwait.1, by have hw2 := hwait.2; rw [hwt] at hw2; exact hw2, fun j t' q' ht' hsig => ?_⟩
  obtain ⟨e', he'Mem, hfeq, hreq⟩ := himp.sigCovered j t' q' (pickEdge k).flagLoc ht' hsig
  have hrel' := (List.all_eq_true.mp hrel) e' he'Mem
  simp only [hfeq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hrel'; exact hreq ▸ hrel'

theorem backwardLookback_terminates {n m C : Nat} {prog : Nat → Nat → List (Act Nat)} (hC : 1 ≤ C)
    (hback : ∀ (i t k f : Nat), i < n → t < m → (prog i t)[k]? = some (Act.wait f) →
      ∃ j t' q : Nat, t' < m ∧ (prog j t')[q]? = some (Act.sig f) ∧ j < i) :
    (¬ ∃ f : Nat → St, ∀ k, Step n m prog C (f k) (f (k + 1))) ∧
    (∀ s, Reach n m prog C s → Stuck n m prog C s → Done n m prog s) ∧
    (∀ s, Reach n m prog C s → ∃ s', AIRLean.Barriers.ReflTransGen (Step n m prog C) s s' ∧ Done n m prog s') :=
  obe_terminates n m prog hC
    { mono := fun _ _ k _ => Nat.lt_succ_self k
      rel := fun i t k f hi ht hw => let ⟨j, t', q, ht', hsig, hlt⟩ := hback i t k f hi ht hw; ⟨j, t', q, ht', hsig, .inl hlt⟩ }

def CycleProgOrder (n m : Nat) (prog : Nat → Nat → List (Act Nat)) (cyc : List SpinEdge) : Prop :=
  ∀ e ∈ cyc, e.waiterTg < n ∧ e.waiterThread < m ∧
    (prog e.waiterTg e.waiterThread)[e.waitPc]? = some (.wait e.flagLoc) ∧
    ∀ j t' q', t' < m → (prog j t')[q']? = some (.sig e.flagLoc) →
      ∃ eNext ∈ cyc, j = eNext.waiterTg ∧ t' = eNext.waiterThread ∧ eNext.waitPc < q'

private theorem checkWaitCycleB_spec {g : SpinWaitGraph} {cyc : List SpinEdge} (hcyc : checkWaitCycleB g cyc = true) :
    ∃ e ∈ cyc, e.isUnbounded = true ∧ e ∈ g.edges := by
  unfold checkWaitCycleB at hcyc; split at hcyc; · cases hcyc
  rename_i hne
  have hlen : 0 < cyc.length := by cases cyc with | nil => simp at hne | cons _ _ => simp
  simp only [Bool.and_eq_true, List.all_eq_true] at hcyc
  have he0 := hcyc.1 (cyc[0]'hlen) (List.getElem_mem hlen)
  simp only [Bool.and_eq_true, List.contains_iff_exists_mem_beq, beq_iff_eq] at he0
  obtain ⟨⟨hunb, e', he'Mem, heq⟩, _⟩ := he0; exact ⟨cyc[0]'hlen, List.getElem_mem hlen, hunb, heq ▸ he'Mem⟩

theorem checkWaitCycle_deadlock_sound {n m C : Nat} {prog : Nat → Nat → List (Act Nat)}
    {g : SpinWaitGraph} {cyc : List SpinEdge} (hcyc : checkWaitCycleB g cyc = true) (hpo : CycleProgOrder n m prog cyc) :
    ∀ s, Reach n m prog C s → ¬ Done n m prog s := by
  obtain ⟨e0, he0Mem, _, _⟩ := checkWaitCycleB_spec hcyc
  have hInv : ∀ s, Reach n m prog C s → ∀ e ∈ cyc, s.pc e.waiterTg e.waiterThread ≤ e.waitPc := fun s hr => by
    induction hr with
    | refl => intro _ _; exact Nat.zero_le _
    | @tail s s' _ hst ih =>
      intro e he; have hle := ih e he; obtain ⟨_, _, hwait, honly⟩ := hpo e he
      cases hst with
      | launch => exact hle
      | @sig j t f _ _ _ hc | @wait j t f _ _ _ hc hset =>
        simp only [adv]; split
        · rename_i hjt; obtain ⟨rfl, rfl⟩ := hjt
          by_cases heq : s.pc e.waiterTg e.waiterThread = e.waitPc
          · simp only [cur, heq, hwait] at hc
            first
            | (cases hc; done)
            | (cases hc; obtain ⟨j', t', q', ht', hlt, hsig⟩ := hset
               obtain ⟨eNext, heNextMem, rfl, rfl, hpcLt⟩ := honly j' t' q' ht' hsig
               have := ih eNext heNextMem; omega)
          · omega
        · exact hle
  intro s hr hd
  have := hInv s hr e0 he0Mem; obtain ⟨hwtLt, hthLt, hwait0, _⟩ := hpo e0 he0Mem
  have := hd.2 _ hwtLt _ hthLt; have := lt_of_get hwait0; omega

theorem boundedRetry_never_flagged (g : SpinWaitGraph) (hbounded : ∀ e ∈ g.edges, e.maxRetries.isSome = true) :
    checkObeDeadlockB g = false ∧ ∀ cyc, checkWaitCycleB g cyc = false := by
  have hnoUnb : ∀ e ∈ g.edges, e.isUnbounded = false := fun e he => by
    have := hbounded e he; unfold SpinEdge.isUnbounded; cases hmr : e.maxRetries <;> simp_all
  refine ⟨Bool.eq_false_iff.mpr fun h => ?_, fun cyc => Bool.eq_false_iff.mpr fun h => ?_⟩
  · obtain ⟨i, hC, _, hspec⟩ := checkObeDeadlockB_spec h
    obtain ⟨e, heMem, hunb, _, _⟩ := hspec i (Nat.le_refl _) (by omega); rw [hnoUnb e heMem] at hunb; cases hunb
  · obtain ⟨e, _, hunb, heMem⟩ := checkWaitCycleB_spec h; rw [hnoUnb e heMem] at hunb; cases hunb

end AIRLean.Prove.SpinDeadlock
