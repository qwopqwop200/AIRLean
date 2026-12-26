import AIRLean.Model.ProgressDefs
import AIRLean.Model.Barriers

/-! # Occupancy-bound execution: spin-waits across threadgroups (`obe_terminates`, `obe_hang`, `obe_hang_needs_all`) -/

namespace AIRLean.Progress
open AIRLean.Barriers (ReflTransGen no_infinite exists_stuck)
open Classical

set_option linter.unusedSectionVars false

theorem cnt_pos {p : Nat → Prop} : ∀ {N}, 0 < cnt p N → ∃ i < N, p i
  | 0, h => by simp [cnt] at h
  | N + 1, h => by
    by_cases hp : p N
    · exact ⟨N, Nat.lt_succ_self N, hp⟩
    · simp only [cnt, hp, ite_false, Nat.add_zero] at h
      obtain ⟨i, hi, hpi⟩ := cnt_pos h; exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

theorem cnt_ge {p : Nat → Prop} (a : Nat) :
    ∀ b, (∀ k, a ≤ k → k < a + b → p k) → b ≤ cnt p (a + b)
  | 0, _ => Nat.zero_le _
  | b + 1, h => by
    have := cnt_ge a b fun k h1 h2 => h k h1 (by omega)
    have hp : p (a + b) := h (a + b) (by omega) (by omega)
    show b + 1 ≤ cnt p (a + b) + if p (a + b) then 1 else 0; simp only [hp, ite_true]; omega

theorem sumTo_le {f g : Nat → Nat} : ∀ {N}, (∀ k < N, g k ≤ f k) → sumTo g N ≤ sumTo f N
  | 0, _ => Nat.le_refl _
  | N + 1, h => by
    have := sumTo_le (N := N) fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := h N (Nat.lt_succ_self N); simp only [sumTo]; omega

theorem sumTo_lt {f g : Nat → Nat} {j : Nat} :
    ∀ {N}, (∀ k < N, g k ≤ f k) → j < N → g j < f j → sumTo g N < sumTo f N
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | N + 1, h, hj, hlt => by
    simp only [sumTo]
    by_cases hjN : j = N
    · subst hjN; have := sumTo_le (N := j) fun k hk => h k (Nat.lt_succ_of_lt hk); omega
    · have := sumTo_lt (N := N) (fun k hk => h k (Nat.lt_succ_of_lt hk)) (by omega) hlt
      have := h N (Nat.lt_succ_self N); omega

theorem exists_min (P : Nat → Prop) (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hm : ∃ j < i, P j
    · obtain ⟨j, hj, hPj⟩ := hm; exact ih j hj hPj
    · exact ⟨i, hi, fun j hj hPj => hm ⟨j, hj, hPj⟩⟩

theorem lt_of_get {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

section Model
variable {F : Type} (n m : Nat) (prog : Nat → Nat → List (Act F))

theorem adv_measure {s : St} {i t : Nat} (hi : i < n) (ht : t < m)
    (hlt : s.pc i t < (prog i t).length) : remaining n m prog (adv s i t) < remaining n m prog s := by
  have hle : ∀ i' t', (prog i' t').length - (adv s i t).pc i' t' ≤ (prog i' t').length - s.pc i' t' := fun i' t' => by
    simp only [adv]; split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; omega
    · omega
  have := sumTo_lt (f := fun i' => sumTo (fun t' => (prog i' t').length - s.pc i' t') m)
    (g := fun i' => sumTo (fun t' => (prog i' t').length - (adv s i t).pc i' t') m)
    (j := i) (fun _ _ => sumTo_le fun _ _ => hle _ _) hi
    (sumTo_lt (j := t) (fun _ _ => hle _ _) ht (by simp only [adv, and_self, ite_true]; omega))
  simp only [remaining]; have : (adv s i t).launched = s.launched := rfl; omega

theorem step_measure {C : Nat} {s s' : St} (h : Step n m prog C s s') :
    remaining n m prog s' < remaining n m prog s := by
  cases h with
  | launch => simp only [remaining]; omega
  | sig _ hi ht hc | wait _ hi ht hc _ => exact adv_measure n m prog hi ht (lt_of_get hc)

theorem no_infinite_exec (C : Nat) : ¬ ∃ f : Nat → St, ∀ k, Step n m prog C (f k) (f (k + 1)) :=
  no_infinite (remaining n m prog) fun _ _ h => step_measure n m prog h

theorem inv_step {C : Nat} {s s' : St} (hs : Inv n s) (h : Step n m prog C s s') : Inv n s' := by
  obtain ⟨hl, hz⟩ := hs
  cases h with
  | launch hlt _ => exact ⟨hlt, fun i hi t => hz i (by simp at hi; omega) t⟩
  | sig hi _ _ _ | wait hi _ _ _ _ =>
    exact ⟨hl, fun i' hi' t' => by simp only [adv] at hi' ⊢; rw [ite_eq_right_iff.mpr (by omega)]; exact hz i' hi' t'⟩

theorem inv_reach {C : Nat} {s : St} (h : Reach n m prog C s) : Inv n s := by
  induction h with | refl => exact ⟨Nat.zero_le _, fun _ _ _ => rfl⟩ | tail _ hst ih => exact inv_step n m prog ih hst

theorem Released.mono_le {n m : Nat} {prog : Nat → Nat → List (Act F)}
    {τ : Nat → Nat → Nat → Nat} (hR : Released n m prog τ) {i t a b : Nat} (hab : a ≤ b)
    (hb : b < (prog i t).length) : τ i t a ≤ τ i t b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]; exact Nat.le_refl _
    · have := ih (by omega) (by omega); have := hR.mono i t b hb; omega

theorem released_stuck_done {C : Nat} (hC : 1 ≤ C) {τ : Nat → Nat → Nat → Nat}
    (hR : Released n m prog τ) {s : St} (hinv : Inv n s) (hst : Stuck n m prog C s) : Done n m prog s := by
  obtain ⟨hl, _⟩ := hinv
  by_cases hd : Done n m prog s
  · exact hd
  exfalso
  have hex : ∃ i, i < s.launched ∧ ¬ Finished m prog s i := by
    by_cases hlt : s.launched < n
    · have hres : C ≤ resident m prog s := Nat.le_of_not_lt fun h => hst _ (.launch hlt h)
      exact cnt_pos (show 0 < resident m prog s by omega)
    · exact Classical.byContradiction fun hno => hd ⟨by omega, fun i hi => Classical.byContradiction fun hf => hno ⟨i, by omega, hf⟩⟩
  obtain ⟨i0, ⟨hi0, hnf⟩, hmin⟩ := exists_min (fun i => i < s.launched ∧ ¬ Finished m prog s i) hex
  have hi0n : i0 < n := by omega
  have hfin : ∀ j < i0, Finished m prog s j := fun j hj => Classical.byContradiction fun hf => hmin j hj ⟨by omega, hf⟩
  have key : ∀ v t, t < m → s.pc i0 t < (prog i0 t).length → τ i0 t (s.pc i0 t) = v → False := fun v => by
    induction v using Nat.strongRecOn with
    | _ v ih =>
      intro t ht hpc hv
      obtain ⟨a, ha⟩ : ∃ a, (prog i0 t)[s.pc i0 t]? = some a := ⟨_, List.getElem?_eq_getElem hpc⟩
      cases a with
      | sig _ => exact hst _ (.sig hi0 hi0n ht ha)
      | wait f =>
        have hns : ¬ IsSet m prog s f := fun hs => hst _ (.wait hi0 hi0n ht ha hs)
        obtain ⟨j, t', q, ht', hsig, hj⟩ := hR.rel i0 t (s.pc i0 t) f hi0n ht ha
        have hq := lt_of_get hsig
        rcases hj with hj | ⟨rfl, hτ⟩
        · exact hns ⟨j, t', q, ht', by have := hfin j hj t' ht'; omega, hsig⟩
        · by_cases hqp : q < s.pc j t'
          · exact hns ⟨j, t', q, ht', hqp, hsig⟩
          · have := hR.mono_le (i := j) (t := t') (a := s.pc j t') (b := q) (by omega) hq
            exact ih _ (by omega) t' ht' (by omega) rfl
  obtain ⟨t, ht, hpc⟩ : ∃ t, t < m ∧ s.pc i0 t < (prog i0 t).length :=
    Classical.byContradiction fun hno => hnf fun t ht => Nat.le_of_not_lt fun h => hno ⟨t, ht, h⟩
  exact key _ t ht hpc rfl

theorem obe_terminates {C : Nat} (hC : 1 ≤ C) {τ : Nat → Nat → Nat → Nat} (hR : Released n m prog τ) :
    (¬ ∃ f : Nat → St, ∀ k, Step n m prog C (f k) (f (k + 1))) ∧
    (∀ s, Reach n m prog C s → Stuck n m prog C s → Done n m prog s) ∧
    (∀ s, Reach n m prog C s → ∃ s', ReflTransGen (Step n m prog C) s s' ∧ Done n m prog s') :=
  have hdone : ∀ s, Reach n m prog C s → Stuck n m prog C s → Done n m prog s :=
    fun _ hr hst => released_stuck_done n m prog hC hR (inv_reach n m prog hr) hst
  ⟨no_infinite_exec n m prog C, hdone, fun s hr =>
    let ⟨s', hr', hst⟩ := exists_stuck (remaining n m prog) (fun _ _ h => step_measure n m prog h) s
    ⟨s', hr', hdone s' (hr.trans hr') hst⟩⟩

theorem obe_hang {C i : Nat} (hC : 1 ≤ C) (hn : i + C ≤ n) (tw qw : Nat → Nat) (fw : Nat → F)
    (hw : ∀ k, i ≤ k → k < i + C → tw k < m ∧ (prog k (tw k))[qw k]? = some (.wait (fw k)) ∧
      ∀ j t' q' : Nat, t' < m → (prog j t')[q']? = some (.sig (fw k)) → i + C ≤ j) :
    ∀ s, Reach n m prog C s → ¬ Done n m prog s := by
  let H : St → Prop := fun s => Inv n s ∧ s.launched ≤ i + C ∧ ∀ k, i ≤ k → k < i + C → s.pc k (tw k) ≤ qw k
  have hH : ∀ s, Reach n m prog C s → H s := fun s hr => by
    induction hr with
    | refl => exact ⟨⟨Nat.zero_le _, fun _ _ _ => rfl⟩, Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
    | @tail s _ _ hst ih =>
      obtain ⟨hinv, hlc, hpc⟩ := ih
      refine ⟨inv_step n m prog hinv hst, ?_, ?_⟩
      · cases hst with
        | launch _ hres =>
          show s.launched + 1 ≤ i + C; apply Nat.lt_of_le_of_ne hlc; intro heq
          have : C ≤ resident m prog s := by
            simp only [resident, heq]
            exact cnt_ge i C fun k h1 h2 hf => by
              obtain ⟨htw, hq, _⟩ := hw k h1 h2; have := hf (tw k) htw; have := lt_of_get hq; have := hpc k h1 h2; omega
          omega
        | sig | wait => exact hlc
      · intro k h1 h2; obtain ⟨_, hq, honly⟩ := hw k h1 h2; have hk := hpc k h1 h2
        cases hst with
        | launch => exact hk
        | sig _ _ _ hc | wait _ _ _ hc _ =>
          simp only [adv]; split
          · rename_i hjt; obtain ⟨rfl, rfl⟩ := hjt
            by_cases he : s.pc k (tw k) = qw k
            · simp only [cur, he, hq] at hc
              first | (cases hc; done) | (
                simp only [Option.some.injEq, Act.wait.injEq] at hc; subst hc
                rename_i hset; obtain ⟨j', t', q', ht', hq', hsig⟩ := hset
                have := honly j' t' q' ht' hsig; have := hinv.2 j' (by omega) t'; omega)
            · omega
          · exact hk
  intro s hr hd
  obtain ⟨_, _, hpc⟩ := hH s hr; obtain ⟨htw, hq, _⟩ := hw i (Nat.le_refl _) (by omega)
  have := hd.2 i (by omega) (tw i) htw; have := lt_of_get hq; have := hpc i (Nat.le_refl _) (by omega); omega

end Model

theorem obe_hang_needs_all :
    (∀ j t q : Nat, (exProg j t)[q]? = some (.sig 0) → 2 ≤ j) ∧
    (exProg 0 0)[0]? = some (.wait 0) ∧
    ∀ s, Reach 3 1 exProg 2 s → Stuck 3 1 exProg 2 s → Done 3 1 exProg s := by
  refine ⟨fun j t q h => by
    unfold exProg at h; split at h
    · cases q <;> simp at h
    · omega
    · simp at h, rfl, fun s hr hst => ?_⟩
  obtain ⟨hl, _⟩ := inv_reach 3 1 exProg hr
  have fin1 : Finished 1 exProg s 1 := fun t ht => by rw [show t = 0 by omega]; simp [exProg]
  have hl3 : s.launched = 3 := Classical.byContradiction fun hne => by
    have h2 : ∀ N, N ≤ 2 → cnt (fun i => ¬ Finished 1 exProg s i) N ≤ 1 := fun N hN => by
      match N, hN with
      | 0, _ => simp [cnt]
      | 1, _ => simp only [cnt]; split <;> omega
      | 2, _ => simp only [cnt, show ¬ ¬ Finished 1 exProg s 1 from fun h => h fin1, ite_false]; split <;> omega
    exact hst _ (.launch (by omega) (by simp only [resident]; have := h2 s.launched (by omega); omega))
  have hp2 : 1 ≤ s.pc 2 0 := Classical.byContradiction fun h =>
    hst _ (.sig (i := 2) (t := 0) (f := 0) (by omega) (by omega) (by omega) (by simp [cur, show s.pc 2 0 = 0 by omega, exProg]))
  have hp0 : 1 ≤ s.pc 0 0 := Classical.byContradiction fun h =>
    hst _ (.wait (i := 0) (t := 0) (f := 0) (by omega) (by omega) (by omega) (by simp [cur, show s.pc 0 0 = 0 by omega, exProg]) ⟨2, 0, 0, by omega, by omega, rfl⟩)
  refine ⟨hl3, fun i hi t ht => ?_⟩
  rw [show t = 0 by omega]; match i, hi with | 0, _ => simpa [exProg] using hp0 | 1, _ => simp [exProg] | 2, _ => simpa [exProg] using hp2

end AIRLean.Progress
