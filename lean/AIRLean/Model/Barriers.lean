import AIRLean.Model.BarriersDefs

/-! # Barrier progress and divergence deadlock (`barrier_progress`, `barrier_deadlock`, `same_sites_no_report`, `reach_apple_iff`) -/

namespace AIRLean.Barriers
open AIRLean.Epoch (upd upd_same upd_other)

set_option linter.unusedSectionVars false

universe u
variable {ι T : Type u}

theorem ReflTransGen.head {β : Type u} {r : β → β → Prop} {a b c : β} (hab : r a b)
    (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with | refl => exact .tail .refl hab | tail _ h ih => exact .tail ih h

theorem ReflTransGen.trans {β : Type u} {r : β → β → Prop} {a b c : β}
    (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with | refl => exact hab | tail _ h ih => exact .tail ih h

theorem sum_le_sum {β : Type u} (f g : β → Nat) :
    ∀ (l : List β), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_le_sum f g l fun x hx => h x (List.mem_cons_of_mem _ hx); have := h a List.mem_cons_self; omega

theorem sum_lt_sum {β : Type u} (f g : β → Nat) :
    ∀ (l : List β), (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self; have := sum_le_sum f g l fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := sum_lt_sum f g l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨x, hx, hlt⟩; omega

theorem nb_zero (l : List (Instr T)) : nb l 0 = 0 := by simp [nb, sites]
theorem nb_succ_op {l : List (Instr T)} {k : Nat} (h : l[k]? = some .op) : nb l (k + 1) = nb l k := by simp [nb, sites, List.take_add_one, h, Instr.site]
theorem nb_succ_bar {l : List (Instr T)} {k : Nat} {t : T} (h : l[k]? = some (.bar t)) : nb l (k + 1) = nb l k + 1 := by simp [nb, sites, List.take_add_one, h, Instr.site]
theorem nb_of_none {l : List (Instr T)} {k : Nat} (h : l[k]? = none) : nb l k = (sites l).length := by rw [List.getElem?_eq_none_iff] at h; simp [nb, List.take_of_length_le h]
theorem nb_le (l : List (Instr T)) (k : Nat) : nb l k ≤ (sites l).length := ((List.take_sublist k l).filterMap _).length_le
theorem nb_lt_of_bar {l : List (Instr T)} {k : Nat} {t : T} (h : l[k]? = some (.bar t)) : nb l k < (sites l).length := by have := nb_le l (k + 1); rw [nb_succ_bar h] at this; omega

theorem site_of_bar {l : List (Instr T)} {k : Nat} {t : T} (h : l[k]? = some (.bar t)) :
    (sites l)[nb l k]? = some t := by
  obtain ⟨hk, hkt⟩ := List.getElem?_eq_some_iff.mp h
  have hl : l = l.take k ++ (.bar t) :: l.drop (k + 1) := by conv => lhs; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk, hkt]
  have : sites l = sites (l.take k) ++ t :: sites (l.drop (k + 1)) := by
    conv => lhs; rw [hl]
    simp [sites, Instr.site]
  rw [this, nb, List.getElem?_append_right (Nat.le_refl _)]; simp

theorem no_infinite {β : Type u} {R : β → β → Prop} (μ : β → Nat)
    (h : ∀ x y, R x y → μ y < μ x) : ¬ ∃ f : Nat → β, ∀ n, R (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have key : ∀ n, μ (f n) + n ≤ μ (f 0) := fun n => by
    induction n with | zero => simp | succ n ih => have := h _ _ (hf n); omega
  have := key (μ (f 0) + 1); omega

theorem exists_stuck {β : Type u} {R : β → β → Prop} (μ : β → Nat)
    (h : ∀ x y, R x y → μ y < μ x) (x : β) : ∃ y, ReflTransGen R x y ∧ ∀ z, ¬ R y z := by
  induction hx : μ x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    by_cases hs : ∃ z, R x z
    · obtain ⟨z, hz⟩ := hs; obtain ⟨y, hy, hys⟩ := ih (μ z) (hx ▸ h x z hz) z rfl; exact ⟨y, .head hz hy, hys⟩
    · exact ⟨x, .refl, fun z hz => hs ⟨z, hz⟩⟩

section Sched
variable [Enum ι] [DecidableEq ι] {prog : ι → List (Instr T)}

theorem lt_of_cur {pc : ι → Nat} {i : ι} {x : Instr T} (h : cur prog pc i = some x) : pc i < (prog i).length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem measure_op {pc : ι → Nat} {i : ι} {x : Instr T} (h : cur prog pc i = some x) :
    remaining prog (upd pc i (pc i + 1)) < remaining prog pc := by
  have hl := lt_of_cur h
  refine sum_lt_sum _ _ _ (fun j _ => ?_) ⟨i, Enum.complete _, by simp; omega⟩
  by_cases hji : j = i
  · subst hji; simp; omega
  · simp [upd_other _ _ hji]

theorem sstep_measure [Nonempty ι] {pc pc' : ι → Nat} (h : SStep prog pc pc') :
    remaining prog pc' < remaining prog pc := by
  cases h with
  | op hi => exact measure_op hi
  | bar hall =>
    have hlt : ∀ j, (prog j).length - (pc j + 1) < (prog j).length - pc j := fun j =>
      let ⟨_, hj⟩ := hall j; have := lt_of_cur hj; by omega
    exact sum_lt_sum _ _ _ (fun j _ => Nat.le_of_lt (hlt j)) ⟨Classical.ofNonempty, Enum.complete _, hlt _⟩

theorem astep_measure {pc pc' : ι → Nat} (h : AStep prog pc pc') :
    remaining prog pc' < remaining prog pc := by
  cases h with
  | op hi => exact measure_op hi
  | bar hex _ =>
    obtain ⟨i, _, hi⟩ := hex
    refine sum_lt_sum _ _ _ (fun j _ => ?_) ⟨i, Enum.complete _, by have := lt_of_cur hi; simp only [hi, reduceCtorEq, ite_false]; omega⟩
    by_cases hj : cur prog pc j = none <;> simp [hj]; omega

theorem sync_start : Sync prog start := fun _ _ => by simp [start, nb_zero]

theorem sync_step {pc pc' : ι → Nat} (hs : Sync prog pc) (h : SStep prog pc pc') : Sync prog pc' := by
  have key : ∃ c, ∀ i, nb (prog i) (pc' i) = nb (prog i) (pc i) + c := by
    cases h with
    | @op i hi =>
      refine ⟨0, fun j => ?_⟩; by_cases hji : j = i
      · subst hji; simp [nb_succ_op (l := prog j) (k := pc j) hi]
      · simp [upd_other _ _ hji]
    | bar hall => exact ⟨1, fun j => let ⟨_, hj⟩ := hall j; nb_succ_bar (l := prog j) (k := pc j) hj⟩
  obtain ⟨_, hc⟩ := key; intro i j; rw [hc i, hc j, hs i j]

theorem reach_sync {pc : ι → Nat} (h : ReflTransGen (SStep prog) start pc) : Sync prog pc := by
  induction h with | refl => exact sync_start | tail _ hs ih => exact sync_step ih hs

private theorem stuck_no_op {R : (ι → Nat) → (ι → Nat) → Prop} {pc : ι → Nat}
    (hop : ∀ i, cur prog pc i = some .op → R pc (upd pc i (pc i + 1))) (hst : Stuck R pc) :
    ∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t) := fun i => by
  cases hc : cur prog pc i with
  | none => exact .inl rfl
  | some x => cases x with | op => exact absurd (hop i hc) (hst _) | bar t => exact .inr ⟨t, rfl⟩

private theorem sync_bar_none_absurd (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length)
    {pc : ι → Nat} (hs : Sync prog pc) {i j : ι} {t : T}
    (hi : cur prog pc i = some (.bar t)) (hj : cur prog pc j = none) : False := by
  have := nb_lt_of_bar (l := prog i) (k := pc i) hi; have := nb_of_none (l := prog j) (k := pc j) hj
  have := hs i j; have := huni i j; omega

theorem stuck_shape {pc : ι → Nat} (hst : Stuck (SStep prog) pc) :
    (∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t)) ∧ ∃ j, cur prog pc j = none :=
  have h1 := stuck_no_op (fun _ => SStep.op) hst
  ⟨h1, Classical.byContradiction fun hn => hst _ (SStep.bar fun i => (h1 i).resolve_left fun h => hn ⟨i, h⟩)⟩

theorem uniform_stuck_done (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length)
    {pc : ι → Nat} (hs : Sync prog pc) (hst : Stuck (SStep prog) pc) : Done prog pc :=
  let ⟨h1, _, hj⟩ := stuck_shape hst
  fun i => (h1 i).resolve_right fun ⟨_, h⟩ => sync_bar_none_absurd huni hs h hj

theorem barrier_progress [Nonempty ι] (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length) :
    (¬ ∃ f : Nat → (ι → Nat), ∀ n, SStep prog (f n) (f (n + 1))) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc → Done prog pc) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → ∃ pc', ReflTransGen (SStep prog) pc pc' ∧ Done prog pc') :=
  have hdone : ∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc → Done prog pc :=
    fun _ hr hst => uniform_stuck_done huni (reach_sync hr) hst
  ⟨no_infinite (remaining prog) fun _ _ h => sstep_measure (prog := prog) h, hdone, fun pc hr =>
    let ⟨pc', hr', hst⟩ := exists_stuck (remaining prog) (fun _ _ h => sstep_measure (prog := prog) h) pc
    ⟨pc', hr', hdone pc' (hr.trans hr') hst⟩⟩

theorem barrier_deadlock {i j : ι} (hdiff : (sites (prog i)).length ≠ (sites (prog j)).length) :
    (∀ pc, ReflTransGen (SStep prog) start pc → ¬ Done prog pc) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc →
      (∃ k t, cur prog pc k = some (.bar t)) ∧ ∃ k, cur prog pc k = none) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc →
      ∃ pc', ReflTransGen (SStep prog) pc pc' ∧ Stuck (SStep prog) pc' ∧ ∃ k t, cur prog pc' k = some (.bar t)) := by
  have : Nonempty ι := ⟨i⟩
  have hnd : ∀ pc, ReflTransGen (SStep prog) start pc → ¬ Done prog pc := fun pc hr hd => by
    have := nb_of_none (l := prog i) (k := pc i) (hd i); have := nb_of_none (l := prog j) (k := pc j) (hd j)
    have := reach_sync hr i j; exact hdiff (by omega)
  have hshape : ∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc →
      (∃ k t, cur prog pc k = some (.bar t)) ∧ ∃ k, cur prog pc k = none := fun pc hr hst =>
    let ⟨h1, hk⟩ := stuck_shape hst
    ⟨Classical.byContradiction fun hn => hnd pc hr fun k => (h1 k).resolve_right fun ⟨t, h⟩ => hn ⟨k, t, h⟩, hk⟩
  refine ⟨hnd, hshape, fun pc hr => ?_⟩
  obtain ⟨pc', hr', hst⟩ := exists_stuck (remaining prog) (fun _ _ h => sstep_measure (prog := prog) h) pc
  exact ⟨pc', hr', hst, (hshape pc' (hr.trans hr') hst).1⟩

theorem same_sites_no_report (hsame : ∀ i j, sites (prog i) = sites (prog j))
    {pc : ι → Nat} (hr : ReflTransGen (SStep prog) start pc) {i j : ι} {t t' : T}
    (hi : cur prog pc i = some (.bar t)) (hj : cur prog pc j = some (.bar t')) : t = t' := by
  have a := site_of_bar (l := prog i) (k := pc i) hi; have b := site_of_bar (l := prog j) (k := pc j) hj
  rw [reach_sync hr i j, hsame i j, b] at a; exact (Option.some.inj a).symm

theorem apple_no_deadlock {pc : ι → Nat} (hst : Stuck (AStep prog) pc) : Done prog pc :=
  have h1 := stuck_no_op (fun _ => AStep.op) hst
  fun i => (h1 i).resolve_right fun ⟨t, h⟩ => hst _ (AStep.bar ⟨i, t, h⟩ h1)

theorem apple_terminates : ¬ ∃ f : Nat → (ι → Nat), ∀ n, AStep prog (f n) (f (n + 1)) :=
  no_infinite (remaining prog) fun _ _ h => astep_measure (prog := prog) h

theorem astep_of_sstep [Nonempty ι] {pc pc' : ι → Nat} (h : SStep prog pc pc') : AStep prog pc pc' := by
  cases h with
  | op hi => exact .op hi
  | bar hall =>
    rw [show (fun i => pc i + 1) = (fun i => if cur prog pc i = none then pc i else pc i + 1) from
      funext fun i => let ⟨_, h⟩ := hall i; by simp [h]]
    exact .bar ⟨Classical.ofNonempty, hall _⟩ fun i => .inr (hall i)

theorem sstep_of_astep_uniform (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length)
    {pc pc' : ι → Nat} (hs : Sync prog pc) (h : AStep prog pc pc') : SStep prog pc pc' := by
  cases h with
  | op hi => exact .op hi
  | bar hex hall =>
    obtain ⟨_, _, hi⟩ := hex
    have hb : ∀ k, ∃ t, cur prog pc k = some (.bar t) := fun k => (hall k).resolve_left fun hk => sync_bar_none_absurd huni hs hi hk
    rw [show (fun k => if cur prog pc k = none then pc k else pc k + 1) = (fun k => pc k + 1) from
      funext fun k => let ⟨_, h⟩ := hb k; by simp [h]]
    exact .bar hb

theorem reach_apple_iff [Nonempty ι] (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length) {pc : ι → Nat} :
    ReflTransGen (AStep prog) start pc ↔ ReflTransGen (SStep prog) start pc :=
  ⟨fun h => by induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (sstep_of_astep_uniform huni (reach_sync ih) hs),
   fun h => by induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (astep_of_sstep hs)⟩

end Sched

end AIRLean.Barriers
