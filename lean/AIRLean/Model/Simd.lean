/-! # A-SIMD: lock-step execution of a SIMD group (`lockstep_order`, `divergent_unordered`) -/

namespace AIRLean.Simd

/-- Structured SIMD-group programs over instruction labels. -/
inductive Prog where | ins (i : Nat) | seq (p q : Prog) | ite (p q : Prog) | loop (p : Prog)

def Prog.labels : Prog → List Nat
  | .ins i => [i] | .seq p q | .ite p q => p.labels ++ q.labels | .loop p => p.labels

abbrev Mask := Nat → Bool

def Split (M M1 M2 : Mask) : Prop := ∀ l, (M l = (M1 l || M2 l)) ∧ ¬ (M1 l ∧ M2 l)

inductive Exec : Prog → Mask → List (Nat × Mask) → Prop
  | ins {i : Nat} {M : Mask} : Exec (.ins i) M [(i, M)]
  | seq {p q : Prog} {M : Mask} {t1 t2 : List (Nat × Mask)} :
      Exec p M t1 → Exec q M t2 → Exec (.seq p q) M (t1 ++ t2)
  | iteL {p q : Prog} {M M1 M2 : Mask} {t1 t2 : List (Nat × Mask)} :
      Split M M1 M2 → Exec p M1 t1 → Exec q M2 t2 → Exec (.ite p q) M (t1 ++ t2)
  | iteR {p q : Prog} {M M1 M2 : Mask} {t1 t2 : List (Nat × Mask)} :
      Split M M1 M2 → Exec p M1 t1 → Exec q M2 t2 → Exec (.ite p q) M (t2 ++ t1)
  | loopEnd {p : Prog} {M : Mask} : Exec (.loop p) M []
  | loopIter {p : Prog} {M M' : Mask} {t1 t2 : List (Nat × Mask)} :
      (∀ l, M' l = true → M l = true) → Exec p M' t1 → Exec (.loop p) M' t2 →
      Exec (.loop p) M (t1 ++ t2)

def ASimd (HW : Prog → Mask → List (Nat × Mask) → Prop) : Prop :=
  ∀ P M t, HW P M t → Exec P M t

theorem labels_of_exec {P : Prog} {M : Mask} {t : List (Nat × Mask)} (h : Exec P M t) :
    ∀ e ∈ t, e.1 ∈ P.labels := by
  induction h with
  | ins => intro e he; simp at he; subst he; simp [Prog.labels]
  | seq _ _ ih1 ih2 | iteL _ _ _ ih1 ih2 =>
    intro e he; exact (List.mem_append.mp he).elim (fun h => List.mem_append_left _ (ih1 e h)) (fun h => List.mem_append_right _ (ih2 e h))
  | iteR _ _ _ ih1 ih2 =>
    intro e he; exact (List.mem_append.mp he).elim (fun h => List.mem_append_right _ (ih2 e h)) (fun h => List.mem_append_left _ (ih1 e h))
  | loopEnd => intro _ he; simp at he
  | loopIter _ _ _ ih1 ih2 => intro e he; exact (List.mem_append.mp he).elim (ih1 e) (ih2 e)

theorem pos_split {β : Type} {t1 t2 : List β} {k : Nat} (hk : k < (t1 ++ t2).length) :
    (k < t1.length ∧ (t1 ++ t2)[k] ∈ t1) ∨ (t1.length ≤ k ∧ (t1 ++ t2)[k] ∈ t2) :=
  if h : k < t1.length then .inl ⟨h, by rw [List.getElem_append_left h]; exact List.getElem_mem h⟩
  else .inr ⟨Nat.le_of_not_lt h, by rw [List.getElem_append_right (Nat.le_of_not_lt h)]; exact List.getElem_mem _⟩

theorem lockstep_order {p q : Prog} {M : Mask} {t : List (Nat × Mask)}
    (hdis : ∀ x ∈ p.labels, x ∉ q.labels) (h : Exec (.seq p q) M t)
    {k1 k2 : Nat} (h1 : k1 < t.length) (h2 : k2 < t.length)
    (hp : t[k1].1 ∈ p.labels) (hq : t[k2].1 ∈ q.labels) : k1 < k2 := by
  cases h with
  | @seq _ _ _ t1 t2 e1 e2 =>
    rcases pos_split h1 with ⟨hk1, _⟩ | ⟨_, hm1⟩
    · rcases pos_split h2 with ⟨_, hm2⟩ | ⟨hk2, _⟩
      · exact absurd hq (hdis _ (labels_of_exec e1 _ hm2))
      · exact Nat.lt_of_lt_of_le hk1 hk2
    · exact absurd (labels_of_exec e2 _ hm1) (hdis _ hp)

theorem divergent_unordered {p q : Prog} {M M1 M2 : Mask} {t1 t2 : List (Nat × Mask)}
    (hs : Split M M1 M2) (e1 : Exec p M1 t1) (e2 : Exec q M2 t2) :
    Exec (.ite p q) M (t1 ++ t2) ∧ Exec (.ite p q) M (t2 ++ t1) :=
  ⟨Exec.iteL hs e1 e2, Exec.iteR hs e1 e2⟩

end AIRLean.Simd
