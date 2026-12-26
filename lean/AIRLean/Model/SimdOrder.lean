import AIRLean.Model.Simd

/-!
# Which intra-SIMD-group conflicts are ordered under A-SIMD

`Simd.lean` proves the two basic facts at the top of a program: across a reconvergence point
the first part is issued first (`lockstep_order`), and the two arms of a branch can be issued
in either order (`divergent_unordered`). This file states them for instructions anywhere in a
structured program outside loops, which is what the interpreter's classification of a
same-SIMD-group conflict needs.

* `Before P i j` — `i` lies in the first part of a sequence whose second part holds `j`
  (nested in sequences and branch arms, not in a loop). In the program's control-flow graph,
  `j` is reachable from `i` without a back edge.
* `Arms P i j` — `i` and `j` lie in the two arms of one branch (nested likewise). Neither is
  reachable from the other.

## Theorems
* `before_ordered` — if `Before P i j` (labels distinct), no lock-step execution issues `j`
  before `i`: every lane's access at `i` happens before every lane's access at `j` (A-SIMD).
* `arms_both_orders` — if `Arms P i j`, for any two active lanes there is a lock-step execution
  that issues `i` (for the first lane) before `j` (for the second) and one that issues them the
  other way round. A conflict between the two arms is schedule dependent in the model. On the
  hardware the compiler fixes the order (MEASURED deterministic, `docs/apple-gpu.md` 1.2), so
  the interpreter keeps such conflicts SUSPECT: its sequential order need not be the GPU's.

## Interpreter
`Machine.divergent_lines` calls a same-SIMD-group pair "different arms of a divergent branch"
when neither block reaches the other in the CFG without back edges (`CFunc.reach`), the CFG
form of `Arms`; otherwise the pair is ordered as in `Before` (or both sit in one loop). The
correspondence between AIR control flow and `Prog` is not mechanised.
-/

namespace AIRLean.SimdOrder
open AIRLean.Simd
open scoped List

/-- `i` is before `j`: separated by a reconvergence point, outside loops. -/
inductive Before : Prog → Nat → Nat → Prop
  | seq {p q : Prog} {i j : Nat} : i ∈ p.labels → j ∈ q.labels → Before (.seq p q) i j
  | seqL {p q : Prog} {i j : Nat} : Before p i j → Before (.seq p q) i j
  | seqR {p q : Prog} {i j : Nat} : Before q i j → Before (.seq p q) i j
  | iteL {p q : Prog} {i j : Nat} : Before p i j → Before (.ite p q) i j
  | iteR {p q : Prog} {i j : Nat} : Before q i j → Before (.ite p q) i j

/-- `i` and `j` are in the two arms of one branch, outside loops. -/
inductive Arms : Prog → Nat → Nat → Prop
  | ite {p q : Prog} {i j : Nat} : i ∈ p.labels → j ∈ q.labels → Arms (.ite p q) i j
  | seqL {p q : Prog} {i j : Nat} : Arms p i j → Arms (.seq p q) i j
  | seqR {p q : Prog} {i j : Nat} : Arms q i j → Arms (.seq p q) i j
  | iteL {p q : Prog} {i j : Nat} : Arms p i j → Arms (.ite p q) i j
  | iteR {p q : Prog} {i j : Nat} : Arms q i j → Arms (.ite p q) i j

theorem before_labels {P : Prog} {i j : Nat} (h : Before P i j) :
    i ∈ P.labels ∧ j ∈ P.labels := by
  induction h with
  | seq hi hj => exact ⟨List.mem_append_left _ hi, List.mem_append_right _ hj⟩
  | seqL _ ih | iteL _ ih => exact ⟨List.mem_append_left _ ih.1, List.mem_append_left _ ih.2⟩
  | seqR _ ih | iteR _ ih => exact ⟨List.mem_append_right _ ih.1, List.mem_append_right _ ih.2⟩

/-- A two-element sublist of `t1 ++ t2` lies in `t1`, straddles, or lies in `t2`. -/
theorem pair_sublist_append {β : Type} {a b : β} {t1 t2 : List β} (h : [a, b] <+ t1 ++ t2) :
    [a, b] <+ t1 ∨ (a ∈ t1 ∧ b ∈ t2) ∨ [a, b] <+ t2 := by
  obtain ⟨r1, r2, he, h1, h2⟩ := List.sublist_append_iff.mp h
  match r1, r2, he with
  | [], _, rfl => exact .inr (.inr h2)
  | [x], [y], he => simp at he; obtain ⟨rfl, rfl⟩ := he; exact .inr (.inl ⟨h1.subset (by simp), h2.subset (by simp)⟩)
  | [x, y], [], he => simp at he; obtain ⟨rfl, rfl⟩ := he; exact .inl h1
  | [_], [], he | [_], _ :: _ :: _, he | _ :: _ :: _ :: _, _, he | [_, _], _ :: _, he => simp at he

private theorem before_ordered_append {p q : Prog} {M1 M2 : Mask} {t1 t2 : List (Nat × Mask)}
    (x1 : Exec p M1 t1) (x2 : Exec q M2 t2)
    (hdis : ∀ x ∈ p.labels, x ∉ q.labels) {e1 e2 : Nat × Mask}
    (hs : [e2, e1] <+ t1 ++ t2)
    (hL : (e1.1 ∈ p.labels ∧ e2.1 ∈ q.labels) ∨ (e1.1 ∈ p.labels ∧ e2.1 ∈ p.labels ∧ ¬ [e2, e1] <+ t1) ∨
      (e1.1 ∈ q.labels ∧ e2.1 ∈ q.labels ∧ ¬ [e2, e1] <+ t2)) : False := by
  have h2 := fun (h : e2 ∈ t1) => labels_of_exec x1 e2 h
  have h1' := fun (h : e1 ∈ t2) => labels_of_exec x2 e1 h
  rcases pair_sublist_append hs with h | ⟨m2, m1⟩ | h
  · rcases hL with ⟨_, hq⟩ | ⟨_, _, hn⟩ | ⟨_, hq, _⟩
    · exact hdis _ (h2 (h.subset (by simp))) hq
    · exact hn h
    · exact hdis _ (h2 (h.subset (by simp))) hq
  · rcases hL with ⟨_, hq⟩ | ⟨hp, _, _⟩ | ⟨_, hq, _⟩
    · exact hdis _ (h2 m2) hq
    · exact hdis _ hp (h1' m1)
    · exact hdis _ (h2 m2) hq
  · rcases hL with ⟨hp, _⟩ | ⟨hp, _, _⟩ | ⟨_, _, hn⟩
    · exact hdis _ hp (h1' (h.subset (by simp)))
    · exact hdis _ hp (h1' (h.subset (by simp)))
    · exact hn h

/-- **Order across a reconvergence point, anywhere outside loops.** If `i` is before `j`, no
lock-step execution issues `j` and later `i`. -/
theorem before_ordered {P : Prog} {M : Mask} {t : List (Nat × Mask)} (h : Exec P M t) :
    P.labels.Nodup → ∀ {i j : Nat}, Before P i j → ∀ {e1 e2 : Nat × Mask}, e1.1 = i →
      e2.1 = j → ¬ [e2, e1] <+ t := by
  induction h with
  | ins | loopEnd | loopIter => intro _ _ _ hb; cases hb
  | @seq p q M t1 t2 x1 x2 ih1 ih2 =>
    intro hnd i j hb e1 e2 h1 h2 hs
    have hnd' := List.nodup_append.mp hnd
    refine before_ordered_append x1 x2 (fun x hx hq => hnd'.2.2 x hx x hq rfl) hs ?_
    cases hb with
    | seq hi hj => exact .inl ⟨h1 ▸ hi, h2 ▸ hj⟩
    | seqL hb => exact .inr (.inl ⟨h1 ▸ (before_labels hb).1, h2 ▸ (before_labels hb).2, ih1 hnd'.1 hb h1 h2⟩)
    | seqR hb => exact .inr (.inr ⟨h1 ▸ (before_labels hb).1, h2 ▸ (before_labels hb).2, ih2 hnd'.2.1 hb h1 h2⟩)
  | @iteL p q M M1 M2 t1 t2 _ x1 x2 ih1 ih2 =>
    intro hnd i j hb e1 e2 h1 h2 hs
    have hnd' := List.nodup_append.mp hnd
    refine before_ordered_append x1 x2 (fun x hx hq => hnd'.2.2 x hx x hq rfl) hs ?_
    cases hb with
    | iteL hb => exact .inr (.inl ⟨h1 ▸ (before_labels hb).1, h2 ▸ (before_labels hb).2, ih1 hnd'.1 hb h1 h2⟩)
    | iteR hb => exact .inr (.inr ⟨h1 ▸ (before_labels hb).1, h2 ▸ (before_labels hb).2, ih2 hnd'.2.1 hb h1 h2⟩)
  | @iteR p q M M1 M2 t1 t2 _ x1 x2 ih1 ih2 =>
    intro hnd i j hb e1 e2 h1 h2 hs
    have hnd' := List.nodup_append.mp hnd
    refine before_ordered_append x2 x1 (fun x hx hp => hnd'.2.2 x hp x hx rfl) hs ?_
    cases hb with
    | iteL hb => exact .inr (.inr ⟨h1 ▸ (before_labels hb).1, h2 ▸ (before_labels hb).2, ih1 hnd'.1 hb h1 h2⟩)
    | iteR hb => exact .inr (.inl ⟨h1 ▸ (before_labels hb).1, h2 ▸ (before_labels hb).2, ih2 hnd'.2.1 hb h1 h2⟩)

/-- Every program has a lock-step execution for any mask. -/
theorem exec_exists : ∀ (P : Prog) (M : Mask), ∃ t, Exec P M t
  | .ins _, _ => ⟨_, .ins⟩
  | .seq p q, M => by
    obtain ⟨t1, h1⟩ := exec_exists p M
    obtain ⟨t2, h2⟩ := exec_exists q M
    exact ⟨_, .seq h1 h2⟩
  | .ite p q, M => by
    obtain ⟨t1, h1⟩ := exec_exists p M
    obtain ⟨t2, h2⟩ := exec_exists q (fun _ => false)
    exact ⟨_, .iteL (fun l => by simp) h1 h2⟩
  | .loop _, _ => ⟨_, .loopEnd⟩

/-- An instruction of the program is issued with the whole mask in some execution. -/
theorem exec_mem : ∀ (P : Prog) (M : Mask) {i : Nat}, i ∈ P.labels → ∃ t, Exec P M t ∧ (i, M) ∈ t
  | .ins _, _, _, hi => by
    simp [Prog.labels] at hi; subst hi; exact ⟨_, .ins, by simp⟩
  | .seq p q, M, i, hi => by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨t1, h1, m1⟩ := exec_mem p M hi
      obtain ⟨t2, h2⟩ := exec_exists q M
      exact ⟨_, .seq h1 h2, List.mem_append_left _ m1⟩
    · obtain ⟨t1, h1⟩ := exec_exists p M
      obtain ⟨t2, h2, m2⟩ := exec_mem q M hi
      exact ⟨_, .seq h1 h2, List.mem_append_right _ m2⟩
  | .ite p q, M, i, hi => by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨t1, h1, m1⟩ := exec_mem p M hi
      obtain ⟨t2, h2⟩ := exec_exists q (fun _ => false)
      exact ⟨_, .iteL (fun l => by simp) h1 h2, List.mem_append_left _ m1⟩
    · obtain ⟨t1, h1⟩ := exec_exists p (fun _ => false)
      obtain ⟨t2, h2, m2⟩ := exec_mem q M hi
      exact ⟨_, .iteR (fun l => by simp) h1 h2, List.mem_append_left _ m2⟩
  | .loop p, M, i, hi => by
    obtain ⟨t1, h1, m1⟩ := exec_mem p M hi
    exact ⟨_, .loopIter (fun _ h => h) h1 .loopEnd, List.mem_append_left _ m1⟩

private theorem lift_orders {P1 P2 : Prog} {M : Mask} {i j l1 l2 : Nat}
    (f : List (Nat × Mask) → List (Nat × Mask))
    (hf : ∀ t, Exec P1 M t → Exec P2 M (f t) ∧ t <+ f t)
    (h : ∃ t t' M1 M2, Exec P1 M t ∧ Exec P1 M t' ∧ M1 l1 = true ∧ M2 l2 = true ∧
      [(i, M1), (j, M2)] <+ t ∧ [(j, M2), (i, M1)] <+ t') :
    ∃ t t' M1 M2, Exec P2 M t ∧ Exec P2 M t' ∧ M1 l1 = true ∧ M2 l2 = true ∧
      [(i, M1), (j, M2)] <+ t ∧ [(j, M2), (i, M1)] <+ t' :=
  let ⟨t, t', M1, M2, x, x', k1, k2, s, s'⟩ := h
  ⟨f t, f t', M1, M2, (hf t x).1, (hf t' x').1, k1, k2, s.trans (hf t x).2, s'.trans (hf t' x').2⟩

/-- **The two arms of a branch are unordered, anywhere outside loops.** For two distinct
active lanes `l1`, `l2`, some lock-step execution issues `i` for `l1` before `j` for `l2`,
and another issues them the other way round. -/
theorem arms_both_orders {P : Prog} {i j : Nat} (ha : Arms P i j) :
    ∀ {M : Mask} {l1 l2 : Nat}, M l1 = true → M l2 = true → l1 ≠ l2 →
      ∃ t t' M1 M2, Exec P M t ∧ Exec P M t' ∧ M1 l1 = true ∧ M2 l2 = true ∧
        [(i, M1), (j, M2)] <+ t ∧ [(j, M2), (i, M1)] <+ t' := by
  induction ha with
  | @ite p q i j hi hj =>
    intro M l1 l2 h1 h2 hne
    let M1 : Mask := fun l => l == l1
    let M2 : Mask := fun l => M l && l != l1
    have hs : Split M M1 M2 := fun l => by
      by_cases hl : l = l1
      · subst hl; simp [M1, M2, h1]
      · simp [M1, M2, beq_false_of_ne hl, bne]
    obtain ⟨t1, x1, m1⟩ := exec_mem p M1 hi
    obtain ⟨t2, x2, m2⟩ := exec_mem q M2 hj
    exact ⟨t1 ++ t2, t2 ++ t1, M1, M2, .iteL hs x1 x2, .iteR hs x1 x2, by simp [M1],
      by simp [M2, h2, Ne.symm hne],
      List.Sublist.append (List.singleton_sublist.mpr m1) (List.singleton_sublist.mpr m2),
      List.Sublist.append (List.singleton_sublist.mpr m2) (List.singleton_sublist.mpr m1)⟩
  | @seqL p q _ _ _ ih =>
    intro M l1 l2 h1 h2 hne; obtain ⟨tq, xq⟩ := exec_exists q M
    exact lift_orders (· ++ tq) (fun _ x => ⟨.seq x xq, List.sublist_append_left _ _⟩) (ih h1 h2 hne)
  | @seqR p q _ _ _ ih =>
    intro M l1 l2 h1 h2 hne; obtain ⟨tp, xp⟩ := exec_exists p M
    exact lift_orders (tp ++ ·) (fun _ x => ⟨.seq xp x, List.sublist_append_right _ _⟩) (ih h1 h2 hne)
  | @iteL p q _ _ _ ih =>
    intro M l1 l2 h1 h2 hne; obtain ⟨tq, xq⟩ := exec_exists q (fun _ => false)
    exact lift_orders (· ++ tq) (fun _ x => ⟨.iteL (fun _ => by simp) x xq, List.sublist_append_left _ _⟩) (ih h1 h2 hne)
  | @iteR p q _ _ _ ih =>
    intro M l1 l2 h1 h2 hne; obtain ⟨tp, xp⟩ := exec_exists p (fun _ => false)
    exact lift_orders (· ++ tp) (fun _ x => ⟨.iteR (fun _ => by simp) xp x, List.sublist_append_left _ _⟩) (ih h1 h2 hne)

end AIRLean.SimdOrder
