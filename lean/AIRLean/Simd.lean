/-!
# A-SIMD: lock-step execution of a SIMD group

`Phases.lean` lets the lanes of a SIMD group interleave freely between collectives, so a
conflict between two lanes of one SIMD group with no `simdgroup_barrier` or collective between
them is unordered there, and the interpreter reports it as SUSPECT (`docs/lean.md`, condition
3). Apple GPUs run the lanes of a SIMD group in lock-step. This file states that as an
assumption and proves what it gives.

## Model
A structured program (`Prog`): instructions (`ins i`, `i` an instruction label), sequences,
two-armed branches and loops. A lock-step execution (`Exec P M t`) of a SIMD group with active
lanes `M` is the list `t` of (instruction, active lanes) the group issues, in issue order:
* `seq p q` runs `p` with the active lanes, then `q` with the same lanes: the lanes reconverge
  at the end of `p` (the immediate post-dominator);
* `ite p q` splits the active lanes between the arms (any split: lane data are abstracted
  away) and runs one arm after the other, **in either order** (the compiler chooses; MEASURED
  on M4: reader side first in the probe);
* `loop p` runs `p` with some of the active lanes, then the loop again with those lanes, until
  it stops (lanes that leave wait at the exit).
Masks are not constrained beyond the splits, so `Exec` over-approximates the hardware's
executions; an ordering that holds in every `Exec` holds on the hardware under A-SIMD.

**A-SIMD (assumption, `ASimd`):** every hardware execution of a SIMD group running `P` with
active lanes `M` issues a trace `t` with `Exec P M t`, and every lane's effect of the
instruction at position `k` happens before every lane's effect of the instruction at a later
position. MEASURED support: convergent store-then-load-neighbour between lanes of one SIMD
group never stale, 0 of 5.2e8 (`docs/apple-gpu.md`, `execution.lockstep`); the same pattern
between SIMD groups was stale 97% of the time, so A-SIMD is about one SIMD group only.

## Theorems
* `lockstep_order` — in `seq p q`, every instruction of `p` is issued before every instruction
  of `q`, in every lock-step execution: a conflict between an access in `p` and an access in `q`
  is ordered the same way in every execution (convergent code, a reconvergence point between
  them).
* `divergent_unordered` — for `ite p q` with both arms active, there are lock-step executions
  that issue `p` first and executions that issue `q` first: a conflict between the two arms
  stays schedule dependent (SUSPECT).

## Not covered
Loops around the two accesses (iterations alternate: each pair is ordered, but in different
directions), unstructured control flow, and the interpreter rule that would use
`lockstep_order` to drop convergent same-SIMD-group conflicts. The interpreter runs the lanes
one after another, so its values for such kernels are not the lock-step values even when the
order is fixed. Nested positions: `SimdOrder.lean`; communication across collectives in
`Phases.lean`'s model: `SimdPhases.lean`.
-/

namespace AIRLean.Simd

/-- Structured SIMD-group programs over instruction labels. -/
inductive Prog where
  | ins (i : Nat)
  | seq (p q : Prog)
  | ite (p q : Prog)
  | loop (p : Prog)

/-- The instruction labels of a program. -/
def Prog.labels : Prog → List Nat
  | .ins i => [i]
  | .seq p q => p.labels ++ q.labels
  | .ite p q => p.labels ++ q.labels
  | .loop p => p.labels

/-- Active lanes. -/
abbrev Mask := Nat → Bool

/-- `M1` and `M2` split `M`. -/
def Split (M M1 M2 : Mask) : Prop := ∀ l, (M l = (M1 l || M2 l)) ∧ ¬ (M1 l ∧ M2 l)

/-- Lock-step executions: the (instruction, active lanes) the SIMD group issues, in order. -/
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

/-- **A-SIMD**, for a set `HW P M` of the traces the hardware can issue: each is a lock-step
execution. (The second half of the assumption, that positions in the trace order the lanes'
effects, is what "position `k1` before position `k2`" means in the theorems below.) -/
def ASimd (HW : Prog → Mask → List (Nat × Mask) → Prop) : Prop :=
  ∀ P M t, HW P M t → Exec P M t

/-- Every issued instruction is one of the program's. -/
theorem labels_of_exec {P : Prog} {M : Mask} {t : List (Nat × Mask)} (h : Exec P M t) :
    ∀ e ∈ t, e.1 ∈ P.labels := by
  induction h with
  | ins => intro e he; simp at he; subst he; simp [Prog.labels]
  | seq _ _ ih1 ih2 =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (ih1 e h)
    · exact List.mem_append_right _ (ih2 e h)
  | iteL _ _ _ ih1 ih2 =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (ih1 e h)
    · exact List.mem_append_right _ (ih2 e h)
  | iteR _ _ _ ih1 ih2 =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_right _ (ih2 e h)
    · exact List.mem_append_left _ (ih1 e h)
  | loopEnd => intro e he; simp at he
  | loopIter _ _ _ ih1 ih2 =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact ih1 e h
    · exact ih2 e h

/-- In `t1 ++ t2`, a position whose entry is not in `t2` lies in `t1`, and one whose entry is
not in `t1` lies in `t2`. -/
theorem pos_split {β : Type} {t1 t2 : List β} {k : Nat} (hk : k < (t1 ++ t2).length) :
    (k < t1.length ∧ (t1 ++ t2)[k] ∈ t1) ∨ (t1.length ≤ k ∧ (t1 ++ t2)[k] ∈ t2) := by
  by_cases h : k < t1.length
  · left; refine ⟨h, ?_⟩
    rw [List.getElem_append_left h]; exact List.getElem_mem h
  · right
    have h' : t1.length ≤ k := Nat.le_of_not_lt h
    refine ⟨h', ?_⟩
    rw [List.getElem_append_right h']
    exact List.getElem_mem _

/-- **Lock-step order across a reconvergence point.** In every lock-step execution of
`seq p q` (labels of `p` and `q` disjoint), every issue of an instruction of `p` comes before
every issue of an instruction of `q`. -/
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

/-- **Divergent arms are unordered.** If both arms of `ite p q` have a lock-step execution
for their share of the lanes, the group can issue them in either order. -/
theorem divergent_unordered {p q : Prog} {M M1 M2 : Mask} {t1 t2 : List (Nat × Mask)}
    (hs : Split M M1 M2) (e1 : Exec p M1 t1) (e2 : Exec q M2 t2) :
    Exec (.ite p q) M (t1 ++ t2) ∧ Exec (.ite p q) M (t2 ++ t1) :=
  ⟨Exec.iteL hs e1 e2, Exec.iteR hs e1 e2⟩

/-- In particular, an instruction issued in `p` and one issued in `q` (nonempty arm traces)
appear in both orders. -/
theorem divergent_both_orders {p q : Prog} {M M1 M2 : Mask} {a b : Nat × Mask}
    {t1 t2 : List (Nat × Mask)} (hs : Split M M1 M2) (e1 : Exec p M1 (a :: t1))
    (e2 : Exec q M2 (b :: t2)) :
    ∃ t t', Exec (.ite p q) M t ∧ Exec (.ite p q) M t' ∧ t.head? = some a ∧ t'.head? = some b :=
  ⟨_, _, Exec.iteL hs e1 e2, Exec.iteR hs e1 e2, rfl, rfl⟩

end AIRLean.Simd
