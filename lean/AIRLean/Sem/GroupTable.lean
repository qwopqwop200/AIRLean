import AIRLean.Access.AccessGroup
import AIRLean.Sem.GroupSafe

/-!
# `accesscheck` on the scheduler's own tables

The scheduler (`Sem/Group.lean`) logs every access as a `Row` and prints it as a table line
(`Row.line`). `toLine` is the parsed form of that line. `accsOf_toLine`: the per-byte lists
`accesscheck` groups (`AccessGroup.accsOf`) are `GroupSpec.accsAt`, the lists the scheduler's
theorems are stated on. So `badU_nil_iff`: `accesscheck` prints no `u` line for the table exactly
when `GroupSafe.TableSafe` holds, the hypothesis of `run_uniqueL` and `sched_indepL`.
Not proved: printing and re-reading the text (`Row.line`, `AccessCheck.parseLine`, the hex value),
tested by `tests/lean/test_lean_group.py`.
-/

namespace AIRLean.Sem.Group
open AIRLean.AccessSets

/-- A row as `accesscheck` reads it back. -/
def Row.toLine (r : Row) : Line :=
  { tg := r.tg, ep := r.epoch, space := r.loc.space, store := r.loc.alloc, off := r.loc.off,
    size := r.size, kind := r.kind, val := fun i => (r.val.data[i]?.getD 0).toNat,
    th := r.thread }

theorem range_filter_add (off x : Nat) : ∀ n : Nat,
    (List.range n).filter (fun i => off + i = x) = if off ≤ x ∧ x < off + n then [x - off] else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, range_filter_add off x n]
    by_cases h : off + n = x
    · subst h; simp
    · by_cases h2 : off ≤ x ∧ x < off + n
      · simp [h, h2, show off ≤ x ∧ x < off + (n + 1) by omega]
      · simp only [h2, ite_false, List.nil_append, List.filter_cons, List.filter_nil, h,
          decide_false, Bool.false_eq_true]
        rw [ite_eq_right (by omega)]

theorem at?_append {κ : Type} [BEq κ] (p q : List (κ × Acc)) (k : κ) :
    at? (p ++ q) k = at? p k ++ at? q k := by
  simp [at?, List.filter_append]

theorem at?_toLine (r : Row) (tg e : Nat) (a : Loc) :
    at? r.toLine.ivAccs (tg, e, a.space, a.alloc, a.off) =
      if r.tg = tg ∧ r.epoch = e ∧ covers r a then
        [⟨r.thread, r.kind, (r.val.data[a.off - r.loc.off]?.getD 0).toNat⟩]
      else [] := by
  unfold at? Line.ivAccs
  rw [List.filter_map]
  by_cases h : r.tg = tg ∧ r.epoch = e ∧ r.loc.space = a.space ∧ r.loc.alloc = a.alloc
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hf : ((fun p : IKey × Acc => p.1 == (tg, e, a.space, a.alloc, a.off)) ∘
        fun i => ((r.toLine.tg, r.toLine.ep, r.toLine.space, r.toLine.store, r.toLine.off + i),
          (⟨r.toLine.th, r.toLine.kind, r.toLine.val i⟩ : Acc))) =
        fun i => decide (r.loc.off + i = a.off) := by
      funext i
      simp only [Row.toLine, Function.comp, h1, h2, h3, h4]
      by_cases hi : r.loc.off + i = a.off <;> simp [hi]
    rw [hf, range_filter_add]
    unfold covers
    by_cases hc : r.loc.off ≤ a.off ∧ a.off < r.loc.off + r.size
    · simp [hc, h1, h2, h3, h4, Row.toLine]
    · simp only [Row.toLine] at hc ⊢; simp [hc]
  · have hf : ((fun p : IKey × Acc => p.1 == (tg, e, a.space, a.alloc, a.off)) ∘
        fun i => ((r.toLine.tg, r.toLine.ep, r.toLine.space, r.toLine.store, r.toLine.off + i),
          (⟨r.toLine.th, r.toLine.kind, r.toLine.val i⟩ : Acc))) = fun _ => false := by
      funext i; simp only [Row.toLine, Function.comp]
      simp only [not_and] at h
      by_cases h1 : r.tg = tg <;> by_cases h2 : r.epoch = e <;>
        by_cases h3 : r.loc.space = a.space <;> simp_all
    rw [hf]
    unfold covers
    rw [ite_eq_right (by omega)]
    simp

/-- **The lists `accesscheck` groups are the scheduler's.** -/
theorem accsOf_toLine (log : List Row) (tg e : Nat) (a : Loc) :
    accsOf (log.map Row.toLine) (tg, e, a.space, a.alloc, a.off) = accsAt log tg e a := by
  induction log with
  | nil => simp [accsOf, at?, accsAt]
  | cons r log ih =>
    simp only [accsOf, List.map_cons, List.flatMap_cons, at?_append] at ih ⊢
    rw [ih, at?_toLine]
    unfold accsAt
    rw [List.filterMap_cons]
    split <;> simp_all

/-- **No `u` line is `TableSafe`.** `accesscheck` prints no `u` line for the scheduler's table
exactly when the hypothesis of `run_uniqueL` and `sched_indepL` holds. -/
theorem badU_nil_iff (log : List Row) :
    bad safeB (ivTable (log.map Row.toLine)) = [] ↔ TableSafe log := by
  rw [badU_nil]
  constructor
  · intro h tg e a
    rw [← accsOf_toLine]; exact h _
  · intro h ⟨tg, e, s, al, off⟩
    have := h tg e ⟨s, al, off⟩
    rwa [← accsOf_toLine] at this

end AIRLean.Sem.Group
