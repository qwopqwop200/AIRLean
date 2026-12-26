import AIRLean.IR.Syntax

/-!
# Shared Proof Combinators and Domain Tactics (`AIRLean.IR.ProofUtil`)

Lightweight, acyclic proof-engineering utilities shared across `IR/`, `Hazard/`, `Overflow/`,
`Check/`, `Model/`, `Rec/`, `Verdict/`, and `Fuzz/`.

Design constraints:
* Imports ONLY `AIRLean.IR.Syntax` (zero `import Lean` overhead, zero import cycles).
* Zero `initialize` / `register_simp_attr` declarations so `AxiomAudit.lean` and
  `StatementsAudit.lean` remain free of unapproved `regularInitAttr` hooks.
* Targeted `ir_norm` simplification via `simp only [...]` (never global `simp [*]`).
* Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, `partial def`,
  `unsafe`, or `maxHeartbeats` overrides.
-/

namespace AIRLean.IR.ProofUtil

/-! ## 1. Guard, `Option`, `Except`, and `EStateM` Inversion -/

theorem ite_some_eq_some {α : Type} {p : Prop} [Decidable p] {v x : α} :
    (if p then some v else none) = some x ↔ p ∧ x = v := by split <;> simp_all [eq_comm]
theorem ite_bool_some_eq_some {α : Type} {b : Bool} {v x : α} :
    (if b then some v else none) = some x ↔ b = true ∧ x = v := by cases b <;> simp [eq_comm]
theorem ite_some_eq_none {α : Type} {p : Prop} [Decidable p] {v : α} :
    (if p then some v else none) = none ↔ ¬ p := by split <;> simp_all
theorem ite_bool_some_eq_none {α : Type} {b : Bool} {v : α} :
    (if b then some v else none) = none ↔ b = false := by cases b <;> simp
theorem option_orElse_eq_some {α : Type} {a b : Option α} {x : α} :
    (a <|> b) = some x ↔ a = some x ∨ (a = none ∧ b = some x) := by
  cases a <;> simp [OrElse.orElse, Option.orElse]
theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by cases x <;> simp [bind, Option.bind]
theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by cases x <;> simp [bind, Except.bind]
theorem except_map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {v : β} :
    (f <$> x) = .ok v ↔ ∃ a, x = .ok a ∧ f a = v := by cases x <;> simp [Functor.map, Except.map]
theorem except_ite_ok {ε α : Type} {c : Prop} [Decidable c] {a b : Except ε α} {v : α} :
    (if c then a else b) = .ok v ↔ (c ∧ a = .ok v) ∨ (¬ c ∧ b = .ok v) := by
  by_cases hc : c <;> simp [hc]
theorem estatem_bind_ok {ε σ α β : Type} {x : EStateM ε σ α} {f : α → EStateM ε σ β}
    {s s' : σ} {v : β} :
    (x >>= f).run s = .ok v s' ↔ ∃ a s1, x.run s = .ok a s1 ∧ (f a).run s1 = .ok v s' := by
  rw [EStateM.run_bind]; cases hx : x.run s <;> grind
theorem estatem_map_ok {ε σ α β : Type} {f : α → β} {x : EStateM ε σ α} {s s' : σ} {b : β} :
    (f <$> x).run s = .ok b s' ↔ ∃ a, x.run s = .ok a s' ∧ f a = b := by
  change (match x.run s with
    | EStateM.Result.ok a s1 => EStateM.Result.ok (f a) s1
    | EStateM.Result.error e s1 => EStateM.Result.error e s1) = .ok b s' ↔ _
  cases hx : x.run s <;> grind
theorem estatem_ite_ok {ε σ α : Type} {c : Prop} [Decidable c] {a b : EStateM ε σ α}
    {s s' : σ} {v : α} :
    (if c then a else b).run s = .ok v s' ↔
      (c ∧ a.run s = .ok v s') ∨ (¬ c ∧ b.run s = .ok v s') := by by_cases hc : c <;> simp [hc]
theorem estatem_jp_ite_ok {ε σ α β : Type} {c : Prop} [Decidable c]
    {x : EStateM ε σ β} {jp : β → EStateM ε σ α} {b0 : β} {s s' : σ} {v : α}
    (h : (if c then x >>= jp else jp b0).run s = .ok v s') :
    ∃ b1 s1, (jp b1).run s1 = .ok v s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; obtain ⟨b1, s1, _, hjp⟩ := estatem_bind_ok.mp h; exact ⟨b1, s1, hjp⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨b0, s, h⟩

/-! ## 2. `Bool`, `List`, `Array`, Lookup, `Nodup`, and Fold Combinators -/

theorem nodup_map_fst_inj {α β : Type} {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup)
    {k : α} {v₁ v₂ : β} (h₁ : (k, v₁) ∈ l) (h₂ : (k, v₂) ∈ l) : v₁ = v₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · cases h₂'; rfl
    · exact absurd ⟨(k, v₂), h₂', rfl⟩ hnd.1
    · subst h₂'; exact absurd ⟨(k, v₁), h₁', rfl⟩ hnd.1
    · exact ih hnd.2 h₁' h₂'
theorem foldl_inv {α β : Type} {P : β → Prop} {f : β → α → β} {xs : List α} {init : β}
    (h0 : P init) (hstep : ∀ acc x, x ∈ xs → P acc → P (f acc x)) : P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x rest ih =>
    exact ih (hstep init x List.mem_cons_self h0)
      (fun acc y hy => hstep acc y (List.mem_cons_of_mem x hy))
theorem foldl_add_le {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) {init₁ init₂ : Nat} (hi : init₁ ≤ init₂) :
    xs.foldl (fun acc x => acc + f x) init₁ ≤ xs.foldl (fun acc x => acc + g x) init₂ := by
  induction xs generalizing init₁ init₂ with
  | nil => exact hi
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx := h x List.mem_cons_self
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) (by omega)
theorem array_getD_true_lt {a : Array Bool} {i : Nat} (h : a.getD i false = true) :
    i < a.size := by unfold Array.getD at h; split at h <;> first | assumption | cases h
theorem array_mem_of_getElem? {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size ∧ x ∈ a.toList := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h; exact ⟨hi, Array.getElem_mem_toList hi⟩

/-! ## 3. Reachability, Bounded Maximum, Forward Scan, and Half-Open Intervals -/

/-- Reflexive-transitive closure of a directed edge relation `r`. -/
inductive Reach {α : Type} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : Reach r a a
  | tail {a b c : α} : Reach r a b → r b c → Reach r a c

/-- Non-empty transitive closure of a directed edge relation `r`. -/
inductive ReachPlus {α : Type} (r : α → α → Prop) : α → α → Prop
  | single {a b : α} : r a b → ReachPlus r a b
  | tail {a b c : α} : ReachPlus r a b → r b c → ReachPlus r a c

theorem Reach.single {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) : Reach r a b := .tail (.refl a) h
theorem Reach.trans {α : Type} {r : α → α → Prop} {a b c : α}
    (h₁ : Reach r a b) (h₂ : Reach r b c) : Reach r a c := by
  induction h₂ with | refl => exact h₁ | tail _ hs ih => exact .tail ih hs
theorem ReachPlus.trans {α : Type} {r : α → α → Prop} {a b c : α}
    (h₁ : ReachPlus r a b) (h₂ : ReachPlus r b c) : ReachPlus r a c := by
  induction h₂ with | single hs => exact .tail h₁ hs | tail _ hs ih => exact .tail ih hs
/-! ## 4. `Nat` Bitwise, `BitVec` / `KnownBits`, and `IR.Syntax` Helpers -/

/-! ## 5. Targeted Normalization (`ir_norm`) and Domain Tactic Macros -/

/-- Targeted `ir_norm` with extra caller-supplied rewrite lemmas (single `simp only` pass; never global `simp [*]`). -/
macro "ir_norm" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [
      Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      Bool.not_eq_true', Bool.not_eq_false', Bool.not_not,
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
      Option.some.injEq, Except.ok.injEq, Except.error.injEq,
      AIRLean.IR.ProofUtil.ite_some_eq_some, AIRLean.IR.ProofUtil.ite_bool_some_eq_some,
      AIRLean.IR.ProofUtil.ite_some_eq_none, AIRLean.IR.ProofUtil.ite_bool_some_eq_none,
      AIRLean.IR.ProofUtil.option_orElse_eq_some, AIRLean.IR.ProofUtil.option_bind_eq_some,
      AIRLean.IR.ProofUtil.except_bind_ok, AIRLean.IR.ProofUtil.except_map_ok,
      List.mem_cons, List.mem_append, List.mem_map, List.mem_filter, List.mem_filterMap,
      List.mem_flatMap, List.any_eq_true, List.all_eq_true,
      Array.any_eq_true, Array.all_eq_true_iff_forall_mem, Array.size_push,
      ↓reduceIte, $xs,*] $(loc)?)

/-- Targeted normalization using `simp only [...]` (never global `simp [*]`). -/
macro "ir_norm" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| ir_norm [] $(loc)?)

/-- Peel `Except`/`Option` monadic binds and decision splits in `h`, closing `.error`/`.none` branches. -/
macro "ir_bind_cases" h:ident : tactic =>
  `(tactic| (
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Option.bind] at $h:ident
    repeat' (first | cases $h:ident | split at $h:ident)))

/-- Peel nested `if`/`match` decision trees in `h` (or in the goal), closing contradictory branches. -/
macro "ir_split_cases" h:(ident)? : tactic =>
  match h with
  | some h => `(tactic| repeat' (first | cases $h:ident | split at $h:ident))
  | none => `(tactic| repeat' split)

/-- Normalize boolean/container hypotheses with `ir_norm` and discharge with `grind`. -/
macro "ir_bool_grind" : tactic => `(tactic| ((try ir_norm at *); grind))

/-- Normalize boolean/container hypotheses with `ir_norm` and discharge linear arithmetic with `omega`. -/
macro "ir_omega" : tactic => `(tactic| ((try ir_norm at *); omega))

end AIRLean.IR.ProofUtil
