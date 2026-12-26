import Std.Data.HashMap.Lemmas
import AIRLean.IR.Syntax

/-!
# Shared proof combinators & domain tactic macros (`AIRLean.Prove.ProofUtil`)

Lightweight, cycle-free proof utilities for `AIRLean/Prove/*`:
1. Generic `StateT σ (Except ε)` run-inversion, `foldlM`, `foldlM` over `List.range`, and `mapM`.
2. Pure `Except`, `Option`, `List.mapM`, `List.foldl`, and `forIn` combinators.
3. `Std.HashMap` and `Array` frame lemmas (`get?_insert`, `getD`, `set!`, `push`).
4. `UInt64`, `BitVec`, `Bool`, `ite`, and `FKind` normalization lemmas.
5. `Rat` / `2^k` / `Rat.abs` helper lemmas (shared by `Roundoff*`, `FpCert`, `VerifiedRewrites`).
6. Curated tactic macros (`prove_norm`, `prove_norm_omega`, `prove_bv_norm`, `prove_bv_lsb`,
   `prove_bv_grind`, `prove_split_bind`, `prove_opt_bind`, `prove_split_some`).

Note: `prove_norm` is implemented as a curated `simp only` tactic macro rather than
`register_simp_attr`, because `AxiomAudit.lean` and `StatementsAudit.lean` reject `initialize`
(`regularInitAttr`) entries outside the 4 whitelisted runtime caches in `AIRLean.*`.
-/

namespace AIRLean.Prove.ProofUtil

/-! ## 1. Generic `StateT σ (Except ε)` combinators -/

section StateExcept
variable {σ ε α β γ : Type}

theorem stateExcept_bind_ok {m : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β}
    {s s'' : σ} {b : β} (h : (m >>= f).run s = .ok (b, s'')) :
    ∃ a s', m.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr; exact ⟨r.1, r.2, hr, h⟩

theorem stateExcept_pure_ok {a b : α} {s s' : σ}
    (h : (pure a : StateT σ (Except ε) α).run s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem stateExcept_throw_ok {e : ε} {b : α} {s s' : σ}
    (h : (throw e : StateT σ (Except ε) α).run s = .ok (b, s')) : False := by
  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, liftM, monadLift,
    MonadLift.monadLift, bind, Except.bind, Except.error] at h; cases h

theorem stateExcept_get_ok {a s s' : σ}
    (h : (get : StateT σ (Except ε) σ).run s = .ok (a, s')) : a = s ∧ s' = s := by
  simp only [StateT.run, get, getThe, MonadState.get, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem stateExcept_modifyGet_ok {f : σ → α × σ} {a : α} {s s' : σ}
    (h : (modifyGet f : StateT σ (Except ε) α).run s = .ok (a, s')) : f s = (a, s') := by
  simp only [StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq] at h; exact h

theorem stateExcept_modify_ok {f : σ → σ} {u : Unit} {s s' : σ}
    (h : (modify f : StateT σ (Except ε) Unit).run s = .ok (u, s')) : s' = f s := by
  simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem stateExcept_foldlM_ok {Le : σ → σ → Prop}
    (hrefl : ∀ s, Le s s) (htrans : ∀ {a b c}, Le a b → Le b c → Le a c)
    {f : β → γ → StateT σ (Except ε) β} (l0 : List γ) (P : List γ → β → σ → Prop)
    (hf : ∀ xs x rest b s b' s', xs ++ x :: rest = l0 → P xs b s →
      (f b x).run s = .ok (b', s') → Le s s' ∧ P (xs ++ [x]) b' s') :
    ∀ (l xs : List γ) (b : β) (s : σ) (r : β) (s' : σ), xs ++ l = l0 → P xs b s →
      (l.foldlM f b).run s = .ok (r, s') → Le s s' ∧ P (xs ++ l) r s'
  | [], xs, b, s, r, s', _, hp, h => by
    simp only [List.foldlM_nil] at h; obtain ⟨rfl, rfl⟩ := stateExcept_pure_ok h
    exact ⟨hrefl _, by simpa using hp⟩
  | x :: l, xs, b, s, r, s', hl, hp, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨b1, s1, h1, h2⟩ := stateExcept_bind_ok h
    obtain ⟨le1, p1⟩ := hf xs x l b s b1 s1 hl hp h1
    obtain ⟨le2, p2⟩ := stateExcept_foldlM_ok hrefl htrans l0 P hf l (xs ++ [x]) b1 s1 r s'
      (by simpa using hl) p1 h2
    exact ⟨htrans le1 le2, by simpa using p2⟩

theorem range_elem {xs rest : List Nat} {x n : Nat} (h : xs ++ x :: rest = List.range n) :
    x = xs.length := by
  have hl : xs.length < (List.range n).length := by rw [← h]; simp
  have := congrArg (fun l => l[xs.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_range (by simpa using hl), Option.some.injEq] at this; exact this

theorem stateExcept_foldlM_range_ok {Le : σ → σ → Prop}
    (hrefl : ∀ s, Le s s) (htrans : ∀ {a b c}, Le a b → Le b c → Le a c)
    {f : β → Nat → StateT σ (Except ε) β} {n : Nat} (P : Nat → β → σ → Prop)
    {b r : β} {s s' : σ} (h0 : P 0 b s)
    (hf : ∀ i < n, ∀ b0 s0 b1 s1, P i b0 s0 → (f b0 i).run s0 = .ok (b1, s1) →
      Le s0 s1 ∧ P (i + 1) b1 s1)
    (h : ((List.range n).foldlM f b).run s = .ok (r, s')) : Le s s' ∧ P n r s' := by
  have ⟨hle, hp⟩ := stateExcept_foldlM_ok hrefl htrans (List.range n) (fun xs => P xs.length)
    (fun xs x rest b0 s0 b1 s1 hcat hp hstep => by
      have hx := range_elem hcat
      have hlt : xs.length < n := by have := congrArg List.length hcat; simp at this; omega
      subst hx; simpa using hf xs.length hlt b0 s0 b1 s1 hp hstep)
    (List.range n) [] b s r s' rfl h0 h
  exact ⟨hle, by simpa using hp⟩

theorem stateExcept_mapM_ok {Le : σ → σ → Prop}
    (hrefl : ∀ s, Le s s) (htrans : ∀ {a b c}, Le a b → Le b c → Le a c)
    {f : γ → StateT σ (Except ε) β} {l : List γ} {s s' : σ} {r : List β}
    (h : (l.mapM f).run s = .ok (r, s')) (P : γ → β → σ → Prop)
    (hmono : ∀ x b s0 s1, P x b s0 → Le s0 s1 → P x b s1)
    (hf : ∀ x ∈ l, ∀ s0 b s1, Le s s0 → (f x).run s0 = .ok (b, s1) → Le s0 s1 ∧ P x b s1) :
    Le s s' ∧ r.length = l.length ∧
    ∀ i (h1 : i < r.length) (h2 : i < l.length), P l[i] r[i] s' := by
  induction l generalizing s r s' with
  | nil =>
    simp only [List.mapM_nil] at h; obtain ⟨rfl, rfl⟩ := stateExcept_pure_ok h
    exact ⟨hrefl _, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | cons x l ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b1, s1, h1, h2⟩ := stateExcept_bind_ok h
    obtain ⟨bs, s2, h3, h4⟩ := stateExcept_bind_ok h2
    obtain ⟨rfl, rfl⟩ := stateExcept_pure_ok h4
    obtain ⟨le1, p1⟩ := hf x (.head _) s b1 s1 (hrefl _) h1
    obtain ⟨le2, hl, p2⟩ := ih h3 (fun y hy s0 b st hle => hf y (.tail _ hy) s0 b st (htrans le1 hle))
    refine ⟨htrans le1 le2, by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact hmono _ _ _ _ p1 le2
    | succ i => exact p2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

end StateExcept

/-! ## 2. Pure `Except`, `Option`, `List`, and `forIn` combinators -/

section PureMonad
variable {ε α β : Type}

theorem except_bind_ok {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

theorem except_pure_ok {a b : α} (h : (pure a : Except ε α) = .ok b) : b = a := by cases h; rfl
theorem option_bind_some {m : Option α} {f : α → Option β} {b : β}
    (h : (m >>= f) = some b) : ∃ a, m = some a ∧ f a = some b := by
  cases m with | none => cases h | some a => exact ⟨a, rfl, h⟩

theorem list_mapM_except_length {f : α → Except ε β} :
    ∀ {l : List α} {rs : List β}, (l.mapM f : Except ε (List β)) = .ok rs → rs.length = l.length
  | [], _, h => by cases h; rfl
  | _ :: l, _, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨_, _, h2⟩ := except_bind_ok h; obtain ⟨_, h3, h4⟩ := except_bind_ok h2
    obtain rfl := except_pure_ok h4; simp [list_mapM_except_length h3]

theorem list_mapM_except_mono {f g : α → Except ε β} :
    ∀ {l : List α} {rs : List β}, (∀ x ∈ l, ∀ b, f x = .ok b → g x = .ok b) →
      (l.mapM f : Except ε (List β)) = .ok rs → l.mapM g = .ok rs
  | [], _, _, h => h
  | x :: l, _, hfg, h => by
    simp only [List.mapM_cons] at h ⊢
    obtain ⟨b, hb, h2⟩ := except_bind_ok h; obtain ⟨bs, hbs, h4⟩ := except_bind_ok h2
    rw [hfg x (.head _) b hb]; simp only [bind, Except.bind]
    rw [list_mapM_except_mono (fun y hy => hfg y (.tail _ hy)) hbs]; exact h4

theorem list_mapM_except_ok_of_forall {f : α → Except ε β} {P : Nat → α → β → Prop} :
    ∀ {l : List α}, (∀ i (hi : i < l.length), ∃ b, f l[i] = .ok b ∧ P i l[i] b) →
      ∃ rs, (l.mapM f : Except ε (List β)) = .ok rs ∧ rs.length = l.length ∧
        ∀ i (h1 : i < rs.length) (h2 : i < l.length), P i l[i] rs[i]
  | [], _ => ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: l, hall => by
    obtain ⟨b, hb, hpb⟩ := hall 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at hb hpb
    obtain ⟨bs, hbs, hlen, hpbs⟩ := list_mapM_except_ok_of_forall
      (P := fun i a v => P (i + 1) a v) (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨b :: bs, ?_, by simp [hlen], fun i h1 h2 => ?_⟩
    · simp only [List.mapM_cons, hb, hbs, bind, Except.bind, pure, Except.pure]
    · cases i with | zero => exact hpb | succ i => exact hpbs i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem list_mapM_range_except_ok {f : Nat → Except ε β} {P : Nat → β → Prop} {n : Nat}
    (hall : ∀ i < n, ∃ b, f i = .ok b ∧ P i b) :
    ∃ rs, ((List.range n).mapM f : Except ε (List β)) = .ok rs ∧ rs.length = n ∧
      ∀ i (hi : i < rs.length), P i rs[i] := by
  obtain ⟨rs, hrs, hlen, hp⟩ := list_mapM_except_ok_of_forall (f := f) (l := List.range n)
    (P := fun i _ v => P i v) (fun i hi => by
      have hi' : i < n := by simpa using hi
      simpa [List.getElem_range hi] using hall i hi')
  refine ⟨rs, hrs, by simpa using hlen, fun i hi => hp i hi (by omega)⟩

theorem list_foldl_range_congr {f g : α → Nat → α} :
    ∀ (n : Nat) (acc : α), (∀ i < n, ∀ s, f s i = g s i) →
      (List.range n).foldl f acc = (List.range n).foldl g acc
  | 0, _, _ => rfl
  | n + 1, acc, h => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [list_foldl_range_congr n acc (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem list_flatten_length_of_const {k : Nat} :
    ∀ {l : List (List α)}, (∀ xs ∈ l, xs.length = k) → l.flatten.length = l.length * k
  | [], _ => by simp
  | xs :: l, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      h xs (.head _), list_flatten_length_of_const (fun ys hy => h ys (.tail _ hy)), Nat.succ_mul]; omega

theorem forIn_const_elem_congr {step : β → ForInStep β} :
    ∀ (l1 l2 : List α) (init : β), l1.length = l2.length →
      forIn (m := Id) l1 init (fun _ s => step s) = forIn (m := Id) l2 init (fun _ s => step s)
  | [], [], _, _ => rfl
  | _ :: l1, _ :: l2, init, h => by
    simp only [List.forIn_cons]
    cases step init with | done _ => rfl | yield b => exact forIn_const_elem_congr l1 l2 b (Nat.succ.inj h)

theorem forIn_range'_id_yield {f : β → Nat → β} :
    ∀ (s n : Nat) (init : β),
      forIn (m := Id) (List.range' s n 1) init (fun i acc => ForInStep.yield (f acc i)) =
        (List.range' s n 1).foldl f init
  | _, 0, _ => rfl
  | s, n + 1, init => by
    simp only [List.range'_succ, List.forIn_cons, List.foldl_cons]
    exact forIn_range'_id_yield (s + 1) n (f init s)

end PureMonad

/-! ## 3. `Std.HashMap` & `Array` frame lemmas -/

section Collections
variable {K V α : Type} [BEq K] [Hashable K] [LawfulBEq K] [Inhabited α]

theorem hashMap_mem_toList_of_get? {m : Std.HashMap K V} {k : K} {v : V} (h : m.get? k = some v) :
    (k, v) ∈ m.toList :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa [Std.HashMap.get?_eq_getElem?] using h)

theorem hashMap_get?_insert_self (m : Std.HashMap K V) (k : K) (v : V) :
    (m.insert k v).get? k = some v := by simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

theorem hashMap_get?_insert_ne (m : Std.HashMap K V) {k' k : K} (v : V) (h : k' ≠ k) :
    (m.insert k' v).get? k = m.get? k := by
  simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr h]

theorem hashMap_getD_of_get?_some {m : Std.HashMap K V} {k : K} {v d : V} (h : m.get? k = some v) :
    m.getD k d = v := by rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, h]; rfl

theorem hashMap_getD_of_get?_none {m : Std.HashMap K V} {k : K} {d : V} (h : m.get? k = none) :
    m.getD k d = d := by rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, h]; rfl

theorem array_getElem!_set!_self {a : Array α} {i : Nat} (hi : i < a.size) (v : α) :
    (a.set! i v)[i]! = v := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ i (by simpa using hi),
    Array.getElem_setIfInBounds_self (by simpa using hi)]

theorem array_getElem!_set!_ne {a : Array α} {i j : Nat} (v : α) (hne : j ≠ i) :
    (a.set! i v)[j]! = a[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj,
      Array.getElem_setIfInBounds_ne (by simpa using hj) hne.symm]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

theorem array_getElem!_push_lt {a : Array α} {i : Nat} (hi : i < a.size) (v : α) :
    (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hi, Array.getElem_push_lt hi]

theorem array_getElem!_push_self (a : Array α) (v : α) : (a.push v)[a.size]! = v := by
  rw [getElem!_pos _ a.size (by simp), Array.getElem_push_eq]

end Collections

/-! ## 4. `UInt64`, `BitVec`, `Bool`, `ite`, and `FKind` normalization lemmas -/

theorem iff_ite_eq {α : Type} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = (if Q then a else b) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

theorem bitvec0_eq (a b : BitVec 0) : a = b :=
  BitVec.eq_of_toNat_eq (by have := a.isLt; have := b.isLt; omega)

theorem getLsbD_ofBool_setWidth1 (b : Bool) : ((BitVec.ofBool b).setWidth 1).getLsbD 0 = b := by
  cases b <;> rfl

theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.mp h

theorem u64_ofNat_toNat_of_lt {w : Nat} (hw : w ≤ 64) {n : Nat} (hn : n < 2 ^ w) :
    (UInt64.ofNat n).toNat = n := by
  have h2 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn h2)]

theorem u64_beq_eq_decide (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  cases h : a == b
  · have hne : a.toNat ≠ b.toNat := fun he => beq_eq_false_iff_ne.mp h (u64_eq_of_toNat_eq he)
    simp [hne]
  · simp [beq_iff_eq.mp h]

theorem u64_and_toNat (a b : UInt64) : (a &&& b).toNat = a.toNat &&& b.toNat := UInt64.toNat_and a b
theorem u64_xor_toNat (a b : UInt64) : (a ^^^ b).toNat = a.toNat ^^^ b.toNat := UInt64.toNat_xor a b
theorem u64_or_toNat (a b : UInt64) : (a ||| b).toNat = a.toNat ||| b.toNat := UInt64.toNat_or a b
theorem xor_lt_two_pow {a b w : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : a ^^^ b < 2 ^ w := Nat.xor_lt_two_pow ha hb
theorem fkind_bits_le (k : AIRLean.IR.FKind) : k.bits ≤ 64 := by cases k <;> decide
theorem fkind_layout_facts (k : AIRLean.IR.FKind) :
    (k.bits + 7) / 8 = k.bits / 8 ∧ k.bits / 8 ≤ 8 ∧ 8 * (k.bits / 8) = k.bits ∧ k.bits ≤ 64 := by
  cases k <;> decide

/-! ## 5. `Rat` / `2^k` / `Rat.abs` helpers -/

theorem two_rat_ne_zero : (2 : Rat) ≠ 0 := by decide

theorem two_zpow_pos (k : Int) : (0 : Rat) < (2 : Rat) ^ k := by
  have hnat : ∀ n : Nat, (0 : Rat) < (2 : Rat) ^ n := fun n => by
    induction n with
    | zero => decide
    | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide : (0 : Rat) < 2)
  cases k with | ofNat n => exact hnat n | negSucc n => exact Rat.inv_pos.mpr (hnat (n + 1))

theorem two_zpow_nonneg (k : Int) : (0 : Rat) ≤ (2 : Rat) ^ k := Rat.le_of_lt (two_zpow_pos k)
theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by unfold Rat.abs; split <;> split <;> grind
theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by unfold Rat.abs; split <;> grind
theorem rat_le_abs (x : Rat) : x ≤ x.abs := by unfold Rat.abs; split <;> grind
theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by unfold Rat.abs; split <;> grind
theorem rat_abs_of_nonneg {x : Rat} (h : 0 ≤ x) : x.abs = x := by simp [Rat.abs, h]
theorem rat_abs_of_nonpos {x : Rat} (h : x ≤ 0) : x.abs = -x := by unfold Rat.abs; split <;> grind

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]; have := rat_le_abs x; have := rat_neg_le_abs x
  have := rat_le_abs y; have := rat_neg_le_abs y; grind

theorem rat_abs_sub_le (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]; exact rat_abs_add_le _ _

theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  have h : x - y = -(y - x) := by grind
  rw [h, rat_abs_neg]

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [hx, hy, Rat.mul_nonneg hx hy]
  · have : 0 ≤ x * (-y) := Rat.mul_nonneg hx (by grind)
    by_cases h0 : x * y = 0 <;> simp [hx, hy] <;> grind
  · have : 0 ≤ (-x) * y := Rat.mul_nonneg (by grind) hy
    by_cases h0 : x * y = 0 <;> simp [hx, hy] <;> grind
  · have hxy : 0 ≤ x * y := by have : 0 ≤ (-x) * (-y) := Rat.mul_nonneg (by grind) (by grind); grind
    simp [hx, hy, hxy]; grind

/-! ## 6. Domain tactic macros (`prove_norm`, `prove_bv_*`, `prove_split_bind`, ...) -/

/-- Curated deterministic normalization (`simp only`, never global `simp [*]`). -/
syntax "prove_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| prove_norm $[$loc]?) => `(tactic| prove_norm [] $[$loc]?)
  | `(tactic| prove_norm [$xs,*] $[$loc]?) =>
    `(tactic| simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
      Option.some.injEq, Except.ok.injEq, Prod.mk.injEq,
      AIRLean.Prove.ProofUtil.u64_and_toNat, AIRLean.Prove.ProofUtil.u64_xor_toNat,
      AIRLean.Prove.ProofUtil.u64_or_toNat, AIRLean.Prove.ProofUtil.u64_beq_eq_decide,
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      AIRLean.Prove.ProofUtil.getLsbD_ofBool_setWidth1,
      AIRLean.Prove.ProofUtil.hashMap_get?_insert_self,
      AIRLean.Prove.ProofUtil.array_getElem!_push_self, $xs,*] $[$loc]?)

/-- Normalize with `prove_norm` and close linear arithmetic via `omega`. -/
syntax "prove_norm_omega" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| prove_norm_omega $[$loc]?) => `(tactic| prove_norm_omega [] $[$loc]?)
  | `(tactic| prove_norm_omega [$xs,*] $[$loc]?) =>
    `(tactic| first | (prove_norm [$xs,*] $[$loc]?; done) | ((try prove_norm [$xs,*] $[$loc]?); omega))

/-- Curated `UInt64`/`BitVec`/`Nat` bit-level `toNat` normalization. -/
syntax "prove_bv_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| prove_bv_norm $[$loc]?) => `(tactic| prove_bv_norm [] $[$loc]?)
  | `(tactic| prove_bv_norm [$xs,*] $[$loc]?) =>
    `(tactic| simp only [UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      BitVec.toNat_ofNat, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor,
      BitVec.toNat_setWidth, Nat.and_two_pow_sub_one_eq_mod,
      AIRLean.Prove.ProofUtil.getLsbD_ofBool_setWidth1, $xs,*] $[$loc]?)

/-- Normalize bit-vector `toNat` expressions and close via `grind`. -/
syntax "prove_bv_grind" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| prove_bv_grind) => `(tactic| prove_bv_grind [])
  | `(tactic| prove_bv_grind [$xs,*]) =>
    `(tactic| first | (prove_bv_norm [$xs,*]; done) | ((try prove_bv_norm [$xs,*]); grind))

/-- `BitVec` extensionality via `getLsbD` simplification. -/
syntax "prove_bv_lsb" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| prove_bv_lsb) => `(tactic| prove_bv_lsb [])
  | `(tactic| prove_bv_lsb [$xs,*]) =>
    `(tactic| (
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, $xs,*]))

/-- Unfold `StateT`/`Except`/`Option` monad bind/pure and split the leading `match`/`if`. -/
syntax "prove_split_bind" (" at " ident)? : tactic
macro_rules
  | `(tactic| prove_split_bind) =>
    `(tactic| (simp only [StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure]; split))
  | `(tactic| prove_split_bind at $h:ident) =>
    `(tactic| (simp only [StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, Option.bind_eq_some_iff, Except.ok.injEq, Option.some.injEq,
      Prod.mk.injEq] at $h:ident; try split at $h:ident))

/-- Invert `Option` bind chains (`bind`, `Option.bind_eq_some_iff`, `pure`, `Option.some.injEq`). -/
syntax "prove_opt_bind" " at " ident : tactic
macro_rules
  | `(tactic| prove_opt_bind at $h:ident) =>
    `(tactic| simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at $h:ident)

/-- Split an `Option`/`Except` hypothesis and close dead `none`/`error` branches. -/
syntax "prove_split_some" " at " ident : tactic
macro_rules
  | `(tactic| prove_split_some at $h:ident) =>
    `(tactic| (split at $h:ident <;> try contradiction))

end AIRLean.Prove.ProofUtil
