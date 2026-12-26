import AIRLean.IR.Syntax
import AIRLean.Sem.Value
import AIRLean.Sem.Shadow

/-!
# Shared proof combinators and domain tactics for `AIRLean.Sem`

Lightweight, acyclic proof utilities (importing only `IR.Syntax`, `Sem.Value`, and `Sem.Shadow`)
for `Sem/*Sound*.lean`, `Sem/EvalModel.lean`, `Sem/RaceDetSound.lean`, `Sem/FloatProof*.lean`,
`Sem/SpecUlp.lean`, `Sem/Mem.lean`, `Sem/Int*.lean`, and `Sem/TensorProof.lean`.

`sem_norm` is a pure tactic macro expanding to targeted `simp only [...]` rather than
`register_simp_attr` because `StatementsAudit.lean` rejects `regularInitAttr` (`initialize`)
entries outside the 4 allowlisted runtime `IO.Ref` caches in `AIRLean.*`.
-/

namespace AIRLean.Sem.ProofUtil
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow

/-! ## `Except`, `Option`, and monadic loop combinators -/

theorem except_bind_ok {ε α β : Type} {a : α} {f : α → Except ε β} : (Except.ok a >>= f) = f a := rfl
theorem except_bind_err {ε α β : Type} {e : ε} {f : α → Except ε β} : (Except.error e >>= f) = Except.error e := rfl
theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by cases m <;> simp [except_bind_ok, except_bind_err]
theorem except_bind_eq_ok' {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} :
    Except.bind m f = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := except_bind_eq_ok
theorem except_map_eq_ok {ε α β : Type} {f : α → β} {m : Except ε α} {b : β} :
    (f <$> m) = .ok b ↔ ∃ a, m = .ok a ∧ f a = b := by cases m <;> simp [Functor.map, Except.map]
theorem except_ite_eq_ok_right {ε α : Type} {c : Prop} [Decidable c] {e : ε} {m : Except ε α} {a : α} :
    (if c then Except.error e else m) = .ok a ↔ ¬ c ∧ m = .ok a := by by_cases hc : c <;> simp [hc]
theorem option_bind_eq_some {α β : Type} {m : Option α} {f : α → Option β} {b : β} :
    (m >>= f) = some b ↔ ∃ a, m = some a ∧ f a = some b := Option.bind_eq_some_iff
theorem option_all_eq_true {α : Type} {o : Option α} {p : α → Bool} :
    o.all p = true ↔ ∀ a, o = some a → p a = true := by cases o <;> simp
theorem option_any_eq_true {α : Type} {o : Option α} {p : α → Bool} :
    o.any p = true ↔ ∃ a, o = some a ∧ p a = true := by cases o <;> simp

theorem forIn_except_list_mem_yield_done {ε α β : Type} (I Q : β → Prop)
    (f : α → β → Except ε (ForInStep β)) : ∀ (xs : List α) (b b' : β),
      (∀ a ∈ xs, ∀ s, I s → match f a s with | .ok (.yield s') => I s' | .ok (.done s') => Q s' | .error _ => True) →
      I b → forIn (m := Except ε) xs b f = .ok b' → I b' ∨ Q b'
  | [], _, _, _, hb, h => by simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inl hb
  | a :: xs, b, b', hf, hb, h => by
    rw [List.forIn_cons] at h; have hfa := hf a (List.Mem.head _) b hb
    obtain ⟨step, hstep, h⟩ := except_bind_eq_ok.1 h; rw [hstep] at hfa
    cases step with
    | done b1 => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inr hfa
    | yield b1 => exact forIn_except_list_mem_yield_done I Q f xs b1 b' (fun x hx => hf x (List.Mem.tail _ hx)) hfa h

theorem forIn_except_list_pres {ε α β : Type} (I : β → Prop)
    (f : α → β → Except ε (ForInStep β)) {xs : List α} {b b' : β}
    (hf : ∀ a ∈ xs, ∀ s, I s → match f a s with | .ok (.yield s') | .ok (.done s') => I s' | .error _ => True)
    (hb : I b) (h : forIn (m := Except ε) xs b f = .ok b') : I b' := by
  rcases forIn_except_list_mem_yield_done I I f xs b b' hf hb h with h' | h' <;> exact h'

theorem foldlM_except_pres {ε α β : Type} (I : β → Prop) (f : β → α → Except ε β) :
    ∀ (xs : List α) (b b' : β),
      (∀ a ∈ xs, ∀ s s', I s → f s a = .ok s' → I s') → I b → xs.foldlM f b = .ok b' → I b'
  | [], _, _, _, hb, h => by simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hb
  | a :: xs, b, b', hf, hb, h => by
    rw [List.foldlM_cons] at h; obtain ⟨b1, h1, h2⟩ := except_bind_eq_ok.1 h
    exact foldlM_except_pres I f xs b1 b' (fun x hx => hf x (List.Mem.tail _ hx)) (hf a (List.Mem.head _) b b1 hb h1) h2

theorem forIn_id_list_mem_yield_done {α β : Type} (I Q : β → Prop) (f : α → β → Id (ForInStep β)) :
    ∀ (xs : List α) (b : β),
      (∀ a ∈ xs, ∀ s, I s → match f a s with | .yield s' => I s' | .done s' => Q s') →
      I b → I (forIn (m := Id) xs b f) ∨ Q (forIn (m := Id) xs b f)
  | [], _, _, hb => .inl hb
  | a :: xs, b, hf, hb => by
    rw [List.forIn_cons]; have hfa := hf a (List.Mem.head _) b hb
    cases hstep : f a b with
    | done b1 => rw [hstep] at hfa; exact .inr hfa
    | yield b1 => rw [hstep] at hfa; exact forIn_id_list_mem_yield_done I Q f xs b1 (fun x hx => hf x (List.Mem.tail _ hx)) hfa

theorem list_mapM_congr {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f g : α → m β) : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by simp only [List.mapM_cons, h x (List.Mem.head _), list_mapM_congr f g xs (fun y hy => h y (List.Mem.tail _ hy))]

theorem array_mapM_congr {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f g : α → m β) (a : Array α) (h : ∀ x ∈ a.toList, f x = g x) : a.mapM f = a.mapM g := by
  simpa [Array.mapM_eq_mapM_toList] using congrArg (Functor.map List.toArray) (list_mapM_congr f g a.toList h)

/-! ## `Array`, `ByteArray`, `Std.HashMap`, and arithmetic helpers -/

theorem getElem_set!_self {α : Type} (a : Array α) (i : Nat) (v : α)
    (h : i < (a.set! i v).size) : (a.set! i v)[i] = v := by simp [Array.set!_eq_setIfInBounds]
theorem getElem_set!_ne {α : Type} (a : Array α) (i j : Nat) (v : α)
    (h : j < (a.set! i v).size) (hne : i ≠ j) : (a.set! i v)[j] = a[j]'(by simpa using h) := by
  have h1 : (a.set! i v)[j] = (a.setIfInBounds i v)[j]'(by simpa using h) := by simp only [Array.set!_eq_setIfInBounds]
  rw [h1]; unfold Array.setIfInBounds; split <;> simp [Array.getElem_set, hne]
theorem array_all_attach_iff {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.attach.all fun ⟨x, _⟩ => p x) = true ↔ ∀ (i : Nat) (hi : i < xs.size), p xs[i] = true := by
  rw [Array.all_eq_true]
  exact ⟨fun h i hi => by have h' := h i (by simp [hi]); simpa [Array.getElem_attach] using h',
    fun h i hi => by have h' := h i (by simpa using hi); simpa [Array.getElem_attach] using h'⟩
theorem array_any_attach_iff {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.attach.any fun ⟨x, _⟩ => p x) = true ↔ ∃ (i : Nat) (hi : i < xs.size), p xs[i] = true := by
  rw [Array.any_eq_true]
  exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, by simpa using hi, by simpa [Array.getElem_attach] using hp⟩,
    fun ⟨i, hi, hp⟩ => ⟨i, by simp [hi], by simpa [Array.getElem_attach] using hp⟩⟩
theorem foldl_modify_pres {α β : Type} (I : Array β → Prop) (idx : α → Nat) (g : α → β → β)
    (hstep : ∀ a x, I a → I (a.modify (idx x) (g x))) :
    ∀ (l : List α) (a : Array β), I a → I (l.foldl (fun a x => a.modify (idx x) (g x)) a)
  | [], _, ha => ha
  | x :: l, a, ha => foldl_modify_pres I idx g hstep l _ (hstep a x ha)

theorem hashMap_fold_any_step {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (step : Std.HashMap α β → α → β → Std.HashMap α β) (p : β → Bool) (k : α)
    (hstep : ∀ d u v, ((step d u v).get? k).any p = ((d.get? k).any p || (u == k && p v)))
    (m1 m2 : Std.HashMap α β) :
    ((m2.fold step m1).get? k).any p = ((m1.get? k).any p || (m2.get? k).any p) := by
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hfold : ∀ (l : List (α × β)) (acc : Std.HashMap α β),
      ((l.foldl (fun d kv => step d kv.1 kv.2) acc).get? k).any p =
        ((acc.get? k).any p || l.any (fun kv => kv.1 == k && p kv.2)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons kv rest ih => intro acc; simp only [List.foldl_cons, List.any_cons, ih, hstep, Bool.or_assoc]
  rw [hfold]; congr 1; apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, option_any_eq_true]
  exact ⟨fun ⟨⟨_, v⟩, hmem, rfl, hp⟩ =>
      ⟨v, by rw [Std.HashMap.get?_eq_getElem?]; exact Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hmem, hp⟩,
    fun ⟨v, hget, hp⟩ => ⟨(k, v), by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]; exact hget, rfl, hp⟩⟩

theorem byteAt_empty (i : Nat) : byteAt .empty i = 0 := by simp [byteAt, ByteArray.size]
/-! ## `Shadow` (`Lvl`, `Sh`, `Shd`) algebraic & exactness combinators -/

theorem lvl_join_exact_left (a : Lvl) : Lvl.exact.join a = a := rfl
theorem lvl_join_exact_right (a : Lvl) : a.join .exact = a := by cases a <;> rfl
theorem lvl_join_self (a : Lvl) : a.join a = a := by cases a <;> rfl
theorem lvl_join_both_left (a : Lvl) : Lvl.both.join a = .both := by cases a <;> rfl
theorem lvl_join_both_right (a : Lvl) : a.join .both = .both := by cases a <;> rfl
theorem lvl_join_eq_exact_iff {a b : Lvl} : a.join b = .exact ↔ a = .exact ∧ b = .exact := by cases a <;> cases b <;> decide
theorem lvl_isGen_join (a b : Lvl) : (a.join b).isGen = (a.isGen || b.isGen) := by cases a <;> cases b <;> rfl
theorem lvl_isApx_join (a b : Lvl) : (a.join b).isApx = (a.isApx || b.isApx) := by cases a <;> cases b <;> rfl
theorem sh_bitsExact_exact : ({} : Sh).bitsExact = true := rfl
theorem sh_raise_bitsExact (s : Sh) : s.raise.bitsExact = false := rfl
theorem sh_approx_bitsExact (s : Sh) : s.approx.bitsExact = false := by cases s with | mk l _ => cases l <;> rfl
theorem sh_join_bitsExact_iff {a b : Sh} : (a.join b).bitsExact = true ↔ a.bitsExact = true ∧ b.bitsExact = true := by
  obtain ⟨la, ba⟩ := a; obtain ⟨lb, bb⟩ := b; unfold Sh.join
  split
  · next h => simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h; simp [Sh.bitsExact, h.1.1, h.1.2]
  · split
    · next h => simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h; simp [Sh.bitsExact, h.1.1, h.1.2]
    · cases ba <;> cases bb <;> cases la <;> cases lb <;> simp [Sh.bitsExact, Bad.comb, Lvl.join] <;> grind
theorem sh_join_bitsExact_comm (a b : Sh) : (a.join b).bitsExact = (b.join a).bitsExact := by
  apply Bool.eq_iff_iff.2; simp only [sh_join_bitsExact_iff, and_comm]
theorem shd_get_one (x : Sh) (i : Nat) : (Shd.one x).get i = .one x := rfl
theorem sizeOf_getElem_lt_shd_many {xs : Array Shd} {i : Nat} (hi : i < xs.size) :
    sizeOf xs[i] < sizeOf (Shd.many xs) := by
  have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); simp only [Shd.many.sizeOf_spec]; omega

/-! ## `UInt8`, `UInt32`, and `UInt64` bitmask & shift lemmas -/

/-- Close a `UInt8` bitwise equality via `BitVec.getLsbD` extensionality + `grind`. -/
macro "sem_u8_ext" : tactic => `(tactic| (
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_xor, UInt8.toBitVec_not,
    UInt8.toBitVec_zero, UInt8.toBitVec_ofNat, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.getLsbD_ofNat]
  first | grind | (rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> subst h <;> simp only [Nat.testBit] <;> grind)))

theorem u8_and_self (a : UInt8) : a &&& a = a := UInt8.eq_of_toBitVec_eq BitVec.and_self
theorem u8_and_assoc (a b c : UInt8) : (a &&& b) &&& c = a &&& (b &&& c) := UInt8.eq_of_toBitVec_eq (BitVec.and_assoc _ _ _)
theorem u8_and_ff (a : UInt8) : a &&& 0xFF = a := UInt8.eq_of_toBitVec_eq BitVec.and_allOnes
theorem u8_and_or_self (a b : UInt8) : a &&& (a ||| b) = a := by sem_u8_ext
theorem u8_or_and_right (a b : UInt8) : (a ||| b) &&& b = b := by sem_u8_ext
theorem u8_or_and_eq_zero (a b m : UInt8) : ((a ||| b) &&& m = 0) ↔ (a &&& m = 0 ∧ b &&& m = 0) := by
  simp only [← UInt8.toBitVec_inj, UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_zero,
    BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]; grind
theorem u8_and_eq_self_iff (a b m : UInt8) : ((a &&& b) &&& m = m) ↔ (a &&& m = m ∧ b &&& m = m) := by
  simp only [← UInt8.toBitVec_inj, UInt8.toBitVec_and, BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and]; grind

theorem u64_shl_toNat (a : UInt64) (s : Nat) (hs : s < 64) (h : a.toNat * 2 ^ s < 2 ^ 64) :
    (a <<< s.toUInt64).toNat = a.toNat * 2 ^ s := by
  simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h]
theorem u64_shr_toNat (a : UInt64) (d : Nat) (hd : d < 64) : (a >>> d.toUInt64).toNat = a.toNat / 2 ^ d := by
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega), Nat.mod_eq_of_lt hd]
theorem u64_mask_toNat (a : UInt64) (d : Nat) (hd : d < 64) :
    (a &&& ((1 : UInt64) <<< d.toUInt64 - 1)).toNat = a.toNat % 2 ^ d := by
  have hp : ((1 : UInt64) <<< d.toUInt64).toNat = 2 ^ d := by
    rw [u64_shl_toNat 1 d hd (by simp; exact Nat.pow_lt_pow_right (by decide) hd), UInt64.toNat_one, Nat.one_mul]
  have h1 : (1 : UInt64) ≤ (1 : UInt64) <<< d.toUInt64 := by rw [UInt64.le_iff_toNat_le, hp]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ h1, hp]; simp
theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h)
theorem u64_eq_zero_iff (a : UInt64) : (a == 0) = decide (a.toNat = 0) := by
  apply Bool.eq_iff_iff.2; simp [← UInt64.toNat_inj]

/-! ## Domain tactic macros -/

/-- Targeted `Sem/` normalizer (never global `simp [*]`). Accepts optional `[lemmas]` and `at loc`. -/
syntax "sem_norm" (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| sem_norm $[$loc:location]?) => `(tactic| sem_norm [] $[$loc:location]?)
  | `(tactic| sem_norm [$ts,*] $[$loc:location]?) =>
    `(tactic| simp only [AIRLean.Sem.ProofUtil.except_bind_ok, AIRLean.Sem.ProofUtil.except_bind_err,
      AIRLean.Sem.ProofUtil.except_bind_eq_ok, AIRLean.Sem.ProofUtil.except_bind_eq_ok',
      AIRLean.Sem.ProofUtil.except_map_eq_ok, AIRLean.Sem.ProofUtil.option_bind_eq_some,
      AIRLean.Sem.ProofUtil.option_all_eq_true, AIRLean.Sem.ProofUtil.option_any_eq_true,
      Option.bind_eq_some_iff, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq,
      AIRLean.Sem.ProofUtil.lvl_join_exact_left, AIRLean.Sem.ProofUtil.lvl_join_exact_right,
      AIRLean.Sem.ProofUtil.lvl_join_self, AIRLean.Sem.ProofUtil.lvl_join_both_left,
      AIRLean.Sem.ProofUtil.lvl_join_both_right, AIRLean.Sem.ProofUtil.lvl_join_eq_exact_iff,
      AIRLean.Sem.ProofUtil.lvl_isGen_join, AIRLean.Sem.ProofUtil.lvl_isApx_join,
      AIRLean.Sem.ProofUtil.sh_bitsExact_exact, AIRLean.Sem.ProofUtil.sh_raise_bitsExact,
      AIRLean.Sem.ProofUtil.sh_approx_bitsExact, AIRLean.Sem.ProofUtil.sh_join_bitsExact_iff,
      AIRLean.Sem.ProofUtil.shd_get_one, AIRLean.Sem.ProofUtil.getElem_set!_self,
      AIRLean.Sem.ProofUtil.byteAt_empty, AIRLean.Sem.ProofUtil.u8_and_self,
      AIRLean.Sem.ProofUtil.u8_and_ff, AIRLean.Sem.ProofUtil.u8_and_or_self,
      AIRLean.Sem.ProofUtil.u8_or_and_right, $ts,*] $[$loc:location]?)

/-- Peel one `Except`/`Option` bind step in hypothesis `h`. -/
macro "sem_bind_cases " h:ident " with " a:ident ha:ident : tactic => `(tactic| (
  simp only [AIRLean.Sem.ProofUtil.except_bind_eq_ok, AIRLean.Sem.ProofUtil.except_bind_eq_ok',
    AIRLean.Sem.ProofUtil.option_bind_eq_some, Option.bind_eq_some_iff] at $h:ident
  cases $h:ident; rename_i $a:ident $h:ident; cases $h:ident; rename_i $ha:ident $h:ident))
macro "sem_bind_cases " h:ident : tactic => `(tactic| (
  simp only [AIRLean.Sem.ProofUtil.except_bind_eq_ok, AIRLean.Sem.ProofUtil.except_bind_eq_ok',
    AIRLean.Sem.ProofUtil.option_bind_eq_some, Option.bind_eq_some_iff] at $h:ident
  cases $h:ident; rename_i _ $h:ident; cases $h:ident; rename_i _ $h:ident))

/-- Repeatedly split `if`/`match` guards in `h` and close `.error`/`.none` contradictions. -/
macro "sem_split_ok " h:ident : tactic => `(tactic| (
  repeat' (first
    | (simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, pure, Except.pure,
        bind, Except.bind, throw, throwThe, MonadExceptOf.throw, EStateM.bind, EStateM.pure,
        EStateM.throw, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, reduceCtorEq] at $h:ident; done)
    | split at $h:ident)
  all_goals (try simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, pure, Except.pure,
    bind, Except.bind, throw, throwThe, MonadExceptOf.throw, EStateM.bind, EStateM.pure,
    EStateM.throw, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, reduceCtorEq] at $h:ident)))

/-- Normalize `Shadow` (`Lvl`/`Sh`/`Shd`) join and exactness expressions. -/
syntax "sem_sh_join" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| sem_sh_join $[$loc:location]?) =>
    `(tactic| simp only [AIRLean.Sem.ProofUtil.lvl_join_exact_left, AIRLean.Sem.ProofUtil.lvl_join_exact_right,
      AIRLean.Sem.ProofUtil.lvl_join_self, AIRLean.Sem.ProofUtil.lvl_join_both_left,
      AIRLean.Sem.ProofUtil.lvl_join_both_right, AIRLean.Sem.ProofUtil.lvl_join_eq_exact_iff,
      AIRLean.Sem.ProofUtil.lvl_isGen_join, AIRLean.Sem.ProofUtil.lvl_isApx_join,
      AIRLean.Sem.ProofUtil.sh_bitsExact_exact, AIRLean.Sem.ProofUtil.sh_raise_bitsExact,
      AIRLean.Sem.ProofUtil.sh_approx_bitsExact, AIRLean.Sem.ProofUtil.sh_join_bitsExact_iff,
      AIRLean.Sem.ProofUtil.shd_get_one] $[$loc:location]?)

/-- Domain normalization across context + goal followed by `grind` (no global `simp [*]`). -/
macro "sem_grind" : tactic => `(tactic| ((try sem_norm at *); grind))

end AIRLean.Sem.ProofUtil
