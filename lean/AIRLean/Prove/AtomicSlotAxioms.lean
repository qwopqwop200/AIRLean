import AIRLean.Prove.AtomicCell

/-! # Atomic slot-allocation axioms, cross-TG reduction compatibility, and arithmetic-run offsets -/

namespace AIRLean.Prove

/-! ## 1. Faial `AtomicAxioms`: unique `atomic_fetch_add` slots & single-winner CAS -/

def runFetchAddSeq {w : Nat} (init : BitVec w) : List Nat → BitVec w × List (BitVec w)
  | [] => (init, [])
  | s :: rest => let (fin, rets) := runFetchAddSeq (init + BitVec.ofNat w s) rest; (fin, init :: rets)

private theorem bitvec_add_left_cancel {w : Nat} (a b c : BitVec w) (h : a + b = a + c) : b = c := by
  have h1 := congrArg (· - a) h; rw [BitVec.add_comm a b, BitVec.add_comm a c] at h1; simpa using h1

private theorem runFetchAddSeq_mem_eq {w : Nat} : ∀ (strides : List Nat) (init x : BitVec w),
    x ∈ (runFetchAddSeq init strides).2 → ∃ d : Nat, d ≤ strides.sum ∧ x = init + BitVec.ofNat w d
  | [], _, _, hx => by simp [runFetchAddSeq] at hx
  | s :: rest, init, x, hx => by
    simp only [runFetchAddSeq, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨d, hd, rfl⟩ := runFetchAddSeq_mem_eq rest (init + BitVec.ofNat w s) x hrest
      exact ⟨s + d, by simp only [List.sum_cons]; omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

private theorem runFetchAddSeq_not_mem_after_pos {w : Nat} (init : BitVec w) (s : Nat) (rest : List Nat)
    (hs : 0 < s) (hsum : s + rest.sum < 2 ^ w) : init ∉ (runFetchAddSeq (init + BitVec.ofNat w s) rest).2 := by
  intro hmem; obtain ⟨d, hd, heq⟩ := runFetchAddSeq_mem_eq rest (init + BitVec.ofNat w s) init hmem
  have hnat := congrArg BitVec.toNat (bitvec_add_left_cancel init (BitVec.ofNat w 0) (BitVec.ofNat w (s + d))
    (by rw [show BitVec.ofNat w 0 = 0#w from rfl, BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc]; exact heq))
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt (show s + d < 2 ^ w by omega)] at hnat; omega

theorem atomicFetchAdd_var_unique_returns {w : Nat} (init : BitVec w) :
    ∀ (strides : List Nat), (∀ s ∈ strides, 0 < s) → strides.sum < 2 ^ w → (runFetchAddSeq init strides).2.Nodup
  | [], _, _ => List.nodup_nil
  | s :: rest, hpos, hsum => by
    simp only [runFetchAddSeq, List.nodup_cons]
    have hsum' : s + rest.sum < 2 ^ w := by simpa [List.sum_cons] using hsum
    exact ⟨runFetchAddSeq_not_mem_after_pos init s rest (hpos s (by simp)) hsum',
      atomicFetchAdd_var_unique_returns (init + BitVec.ofNat w s) rest (fun x hx => hpos x (by simp [hx])) (by omega)⟩

private theorem sum_replicate (n s : Nat) : (List.replicate n s).sum = n * s := by
  induction n with | zero => simp | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

theorem atomicFetchAdd_unique_returns {w n s : Nat} (init : BitVec w) (hs : 0 < s) (hnoWrap : n * s < 2 ^ w) :
    (runFetchAddSeq init (List.replicate n s)).2.Nodup ∧
    (∀ i j : Nat, i < n → j < n → i ≠ j → init + BitVec.ofNat w (i * s) ≠ init + BitVec.ofNat w (j * s)) := by
  refine ⟨atomicFetchAdd_var_unique_returns init _ (fun _ hx => (List.mem_replicate.mp hx).2 ▸ hs) (by rw [sum_replicate]; exact hnoWrap),
    fun i j hi hj hne heq => ?_⟩
  have hnat := congrArg BitVec.toNat (bitvec_add_left_cancel init _ _ heq)
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi hs) (Nat.le_of_lt hnoWrap)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj hs) (Nat.le_of_lt hnoWrap))] at hnat
  exact hne (Nat.eq_of_mul_eq_mul_right hs hnat)

inductive CasStep (ι α : Type) where
  | cas (tid : ι) (expected next : α)
  | otherWrite (val : α)
  deriving Repr, BEq, DecidableEq

def casWinnersAux {ι α : Type} [DecidableEq α] (idx : Nat) (cur : α) : List (CasStep ι α) → List (Nat × ι)
  | [] => []
  | .cas tid expected next :: rest => if cur = expected then (idx, tid) :: casWinnersAux (idx + 1) next rest else casWinnersAux (idx + 1) cur rest
  | .otherWrite val :: rest => casWinnersAux (idx + 1) val rest

def casWinners {ι α : Type} [DecidableEq α] (init : α) (steps : List (CasStep ι α)) : List (Nat × ι) := casWinnersAux 0 init steps

private theorem casWinnersAux_nil_of_ne {ι α : Type} [DecidableEq α] (expected : α) :
    ∀ (steps : List (CasStep ι α)) (idx : Nat) (cur : α), cur ≠ expected →
      (∀ st ∈ steps, match st with | .cas _ exp nxt => exp = expected ∧ nxt ≠ expected | .otherWrite v => v ≠ expected) →
      casWinnersAux idx cur steps = []
  | [], _, _, _, _ => rfl
  | .cas tid exp nxt :: rest, idx, cur, hne, hwf => by
    have h1 := hwf (.cas tid exp nxt) (by simp); simp only [casWinnersAux, h1.1, hne, ↓reduceIte]
    exact casWinnersAux_nil_of_ne expected rest (idx + 1) cur hne (fun st hst => hwf st (by simp [hst]))
  | .otherWrite v :: rest, idx, _, _, hwf =>
    casWinnersAux_nil_of_ne expected rest (idx + 1) v (hwf (.otherWrite v) (by simp)) (fun st hst => hwf st (by simp [hst]))

private theorem casWinnersAux_length_le_one {ι α : Type} [DecidableEq α] (expected : α) :
    ∀ (steps : List (CasStep ι α)) (idx : Nat) (cur : α),
      (∀ st ∈ steps, match st with | .cas _ exp nxt => exp = expected ∧ nxt ≠ expected | .otherWrite v => v ≠ expected) →
      (casWinnersAux idx cur steps).length ≤ 1
  | [], _, _, _ => by simp [casWinnersAux]
  | .cas tid exp nxt :: rest, idx, cur, hwf => by
    have h1 := hwf (.cas tid exp nxt) (by simp)
    have hrest : ∀ st ∈ rest, match st with | .cas _ exp' nxt' => exp' = expected ∧ nxt' ≠ expected | .otherWrite v => v ≠ expected :=
      fun st hst => hwf st (by simp [hst])
    simp only [casWinnersAux]; split
    · rw [casWinnersAux_nil_of_ne expected rest (idx + 1) nxt h1.2 hrest]; simp
    · exact casWinnersAux_length_le_one expected rest (idx + 1) cur hrest
  | .otherWrite v :: rest, idx, _, hwf => by
    simp only [casWinnersAux, casWinnersAux_nil_of_ne expected rest (idx + 1) v (hwf (.otherWrite v) (by simp)) (fun st hst => hwf st (by simp [hst]))]; simp

theorem cas_single_winner {ι α : Type} [DecidableEq α] (expected init : α) (steps : List (CasStep ι α))
    (hwf : ∀ st ∈ steps, match st with | .cas _ exp nxt => exp = expected ∧ nxt ≠ expected | .otherWrite v => v ≠ expected) :
    (casWinners init steps).length ≤ 1 ∧ (∀ w1 w2, w1 ∈ casWinners init steps → w2 ∈ casWinners init steps → w1 = w2) := by
  have hlen : (casWinners init steps).length ≤ 1 := casWinnersAux_length_le_one expected steps 0 init hwf
  refine ⟨hlen, fun w1 w2 h1 h2 => ?_⟩
  cases hw : casWinners init steps with
  | nil => rw [hw] at h1; cases h1
  | cons x xs =>
    rw [hw] at hlen h1 h2
    cases xs with
    | nil => simp only [List.mem_singleton] at h1 h2; exact h1.trans h2.symm
    | cons _ _ => simp at hlen

/-! ## 2. LKV `Determinism.lean`: `RClass` & `freeKey` -/

inductive RClass where
  | add | and | or | xor | umin | umax | smin | smax | plain
  deriving Repr, DecidableEq, Inhabited

def RClass.toAtomicRedOp? : RClass → Option AtomicRedOp
  | .add => some .add | .and => some .and | .or => some .or | .xor => some .xor
  | .umin => some .umin | .umax => some .umax | .smin => some .smin | .smax => some .smax | .plain => none

def RClass.isAtomicRed (c : RClass) : Bool := c.toAtomicRedOp?.isSome
def RClass.compatible (c1 c2 : RClass) : Bool := c1.isAtomicRed && (c1 == c2)

def rclassCompatibleB : List RClass → Bool
  | [] => true
  | c :: rest => c.isAtomicRed && rest.all (· == c)

def freeKeyB (accesses : List (Nat × RClass)) : Bool :=
  match accesses with
  | [] => true
  | (tg0, _) :: rest => rest.all (fun p => p.1 == tg0) || rclassCompatibleB (accesses.map Prod.snd)
theorem rclassCompatibleB_sound {ops : List RClass} (h : rclassCompatibleB ops = true) :
    ops = [] ∨ ∃ op : AtomicRedOp,
      (∀ c ∈ ops, c.toAtomicRedOp? = some op) ∧
      (∀ (w : Nat) (x a b : BitVec w), op.eval (op.eval x a) b = op.eval (op.eval x b) a) := by
  cases ops with
  | nil => exact Or.inl rfl
  | cons c rest =>
    right; simp only [rclassCompatibleB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    unfold RClass.isAtomicRed at h
    cases hopt : c.toAtomicRedOp? with
    | none => rw [hopt] at h; cases h.1
    | some op =>
      exact ⟨op, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hopt) (fun hm => by rw [h.2 x hm]; exact hopt),
        fun _ _ a b => by rw [op.eval_assoc, op.eval_comm a b, ← op.eval_assoc]⟩

theorem freeKeyB_sound {accesses : List (Nat × RClass)} (h : freeKeyB accesses = true) :
    (∃ tg : Nat, ∀ p ∈ accesses, p.1 = tg) ∨ (∃ op : AtomicRedOp, ∀ p ∈ accesses, p.2.toAtomicRedOp? = some op) := by
  cases accesses with
  | nil => exact Or.inl ⟨0, fun _ hp => by cases hp⟩
  | cons p0 rest =>
    rcases p0 with ⟨tg0, c0⟩; simp only [freeKeyB, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
    rcases h with hexcl | hcompat
    · exact Or.inl ⟨tg0, fun p hp => (List.mem_cons.mp hp).elim (· ▸ rfl) (hexcl p)⟩
    · rcases rclassCompatibleB_sound hcompat with hnil | ⟨op, hop, _⟩
      · simp at hnil
      · exact Or.inr ⟨op, fun p hp => hop p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-! ## 3. LKV `Offs.lean`: Arithmetic-run offset compression (`ORun` / `Offs`) -/

structure ORun where
  base : Nat
  stride : Nat
  count : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def ORun.expand (r : ORun) : List Nat := (List.range r.count).map (fun k => r.base + k * r.stride)

def ORun.contains (r : ORun) (x : Nat) : Bool :=
  if r.count == 0 then false
  else if x < r.base then false
  else if r.stride == 0 then x == r.base
  else (x - r.base) % r.stride == 0 && (x - r.base) / r.stride < r.count

theorem ORun.mem_expand_iff (r : ORun) (x : Nat) : x ∈ r.expand ↔ ∃ k < r.count, x = r.base + k * r.stride := by
  simp only [ORun.expand, List.mem_map, List.mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, rfl⟩

theorem ORun.mem_iff (r : ORun) (x : Nat) : r.contains x = true ↔ ∃ k < r.count, x = r.base + k * r.stride := by
  unfold ORun.contains
  by_cases hc : r.count = 0
  · simp [hc]
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    by_cases hlt : x < r.base
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]; intro _ _ _; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hs : r.stride = 0
      · simp only [hs, ↓reduceIte, beq_iff_eq]
        exact ⟨fun hx => ⟨0, Nat.pos_of_ne_zero hc, by simp [hx]⟩, fun ⟨_, _, hx⟩ => by simpa using hx⟩
      · simp only [hs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨hmod, hdiv⟩
          have hdm := Nat.div_add_mod (x - r.base) r.stride; rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
          exact ⟨(x - r.base) / r.stride, hdiv, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          rw [Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.mul_div_cancel k (Nat.pos_of_ne_zero hs)]; exact ⟨rfl, hk⟩

theorem ORun.contains_iff_mem_expand (r : ORun) (x : Nat) : r.contains x = true ↔ x ∈ r.expand :=
  (ORun.mem_iff r x).trans (ORun.mem_expand_iff r x).symm

structure Offs where
  revRuns : List ORun
  deriving Repr, BEq, DecidableEq, Inhabited

def Offs.empty : Offs := ⟨[]⟩
def Offs.expand (o : Offs) : List Nat := (o.revRuns.reverse.map ORun.expand).flatten
def Offs.contains (o : Offs) (x : Nat) : Bool := o.revRuns.any (fun r => r.contains x)

def Offs.pushRun (o : Offs) (r : ORun) : Offs :=
  if r.count == 0 then o
  else match o.revRuns with
    | [] => ⟨[r]⟩
    | prev :: rest =>
      if prev.count == 0 then ⟨r :: rest⟩
      else if prev.stride == r.stride && r.base == prev.base + prev.count * prev.stride then
        ⟨{ prev with count := prev.count + r.count } :: rest⟩
      else if r.count == 1 && r.base == prev.base + prev.count * prev.stride then
        ⟨{ prev with count := prev.count + 1 } :: rest⟩
      else if prev.count == 1 && r.base == prev.base + r.stride then
        ⟨{ base := prev.base, stride := r.stride, count := 1 + r.count } :: rest⟩
      else if prev.count == 1 && r.count == 1 && prev.base ≤ r.base then
        ⟨{ base := prev.base, stride := r.base - prev.base, count := 2 } :: rest⟩
      else ⟨r :: prev :: rest⟩

def Offs.pushSingle (o : Offs) (x : Nat) : Offs := o.pushRun { base := x, stride := 0, count := 1 }

theorem Offs.contains_iff (o : Offs) (x : Nat) : o.contains x = true ↔ x ∈ o.expand := by
  simp only [Offs.contains, Offs.expand, List.any_eq_true, List.mem_flatten, List.mem_map, List.mem_reverse]
  exact ⟨fun ⟨r, hr, hcx⟩ => ⟨r.expand, ⟨r, hr, rfl⟩, (ORun.contains_iff_mem_expand r x).mp hcx⟩,
    fun ⟨_, ⟨r, hr, rfl⟩, hx⟩ => ⟨r, hr, (ORun.contains_iff_mem_expand r x).mpr hx⟩⟩

end AIRLean.Prove
