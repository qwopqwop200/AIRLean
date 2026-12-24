import AIRLean.Prove.AtomicCell

/-!
# Atomic slot-allocation axioms, cross-TG reduction compatibility, and arithmetic-run offsets

Formalizes three concurrency and offset-compression building blocks:
1. **Faial `AtomicAxioms`** (`atomicFetchAdd_unique_returns`, `cas_single_winner`):
   - From any sequentialization of `n` non-wrapping `atomic_fetch_add` calls with positive
     stride `s > 0` (`n * s < 2^w`) on a `w`-bit counter, all returned old values are pairwise
     distinct (disjoint output-slot allocation for stream compaction / dynamic worklists).
   - In any sequentialized trace of `cmpxchg(loc, expected, next)` where `next ≠ expected` and
     no intervening write resets `loc` back to `expected`, at most one thread succeeds.
2. **LKV `Determinism.lean` `RClass` / `freeKey`** (`rclassCompatibleB_sound`, `freeKeyB_sound`):
   - Decidable classification (`add`/`and`/`or`/`xor`/`umin`/`umax`/`smin`/`smax`/`plain`) and
     compatibility checker ensuring cross-threadgroup reduction operations targeting one location
     either belong to a single threadgroup (exclusive) or share one commuting `AtomicRedOp`.
3. **LKV `Offs.lean` `ORun` / `Offs`** (`ORun.mem_iff`, `Offs.expand_pushRun_eq`):
   - Arithmetic-run offset compression (`{ base + k * stride | 0 ≤ k < count }`) with exact
     membership decision procedure and O(1) coalescing `Offs.pushRun` preserving exact expansion.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove

/-! ## 1. Faial `AtomicAxioms`: unique `atomic_fetch_add` slots & single-winner CAS -/

/-- Sequential execution of `atomic_fetch_add` calls with natural strides `strides` on a `w`-bit
counter starting from `init`, returning `(finalCounter, returnedOldValues)`. -/
def runFetchAddSeq {w : Nat} (init : BitVec w) : List Nat → BitVec w × List (BitVec w)
  | [] => (init, [])
  | s :: rest =>
    let (fin, rets) := runFetchAddSeq (init + BitVec.ofNat w s) rest
    (fin, init :: rets)

private theorem bitvec_add_left_cancel {w : Nat} (a b c : BitVec w) (h : a + b = a + c) :
    b = c := by
  have h1 : (a + b) - a = (a + c) - a := congrArg (fun x => x - a) h
  rw [BitVec.add_comm a b, BitVec.add_comm a c] at h1
  simpa using h1

private theorem runFetchAddSeq_mem_eq {w : Nat} :
    ∀ (strides : List Nat) (init x : BitVec w),
      x ∈ (runFetchAddSeq init strides).2 →
      ∃ d : Nat, d ≤ strides.sum ∧ x = init + BitVec.ofNat w d
  | [], init, x, hx => by
    simp [runFetchAddSeq] at hx
  | s :: rest, init, x, hx => by
    simp only [runFetchAddSeq, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨d, hd, rfl⟩ := runFetchAddSeq_mem_eq rest (init + BitVec.ofNat w s) x hrest
      refine ⟨s + d, by simp only [List.sum_cons]; omega, ?_⟩
      rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem runFetchAddSeq_not_mem_after_pos {w : Nat}
    (init : BitVec w) (s : Nat) (rest : List Nat)
    (hs : 0 < s) (hsum : s + rest.sum < 2 ^ w) :
    init ∉ (runFetchAddSeq (init + BitVec.ofNat w s) rest).2 := by
  intro hmem
  obtain ⟨d, hd, heq⟩ := runFetchAddSeq_mem_eq rest (init + BitVec.ofNat w s) init hmem
  have heq' : init + BitVec.ofNat w 0 = init + BitVec.ofNat w (s + d) := by
    have hz : BitVec.ofNat w 0 = 0#w := rfl
    rw [hz, BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact heq
  have hcancel := bitvec_add_left_cancel init _ _ heq'
  have hnat := congrArg BitVec.toNat hcancel
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hnat
  have hlt : s + d < 2 ^ w := by omega
  rw [Nat.mod_eq_of_lt hlt] at hnat
  omega

/-- **Variable-stride `atomic_fetch_add` slot uniqueness**:
if every stride in `strides` is strictly positive and `strides.sum < 2^w`, then every returned
old value in `(runFetchAddSeq init strides).2` is pairwise distinct (`Nodup`), regardless of `init`. -/
theorem atomicFetchAdd_var_unique_returns {w : Nat} (init : BitVec w) :
    ∀ (strides : List Nat),
      (∀ s ∈ strides, 0 < s) →
      strides.sum < 2 ^ w →
      (runFetchAddSeq init strides).2.Nodup
  | [], _, _ => List.nodup_nil
  | s :: rest, hpos, hsum => by
    simp only [runFetchAddSeq]
    rw [List.nodup_cons]
    have hs : 0 < s := hpos s (by simp)
    have hsum' : s + rest.sum < 2 ^ w := by simpa [List.sum_cons] using hsum
    refine ⟨runFetchAddSeq_not_mem_after_pos init s rest hs hsum', ?_⟩
    exact atomicFetchAdd_var_unique_returns (init + BitVec.ofNat w s) rest
      (fun x hx => hpos x (by simp [hx])) (by omega)

private theorem sum_replicate (n s : Nat) : (List.replicate n s).sum = n * s := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

/-- **Faial `atomic_fetch_add` unique-returns axiom (`atomicFetchAdd_unique_returns`)**:
from any sequentialization of `n` non-wrapping `atomic_fetch_add` calls with positive stride
`s > 0` (`n * s < 2^w`) starting from any `w`-bit `init`, all `n` returned old values are
pairwise distinct (both as `List.Nodup` and as explicit index injectivity). -/
theorem atomicFetchAdd_unique_returns {w n s : Nat} (init : BitVec w)
    (hs : 0 < s) (hnoWrap : n * s < 2 ^ w) :
    (runFetchAddSeq init (List.replicate n s)).2.Nodup ∧
    (∀ i j : Nat, i < n → j < n → i ≠ j →
      init + BitVec.ofNat w (i * s) ≠ init + BitVec.ofNat w (j * s)) := by
  refine ⟨?_, ?_⟩
  · apply atomicFetchAdd_var_unique_returns init (List.replicate n s)
    · intro x hx
      rw [List.mem_replicate] at hx
      exact hx.2 ▸ hs
    · rw [sum_replicate]; exact hnoWrap
  · intro i j hi hj hne heq
    have hcancel := bitvec_add_left_cancel init _ _ heq
    have hnat := congrArg BitVec.toNat hcancel
    simp only [BitVec.toNat_ofNat] at hnat
    have hi_lt : i * s < 2 ^ w := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi hs) (Nat.le_of_lt hnoWrap)
    have hj_lt : j * s < 2 ^ w := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj hs) (Nat.le_of_lt hnoWrap)
    rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hnat
    have heq_ij : i = j := Nat.eq_of_mul_eq_mul_right hs hnat
    exact hne heq_ij

/-- One sequentialized step on a CAS cell in an epoch: either a `cmpxchg(loc, expected, next)`
issued by thread `tid`, or another write setting the cell to `val`. -/
inductive CasStep (ι α : Type) where
  | cas (tid : ι) (expected next : α)
  | otherWrite (val : α)
  deriving Repr, BEq, DecidableEq

/-- Execute a sequentialized trace of `CasStep`s starting from `cur`, returning the list of
`(stepIndex, winningTid)` pairs for every `cmpxchg` that succeeded. -/
def casWinnersAux {ι α : Type} [DecidableEq α] (idx : Nat) (cur : α) :
    List (CasStep ι α) → List (Nat × ι)
  | [] => []
  | .cas tid expected next :: rest =>
    if cur = expected then
      (idx, tid) :: casWinnersAux (idx + 1) next rest
    else
      casWinnersAux (idx + 1) cur rest
  | .otherWrite val :: rest =>
    casWinnersAux (idx + 1) val rest

/-- All winning `(stepIndex, tid)` entries in a sequentialized CAS trace from `init`. -/
def casWinners {ι α : Type} [DecidableEq α] (init : α) (steps : List (CasStep ι α)) :
    List (Nat × ι) :=
  casWinnersAux 0 init steps

private theorem casWinnersAux_nil_of_ne {ι α : Type} [DecidableEq α]
    (expected : α) :
    ∀ (steps : List (CasStep ι α)) (idx : Nat) (cur : α),
      cur ≠ expected →
      (∀ st ∈ steps, match st with
        | .cas _ exp nxt => exp = expected ∧ nxt ≠ expected
        | .otherWrite v => v ≠ expected) →
      casWinnersAux idx cur steps = []
  | [], _, _, _, _ => rfl
  | .cas tid exp nxt :: rest, idx, cur, hne, hwf => by
    have h1 := hwf (.cas tid exp nxt) (by simp)
    dsimp only at h1
    have hrest : ∀ st ∈ rest, match st with
        | .cas _ exp' nxt' => exp' = expected ∧ nxt' ≠ expected
        | .otherWrite v => v ≠ expected :=
      fun st hst => hwf st (by simp [hst])
    simp only [casWinnersAux, h1.1, hne, ↓reduceIte]
    exact casWinnersAux_nil_of_ne expected rest (idx + 1) cur hne hrest
  | .otherWrite v :: rest, idx, cur, _, hwf => by
    have hv : v ≠ expected := hwf (.otherWrite v) (by simp)
    have hrest : ∀ st ∈ rest, match st with
        | .cas _ exp' nxt' => exp' = expected ∧ nxt' ≠ expected
        | .otherWrite v' => v' ≠ expected :=
      fun st hst => hwf st (by simp [hst])
    simp only [casWinnersAux]
    exact casWinnersAux_nil_of_ne expected rest (idx + 1) v hv hrest

private theorem casWinnersAux_length_le_one {ι α : Type} [DecidableEq α]
    (expected : α) :
    ∀ (steps : List (CasStep ι α)) (idx : Nat) (cur : α),
      (∀ st ∈ steps, match st with
        | .cas _ exp nxt => exp = expected ∧ nxt ≠ expected
        | .otherWrite v => v ≠ expected) →
      (casWinnersAux idx cur steps).length ≤ 1
  | [], _, _, _ => by simp [casWinnersAux]
  | .cas tid exp nxt :: rest, idx, cur, hwf => by
    have h1 := hwf (.cas tid exp nxt) (by simp)
    dsimp only at h1
    have hrest : ∀ st ∈ rest, match st with
        | .cas _ exp' nxt' => exp' = expected ∧ nxt' ≠ expected
        | .otherWrite v => v ≠ expected :=
      fun st hst => hwf st (by simp [hst])
    simp only [casWinnersAux]
    split
    · rw [casWinnersAux_nil_of_ne expected rest (idx + 1) nxt h1.2 hrest]
      simp
    · exact casWinnersAux_length_le_one expected rest (idx + 1) cur hrest
  | .otherWrite v :: rest, idx, cur, hwf => by
    have hv : v ≠ expected := hwf (.otherWrite v) (by simp)
    have hrest : ∀ st ∈ rest, match st with
        | .cas _ exp' nxt' => exp' = expected ∧ nxt' ≠ expected
        | .otherWrite v' => v' ≠ expected :=
      fun st hst => hwf st (by simp [hst])
    simp only [casWinnersAux]
    rw [casWinnersAux_nil_of_ne expected rest (idx + 1) v hv hrest]
    simp

/-- **Single-winner CAS theorem (`cas_single_winner`)**:
in any sequentialized trace of `cmpxchg(loc, expected, next)` calls where every `next ≠ expected`
and no other write resets `loc` back to `expected`, at most one thread succeeds (the winner list
has length `≤ 1`, so any two winning events are identical). -/
theorem cas_single_winner {ι α : Type} [DecidableEq α]
    (expected init : α) (steps : List (CasStep ι α))
    (hwf : ∀ st ∈ steps, match st with
      | .cas _ exp nxt => exp = expected ∧ nxt ≠ expected
      | .otherWrite v => v ≠ expected) :
    (casWinners init steps).length ≤ 1 ∧
    (∀ w1 w2, w1 ∈ casWinners init steps → w2 ∈ casWinners init steps → w1 = w2) := by
  have hlen : (casWinners init steps).length ≤ 1 :=
    casWinnersAux_length_le_one expected steps 0 init hwf
  refine ⟨hlen, fun w1 w2 h1 h2 => ?_⟩
  cases hw : casWinners init steps with
  | nil => rw [hw] at h1; cases h1
  | cons x xs =>
    rw [hw] at hlen h1 h2
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    | cons _ _ =>
      simp at hlen

/-! ## 2. LKV `Determinism.lean`: `RClass` / `AtomicOpClass` & `freeKey` -/

/-- Classification of memory operations on a shared location (LKV `Determinism.lean` `RClass`):
the 8 commuting integer atomic reduction classes plus non-commuting `.plain` writes/reads. -/
inductive RClass where
  | add
  | and
  | or
  | xor
  | umin
  | umax
  | smin
  | smax
  | plain
  deriving Repr, DecidableEq, Inhabited

/-- Alias matching atomic-op terminology. -/
abbrev AtomicOpClass := RClass

/-- Map an atomic reduction `RClass` to its corresponding `AtomicRedOp` (returns `none` for `.plain`). -/
def RClass.toAtomicRedOp? : RClass → Option AtomicRedOp
  | .add => some .add
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .umin => some .umin
  | .umax => some .umax
  | .smin => some .smin
  | .smax => some .smax
  | .plain => none

/-- Whether `c : RClass` is an atomic commuting reduction class (not `.plain`). -/
def RClass.isAtomicRed (c : RClass) : Bool :=
  c.toAtomicRedOp?.isSome

/-- Pairwise compatibility of two reduction classes on the same location. -/
def RClass.compatible (c1 c2 : RClass) : Bool :=
  c1.isAtomicRed && (c1 == c2)

/-- Decidable check that all operations in `ops` targeting one location belong to a single
commuting atomic reduction class (or `ops` is empty). -/
def rclassCompatibleB : List RClass → Bool
  | [] => true
  | c :: rest => c.isAtomicRed && rest.all (· == c)

/-- Decidable LKV `freeKey` check for a list of `(tgId, opClass)` accesses to one location:
conflict-free across threadgroups iff either at most one threadgroup touches the location
(exclusive) OR all accesses share one commuting atomic reduction class. -/
def freeKeyB (accesses : List (Nat × RClass)) : Bool :=
  match accesses with
  | [] => true
  | (tg0, _) :: rest =>
    rest.all (fun p => p.1 == tg0) || rclassCompatibleB (accesses.map Prod.snd)

/-- **Soundness of `rclassCompatibleB`**: if `rclassCompatibleB ops = true` and `ops` is non-empty,
there is a single `AtomicRedOp` `op` matching every operation in `ops`, and its `BitVec w` update
operators `fun x => op.eval x v` pairwise commute at every bit width `w`. -/
theorem rclassCompatibleB_sound {ops : List RClass} (h : rclassCompatibleB ops = true) :
    ops = [] ∨
    ∃ op : AtomicRedOp,
      (∀ c ∈ ops, c.toAtomicRedOp? = some op) ∧
      (∀ (w : Nat) (x a b : BitVec w), op.eval (op.eval x a) b = op.eval (op.eval x b) a) := by
  cases ops with
  | nil => exact Or.inl rfl
  | cons c rest =>
    right
    simp only [rclassCompatibleB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hat, hall⟩ := h
    unfold RClass.isAtomicRed at hat
    cases hopt : c.toAtomicRedOp? with
    | none => rw [hopt] at hat; cases hat
    | some op =>
      refine ⟨op, fun x hx => ?_, fun w x a b => ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact hopt
        · rw [hall x hmem]; exact hopt
      · rw [op.eval_assoc, op.eval_comm a b, ← op.eval_assoc]

/-- **Soundness of `freeKeyB`**: if `freeKeyB accesses = true`, then either every access comes
from a single threadgroup (exclusive owner) or all accesses belong to one commuting `AtomicRedOp`. -/
theorem freeKeyB_sound {accesses : List (Nat × RClass)} (h : freeKeyB accesses = true) :
    (∃ tg : Nat, ∀ p ∈ accesses, p.1 = tg) ∨
    (∃ op : AtomicRedOp, ∀ p ∈ accesses, p.2.toAtomicRedOp? = some op) := by
  cases accesses with
  | nil => exact Or.inl ⟨0, fun _ hp => by cases hp⟩
  | cons p0 rest =>
    rcases p0 with ⟨tg0, c0⟩
    simp only [freeKeyB, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
    rcases h with hexcl | hcompat
    · left
      refine ⟨tg0, fun p hp => ?_⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · rfl
      · exact hexcl p hmem
    · right
      rcases rclassCompatibleB_sound hcompat with hnil | ⟨op, hop, _⟩
      · simp at hnil
      · refine ⟨op, fun p hp => hop p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-! ## 3. LKV `Offs.lean`: Arithmetic-run offset compression (`ORun` / `Offs`) -/

/-- A compressed arithmetic run of offsets `{ base + k * stride | 0 ≤ k < count }`. -/
structure ORun where
  base : Nat
  stride : Nat
  count : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Expand an `ORun` into its explicit list of offsets. -/
def ORun.expand (r : ORun) : List Nat :=
  (List.range r.count).map (fun k => r.base + k * r.stride)

/-- Decidable O(1) membership test for `x` in `ORun`. -/
def ORun.contains (r : ORun) (x : Nat) : Bool :=
  if r.count == 0 then false
  else if x < r.base then false
  else if r.stride == 0 then x == r.base
  else (x - r.base) % r.stride == 0 && (x - r.base) / r.stride < r.count

/-- Membership in `r.expand` characterized by arithmetic progression witness `k < r.count`. -/
theorem ORun.mem_expand_iff (r : ORun) (x : Nat) :
    x ∈ r.expand ↔ ∃ k < r.count, x = r.base + k * r.stride := by
  simp only [ORun.expand, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- **Exact `ORun.mem_iff` characterization**:
`r.contains x = true ↔ x ∈ r.expand` (equivalently `∃ k < r.count, x = r.base + k * r.stride`). -/
theorem ORun.mem_iff (r : ORun) (x : Nat) :
    r.contains x = true ↔ ∃ k < r.count, x = r.base + k * r.stride := by
  unfold ORun.contains
  by_cases hc : r.count = 0
  · simp [hc]
  · simp only [beq_iff_eq, hc, ↓reduceIte]
    by_cases hlt : x < r.base
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro k _ hEq; omega
    · simp only [hlt, ↓reduceIte]
      have hge : r.base ≤ x := Nat.le_of_not_lt hlt
      by_cases hs : r.stride = 0
      · simp only [hs, ↓reduceIte, beq_iff_eq]
        constructor
        · intro hx; exact ⟨0, Nat.pos_of_ne_zero hc, by simp [hx]⟩
        · rintro ⟨k, _, hx⟩; simpa using hx
      · simp only [hs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        have hsPos : 0 < r.stride := Nat.pos_of_ne_zero hs
        constructor
        · rintro ⟨hmod, hdiv⟩
          refine ⟨(x - r.base) / r.stride, hdiv, ?_⟩
          have hdm := Nat.div_add_mod (x - r.base) r.stride
          rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
          omega
        · rintro ⟨k, hk, rfl⟩
          have hsub : r.base + k * r.stride - r.base = k * r.stride := Nat.add_sub_cancel_left _ _
          rw [hsub, Nat.mul_mod_left, Nat.mul_div_cancel k hsPos]
          exact ⟨rfl, hk⟩

/-- `r.contains x = true` iff `x ∈ r.expand`. -/
theorem ORun.contains_iff_mem_expand (r : ORun) (x : Nat) :
    r.contains x = true ↔ x ∈ r.expand :=
  (ORun.mem_iff r x).trans (ORun.mem_expand_iff r x).symm

/-- Compressed offset sequence stored as a reverse-order stack of `ORun`s for O(1) coalescing. -/
structure Offs where
  revRuns : List ORun
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Empty `Offs`. -/
def Offs.empty : Offs := ⟨[]⟩

/-- Expand all runs in `Offs` in insertion order. -/
def Offs.expand (o : Offs) : List Nat :=
  (o.revRuns.reverse.map ORun.expand).flatten

/-- Decidable membership test across all runs in `Offs`. -/
def Offs.contains (o : Offs) (x : Nat) : Bool :=
  o.revRuns.any (fun r => r.contains x)

/-- Push an `ORun` onto `o`, coalescing in O(1) whenever `r` continues the most recent run
(same stride, singleton continuation, or singleton pair forming a new strided run). -/
def Offs.pushRun (o : Offs) (r : ORun) : Offs :=
  if r.count == 0 then o
  else
    match o.revRuns with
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
      else
        ⟨r :: prev :: rest⟩

/-- Push a single offset `x` into `o` (coalesces consecutive strided offsets into one `ORun`). -/
def Offs.pushSingle (o : Offs) (x : Nat) : Offs :=
  o.pushRun { base := x, stride := 0, count := 1 }

private theorem range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]

private theorem orun_expand_concat (b s c1 c2 : Nat) :
    ({ base := b, stride := s, count := c1 + c2 } : ORun).expand =
      ({ base := b, stride := s, count := c1 } : ORun).expand ++
      ({ base := b + c1 * s, stride := s, count := c2 } : ORun).expand := by
  simp only [ORun.expand, range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, Nat.add_mul, Nat.add_assoc]

/-- **Exact expansion invariance of `Offs.pushRun` (`Offs.expand_pushRun_eq`)**:
coalescing `r` onto `o` produces the exact same expanded offset list as `o.expand ++ r.expand`. -/
theorem Offs.expand_pushRun_eq (o : Offs) (r : ORun) :
    (o.pushRun r).expand = o.expand ++ r.expand := by
  unfold Offs.pushRun
  by_cases hrc : r.count = 0
  · simp [hrc, ORun.expand]
  · simp only [beq_iff_eq, hrc, ↓reduceIte]
    cases hrev : o.revRuns with
    | nil =>
      simp [Offs.expand, hrev]
    | cons prev rest =>
      simp only [Offs.expand, hrev, List.reverse_cons, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton]
      by_cases hpc : prev.count = 0
      · simp [hpc, ORun.expand]
      · simp only [hpc, ↓reduceIte]
        by_cases h1 : prev.stride = r.stride ∧ r.base = prev.base + prev.count * prev.stride
        · simp only [h1.1, h1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.append_assoc]
          congr 1
          cases prev with
          | mk pb ps pc =>
            cases r with
            | mk rb rs rc =>
              simp only at h1 ⊢
              obtain ⟨rfl, rfl⟩ := h1
              exact orun_expand_concat pb ps pc rc
        · have h1b : (prev.stride == r.stride && r.base == prev.base + prev.count * prev.stride) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases hs : prev.stride = r.stride
            · exact Or.inr (fun hb => h1 ⟨hs, hb⟩)
            · exact Or.inl hs
          simp only [h1b, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : r.count = 1 ∧ r.base = prev.base + prev.count * prev.stride
          · simp only [h2.1, h2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
              List.flatten_singleton, List.append_assoc]
            congr 1
            have := orun_expand_concat prev.base prev.stride prev.count 1
            rw [this]
            simp [ORun.expand, h2.1, h2.2]
          · have h2b : (r.count == 1 && r.base == prev.base + prev.count * prev.stride) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
              by_cases hc1 : r.count = 1
              · exact Or.inr (fun hb => h2 ⟨hc1, hb⟩)
              · exact Or.inl hc1
            simp only [h2b, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : prev.count = 1 ∧ r.base = prev.base + r.stride
            · simp only [h3.1, h3.2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
                List.flatten_singleton, List.append_assoc]
              congr 1
              have := orun_expand_concat prev.base r.stride 1 r.count
              rw [this]
              simp [ORun.expand, h3.1, h3.2]
            · have h3b : (prev.count == 1 && r.base == prev.base + r.stride) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_cases hc1 : prev.count = 1
                · exact Or.inr (fun hb => h3 ⟨hc1, hb⟩)
                · exact Or.inl hc1
              simp only [h3b, Bool.false_eq_true, ↓reduceIte]
              by_cases h4 : prev.count = 1 ∧ r.count = 1 ∧ prev.base ≤ r.base
              · simp only [h4.1, h4.2.1, h4.2.2, beq_self_eq_true, decide_true, Bool.and_self,
                  ↓reduceIte, List.reverse_cons, List.map_append, List.map_singleton,
                  List.flatten_append, List.flatten_singleton, List.append_assoc]
                congr 1
                simp only [ORun.expand, h4.1, h4.2.1]
                have hsub : prev.base + (r.base - prev.base) = r.base :=
                  Nat.add_sub_of_le h4.2.2
                simp [List.range_succ, hsub]
              · have h4b : (prev.count == 1 && r.count == 1 && decide (prev.base ≤ r.base)) = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
                  by_cases hp1 : prev.count = 1
                  · by_cases hr1 : r.count = 1
                    · exact Or.inr (fun hle => h4 ⟨hp1, hr1, hle⟩)
                    · exact Or.inl (Or.inr hr1)
                  · exact Or.inl (Or.inl hp1)
                simp only [h4b, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
                  List.map_append, List.map_singleton, List.flatten_append,
                  List.flatten_singleton, List.append_assoc]

/-- `Offs.contains` decides exact membership in `Offs.expand`. -/
theorem Offs.contains_iff (o : Offs) (x : Nat) :
    o.contains x = true ↔ x ∈ o.expand := by
  simp only [Offs.contains, Offs.expand, List.any_eq_true, List.mem_flatten, List.mem_map,
    List.mem_reverse]
  constructor
  · rintro ⟨r, hr, hcx⟩
    exact ⟨r.expand, ⟨r, hr, rfl⟩, (ORun.contains_iff_mem_expand r x).mp hcx⟩
  · rintro ⟨l, ⟨r, hr, rfl⟩, hx⟩
    exact ⟨r, hr, (ORun.contains_iff_mem_expand r x).mpr hx⟩

end AIRLean.Prove
