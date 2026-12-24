/-!
# Closed-form Semiring Loop Summarization & Double-Buffered Ping-Pong Invariants

Formalizes two complementary loop-level verification principles for tiled Apple Silicon GPU kernels
(FlashAttention / online softmax, linear attention recurrences, tiled GEMM double-buffering):

1. **Semiring affine loop summarization** (modeled on TensorLean `SemiringLaw` / `semiringForm`):
   Any affine recurrence `x_{k+1} = a_k * x_k + b_k` over a lawful semiring `(α, +, *, 0, 1)`
   summarizes into a single pair `(A, B) = summarizeSteps ops steps` satisfying
   `runAffineLoop ops steps init = A * init + B` (`runAffineLoop_eq_summary`). Summary composition
   is associative and respects list concatenation (`summarizeSteps_append`) and arbitrary multi-tile
   chunk partitions (`summarizeSteps_chunks`), while constant-step loops admit `O(log n)` binary
   exponentiation (`summarizePow_eq_replicate`). Concrete verified `SemiringLaw` instances are
   provided for `Rat`, `BitVec w`, `Int`, and the max-plus tropical semiring `Option Int`.

2. **2-phase double-buffered ping-pong parity-cycle invariant** (modeled on LePallas Theorem 2):
   Models a 2-slot threadgroup staging pipeline (`PingPongState`: active read slot `k % 2`,
   prefetch write slot `(k + 1) % 2`, barrier epoch) with prologue, steady state (both 1-step and
   2-phase even/odd unrolled with parity tail), and epilogue for arbitrary trip count `n : Nat`.
   Proves producer/consumer slot disjointness (`pingPong_disjoint_slots`), intra-epoch
   producer/consumer commutativity (`pingPong_steadyStep_comm`), exact alternating parity slot trace
   (`pingPong_slotTrace_eq`, `pingPongUnrolled2_slotTrace_eq`), and full functional equivalence with
   single-buffer sequential execution for every `n : Nat` (`pingPong_parity_equiv`,
   `pingPongUnrolled2_parity_equiv`).
-/

namespace AIRLean.Prove.LoopSummary

/-! ## Part 1: Semiring Closed-Form Tile-Loop Summarization -/

/-- Algebraic operations of a semiring `(α, add, mul, zero, one)`. -/
structure SemiringOps (α : Type) where
  add : α → α → α
  mul : α → α → α
  zero : α
  one : α

/-- Semiring laws required for sound closed-form affine recurrence summarization (commutativity is
not required, so non-commutative semirings such as matrix rings are also supported). -/
structure SemiringLaw {α : Type} (ops : SemiringOps α) : Prop where
  add_assoc : ∀ a b c, ops.add (ops.add a b) c = ops.add a (ops.add b c)
  zero_add : ∀ a, ops.add ops.zero a = a
  add_zero : ∀ a, ops.add a ops.zero = a
  mul_assoc : ∀ a b c, ops.mul (ops.mul a b) c = ops.mul a (ops.mul b c)
  one_mul : ∀ a, ops.mul ops.one a = a
  mul_one : ∀ a, ops.mul a ops.one = a
  left_distrib : ∀ a b c, ops.mul a (ops.add b c) = ops.add (ops.mul a b) (ops.mul a c)
  right_distrib : ∀ a b c, ops.mul (ops.add a b) c = ops.add (ops.mul a c) (ops.mul b c)
  zero_mul : ∀ a, ops.mul ops.zero a = ops.zero
  mul_zero : ∀ a, ops.mul a ops.zero = ops.zero

/-- Execute an affine recurrence `x_{k+1} = a_k * x_k + b_k` over `steps = [(a_0, b_0), ...]`.
Covers linear attention `h_t = g_t * h_{t-1} + k_t * v_t`, online softmax rescaled sums
`l_t = α_t * l_{t-1} + e_t`, tiled GEMM accumulation (`a_k = 1`), and max-plus tropical scans. -/
def runAffineLoop {α : Type} (ops : SemiringOps α) (steps : List (α × α)) (init : α) : α :=
  steps.foldl (fun x ab => ops.add (ops.mul ab.1 x) ab.2) init

/-- Apply a summary `(a, b)` to an initial accumulator `x`: `a * x + b`. -/
def applySummary {α : Type} (ops : SemiringOps α) (s : α × α) (init : α) : α :=
  ops.add (ops.mul s.1 init) s.2

/-- Compose two affine summaries: `s2` applied after `s1`.
`(a2, b2) ∘ (a1, b1) = (a2 * a1, a2 * b1 + b2)`. -/
def composeStep {α : Type} (ops : SemiringOps α) (s2 s1 : α × α) : α × α :=
  (ops.mul s2.1 s1.1, ops.add (ops.mul s2.1 s1.2) s2.2)

/-- Summarize a list of affine steps into a single equivalent affine transformation `(A, B)`. -/
def summarizeSteps {α : Type} (ops : SemiringOps α) (steps : List (α × α)) : α × α :=
  steps.foldl (fun acc step => composeStep ops step acc) (ops.one, ops.zero)

/-- `O(log n)` binary-exponentiation summary for `n` identical affine steps `(a, b)`. -/
def summarizePow {α : Type} (ops : SemiringOps α) (step : α × α) (n : Nat) : α × α :=
  go n step (ops.one, ops.zero)
where
  go (n : Nat) (base acc : α × α) : α × α :=
    if n == 0 then acc
    else
      let acc' := if n % 2 == 1 then composeStep ops base acc else acc
      go (n / 2) (composeStep ops base base) acc'
  termination_by n
  decreasing_by
    have hne : n ≠ 0 := by intro h; simp [h] at *
    omega

/-! ### Semiring loop-summary theorems -/

theorem composeStep_apply {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (s2 s1 : α × α) (x : α) :
    applySummary ops (composeStep ops s2 s1) x =
      applySummary ops s2 (applySummary ops s1 x) := by
  simp only [applySummary, composeStep]
  rw [law.left_distrib, law.mul_assoc, law.add_assoc]

theorem composeStep_assoc {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (s3 s2 s1 : α × α) :
    composeStep ops s3 (composeStep ops s2 s1) =
      composeStep ops (composeStep ops s3 s2) s1 := by
  simp only [composeStep]
  rw [law.mul_assoc, law.left_distrib, law.mul_assoc, law.add_assoc]

theorem composeStep_id_left {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (s : α × α) :
    composeStep ops (ops.one, ops.zero) s = s := by
  cases s with
  | mk a b =>
    simp only [composeStep, law.one_mul, law.add_zero]

theorem composeStep_id_right {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (s : α × α) :
    composeStep ops s (ops.one, ops.zero) = s := by
  cases s with
  | mk a b =>
    simp only [composeStep, law.mul_one, law.mul_zero, law.zero_add]

theorem applySummary_id {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (x : α) :
    applySummary ops (ops.one, ops.zero) x = x := by
  simp only [applySummary, law.one_mul, law.add_zero]

private theorem runAffineLoop_foldl_eq {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (steps : List (α × α)) :
    ∀ (s : α × α) (init : α),
      steps.foldl (fun x ab => ops.add (ops.mul ab.1 x) ab.2) (applySummary ops s init) =
        applySummary ops (steps.foldl (fun acc step => composeStep ops step acc) s) init := by
  induction steps with
  | nil =>
    intro s init
    rfl
  | cons st rest ih =>
    intro s init
    simp only [List.foldl_cons]
    have hstep : ops.add (ops.mul st.1 (applySummary ops s init)) st.2 =
        applySummary ops (composeStep ops st s) init := by
      exact (composeStep_apply law st s init).symm
    rw [hstep]
    exact ih (composeStep ops st s) init

/-- **Closed-form affine loop summarization**: running `runAffineLoop ops steps init` equals
applying the single affine summary `summarizeSteps ops steps` to `init`. -/
theorem runAffineLoop_eq_summary {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (steps : List (α × α)) (init : α) :
    runAffineLoop ops steps init =
      ops.add (ops.mul (summarizeSteps ops steps).1 init) (summarizeSteps ops steps).2 := by
  have h := runAffineLoop_foldl_eq law steps (ops.one, ops.zero) init
  rw [applySummary_id law] at h
  exact h

/-- Splitting a loop into prefix `s1` and suffix `s2` runs `s1` then `s2`. -/
theorem runAffineLoop_append {α : Type} (ops : SemiringOps α) (s1 s2 : List (α × α)) (init : α) :
    runAffineLoop ops (s1 ++ s2) init = runAffineLoop ops s2 (runAffineLoop ops s1 init) := by
  simp only [runAffineLoop, List.foldl_append]

private theorem summarizeSteps_shift {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (steps : List (α × α)) :
    ∀ (acc s : α × α),
      steps.foldl (fun a step => composeStep ops step a) (composeStep ops acc s) =
        composeStep ops (steps.foldl (fun a step => composeStep ops step a) acc) s := by
  induction steps with
  | nil =>
    intro acc s
    rfl
  | cons st rest ih =>
    intro acc s
    simp only [List.foldl_cons, composeStep_assoc law]
    exact ih (composeStep ops st acc) s

/-- **Chunking / tiling invariance**: summarizing `s1 ++ s2` equals composing the summary of `s2`
after the summary of `s1`. Enables O(1) tiled/chunked loop equivalence for arbitrary symbolic trip
counts. -/
theorem summarizeSteps_append {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (s1 s2 : List (α × α)) :
    summarizeSteps ops (s1 ++ s2) =
      composeStep ops (summarizeSteps ops s2) (summarizeSteps ops s1) := by
  unfold summarizeSteps
  rw [List.foldl_append]
  have h := summarizeSteps_shift law s2 (ops.one, ops.zero)
    (s1.foldl (fun acc step => composeStep ops step acc) (ops.one, ops.zero))
  rw [composeStep_id_left law] at h
  exact h

/-- **Multi-tile chunking invariance**: summarizing a flattened list of tiles equals composing
each tile's independent summary. -/
theorem summarizeSteps_chunks {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (chunks : List (List (α × α))) :
    summarizeSteps ops chunks.flatten =
      chunks.foldl (fun acc ch => composeStep ops (summarizeSteps ops ch) acc)
        (ops.one, ops.zero) := by
  suffices h : ∀ (cs : List (List (α × α))) (init : α × α),
      cs.foldl (fun acc ch => composeStep ops (summarizeSteps ops ch) acc) init =
        composeStep ops (summarizeSteps ops cs.flatten) init by
    have h0 := h chunks (ops.one, ops.zero)
    rw [composeStep_id_right law] at h0
    exact h0.symm
  intro cs
  induction cs with
  | nil =>
    intro init
    simp only [List.foldl_nil, List.flatten_nil, summarizeSteps]
    exact (composeStep_id_left law init).symm
  | cons ch rest ih =>
    intro init
    simp only [List.foldl_cons, List.flatten_cons]
    rw [ih, summarizeSteps_append law, composeStep_assoc law]

private def stepPowNaive {α : Type} (ops : SemiringOps α) (base : α × α) : Nat → α × α
  | 0 => (ops.one, ops.zero)
  | n + 1 => composeStep ops base (stepPowNaive ops base n)

private theorem stepPowNaive_add {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (base : α × α) (m n : Nat) :
    stepPowNaive ops base (m + n) =
      composeStep ops (stepPowNaive ops base m) (stepPowNaive ops base n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, stepPowNaive]
    exact (composeStep_id_left law _).symm
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [stepPowNaive]
    rw [ih, composeStep_assoc law]

private theorem stepPowNaive_mul2 {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (base : α × α) (k : Nat) :
    stepPowNaive ops (composeStep ops base base) k = stepPowNaive ops base (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stepPowNaive, ih]
    have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h2, stepPowNaive_add law]
    simp only [stepPowNaive, composeStep_id_right law]

private theorem stepPowNaive_succ_right {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (base : α × α) (m : Nat) :
    composeStep ops (stepPowNaive ops base m) base = stepPowNaive ops base (m + 1) := by
  have h := stepPowNaive_add law base m 1
  simp only [stepPowNaive, composeStep_id_right law] at h
  exact h.symm

private theorem summarizePow_go_eq {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    ∀ (n : Nat) (base acc : α × α),
      summarizePow.go ops n base acc = composeStep ops (stepPowNaive ops base n) acc
  | 0, base, acc => by
    unfold summarizePow.go
    simp only [beq_self_eq_true, ↓reduceIte, stepPowNaive]
    exact (composeStep_id_left law acc).symm
  | n + 1, base, acc => by
    unfold summarizePow.go
    have hbn : ((n + 1) == 0) = false := rfl
    simp only [hbn, Bool.false_eq_true, ↓reduceIte]
    have hrec := summarizePow_go_eq law ((n + 1) / 2) (composeStep ops base base)
      (if ((n + 1) % 2 == 1) = true then composeStep ops base acc else acc)
    rw [hrec, stepPowNaive_mul2 law]
    by_cases hodd : (n + 1) % 2 = 1
    · have hbo : ((n + 1) % 2 == 1) = true := beq_iff_eq.mpr hodd
      simp only [hbo, ↓reduceIte]
      rw [composeStep_assoc law, stepPowNaive_succ_right law]
      have hdecomp : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
      rw [hdecomp]
    · have hbo : ((n + 1) % 2 == 1) = false := beq_false_of_ne hodd
      simp only [hbo, Bool.false_eq_true, ↓reduceIte]
      have hdecomp : 2 * ((n + 1) / 2) = n + 1 := by omega
      rw [hdecomp]
  termination_by n _ _ => n
  decreasing_by omega

private theorem replicate_succ_append {α : Type} (x : α) (n : Nat) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ] at ih ⊢
    rw [List.cons_append, ih]

private theorem summarizeSteps_replicate_eq_naive {α : Type} {ops : SemiringOps α}
    (law : SemiringLaw ops) (step : α × α) (n : Nat) :
    summarizeSteps ops (List.replicate n step) = stepPowNaive ops step n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ_append, summarizeSteps_append law, ih]
    simp only [summarizeSteps, List.foldl_cons, List.foldl_nil, composeStep_id_right law,
      stepPowNaive]

/-- **O(log n) constant-step summarization**: `summarizePow ops step n` equals summarizing `n`
copies of `step` for every `n : Nat`. -/
theorem summarizePow_eq_replicate {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (step : α × α) (n : Nat) :
    summarizeSteps ops (List.replicate n step) = summarizePow ops step n := by
  rw [summarizeSteps_replicate_eq_naive law, summarizePow, summarizePow_go_eq law,
    composeStep_id_right law]

/-! ### Concrete verified `SemiringLaw` instances -/

/-- Exact rational semiring `(Rat, +, *, 0, 1)` (ideal real attention / GEMM recurrences). -/
def ratSemiringOps : SemiringOps Rat where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1

/-- Verified `SemiringLaw` for exact rationals `(Rat, +, *, 0, 1)`. -/
theorem ratSemiringLaw : SemiringLaw ratSemiringOps where
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  left_distrib := Rat.mul_add
  right_distrib := Rat.add_mul
  zero_mul := Rat.zero_mul
  mul_zero := Rat.mul_zero

/-- Exact modular `BitVec w` semiring `(BitVec w, +, *, 0#w, 1#w)` at arbitrary bit width `w`. -/
def bvSemiringOps (w : Nat) : SemiringOps (BitVec w) where
  add := (· + ·)
  mul := (· * ·)
  zero := BitVec.ofNat w 0
  one := BitVec.ofNat w 1

private theorem bv0_eq (a b : BitVec 0) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- Verified `SemiringLaw` for `BitVec w` at every bit width `w : Nat` (including `w = 0`). -/
theorem bvSemiringLaw (w : Nat) : SemiringLaw (bvSemiringOps w) where
  add_assoc := BitVec.add_assoc
  zero_add := fun a => by
    show BitVec.ofNat w 0 + a = a
    exact BitVec.zero_add a
  add_zero := fun a => by
    show a + BitVec.ofNat w 0 = a
    exact BitVec.add_zero a
  mul_assoc := BitVec.mul_assoc
  one_mul := fun a => by
    cases w with
    | zero => exact bv0_eq _ _
    | succ n =>
      show BitVec.ofNat (n + 1) 1 * a = a
      exact BitVec.one_mul a
  mul_one := fun a => by
    cases w with
    | zero => exact bv0_eq _ _
    | succ n =>
      show a * BitVec.ofNat (n + 1) 1 = a
      exact BitVec.mul_one a
  left_distrib := fun a b c => by
    show a * (b + c) = a * b + a * c
    exact BitVec.mul_add
  right_distrib := fun a b c => by
    show (a + b) * c = a * c + b * c
    exact BitVec.add_mul
  zero_mul := fun a => by
    show BitVec.ofNat w 0 * a = BitVec.ofNat w 0
    exact BitVec.zero_mul
  mul_zero := fun a => by
    show a * BitVec.ofNat w 0 = BitVec.ofNat w 0
    exact BitVec.mul_zero

/-- Exact integer semiring `(Int, +, *, 0, 1)`. -/
def intSemiringOps : SemiringOps Int where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1

/-- Verified `SemiringLaw` for integers `(Int, +, *, 0, 1)`. -/
theorem intSemiringLaw : SemiringLaw intSemiringOps where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero

/-- Max-plus tropical semiring `(Option Int, max, +, -∞, 0)` where `none` is `-∞` and `some x` is
finite `x`. Models online softmax running-maximum recurrences `m_{t+1} = max(m_t + c_t, x_t)`. -/
def tropMaxSemiringOps : SemiringOps (Option Int) where
  add
    | none, b => b
    | a, none => a
    | some x, some y => some (max x y)
  mul
    | none, _ => none
    | _, none => none
    | some x, some y => some (x + y)
  zero := none
  one := some 0

/-- Verified `SemiringLaw` for the max-plus tropical semiring `tropMaxSemiringOps`. -/
theorem tropMaxSemiringLaw : SemiringLaw tropMaxSemiringOps where
  add_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  one_mul := fun a => by cases a <;> simp [tropMaxSemiringOps]
  mul_one := fun a => by cases a <;> simp [tropMaxSemiringOps]
  left_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  right_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl

/-! ## Part 2: 2-Phase Double-Buffered Ping-Pong Parity-Cycle Invariant (LePallas Theorem 2) -/

/-- State of a 2-slot double-buffered threadgroup staging pipeline.
In steady-state iteration `k`:
* the consumer reads from `readSlot = k % 2` (loaded in epoch `k`),
* the producer prefetches tile `k + 1` into `writeSlot = (k + 1) % 2`,
* a threadgroup barrier advances `epoch` and flips the parity roles for iteration `k + 1`. -/
structure PingPongState (T Acc : Type) where
  slot0 : Option T
  slot1 : Option T
  acc : Acc
  epoch : Nat
  readSlot : Nat
  writeSlot : Nat
  deriving BEq, Repr, Inhabited

/-- Read staging slot `s % 2`. -/
def PingPongState.getSlot {T Acc : Type} (st : PingPongState T Acc) (s : Nat) : Option T :=
  if s % 2 == 0 then st.slot0 else st.slot1

/-- Write staging slot `s % 2`. -/
def PingPongState.setSlot {T Acc : Type} (st : PingPongState T Acc) (s : Nat) (v : T) :
    PingPongState T Acc :=
  if s % 2 == 0 then { st with slot0 := some v } else { st with slot1 := some v }

/-- Reference single-buffer sequential execution over `n` tiles `0, 1, ..., n - 1`. -/
def runSequential {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) : Nat → Acc
  | 0 => init
  | n + 1 => consume (runSequential loadTile consume init n) (loadTile n)

/-- Prologue: prefetch tile `0` into slot `0`, then barrier to enter epoch `1`. -/
def pingPongPrologue {T Acc : Type} (loadTile : Nat → T) (init : Acc) : PingPongState T Acc :=
  { slot0 := some (loadTile 0)
    slot1 := none
    acc := init
    epoch := 1
    readSlot := 0
    writeSlot := 1 }

/-- One steady-state iteration `k`: consumer reads `k % 2` and updates `acc`, producer prefetches
tile `k + 1` into `(k + 1) % 2`, then barrier swaps slots and advances `epoch`. -/
def pingPongSteadyStep {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (k : Nat) : PingPongState T Acc :=
  let acc' := match st.getSlot (k % 2) with
    | some t => consume st.acc t
    | none => st.acc
  let st' := st.setSlot ((k + 1) % 2) (loadTile (k + 1))
  { st' with
    acc := acc'
    epoch := st.epoch + 1
    readSlot := (k + 1) % 2
    writeSlot := (k + 2) % 2 }

/-- Same steady-state iteration `k` executed in reverse intra-epoch order (producer prefetch BEFORE
consumer compute) to verify absence of slot aliasing. -/
def pingPongSteadyStepRev {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (k : Nat) : PingPongState T Acc :=
  let st' := st.setSlot ((k + 1) % 2) (loadTile (k + 1))
  let acc' := match st'.getSlot (k % 2) with
    | some t => consume st'.acc t
    | none => st'.acc
  { st' with
    acc := acc'
    epoch := st.epoch + 1
    readSlot := (k + 1) % 2
    writeSlot := (k + 2) % 2 }

/-- Epilogue: drain the final tile `lastIdx` from slot `lastIdx % 2` without further prefetch. -/
def pingPongEpilogue {T Acc : Type} (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (lastIdx : Nat) : PingPongState T Acc :=
  let acc' := match st.getSlot (lastIdx % 2) with
    | some t => consume st.acc t
    | none => st.acc
  { st with acc := acc', epoch := st.epoch + 1 }

/-- Execute `m` steady-state iterations `0, 1, ..., m - 1` starting from `st`. -/
def runSteadyLoop {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) : Nat → PingPongState T Acc
  | 0 => st
  | m + 1 => pingPongSteadyStep loadTile consume (runSteadyLoop loadTile consume st m) m

/-- Full 2-slot double-buffered pipeline (`prologue + steadyState(n - 1) + epilogue`) for any
trip count `n : Nat` (`n ≥ 0`). -/
def runPingPong {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) : Nat → PingPongState T Acc
  | 0 => { slot0 := none, slot1 := none, acc := init, epoch := 0, readSlot := 0, writeSlot := 1 }
  | m + 1 =>
    let st0 := pingPongPrologue loadTile init
    let stSteady := runSteadyLoop loadTile consume st0 m
    pingPongEpilogue consume stSteady m

/-- Execute `p` unrolled even/odd 2-phase steady-state pairs (`2*j` reading slot `0`, then
`2*j + 1` reading slot `1`). -/
def runSteadyPairs {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) : Nat → PingPongState T Acc
  | 0 => st
  | p + 1 =>
    let stPrev := runSteadyPairs loadTile consume st p
    let stEven := pingPongSteadyStep loadTile consume stPrev (2 * p)
    pingPongSteadyStep loadTile consume stEven (2 * p + 1)

/-- Explicitly 2-phase unrolled double-buffered pipeline (`prologue + even/odd pairs + parity-tail
+ epilogue`, matching LePallas Theorem 2) for arbitrary trip count `n : Nat`. -/
def runPingPongUnrolled2 {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) : Nat → PingPongState T Acc
  | 0 => { slot0 := none, slot1 := none, acc := init, epoch := 0, readSlot := 0, writeSlot := 1 }
  | m + 1 =>
    let st0 := pingPongPrologue loadTile init
    let pairs := m / 2
    let stPairs := runSteadyPairs loadTile consume st0 pairs
    let stTail :=
      if m % 2 == 1 then pingPongSteadyStep loadTile consume stPairs (2 * pairs)
      else stPairs
    pingPongEpilogue consume stTail m

/-- Sequence of `(tileIdx, readSlot)` pairs consumed by `runPingPong` for trip count `n`. -/
def pingPongSlotTrace : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 =>
    let steady := (List.range m).map (fun k => (k, k % 2))
    steady ++ [(m, m % 2)]

/-- Sequence of `(tileIdx, readSlot)` pairs consumed by `runPingPongUnrolled2` (even/odd pairs +
parity tail + epilogue). -/
def pingPongUnrolled2SlotTrace : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 =>
    let pairs := m / 2
    let pairSteps := (List.range pairs).flatMap (fun p => [(2 * p, 0), (2 * p + 1, 1)])
    let tailStep := if m % 2 == 1 then [(2 * pairs, 0)] else []
    pairSteps ++ tailStep ++ [(m, m % 2)]

/-! ### Ping-pong parity-cycle invariant theorems -/

/-- **Slot disjointness**: in every steady-state iteration `k`, consumer read slot `k % 2` and
producer prefetch write slot `(k + 1) % 2` are strictly distinct. -/
theorem pingPong_disjoint_slots (k : Nat) : k % 2 ≠ (k + 1) % 2 := by
  omega

/-- Reading slot `s` after writing slot `s` returns `some v`. -/
theorem pingPong_getSlot_setSlot_same {T Acc : Type} (st : PingPongState T Acc) (s : Nat) (v : T) :
    (st.setSlot s v).getSlot s = some v := by
  unfold PingPongState.getSlot PingPongState.setSlot
  by_cases h : s % 2 = 0
  · simp [h]
  · have hne : (s % 2 == 0) = false := beq_false_of_ne h
    simp [hne]

/-- Writing prefetch slot `(k + 1) % 2` never clobbers consumer read slot `k % 2`. -/
theorem pingPong_getSlot_setSlot_other {T Acc : Type} (st : PingPongState T Acc) (k : Nat) (v : T) :
    (st.setSlot ((k + 1) % 2) v).getSlot (k % 2) = st.getSlot (k % 2) := by
  unfold PingPongState.getSlot PingPongState.setSlot
  have h1 : (k % 2) % 2 = k % 2 := Nat.mod_mod k 2
  have h2 : ((k + 1) % 2) % 2 = (k + 1) % 2 := Nat.mod_mod (k + 1) 2
  rw [h1, h2]
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    have hne : (k % 2 == 0) = false := beq_false_of_ne hk
    simp [hk1, hne]

/-- **Intra-epoch race freedom**: in every steady-state iteration `k`, running consumer-before-producer
(`pingPongSteadyStep`) produces the exact same `PingPongState` as running producer-before-consumer
(`pingPongSteadyStepRev`). -/
theorem pingPong_steadyStep_comm {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (k : Nat) :
    pingPongSteadyStep loadTile consume st k = pingPongSteadyStepRev loadTile consume st k := by
  unfold pingPongSteadyStep pingPongSteadyStepRev
  dsimp only
  rw [pingPong_getSlot_setSlot_other]
  have hacc : (st.setSlot ((k + 1) % 2) (loadTile (k + 1))).acc = st.acc := by
    unfold PingPongState.setSlot
    split <;> rfl
  rw [hacc]

/-- Loop invariant after `k` steady-state steps: active read slot is `k % 2` and holds
`some (loadTile k)`, write slot is `(k + 1) % 2`, epoch is `k + 1`, and `acc` equals
`runSequential loadTile consume init k`. -/
theorem runSteadyLoop_invariant {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) (k : Nat) :
    let st := runSteadyLoop loadTile consume (pingPongPrologue loadTile init) k
    st.readSlot = k % 2 ∧
      st.writeSlot = (k + 1) % 2 ∧
      st.epoch = k + 1 ∧
      st.getSlot (k % 2) = some (loadTile k) ∧
      st.acc = runSequential loadTile consume init k := by
  induction k with
  | zero =>
    simp [runSteadyLoop, pingPongPrologue, PingPongState.getSlot, runSequential]
  | succ k ih =>
    rcases ih with ⟨hr, hw, he, hslot, hacc⟩
    dsimp only [runSteadyLoop, pingPongSteadyStep]
    refine ⟨rfl, rfl, by omega, ?_, ?_⟩
    · have hget : ((runSteadyLoop loadTile consume (pingPongPrologue loadTile init) k).setSlot
          ((k + 1) % 2) (loadTile (k + 1))).getSlot ((k + 1) % 2) = some (loadTile (k + 1)) :=
        pingPong_getSlot_setSlot_same _ _ _
      simpa [PingPongState.getSlot, PingPongState.setSlot] using hget
    · rw [hslot, hacc]
      rfl

/-- `runSteadyPairs` over `p` even/odd pairs equals `runSteadyLoop` over `2 * p` steps. -/
theorem runSteadyPairs_eq_runSteadyLoop {T Acc : Type} (loadTile : Nat → T)
    (consume : Acc → T → Acc) (st : PingPongState T Acc) (p : Nat) :
    runSteadyPairs loadTile consume st p = runSteadyLoop loadTile consume st (2 * p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [h2]
    simp only [runSteadyPairs, runSteadyLoop, ih]

/-- **2-phase unrolling equivalence**: `runPingPongUnrolled2` (prologue + even/odd pairs +
parity tail + epilogue) reaches the exact same final `PingPongState` as `runPingPong` for all `n`. -/
theorem runPingPongUnrolled2_eq_runPingPong {T Acc : Type} (loadTile : Nat → T)
    (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    runPingPongUnrolled2 loadTile consume init n = runPingPong loadTile consume init n := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold runPingPongUnrolled2 runPingPong
    dsimp only
    rw [runSteadyPairs_eq_runSteadyLoop]
    by_cases hodd : m % 2 = 1
    · have hbo : (m % 2 == 1) = true := beq_iff_eq.mpr hodd
      simp only [hbo, ↓reduceIte]
      have hm : 2 * (m / 2) + 1 = m := by omega
      generalize m / 2 = p at hm ⊢
      subst hm
      rfl
    · have hbo : (m % 2 == 1) = false := beq_false_of_ne hodd
      simp only [hbo, Bool.false_eq_true, ↓reduceIte]
      have hm : 2 * (m / 2) = m := by omega
      rw [hm]

/-- **Parity slot trace equivalence**: `pingPongSlotTrace n` visits tiles `0, 1, ..., n - 1` in
exact sequential order on alternating parity slots `k % 2`. -/
theorem pingPong_slotTrace_eq (n : Nat) :
    pingPongSlotTrace n = (List.range n).map (fun k => (k, k % 2)) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [pingPongSlotTrace, List.range_succ, List.map_append, List.map_singleton]

private theorem pairSteps_eq_range (p : Nat) :
    (List.range p).flatMap (fun j => [(2 * j, 0), (2 * j + 1, 1)]) =
      (List.range (2 * p)).map (fun k => (k, k % 2)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have h2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
    rw [h2, List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    have heven : (2 * p) % 2 = 0 := by omega
    have hodd : (2 * p + 1) % 2 = 1 := by omega
    rw [heven, hodd]
    rfl

/-- **Unrolled 2-phase parity slot trace equivalence**: even/odd pairs + parity tail + epilogue
produce the exact same `(tileIdx, slotIdx)` trace `(List.range n).map (fun k => (k, k % 2))`. -/
theorem pingPongUnrolled2_slotTrace_eq (n : Nat) :
    pingPongUnrolled2SlotTrace n = (List.range n).map (fun k => (k, k % 2)) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold pingPongUnrolled2SlotTrace
    dsimp only
    rw [pairSteps_eq_range]
    by_cases hodd : m % 2 = 1
    · have hbo : (m % 2 == 1) = true := beq_iff_eq.mpr hodd
      simp only [hbo, ↓reduceIte]
      have hm : 2 * (m / 2) + 1 = m := by omega
      generalize m / 2 = p at hm ⊢
      subst hm
      have heven : (2 * p) % 2 = 0 := by omega
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.range_succ, List.map_append, List.map_singleton, heven]
    · have hbo : (m % 2 == 1) = false := beq_false_of_ne hodd
      simp only [hbo, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hm : 2 * (m / 2) = m := by omega
      rw [hm, List.range_succ, List.map_append, List.map_singleton]

/-- **Ping-pong parity equivalence (LePallas Theorem 2)**: executing the 2-slot double-buffered
pipeline (`prologue + steadyState(n) + epilogue`) produces the exact same accumulated result as
single-buffer sequential execution for ALL trip counts `n : Nat`. -/
theorem pingPong_parity_equiv {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) (n : Nat) :
    (runPingPong loadTile consume init n).acc = runSequential loadTile consume init n := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold runPingPong pingPongEpilogue
    dsimp only
    obtain ⟨-, -, -, hslot, hacc⟩ := runSteadyLoop_invariant loadTile consume init m
    rw [hslot, hacc]
    rfl

/-- **Unrolled 2-phase ping-pong parity equivalence**: executing the explicitly 2-phase unrolled
`prologue + even/odd pairs + parity-tail + epilogue` pipeline produces the exact same accumulated
result as single-buffer sequential execution for ALL trip counts `n : Nat`. -/
theorem pingPongUnrolled2_parity_equiv {T Acc : Type} (loadTile : Nat → T)
    (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    (runPingPongUnrolled2 loadTile consume init n).acc = runSequential loadTile consume init n := by
  rw [runPingPongUnrolled2_eq_runPingPong]
  exact pingPong_parity_equiv loadTile consume init n

end AIRLean.Prove.LoopSummary
