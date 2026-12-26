/-!
# Runtime Definitions for `AIRLean.Prove.LoopSummary`

Lightweight runtime definitions (`SemiringOps`, affine loop execution/summarization, concrete
semiring ops, and 2-slot double-buffered `PingPongState` pipeline functions) decoupled from the
proof-heavy `AIRLean.Prove.LoopSummary` module.
-/

namespace AIRLean.Prove.LoopSummary

/-! ## Part 1: Semiring Closed-Form Tile-Loop Summarization -/

/-- Algebraic operations of a semiring `(α, add, mul, zero, one)`. -/
structure SemiringOps (α : Type) where
  add : α → α → α
  mul : α → α → α
  zero : α
  one : α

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

/-! ### Concrete semiring operations -/

/-- Exact rational semiring `(Rat, +, *, 0, 1)` (ideal real attention / GEMM recurrences). -/
def ratSemiringOps : SemiringOps Rat where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1

/-- Exact modular `BitVec w` semiring `(BitVec w, +, *, 0#w, 1#w)` at arbitrary bit width `w`. -/
def bvSemiringOps (w : Nat) : SemiringOps (BitVec w) where
  add := (· + ·)
  mul := (· * ·)
  zero := BitVec.ofNat w 0
  one := BitVec.ofNat w 1

/-- Exact integer semiring `(Int, +, *, 0, 1)`. -/
def intSemiringOps : SemiringOps Int where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1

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

/-! ## Part 2: 2-Phase Double-Buffered Ping-Pong Pipeline -/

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

end AIRLean.Prove.LoopSummary
