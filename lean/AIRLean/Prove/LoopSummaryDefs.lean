namespace AIRLean.Prove.LoopSummary

structure SemiringOps (α : Type) where
  add : α → α → α
  mul : α → α → α
  zero : α
  one : α

def runAffineLoop {α : Type} (ops : SemiringOps α) (steps : List (α × α)) (init : α) : α :=
  steps.foldl (fun x ab => ops.add (ops.mul ab.1 x) ab.2) init

def applySummary {α : Type} (ops : SemiringOps α) (s : α × α) (init : α) : α :=
  ops.add (ops.mul s.1 init) s.2

def composeStep {α : Type} (ops : SemiringOps α) (s2 s1 : α × α) : α × α :=
  (ops.mul s2.1 s1.1, ops.add (ops.mul s2.1 s1.2) s2.2)

def summarizeSteps {α : Type} (ops : SemiringOps α) (steps : List (α × α)) : α × α :=
  steps.foldl (fun acc step => composeStep ops step acc) (ops.one, ops.zero)

def summarizePow {α : Type} (ops : SemiringOps α) (step : α × α) (n : Nat) : α × α :=
  go n step (ops.one, ops.zero)
where
  go (n : Nat) (base acc : α × α) : α × α :=
    if n == 0 then acc
    else go (n / 2) (composeStep ops base base) (if n % 2 == 1 then composeStep ops base acc else acc)
  termination_by n
  decreasing_by have : n ≠ 0 := by intro h; simp [h] at *
                omega

def ratSemiringOps : SemiringOps Rat := { add := (· + ·), mul := (· * ·), zero := 0, one := 1 }
def bvSemiringOps (w : Nat) : SemiringOps (BitVec w) :=
  { add := (· + ·), mul := (· * ·), zero := BitVec.ofNat w 0, one := BitVec.ofNat w 1 }
def intSemiringOps : SemiringOps Int := { add := (· + ·), mul := (· * ·), zero := 0, one := 1 }

def tropMaxSemiringOps : SemiringOps (Option Int) where
  add | none, b => b | a, none => a | some x, some y => some (max x y)
  mul | none, _ | _, none => none | some x, some y => some (x + y)
  zero := none
  one := some 0

structure PingPongState (T Acc : Type) where
  slot0 : Option T
  slot1 : Option T
  acc : Acc
  epoch : Nat
  readSlot : Nat
  writeSlot : Nat
  deriving BEq, Repr, Inhabited

def PingPongState.getSlot {T Acc : Type} (st : PingPongState T Acc) (s : Nat) : Option T :=
  if s % 2 == 0 then st.slot0 else st.slot1

def PingPongState.setSlot {T Acc : Type} (st : PingPongState T Acc) (s : Nat) (v : T) :
    PingPongState T Acc :=
  if s % 2 == 0 then { st with slot0 := some v } else { st with slot1 := some v }

def runSequential {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) : Nat → Acc
  | 0 => init
  | n + 1 => consume (runSequential loadTile consume init n) (loadTile n)

def pingPongPrologue {T Acc : Type} (loadTile : Nat → T) (init : Acc) : PingPongState T Acc :=
  { slot0 := some (loadTile 0), slot1 := none, acc := init, epoch := 1, readSlot := 0, writeSlot := 1 }

def pingPongSteadyStep {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (k : Nat) : PingPongState T Acc :=
  let acc' := match st.getSlot (k % 2) with | some t => consume st.acc t | none => st.acc
  let st' := st.setSlot ((k + 1) % 2) (loadTile (k + 1))
  { st' with acc := acc', epoch := st.epoch + 1, readSlot := (k + 1) % 2, writeSlot := (k + 2) % 2 }

def pingPongSteadyStepRev {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (k : Nat) : PingPongState T Acc :=
  let st' := st.setSlot ((k + 1) % 2) (loadTile (k + 1))
  let acc' := match st'.getSlot (k % 2) with | some t => consume st'.acc t | none => st'.acc
  { st' with acc := acc', epoch := st.epoch + 1, readSlot := (k + 1) % 2, writeSlot := (k + 2) % 2 }

def pingPongEpilogue {T Acc : Type} (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (lastIdx : Nat) : PingPongState T Acc :=
  let acc' := match st.getSlot (lastIdx % 2) with | some t => consume st.acc t | none => st.acc
  { st with acc := acc', epoch := st.epoch + 1 }

def runSteadyLoop {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) : Nat → PingPongState T Acc
  | 0 => st
  | m + 1 => pingPongSteadyStep loadTile consume (runSteadyLoop loadTile consume st m) m

def runPingPong {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) : Nat → PingPongState T Acc
  | 0 => { slot0 := none, slot1 := none, acc := init, epoch := 0, readSlot := 0, writeSlot := 1 }
  | m + 1 => pingPongEpilogue consume (runSteadyLoop loadTile consume (pingPongPrologue loadTile init) m) m

def runSteadyPairs {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) : Nat → PingPongState T Acc
  | 0 => st
  | p + 1 =>
    let stEven := pingPongSteadyStep loadTile consume (runSteadyPairs loadTile consume st p) (2 * p)
    pingPongSteadyStep loadTile consume stEven (2 * p + 1)

def runPingPongUnrolled2 {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) : Nat → PingPongState T Acc
  | 0 => { slot0 := none, slot1 := none, acc := init, epoch := 0, readSlot := 0, writeSlot := 1 }
  | m + 1 =>
    let pairs := m / 2
    let stPairs := runSteadyPairs loadTile consume (pingPongPrologue loadTile init) pairs
    let stTail := if m % 2 == 1 then pingPongSteadyStep loadTile consume stPairs (2 * pairs) else stPairs
    pingPongEpilogue consume stTail m

def pingPongSlotTrace : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => (List.range m).map (fun k => (k, k % 2)) ++ [(m, m % 2)]

def pingPongUnrolled2SlotTrace : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 =>
    let pairs := m / 2
    (List.range pairs).flatMap (fun p => [(2 * p, 0), (2 * p + 1, 1)]) ++
    (if m % 2 == 1 then [(2 * pairs, 0)] else []) ++ [(m, m % 2)]

end AIRLean.Prove.LoopSummary
