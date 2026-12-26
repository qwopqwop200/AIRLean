import AIRLean.Prove.LoopSummaryDefs

namespace AIRLean.Prove.LoopSummary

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

theorem composeStep_apply {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (s2 s1 : α × α) (x : α) :
    applySummary ops (composeStep ops s2 s1) x = applySummary ops s2 (applySummary ops s1 x) := by
  simp only [applySummary, composeStep]; rw [law.left_distrib, law.mul_assoc, law.add_assoc]

theorem composeStep_assoc {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (s3 s2 s1 : α × α) :
    composeStep ops s3 (composeStep ops s2 s1) = composeStep ops (composeStep ops s3 s2) s1 := by
  simp only [composeStep]; rw [law.mul_assoc, law.left_distrib, law.mul_assoc, law.add_assoc]

theorem composeStep_id_left {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (s : α × α) :
    composeStep ops (ops.one, ops.zero) s = s := by cases s; simp only [composeStep, law.one_mul, law.add_zero]

theorem composeStep_id_right {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (s : α × α) :
    composeStep ops s (ops.one, ops.zero) = s := by cases s; simp only [composeStep, law.mul_one, law.mul_zero, law.zero_add]

theorem applySummary_id {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (x : α) :
    applySummary ops (ops.one, ops.zero) x = x := by simp only [applySummary, law.one_mul, law.add_zero]

private theorem foldl_act {α β γ : Type} (step : β → α → β) (mul : γ → α → γ) (act : γ → β → β)
    (hact : ∀ a c b, step (act c b) a = act (mul c a) b) :
    ∀ (xs : List α) (c : γ) (b : β), xs.foldl step (act c b) = act (xs.foldl mul c) b
  | [], _, _ => rfl
  | x :: rest, c, b => by simp only [List.foldl_cons, hact]; exact foldl_act step mul act hact rest (mul c x) b

theorem runAffineLoop_eq_summary {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (steps : List (α × α)) (init : α) :
    runAffineLoop ops steps init = ops.add (ops.mul (summarizeSteps ops steps).1 init) (summarizeSteps ops steps).2 := by
  have h := foldl_act (step := fun x (ab : α × α) => ops.add (ops.mul ab.1 x) ab.2)
    (mul := fun acc st => composeStep ops st acc) (act := applySummary ops)
    (fun st s x => (composeStep_apply law st s x).symm) steps (ops.one, ops.zero) init
  rwa [applySummary_id law] at h

theorem runAffineLoop_append {α : Type} (ops : SemiringOps α) (s1 s2 : List (α × α)) (init : α) :
    runAffineLoop ops (s1 ++ s2) init = runAffineLoop ops s2 (runAffineLoop ops s1 init) := by
  simp only [runAffineLoop, List.foldl_append]

theorem summarizeSteps_append {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (s1 s2 : List (α × α)) :
    summarizeSteps ops (s1 ++ s2) = composeStep ops (summarizeSteps ops s2) (summarizeSteps ops s1) := by
  unfold summarizeSteps; rw [List.foldl_append]
  have h := foldl_act (fun acc st => composeStep ops st acc) (fun acc st => composeStep ops st acc) (composeStep ops)
    (fun st c b => composeStep_assoc law st c b) s2 (ops.one, ops.zero)
    (s1.foldl (fun acc step => composeStep ops step acc) (ops.one, ops.zero))
  rwa [composeStep_id_left law] at h

theorem summarizeSteps_chunks {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (chunks : List (List (α × α))) :
    summarizeSteps ops chunks.flatten =
      chunks.foldl (fun acc ch => composeStep ops (summarizeSteps ops ch) acc) (ops.one, ops.zero) := by
  have h := foldl_act (fun acc ch => composeStep ops (summarizeSteps ops ch) acc)
    (fun acc ch => acc ++ ch) (fun xs s => composeStep ops (summarizeSteps ops xs) s)
    (fun ch xs s => by rw [summarizeSteps_append law, composeStep_assoc law]) chunks [] (ops.one, ops.zero)
  have hflat : ∀ (cs : List (List (α × α))) (pre : List (α × α)), cs.foldl (· ++ ·) pre = pre ++ cs.flatten := fun cs => by
    induction cs with | nil => simp | cons _ _ ih => intro pre; simp [ih, List.append_assoc]
  simp only [summarizeSteps, List.foldl_nil] at h
  rw [composeStep_id_left law, hflat, List.nil_append, composeStep_id_right law] at h; exact h.symm

private def stepPowNaive {α : Type} (ops : SemiringOps α) (base : α × α) : Nat → α × α
  | 0 => (ops.one, ops.zero) | n + 1 => composeStep ops base (stepPowNaive ops base n)

private theorem stepPowNaive_add {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (base : α × α) (m n : Nat) :
    stepPowNaive ops base (m + n) = composeStep ops (stepPowNaive ops base m) (stepPowNaive ops base n) := by
  induction m with
  | zero => simp only [Nat.zero_add, stepPowNaive]; exact (composeStep_id_left law _).symm
  | succ m ih => rw [Nat.succ_add]; simp only [stepPowNaive]; rw [ih, composeStep_assoc law]

private theorem stepPowNaive_mul2 {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (base : α × α) (k : Nat) :
    stepPowNaive ops (composeStep ops base base) k = stepPowNaive ops base (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stepPowNaive, ih]; rw [show 2 * (k + 1) = 2 + 2 * k by omega, stepPowNaive_add law]
    simp only [stepPowNaive, composeStep_id_right law]

private theorem summarizePow_go_eq {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    ∀ (n : Nat) (base acc : α × α), summarizePow.go ops n base acc = composeStep ops (stepPowNaive ops base n) acc
  | 0, _, acc => by simp only [summarizePow.go, beq_self_eq_true, ↓reduceIte, stepPowNaive]; exact (composeStep_id_left law acc).symm
  | n + 1, base, acc => by
    unfold summarizePow.go
    simp only [show ((n + 1) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [summarizePow_go_eq law ((n + 1) / 2), stepPowNaive_mul2 law]; split
    · rename_i hodd; simp only [beq_iff_eq] at hodd
      have hsucc : composeStep ops (stepPowNaive ops base (2 * ((n + 1) / 2))) base = stepPowNaive ops base (2 * ((n + 1) / 2) + 1) := by
        have h := stepPowNaive_add law base (2 * ((n + 1) / 2)) 1; simp only [stepPowNaive, composeStep_id_right law] at h; exact h.symm
      rw [composeStep_assoc law, hsucc, show 2 * ((n + 1) / 2) + 1 = n + 1 by omega]
    · rename_i heven; simp only [beq_iff_eq] at heven; rw [show 2 * ((n + 1) / 2) = n + 1 by omega]
  termination_by n _ _ => n
  decreasing_by omega

theorem summarizePow_eq_replicate {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) (step : α × α) (n : Nat) :
    summarizeSteps ops (List.replicate n step) = summarizePow ops step n := by
  have hnaive : ∀ m, summarizeSteps ops (List.replicate m step) = stepPowNaive ops step m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ', summarizeSteps_append law, ih]; simp only [summarizeSteps, List.foldl_cons, List.foldl_nil, composeStep_id_right law, stepPowNaive]
  rw [hnaive, summarizePow, summarizePow_go_eq law, composeStep_id_right law]

theorem ratSemiringLaw : SemiringLaw ratSemiringOps :=
  ⟨Rat.add_assoc, Rat.zero_add, Rat.add_zero, Rat.mul_assoc, Rat.one_mul, Rat.mul_one, Rat.mul_add, Rat.add_mul, Rat.zero_mul, Rat.mul_zero⟩

theorem bvSemiringLaw (w : Nat) : SemiringLaw (bvSemiringOps w) where
  add_assoc := BitVec.add_assoc
  zero_add := fun a => BitVec.zero_add a
  add_zero := fun a => BitVec.add_zero a
  mul_assoc := BitVec.mul_assoc
  one_mul := fun a => match w with
    | 0 => BitVec.eq_of_toNat_eq (by have := (BitVec.ofNat 0 1 * a).isLt; have := a.isLt; omega)
    | _ + 1 => BitVec.one_mul a
  mul_one := fun a => match w with
    | 0 => BitVec.eq_of_toNat_eq (by have := (a * BitVec.ofNat 0 1).isLt; have := a.isLt; omega)
    | _ + 1 => BitVec.mul_one a
  left_distrib := fun _ _ _ => BitVec.mul_add
  right_distrib := fun _ _ _ => BitVec.add_mul
  zero_mul := fun _ => BitVec.zero_mul
  mul_zero := fun _ => BitVec.mul_zero

theorem intSemiringLaw : SemiringLaw intSemiringOps :=
  ⟨Int.add_assoc, Int.zero_add, Int.add_zero, Int.mul_assoc, Int.one_mul, Int.mul_one, Int.mul_add, Int.add_mul, Int.zero_mul, Int.mul_zero⟩

theorem tropMaxSemiringLaw : SemiringLaw tropMaxSemiringOps where
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  one_mul := fun a => by cases a <;> simp [tropMaxSemiringOps]
  mul_one := fun a => by cases a <;> simp [tropMaxSemiringOps]
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> simp [tropMaxSemiringOps] <;> omega
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl

/-! ## Part 2: 2-Phase Double-Buffered Ping-Pong Parity-Cycle Invariant -/

theorem pingPong_disjoint_slots (k : Nat) : k % 2 ≠ (k + 1) % 2 := by omega

private theorem getSlot_setSlot {T Acc : Type} (st : PingPongState T Acc) (s t : Nat) (v : T) :
    (st.setSlot s v).getSlot t = if s % 2 == t % 2 then some v else st.getSlot t := by
  unfold PingPongState.getSlot PingPongState.setSlot; split <;> split <;> simp_all <;> omega

theorem pingPong_getSlot_setSlot_same {T Acc : Type} (st : PingPongState T Acc) (s : Nat) (v : T) :
    (st.setSlot s v).getSlot s = some v := by simp [getSlot_setSlot]

theorem pingPong_getSlot_setSlot_other {T Acc : Type} (st : PingPongState T Acc) (k : Nat) (v : T) :
    (st.setSlot ((k + 1) % 2) v).getSlot (k % 2) = st.getSlot (k % 2) := by
  rw [getSlot_setSlot]; split <;> simp_all <;> omega

theorem pingPong_steadyStep_comm {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (k : Nat) :
    pingPongSteadyStep loadTile consume st k = pingPongSteadyStepRev loadTile consume st k := by
  unfold pingPongSteadyStep pingPongSteadyStepRev; dsimp only; rw [pingPong_getSlot_setSlot_other]
  have hacc : (st.setSlot ((k + 1) % 2) (loadTile (k + 1))).acc = st.acc := by unfold PingPongState.setSlot; split <;> rfl
  rw [hacc]

theorem runSteadyLoop_invariant {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (k : Nat) :
    let st := runSteadyLoop loadTile consume (pingPongPrologue loadTile init) k
    st.readSlot = k % 2 ∧ st.writeSlot = (k + 1) % 2 ∧ st.epoch = k + 1 ∧
      st.getSlot (k % 2) = some (loadTile k) ∧ st.acc = runSequential loadTile consume init k := by
  induction k with
  | zero => simp [runSteadyLoop, pingPongPrologue, PingPongState.getSlot, runSequential]
  | succ k ih =>
    rcases ih with ⟨_, _, _, hslot, hacc⟩; dsimp only [runSteadyLoop, pingPongSteadyStep]
    refine ⟨rfl, rfl, by omega, ?_, by rw [hslot, hacc]; rfl⟩
    simpa [PingPongState.getSlot, PingPongState.setSlot] using
      pingPong_getSlot_setSlot_same (runSteadyLoop loadTile consume (pingPongPrologue loadTile init) k) ((k + 1) % 2) (loadTile (k + 1))

theorem runSteadyPairs_eq_runSteadyLoop {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : PingPongState T Acc) (p : Nat) :
    runSteadyPairs loadTile consume st p = runSteadyLoop loadTile consume st (2 * p) := by
  induction p with | zero => rfl | succ p ih => rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega]; simp only [runSteadyPairs, runSteadyLoop, ih]

theorem runPingPongUnrolled2_eq_runPingPong {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (init : Acc) (n : Nat) : runPingPongUnrolled2 loadTile consume init n = runPingPong loadTile consume init n := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold runPingPongUnrolled2 runPingPong; dsimp only; rw [runSteadyPairs_eq_runSteadyLoop]; split
    · rename_i hodd; simp only [beq_iff_eq] at hodd
      have hm : 2 * (m / 2) + 1 = m := (by omega); generalize m / 2 = p at hm ⊢; subst hm; rfl
    · rename_i heven; simp only [beq_iff_eq] at heven; rw [show 2 * (m / 2) = m by omega]

theorem pingPong_slotTrace_eq (n : Nat) : pingPongSlotTrace n = (List.range n).map (fun k => (k, k % 2)) := by
  cases n with | zero => rfl | succ m => simp only [pingPongSlotTrace, List.range_succ, List.map_append, List.map_singleton]

private theorem pairSteps_eq_range (p : Nat) :
    (List.range p).flatMap (fun j => [(2 * j, 0), (2 * j + 1, 1)]) = (List.range (2 * p)).map (fun k => (k, k % 2)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc, show (2 * p) % 2 = 0 by omega, show (2 * p + 1) % 2 = 1 by omega]; rfl

theorem pingPongUnrolled2_slotTrace_eq (n : Nat) :
    pingPongUnrolled2SlotTrace n = (List.range n).map (fun k => (k, k % 2)) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold pingPongUnrolled2SlotTrace; dsimp only; rw [pairSteps_eq_range]; split
    · rename_i hodd; simp only [beq_iff_eq] at hodd
      have hm : 2 * (m / 2) + 1 = m := (by omega); generalize m / 2 = p at hm ⊢; subst hm
      simp only [List.range_succ, List.map_append, List.map_singleton, show (2 * p) % 2 = 0 by omega]
    · rename_i heven; simp only [beq_iff_eq] at heven
      simp only [List.append_nil, show 2 * (m / 2) = m by omega, List.range_succ, List.map_append, List.map_singleton]

theorem pingPong_parity_equiv {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    (runPingPong loadTile consume init n).acc = runSequential loadTile consume init n := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold runPingPong pingPongEpilogue; dsimp only
    obtain ⟨-, -, -, hslot, hacc⟩ := runSteadyLoop_invariant loadTile consume init m
    rw [hslot, hacc]; rfl

theorem pingPongUnrolled2_parity_equiv {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    (runPingPongUnrolled2 loadTile consume init n).acc = runSequential loadTile consume init n := by
  rw [runPingPongUnrolled2_eq_runPingPong]; exact pingPong_parity_equiv loadTile consume init n

end AIRLean.Prove.LoopSummary
