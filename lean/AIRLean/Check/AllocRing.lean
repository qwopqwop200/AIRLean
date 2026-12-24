/-!
# Bounded Atomic-Schedule Witness Verifier for Slab Allocators & Ring Buffers
(`AIRLean.Check.AllocRing`)

Verifies concrete bounded execution schedules of lock-free GPU dynamic allocators and
producer-consumer ring buffers:

* **GPU Slab Allocator (`checkSlabTrace`)**: replays `(alloc, free, writeSlot)` events and
  detects **double-allocation** (two threads holding the same live slot without an intervening
  `free`), double-free, and write-to-unowned/reallocated slot bugs.
* **Ring Buffer (`checkRingTrace`)**: replays `(produce, consume)` events on a ring buffer of
  capacity `cap` and detects **wraparound overwrite** (`head - tail ≥ cap`, overwriting an
  unconsumed entry at `head % cap`) and consumer underflow (`tail ≥ head`).
* **Trace-level witness soundness**:
  - `allocRing_doubleAlloc_witness_sound`: every reported `doubleAlloc slot tid1 tid2 stepIdx`
    corresponds to an earlier `alloc tid1 slot` at some `i < stepIdx`, `ops[stepIdx]? = some (.alloc tid2 slot)`,
    and NO `free _ slot` between `i` and `stepIdx`.
  - `allocRing_wraparound_witness_sound`: every reported `ringWrapOverwrite` occurs at a
    `produce` step where the ring is full (`cap = 0 ∨ head - tail ≥ cap`) and `slot = head % cap`.
-/

namespace AIRLean.Check.AllocRing

/-! ## GPU Slab Allocator Model -/

/-- One atomic-schedule step in a GPU slab allocator trace. -/
inductive SlabOp where
  | alloc (tid slot : Nat)
  | free (tid slot : Nat)
  | writeSlot (tid slot : Nat)
  deriving Repr, DecidableEq

/-- Slab allocator bug witness. -/
inductive SlabWitness where
  | doubleAlloc (slot ownerTid newTid stepIdx : Nat)
  | doubleFree (slot tid stepIdx : Nat)
  | unownedWrite (slot tid stepIdx : Nat)
  deriving Repr, DecidableEq

/-- Lookup current live owner of `slot` in an association list `(slot, (ownerTid, allocStep))`. -/
def lookupOwner (owners : List (Nat × Nat × Nat)) (slot : Nat) : Option (Nat × Nat) :=
  (owners.find? fun p => p.1 == slot).map Prod.snd

/-- Remove `slot` from the live owner table. -/
def removeOwner (owners : List (Nat × Nat × Nat)) (slot : Nat) : List (Nat × Nat × Nat) :=
  owners.filter fun p => p.1 != slot

/-- Replay a slab allocator trace from step `stepIdx`, returning the first witness if any. -/
def checkSlabGo : Nat → List (Nat × Nat × Nat) → List SlabOp → Option SlabWitness
  | _, _, [] => none
  | stepIdx, owners, op :: rest =>
    match op with
    | .alloc tid slot =>
      match lookupOwner owners slot with
      | some (ownerTid, _) => some (.doubleAlloc slot ownerTid tid stepIdx)
      | none => checkSlabGo (stepIdx + 1) ((slot, tid, stepIdx) :: owners) rest
    | .free tid slot =>
      match lookupOwner owners slot with
      | none => some (.doubleFree slot tid stepIdx)
      | some _ => checkSlabGo (stepIdx + 1) (removeOwner owners slot) rest
    | .writeSlot tid slot =>
      match lookupOwner owners slot with
      | some (ownerTid, _) =>
        if ownerTid == tid then checkSlabGo (stepIdx + 1) owners rest
        else some (.unownedWrite slot tid stepIdx)
      | none => some (.unownedWrite slot tid stepIdx)

/-- Check a bounded slab allocator trace for double-allocation, double-free, or unowned writes. -/
def checkSlabTrace (ops : List SlabOp) : Option SlabWitness :=
  checkSlabGo 0 [] ops

/-! ## Ring-Buffer Wraparound Model -/

/-- One step in a GPU producer-consumer ring-buffer trace. -/
inductive RingOp where
  | produce (tid : Nat)
  | consume (tid : Nat)
  deriving Repr, DecidableEq

/-- Ring-buffer bug witness. -/
inductive RingWitness where
  | ringWrapOverwrite (tid slot head tail cap stepIdx : Nat)
  | ringUnderflow (tid head tail stepIdx : Nat)
  deriving Repr, DecidableEq

/-- Replay a ring-buffer trace with capacity `cap` from `(stepIdx, head, tail)`. -/
def checkRingGo (cap : Nat) : Nat → Nat → Nat → List RingOp → Option RingWitness
  | _, _, _, [] => none
  | stepIdx, head, tail, op :: rest =>
    match op with
    | .produce tid =>
      if cap == 0 || head - tail ≥ cap then
        some (.ringWrapOverwrite tid (head % cap) head tail cap stepIdx)
      else
        checkRingGo cap (stepIdx + 1) (head + 1) tail rest
    | .consume tid =>
      if tail ≥ head then
        some (.ringUnderflow tid head tail stepIdx)
      else
        checkRingGo cap (stepIdx + 1) head (tail + 1) rest

/-- Check a bounded ring-buffer schedule for wraparound overwrites or underflows. -/
def checkRingTrace (cap : Nat) (ops : List RingOp) : Option RingWitness :=
  checkRingGo cap 0 0 0 ops

/-! ## Soundness Theorems -/

/-- Invariant tying the live owner table at step `k` back to the full trace `fullOps`:
every live entry `(slot, ownerTid, allocIdx)` came from `fullOps[allocIdx]? = some (.alloc ownerTid slot)`
with `allocIdx < k` and NO `free _ slot` at any index `j` with `allocIdx < j < k`. -/
def OwnersValid (fullOps : List SlabOp) (k : Nat) (owners : List (Nat × Nat × Nat)) : Prop :=
  ∀ s tid aIdx, (s, tid, aIdx) ∈ owners →
    aIdx < k ∧
    fullOps[aIdx]? = some (.alloc tid s) ∧
    ∀ j t, aIdx < j → j < k → fullOps[j]? ≠ some (.free t s)

private theorem lookupOwner_mem {owners : List (Nat × Nat × Nat)} {slot tid aIdx : Nat}
    (h : lookupOwner owners slot = some (tid, aIdx)) :
    (slot, tid, aIdx) ∈ owners := by
  unfold lookupOwner at h
  cases hf : owners.find? (fun p => p.1 == slot) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hp1 : p.1 = slot := beq_iff_eq.mp hpred
    rcases p with ⟨s, t, a⟩
    simp only at hp1 h
    cases h
    subst hp1
    exact hmem

private theorem ownersValid_step_alloc {fullOps : List SlabOp} {k slot tid : Nat}
    {owners : List (Nat × Nat × Nat)}
    (hinv : OwnersValid fullOps k owners)
    (hat : fullOps[k]? = some (.alloc tid slot)) :
    OwnersValid fullOps (k + 1) ((slot, tid, k) :: owners) := by
  intro s t aIdx hmem
  rcases List.mem_cons.mp hmem with hhead | htail
  · cases hhead
    refine ⟨by omega, hat, ?_⟩
    intro j _ h1 h2; omega
  · obtain ⟨hlt, hal, hnf⟩ := hinv s t aIdx htail
    refine ⟨by omega, hal, ?_⟩
    intro j t' h1 h2 hfree
    by_cases hjk : j = k
    · subst hjk
      rw [hat] at hfree
      cases hfree
    · exact hnf j t' h1 (by omega) hfree

private theorem ownersValid_step_free {fullOps : List SlabOp} {k slot tid : Nat}
    {owners : List (Nat × Nat × Nat)}
    (hinv : OwnersValid fullOps k owners)
    (hat : fullOps[k]? = some (.free tid slot)) :
    OwnersValid fullOps (k + 1) (removeOwner owners slot) := by
  intro s t aIdx hmem
  unfold removeOwner at hmem
  rw [List.mem_filter] at hmem
  obtain ⟨hmem', hne⟩ := hmem
  have hsne : s ≠ slot := bne_iff_ne.mp hne
  obtain ⟨hlt, hal, hnf⟩ := hinv s t aIdx hmem'
  refine ⟨by omega, hal, ?_⟩
  intro j t' h1 h2 hfree
  by_cases hjk : j = k
  · subst hjk
    rw [hat] at hfree
    cases hfree
    exact hsne rfl
  · exact hnf j t' h1 (by omega) hfree

private theorem ownersValid_step_write {fullOps : List SlabOp} {k slot tid : Nat}
    {owners : List (Nat × Nat × Nat)}
    (hinv : OwnersValid fullOps k owners)
    (hat : fullOps[k]? = some (.writeSlot tid slot)) :
    OwnersValid fullOps (k + 1) owners := by
  intro s t aIdx hmem
  obtain ⟨hlt, hal, hnf⟩ := hinv s t aIdx hmem
  refine ⟨by omega, hal, ?_⟩
  intro j t' h1 h2 hfree
  by_cases hjk : j = k
  · subst hjk
    rw [hat] at hfree
    cases hfree
  · exact hnf j t' h1 (by omega) hfree

private theorem checkSlabGo_doubleAlloc_sound (fullOps : List SlabOp) :
    ∀ (k : Nat) (owners : List (Nat × Nat × Nat)) (rem : List SlabOp)
      (slot tid1 tid2 stepIdx : Nat),
      OwnersValid fullOps k owners →
      (∀ i, rem[i]? = fullOps[k + i]?) →
      checkSlabGo k owners rem = some (.doubleAlloc slot tid1 tid2 stepIdx) →
      ∃ allocIdx, allocIdx < stepIdx ∧
        fullOps[allocIdx]? = some (.alloc tid1 slot) ∧
        fullOps[stepIdx]? = some (.alloc tid2 slot) ∧
        ∀ j t, allocIdx < j → j < stepIdx → fullOps[j]? ≠ some (.free t slot)
  | _, _, [], _, _, _, _, _, _, h => by simp [checkSlabGo] at h
  | k, owners, op :: rest, slot, tid1, tid2, stepIdx, hinv, hrem, h => by
    have hhead : fullOps[k]? = some op := by
      have h0 := hrem 0
      simpa using h0.symm
    have hrest : ∀ i, rest[i]? = fullOps[(k + 1) + i]? := by
      intro i
      have hi := hrem (i + 1)
      have hadd : k + (i + 1) = (k + 1) + i := by omega
      rw [hadd] at hi
      simpa using hi
    cases op with
    | alloc tid s =>
      unfold checkSlabGo at h
      dsimp only at h
      cases hlk : lookupOwner owners s with
      | some p =>
        rw [hlk] at h
        cases h
        obtain ⟨ownerTid, allocIdx⟩ := p
        have hmem := lookupOwner_mem hlk
        obtain ⟨hlt, hal, hnf⟩ := hinv slot ownerTid allocIdx hmem
        exact ⟨allocIdx, hlt, hal, hhead, hnf⟩
      | none =>
        rw [hlk] at h
        exact checkSlabGo_doubleAlloc_sound fullOps (k + 1) ((s, tid, k) :: owners) rest
          slot tid1 tid2 stepIdx (ownersValid_step_alloc hinv hhead) hrest h
    | free tid s =>
      unfold checkSlabGo at h
      dsimp only at h
      cases hlk : lookupOwner owners s with
      | none => rw [hlk] at h; cases h
      | some _ =>
        rw [hlk] at h
        exact checkSlabGo_doubleAlloc_sound fullOps (k + 1) (removeOwner owners s) rest
          slot tid1 tid2 stepIdx (ownersValid_step_free hinv hhead) hrest h
    | writeSlot tid s =>
      unfold checkSlabGo at h
      dsimp only at h
      cases hlk : lookupOwner owners s with
      | none => rw [hlk] at h; cases h
      | some p =>
        rw [hlk] at h
        dsimp only at h
        split at h
        · exact checkSlabGo_doubleAlloc_sound fullOps (k + 1) owners rest
            slot tid1 tid2 stepIdx (ownersValid_step_write hinv hhead) hrest h
        · cases h

/-- **Slab double-allocation witness soundness**: whenever `checkSlabTrace ops` reports
`some (.doubleAlloc slot tid1 tid2 stepIdx)`, there exists an earlier step `allocIdx < stepIdx`
where `tid1` allocated `slot`, `ops[stepIdx]? = some (.alloc tid2 slot)`, and NO thread freed
`slot` anywhere strictly between `allocIdx` and `stepIdx`. -/
theorem allocRing_doubleAlloc_witness_sound
    (ops : List SlabOp) (slot tid1 tid2 stepIdx : Nat)
    (hw : checkSlabTrace ops = some (.doubleAlloc slot tid1 tid2 stepIdx)) :
    ∃ allocIdx, allocIdx < stepIdx ∧
      ops[allocIdx]? = some (.alloc tid1 slot) ∧
      ops[stepIdx]? = some (.alloc tid2 slot) ∧
      ∀ j t, allocIdx < j → j < stepIdx → ops[j]? ≠ some (.free t slot) := by
  exact checkSlabGo_doubleAlloc_sound ops 0 [] ops slot tid1 tid2 stepIdx
    (fun _ _ _ h => nomatch h) (fun i => by simp) hw

private theorem checkRingGo_wrap_sound (cap : Nat) (fullOps : List RingOp) :
    ∀ (k head tail : Nat) (rem : List RingOp) (tid slot h t c stepIdx : Nat),
      (∀ i, rem[i]? = fullOps[k + i]?) →
      checkRingGo cap k head tail rem = some (.ringWrapOverwrite tid slot h t c stepIdx) →
      c = cap ∧ (cap = 0 ∨ h - t ≥ cap) ∧ slot = h % cap ∧
      fullOps[stepIdx]? = some (.produce tid)
  | _, _, _, [], _, _, _, _, _, _, _, hw => by simp [checkRingGo] at hw
  | k, head, tail, op :: rest, tid, slot, h, t, c, stepIdx, hrem, hw => by
    have hhead : fullOps[k]? = some op := by
      have h0 := hrem 0
      simpa using h0.symm
    have hrest : ∀ i, rest[i]? = fullOps[(k + 1) + i]? := by
      intro i
      have hi := hrem (i + 1)
      have hadd : k + (i + 1) = (k + 1) + i := by omega
      rw [hadd] at hi
      simpa using hi
    cases op with
    | produce pTid =>
      unfold checkRingGo at hw
      dsimp only at hw
      split at hw
      · rename_i hcond
        cases hw
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        exact ⟨rfl, hcond, rfl, hhead⟩
      · exact checkRingGo_wrap_sound cap fullOps (k + 1) (head + 1) tail rest
          tid slot h t c stepIdx hrest hw
    | consume _ =>
      unfold checkRingGo at hw
      dsimp only at hw
      split at hw
      · cases hw
      · exact checkRingGo_wrap_sound cap fullOps (k + 1) head (tail + 1) rest
          tid slot h t c stepIdx hrest hw

/-- **Ring-buffer wraparound overwrite witness soundness**: whenever `checkRingTrace cap ops`
reports `some (.ringWrapOverwrite tid slot head tail c stepIdx)`, `stepIdx` is a `produce tid`
step at which the ring buffer is full (`cap = 0 ∨ head - tail ≥ cap`) and `slot = head % cap`. -/
theorem allocRing_wraparound_witness_sound
    (cap : Nat) (ops : List RingOp) (tid slot head tail c stepIdx : Nat)
    (hw : checkRingTrace cap ops = some (.ringWrapOverwrite tid slot head tail c stepIdx)) :
    c = cap ∧ (cap = 0 ∨ head - tail ≥ cap) ∧ slot = head % cap ∧
    ops[stepIdx]? = some (.produce tid) :=
  checkRingGo_wrap_sound cap ops 0 0 0 ops tid slot head tail c stepIdx (fun i => by simp) hw

end AIRLean.Check.AllocRing
