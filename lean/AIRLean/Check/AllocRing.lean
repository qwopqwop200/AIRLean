/-!
# Bounded Atomic-Schedule Witness Verifier for Slab Allocators & Ring Buffers (`AIRLean.Check.AllocRing`)

Verifies concrete bounded execution schedules of lock-free GPU slab allocators (`checkSlabTrace`)
and producer-consumer ring buffers (`checkRingTrace`), with trace-level soundness proofs.
-/

namespace AIRLean.Check.AllocRing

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

def lookupOwner (owners : List (Nat × Nat × Nat)) (slot : Nat) : Option (Nat × Nat) :=
  (owners.find? fun p => p.1 == slot).map Prod.snd

def removeOwner (owners : List (Nat × Nat × Nat)) (slot : Nat) : List (Nat × Nat × Nat) :=
  owners.filter fun p => p.1 != slot

/-- Replay a slab allocator trace from step `stepIdx`, returning the first witness if any. -/
def checkSlabGo : Nat → List (Nat × Nat × Nat) → List SlabOp → Option SlabWitness
  | _, _, [] => none
  | stepIdx, owners, op :: rest => match op with
    | .alloc tid slot => match lookupOwner owners slot with
      | some (ownerTid, _) => some (.doubleAlloc slot ownerTid tid stepIdx)
      | none => checkSlabGo (stepIdx + 1) ((slot, tid, stepIdx) :: owners) rest
    | .free tid slot => match lookupOwner owners slot with
      | none => some (.doubleFree slot tid stepIdx)
      | some _ => checkSlabGo (stepIdx + 1) (removeOwner owners slot) rest
    | .writeSlot tid slot => match lookupOwner owners slot with
      | some (ownerTid, _) =>
        if ownerTid == tid then checkSlabGo (stepIdx + 1) owners rest
        else some (.unownedWrite slot tid stepIdx)
      | none => some (.unownedWrite slot tid stepIdx)

def checkSlabTrace (ops : List SlabOp) : Option SlabWitness := checkSlabGo 0 [] ops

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
  | stepIdx, head, tail, op :: rest => match op with
    | .produce tid =>
      if cap == 0 || head - tail ≥ cap then some (.ringWrapOverwrite tid (head % cap) head tail cap stepIdx)
      else checkRingGo cap (stepIdx + 1) (head + 1) tail rest
    | .consume tid =>
      if tail ≥ head then some (.ringUnderflow tid head tail stepIdx)
      else checkRingGo cap (stepIdx + 1) head (tail + 1) rest

def checkRingTrace (cap : Nat) (ops : List RingOp) : Option RingWitness := checkRingGo cap 0 0 0 ops

/-! ## Soundness Theorems -/

/-- Live owner-table invariant at step `k` with respect to `fullOps`. -/
def OwnersValid (fullOps : List SlabOp) (k : Nat) (owners : List (Nat × Nat × Nat)) : Prop :=
  ∀ s tid aIdx, (s, tid, aIdx) ∈ owners →
    aIdx < k ∧ fullOps[aIdx]? = some (.alloc tid s) ∧
    ∀ j t, aIdx < j → j < k → fullOps[j]? ≠ some (.free t s)

private theorem lookupOwner_mem {owners : List (Nat × Nat × Nat)} {slot tid aIdx : Nat}
    (h : lookupOwner owners slot = some (tid, aIdx)) : (slot, tid, aIdx) ∈ owners := by
  unfold lookupOwner at h
  cases hf : owners.find? (fun p => p.1 == slot) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨s, t, a⟩
    have hp1 : s = slot := beq_iff_eq.mp (by simpa using List.find?_some hf)
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; subst hp1; exact List.mem_of_find?_eq_some hf

private theorem ownersValid_extend {fullOps : List SlabOp} {k : Nat} {owners : List (Nat × Nat × Nat)}
    (hinv : OwnersValid fullOps k owners) {s t aIdx : Nat} (hmem : (s, t, aIdx) ∈ owners)
    (hnotFree : ∀ t', fullOps[k]? ≠ some (.free t' s)) :
    aIdx < k + 1 ∧ fullOps[aIdx]? = some (.alloc t s) ∧
    ∀ j t', aIdx < j → j < k + 1 → fullOps[j]? ≠ some (.free t' s) := by
  obtain ⟨hlt, hal, hnf⟩ := hinv s t aIdx hmem
  refine ⟨by omega, hal, fun j t' h1 h2 => ?_⟩
  by_cases hjk : j = k
  · subst hjk; exact hnotFree t'
  · exact hnf j t' h1 (by omega)

private theorem checkSlabGo_doubleAlloc_sound (fullOps : List SlabOp) :
    ∀ (k : Nat) (owners : List (Nat × Nat × Nat)) (rem : List SlabOp) (slot tid1 tid2 stepIdx : Nat),
      OwnersValid fullOps k owners → (rem = fullOps.drop k) →
      checkSlabGo k owners rem = some (.doubleAlloc slot tid1 tid2 stepIdx) →
      ∃ allocIdx, allocIdx < stepIdx ∧
        fullOps[allocIdx]? = some (.alloc tid1 slot) ∧
        fullOps[stepIdx]? = some (.alloc tid2 slot) ∧
        ∀ j t, allocIdx < j → j < stepIdx → fullOps[j]? ≠ some (.free t slot)
  | _, _, [], _, _, _, _, _, _, h => by simp [checkSlabGo] at h
  | k, owners, op :: rest, slot, tid1, tid2, stepIdx, hinv, hrem, h => by
    have hhead : fullOps[k]? = some op := by
      have := congrArg (·[0]?) hrem; simpa [List.getElem?_drop] using this.symm
    have hrest : rest = fullOps.drop (k + 1) := by
      have := congrArg List.tail hrem; simpa [List.tail_drop] using this
    cases op with
    | alloc tid s =>
      simp only [checkSlabGo] at h
      cases hlk : lookupOwner owners s with
      | some p =>
        rw [hlk] at h; cases h; rcases p with ⟨ownerTid, allocIdx⟩
        obtain ⟨hlt, hal, hnf⟩ := hinv slot ownerTid allocIdx (lookupOwner_mem hlk)
        exact ⟨allocIdx, hlt, hal, hhead, hnf⟩
      | none =>
        rw [hlk] at h
        refine checkSlabGo_doubleAlloc_sound fullOps (k + 1) ((s, tid, k) :: owners) rest
          slot tid1 tid2 stepIdx (fun s' t' aIdx hm => ?_) hrest h
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1; exact ⟨by omega, hhead, fun _ _ h1 h2 => by omega⟩
        · exact ownersValid_extend hinv h2 fun _ hf => by rw [hhead] at hf; cases hf
    | free tid s =>
      simp only [checkSlabGo] at h
      cases hlk : lookupOwner owners s with
      | none => rw [hlk] at h; cases h
      | some _ =>
        rw [hlk] at h
        refine checkSlabGo_doubleAlloc_sound fullOps (k + 1) (removeOwner owners s) rest
          slot tid1 tid2 stepIdx (fun s' t' aIdx hm => ?_) hrest h
        obtain ⟨hm', hne⟩ := List.mem_filter.mp hm
        exact ownersValid_extend hinv hm' fun _ hf => by
          rw [hhead] at hf; cases hf; exact bne_iff_ne.mp hne rfl
    | writeSlot tid s =>
      simp only [checkSlabGo] at h
      cases hlk : lookupOwner owners s with
      | none => rw [hlk] at h; cases h
      | some p =>
        rw [hlk] at h; dsimp only at h; split at h
        · exact checkSlabGo_doubleAlloc_sound fullOps (k + 1) owners rest slot tid1 tid2 stepIdx
            (fun _ _ _ hm => ownersValid_extend hinv hm fun _ hf => by rw [hhead] at hf; cases hf) hrest h
        · cases h

/-- Slab double-allocation witness soundness. -/
theorem allocRing_doubleAlloc_witness_sound
    (ops : List SlabOp) (slot tid1 tid2 stepIdx : Nat)
    (hw : checkSlabTrace ops = some (.doubleAlloc slot tid1 tid2 stepIdx)) :
    ∃ allocIdx, allocIdx < stepIdx ∧
      ops[allocIdx]? = some (.alloc tid1 slot) ∧
      ops[stepIdx]? = some (.alloc tid2 slot) ∧
      ∀ j t, allocIdx < j → j < stepIdx → ops[j]? ≠ some (.free t slot) :=
  checkSlabGo_doubleAlloc_sound ops 0 [] ops slot tid1 tid2 stepIdx
    (fun _ _ _ h => nomatch h) rfl hw

private theorem checkRingGo_wrap_sound (cap : Nat) (fullOps : List RingOp) :
    ∀ (k head tail : Nat) (rem : List RingOp) (tid slot h t c stepIdx : Nat),
      (rem = fullOps.drop k) →
      checkRingGo cap k head tail rem = some (.ringWrapOverwrite tid slot h t c stepIdx) →
      c = cap ∧ (cap = 0 ∨ h - t ≥ cap) ∧ slot = h % cap ∧
      fullOps[stepIdx]? = some (.produce tid)
  | _, _, _, [], _, _, _, _, _, _, _, hw => by simp [checkRingGo] at hw
  | k, head, tail, op :: rest, tid, slot, h, t, c, stepIdx, hrem, hw => by
    have hhead : fullOps[k]? = some op := by
      have := congrArg (·[0]?) hrem; simpa [List.getElem?_drop] using this.symm
    have hrest : rest = fullOps.drop (k + 1) := by
      have := congrArg List.tail hrem; simpa [List.tail_drop] using this
    cases op with
    | produce pTid =>
      simp only [checkRingGo] at hw; split at hw
      · cases hw; rename_i hcond; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        exact ⟨rfl, hcond, rfl, hhead⟩
      · exact checkRingGo_wrap_sound cap fullOps (k + 1) (head + 1) tail rest tid slot h t c stepIdx hrest hw
    | consume _ =>
      simp only [checkRingGo] at hw; split at hw
      · cases hw
      · exact checkRingGo_wrap_sound cap fullOps (k + 1) head (tail + 1) rest tid slot h t c stepIdx hrest hw

/-- Ring-buffer wraparound overwrite witness soundness. -/
theorem allocRing_wraparound_witness_sound
    (cap : Nat) (ops : List RingOp) (tid slot head tail c stepIdx : Nat)
    (hw : checkRingTrace cap ops = some (.ringWrapOverwrite tid slot head tail c stepIdx)) :
    c = cap ∧ (cap = 0 ∨ head - tail ≥ cap) ∧ slot = head % cap ∧
    ops[stepIdx]? = some (.produce tid) :=
  checkRingGo_wrap_sound cap ops 0 0 0 ops tid slot head tail c stepIdx rfl hw

end AIRLean.Check.AllocRing
