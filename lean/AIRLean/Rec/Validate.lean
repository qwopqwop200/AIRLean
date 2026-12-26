import AIRLean.Rec.ValidateDefs

/-!
# Pure Lean 4 Recording-v2 JSONL Schema & Integrity Validator (Proofs)

Formal soundness proofs for `AIRLean.Rec.Validate` (`ValidateDefs.lean` holds all runtime
definitions and JSONL validation logic).

Headline theorems (standard 3 axioms only, zero `sorry`, zero `partial def`):
- `validateRecords_empty_ok`
- `validateRecords_strict_seq_gap_detected`
- `validateRecords_duplicate_seq_detected`
- `validateRecords_valid_has_no_errors`
-/

namespace AIRLean.Rec.Validate
open Lean

/-! ## Formal Proofs -/

private theorem findSeqEntry_upsert_same (m : List SeqEntry) (pid epoch s : Nat) (seen : List Nat) :
    findSeqEntry (upsertSeqEntry m pid epoch s seen) pid epoch =
      some { pid, epoch, lastSeq := s, seen } := by
  induction m with
  | nil =>
    simp [upsertSeqEntry, findSeqEntry]
  | cons e rest ih =>
    by_cases h : (e.pid == pid && e.epoch == epoch) = true
    · simp [upsertSeqEntry, findSeqEntry, h]
    · simp [upsertSeqEntry, findSeqEntry, h, ih]

private theorem findSeqEntry_upsert_other (m : List SeqEntry) (pid epoch s : Nat) (seen : List Nat)
    (pid' epoch' : Nat) (hne : (pid == pid' && epoch == epoch') = false) :
    findSeqEntry (upsertSeqEntry m pid epoch s seen) pid' epoch' =
      findSeqEntry m pid' epoch' := by
  induction m with
  | nil =>
    simp [upsertSeqEntry, findSeqEntry, hne]
  | cons e rest ih =>
    by_cases h1 : (e.pid == pid && e.epoch == epoch) = true
    · have h2 : (e.pid == pid' && e.epoch == epoch') = false := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        rcases h1 with ⟨hp, he⟩
        subst hp; subst he
        exact hne
      simp [upsertSeqEntry, findSeqEntry, h1, h2, hne]
    · by_cases h2 : (e.pid == pid' && e.epoch == epoch') = true
      · simp [upsertSeqEntry, findSeqEntry, h1, h2]
      · simp [upsertSeqEntry, findSeqEntry, h1, h2, ih]

private def hasErrKind (st : ValState) (k : IssueKind) : Bool :=
  st.errors.any (fun i => i.kind == k)

private def hasGapKind (st : ValState) (k : IssueKind) : Bool :=
  st.gaps.any (fun i => i.kind == k)

private theorem hasErrKind_step_mono (st : ValState) (r : RecRecord) (k : IssueKind)
    (h : hasErrKind st k = true) : hasErrKind (stepRecord st r) k = true := by
  unfold stepRecord hasErrKind at *
  cases r.kind with
  | dispatch =>
    dsimp only
    split
    · simp [List.any_append, h]
    · split
      · simp [List.any_append, h]
      · split
        · simp [List.any_append, h]
        · split
          · simp [List.any_append, h]
          · simp [List.any_append, h]
  | _ => simp [List.any_append, h]

private theorem hasGapKind_step_mono (st : ValState) (r : RecRecord) (k : IssueKind)
    (h : hasGapKind st k = true) : hasGapKind (stepRecord st r) k = true := by
  unfold stepRecord hasGapKind at *
  cases r.kind with
  | dispatch =>
    dsimp only
    split
    · simp [List.any_append, h]
    · split
      · exact h
      · split
        · exact h
        · split
          · simp [List.any_append, h]
          · exact h
  | _ => exact h

private theorem hasErrKind_foldl_mono (recs : List RecRecord) (st : ValState) (k : IssueKind)
    (h : hasErrKind st k = true) : hasErrKind (recs.foldl stepRecord st) k = true := by
  induction recs generalizing st with
  | nil => exact h
  | cons r rest ih =>
    exact ih (stepRecord st r) (hasErrKind_step_mono st r k h)

private theorem hasGapKind_foldl_mono (recs : List RecRecord) (st : ValState) (k : IssueKind)
    (h : hasGapKind st k = true) : hasGapKind (recs.foldl stepRecord st) k = true := by
  induction recs generalizing st with
  | nil => exact h
  | cons r rest ih =>
    exact ih (stepRecord st r) (hasGapKind_step_mono st r k h)

private def seqSeenInMap (m : List SeqEntry) (pid epoch seq : Nat) : Prop :=
  ∃ e : SeqEntry, findSeqEntry m pid epoch = some e ∧ e.seen.contains seq = true

private theorem seqSeenInMap_step_mono (st : ValState) (r : RecRecord) (pid epoch seq : Nat)
    (h : seqSeenInMap st.seqMap pid epoch seq) :
    seqSeenInMap (stepRecord st r).seqMap pid epoch seq := by
  rcases h with ⟨e0, hfind0, hmem0⟩
  unfold stepRecord
  cases r.kind with
  | dispatch =>
    dsimp only
    by_cases hsame : (r.pid == pid && r.epoch == epoch) = true
    · have hpe : r.pid = pid ∧ r.epoch = epoch := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hsame
      rcases hpe with ⟨hpid, hepoch⟩
      subst hpid; subst hepoch
      simp only [hfind0]
      by_cases hc : e0.seen.contains r.seq = true
      · simp only [hc, ite_true]
        refine ⟨{ pid := r.pid, epoch := r.epoch, lastSeq := e0.lastSeq, seen := e0.seen }, ?_, hmem0⟩
        exact findSeqEntry_upsert_same st.seqMap r.pid r.epoch e0.lastSeq e0.seen
      · simp only [hc, Bool.false_eq_true, ite_false]
        have hmem' : (r.seq :: e0.seen).contains seq = true := by
          simp only [List.contains_iff_mem, List.mem_cons] at hmem0 ⊢
          exact Or.inr hmem0
        split
        · exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hmem'⟩
        · split
          · exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hmem'⟩
          · exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hmem'⟩
    · have hne : (r.pid == pid && r.epoch == epoch) = false := by
        cases hb : (r.pid == pid && r.epoch == epoch) with
        | false => rfl
        | true => exact False.elim (hsame hb)
      cases hf : findSeqEntry st.seqMap r.pid r.epoch with
      | none =>
        dsimp only
        refine ⟨e0, ?_, hmem0⟩
        rw [findSeqEntry_upsert_other _ _ _ _ _ _ _ hne]
        exact hfind0
      | some e =>
        dsimp only
        split
        · exact ⟨e0, by rw [findSeqEntry_upsert_other _ _ _ _ _ _ _ hne]; exact hfind0, hmem0⟩
        · split
          · exact ⟨e0, by rw [findSeqEntry_upsert_other _ _ _ _ _ _ _ hne]; exact hfind0, hmem0⟩
          · split
            · exact ⟨e0, by rw [findSeqEntry_upsert_other _ _ _ _ _ _ _ hne]; exact hfind0, hmem0⟩
            · exact ⟨e0, by rw [findSeqEntry_upsert_other _ _ _ _ _ _ _ hne]; exact hfind0, hmem0⟩
  | _ => exact ⟨e0, hfind0, hmem0⟩

private theorem seqSeenInMap_foldl_mono (recs : List RecRecord) (st : ValState) (pid epoch seq : Nat)
    (h : seqSeenInMap st.seqMap pid epoch seq) :
    seqSeenInMap (recs.foldl stepRecord st).seqMap pid epoch seq := by
  induction recs generalizing st with
  | nil => exact h
  | cons r rest ih =>
    exact ih (stepRecord st r) (seqSeenInMap_step_mono st r pid epoch seq h)

private theorem seqSeenInMap_after_dispatch (st : ValState) (r : RecRecord)
    (hk : r.kind = .dispatch) :
    seqSeenInMap (stepRecord st r).seqMap r.pid r.epoch r.seq := by
  unfold stepRecord
  rw [hk]
  dsimp only
  cases hf : findSeqEntry st.seqMap r.pid r.epoch with
  | none =>
    dsimp only
    refine ⟨{ pid := r.pid, epoch := r.epoch, lastSeq := r.seq, seen := [r.seq] }, ?_, ?_⟩
    · exact findSeqEntry_upsert_same st.seqMap r.pid r.epoch r.seq [r.seq]
    · simp
  | some e =>
    dsimp only
    by_cases hc : e.seen.contains r.seq = true
    · simp only [hc, ite_true]
      exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hc⟩
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hmem : (r.seq :: e.seen).contains r.seq = true := by simp
      split
      · exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hmem⟩
      · split
        · exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hmem⟩
        · exact ⟨_, findSeqEntry_upsert_same _ _ _ _ _, hmem⟩

private theorem stepRecord_emits_dup_when_seen (st : ValState) (r : RecRecord)
    (hk : r.kind = .dispatch) (hseen : seqSeenInMap st.seqMap r.pid r.epoch r.seq) :
    hasErrKind (stepRecord st r) .duplicateSeq = true := by
  rcases hseen with ⟨e, hfind, hc⟩
  unfold stepRecord hasErrKind
  rw [hk]
  dsimp only
  have hbeq : (IssueKind.duplicateSeq == IssueKind.duplicateSeq) = true := rfl
  simp only [hfind, hc, ite_true, List.any_append, List.any_cons, List.any_nil,
    mkDupSeqIssue, hbeq, Bool.or_true, Bool.true_or]

/-- Headline theorem 1: validating an empty recording produces no errors and no gaps. -/
theorem validateRecords_empty_ok :
    (validateRecords []).errors = [] ∧
    (validateRecords []).gaps = [] ∧
    (validateRecords []).isClean = true := by
  simp [validateRecords, ValidationReport.isClean]

/-- Headline theorem 2: a strict sequence gap (`r1.seq + 1 < r2.seq`) between two dispatches
of the same process image `(pid, epoch)` is always detected as `.seqGap`. -/
theorem validateRecords_strict_seq_gap_detected
    (r1 r2 : RecRecord) (rest : List RecRecord)
    (h1 : r1.kind = .dispatch) (h2 : r2.kind = .dispatch)
    (hpid : r2.pid = r1.pid) (hepoch : r2.epoch = r1.epoch)
    (hgap : r1.seq + 1 < r2.seq) :
    (validateRecords (r1 :: r2 :: rest)).hasIssueKind .seqGap = true := by
  unfold validateRecords ValidationReport.hasIssueKind
  simp only [List.foldl_cons, Bool.or_eq_true]
  right
  apply hasGapKind_foldl_mono rest (stepRecord (stepRecord {} r1) r2) .seqGap
  have hst1_map :
      findSeqEntry (stepRecord {} r1).seqMap r1.pid r1.epoch =
        some { pid := r1.pid, epoch := r1.epoch, lastSeq := r1.seq, seen := [r1.seq] } := by
    unfold stepRecord
    rw [h1]
    simp [findSeqEntry, upsertSeqEntry]
  have hfind2 :
      findSeqEntry (stepRecord {} r1).seqMap r2.pid r2.epoch =
        some { pid := r1.pid, epoch := r1.epoch, lastSeq := r1.seq, seen := [r1.seq] } := by
    rw [hpid, hepoch]
    exact hst1_map
  have hne : r2.seq ≠ r1.seq := by omega
  have hnotseen : ([r1.seq].contains r2.seq) = false := by
    simp [hne]
  have hnotlt : ¬ (r2.seq < r1.seq) := by omega
  have hgt : r2.seq > r1.seq + 1 := hgap
  have hbeq : (IssueKind.seqGap == IssueKind.seqGap) = true := rfl
  generalize hst1 : stepRecord {} r1 = st1 at hfind2 ⊢
  unfold stepRecord hasGapKind
  rw [h2]
  dsimp only
  simp only [hfind2, hnotseen, Bool.false_eq_true, ite_false, hnotlt, hgt, ite_true,
    mkSeqGapIssue, List.any_append, List.any_cons, List.any_nil, hbeq, Bool.or_true, Bool.true_or]

/-- Headline theorem 3: any duplicate dispatch `seq` within the same process image `(pid, epoch)`
— even with arbitrary intervening records — is always detected as `.duplicateSeq`. -/
theorem validateRecords_duplicate_seq_detected
    (pre mid suf : List RecRecord) (r1 r2 : RecRecord)
    (h1 : r1.kind = .dispatch) (h2 : r2.kind = .dispatch)
    (hpid : r2.pid = r1.pid) (hepoch : r2.epoch = r1.epoch)
    (hseq : r2.seq = r1.seq) :
    (validateRecords (pre ++ r1 :: mid ++ r2 :: suf)).hasIssueKind .duplicateSeq = true := by
  unfold validateRecords ValidationReport.hasIssueKind
  simp only [List.foldl_append, List.foldl_cons, Bool.or_eq_true]
  left
  let stPre := pre.foldl stepRecord {}
  let st1 := stepRecord stPre r1
  have hseen1 : seqSeenInMap st1.seqMap r1.pid r1.epoch r1.seq :=
    seqSeenInMap_after_dispatch stPre r1 h1
  let stMid := mid.foldl stepRecord st1
  have hseenMid : seqSeenInMap stMid.seqMap r2.pid r2.epoch r2.seq := by
    rw [hpid, hepoch, hseq]
    exact seqSeenInMap_foldl_mono mid st1 r1.pid r1.epoch r1.seq hseen1
  have hdup : hasErrKind (stepRecord stMid r2) .duplicateSeq = true :=
    stepRecord_emits_dup_when_seen stMid r2 h2 hseenMid
  exact hasErrKind_foldl_mono suf (stepRecord stMid r2) .duplicateSeq hdup

/-- Inductive characterization of a well-formed recording stream whose per-image dispatch
sequence numbers start at 0 and increase consecutively by 1 with no gaps or duplicates. -/
inductive ValidFrom : List SeqEntry → List RecRecord → Prop where
  | nil (m : List SeqEntry) : ValidFrom m []
  | nonDispatch (m : List SeqEntry) (r : RecRecord) (rest : List RecRecord) :
      r.kind ≠ .dispatch →
      checkRecordFields r = [] →
      ValidFrom m rest →
      ValidFrom m (r :: rest)
  | firstDispatch (m : List SeqEntry) (r : RecRecord) (rest : List RecRecord) :
      r.kind = .dispatch →
      checkRecordFields r = [] →
      findSeqEntry m r.pid r.epoch = none →
      r.seq = 0 →
      ValidFrom (upsertSeqEntry m r.pid r.epoch 0 [0]) rest →
      ValidFrom m (r :: rest)
  | nextDispatch (m : List SeqEntry) (r : RecRecord) (e : SeqEntry) (rest : List RecRecord) :
      r.kind = .dispatch →
      checkRecordFields r = [] →
      findSeqEntry m r.pid r.epoch = some e →
      r.seq = e.lastSeq + 1 →
      e.seen.contains r.seq = false →
      ValidFrom (upsertSeqEntry m r.pid r.epoch r.seq (r.seq :: e.seen)) rest →
      ValidFrom m (r :: rest)

def ValidRecording (recs : List RecRecord) : Prop :=
  ValidFrom [] recs

private theorem foldl_stepRecord_valid (m : List SeqEntry) (recs : List RecRecord)
    (hv : ValidFrom m recs) :
    ∀ (st : ValState), st.seqMap = m → st.errors = [] → st.gaps = [] →
      (recs.foldl stepRecord st).errors = [] ∧ (recs.foldl stepRecord st).gaps = [] := by
  induction hv with
  | nil _ =>
    intro st _ herr hgap
    exact ⟨herr, hgap⟩
  | nonDispatch m r rest hnd hfields _ ih =>
    intro st hmap herr hgap
    have hstep : stepRecord st r = { st with errors := [] } := by
      unfold stepRecord
      cases hkd : r.kind with
      | dispatch => exact False.elim (hnd hkd)
      | _ => simp [hfields, herr]
    rw [List.foldl_cons, hstep]
    exact ih { st with errors := [] } hmap rfl hgap
  | firstDispatch m r rest hk hfields hfind hseq _ ih =>
    intro st hmap herr hgap
    have hstep : stepRecord st r =
        { errors := [], gaps := [], seqMap := upsertSeqEntry m r.pid r.epoch 0 [0] } := by
      unfold stepRecord
      rw [hk]
      simp [hmap, hfind, hfields, hseq, herr, hgap]
    rw [List.foldl_cons, hstep]
    exact ih _ rfl rfl rfl
  | nextDispatch m r e rest hk hfields hfind hseq hnotseen _ ih =>
    intro st hmap herr hgap
    have hnotlt : ¬ (r.seq < e.lastSeq) := by omega
    have hnotgt : ¬ (r.seq > e.lastSeq + 1) := by omega
    have hstep : stepRecord st r =
        { errors := [], gaps := [], seqMap := upsertSeqEntry m r.pid r.epoch r.seq (r.seq :: e.seen) } := by
      unfold stepRecord
      rw [hk]
      dsimp only
      simp only [hmap, hfind, hfields, hnotseen, Bool.false_eq_true, ite_false,
        hnotlt, hnotgt, herr, hgap, List.append_nil]
    rw [List.foldl_cons, hstep]
    exact ih _ rfl rfl rfl

/-- Headline theorem 4: every valid recording produces zero errors and zero gaps. -/
theorem validateRecords_valid_has_no_errors (recs : List RecRecord) (h : ValidRecording recs) :
    (validateRecords recs).errors = [] ∧ (validateRecords recs).gaps = [] := by
  unfold validateRecords
  exact foldl_stepRecord_valid [] recs h {} rfl rfl rfl

end AIRLean.Rec.Validate
