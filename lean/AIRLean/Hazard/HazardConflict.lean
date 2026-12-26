import AIRLean.Hazard.HazardConflictDefs

/-!
# The conflict between two access sets (`hazardcheck` `conflict`)

Soundness proofs for `AIRLean.HazardConflictDefs`:
* `stepT_eq`, `scan_eq` — the 729-entry class-table scan matches `scanSpec`;
* `conflict_definite` — every witness of a DEFINITE conflict is the byte at its offset and backs
  its direction.
-/

namespace AIRLean.HazardConflict
open Lean AIRLean.HazardRules

/-! ## The scan by mask classes -/

theorem table_size : table.size = 729 := Array.size_ofFn

theorem table_get {ar aw ax br bw bx : Nat} (h1 : ar < 3) (h2 : aw < 3) (h3 : ax < 3) (h4 : br < 3)
    (h5 : bw < 3) (h6 : bx < 3) (h : code ar aw ax br bw bx < table.size) :
    table[code ar aw ax br bw bx] = clsOf ar aw ax br bw bx := by
  simp only [table, Array.getElem_ofFn]; congr 1 <;> unfold code <;> omega

theorem seenV_fst (v : View) (d : Dir) (i : Nat) : (seenV v d i).1 = (byteV v i).seen d true := by
  cases d <;> rfl

theorem seenV_snd (v : View) (d : Dir) (i : Nat) : (seenV v d i).2 = (byteV v i).seen d false := by
  cases d <;> rfl

theorem stepC_eq (v : View) (s : Scan) (i : Nat)
    (ht : ((gb v.ar i == 0 && gb v.aw i == 0 && gb v.ax i == 0) ||
      (gb v.br i == 0 && gb v.bw i == 0 && gb v.bx i == 0)) = false) :
    stepC v (clsOf (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) s i =
      step v s i := by
  have hk : (gb v.aw i != 2 && gb v.bw i != 2 && (!(gb v.aw i != 0) || (v.fa && gbs v.fad v.fas i == 1)) &&
      (!(gb v.bw i != 0) || (v.fb && gbs v.fbd v.fbs i == 1)) && (!(gb v.aw i != 0 && gb v.bw i == 0) ||
        gbs v.aid v.aiv i == 1) && (!(gb v.bw i != 0 && gb v.aw i == 0) || gbs v.bid v.biv i == 1)) =
      (byteV v i).known := by
    simp only [Byte.known, byteV, bne, Bool.not_not]
  have hd : ((byteV v i).writes && (seenV v (byteV v i).dir i).1 != (seenV v (byteV v i).dir i).2) =
      differs (byteV v i) := by rw [seenV_fst, seenV_snd]; rfl
  have hh : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).hit = (byteV v i).hit := rfl
  have hb : kindBits (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) = kindBits (byteV v i) := rfl
  have ha : anyc (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) = anyc (byteV v i) := rfl
  have hr : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).dir = (byteV v i).dir := rfl
  have hw : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).writes = (byteV v i).writes := rfl
  simp only [stepC, step, clsOf, ht, Bool.not_false, closeAt, hh, hb, ha, hr, hw, hk, hd,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem stepT_eq (v : View) (s : Scan) (i : Nat) : stepT v s i = step v s i := by
  unfold stepT; dsimp only; split
  · simp only [step, ‹_›, ↓reduceIte, closeAt]
  · rename_i h0; split
    · rename_i hlt; split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hlt
        rw [table_get h1 h2 h3 h4 h5 h6 hc]
        exact stepC_eq v s i (by simpa using h0)
      · rfl
    · rfl

theorem scan_eq (a b : Side) (n : Nat) : scan a b n = scanSpec a b n := by
  simp only [scan, scanSpec, stepT_eq]

theorem disjointV_tier (a b : Side) (s : Scan) : (disjointV a b s).tier ≠ .definite := by
  unfold disjointV; grind

theorem witnesses_backs (a b : Side) (s : Scan) :
    ∀ p ∈ witnesses a b s, (byteAt a b p.2).backs = some p.1 := fun p hp => by
  unfold witnesses at hp; simpa using (List.mem_filter.mp hp).2

theorem exactV_definite (a b : Side) (s : Scan) (hd : (exactV a b s).tier = .definite) :
    (exactV a b s).wit ≠ [] ∧ ∀ p ∈ (exactV a b s).wit, (byteAt a b p.2).backs = some p.1 := by
  unfold exactV at *; dsimp only at hd ⊢
  have hw : witnesses a b s ≠ [] := by
    intro h; simp only [h, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd; grind
  have hne : (!(witnesses a b s).isEmpty) = true := by simpa [List.isEmpty_iff] using hw
  simp only [hne, ↓reduceIte]
  exact ⟨hw, witnesses_backs a b s⟩

/-- **A DEFINITE candidate's witnesses.** Every witness of a DEFINITE conflict is the byte the
two access sets show at its offset, and it backs its direction; there is at least one. -/
theorem conflict_definite {a? b? : Option Side} {k : Bool} {v : Verdict}
    (h : conflict a? b? k = .inr v) (hd : v.tier = .definite) :
    v.wit ≠ [] ∧ ∃ a b, known? a? = some a ∧ known? b? = some b ∧
      ∀ p ∈ v.wit, (byteAt a b p.2).backs = some p.1 := by
  unfold conflict at h; split at h
  · rename_i a b ha hb; simp only [] at h
    have hdis := disjointV_tier a b
    have heq : ∃ s, v = exactV a b s := by grind
    obtain ⟨s, rfl⟩ := heq; have hex := exactV_definite a b s hd
    exact ⟨hex.1, a, b, ha, hb, hex.2⟩
  · cases h; simp [unknownV] at hd

end AIRLean.HazardConflict
