import AIRLean.Hazard.HazardConflictDefs

/-!
# The conflict between two access sets (`hazardcheck` `conflict`)

`hazard_ref.decide` (formerly `access.decide`): the conflict on one MTLBuffer between an earlier operation `a`
and a later one `b`, from their access sets (the Lean finder's, `Finder.Hz`, or a blit's ranges):
the read, write and atomic masks (0 not accessed, 1 exact, 2 at an address or on a path that
depends on unknown data), whether each run covered every threadgroup, the final bytes each wrote
(state 1 exact) and the bytes each saw before it ran (valid 1). The native pipeline
(`AIRLean.Native.Pipeline` / `Cmd.HazardCheck`) provides the access files; every comparison is here.

* No finding: both bindings read-only in the AIR, the buffer not accessed, or disjoint bytes in
  complete access sets with no access that depends on unknown data.
* SUSPECT: an access set unknown, an overlap only through such accesses, disjoint bytes in sets
  that are not all known, same-value writes, or values not known exactly.
* A DEFINITE candidate: some byte (`HazardRules.Byte` at its offset, `byteAt`) is an exact
  conflict with a write whose values in the two orders are known and differ (`Byte.backs`); its
  first byte in each direction is the witness the `race` question decides the tier from
  (`raceTier`, which checks `backs` again). `conflict_definite`: every witness is the byte at
  its offset and backs its direction.
-/

namespace AIRLean.HazardConflict
open Lean AIRLean.HazardRules

theorem gb_getD (o : Option ByteArray) (i : Nat) : gb (o.getD .empty) i = at? o i := by
  cases o with
  | none =>
    unfold gb
    split
    · rename_i h; exact absurd h (Nat.not_lt_zero _)
    · rfl
  | some b => rfl

theorem gbs_getD (o : Option (ByteArray × ByteArray)) (i : Nat) :
    gbs ((o.map (·.1)).getD .empty) ((o.map (·.2)).getD .empty) i = pairS? o i := by
  cases o with
  | none =>
    unfold gbs pairS?
    split
    · rename_i h; exact absurd h (Nat.not_lt_zero _)
    · rfl
  | some p => rfl

theorem byteV_eq (a b : Side) (i : Nat) : byteV (view a b) i = byteAt a b i := by
  simp only [byteV, view, byteAt, gb_getD, gbs_getD]

/-! ## The scan by mask classes

`scanSpec` builds a `Byte` per byte; `scan` computes the same (`scan_eq`) from a table of the 729
combinations of the six access masks (`Cls`, `table`): what `step` reads from them is looked up
once per byte, and only the final values and the bytes before are read per byte. A mask byte
above 2 (not a state) takes `step` itself. -/

theorem table_size : table.size = 729 := Array.size_ofFn

theorem table_get {ar aw ax br bw bx : Nat} (h1 : ar < 3) (h2 : aw < 3) (h3 : ax < 3) (h4 : br < 3)
    (h5 : bw < 3) (h6 : bx < 3) (h : code ar aw ax br bw bx < table.size) :
    table[code ar aw ax br bw bx] = clsOf ar aw ax br bw bx := by
  simp only [table, Array.getElem_ofFn]
  congr 1 <;> unfold code <;> omega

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
      differs (byteV v i) := by
    rw [seenV_fst, seenV_snd]; rfl
  have hh : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).hit =
      (byteV v i).hit := rfl
  have hb : kindBits (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) =
      kindBits (byteV v i) := rfl
  have ha : anyc (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)) =
      anyc (byteV v i) := rfl
  have hr : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).dir =
      (byteV v i).dir := rfl
  have hw : (maskByte (gb v.ar i) (gb v.aw i) (gb v.ax i) (gb v.br i) (gb v.bw i) (gb v.bx i)).writes =
      (byteV v i).writes := rfl
  simp only [stepC, step, clsOf, ht, Bool.not_false, closeAt, hh, hb, ha, hr, hw, hk, hd]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem stepT_eq (v : View) (s : Scan) (i : Nat) : stepT v s i = step v s i := by
  unfold stepT
  dsimp only
  split
  · rename_i h
    simp only [step, h, ↓reduceIte, closeAt]
  · rename_i h0
    split
    · rename_i hlt
      split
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
  unfold disjointV; split
  · simp
  · split <;> simp

theorem witnesses_backs (a b : Side) (s : Scan) :
    ∀ p ∈ witnesses a b s, (byteAt a b p.2).backs = some p.1 := by
  intro p hp
  unfold witnesses at hp
  simpa using (List.mem_filter.mp hp).2

theorem exactV_definite (a b : Side) (s : Scan) (hd : (exactV a b s).tier = .definite) :
    (exactV a b s).wit ≠ [] ∧ ∀ p ∈ (exactV a b s).wit, (byteAt a b p.2).backs = some p.1 := by
  unfold exactV at *
  dsimp only at hd ⊢
  by_cases hw : witnesses a b s = []
  · exfalso
    simp only [hw, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
    split at hd <;> cases hd
  · have : (!(witnesses a b s).isEmpty) = true := by simpa [List.isEmpty_iff] using hw
    simp only [this, ↓reduceIte]
    exact ⟨hw, witnesses_backs a b s⟩

/-- **A DEFINITE candidate's witnesses.** Every witness of a DEFINITE conflict is the byte the
two access sets show at its offset, and it backs its direction (an exact conflict with a write
whose values in the two orders are known and differ); there is at least one. -/
theorem conflict_definite {a? b? : Option Side} {k : Bool} {v : Verdict}
    (h : conflict a? b? k = .inr v) (hd : v.tier = .definite) :
    v.wit ≠ [] ∧ ∃ a b, known? a? = some a ∧ known? b? = some b ∧
      ∀ p ∈ v.wit, (byteAt a b p.2).backs = some p.1 := by
  unfold conflict at h
  split at h
  · rename_i a b ha hb
    simp only [] at h
    split at h
    · cases h; cases hd
    split at h
    · cases h; cases hd
    split at h
    · cases h; exact absurd hd (disjointV_tier a b _)
    split at h
    · cases h
    · cases h
      exact ⟨(exactV_definite a b _ hd).1, a, b, ha, hb, (exactV_definite a b _ hd).2⟩
  · cases h; simp [unknownV] at hd

end AIRLean.HazardConflict
