import AIRLean.Sem.RaceDet

/-!
# Affine run compression for race-detector word slots and execution traces (`AffineRun`)

In `Sem/RaceDet.lean`, each 4-byte word stores up to `Cfg.maxRecs = 256` individual `RaceDet.Rec`
entries before saturating (`full := ent.size ≥ C.maxRecs`). In GPU compute kernels where 512 or
1024 threads of a threadgroup touch a word (or contiguous strided offsets) with identical metadata
and affine thread/offset progression, `AffineWordRun` compresses the entire sequence into a single
run-length-encoded record.

`CompressedWordSlot` (`Array AffineWordRun`) supports:
* O(1) amortized `pushRec` that extends the trailing run whenever the incoming `RaceDet.Rec`
  continues the affine progression, and starts a new singleton run otherwise.
* Exact lossless expansion (`CompressedWordSlot.expand_pushRec`).
* O(runs) conflict testing (`CompressedWordSlot.hasConflictWith`) that respects `RaceDet.atomicExempt`
  (exact byte offset, byte size, and threadgroup/device scope) and is proved biconditionally
  equivalent to scanning every expanded record (`CompressedWordSlot.hasConflictWith_iff`),
  eliminating `maxRecs = 256` saturation on uniform/strided threadgroups.

`AffineTraceRun` applies the same lossless affine `(thread, off)` run compression to `Group.Event`
traces (`expandTrace_pushEvent`, `expandTrace_compressTrace`).
-/

namespace AIRLean.Sem.AffineRun
open AIRLean.Sem AIRLean.Sem.RaceDet

/-! ## Helpers and exact conflict predicate matching `RaceDet.recStep` -/

/-- Boolean equality on `Dim3` with a simple lawful characterization. -/
def dim3Eq (a b : Dim3) : Bool :=
  a.x == b.x && a.y == b.y && a.z == b.z

theorem dim3Eq_iff (a b : Dim3) : dim3Eq a b = true ↔ a = b := by
  cases a; cases b
  simp [dim3Eq, and_assoc]

private theorem array_any_iff {α : Type} (as : Array α) (p : α → Bool) :
    as.any p = true ↔ ∃ i, ∃ (_ : i < as.size), p as[i] = true := by
  rw [Array.any_iff_exists]
  exact ⟨fun ⟨i, h, _, _, hp⟩ => ⟨i, h, hp⟩, fun ⟨i, h, hp⟩ => ⟨i, h, Nat.zero_le _, h, hp⟩⟩

/-- Whether a recorded word access `r` conflicts with incoming access `a` (from threadgroup
`curTg` touching byte mask `mask`), matching the guard conditions of `RaceDet.recStep`:
distinct thread, overlapping byte mask, at least one write, and not exempt under
`RaceDet.atomicExempt`. -/
def recConflicts (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) (r : RaceDet.Rec) : Bool :=
  !(r.tg == curTg && r.th == a.th) &&
  !(r.mask &&& mask == 0) &&
  (a.write || r.write) &&
  !(a.atomic && r.atomic &&
      RaceDet.atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == curTg))

/-! ## O(1) affine exclusion arithmetic -/

/-- The subset of run indices `i ∈ [0, count)` excluded by an affine equality `x0 + i * dx = target`. -/
private inductive Excl where
  | none
  | one (k : Nat)
  | all

/-- Classify which indices `i` satisfy `active ∧ x0 + i * dx = target`. -/
private def affineExcl (active : Bool) (x0 dx target : Nat) : Excl :=
  if !active then .none
  else if dx == 0 then
    if x0 == target then .all else .none
  else if x0 ≤ target && (target - x0) % dx == 0 then
    .one ((target - x0) / dx)
  else
    .none

private def Excl.hits : Excl → Nat → Bool
  | .none, _ => false
  | .one k, i => i == k
  | .all, _ => true

private theorem affineExcl_hits (active : Bool) (x0 dx target i : Nat) :
    (affineExcl active x0 dx target).hits i = (active && (x0 + i * dx == target)) := by
  cases active with
  | false => simp [affineExcl, Excl.hits]
  | true =>
    simp only [Bool.true_and]
    unfold affineExcl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hdx : dx = 0
    · subst hdx
      simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      by_cases h0 : x0 = target
      · subst h0; simp [Excl.hits]
      · simp [h0, Excl.hits]
    · have hdx0 : (dx == 0) = false := beq_false_of_ne hdx
      have hdxPos : 0 < dx := Nat.pos_of_ne_zero hdx
      simp only [hdx0, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : x0 ≤ target ∧ (target - x0) % dx = 0
      · obtain ⟨hle, hmod⟩ := hcond
        simp only [hle, decide_true, hmod, beq_self_eq_true, Bool.and_self, ↓reduceIte, Excl.hits]
        cases hEq : (x0 + i * dx == target) with
        | true =>
          have heq : x0 + i * dx = target := beq_iff_eq.mp hEq
          have hi : i = (target - x0) / dx := by
            have hsub : target - x0 = i * dx := by omega
            rw [hsub, Nat.mul_div_cancel i hdxPos]
          exact beq_iff_eq.mpr hi
        | false =>
          apply beq_false_of_ne
          intro hi
          have hdiv := Nat.div_add_mod (target - x0) dx
          rw [hmod, Nat.add_zero] at hdiv
          have hmul : i * dx = target - x0 := by
            rw [hi, Nat.mul_comm]
            exact hdiv
          have heq : x0 + i * dx = target := by omega
          have htrue : (x0 + i * dx == target) = true := beq_iff_eq.mpr heq
          rw [htrue] at hEq
          cases hEq
      · have hcondF : (decide (x0 ≤ target) && ((target - x0) % dx == 0)) = false := by
          cases h1 : decide (x0 ≤ target) <;> cases h2 : ((target - x0) % dx == 0) <;> simp_all
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte, Excl.hits]
        symm
        apply beq_false_of_ne
        intro heq
        apply hcond
        refine ⟨by omega, ?_⟩
        have hsub : target - x0 = i * dx := by omega
        rw [hsub, Nat.mul_mod_left]

/-- Decides in O(1) whether there exists an index `i < count` excluded by neither `e1` nor `e2`.
Since `.none` and `.one k` each exclude at most one index, if any index in `[0, count)` is
unexcluded then at least one of `{0, 1, 2}` is unexcluded. -/
private def existsUnexcluded (count : Nat) (e1 e2 : Excl) : Bool :=
  match e1, e2 with
  | .all, _ | _, .all => false
  | _, _ =>
    let ok (i : Nat) : Bool := decide (i < count) && !e1.hits i && !e2.hits i
    ok 0 || ok 1 || ok 2

private theorem existsUnexcluded_iff (count : Nat) (e1 e2 : Excl) :
    existsUnexcluded count e1 e2 = true ↔
      ∃ i, i < count ∧ e1.hits i = false ∧ e2.hits i = false := by
  cases e1 with
  | all => simp [existsUnexcluded, Excl.hits]
  | none =>
    cases e2 with
    | all => simp [existsUnexcluded, Excl.hits]
    | none =>
      simp only [existsUnexcluded, Excl.hits, Bool.not_false, Bool.and_true, Bool.or_eq_true,
        decide_eq_true_eq, and_true]
      constructor
      · intro h
        rcases h with (h0 | h1) | h2
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · rintro ⟨i, hi⟩
        exact Or.inl (Or.inl (by omega))
    | one k2 =>
      simp only [existsUnexcluded, Excl.hits, Bool.not_false, Bool.and_true, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, true_and]
      constructor
      · intro h
        rcases h with (⟨h0, hn0⟩ | ⟨h1, hn1⟩) | ⟨h2, hn2⟩
        · exact ⟨0, h0, hn0⟩
        · exact ⟨1, h1, hn1⟩
        · exact ⟨2, h2, hn2⟩
      · rintro ⟨i, hi, hne⟩
        by_cases h0 : 0 < count ∧ 0 ≠ k2
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : 1 < count ∧ 1 ≠ k2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨by omega, by omega⟩
  | one k1 =>
    cases e2 with
    | all => simp [existsUnexcluded, Excl.hits]
    | none =>
      simp only [existsUnexcluded, Excl.hits, Bool.not_false, Bool.and_true, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, and_true]
      constructor
      · intro h
        rcases h with (⟨h0, hn0⟩ | ⟨h1, hn1⟩) | ⟨h2, hn2⟩
        · exact ⟨0, h0, hn0⟩
        · exact ⟨1, h1, hn1⟩
        · exact ⟨2, h2, hn2⟩
      · rintro ⟨i, hi, hne⟩
        by_cases h0 : 0 < count ∧ 0 ≠ k1
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : 1 < count ∧ 1 ≠ k1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨by omega, by omega⟩
    | one k2 =>
      simp only [existsUnexcluded, Excl.hits, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
      constructor
      · intro h
        rcases h with (⟨⟨h0, h0a⟩, h0b⟩ | ⟨⟨h1, h1a⟩, h1b⟩) | ⟨⟨h2, h2a⟩, h2b⟩
        · exact ⟨0, h0, h0a, h0b⟩
        · exact ⟨1, h1, h1a, h1b⟩
        · exact ⟨2, h2, h2a, h2b⟩
      · rintro ⟨i, hi, hne1, hne2⟩
        by_cases h0 : (0 < count ∧ 0 ≠ k1) ∧ 0 ≠ k2
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : (1 < count ∧ 1 ≠ k1) ∧ 1 ≠ k2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩

/-! ## Affine word runs (`AffineWordRun`) -/

/-- A compressed run of `count` consecutive strided `RaceDet.Rec` records sharing identical
metadata (`tg`, `epoch`, `mask`, `write`, `atomic`, `line`, `taint`, `phase`, `snap`, `mep`,
`clk`, `size`, `scope`, `tgDim`) with affine progressions:
* `th(i) = th0 + i * dTh`,
* `off(i) = off0 + i * dOff`,
* `wit(i) = (tgDim, ⟨lid0.x + i * dLid.x, lid0.y + i * dLid.y, lid0.z + i * dLid.z⟩)`. -/
structure AffineWordRun where
  tg : Nat
  th0 : Nat
  dTh : Nat
  tgDim : Dim3
  lid0 : Dim3
  dLid : Dim3
  epoch : Nat
  mask : UInt8
  write : Bool
  atomic : Bool
  line : Nat
  taint : Bool
  phase : Nat
  snap : UInt32
  mep : Nat := 0
  clk : Nat := 0
  off0 : Nat := 0
  dOff : Nat := 0
  size : Nat := 4
  scope : Nat := 2
  count : Nat := 1
  deriving Inhabited

namespace AffineWordRun

/-- Wrap a single `RaceDet.Rec` as a 1-element affine run. -/
def singleton (rec : RaceDet.Rec) : AffineWordRun :=
  { tg := rec.tg
    th0 := rec.th
    dTh := 0
    tgDim := rec.wit.1
    lid0 := rec.wit.2
    dLid := ⟨0, 0, 0⟩
    epoch := rec.epoch
    mask := rec.mask
    write := rec.write
    atomic := rec.atomic
    line := rec.line
    taint := rec.taint
    phase := rec.phase
    snap := rec.snap
    mep := rec.mep
    clk := rec.clk
    off0 := rec.off
    dOff := 0
    size := rec.size
    scope := rec.scope
    count := 1 }

/-- Reconstruct witness coordinates at index `i` of the run. -/
def witAt (r : AffineWordRun) (i : Nat) : RaceDet.Wit :=
  (r.tgDim, ⟨r.lid0.x + i * r.dLid.x, r.lid0.y + i * r.dLid.y, r.lid0.z + i * r.dLid.z⟩)

/-- Reconstruct the `i`-th `RaceDet.Rec` of the affine run. -/
def «at» (r : AffineWordRun) (i : Nat) : RaceDet.Rec :=
  { tg := r.tg
    th := r.th0 + i * r.dTh
    wit := r.witAt i
    epoch := r.epoch
    mask := r.mask
    write := r.write
    atomic := r.atomic
    line := r.line
    taint := r.taint
    phase := r.phase
    snap := r.snap
    mep := r.mep
    clk := r.clk
    off := r.off0 + i * r.dOff
    size := r.size
    scope := r.scope }

/-- Expand the run into an explicit array of `r.count` `RaceDet.Rec` records. -/
def expand (r : AffineWordRun) : Array RaceDet.Rec :=
  Array.ofFn (n := r.count) fun i => r.at i.1

/-- **Run expansion size.** Expanding an `AffineWordRun` produces exactly `r.count` records. -/
theorem expand_size (r : AffineWordRun) : r.expand.size = r.count :=
  Array.size_ofFn

theorem expand_getElem (r : AffineWordRun) (i : Nat) (hi : i < r.expand.size) :
    r.expand[i] = r.at i := by
  simp [expand]

theorem expand_singleton (rec : RaceDet.Rec) :
    (singleton rec).expand = #[rec] := by
  apply Array.ext
  · simp [expand, singleton]
  · intro i hi1 hi2
    have hi0 : i = 0 := by simp [expand, singleton] at hi1; omega
    subst hi0
    cases rec with
    | mk tg th wit epoch mask write atomic line taint phase snap mep clk off size scope =>
      cases wit with
      | mk tgDim lid =>
        cases lid with
        | mk lx ly lz =>
          simp [expand, singleton, AffineWordRun.at, witAt]

/-- Whether all non-strided metadata fields of `r` match `rec`. -/
def sameInvariants (r : AffineWordRun) (rec : RaceDet.Rec) : Bool :=
  r.tg == rec.tg &&
  dim3Eq r.tgDim rec.wit.1 &&
  r.epoch == rec.epoch &&
  r.mask == rec.mask &&
  r.write == rec.write &&
  r.atomic == rec.atomic &&
  r.line == rec.line &&
  r.taint == rec.taint &&
  r.phase == rec.phase &&
  r.snap == rec.snap &&
  r.mep == rec.mep &&
  r.clk == rec.clk &&
  r.size == rec.size &&
  r.scope == rec.scope

/-- O(1) test of whether `rec` extends the affine run `r`.
When `r.count = 1`, any non-decreasing `(th, off, lid)` with matching metadata establishes the
stride; when `r.count ≥ 2`, `rec` must match the established stride at index `r.count`. -/
def canExtend (r : AffineWordRun) (rec : RaceDet.Rec) : Bool :=
  if r.count == 0 then false
  else if !r.sameInvariants rec then false
  else if r.count == 1 then
    decide (r.th0 ≤ rec.th) &&
    decide (r.off0 ≤ rec.off) &&
    decide (r.lid0.x ≤ rec.wit.2.x) &&
    decide (r.lid0.y ≤ rec.wit.2.y) &&
    decide (r.lid0.z ≤ rec.wit.2.z)
  else
    rec.th == r.th0 + r.count * r.dTh &&
    rec.off == r.off0 + r.count * r.dOff &&
    rec.wit.2.x == r.lid0.x + r.count * r.dLid.x &&
    rec.wit.2.y == r.lid0.y + r.count * r.dLid.y &&
    rec.wit.2.z == r.lid0.z + r.count * r.dLid.z

/-- Extend `r` with `rec` (caller checks `r.canExtend rec`). -/
def extend (r : AffineWordRun) (rec : RaceDet.Rec) : AffineWordRun :=
  if r.count == 1 then
    { r with
      dTh := rec.th - r.th0
      dOff := rec.off - r.off0
      dLid := ⟨rec.wit.2.x - r.lid0.x, rec.wit.2.y - r.lid0.y, rec.wit.2.z - r.lid0.z⟩
      count := 2 }
  else
    { r with count := r.count + 1 }

theorem extend_count (r : AffineWordRun) (rec : RaceDet.Rec) :
    (r.extend rec).count = r.count + 1 := by
  unfold extend
  split
  · rename_i h1
    have hc : r.count = 1 := beq_iff_eq.mp h1
    dsimp only
    omega
  · rfl

theorem expand_extend {r : AffineWordRun} {rec : RaceDet.Rec} (h : r.canExtend rec = true) :
    (r.extend rec).expand = r.expand.push rec := by
  have hne0 : r.count ≠ 0 := by
    intro h0; simp [canExtend, h0] at h
  have hinv0 : r.sameInvariants rec = true := by
    cases h1 : r.sameInvariants rec with
    | true => rfl
    | false => simp [canExtend, hne0, h1] at h
  have hinv := hinv0
  simp only [sameInvariants, Bool.and_eq_true, beq_iff_eq, dim3Eq_iff] at hinv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htg, htgDim⟩, hep⟩, hmask⟩, hwr⟩, hat⟩, hln⟩, hta⟩, hph⟩, hsn⟩, hmep⟩, hclk⟩, hsz⟩, hsc⟩ := hinv
  apply Array.ext
  · simp [expand_size, extend_count]
  · intro i hi1 hi2
    rw [expand_getElem]
    rw [Array.getElem_push]
    by_cases hlt : i < r.expand.size
    · simp only [hlt, ↓reduceDIte]
      rw [expand_getElem]
      have hilt : i < r.count := by simpa [expand_size] using hlt
      unfold extend
      by_cases hc1 : r.count = 1
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [hc1, AffineWordRun.at, witAt]
      · have hc1f : (r.count == 1) = false := beq_false_of_ne hc1
        simp [hc1f, AffineWordRun.at, witAt]
    · simp only [hlt, ↓reduceDIte]
      have hieq : i = r.count := by
        rw [expand_size, extend_count] at hi1
        rw [expand_size] at hlt
        omega
      subst hieq
      cases rec with
      | mk rtg rth rwit rep rmask rwr rat rln rta rph rsn rmep rclk roff rsz rsc =>
        cases rwit with
        | mk rtgDim rlid =>
          cases rlid with
          | mk rlx rly rlz =>
            dsimp only at htg htgDim hep hmask hwr hat hln hta hph hsn hmep hclk hsz hsc
            subst htg htgDim hep hmask hwr hat hln hta hph hsn hmep hclk hsz hsc
            unfold extend
            by_cases hc1 : r.count = 1
            · simp only [canExtend, hc1, beq_self_eq_true, ↓reduceIte,
                show (1 == 0) = false from rfl, Bool.false_eq_true,
                hinv0, Bool.not_true, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨⟨hth, hoff⟩, hlx⟩, hly⟩, hlz⟩ := h
              simp only [hc1, beq_self_eq_true, ↓reduceIte, AffineWordRun.at, witAt, Nat.one_mul]
              congr 1
              · omega
              · congr 1; congr 1 <;> omega
              · omega
            · have hc0f : (r.count == 0) = false := beq_false_of_ne hne0
              have hc1f : (r.count == 1) = false := beq_false_of_ne hc1
              simp only [canExtend, hc0f, hc1f, Bool.false_eq_true, ↓reduceIte,
                hinv0, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨⟨hth, hoff⟩, hlx⟩, hly⟩, hlz⟩ := h
              simp only [hc1f, Bool.false_eq_true, ↓reduceIte, AffineWordRun.at, witAt]
              congr 1
              · omega
              · congr 1; congr 1 <;> omega
              · omega

/-- O(1) conflict check between an entire `AffineWordRun` and incoming access `(curTg, a, mask)`,
exact with respect to `recConflicts` (including `RaceDet.atomicExempt`). -/
def hasConflictWith (r : AffineWordRun) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) : Bool :=
  if r.mask &&& mask == 0 || !(a.write || r.write) then false
  else
    let sameTg := r.tg == curTg
    let scopeOk :=
      if sameTg then decide (1 ≤ a.scope) && decide (1 ≤ r.scope)
      else decide (2 ≤ a.scope) && decide (2 ≤ r.scope)
    let atomicActive := a.atomic && r.atomic && a.size == r.size && scopeOk
    let eTh := affineExcl sameTg r.th0 r.dTh a.th
    let eOff := affineExcl atomicActive r.off0 r.dOff a.off
    existsUnexcluded r.count eTh eOff

private theorem bool_rearrange (p1 p2 p3 p4 p5 p6 p7 p8 : Bool) :
    (!p1 && !p2 && p3 && !(p4 && p5 && (p6 && p7 && p8))) =
      (!p2 && p3 && !p1 && !((p4 && p5 && p7 && p8) && p6)) := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
    cases p5 <;> cases p6 <;> cases p7 <;> cases p8 <;> rfl

private theorem recConflicts_at (r : AffineWordRun) (curTg : Nat) (a : RaceDet.Access)
    (mask : UInt8) (i : Nat) :
    recConflicts curTg a mask (r.at i) =
      (!(r.mask &&& mask == 0) && (a.write || r.write) &&
        !(affineExcl (r.tg == curTg) r.th0 r.dTh a.th).hits i &&
        !(affineExcl (a.atomic && r.atomic && a.size == r.size &&
            (if r.tg == curTg then decide (1 ≤ a.scope) && decide (1 ≤ r.scope)
             else decide (2 ≤ a.scope) && decide (2 ≤ r.scope))) r.off0 r.dOff a.off).hits i) := by
  rw [affineExcl_hits, affineExcl_hits]
  simp only [recConflicts, AffineWordRun.at, RaceDet.atomicExempt]
  have hcomm : (a.off == r.off0 + i * r.dOff) = (r.off0 + i * r.dOff == a.off) := by
    by_cases h : a.off = r.off0 + i * r.dOff
    · simp [h]
    · have h' : r.off0 + i * r.dOff ≠ a.off := fun e => h e.symm
      rw [beq_false_of_ne h, beq_false_of_ne h']
  rw [hcomm]
  exact bool_rearrange _ _ _ _ _ _ _ _

/-- **Exact per-run conflict equivalence.** Checking `r.hasConflictWith` in O(1) agrees
biconditionally with scanning every expanded record of `r` with `recConflicts`. -/
theorem hasConflictWith_iff (r : AffineWordRun) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) :
    r.hasConflictWith curTg a mask = true ↔ r.expand.any (recConflicts curTg a mask) = true := by
  rw [array_any_iff]
  unfold hasConflictWith
  by_cases hbase : (r.mask &&& mask == 0 || !(a.write || r.write)) = true
  · simp only [hbase, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro i hi
    rw [expand_getElem, recConflicts_at]
    cases hm : (r.mask &&& mask == 0) <;> cases hw : (a.write || r.write) <;> simp_all
  · have hbaseF : (r.mask &&& mask == 0 || !(a.write || r.write)) = false := by
      cases h : (r.mask &&& mask == 0 || !(a.write || r.write)) <;> simp_all
    have hmF : (r.mask &&& mask == 0) = false := by
      cases hm : (r.mask &&& mask == 0) <;> simp_all
    have hwT : (a.write || r.write) = true := by
      cases hw : (a.write || r.write) <;> simp_all
    simp only [hbaseF, Bool.false_eq_true, ↓reduceIte]
    rw [existsUnexcluded_iff]
    constructor
    · rintro ⟨i, hi, he1, he2⟩
      refine ⟨i, by simpa [expand_size] using hi, ?_⟩
      rw [expand_getElem, recConflicts_at]
      simp only [hmF, hwT, he1, he2, Bool.not_false, Bool.and_self]
    · rintro ⟨i, hi, hconf⟩
      rw [expand_getElem, recConflicts_at] at hconf
      simp only [hmF, Bool.not_false, hwT, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hconf
      exact ⟨i, by simpa [expand_size] using hi, hconf.1, hconf.2⟩

end AffineWordRun

/-! ## Compressed word slots (`CompressedWordSlot`) -/

/-- A per-word record table compressed as an array of affine runs. -/
abbrev CompressedWordSlot := Array AffineWordRun

namespace CompressedWordSlot

/-- Append `rec` to `slot`, extending the trailing affine run when possible. -/
def pushRec (slot : CompressedWordSlot) (rec : RaceDet.Rec) : CompressedWordSlot :=
  if h : 0 < slot.size then
    let last := slot[slot.size - 1]
    if last.canExtend rec then
      slot.pop.push (last.extend rec)
    else
      slot.push (AffineWordRun.singleton rec)
  else
    slot.push (AffineWordRun.singleton rec)

/-- Expand every run in `slot` into a flat array of `RaceDet.Rec` records. -/
def expandSlot (slot : CompressedWordSlot) : Array RaceDet.Rec :=
  slot.foldl (fun acc r => acc ++ r.expand) #[]

/-- Total logical record count represented by `slot`. -/
def totalRecords (slot : CompressedWordSlot) : Nat :=
  slot.foldl (fun acc r => acc + r.count) 0

/-- O(runs) conflict test over the entire compressed word slot. -/
def hasConflictWith (slot : CompressedWordSlot) (curTg : Nat) (a : RaceDet.Access)
    (mask : UInt8) : Bool :=
  slot.any (·.hasConflictWith curTg a mask)

private theorem array_pop_push_back {α : Type} (xs : Array α) (h : 0 < xs.size) :
    xs.pop.push xs[xs.size - 1] = xs := by
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    rw [Array.getElem_push]
    by_cases hlt : i < xs.pop.size
    · simp only [hlt, ↓reduceDIte, Array.getElem_pop]
    · simp only [hlt, ↓reduceDIte]
      have hieq : i = xs.size - 1 := by simp at hlt; omega
      simp [hieq]

theorem expandSlot_push (slot : CompressedWordSlot) (r : AffineWordRun) :
    expandSlot (slot.push r) = slot.expandSlot ++ r.expand := by
  simp [expandSlot]

theorem expandSlot_size (slot : CompressedWordSlot) :
    slot.expandSlot.size = slot.totalRecords := by
  have hgen : ∀ (l : List AffineWordRun) (acc : Array RaceDet.Rec) (n : Nat),
      acc.size = n →
      (l.foldl (fun a r => a ++ r.expand) acc).size = l.foldl (fun s r => s + r.count) n := by
    intro l
    induction l with
    | nil => intro acc n hn; simpa using hn
    | cons r rs ih =>
      intro acc n hn
      simp only [List.foldl_cons]
      exact ih _ _ (by simp [hn, AffineWordRun.expand_size])
  have h0 := hgen slot.toList #[] 0 rfl
  rwa [Array.foldl_toList, Array.foldl_toList] at h0

/-- **Lossless affine slot compression.** Pushing any `RaceDet.Rec` into a `CompressedWordSlot`
and expanding yields the exact same array as expanding first and pushing `rec`. -/
theorem expand_pushRec (slot : CompressedWordSlot) (rec : RaceDet.Rec) :
    (pushRec slot rec).expandSlot = slot.expandSlot.push rec := by
  unfold pushRec
  split
  · rename_i hpos
    dsimp only
    split
    · rename_i hext
      rw [expandSlot_push, AffineWordRun.expand_extend hext]
      have hback := array_pop_push_back slot hpos
      have h1 : expandSlot (slot.pop.push slot[slot.size - 1]) =
          expandSlot slot.pop ++ slot[slot.size - 1].expand := expandSlot_push _ _
      rw [hback] at h1
      rw [h1, Array.append_push]
    · rw [expandSlot_push, AffineWordRun.expand_singleton]
      exact Array.append_singleton
  · rw [expandSlot_push, AffineWordRun.expand_singleton]
    exact Array.append_singleton

private theorem expandSlot_any_iff (slot : CompressedWordSlot) (p : RaceDet.Rec → Bool) :
    slot.expandSlot.any p = true ↔ slot.any (fun r => r.expand.any p) = true := by
  have hlist : ∀ (l : List AffineWordRun) (acc : Array RaceDet.Rec),
      (l.foldl (fun a r => a ++ r.expand) acc).any p = true ↔
        acc.any p = true ∨ l.any (fun r => r.expand.any p) = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true]
      rw [ih (acc ++ r.expand), Array.any_append, Bool.or_eq_true]
      exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3),
             fun h => by rcases h with h1 | (h2 | h3); exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3⟩
  have h0 := hlist slot.toList #[]
  have hemp : (#[] : Array RaceDet.Rec).any p = false := by simp
  rw [hemp] at h0
  simp only [Bool.false_eq_true, false_or] at h0
  rw [Array.foldl_toList, Array.any_toList] at h0
  exact h0

/-- **Exact O(runs) conflict equivalence.** Testing `slot.hasConflictWith` over compressed runs
agrees biconditionally with testing every expanded record via `recConflicts`, even when
512+ threads compress into a single run. -/
theorem hasConflictWith_iff (slot : CompressedWordSlot) (curTg : Nat) (a : RaceDet.Access)
    (mask : UInt8) :
    slot.hasConflictWith curTg a mask = true ↔
      slot.expandSlot.any (recConflicts curTg a mask) = true := by
  rw [expandSlot_any_iff, hasConflictWith, array_any_iff, array_any_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (AffineWordRun.hasConflictWith_iff slot[i] curTg a mask).mp h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (AffineWordRun.hasConflictWith_iff slot[i] curTg a mask).mpr h⟩

end CompressedWordSlot

export CompressedWordSlot (pushRec expandSlot)

/-! ## Affine trace runs (`AffineTraceRun`) -/

/-- A compressed run of `count` consecutive `Group.Event` trace entries sharing `tg`, `kind`,
`(space, alloc)`, `read`, `wrote`, and `line`, with affine `(thread, off)` strides. -/
structure AffineTraceRun where
  tg : Nat := 0
  thread0 : Option Nat := none
  dThread : Nat := 0
  kind : Group.EvKind := .load
  space : Nat := 0
  alloc : Nat := 0
  off0 : Nat := 0
  dOff : Nat := 0
  read : ByteArray := .empty
  wrote : ByteArray := .empty
  line : Nat := 0
  flags : Nat := 3
  count : Nat := 1
  deriving Inhabited

namespace AffineTraceRun

/-- Wrap a single `Group.Event` as a 1-element affine trace run. -/
def singleton (ev : Group.Event) : AffineTraceRun :=
  { tg := ev.tg
    thread0 := ev.thread
    dThread := 0
    kind := ev.kind
    space := ev.loc.space
    alloc := ev.loc.alloc
    off0 := ev.loc.off
    dOff := 0
    read := ev.read
    wrote := ev.wrote
    line := ev.line
    flags := ev.flags
    count := 1 }

/-- Reconstruct the `i`-th `Group.Event` of the affine trace run. -/
def «at» (r : AffineTraceRun) (i : Nat) : Group.Event :=
  { tg := r.tg
    thread := r.thread0.map (fun t0 => t0 + i * r.dThread)
    kind := r.kind
    loc := ⟨r.space, r.alloc, r.off0 + i * r.dOff⟩
    read := r.read
    wrote := r.wrote
    line := r.line
    flags := r.flags }

/-- Expand the trace run into `r.count` explicit `Group.Event` entries. -/
def expand (r : AffineTraceRun) : Array Group.Event :=
  Array.ofFn (n := r.count) fun i => r.at i.1

theorem expand_size (r : AffineTraceRun) : r.expand.size = r.count :=
  Array.size_ofFn

theorem expand_getElem (r : AffineTraceRun) (i : Nat) (hi : i < r.expand.size) :
    r.expand[i] = r.at i := by
  simp [expand]

theorem expand_singleton (ev : Group.Event) :
    (singleton ev).expand = #[ev] := by
  apply Array.ext
  · simp [expand, singleton]
  · intro i hi1 hi2
    have hi0 : i = 0 := by simp [expand, singleton] at hi1; omega
    subst hi0
    cases ev with
    | mk tg th kind loc rd wr ln fl =>
      cases th <;> cases loc <;> simp [expand, singleton, AffineTraceRun.at]

/-- Whether all non-strided fields of `r` match `ev`. -/
def sameInvariants (r : AffineTraceRun) (ev : Group.Event) : Bool :=
  r.tg == ev.tg &&
  r.kind == ev.kind &&
  r.space == ev.loc.space &&
  r.alloc == ev.loc.alloc &&
  r.read.data == ev.read.data &&
  r.wrote.data == ev.wrote.data &&
  r.line == ev.line &&
  r.flags == ev.flags

/-- O(1) test of whether `ev` extends the affine trace run `r`. -/
def canExtend (r : AffineTraceRun) (ev : Group.Event) : Bool :=
  if r.count == 0 then false
  else if !r.sameInvariants ev then false
  else if r.count == 1 then
    decide (r.off0 ≤ ev.loc.off) &&
    match r.thread0, ev.thread with
    | none, none => true
    | some t0, some t1 => decide (t0 ≤ t1)
    | _, _ => false
  else
    ev.loc.off == r.off0 + r.count * r.dOff &&
    match r.thread0, ev.thread with
    | none, none => true
    | some t0, some t1 => t1 == t0 + r.count * r.dThread
    | _, _ => false

/-- Extend `r` with `ev` (caller checks `r.canExtend ev`). -/
def extend (r : AffineTraceRun) (ev : Group.Event) : AffineTraceRun :=
  if r.count == 1 then
    let dTh := match r.thread0, ev.thread with
      | some t0, some t1 => t1 - t0
      | _, _ => 0
    { r with dThread := dTh, dOff := ev.loc.off - r.off0, count := 2 }
  else
    { r with count := r.count + 1 }

theorem extend_count (r : AffineTraceRun) (ev : Group.Event) :
    (r.extend ev).count = r.count + 1 := by
  unfold extend
  split
  · rename_i h1
    have hc : r.count = 1 := beq_iff_eq.mp h1
    dsimp only
    omega
  · rfl

theorem expand_extend {r : AffineTraceRun} {ev : Group.Event} (h : r.canExtend ev = true) :
    (r.extend ev).expand = r.expand.push ev := by
  have hne0 : r.count ≠ 0 := by
    intro h0; simp [canExtend, h0] at h
  have hinv0 : r.sameInvariants ev = true := by
    cases h1 : r.sameInvariants ev with
    | true => rfl
    | false => simp [canExtend, hne0, h1] at h
  have hinv := hinv0
  simp only [sameInvariants, Bool.and_eq_true, beq_iff_eq] at hinv
  obtain ⟨⟨⟨⟨⟨⟨⟨htg, hkind⟩, hsp⟩, hal⟩, hrd⟩, hwr⟩, hln⟩, hfl⟩ := hinv
  have hrd' : r.read = ev.read := by
    cases h1 : r.read; cases h2 : ev.read; rw [h1, h2] at hrd; exact congrArg ByteArray.mk hrd
  have hwr' : r.wrote = ev.wrote := by
    cases h1 : r.wrote; cases h2 : ev.wrote; rw [h1, h2] at hwr; exact congrArg ByteArray.mk hwr
  apply Array.ext
  · simp [expand_size, extend_count]
  · intro i hi1 hi2
    rw [expand_getElem, Array.getElem_push]
    by_cases hlt : i < r.expand.size
    · simp only [hlt, ↓reduceDIte, expand_getElem]
      have hilt : i < r.count := by simpa [expand_size] using hlt
      unfold extend
      by_cases hc1 : r.count = 1
      · have hi0 : i = 0 := by omega
        subst hi0
        cases hth : r.thread0 <;> simp [hc1, AffineTraceRun.at, hth]
      · have hc1f : (r.count == 1) = false := beq_false_of_ne hc1
        simp [hc1f, AffineTraceRun.at]
    · simp only [hlt, ↓reduceDIte]
      have hieq : i = r.count := by
        rw [expand_size, extend_count] at hi1
        rw [expand_size] at hlt
        omega
      subst hieq
      cases ev with
      | mk etg eth ekind eloc erd ewr eln efl =>
        cases eloc with
        | mk esp eal eoff =>
          dsimp only at htg hkind hsp hal hrd' hwr' hln hfl
          subst htg hkind hsp hal hrd' hwr' hln hfl
          unfold extend
          by_cases hc1 : r.count = 1
          · simp only [canExtend, hc1, beq_self_eq_true, ↓reduceIte,
              show (1 == 0) = false from rfl, Bool.false_eq_true,
              hinv0, Bool.not_true, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hoff, hth⟩ := h
            cases ht0 : r.thread0 with
            | none =>
              cases eth with
              | none =>
                simp only [hc1, beq_self_eq_true, ↓reduceIte, AffineTraceRun.at,
                  Option.map_none, Nat.one_mul]
                congr 1; congr 1; omega
              | some _ => simp [ht0] at hth
            | some t0 =>
              cases eth with
              | none => simp [ht0] at hth
              | some t1 =>
                simp only [ht0, decide_eq_true_eq] at hth
                simp only [hc1, beq_self_eq_true, ↓reduceIte, AffineTraceRun.at,
                  Option.map_some, Nat.one_mul]
                congr 1
                · congr 1; omega
                · congr 1; omega
          · have hc0f : (r.count == 0) = false := beq_false_of_ne hne0
            have hc1f : (r.count == 1) = false := beq_false_of_ne hc1
            simp only [canExtend, hc0f, hc1f, Bool.false_eq_true, ↓reduceIte,
              hinv0, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨hoff, hth⟩ := h
            cases ht0 : r.thread0 with
            | none =>
              cases eth with
              | none =>
                simp only [hc1f, Bool.false_eq_true, ↓reduceIte, AffineTraceRun.at,
                  Option.map_none]
                congr 1; congr 1; omega
              | some _ => simp [ht0] at hth
            | some t0 =>
              cases eth with
              | none => simp [ht0] at hth
              | some t1 =>
                simp only [ht0, beq_iff_eq] at hth
                simp only [hc1f, Bool.false_eq_true, ↓reduceIte, AffineTraceRun.at,
                  Option.map_some]
                congr 1
                · congr 1; omega
                · congr 1; omega

end AffineTraceRun

/-- A trace of `Group.Event` entries compressed as an array of affine runs. -/
abbrev CompressedTrace := Array AffineTraceRun

/-- Append `ev` to a compressed trace, extending the trailing run when possible. -/
def pushEvent (tr : CompressedTrace) (ev : Group.Event) : CompressedTrace :=
  if h : 0 < tr.size then
    let last := tr[tr.size - 1]
    if last.canExtend ev then
      tr.pop.push (last.extend ev)
    else
      tr.push (AffineTraceRun.singleton ev)
  else
    tr.push (AffineTraceRun.singleton ev)

/-- Compress an array of `Group.Event` trace entries into affine runs. -/
def compressTrace (evs : Array Group.Event) : CompressedTrace :=
  evs.foldl pushEvent #[]

/-- Expand a compressed trace back into an explicit array of `Group.Event` entries. -/
def expandTrace (tr : CompressedTrace) : Array Group.Event :=
  tr.foldl (fun acc r => acc ++ r.expand) #[]

theorem expandTrace_push (tr : CompressedTrace) (r : AffineTraceRun) :
    expandTrace (tr.push r) = expandTrace tr ++ r.expand := by
  simp [expandTrace]

/-- **Lossless affine trace compression (step).** -/
theorem expandTrace_pushEvent (tr : CompressedTrace) (ev : Group.Event) :
    expandTrace (pushEvent tr ev) = (expandTrace tr).push ev := by
  unfold pushEvent
  split
  · rename_i hpos
    dsimp only
    split
    · rename_i hext
      rw [expandTrace_push, AffineTraceRun.expand_extend hext]
      have hback : tr.pop.push tr[tr.size - 1] = tr := by
        apply Array.ext
        · simp; omega
        · intro i hi1 hi2
          rw [Array.getElem_push]
          by_cases hlt : i < tr.pop.size
          · simp only [hlt, ↓reduceDIte, Array.getElem_pop]
          · simp only [hlt, ↓reduceDIte]
            have hieq : i = tr.size - 1 := by simp at hlt; omega
            simp [hieq]
      have h1 : expandTrace (tr.pop.push tr[tr.size - 1]) =
          expandTrace tr.pop ++ tr[tr.size - 1].expand := expandTrace_push _ _
      rw [hback] at h1
      rw [h1, Array.append_push]
    · rw [expandTrace_push, AffineTraceRun.expand_singleton]
      exact Array.append_singleton
  · rw [expandTrace_push, AffineTraceRun.expand_singleton]
    exact Array.append_singleton

/-- **Lossless affine trace compression (full array).** -/
theorem expandTrace_compressTrace (evs : Array Group.Event) :
    expandTrace (compressTrace evs) = evs := by
  have hgen : ∀ (l : List Group.Event) (tr : CompressedTrace),
      expandTrace (l.foldl pushEvent tr) = expandTrace tr ++ l.toArray := by
    intro l
    induction l with
    | nil => intro tr; simp
    | cons ev rest ih =>
      intro tr
      simp only [List.foldl_cons]
      rw [ih (pushEvent tr ev), expandTrace_pushEvent]
      apply Array.ext
      · simp
      · intro i hi1 hi2
        by_cases hlt : i < (expandTrace tr).size
        · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hlt,
              Array.getElem_append_left hlt]
        · by_cases heq : i = (expandTrace tr).size
          · subst heq
            rw [Array.getElem_append_left (by simp), Array.getElem_push_eq,
                Array.getElem_append_right (Nat.le_refl _)]
            simp
          · have hgt : (expandTrace tr).size < i := by omega
            rw [Array.getElem_append_right (by simp; omega),
                Array.getElem_append_right (by omega)]
            have idx : i - (expandTrace tr).size = (i - ((expandTrace tr).size + 1)) + 1 := by omega
            simp [idx]
  have h0 := hgen evs.toList #[]
  rw [Array.foldl_toList] at h0
  simpa [compressTrace, expandTrace] using h0

end AIRLean.Sem.AffineRun
