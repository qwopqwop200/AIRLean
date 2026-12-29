import AIRLean.Sem.RaceDet

/-!
# Affine run compression for race-detector word slots and execution traces (`AffineRun`)

Compresses strided `RaceDet.Rec` sequences into `AffineWordRun` / `CompressedWordSlot` with exact
O(runs) conflict checking (`hasConflictWith_iff`), and `Group.Event` traces into `AffineTraceRun`
/ `CompressedTrace` with lossless roundtrip (`expandTrace_compressTrace`).
-/

namespace AIRLean.Sem.AffineRun
open AIRLean.Sem AIRLean.Sem.RaceDet

def dim3Eq (a b : Dim3) : Bool := a.x == b.x && a.y == b.y && a.z == b.z

theorem dim3Eq_iff (a b : Dim3) : dim3Eq a b = true ↔ a = b := by
  cases a; cases b; simp [dim3Eq, and_assoc]

private theorem array_any_iff {α : Type} (as : Array α) (p : α → Bool) :
    as.any p = true ↔ ∃ i, ∃ (_ : i < as.size), p as[i] = true :=
  ⟨fun h => let ⟨i, hi, _, _, hp⟩ := (Array.any_iff_exists ..).1 h; ⟨i, hi, hp⟩,
   fun ⟨i, hi, hp⟩ => (Array.any_iff_exists ..).2 ⟨i, hi, Nat.zero_le _, hi, hp⟩⟩

def recConflicts (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) (r : RaceDet.Rec) : Bool :=
  !(r.tg == curTg && r.th == a.th) && !(r.mask &&& mask == 0) && (a.write || r.write) &&
  !(a.atomic && r.atomic && RaceDet.atomicExempt a.scope a.off a.size r.scope r.off r.size (r.tg == curTg))

/-! ## O(1) affine exclusion arithmetic -/

private inductive Excl where | none | one (k : Nat) | all

private def affineExcl (active : Bool) (x0 dx target : Nat) : Excl :=
  if !active then .none
  else if dx == 0 then if x0 == target then .all else .none
  else if x0 ≤ target && (target - x0) % dx == 0 then .one ((target - x0) / dx)
  else .none

private def Excl.hits : Excl → Nat → Bool
  | .none, _ => false | .one k, i => i == k | .all, _ => true

private theorem affineExcl_hits (active : Bool) (x0 dx target i : Nat) :
    (affineExcl active x0 dx target).hits i = (active && (x0 + i * dx == target)) := by
  cases active
  · simp [affineExcl, Excl.hits]
  · simp only [Bool.true_and, affineExcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hdx : dx = 0
    · subst hdx; simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      by_cases h0 : x0 = target <;> simp [h0, Excl.hits]
    · simp only [beq_false_of_ne hdx, Bool.false_eq_true, ↓reduceIte]
      have hdxPos : 0 < dx := Nat.pos_of_ne_zero hdx
      split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        simp only [Excl.hits]; apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]
        constructor
        · intro hi; subst hi; have := Nat.div_add_mod (target - x0) dx; rw [hcond.2, Nat.add_zero, Nat.mul_comm] at this; omega
        · intro heq; rw [show target - x0 = i * dx by omega, Nat.mul_div_cancel i hdxPos]
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at hcond
        simp only [Excl.hits]; symm; exact beq_false_of_ne fun heq =>
          hcond (by omega) (by rw [show target - x0 = i * dx by omega, Nat.mul_mod_left])

private def existsUnexcluded (count : Nat) (e1 e2 : Excl) : Bool :=
  match e1, e2 with
  | .all, _ | _, .all => false
  | _, _ =>
    let ok (i : Nat) : Bool := decide (i < count) && !e1.hits i && !e2.hits i
    ok 0 || ok 1 || ok 2

private theorem exists_unexcl_pigeonhole {n k1 k2 : Nat} (h : ∃ i < n, i ≠ k1 ∧ i ≠ k2) :
    ∃ i, (i = 0 ∨ i = 1 ∨ i = 2) ∧ i < n ∧ i ≠ k1 ∧ i ≠ k2 := by
  obtain ⟨i, hi, h1, h2⟩ := h
  by_cases c0 : 0 < n ∧ 0 ≠ k1 ∧ 0 ≠ k2; · exact ⟨0, .inl rfl, c0⟩
  by_cases c1 : 1 < n ∧ 1 ≠ k1 ∧ 1 ≠ k2; · exact ⟨1, .inr (.inl rfl), c1⟩
  exact ⟨2, .inr (.inr rfl), by omega, by omega, by omega⟩

private theorem existsUnexcluded_iff (count : Nat) (e1 e2 : Excl) :
    existsUnexcluded count e1 e2 = true ↔ ∃ i, i < count ∧ e1.hits i = false ∧ e2.hits i = false := by
  have h1 : ∀ k, ((0 < count ∧ 0 ≠ k) ∨ (1 < count ∧ 1 ≠ k) ∨ (2 < count ∧ 2 ≠ k)) ↔
      ∃ i, i < count ∧ i ≠ k := fun k =>
    ⟨by rintro (h | h | h); exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩,
     fun ⟨i, hi, hk⟩ => by obtain ⟨j, hj, hjn, hjk, _⟩ := exists_unexcl_pigeonhole (k1 := k) (k2 := count) ⟨i, hi, hk, by omega⟩; grind⟩
  have h2 : ∀ k1 k2, (((0 < count ∧ 0 ≠ k1) ∧ 0 ≠ k2) ∨ ((1 < count ∧ 1 ≠ k1) ∧ 1 ≠ k2) ∨ ((2 < count ∧ 2 ≠ k1) ∧ 2 ≠ k2)) ↔
      ∃ i, i < count ∧ i ≠ k1 ∧ i ≠ k2 := fun k1 k2 =>
    ⟨by rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩); exact ⟨0, a, b, c⟩; exact ⟨1, a, b, c⟩; exact ⟨2, a, b, c⟩,
     fun h => by obtain ⟨j, hj, hjn, hk1, hk2⟩ := exists_unexcl_pigeonhole h; grind⟩
  cases e1 <;> cases e2 <;> try simp [existsUnexcluded, Excl.hits]
  · exact ⟨by rintro ((h | h) | h); exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩, fun ⟨i, hi⟩ => .inl (.inl (by omega))⟩
  · simpa [existsUnexcluded, Excl.hits, Bool.or_eq_true, Bool.and_eq_true, or_assoc, ne_eq] using h1 _
  · simpa [existsUnexcluded, Excl.hits, Bool.or_eq_true, Bool.and_eq_true, or_assoc, ne_eq] using h1 _
  · simpa [existsUnexcluded, Excl.hits, Bool.or_eq_true, Bool.and_eq_true, or_assoc, ne_eq] using h2 _ _

/-! ## Affine word runs (`AffineWordRun`) -/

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
  isIb : Bool := false
  count : Nat := 1
  deriving Inhabited

namespace AffineWordRun

def singleton (rec : RaceDet.Rec) : AffineWordRun :=
  { tg := rec.tg, th0 := rec.th, dTh := 0, tgDim := rec.wit.1, lid0 := rec.wit.2, dLid := ⟨0, 0, 0⟩,
    epoch := rec.epoch, mask := rec.mask, write := rec.write, atomic := rec.atomic, line := rec.line,
    taint := rec.taint, phase := rec.phase, snap := rec.snap, mep := rec.mep, clk := rec.clk,
    off0 := rec.off, dOff := 0, size := rec.size, scope := rec.scope, isIb := rec.isIb, count := 1 }

def witAt (r : AffineWordRun) (i : Nat) : RaceDet.Wit :=
  (r.tgDim, ⟨r.lid0.x + i * r.dLid.x, r.lid0.y + i * r.dLid.y, r.lid0.z + i * r.dLid.z⟩)

def «at» (r : AffineWordRun) (i : Nat) : RaceDet.Rec :=
  { tg := r.tg, th := r.th0 + i * r.dTh, wit := r.witAt i, epoch := r.epoch, mask := r.mask,
    write := r.write, atomic := r.atomic, line := r.line, taint := r.taint, phase := r.phase,
    snap := r.snap, mep := r.mep, clk := r.clk, off := r.off0 + i * r.dOff, size := r.size, scope := r.scope, isIb := r.isIb }

def expand (r : AffineWordRun) : Array RaceDet.Rec := Array.ofFn (n := r.count) fun i => r.at i.1

theorem expand_size (r : AffineWordRun) : r.expand.size = r.count := Array.size_ofFn

theorem expand_getElem (r : AffineWordRun) (i : Nat) (hi : i < r.expand.size) :
    r.expand[i] = r.at i := by simp [expand]

theorem expand_singleton (rec : RaceDet.Rec) : (singleton rec).expand = #[rec] := by
  apply Array.ext (by simp [expand, singleton])
  intro i hi1 _; obtain rfl : i = 0 := by simp [expand, singleton] at hi1; omega
  rcases rec with ⟨_, _, ⟨_, ⟨_, _, _⟩⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp [expand, singleton, AffineWordRun.at, witAt]

def sameInvariants (r : AffineWordRun) (rec : RaceDet.Rec) : Bool :=
  r.tg == rec.tg && dim3Eq r.tgDim rec.wit.1 && r.epoch == rec.epoch && r.mask == rec.mask &&
  r.write == rec.write && r.atomic == rec.atomic && r.line == rec.line && r.taint == rec.taint &&
  r.phase == rec.phase && r.snap == rec.snap && r.mep == rec.mep && r.clk == rec.clk &&
  r.size == rec.size && r.scope == rec.scope && r.isIb == rec.isIb

def canExtend (r : AffineWordRun) (rec : RaceDet.Rec) : Bool :=
  if r.count == 0 || !r.sameInvariants rec then false
  else if r.count == 1 then
    decide (r.th0 ≤ rec.th) && decide (r.off0 ≤ rec.off) &&
    decide (r.lid0.x ≤ rec.wit.2.x) && decide (r.lid0.y ≤ rec.wit.2.y) && decide (r.lid0.z ≤ rec.wit.2.z)
  else
    rec.th == r.th0 + r.count * r.dTh && rec.off == r.off0 + r.count * r.dOff &&
    rec.wit.2.x == r.lid0.x + r.count * r.dLid.x &&
    rec.wit.2.y == r.lid0.y + r.count * r.dLid.y &&
    rec.wit.2.z == r.lid0.z + r.count * r.dLid.z

def extend (r : AffineWordRun) (rec : RaceDet.Rec) : AffineWordRun :=
  if r.count == 1 then
    { r with dTh := rec.th - r.th0, dOff := rec.off - r.off0,
             dLid := ⟨rec.wit.2.x - r.lid0.x, rec.wit.2.y - r.lid0.y, rec.wit.2.z - r.lid0.z⟩, count := 2 }
  else { r with count := r.count + 1 }

theorem extend_count (r : AffineWordRun) (rec : RaceDet.Rec) :
    (r.extend rec).count = r.count + 1 := by
  unfold extend; split
  · rename_i h1; have := beq_iff_eq.mp h1; dsimp only; omega
  · rfl

theorem expand_extend {r : AffineWordRun} {rec : RaceDet.Rec} (h : r.canExtend rec = true) :
    (r.extend rec).expand = r.expand.push rec := by
  have hne0 : r.count ≠ 0 := fun h0 => by simp [canExtend, h0] at h
  have hinv0 : r.sameInvariants rec = true := by cases h1 : r.sameInvariants rec <;> simp_all [canExtend]
  apply Array.ext (by simp [expand_size, extend_count])
  intro i hi1 _; rw [expand_getElem, Array.getElem_push]
  by_cases hlt : i < r.expand.size
  · simp only [hlt, ↓reduceDIte, expand_getElem]
    have hilt : i < r.count := by simpa [expand_size] using hlt
    unfold extend; by_cases hc1 : r.count = 1
    · obtain rfl : i = 0 := by omega
      simp [hc1, AffineWordRun.at, witAt]
    · simp [beq_false_of_ne hc1, AffineWordRun.at, witAt]
  · simp only [hlt, ↓reduceDIte]
    have hieq : i = r.count := by rw [expand_size, extend_count] at hi1; rw [expand_size] at hlt; omega
    subst hieq; rcases rec with ⟨_, _, ⟨_, ⟨_, _, _⟩⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hinv := hinv0; simp only [sameInvariants, Bool.and_eq_true, beq_iff_eq, dim3Eq_iff] at hinv
    unfold extend; by_cases hc1 : r.count = 1
    · simp only [canExtend, hc1, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false from rfl,
        Bool.false_or, Bool.false_eq_true, hinv0, Bool.not_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [hc1, beq_self_eq_true, ↓reduceIte, AffineWordRun.at, witAt, Nat.one_mul]; grind
    · simp only [canExtend, beq_false_of_ne hne0, beq_false_of_ne hc1, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, hinv0, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at h
      simp only [beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte, AffineWordRun.at, witAt]; grind

def hasConflictWith (r : AffineWordRun) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) : Bool :=
  if r.mask &&& mask == 0 || !(a.write || r.write) then false
  else
    let sameTg := r.tg == curTg
    let scopeOk := if sameTg then decide (1 ≤ a.scope) && decide (1 ≤ r.scope)
                   else decide (2 ≤ a.scope) && decide (2 ≤ r.scope)
    existsUnexcluded r.count (affineExcl sameTg r.th0 r.dTh a.th)
      (affineExcl (a.atomic && r.atomic && a.size == r.size && scopeOk) r.off0 r.dOff a.off)

private theorem bool_rearrange (p1 p2 p3 p4 p5 p6 p7 p8 : Bool) :
    (!p1 && !p2 && p3 && !(p4 && p5 && (p6 && p7 && p8))) =
      (!p2 && p3 && !p1 && !((p4 && p5 && p7 && p8) && p6)) := by
  revert p1 p2 p3 p4 p5 p6 p7 p8; decide

private theorem recConflicts_at (r : AffineWordRun) (curTg : Nat) (a : RaceDet.Access)
    (mask : UInt8) (i : Nat) :
    recConflicts curTg a mask (r.at i) =
      (!(r.mask &&& mask == 0) && (a.write || r.write) &&
        !(affineExcl (r.tg == curTg) r.th0 r.dTh a.th).hits i &&
        !(affineExcl (a.atomic && r.atomic && a.size == r.size &&
            (if r.tg == curTg then decide (1 ≤ a.scope) && decide (1 ≤ r.scope)
             else decide (2 ≤ a.scope) && decide (2 ≤ r.scope))) r.off0 r.dOff a.off).hits i) := by
  rw [affineExcl_hits, affineExcl_hits]; simp only [recConflicts, AffineWordRun.at, RaceDet.atomicExempt]
  rw [show (a.off == r.off0 + i * r.dOff) = (r.off0 + i * r.dOff == a.off) from
    if h : a.off = r.off0 + i * r.dOff then by simp [h] else by rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]]
  exact bool_rearrange _ _ _ _ _ _ _ _

theorem hasConflictWith_iff (r : AffineWordRun) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) :
    r.hasConflictWith curTg a mask = true ↔ r.expand.any (recConflicts curTg a mask) = true := by
  rw [array_any_iff]; unfold hasConflictWith
  cases hm : (r.mask &&& mask == 0) <;> cases hw : (a.write || r.write) <;>
    simp only [Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true, false_iff, not_exists]
  · intro i _ hconf; rw [expand_getElem, recConflicts_at, hm, hw] at hconf; simp at hconf
  · rw [existsUnexcluded_iff]
    exact ⟨fun ⟨i, hi, e1, e2⟩ => ⟨i, by simpa [expand_size] using hi,
              by rw [expand_getElem, recConflicts_at]; simp only [hm, hw, e1, e2, Bool.not_false, Bool.and_self]⟩,
           fun ⟨i, hi, hconf⟩ => by
              rw [expand_getElem, recConflicts_at] at hconf
              simp only [hm, hw, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hconf
              exact ⟨i, by simpa [expand_size] using hi, hconf.1, hconf.2⟩⟩
  · intro i _ hconf; rw [expand_getElem, recConflicts_at, hm, hw] at hconf; simp at hconf
  · intro i _ hconf; rw [expand_getElem, recConflicts_at, hm, hw] at hconf; simp at hconf

end AffineWordRun

/-! ## Generic run-array combinators -/

private structure RunScheme (α ρ : Type) where
  singleton : α → ρ
  canExtend : ρ → α → Bool
  extend : ρ → α → ρ
  expand : ρ → Array α
  expand_singleton : ∀ x, expand (singleton x) = #[x]
  expand_extend : ∀ {r x}, canExtend r x = true → expand (extend r x) = (expand r).push x

private def pushRun {α ρ : Type} (S : RunScheme α ρ) (rs : Array ρ) (x : α) : Array ρ :=
  if h : 0 < rs.size then
    let last := rs[rs.size - 1]
    if S.canExtend last x then rs.pop.push (S.extend last x) else rs.push (S.singleton x)
  else rs.push (S.singleton x)

private def expandRuns {α ρ : Type} (S : RunScheme α ρ) (rs : Array ρ) : Array α :=
  rs.foldl (fun acc r => acc ++ S.expand r) #[]

private theorem array_pop_push_back {α : Type} (xs : Array α) (h : 0 < xs.size) :
    xs.pop.push xs[xs.size - 1] = xs := by
  apply Array.ext (by simp; omega)
  intro i _ _; rw [Array.getElem_push]
  by_cases hlt : i < xs.pop.size
  · simp only [hlt, ↓reduceDIte, Array.getElem_pop]
  · simp [hlt, show i = xs.size - 1 by simp at hlt; omega]

private theorem expandRuns_push {α ρ : Type} (S : RunScheme α ρ) (rs : Array ρ) (r : ρ) :
    expandRuns S (rs.push r) = expandRuns S rs ++ S.expand r := by simp [expandRuns]

private theorem expandRuns_pushRun {α ρ : Type} (S : RunScheme α ρ) (rs : Array ρ) (x : α) :
    expandRuns S (pushRun S rs x) = (expandRuns S rs).push x := by
  unfold pushRun; split
  · next hpos =>
    dsimp only; split
    · next hext =>
      rw [expandRuns_push, S.expand_extend hext]
      have h1 := expandRuns_push S rs.pop rs[rs.size - 1]
      rw [array_pop_push_back rs hpos] at h1; rw [h1, Array.append_push]
    · rw [expandRuns_push, S.expand_singleton]; exact Array.append_singleton
  · rw [expandRuns_push, S.expand_singleton]; exact Array.append_singleton

private theorem expandRuns_foldl_pushRun {α ρ : Type} (S : RunScheme α ρ) (xs : Array α) :
    expandRuns S (xs.foldl (pushRun S) #[]) = xs := by
  have hgen : ∀ (l : List α) (rs : Array ρ),
      expandRuns S (l.foldl (pushRun S) rs) = expandRuns S rs ++ l.toArray := by
    intro l; induction l with
    | nil => simp
    | cons _ _ ih => intro rs; simp only [List.foldl_cons]; rw [ih, expandRuns_pushRun, Array.push_eq_append, Array.append_assoc]; simp
  simpa [expandRuns, Array.foldl_toList] using hgen xs.toList #[]

private theorem expandRuns_any_iff {α ρ : Type} (S : RunScheme α ρ) (rs : Array ρ) (p : α → Bool) :
    (expandRuns S rs).any p = true ↔ rs.any (fun r => (S.expand r).any p) = true := by
  have hlist : ∀ (l : List ρ) (acc : Array α),
      (l.foldl (fun a r => a ++ S.expand r) acc).any p = true ↔
        acc.any p = true ∨ l.any (fun r => (S.expand r).any p) = true := by
    intro l; induction l with
    | nil => simp
    | cons _ _ ih => intro acc; simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true]; rw [ih, Array.any_append, Bool.or_eq_true, or_assoc]
  have h0 := hlist rs.toList #[]
  rw [show (#[] : Array α).any p = false by simp] at h0
  simpa [expandRuns, ← Array.foldl_toList, ← Array.any_toList] using h0

/-! ## Compressed word slots (`CompressedWordSlot`) -/

abbrev CompressedWordSlot := Array AffineWordRun

private def wordRunScheme : RunScheme RaceDet.Rec AffineWordRun :=
  { singleton := AffineWordRun.singleton, canExtend := AffineWordRun.canExtend
    extend := AffineWordRun.extend, expand := AffineWordRun.expand
    expand_singleton := AffineWordRun.expand_singleton, expand_extend := AffineWordRun.expand_extend }

namespace CompressedWordSlot

def pushRec (slot : CompressedWordSlot) (rec : RaceDet.Rec) : CompressedWordSlot := pushRun wordRunScheme slot rec
def expandSlot (slot : CompressedWordSlot) : Array RaceDet.Rec := expandRuns wordRunScheme slot
def totalRecords (slot : CompressedWordSlot) : Nat := slot.foldl (fun acc r => acc + r.count) 0
def hasConflictWith (slot : CompressedWordSlot) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) : Bool :=
  slot.any (·.hasConflictWith curTg a mask)

theorem expand_pushRec (slot : CompressedWordSlot) (rec : RaceDet.Rec) :
    (pushRec slot rec).expandSlot = slot.expandSlot.push rec := expandRuns_pushRun wordRunScheme slot rec

theorem hasConflictWith_iff (slot : CompressedWordSlot) (curTg : Nat) (a : RaceDet.Access) (mask : UInt8) :
    slot.hasConflictWith curTg a mask = true ↔ slot.expandSlot.any (recConflicts curTg a mask) = true := by
  rw [expandSlot, expandRuns_any_iff, hasConflictWith, array_any_iff, array_any_iff]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (AffineWordRun.hasConflictWith_iff slot[i] curTg a mask).mp h⟩,
         fun ⟨i, hi, h⟩ => ⟨i, hi, (AffineWordRun.hasConflictWith_iff slot[i] curTg a mask).mpr h⟩⟩

end CompressedWordSlot
export CompressedWordSlot (pushRec expandSlot)

/-! ## Affine trace runs (`AffineTraceRun`) -/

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

def singleton (ev : Group.Event) : AffineTraceRun :=
  { tg := ev.tg, thread0 := ev.thread, dThread := 0, kind := ev.kind,
    space := ev.loc.space, alloc := ev.loc.alloc, off0 := ev.loc.off, dOff := 0,
    read := ev.read, wrote := ev.wrote, line := ev.line, flags := ev.flags, count := 1 }

def «at» (r : AffineTraceRun) (i : Nat) : Group.Event :=
  { tg := r.tg, thread := r.thread0.map (fun t0 => t0 + i * r.dThread), kind := r.kind,
    loc := ⟨r.space, r.alloc, r.off0 + i * r.dOff⟩,
    read := r.read, wrote := r.wrote, line := r.line, flags := r.flags }

def expand (r : AffineTraceRun) : Array Group.Event := Array.ofFn (n := r.count) fun i => r.at i.1

theorem expand_size (r : AffineTraceRun) : r.expand.size = r.count := Array.size_ofFn

theorem expand_getElem (r : AffineTraceRun) (i : Nat) (hi : i < r.expand.size) :
    r.expand[i] = r.at i := by simp [expand]

theorem expand_singleton (ev : Group.Event) : (singleton ev).expand = #[ev] := by
  apply Array.ext (by simp [expand, singleton])
  intro i hi1 _; obtain rfl : i = 0 := by simp [expand, singleton] at hi1; omega
  rcases ev with ⟨_, th, _, ⟨_, _, _⟩, _, _, _, _⟩
  cases th <;> simp [expand, singleton, AffineTraceRun.at]

def sameInvariants (r : AffineTraceRun) (ev : Group.Event) : Bool :=
  r.tg == ev.tg && r.kind == ev.kind && r.space == ev.loc.space && r.alloc == ev.loc.alloc &&
  r.read.data == ev.read.data && r.wrote.data == ev.wrote.data && r.line == ev.line && r.flags == ev.flags

def canExtend (r : AffineTraceRun) (ev : Group.Event) : Bool :=
  if r.count == 0 || !r.sameInvariants ev then false
  else if r.count == 1 then
    decide (r.off0 ≤ ev.loc.off) &&
    match r.thread0, ev.thread with | none, none => true | some t0, some t1 => decide (t0 ≤ t1) | _, _ => false
  else
    ev.loc.off == r.off0 + r.count * r.dOff &&
    match r.thread0, ev.thread with | none, none => true | some t0, some t1 => t1 == t0 + r.count * r.dThread | _, _ => false

def extend (r : AffineTraceRun) (ev : Group.Event) : AffineTraceRun :=
  if r.count == 1 then
    let dTh := match r.thread0, ev.thread with | some t0, some t1 => t1 - t0 | _, _ => 0
    { r with dThread := dTh, dOff := ev.loc.off - r.off0, count := 2 }
  else { r with count := r.count + 1 }

theorem extend_count (r : AffineTraceRun) (ev : Group.Event) :
    (r.extend ev).count = r.count + 1 := by
  unfold extend; split
  · rename_i h1; have := beq_iff_eq.mp h1; dsimp only; omega
  · rfl

theorem expand_extend {r : AffineTraceRun} {ev : Group.Event} (h : r.canExtend ev = true) :
    (r.extend ev).expand = r.expand.push ev := by
  have hne0 : r.count ≠ 0 := fun h0 => by simp [canExtend, h0] at h
  have hinv0 : r.sameInvariants ev = true := by cases h1 : r.sameInvariants ev <;> simp_all [canExtend]
  apply Array.ext (by simp [expand_size, extend_count])
  intro i hi1 _; rw [expand_getElem, Array.getElem_push]
  by_cases hlt : i < r.expand.size
  · simp only [hlt, ↓reduceDIte, expand_getElem]
    have hilt : i < r.count := by simpa [expand_size] using hlt
    unfold extend; by_cases hc1 : r.count = 1
    · obtain rfl : i = 0 := by omega
      cases hth : r.thread0 <;> simp [hc1, AffineTraceRun.at, hth]
    · simp [beq_false_of_ne hc1, AffineTraceRun.at]
  · simp only [hlt, ↓reduceDIte]
    have hieq : i = r.count := by rw [expand_size, extend_count] at hi1; rw [expand_size] at hlt; omega
    subst hieq
    rcases ev with ⟨_, eth, _, ⟨_, _, _⟩, ⟨_⟩, ⟨_⟩, _, _⟩
    rcases r with ⟨_, rth0, _, _, _, _, _, _, ⟨_⟩, ⟨_⟩, _, _, rcnt⟩
    have hinv := hinv0; simp only [sameInvariants, Bool.and_eq_true, beq_iff_eq] at hinv
    unfold extend; by_cases hc1 : rcnt = 1
    · simp only [canExtend, hc1, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false from rfl, Bool.false_or, Bool.false_eq_true] at h
      cases rth0 <;> cases eth <;> simp_all [AffineTraceRun.at] <;> grind
    · simp only [canExtend, beq_false_of_ne hne0, beq_false_of_ne hc1, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, hinv0, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at h
      cases rth0 <;> cases eth <;> simp_all [AffineTraceRun.at] <;> grind

end AffineTraceRun

abbrev CompressedTrace := Array AffineTraceRun

private def traceRunScheme : RunScheme Group.Event AffineTraceRun :=
  { singleton := AffineTraceRun.singleton, canExtend := AffineTraceRun.canExtend
    extend := AffineTraceRun.extend, expand := AffineTraceRun.expand
    expand_singleton := AffineTraceRun.expand_singleton, expand_extend := AffineTraceRun.expand_extend }

def pushEvent (tr : CompressedTrace) (ev : Group.Event) : CompressedTrace := pushRun traceRunScheme tr ev
def compressTrace (evs : Array Group.Event) : CompressedTrace := evs.foldl pushEvent #[]
def expandTrace (tr : CompressedTrace) : Array Group.Event := expandRuns traceRunScheme tr

theorem expandTrace_pushEvent (tr : CompressedTrace) (ev : Group.Event) :
    expandTrace (pushEvent tr ev) = (expandTrace tr).push ev := expandRuns_pushRun traceRunScheme tr ev

theorem expandTrace_compressTrace (evs : Array Group.Event) :
    expandTrace (compressTrace evs) = evs := expandRuns_foldl_pushRun traceRunScheme evs

end AIRLean.Sem.AffineRun
