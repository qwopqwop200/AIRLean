import AIRLean.JsonUtil

/-!
# Pure Lean 4 Deterministic Grid/Threadgroup Representative Sampling (`AIRLean.Engine.Sampling`)
-/

namespace AIRLean.Engine.Sampling

open Lean AIRLean.JsonUtil

/-! ## 3D dimensions and bounds -/

structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr, Inhabited

def ceilDivNat (n d : Nat) : Nat := if n == 0 || d == 0 then 0 else (n + d - 1) / d

def gridTgDims (grid tg : Dim3) : Dim3 :=
  { x := ceilDivNat grid.x tg.x, y := ceilDivNat grid.y tg.y, z := ceilDivNat grid.z tg.z }

def inBounds (dims c : Dim3) : Prop := c.x < dims.x ∧ c.y < dims.y ∧ c.z < dims.z

def inBoundsB (dims c : Dim3) : Bool :=
  decide (c.x < dims.x) && decide (c.y < dims.y) && decide (c.z < dims.z)

theorem inBoundsB_iff (dims c : Dim3) : inBoundsB dims c = true ↔ inBounds dims c := by
  simp [inBoundsB, inBounds, and_assoc]

def dimsNonEmpty (dims : Dim3) : Prop := 0 < dims.x ∧ 0 < dims.y ∧ 0 < dims.z

theorem ceilDivNat_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) : 0 < ceilDivNat n d := by
  unfold ceilDivNat; split
  · simp_all [beq_iff_eq]; omega
  · exact Nat.div_pos (by omega) hd

theorem gridTgDims_nonEmpty {grid tg : Dim3} (hg : dimsNonEmpty grid) (ht : dimsNonEmpty tg) :
    dimsNonEmpty (gridTgDims grid tg) :=
  ⟨ceilDivNat_pos hg.1 ht.1, ceilDivNat_pos hg.2.1 ht.2.1, ceilDivNat_pos hg.2.2 ht.2.2⟩

def linToTg (idx : Nat) (dims : Dim3) : Dim3 :=
  if dims.x == 0 || dims.y == 0 then ⟨0, 0, 0⟩
  else { x := idx % dims.x, y := (idx / dims.x) % dims.y, z := idx / (dims.x * dims.y) }

/-! ## Order-preserving deduplication -/

def dedupPreserveAux (seen : List Dim3) : List Dim3 → List Dim3
  | [] => []
  | c :: rest => if seen.contains c then dedupPreserveAux seen rest else c :: dedupPreserveAux (c :: seen) rest

def dedupPreserve (xs : List Dim3) : List Dim3 := dedupPreserveAux [] xs

private theorem mem_dedupPreserveAux_imp {seen xs : List Dim3} {c : Dim3}
    (h : c ∈ dedupPreserveAux seen xs) : c ∈ xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons a _ ih =>
    simp only [dedupPreserveAux] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | hm; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih hm)

private theorem mem_dedupPreserveAux_not_seen {seen xs : List Dim3} {c : Dim3}
    (h : c ∈ dedupPreserveAux seen xs) : c ∉ seen := by
  induction xs generalizing seen with
  | nil => cases h
  | cons a _ ih =>
    simp only [dedupPreserveAux] at h
    split at h
    · exact ih h
    · rename_i hns; rcases List.mem_cons.mp h with rfl | hm
      · exact fun hs => hns (List.contains_iff_mem.mpr hs)
      · exact fun hs => ih hm (List.mem_cons_of_mem _ hs)

private theorem nodup_dedupPreserveAux (seen xs : List Dim3) : (dedupPreserveAux seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupPreserveAux]
  | cons a _ ih =>
    simp only [dedupPreserveAux]; split
    · exact ih seen
    · exact List.nodup_cons.mpr ⟨fun ha => mem_dedupPreserveAux_not_seen ha List.mem_cons_self, ih (a :: seen)⟩

/-! ## Candidate generation -/

private def bitLengthAux : Nat → Nat → Nat
  | 0, _ | _ + 1, 0 => 0
  | fuel + 1, n => 1 + bitLengthAux fuel (n / 2)

def bitLength (n : Nat) : Nat := bitLengthAux n n

private def pow2AxisAux (n : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 =>
    let p := 1 <<< (j + 1)
    (if 0 < p - 1 && p - 1 < n then [p - 1] else []) ++
      (if 0 < p && p < n then [p] else []) ++ pow2AxisAux n j

def pow2BoundaryTgs (dims : Dim3) : List Dim3 :=
  let axis (n : Nat) (f : Nat → Dim3) := (pow2AxisAux n (min 30 (bitLength n))).map f
  axis dims.x (⟨·, 0, 0⟩) ++ axis dims.y (⟨0, ·, 0⟩) ++ axis dims.z (⟨0, 0, ·⟩)

private def strideInteriorAux (dims : Dim3) (total step : Nat) : Nat → Nat → List Dim3
  | 0, _ => []
  | rem + 1, idx => if idx < total then linToTg idx dims :: strideInteriorAux dims total step rem (idx + step) else []

def strideInteriorTgs (dims : Dim3) (budget : Nat) : List Dim3 :=
  let total := dims.x * dims.y * dims.z
  if total == 0 || budget == 0 then []
  else let step := max 1 (total / budget); strideInteriorAux dims total step (min budget total) (step / 2)

def structuralCandidates (dims : Dim3) : List Dim3 :=
  let (X, Y, Z) := (dims.x, dims.y, dims.z)
  let otherCorners : List Dim3 :=
    [⟨X - 1, 0, 0⟩, ⟨0, Y - 1, 0⟩, ⟨0, 0, Z - 1⟩, ⟨X - 1, Y - 1, 0⟩, ⟨X - 1, 0, Z - 1⟩, ⟨0, Y - 1, Z - 1⟩]
  let penult : List Dim3 :=
    (if X ≥ 3 then [⟨X - 2, 0, 0⟩, ⟨X - 2, Y - 1, Z - 1⟩] else []) ++
    (if Y ≥ 3 then [⟨0, Y - 2, 0⟩, ⟨X - 1, Y - 2, Z - 1⟩] else []) ++
    (if Z ≥ 3 then [⟨0, 0, Z - 2⟩, ⟨X - 1, Y - 1, Z - 2⟩] else []) ++
    (if X ≥ 3 && Y ≥ 3 then [⟨X - 2, Y - 2, 0⟩] else []) ++
    (if X ≥ 3 && Y ≥ 3 && Z ≥ 3 then [⟨X - 2, Y - 2, Z - 2⟩] else [])
  let midpoints : List Dim3 :=
    [⟨X / 2, 0, 0⟩, ⟨0, Y / 2, 0⟩, ⟨0, 0, Z / 2⟩, ⟨X / 2, Y / 2, Z / 2⟩,
     ⟨X / 2, Y - 1, 0⟩, ⟨X - 1, Y / 2, 0⟩, ⟨X / 2, Y / 2, Z - 1⟩]
  otherCorners ++ penult ++ midpoints ++ pow2BoundaryTgs dims

def extraCandidates (dims : Dim3) (budget : Nat) : List Dim3 :=
  structuralCandidates dims ++ strideInteriorTgs dims budget

private def sampleTgsWith (grid tg : Dim3) (budget : Nat) (extra : Dim3 → List Dim3) : List Dim3 :=
  let dims := gridTgDims grid tg
  if dims.x == 0 || dims.y == 0 || dims.z == 0 || budget == 0 then []
  else
    let raw := ⟨0, 0, 0⟩ :: ⟨dims.x - 1, dims.y - 1, dims.z - 1⟩ :: extra dims
    (dedupPreserve (raw.filter (inBoundsB dims))).take budget

def sampleStructuralTgs (grid tg : Dim3) (budget : Nat) : List Dim3 :=
  sampleTgsWith grid tg budget structuralCandidates

def sampleTgs (grid tg : Dim3) (budget : Nat) : List Dim3 :=
  sampleTgsWith grid tg budget (extraCandidates · budget)

/-! ## Proved theorems -/

theorem sampleTgs_all_inBounds (grid tg : Dim3) (budget : Nat) :
    ∀ c ∈ sampleTgs grid tg budget, inBounds (gridTgDims grid tg) c := by
  intro c hc; unfold sampleTgs sampleTgsWith at hc; dsimp only at hc; split at hc
  · cases hc
  · exact (inBoundsB_iff _ c).mp (List.mem_filter.mp (mem_dedupPreserveAux_imp (List.mem_of_mem_take hc))).2

theorem sampleTgs_bounded_len (grid tg : Dim3) (budget : Nat) :
    (sampleTgs grid tg budget).length ≤ budget := by
  unfold sampleTgs sampleTgsWith; dsimp only; split
  · simp
  · exact List.length_take_le _ _

theorem sampleTgs_nodup (grid tg : Dim3) (budget : Nat) : (sampleTgs grid tg budget).Nodup := by
  unfold sampleTgs sampleTgsWith; dsimp only; split
  · exact .nil
  · exact (nodup_dedupPreserveAux [] _).take

private theorem sampleTgs_eq_of_nonempty (grid tg : Dim3) (budget : Nat)
    (hne : dimsNonEmpty (gridTgDims grid tg)) (hb : 0 < budget) :
    let dims := gridTgDims grid tg
    let origin : Dim3 := ⟨0, 0, 0⟩
    let last : Dim3 := ⟨dims.x - 1, dims.y - 1, dims.z - 1⟩
    sampleTgs grid tg budget =
      (origin :: dedupPreserveAux [origin] (last :: (extraCandidates dims budget).filter (inBoundsB dims))).take budget := by
  have hguard : ((gridTgDims grid tg).x == 0 || (gridTgDims grid tg).y == 0 ||
      (gridTgDims grid tg).z == 0 || budget == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨Nat.ne_of_gt hne.1, Nat.ne_of_gt hne.2.1⟩, Nat.ne_of_gt hne.2.2⟩, Nat.ne_of_gt hb⟩
  have h0 : inBoundsB (gridTgDims grid tg) ⟨0, 0, 0⟩ = true := (inBoundsB_iff _ _).mpr hne
  have hl : inBoundsB (gridTgDims grid tg) ⟨(gridTgDims grid tg).x - 1, (gridTgDims grid tg).y - 1, (gridTgDims grid tg).z - 1⟩ = true := by
    rw [inBoundsB_iff]; unfold inBounds; dsimp only; obtain ⟨hx, hy, hz⟩ := hne; exact ⟨by omega, by omega, by omega⟩
  simp only [sampleTgs, sampleTgsWith, hguard, Bool.false_eq_true, ↓reduceIte,
    List.filter_cons, h0, hl, dedupPreserve, dedupPreserveAux, List.contains_nil]

theorem sampleTgs_includes_origin_when_nonempty (grid tg : Dim3) (budget : Nat)
    (hne : dimsNonEmpty (gridTgDims grid tg)) (hb : 1 ≤ budget) :
    (⟨0, 0, 0⟩ : Dim3) ∈ sampleTgs grid tg budget := by
  rw [sampleTgs_eq_of_nonempty grid tg budget hne (by omega)]
  cases budget with | zero => omega | succ _ => simp

theorem sampleTgs_includes_last_corner (grid tg : Dim3) (budget : Nat)
    (hne : dimsNonEmpty (gridTgDims grid tg)) (hb : 2 ≤ budget) :
    (⟨(gridTgDims grid tg).x - 1, (gridTgDims grid tg).y - 1, (gridTgDims grid tg).z - 1⟩ : Dim3) ∈
      sampleTgs grid tg budget := by
  rw [sampleTgs_eq_of_nonempty grid tg budget hne (by omega)]
  obtain ⟨b, rfl⟩ : ∃ b, budget = b + 2 := ⟨budget - 2, by omega⟩
  simp only [dedupPreserveAux]
  by_cases heq : ([(⟨0, 0, 0⟩ : Dim3)].contains ⟨(gridTgDims grid tg).x - 1, (gridTgDims grid tg).y - 1, (gridTgDims grid tg).z - 1⟩) = true
  · have hlo : (⟨(gridTgDims grid tg).x - 1, (gridTgDims grid tg).y - 1, (gridTgDims grid tg).z - 1⟩ : Dim3) = ⟨0, 0, 0⟩ := by
      simpa using heq
    rw [hlo]; simp
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]; exact .tail _ (.head _)

/-! ## JSON codecs for `EngineCmd` -/

def Dim3.toJson (d : Dim3) : Json := jNatArr [d.x, d.y, d.z]

def Dim3.fromJson : Json → Except String Dim3
  | j@(.arr a) =>
    match a.toList.map asNat? with
    | [some x] => .ok ⟨x, 1, 1⟩
    | [some x, some y] => .ok ⟨x, y, 1⟩
    | [some x, some y, some z] => .ok ⟨x, y, z⟩
    | _ => .error s!"expected 1-3 non-negative integers for Dim3, got {j.compress}"
  | j@(.obj _) => .ok ⟨jNat j "x" 1, jNat j "y" 1, jNat j "z" 1⟩
  | other => .error s!"expected array or object for Dim3, got {other.compress}"

end AIRLean.Engine.Sampling
