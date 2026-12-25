import Lean.Data.Json

/-!
# Pure Lean 4 Deterministic Grid/Threadgroup Representative Sampling (`AIRLean.Engine.Sampling`)

Given 3D launch dimensions `(gridX, gridY, gridZ)` (total threads per grid), threadgroup dimensions
`(tgX, tgY, tgZ)` (threads per threadgroup), and a sampling budget `k`:
- Computes the exact 3D threadgroup grid `ceilDiv grid tg`.
- Deterministically selects representative threadgroups in priority order:
  1. Origin `(0, 0, 0)`
  2. Diagonal / last corner `(X - 1, Y - 1, Z - 1)` (carries partial tiles on all axes)
  3. Remaining 6 grid corners (max-X, max-Y, max-Z, and pairwise faces)
  4. Penultimate threadgroups (adjacent to partial tiles where off-by-one/halo bugs surface)
  5. Axis/face midpoints and 3D interior center
  6. Power-of-two boundary threadgroups along each axis (largest first)
  7. Deterministic strided interior backfill across the linear threadgroup space
- Guarantees every sampled threadgroup is strictly inside grid bounds, deduplicated, and bounded
  in length by `budget`.
- Also provides analytical affine overlap pair generation (`affineOverlapPairs`) mirroring
  `airlean/engine/sampling.py`.

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.Sampling

open Lean

/-! ## 3D dimensions and bounds -/

/-- 3D coordinate or dimension triple `(x, y, z)`. -/
structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Ceiling division for grid-to-threadgroup conversion (0 when either argument is 0). -/
def ceilDivNat (n d : Nat) : Nat :=
  if n == 0 || d == 0 then 0 else (n + d - 1) / d

/-- Number of threadgroups along each axis for `(grid, tg)`. -/
def gridTgDims (grid tg : Dim3) : Dim3 :=
  { x := ceilDivNat grid.x tg.x
    y := ceilDivNat grid.y tg.y
    z := ceilDivNat grid.z tg.z }

/-- Strict 3D bounds predicate: coordinate `c` lies strictly inside `dims`. -/
def inBounds (dims c : Dim3) : Prop :=
  c.x < dims.x ∧ c.y < dims.y ∧ c.z < dims.z

/-- Decidable boolean bounds check matching `inBounds`. -/
def inBoundsB (dims c : Dim3) : Bool :=
  decide (c.x < dims.x) && decide (c.y < dims.y) && decide (c.z < dims.z)

theorem inBoundsB_iff (dims c : Dim3) : inBoundsB dims c = true ↔ inBounds dims c := by
  unfold inBoundsB inBounds
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Non-emptiness predicate for a 3D threadgroup grid. -/
def dimsNonEmpty (dims : Dim3) : Prop :=
  0 < dims.x ∧ 0 < dims.y ∧ 0 < dims.z

theorem ceilDivNat_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) : 0 < ceilDivNat n d := by
  unfold ceilDivNat
  have h1 : (n == 0 || d == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨Nat.ne_of_gt hn, Nat.ne_of_gt hd⟩
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.div_pos (by omega) hd

theorem gridTgDims_nonEmpty {grid tg : Dim3}
    (hg : dimsNonEmpty grid) (ht : dimsNonEmpty tg) :
    dimsNonEmpty (gridTgDims grid tg) := by
  exact ⟨ceilDivNat_pos hg.1 ht.1, ceilDivNat_pos hg.2.1 ht.2.1, ceilDivNat_pos hg.2.2 ht.2.2⟩

/-- Convert a linear threadgroup index `idx` into 3D `(x, y, z)` coordinates (row-major x-fastest). -/
def linToTg (idx : Nat) (dims : Dim3) : Dim3 :=
  if dims.x == 0 || dims.y == 0 then ⟨0, 0, 0⟩
  else
    { x := idx % dims.x
      y := (idx / dims.x) % dims.y
      z := idx / (dims.x * dims.y) }

/-! ## Order-preserving deduplication -/

/-- Remove duplicate elements while preserving first-seen order (total, structural). -/
def dedupPreserveAux (seen : List Dim3) : List Dim3 → List Dim3
  | [] => []
  | c :: rest =>
    if seen.contains c then
      dedupPreserveAux seen rest
    else
      c :: dedupPreserveAux (c :: seen) rest

def dedupPreserve (xs : List Dim3) : List Dim3 :=
  dedupPreserveAux [] xs

private theorem mem_dedupPreserveAux_imp {seen xs : List Dim3} {c : Dim3}
    (h : c ∈ dedupPreserveAux seen xs) : c ∈ xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons a rest ih =>
    simp only [dedupPreserveAux] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · cases List.mem_cons.mp h with
      | inl heq => subst heq; exact List.mem_cons_self
      | inr hmem => exact List.mem_cons_of_mem _ (ih hmem)

private theorem mem_dedupPreserveAux_not_seen {seen xs : List Dim3} {c : Dim3}
    (h : c ∈ dedupPreserveAux seen xs) : c ∉ seen := by
  induction xs generalizing seen with
  | nil => cases h
  | cons a rest ih =>
    simp only [dedupPreserveAux] at h
    split at h
    · exact ih h
    · rename_i hns
      cases List.mem_cons.mp h with
      | inl heq =>
        subst heq
        intro hmem
        apply hns
        exact List.contains_iff_mem.mpr hmem
      | inr hmem =>
        have hnot := ih hmem
        intro hs
        exact hnot (List.mem_cons_of_mem _ hs)

private theorem nodup_dedupPreserveAux (seen xs : List Dim3) :
    (dedupPreserveAux seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupPreserveAux]
  | cons a rest ih =>
    simp only [dedupPreserveAux]
    split
    · exact ih seen
    · refine List.nodup_cons.mpr ⟨?_, ih (a :: seen)⟩
      intro ha
      exact mem_dedupPreserveAux_not_seen ha List.mem_cons_self

/-! ## Candidate generation -/

/-- Bit-length of `n` (fuel-bounded by `n`, strictly total). -/
private def bitLengthAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n => 1 + bitLengthAux fuel (n / 2)

def bitLength (n : Nat) : Nat :=
  bitLengthAux n n

/-- Power-of-two boundary coordinates `(2^j - 1, 2^j)` along one axis, largest first. -/
private def pow2AxisAux (n : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 =>
    let p := 1 <<< (j + 1)
    let hi := if 0 < p && p < n then [p] else []
    let lo := if 0 < p - 1 && p - 1 < n then [p - 1] else []
    lo ++ hi ++ pow2AxisAux n j

/-- Power-of-two boundary threadgroups along X, Y, and Z axes. -/
def pow2BoundaryTgs (dims : Dim3) : List Dim3 :=
  let bx := (pow2AxisAux dims.x (min 30 (bitLength dims.x))).map (fun x => ⟨x, 0, 0⟩)
  let by_ := (pow2AxisAux dims.y (min 30 (bitLength dims.y))).map (fun y => ⟨0, y, 0⟩)
  let bz := (pow2AxisAux dims.z (min 30 (bitLength dims.z))).map (fun z => ⟨0, 0, z⟩)
  bx ++ by_ ++ bz

/-- Deterministic strided interior threadgroups up to `count` points across `0..total-1`. -/
private def strideInteriorAux (dims : Dim3) (total step : Nat) : Nat → Nat → List Dim3
  | 0, _ => []
  | rem + 1, idx =>
    if idx < total then
      linToTg idx dims :: strideInteriorAux dims total step rem (idx + step)
    else
      []

def strideInteriorTgs (dims : Dim3) (budget : Nat) : List Dim3 :=
  let total := dims.x * dims.y * dims.z
  if total == 0 || budget == 0 then []
  else
    let step := max 1 (total / budget)
    strideInteriorAux dims total step (min budget total) (step / 2)

/-- Structural candidates after `(0, 0, 0)` and `(X - 1, Y - 1, Z - 1)`:
    remaining 6 corners, penultimate partial-boundary TGs, midpoints/center,
    and power-of-two boundaries (no strided interior fill). -/
def structuralCandidates (dims : Dim3) : List Dim3 :=
  let X := dims.x
  let Y := dims.y
  let Z := dims.z
  let otherCorners : List Dim3 := [
    ⟨X - 1, 0, 0⟩,
    ⟨0, Y - 1, 0⟩,
    ⟨0, 0, Z - 1⟩,
    ⟨X - 1, Y - 1, 0⟩,
    ⟨X - 1, 0, Z - 1⟩,
    ⟨0, Y - 1, Z - 1⟩
  ]
  let penult : List Dim3 :=
    (if X ≥ 3 then [⟨X - 2, 0, 0⟩, ⟨X - 2, Y - 1, Z - 1⟩] else []) ++
    (if Y ≥ 3 then [⟨0, Y - 2, 0⟩, ⟨X - 1, Y - 2, Z - 1⟩] else []) ++
    (if Z ≥ 3 then [⟨0, 0, Z - 2⟩, ⟨X - 1, Y - 1, Z - 2⟩] else []) ++
    (if X ≥ 3 && Y ≥ 3 then [⟨X - 2, Y - 2, 0⟩] else []) ++
    (if X ≥ 3 && Y ≥ 3 && Z ≥ 3 then [⟨X - 2, Y - 2, Z - 2⟩] else [])
  let midpoints : List Dim3 := [
    ⟨X / 2, 0, 0⟩,
    ⟨0, Y / 2, 0⟩,
    ⟨0, 0, Z / 2⟩,
    ⟨X / 2, Y / 2, Z / 2⟩,
    ⟨X / 2, Y - 1, 0⟩,
    ⟨X - 1, Y / 2, 0⟩,
    ⟨X / 2, Y / 2, Z - 1⟩
  ]
  otherCorners ++ penult ++ midpoints ++ pow2BoundaryTgs dims

/-- Remaining structural candidates after `(0, 0, 0)` and `(X - 1, Y - 1, Z - 1)` plus
    deterministic strided interior fill up to `budget`. -/
def extraCandidates (dims : Dim3) (budget : Nat) : List Dim3 :=
  structuralCandidates dims ++ strideInteriorTgs dims budget

/-- Structural-only representative threadgroup sampler (corners, penultimate, midpoints,
    power-of-two boundaries; omits strided interior backfill). -/
def sampleStructuralTgs (grid tg : Dim3) (budget : Nat) : List Dim3 :=
  let dims := gridTgDims grid tg
  if dims.x == 0 || dims.y == 0 || dims.z == 0 || budget == 0 then
    []
  else
    let origin : Dim3 := ⟨0, 0, 0⟩
    let lastCorner : Dim3 := ⟨dims.x - 1, dims.y - 1, dims.z - 1⟩
    let raw := origin :: lastCorner :: structuralCandidates dims
    let valid := raw.filter (inBoundsB dims)
    (dedupPreserve valid).take budget

/-- Deterministic representative threadgroup sampler for `(grid, tg)` under budget `budget`.
    Guarantees:
    - every returned coordinate is strictly in bounds of `gridTgDims grid tg`,
    - no duplicates,
    - length `≤ budget`,
    - includes `(0, 0, 0)` when nonempty and `budget ≥ 1`,
    - includes `(X - 1, Y - 1, Z - 1)` when nonempty and `budget ≥ 2` (or `budget ≥ 1` on 1×1×1). -/
def sampleTgs (grid tg : Dim3) (budget : Nat) : List Dim3 :=
  let dims := gridTgDims grid tg
  if dims.x == 0 || dims.y == 0 || dims.z == 0 || budget == 0 then
    []
  else
    let origin : Dim3 := ⟨0, 0, 0⟩
    let lastCorner : Dim3 := ⟨dims.x - 1, dims.y - 1, dims.z - 1⟩
    let raw := origin :: lastCorner :: extraCandidates dims budget
    let valid := raw.filter (inBoundsB dims)
    (dedupPreserve valid).take budget

/-! ## Analytical affine overlap pairs (mirroring `airlean/engine/sampling.py`) -/

/-- Deterministically find colliding threadgroup pairs `(tgA, tgB)` for affine per-TG access
    `[base + strideBytes * g, base + strideBytes * g + spanBytes)`.
    Returns `[]` when intervals are provably pairwise disjoint (`strideBytes > 0 ∧ spanBytes ≤ strideBytes`). -/
def affineOverlapPairs (dims : Dim3) (strideBytes spanBytes maxPairs : Nat) :
    List (Dim3 × Dim3) :=
  let total := dims.x * dims.y * dims.z
  if dims.x == 0 || dims.y == 0 || dims.z == 0 || total ≤ 1 || spanBytes == 0 || maxPairs == 0 then
    []
  else if strideBytes > 0 && spanBytes ≤ strideBytes then
    []
  else
    let maxDelta := if strideBytes == 0 then total - 1 else min (total - 1) ((spanBytes - 1) / strideBytes)
    if maxDelta < 1 then []
    else
      let cap := 4096
      let candPairs : List (Nat × Nat) :=
        [(0, 1), (total - 2, total - 1)] ++
        (if total > cap then [(cap - 1, cap), (cap, cap + 1)] else []) ++
        (if maxDelta > 1 then
          [(total - 1 - maxDelta, total - 1), (0, maxDelta)] ++
          (if total > cap then [(cap, cap + maxDelta), (cap - 1, cap - 1 + maxDelta)] else [])
        else []) ++
        (if strideBytes == 0 then [(0, total - 1)] else []) ++
        (if dims.y > 1 then [(total - dims.x - 1, total - dims.x), (dims.x - 1, dims.x)] else []) ++
        (if dims.z > 1 then
          let plane := dims.x * dims.y
          [(total - plane - 1, total - plane), (plane - 1, plane)]
        else []) ++
        [((3 * total) / 4, (3 * total) / 4 + 1), (total / 2, total / 2 + 1), (total / 4, total / 4 + 1)]
      let accepted := candPairs.filterMap fun (a, b) =>
        let g1 := min a b
        let g2 := max a b
        if g1 < g2 && g2 < total && (g2 - g1) * strideBytes < spanBytes then
          some (g1, g2)
        else none
      let deduped := accepted.eraseDups.take maxPairs
      deduped.map fun (g1, g2) => (linToTg g1 dims, linToTg g2 dims)

/-! ## Proved theorems -/

/-- **Headline Theorem 1**: Every threadgroup returned by `sampleTgs` lies strictly inside
    `gridTgDims grid tg`. -/
theorem sampleTgs_all_inBounds (grid tg : Dim3) (budget : Nat) :
    ∀ c ∈ sampleTgs grid tg budget, inBounds (gridTgDims grid tg) c := by
  intro c hc
  unfold sampleTgs at hc
  dsimp only at hc
  split at hc
  · cases hc
  · have hmemDedup : c ∈ dedupPreserve
        ((⟨0, 0, 0⟩ :: ⟨(gridTgDims grid tg).x - 1, (gridTgDims grid tg).y - 1,
          (gridTgDims grid tg).z - 1⟩ :: extraCandidates (gridTgDims grid tg) budget).filter
          (inBoundsB (gridTgDims grid tg))) :=
      List.mem_of_mem_take hc
    have hmemFilt := mem_dedupPreserveAux_imp hmemDedup
    have hbool := (List.mem_filter.mp hmemFilt).2
    exact (inBoundsB_iff (gridTgDims grid tg) c).mp hbool

/-- **Headline Theorem 2**: `sampleTgs` never exceeds the requested `budget`. -/
theorem sampleTgs_bounded_len (grid tg : Dim3) (budget : Nat) :
    (sampleTgs grid tg budget).length ≤ budget := by
  unfold sampleTgs
  dsimp only
  split
  · simp
  · exact List.length_take_le _ _

/-- No duplicate threadgroups are ever emitted by `sampleTgs`. -/
theorem sampleTgs_nodup (grid tg : Dim3) (budget : Nat) :
    (sampleTgs grid tg budget).Nodup := by
  unfold sampleTgs
  dsimp only
  split
  · exact List.nodup_nil
  · exact (nodup_dedupPreserveAux [] _).take

private theorem dimsNonEmpty_guard_false {dims : Dim3} {budget : Nat}
    (hne : dimsNonEmpty dims) (hb : 0 < budget) :
    (dims.x == 0 || dims.y == 0 || dims.z == 0 || budget == 0) = false := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨Nat.ne_of_gt hne.1, Nat.ne_of_gt hne.2.1⟩, Nat.ne_of_gt hne.2.2⟩, Nat.ne_of_gt hb⟩

private theorem origin_inBoundsB {dims : Dim3} (hne : dimsNonEmpty dims) :
    inBoundsB dims ⟨0, 0, 0⟩ = true := by
  rw [inBoundsB_iff]
  exact ⟨hne.1, hne.2.1, hne.2.2⟩

private theorem lastCorner_inBoundsB {dims : Dim3} (hne : dimsNonEmpty dims) :
    inBoundsB dims ⟨dims.x - 1, dims.y - 1, dims.z - 1⟩ = true := by
  rw [inBoundsB_iff]
  unfold inBounds
  dsimp only
  have hx := hne.1
  have hy := hne.2.1
  have hz := hne.2.2
  exact ⟨by omega, by omega, by omega⟩

/-- **Headline Theorem 3**: Whenever the threadgroup grid is nonempty and `budget ≥ 1`,
    the origin threadgroup `(0, 0, 0)` is included in `sampleTgs grid tg budget`. -/
theorem sampleTgs_includes_origin_when_nonempty (grid tg : Dim3) (budget : Nat)
    (hne : dimsNonEmpty (gridTgDims grid tg)) (hb : 1 ≤ budget) :
    (⟨0, 0, 0⟩ : Dim3) ∈ sampleTgs grid tg budget := by
  unfold sampleTgs
  dsimp only
  have hb0 : 0 < budget := by omega
  have hguard := dimsNonEmpty_guard_false hne hb0
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.filter_cons, origin_inBoundsB hne]
  simp only [↓reduceIte, dedupPreserve, dedupPreserveAux, List.contains_nil, Bool.false_eq_true]
  cases budget with
  | zero => omega
  | succ b =>
    simp only [List.take_succ_cons]
    exact List.mem_cons_self

/-- **Headline Theorem 4**: Whenever the threadgroup grid is nonempty and `budget ≥ 2`,
    the diagonal last corner `(X - 1, Y - 1, Z - 1)` (holding partial tiles along all axes)
    is included in `sampleTgs grid tg budget`. -/
theorem sampleTgs_includes_last_corner (grid tg : Dim3) (budget : Nat)
    (hne : dimsNonEmpty (gridTgDims grid tg)) (hb : 2 ≤ budget) :
    (⟨(gridTgDims grid tg).x - 1, (gridTgDims grid tg).y - 1, (gridTgDims grid tg).z - 1⟩ : Dim3) ∈
      sampleTgs grid tg budget := by
  unfold sampleTgs
  dsimp only
  have hb0 : 0 < budget := by omega
  have hguard := dimsNonEmpty_guard_false hne hb0
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let dims := gridTgDims grid tg
  let origin : Dim3 := ⟨0, 0, 0⟩
  let lastCorner : Dim3 := ⟨dims.x - 1, dims.y - 1, dims.z - 1⟩
  change lastCorner ∈ (dedupPreserve ((origin :: lastCorner :: extraCandidates dims budget).filter (inBoundsB dims))).take budget
  rw [List.filter_cons, origin_inBoundsB hne]
  simp only [↓reduceIte]
  rw [List.filter_cons, lastCorner_inBoundsB hne]
  simp only [↓reduceIte, dedupPreserve, dedupPreserveAux, List.contains_nil, Bool.false_eq_true]
  by_cases heq : ([origin].contains lastCorner) = true
  · have hlo : lastCorner = origin := by
      simp only [List.contains_iff_mem, List.mem_singleton] at heq
      exact heq
    rw [hlo]
    cases budget with
    | zero => omega
    | succ b =>
      simp only [List.take_succ_cons]
      exact List.mem_cons_self
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, rfl⟩ : ∃ b, budget = b + 2 := ⟨budget - 2, by omega⟩
    simp only [List.take_succ_cons]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## JSON codecs for `EngineCmd` -/

def Dim3.toJson (d : Dim3) : Json :=
  Json.arr #[.num d.x, .num d.y, .num d.z]

def Dim3.fromJson (j : Json) : Except String Dim3 :=
  match j with
  | .arr a =>
    let vals := a.toList.map fun x =>
      match x with
      | .num ⟨m, 0⟩ => if m ≥ 0 then some m.toNat else none
      | _ => none
    match vals with
    | [some x] => .ok ⟨x, 1, 1⟩
    | [some x, some y] => .ok ⟨x, y, 1⟩
    | [some x, some y, some z] => .ok ⟨x, y, z⟩
    | _ => .error s!"expected 1-3 non-negative integers for Dim3, got {j.compress}"
  | .obj _ =>
    let getNat (k : String) (dflt : Nat) : Nat :=
      match (j.getObjVal? k).toOption with
      | some (.num ⟨m, 0⟩) => if m ≥ 0 then m.toNat else dflt
      | _ => dflt
    .ok ⟨getNat "x" 1, getNat "y" 1, getNat "z" 1⟩
  | other => .error s!"expected array or object for Dim3, got {other.compress}"

end AIRLean.Engine.Sampling
