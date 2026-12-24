import AIRLean.Prove.RelSim
import AIRLean.Prove.LoopSummary
import AIRLean.Prove.RelSimCheckDefs

/-!
# Arbitrary-`N` Parameterized Loop / Tile / Interchange / Ping-Pong Verifier (`Prove/RelSimCheck.lean`)

Executable, proof-carrying Lean 4 certificate checker verifying parameterized-`N` GPU loop
optimizations for **ALL trip counts `n : Nat` (`n ≥ 0`)** by dispatching directly to the proved
theorems in `Prove/RelSim.lean`, `Prove/LoopSummary.lean`, and `Prove/SweepDisjoint.lean`:

1. **`unroll (factor : Nat) (semiring : SemiringKind)`**:
   Verifies `factor`-way loop unrolling with scalar remainder tail (`n / factor` unrolled chunks +
   `n % factor` scalar tail iterations) against the 1-step baseline loop for ALL `n : Nat` via
   `RelSim.pairedLoop_unroll_with_tail` and `RelSim.affineLoop_chunks_regionRefines`.
2. **`interchange (dimOuter dimInner : Nat) (semiring) (writeSpans)`**:
   Verifies 2D loop interchange (row-major ↔ column-major `transposeBijection`) over disjoint
   `MapFrame` writes (`RelSim.iterBijection_mapFrame_equiv`) and commutative semiring reductions
   (`RelSim.iterBijection_reduce_equiv`) for ALL `n : Nat`, together with O(N log N) sweep-line
   footprint disjointness (`SweepDisjoint.allDisjointSweep` → `RelSim.sweepDisjoint_rebaseMem_comm`).
3. **`tile (tileSize : Nat) (semiring) (writeSpans)`**:
   Verifies arbitrary-`N` strip-mining / tiling (with remainder tail `n % tileSize`) via
   `tileOrderBijection`, `RelSim.iterBijection_mapFrame_equiv`, `RelSim.iterBijection_reduce_equiv`,
   `RelSim.affineLoop_chunks_regionRefines`, and `RelSim.sweepDisjoint_rebaseMem_comm`.
4. **`pingPong (unroll2 : Bool) (slots) (stageSpans)`**:
   Verifies 2-slot double-buffered ping-pong staged loops (both 1-step alternating parity and
   2-phase even/odd unrolled with parity tail) against single-buffered sequential execution for
   ALL `n : Nat` via `RelSim.pingPong_regionRefines`, `RelSim.pingPongUnrolled2_regionRefines`,
   `LoopSummary.pingPong_parity_equiv`, `LoopSummary.pingPongUnrolled2_parity_equiv`, and
   `RelSim.sweepDisjoint_rebaseMem_comm`.

## Headline theorems
* `chunkList_flatten` — exact partition reconstruction for arbitrary-length step lists
* `unrolledAffine_equiv_all_n` — universal `∀ n : Nat` unroll+tail equivalence via `pairedLoop_unroll_with_tail`
* `affineLoop_chunkList_regionRefines` — universal chunked `RegionRefines` via `affineLoop_chunks_regionRefines`
* `transposeBijection` / `tileOrderBijection` — verified `IterBijection`s for arbitrary dimensions
* `checkParamNCert_sound` — end-to-end soundness: `checkParamNCert cert = true → ParamNSafe cert`
-/


namespace AIRLean.Prove.RelSimCheck

open AIRLean.Prove.RelSim
open AIRLean.Prove.LoopSummary
open AIRLean.Prove.SweepDisjoint
open Lean (Json)

/-! ## Concrete semiring selection (`SemiringKind`) -/


/-- Carrier type for each `SemiringKind`. -/
def SemiringKind.Carrier : SemiringKind → Type
  | .rat => Rat
  | .int => Int
  | .bv w => BitVec w
  | .tropMax => Option Int


/-- `LoopSummary.SemiringOps` for each `SemiringKind`. -/
def SemiringKind.ops : (k : SemiringKind) → SemiringOps k.Carrier
  | .rat => ratSemiringOps
  | .int => intSemiringOps
  | .bv w => bvSemiringOps w
  | .tropMax => tropMaxSemiringOps


/-- Verified `SemiringLaw` witness for every `SemiringKind`. -/
theorem SemiringKind.law : (k : SemiringKind) → SemiringLaw k.ops
  | .rat => ratSemiringLaw
  | .int => intSemiringLaw
  | .bv w => bvSemiringLaw w
  | .tropMax => tropMaxSemiringLaw


/-- Verified additive commutativity witness for every `SemiringKind`. -/
theorem SemiringKind.add_comm : (k : SemiringKind) →
    ∀ a b : k.Carrier, k.ops.add a b = k.ops.add b a
  | .rat => ratSemiring_add_comm
  | .int => intSemiring_add_comm
  | .bv w => bvSemiring_add_comm w
  | .tropMax => tropMaxSemiring_add_comm


/-! ## Arbitrary-length list chunking & `k`-way unrolled + tail affine loop machine -/


/-- Partition an arbitrary list `xs` into contiguous chunks of size `k` (with a trailing chunk of
size `xs.length % k` when `k ∤ xs.length`). Total, zero `partial def`. -/
def chunkList {α : Type} (k : Nat) : List α → List (List α)
  | [] => []
  | x :: xs =>
    if k == 0 then [x :: xs]
    else (x :: xs).take k :: chunkList k ((x :: xs).drop k)
termination_by xs => xs.length
decreasing_by
  have hk : k ≠ 0 := by intro h; simp [h] at *
  simp only [List.length_drop, List.length_cons]
  omega


/-- **Chunk reconstruction**: flattening `chunkList k xs` recovers `xs` identically for ALL lists
`xs` (and thus ALL trip counts `n = xs.length`). -/
theorem chunkList_flatten {α : Type} (k : Nat) :
    ∀ xs : List α, (chunkList k xs).flatten = xs
  | [] => by simp [chunkList]
  | x :: xs => by
    unfold chunkList
    split
    · simp
    · rename_i hne
      have hk : k ≠ 0 := fun h => hne (beq_iff_eq.mpr h)
      simp only [List.flatten_cons]
      rw [chunkList_flatten k ((x :: xs).drop k), List.take_append_drop]
termination_by xs => xs.length
decreasing_by
  have hk : k ≠ 0 := by intro h; simp [h] at *
  simp only [List.length_drop, List.length_cons]
  omega


/-- `k`-way unrolled + scalar remainder tail transition step on `AffineLoopState`:
* when `k ≤ s.pending.length` (and `0 < k`), consumes `k` steps in ONE transition via
  `applySummary ops (summarizeSteps ops (s.pending.take k)) s.acc`;
* when `0 < s.pending.length < k`, consumes 1 scalar tail step. -/
def unrolledAffineStep {α : Type} (ops : SemiringOps α) (k : Nat)
    (s s' : AffineLoopState α) : Prop :=
  if k ≤ s.pending.length ∧ 0 < k then
    s' = { pending := s.pending.drop k
           acc := applySummary ops (summarizeSteps ops (s.pending.take k)) s.acc }
  else
    affineLoopStep ops s s'


private theorem affineLoop_reachIter_take {α : Type} (ops : SemiringOps α) :
    ∀ (m : Nat) (steps : List (α × α)) (acc : α),
      m ≤ steps.length →
      ReachIter (affineLoopStep ops) affineLoopIn m
        ⟨steps, acc⟩ ⟨steps.drop m, runAffineLoop ops (steps.take m) acc⟩
  | 0, steps, acc, _ => by
    simp [ReachIter, runAffineLoop]
  | m + 1, [], _, hm => by
    simp at hm
  | m + 1, st :: rest, acc, hm => by
    simp only [List.length_cons] at hm
    have hstep : Reach (affineLoopStep ops) affineLoopIn
        (· = ⟨rest, ops.add (ops.mul st.1 acc) st.2⟩) ⟨st :: rest, acc⟩ := by
      refine Reach.one (by simp [affineLoopIn]) ⟨⟨rest, ops.add (ops.mul st.1 acc) st.2⟩,
        st, rest, rfl, rfl⟩ ?_
      intro s' hs'
      exact affineLoopStep_det ops ⟨st :: rest, acc⟩ s' _ (by simp [affineLoopIn]) hs'
        ⟨st, rest, rfl, rfl⟩
    refine ⟨⟨rest, ops.add (ops.mul st.1 acc) st.2⟩, hstep, ?_⟩
    simpa [List.take_succ_cons, List.drop_succ_cons, runAffineLoop] using
      affineLoop_reachIter_take ops m rest (ops.add (ops.mul st.1 acc) st.2) (by omega)


/-- **Universal `∀ n : Nat` unroll+tail equivalence** directly proved via
`RelSim.pairedLoop_unroll_with_tail`: for ANY `SemiringLaw ops`, ANY unroll factor `k > 0`, ANY
trip count `n : Nat`, ANY `steps` of length `n`, and ANY initial accumulator `init`, the 1-step
baseline loop and the `k`-way unrolled + scalar tail loop reach finished states with identical
accumulators. -/
theorem unrolledAffine_equiv_all_n {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (k : Nat) (hk : 0 < k) (n : Nat) (steps : List (α × α)) (init : α)
    (hlen : steps.length = n) :
    ∃ l' r',
      Reach (affineLoopStep ops) affineLoopIn (· = l') ⟨steps, init⟩ ∧
      Reach (unrolledAffineStep ops k) affineLoopIn (· = r') ⟨steps, init⟩ ∧
      l'.pending = [] ∧ r'.pending = [] ∧ l'.acc = r'.acc := by
  let inv : Nat → AffineLoopState α → AffineLoopState α → Prop :=
    fun rem l r =>
      l.pending.length = rem ∧
      r.pending.length ≤ rem ∧
      runAffineLoop ops l.pending l.acc = runAffineLoop ops r.pending r.acc
  have hdropAcc : ∀ (m : Nat) (p : List (α × α)) (a : α),
      runAffineLoop ops (p.drop m) (runAffineLoop ops (p.take m) a) = runAffineLoop ops p a := by
    intro m p a
    rw [← runAffineLoop_append, List.take_append_drop]
  have hUnrollOne : ∀ (p : List (α × α)) (a : α), k ≤ p.length →
      Reach (unrolledAffineStep ops k) affineLoopIn
        (· = ⟨p.drop k, runAffineLoop ops (p.take k) a⟩) ⟨p, a⟩ := by
    intro p a hkle
    have hne : p ≠ [] := by intro h; simp [h] at hkle; omega
    have hsum : applySummary ops (summarizeSteps ops (p.take k)) a =
        runAffineLoop ops (p.take k) a := (runAffineLoop_eq_summary law (p.take k) a).symm
    refine Reach.one hne ⟨⟨p.drop k, runAffineLoop ops (p.take k) a⟩, by
      unfold unrolledAffineStep
      simp only [hkle, hk, and_self, ↓reduceIte, hsum]⟩ ?_
    intro s' hs'
    unfold unrolledAffineStep at hs'
    simp only [hkle, hk, and_self, ↓reduceIte, hsum] at hs'
    exact hs'
  have hDrainTail : ∀ (p : List (α × α)) (a : α), p.length < k →
      Reach (unrolledAffineStep ops k) affineLoopIn
        (· = ⟨[], runAffineLoop ops p a⟩) ⟨p, a⟩ := by
    intro p
    induction p with
    | nil =>
      intro a _
      exact .done rfl
    | cons st rest ih =>
      intro a hlt
      simp only [List.length_cons] at hlt
      let nextSt : AffineLoopState α := ⟨rest, ops.add (ops.mul st.1 a) st.2⟩
      have hnotGe : ¬ (k ≤ (st :: rest).length ∧ 0 < k) := by
        simp only [List.length_cons]; omega
      have h1 : Reach (unrolledAffineStep ops k) affineLoopIn (· = nextSt) ⟨st :: rest, a⟩ := by
        refine Reach.one (by simp [affineLoopIn]) ⟨nextSt, by
          unfold unrolledAffineStep
          simp only [hnotGe, ↓reduceIte]
          exact ⟨st, rest, rfl, rfl⟩⟩ ?_
        intro s' hs'
        unfold unrolledAffineStep at hs'
        simp only [hnotGe, ↓reduceIte] at hs'
        exact affineLoopStep_det ops ⟨st :: rest, a⟩ s' nextSt (by simp [affineLoopIn]) hs'
          ⟨st, rest, rfl, rfl⟩
      have hrest := ih (ops.add (ops.mul st.1 a) st.2) (by omega)
      exact h1.trans (fun _ eq => by simpa [eq, nextSt, runAffineLoop] using hrest)
  have hunroll : ∀ m l r, inv (m + k) l r →
      ∃ l' r',
        ReachIter (affineLoopStep ops) affineLoopIn k l l' ∧
        Reach (unrolledAffineStep ops k) affineLoopIn (· = r') r ∧
        inv m l' r' := by
    rintro m ⟨lp, la⟩ ⟨rp, ra⟩ ⟨hlLen, hrLe, hAcc⟩
    dsimp only at hlLen hrLe hAcc
    have hL : ReachIter (affineLoopStep ops) affineLoopIn k ⟨lp, la⟩
        ⟨lp.drop k, runAffineLoop ops (lp.take k) la⟩ :=
      affineLoop_reachIter_take ops k lp la (by omega)
    by_cases hrGe : k ≤ rp.length
    · refine ⟨⟨lp.drop k, runAffineLoop ops (lp.take k) la⟩,
        ⟨rp.drop k, runAffineLoop ops (rp.take k) ra⟩, hL, hUnrollOne rp ra hrGe, ?_⟩
      refine ⟨by simp [hlLen], by simp; omega, ?_⟩
      rw [hdropAcc, hdropAcc, hAcc]
    · have hrLt : rp.length < k := by omega
      refine ⟨⟨lp.drop k, runAffineLoop ops (lp.take k) la⟩,
        ⟨[], runAffineLoop ops rp ra⟩, hL, hDrainTail rp ra hrLt, ?_⟩
      refine ⟨by simp [hlLen], by simp, ?_⟩
      rw [hdropAcc, hAcc]
      rfl
  have htail : ∀ m l r, m < k → inv (m + 1) l r →
      ∃ l' r',
        Reach (affineLoopStep ops) affineLoopIn (· = l') l ∧
        Reach (unrolledAffineStep ops k) affineLoopIn (· = r') r ∧
        inv m l' r' := by
    rintro m ⟨lp, la⟩ ⟨rp, ra⟩ hlt ⟨hlLen, hrLe, hAcc⟩
    dsimp only at hlLen hrLe hAcc
    cases lp with
    | nil => simp at hlLen
    | cons st rest =>
      simp only [List.length_cons] at hlLen
      let nextL : AffineLoopState α := ⟨rest, ops.add (ops.mul st.1 la) st.2⟩
      have hL : Reach (affineLoopStep ops) affineLoopIn (· = nextL) ⟨st :: rest, la⟩ := by
        refine Reach.one (by simp [affineLoopIn]) ⟨nextL, st, rest, rfl, rfl⟩ ?_
        intro s' hs'
        exact affineLoopStep_det ops ⟨st :: rest, la⟩ s' nextL (by simp [affineLoopIn]) hs'
          ⟨st, rest, rfl, rfl⟩
      have hAccL : runAffineLoop ops nextL.pending nextL.acc = runAffineLoop ops (st :: rest) la := rfl
      by_cases hrGe : k ≤ rp.length
      · refine ⟨nextL, ⟨rp.drop k, runAffineLoop ops (rp.take k) ra⟩, hL, hUnrollOne rp ra hrGe, ?_⟩
        refine ⟨by dsimp [nextL]; omega, by simp; omega, ?_⟩
        rw [hAccL, hdropAcc, hAcc]
      · have hrLt : rp.length < k := by omega
        refine ⟨nextL, ⟨[], runAffineLoop ops rp ra⟩, hL, hDrainTail rp ra hrLt, ?_⟩
        refine ⟨by dsimp [nextL]; omega, by simp, ?_⟩
        rw [hAccL, hAcc]
        rfl
  obtain ⟨l', r', hL, hR, hlLen0, hrLe0, hAcc0⟩ :=
    pairedLoop_unroll_with_tail k hk inv hunroll htail n ⟨steps, init⟩ ⟨steps, init⟩
      ⟨hlen, Nat.le_of_eq hlen, rfl⟩
  have hnilL : l'.pending = [] := List.eq_nil_of_length_eq_zero hlLen0
  have hnilR : r'.pending = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnilL, hnilR] at hAcc0
  exact ⟨l', r', hL, hR, hnilL, hnilR, hAcc0⟩


/-- **Universal `RegionRefines` for `chunkList`**: lifts `RelSim.affineLoop_chunks_regionRefines`
to any flat loop partitioned by `chunkList k` (for ALL trip counts `n = steps.length`). -/
theorem affineLoop_chunkList_regionRefines {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (k : Nat) :
    RegionRefines (tiledAffineStepL ops) (tiledAffineStepR ops) tiledAffineIn tiledAffineIn
      { Rin := fun l r => ∃ steps x, l = .flat steps x ∧ r = .tiled (chunkList k steps) x
        Rout := fun _ _ l r => l.getAcc = r.getAcc } := by
  have hbase := affineLoop_chunks_regionRefines law
  rintro s t ⟨steps, x, rfl, rfl⟩
  have hflat : (chunkList k steps).flatten = steps := chunkList_flatten k steps
  exact hbase (.flat steps x) (.tiled (chunkList k steps) x) ⟨chunkList k steps, x, by rw [hflat], rfl⟩


/-! ## Parameterized bijections (`transposeBijection`, `tileOrderBijection`) -/


/-- Exact 2D loop-interchange transpose bijection `Fin (rows * cols) ≃ Fin (rows * cols)` mapping
row-major index `i * cols + j` to column-major index `j * rows + i` for ALL `rows, cols : Nat`. -/
def transposeBijection (rows cols : Nat) : IterBijection (rows * cols) where
  rank k :=
    ⟨(k.val % cols) * rows + k.val / cols, by
      have hk := k.isLt
      have hcols : 0 < cols := by
        cases cols with
        | zero => simp at hk
        | succ _ => omega
      have hmod : k.val % cols < cols := Nat.mod_lt k.val hcols
      have hkComm : k.val < cols * rows := by rw [Nat.mul_comm cols rows]; exact hk
      have hdiv : k.val / cols < rows := Nat.div_lt_of_lt_mul hkComm
      have hle : (k.val % cols + 1) * rows ≤ cols * rows := Nat.mul_le_mul_right rows hmod
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm cols rows] at hle
      omega⟩
  inv k :=
    ⟨(k.val % rows) * cols + k.val / rows, by
      have hk := k.isLt
      have hrows : 0 < rows := by
        cases rows with
        | zero => simp at hk
        | succ _ => omega
      have hmod : k.val % rows < rows := Nat.mod_lt k.val hrows
      have hdiv : k.val / rows < cols := Nat.div_lt_of_lt_mul hk
      have hle : (k.val % rows + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols hmod
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    have hk := k.isLt
    have hrows : 0 < rows := by
      cases rows with
      | zero => simp at hk
      | succ _ => omega
    have hcols : 0 < cols := by
      cases cols with
      | zero => simp at hk
      | succ _ => omega
    have hkComm : k.val < cols * rows := by rw [Nat.mul_comm cols rows]; exact hk
    have hdivLt : k.val / cols < rows := Nat.div_lt_of_lt_mul hkComm
    have hmod_eq : ((k.val % cols) * rows + k.val / cols) % rows = k.val / cols := by
      rw [Nat.mul_comm (k.val % cols) rows, Nat.mul_add_mod, Nat.mod_eq_of_lt hdivLt]
    have hdiv_eq : ((k.val % cols) * rows + k.val / cols) / rows = k.val % cols := by
      rw [Nat.mul_comm (k.val % cols) rows, Nat.mul_add_div hrows, Nat.div_eq_of_lt hdivLt, Nat.add_zero]
    rw [hmod_eq, hdiv_eq]
    have hdm := Nat.div_add_mod k.val cols
    rw [Nat.mul_comm] at hdm
    exact hdm
  right_inv k := by
    apply Fin.ext
    dsimp only
    have hk := k.isLt
    have hrows : 0 < rows := by
      cases rows with
      | zero => simp at hk
      | succ _ => omega
    have hcols : 0 < cols := by
      cases cols with
      | zero => simp at hk
      | succ _ => omega
    have hdivLt : k.val / rows < cols := Nat.div_lt_of_lt_mul hk
    have hmod_eq : ((k.val % rows) * cols + k.val / rows) % cols = k.val / rows := by
      rw [Nat.mul_comm (k.val % rows) cols, Nat.mul_add_mod, Nat.mod_eq_of_lt hdivLt]
    have hdiv_eq : ((k.val % rows) * cols + k.val / rows) / cols = k.val % rows := by
      rw [Nat.mul_comm (k.val % rows) cols, Nat.mul_add_div hcols, Nat.div_eq_of_lt hdivLt, Nat.add_zero]
    rw [hmod_eq, hdiv_eq]
    have hdm := Nat.div_add_mod k.val rows
    rw [Nat.mul_comm] at hdm
    exact hdm


/-- Arbitrary-`N` strip-mine / tiled-lane bijection `Fin n ≃ Fin n` for ANY `n : Nat` and ANY
`tileSize > 0` (including non-multiple trip counts `tileSize ∤ n`):
* on the full-tile prefix `[0, (n / tileSize) * tileSize)`, transposes `(tileIdx, lane) ↔ (lane, tileIdx)`;
* on the remainder tail `[(n / tileSize) * tileSize, n)`, acts as the identity. -/
def tileOrderBijection (n tileSize : Nat) (hT : 0 < tileSize) : IterBijection n :=
  let q := n / tileSize
  let full := q * tileSize
  have hfullLe : full ≤ n := by
    have hdm := Nat.div_add_mod n tileSize
    have : q * tileSize = tileSize * (n / tileSize) := Nat.mul_comm q tileSize
    omega
  { rank := fun k =>
      if hlt : k.val < full then
        ⟨(k.val % tileSize) * q + k.val / tileSize, by
          have hmod : k.val % tileSize < tileSize := Nat.mod_lt k.val hT
          have hdiv : k.val / tileSize < q :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
          have hle : (k.val % tileSize + 1) * q ≤ tileSize * q := Nat.mul_le_mul_right q hmod
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm tileSize q] at hle
          omega⟩
      else k
    inv := fun k =>
      if hlt : k.val < full then
        ⟨(k.val % q) * tileSize + k.val / q, by
          have hqPos : 0 < q := by
            by_cases hq : q = 0
            · simp [full, hq] at hlt
            · exact Nat.pos_of_ne_zero hq
          have hmod : k.val % q < q := Nat.mod_lt k.val hqPos
          have hdiv : k.val / q < tileSize := Nat.div_lt_of_lt_mul hlt
          have hle : (k.val % q + 1) * tileSize ≤ q * tileSize :=
            Nat.mul_le_mul_right tileSize hmod
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega⟩
      else k
    left_inv := fun k => by
      apply Fin.ext
      split
      · rename_i hlt
        have hqPos : 0 < q := by
          by_cases hq : q = 0
          · simp [full, hq] at hlt
          · exact Nat.pos_of_ne_zero hq
        have hmod : k.val % tileSize < tileSize := Nat.mod_lt k.val hT
        have hdiv : k.val / tileSize < q :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
        have hvalLt : (k.val % tileSize) * q + k.val / tileSize < full := by
          have hle : (k.val % tileSize + 1) * q ≤ tileSize * q := Nat.mul_le_mul_right q hmod
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm tileSize q] at hle
          omega
        simp only [hvalLt, ↓reduceDIte]
        have hm : ((k.val % tileSize) * q + k.val / tileSize) % q = k.val / tileSize := by
          rw [Nat.mul_comm (k.val % tileSize) q, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv]
        have hd : ((k.val % tileSize) * q + k.val / tileSize) / q = k.val % tileSize := by
          rw [Nat.mul_comm (k.val % tileSize) q, Nat.mul_add_div hqPos, Nat.div_eq_of_lt hdiv,
            Nat.add_zero]
        rw [hm, hd]
        have hdm := Nat.div_add_mod k.val tileSize
        rw [Nat.mul_comm] at hdm
        exact hdm
      · rfl
    right_inv := fun k => by
      apply Fin.ext
      split
      · rename_i hlt
        have hqPos : 0 < q := by
          by_cases hq : q = 0
          · simp [full, hq] at hlt
          · exact Nat.pos_of_ne_zero hq
        have hmod : k.val % q < q := Nat.mod_lt k.val hqPos
        have hdiv : k.val / q < tileSize := Nat.div_lt_of_lt_mul hlt
        have hvalLt : (k.val % q) * tileSize + k.val / q < full := by
          have hle : (k.val % q + 1) * tileSize ≤ q * tileSize :=
            Nat.mul_le_mul_right tileSize hmod
          rw [Nat.add_mul, Nat.one_mul] at hle
          omega
        simp only [hvalLt, ↓reduceDIte]
        have hm : ((k.val % q) * tileSize + k.val / q) % tileSize = k.val / q := by
          rw [Nat.mul_comm (k.val % q) tileSize, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv]
        have hd : ((k.val % q) * tileSize + k.val / q) / tileSize = k.val % q := by
          rw [Nat.mul_comm (k.val % q) tileSize, Nat.mul_add_div hT, Nat.div_eq_of_lt hdiv,
            Nat.add_zero]
        rw [hm, hd]
        have hdm := Nat.div_add_mod k.val q
        rw [Nat.mul_comm] at hdm
        exact hdm
      · rfl }


/-! ## Parameterized-`N` certificate (`ParamNCert`), semantic contract (`ParamNSafe`), and checker -/


/-- Disjoint-write rebasing commutativity over a declared list of memory byte spans
(bridging `SweepDisjoint.allDisjointSweep` to `RelSim.sweepDisjoint_rebaseMem_comm`). -/
def SpansCommute (spans : List SpanItem) : Prop :=
  ∀ (B : Type) (s1 s2 : SpanItem),
    s1 ∈ spans → s2 ∈ spans →
    s1.owner ≠ s2.owner → (s1.isWrite = true ∨ s2.isWrite = true) →
    ∀ (f1 f2 : MapFrame (Nat × Nat) B),
      f1.InZone (spanZone s1) → f2.InZone (spanZone s2) →
      ∀ (base : (Nat × Nat) → B),
        rebaseMem f2 (rebaseMem f1 base) = rebaseMem f1 (rebaseMem f2 base)


theorem spansCommute_of_allDisjointSweep {spans : List SpanItem}
    (h : allDisjointSweep spans = true) : SpansCommute spans :=
  fun _ _ _ h1 h2 hne hw _ _ hf1 hf2 base =>
    sweepDisjoint_rebaseMem_comm h h1 h2 hne hw hf1 hf2 base


/-- Universal `∀ n : Nat` semantic soundness contract guaranteed by a verified `ParamNCert`. -/
def ParamNSafe : ParamNCert → Prop
  | .unroll factor sr =>
    0 < factor ∧
    (∀ (n : Nat) (steps : List (sr.Carrier × sr.Carrier)) (init : sr.Carrier),
      steps.length = n →
      ∃ l' r',
        Reach (affineLoopStep sr.ops) affineLoopIn (· = l') ⟨steps, init⟩ ∧
        Reach (unrolledAffineStep sr.ops factor) affineLoopIn (· = r') ⟨steps, init⟩ ∧
        l'.pending = [] ∧ r'.pending = [] ∧ l'.acc = r'.acc) ∧
    RegionRefines (tiledAffineStepL sr.ops) (tiledAffineStepR sr.ops) tiledAffineIn tiledAffineIn
      { Rin := fun l r => ∃ steps x, l = .flat steps x ∧ r = .tiled (chunkList factor steps) x
        Rout := fun _ _ l r => l.getAcc = r.getAcc }
  | .interchange dimOuter dimInner sr writeSpans =>
    0 < dimOuter ∧ 0 < dimInner ∧
    (∀ (n : Nat) (A B : Type) [DecidableEq A]
        (frames : Fin (n * dimInner) → MapFrame A B) (cells : Fin (n * dimInner) → A → Prop),
        (∀ i, (frames i).InZone (cells i)) → DisjointCells cells →
        ∀ m : A → B,
          runFin (fun i mem => rebaseMem (frames i) mem) m =
            runFin (fun i mem => rebaseMem (frames ((transposeBijection n dimInner).rank i)) mem) m) ∧
    (∀ (n : Nat) (term : Fin (n * dimInner) → sr.Carrier) (init : sr.Carrier),
        reduceFin sr.ops term init =
          reduceFin sr.ops (fun i => term ((transposeBijection n dimInner).rank i)) init) ∧
    (∀ (term : Fin (dimOuter * dimInner) → sr.Carrier) (init : sr.Carrier),
        reduceFin sr.ops term init =
          reduceFin sr.ops (fun i => term ((transposeBijection dimOuter dimInner).rank i)) init) ∧
    SpansCommute writeSpans
  | .tile tileSize sr writeSpans =>
    ∃ hT : 0 < tileSize,
      (∀ (n : Nat) (A B : Type) [DecidableEq A]
          (frames : Fin n → MapFrame A B) (cells : Fin n → A → Prop),
          (∀ i, (frames i).InZone (cells i)) → DisjointCells cells →
          ∀ m : A → B,
            runFin (fun i mem => rebaseMem (frames i) mem) m =
              runFin (fun i mem => rebaseMem (frames ((tileOrderBijection n tileSize hT).rank i)) mem) m) ∧
      (∀ (n : Nat) (term : Fin n → sr.Carrier) (init : sr.Carrier),
          reduceFin sr.ops term init =
            reduceFin sr.ops (fun i => term ((tileOrderBijection n tileSize hT).rank i)) init) ∧
      RegionRefines (tiledAffineStepL sr.ops) (tiledAffineStepR sr.ops) tiledAffineIn tiledAffineIn
        { Rin := fun l r => ∃ steps x, l = .flat steps x ∧ r = .tiled (chunkList tileSize steps) x
          Rout := fun _ _ l r => l.getAcc = r.getAcc } ∧
      SpansCommute writeSpans
  | .pingPong unroll2 slots stageSpans =>
    slots = 2 ∧
    (∀ k : Nat, k % 2 ≠ (k + 1) % 2) ∧
    (∀ (T Acc : Type) (loadTile : Nat → T) (consume : Acc → T → Acc),
      if unroll2 then
        RegionRefines (ppSeqStep loadTile consume) (ppPipeUnrolled2Step loadTile consume)
          ppMachineIn ppMachineIn
          { Rin := fun l r => ∃ n init st, l = .seq false n init ∧ r = .pp false n st ∧ st.acc = init
            Rout := fun _ _ l r => ppMachineAcc l = ppMachineAcc r } ∧
        (∀ (init : Acc) (n : Nat),
          (runPingPongUnrolled2 loadTile consume init n).acc = runSequential loadTile consume init n)
      else
        RegionRefines (ppSeqStep loadTile consume) (ppPipeStep loadTile consume)
          ppMachineIn ppMachineIn
          { Rin := fun l r => ∃ done n init st, l = .seq done n init ∧ r = .pp done n st ∧ st.acc = init
            Rout := fun _ _ l r => ppMachineAcc l = ppMachineAcc r } ∧
        (∀ (init : Acc) (n : Nat),
          (runPingPong loadTile consume init n).acc = runSequential loadTile consume init n)) ∧
    SpansCommute stageSpans



/-- **Headline soundness theorem (`checkParamNCert_sound`)**:
if `checkParamNCert cert = true`, then `ParamNSafe cert` holds — universally for ALL `n : Nat` —
dispatched directly to `pairedLoop_unroll_with_tail`, `affineLoop_chunks_regionRefines`,
`iterBijection_mapFrame_equiv`, `iterBijection_reduce_equiv`, `sweepDisjoint_rebaseMem_comm`,
`pingPong_regionRefines`, and `pingPongUnrolled2_regionRefines`. -/
theorem checkParamNCert_sound {cert : ParamNCert} (hchk : checkParamNCert cert = true) :
    ParamNSafe cert := by
  cases cert with
  | unroll factor sr =>
    simp only [checkParamNCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hpos, _⟩
    refine ⟨hpos, ?_, affineLoop_chunkList_regionRefines sr.law factor⟩
    intro n steps init hlen
    exact unrolledAffine_equiv_all_n sr.law factor hpos n steps init hlen
  | interchange dimOuter dimInner sr writeSpans =>
    simp only [checkParamNCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hO, hI⟩, _⟩, hsweep⟩
    refine ⟨hO, hI, ?_, ?_, ?_, spansCommute_of_allDisjointSweep hsweep⟩
    · intro n A B _ frames cells hin hd m
      exact iterBijection_mapFrame_equiv frames cells hin hd (transposeBijection n dimInner) m
    · intro n term init
      exact (iterBijection_reduce_equiv sr.law sr.add_comm term (transposeBijection n dimInner) init).1
    · intro term init
      exact (iterBijection_reduce_equiv sr.law sr.add_comm term (transposeBijection dimOuter dimInner) init).1
  | tile tileSize sr writeSpans =>
    simp only [checkParamNCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hT, _⟩, hsweep⟩
    refine ⟨hT, ?_, ?_, affineLoop_chunkList_regionRefines sr.law tileSize,
      spansCommute_of_allDisjointSweep hsweep⟩
    · intro n A B _ frames cells hin hd m
      exact iterBijection_mapFrame_equiv frames cells hin hd (tileOrderBijection n tileSize hT) m
    · intro n term init
      exact (iterBijection_reduce_equiv sr.law sr.add_comm term (tileOrderBijection n tileSize hT) init).1
  | pingPong unroll2 slots stageSpans =>
    simp only [checkParamNCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hslots, hsweep⟩
    refine ⟨hslots, pingPong_disjoint_slots, ?_, spansCommute_of_allDisjointSweep hsweep⟩
    intro T Acc loadTile consume
    cases unroll2 with
    | true =>
      exact ⟨pingPongUnrolled2_regionRefines loadTile consume,
        pingPongUnrolled2_parity_equiv loadTile consume⟩
    | false =>
      exact ⟨pingPong_regionRefines loadTile consume,
        pingPong_parity_equiv loadTile consume⟩


/-! ## JSON serialization & parsing (`ParamNCert.toJson`, `ParamNCert.ofJson?`) -/


end AIRLean.Prove.RelSimCheck
