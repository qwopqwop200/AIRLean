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


private theorem affineLoop_step_reach {α : Type} (ops : SemiringOps α)
    (st : α × α) (rest : List (α × α)) (acc : α) :
    Reach (affineLoopStep ops) affineLoopIn
      (· = ⟨rest, ops.add (ops.mul st.1 acc) st.2⟩) ⟨st :: rest, acc⟩ :=
  Reach.one (by simp [affineLoopIn]) ⟨_, st, rest, rfl, rfl⟩ fun s' hs' =>
    affineLoopStep_det ops ⟨st :: rest, acc⟩ s' _ (by simp [affineLoopIn]) hs' ⟨st, rest, rfl, rfl⟩

private theorem affineLoop_reachIter_take {α : Type} (ops : SemiringOps α) :
    ∀ (m : Nat) (steps : List (α × α)) (acc : α),
      m ≤ steps.length →
      ReachIter (affineLoopStep ops) affineLoopIn m
        ⟨steps, acc⟩ ⟨steps.drop m, runAffineLoop ops (steps.take m) acc⟩
  | 0, steps, acc, _ => by simp [ReachIter, runAffineLoop]
  | _ + 1, [], _, hm => by simp at hm
  | m + 1, st :: rest, acc, hm => by
    simp only [List.length_cons] at hm
    refine ⟨_, affineLoop_step_reach ops st rest acc, ?_⟩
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
  let inv : Nat → AffineLoopState α → AffineLoopState α → Prop := fun rem l r =>
    l.pending.length = rem ∧ r.pending.length ≤ rem ∧
    runAffineLoop ops l.pending l.acc = runAffineLoop ops r.pending r.acc
  have hdropAcc : ∀ (m : Nat) (p : List (α × α)) (a : α),
      runAffineLoop ops (p.drop m) (runAffineLoop ops (p.take m) a) = runAffineLoop ops p a :=
    fun m p a => by rw [← runAffineLoop_append, List.take_append_drop]
  have hUnrollOne : ∀ (p : List (α × α)) (a : α), k ≤ p.length →
      Reach (unrolledAffineStep ops k) affineLoopIn
        (· = ⟨p.drop k, runAffineLoop ops (p.take k) a⟩) ⟨p, a⟩ := fun p a hkle => by
    have hne : p ≠ [] := fun h => by simp [h] at hkle; omega
    have hsum : applySummary ops (summarizeSteps ops (p.take k)) a = runAffineLoop ops (p.take k) a :=
      (runAffineLoop_eq_summary law (p.take k) a).symm
    refine Reach.one hne ⟨⟨p.drop k, runAffineLoop ops (p.take k) a⟩,
      by simp [unrolledAffineStep, hkle, hk, hsum]⟩ fun s' hs' => by
      simpa [unrolledAffineStep, hkle, hk, hsum] using hs'
  have hDrainTail : ∀ (p : List (α × α)) (a : α), p.length < k →
      Reach (unrolledAffineStep ops k) affineLoopIn (· = ⟨[], runAffineLoop ops p a⟩) ⟨p, a⟩ := by
    intro p; induction p with
    | nil => intro _ _; exact .done rfl
    | cons st rest ih =>
      intro a hlt
      have hnotGe : ¬ (k ≤ (st :: rest).length ∧ 0 < k) := by simp only [List.length_cons] at hlt ⊢; omega
      have h1 : Reach (unrolledAffineStep ops k) affineLoopIn
          (· = ⟨rest, ops.add (ops.mul st.1 a) st.2⟩) ⟨st :: rest, a⟩ :=
        Reach.one (by simp [affineLoopIn]) ⟨⟨rest, ops.add (ops.mul st.1 a) st.2⟩, by
          unfold unrolledAffineStep; simp only [hnotGe, ↓reduceIte]; exact ⟨st, rest, rfl, rfl⟩⟩
          fun s' hs' => by
            simp only [unrolledAffineStep, hnotGe, ↓reduceIte] at hs'
            exact affineLoopStep_det ops ⟨st :: rest, a⟩ s' _ (by simp [affineLoopIn]) hs' ⟨st, rest, rfl, rfl⟩
      exact h1.trans fun _ eq => by simpa [eq, runAffineLoop] using ih _ (by simp at hlt; omega)
  have hAdvanceR : ∀ (m : Nat) (rp : List (α × α)) (ra : α), rp.length ≤ m + k →
      ∃ r', Reach (unrolledAffineStep ops k) affineLoopIn (· = r') ⟨rp, ra⟩ ∧
        r'.pending.length ≤ m ∧ runAffineLoop ops r'.pending r'.acc = runAffineLoop ops rp ra := by
    intro m rp ra hrLe
    by_cases hrGe : k ≤ rp.length
    · exact ⟨⟨rp.drop k, runAffineLoop ops (rp.take k) ra⟩, hUnrollOne rp ra hrGe,
        by simp; omega, hdropAcc k rp ra⟩
    · exact ⟨⟨[], runAffineLoop ops rp ra⟩, hDrainTail rp ra (by omega), by simp, rfl⟩
  have hunroll : ∀ m l r, inv (m + k) l r →
      ∃ l' r', ReachIter (affineLoopStep ops) affineLoopIn k l l' ∧
        Reach (unrolledAffineStep ops k) affineLoopIn (· = r') r ∧ inv m l' r' := by
    rintro m ⟨lp, la⟩ ⟨rp, ra⟩ ⟨hlLen, hrLe, hAcc⟩
    dsimp only at hlLen hrLe hAcc
    obtain ⟨r', hR, hrLen, hrAcc⟩ := hAdvanceR m rp ra hrLe
    exact ⟨⟨lp.drop k, runAffineLoop ops (lp.take k) la⟩, r',
      affineLoop_reachIter_take ops k lp la (by omega), hR,
      by simp [hlLen], hrLen, by rw [hdropAcc, hAcc, hrAcc]⟩
  have htail : ∀ m l r, m < k → inv (m + 1) l r →
      ∃ l' r', Reach (affineLoopStep ops) affineLoopIn (· = l') l ∧
        Reach (unrolledAffineStep ops k) affineLoopIn (· = r') r ∧ inv m l' r' := by
    rintro m ⟨lp, la⟩ ⟨rp, ra⟩ hlt ⟨hlLen, hrLe, hAcc⟩
    dsimp only at hlLen hrLe hAcc
    cases lp with
    | nil => simp at hlLen
    | cons st rest =>
      simp only [List.length_cons] at hlLen
      obtain ⟨r', hR, hrLen, hrAcc⟩ := hAdvanceR m rp ra (by omega)
      exact ⟨⟨rest, ops.add (ops.mul st.1 la) st.2⟩, r',
        affineLoop_step_reach ops st rest la, hR,
        by dsimp only; omega, hrLen, by rw [← hrAcc] at hAcc; exact hAcc⟩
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


private def swapCoord (a b k : Nat) : Nat := (k % b) * a + k / b

private theorem swapCoord_lt {a b k : Nat} (hk : k < a * b) : swapCoord a b k < a * b := by
  have hb : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk)
  have hdiv : k / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
  have hle : (k % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a (Nat.mod_lt k hb)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b a] at hle
  unfold swapCoord; omega

private theorem swapCoord_inv {a b k : Nat} (hk : k < a * b) :
    swapCoord b a (swapCoord a b k) = k := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hk)
  have hdiv : k / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
  unfold swapCoord
  rw [Nat.mul_comm (k % b) a, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiv,
    Nat.mul_add_div ha, Nat.div_eq_of_lt hdiv, Nat.add_zero, Nat.mul_comm]
  exact Nat.div_add_mod k b

private def prefixBijection {m n : Nat} (b : IterBijection m) (hmn : m ≤ n) : IterBijection n where
  rank k := if h : k.val < m then ⟨(b.rank ⟨k.val, h⟩).val, Nat.lt_of_lt_of_le (b.rank _).isLt hmn⟩ else k
  inv k := if h : k.val < m then ⟨(b.inv ⟨k.val, h⟩).val, Nat.lt_of_lt_of_le (b.inv _).isLt hmn⟩ else k
  left_inv k := by
    apply Fin.ext; split
    · rename_i h; simp only [(b.rank ⟨k.val, h⟩).isLt, ↓reduceDIte]; exact congrArg Fin.val (b.left_inv ⟨k.val, h⟩)
    · rfl
  right_inv k := by
    apply Fin.ext; split
    · rename_i h; simp only [(b.inv ⟨k.val, h⟩).isLt, ↓reduceDIte]; exact congrArg Fin.val (b.right_inv ⟨k.val, h⟩)
    · rfl

/-- Exact 2D loop-interchange transpose bijection `Fin (rows * cols) ≃ Fin (rows * cols)` mapping
row-major index `i * cols + j` to column-major index `j * rows + i` for ALL `rows, cols : Nat`. -/
def transposeBijection (rows cols : Nat) : IterBijection (rows * cols) where
  rank k := ⟨swapCoord rows cols k.val, swapCoord_lt k.isLt⟩
  inv k := ⟨swapCoord cols rows k.val,
    Nat.lt_of_lt_of_eq (swapCoord_lt (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm rows cols))) (Nat.mul_comm cols rows)⟩
  left_inv k := Fin.ext (swapCoord_inv k.isLt)
  right_inv k := Fin.ext (swapCoord_inv (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm rows cols)))


/-- Arbitrary-`N` strip-mine / tiled-lane bijection `Fin n ≃ Fin n` for ANY `n : Nat` and ANY
`tileSize > 0` (including non-multiple trip counts `tileSize ∤ n`):
* on the full-tile prefix `[0, (n / tileSize) * tileSize)`, transposes `(tileIdx, lane) ↔ (lane, tileIdx)`;
* on the remainder tail `[(n / tileSize) * tileSize, n)`, acts as the identity. -/
def tileOrderBijection (n tileSize : Nat) (_hT : 0 < tileSize) : IterBijection n :=
  prefixBijection (transposeBijection (n / tileSize) tileSize) (by
    have := Nat.div_add_mod n tileSize; rw [Nat.mul_comm] at this; omega)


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
