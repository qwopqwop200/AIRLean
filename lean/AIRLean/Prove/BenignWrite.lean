import AIRLean.Model.BenignRaces
import AIRLean.Prove.DagSem
import AIRLean.Prove.Run

/-!
# Symbolic same-value write-write tolerance (`StoredBytesEquality`)

Extends prove mode's per-interval race check so that two threads concurrently writing the same
byte location are tolerated when their final written byte values are provably equal (`v1 = v2` at
width 8), matching `AIRLean.BenignRaces.final_unique_of_agree`.

* **Fast path**: when `v1 == v2` (identical hash-consed `Dag` node), `benignWriteObl` returns
  `(d, .imm 1)` without adding any DAG nodes or SAT clauses.
* **General path**: builds `(wc1 ∧ wc2) → (v1 =₈ v2)` in the `Dag`.
* **Fail-closed safety**: when either writer's byte value is absent from `TSum.writes`, or for
  any write-read or region-read pair, `benignRaceCheck` requires strict disjointness (`¬(wc1 ∧ c2)`),
  preserving zero false positives.

## Main results
* `benignWriteObl_same_dag` -- identical DAG operands short-circuit to `.imm 1`.
* `benignWriteObl_iff` -- exact semantic characterization `(holds V wc1 → holds V wc2 → v1 =₈ v2)`.
* `benignWriteObl_sound` -- preserves `Dag.Sub` and guarantees `v1.val V 8 = v2.val V 8` whenever
  the obligation and both write guards hold.
* `benignWrite_final_unique` -- bridges directly to `AIRLean.BenignRaces.final_unique_of_agree`:
  when every pair of concurrent writers satisfies `benignWriteObl`, every interleaving ends with
  the exact same final byte memory.
-/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

/-- Symbolic same-value write-write obligation for two writes guarded by `wc1`, `wc2` with
8-bit values `v1`, `v2`:
* Fast path: if `v1 == v2` (identical hash-consed DAG node), returns `(d, .imm 1)` (0 SAT clauses).
* General path: `(wc1 ∧ wc2) → (v1 =₈ v2)`. -/
def benignWriteObl (d : Dag) (wc1 wc2 v1 v2 : Arg) : Dag × Arg :=
  if v1 == v2 then
    (d, .imm 1)
  else
    let (d, both) := d.and1 wc1 wc2
    let (d, eq) := d.eq 8 v1 v2
    d.imp both eq

/-- Map each byte location in `s.writes` to its final symbolic byte expression. -/
def writeValMap (s : TSum) : Std.HashMap Loc Arg :=
  s.writes.foldl (fun m (l, v) => m.insert l v) {}

/-- Accumulator for write-write benign/disjoint checking across threads `0 .. k-1`. -/
structure BenignWWAcc where
  /-- Prior writers `(tid, wcond, writtenByte?)` per byte location. -/
  writers : Std.HashMap Loc (Array (Nat × Arg × Option Arg)) := {}
  /-- Prior writers `(loc, tid, wcond)` per `(space, alloc)` for region write-read checks. -/
  regWriters : Std.HashMap (Nat × Nat) (Array (Loc × Nat × Arg)) := {}
  obls : Array (Arg × String) := #[]

/-- Check one prior writer `(i, gi, vi?)` against thread `j`'s write `(gj, vj?)` at byte `l`.
Uses `benignWriteObl` when both written byte values are known; fails closed to strict disjointness
`¬(gi ∧ gj)` when either value is unknown. -/
def benignWWPair (l : Loc) (j : Nat) (gj : Arg) (vj? : Option Arg)
    (obls : Array (Arg × String)) (w : Nat × Arg × Option Arg) : DM (Array (Arg × String)) := do
  let (i, gi, vi?) := w
  if i == j || gi == .imm 0 || gj == .imm 0 then pure obls
  else
    let msg := s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"
    match vi?, vj? with
    | some vi, some vj =>
      let obl ← dm (fun d => benignWriteObl d gi gj vi vj)
      if obl == .imm 1 then pure obls
      else if obl == .imm 0 then throw msg
      else pure (obls.push (obl, msg))
    | _, _ =>
      if gi == .imm 1 && gj == .imm 1 then throw msg
      else if gj == .imm 1 then
        let ok ← dm (·.not1 gi)
        pure (obls.push (ok, msg))
      else if gi == .imm 1 then
        let ok ← dm (·.not1 gj)
        pure (obls.push (ok, msg))
      else
        let both ← dm (·.and1 gi gj)
        let ok ← dm (·.not1 both)
        pure (obls.push (ok, msg))

/-- Register thread `j`'s writes into `acc`, checking against all earlier threads `< j`. -/
def benignRaceWWThread (ts : Array TSum) (acc : BenignWWAcc) (j : Nat) : DM BenignWWAcc := do
  let s := ts[j]!
  let vmap := writeValMap s
  s.wset.toList.foldlM (fun acc l => do
    let gj := s.wcond.getD l (.imm 0)
    if gj == .imm 0 then pure acc
    else
      let vj? := vmap.get? l
      let prior := acc.writers.getD l #[]
      let obls' ← prior.toList.foldlM (benignWWPair l j gj vj?) acc.obls
      let ws := prior.push (j, gj, vj?)
      let rws := (acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, gj)
      pure { writers := acc.writers.insert l ws,
             regWriters := acc.regWriters.insert (l.space, l.alloc) rws,
             obls := obls' }) acc

/-- Interval race check with symbolic same-value write-write tolerance (`benignWriteObl`) and
strict disjointness (`raceWRCheck`) for every write-read and region-read pair. -/
def benignRaceCheck (ts : Array TSum) : DM (Array (Arg × String)) := do
  let ww ← (List.range ts.size).foldlM (benignRaceWWThread ts) {}
  (List.range ts.size).foldlM (fun obls j => do
    let obls ← ts[j]!.reads.toList.foldlM (fun obls l =>
      (ww.writers.getD l #[]).toList.foldlM (fun obls (i, gi, _) =>
        raceWRCheck l j (ts[j]!.rcond.getD l (.imm 0)) obls (i, gi)) obls) obls
    ts[j]!.regions.toList.foldlM (fun obls (as, al) =>
      (ww.regWriters.getD (as, al) #[]).toList.foldlM (fun obls (l, i, gi) =>
        raceWRCheck l j (.imm 1) obls (i, gi)) obls) obls) ww.obls

/-! ## Soundness proofs -/

/-- **Fast path**: identical hash-consed DAG operands short-circuit to `.imm 1` with zero new nodes. -/
theorem benignWriteObl_same_dag (d : Dag) (wc1 wc2 v1 v2 : Arg) (h : v1 = v2) :
    (benignWriteObl d wc1 wc2 v1 v2).2 = .imm 1 := by
  subst h
  simp [benignWriteObl]

/-- **Exact semantic characterization of `benignWriteObl`**: extends `d` (`Dag.Sub`) and holds
under any consistent valuation `V` iff both writes firing implies equal 8-bit values. -/
theorem benignWriteObl_iff {d d' : Dag} {wc1 wc2 v1 v2 obl : Arg}
    (h : benignWriteObl d wc1 wc2 v1 v2 = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V obl ↔ (holds V wc1 → holds V wc2 → v1.val V 8 = v2.val V 8)) := by
  unfold benignWriteObl at h
  split at h
  · rename_i heq
    simp only [beq_iff_eq] at heq
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst heq
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  · rcases h1 : d.and1 wc1 wc2 with ⟨d1, both⟩
    rw [h1] at h; dsimp only at h
    rcases h2 : d1.eq 8 v1 v2 with ⟨d2, eq⟩
    rw [h2] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := and1_val h1
    obtain ⟨hs2, hv2⟩ := eq_val h2
    obtain ⟨hs3, hv3⟩ := imp_val h
    refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
    rw [hv3 V m0 mf hc, hv1 V m0 mf (hc.mono (hs2.trans hs3)), hv2 V m0 mf (hc.mono hs3)]
    exact ⟨fun himp hwc1 hwc2 => himp ⟨hwc1, hwc2⟩, fun himp ⟨hwc1, hwc2⟩ => himp hwc1 hwc2⟩

/-- **Soundness of `benignWriteObl`**: preserves `Dag.Sub` and implies `v1.val V 8 = v2.val V 8`
whenever the obligation and both write guards hold under a consistent valuation `V`. -/
theorem benignWriteObl_sound {d d' : Dag} {wc1 wc2 v1 v2 obl : Arg}
    (h : benignWriteObl d wc1 wc2 v1 v2 = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      holds V obl → holds V wc1 → holds V wc2 → v1.val V 8 = v2.val V 8 := by
  obtain ⟨hs, hiff⟩ := benignWriteObl_iff h
  exact ⟨hs, fun V m0 mf hc hobl hwc1 hwc2 => (hiff V m0 mf hc).mp hobl hwc1 hwc2⟩

/-! ## Bridge to `AIRLean.BenignRaces.final_unique_of_agree` -/

/-- Thread pair `(t, t')` at byte `i` has a `benignWriteObl` built on some sub-DAG of `dFinal`
that holds under valuation `V`. -/
def PairBenignChecked {T β : Type} (dFinal : Dag) (V : Nat → PBV)
    (wcond wval : T → β → Arg) (t t' : T) (i : β) : Prop :=
  ∃ d0 d1 obl,
    benignWriteObl d0 (wcond t i) (wcond t' i) (wval t i) (wval t' i) = (d1, obl) ∧
    d1.Sub dFinal ∧ holds V obl

/-- **Interleaving invariance under satisfied `benignWriteObl`s**: if `(wcond, wval)` soundly
captures each thread's last-written byte in `tr` under consistent valuation `V` and every distinct
pair of concurrent writers satisfies `benignWriteObl`, then every interleaving `tr'` of `tr` ends
with the exact same byte memory (`AIRLean.BenignRaces.final_unique_of_agree`). -/
theorem benignWrite_final_unique {T β : Type} [DecidableEq T]
    {dFinal : Dag} {V : Nat → PBV} {m0Dag mfDag : Loc → UInt8}
    (hc : dFinal.Cons V m0Dag mfDag)
    (wcond wval : T → β → Arg)
    (m0 : β → BitVec 8)
    {tr tr' : List (AIRLean.BenignRaces.Ev T β (BitVec 8))}
    (hrep : ∀ t i v, AIRLean.BenignRaces.lastVal t i tr = some v →
      holds V (wcond t i) ∧ (wval t i).val V 8 = v)
    (hchecked : ∀ t t' i, t ≠ t' →
      PairBenignChecked dFinal V wcond wval t t' i ∨
      PairBenignChecked dFinal V wcond wval t' t i)
    (hil : AIRLean.BenignRaces.Interleaving tr tr') :
    AIRLean.BenignRaces.mem m0 tr = AIRLean.BenignRaces.mem m0 tr' := by
  have hag : AIRLean.BenignRaces.AgreeLast tr := by
    intro t t' i v v' hv hv'
    by_cases ht : t = t'
    · subst ht
      rw [hv] at hv'
      exact Option.some.inj hv'
    · obtain ⟨hwc, hval⟩ := hrep t i v hv
      obtain ⟨hwc', hval'⟩ := hrep t' i v' hv'
      rcases hchecked t t' i ht with ⟨d0, d1, obl, hobl, hsub, hholds⟩ |
        ⟨d0, d1, obl, hobl, hsub, hholds⟩
      · have heq := (benignWriteObl_sound hobl).2 V m0Dag mfDag (hc.mono hsub) hholds hwc hwc'
        rw [← hval, ← hval', heq]
      · have heq := (benignWriteObl_sound hobl).2 V m0Dag mfDag (hc.mono hsub) hholds hwc' hwc
        rw [← hval, ← hval', heq]
  exact AIRLean.BenignRaces.final_unique_of_agree m0 hag hil

end AIRLean.Prove
