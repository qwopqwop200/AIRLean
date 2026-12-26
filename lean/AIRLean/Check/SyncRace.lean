import AIRLean.Check.SyncRaceDefs
import AIRLean.Check.Relaxed

/-!
# Fence and ordered-atomic happens-before race judge

Extends `Check/Race.lean` and `Check/Relaxed.lean` to decide races in runs that contain
`atomic_thread_fence` (thread, threadgroup, or device scope; acquire, release, acq_rel, or
seq_cst; `mem_flags` space-scoped), ordered atomic operations (`acquire`, `release`, `acq_rel`,
`seq_cst`), release sequences across atomic RMW chains and same-thread `po-loc` atomic writes,
threadgroup barriers with `mem_flags` and participating-thread bitmaps, and SIMD-group memory
barriers (`air.simdgroup.barrier`) with `mem_flags` and exact 32-bit participating `laneMask`.

## Memory model and all-`rf` soundness

A replayed run is represented as `u : Array SyncItem` in scheduler order: memory accesses with
their ordering, synchronization scope (`SyncScope`), and RMW flag (`isRmw`), fences with
`mem_flags`, threadgroup barriers with `mem_flags` and optional participating-thread bitmap
(`part : Option (Array Bool)`), and SIMD-group barriers/collectives with `mem_flags`,
`isMemBarrier`, and 32-bit `laneMask`.

* `BarOrd u sp i k` requires a threadgroup barrier whose `mem_flags` cover address space `sp`
  (`Race.flagsCover fl sp = true`: `sp = 1` requires `mem_device` bit 0, `sp = 3` requires
  `mem_threadgroup` bit 1, `sp = 4` requires `mem_texture` bit 2; `flags = 0` orders none) AND
  both endpoints participate in `part` (when `part = some ps`, excludes early-exited threads).
* `SgBarOrd u sp i k` requires `isMemBarrier = true` (true ONLY for `air.simdgroup.barrier`,
  false for value collectives such as `simd_sum`, `simd_shuffle`, `quad_*`, `simdgroup_matrix_*`),
  `Race.flagsCover fl sp = true`, AND both endpoints' lane bits set in `laneMask`.
* `Release u sp p w sc` / `Acquire u sp r q sc` in the exact model (`SyncHb`) pair fences with
  atomics strictly in program order (`Po`), whereas `OverRelease` / `OverAcquire` in the
  conservative over-approximation (`OverHb`) also include cross-thread `ExecBarOrd`/`ExecSgBarOrd`
  (preserving zero false positives for barrier+fence idioms such as `last_block_wide`).
* `ReleaseSeq u rf sp p w fp sw` closes `Release` transitively across both cross-thread atomic
  RMW chains (`isRmw = true`, even `ord = .monotonic`) and same-thread `po-loc` atomic writes
  (`Po u w1 w2`) on exact canonical footprint `fp = (loc, size)` under mutually inclusive scopes
  (canonical `MTLBuffer` coordinates allow aliased views with distinct `via` to synchronize while
  blocking mixed-size atomic synchronization).
* `SyncSw u rf sp p q` requires mutual scope inclusion (`sw.includes gw tw gr tr` and
  `sr.includes gw tw gr tr`) and exact footprint match `fp = (loc, size)` from a release-sequence
  member `w` to atomic read `r` under `rf`.
* `OverReleaseSeq u sp` / `OverSw u sp` / `OverHb u sp` are the conservative `rf`-independent
  over-approximations across ALL valid reads-from relations (`ValidRf u rf`).

## Main theorems
* `releaseSeq_le_overReleaseSeq`: for every `ValidRf u rf`, `ReleaseSeq` implies `OverReleaseSeq`.
* `syncHb_le_overHb`: for every `ValidRf u rf`, `SyncHb u rf sp i k → OverHb u sp i k`.
* `checkCutB_sound`: `checkCutB u sp R i k = true → ¬ OverHb u sp i k`.
* `judgeSync_confirmed`: every confirmed pair passes `racySyncB`, `wwSyncOK`, `atClaimSync`, and
  neither item happens before the other in `OverHb u p.x.space`.
* `judgeSync_sound`: every pair confirmed by `judgeSync` is a `SyncDataRace u rf` under **every**
  valid reads-from relation `rf`.
-/


namespace AIRLean.Check.SyncRace
open AIRLean.Check.Race (Acc Pair Claim flagsCover)
open AIRLean.Check.Relaxed (isRel isAcq)
open AIRLean.Sem.Group (Loc SIMD)

private theorem hs_insert_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a : α) : (s.insert a).contains a = true := by
  rw [Std.HashSet.contains_insert]; simp


private theorem hs_insert_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {a b : α} (h : s.contains b = true) : (s.insert a).contains b = true := by
  rw [Std.HashSet.contains_insert, h, Bool.or_true]


private theorem hsInsertIf_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {c : Bool} {a b : α} (h : s.contains b = true) :
    (hsInsertIf s c a).contains b = true := by
  unfold hsInsertIf; split
  · exact hs_insert_mono h
  · exact h


private theorem hsInsertIf_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {c : Bool} {a : α} (hc : c = true) :
    (hsInsertIf s c a).contains a = true := by
  unfold hsInsertIf; rw [ite_eq_left hc]; exact hs_insert_self s a


private theorem insertPartBy_fold_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (ps : Array Bool) (f : Nat → α) (k : α) (l : List Nat) (acc : Std.HashSet α)
    (h : acc.contains k = true) :
    (l.foldl (fun a th => if ps.getD th false then a.insert (f th) else a) acc).contains k = true := by
  induction l generalizing acc with
  | nil => exact h
  | cons th rest ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hs_insert_mono h
    · exact h


private theorem insertPartBy_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {ps : Array Bool} {f : Nat → α} {k : α} (h : s.contains k = true) :
    (insertPartBy s ps f).contains k = true :=
  insertPartBy_fold_mono ps f k (List.range ps.size) s h


private theorem array_getD_true_lt {ps : Array Bool} {th : Nat} (h : ps.getD th false = true) :
    th < ps.size := by
  unfold Array.getD at h
  split at h
  · assumption
  · cases h


private theorem insertPartBy_mem {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) {ps : Array Bool} (f : Nat → α) {th : Nat}
    (h : ps.getD th false = true) :
    (insertPartBy s ps f).contains (f th) = true := by
  have hmem : th ∈ List.range ps.size := List.mem_range.mpr (array_getD_true_lt h)
  unfold insertPartBy
  have go : ∀ (l : List Nat) (acc : Std.HashSet α), th ∈ l →
      (l.foldl (fun a t => if ps.getD t false then a.insert (f t) else a) acc).contains (f th) = true := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons t rest ih =>
      intro acc hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [ite_eq_left h]
        exact insertPartBy_fold_mono ps f (f th) rest _ (hs_insert_self acc (f th))
      · exact ih _ hrest
  exact go (List.range ps.size) s hmem


private theorem laneBit_toBitVec (th : Nat) :
    (laneBit th).toBitVec = (1#32) <<< (th % SIMD) := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  change (1#32 : BitVec 32) <<< ((BitVec.ofNat 32 (th % SIMD)).toNat % 32) = (1#32) <<< (th % SIMD)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : th % SIMD < 2 ^ 32), Nat.mod_eq_of_lt hlt]


private theorem laneInMask_iff_getLsbD (mask : UInt32) (th : Nat) :
    laneInMask mask th = true ↔ mask.toBitVec.getLsbD (th % SIMD) = true := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  have hbit := laneBit_toBitVec th
  unfold laneInMask
  simp only [bne_iff_ne, ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, hbit,
    UInt32.toBitVec_ofNat]
  constructor
  · intro hne
    cases h0 : mask.toBitVec.getLsbD (th % SIMD)
    · exfalso
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        Nat.zero_testBit, Bool.false_eq]
      by_cases heq : i = th % SIMD
      · subst heq; simp [h0]
      · by_cases hge : th % SIMD ≤ i
        · have hpos : i - th % SIMD ≠ 0 := by omega
          have : (1 : Nat).testBit (i - th % SIMD) = false := by
            cases hdiff : i - th % SIMD with
            | zero => exact absurd hdiff hpos
            | succ d => simp [Nat.testBit_succ]
          simp [this]
        · simp [show ¬ th % SIMD ≤ i by omega]
    · rfl
  · intro ht heq
    have hget := congrArg (fun bv => bv.getLsbD (th % SIMD)) heq
    simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hlt] at hget
    rw [BitVec.getLsbD_eq_getElem hlt] at ht
    rw [ht] at hget
    cases hget


private theorem laneInMask_self (th : Nat) : laneInMask (laneBit th) th = true := by
  rw [laneInMask_iff_getLsbD, laneBit_toBitVec]
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  simp [BitVec.getLsbD_shiftLeft, hlt]


private theorem laneInMask_or_left {a b : UInt32} {th : Nat} (h : laneInMask a th = true) :
    laneInMask (a ||| b) th = true := by
  rw [laneInMask_iff_getLsbD] at h ⊢
  simp [UInt32.toBitVec_or, BitVec.getLsbD_or, h]


private theorem laneInMask_or_right {a b : UInt32} {th : Nat} (h : laneInMask b th = true) :
    laneInMask (a ||| b) th = true := by
  rw [laneInMask_iff_getLsbD] at h ⊢
  simp [UInt32.toBitVec_or, BitVec.getLsbD_or, h]


private theorem and_ne_zero_of_laneInMask {a b : UInt32} {th : Nat}
    (ha : laneInMask a th = true) (hb : laneInMask b th = true) :
    ((a &&& b) != 0) = true := by
  rw [laneInMask_iff_getLsbD] at ha hb
  simp only [bne_iff_ne, ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt32.toBitVec_ofNat]
  intro heq
  have hget := congrArg (fun bv => bv.getLsbD (th % SIMD)) heq
  simp [BitVec.getLsbD_and, ha, hb] at hget


private theorem hmOr32_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {k k' : α} {v : UInt32} {th : Nat}
    (h : laneInMask (m.getD k' 0) th = true) :
    laneInMask ((hmOr32 m k v).getD k' 0) th = true := by
  unfold hmOr32
  split
  · exact h
  · rw [Std.HashMap.getD_insert]
    split
    · rename_i heq
      have hsame : m.getD k 0 = m.getD k' 0 := by
        simpa [Std.HashMap.getD_eq_getD_getElem?] using
          congrArg (Option.getD · 0) (Std.HashMap.getElem?_congr heq)
      rw [hsame]
      exact laneInMask_or_left h
    · exact h


private theorem hmOr32_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {k : α} {v : UInt32} {th : Nat}
    (hv : laneInMask v th = true) :
    laneInMask ((hmOr32 m k v).getD k 0) th = true := by
  have hnz : (v == 0) = false := by
    cases h : (v == 0)
    · rfl
    · have hv0 : v = 0 := by simpa using h
      subst hv0
      rw [laneInMask_iff_getLsbD] at hv
      simp at hv
  unfold hmOr32
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getD_insert_self]
  exact laneInMask_or_right hv


private theorem hmOr32If_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {c : Bool} {k k' : α} {v : UInt32} {th : Nat}
    (h : laneInMask (m.getD k' 0) th = true) :
    laneInMask ((hmOr32If m c k v).getD k' 0) th = true := by
  unfold hmOr32If; split
  · exact hmOr32_mono h
  · exact h


private theorem hmOr32If_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {c : Bool} {k : α} {v : UInt32} {th : Nat}
    (hc : c = true) (hv : laneInMask v th = true) :
    laneInMask ((hmOr32If m c k v).getD k 0) th = true := by
  unfold hmOr32If; rw [ite_eq_left hc]; exact hmOr32_self hv


/-! ## Scoped, space-aware memory model with fences, ordered atomics, and release sequences -/


section Model
variable (u : Array SyncItem)

def Writes (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ a.write = true ∧ a.covers x = true


def Reads (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ (a.write = false ∨ a.atomic = true) ∧ a.covers x = true


/-- Item `i` writes the exact canonical footprint `fp = (loc, size)`. -/
def WritesFp (i : Nat) (fp : Fp) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ a.write = true ∧ a.loc = fp.1 ∧ a.size = fp.2


/-- Item `i` reads (or is an atomic on) the exact canonical footprint `fp = (loc, size)`. -/
def ReadsFp (i : Nat) (fp : Fp) : Prop :=
  ∃ a o sc rmw, u[i]? = some (.acc a o sc rmw) ∧ (a.write = false ∨ a.atomic = true) ∧
    a.loc = fp.1 ∧ a.size = fp.2


/-- Item `w` is an atomic read-modify-write (`isRmw = true`) on exact footprint `fp` at scope `sc`. -/
def IsRmwAt (w : Nat) (fp : Fp) (sc : SyncScope) : Prop :=
  ∃ a o, u[w]? = some (.acc a o sc true) ∧ a.atomic = true ∧ a.write = true ∧
    a.loc = fp.1 ∧ a.size = fp.2


/-- Item `w` is any atomic write (store or RMW) on exact footprint `fp` at scope `sc`. -/
def IsAtomicWriteAt (w : Nat) (fp : Fp) (sc : SyncScope) : Prop :=
  ∃ a o rmw, u[w]? = some (.acc a o sc rmw) ∧ a.atomic = true ∧ a.write = true ∧
    a.loc = fp.1 ∧ a.size = fp.2


/-- Any valid reads-from relation `rf` relates a write of byte `x` to a read of byte `x`. -/
def ValidRf (rf : Nat → Nat → Loc → Prop) : Prop :=
  ∀ w r x, rf w r x → Writes u w x ∧ Reads u r x


/-- Program order: two items of one thread `(tg, th)`. -/
def Po (i k : Nat) : Prop :=
  i < k ∧ ∃ p, (u[i]?.bind SyncItem.thread?) = some p ∧ (u[k]?.bind SyncItem.thread?) = some p


/-- Threadgroup barrier order for address space `sp`: a barrier of threadgroup `g` whose
`mem_flags` cover `sp` lies strictly between `i` and `k` and includes both endpoints in `part`. -/
def BarOrd (sp : Nat) (i k : Nat) : Prop :=
  ∃ b x y fl part, i < b ∧ b < k ∧ u[i]? = some x ∧ u[k]? = some y ∧
    x.tg = y.tg ∧ u[b]? = some (.bar x.tg fl part) ∧ flagsCover fl sp = true ∧
    partAllows part x = true ∧ partAllows part y = true


/-- SIMD-group memory barrier order for address space `sp`: a `.sgBar g sg fl true mask`
(`isMemBarrier = true`, `flagsCover fl sp = true`) lies strictly between two thread items of
`(g, sg)` whose lanes both participate in `mask`. -/
def SgBarOrd (sp : Nat) (i k : Nat) : Prop :=
  ∃ b g sg fl mask li lk, i < b ∧ b < k ∧
    (u[i]?.bind SyncItem.simdLane?) = some (g, sg, li) ∧
    (u[k]?.bind SyncItem.simdLane?) = some (g, sg, lk) ∧
    u[b]? = some (.sgBar g sg fl true mask) ∧
    flagsCover fl sp = true ∧
    laneInMask mask li = true ∧ laneInMask mask lk = true


/-- Execution-only threadgroup barrier order (used in `OverHb` to sequence a fence that itself
checks `flagsCover fl sp` with an atomic in another participating thread of the same threadgroup). -/
def ExecBarOrd (i k : Nat) : Prop :=
  ∃ b x y fl part, i < b ∧ b < k ∧ u[i]? = some x ∧ u[k]? = some y ∧
    x.tg = y.tg ∧ u[b]? = some (.bar x.tg fl part) ∧
    partAllows part x = true ∧ partAllows part y = true


/-- Execution-only SIMD-group barrier order (`isMemBarrier = true` and participating `laneMask`
for both endpoints). -/
def ExecSgBarOrd (i k : Nat) : Prop :=
  ∃ b g sg fl mask li lk, i < b ∧ b < k ∧
    (u[i]?.bind SyncItem.simdLane?) = some (g, sg, li) ∧
    (u[k]?.bind SyncItem.simdLane?) = some (g, sg, lk) ∧
    u[b]? = some (.sgBar g sg fl true mask) ∧
    laneInMask mask li = true ∧ laneInMask mask lk = true


/-- Intra-threadgroup execution ordering between a fence and an atomic in `OverHb`: program order,
participating threadgroup barrier, or participating SIMD-group memory barrier. -/
def ExecIntraOrd (i k : Nat) : Prop :=
  Po u i k ∨ ExecBarOrd u i k ∨ ExecSgBarOrd u i k


/-- `p` directly releases atomic access `w` at scope `sc` for address space `sp` in the exact
model (`SyncHb`): either `p = w` is a release/acq_rel/seq_cst atomic, or `p` is a
release/acq_rel/seq_cst fence whose `mem_flags` cover `sp` sequenced before `w` in program order
(`Po u p w`). -/
def Release (sp : Nat) (p w : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0 rmw, u[w]? = some (.acc a o s0 rmw) ∧ a.atomic = true ∧
    ((p = w ∧ isRel o = true ∧ sc = s0) ∨
      (Po u p w ∧ ∃ g j o' fl, u[p]? = some (.fence g j o' sc fl) ∧
        isRel o' = true ∧ flagsCover fl sp = true))


/-- Conservative over-approximation of `Release` in `OverHb`: allows cross-thread `ExecBarOrd` /
`ExecSgBarOrd` between a release fence and a subsequent atomic in the same threadgroup. -/
def OverRelease (sp : Nat) (p w : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0 rmw, u[w]? = some (.acc a o s0 rmw) ∧ a.atomic = true ∧
    ((p = w ∧ isRel o = true ∧ sc = s0) ∨
      (ExecIntraOrd u p w ∧ ∃ g j o' fl, u[p]? = some (.fence g j o' sc fl) ∧
        isRel o' = true ∧ flagsCover fl sp = true))


/-- Release sequence under `rf` for address space `sp`: a `Release` head `w1` at scope `sw1` on
exact canonical footprint `fp` propagates release capability transitively through:
1. cross-thread atomic RMWs `w2` (`isRmw = true`, even `ord = .monotonic`) reading-from on `fp`,
2. same-thread `po-loc` atomic writes `w2` (`Po u w1 w2`) on `fp` (RC11/C11 `po-loc` rule),
in both cases under mutually inclusive scopes. -/
inductive ReleaseSeq (rf : Nat → Nat → Loc → Prop) (sp : Nat) : Nat → Nat → Fp → SyncScope → Prop
  | head {p w : Nat} {fp : Fp} {sw : SyncScope} :
      WritesFp u w fp → Release u sp p w sw → ReleaseSeq rf sp p w fp sw
  | rmw {p w1 w2 : Nat} {x : Loc} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      ReleaseSeq rf sp p w1 fp sw1 →
      rf w1 w2 x →
      IsRmwAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) →
      (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true →
      sw2.includes g1 t1 g2 t2 = true →
      ReleaseSeq rf sp p w2 fp sw2
  | poLoc {p w1 w2 : Nat} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      ReleaseSeq rf sp p w1 fp sw1 →
      Po u w1 w2 →
      IsAtomicWriteAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) →
      (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true →
      sw2.includes g1 t1 g2 t2 = true →
      ReleaseSeq rf sp p w2 fp sw2


/-- `q` acquires at atomic access `r` at scope `sc` for address space `sp` in the exact model
(`SyncHb`): either `q = r` is an acquire/acq_rel/seq_cst atomic, or `q` is an
acquire/acq_rel/seq_cst fence whose `mem_flags` cover `sp` sequenced after `r` in program order
(`Po u r q`). -/
def Acquire (sp : Nat) (r q : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0 rmw, u[r]? = some (.acc a o s0 rmw) ∧ a.atomic = true ∧
    ((q = r ∧ isAcq o = true ∧ sc = s0) ∨
      (Po u r q ∧ ∃ g j o' fl, u[q]? = some (.fence g j o' sc fl) ∧
        isAcq o' = true ∧ flagsCover fl sp = true))


/-- Conservative over-approximation of `Acquire` in `OverHb`: allows cross-thread `ExecBarOrd` /
`ExecSgBarOrd` between an atomic read and a subsequent acquire fence in the same threadgroup. -/
def OverAcquire (sp : Nat) (r q : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0 rmw, u[r]? = some (.acc a o s0 rmw) ∧ a.atomic = true ∧
    ((q = r ∧ isAcq o = true ∧ sc = s0) ∨
      (ExecIntraOrd u r q ∧ ∃ g j o' fl, u[q]? = some (.fence g j o' sc fl) ∧
        isAcq o' = true ∧ flagsCover fl sp = true))


/-- Scoped synchronises-with under a given reads-from relation `rf` (with release sequences,
exact canonical footprint match `fp = (loc, size)`, and mutual scope inclusion). -/
def SyncSw (rf : Nat → Nat → Loc → Prop) (sp : Nat) (p q : Nat) : Prop :=
  ∃ w r x fp sw sr gw tw gr tr,
    rf w r x ∧ ReleaseSeq u rf sp p w fp sw ∧ ReadsFp u r fp ∧ Acquire u sp r q sr ∧
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) ∧
    (u[r]?.bind SyncItem.thread?) = some (gr, tr) ∧
    sw.includes gw tw gr tr = true ∧ sr.includes gw tw gr tr = true


/-- Scoped happens-before parameterized by an arbitrary `rf` and address space `sp`. -/
inductive SyncHb (rf : Nat → Nat → Loc → Prop) (sp : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → SyncHb rf sp i k
  | bar {i k : Nat} : BarOrd u sp i k → SyncHb rf sp i k
  | sgBar {i k : Nat} : SgBarOrd u sp i k → SyncHb rf sp i k
  | sw {i k : Nat} : SyncSw u rf sp i k → SyncHb rf sp i k
  | trans {i j k : Nat} : SyncHb rf sp i j → SyncHb rf sp j k → SyncHb rf sp i k


/-- Conservative `rf`-independent over-approximation of `ReleaseSeq` across all valid `rf`
(including both cross-thread RMW and same-thread `po-loc` atomic writes). -/
inductive OverReleaseSeq (sp : Nat) : Nat → Nat → Fp → SyncScope → Prop
  | head {p w : Nat} {fp : Fp} {sw : SyncScope} :
      WritesFp u w fp → OverRelease u sp p w sw → OverReleaseSeq sp p w fp sw
  | rmw {p w1 w2 : Nat} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      OverReleaseSeq sp p w1 fp sw1 →
      IsRmwAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) →
      (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true →
      sw2.includes g1 t1 g2 t2 = true →
      OverReleaseSeq sp p w2 fp sw2
  | poLoc {p w1 w2 : Nat} {fp : Fp} {sw1 sw2 : SyncScope} {g1 t1 g2 t2 : Nat} :
      OverReleaseSeq sp p w1 fp sw1 →
      Po u w1 w2 →
      IsAtomicWriteAt u w2 fp sw2 →
      (u[w1]?.bind SyncItem.thread?) = some (g1, t1) →
      (u[w2]?.bind SyncItem.thread?) = some (g2, t2) →
      sw1.includes g1 t1 g2 t2 = true →
      sw2.includes g1 t1 g2 t2 = true →
      OverReleaseSeq sp p w2 fp sw2


/-- Conservative `rf`-independent over-approximation of `SyncSw` across all valid `rf`
(including arbitrary release sequences and cross-thread barrier+fence idioms). -/
def OverSw (sp : Nat) (p q : Nat) : Prop :=
  ∃ w r fp sw sr gw tw gr tr,
    ReadsFp u r fp ∧ OverReleaseSeq u sp p w fp sw ∧ OverAcquire u sp r q sr ∧
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) ∧
    (u[r]?.bind SyncItem.thread?) = some (gr, tr) ∧
    sw.includes gw tw gr tr = true ∧ sr.includes gw tw gr tr = true


/-- Conservative `rf`-independent over-approximation of `SyncHb` across all valid `rf`. -/
inductive OverHb (sp : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → OverHb sp i k
  | bar {i k : Nat} : BarOrd u sp i k → OverHb sp i k
  | sgBar {i k : Nat} : SgBarOrd u sp i k → OverHb sp i k
  | sw {i k : Nat} : OverSw u sp i k → OverHb sp i k
  | trans {i j k : Nat} : OverHb sp i j → OverHb sp j k → OverHb sp i k


theorem atomicSyncExempt_iff (a b : Acc) (sa sb : SyncScope) :
    atomicSyncExempt a b sa sb = true ↔
      a.atomic = true ∧ b.atomic = true ∧ a.loc = b.loc ∧ a.size = b.size ∧
      sa.includes a.tg a.th b.tg b.th = true ∧ sb.includes a.tg a.th b.tg b.th = true := by
  unfold atomicSyncExempt
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]


/-- A data race under reads-from `rf`: two accesses of byte `x`, one writing, not exempted by
matching-location, matching-size, mutually-inclusive-scope atomics (`atomicSyncExempt`),
neither happening before the other under `SyncHb u rf x.space`. -/
def SyncDataRace (rf : Nat → Nat → Loc → Prop) (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o' sc sc' rmw rmw', u[i]? = some (.acc a o sc rmw) ∧ u[k]? = some (.acc b o' sc' rmw') ∧
    a.covers x = true ∧ b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicSyncExempt a b sc sc' = false ∧
    ¬ SyncHb u rf x.space i k ∧ ¬ SyncHb u rf x.space k i


end Model

theorem release_le_overRelease {u : Array SyncItem} {sp p w : Nat} {sc : SyncScope}
    (h : Release u sp p w sc) : OverRelease u sp p w sc := by
  obtain ⟨a, o, s0, rmw, hwu, hat, hcase⟩ := h
  refine ⟨a, o, s0, rmw, hwu, hat, ?_⟩
  rcases hcase with h1 | ⟨hpo, h2⟩
  · exact .inl h1
  · exact .inr ⟨.inl hpo, h2⟩


theorem acquire_le_overAcquire {u : Array SyncItem} {sp r q : Nat} {sc : SyncScope}
    (h : Acquire u sp r q sc) : OverAcquire u sp r q sc := by
  obtain ⟨a, o, s0, rmw, hru, hat, hcase⟩ := h
  refine ⟨a, o, s0, rmw, hru, hat, ?_⟩
  rcases hcase with h1 | ⟨hpo, h2⟩
  · exact .inl h1
  · exact .inr ⟨.inl hpo, h2⟩


theorem releaseSeq_le_overReleaseSeq {u : Array SyncItem} {rf : Nat → Nat → Loc → Prop}
    {sp p w : Nat} {fp : Fp} {sw : SyncScope}
    (h : ReleaseSeq u rf sp p w fp sw) : OverReleaseSeq u sp p w fp sw := by
  induction h with
  | head hw hr => exact .head hw (release_le_overRelease hr)
  | rmw _ _ hrmw h1 h2 hi1 hi2 ih => exact .rmw ih hrmw h1 h2 hi1 hi2
  | poLoc _ hpo haw h1 h2 hi1 hi2 ih => exact .poLoc ih hpo haw h1 h2 hi1 hi2


/-- **All-`rf` soundness**: for every valid `rf`, `SyncHb u rf sp` is contained in `OverHb u sp`. -/
theorem syncHb_le_overHb {u : Array SyncItem} {rf : Nat → Nat → Loc → Prop} (_hrf : ValidRf u rf)
    {sp i k : Nat} (h : SyncHb u rf sp i k) : OverHb u sp i k := by
  induction h with
  | po h => exact .po h
  | bar h => exact .bar h
  | sgBar h => exact .sgBar h
  | sw h =>
    obtain ⟨w, r, x, fp, sw, sr, gw, tw, gr, tr, _, hseq, hrd, hacq, hwt, hrt, hisw, hisr⟩ := h
    exact .sw ⟨w, r, fp, sw, sr, gw, tw, gr, tr, hrd, releaseSeq_le_overReleaseSeq hseq,
      acquire_le_overAcquire hacq, hwt, hrt, hisw, hisr⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2


/-! ## Certified non-reachability via forward-closed cuts (`checkCutB`) -/


/-- If `R` contains `i`, excludes `k`, and is closed under every edge of `OverHb u sp`,
then `k` is not reachable from `i` in `OverHb u sp`. -/
theorem not_overHb_of_closed {u : Array SyncItem} {sp : Nat} {R : Array Bool} {i k : Nat}
    (hi : inR R i = true) (hk : inR R k = false)
    (hPo : ∀ a b, inR R a = true → Po u a b → inR R b = true)
    (hBar : ∀ a b, inR R a = true → BarOrd u sp a b → inR R b = true)
    (hSg : ∀ a b, inR R a = true → SgBarOrd u sp a b → inR R b = true)
    (hSw : ∀ p q, inR R p = true → OverSw u sp p q → inR R q = true) :
    ¬ OverHb u sp i k := by
  have hcl : ∀ a b, OverHb u sp a b → inR R a = true → inR R b = true := by
    intro a b hab
    induction hab with
    | po h => exact fun ha => hPo _ _ ha h
    | bar h => exact fun ha => hBar _ _ ha h
    | sgBar h => exact fun ha => hSg _ _ ha h
    | sw h => exact fun ha => hSw _ _ ha h
    | trans _ _ ih1 ih2 => exact fun ha => ih2 (ih1 ha)
  intro h
  have := hcl i k h hi
  rw [hk] at this
  cases this


/-! ### 1. Program-order closure checker (`checkPoB`) -/


private theorem checkPoGo_sound {u : Array SyncItem} {R : Array Bool} (j : Nat)
    (seen : Std.HashSet (Nat × Nat))
    (h : checkPoGo u R j seen = true)
    (hInv : ∀ a p, a < j → inR R a = true → (u[a]?.bind SyncItem.thread?) = some p →
      seen.contains p = true) :
    ∀ a b, b ≥ j → inR R a = true → Po u a b → inR R b = true := by
  unfold checkPoGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    cases ht : u[j].thread? with
    | none =>
      rw [ht] at h
      intro a b hbj ha hpo
      by_cases heq : b = j
      · subst heq
        obtain ⟨_, p, _, hb⟩ := hpo
        rw [hget] at hb; simp [ht] at hb
      · apply checkPoGo_sound (j + 1) seen h _ a b (by omega) ha hpo
        intro a' p ha' har hap
        by_cases haeq : a' = j
        · subst haeq; rw [hget] at hap; simp [ht] at hap
        · exact hInv a' p (by omega) har hap
    | some p0 =>
      rw [ht] at h
      dsimp only at h
      by_cases hbad : seen.contains p0 = true ∧ inR R j = false
      · simp [hbad.1, hbad.2] at h
      · have hnotbad : (seen.contains p0 && !inR R j) = false := by
          cases hs : seen.contains p0 <;> cases hr : inR R j <;> simp_all
        rw [hnotbad] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        let seen' := if inR R j then seen.insert p0 else seen
        have hInv' : ∀ a p, a < j + 1 → inR R a = true → (u[a]?.bind SyncItem.thread?) = some p →
            seen'.contains p = true := by
          intro a p ha har hap
          by_cases haeq : a = j
          · subst haeq
            rw [hget] at hap; simp only [Option.bind_some, ht, Option.some.injEq] at hap
            subst hap
            simp [seen', har, Std.HashSet.contains_insert]
          · have hprev := hInv a p (by omega) har hap
            dsimp only [seen']
            split
            · simp [Std.HashSet.contains_insert, hprev]
            · exact hprev
        intro a b hbj ha hpo
        by_cases heq : b = j
        · subst heq
          obtain ⟨hab, p, hap, hbp⟩ := hpo
          rw [hget] at hbp; simp only [Option.bind_some, ht, Option.some.injEq] at hbp
          subst hbp
          have hsp := hInv a p0 hab ha hap
          cases hr : inR R b
          · exact absurd ⟨hsp, hr⟩ hbad
          · rfl
        · exact checkPoGo_sound (j + 1) seen' h hInv' a b (by omega) ha hpo
  · rename_i hge
    intro a b hbj _ hpo
    obtain ⟨_, p, _, hbp⟩ := hpo
    have hlt : b < u.size := by
      cases hget : u[b]? with
      | none => rw [hget] at hbp; cases hbp
      | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
    omega
termination_by u.size - j


theorem checkPoB_sound {u : Array SyncItem} {R : Array Bool} (h : checkPoB u R = true) :
    ∀ a b, inR R a = true → Po u a b → inR R b = true :=
  fun a b ha hpo =>
    checkPoGo_sound 0 {} h (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)) a b (Nat.zero_le _) ha hpo


/-! ### 2. Space-scoped, participating-thread threadgroup barrier closure checker (`checkBarB`) -/


private theorem syncItem_thread?_tg {x : SyncItem} {g th : Nat}
    (h : x.thread? = some (g, th)) : g = x.tg := by
  cases x <;> simp [SyncItem.thread?, SyncItem.tg] at h ⊢
  · exact h.1.symm
  · exact h.1.symm


private theorem barState_reached_mono_onBar {bs : BarState} {g : Nat} {part : Option (Array Bool)}
    {y : SyncItem} (h : bs.reached y = true) : (bs.onBar g part).reached y = true := by
  unfold BarState.onBar
  cases part with
  | none =>
    dsimp only
    split
    · unfold BarState.reached at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact .inl (hs_insert_mono h1)
      · exact .inr h2
    · exact h
  | some ps =>
    dsimp only
    split
    · unfold BarState.reached at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact .inl h1
      · right
        cases hyt : y.thread? with
        | none => rw [hyt] at h2; exact hs_insert_mono h2
        | some p => rw [hyt] at h2; exact insertPartBy_mono h2
    · exact h


structure BarInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
    (bs : BarState) : Prop where
  seenTg : ∀ a x, a < j → inR R a = true → u[a]? = some x → bs.seenTg.contains x.tg = true
  seenNonTh : ∀ a x, a < j → inR R a = true → u[a]? = some x → x.thread? = none →
    bs.seenNonTh.contains x.tg = true
  seenTh : ∀ a x g th, a < j → inR R a = true → u[a]? = some x → x.thread? = some (g, th) →
    bs.seenTh.contains (x.tg, th) = true
  bar : ∀ a c x fl part y, a < c → c < j → inR R a = true → u[a]? = some x →
    u[c]? = some (.bar x.tg fl part) → flagsCover fl sp = true →
    partAllows part x = true → x.tg = y.tg → partAllows part y = true →
    bs.reached y = true


private theorem checkBarGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (bs : BarState) (h : checkBarGo u sp R j bs = true) (hI : BarInv u sp R j bs) :
    ∀ a b, b ≥ j → inR R a = true → BarOrd u sp a b → inR R b = true := by
  unfold checkBarGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h
    let x0 := u[j]
    by_cases hbad : bs.reached x0 = true ∧ inR R j = false
    · simp [x0, hbad.1, hbad.2] at h
    · have hnotbad : (bs.reached x0 && !inR R j) = false := by
        cases hs : bs.reached x0 <;> cases hr : inR R j <;> simp_all
      change (if (bs.reached x0 && !inR R j) = true then false else _) = true at h
      rw [hnotbad] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      let bs1 := if inR R j then bs.recordSeen x0 else bs
      let bs2 := match x0 with
        | .bar g' fl part => if flagsCover fl sp then bs.onBar g' part else bs
        | _ => bs
      let bs' : BarState := {
        seenTg := bs1.seenTg
        seenNonTh := bs1.seenNonTh
        seenTh := bs1.seenTh
        barTgAll := bs2.barTgAll
        barNonTh := bs2.barNonTh
        barTh := bs2.barTh
      }
      have hreach_eq : ∀ y, bs'.reached y = bs2.reached y := fun _ => rfl
      have hI' : BarInv u sp R (j + 1) bs' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a x ha har hax
          by_cases haeq : a = j
          · subst haeq; rw [hget] at hax; cases hax
            dsimp only [bs', bs1, BarState.recordSeen]
            rw [ite_eq_left har]
            cases x0.thread? <;> exact hs_insert_self _ _
          · have hprev := hI.seenTg a x (by omega) har hax
            dsimp only [bs', bs1, BarState.recordSeen]
            split
            · cases x0.thread? <;> exact hs_insert_mono hprev
            · exact hprev
        · intro a x ha har hax hnt
          by_cases haeq : a = j
          · subst haeq; rw [hget] at hax; cases hax
            dsimp only [bs', bs1, BarState.recordSeen]
            rw [ite_eq_left har, hnt]
            exact hs_insert_self _ _
          · have hprev := hI.seenNonTh a x (by omega) har hax hnt
            dsimp only [bs', bs1, BarState.recordSeen]
            split
            · cases x0.thread?
              · exact hs_insert_mono hprev
              · exact hprev
            · exact hprev
        · intro a x g th ha har hax hth
          by_cases haeq : a = j
          · subst haeq; rw [hget] at hax; cases hax
            dsimp only [bs', bs1, BarState.recordSeen]
            rw [ite_eq_left har, hth]
            exact hs_insert_self _ _
          · have hprev := hI.seenTh a x g th (by omega) har hax hth
            dsimp only [bs', bs1, BarState.recordSeen]
            split
            · cases x0.thread?
              · exact hprev
              · exact hs_insert_mono hprev
            · exact hprev
        · intro a c x fl part y hac hcj har hax hcb hfl hpx hxy hpy
          rw [hreach_eq]
          by_cases hceq : c = j
          · subst hceq
            rw [hget] at hcb
            have hx0 : x0 = .bar x.tg fl part := Option.some.inj hcb
            dsimp only [bs2]
            rw [hx0]
            dsimp only
            rw [ite_eq_left hfl]
            unfold BarState.onBar
            cases part with
            | none =>
              dsimp only
              have hst := hI.seenTg a x hac har hax
              rw [ite_eq_left hst]
              unfold BarState.reached
              rw [← hxy]
              simp [hs_insert_self]
            | some ps =>
              dsimp only
              have hhit : (bs.seenNonTh.contains x.tg ||
                  (List.range ps.size).any fun th => ps.getD th false && bs.seenTh.contains (x.tg, th)) = true := by
                simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
                cases hxt : x.thread? with
                | none => exact .inl (hI.seenNonTh a x hac har hax hxt)
                | some p =>
                  obtain ⟨gx, thx⟩ := p
                  have hps : ps.getD thx false = true := by
                    simpa [partAllows, partAllowsTh, hxt] using hpx
                  exact .inr ⟨thx, List.mem_range.mpr (array_getD_true_lt hps), hps,
                    hI.seenTh a x gx thx hac har hax hxt⟩
              rw [ite_eq_left hhit]
              unfold BarState.reached
              rw [← hxy]
              simp only [Bool.or_eq_true]
              right
              cases hyt : y.thread? with
              | none => exact hs_insert_self _ _
              | some p =>
                obtain ⟨gy, thy⟩ := p
                have hpsy : ps.getD thy false = true := by
                  simpa [partAllows, partAllowsTh, hyt] using hpy
                exact insertPartBy_mem bs.barTh (fun th => (x.tg, th)) hpsy
          · have hprev := hI.bar a c x fl part y hac (by omega) har hax hcb hfl hpx hxy hpy
            dsimp only [bs2]
            cases x0 with
            | bar g' fl' part' =>
              dsimp only
              split
              · exact barState_reached_mono_onBar hprev
              · exact hprev
            | _ => exact hprev
      intro a b hbj ha hbo
      by_cases heq : b = j
      · subst heq
        obtain ⟨c, x, y, fl, part, hac, hcb, hax, hby, hxy, hbarc, hfl, hpx, hpy⟩ := hbo
        rw [hget] at hby; cases hby
        have hbt : bs.reached x0 = true := hI.bar a c x fl part x0 hac hcb ha hax hbarc hfl hpx hxy hpy
        cases hr : inR R b
        · exact absurd ⟨hbt, hr⟩ hbad
        · rfl
      · exact checkBarGo_sound (j + 1) bs' h hI' a b (by omega) ha hbo
  · rename_i hge
    intro a b hbj _ hbo
    obtain ⟨_, _, y, _, _, _, _, _, hby, _, _, _, _, _⟩ := hbo
    have hlt : b < u.size := (Array.getElem?_eq_some_iff.mp hby).1
    omega
termination_by u.size - j


theorem checkBarB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool}
    (h : checkBarB u sp R = true) :
    ∀ a b, inR R a = true → BarOrd u sp a b → inR R b = true :=
  fun a b ha hbo =>
    checkBarGo_sound 0 {} h
      ⟨fun _ _ h0 => absurd h0 (Nat.not_lt_zero _),
       fun _ _ h0 => absurd h0 (Nat.not_lt_zero _),
       fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
       fun _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
      a b (Nat.zero_le _) ha hbo


/-! ### 3. Space-scoped, lane-masked SIMD-group memory barrier closure checker (`checkSgBarB`) -/


private theorem checkSgBarGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (seenLanes barLanes : Std.HashMap (Nat × Nat) UInt32)
    (h : checkSgBarGo u sp R j seenLanes barLanes = true)
    (hSeen : ∀ a g sg l, a < j → inR R a = true →
      (u[a]?.bind SyncItem.simdLane?) = some (g, sg, l) →
      laneInMask (seenLanes.getD (g, sg) 0) l = true)
    (hBar : ∀ a c g sg fl mask li lk, a < c → c < j → inR R a = true →
      (u[a]?.bind SyncItem.simdLane?) = some (g, sg, li) →
      u[c]? = some (.sgBar g sg fl true mask) → flagsCover fl sp = true →
      laneInMask mask li = true → laneInMask mask lk = true →
      laneInMask (barLanes.getD (g, sg) 0) lk = true) :
    ∀ a b, b ≥ j → inR R a = true → SgBarOrd u sp a b → inR R b = true := by
  unfold checkSgBarGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h
    let x0 := u[j]
    have hnf : (match x0.simdLane? with
      | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
      | none => false) = false := by
      cases hx : x0.simdLane? with
      | none => rfl
      | some p =>
        rcases p with ⟨g, sg, l⟩
        have hx' : u[j].simdLane? = some (g, sg, l) := hx
        rw [hx'] at h
        cases hc : (laneInMask (barLanes.getD (g, sg) 0) l && !inR R j)
        · exact hc
        · simp only [hc, ↓reduceIte] at h; cases h
    let seenLanes' := match x0.simdLane? with
      | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes
      | none => seenLanes
    let barLanes' := match x0 with
      | .sgBar g sg fl true mask =>
        if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then
          hmOr32 barLanes (g, sg) mask
        else barLanes
      | _ => barLanes
    have hstep : checkSgBarGo u sp R (j + 1) seenLanes' barLanes' = true := by
      cases hx : x0.simdLane? with
      | none =>
        have hx' : u[j].simdLane? = none := hx
        simp only [hx', Bool.false_eq_true, ↓reduceIte] at h
        simp only [seenLanes', barLanes', x0, hx']
        cases hxj : u[j] with
        | sgBar _ _ _ mb _ => cases mb <;> simpa only [hxj] using h
        | _ => simpa only [hxj] using h
      | some p =>
        rcases p with ⟨g, sg, l⟩
        have hx' : u[j].simdLane? = some (g, sg, l) := hx
        have hnf' : (laneInMask (barLanes.getD (g, sg) 0) l && !inR R j) = false := by
          simpa only [hx] using hnf
        simp only [hx', hnf', Bool.false_eq_true, ↓reduceIte] at h
        simp only [seenLanes', barLanes', x0, hx']
        cases hxj : u[j] with
        | sgBar _ _ _ mb _ => cases mb <;> simpa only [hxj] using h
        | _ => simpa only [hxj] using h
    clear h
    have h := hstep
    have hSeen' : ∀ a g sg l, a < j + 1 → inR R a = true →
        (u[a]?.bind SyncItem.simdLane?) = some (g, sg, l) →
        laneInMask (seenLanes'.getD (g, sg) 0) l = true := by
      intro a g sg l ha har has
      by_cases haeq : a = j
      · subst haeq
        rw [hget] at has; simp only [Option.bind_some] at has
        dsimp only [seenLanes']
        rw [has]
        simp only [har, ↓reduceIte]
        exact hmOr32_self (laneInMask_self l)
      · have hprev := hSeen a g sg l (by omega) har has
        dsimp only [seenLanes']
        cases x0.simdLane? with
        | none => exact hprev
        | some q =>
          dsimp only
          split
          · exact hmOr32_mono hprev
          · exact hprev
    have hBar' : ∀ a c g sg fl mask li lk, a < c → c < j + 1 → inR R a = true →
        (u[a]?.bind SyncItem.simdLane?) = some (g, sg, li) →
        u[c]? = some (.sgBar g sg fl true mask) → flagsCover fl sp = true →
        laneInMask mask li = true → laneInMask mask lk = true →
        laneInMask (barLanes'.getD (g, sg) 0) lk = true := by
      intro a c g sg fl mask li lk hac hcj har has hcsg hfl hmi hmk
      by_cases hceq : c = j
      · subst hceq
        rw [hget] at hcsg
        have hx0 : x0 = .sgBar g sg fl true mask := Option.some.inj hcsg
        have hsi := hSeen a g sg li hac har has
        have hhit := and_ne_zero_of_laneInMask hsi hmi
        dsimp only [barLanes']
        rw [hx0]
        simp only [hfl, hhit, Bool.and_self, ↓reduceIte]
        exact hmOr32_self hmk
      · have hprev := hBar a c g sg fl mask li lk hac (by omega) har has hcsg hfl hmi hmk
        dsimp only [barLanes']
        cases x0 with
        | sgBar g' sg' fl' imb' mask' =>
          cases imb' with
          | false => exact hprev
          | true =>
            dsimp only
            split
            · exact hmOr32_mono hprev
            · exact hprev
        | _ => exact hprev
    intro a b hbj ha hsg
    by_cases heq : b = j
    · subst heq
      obtain ⟨c, g, sg, fl, mask, li, lk, hac, hcb, has, hbs, hcsg, hfl, hmi, hmk⟩ := hsg
      rw [hget] at hbs; simp only [Option.bind_some] at hbs
      have hbt := hBar a c g sg fl mask li lk hac hcb ha has hcsg hfl hmi hmk
      rw [hbs] at hnf
      cases hr : inR R b
      · simp [hbt, hr] at hnf
      · rfl
    · exact checkSgBarGo_sound (j + 1) seenLanes' barLanes' h hSeen' hBar' a b (by omega) ha hsg
  · rename_i hge
    intro a b hbj _ hsg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hbs, _⟩ := hsg
    have hlt : b < u.size := by
      cases hget : u[b]? with
      | none => rw [hget] at hbs; cases hbs
      | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
    omega
termination_by u.size - j


theorem checkSgBarB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool}
    (h : checkSgBarB u sp R = true) :
    ∀ a b, inR R a = true → SgBarOrd u sp a b → inR R b = true :=
  fun a b ha hsg =>
    checkSgBarGo_sound 0 {} {} h
      (fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun _ _ _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      a b (Nat.zero_le _) ha hsg


/-! ### 4. Synchronizes-with & release-sequence closure checker (`checkOverSwB`) -/


/-- Publication containment invariant: `PubHas P sw gw tw fp` means `P` records `(sw, gw, tw)` on `fp`. -/
def PubHas (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) : Prop :=
  match sw with
  | .device => P.dev.contains fp = true ∧ P.tg.contains (fp, gw) = true ∧ P.th.contains (fp, gw, tw) = true
  | .threadgroup => P.tg.contains (fp, gw) = true ∧ P.th.contains (fp, gw, tw) = true
  | .thread => True


private theorem pubHas_add_self (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) :
    PubHas (P.add sw gw tw fp) sw gw tw fp := by
  cases sw <;> simp [PubHas, Pub.add, Std.HashSet.contains_insert]


private theorem pubHas_add_mono {P : Pub} {sw sw' : SyncScope} {gw tw gw' tw' : Nat} {fp fp' : Fp}
    (h : PubHas P sw gw tw fp) : PubHas (P.add sw' gw' tw' fp') sw gw tw fp := by
  cases sw <;> cases sw' <;> simp [PubHas, Pub.add, Std.HashSet.contains_insert] at h ⊢ <;>
    simp_all


private theorem pubHit_of_pubHas {P : Pub} {sw sr : SyncScope} {gw tw gr tr : Nat} {fp : Fp}
    (hp : PubHas P sw gw tw fp)
    (hsw : sw.includes gw tw gr tr = true) (hsr : sr.includes gw tw gr tr = true) :
    P.hit sr gr fp = true := by
  cases sr <;> cases sw <;>
    simp only [SyncScope.includes, beq_iff_eq] at hsw hsr <;>
    simp only [PubHas] at hp <;>
    simp only [Pub.hit, Bool.or_eq_true] <;>
    simp_all


private theorem pubHas_propRmwGo_mono {u : Array SyncItem} (j : Nat) {P : Pub}
    {gw tw : Nat} {fp : Fp} {s : SyncScope} (h : PubHas P s gw tw fp) :
    PubHas (propRmwGo u j P) s gw tw fp := by
  unfold propRmwGo
  split
  · rename_i hj
    have hstep : PubHas (match u[j] with
        | .acc a _ sc true =>
          if a.atomic && a.write then
            let fp' : Fp := (a.loc, a.size)
            if P.hit sc a.tg fp' then P.add sc a.tg a.th fp' else P
          else P
        | .acc a _ .device false =>
          if a.atomic && a.write then
            let fp' : Fp := (a.loc, a.size)
            if P.th.contains (fp', a.tg, a.th) then P.add .device a.tg a.th fp' else P
          else P
        | _ => P) s gw tw fp := by
      cases u[j] with
      | acc a o sc rmw =>
        cases rmw with
        | true =>
          dsimp only
          split
          · split
            · exact pubHas_add_mono h
            · exact h
          · exact h
        | false =>
          cases sc <;> try exact h
          dsimp only
          split
          · split
            · exact pubHas_add_mono h
            · exact h
          · exact h
      | _ => exact h
    exact pubHas_propRmwGo_mono (j + 1) hstep
  · exact h
termination_by u.size - j


private theorem pubHas_propRmwPub_mono {u : Array SyncItem} {P : Pub} {s : SyncScope}
    {gw tw : Nat} {fp : Fp} (h : PubHas P s gw tw fp) : PubHas (propRmwPub u P) s gw tw fp :=
  pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 h)))


private theorem checkRmwClosedGo_sound {u : Array SyncItem} {P : Pub} (j : Nat)
    (h : checkRmwClosedGo u P j = true) :
    (∀ w fp sw gw tw, j ≤ w → IsRmwAt u w fp sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.hit sw gw fp = true → PubHas P sw gw tw fp) ∧
    (∀ w fp sw gw tw, j ≤ w → IsAtomicWriteAt u w fp sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.tg.contains (fp, gw) = true → P.th.contains (fp, gw, tw) = true →
      PubHas P sw gw tw fp) := by
  unfold checkRmwClosedGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    simp only [Bool.and_eq_true] at h
    obtain ⟨hok, hrest⟩ := h
    obtain ⟨ihRmw, ihPo⟩ := checkRmwClosedGo_sound (j + 1) hrest
    refine ⟨?_, ?_⟩
    · intro w fp sw gw tw hw hrmw hwt hhit
      by_cases hweq : w = j
      · subst hweq
        obtain ⟨a, o, hwu, hat, hwr, hloc, hsz⟩ := hrmw
        have hu : u[w] = .acc a o sw true := Option.some.inj (hget.symm.trans hwu)
        rw [hwu] at hwt
        simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, rfl⟩ := hwt
        have hfp : (a.loc, a.size) = fp := Prod.ext hloc hsz
        rw [hu] at hok
        cases sw with
        | thread => trivial
        | threadgroup =>
          dsimp only at hok
          simp only [hat, hwr, Bool.and_self, ↓reduceIte, hfp, hhit, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, and_self] at hok
          exact hok
        | device =>
          dsimp only at hok
          simp only [hat, hwr, Bool.and_self, ↓reduceIte, hfp, hhit, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, and_self] at hok
          exact ⟨hok.1.1, hok.1.2, hok.2⟩
      · exact ihRmw w fp sw gw tw (by omega) hrmw hwt hhit
    · intro w fp sw gw tw hw haw hwt htg hth
      by_cases hweq : w = j
      · subst hweq
        obtain ⟨a, o, rmw, hwu, hat, hwr, hloc, hsz⟩ := haw
        have hu : u[w] = .acc a o sw rmw := Option.some.inj (hget.symm.trans hwu)
        rw [hwu] at hwt
        simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, rfl⟩ := hwt
        have hfp : (a.loc, a.size) = fp := Prod.ext hloc hsz
        rw [hu] at hok
        cases sw with
        | thread => trivial
        | threadgroup => exact ⟨htg, hth⟩
        | device =>
          cases rmw with
          | true =>
            have hhit : P.hit .device a.tg fp = true := by simp [Pub.hit, htg]
            dsimp only at hok
            simp only [hat, hwr, Bool.and_self, ↓reduceIte, hfp, hhit, Bool.not_true, Bool.false_or,
              Bool.and_eq_true, and_self] at hok
            exact ⟨hok.1.1, hok.1.2, hok.2⟩
          | false =>
            dsimp only at hok
            simp only [hat, hwr, Bool.and_self, ↓reduceIte, hfp, hth, Bool.not_true, Bool.false_or,
              Bool.and_eq_true, and_self] at hok
            exact ⟨hok.1, hok.2, hth⟩
      · exact ihPo w fp sw gw tw (by omega) haw hwt htg hth
  · rename_i hge
    refine ⟨?_, ?_⟩
    · intro w fp sw gw tw hw hrmw _ _
      obtain ⟨_, _, hwu, _⟩ := hrmw
      have hlt : w < u.size := (Array.getElem?_eq_some_iff.mp hwu).1
      omega
    · intro w fp sw gw tw hw haw _ _ _
      obtain ⟨_, _, _, hwu, _⟩ := haw
      have hlt : w < u.size := (Array.getElem?_eq_some_iff.mp hwu).1
      omega
termination_by u.size - j


private theorem checkRmwClosedB_sound {u : Array SyncItem} {P : Pub}
    (h : checkRmwClosedB u P = true) :
    (∀ w fp sw gw tw, IsRmwAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.hit sw gw fp = true → PubHas P sw gw tw fp) ∧
    (∀ w fp sw gw tw, IsAtomicWriteAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.tg.contains (fp, gw) = true → P.th.contains (fp, gw, tw) = true →
      PubHas P sw gw tw fp) := by
  obtain ⟨h1, h2⟩ := checkRmwClosedGo_sound 0 h
  exact ⟨fun w fp sw gw tw => h1 w fp sw gw tw (Nat.zero_le _),
         fun w fp sw gw tw => h2 w fp sw gw tw (Nat.zero_le _)⟩


private theorem ftOnPartBarSc_mono {ft : FTrack} {g : Nat} {ps : Array Bool} {sc : SyncScope}
    {b : Std.HashSet (Nat × Nat × SyncScope)} {k : Nat × Nat × SyncScope}
    (h : b.contains k = true) : (ftOnPartBarSc ft g ps sc b).contains k = true := by
  unfold ftOnPartBarSc
  split
  · exact insertPartBy_mono h
  · exact h


private theorem ftOnPartBarSc_hit {ft : FTrack} {g th th' : Nat} {ps : Array Bool} {sc : SyncScope}
    (b : Std.HashSet (Nat × Nat × SyncScope))
    (hth : ft.th.contains (g, th, sc) = true)
    (hp : ps.getD th false = true) (hp' : ps.getD th' false = true) :
    (ftOnPartBarSc ft g ps sc b).contains (g, th', sc) = true := by
  unfold ftOnPartBarSc
  have hcond : ((List.range ps.size).any fun t => ps.getD t false && ft.th.contains (g, t, sc)) = true := by
    rw [List.any_eq_true]
    exact ⟨th, List.mem_range.mpr (array_getD_true_lt hp), by simp [hp, hth]⟩
  rw [ite_eq_left hcond]
  exact insertPartBy_mem b (fun t => (g, t, sc)) hp'


private theorem ft_onBar_th (ft : FTrack) (g : Nat) (part : Option (Array Bool)) :
    (ft.onBar g part).th = ft.th := by
  unfold FTrack.onBar; cases part <;> rfl


private theorem ft_onBar_tgSeen (ft : FTrack) (g : Nat) (part : Option (Array Bool)) :
    (ft.onBar g part).tgSeen = ft.tgSeen := by
  unfold FTrack.onBar; cases part <;> rfl


private theorem ft_onBar_sgSeen (ft : FTrack) (g : Nat) (part : Option (Array Bool)) :
    (ft.onBar g part).sgSeen = ft.sgSeen := by
  unfold FTrack.onBar; cases part <;> rfl


private theorem ft_onBar_sgBar (ft : FTrack) (g : Nat) (part : Option (Array Bool)) :
    (ft.onBar g part).sgBar = ft.sgBar := by
  unfold FTrack.onBar; cases part <;> rfl


private theorem ft_onBar_mono {ft : FTrack} {g g' th' : Nat} {part : Option (Array Bool)}
    {sc : SyncScope}
    (h : ft.tgBar.contains (g', sc) = true ∨ ft.tgBarTh.contains (g', th', sc) = true) :
    (ft.onBar g part).tgBar.contains (g', sc) = true ∨
      (ft.onBar g part).tgBarTh.contains (g', th', sc) = true := by
  unfold FTrack.onBar
  cases part with
  | none =>
    rcases h with h1 | h2
    · exact .inl (hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_mono h1)))
    · exact .inr h2
  | some ps =>
    rcases h with h1 | h2
    · exact .inl h1
    · exact .inr (ftOnPartBarSc_mono (ftOnPartBarSc_mono (ftOnPartBarSc_mono h2)))


private theorem ft_onBar_hit {ft : FTrack} {g th th' : Nat} {part : Option (Array Bool)}
    {sc : SyncScope}
    (hth : ft.th.contains (g, th, sc) = true) (hseen : ft.tgSeen.contains (g, sc) = true)
    (hp : partAllowsTh part th = true) (hp' : partAllowsTh part th' = true) :
    (ft.onBar g part).tgBar.contains (g, sc) = true ∨
      (ft.onBar g part).tgBarTh.contains (g, th', sc) = true := by
  unfold FTrack.onBar
  cases part with
  | none =>
    left
    cases sc
    · exact hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_self hseen))
    · exact hsInsertIf_mono (hsInsertIf_self hseen)
    · exact hsInsertIf_self hseen
  | some ps =>
    right
    simp only [partAllowsTh] at hp hp'
    cases sc
    · exact ftOnPartBarSc_mono (ftOnPartBarSc_mono (ftOnPartBarSc_hit _ hth hp hp'))
    · exact ftOnPartBarSc_mono (ftOnPartBarSc_hit _ hth hp hp')
    · exact ftOnPartBarSc_hit _ hth hp hp'


private theorem ft_onSgBar_th (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    (ft.onSgBar g sg isMemBar mask).th = ft.th := by
  unfold FTrack.onSgBar; cases isMemBar <;> rfl


private theorem ft_onSgBar_tgSeen (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    (ft.onSgBar g sg isMemBar mask).tgSeen = ft.tgSeen := by
  unfold FTrack.onSgBar; cases isMemBar <;> rfl


private theorem ft_onSgBar_tgBar (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    (ft.onSgBar g sg isMemBar mask).tgBar = ft.tgBar := by
  unfold FTrack.onSgBar; cases isMemBar <;> rfl


private theorem ft_onSgBar_tgBarTh (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    (ft.onSgBar g sg isMemBar mask).tgBarTh = ft.tgBarTh := by
  unfold FTrack.onSgBar; cases isMemBar <;> rfl


private theorem ft_onSgBar_sgSeen (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    (ft.onSgBar g sg isMemBar mask).sgSeen = ft.sgSeen := by
  unfold FTrack.onSgBar; cases isMemBar <;> rfl


private theorem ft_onSgBar_mono {ft : FTrack} {g sg g' sg' l : Nat} {isMemBar : Bool}
    {mask : UInt32} {sc : SyncScope}
    (h : laneInMask (ft.sgBar.getD (g', sg', sc) 0) l = true) :
    laneInMask ((ft.onSgBar g sg isMemBar mask).sgBar.getD (g', sg', sc) 0) l = true := by
  unfold FTrack.onSgBar
  cases isMemBar
  · exact h
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hmOr32If_mono (hmOr32If_mono (hmOr32If_mono h))


private theorem ft_onSgBar_hit {ft : FTrack} {g sg li lk : Nat} {mask : UInt32} {sc : SyncScope}
    (hs : laneInMask (ft.sgSeen.getD (g, sg, sc) 0) li = true)
    (hmi : laneInMask mask li = true) (hmk : laneInMask mask lk = true) :
    laneInMask ((ft.onSgBar g sg true mask).sgBar.getD (g, sg, sc) 0) lk = true := by
  have hhit := and_ne_zero_of_laneInMask hs hmi
  unfold FTrack.onSgBar
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases sc
  · exact hmOr32If_mono (hmOr32If_mono (hmOr32If_self hhit hmk))
  · exact hmOr32If_mono (hmOr32If_self hhit hmk)
  · exact hmOr32If_self hhit hmk


private theorem laneInMask_mod (mask : UInt32) (th : Nat) :
    laneInMask mask (th % SIMD) = laneInMask mask th := by
  simp [laneInMask, laneBit, Nat.mod_mod]


/-- Invariant of `collectPubGo` at index `j`: `ft` captures every space-covering release fence in
`R` before `j` (and participating execution barriers / SIMD-group barriers after them before `j`),
and `P` captures every directly released atomic write before `j`. -/
structure FwdInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (ft : FTrack)
    (P : Pub) : Prop where
  th : ∀ p g th o sc fl, p < j → inR R p = true → u[p]? = some (.fence g th o sc fl) →
    isRel o = true → flagsCover fl sp = true →
    ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
    laneInMask (ft.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true
  bar : ∀ p c g th o sc fl flb part th', p < c → c < j → inR R p = true →
    u[p]? = some (.fence g th o sc fl) → isRel o = true → flagsCover fl sp = true →
    u[c]? = some (.bar g flb part) → partAllowsTh part th = true → partAllowsTh part th' = true →
    ft.tgBar.contains (g, sc) = true ∨ ft.tgBarTh.contains (g, th', sc) = true
  sg : ∀ p c g th o sc fl fls mask lk, p < c → c < j → inR R p = true →
    u[p]? = some (.fence g th o sc fl) → isRel o = true → flagsCover fl sp = true →
    u[c]? = some (.sgBar g (th / SIMD) fls true mask) →
    laneInMask mask (th % SIMD) = true → laneInMask mask lk = true →
    laneInMask (ft.sgBar.getD (g, th / SIMD, sc) 0) lk = true
  pub : ∀ p w fp sw gw tw, w < j → inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp


/-- Dual backward invariant of `checkAcqGo` at index `j`: `ft` captures every space-covering
acquire fence `q ∉ R` with `q ≥ j` (and participating execution barriers / SIMD-group barriers
before them with `c ≥ j`). -/
structure BwdInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
    (ft : FTrack) : Prop where
  th : ∀ q g th o sc fl, j ≤ q → inR R q = false → u[q]? = some (.fence g th o sc fl) →
    isAcq o = true → flagsCover fl sp = true →
    ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
    laneInMask (ft.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true
  bar : ∀ c q g th o sc fl flb part th', j ≤ c → c < q → inR R q = false →
    u[q]? = some (.fence g th o sc fl) → isAcq o = true → flagsCover fl sp = true →
    u[c]? = some (.bar g flb part) → partAllowsTh part th = true → partAllowsTh part th' = true →
    ft.tgBar.contains (g, sc) = true ∨ ft.tgBarTh.contains (g, th', sc) = true
  sg : ∀ c q g th o sc fl fls mask li, j ≤ c → c < q → inR R q = false →
    u[q]? = some (.fence g th o sc fl) → isAcq o = true → flagsCover fl sp = true →
    u[c]? = some (.sgBar g (th / SIMD) fls true mask) →
    laneInMask mask (th % SIMD) = true → laneInMask mask li = true →
    laneInMask (ft.sgBar.getD (g, th / SIMD, sc) 0) li = true



private theorem fwdInv_addFence_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {g0 th0 fl0 : Nat} {o0 : IR.Ordering} {sc0 : SyncScope}
    (hj : u[j]? = some (.fence g0 th0 o0 sc0 fl0)) (hI : FwdInv u sp R j ft P) :
    FwdInv u sp R (j + 1) (if inR R j && isRel o0 && flagsCover fl0 sp then ft.addFence g0 th0 sc0 else ft) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hrel hfl
    by_cases heq : p = j
    · subst heq
      rw [hj] at hup; cases hup
      rw [ite_eq_left (by simp [hRp, hrel, hfl])]
      refine ⟨hs_insert_self _ _, hs_insert_self _ _, ?_⟩
      simpa [FTrack.addFence, laneInMask_mod] using
        hmOr32_self (m := ft.sgSeen) (k := (g0, th0 / SIMD, sc0)) (laneInMask_self th0)
    · have h0 := hI.th p g th o sc fl (by omega) hRp hup hrel hfl
      split
      · exact ⟨hs_insert_mono h0.1, hs_insert_mono h0.2.1, hmOr32_mono h0.2.2⟩
      · exact h0
  · intro p c g th o sc fl flb part th' hpc hcj hRp hup hrel hfl hcb hp1 hp2
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · have h0 := hI.bar p c g th o sc fl flb part th' hpc (by omega) hRp hup hrel hfl hcb hp1 hp2
      split <;> exact h0
  · intro p c g th o sc fl fls mask lk hpc hcj hRp hup hrel hfl hcsg hmi hmk
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · have h0 := hI.sg p c g th o sc fl fls mask lk hpc (by omega) hRp hup hrel hfl hcsg hmi hmk
      split <;> exact h0
  · intro p w fp sw gw tw hw hRp hwr hrel hwt
    by_cases hweq : w = j
    · subst hweq; obtain ⟨_, _, _, _, hwu, _⟩ := hwr; rw [hj] at hwu; cases hwu
    · exact hI.pub p w fp sw gw tw (by omega) hRp hwr hrel hwt


private theorem fwdInv_bar_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {g0 fl0 : Nat} {part0 : Option (Array Bool)}
    (hj : u[j]? = some (.bar g0 fl0 part0)) (hI : FwdInv u sp R j ft P) :
    FwdInv u sp R (j + 1) (ft.onBar g0 part0) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hrel hfl
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · rw [ft_onBar_th, ft_onBar_tgSeen, ft_onBar_sgSeen]
      exact hI.th p g th o sc fl (by omega) hRp hup hrel hfl
  · intro p c g th o sc fl flb part th' hpc hcj hRp hup hrel hfl hcb hp1 hp2
    by_cases hceq : c = j
    · subst hceq
      rw [hj] at hcb; cases hcb
      have ht := hI.th p g0 th o sc fl hpc hRp hup hrel hfl
      exact ft_onBar_hit ht.1 ht.2.1 hp1 hp2
    · exact ft_onBar_mono (hI.bar p c g th o sc fl flb part th' hpc (by omega) hRp hup hrel hfl hcb hp1 hp2)
  · intro p c g th o sc fl fls mask lk hpc hcj hRp hup hrel hfl hcsg hmi hmk
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · rw [ft_onBar_sgBar]
      exact hI.sg p c g th o sc fl fls mask lk hpc (by omega) hRp hup hrel hfl hcsg hmi hmk
  · intro p w fp sw gw tw hw hRp hwr hrel hwt
    by_cases hweq : w = j
    · subst hweq; obtain ⟨_, _, _, _, hwu, _⟩ := hwr; rw [hj] at hwu; cases hwu
    · exact hI.pub p w fp sw gw tw (by omega) hRp hwr hrel hwt


private theorem fwdInv_sgBar_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {g0 sg0 fl0 : Nat} {imb0 : Bool} {mask0 : UInt32}
    (hj : u[j]? = some (.sgBar g0 sg0 fl0 imb0 mask0)) (hI : FwdInv u sp R j ft P) :
    FwdInv u sp R (j + 1) (ft.onSgBar g0 sg0 imb0 mask0) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hrel hfl
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · rw [ft_onSgBar_th, ft_onSgBar_tgSeen, ft_onSgBar_sgSeen]
      exact hI.th p g th o sc fl (by omega) hRp hup hrel hfl
  · intro p c g th o sc fl flb part th' hpc hcj hRp hup hrel hfl hcb hp1 hp2
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · rw [ft_onSgBar_tgBar, ft_onSgBar_tgBarTh]
      exact hI.bar p c g th o sc fl flb part th' hpc (by omega) hRp hup hrel hfl hcb hp1 hp2
  · intro p c g th o sc fl fls mask lk hpc hcj hRp hup hrel hfl hcsg hmi hmk
    by_cases hceq : c = j
    · subst hceq
      rw [hj] at hcsg; cases hcsg
      exact ft_onSgBar_hit (hI.th p g0 th o sc fl hpc hRp hup hrel hfl).2.2 hmi hmk
    · exact ft_onSgBar_mono (hI.sg p c g th o sc fl fls mask lk hpc (by omega) hRp hup hrel hfl hcsg hmi hmk)
  · intro p w fp sw gw tw hw hRp hwr hrel hwt
    by_cases hweq : w = j
    · subst hweq; obtain ⟨_, _, _, _, hwu, _⟩ := hwr; rw [hj] at hwu; cases hwu
    · exact hI.pub p w fp sw gw tw (by omega) hRp hwr hrel hwt


private theorem fwdInv_ft_has {u : Array SyncItem} {sp : Nat} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {a : Acc} {o : IR.Ordering} {s0 : SyncScope} {rmw : Bool}
    (hj : u[j]? = some (.acc a o s0 rmw)) (hI : FwdInv u sp R j ft P)
    {p : Nat} {sw : SyncScope} (hRp : inR R p = true)
    (hint : ExecIntraOrd u p j) (g th fl : Nat) (o' : IR.Ordering)
    (hfp : u[p]? = some (.fence g th o' sw fl)) (hro : isRel o' = true)
    (hfl : flagsCover fl sp = true) :
    ft.has a.tg a.th sw = true := by
  unfold FTrack.has
  simp only [Bool.or_eq_true]
  rcases hint with hpo | hbo | hsg
  · obtain ⟨hpj, q, hpq, hjq⟩ := hpo
    rw [hfp] at hpq; rw [hj] at hjq
    simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq] at hpq hjq
    have heq : (g, th) = (a.tg, a.th) := hpq.trans hjq.symm
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [← h1, ← h2]
    exact Or.inl (Or.inl (Or.inl (hI.th p g th o' sw fl hpj hRp hfp hro hfl).1))
  · obtain ⟨c, x, y, flb, part, hpc, hcj, hpx, hjy, hxy, hcb, hpxp, hjyp⟩ := hbo
    rw [hfp] at hpx; cases hpx
    rw [hj] at hjy; cases hjy
    simp only [SyncItem.tg] at hxy hcb
    simp only [partAllows, SyncItem.thread?] at hpxp hjyp
    rw [← hxy]
    rcases hI.bar p c g th o' sw fl flb part a.th hpc hcj hRp hfp hro hfl hcb hpxp hjyp with h1 | h2
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h2)
  · obtain ⟨c, g', sg', fls, mask, li, lk, hpc, hcj, hps, hjs, hcsg, hmi, hmk⟩ := hsg
    rw [hfp] at hps; rw [hj] at hjs
    simp only [Option.bind_some, SyncItem.simdLane?, Option.some.injEq, Prod.mk.injEq] at hps hjs
    obtain ⟨rfl, rfl, rfl⟩ := hps
    obtain ⟨hg, hsg', hlk⟩ := hjs
    rw [hg, hsg', ← laneInMask_mod, hlk]
    exact Or.inr (hI.sg p c g th o' sw fl fls mask lk hpc hcj hRp hfp hro hfl hcsg hmi hmk)


private theorem collectPubGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (ft : FTrack) (P : Pub) (hI : FwdInv u sp R j ft P) :
    ∀ p w fp sw gw tw, inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      PubHas (collectPubGo u sp R j ft P) sw gw tw fp := by
  unfold collectPubGo
  split
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    cases hu : u[j] with
    | fence g th o sc fl =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (fwdInv_addFence_step hget hI)
    | bar g fl part =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (fwdInv_bar_step hget hI)
    | sgBar g sg fl imb mask =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (fwdInv_sgBar_step hget hI)
    | acc a o s0 rmw =>
      rw [hu] at hget
      dsimp only
      by_cases haw : a.atomic && a.write
      · simp only [haw, ↓reduceIte]
        let fp0 : Fp := (a.loc, a.size)
        let has (sc : SyncScope) : Bool :=
          (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let P1 := if has .threadgroup then P.add .threadgroup a.tg a.th fp0 else P
        let P2 := if has .device then P1.add .device a.tg a.th fp0 else P1
        have hmono1 : ∀ sw gw tw fp, PubHas P sw gw tw fp → PubHas P1 sw gw tw fp := by
          intro sw gw tw fp hp; dsimp only [P1]; split
          · exact pubHas_add_mono hp
          · exact hp
        have hmono2 : ∀ sw gw tw fp, PubHas P1 sw gw tw fp → PubHas P2 sw gw tw fp := by
          intro sw gw tw fp hp; dsimp only [P2]; split
          · exact pubHas_add_mono hp
          · exact hp
        have hI' : FwdInv u sp R (j + 1) ft P2 := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p g th o' sc fl hp hRp hup hrel hfl
            by_cases heq : p = j
            · subst heq; rw [hget] at hup; cases hup
            · exact hI.th p g th o' sc fl (by omega) hRp hup hrel hfl
          · intro p c g th o' sc fl flb part th' hpc hcj hRp hup hrel hfl hcb hp1 hp2
            by_cases hceq : c = j
            · subst hceq; rw [hget] at hcb; cases hcb
            · exact hI.bar p c g th o' sc fl flb part th' hpc (by omega) hRp hup hrel hfl hcb hp1 hp2
          · intro p c g th o' sc fl fls mask lk hpc hcj hRp hup hrel hfl hcsg hmi hmk
            by_cases hceq : c = j
            · subst hceq; rw [hget] at hcsg; cases hcsg
            · exact hI.sg p c g th o' sc fl fls mask lk hpc (by omega) hRp hup hrel hfl hcsg hmi hmk
          · intro p w fp sw gw tw hw hRp hwr hrel hwt
            by_cases hweq : w = j
            · subst hweq
              obtain ⟨a', o', s0', rmw', hwu, _, hloc, hsz⟩ := hwr
              rw [hget] at hwu; cases hwu
              rw [hget] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq,
                Prod.mk.injEq] at hwt
              obtain ⟨rfl, rfl⟩ := hwt
              have hfp : fp0 = fp := Prod.ext hloc hsz
              have hhas : has sw = true := by
                obtain ⟨a2, o2, s2, rmw2, hwu2, _, hcase⟩ := hrel
                rw [hget] at hwu2; cases hwu2
                dsimp only [has]
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                rcases hcase with ⟨rfl, hro, rfl⟩ | ⟨hint, g', th', o', fl', hfp', hro, hfl⟩
                · exact Or.inl ⟨⟨hRp, hro⟩, rfl⟩
                · exact Or.inr (fwdInv_ft_has hget hI hRp hint g' th' fl' o' hfp' hro hfl)
              rw [← hfp]
              cases sw with
              | thread => trivial
              | threadgroup =>
                apply hmono2
                dsimp only [P1]; rw [ite_eq_left hhas]; exact pubHas_add_self P .threadgroup a.tg a.th fp0
              | device =>
                dsimp only [P2]; rw [ite_eq_left hhas]; exact pubHas_add_self P1 .device a.tg a.th fp0
            · exact hmono2 _ _ _ _ (hmono1 _ _ _ _
                (hI.pub p w fp sw gw tw (by omega) hRp hwr hrel hwt))
        exact collectPubGo_sound (j + 1) ft P2 hI'
      · simp only [haw, Bool.false_eq_true, ↓reduceIte]
        have hI' : FwdInv u sp R (j + 1) ft P := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p g th o' sc fl hp hRp hup hrel hfl
            by_cases heq : p = j
            · subst heq; rw [hget] at hup; cases hup
            · exact hI.th p g th o' sc fl (by omega) hRp hup hrel hfl
          · intro p c g th o' sc fl flb part th' hpc hcj hRp hup hrel hfl hcb hp1 hp2
            by_cases hceq : c = j
            · subst hceq; rw [hget] at hcb; cases hcb
            · exact hI.bar p c g th o' sc fl flb part th' hpc (by omega) hRp hup hrel hfl hcb hp1 hp2
          · intro p c g th o' sc fl fls mask lk hpc hcj hRp hup hrel hfl hcsg hmi hmk
            by_cases hceq : c = j
            · subst hceq; rw [hget] at hcsg; cases hcsg
            · exact hI.sg p c g th o' sc fl fls mask lk hpc (by omega) hRp hup hrel hfl hcsg hmi hmk
          · intro p w fp sw gw tw hw hRp hwr hrel hwt
            by_cases hweq : w = j
            · subst hweq
              obtain ⟨a', o', s0', rmw', hwu, hwrite, _⟩ := hwr
              obtain ⟨a2, o2, s2, rmw2, hwu2, hat, _⟩ := hrel
              rw [hget] at hwu hwu2; cases hwu; cases hwu2
              simp [hat, hwrite] at haw
            · exact hI.pub p w fp sw gw tw (by omega) hRp hwr hrel hwt
        exact collectPubGo_sound (j + 1) ft P hI'
  · rename_i hge
    intro p w fp sw gw tw hRp hwr hrel hwt
    have hw : w < u.size := by
      obtain ⟨_, _, _, _, hwu, _⟩ := hwr
      exact (Array.getElem?_eq_some_iff.mp hwu).1
    exact hI.pub p w fp sw gw tw (by omega) hRp hwr hrel hwt
termination_by u.size - j


private theorem bwdInv_ft_has {u : Array SyncItem} {sp : Nat} {R : Array Bool} {j : Nat}
    {ft : FTrack} {b : Acc} {o : IR.Ordering} {s0 : SyncScope} {rmw : Bool}
    (hj : u[j]? = some (.acc b o s0 rmw)) (hI : BwdInv u sp R (j + 1) ft)
    {q : Nat} {sr : SyncScope} (hRq : inR R q = false)
    (hint : ExecIntraOrd u j q) (g th fl : Nat) (o' : IR.Ordering)
    (hfq : u[q]? = some (.fence g th o' sr fl)) (hao : isAcq o' = true)
    (hfl : flagsCover fl sp = true) :
    ft.has b.tg b.th sr = true := by
  unfold FTrack.has
  simp only [Bool.or_eq_true]
  rcases hint with hpo | hbo | hsg
  · obtain ⟨hjq, p, hjp, hqp⟩ := hpo
    rw [hj] at hjp; rw [hfq] at hqp
    simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq] at hjp hqp
    have heq : (b.tg, b.th) = (g, th) := hjp.trans hqp.symm
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [h1, h2]
    exact Or.inl (Or.inl (Or.inl (hI.th q g th o' sr fl (by omega) hRq hfq hao hfl).1))
  · obtain ⟨c, x, y, flb, part, hjc, hcq, hjx, hqy, hxy, hcb, hjxp, hqyp⟩ := hbo
    rw [hj] at hjx; cases hjx
    rw [hfq] at hqy; cases hqy
    simp only [SyncItem.tg] at hxy hcb
    simp only [partAllows, SyncItem.thread?] at hjxp hqyp
    rw [hxy] at hcb ⊢
    rcases hI.bar c q g th o' sr fl flb part b.th (by omega) hcq hRq hfq hao hfl hcb hqyp hjxp with h1 | h2
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h2)
  · obtain ⟨c, g', sg', fls, mask, li, lk, hjc, hcq, hjs, hqs, hcsg, hmi, hmk⟩ := hsg
    rw [hj] at hjs; rw [hfq] at hqs
    simp only [Option.bind_some, SyncItem.simdLane?, Option.some.injEq, Prod.mk.injEq] at hjs hqs
    obtain ⟨rfl, rfl, rfl⟩ := hqs
    obtain ⟨hg, hsg', hli⟩ := hjs
    rw [hg, hsg', ← laneInMask_mod, hli]
    exact Or.inr (hI.sg c q g th o' sr fl fls mask li (by omega) hcq hRq hfq hao hfl hcsg hmk hmi)


private theorem checkAcqGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} {P : Pub}
    (ft : FTrack) (n : Nat) (hn : n ≤ u.size)
    (h : checkAcqGo u sp R P ft n = true)
    (hI : BwdInv u sp R n ft) :
    ∀ r q fp sr gr tr, r < n → inR R q = false → ReadsFp u r fp → OverAcquire u sp r q sr →
      (u[r]?.bind SyncItem.thread?) = some (gr, tr) → P.hit sr gr fp = false := by
  induction n generalizing ft with
  | zero => intro r _ _ _ _ _ hr; omega
  | succ j ih =>
    have hj : j < u.size := by omega
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    unfold checkAcqGo at h
    rw [dite_eq_left hj] at h
    cases hu : u[j] with
    | fence g0 th0 o0 sc0 fl0 =>
      rw [hu] at h hget
      have hI' : BwdInv u sp R j (if !inR R j && isAcq o0 && flagsCover fl0 sp then ft.addFence g0 th0 sc0 else ft) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o sc fl hq hRq huq hacq hfl
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
            rw [ite_eq_left (by simp [hRq, hacq, hfl])]
            refine ⟨hs_insert_self _ _, hs_insert_self _ _, ?_⟩
            simpa [FTrack.addFence, laneInMask_mod] using
              hmOr32_self (m := ft.sgSeen) (k := (g0, th0 / SIMD, sc0)) (laneInMask_self th0)
          · have h0 := hI.th q g th o sc fl (by omega) hRq huq hacq hfl
            split
            · exact ⟨hs_insert_mono h0.1, hs_insert_mono h0.2.1, hmOr32_mono h0.2.2⟩
            · exact h0
        · intro c q g th o sc fl flb part th' hcj hcq hRq huq hacq hfl hcb hp1 hp2
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
          · have h0 := hI.bar c q g th o sc fl flb part th' (by omega) hcq hRq huq hacq hfl hcb hp1 hp2
            split <;> exact h0
        · intro c q g th o sc fl fls mask li hcj hcq hRq huq hacq hfl hcsg hmk hmi
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
          · have h0 := hI.sg c q g th o sc fl fls mask li (by omega) hcq hRq huq hacq hfl hcsg hmk hmi
            split <;> exact h0
      intro r q fp sr gr tr hr hRq hrd hacq hrt
      by_cases hreq : r = j
      · subst hreq; obtain ⟨_, _, _, _, hru, _⟩ := hrd; rw [hget] at hru; cases hru
      · exact ih _ (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
    | bar g0 fl0 part0 =>
      rw [hu] at h hget
      have hI' : BwdInv u sp R j (ft.onBar g0 part0) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o sc fl hq hRq huq hacq hfl
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
          · rw [ft_onBar_th, ft_onBar_tgSeen, ft_onBar_sgSeen]
            exact hI.th q g th o sc fl (by omega) hRq huq hacq hfl
        · intro c q g th o sc fl flb part th' hcj hcq hRq huq hacq hfl hcb hp1 hp2
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
            have ht := hI.th q g0 th o sc fl (by omega) hRq huq hacq hfl
            exact ft_onBar_hit ht.1 ht.2.1 hp1 hp2
          · exact ft_onBar_mono (hI.bar c q g th o sc fl flb part th' (by omega) hcq hRq huq hacq hfl hcb hp1 hp2)
        · intro c q g th o sc fl fls mask li hcj hcq hRq huq hacq hfl hcsg hmk hmi
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
          · rw [ft_onBar_sgBar]
            exact hI.sg c q g th o sc fl fls mask li (by omega) hcq hRq huq hacq hfl hcsg hmk hmi
      intro r q fp sr gr tr hr hRq hrd hacq hrt
      by_cases hreq : r = j
      · subst hreq; obtain ⟨_, _, _, _, hru, _⟩ := hrd; rw [hget] at hru; cases hru
      · exact ih _ (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
    | sgBar g0 sg0 fl0 imb0 mask0 =>
      rw [hu] at h hget
      have hI' : BwdInv u sp R j (ft.onSgBar g0 sg0 imb0 mask0) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o sc fl hq hRq huq hacq hfl
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
          · rw [ft_onSgBar_th, ft_onSgBar_tgSeen, ft_onSgBar_sgSeen]
            exact hI.th q g th o sc fl (by omega) hRq huq hacq hfl
        · intro c q g th o sc fl flb part th' hcj hcq hRq huq hacq hfl hcb hp1 hp2
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
          · rw [ft_onSgBar_tgBar, ft_onSgBar_tgBarTh]
            exact hI.bar c q g th o sc fl flb part th' (by omega) hcq hRq huq hacq hfl hcb hp1 hp2
        · intro c q g th o sc fl fls mask li hcj hcq hRq huq hacq hfl hcsg hmk hmi
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
            exact ft_onSgBar_hit (hI.th q g0 th o sc fl (by omega) hRq huq hacq hfl).2.2 hmk hmi
          · exact ft_onSgBar_mono (hI.sg c q g th o sc fl fls mask li (by omega) hcq hRq huq hacq hfl hcsg hmk hmi)
      intro r q fp sr gr tr hr hRq hrd hacq hrt
      by_cases hreq : r = j
      · subst hreq; obtain ⟨_, _, _, _, hru, _⟩ := hrd; rw [hget] at hru; cases hru
      · exact ih _ (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
    | acc b o s0 rmw =>
      rw [hu] at h hget
      dsimp only at h
      have hI' : BwdInv u sp R j ft := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o' sc fl hq hRq huq hacq hfl
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
          · exact hI.th q g th o' sc fl (by omega) hRq huq hacq hfl
        · intro c q g th o' sc fl flb part th' hcj hcq hRq huq hacq hfl hcb hp1 hp2
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
          · exact hI.bar c q g th o' sc fl flb part th' (by omega) hcq hRq huq hacq hfl hcb hp1 hp2
        · intro c q g th o' sc fl fls mask li hcj hcq hRq huq hacq hfl hcsg hmk hmi
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
          · exact hI.sg c q g th o' sc fl fls mask li (by omega) hcq hRq huq hacq hfl hcsg hmk hmi
      by_cases hat : b.atomic
      · simp only [hat, ↓reduceIte] at h
        let fp0 : Fp := (b.loc, b.size)
        let has (sr : SyncScope) : Bool :=
          (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
        let hit (sr : SyncScope) : Bool := has sr && P.hit sr b.tg fp0
        have hnh : (hit .threadgroup || hit .device) = false := by
          cases hc : (hit .threadgroup || hit .device)
          · rfl
          · simp [fp0, has, hit, hc] at h
        change (if (hit .threadgroup || hit .device) = true then false else _) = true at h
        rw [hnh] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        intro r q fp sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq
          obtain ⟨b', o', s0', rmw', hru, _, hloc, hsz⟩ := hrd
          rw [hget] at hru; cases hru
          rw [hget] at hrt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq,
            Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt
          have hfp : fp0 = fp := Prod.ext hloc hsz
          have hhas : has sr = true := by
            obtain ⟨b2, o2, s2, rmw2, hru2, _, hcase⟩ := hacq
            rw [hget] at hru2; cases hru2
            dsimp only [has]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rcases hcase with ⟨rfl, hao, rfl⟩ | ⟨hint, g', th', o', fl', hfq, hao, hfl⟩
            · exact Or.inl ⟨⟨by simp [hRq], hao⟩, rfl⟩
            · exact Or.inr (bwdInv_ft_has hget hI hRq hint g' th' fl' o' hfq hao hfl)
          cases hph : P.hit sr b.tg fp
          · rfl
          · have hhs : hit sr = true := by simp [hit, hhas, hfp, hph]
            cases sr with
            | thread => simp [Pub.hit] at hph
            | threadgroup => simp [hhs] at hnh
            | device => simp [hhs] at hnh
        · exact ih ft (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
      · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
        intro r q fp sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq
          obtain ⟨b2, o2, s2, rmw2, hru2, hat2, _⟩ := hacq
          rw [hget] at hru2; cases hru2
          exact absurd hat2 hat
        · exact ih ft (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt


theorem checkOverSwB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool}
    (h : checkOverSwB u sp R = true) :
    ∀ p q, inR R p = true → OverSw u sp p q → inR R q = true := by
  unfold checkOverSwB at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hrmwCl, hacqB⟩ := h
  let P0 := collectPubGo u sp R 0 {} {}
  let P := propRmwPub u P0
  have hPub0 := collectPubGo_sound (u := u) (sp := sp) (R := R) 0 {} {} ⟨
    fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
    fun _ _ _ _ _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
    fun _ _ _ _ _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
    fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
  obtain ⟨hRmw, hPoLoc⟩ := checkRmwClosedB_sound hrmwCl
  have hPubSeq : ∀ p w fp sw gw tw, inR R p = true → OverReleaseSeq u sp p w fp sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp := by
    intro p w fp sw gw tw hRp hseq hwt
    induction hseq generalizing gw tw with
    | head hwr hrel =>
      exact pubHas_propRmwPub_mono (hPub0 _ _ _ _ _ _ hRp hwr hrel hwt)
    | rmw _ hrmwAt h1 h2 hi1 hi2 ih =>
      have hp1 := ih _ _ h1
      have hhit := pubHit_of_pubHas hp1 hi1 hi2
      rw [h2] at hwt; cases hwt
      exact hRmw _ _ _ _ _ hrmwAt h2 hhit
    | @poLoc w1 w2 fp sw1 sw2 g1 t1 g2 t2 _ hpo haw h1 h2 hi1 hi2 ih =>
      have hp1 := ih g1 t1 h1
      obtain ⟨_, pt, hp1t, hp2t⟩ := hpo
      rw [h1] at hp1t; rw [h2] at hp2t
      have hgt : (g1, t1) = (g2, t2) := Option.some.inj (hp1t.trans hp2t.symm)
      obtain ⟨hgEq, htEq⟩ := Prod.mk.inj hgt
      rw [h2] at hwt; cases hwt
      have htgth : P.tg.contains (fp, g2) = true ∧ P.th.contains (fp, g2, t2) = true := by
        cases sw1 with
        | thread => simp [SyncScope.includes] at hi1
        | threadgroup => subst hgEq; subst htEq; exact hp1
        | device => subst hgEq; subst htEq; exact ⟨hp1.2.1, hp1.2.2⟩
      exact hPoLoc w2 fp sw2 g2 t2 haw h2 htgth.1 htgth.2
  have hBwd : BwdInv u sp R u.size {} := by
    refine ⟨?_, ?_, ?_⟩
    · intro q _ _ _ _ _ hq _ huq _ _
      have := (Array.getElem?_eq_some_iff.mp huq).1; omega
    · intro c q _ _ _ _ _ _ _ _ hcj hcq _ huq _ _ _ _ _
      have := (Array.getElem?_eq_some_iff.mp huq).1; omega
    · intro c q _ _ _ _ _ _ _ _ hcj hcq _ huq _ _ _ _ _
      have := (Array.getElem?_eq_some_iff.mp huq).1; omega
  have hAcq := checkAcqGo_sound {} u.size (Nat.le_refl _) hacqB hBwd
  intro p q hRp hsw
  cases hRq : inR R q
  · obtain ⟨w, r, fp, sw, sr, gw, tw, gr, tr, hrd, hseq, hacq, hwt, hrt, hisw, hisr⟩ := hsw
    have hp := hPubSeq p w fp sw gw tw hRp hseq hwt
    have hhit := pubHit_of_pubHas hp hisw hisr
    have hrlt : r < u.size := by
      obtain ⟨_, _, _, _, hru, _⟩ := hrd
      exact (Array.getElem?_eq_some_iff.mp hru).1
    have hno := hAcq r q fp sr gr tr hrlt hRq hrd hacq hrt
    rw [hhit] at hno; cases hno
  · rfl


/-! ### Combined cut checker -/


/-- **Certified cut soundness**: if `checkCutB u sp R i k = true`, then `¬ OverHb u sp i k`. -/
theorem checkCutB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} {i k : Nat}
    (h : checkCutB u sp R i k = true) : ¬ OverHb u sp i k := by
  unfold checkCutB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hi, hk⟩, hpo⟩, hbar⟩, hsg⟩, hsw⟩ := h
  exact not_overHb_of_closed hi hk
    (checkPoB_sound hpo) (checkBarB_sound hbar) (checkSgBarB_sound hsg) (checkOverSwB_sound hsw)


/-! ## Untrusted reachability search (`reachOverHb`) -/


/-! ## 64-bit batched multi-source propagation (`reachOverHbBatch`) -/


/-! ## Race predicate, write-write check, and verified judge -/


/-- Same-SIMD atomic conflicts are never promoted to `CONFIRMED` by `racySyncB`. -/
theorem sameSimdAtomicConflict_not_racySyncB {u : Array SyncItem} {i k : Nat} {x : Loc}
    (h : sameSimdAtomicConflict u i k x = true) : racySyncB u i k x = false := by
  unfold sameSimdAtomicConflict at h
  unfold racySyncB
  split at h
  · rename_i a _ sa _ b _ sb _ hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, htg⟩, _⟩, hsg⟩ := h
    simp [htg, hsg]
  · simp at h


private theorem checkBatchChunk_ok {u : Array SyncItem} {whole : Bool} {c : Claim}
    {cands : Array Pair} {sp0 : Nat} {bits : Array UInt64} {idx endIdx m : Nat} {p : Pair}
    {R1 R2 : Array Bool}
    (h : checkBatchChunk u whole c cands sp0 bits idx endIdx m = some (p, R1, R2)) :
    checkPairSyncB u whole c p R1 R2 = true := by
  unfold checkBatchChunk at h
  dsimp only at h
  split at h
  · split at h
    · exact checkBatchChunk_ok h
    · split at h
      · rename_i hc
        cases h
        exact (Bool.and_eq_true _ _ |>.mp hc).2
      · split at h
        · split at h
          · split at h
            · rename_i hc
              cases h
              exact (Bool.and_eq_true _ _ |>.mp hc).2
            · exact checkBatchChunk_ok h
          · exact checkBatchChunk_ok h
        · exact checkBatchChunk_ok h
  · cases h
termination_by endIdx - (idx + m)


private theorem findVerified_ok {u : Array SyncItem} {whole : Bool} {c : Claim} {cands : Array Pair}
    {idx : Nat} {p : Pair} {R1 R2 : Array Bool}
    (h : findVerified u whole c cands idx = some (p, R1, R2)) :
    checkPairSyncB u whole c p R1 R2 = true := by
  unfold findVerified at h
  split at h
  · dsimp only at h
    cases hc : checkBatchChunk u whole c cands cands[idx].x.space
        (reachOverHbBatch u (Id.run do
          let mut s : Array Nat := Array.mkEmpty ((min cands.size (idx + 32) - idx) * 2)
          for pos in [idx:min cands.size (idx + 32)] do
            if hp : pos < cands.size then
              let p := cands[pos]
              s := s.push p.i
              s := s.push p.k
          return s) 64 cands[idx].x.space)
        idx (min cands.size (idx + 32)) 0 with
    | some res =>
      rw [hc] at h
      cases h
      exact checkBatchChunk_ok hc
    | none =>
      rw [hc] at h
      exact findVerified_ok h
  · cases h
termination_by cands.size - idx
decreasing_by
  have : idx < min cands.size (idx + 32) := by omega
  omega


/-- **What a sync-judge confirmation means.** The confirmed pair passes `racySyncB`, `wwSyncOK`,
`atClaimSync`, and neither access happens before the other in `OverHb u p.x.space` (across all
valid `rf`). -/
theorem judgeSync_confirmed {u : Array SyncItem} {whole : Bool} {c : Claim} {p : Pair}
    (h : judgeSync u whole c = .confirmed p) :
    racySyncB u p.i p.k p.x = true ∧ wwSyncOK u whole p.i p.k p.x = true ∧
      (p.mine = p.i ∨ p.mine = p.k) ∧ atClaimSync u c p.mine = true ∧
      ¬ OverHb u p.x.space p.i p.k ∧ ¬ OverHb u p.x.space p.k p.i := by
  unfold judgeSync at h
  split at h
  · cases h
  · split at h
    · rename_i q R1 R2 _
      split at h
      · rename_i hc
        cases h
        unfold checkPairSyncB at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨hr, hw⟩, hm⟩, ha⟩, hc1⟩, hc2⟩ := hc
        exact ⟨hr, hw, hm, ha, checkCutB_sound hc1, checkCutB_sound hc2⟩
      · cases h
    · split at h
      · cases h
      · split at h <;> cases h


/-- **All-`rf` soundness for fences, ordered atomics, and release sequences.** If `judgeSync`
confirms a pair `p` on a sync-annotated trace `u`, then for **every** valid reads-from relation
`rf` (`ValidRf u rf`), `(p.i, p.k)` is a `SyncDataRace u rf` on byte `p.x`. -/
theorem judgeSync_sound {u : Array SyncItem} {whole : Bool} {c : Claim} {p : Pair}
    {rf : Nat → Nat → Loc → Prop}
    (h : judgeSync u whole c = .confirmed p)
    (hrf : ValidRf u rf) :
    SyncDataRace u rf p.i p.k p.x := by
  obtain ⟨hracy, _, _, _, hnik, hnki⟩ := judgeSync_confirmed h
  unfold racySyncB at hracy
  split at hracy
  · rename_i a o sc rmw b o' sc' rmw' hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hracy
    obtain ⟨⟨⟨⟨⟨_, hax⟩, hbx⟩, hw⟩, hat⟩, _⟩ := hracy
    exact ⟨a, b, o, o', sc, sc', rmw, rmw', hi, hk, hax, hbx, hw, hat,
      fun hhb => hnik (syncHb_le_overHb hrf hhb),
      fun hhb => hnki (syncHb_le_overHb hrf hhb)⟩
  · simp at hracy


end AIRLean.Check.SyncRace
