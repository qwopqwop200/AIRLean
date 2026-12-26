import AIRLean.Check.SyncRaceDefs
import AIRLean.Check.Relaxed
import AIRLean.IR.ProofUtil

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
open AIRLean.IR.ProofUtil

private theorem hs_insert_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a : α) : (s.insert a).contains a = true := by
  simp [Std.HashSet.contains_insert]

private theorem hs_insert_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {a b : α} (h : s.contains b = true) : (s.insert a).contains b = true := by
  simp [Std.HashSet.contains_insert, h]

private theorem hsInsertIf_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {c : Bool} {a b : α} (h : s.contains b = true) :
    (hsInsertIf s c a).contains b = true := by
  unfold hsInsertIf; split
  · exact hs_insert_mono h
  · exact h

private theorem hsInsertIf_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {c : Bool} {a : α} (hc : c = true) :
    (hsInsertIf s c a).contains a = true := by
  simp [hsInsertIf, hc]

private theorem insertPartBy_fold_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (ps : Array Bool) (f : Nat → α) (k : α) (l : List Nat) (acc : Std.HashSet α)
    (h : acc.contains k = true) :
    (l.foldl (fun a th => if ps.getD th false then a.insert (f th) else a) acc).contains k = true :=
  foldl_inv (P := fun (a : Std.HashSet α) => a.contains k = true) h fun a _ _ ha => by
    split
    · exact hs_insert_mono ha
    · exact ha

private theorem insertPartBy_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {ps : Array Bool} {f : Nat → α} {k : α} (h : s.contains k = true) :
    (insertPartBy s ps f).contains k = true :=
  insertPartBy_fold_mono ps f k (List.range ps.size) s h

private theorem insertPartBy_mem {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) {ps : Array Bool} (f : Nat → α) {th : Nat}
    (h : ps.getD th false = true) :
    (insertPartBy s ps f).contains (f th) = true := by
  have go : ∀ (l : List Nat) (acc : Std.HashSet α), th ∈ l →
      (l.foldl (fun a t => if ps.getD t false then a.insert (f t) else a) acc).contains (f th) = true := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons t rest ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [ite_eq_left h]
        exact insertPartBy_fold_mono ps f (f th) rest _ (hs_insert_self acc (f th))
      · exact ih _ hrest
  exact go (List.range ps.size) s (List.mem_range.mpr (array_getD_true_lt h))

private theorem laneBit_toBitVec (th : Nat) :
    (laneBit th).toBitVec = (1#32) <<< (th % SIMD) := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  change (1#32 : BitVec 32) <<< ((BitVec.ofNat 32 (th % SIMD)).toNat % 32) = (1#32) <<< (th % SIMD)
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : th % SIMD < 2 ^ 32), Nat.mod_eq_of_lt hlt]

private theorem laneInMask_iff_getLsbD (mask : UInt32) (th : Nat) :
    laneInMask mask th = true ↔ mask.toBitVec.getLsbD (th % SIMD) = true := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  unfold laneInMask
  simp only [bne_iff_ne, ne_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and, laneBit_toBitVec,
    UInt32.toBitVec_ofNat]
  constructor
  · intro hne
    cases h0 : mask.toBitVec.getLsbD (th % SIMD)
    · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.zero_testBit]
      by_cases heq : i = th % SIMD
      · subst heq; simp [h0]
      · by_cases hge : th % SIMD ≤ i
        · cases hd : i - th % SIMD with
          | zero => omega
          | succ d => simp [Nat.testBit_succ]
        · simp [show ¬ th % SIMD ≤ i by omega]
    · rfl
  · intro ht heq
    have hget := congrArg (fun bv => bv.getLsbD (th % SIMD)) heq
    simp [hlt] at hget
    rw [BitVec.getLsbD_eq_getElem hlt] at ht
    rw [ht] at hget; cases hget

private theorem laneInMask_self (th : Nat) : laneInMask (laneBit th) th = true := by
  have hlt : th % SIMD < 32 := Nat.mod_lt th (by decide)
  rw [laneInMask_iff_getLsbD, laneBit_toBitVec]; simp [hlt]

private theorem laneInMask_or_left {a b : UInt32} {th : Nat} (h : laneInMask a th = true) :
    laneInMask (a ||| b) th = true := by
  rw [laneInMask_iff_getLsbD] at h ⊢; simp [UInt32.toBitVec_or, BitVec.getLsbD_or, h]

private theorem laneInMask_or_right {a b : UInt32} {th : Nat} (h : laneInMask b th = true) :
    laneInMask (a ||| b) th = true := by
  rw [laneInMask_iff_getLsbD] at h ⊢; simp [UInt32.toBitVec_or, BitVec.getLsbD_or, h]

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
  unfold hmOr32; split
  · exact h
  · rw [Std.HashMap.getD_insert]; split
    · rename_i heq
      have hsame : m.getD k 0 = m.getD k' 0 := by
        simpa [Std.HashMap.getD_eq_getD_getElem?] using
          congrArg (Option.getD · 0) (Std.HashMap.getElem?_congr heq)
      exact hsame ▸ laneInMask_or_left h
    · exact h

private theorem hmOr32_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {k : α} {v : UInt32} {th : Nat}
    (hv : laneInMask v th = true) :
    laneInMask ((hmOr32 m k v).getD k 0) th = true := by
  have hnz : (v == 0) = false := by
    cases h : (v == 0); · rfl
    · have : v = 0 := by simpa using h
      subst this; rw [laneInMask_iff_getLsbD] at hv; simp at hv
  simp only [hmOr32, hnz, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getD_insert_self]
  exact laneInMask_or_right hv

private theorem hmOr32If_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {c : Bool} {k k' : α} {v : UInt32} {th : Nat}
    (h : laneInMask (m.getD k' 0) th = true) :
    laneInMask ((hmOr32If m c k v).getD k' 0) th = true := by
  unfold hmOr32If; split; exact hmOr32_mono h; exact h

private theorem hmOr32If_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α UInt32} {c : Bool} {k : α} {v : UInt32} {th : Nat}
    (hc : c = true) (hv : laneInMask v th = true) :
    laneInMask ((hmOr32If m c k v).getD k 0) th = true := by
  simp only [hmOr32If, hc, ↓reduceIte]; exact hmOr32_self hv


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
    (h : Release u sp p w sc) : OverRelease u sp p w sc :=
  let ⟨a, o, s0, rmw, hwu, hat, hc⟩ := h
  ⟨a, o, s0, rmw, hwu, hat, hc.elim .inl fun ⟨hpo, h2⟩ => .inr ⟨.inl hpo, h2⟩⟩

theorem acquire_le_overAcquire {u : Array SyncItem} {sp r q : Nat} {sc : SyncScope}
    (h : Acquire u sp r q sc) : OverAcquire u sp r q sc :=
  let ⟨a, o, s0, rmw, hru, hat, hc⟩ := h
  ⟨a, o, s0, rmw, hru, hat, hc.elim .inl fun ⟨hpo, h2⟩ => .inr ⟨.inl hpo, h2⟩⟩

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
    obtain ⟨w, r, _, fp, sw, sr, gw, tw, gr, tr, _, hseq, hrd, hacq, hwt, hrt, hisw, hisr⟩ := h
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
    ¬ OverHb u sp i k := fun h => by
  have hcl : ∀ a b, OverHb u sp a b → inR R a = true → inR R b = true := fun a b hab => by
    induction hab with
    | po h => exact fun ha => hPo _ _ ha h
    | bar h => exact fun ha => hBar _ _ ha h
    | sgBar h => exact fun ha => hSg _ _ ha h
    | sw h => exact fun ha => hSw _ _ ha h
    | trans _ _ ih1 ih2 => exact fun ha => ih2 (ih1 ha)
  have := hcl i k h hi; simp [hk] at this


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
      rw [ht] at h; intro a b hbj ha hpo
      by_cases heq : b = j
      · subst heq; obtain ⟨_, _, _, hb⟩ := hpo; simp [hget, ht] at hb
      · refine checkPoGo_sound (j + 1) seen h (fun a' p ha' har hap => ?_) a b (by omega) ha hpo
        by_cases haeq : a' = j
        · subst haeq; simp [hget, ht] at hap
        · exact hInv a' p (by omega) har hap
    | some p0 =>
      rw [ht] at h; dsimp only at h
      have hnotbad : (seen.contains p0 && !inR R j) = false := by
        cases hc : (seen.contains p0 && !inR R j) <;> simp_all
      simp only [hnotbad, Bool.false_eq_true, ↓reduceIte] at h
      let seen' := if inR R j then seen.insert p0 else seen
      have hInv' : ∀ a p, a < j + 1 → inR R a = true → (u[a]?.bind SyncItem.thread?) = some p →
          seen'.contains p = true := fun a p ha har hap => by
        by_cases haeq : a = j
        · subst haeq; simp only [hget, Option.bind_some, ht, Option.some.injEq] at hap; subst hap
          simp [seen', har]
        · have hprev := hInv a p (by omega) har hap
          dsimp only [seen']; split; exact hs_insert_mono hprev; exact hprev
      intro a b hbj ha hpo
      by_cases heq : b = j
      · subst heq; obtain ⟨hab, p, hap, hbp⟩ := hpo
        simp only [hget, Option.bind_some, ht, Option.some.injEq] at hbp; subst hbp
        have hsp := hInv a p0 hab ha hap
        cases hr : inR R b <;> simp_all
      · exact checkPoGo_sound (j + 1) seen' h hInv' a b (by omega) ha hpo
  · intro a b hbj _ ⟨_, _, _, hbp⟩
    cases hget : u[b]? with
    | none => simp [hget] at hbp
    | some _ => have := (Array.getElem?_eq_some_iff.mp hget).1; omega
termination_by u.size - j

theorem checkPoB_sound {u : Array SyncItem} {R : Array Bool} (h : checkPoB u R = true) :
    ∀ a b, inR R a = true → Po u a b → inR R b = true :=
  fun a b ha hpo =>
    checkPoGo_sound 0 {} h (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)) a b (Nat.zero_le _) ha hpo

/-! ### 2. Space-scoped, participating-thread threadgroup barrier closure checker (`checkBarB`) -/

private theorem barState_reached_mono_onBar {bs : BarState} {g : Nat} {part : Option (Array Bool)}
    {y : SyncItem} (h : bs.reached y = true) : (bs.onBar g part).reached y = true := by
  unfold BarState.onBar; cases part <;> dsimp only <;> split
  · simp only [BarState.reached, Bool.or_eq_true] at h ⊢; exact h.elim (.inl ∘ hs_insert_mono) .inr
  · exact h
  · simp only [BarState.reached, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact .inl h1
    · right; cases hyt : y.thread? <;> rw [hyt] at h2
      · exact hs_insert_mono h2
      · exact insertPartBy_mono h2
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
  unfold checkBarGo at h; split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h; let x0 := u[j]
    by_cases hbad : bs.reached x0 = true ∧ inR R j = false
    · simp [x0, hbad.1, hbad.2] at h
    · have hnotbad : (bs.reached x0 && !inR R j) = false := by
        cases hs : bs.reached x0 <;> cases hr : inR R j <;> simp_all
      change (if (bs.reached x0 && !inR R j) = true then false else _) = true at h
      simp only [hnotbad, Bool.false_eq_true, ↓reduceIte] at h
      let bs1 := if inR R j then bs.recordSeen x0 else bs
      let bs2 := match x0 with
        | .bar g' fl part => if flagsCover fl sp then bs.onBar g' part else bs
        | _ => bs
      let bs' : BarState := {
        seenTg := bs1.seenTg, seenNonTh := bs1.seenNonTh, seenTh := bs1.seenTh
        barTgAll := bs2.barTgAll, barNonTh := bs2.barNonTh, barTh := bs2.barTh }
      have hI' : BarInv u sp R (j + 1) bs' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a x ha har hax
          by_cases haeq : a = j
          · subst haeq; rw [hget] at hax; cases hax
            simp only [bs', bs1, BarState.recordSeen, har, ↓reduceIte]
            cases x0.thread? <;> exact hs_insert_self _ _
          · have hprev := hI.seenTg a x (by omega) har hax
            dsimp only [bs', bs1, BarState.recordSeen]; split
            · cases x0.thread? <;> exact hs_insert_mono hprev
            · exact hprev
        · intro a x ha har hax hnt
          by_cases haeq : a = j
          · subst haeq; rw [hget] at hax; cases hax
            dsimp only [bs', bs1, BarState.recordSeen]; rw [ite_eq_left har, hnt]
            exact hs_insert_self _ _
          · have hprev := hI.seenNonTh a x (by omega) har hax hnt
            dsimp only [bs', bs1, BarState.recordSeen]; split
            · cases x0.thread?
              · exact hs_insert_mono hprev
              · exact hprev
            · exact hprev
        · intro a x g th ha har hax hth
          by_cases haeq : a = j
          · subst haeq; rw [hget] at hax; cases hax
            dsimp only [bs', bs1, BarState.recordSeen]; rw [ite_eq_left har, hth]
            exact hs_insert_self _ _
          · have hprev := hI.seenTh a x g th (by omega) har hax hth
            dsimp only [bs', bs1, BarState.recordSeen]; split
            · cases x0.thread?
              · exact hprev
              · exact hs_insert_mono hprev
            · exact hprev
        · intro a c x fl part y hac hcj har hax hcb hfl hpx hxy hpy
          change bs2.reached y = true
          by_cases hceq : c = j
          · subst hceq; have hx0 : x0 = .bar x.tg fl part := Option.some.inj (hget.symm.trans hcb)
            simp only [bs2, hx0, hfl, ↓reduceIte, BarState.onBar]
            cases part with
            | none =>
              simp only [hI.seenTg a x hac har hax, ↓reduceIte, BarState.reached, ← hxy,
                hs_insert_self, Bool.true_or]
            | some ps =>
              have hhit : (bs.seenNonTh.contains x.tg ||
                  (List.range ps.size).any fun th => ps.getD th false && bs.seenTh.contains (x.tg, th)) = true := by
                simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
                cases hxt : x.thread? with
                | none => exact .inl (hI.seenNonTh a x hac har hax hxt)
                | some p =>
                  have hps : ps.getD p.2 false = true := by simpa [partAllows, partAllowsTh, hxt] using hpx
                  exact .inr ⟨p.2, List.mem_range.mpr (array_getD_true_lt hps), hps,
                    hI.seenTh a x p.1 p.2 hac har hax hxt⟩
              simp only [hhit, ↓reduceIte, BarState.reached, ← hxy, Bool.or_eq_true]; right
              cases hyt : y.thread? with
              | none => exact hs_insert_self _ _
              | some p =>
                have hpsy : ps.getD p.2 false = true := by simpa [partAllows, partAllowsTh, hyt] using hpy
                exact insertPartBy_mem bs.barTh (fun th => (x.tg, th)) hpsy
          · have hprev := hI.bar a c x fl part y hac (by omega) har hax hcb hfl hpx hxy hpy
            dsimp only [bs2]
            cases x0 with
            | bar _ _ _ => dsimp only; split; exact barState_reached_mono_onBar hprev; exact hprev
            | _ => exact hprev
      intro a b hbj ha hbo
      by_cases heq : b = j
      · subst heq; obtain ⟨c, x, y, fl, part, hac, hcb, hax, hby, hxy, hbarc, hfl, hpx, hpy⟩ := hbo
        rw [hget] at hby; cases hby
        have hbt := hI.bar a c x fl part x0 hac hcb ha hax hbarc hfl hpx hxy hpy
        cases hr : inR R b <;> simp_all
      · exact checkBarGo_sound (j + 1) bs' h hI' a b (by omega) ha hbo
  · intro a b hbj _ ⟨_, _, _, _, _, _, _, _, hby, _⟩
    have := (Array.getElem?_eq_some_iff.mp hby).1; omega
termination_by u.size - j

theorem checkBarB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool}
    (h : checkBarB u sp R = true) :
    ∀ a b, inR R a = true → BarOrd u sp a b → inR R b = true :=
  fun a b ha hbo =>
    checkBarGo_sound 0 {} h
      ⟨fun _ _ h0 => absurd h0 (Nat.not_lt_zero _), fun _ _ h0 => absurd h0 (Nat.not_lt_zero _),
       fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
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
  unfold checkSgBarGo at h; split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h; let x0 := u[j]
    have hnf : (match x0.simdLane? with
      | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
      | none => false) = false := by
      cases hx : x0.simdLane? with
      | none => rfl
      | some p =>
        rcases p with ⟨g, sg, l⟩; have hx' : u[j].simdLane? = some (g, sg, l) := hx
        rw [hx'] at h; cases hc : (laneInMask (barLanes.getD (g, sg) 0) l && !inR R j) <;> simp_all
    let seenLanes' := match x0.simdLane? with
      | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes
      | none => seenLanes
    let barLanes' := match x0 with
      | .sgBar g sg fl true mask =>
        if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then
          hmOr32 barLanes (g, sg) mask else barLanes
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
        have hnf' : (laneInMask (barLanes.getD (g, sg) 0) l && !inR R j) = false := by simpa only [hx] using hnf
        simp only [hx', hnf', Bool.false_eq_true, ↓reduceIte] at h
        simp only [seenLanes', barLanes', x0, hx']
        cases hxj : u[j] with
        | sgBar _ _ _ mb _ => cases mb <;> simpa only [hxj] using h
        | _ => simpa only [hxj] using h
    have hSeen' : ∀ a g sg l, a < j + 1 → inR R a = true →
        (u[a]?.bind SyncItem.simdLane?) = some (g, sg, l) →
        laneInMask (seenLanes'.getD (g, sg) 0) l = true := fun a g sg l ha har has => by
      by_cases haeq : a = j
      · subst haeq; simp only [hget, Option.bind_some] at has
        dsimp only [seenLanes']; rw [has]; simp only [har, ↓reduceIte]; exact hmOr32_self (laneInMask_self l)
      · have hprev := hSeen a g sg l (by omega) har has
        dsimp only [seenLanes']; cases x0.simdLane? with
        | none => exact hprev
        | some _ => dsimp only; split; exact hmOr32_mono hprev; exact hprev
    have hBar' : ∀ a c g sg fl mask li lk, a < c → c < j + 1 → inR R a = true →
        (u[a]?.bind SyncItem.simdLane?) = some (g, sg, li) →
        u[c]? = some (.sgBar g sg fl true mask) → flagsCover fl sp = true →
        laneInMask mask li = true → laneInMask mask lk = true →
        laneInMask (barLanes'.getD (g, sg) 0) lk = true := fun a c g sg fl mask li lk hac hcj har has hcsg hfl hmi hmk => by
      by_cases hceq : c = j
      · subst hceq; have hx0 : x0 = .sgBar g sg fl true mask := Option.some.inj (hget.symm.trans hcsg)
        have hhit := and_ne_zero_of_laneInMask (hSeen a g sg li hac har has) hmi
        dsimp only [barLanes']; rw [hx0]
        simp only [hfl, hhit, Bool.and_self, ↓reduceIte]; exact hmOr32_self hmk
      · have hprev := hBar a c g sg fl mask li lk hac (by omega) har has hcsg hfl hmi hmk
        dsimp only [barLanes']; cases x0 with
        | sgBar _ _ _ imb' _ => cases imb' with
          | false => exact hprev
          | true => dsimp only; split; exact hmOr32_mono hprev; exact hprev
        | _ => exact hprev
    intro a b hbj ha hsg
    by_cases heq : b = j
    · subst heq; obtain ⟨c, g, sg, fl, mask, li, lk, hac, hcb, has, hbs, hcsg, hfl, hmi, hmk⟩ := hsg
      simp only [hget, Option.bind_some] at hbs
      have hbt := hBar a c g sg fl mask li lk hac hcb ha has hcsg hfl hmi hmk
      rw [hbs] at hnf; cases hr : inR R b <;> simp_all
    · exact checkSgBarGo_sound (j + 1) seenLanes' barLanes' hstep hSeen' hBar' a b (by omega) ha hsg
  · intro a b hbj _ ⟨_, _, _, _, _, _, _, _, _, _, hbs, _⟩
    cases hget : u[b]? with
    | none => simp [hget] at hbs
    | some _ => have := (Array.getElem?_eq_some_iff.mp hget).1; omega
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
  unfold propRmwGo; split
  · refine pubHas_propRmwGo_mono (j + 1) ?_
    cases u[j] with
    | acc a _ sc rmw =>
      cases rmw with
      | true =>
        dsimp only; split
        · split; exact pubHas_add_mono h; exact h
        · exact h
      | false =>
        cases sc <;> try exact h
        dsimp only; split
        · split; exact pubHas_add_mono h; exact h
        · exact h
    | _ => exact h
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
  unfold checkRmwClosedGo at h; split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    obtain ⟨hok, hrest⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨ihRmw, ihPo⟩ := checkRmwClosedGo_sound (j + 1) hrest
    refine ⟨fun w fp sw gw tw hw hrmw hwt hhit => ?_, fun w fp sw gw tw hw haw hwt htg hth => ?_⟩
    · by_cases hweq : w = j
      · subst hweq; obtain ⟨a, o, hwu, hat, hwr, hloc, hsz⟩ := hrmw
        have hu : u[w] = .acc a o sw true := Option.some.inj (hget.symm.trans hwu)
        rw [hwu] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, rfl⟩ := hwt; have hfp : (a.loc, a.size) = fp := Prod.ext hloc hsz
        rw [hu] at hok; cases sw <;> try trivial
        · dsimp only at hok; simpa [hat, hwr, hfp, hhit, PubHas] using hok
        · dsimp only at hok
          simp only [hat, hwr, hfp, hhit, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
          exact ⟨hok.1.1, hok.1.2, hok.2⟩
      · exact ihRmw w fp sw gw tw (by omega) hrmw hwt hhit
    · by_cases hweq : w = j
      · subst hweq; obtain ⟨a, o, rmw, hwu, hat, hwr, hloc, hsz⟩ := haw
        have hu : u[w] = .acc a o sw rmw := Option.some.inj (hget.symm.trans hwu)
        rw [hwu] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
        obtain ⟨rfl, rfl⟩ := hwt; have hfp : (a.loc, a.size) = fp := Prod.ext hloc hsz
        rw [hu] at hok; cases sw with
        | thread => trivial
        | threadgroup => exact ⟨htg, hth⟩
        | device =>
          cases rmw with
          | true =>
            have hhit : P.hit .device a.tg fp = true := by simp [Pub.hit, htg]
            dsimp only at hok
            simp only [hat, hwr, hfp, hhit, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
            exact ⟨hok.1.1, hok.1.2, hok.2⟩
          | false =>
            dsimp only at hok
            simp only [hat, hwr, hfp, hth, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
            exact ⟨hok.1, hok.2, hth⟩
      · exact ihPo w fp sw gw tw (by omega) haw hwt htg hth
  · refine ⟨fun w _ _ _ _ hw ⟨_, _, hwu, _⟩ _ _ => ?_, fun w _ _ _ _ hw ⟨_, _, _, hwu, _⟩ _ _ _ => ?_⟩ <;>
      (have := (Array.getElem?_eq_some_iff.mp hwu).1; omega)
termination_by u.size - j

private theorem checkRmwClosedB_sound {u : Array SyncItem} {P : Pub}
    (h : checkRmwClosedB u P = true) :
    (∀ w fp sw gw tw, IsRmwAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.hit sw gw fp = true → PubHas P sw gw tw fp) ∧
    (∀ w fp sw gw tw, IsAtomicWriteAt u w fp sw → (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      P.tg.contains (fp, gw) = true → P.th.contains (fp, gw, tw) = true →
      PubHas P sw gw tw fp) :=
  let ⟨h1, h2⟩ := checkRmwClosedGo_sound 0 h
  ⟨fun _ _ _ _ _ => h1 _ _ _ _ _ (Nat.zero_le _), fun _ _ _ _ _ => h2 _ _ _ _ _ (Nat.zero_le _)⟩

private theorem ftOnPartBarSc_mono {ft : FTrack} {g : Nat} {ps : Array Bool} {sc : SyncScope}
    {b : Std.HashSet (Nat × Nat × SyncScope)} {k : Nat × Nat × SyncScope}
    (h : b.contains k = true) : (ftOnPartBarSc ft g ps sc b).contains k = true := by
  unfold ftOnPartBarSc; split; exact insertPartBy_mono h; exact h

private theorem ftOnPartBarSc_hit {ft : FTrack} {g th th' : Nat} {ps : Array Bool} {sc : SyncScope}
    (b : Std.HashSet (Nat × Nat × SyncScope))
    (hth : ft.th.contains (g, th, sc) = true)
    (hp : ps.getD th false = true) (hp' : ps.getD th' false = true) :
    (ftOnPartBarSc ft g ps sc b).contains (g, th', sc) = true := by
  unfold ftOnPartBarSc
  have hcond : ((List.range ps.size).any fun t => ps.getD t false && ft.th.contains (g, t, sc)) = true :=
    List.any_eq_true.mpr ⟨th, List.mem_range.mpr (array_getD_true_lt hp), by simp [hp, hth]⟩
  rw [ite_eq_left hcond]; exact insertPartBy_mem b (fun t => (g, t, sc)) hp'

private theorem ft_onBar_mono {ft : FTrack} {g g' th' : Nat} {part : Option (Array Bool)}
    {sc : SyncScope}
    (h : ft.tgBar.contains (g', sc) = true ∨ ft.tgBarTh.contains (g', th', sc) = true) :
    (ft.onBar g part).tgBar.contains (g', sc) = true ∨
      (ft.onBar g part).tgBarTh.contains (g', th', sc) = true := by
  unfold FTrack.onBar; cases part with
  | none => exact h.elim (fun h1 => .inl (hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_mono h1)))) .inr
  | some ps => exact h.elim .inl (fun h2 => .inr (ftOnPartBarSc_mono (ftOnPartBarSc_mono (ftOnPartBarSc_mono h2))))

private theorem ft_onBar_hit {ft : FTrack} {g th th' : Nat} {part : Option (Array Bool)}
    {sc : SyncScope}
    (hth : ft.th.contains (g, th, sc) = true) (hseen : ft.tgSeen.contains (g, sc) = true)
    (hp : partAllowsTh part th = true) (hp' : partAllowsTh part th' = true) :
    (ft.onBar g part).tgBar.contains (g, sc) = true ∨
      (ft.onBar g part).tgBarTh.contains (g, th', sc) = true := by
  unfold FTrack.onBar; cases part with
  | none =>
    left; cases sc
    · exact hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_self hseen))
    · exact hsInsertIf_mono (hsInsertIf_self hseen)
    · exact hsInsertIf_self hseen
  | some ps =>
    right; simp only [partAllowsTh] at hp hp'; cases sc
    · exact ftOnPartBarSc_mono (ftOnPartBarSc_mono (ftOnPartBarSc_hit _ hth hp hp'))
    · exact ftOnPartBarSc_mono (ftOnPartBarSc_hit _ hth hp hp')
    · exact ftOnPartBarSc_hit _ hth hp hp'

private theorem ft_onSgBar_mono {ft : FTrack} {g sg g' sg' l : Nat} {isMemBar : Bool}
    {mask : UInt32} {sc : SyncScope}
    (h : laneInMask (ft.sgBar.getD (g', sg', sc) 0) l = true) :
    laneInMask ((ft.onSgBar g sg isMemBar mask).sgBar.getD (g', sg', sc) 0) l = true := by
  unfold FTrack.onSgBar; cases isMemBar
  · exact h
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hmOr32If_mono (hmOr32If_mono (hmOr32If_mono h))

private theorem ft_onSgBar_hit {ft : FTrack} {g sg li lk : Nat} {mask : UInt32} {sc : SyncScope}
    (hs : laneInMask (ft.sgSeen.getD (g, sg, sc) 0) li = true)
    (hmi : laneInMask mask li = true) (hmk : laneInMask mask lk = true) :
    laneInMask ((ft.onSgBar g sg true mask).sgBar.getD (g, sg, sc) 0) lk = true := by
  have hhit := and_ne_zero_of_laneInMask hs hmi
  unfold FTrack.onSgBar; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases sc
  · exact hmOr32If_mono (hmOr32If_mono (hmOr32If_self hhit hmk))
  · exact hmOr32If_mono (hmOr32If_self hhit hmk)
  · exact hmOr32If_self hhit hmk

private theorem laneInMask_mod (mask : UInt32) (th : Nat) :
    laneInMask mask (th % SIMD) = laneInMask mask th := by simp [laneInMask, laneBit]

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

/-- Unified directional fence-tracker invariant (`fwd = true` for `collectPubGo`, `fwd = false` for `checkAcqGo`). -/
private structure FenceInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (fwd : Bool)
    (j : Nat) (ft : FTrack) : Prop where
  th : ∀ p g th o sc fl, (if fwd then p < j else j ≤ p) → inR R p = fwd →
    u[p]? = some (.fence g th o sc fl) → (if fwd then isRel o else isAcq o) = true →
    flagsCover fl sp = true →
    ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
    laneInMask (ft.sgSeen.getD (g, th / SIMD, sc) 0) (th % SIMD) = true
  bar : ∀ p c g th o sc fl flb part th', (if fwd then p < c ∧ c < j else j ≤ c ∧ c < p) →
    inR R p = fwd → u[p]? = some (.fence g th o sc fl) →
    (if fwd then isRel o else isAcq o) = true → flagsCover fl sp = true →
    u[c]? = some (.bar g flb part) → partAllowsTh part th = true → partAllowsTh part th' = true →
    ft.tgBar.contains (g, sc) = true ∨ ft.tgBarTh.contains (g, th', sc) = true
  sg : ∀ p c g th o sc fl fls mask l', (if fwd then p < c ∧ c < j else j ≤ c ∧ c < p) →
    inR R p = fwd → u[p]? = some (.fence g th o sc fl) →
    (if fwd then isRel o else isAcq o) = true → flagsCover fl sp = true →
    u[c]? = some (.sgBar g (th / SIMD) fls true mask) →
    laneInMask mask (th % SIMD) = true → laneInMask mask l' = true →
    laneInMask (ft.sgBar.getD (g, th / SIMD, sc) 0) l' = true

private theorem fenceInv_step_idx {fwd : Bool} {j k : Nat}
    (h : if fwd then k < j + 1 else j ≤ k) (hne : k ≠ j) :
    if fwd then k < j else j + 1 ≤ k := by cases fwd <;> simp at h ⊢ <;> omega

private theorem fenceInv_bar_idx {fwd : Bool} {j p c : Nat}
    (h : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p) (hne : c ≠ j) :
    if fwd then p < c ∧ c < j else j + 1 ≤ c ∧ c < p := by cases fwd <;> simp at h ⊢ <;> omega

private theorem fenceInv_bar_at_j {fwd : Bool} {j p : Nat}
    (h : if fwd then p < j ∧ j < j + 1 else j ≤ j ∧ j < p) :
    if fwd then p < j else j + 1 ≤ p := by cases fwd <;> simp at h ⊢ <;> omega

private theorem fenceInv_addFence_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {g0 th0 fl0 : Nat} {o0 : IR.Ordering} {sc0 : SyncScope}
    (hj : u[j]? = some (.fence g0 th0 o0 sc0 fl0))
    (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j)
      (if (if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp
       then ft.addFence g0 th0 sc0 else ft) := by
  have hI' : ∀ {p}, (if fwd then p < j else j + 1 ≤ p) →
      (if fwd then p < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ p) := by
    cases fwd <;> simp
  have hB' : ∀ {p c}, (if fwd then p < c ∧ c < j else j + 1 ≤ c ∧ c < p) →
      (if fwd then p < c ∧ c < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ c ∧ c < p) := by
    cases fwd <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hord hfl
    have hp' : if fwd then p < j + 1 else j ≤ p := by cases fwd <;> simpa using hp
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
      have hcond : ((if fwd then inR R p else !inR R p) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true := by
        cases fwd <;> simp_all
      simp only [hcond, ↓reduceIte]
      refine ⟨hs_insert_self _ _, hs_insert_self _ _, ?_⟩
      simpa [FTrack.addFence, laneInMask_mod] using
        hmOr32_self (m := ft.sgSeen) (k := (g0, th0 / SIMD, sc0)) (laneInMask_self th0)
    · have h0 := hI.th p g th o sc fl (hI' (fenceInv_step_idx hp' heq)) hRp hup hord hfl
      by_cases hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true
      · simp only [hc, ↓reduceIte]; exact ⟨hs_insert_mono h0.1, hs_insert_mono h0.2.1, hmOr32_mono h0.2.2⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact h0
  · intro p c g th o sc fl flb part th' hpc hRp hup hord hfl hcb hp1 hp2
    have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · have h0 := hI.bar p c g th o sc fl flb part th' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcb hp1 hp2
      by_cases hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true
      · simpa only [hc, ↓reduceIte, FTrack.addFence] using h0
      · simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h0
  · intro p c g th o sc fl fls mask l' hpc hRp hup hord hfl hcsg hm1 hm2
    have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · have h0 := hI.sg p c g th o sc fl fls mask l' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcsg hm1 hm2
      by_cases hc : ((if fwd then inR R j else !inR R j) && (if fwd then isRel o0 else isAcq o0) && flagsCover fl0 sp) = true
      · simpa only [hc, ↓reduceIte, FTrack.addFence] using h0
      · simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h0

private theorem fenceInv_bar_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {g0 fl0 : Nat} {part0 : Option (Array Bool)}
    (hj : u[j]? = some (.bar g0 fl0 part0))
    (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) (ft.onBar g0 part0) := by
  have hI' : ∀ {p}, (if fwd then p < j else j + 1 ≤ p) →
      (if fwd then p < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ p) := by cases fwd <;> simp
  have hB' : ∀ {p c}, (if fwd then p < c ∧ c < j else j + 1 ≤ c ∧ c < p) →
      (if fwd then p < c ∧ c < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ c ∧ c < p) := by cases fwd <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hord hfl
    have hp' : if fwd then p < j + 1 else j ≤ p := by cases fwd <;> simpa using hp
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · have h0 := hI.th p g th o sc fl (hI' (fenceInv_step_idx hp' heq)) hRp hup hord hfl
      unfold FTrack.onBar; cases part0 <;> exact h0
  · intro p c g th o sc fl flb part th' hpc hRp hup hord hfl hcb hp1 hp2
    have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
      have ht := hI.th p g0 th o sc fl (hI' (fenceInv_bar_at_j hpc')) hRp hup hord hfl
      exact ft_onBar_hit ht.1 ht.2.1 hp1 hp2
    · exact ft_onBar_mono (hI.bar p c g th o sc fl flb part th' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcb hp1 hp2)
  · intro p c g th o sc fl fls mask l' hpc hRp hup hord hfl hcsg hm1 hm2
    have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · have h0 := hI.sg p c g th o sc fl fls mask l' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcsg hm1 hm2
      unfold FTrack.onBar; cases part0 <;> exact h0

private theorem fenceInv_sgBar_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {g0 sg0 fl0 : Nat} {imb0 : Bool} {mask0 : UInt32}
    (hj : u[j]? = some (.sgBar g0 sg0 fl0 imb0 mask0))
    (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) (ft.onSgBar g0 sg0 imb0 mask0) := by
  have hI' : ∀ {p}, (if fwd then p < j else j + 1 ≤ p) →
      (if fwd then p < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ p) := by cases fwd <;> simp
  have hB' : ∀ {p c}, (if fwd then p < c ∧ c < j else j + 1 ≤ c ∧ c < p) →
      (if fwd then p < c ∧ c < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ c ∧ c < p) := by cases fwd <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro p g th o sc fl hp hRp hup hord hfl
    have hp' : if fwd then p < j + 1 else j ≤ p := by cases fwd <;> simpa using hp
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · have h0 := hI.th p g th o sc fl (hI' (fenceInv_step_idx hp' heq)) hRp hup hord hfl
      unfold FTrack.onSgBar; cases imb0 <;> exact h0
  · intro p c g th o sc fl flb part th' hpc hRp hup hord hfl hcb hp1 hp2
    have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · have h0 := hI.bar p c g th o sc fl flb part th' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcb hp1 hp2
      unfold FTrack.onSgBar; cases imb0 <;> exact h0
  · intro p c g th o sc fl fls mask l' hpc hRp hup hord hfl hcsg hm1 hm2
    have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
      exact ft_onSgBar_hit (hI.th p g0 th o sc fl (hI' (fenceInv_bar_at_j hpc')) hRp hup hord hfl).2.2 hm1 hm2
    · exact ft_onSgBar_mono (hI.sg p c g th o sc fl fls mask l' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcsg hm1 hm2)

private theorem fenceInv_acc_step {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {a : Acc} {o : IR.Ordering} {s0 : SyncScope} {rmw : Bool}
    (hj : u[j]? = some (.acc a o s0 rmw))
    (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft) :
    FenceInv u sp R fwd (if fwd then j + 1 else j) ft := by
  have hI' : ∀ {p}, (if fwd then p < j else j + 1 ≤ p) →
      (if fwd then p < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ p) := by cases fwd <;> simp
  have hB' : ∀ {p c}, (if fwd then p < c ∧ c < j else j + 1 ≤ c ∧ c < p) →
      (if fwd then p < c ∧ c < (if fwd then j else j + 1) else (if fwd then j else j + 1) ≤ c ∧ c < p) := by cases fwd <;> simp
  refine ⟨fun p g th o' sc fl hp hRp hup hord hfl => ?_,
    fun p c g th o' sc fl flb part th' hpc hRp hup hord hfl hcb hp1 hp2 => ?_,
    fun p c g th o' sc fl fls mask l' hpc hRp hup hord hfl hcsg hm1 hm2 => ?_⟩
  · have hp' : if fwd then p < j + 1 else j ≤ p := by cases fwd <;> simpa using hp
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · exact hI.th p g th o' sc fl (hI' (fenceInv_step_idx hp' heq)) hRp hup hord hfl
  · have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · exact hI.bar p c g th o' sc fl flb part th' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcb hp1 hp2
  · have hpc' : if fwd then p < c ∧ c < j + 1 else j ≤ c ∧ c < p := by cases fwd <;> simpa using hpc
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · exact hI.sg p c g th o' sc fl fls mask l' (hB' (fenceInv_bar_idx hpc' hceq)) hRp hup hord hfl hcsg hm1 hm2

private theorem fenceInv_ft_has {u : Array SyncItem} {sp : Nat} {R : Array Bool} {fwd : Bool}
    {j : Nat} {ft : FTrack} {a : Acc} {o : IR.Ordering} {s0 : SyncScope} {rmw : Bool}
    (hj : u[j]? = some (.acc a o s0 rmw))
    (hI : FenceInv u sp R fwd (if fwd then j else j + 1) ft)
    {p : Nat} {sc : SyncScope} (hRp : inR R p = fwd)
    (hint : if fwd then ExecIntraOrd u p j else ExecIntraOrd u j p)
    (g th fl : Nat) (o' : IR.Ordering)
    (hfp : u[p]? = some (.fence g th o' sc fl))
    (hord : (if fwd then isRel o' else isAcq o') = true) (hfl : flagsCover fl sp = true) :
    ft.has a.tg a.th sc = true := by
  unfold FTrack.has; simp only [Bool.or_eq_true]
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hint hord
    rcases hint with ⟨hjp, _, hjq, hpq⟩ | ⟨c, x, y, flb, part, hjc, hcp, hjx, hpy, hxy, hcb, hjxp, hpyp⟩ |
        ⟨c, _, _, fls, mask, li, lk, hjc, hcp, hjs, hps, hcsg, hmi, hmk⟩
    · rw [hj] at hjq; rw [hfp] at hpq
      simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq] at hjq hpq
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hjq.trans hpq.symm)
      rw [h1, h2]; exact .inl (.inl (.inl (hI.th p g th o' sc fl (by simp; omega) hRp hfp hord hfl).1))
    · rw [hj] at hjx; cases hjx; rw [hfp] at hpy; cases hpy
      simp only [SyncItem.tg] at hxy hcb; simp only [partAllows, SyncItem.thread?] at hjxp hpyp
      rw [hxy] at hcb ⊢
      exact (hI.bar p c g th o' sc fl flb part a.th ⟨by simp; omega, hcp⟩ hRp hfp hord hfl hcb hpyp hjxp).elim
        (.inl ∘ .inl ∘ .inr) (.inl ∘ .inr)
    · rw [hj] at hjs; rw [hfp] at hps
      simp only [Option.bind_some, SyncItem.simdLane?, Option.some.injEq, Prod.mk.injEq] at hjs hps
      obtain ⟨rfl, rfl, rfl⟩ := hps; obtain ⟨hg, hsg', hli⟩ := hjs
      rw [hg, hsg', ← laneInMask_mod, hli]
      exact .inr (hI.sg p c g th o' sc fl fls mask li ⟨by simp; omega, hcp⟩ hRp hfp hord hfl hcsg hmk hmi)
  · simp only [↓reduceIte] at hint hord
    rcases hint with ⟨hpj, _, hpq, hjq⟩ | ⟨c, x, y, flb, part, hpc, hcj, hpx, hjy, hxy, hcb, hpxp, hjyp⟩ |
        ⟨c, _, _, fls, mask, li, lk, hpc, hcj, hps, hjs, hcsg, hmi, hmk⟩
    · rw [hfp] at hpq; rw [hj] at hjq
      simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq] at hpq hjq
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hpq.trans hjq.symm)
      rw [← h1, ← h2]; exact .inl (.inl (.inl (hI.th p g th o' sc fl hpj hRp hfp hord hfl).1))
    · rw [hfp] at hpx; cases hpx; rw [hj] at hjy; cases hjy
      simp only [SyncItem.tg] at hxy hcb; simp only [partAllows, SyncItem.thread?] at hpxp hjyp
      rw [← hxy]
      exact (hI.bar p c g th o' sc fl flb part a.th ⟨hpc, hcj⟩ hRp hfp hord hfl hcb hpxp hjyp).elim
        (.inl ∘ .inl ∘ .inr) (.inl ∘ .inr)
    · rw [hfp] at hps; rw [hj] at hjs
      simp only [Option.bind_some, SyncItem.simdLane?, Option.some.injEq, Prod.mk.injEq] at hps hjs
      obtain ⟨rfl, rfl, rfl⟩ := hps; obtain ⟨hg, hsg', hlk⟩ := hjs
      rw [hg, hsg', ← laneInMask_mod, hlk]
      exact .inr (hI.sg p c g th o' sc fl fls mask lk ⟨hpc, hcj⟩ hRp hfp hord hfl hcsg hmi hmk)

private theorem collectPubGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} (j : Nat)
    (ft : FTrack) (P : Pub) (hF : FenceInv u sp R true j ft)
    (hP : ∀ p w fp sw gw tw, w < j → inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp) :
    ∀ p w fp sw gw tw, inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) →
      PubHas (collectPubGo u sp R j ft P) sw gw tw fp := by
  unfold collectPubGo; split
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    have hP_nonAcc : (∀ a o s0 rmw, u[j]? ≠ some (.acc a o s0 rmw)) →
        ∀ p w fp sw gw tw, w < j + 1 → inR R p = true → WritesFp u w fp → OverRelease u sp p w sw →
          (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp := fun hna p w fp sw gw tw hw hRp hwr hrel hwt => by
      by_cases hweq : w = j
      · subst hweq; obtain ⟨_, _, _, _, hwu, _⟩ := hwr; exact absurd hwu (hna _ _ _ _)
      · exact hP p w fp sw gw tw (by omega) hRp hwr hrel hwt
    cases hu : u[j] with
    | fence g th o sc fl =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (fenceInv_addFence_step (fwd := true) hget hF)
        (hP_nonAcc fun _ _ _ _ h => by rw [hget] at h; cases h)
    | bar g fl part =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (fenceInv_bar_step (fwd := true) hget hF)
        (hP_nonAcc fun _ _ _ _ h => by rw [hget] at h; cases h)
    | sgBar g sg fl imb mask =>
      rw [hu] at hget
      exact collectPubGo_sound (j + 1) _ _ (fenceInv_sgBar_step (fwd := true) hget hF)
        (hP_nonAcc fun _ _ _ _ h => by rw [hget] at h; cases h)
    | acc a o s0 rmw =>
      rw [hu] at hget; dsimp only
      have hF' := fenceInv_acc_step (fwd := true) hget hF
      by_cases haw : a.atomic && a.write
      · simp only [haw, ↓reduceIte]
        let fp0 : Fp := (a.loc, a.size)
        let has (sc : SyncScope) : Bool := (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let P1 := if has .threadgroup then P.add .threadgroup a.tg a.th fp0 else P
        let P2 := if has .device then P1.add .device a.tg a.th fp0 else P1
        have hm1 : ∀ {sw gw tw fp}, PubHas P sw gw tw fp → PubHas P1 sw gw tw fp := fun hp => by
          dsimp only [P1]; split; exact pubHas_add_mono hp; exact hp
        have hm2 : ∀ {sw gw tw fp}, PubHas P1 sw gw tw fp → PubHas P2 sw gw tw fp := fun hp => by
          dsimp only [P2]; split; exact pubHas_add_mono hp; exact hp
        refine collectPubGo_sound (j + 1) ft P2 hF' fun p w fp sw gw tw hw hRp hwr hrel hwt => ?_
        by_cases hweq : w = j
        · subst hweq; obtain ⟨_, _, _, _, hwu, _, hloc, hsz⟩ := hwr; rw [hget] at hwu; cases hwu
          rw [hget] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hwt
          obtain ⟨rfl, rfl⟩ := hwt; have hfp : fp0 = fp := Prod.ext hloc hsz
          have hhas : has sw = true := by
            obtain ⟨_, _, _, _, hwu2, _, hcase⟩ := hrel; rw [hget] at hwu2; cases hwu2
            simp only [has, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rcases hcase with ⟨rfl, hro, rfl⟩ | ⟨hint, g', th', o', fl', hfp', hro, hfl⟩
            · exact .inl ⟨⟨hRp, hro⟩, rfl⟩
            · exact .inr (fenceInv_ft_has (fwd := true) hget hF hRp hint g' th' fl' o' hfp' hro hfl)
          rw [← hfp]; cases sw with
          | thread => trivial
          | threadgroup => exact hm2 (by dsimp only [P1]; rw [ite_eq_left hhas]; exact pubHas_add_self ..)
          | device => dsimp only [P2]; rw [ite_eq_left hhas]; exact pubHas_add_self ..
        · exact hm2 (hm1 (hP p w fp sw gw tw (by omega) hRp hwr hrel hwt))
      · simp only [haw, Bool.false_eq_true, ↓reduceIte]
        refine collectPubGo_sound (j + 1) ft P hF' fun p w fp sw gw tw hw hRp hwr hrel hwt => ?_
        by_cases hweq : w = j
        · subst hweq; obtain ⟨_, _, _, _, hwu, hwrite, _⟩ := hwr; obtain ⟨_, _, _, _, hwu2, hat, _⟩ := hrel
          rw [hget] at hwu hwu2; cases hwu; cases hwu2; simp [hat, hwrite] at haw
        · exact hP p w fp sw gw tw (by omega) hRp hwr hrel hwt
  · intro p w fp sw gw tw hRp hwr hrel hwt
    have ⟨_, _, _, _, hwu, _⟩ := hwr; have := (Array.getElem?_eq_some_iff.mp hwu).1
    exact hP p w fp sw gw tw (by omega) hRp hwr hrel hwt
termination_by u.size - j

private theorem checkAcqGo_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} {P : Pub}
    (ft : FTrack) (n : Nat) (hn : n ≤ u.size)
    (h : checkAcqGo u sp R P ft n = true)
    (hI : FenceInv u sp R false n ft) :
    ∀ r q fp sr gr tr, r < n → inR R q = false → ReadsFp u r fp → OverAcquire u sp r q sr →
      (u[r]?.bind SyncItem.thread?) = some (gr, tr) → P.hit sr gr fp = false := by
  induction n generalizing ft with
  | zero => intro r _ _ _ _ _ hr; omega
  | succ j ih =>
    have hj : j < u.size := by omega
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    unfold checkAcqGo at h; rw [dite_eq_left hj] at h
    have hnonAcc : ∀ {ft'}, (∀ a o s0 rmw, u[j]? ≠ some (.acc a o s0 rmw)) →
        checkAcqGo u sp R P ft' j = true → FenceInv u sp R false j ft' →
        ∀ r q fp sr gr tr, r < j + 1 → inR R q = false → ReadsFp u r fp → OverAcquire u sp r q sr →
          (u[r]?.bind SyncItem.thread?) = some (gr, tr) → P.hit sr gr fp = false :=
      fun hna h' hI' r q fp sr gr tr hr hRq hrd hacq hrt => by
        by_cases hreq : r = j
        · subst hreq; obtain ⟨_, _, _, _, hru, _⟩ := hrd; exact absurd hru (hna _ _ _ _)
        · exact ih _ (by omega) h' hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
    cases hu : u[j] with
    | fence g0 th0 o0 sc0 fl0 =>
      rw [hu] at h hget
      exact hnonAcc (fun _ _ _ _ h => by rw [hget] at h; cases h) h
        (fenceInv_addFence_step (fwd := false) hget hI)
    | bar g0 fl0 part0 =>
      rw [hu] at h hget
      exact hnonAcc (fun _ _ _ _ h => by rw [hget] at h; cases h) h
        (fenceInv_bar_step (fwd := false) hget hI)
    | sgBar g0 sg0 fl0 imb0 mask0 =>
      rw [hu] at h hget
      exact hnonAcc (fun _ _ _ _ h => by rw [hget] at h; cases h) h
        (fenceInv_sgBar_step (fwd := false) hget hI)
    | acc b o s0 rmw =>
      rw [hu] at h hget; dsimp only at h
      have hI' := fenceInv_acc_step (fwd := false) hget hI
      by_cases hat : b.atomic
      · simp only [hat, ↓reduceIte] at h
        let fp0 : Fp := (b.loc, b.size)
        let has (sr : SyncScope) : Bool := (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
        let hit (sr : SyncScope) : Bool := has sr && P.hit sr b.tg fp0
        have hnh : (hit .threadgroup || hit .device) = false := by
          cases hc : (hit .threadgroup || hit .device) <;> simp_all [fp0, has, hit]
        change (if (hit .threadgroup || hit .device) = true then false else _) = true at h
        simp only [hnh, Bool.false_eq_true, ↓reduceIte] at h
        intro r q fp sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq; obtain ⟨_, _, _, _, hru, _, hloc, hsz⟩ := hrd; rw [hget] at hru; cases hru
          rw [hget] at hrt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt; have hfp : fp0 = fp := Prod.ext hloc hsz
          have hhas : has sr = true := by
            obtain ⟨_, _, _, _, hru2, _, hcase⟩ := hacq; rw [hget] at hru2; cases hru2
            simp only [has, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rcases hcase with ⟨rfl, hao, rfl⟩ | ⟨hint, g', th', o', fl', hfq, hao, hfl⟩
            · exact .inl ⟨⟨by simp [hRq], hao⟩, rfl⟩
            · exact .inr (fenceInv_ft_has (fwd := false) hget hI hRq hint g' th' fl' o' hfq hao hfl)
          cases hph : P.hit sr b.tg fp
          · rfl
          · have hhs : hit sr = true := by simp [hit, hhas, hfp, hph]
            cases sr <;> simp_all [Pub.hit]
        · exact ih ft (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt
      · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
        intro r q fp sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq; obtain ⟨_, _, _, _, hru2, hat2, _⟩ := hacq; rw [hget] at hru2; cases hru2; exact absurd hat2 hat
        · exact ih ft (by omega) h hI' r q fp sr gr tr (by omega) hRq hrd hacq hrt

theorem checkOverSwB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool}
    (h : checkOverSwB u sp R = true) :
    ∀ p q, inR R p = true → OverSw u sp p q → inR R q = true := by
  unfold checkOverSwB at h; dsimp only at h
  obtain ⟨hrmwCl, hacqB⟩ := Bool.and_eq_true _ _ |>.mp h
  let P := propRmwPub u (collectPubGo u sp R 0 {} {})
  have hPub0 := collectPubGo_sound (u := u) (sp := sp) (R := R) 0 {} {}
    ⟨fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ _ _ _ _ h0 => absurd h0.2 (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ _ _ _ _ h0 => absurd h0.2 (Nat.not_lt_zero _)⟩
    (fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
  obtain ⟨hRmw, hPoLoc⟩ := checkRmwClosedB_sound hrmwCl
  have hPubSeq : ∀ p w fp sw gw tw, inR R p = true → OverReleaseSeq u sp p w fp sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw tw fp := by
    intro p w fp sw gw tw hRp hseq hwt
    induction hseq generalizing gw tw with
    | head hwr hrel => exact pubHas_propRmwPub_mono (hPub0 _ _ _ _ _ _ hRp hwr hrel hwt)
    | rmw _ hrmwAt h1 h2 hi1 hi2 ih =>
      rw [h2] at hwt; cases hwt; exact hRmw _ _ _ _ _ hrmwAt h2 (pubHit_of_pubHas (ih _ _ h1) hi1 hi2)
    | @poLoc w1 w2 fp sw1 sw2 g1 t1 g2 t2 _ hpo haw h1 h2 hi1 hi2 ih =>
      have hp1 := ih g1 t1 h1
      obtain ⟨_, _, hp1t, hp2t⟩ := hpo; rw [h1] at hp1t; rw [h2] at hp2t
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hp1t.trans hp2t.symm))
      rw [h2] at hwt; cases hwt
      have htgth : P.tg.contains (fp, g1) = true ∧ P.th.contains (fp, g1, t1) = true := by
        cases sw1 with
        | thread => simp [SyncScope.includes] at hi1
        | threadgroup => exact hp1
        | device => exact ⟨hp1.2.1, hp1.2.2⟩
      exact hPoLoc w2 fp sw2 g1 t1 haw h2 htgth.1 htgth.2
  have hBwd : FenceInv u sp R false u.size {} :=
    ⟨fun _ _ _ _ _ _ hq _ huq _ _ => by simp at hq; have := (Array.getElem?_eq_some_iff.mp huq).1; omega,
     fun _ _ _ _ _ _ _ _ _ _ hcj _ huq _ _ _ _ _ => by simp at hcj; have := (Array.getElem?_eq_some_iff.mp huq).1; omega,
     fun _ _ _ _ _ _ _ _ _ _ hcj _ huq _ _ _ _ _ => by simp at hcj; have := (Array.getElem?_eq_some_iff.mp huq).1; omega⟩
  have hAcq := checkAcqGo_sound {} u.size (Nat.le_refl _) hacqB hBwd
  intro p q hRp hsw
  cases hRq : inR R q
  · obtain ⟨w, r, fp, sw, sr, gw, tw, gr, tr, hrd, hseq, hacq, hwt, hrt, hisw, hisr⟩ := hsw
    have hhit := pubHit_of_pubHas (hPubSeq p w fp sw gw tw hRp hseq hwt) hisw hisr
    have ⟨_, _, _, _, hru, _⟩ := hrd
    have hno := hAcq r q fp sr gr tr (Array.getElem?_eq_some_iff.mp hru).1 hRq hrd hacq hrt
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
  unfold sameSimdAtomicConflict at h; unfold racySyncB
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    simp [h.1.1.2, h.2]
  · simp at h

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
    · split at h
      · rename_i hc; cases h
        simp only [checkPairSyncB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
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
  unfold racySyncB at hracy; split at hracy
  · rename_i a o sc rmw b o' sc' rmw' hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hracy
    obtain ⟨⟨⟨⟨⟨_, hax⟩, hbx⟩, hw⟩, hat⟩, _⟩ := hracy
    exact ⟨a, b, o, o', sc, sc', rmw, rmw', hi, hk, hax, hbx, hw, hat,
      fun hhb => hnik (syncHb_le_overHb hrf hhb), fun hhb => hnki (syncHb_le_overHb hrf hhb)⟩
  · simp at hracy


end AIRLean.Check.SyncRace
