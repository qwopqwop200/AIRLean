import AIRLean.Check.Race
import AIRLean.Check.Relaxed
import Std.Data.HashSet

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

/-- Synchronization scope of an atomic or fence:
- `thread` (`scope = 0`): `thread_scope_thread` (same thread only),
- `threadgroup` (`scope = 1`): `thread_scope_threadgroup` (same threadgroup only),
- `device` (`scope ≥ 2`): `thread_scope_device` / system / LLVM / unknown. -/
inductive SyncScope where
  | thread
  | threadgroup
  | device
  deriving DecidableEq, Repr, Inhabited, Hashable

instance : LawfulBEq SyncScope where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

def SyncScope.fromNat (sc : Nat) : SyncScope :=
  if sc == 0 then .thread else if sc == 1 then .threadgroup else .device

private theorem hs_insert_self {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a : α) : (s.insert a).contains a = true := by
  rw [Std.HashSet.contains_insert]; simp

private theorem hs_insert_mono {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {s : Std.HashSet α} {a b : α} (h : s.contains b = true) : (s.insert a).contains b = true := by
  rw [Std.HashSet.contains_insert, h, Bool.or_true]

private def hsInsertIf {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (c : Bool) (a : α) : Std.HashSet α :=
  if c then s.insert a else s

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

/-- Insert `f th` into `s` for every thread index `th` with `ps.getD th false = true`. -/
private def insertPartBy {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (ps : Array Bool) (f : Nat → α) : Std.HashSet α :=
  (List.range ps.size).foldl (fun acc th => if ps.getD th false then acc.insert (f th) else acc) s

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

/-- 32-bit lane mask bit for thread index `th` (`th % SIMD`). -/
@[inline] def laneBit (th : Nat) : UInt32 :=
  (1 : UInt32) <<< UInt32.ofNat (th % SIMD)

/-- Does lane `th % SIMD` participate in `mask`? -/
@[inline] def laneInMask (mask : UInt32) (th : Nat) : Bool :=
  (mask &&& laneBit th) != 0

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

@[inline] private def hmOr32 {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α UInt32) (k : α) (v : UInt32) : Std.HashMap α UInt32 :=
  if v == 0 then m else m.insert k (m.getD k 0 ||| v)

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

private def hmOr32If {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α UInt32) (c : Bool) (k : α) (v : UInt32) : Std.HashMap α UInt32 :=
  if c then hmOr32 m k v else m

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

/-- Does scope `s` include cross-thread synchronization between `(g1, t1)` and `(g2, t2)`?
`thread` (`thread_scope_thread`, scope 0) orders only within a single thread, which is already
captured by program order `Po` — it never establishes a cross-thread synchronizes-with edge. -/
def SyncScope.includes : SyncScope → Nat → Nat → Nat → Nat → Bool
  | .device, _, _, _, _ => true
  | .threadgroup, g1, _, g2, _ => g1 == g2
  | .thread, _, _, _, _ => false

/-- An item of a sync-annotated trace. -/
inductive SyncItem where
  | acc (a : Acc) (ord : IR.Ordering) (sc : SyncScope) (isRmw : Bool := false)
  | fence (tg th : Nat) (ord : IR.Ordering) (sc : SyncScope) (flags : Nat := 3)
  | bar (tg : Nat) (flags : Nat := 3) (part : Option (Array Bool) := none)
  | sgBar (tg sg : Nat) (flags : Nat := 3) (isMemBarrier : Bool := true)
      (laneMask : UInt32 := 0xFFFFFFFF)
  deriving Inhabited

def SyncItem.tg : SyncItem → Nat
  | .acc a _ _ _ => a.tg
  | .fence g _ _ _ _ => g
  | .bar g _ _ => g
  | .sgBar g _ _ _ _ => g

def SyncItem.thread? : SyncItem → Option (Nat × Nat)
  | .acc a _ _ _ => some (a.tg, a.th)
  | .fence g j _ _ _ => some (g, j)
  | .bar _ _ _ | .sgBar .. => none

def SyncItem.simdLane? : SyncItem → Option (Nat × Nat × Nat)
  | .acc a _ _ _ => some (a.tg, a.th / SIMD, a.th % SIMD)
  | .fence g j _ _ _ => some (g, j / SIMD, j % SIMD)
  | .bar _ _ _ | .sgBar .. => none

/-- Does thread `th` participate in a barrier with optional participating-thread bitmap `part`?
`none` means all threads in the threadgroup waited; `some ps` requires `ps.getD th false = true`. -/
@[inline] def partAllowsTh (part : Option (Array Bool)) (th : Nat) : Bool :=
  match part with
  | none => true
  | some ps => ps.getD th false

/-- Does item `x` participate in a barrier with optional participating-thread bitmap `part`?
Thread items (`.acc`, `.fence`) must have their thread bit set; non-thread barrier items
participate unconditionally. -/
@[inline] def partAllows (part : Option (Array Bool)) (x : SyncItem) : Bool :=
  match x.thread? with
  | none => true
  | some (_, th) => partAllowsTh part th

/-- Canonical synchronization footprint of an atomic operation: exact `(loc, size)` in canonical
`MTLBuffer` coordinates (matching `atomicSyncExempt`, while allowing aliased views of the same
`MTLBuffer` with distinct `via` to synchronize — zero false positives). -/
abbrev Fp := Loc × Nat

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

/-- Exact atomic-vs-atomic race exemption for a cross-thread pair of accesses:
both are atomic, they touch the exact same base location and byte width (no mixed-size / torn
atomic overlap), and each operation's synchronization scope mutually includes the other thread. -/
def atomicSyncExempt (a b : Acc) (sa sb : SyncScope) : Bool :=
  a.atomic && b.atomic && a.loc == b.loc && a.size == b.size &&
    sa.includes a.tg a.th b.tg b.th && sb.includes a.tg a.th b.tg b.th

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

/-- Membership in candidate cut set `R`. -/
@[inline] def inR (R : Array Bool) (j : Nat) : Bool := R.getD j false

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

def checkPoGo (u : Array SyncItem) (R : Array Bool) (j : Nat)
    (seen : Std.HashSet (Nat × Nat)) : Bool :=
  if h : j < u.size then
    match u[j].thread? with
    | none => checkPoGo u R (j + 1) seen
    | some p =>
      if seen.contains p && !inR R j then false
      else
        let seen' := if inR R j then seen.insert p else seen
        checkPoGo u R (j + 1) seen'
  else true
termination_by u.size - j

def checkPoB (u : Array SyncItem) (R : Array Bool) : Bool :=
  checkPoGo u R 0 {}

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

private structure BarState where
  seenTg : Std.HashSet Nat := {}
  seenNonTh : Std.HashSet Nat := {}
  seenTh : Std.HashSet (Nat × Nat) := {}
  barTgAll : Std.HashSet Nat := {}
  barNonTh : Std.HashSet Nat := {}
  barTh : Std.HashSet (Nat × Nat) := {}

private def BarState.reached (bs : BarState) (x : SyncItem) : Bool :=
  let g := x.tg
  bs.barTgAll.contains g || match x.thread? with
    | none => bs.barNonTh.contains g
    | some (_, th) => bs.barTh.contains (g, th)

private def BarState.recordSeen (bs : BarState) (x : SyncItem) : BarState :=
  let g := x.tg
  let seenTg := bs.seenTg.insert g
  match x.thread? with
  | none => { bs with seenTg, seenNonTh := bs.seenNonTh.insert g }
  | some (_, th) => { bs with seenTg, seenTh := bs.seenTh.insert (g, th) }

private def BarState.onBar (bs : BarState) (g : Nat) (part : Option (Array Bool)) : BarState :=
  match part with
  | none =>
    if bs.seenTg.contains g then { bs with barTgAll := bs.barTgAll.insert g } else bs
  | some ps =>
    let hit := bs.seenNonTh.contains g ||
      (List.range ps.size).any fun th => ps.getD th false && bs.seenTh.contains (g, th)
    if hit then
      { bs with
        barNonTh := bs.barNonTh.insert g
        barTh := insertPartBy bs.barTh ps fun th => (g, th) }
    else bs

private theorem syncItem_thread?_tg {x : SyncItem} {g th : Nat}
    (h : x.thread? = some (g, th)) : g = x.tg := by
  cases x <;> simp [SyncItem.thread?, SyncItem.tg] at h ⊢
  · exact h.1.symm
  · exact h.1.symm

def checkBarGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (bs : BarState) : Bool :=
  if h : j < u.size then
    let x := u[j]
    if bs.reached x && !inR R j then false
    else
      let bs1 := if inR R j then bs.recordSeen x else bs
      let bs2 := match x with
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
      checkBarGo u sp R (j + 1) bs'
  else true
termination_by u.size - j

def checkBarB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  checkBarGo u sp R 0 {}

private structure BarInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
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

def checkSgBarGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
    (seenLanes barLanes : Std.HashMap (Nat × Nat) UInt32) : Bool :=
  if h : j < u.size then
    let x := u[j]
    let fail := match x.simdLane? with
      | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
      | none => false
    if fail then false
    else
      let seenLanes' := match x.simdLane? with
        | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes
        | none => seenLanes
      let barLanes' := match x with
        | .sgBar g sg fl true mask =>
          if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then
            hmOr32 barLanes (g, sg) mask
          else barLanes
        | _ => barLanes
      checkSgBarGo u sp R (j + 1) seenLanes' barLanes'
  else true
termination_by u.size - j

def checkSgBarB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  checkSgBarGo u sp R 0 {} {}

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
      cases hf : (match x0.simdLane? with
        | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
        | none => false)
      · rfl
      · simp [x0, hf] at h
    change (if (match x0.simdLane? with
        | some (g, sg, l) => laneInMask (barLanes.getD (g, sg) 0) l && !inR R j
        | none => false) = true then false else _) = true at h
    rw [hnf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    let seenLanes' := match x0.simdLane? with
      | some (g, sg, l) => if inR R j then hmOr32 seenLanes (g, sg) (laneBit l) else seenLanes
      | none => seenLanes
    let barLanes' := match x0 with
      | .sgBar g sg fl true mask =>
        if flagsCover fl sp && ((seenLanes.getD (g, sg) 0 &&& mask) != 0) then
          hmOr32 barLanes (g, sg) mask
        else barLanes
      | _ => barLanes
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

/-- Published atomic releases reachable from `R`, keyed by exact canonical footprint `Fp = (loc, size)`:
- `dev`: device-scope published footprints
- `tg`: threadgroup-level published `(fp, gw)` pairs
- `th`: per-thread published `(fp, gw, tw)` triples (for exact same-thread `po-loc` release sequences). -/
structure Pub where
  dev : Std.HashSet Fp := {}
  tg : Std.HashSet (Fp × Nat) := {}
  th : Std.HashSet (Fp × Nat × Nat) := {}

/-- Publish exact footprint `fp` written by thread `(gw, tw)` at scope `sw`. -/
def Pub.add (P : Pub) (sw : SyncScope) (gw tw : Nat) (fp : Fp) : Pub :=
  match sw with
  | .device => { dev := P.dev.insert fp, tg := P.tg.insert (fp, gw), th := P.th.insert (fp, gw, tw) }
  | .threadgroup => { P with tg := P.tg.insert (fp, gw), th := P.th.insert (fp, gw, tw) }
  | .thread => P

/-- Does `P` contain a published release on footprint `fp` whose scope and `sr` mutually include
the writer and reader threadgroups? -/
def Pub.hit (P : Pub) (sr : SyncScope) (gr : Nat) (fp : Fp) : Bool :=
  match sr with
  | .device => P.dev.contains fp || P.tg.contains (fp, gr)
  | .threadgroup => P.tg.contains (fp, gr)
  | .thread => false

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

/-- One linear pass over `u` propagating both cross-thread atomic RMW release sequences and
same-thread `po-loc` atomic-write scope upgrades into `P`. -/
def propRmwGo (u : Array SyncItem) (j : Nat) (P : Pub) : Pub :=
  if h : j < u.size then
    let P' := match u[j] with
      | .acc a _ sc true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          if P.hit sc a.tg fp then P.add sc a.tg a.th fp else P
        else P
      | .acc a _ .device false =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          if P.th.contains (fp, a.tg, a.th) then P.add .device a.tg a.th fp else P
        else P
      | _ => P
    propRmwGo u (j + 1) P'
  else P
termination_by u.size - j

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

/-- Four linear RMW + `po-loc` passes over `u` reach the exact fixed point for arbitrary chains
of TG releases, TG RMWs, same-thread `po-loc` `.device` upgrades, and cross-TG `.device` RMWs.
Certified by `checkRmwClosedB`. -/
def propRmwPub (u : Array SyncItem) (P : Pub) : Pub :=
  propRmwGo u 0 (propRmwGo u 0 (propRmwGo u 0 (propRmwGo u 0 P)))

private theorem pubHas_propRmwPub_mono {u : Array SyncItem} {P : Pub} {s : SyncScope}
    {gw tw : Nat} {fp : Fp} (h : PubHas P s gw tw fp) : PubHas (propRmwPub u P) s gw tw fp :=
  pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 (pubHas_propRmwGo_mono 0 h)))

/-- Certified linear scan verifying `P` is closed under both cross-thread atomic RMW steps and
same-thread `po-loc` atomic-write release-sequence steps. -/
def checkRmwClosedGo (u : Array SyncItem) (P : Pub) (j : Nat) : Bool :=
  if h : j < u.size then
    let ok := match u[j] with
      | .acc a _ .device true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.hit .device a.tg fp ||
            (P.dev.contains fp && P.tg.contains (fp, a.tg) && P.th.contains (fp, a.tg, a.th))
        else true
      | .acc a _ .threadgroup true =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.hit .threadgroup a.tg fp ||
            (P.tg.contains (fp, a.tg) && P.th.contains (fp, a.tg, a.th))
        else true
      | .acc a _ .device false =>
        if a.atomic && a.write then
          let fp : Fp := (a.loc, a.size)
          !P.th.contains (fp, a.tg, a.th) ||
            (P.dev.contains fp && P.tg.contains (fp, a.tg))
        else true
      | _ => true
    ok && checkRmwClosedGo u P (j + 1)
  else true
termination_by u.size - j

def checkRmwClosedB (u : Array SyncItem) (P : Pub) : Bool :=
  checkRmwClosedGo u P 0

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

/-- Fence-tracking sets (reused symmetrically for forward release collection and backward
acquire checking), with participating-thread sets for `.bar` and 32-bit lane masks for `.sgBar`. -/
structure FTrack where
  th : Std.HashSet (Nat × Nat × SyncScope) := {}
  tgSeen : Std.HashSet (Nat × SyncScope) := {}
  tgBar : Std.HashSet (Nat × SyncScope) := {}
  tgBarTh : Std.HashSet (Nat × Nat × SyncScope) := {}
  sgSeen : Std.HashMap (Nat × Nat × SyncScope) UInt32 := {}
  sgBar : Std.HashMap (Nat × Nat × SyncScope) UInt32 := {}

def FTrack.addFence (ft : FTrack) (g j : Nat) (sc : SyncScope) : FTrack :=
  { ft with
    th := ft.th.insert (g, j, sc)
    tgSeen := ft.tgSeen.insert (g, sc)
    sgSeen := hmOr32 ft.sgSeen (g, j / SIMD, sc) (laneBit j) }

private def ftOnPartBarSc (ft : FTrack) (g : Nat) (ps : Array Bool) (sc : SyncScope)
    (b : Std.HashSet (Nat × Nat × SyncScope)) : Std.HashSet (Nat × Nat × SyncScope) :=
  if (List.range ps.size).any fun th => ps.getD th false && ft.th.contains (g, th, sc) then
    insertPartBy b ps fun th => (g, th, sc)
  else b

def FTrack.onBar (ft : FTrack) (g : Nat) (part : Option (Array Bool)) : FTrack :=
  match part with
  | none =>
    let b := hsInsertIf ft.tgBar (ft.tgSeen.contains (g, .thread)) (g, .thread)
    let b := hsInsertIf b (ft.tgSeen.contains (g, .threadgroup)) (g, .threadgroup)
    let b := hsInsertIf b (ft.tgSeen.contains (g, .device)) (g, .device)
    { ft with tgBar := b }
  | some ps =>
    let b := ftOnPartBarSc ft g ps .thread ft.tgBarTh
    let b := ftOnPartBarSc ft g ps .threadgroup b
    let b := ftOnPartBarSc ft g ps .device b
    { ft with tgBarTh := b }

def FTrack.onSgBar (ft : FTrack) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) : FTrack :=
  if !isMemBar then ft else
  let b := hmOr32If ft.sgBar ((ft.sgSeen.getD (g, sg, .thread) 0 &&& mask) != 0) (g, sg, .thread) mask
  let b := hmOr32If b ((ft.sgSeen.getD (g, sg, .threadgroup) 0 &&& mask) != 0) (g, sg, .threadgroup) mask
  let b := hmOr32If b ((ft.sgSeen.getD (g, sg, .device) 0 &&& mask) != 0) (g, sg, .device) mask
  { ft with sgBar := b }

def FTrack.has (ft : FTrack) (g j : Nat) (sc : SyncScope) : Bool :=
  ft.th.contains (g, j, sc) || ft.tgBar.contains (g, sc) || ft.tgBarTh.contains (g, j, sc) ||
    laneInMask (ft.sgBar.getD (g, j / SIMD, sc) 0) j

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

/-- Forward pass: collect all atomic writes directly released by some `p ∈ R` for space `sp`
into `Pub` (keyed by exact canonical footprint `Fp = (loc, size)`). -/
def collectPubGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (ft : FTrack)
    (P : Pub) : Pub :=
  if h : j < u.size then
    match u[j] with
    | .fence g th o sc fl =>
      let ft' := if inR R j && isRel o && flagsCover fl sp then ft.addFence g th sc else ft
      collectPubGo u sp R (j + 1) ft' P
    | .bar g _ part => collectPubGo u sp R (j + 1) (ft.onBar g part) P
    | .sgBar g sg _ isMemBar mask =>
      collectPubGo u sp R (j + 1) (ft.onSgBar g sg isMemBar mask) P
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        let has (sc : SyncScope) : Bool :=
          (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let P := if has .threadgroup then P.add .threadgroup a.tg a.th fp else P
        let P := if has .device then P.add .device a.tg a.th fp else P
        collectPubGo u sp R (j + 1) ft P
      else collectPubGo u sp R (j + 1) ft P
  else P
termination_by u.size - j

/-- Backward pass: verify no atomic read `r` acquired by some `q ∉ R` for space `sp` hits `P`. -/
def checkAcqGo (u : Array SyncItem) (sp : Nat) (R : Array Bool) (P : Pub) (ft : FTrack) : Nat → Bool
  | 0 => true
  | j + 1 =>
    if h : j < u.size then
      match u[j] with
      | .fence g th o sc fl =>
        let ft' := if !inR R j && isAcq o && flagsCover fl sp then ft.addFence g th sc else ft
        checkAcqGo u sp R P ft' j
      | .bar g _ part => checkAcqGo u sp R P (ft.onBar g part) j
      | .sgBar g sg _ isMemBar mask =>
        checkAcqGo u sp R P (ft.onSgBar g sg isMemBar mask) j
      | .acc b o s0 _ =>
        if b.atomic then
          let fp : Fp := (b.loc, b.size)
          let has (sr : SyncScope) : Bool :=
            (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
          let hit (sr : SyncScope) : Bool := has sr && P.hit sr b.tg fp
          if hit .threadgroup || hit .device then false
          else checkAcqGo u sp R P ft j
        else checkAcqGo u sp R P ft j
    else checkAcqGo u sp R P ft j

def checkOverSwB (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Bool :=
  let P0 := collectPubGo u sp R 0 {} {}
  let P := propRmwPub u P0
  checkRmwClosedB u P && checkAcqGo u sp R P {} u.size

/-- Invariant of `collectPubGo` at index `j`: `ft` captures every space-covering release fence in
`R` before `j` (and participating execution barriers / SIMD-group barriers after them before `j`),
and `P` captures every directly released atomic write before `j`. -/
private structure FwdInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat) (ft : FTrack)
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

private theorem laneInMask_mod (mask : UInt32) (th : Nat) :
    laneInMask mask (th % SIMD) = laneInMask mask th := by
  simp [laneInMask, laneBit, Nat.mod_mod]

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

/-- Dual backward invariant of `checkAcqGo` at index `j`: `ft` captures every space-covering
acquire fence `q ∉ R` with `q ≥ j` (and participating execution barriers / SIMD-group barriers
before them with `c ≥ j`). -/
private structure BwdInv (u : Array SyncItem) (sp : Nat) (R : Array Bool) (j : Nat)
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

/-- Certified check that `R` separates `i` from `k` in `OverHb u sp`:
`i ∈ R`, `k ∉ R`, and `R` is closed under `Po`, `BarOrd sp`, `SgBarOrd sp`, and `OverSw sp`. -/
def checkCutB (u : Array SyncItem) (sp : Nat) (R : Array Bool) (i k : Nat) : Bool :=
  inR R i && !inR R k && checkPoB u R && checkBarB u sp R && checkSgBarB u sp R &&
    checkOverSwB u sp R

/-- **Certified cut soundness**: if `checkCutB u sp R i k = true`, then `¬ OverHb u sp i k`. -/
theorem checkCutB_sound {u : Array SyncItem} {sp : Nat} {R : Array Bool} {i k : Nat}
    (h : checkCutB u sp R i k = true) : ¬ OverHb u sp i k := by
  unfold checkCutB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hi, hk⟩, hpo⟩, hbar⟩, hsg⟩, hsw⟩ := h
  exact not_overHb_of_closed hi hk
    (checkPoB_sound hpo) (checkBarB_sound hbar) (checkSgBarB_sound hsg) (checkOverSwB_sound hsw)

/-! ## Untrusted reachability search (`reachOverHb`) -/

/-- One forward propagation pass of `OverHb u sp` on `R`:
1. Propagate `Po`, `BarOrd sp`, `SgBarOrd sp` and collect published releases `P`.
2. Close `P` under atomic RMW and same-thread `po-loc` release sequences (`propRmwPub`).
3. Propagate `OverSw sp` from `P` to acquired atomic reads and acquire fences (`ExecIntraOrd`). -/
private def propStep (u : Array SyncItem) (sp : Nat) (R : Array Bool) : Array Bool × Bool := Id.run do
  let n := u.size
  let mut R := R
  let mut changed := false
  let mut seenTh : Std.HashSet (Nat × Nat) := {}
  let mut bs : BarState := {}
  let mut seenSg : Std.HashMap (Nat × Nat) UInt32 := {}
  let mut barSg : Std.HashMap (Nat × Nat) UInt32 := {}
  let mut ft : FTrack := {}
  let mut P : Pub := {}
  -- Pass 1: propagate IntraOrd and collect directly published releases
  for h : j in [0:n] do
    let x := u[j]
    let mut rj := inR R j
    if !rj then
      let hitPo := match x.thread? with | some p => seenTh.contains p | none => false
      let hitBar := bs.reached x
      let hitSg := match x.simdLane? with
        | some (g, sg, l) => laneInMask (barSg.getD (g, sg) 0) l
        | none => false
      if hitPo || hitBar || hitSg then
        rj := true
        R := R.setIfInBounds j true
        changed := true
    if rj then
      if let some p := x.thread? then seenTh := seenTh.insert p
      bs := bs.recordSeen x
      if let some (g, sg, l) := x.simdLane? then seenSg := hmOr32 seenSg (g, sg) (laneBit l)
    match x with
    | .bar g fl part =>
      if flagsCover fl sp then bs := bs.onBar g part
      ft := ft.onBar g part
    | .sgBar g sg fl imb mask =>
      if imb && flagsCover fl sp && ((seenSg.getD (g, sg) 0 &&& mask) != 0) then
        barSg := hmOr32 barSg (g, sg) mask
      ft := ft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if rj && isRel o && flagsCover fl sp then ft := ft.addFence g th sc
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        for sc in [SyncScope.threadgroup, .device] do
          if (rj && isRel o && s0 == sc) || ft.has a.tg a.th sc then
            P := P.add sc a.tg a.th fp
  -- Close P under atomic RMW and same-thread po-loc release sequences
  P := propRmwPub u P
  -- Pass 2: propagate OverSw from P to acquired atomic reads and subsequent acquire fences
  let mut aft : FTrack := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g _ part => aft := aft.onBar g part
    | .sgBar g sg _ imb mask => aft := aft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isAcq o && flagsCover fl sp && !inR R j && aft.has g th sc then
        R := R.setIfInBounds j true
        changed := true
    | .acc b o s0 _ =>
      if b.atomic then
        let fp : Fp := (b.loc, b.size)
        for sr in [SyncScope.threadgroup, .device] do
          if P.hit sr b.tg fp then
            if isAcq o && s0 == sr && !inR R j then
              R := R.setIfInBounds j true
              changed := true
            aft := aft.addFence b.tg b.th sr
  return (R, changed)

private def reachLoop (u : Array SyncItem) (sp : Nat) : Nat → Array Bool → Array Bool
  | 0, R => R
  | fuel + 1, R =>
    let (R', changed) := propStep u sp R
    if changed then reachLoop u sp fuel R' else R'

/-- Compute the forward closure of `{src}` under `OverHb u sp` (untrusted; verified by `checkCutB`). -/
def reachOverHb (u : Array SyncItem) (src : Nat) (maxIter : Nat := 64) (sp : Nat := 1) :
    Array Bool :=
  let R0 := (Array.replicate u.size false).setIfInBounds src true
  reachLoop u sp maxIter R0

/-! ## 64-bit batched multi-source propagation (`reachOverHbBatch`) -/

@[inline] private def bitOf (lane : Nat) : UInt64 :=
  (1 : UInt64) <<< UInt64.ofNat lane

@[inline] private def hasBit (m : UInt64) (lane : Nat) : Bool :=
  lane < 64 && (m &&& bitOf lane) != 0

@[inline] private def inBits (bits : Array UInt64) (j : Nat) : UInt64 :=
  bits.getD j 0

@[inline] private def hmOr {α : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α UInt64) (k : α) (v : UInt64) : Std.HashMap α UInt64 :=
  if v == 0 then m else m.insert k (m.getD k 0 ||| v)

private structure FTrackMask where
  th : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  tgSeen : Std.HashMap (Nat × SyncScope) UInt64 := {}
  tgBar : Std.HashMap (Nat × SyncScope) UInt64 := {}
  tgBarTh : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  sgSeen : Std.HashMap (Nat × Nat × Nat × SyncScope) UInt64 := {}
  sgBar : Std.HashMap (Nat × Nat × Nat × SyncScope) UInt64 := {}

private def FTrackMask.addFence (ft : FTrackMask) (g j : Nat) (sc : SyncScope) (m : UInt64) :
    FTrackMask :=
  if m == 0 then ft
  else
    { ft with
      th := hmOr ft.th (g, j, sc) m
      tgSeen := hmOr ft.tgSeen (g, sc) m
      sgSeen := hmOr ft.sgSeen (g, j / SIMD, j % SIMD, sc) m }

private def FTrackMask.onBar (ft : FTrackMask) (g : Nat) (part : Option (Array Bool)) : FTrackMask :=
  match part with
  | none =>
    let b := hmOr ft.tgBar (g, .thread) (ft.tgSeen.getD (g, .thread) 0)
    let b := hmOr b (g, .threadgroup) (ft.tgSeen.getD (g, .threadgroup) 0)
    let b := hmOr b (g, .device) (ft.tgSeen.getD (g, .device) 0)
    { ft with tgBar := b }
  | some ps => Id.run do
    let mut b := ft.tgBarTh
    for sc in [SyncScope.thread, .threadgroup, .device] do
      let mut uMask : UInt64 := 0
      for th in [0:ps.size] do
        if ps.getD th false then
          uMask := uMask ||| ft.th.getD (g, th, sc) 0
      if uMask != 0 then
        for th in [0:ps.size] do
          if ps.getD th false then
            b := hmOr b (g, th, sc) uMask
    return { ft with tgBarTh := b }

private def FTrackMask.onSgBar (ft : FTrackMask) (g sg : Nat) (isMemBar : Bool) (mask : UInt32) :
    FTrackMask :=
  if !isMemBar || mask == 0 then ft
  else Id.run do
    let mut b := ft.sgBar
    for sc in [SyncScope.thread, .threadgroup, .device] do
      let mut uMask : UInt64 := 0
      for l in [0:SIMD] do
        if laneInMask mask l then
          uMask := uMask ||| ft.sgSeen.getD (g, sg, l, sc) 0
      if uMask != 0 then
        for l in [0:SIMD] do
          if laneInMask mask l then
            b := hmOr b (g, sg, l, sc) uMask
    return { ft with sgBar := b }

private def FTrackMask.mask (ft : FTrackMask) (g j : Nat) (sc : SyncScope) : UInt64 :=
  ft.th.getD (g, j, sc) 0 ||| ft.tgBar.getD (g, sc) 0 |||
    ft.tgBarTh.getD (g, j, sc) 0 ||| ft.sgBar.getD (g, j / SIMD, j % SIMD, sc) 0

private structure PubMask where
  dev : Std.HashMap Fp UInt64 := {}
  tg : Std.HashMap (Fp × Nat) UInt64 := {}
  th : Std.HashMap (Fp × Nat × Nat) UInt64 := {}

private def PubMask.add (P : PubMask) (sw : SyncScope) (gw tw : Nat) (fp : Fp) (m : UInt64) :
    PubMask :=
  if m == 0 then P
  else match sw with
    | .device => { dev := hmOr P.dev fp m, tg := hmOr P.tg (fp, gw) m, th := hmOr P.th (fp, gw, tw) m }
    | .threadgroup => { P with tg := hmOr P.tg (fp, gw) m, th := hmOr P.th (fp, gw, tw) m }
    | .thread => P

private def PubMask.hit (P : PubMask) (sr : SyncScope) (gr : Nat) (fp : Fp) : UInt64 :=
  match sr with
  | .device => P.dev.getD fp 0 ||| P.tg.getD (fp, gr) 0
  | .threadgroup => P.tg.getD (fp, gr) 0
  | .thread => 0

private def propRmwPubMaskOnce (u : Array SyncItem) (P0 : PubMask) : PubMask := Id.run do
  let mut P := P0
  for x in u do
    match x with
    | .acc a _ sc true =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        let hm := P.hit sc a.tg fp
        if hm != 0 then
          P := P.add sc a.tg a.th fp hm
    | .acc a _ .device false =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        let hm := P.th.getD (fp, a.tg, a.th) 0
        if hm != 0 then
          P := P.add .device a.tg a.th fp hm
    | _ => pure ()
  return P

/-- One bit-parallel forward propagation pass of `OverHb u sp` across up to 64 sources:
propagates `Po`, `BarOrd sp`, `SgBarOrd sp`, RMW + `po-loc` release sequences, and `OverSw sp`
via 64-bit `UInt64` bitwise OR. -/
private def propStepBatch (u : Array SyncItem) (sp : Nat) (bits : Array UInt64) :
    Array UInt64 × Bool := Id.run do
  let n := u.size
  let mut bits := bits
  let mut changed := false
  let mut seenTh : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut seenTg : Std.HashMap Nat UInt64 := {}
  let mut seenNonTh : Std.HashMap Nat UInt64 := {}
  let mut barTgAll : Std.HashMap Nat UInt64 := {}
  let mut barNonTh : Std.HashMap Nat UInt64 := {}
  let mut barTh : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut seenSg : Std.HashMap (Nat × Nat × Nat) UInt64 := {}
  let mut barSg : Std.HashMap (Nat × Nat × Nat) UInt64 := {}
  let mut ft : FTrackMask := {}
  let mut P : PubMask := {}
  -- Pass 1: propagate IntraOrd and collect published releases per lane
  for h : j in [0:n] do
    let x := u[j]
    let cur := inBits bits j
    let hitPo := match x.thread? with | some p => seenTh.getD p 0 | none => 0
    let hitBar := barTgAll.getD x.tg 0 ||| match x.thread? with
      | none => barNonTh.getD x.tg 0
      | some (_, th) => barTh.getD (x.tg, th) 0
    let hitSg := match x.simdLane? with | some p => barSg.getD p 0 | none => 0
    let rj := cur ||| hitPo ||| hitBar ||| hitSg
    if rj != cur then
      bits := bits.setIfInBounds j rj
      changed := true
    if rj != 0 then
      match x.thread? with
      | some p => seenTh := hmOr seenTh p rj
      | none => seenNonTh := hmOr seenNonTh x.tg rj
      seenTg := hmOr seenTg x.tg rj
      if let some p := x.simdLane? then seenSg := hmOr seenSg p rj
    match x with
    | .bar g fl part =>
      if flagsCover fl sp then
        match part with
        | none =>
          let sg := seenTg.getD g 0
          if sg != 0 then barTgAll := hmOr barTgAll g sg
        | some ps =>
          let mut uMask := seenNonTh.getD g 0
          for th in [0:ps.size] do
            if ps.getD th false then
              uMask := uMask ||| seenTh.getD (g, th) 0
          if uMask != 0 then
            barNonTh := hmOr barNonTh g uMask
            for th in [0:ps.size] do
              if ps.getD th false then
                barTh := hmOr barTh (g, th) uMask
      ft := ft.onBar g part
    | .sgBar g sg fl imb mask =>
      if imb && flagsCover fl sp && mask != 0 then
        let mut uMask : UInt64 := 0
        for l in [0:SIMD] do
          if laneInMask mask l then
            uMask := uMask ||| seenSg.getD (g, sg, l) 0
        if uMask != 0 then
          for l in [0:SIMD] do
            if laneInMask mask l then
              barSg := hmOr barSg (g, sg, l) uMask
      ft := ft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isRel o && flagsCover fl sp && rj != 0 then ft := ft.addFence g th sc rj
    | .acc a o s0 _ =>
      if a.atomic && a.write then
        let fp : Fp := (a.loc, a.size)
        for sc in [SyncScope.threadgroup, .device] do
          let rm := (if isRel o && s0 == sc then rj else 0) ||| ft.mask a.tg a.th sc
          if rm != 0 then
            P := P.add sc a.tg a.th fp rm
  -- Close PubMask under atomic RMW and same-thread po-loc release sequences (4 passes)
  P := propRmwPubMaskOnce u (propRmwPubMaskOnce u (propRmwPubMaskOnce u (propRmwPubMaskOnce u P)))
  -- Pass 2: propagate OverSw from P to acquired atomic reads and subsequent acquire fences
  let mut aft : FTrackMask := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g _ part => aft := aft.onBar g part
    | .sgBar g sg _ imb mask => aft := aft.onSgBar g sg imb mask
    | .fence g th o sc fl =>
      if isAcq o && flagsCover fl sp then
        let hm := aft.mask g th sc
        if hm != 0 then
          let cur := inBits bits j
          let nxt := cur ||| hm
          if nxt != cur then
            bits := bits.setIfInBounds j nxt
            changed := true
    | .acc b o s0 _ =>
      if b.atomic then
        let fp : Fp := (b.loc, b.size)
        for sr in [SyncScope.threadgroup, .device] do
          let hm := P.hit sr b.tg fp
          if hm != 0 then
            if isAcq o && s0 == sr then
              let cur := inBits bits j
              let nxt := cur ||| hm
              if nxt != cur then
                bits := bits.setIfInBounds j nxt
                changed := true
            aft := aft.addFence b.tg b.th sr hm
  return (bits, changed)

private def reachBatchLoop (u : Array SyncItem) (sp : Nat) : Nat → Array UInt64 → Array UInt64
  | 0, bits => bits
  | fuel + 1, bits =>
    let (bits', changed) := propStepBatch u sp bits
    if changed then reachBatchLoop u sp fuel bits' else bits'

/-- Compute forward closures of up to 64 sources in parallel under `OverHb u sp` using 64-bit
bitmasks (untrusted; extracted cuts are verified by `checkCutB`). Lane `l < min srcs.size 64`
tracks reachability from `srcs[l]`. -/
def reachOverHbBatch (u : Array SyncItem) (srcs : Array Nat) (maxIter : Nat := 64)
    (sp : Nat := 1) : Array UInt64 :=
  let limit := min srcs.size 64
  let bits0 := Id.run do
    let mut b := Array.replicate u.size (0 : UInt64)
    for l in [0:limit] do
      if h : l < srcs.size then
        let src := srcs[l]
        b := b.setIfInBounds src (inBits b src ||| bitOf l)
    return b
  reachBatchLoop u sp maxIter bits0

/-- Extract bit `lane` (`< 64`) from a bit-parallel reachability array as a Boolean cut. -/
def extractBatchCut (bits : Array UInt64) (lane : Nat) : Array Bool :=
  if lane < 64 then
    let mask := bitOf lane
    bits.map fun m => (m &&& mask) != 0
  else Array.replicate bits.size false

/-! ## Race predicate, write-write check, and verified judge -/

/-- Accesses `i < k` conflict on byte `x`: both cover `x`, at least one writes, not exempted by
`atomicSyncExempt`, either cross-threadgroup device memory or same-threadgroup distinct SIMD groups. -/
def racySyncB (u : Array SyncItem) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ sa _), some (.acc b _ sb _) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) &&
      !atomicSyncExempt a b sa sb &&
      ((a.tg != b.tg && x.space == 1) || (a.tg == b.tg && a.th / SIMD != b.th / SIMD))
  | _, _ => false

/-- Accesses `i < k` form a same-SIMD-group atomic conflict on byte `x`: distinct threads in the
same SIMD group, covering `x`, at least one writing, at least one atomic (`a.atomic || b.atomic`),
not exempted by `atomicSyncExempt` (atomic-vs-plain, mixed-size atomic, or narrow/thread-scope
atomic). Identifiable for `SUSPECT` reporting; never promoted to `CONFIRMED` by `racySyncB`. -/
def sameSimdAtomicConflict (u : Array SyncItem) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ sa _), some (.acc b _ sb _) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) &&
      (a.atomic || b.atomic) && !atomicSyncExempt a b sa sb &&
      a.tg == b.tg && a.th != b.th && a.th / SIMD == b.th / SIMD
  | _, _ => false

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

/-- No plain write of byte `x` by the thread of `a` follows from `j` on, up to the next
`x.space`-covering participating barrier of its threadgroup (`interval`) or the end of the run
(`!interval`). -/
def lastSyncB (u : Array SyncItem) (a : Acc) (x : Loc) (interval whole : Bool) (j : Nat) : Bool :=
  if h : j < u.size then
    match u[j] with
    | .bar g fl part =>
      if interval && g == a.tg && flagsCover fl x.space && partAllowsTh part a.th then true
      else lastSyncB u a x interval whole (j + 1)
    | .acc b _ _ _ =>
      if b.tg == a.tg && b.th == a.th && b.write && b.covers x then false
      else lastSyncB u a x interval whole (j + 1)
    | .fence .. | .sgBar .. => lastSyncB u a x interval whole (j + 1)
  else whole
termination_by u.size - j

/-- Write-write non-benign check (identical semantics to `Race.wwOK`). -/
def wwSyncOK (u : Array SyncItem) (whole : Bool) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ _ _), some (.acc b _ _ _) =>
    if a.write && b.write && !a.atomic && !b.atomic then
      let iv := a.tg == b.tg
      lastSyncB u a x iv whole (i + 1) && lastSyncB u b x iv whole (k + 1) &&
        (match a.byteAt x, b.byteAt x with
         | some b1, some b2 => b1 != b2
         | _, _ => false) &&
        u.all fun | .acc c _ _ _ => decide (c.loc.space < 4) | _ => true
    else true
  | _, _ => false

def atClaimSync (u : Array SyncItem) (c : Claim) (i : Nat) : Bool :=
  match u[i]? with
  | some (.acc a _ _ _) => c.at a
  | _ => false

/-- Verified check of candidate pair `p` with separation cuts `R1` (`i ⊀ k`) and `R2` (`k ⊀ i`)
under `OverHb u p.x.space`. -/
def checkPairSyncB (u : Array SyncItem) (whole : Bool) (c : Claim) (p : Pair)
    (R1 R2 : Array Bool) : Bool :=
  racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
    (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine &&
    checkCutB u p.x.space R1 p.i p.k && checkCutB u p.x.space R2 p.k p.i

/-- Candidate search on `u` (untrusted; `judgeSync` verifies every candidate with `checkPairSyncB`). -/
def searchSync (u : Array SyncItem) (c : Claim) (cap : Nat := 64) : Option (Array Pair × Bool) := Id.run do
  let mut mine : Std.HashMap Loc (Array Nat) := {}
  for h : i in [0:u.size] do
    if let .acc a _ _ _ := u[i] then
      if c.at a then
        for d in [0:min a.size 4096] do
          let x := a.loc.add d
          mine := mine.insert x ((mine.getD x #[]).push i)
  if mine.isEmpty then return none
  let mut pref : Array Pair := #[]
  let mut rest : Array Pair := #[]
  let mut any := false
  for h : k in [0:u.size] do
    if pref.size ≥ cap then break
    if let .acc b _ sb _ := u[k] then
      if b.loc.space ≥ 4 then continue
      for d in [0:min b.size 4096] do
        let x := b.loc.add d
        for i in mine.getD x #[] do
          if i == k then continue
          let some (.acc a _ sa _) := u[i]? | continue
          let cross := a.tg != b.tg && x.space == 1
          let inside := a.tg == b.tg && a.th != b.th
          let conflict := (a.write || b.write) && !atomicSyncExempt a b sa sb
          if conflict && (cross || inside) then any := true
          if conflict && (cross || (inside && a.th / SIMD != b.th / SIMD)) then
            let p : Pair := if i < k then ⟨i, k, x, i⟩ else ⟨k, i, x, i⟩
            if c.other == some (b.th, b.tg, b.line) then pref := pref.push p
            else if rest.size < cap then rest := rest.push p
  return some (pref ++ rest, any)

inductive SyncOutcome where
  | confirmed (p : Pair)
  | noAccess (why : String)
  | ordered (why : String)
  | benign (why : String)
  | none (why : String)

/-- Scan candidates `idx .. endIdx - 1` against a single batched `reachOverHbBatch` result for
space `sp0`, verifying any apparently unordered candidate with `checkPairSyncB` (falling back
safely to single-source `reachOverHb` if `p.x.space ≠ sp0` or a batched cut fails `checkPairSyncB`). -/
private def checkBatchChunk (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair)
    (sp0 : Nat) (bits : Array UInt64) (idx endIdx m : Nat) :
    Option (Pair × Array Bool × Array Bool) :=
  let pos := idx + m
  if h : pos < endIdx ∧ pos < cands.size then
    let p := cands[pos]
    let l1 := 2 * m
    let l2 := 2 * m + 1
    if p.x.space == sp0 && (hasBit (inBits bits p.k) l1 || hasBit (inBits bits p.i) l2) then
      checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
    else
      let R1 := extractBatchCut bits l1
      let R2 := extractBatchCut bits l2
      if p.x.space == sp0 && checkPairSyncB u whole c p R1 R2 then
        some (p, R1, R2)
      else if racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
          (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine then
        let R1' := reachOverHb u p.i 64 p.x.space
        if !inR R1' p.k then
          let R2' := reachOverHb u p.k 64 p.x.space
          if !inR R2' p.i && checkPairSyncB u whole c p R1' R2' then
            some (p, R1', R2')
          else checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
        else checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
      else checkBatchChunk u whole c cands sp0 bits idx endIdx (m + 1)
  else none
termination_by endIdx - (idx + m)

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

/-- Test candidates in `cands` starting at `idx` in chunks of up to 32 pairs (64 endpoints via
`reachOverHbBatch`), returning the first verified unordered race with certified separation cuts. -/
private def findVerified (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair)
    (idx : Nat) : Option (Pair × Array Bool × Array Bool) :=
  if h : idx < cands.size then
    let endIdx := min cands.size (idx + 32)
    let sp0 := cands[idx].x.space
    let srcs := Id.run do
      let mut s : Array Nat := Array.mkEmpty ((endIdx - idx) * 2)
      for pos in [idx:endIdx] do
        if hp : pos < cands.size then
          let p := cands[pos]
          s := s.push p.i
          s := s.push p.k
      return s
    let bits := reachOverHbBatch u srcs 64 sp0
    match checkBatchChunk u whole c cands sp0 bits idx endIdx 0 with
    | some res => some res
    | none => findVerified u whole c cands endIdx
  else none
termination_by cands.size - idx
decreasing_by
  have : idx < min cands.size (idx + 32) := by omega
  omega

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

/-- Judge a race claim on a sync-annotated trace `u` containing fences and/or ordered atomics. -/
def judgeSync (u : Array SyncItem) (whole : Bool) (c : Claim) : SyncOutcome :=
  match searchSync u c with
  | none => .noAccess s!"the witness makes no access at line {c.line} in the claimed allocation"
  | some (cands, any) =>
    match findVerified u whole c cands 0 with
    | some (p, R1, R2) =>
      if checkPairSyncB u whole c p R1 R2 then .confirmed p else .none "unreachable"
    | none =>
      if !cands.isEmpty then
        .ordered s!"the conflicting accesses at line {c.line} are ordered by barriers, fences or atomics that are not relaxed (or are benign write/write overlaps)"
      else if any then
        .benign "the conflicting accesses are of one SIMD group"
      else
        .none s!"no access of another thread conflicts with the access at line {c.line}"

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
