import AIRLean.Check.Race
import AIRLean.Check.Relaxed
import Std.Data.HashSet

/-!
# Fence and ordered-atomic happens-before race judge

Extends `Check/Race.lean` and `Check/Relaxed.lean` to decide races in runs that contain
`atomic_thread_fence` (thread, threadgroup, or device scope; acquire, release, acq_rel, or
seq_cst) and ordered atomic operations (`acquire`, `release`, `acq_rel`, `seq_cst`).

## Memory model and all-`rf` soundness

A replayed run is represented as `u : Array SyncItem` in scheduler order: memory accesses with
their ordering and synchronization scope (`SyncScope`), fences, threadgroup barriers, and
SIMD-group collectives/barriers.

* `IntraOrd u i k` captures intra-threadgroup ordering: same-thread program order (`Po`), a
  threadgroup barrier (`BarOrd`), or a SIMD-group collective/barrier (`SgBarOrd`).
* `Release u p w sc` holds when `p = w` is a release/acq_rel/seq_cst atomic write at scope `sc`,
  or `p` is a release/acq_rel/seq_cst fence at scope `sc` that is `IntraOrd`-before atomic write
  `w` (covering both same-thread fence+store and cross-thread fence+barrier+store patterns such as
  CUDA/Metal `threadFenceReduction`).
* `Acquire u r q sc` is the dual for acquire/acq_rel/seq_cst atomic reads and fences.
* `SyncSw u rf p q` requires mutual scope inclusion (`sw.includes gw tw gr tr` and
  `sr.includes gw tw gr tr`) on an atomic write `w` read by atomic read `r` under reads-from `rf`.
* `OverSw u p q` / `OverHb u` is the conservative `rf`-independent over-approximation across ALL
  valid reads-from relations (`ValidRf u rf`), also conservatively covering release sequences.

## Certified non-reachability (`checkCutB`)

Rather than trusting a graph search, `judgeSync` computes candidate forward-closed reachable sets
`R1`, `R2` (`reachOverHb`) and verifies them with `checkCutB u R i k`:

* `inR R i = true` and `inR R k = false`;
* `checkPoB u R`: `R` is closed under `Po`;
* `checkBarB u R`: `R` is closed under `BarOrd`;
* `checkSgBarB u R`: `R` is closed under `SgBarOrd`;
* `checkOverSwB u R`: `R` is closed under `OverSw` (forward release collection + backward acquire
  check, linear in trace length).

## Main theorems
* `syncHb_le_overHb`: for every `ValidRf u rf`, `SyncHb u rf i k → OverHb u i k`.
* `checkCutB_sound`: `checkCutB u R i k = true → ¬ OverHb u i k`.
* `judgeSync_confirmed`: every confirmed pair passes `racySyncB`, `wwSyncOK`, `atClaimSync`, and
  neither item happens before the other in `OverHb u`.
* `judgeSync_sound`: every pair confirmed by `judgeSync` is a `SyncDataRace u rf` under **every**
  valid reads-from relation `rf`.
-/

namespace AIRLean.Check.SyncRace
open AIRLean.Check.Race (Acc Pair Claim)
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

/-- Does scope `s` include cross-thread synchronization between `(g1, t1)` and `(g2, t2)`?
`thread` (`thread_scope_thread`, scope 0) orders only within a single thread, which is already
captured by program order `Po` — it never establishes a cross-thread synchronizes-with edge. -/
def SyncScope.includes : SyncScope → Nat → Nat → Nat → Nat → Bool
  | .device, _, _, _, _ => true
  | .threadgroup, g1, _, g2, _ => g1 == g2
  | .thread, _, _, _, _ => false

/-- An item of a sync-annotated trace. -/
inductive SyncItem where
  | acc (a : Acc) (ord : IR.Ordering) (sc : SyncScope)
  | fence (tg th : Nat) (ord : IR.Ordering) (sc : SyncScope)
  | bar (tg : Nat)
  | sgBar (tg sg : Nat)
  deriving Inhabited

def SyncItem.tg : SyncItem → Nat
  | .acc a _ _ => a.tg
  | .fence g _ _ _ => g
  | .bar g => g
  | .sgBar g _ => g

def SyncItem.thread? : SyncItem → Option (Nat × Nat)
  | .acc a _ _ => some (a.tg, a.th)
  | .fence g j _ _ => some (g, j)
  | .bar _ | .sgBar _ _ => none

def SyncItem.simd? : SyncItem → Option (Nat × Nat)
  | .acc a _ _ => some (a.tg, a.th / SIMD)
  | .fence g j _ _ => some (g, j / SIMD)
  | .sgBar g sg => some (g, sg)
  | .bar _ => none

/-! ## Scoped memory model with fences and ordered atomics -/

section Model
variable (u : Array SyncItem)

def Writes (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc, u[i]? = some (.acc a o sc) ∧ a.write = true ∧ a.covers x = true

def Reads (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc, u[i]? = some (.acc a o sc) ∧ (a.write = false ∨ a.atomic = true) ∧ a.covers x = true

/-- Any valid reads-from relation `rf` relates a write of byte `x` to a read of byte `x`. -/
def ValidRf (rf : Nat → Nat → Loc → Prop) : Prop :=
  ∀ w r x, rf w r x → Writes u w x ∧ Reads u r x

/-- Program order: two items of one thread `(tg, th)`. -/
def Po (i k : Nat) : Prop :=
  i < k ∧ ∃ p, (u[i]?.bind SyncItem.thread?) = some p ∧ (u[k]?.bind SyncItem.thread?) = some p

/-- Threadgroup barrier order: a barrier of threadgroup `g` lies strictly between `i` and `k`. -/
def BarOrd (i k : Nat) : Prop :=
  ∃ b x y, i < b ∧ b < k ∧ u[i]? = some x ∧ u[k]? = some y ∧
    x.tg = y.tg ∧ u[b]? = some (.bar x.tg)

/-- SIMD-group collective/barrier order: a `.sgBar g sg` lies strictly between `i` and `k`. -/
def SgBarOrd (i k : Nat) : Prop :=
  ∃ b g sg, i < b ∧ b < k ∧ (u[i]?.bind SyncItem.simd?) = some (g, sg) ∧
    (u[k]?.bind SyncItem.simd?) = some (g, sg) ∧ u[b]? = some (.sgBar g sg)

/-- Intra-threadgroup ordering: program order, threadgroup barrier, or SIMD-group collective. -/
def IntraOrd (i k : Nat) : Prop :=
  Po u i k ∨ BarOrd u i k ∨ SgBarOrd u i k

/-- `p` releases atomic access `w` at scope `sc`: either `p = w` is a release/acq_rel/seq_cst
atomic, or `p` is a release/acq_rel/seq_cst fence `IntraOrd`-before `w`. -/
def Release (p w : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0, u[w]? = some (.acc a o s0) ∧ a.atomic = true ∧
    ((p = w ∧ isRel o = true ∧ sc = s0) ∨
      (IntraOrd u p w ∧ ∃ g j o', u[p]? = some (.fence g j o' sc) ∧ isRel o' = true))

/-- `q` acquires at atomic access `r` at scope `sc`: either `q = r` is an acquire/acq_rel/seq_cst
atomic, or `q` is an acquire/acq_rel/seq_cst fence `IntraOrd`-after `r`. -/
def Acquire (r q : Nat) (sc : SyncScope) : Prop :=
  ∃ a o s0, u[r]? = some (.acc a o s0) ∧ a.atomic = true ∧
    ((q = r ∧ isAcq o = true ∧ sc = s0) ∨
      (IntraOrd u r q ∧ ∃ g j o', u[q]? = some (.fence g j o' sc) ∧ isAcq o' = true))

/-- Scoped synchronises-with under a given reads-from relation `rf` (mutual scope inclusion). -/
def SyncSw (rf : Nat → Nat → Loc → Prop) (p q : Nat) : Prop :=
  ∃ w r x sw sr gw tw gr tr,
    rf w r x ∧ Release u p w sw ∧ Acquire u r q sr ∧
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) ∧
    (u[r]?.bind SyncItem.thread?) = some (gr, tr) ∧
    sw.includes gw tw gr tr = true ∧ sr.includes gw tw gr tr = true

/-- Scoped happens-before parameterized by an arbitrary `rf`. -/
inductive SyncHb (rf : Nat → Nat → Loc → Prop) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → SyncHb rf i k
  | bar {i k : Nat} : BarOrd u i k → SyncHb rf i k
  | sgBar {i k : Nat} : SgBarOrd u i k → SyncHb rf i k
  | sw {i k : Nat} : SyncSw u rf i k → SyncHb rf i k
  | trans {i j k : Nat} : SyncHb rf i j → SyncHb rf j k → SyncHb rf i k

/-- Conservative `rf`-independent over-approximation of `SyncSw` across all valid `rf`
(also covering arbitrary release sequences). -/
def OverSw (p q : Nat) : Prop :=
  ∃ w r x sw sr gw tw gr tr,
    Writes u w x ∧ Reads u r x ∧ Release u p w sw ∧ Acquire u r q sr ∧
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) ∧
    (u[r]?.bind SyncItem.thread?) = some (gr, tr) ∧
    sw.includes gw tw gr tr = true ∧ sr.includes gw tw gr tr = true

/-- Conservative `rf`-independent over-approximation of `SyncHb` across all valid `rf`. -/
inductive OverHb : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → OverHb i k
  | bar {i k : Nat} : BarOrd u i k → OverHb i k
  | sgBar {i k : Nat} : SgBarOrd u i k → OverHb i k
  | sw {i k : Nat} : OverSw u i k → OverHb i k
  | trans {i j k : Nat} : OverHb i j → OverHb j k → OverHb i k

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
neither happening before the other under `SyncHb u rf`. -/
def SyncDataRace (rf : Nat → Nat → Loc → Prop) (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o' sc sc', u[i]? = some (.acc a o sc) ∧ u[k]? = some (.acc b o' sc') ∧
    a.covers x = true ∧ b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicSyncExempt a b sc sc' = false ∧
    ¬ SyncHb u rf i k ∧ ¬ SyncHb u rf k i

end Model

/-- **All-`rf` soundness**: for every valid `rf`, `SyncHb u rf` is contained in `OverHb u`. -/
theorem syncHb_le_overHb {u : Array SyncItem} {rf : Nat → Nat → Loc → Prop} (hrf : ValidRf u rf)
    {i k : Nat} (h : SyncHb u rf i k) : OverHb u i k := by
  induction h with
  | po h => exact .po h
  | bar h => exact .bar h
  | sgBar h => exact .sgBar h
  | sw h =>
    obtain ⟨w, r, x, sw, sr, gw, tw, gr, tr, hwr, hrel, hacq, hwt, hrt, hisw, hisr⟩ := h
    obtain ⟨hw, hr⟩ := hrf w r x hwr
    exact .sw ⟨w, r, x, sw, sr, gw, tw, gr, tr, hw, hr, hrel, hacq, hwt, hrt, hisw, hisr⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ## Certified non-reachability via forward-closed cuts (`checkCutB`) -/

/-- Membership in candidate cut set `R`. -/
@[inline] def inR (R : Array Bool) (j : Nat) : Bool := R.getD j false

/-- If `R` contains `i`, excludes `k`, and is closed under every edge of `OverHb u`,
then `k` is not reachable from `i` in `OverHb u`. -/
theorem not_overHb_of_closed {u : Array SyncItem} {R : Array Bool} {i k : Nat}
    (hi : inR R i = true) (hk : inR R k = false)
    (hPo : ∀ a b, inR R a = true → Po u a b → inR R b = true)
    (hBar : ∀ a b, inR R a = true → BarOrd u a b → inR R b = true)
    (hSg : ∀ a b, inR R a = true → SgBarOrd u a b → inR R b = true)
    (hSw : ∀ p q, inR R p = true → OverSw u p q → inR R q = true) :
    ¬ OverHb u i k := by
  have hcl : ∀ a b, OverHb u a b → inR R a = true → inR R b = true := by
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

/-! ### 2. Threadgroup barrier closure checker (`checkBarB`) -/

def checkBarGo (u : Array SyncItem) (R : Array Bool) (j : Nat)
    (seenTg barTg : Std.HashSet Nat) : Bool :=
  if h : j < u.size then
    let x := u[j]
    let g := x.tg
    if barTg.contains g && !inR R j then false
    else
      let seenTg' := if inR R j then seenTg.insert g else seenTg
      let barTg' := match x with
        | .bar g' => if seenTg.contains g' then barTg.insert g' else barTg
        | _ => barTg
      checkBarGo u R (j + 1) seenTg' barTg'
  else true
termination_by u.size - j

def checkBarB (u : Array SyncItem) (R : Array Bool) : Bool :=
  checkBarGo u R 0 {} {}

private theorem checkBarGo_sound {u : Array SyncItem} {R : Array Bool} (j : Nat)
    (seenTg barTg : Std.HashSet Nat)
    (h : checkBarGo u R j seenTg barTg = true)
    (hSeen : ∀ a x, a < j → inR R a = true → u[a]? = some x → seenTg.contains x.tg = true)
    (hBar : ∀ a c x, a < c → c < j → inR R a = true → u[a]? = some x →
      u[c]? = some (.bar x.tg) → barTg.contains x.tg = true) :
    ∀ a b, b ≥ j → inR R a = true → BarOrd u a b → inR R b = true := by
  unfold checkBarGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h
    let x0 := u[j]
    let g0 := x0.tg
    by_cases hbad : barTg.contains g0 = true ∧ inR R j = false
    · simp [g0, x0, hbad.1, hbad.2] at h
    · have hnotbad : (barTg.contains g0 && !inR R j) = false := by
        cases hs : barTg.contains g0 <;> cases hr : inR R j <;> simp_all
      change (if (barTg.contains g0 && !inR R j) = true then false else _) = true at h
      rw [hnotbad] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      let seenTg' := if inR R j then seenTg.insert g0 else seenTg
      let barTg' := match x0 with
        | .bar g' => if seenTg.contains g' then barTg.insert g' else barTg
        | _ => barTg
      have hSeen' : ∀ a x, a < j + 1 → inR R a = true → u[a]? = some x →
          seenTg'.contains x.tg = true := by
        intro a x ha har hax
        by_cases haeq : a = j
        · subst haeq
          rw [hget] at hax; cases hax
          simp [seenTg', har, g0, x0, Std.HashSet.contains_insert]
        · have hprev := hSeen a x (by omega) har hax
          dsimp only [seenTg']
          split
          · simp [Std.HashSet.contains_insert, hprev]
          · exact hprev
      have hBar' : ∀ a c x, a < c → c < j + 1 → inR R a = true → u[a]? = some x →
          u[c]? = some (.bar x.tg) → barTg'.contains x.tg = true := by
        intro a c x hac hcj har hax hcb
        by_cases hceq : c = j
        · subst hceq
          rw [hget] at hcb
          have hx0 : x0 = .bar x.tg := Option.some.inj hcb
          have hsx : seenTg.contains x.tg = true := hSeen a x hac har hax
          dsimp only [barTg']
          rw [hx0]
          simp [hsx, Std.HashSet.contains_insert]
        · have hprev := hBar a c x hac (by omega) har hax hcb
          dsimp only [barTg']
          cases x0 <;> try exact hprev
          dsimp only
          split
          · exact hs_insert_mono hprev
          · exact hprev
      intro a b hbj ha hbo
      by_cases heq : b = j
      · subst heq
        obtain ⟨c, x, y, hac, hcb, hax, hby, hxy, hbarc⟩ := hbo
        rw [hget] at hby; cases hby
        have hbt : barTg.contains g0 = true := by
          have := hBar a c x hac hcb ha hax hbarc
          simpa [g0, x0, hxy] using this
        cases hr : inR R b
        · exact absurd ⟨hbt, hr⟩ hbad
        · rfl
      · exact checkBarGo_sound (j + 1) seenTg' barTg' h hSeen' hBar' a b (by omega) ha hbo
  · rename_i hge
    intro a b hbj _ hbo
    obtain ⟨_, _, y, _, _, _, hby, _, _⟩ := hbo
    have hlt : b < u.size := (Array.getElem?_eq_some_iff.mp hby).1
    omega
termination_by u.size - j

theorem checkBarB_sound {u : Array SyncItem} {R : Array Bool} (h : checkBarB u R = true) :
    ∀ a b, inR R a = true → BarOrd u a b → inR R b = true :=
  fun a b ha hbo =>
    checkBarGo_sound 0 {} {} h
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      a b (Nat.zero_le _) ha hbo

/-! ### 3. SIMD-group barrier/collective closure checker (`checkSgBarB`) -/

def checkSgBarGo (u : Array SyncItem) (R : Array Bool) (j : Nat)
    (seenSg barSg : Std.HashSet (Nat × Nat)) : Bool :=
  if h : j < u.size then
    let x := u[j]
    let fail := match x.simd? with
      | some p => barSg.contains p && !inR R j
      | none => false
    if fail then false
    else
      let seenSg' := match x.simd? with
        | some p => if inR R j then seenSg.insert p else seenSg
        | none => seenSg
      let barSg' := match x with
        | .sgBar g sg => if seenSg.contains (g, sg) then barSg.insert (g, sg) else barSg
        | _ => barSg
      checkSgBarGo u R (j + 1) seenSg' barSg'
  else true
termination_by u.size - j

def checkSgBarB (u : Array SyncItem) (R : Array Bool) : Bool :=
  checkSgBarGo u R 0 {} {}

private theorem checkSgBarGo_sound {u : Array SyncItem} {R : Array Bool} (j : Nat)
    (seenSg barSg : Std.HashSet (Nat × Nat))
    (h : checkSgBarGo u R j seenSg barSg = true)
    (hSeen : ∀ a p, a < j → inR R a = true → (u[a]?.bind SyncItem.simd?) = some p →
      seenSg.contains p = true)
    (hBar : ∀ a c g sg, a < c → c < j → inR R a = true →
      (u[a]?.bind SyncItem.simd?) = some (g, sg) → u[c]? = some (.sgBar g sg) →
      barSg.contains (g, sg) = true) :
    ∀ a b, b ≥ j → inR R a = true → SgBarOrd u a b → inR R b = true := by
  unfold checkSgBarGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    dsimp only at h
    let x0 := u[j]
    have hnf : (match x0.simd? with | some p => barSg.contains p && !inR R j | none => false) = false := by
      cases hf : (match x0.simd? with | some p => barSg.contains p && !inR R j | none => false)
      · rfl
      · simp [x0, hf] at h
    change (if (match x0.simd? with | some p => barSg.contains p && !inR R j | none => false) = true then false else _) = true at h
    rw [hnf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    let seenSg' := match x0.simd? with
      | some p => if inR R j then seenSg.insert p else seenSg
      | none => seenSg
    let barSg' := match x0 with
      | .sgBar g sg => if seenSg.contains (g, sg) then barSg.insert (g, sg) else barSg
      | _ => barSg
    have hSeen' : ∀ a p, a < j + 1 → inR R a = true → (u[a]?.bind SyncItem.simd?) = some p →
        seenSg'.contains p = true := by
      intro a p ha har has
      by_cases haeq : a = j
      · subst haeq
        rw [hget] at has; simp only [Option.bind_some] at has
        dsimp only [seenSg']
        rw [has]
        simp [har, Std.HashSet.contains_insert]
      · have hprev := hSeen a p (by omega) har has
        dsimp only [seenSg']
        cases x0.simd? with
        | none => exact hprev
        | some q =>
          dsimp only
          split
          · exact hs_insert_mono hprev
          · exact hprev
    have hBar' : ∀ a c g sg, a < c → c < j + 1 → inR R a = true →
        (u[a]?.bind SyncItem.simd?) = some (g, sg) → u[c]? = some (.sgBar g sg) →
        barSg'.contains (g, sg) = true := by
      intro a c g sg hac hcj har has hcsg
      by_cases hceq : c = j
      · subst hceq
        rw [hget] at hcsg
        have hx0 : x0 = .sgBar g sg := Option.some.inj hcsg
        have hsg := hSeen a (g, sg) hac har has
        dsimp only [barSg']
        rw [hx0]
        simp [hsg, Std.HashSet.contains_insert]
      · have hprev := hBar a c g sg hac (by omega) har has hcsg
        dsimp only [barSg']
        cases x0 <;> try exact hprev
        dsimp only
        split
        · exact hs_insert_mono hprev
        · exact hprev
    intro a b hbj ha hsg
    by_cases heq : b = j
    · subst heq
      obtain ⟨c, g, sg, hac, hcb, has, hbs, hcsg⟩ := hsg
      rw [hget] at hbs; simp only [Option.bind_some] at hbs
      have hbt := hBar a c g sg hac hcb ha has hcsg
      rw [hbs] at hnf
      cases hr : inR R b
      · simp [hbt, hr] at hnf
      · rfl
    · exact checkSgBarGo_sound (j + 1) seenSg' barSg' h hSeen' hBar' a b (by omega) ha hsg
  · rename_i hge
    intro a b hbj _ hsg
    obtain ⟨_, _, _, _, _, _, hbs, _⟩ := hsg
    have hlt : b < u.size := by
      cases hget : u[b]? with
      | none => rw [hget] at hbs; cases hbs
      | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
    omega
termination_by u.size - j

theorem checkSgBarB_sound {u : Array SyncItem} {R : Array Bool} (h : checkSgBarB u R = true) :
    ∀ a b, inR R a = true → SgBarOrd u a b → inR R b = true :=
  fun a b ha hsg =>
    checkSgBarGo_sound 0 {} {} h
      (fun _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      (fun _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _))
      a b (Nat.zero_le _) ha hsg

/-! ### 4. Synchronizes-with closure checker (`checkOverSwB`) -/

/-- Published atomic releases reachable from `R`. -/
structure Pub where
  dev : Std.HashSet Loc := {}
  tg : Std.HashSet (Loc × Nat) := {}

/-- Maximum byte width of an atomic access handled by byte enumeration (Metal atomics are ≤ 16B). -/
def maxAtomicBytes : Nat := 64

/-- Publish one byte `x` written in threadgroup `gw` at scope `sw`. -/
def Pub.addByte (P : Pub) (sw : SyncScope) (gw : Nat) (x : Loc) : Pub :=
  match sw with
  | .device => { dev := P.dev.insert x, tg := P.tg.insert (x, gw) }
  | .threadgroup => { P with tg := P.tg.insert (x, gw) }
  | .thread => P

/-- Publish `n` bytes starting at `base.add off`. -/
def Pub.addRange (P : Pub) (sw : SyncScope) (gw : Nat) (base : Loc) (off : Nat) : Nat → Pub
  | 0 => P
  | k + 1 => (P.addByte sw gw (base.add off)).addRange sw gw base (off + 1) k

/-- Does `P` contain a published release on byte `x` whose scope and `sr` mutually include
the writer and reader threadgroups? -/
def Pub.hit (P : Pub) (sr : SyncScope) (gr : Nat) (x : Loc) : Bool :=
  match sr with
  | .device => P.dev.contains x || P.tg.contains (x, gr)
  | .threadgroup => P.tg.contains (x, gr)
  | .thread => false

/-- Does `P.hit` fire on any of the `n` bytes starting at `base.add off`? -/
def Pub.hitRange (P : Pub) (sr : SyncScope) (gr : Nat) (base : Loc) (off : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => P.hit sr gr (base.add off) || P.hitRange sr gr base (off + 1) k

/-- Publication containment invariant: `PubHas P sw gw x` means `P` records `(sw, gw)` on `x`. -/
def PubHas (P : Pub) (sw : SyncScope) (gw : Nat) (x : Loc) : Prop :=
  match sw with
  | .device => P.dev.contains x = true ∧ P.tg.contains (x, gw) = true
  | .threadgroup => P.tg.contains (x, gw) = true
  | .thread => True

private theorem pubHas_addByte_self (P : Pub) (sw : SyncScope) (gw : Nat) (x : Loc) :
    PubHas (P.addByte sw gw x) sw gw x := by
  cases sw <;> simp [PubHas, Pub.addByte, Std.HashSet.contains_insert]

private theorem pubHas_addByte_mono {P : Pub} {sw sw' : SyncScope} {gw gw' : Nat} {x y : Loc}
    (h : PubHas P sw gw x) : PubHas (P.addByte sw' gw' y) sw gw x := by
  cases sw <;> cases sw' <;> simp [PubHas, Pub.addByte, Std.HashSet.contains_insert] at h ⊢ <;>
    simp_all

private theorem pubHas_addRange_mono {P : Pub} {sw sw' : SyncScope} {gw gw' : Nat} {x base : Loc}
    (off k : Nat) (h : PubHas P sw gw x) :
    PubHas (P.addRange sw' gw' base off k) sw gw x := by
  induction k generalizing P off with
  | zero => exact h
  | succ k ih => exact ih (off + 1) (pubHas_addByte_mono h)

private theorem pubHas_addRange_mem (P : Pub) (sw : SyncScope) (gw : Nat) (base : Loc)
    (off k d : Nat) (hd : d < k) :
    PubHas (P.addRange sw gw base off k) sw gw (base.add (off + d)) := by
  induction k generalizing P off d with
  | zero => omega
  | succ k ih =>
    cases d with
    | zero =>
      simp only [Nat.add_zero, Pub.addRange]
      exact pubHas_addRange_mono (off + 1) k (pubHas_addByte_self P sw gw (base.add off))
    | succ d' =>
      simp only [Pub.addRange]
      have heq : off + (d' + 1) = (off + 1) + d' := by omega
      rw [heq]
      exact ih (P.addByte sw gw (base.add off)) (off + 1) d' (by omega)

private theorem pubHit_of_pubHas {P : Pub} {sw sr : SyncScope} {gw tw gr tr : Nat} {x : Loc}
    (hp : PubHas P sw gw x)
    (hsw : sw.includes gw tw gr tr = true) (hsr : sr.includes gw tw gr tr = true) :
    P.hit sr gr x = true := by
  cases sr <;> cases sw <;>
    simp only [SyncScope.includes, beq_iff_eq] at hsw hsr <;>
    simp only [PubHas] at hp <;>
    simp only [Pub.hit, Bool.or_eq_true] <;>
    simp_all

private theorem pubHitRange_of_hit {P : Pub} {sr : SyncScope} {gr : Nat} {base : Loc}
    (off k d : Nat) (hd : d < k) (h : P.hit sr gr (base.add (off + d)) = true) :
    P.hitRange sr gr base off k = true := by
  induction k generalizing off d with
  | zero => omega
  | succ k ih =>
    cases d with
    | zero =>
      simp only [Nat.add_zero] at h
      simp [Pub.hitRange, h]
    | succ d' =>
      simp only [Pub.hitRange, Bool.or_eq_true]
      right
      have heq : off + (d' + 1) = (off + 1) + d' := by omega
      rw [heq] at h
      exact ih (off + 1) d' (by omega) h

private theorem acc_covers_add {a : Acc} {x : Loc} (h : a.covers x = true) :
    ∃ d, d < a.size ∧ a.loc.add d = x := by
  unfold Acc.covers at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsp, hal⟩, hle⟩, hlt⟩ := h
  refine ⟨x.off - a.loc.off, by omega, ?_⟩
  cases a_loc : a.loc with
  | mk sp1 al1 off1 =>
    cases x with
    | mk sp2 al2 off2 =>
      simp only [a_loc] at hsp hal hle hlt
      simp only [Loc.add, Loc.mk.injEq]
      exact ⟨hsp, hal, by omega⟩

/-- Fence-tracking sets (reused symmetrically for forward release collection and backward
acquire checking). -/
structure FTrack where
  th : Std.HashSet (Nat × Nat × SyncScope) := {}
  tgSeen : Std.HashSet (Nat × SyncScope) := {}
  tgBar : Std.HashSet (Nat × SyncScope) := {}
  sgSeen : Std.HashSet (Nat × Nat × SyncScope) := {}
  sgBar : Std.HashSet (Nat × Nat × SyncScope) := {}

def FTrack.addFence (ft : FTrack) (g j : Nat) (sc : SyncScope) : FTrack :=
  { ft with
    th := ft.th.insert (g, j, sc)
    tgSeen := ft.tgSeen.insert (g, sc)
    sgSeen := ft.sgSeen.insert (g, j / SIMD, sc) }

def FTrack.onBar (ft : FTrack) (g : Nat) : FTrack :=
  let b := hsInsertIf ft.tgBar (ft.tgSeen.contains (g, .thread)) (g, .thread)
  let b := hsInsertIf b (ft.tgSeen.contains (g, .threadgroup)) (g, .threadgroup)
  let b := hsInsertIf b (ft.tgSeen.contains (g, .device)) (g, .device)
  { ft with tgBar := b }

def FTrack.onSgBar (ft : FTrack) (g sg : Nat) : FTrack :=
  let b := hsInsertIf ft.sgBar (ft.sgSeen.contains (g, sg, .thread)) (g, sg, .thread)
  let b := hsInsertIf b (ft.sgSeen.contains (g, sg, .threadgroup)) (g, sg, .threadgroup)
  let b := hsInsertIf b (ft.sgSeen.contains (g, sg, .device)) (g, sg, .device)
  { ft with sgBar := b }

def FTrack.has (ft : FTrack) (g j : Nat) (sc : SyncScope) : Bool :=
  ft.th.contains (g, j, sc) || ft.tgBar.contains (g, sc) || ft.sgBar.contains (g, j / SIMD, sc)

private theorem ft_onBar_mono {ft : FTrack} {g g' : Nat} {sc : SyncScope}
    (h : ft.tgBar.contains (g', sc) = true) : (ft.onBar g).tgBar.contains (g', sc) = true :=
  hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_mono h))

private theorem ft_onBar_hit {ft : FTrack} {g : Nat} {sc : SyncScope}
    (h : ft.tgSeen.contains (g, sc) = true) : (ft.onBar g).tgBar.contains (g, sc) = true := by
  cases sc
  · exact hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_self h))
  · exact hsInsertIf_mono (hsInsertIf_self h)
  · exact hsInsertIf_self h

private theorem ft_onSgBar_mono {ft : FTrack} {g sg g' sg' : Nat} {sc : SyncScope}
    (h : ft.sgBar.contains (g', sg', sc) = true) :
    (ft.onSgBar g sg).sgBar.contains (g', sg', sc) = true :=
  hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_mono h))

private theorem ft_onSgBar_hit {ft : FTrack} {g sg : Nat} {sc : SyncScope}
    (h : ft.sgSeen.contains (g, sg, sc) = true) :
    (ft.onSgBar g sg).sgBar.contains (g, sg, sc) = true := by
  cases sc
  · exact hsInsertIf_mono (hsInsertIf_mono (hsInsertIf_self h))
  · exact hsInsertIf_mono (hsInsertIf_self h)
  · exact hsInsertIf_self h

/-- Forward pass: collect all atomic writes released by some `p ∈ R` into `Pub`
(`none` if an atomic exceeds `maxAtomicBytes`). -/
def collectPubGo (u : Array SyncItem) (R : Array Bool) (j : Nat) (ft : FTrack) (P : Pub) :
    Option Pub :=
  if h : j < u.size then
    match u[j] with
    | .fence g th o sc =>
      let ft' := if inR R j && isRel o then ft.addFence g th sc else ft
      collectPubGo u R (j + 1) ft' P
    | .bar g => collectPubGo u R (j + 1) (ft.onBar g) P
    | .sgBar g sg => collectPubGo u R (j + 1) (ft.onSgBar g sg) P
    | .acc a o s0 =>
      if a.atomic && a.write then
        let has (sc : SyncScope) : Bool :=
          (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let any := has .threadgroup || has .device
        if any && a.size > maxAtomicBytes then none
        else
          let P := if has .threadgroup then P.addRange .threadgroup a.tg a.loc 0 a.size else P
          let P := if has .device then P.addRange .device a.tg a.loc 0 a.size else P
          collectPubGo u R (j + 1) ft P
      else collectPubGo u R (j + 1) ft P
  else some P
termination_by u.size - j

/-- Backward pass: verify no atomic read `r` acquired by some `q ∉ R` hits `P`. -/
def checkAcqGo (u : Array SyncItem) (R : Array Bool) (P : Pub) (ft : FTrack) : Nat → Bool
  | 0 => true
  | j + 1 =>
    if h : j < u.size then
      match u[j] with
      | .fence g th o sc =>
        let ft' := if !inR R j && isAcq o then ft.addFence g th sc else ft
        checkAcqGo u R P ft' j
      | .bar g => checkAcqGo u R P (ft.onBar g) j
      | .sgBar g sg => checkAcqGo u R P (ft.onSgBar g sg) j
      | .acc b o s0 =>
        if b.atomic then
          let has (sr : SyncScope) : Bool :=
            (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
          let hit (sr : SyncScope) : Bool :=
            has sr && (b.size > maxAtomicBytes || P.hitRange sr b.tg b.loc 0 b.size)
          if hit .threadgroup || hit .device then false
          else checkAcqGo u R P ft j
        else checkAcqGo u R P ft j
    else checkAcqGo u R P ft j

def checkOverSwB (u : Array SyncItem) (R : Array Bool) : Bool :=
  match collectPubGo u R 0 {} {} with
  | none => false
  | some P => checkAcqGo u R P {} u.size

/-- Invariant of `collectPubGo` at index `j`: `ft` captures every release fence in `R` before `j`
(and barriers/sgBars after them before `j`), and `P` captures every released atomic write before `j`. -/
private structure FwdInv (u : Array SyncItem) (R : Array Bool) (j : Nat) (ft : FTrack) (P : Pub) : Prop where
  th : ∀ p g th o sc, p < j → inR R p = true → u[p]? = some (.fence g th o sc) → isRel o = true →
    ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
    ft.sgSeen.contains (g, th / SIMD, sc) = true
  bar : ∀ p c g th o sc, p < c → c < j → inR R p = true → u[p]? = some (.fence g th o sc) →
    isRel o = true → u[c]? = some (.bar g) → ft.tgBar.contains (g, sc) = true
  sg : ∀ p c g th o sc, p < c → c < j → inR R p = true → u[p]? = some (.fence g th o sc) →
    isRel o = true → u[c]? = some (.sgBar g (th / SIMD)) → ft.sgBar.contains (g, th / SIMD, sc) = true
  pub : ∀ p w x sw gw tw, w < j → inR R p = true → Writes u w x → Release u p w sw →
    (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas P sw gw x

private theorem fwdInv_addFence_step {u : Array SyncItem} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {g0 th0 : Nat} {o0 : IR.Ordering} {sc0 : SyncScope}
    (hj : u[j]? = some (.fence g0 th0 o0 sc0)) (hI : FwdInv u R j ft P) :
    FwdInv u R (j + 1) (if inR R j && isRel o0 then ft.addFence g0 th0 sc0 else ft) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g th o sc hp hRp hup hrel
    by_cases heq : p = j
    · subst heq
      rw [hj] at hup; cases hup
      rw [ite_eq_left (by simp [hRp, hrel])]
      exact ⟨hs_insert_self _ _, hs_insert_self _ _, hs_insert_self _ _⟩
    · have h0 := hI.th p g th o sc (by omega) hRp hup hrel
      split
      · exact ⟨hs_insert_mono h0.1, hs_insert_mono h0.2.1, hs_insert_mono h0.2.2⟩
      · exact h0
  · intro p c g th o sc hpc hcj hRp hup hrel hcb
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · have h0 := hI.bar p c g th o sc hpc (by omega) hRp hup hrel hcb
      split <;> exact h0
  · intro p c g th o sc hpc hcj hRp hup hrel hcsg
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · have h0 := hI.sg p c g th o sc hpc (by omega) hRp hup hrel hcsg
      split <;> exact h0
  · intro p w x sw gw tw hw hRp hwr hrel hwt
    by_cases hweq : w = j
    · subst hweq; obtain ⟨_, _, _, hwu, _⟩ := hwr; rw [hj] at hwu; cases hwu
    · exact hI.pub p w x sw gw tw (by omega) hRp hwr hrel hwt

private theorem fwdInv_bar_step {u : Array SyncItem} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {g0 : Nat}
    (hj : u[j]? = some (.bar g0)) (hI : FwdInv u R j ft P) :
    FwdInv u R (j + 1) (ft.onBar g0) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g th o sc hp hRp hup hrel
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · exact hI.th p g th o sc (by omega) hRp hup hrel
  · intro p c g th o sc hpc hcj hRp hup hrel hcb
    by_cases hceq : c = j
    · subst hceq
      rw [hj] at hcb; cases hcb
      exact ft_onBar_hit (hI.th p g0 th o sc hpc hRp hup hrel).2.1
    · exact ft_onBar_mono (hI.bar p c g th o sc hpc (by omega) hRp hup hrel hcb)
  · intro p c g th o sc hpc hcj hRp hup hrel hcsg
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcsg; cases hcsg
    · exact hI.sg p c g th o sc hpc (by omega) hRp hup hrel hcsg
  · intro p w x sw gw tw hw hRp hwr hrel hwt
    by_cases hweq : w = j
    · subst hweq; obtain ⟨_, _, _, hwu, _⟩ := hwr; rw [hj] at hwu; cases hwu
    · exact hI.pub p w x sw gw tw (by omega) hRp hwr hrel hwt

private theorem fwdInv_sgBar_step {u : Array SyncItem} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {g0 sg0 : Nat}
    (hj : u[j]? = some (.sgBar g0 sg0)) (hI : FwdInv u R j ft P) :
    FwdInv u R (j + 1) (ft.onSgBar g0 sg0) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p g th o sc hp hRp hup hrel
    by_cases heq : p = j
    · subst heq; rw [hj] at hup; cases hup
    · exact hI.th p g th o sc (by omega) hRp hup hrel
  · intro p c g th o sc hpc hcj hRp hup hrel hcb
    by_cases hceq : c = j
    · subst hceq; rw [hj] at hcb; cases hcb
    · exact hI.bar p c g th o sc hpc (by omega) hRp hup hrel hcb
  · intro p c g th o sc hpc hcj hRp hup hrel hcsg
    by_cases hceq : c = j
    · subst hceq
      rw [hj] at hcsg; cases hcsg
      exact ft_onSgBar_hit (hI.th p g0 th o sc hpc hRp hup hrel).2.2
    · exact ft_onSgBar_mono (hI.sg p c g th o sc hpc (by omega) hRp hup hrel hcsg)
  · intro p w x sw gw tw hw hRp hwr hrel hwt
    by_cases hweq : w = j
    · subst hweq; obtain ⟨_, _, _, hwu, _⟩ := hwr; rw [hj] at hwu; cases hwu
    · exact hI.pub p w x sw gw tw (by omega) hRp hwr hrel hwt

private theorem fwdInv_ft_has {u : Array SyncItem} {R : Array Bool} {j : Nat}
    {ft : FTrack} {P : Pub} {a : Acc} {o : IR.Ordering} {s0 : SyncScope}
    (hj : u[j]? = some (.acc a o s0)) (hI : FwdInv u R j ft P)
    {p : Nat} {sw : SyncScope} (hRp : inR R p = true)
    (hint : IntraOrd u p j) (g th : Nat) (o' : IR.Ordering)
    (hfp : u[p]? = some (.fence g th o' sw)) (hro : isRel o' = true) :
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
    exact Or.inl (Or.inl (hI.th p g th o' sw hpj hRp hfp hro).1)
  · obtain ⟨c, x, y, hpc, hcj, hpx, hjy, hxy, hcb⟩ := hbo
    rw [hfp] at hpx; cases hpx
    rw [hj] at hjy; cases hjy
    simp only [SyncItem.tg] at hxy hcb
    rw [← hxy]
    exact Or.inl (Or.inr (hI.bar p c g th o' sw hpc hcj hRp hfp hro hcb))
  · obtain ⟨c, g', sg', hpc, hcj, hps, hjs, hcsg⟩ := hsg
    rw [hfp] at hps; rw [hj] at hjs
    simp only [Option.bind_some, SyncItem.simd?, Option.some.injEq, Prod.mk.injEq] at hps hjs
    obtain ⟨rfl, rfl⟩ := hps
    obtain ⟨hg, hsg'⟩ := hjs
    rw [hg, hsg']
    exact Or.inr (hI.sg p c g th o' sw hpc hcj hRp hfp hro hcsg)

private theorem collectPubGo_sound {u : Array SyncItem} {R : Array Bool} (j : Nat)
    (ft : FTrack) (P Pout : Pub)
    (h : collectPubGo u R j ft P = some Pout)
    (hI : FwdInv u R j ft P) :
    ∀ p w x sw gw tw, inR R p = true → Writes u w x → Release u p w sw →
      (u[w]?.bind SyncItem.thread?) = some (gw, tw) → PubHas Pout sw gw x := by
  unfold collectPubGo at h
  split at h
  · rename_i hj
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    cases hu : u[j] with
    | fence g th o sc =>
      rw [hu] at h hget
      exact collectPubGo_sound (j + 1) _ _ Pout h (fwdInv_addFence_step hget hI)
    | bar g =>
      rw [hu] at h hget
      exact collectPubGo_sound (j + 1) _ _ Pout h (fwdInv_bar_step hget hI)
    | sgBar g sg =>
      rw [hu] at h hget
      exact collectPubGo_sound (j + 1) _ _ Pout h (fwdInv_sgBar_step hget hI)
    | acc a o s0 =>
      rw [hu] at h hget
      dsimp only at h
      by_cases haw : a.atomic && a.write
      · simp only [haw, ↓reduceIte] at h
        let has (sc : SyncScope) : Bool :=
          (inR R j && isRel o && s0 == sc) || ft.has a.tg a.th sc
        let any := has .threadgroup || has .device
        by_cases hbig : any && a.size > maxAtomicBytes
        · simp [has, any, hbig] at h
        · change (if (any && decide (a.size > maxAtomicBytes)) = true then none else _) = some Pout at h
          rw [show (any && decide (a.size > maxAtomicBytes)) = false by simpa using hbig] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          let P1 := if has .threadgroup then P.addRange .threadgroup a.tg a.loc 0 a.size else P
          let P2 := if has .device then P1.addRange .device a.tg a.loc 0 a.size else P1
          have hmono1 : ∀ sw gw x, PubHas P sw gw x → PubHas P1 sw gw x := by
            intro sw gw x hp; dsimp only [P1]; split
            · exact pubHas_addRange_mono 0 a.size hp
            · exact hp
          have hmono2 : ∀ sw gw x, PubHas P1 sw gw x → PubHas P2 sw gw x := by
            intro sw gw x hp; dsimp only [P2]; split
            · exact pubHas_addRange_mono 0 a.size hp
            · exact hp
          have hI' : FwdInv u R (j + 1) ft P2 := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p g th o' sc hp hRp hup hrel
              by_cases heq : p = j
              · subst heq; rw [hget] at hup; cases hup
              · exact hI.th p g th o' sc (by omega) hRp hup hrel
            · intro p c g th o' sc hpc hcj hRp hup hrel hcb
              by_cases hceq : c = j
              · subst hceq; rw [hget] at hcb; cases hcb
              · exact hI.bar p c g th o' sc hpc (by omega) hRp hup hrel hcb
            · intro p c g th o' sc hpc hcj hRp hup hrel hcsg
              by_cases hceq : c = j
              · subst hceq; rw [hget] at hcsg; cases hcsg
              · exact hI.sg p c g th o' sc hpc (by omega) hRp hup hrel hcsg
            · intro p w x sw gw tw hw hRp hwr hrel hwt
              by_cases hweq : w = j
              · subst hweq
                obtain ⟨a', o', s0', hwu, _, hcov⟩ := hwr
                rw [hget] at hwu; cases hwu
                rw [hget] at hwt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq,
                  Prod.mk.injEq] at hwt
                obtain ⟨rfl, rfl⟩ := hwt
                have hhas : has sw = true := by
                  obtain ⟨a2, o2, s2, hwu2, _, hcase⟩ := hrel
                  rw [hget] at hwu2; cases hwu2
                  dsimp only [has]
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
                  rcases hcase with ⟨rfl, hro, rfl⟩ | ⟨hint, g', th', o', hfp, hro⟩
                  · exact Or.inl ⟨⟨hRp, hro⟩, rfl⟩
                  · exact Or.inr (fwdInv_ft_has hget hI hRp hint g' th' o' hfp hro)
                obtain ⟨d, hd, hdx⟩ := acc_covers_add hcov
                rw [← hdx]
                have hmem : ∀ (Q : Pub), PubHas (Q.addRange sw a.tg a.loc 0 a.size) sw a.tg (a.loc.add d) := by
                  intro Q
                  simpa using pubHas_addRange_mem Q sw a.tg a.loc 0 a.size d hd
                cases sw with
                | thread => trivial
                | threadgroup =>
                  apply hmono2
                  dsimp only [P1]; rw [ite_eq_left hhas]; exact hmem P
                | device =>
                  dsimp only [P2]; rw [ite_eq_left hhas]; exact hmem P1
              · exact hmono2 _ _ _ (hmono1 _ _ _
                  (hI.pub p w x sw gw tw (by omega) hRp hwr hrel hwt))
          exact collectPubGo_sound (j + 1) ft P2 Pout h hI'
      · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        have hI' : FwdInv u R (j + 1) ft P := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p g th o' sc hp hRp hup hrel
            by_cases heq : p = j
            · subst heq; rw [hget] at hup; cases hup
            · exact hI.th p g th o' sc (by omega) hRp hup hrel
          · intro p c g th o' sc hpc hcj hRp hup hrel hcb
            by_cases hceq : c = j
            · subst hceq; rw [hget] at hcb; cases hcb
            · exact hI.bar p c g th o' sc hpc (by omega) hRp hup hrel hcb
          · intro p c g th o' sc hpc hcj hRp hup hrel hcsg
            by_cases hceq : c = j
            · subst hceq; rw [hget] at hcsg; cases hcsg
            · exact hI.sg p c g th o' sc hpc (by omega) hRp hup hrel hcsg
          · intro p w x sw gw tw hw hRp hwr hrel hwt
            by_cases hweq : w = j
            · subst hweq
              obtain ⟨a', o', s0', hwu, hwrite, _⟩ := hwr
              obtain ⟨a2, o2, s2, hwu2, hat, _⟩ := hrel
              rw [hget] at hwu hwu2; cases hwu; cases hwu2
              simp [hat, hwrite] at haw
            · exact hI.pub p w x sw gw tw (by omega) hRp hwr hrel hwt
        exact collectPubGo_sound (j + 1) ft P Pout h hI'
  · rename_i hge
    cases h
    intro p w x sw gw tw hRp hwr hrel hwt
    have hw : w < u.size := by
      obtain ⟨_, _, _, hwu, _⟩ := hwr
      exact (Array.getElem?_eq_some_iff.mp hwu).1
    exact hI.pub p w x sw gw tw (by omega) hRp hwr hrel hwt
termination_by u.size - j

/-- Dual backward invariant of `checkAcqGo` at index `j`: `ft` captures every acquire fence `q ∉ R`
with `q ≥ j` (and barriers/sgBars before them with `c ≥ j`). -/
private structure BwdInv (u : Array SyncItem) (R : Array Bool) (j : Nat) (ft : FTrack) : Prop where
  th : ∀ q g th o sc, j ≤ q → inR R q = false → u[q]? = some (.fence g th o sc) → isAcq o = true →
    ft.th.contains (g, th, sc) = true ∧ ft.tgSeen.contains (g, sc) = true ∧
    ft.sgSeen.contains (g, th / SIMD, sc) = true
  bar : ∀ c q g th o sc, j ≤ c → c < q → inR R q = false → u[q]? = some (.fence g th o sc) →
    isAcq o = true → u[c]? = some (.bar g) → ft.tgBar.contains (g, sc) = true
  sg : ∀ c q g th o sc, j ≤ c → c < q → inR R q = false → u[q]? = some (.fence g th o sc) →
    isAcq o = true → u[c]? = some (.sgBar g (th / SIMD)) → ft.sgBar.contains (g, th / SIMD, sc) = true

private theorem bwdInv_ft_has {u : Array SyncItem} {R : Array Bool} {j : Nat}
    {ft : FTrack} {b : Acc} {o : IR.Ordering} {s0 : SyncScope}
    (hj : u[j]? = some (.acc b o s0)) (hI : BwdInv u R (j + 1) ft)
    {q : Nat} {sr : SyncScope} (hRq : inR R q = false)
    (hint : IntraOrd u j q) (g th : Nat) (o' : IR.Ordering)
    (hfq : u[q]? = some (.fence g th o' sr)) (hao : isAcq o' = true) :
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
    exact Or.inl (Or.inl (hI.th q g th o' sr (by omega) hRq hfq hao).1)
  · obtain ⟨c, x, y, hjc, hcq, hjx, hqy, hxy, hcb⟩ := hbo
    rw [hj] at hjx; cases hjx
    rw [hfq] at hqy; cases hqy
    simp only [SyncItem.tg] at hxy hcb
    rw [hxy] at hcb ⊢
    exact Or.inl (Or.inr (hI.bar c q g th o' sr (by omega) hcq hRq hfq hao hcb))
  · obtain ⟨c, g', sg', hjc, hcq, hjs, hqs, hcsg⟩ := hsg
    rw [hj] at hjs; rw [hfq] at hqs
    simp only [Option.bind_some, SyncItem.simd?, Option.some.injEq, Prod.mk.injEq] at hjs hqs
    obtain ⟨rfl, rfl⟩ := hqs
    obtain ⟨hg, hsg'⟩ := hjs
    rw [hg, hsg']
    exact Or.inr (hI.sg c q g th o' sr (by omega) hcq hRq hfq hao hcsg)

private theorem checkAcqGo_sound {u : Array SyncItem} {R : Array Bool} {P : Pub}
    (ft : FTrack) (n : Nat) (hn : n ≤ u.size)
    (h : checkAcqGo u R P ft n = true)
    (hI : BwdInv u R n ft) :
    ∀ r q x sr gr tr, r < n → inR R q = false → Reads u r x → Acquire u r q sr →
      (u[r]?.bind SyncItem.thread?) = some (gr, tr) → P.hit sr gr x = false := by
  induction n generalizing ft with
  | zero => intro r _ _ _ _ _ hr; omega
  | succ j ih =>
    have hj : j < u.size := by omega
    have hget : u[j]? = some u[j] := Array.getElem?_eq_getElem hj
    unfold checkAcqGo at h
    rw [dite_eq_left hj] at h
    cases hu : u[j] with
    | fence g0 th0 o0 sc0 =>
      rw [hu] at h hget
      have hI' : BwdInv u R j (if !inR R j && isAcq o0 then ft.addFence g0 th0 sc0 else ft) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o sc hq hRq huq hacq
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
            rw [ite_eq_left (by simp [hRq, hacq])]
            exact ⟨hs_insert_self _ _, hs_insert_self _ _, hs_insert_self _ _⟩
          · have h0 := hI.th q g th o sc (by omega) hRq huq hacq
            split
            · exact ⟨hs_insert_mono h0.1, hs_insert_mono h0.2.1, hs_insert_mono h0.2.2⟩
            · exact h0
        · intro c q g th o sc hcj hcq hRq huq hacq hcb
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
          · have h0 := hI.bar c q g th o sc (by omega) hcq hRq huq hacq hcb
            split <;> exact h0
        · intro c q g th o sc hcj hcq hRq huq hacq hcsg
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
          · have h0 := hI.sg c q g th o sc (by omega) hcq hRq huq hacq hcsg
            split <;> exact h0
      intro r q x sr gr tr hr hRq hrd hacq hrt
      by_cases hreq : r = j
      · subst hreq; obtain ⟨_, _, _, hru, _⟩ := hrd; rw [hget] at hru; cases hru
      · exact ih _ (by omega) h hI' r q x sr gr tr (by omega) hRq hrd hacq hrt
    | bar g0 =>
      rw [hu] at h hget
      have hI' : BwdInv u R j (ft.onBar g0) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o sc hq hRq huq hacq
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
          · exact hI.th q g th o sc (by omega) hRq huq hacq
        · intro c q g th o sc hcj hcq hRq huq hacq hcb
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
            exact ft_onBar_hit (hI.th q g0 th o sc (by omega) hRq huq hacq).2.1
          · exact ft_onBar_mono (hI.bar c q g th o sc (by omega) hcq hRq huq hacq hcb)
        · intro c q g th o sc hcj hcq hRq huq hacq hcsg
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
          · exact hI.sg c q g th o sc (by omega) hcq hRq huq hacq hcsg
      intro r q x sr gr tr hr hRq hrd hacq hrt
      by_cases hreq : r = j
      · subst hreq; obtain ⟨_, _, _, hru, _⟩ := hrd; rw [hget] at hru; cases hru
      · exact ih _ (by omega) h hI' r q x sr gr tr (by omega) hRq hrd hacq hrt
    | sgBar g0 sg0 =>
      rw [hu] at h hget
      have hI' : BwdInv u R j (ft.onSgBar g0 sg0) := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o sc hq hRq huq hacq
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
          · exact hI.th q g th o sc (by omega) hRq huq hacq
        · intro c q g th o sc hcj hcq hRq huq hacq hcb
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
          · exact hI.bar c q g th o sc (by omega) hcq hRq huq hacq hcb
        · intro c q g th o sc hcj hcq hRq huq hacq hcsg
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
            exact ft_onSgBar_hit (hI.th q g0 th o sc (by omega) hRq huq hacq).2.2
          · exact ft_onSgBar_mono (hI.sg c q g th o sc (by omega) hcq hRq huq hacq hcsg)
      intro r q x sr gr tr hr hRq hrd hacq hrt
      by_cases hreq : r = j
      · subst hreq; obtain ⟨_, _, _, hru, _⟩ := hrd; rw [hget] at hru; cases hru
      · exact ih _ (by omega) h hI' r q x sr gr tr (by omega) hRq hrd hacq hrt
    | acc b o s0 =>
      rw [hu] at h hget
      dsimp only at h
      have hI' : BwdInv u R j ft := by
        refine ⟨?_, ?_, ?_⟩
        · intro q g th o' sc hq hRq huq hacq
          by_cases heq : q = j
          · subst heq; rw [hget] at huq; cases huq
          · exact hI.th q g th o' sc (by omega) hRq huq hacq
        · intro c q g th o' sc hcj hcq hRq huq hacq hcb
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcb; cases hcb
          · exact hI.bar c q g th o' sc (by omega) hcq hRq huq hacq hcb
        · intro c q g th o' sc hcj hcq hRq huq hacq hcsg
          by_cases hceq : c = j
          · subst hceq; rw [hget] at hcsg; cases hcsg
          · exact hI.sg c q g th o' sc (by omega) hcq hRq huq hacq hcsg
      by_cases hat : b.atomic
      · simp only [hat, ↓reduceIte] at h
        let has (sr : SyncScope) : Bool :=
          (!inR R j && isAcq o && s0 == sr) || ft.has b.tg b.th sr
        let hit (sr : SyncScope) : Bool :=
          has sr && (b.size > maxAtomicBytes || P.hitRange sr b.tg b.loc 0 b.size)
        have hnh : (hit .threadgroup || hit .device) = false := by
          cases hc : (hit .threadgroup || hit .device)
          · rfl
          · simp [has, hit, hc] at h
        change (if (hit .threadgroup || hit .device) = true then false else _) = true at h
        rw [hnh] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        intro r q x sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq
          obtain ⟨b', o', s0', hru, _, hcov⟩ := hrd
          rw [hget] at hru; cases hru
          rw [hget] at hrt; simp only [Option.bind_some, SyncItem.thread?, Option.some.injEq,
            Prod.mk.injEq] at hrt
          obtain ⟨rfl, rfl⟩ := hrt
          have hhas : has sr = true := by
            obtain ⟨b2, o2, s2, hru2, _, hcase⟩ := hacq
            rw [hget] at hru2; cases hru2
            dsimp only [has]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            rcases hcase with ⟨rfl, hao, rfl⟩ | ⟨hint, g', th', o', hfq, hao⟩
            · exact Or.inl ⟨⟨by simp [hRq], hao⟩, rfl⟩
            · exact Or.inr (bwdInv_ft_has hget hI hRq hint g' th' o' hfq hao)
          obtain ⟨d, hd, hdx⟩ := acc_covers_add hcov
          cases hph : P.hit sr b.tg x
          · rfl
          · have hpr : P.hitRange sr b.tg b.loc 0 b.size = true := by
              apply pubHitRange_of_hit 0 b.size d hd
              simpa [hdx] using hph
            have hhs : hit sr = true := by simp [hit, hhas, hpr]
            cases sr with
            | thread => simp [Pub.hit] at hph
            | threadgroup => simp [hhs] at hnh
            | device => simp [hhs] at hnh
        · exact ih ft (by omega) h hI' r q x sr gr tr (by omega) hRq hrd hacq hrt
      · simp only [hat, Bool.false_eq_true, ↓reduceIte] at h
        intro r q x sr gr tr hr hRq hrd hacq hrt
        by_cases hreq : r = j
        · subst hreq
          obtain ⟨b2, o2, s2, hru2, hat2, _⟩ := hacq
          rw [hget] at hru2; cases hru2
          exact absurd hat2 hat
        · exact ih ft (by omega) h hI' r q x sr gr tr (by omega) hRq hrd hacq hrt

theorem checkOverSwB_sound {u : Array SyncItem} {R : Array Bool} (h : checkOverSwB u R = true) :
    ∀ p q, inR R p = true → OverSw u p q → inR R q = true := by
  unfold checkOverSwB at h
  cases hc : collectPubGo u R 0 {} {} with
  | none => rw [hc] at h; cases h
  | some P =>
    rw [hc] at h
    have hPub := collectPubGo_sound 0 {} {} P hc ⟨
      fun _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
    have hBwd : BwdInv u R u.size {} := by
      refine ⟨?_, ?_, ?_⟩
      · intro q _ _ _ _ hq _ huq _
        have := (Array.getElem?_eq_some_iff.mp huq).1; omega
      · intro c q _ _ _ _ hcj hcq _ huq _ _
        have := (Array.getElem?_eq_some_iff.mp huq).1; omega
      · intro c q _ _ _ _ hcj hcq _ huq _ _
        have := (Array.getElem?_eq_some_iff.mp huq).1; omega
    have hAcq := checkAcqGo_sound {} u.size (Nat.le_refl _) h hBwd
    intro p q hRp hsw
    cases hRq : inR R q
    · obtain ⟨w, r, x, sw, sr, gw, tw, gr, tr, hwr, hrd, hrel, hacq, hwt, hrt, hisw, hisr⟩ := hsw
      have hp := hPub p w x sw gw tw hRp hwr hrel hwt
      have hhit := pubHit_of_pubHas hp hisw hisr
      have hrlt : r < u.size := by
        obtain ⟨_, _, _, hru, _⟩ := hrd
        exact (Array.getElem?_eq_some_iff.mp hru).1
      have hno := hAcq r q x sr gr tr hrlt hRq hrd hacq hrt
      rw [hhit] at hno; cases hno
    · rfl

/-! ### Combined cut checker -/

/-- Certified check that `R` separates `i` from `k` in `OverHb u`:
`i ∈ R`, `k ∉ R`, and `R` is closed under `Po`, `BarOrd`, `SgBarOrd`, and `OverSw`. -/
def checkCutB (u : Array SyncItem) (R : Array Bool) (i k : Nat) : Bool :=
  inR R i && !inR R k && checkPoB u R && checkBarB u R && checkSgBarB u R && checkOverSwB u R

/-- **Certified cut soundness**: if `checkCutB u R i k = true`, then `¬ OverHb u i k`. -/
theorem checkCutB_sound {u : Array SyncItem} {R : Array Bool} {i k : Nat}
    (h : checkCutB u R i k = true) : ¬ OverHb u i k := by
  unfold checkCutB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hi, hk⟩, hpo⟩, hbar⟩, hsg⟩, hsw⟩ := h
  exact not_overHb_of_closed hi hk
    (checkPoB_sound hpo) (checkBarB_sound hbar) (checkSgBarB_sound hsg) (checkOverSwB_sound hsw)

/-! ## Untrusted reachability search (`reachOverHb`) -/

/-- One forward propagation pass of `OverHb u` on `R`:
1. Propagate `Po`, `BarOrd`, `SgBarOrd` and collect published releases `P`.
2. Propagate `OverSw` from `P` to acquired atomic reads and acquire fences (`IntraOrd`). -/
private def propStep (u : Array SyncItem) (R : Array Bool) : Array Bool × Bool := Id.run do
  let n := u.size
  let mut R := R
  let mut changed := false
  let mut seenTh : Std.HashSet (Nat × Nat) := {}
  let mut seenTg : Std.HashSet Nat := {}
  let mut barTg : Std.HashSet Nat := {}
  let mut seenSg : Std.HashSet (Nat × Nat) := {}
  let mut barSg : Std.HashSet (Nat × Nat) := {}
  let mut ft : FTrack := {}
  let mut P : Pub := {}
  -- Pass 1: propagate IntraOrd and collect published releases
  for h : j in [0:n] do
    let x := u[j]
    let mut rj := inR R j
    if !rj then
      let hitPo := match x.thread? with | some p => seenTh.contains p | none => false
      let hitBar := barTg.contains x.tg
      let hitSg := match x.simd? with | some p => barSg.contains p | none => false
      if hitPo || hitBar || hitSg then
        rj := true
        R := R.setIfInBounds j true
        changed := true
    if rj then
      if let some p := x.thread? then seenTh := seenTh.insert p
      seenTg := seenTg.insert x.tg
      if let some p := x.simd? then seenSg := seenSg.insert p
    match x with
    | .bar g =>
      if seenTg.contains g then barTg := barTg.insert g
      ft := ft.onBar g
    | .sgBar g sg =>
      if seenSg.contains (g, sg) then barSg := barSg.insert (g, sg)
      ft := ft.onSgBar g sg
    | .fence g th o sc =>
      if rj && isRel o then ft := ft.addFence g th sc
    | .acc a o s0 =>
      if a.atomic && a.write && a.size ≤ maxAtomicBytes then
        for sc in [SyncScope.threadgroup, .device] do
          if (rj && isRel o && s0 == sc) || ft.has a.tg a.th sc then
            P := P.addRange sc a.tg a.loc 0 a.size
  -- Pass 2: propagate OverSw from P to acquired atomic reads and subsequent acquire fences
  let mut aft : FTrack := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g => aft := aft.onBar g
    | .sgBar g sg => aft := aft.onSgBar g sg
    | .fence g th o sc =>
      if isAcq o && !inR R j && aft.has g th sc then
        R := R.setIfInBounds j true
        changed := true
    | .acc b o s0 =>
      if b.atomic && b.size ≤ maxAtomicBytes then
        for sr in [SyncScope.threadgroup, .device] do
          if P.hitRange sr b.tg b.loc 0 b.size then
            if isAcq o && s0 == sr && !inR R j then
              R := R.setIfInBounds j true
              changed := true
            aft := aft.addFence b.tg b.th sr
  return (R, changed)

private def reachLoop (u : Array SyncItem) : Nat → Array Bool → Array Bool
  | 0, R => R
  | fuel + 1, R =>
    let (R', changed) := propStep u R
    if changed then reachLoop u fuel R' else R'

/-- Compute the forward closure of `{src}` under `OverHb u` (untrusted; verified by `checkCutB`). -/
def reachOverHb (u : Array SyncItem) (src : Nat) (maxIter : Nat := 64) : Array Bool :=
  let R0 := (Array.replicate u.size false).setIfInBounds src true
  reachLoop u maxIter R0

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
  sgSeen : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}
  sgBar : Std.HashMap (Nat × Nat × SyncScope) UInt64 := {}

private def FTrackMask.addFence (ft : FTrackMask) (g j : Nat) (sc : SyncScope) (m : UInt64) :
    FTrackMask :=
  if m == 0 then ft
  else
    { ft with
      th := hmOr ft.th (g, j, sc) m
      tgSeen := hmOr ft.tgSeen (g, sc) m
      sgSeen := hmOr ft.sgSeen (g, j / SIMD, sc) m }

private def FTrackMask.onBar (ft : FTrackMask) (g : Nat) : FTrackMask :=
  let b := hmOr ft.tgBar (g, .thread) (ft.tgSeen.getD (g, .thread) 0)
  let b := hmOr b (g, .threadgroup) (ft.tgSeen.getD (g, .threadgroup) 0)
  let b := hmOr b (g, .device) (ft.tgSeen.getD (g, .device) 0)
  { ft with tgBar := b }

private def FTrackMask.onSgBar (ft : FTrackMask) (g sg : Nat) : FTrackMask :=
  let b := hmOr ft.sgBar (g, sg, .thread) (ft.sgSeen.getD (g, sg, .thread) 0)
  let b := hmOr b (g, sg, .threadgroup) (ft.sgSeen.getD (g, sg, .threadgroup) 0)
  let b := hmOr b (g, sg, .device) (ft.sgSeen.getD (g, sg, .device) 0)
  { ft with sgBar := b }

private def FTrackMask.mask (ft : FTrackMask) (g j : Nat) (sc : SyncScope) : UInt64 :=
  ft.th.getD (g, j, sc) 0 ||| ft.tgBar.getD (g, sc) 0 ||| ft.sgBar.getD (g, j / SIMD, sc) 0

private structure PubMask where
  dev : Std.HashMap Loc UInt64 := {}
  tg : Std.HashMap (Loc × Nat) UInt64 := {}

private def PubMask.addByte (P : PubMask) (sw : SyncScope) (gw : Nat) (x : Loc) (m : UInt64) :
    PubMask :=
  if m == 0 then P
  else match sw with
    | .device => { dev := hmOr P.dev x m, tg := hmOr P.tg (x, gw) m }
    | .threadgroup => { P with tg := hmOr P.tg (x, gw) m }
    | .thread => P

private def PubMask.addRange (P : PubMask) (sw : SyncScope) (gw : Nat) (base : Loc)
    (off : Nat) (m : UInt64) : Nat → PubMask
  | 0 => P
  | k + 1 => (P.addByte sw gw (base.add off) m).addRange sw gw base (off + 1) m k

private def PubMask.hit (P : PubMask) (sr : SyncScope) (gr : Nat) (x : Loc) : UInt64 :=
  match sr with
  | .device => P.dev.getD x 0 ||| P.tg.getD (x, gr) 0
  | .threadgroup => P.tg.getD (x, gr) 0
  | .thread => 0

private def PubMask.hitRange (P : PubMask) (sr : SyncScope) (gr : Nat) (base : Loc)
    (off : Nat) : Nat → UInt64
  | 0 => 0
  | k + 1 => P.hit sr gr (base.add off) ||| P.hitRange sr gr base (off + 1) k

/-- One bit-parallel forward propagation pass of `OverHb u` across up to 64 sources:
propagates `Po`, `BarOrd`, `SgBarOrd`, and `OverSw` via 64-bit `UInt64` bitwise OR. -/
private def propStepBatch (u : Array SyncItem) (bits : Array UInt64) : Array UInt64 × Bool := Id.run do
  let n := u.size
  let mut bits := bits
  let mut changed := false
  let mut seenTh : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut seenTg : Std.HashMap Nat UInt64 := {}
  let mut barTg : Std.HashMap Nat UInt64 := {}
  let mut seenSg : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut barSg : Std.HashMap (Nat × Nat) UInt64 := {}
  let mut ft : FTrackMask := {}
  let mut P : PubMask := {}
  -- Pass 1: propagate IntraOrd and collect published releases per lane
  for h : j in [0:n] do
    let x := u[j]
    let cur := inBits bits j
    let hitPo := match x.thread? with | some p => seenTh.getD p 0 | none => 0
    let hitBar := barTg.getD x.tg 0
    let hitSg := match x.simd? with | some p => barSg.getD p 0 | none => 0
    let rj := cur ||| hitPo ||| hitBar ||| hitSg
    if rj != cur then
      bits := bits.setIfInBounds j rj
      changed := true
    if rj != 0 then
      if let some p := x.thread? then seenTh := hmOr seenTh p rj
      seenTg := hmOr seenTg x.tg rj
      if let some p := x.simd? then seenSg := hmOr seenSg p rj
    match x with
    | .bar g =>
      let sg := seenTg.getD g 0
      if sg != 0 then barTg := hmOr barTg g sg
      ft := ft.onBar g
    | .sgBar g sg =>
      let ss := seenSg.getD (g, sg) 0
      if ss != 0 then barSg := hmOr barSg (g, sg) ss
      ft := ft.onSgBar g sg
    | .fence g th o sc =>
      if isRel o && rj != 0 then ft := ft.addFence g th sc rj
    | .acc a o s0 =>
      if a.atomic && a.write && a.size ≤ maxAtomicBytes then
        for sc in [SyncScope.threadgroup, .device] do
          let rm := (if isRel o && s0 == sc then rj else 0) ||| ft.mask a.tg a.th sc
          if rm != 0 then
            P := P.addRange sc a.tg a.loc 0 rm a.size
  -- Pass 2: propagate OverSw from P to acquired atomic reads and subsequent acquire fences
  let mut aft : FTrackMask := {}
  for h : j in [0:n] do
    match u[j] with
    | .bar g => aft := aft.onBar g
    | .sgBar g sg => aft := aft.onSgBar g sg
    | .fence g th o sc =>
      if isAcq o then
        let hm := aft.mask g th sc
        if hm != 0 then
          let cur := inBits bits j
          let nxt := cur ||| hm
          if nxt != cur then
            bits := bits.setIfInBounds j nxt
            changed := true
    | .acc b o s0 =>
      if b.atomic && b.size ≤ maxAtomicBytes then
        for sr in [SyncScope.threadgroup, .device] do
          let hm := P.hitRange sr b.tg b.loc 0 b.size
          if hm != 0 then
            if isAcq o && s0 == sr then
              let cur := inBits bits j
              let nxt := cur ||| hm
              if nxt != cur then
                bits := bits.setIfInBounds j nxt
                changed := true
            aft := aft.addFence b.tg b.th sr hm
  return (bits, changed)

private def reachBatchLoop (u : Array SyncItem) : Nat → Array UInt64 → Array UInt64
  | 0, bits => bits
  | fuel + 1, bits =>
    let (bits', changed) := propStepBatch u bits
    if changed then reachBatchLoop u fuel bits' else bits'

/-- Compute forward closures of up to 64 sources in parallel under `OverHb u` using 64-bit
bitmasks (untrusted; extracted cuts are verified by `checkCutB`). Lane `l < min srcs.size 64`
tracks reachability from `srcs[l]`. -/
def reachOverHbBatch (u : Array SyncItem) (srcs : Array Nat) (maxIter : Nat := 64) : Array UInt64 :=
  let limit := min srcs.size 64
  let bits0 := Id.run do
    let mut b := Array.replicate u.size (0 : UInt64)
    for l in [0:limit] do
      if h : l < srcs.size then
        let src := srcs[l]
        b := b.setIfInBounds src (inBits b src ||| bitOf l)
    return b
  reachBatchLoop u maxIter bits0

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
  | some (.acc a _ sa), some (.acc b _ sb) =>
    decide (i < k) && a.covers x && b.covers x && (a.write || b.write) &&
      !atomicSyncExempt a b sa sb &&
      ((a.tg != b.tg && x.space == 1) || (a.tg == b.tg && a.th / SIMD != b.th / SIMD))
  | _, _ => false

/-- No plain write of byte `x` by the thread of `a` follows from `j` on, up to the next barrier
of its threadgroup (`interval`) or the end of the run (`!interval`). -/
def lastSyncB (u : Array SyncItem) (a : Acc) (x : Loc) (interval whole : Bool) (j : Nat) : Bool :=
  if h : j < u.size then
    match u[j] with
    | .bar g => if interval && g == a.tg then true else lastSyncB u a x interval whole (j + 1)
    | .acc b _ _ =>
      if b.tg == a.tg && b.th == a.th && b.write && b.covers x then false
      else lastSyncB u a x interval whole (j + 1)
    | .fence .. | .sgBar .. => lastSyncB u a x interval whole (j + 1)
  else whole
termination_by u.size - j

/-- Write-write non-benign check (identical semantics to `Race.wwOK`). -/
def wwSyncOK (u : Array SyncItem) (whole : Bool) (i k : Nat) (x : Loc) : Bool :=
  match u[i]?, u[k]? with
  | some (.acc a _ _), some (.acc b _ _) =>
    if a.write && b.write && !a.atomic && !b.atomic then
      let iv := a.tg == b.tg
      lastSyncB u a x iv whole (i + 1) && lastSyncB u b x iv whole (k + 1) &&
        (match a.byteAt x, b.byteAt x with
         | some b1, some b2 => b1 != b2
         | _, _ => false) &&
        u.all fun | .acc c _ _ => decide (c.loc.space < 4) | _ => true
    else true
  | _, _ => false

def atClaimSync (u : Array SyncItem) (c : Claim) (i : Nat) : Bool :=
  match u[i]? with
  | some (.acc a _ _) => c.at a
  | _ => false

/-- Verified check of candidate pair `p` with separation cuts `R1` (`i ⊀ k`) and `R2` (`k ⊀ i`). -/
def checkPairSyncB (u : Array SyncItem) (whole : Bool) (c : Claim) (p : Pair)
    (R1 R2 : Array Bool) : Bool :=
  racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
    (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine &&
    checkCutB u R1 p.i p.k && checkCutB u R2 p.k p.i

/-- Candidate search on `u` (untrusted; `judgeSync` verifies every candidate with `checkPairSyncB`). -/
def searchSync (u : Array SyncItem) (c : Claim) (cap : Nat := 64) : Option (Array Pair × Bool) := Id.run do
  let mut mine : Std.HashMap Loc (Array Nat) := {}
  for h : i in [0:u.size] do
    if let .acc a _ _ := u[i] then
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
    if let .acc b _ sb := u[k] then
      if b.loc.space ≥ 4 then continue
      for d in [0:min b.size 4096] do
        let x := b.loc.add d
        for i in mine.getD x #[] do
          if i == k then continue
          let some (.acc a _ sa) := u[i]? | continue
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

/-- Scan candidates `idx .. endIdx - 1` against a single batched `reachOverHbBatch` result,
verifying any apparently unordered candidate with `checkPairSyncB` (falling back safely to
single-source `reachOverHb` if a batched cut fails `checkPairSyncB`). -/
private def checkBatchChunk (u : Array SyncItem) (whole : Bool) (c : Claim) (cands : Array Pair)
    (bits : Array UInt64) (idx endIdx m : Nat) : Option (Pair × Array Bool × Array Bool) :=
  let pos := idx + m
  if h : pos < endIdx ∧ pos < cands.size then
    let p := cands[pos]
    let l1 := 2 * m
    let l2 := 2 * m + 1
    if hasBit (inBits bits p.k) l1 || hasBit (inBits bits p.i) l2 then
      checkBatchChunk u whole c cands bits idx endIdx (m + 1)
    else
      let R1 := extractBatchCut bits l1
      let R2 := extractBatchCut bits l2
      if checkPairSyncB u whole c p R1 R2 then
        some (p, R1, R2)
      else if racySyncB u p.i p.k p.x && wwSyncOK u whole p.i p.k p.x &&
          (p.mine == p.i || p.mine == p.k) && atClaimSync u c p.mine then
        let R1' := reachOverHb u p.i
        if !inR R1' p.k then
          let R2' := reachOverHb u p.k
          if !inR R2' p.i && checkPairSyncB u whole c p R1' R2' then
            some (p, R1', R2')
          else checkBatchChunk u whole c cands bits idx endIdx (m + 1)
        else checkBatchChunk u whole c cands bits idx endIdx (m + 1)
      else checkBatchChunk u whole c cands bits idx endIdx (m + 1)
  else none
termination_by endIdx - (idx + m)

private theorem checkBatchChunk_ok {u : Array SyncItem} {whole : Bool} {c : Claim}
    {cands : Array Pair} {bits : Array UInt64} {idx endIdx m : Nat} {p : Pair}
    {R1 R2 : Array Bool}
    (h : checkBatchChunk u whole c cands bits idx endIdx m = some (p, R1, R2)) :
    checkPairSyncB u whole c p R1 R2 = true := by
  unfold checkBatchChunk at h
  dsimp only at h
  split at h
  · split at h
    · exact checkBatchChunk_ok h
    · split at h
      · cases h; assumption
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
    let srcs := Id.run do
      let mut s : Array Nat := Array.mkEmpty ((endIdx - idx) * 2)
      for pos in [idx:endIdx] do
        if hp : pos < cands.size then
          let p := cands[pos]
          s := s.push p.i
          s := s.push p.k
      return s
    let bits := reachOverHbBatch u srcs
    match checkBatchChunk u whole c cands bits idx endIdx 0 with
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
    cases hc : checkBatchChunk u whole c cands
        (reachOverHbBatch u (Id.run do
          let mut s : Array Nat := Array.mkEmpty ((min cands.size (idx + 32) - idx) * 2)
          for pos in [idx:min cands.size (idx + 32)] do
            if hp : pos < cands.size then
              let p := cands[pos]
              s := s.push p.i
              s := s.push p.k
          return s))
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
`atClaimSync`, and neither access happens before the other in `OverHb u` (across all valid `rf`). -/
theorem judgeSync_confirmed {u : Array SyncItem} {whole : Bool} {c : Claim} {p : Pair}
    (h : judgeSync u whole c = .confirmed p) :
    racySyncB u p.i p.k p.x = true ∧ wwSyncOK u whole p.i p.k p.x = true ∧
      (p.mine = p.i ∨ p.mine = p.k) ∧ atClaimSync u c p.mine = true ∧
      ¬ OverHb u p.i p.k ∧ ¬ OverHb u p.k p.i := by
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

/-- **All-`rf` soundness for fences and ordered atomics.** If `judgeSync` confirms a pair `p` on
a sync-annotated trace `u`, then for **every** valid reads-from relation `rf` (`ValidRf u rf`),
`(p.i, p.k)` is a `SyncDataRace u rf` on byte `p.x`. -/
theorem judgeSync_sound {u : Array SyncItem} {whole : Bool} {c : Claim} {p : Pair}
    {rf : Nat → Nat → Loc → Prop}
    (h : judgeSync u whole c = .confirmed p)
    (hrf : ValidRf u rf) :
    SyncDataRace u rf p.i p.k p.x := by
  obtain ⟨hracy, _, _, _, hnik, hnki⟩ := judgeSync_confirmed h
  unfold racySyncB at hracy
  split at hracy
  · rename_i a o sc b o' sc' hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hracy
    obtain ⟨⟨⟨⟨⟨_, hax⟩, hbx⟩, hw⟩, hat⟩, _⟩ := hracy
    exact ⟨a, b, o, o', sc, sc', hi, hk, hax, hbx, hw, hat,
      fun hhb => hnik (syncHb_le_overHb hrf hhb),
      fun hhb => hnki (syncHb_le_overHb hrf hhb)⟩
  · simp at hracy

end AIRLean.Check.SyncRace
