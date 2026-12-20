import AIRLean.Hazard.CmdOrderFastComplete
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.HazardPairs
import AIRLean.Hazard.HazardWhy

/-!
# Cross-object `MTLHeap` aliasing hazards (`E4`)

Two distinct `MTLBuffer` objects (`uid₁ ≠ uid₂`) allocated from the same `MTLHeap`
(`heapUid ≠ 0`) can share overlapping physical memory — either via explicit placement offsets
(`MTLHeapTypePlacement`, `newBufferWithLength:options:offset:`) or via `makeAliasable` reuse on
an automatic heap (`MTLHeapTypeAutomatic`).

This module defines the physical-memory range overlap (`aliasOverlap`), proves:
* `aliasOverlap_exact_sound`: every exact overlap witness `[offA, offA + span)` / `[offB, offB + span)`
  maps each relative offset `k < span` to the **same** physical address inside both buffers;
* `aliasOverlap_disjoint_none`: disjoint physical ranges never produce an overlap (zero false
  positives for disjoint sub-allocations on a shared heap);
* `aliasRaceTier_sound`: a `DEFINITE` aliased race requires exact physical overlap (`exact = true`),
  an unordered verdict (not ordered by barriers, fences, events, host waits, or tracked-heap queue
  order), a non-`unmeasured` relation, and a witness byte backing a measured direction with
  differing values.
-/

namespace AIRLean.HeapAlias
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact AIRLean.HazardRules AIRLean.HazardPairs

/-- Physical placement metadata of one recorded `MTLBuffer` (`buffer` + `aliasable` events). -/
structure BufRange where
  uid : Nat
  heapUid : Nat
  heapType : Nat   -- 0 = automatic, 1 = placement
  addr : Nat       -- exact GPU virtual address (0 = unknown)
  heapOff : Nat    -- MTLResource.heapOffset (exact only when heapType = 1)
  len : Nat
  aliasable : Bool
  untracked : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Comparable physical base coordinates `(b1, b2)` for a pair of buffers on the same heap:
both GPU virtual addresses when both are known (`addr != 0`), else both placement heap offsets
when both have `heapType == 1`. Never compares a virtual address against a heap-relative offset. -/
def pairBases? (r1 r2 : BufRange) : Option (Nat × Nat) :=
  if r1.addr != 0 && r2.addr != 0 then some (r1.addr, r2.addr)
  else if r1.heapType == 1 && r2.heapType == 1 then some (r1.heapOff, r2.heapOff)
  else none

/-- Overlap between two distinct buffers sharing a heap. When `exact = true`, relative byte
`k < span` corresponds to offset `offA + k` in `u1` and offset `offB + k` in `u2` at the same
physical address. When `exact = false`, base addresses were unavailable on an aliasable automatic
heap so any race is conservatively capped to `SUSPECT`. -/
structure AliasOverlap where
  u1 : Nat
  u2 : Nat
  heapUid : Nat
  exact : Bool
  offA : Nat
  offB : Nat
  span : Nat
  deriving DecidableEq, Repr

/-- Compute the physical overlap between two distinct buffers on the same `MTLHeap`. -/
def aliasOverlap (r1 r2 : BufRange) : Option AliasOverlap :=
  if r1.uid == r2.uid || r1.heapUid == 0 || r1.heapUid != r2.heapUid || r1.len == 0 || r2.len == 0 then
    none
  else
    match pairBases? r1 r2 with
    | some (b1, b2) =>
      let lo := max b1 b2
      let hi := min (b1 + r1.len) (b2 + r2.len)
      if lo < hi then
        some ⟨r1.uid, r2.uid, r1.heapUid, true, lo - b1, lo - b2, hi - lo⟩
      else
        none
    | none =>
      if r1.aliasable || r2.aliasable then
        some ⟨r1.uid, r2.uid, r1.heapUid, false, 0, 0, min r1.len r2.len⟩
      else
        none

/-- **Exact overlap soundness**: when `aliasOverlap r1 r2 = some ov` with `ov.exact = true`,
`ov.span > 0` and every `k < ov.span` addresses the exact same physical byte inside both buffers
(in a common coordinate frame: both GPU virtual addresses or both placement heap offsets). -/
theorem aliasOverlap_exact_sound {r1 r2 : BufRange} {ov : AliasOverlap}
    (h : aliasOverlap r1 r2 = some ov) (hex : ov.exact = true) :
    ov.span > 0 ∧
      ∃ b1 b2, pairBases? r1 r2 = some (b1, b2) ∧
        ∀ k, k < ov.span →
          b1 + (ov.offA + k) = b2 + (ov.offB + k) ∧
          ov.offA + k < r1.len ∧ ov.offB + k < r2.len := by
  unfold aliasOverlap at h
  split at h
  · cases h
  · dsimp only at h
    cases hb : pairBases? r1 r2 with
    | none =>
      rw [hb] at h
      dsimp only at h
      split at h
      · cases h; simp at hex
      · cases h
    | some p =>
      rcases p with ⟨b1, b2⟩
      rw [hb] at h
      dsimp only at h
      split at h
      · rename_i hlt
        cases h
        dsimp only
        refine ⟨by omega, b1, b2, rfl, fun k hk => ?_⟩
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · cases h

/-- **Disjoint sub-allocations never alias**: two heap buffers with disjoint known comparable
physical ranges produce `none` (zero false positives). -/
theorem aliasOverlap_disjoint_none {r1 r2 : BufRange} {b1 b2 : Nat}
    (hb : pairBases? r1 r2 = some (b1, b2))
    (hdisj : b1 + r1.len ≤ b2 ∨ b2 + r2.len ≤ b1) :
    aliasOverlap r1 r2 = none := by
  unfold aliasOverlap
  split
  · rfl
  · rw [hb]
    dsimp only
    split
    · rename_i hlt; omega
    · rfl

/-- Ordering verdict for two operations accessing two distinct aliased buffers `u1`, `u2`.
Both buffers must be ordered for the pair to be ordered (a per-resource barrier naming only `u1`
does not name `u2`; full buffers-scope barriers, fences, events, host waits, serial encoders, and
tracked-heap queue order order both). -/
def aliasVerdict (t : Trace) (ix : Index) (gt gf : Graph) (a b : Op) (u1 u2 : Nat) :
    Except String Verdict := do
  let v1 ← verdictFast t ix gt gf a b u1
  let v2 ← verdictFast t ix gt gf a b u2
  if v1 == .ordered && v2 == .ordered then pure .ordered
  else if v1 == .unordered || v2 == .unordered then pure .unordered
  else pure .serialized

/-- Relation of an aliased pair `(a, b)` on buffers `(u1, u2)`: if either buffer is untracked,
classify using that untracked buffer so an untracked heap allocation is never treated as tracked. -/
def aliasRelation (t : Trace) (a b : Op) (u1 u2 : Nat) : Rel :=
  if t.untracked u1 then relation t a b u1 else relation t a b u2

/-- Tier decision for an aliased pair `(a, b)` on physical overlap `ov` with witness bytes `ws`
(evaluated over the aligned overlap coordinates `[0, ov.span)`). -/
def aliasRaceTier (t : Trace) (ix : Index) (gt gf : Graph) (cx : HazardRules.Ctx)
    (ov : AliasOverlap) (ws : List Byte) (a b : Op) :
    Except String (Verdict × Rel × Tier) := do
  let v ← aliasVerdict t ix gt gf a b ov.u1 ov.u2
  let r := aliasRelation t a b ov.u1 ov.u2
  let ok := ws.any fun x => match x.backs with | some d => measured r d | none => false
  return (v, r, if v == .ordered then .none
    else if ov.exact && v == .unordered && ok && !unmeasured t cx a b r && gf.acyclic && eventsMonotonicB t
    then .definite else .suspect)

/-- **Aliased dispatch-race DEFINITE soundness**: a `DEFINITE` aliased race requires exact physical
overlap (`ov.exact = true`), an unordered `CmdOrder.verdict` on at least one of the two buffers,
a non-`unmeasured` relation, and a witness byte backing a measured direction with differing values. -/
theorem aliasRaceTier_sound (t : Trace) (mw : Op → Nat → Bool) (BothOrders : Rel → Dir → Prop)
    (hM4 : ∀ r d, measured r d = true → BothOrders r d) (hok : trackedOk t (index t) = true)
    {cx : HazardRules.Ctx} {ov : AliasOverlap} {ws : List Byte} {a b : Op} {v : Verdict} {r : Rel}
    (h : aliasRaceTier t (index t) (graph t mw (index t) true) (graph t mw (index t) false)
      cx ov ws a b = .ok (v, r, .definite)) :
    ov.exact = true ∧ v = .unordered ∧
      (verdict t mw a b ov.u1 = .unordered ∨ verdict t mw a b ov.u2 = .unordered) ∧
      r = aliasRelation t a b ov.u1 ov.u2 ∧ unmeasured t cx a b r = false ∧
      ∃ x ∈ ws, ∃ d, x.backs = some d ∧ BothOrders r d ∧ x.seen d true ≠ x.seen d false := by
  unfold aliasRaceTier at h
  cases hav : aliasVerdict t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u1 ov.u2 with
  | error e => rw [hav] at h; cases h
  | ok v' =>
    rw [hav] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ht⟩ := h
    split at ht
    · cases ht
    split at ht
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hex, hvun⟩, x, hx, hb⟩, hm⟩, _hacyc⟩, _hmono⟩ := hc
      subst hvun
      have hu : verdict t mw a b ov.u1 = .unordered ∨ verdict t mw a b ov.u2 = .unordered := by
        unfold aliasVerdict at hav
        cases hv1 : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u1 with
        | error e => rw [hv1] at hav; cases hav
        | ok v1 =>
          rw [hv1] at hav
          cases hv2 : verdictFast t (index t) (graph t mw (index t) true) (graph t mw (index t) false) a b ov.u2 with
          | error e => rw [hv2] at hav; cases hav
          | ok v2 =>
            rw [hv2] at hav
            simp only [bind, Except.bind, pure, Except.pure] at hav
            split at hav
            · cases hav
            · split at hav
              · rename_i hor
                rcases Bool.or_eq_true_iff.mp hor with h1 | h2
                · left; rw [beq_iff_eq.mp h1] at hv1; exact verdictFast_sound t mw hok hv1
                · right; rw [beq_iff_eq.mp h2] at hv2; exact verdictFast_sound t mw hok hv2
              · cases hav
      refine ⟨hex, rfl, hu, rfl, hm, x, hx, ?_⟩
      cases hd : x.backs with
      | none => rw [hd] at hb; cases hb
      | some d =>
        rw [hd] at hb
        refine ⟨d, rfl, hM4 _ _ hb, ?_⟩
        unfold Byte.backs at hd
        split at hd
        · rename_i hc'
          cases hd
          simp only [Bool.and_eq_true, bne_iff_ne] at hc'
          exact hc'.2
        · cases hd
    · cases ht

/-- Candidate pair of operations on two distinct aliased buffers `(u1, u2)` sharing a heap. -/
structure AliasPair where
  na : Nat
  nb : Nat
  ov : AliasOverlap
  verdict : Except String Verdict
  rel : Rel
  why : String

/-- Enumerate unordered/serialized candidate pairs across distinct aliased heap buffers. -/
def aliasPairs (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (ranges : List BufRange)
    (cap budget : Nat) : List AliasPair := Id.run do
  -- Group heap buffers by heapUid
  let mut byHeap : HashMap Nat (List BufRange) := {}
  for r in ranges do
    if r.heapUid != 0 && r.len > 0 then
      byHeap := byHeap.insert r.heapUid (r :: byHeap.getD r.heapUid [])
  -- Find all overlapping distinct pairs (r1, r2) with r1.uid < r2.uid
  let mut overlaps : Array AliasOverlap := #[]
  for (_, rs) in byHeap.toList do
    let arr := rs.toArray
    for i in [0:arr.size] do
      for j in [i + 1:arr.size] do
        let a := arr[i]!
        let b := arr[j]!
        if let some ov := aliasOverlap a b then
          overlaps := overlaps.push ov
  if overlaps.isEmpty then return []
  -- Index committed ops by buffer uid
  let ix := index t
  let mut opsByUid : HashMap Nat (Array Op) := {}
  for o in t.ops do
    let dead := match ix.cb[o.cb]? with | some c => c.commit.isNone | none => false
    if !dead then
      for u in o.bufs do
        opsByUid := opsByUid.insert u ((opsByUid.getD u #[]).push o)
  let gt := graph t mw ix true
  let gf := graph t mw ix false
  let ok := trackedOk t ix && keysUniqueB t
  let mut out : Array AliasPair := #[]
  let mut spent : Nat := 0
  for ov in overlaps do
    let os1 := opsByUid.getD ov.u1 #[]
    let os2 := opsByUid.getD ov.u2 #[]
    if os1.isEmpty || os2.isEmpty then continue
    for o1 in os1 do
      if out.size ≥ cap then break
      for o2 in os2 do
        if out.size ≥ cap then break
        let (a, b, ua, ub, ovDir) :=
          if o1.n < o2.n then (o1, o2, ov.u1, ov.u2, ov)
          else if o2.n < o1.n then
            (o2, o1, ov.u2, ov.u1, ⟨ov.u2, ov.u1, ov.heapUid, ov.exact, ov.offB, ov.offA, ov.span⟩)
          else (o1, o2, ov.u1, ov.u2, ov)
        if a.n ≥ b.n then continue
        if !x.acc a ua || !x.acc b ub then continue
        if !(x.w a ua || x.w b ub) || (x.r a ua && x.r b ub) then continue
        let v : Except String Verdict :=
          if !ok then .error "untrusted trace"
          else if spent ≥ budget then .error "not decided"
          else aliasVerdict t ix gt gf a b ua ub
        if ok && spent < budget then spent := spent + 1
        match v with
        | .ok .ordered => continue
        | _ =>
          let rel := aliasRelation t a b ua ub
          let why := pairWhy rel v
          out := out.push ⟨a.n, b.n, ovDir, v, rel, why⟩
  return out.toList

end AIRLean.HeapAlias
