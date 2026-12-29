import AIRLean.Hazard.CmdOrderKeys
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.HazardPairsDefs
import AIRLean.Hazard.HazardWhy

/-!
# Cross-object `MTLHeap` aliasing hazards (`E4`)

Physical-memory range overlap (`aliasOverlap`), exact-overlap soundness (`aliasOverlap_exact_sound`),
and cross-buffer aliased race enumeration (`aliasPairs`, `aliasRaceTier`).
Additional proofs live in `AIRLean.Hazard.HeapAliasProofs`.
-/

namespace AIRLean.HeapAlias
open Std AIRLean.CmdOrder AIRLean.CmdOrder.Exact AIRLean.HazardRules AIRLean.HazardPairs

/-- Physical placement metadata of one recorded `MTLBuffer` (`heapType`: 0=automatic, 1=placement). -/
structure BufRange where
  uid : Nat
  heapUid : Nat
  heapType : Nat
  addr : Nat
  heapOff : Nat
  len : Nat
  aliasable : Bool
  untracked : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Comparable physical base coordinates `(b1, b2)` (both GPU VAs or both placement heap offsets). -/
def pairBases? (r1 r2 : BufRange) : Option (Nat × Nat) :=
  if r1.addr != 0 && r2.addr != 0 then some (r1.addr, r2.addr)
  else if r1.heapType == 1 && r2.heapType == 1 then some (r1.heapOff, r2.heapOff)
  else none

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
  if r1.uid == r2.uid || r1.heapUid == 0 || r1.heapUid != r2.heapUid || r1.len == 0 || r2.len == 0 then none
  else match pairBases? r1 r2 with
    | some (b1, b2) =>
      let lo := max b1 b2; let hi := min (b1 + r1.len) (b2 + r2.len)
      if lo < hi then some ⟨r1.uid, r2.uid, r1.heapUid, true, lo - b1, lo - b2, hi - lo⟩ else none
    | none =>
      if r1.aliasable || r2.aliasable then some ⟨r1.uid, r2.uid, r1.heapUid, false, 0, 0, min r1.len r2.len⟩
      else none

/-- **Exact overlap soundness**: every `k < ov.span` addresses the exact same physical byte in both buffers. -/
theorem aliasOverlap_exact_sound {r1 r2 : BufRange} {ov : AliasOverlap}
    (h : aliasOverlap r1 r2 = some ov) (hex : ov.exact = true) :
    ov.span > 0 ∧
      ∃ b1 b2, pairBases? r1 r2 = some (b1, b2) ∧
        ∀ k, k < ov.span →
          b1 + (ov.offA + k) = b2 + (ov.offB + k) ∧
          ov.offA + k < r1.len ∧ ov.offB + k < r2.len := by
  unfold aliasOverlap at h
  split at h; · cases h
  cases hb : pairBases? r1 r2 with
  | none => simp only [hb] at h; split at h <;> cases h; simp at hex
  | some p =>
    rcases p with ⟨b1, b2⟩; simp only [hb] at h
    split at h
    · cases h; dsimp only; exact ⟨by omega, b1, b2, rfl, fun k hk => ⟨by omega, by omega, by omega⟩⟩
    · cases h

def aliasVerdict (t : Trace) (ix : Index) (gt gf : Graph) (a b : Op) (u1 u2 : Nat) :
    Except String Verdict := do
  let v1 ← verdictFast t ix gt gf a b u1
  let v2 ← verdictFast t ix gt gf a b u2
  if v1 == .ordered && v2 == .ordered then pure .ordered
  else if v1 == .unordered || v2 == .unordered then pure .unordered
  else pure .serialized

def aliasRelation (t : Trace) (a b : Op) (u1 u2 : Nat) : Rel :=
  if t.untracked u1 then relation t a b u1 else relation t a b u2

def aliasRaceTier (t : Trace) (ix : Index) (gt gf : Graph) (cx : HazardRules.Ctx)
    (ov : AliasOverlap) (ws : List Byte) (a b : Op) : Except String (Verdict × Rel × Tier) := do
  let v ← aliasVerdict t ix gt gf a b ov.u1 ov.u2
  let r := aliasRelation t a b ov.u1 ov.u2
  let ok := ws.any fun x => match x.backs with | some d => measured r d | none => false
  return (v, r, if v == .ordered then .none
    else if ov.exact && v == .unordered && ok && !unmeasured t cx a b r && gf.acyclic && ix.eventsMonotonic
    then .definite else .suspect)

structure AliasPair where
  na : Nat
  nb : Nat
  ov : AliasOverlap
  verdict : Except String Verdict
  rel : Rel
  why : String

def aliasPairsChecked (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (ranges : List BufRange)
    (cap budget : Nat) : List AliasPair × Bool := Id.run do
  let mut byHeap : HashMap Nat (List BufRange) := {}
  for r in ranges do
    if r.heapUid != 0 && r.len > 0 then
      byHeap := byHeap.insert r.heapUid (r :: byHeap.getD r.heapUid [])
  let mut overlaps : Array AliasOverlap := #[]
  for (_, rs) in byHeap.toList do
    let arr := rs.toArray
    for i in [0:arr.size] do
      for j in [i + 1:arr.size] do
        if let some ov := aliasOverlap arr[i]! arr[j]! then overlaps := overlaps.push ov
  if overlaps.isEmpty then return ([], false)
  let ix := index t
  let mut opsByUid : HashMap Nat (Array Op) := {}
  for o in t.ops do
    if !(ix.cb[o.cb]?.map (·.commit.isNone)).getD false then
      for u in o.bufs do opsByUid := opsByUid.insert u ((opsByUid.getD u #[]).push o)
  let gt := graph t mw ix true; let gf := graph t mw ix false
  let ok := trackedOk t ix && keysUniqueB t
  let mut out : Array AliasPair := #[]; let mut spent : Nat := 0; let mut truncated : Bool := false
  for ov in overlaps do
    if out.size ≥ cap then truncated := true; break
    let os1 := opsByUid.getD ov.u1 #[]; let os2 := opsByUid.getD ov.u2 #[]
    if os1.isEmpty || os2.isEmpty then continue
    for o1 in os1 do
      if out.size ≥ cap then truncated := true; break
      for o2 in os2 do
        if out.size ≥ cap then truncated := true; break
        let (a, b, ua, ub, ovDir) :=
          if o1.n < o2.n then (o1, o2, ov.u1, ov.u2, ov)
          else if o2.n < o1.n then (o2, o1, ov.u2, ov.u1, ⟨ov.u2, ov.u1, ov.heapUid, ov.exact, ov.offB, ov.offA, ov.span⟩)
          else (o1, o2, ov.u1, ov.u2, ov)
        if a.n ≥ b.n || !x.acc a ua || !x.acc b ub || !(x.w a ua || x.w b ub) || (x.r a ua && x.r b ub) then continue
        let v : Except String Verdict :=
          if !ok then .error "untrusted trace"
          else if spent ≥ budget then .error "not decided"
          else aliasVerdict t ix gt gf a b ua ub
        if ok && spent < budget then spent := spent + 1
        else if ok && spent ≥ budget then truncated := true
        match v with
        | .ok .ordered => continue
        | _ =>
          let rel := aliasRelation t a b ua ub
          out := out.push ⟨a.n, b.n, ovDir, v, rel, pairWhy rel v⟩
  if out.size ≥ cap || spent ≥ budget then truncated := true
  return (out.toList, truncated)

def aliasPairs (t : Trace) (mw : Op → Nat → Bool) (x : Obs) (ranges : List BufRange)
    (cap budget : Nat) : List AliasPair :=
  (aliasPairsChecked t mw x ranges cap budget).1

end AIRLean.HeapAlias
