import AIRLean.Hazard.HazardConflictDefs

/-!
# Dead and no-op writes (`airlean/report/perf.py`)

Facts about speed for `airlean perf`, never findings: no tier or exit status rests on them.
Python runs the launches in the Lean finder (access sets, `hazard.access.run_access`) and sends
them as the inter-dispatch checker's sides (`HazardConflict.readSide`); the rules are here.

* `perf_dead` (`deadWrites`): the operations of one command buffer that bind one buffer, in
  order, and whether each later one is ordered after each earlier one (`hazardcheck`'s `order`
  answers). An operation's sets are known when its run covered every threadgroup without error
  and read no tainted byte; then its reads are the bytes it read or accessed atomically and its
  writes the bytes it stored untainted values to. From each writer, walking the later operations
  while each is known and ordered after it: the bytes still pending lose those a later operation
  reads; the pending bytes a later one writes are dead (overwritten before anything read them).
* `perf_noop` (`noopBytes`): one launch's sides, one per buffer it accessed. A no-op launch ran
  every threadgroup without error, accessed nothing atomically, stored no tainted value, and at
  every byte it stored a value its final bytes hold that value with a known state and it equals
  the byte the launch saw before it ran (a valid one); the answer is the number of such bytes
  (0: not a no-op write).

The rules were `perf._dead_writes` and `perf._noop`; their Python form is `tests/perf_ref.py`
(`dead_writes_ref`, `noop_ref`), the reference of `tests/hazard/test_perf.py`. Nothing is proved.
-/

namespace AIRLean.PerfWrites
open Lean AIRLean.HazardConflict

/-- An operation's (reads, untainted writes) over `n` bytes, or none when not known. -/
def sets (n : Nat) (s : Option Side) : Option (Array Bool × Array Bool) := do
  let s ← s
  if !s.complete || s.error != "" then none
  let rd := (Array.range n).map fun i => max (at? s.r i) (at? s.x i)
  if rd.any (· == 2) then none
  some (rd.map (· > 0), (Array.range n).map fun i => at? s.w i == 1)

def count (m : Array Bool) : Nat := m.foldl (fun a b => if b then a + 1 else a) 0

/-- `[writer, overwriter, dead bytes, written bytes]` for each pair with dead bytes, writers in
order. `ord i j`: operation `j` is ordered after operation `i`. -/
def deadWrites (n : Nat) (sides : Array (Option Side)) (ord : Nat → Nat → Bool) :
    List (Nat × Nat × Nat × Nat) := Id.run do
  let S := sides.map (sets n)
  let mut out := []
  for i in [0:S.size] do
    let some (_, w) := S[i]! | continue
    if !w.any id then continue
    let written := count w
    let mut pend := w
    for j in [i + 1:S.size] do
      let some (r, w1) := S[j]! | break
      if !ord i j then break
      pend := pend.zipWith (fun p x => p && !x) r
      let mut hit := pend.zipWith (· && ·) w1
      if hit.any id then
        for k in [j + 1:S.size] do
          if !ord j k then
            match S[k]! with
            | none =>
              hit := Array.replicate hit.size false
              break
            | some (rk, _) =>
              hit := hit.zipWith (fun h x => h && !x) rk
              if !hit.any id then break
      if hit.any id then
        out := out ++ [(i, j, count hit, written)]
        pend := pend.zipWith (fun p x => p && !x) hit
      if !pend.any id then break
  return out

/-- The bytes a launch stored that already held the value stored, 0 when it is not a no-op
write. -/
def noopBytes (sides : Array Side) : Nat := Id.run do
  if sides.isEmpty || sides.any (fun s => !s.complete || s.error != "") then return 0
  if !sides.any (·.w.isSome) then return 0
  if sides.any fun s => match s.x with | some x => x.toList.any (· != 0) | none => false then return 0
  let mut total := 0
  for s in sides do
    let some w := s.w | continue
    if w.toList.any (· == 2) then return 0
    let sel := (List.range w.size).filter fun i => at? s.w i == 1
    if sel.isEmpty then continue
    let some (fd, fs) := s.final | return 0
    let some (d, v) := s.input | return 0
    if !sel.all fun i => at? (some fs) i == 1 && at? (some v) i == 1 && at? (some fd) i == at? (some d) i then
      return 0
    total := total + sel.length
  return total

/-- `perf_dead` rows `{"sides": [side | null], "n": bytes, "order": [[i, j, ordered]]}` and
`perf_noop` rows `[side, ...]`; a row whose files cannot be read is answered `"!why"`. -/
def answers (j : Json) : IO (List (String × Json)) := do
  let each (k : String) (f : Json → IO Json) : IO (List (String × Json)) := do
    match j.getObjValD k with
    | .arr rs => return [(k, Json.arr (← rs.mapM fun r => do
        try f r catch e => pure (Json.str s!"!{e}")))]
    | _ => return []
  let dead (r : Json) : IO Json := do
    let sides ← (← IO.ofExcept ((r.getObjValD "sides").getArr?)).mapM readSide
    let n ← IO.ofExcept ((r.getObjValD "n").getNat?)
    let mut ords : Std.HashMap (Nat × Nat) Bool := {}
    for o in ← IO.ofExcept ((r.getObjValD "order").getArr?) do
      let i ← IO.ofExcept ((← IO.ofExcept (o.getArrVal? 0)).getNat?)
      let k ← IO.ofExcept ((← IO.ofExcept (o.getArrVal? 1)).getNat?)
      let b ← IO.ofExcept ((← IO.ofExcept (o.getArrVal? 2)).getBool?)
      ords := ords.insert (i, k) b
    return toJson ((deadWrites n sides fun a b => ords.getD (a, b) false).map
      fun (a, b, c, d) => #[a, b, c, d])
  let noop (r : Json) : IO Json := do
    let sides ← (← IO.ofExcept r.getArr?).mapM readSide
    if sides.any (·.isNone) then return toJson (0 : Nat)
    return toJson (noopBytes (sides.filterMap id))
  return (← each "perf_dead" dead) ++ (← each "perf_noop" noop)

end AIRLean.PerfWrites
