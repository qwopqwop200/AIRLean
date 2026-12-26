import AIRLean.Hazard.HazardConflictDefs

/-!
# Dead and no-op writes (`AIRLean.PerfWrites`, `airlean perf`)
-/

namespace AIRLean.PerfWrites
open Lean AIRLean.HazardConflict

def sets (n : Nat) (s : Option Side) : Option (Array Bool × Array Bool) := do
  let s ← s
  if !s.complete || s.error != "" then none
  let rd := (Array.range n).map fun i => max (at? s.r i) (at? s.x i)
  if rd.any (· == 2) then none
  some (rd.map (· > 0), (Array.range n).map fun i => at? s.w i == 1)

def count (m : Array Bool) : Nat := m.foldl (fun a b => if b then a + 1 else a) 0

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
            | none => hit := Array.replicate hit.size false; break
            | some (rk, _) =>
              hit := hit.zipWith (fun h x => h && !x) rk
              if !hit.any id then break
      if hit.any id then
        out := out ++ [(i, j, count hit, written)]
        pend := pend.zipWith (fun p x => p && !x) hit
      if !pend.any id then break
  return out

def noopBytes (sides : Array Side) : Nat := Id.run do
  if sides.isEmpty || sides.any (fun s => !s.complete || s.error != "") || !sides.any (·.w.isSome) then return 0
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

def answers (j : Json) : IO (List (String × Json)) := do
  let each (k : String) (f : Json → IO Json) : IO (List (String × Json)) := do
    match j.getObjValD k with
    | .arr rs => return [(k, Json.arr (← rs.mapM fun r => do try f r catch e => pure (Json.str s!"!{e}")))]
    | _ => return []
  let dead (r : Json) : IO Json := do
    let sides ← (← IO.ofExcept ((r.getObjValD "sides").getArr?)).mapM readSide
    let (n, ords) ← IO.ofExcept (do
      let n ← (r.getObjValD "n").getNat?
      let mut ords : Std.HashMap (Nat × Nat) Bool := {}
      for o in ← (r.getObjValD "order").getArr? do
        ords := ords.insert (← (← o.getArrVal? 0).getNat?, ← (← o.getArrVal? 1).getNat?) (← (← o.getArrVal? 2).getBool?)
      pure (n, ords) : Except String _)
    return toJson ((deadWrites n sides fun a b => ords.getD (a, b) false).map fun (a, b, c, d) => #[a, b, c, d])
  let noop (r : Json) : IO Json := do
    let sides ← (← IO.ofExcept r.getArr?).mapM readSide
    return toJson (if sides.any (·.isNone) then 0 else noopBytes (sides.filterMap id))
  return (← each "perf_dead" dead) ++ (← each "perf_noop" noop)

end AIRLean.PerfWrites
