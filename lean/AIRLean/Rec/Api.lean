import AIRLean.Rec.Trace

/-!
# The Metal API rules' table of a process image

`apicheck.table` read from the recording, so that `apicheck` takes the command buffers, the
releases with their pending command buffers, the encoders two threads used at once and the
API-validation messages from the events and meta files and not from Python. Two facts come from
the AIR and stay Python's (`airlean/hazard/apicheck.py`, `_air_rows`):
* `quiet`: the dispatches whose kernel is known and cannot hand data to the CPU through memory
  (no MLX fence update, atomics, coherent or volatile accesses). A dispatch not named there makes
  its command buffer signalling (`ApiRules` A-OBS), which only weakens a verdict;
* `uses`: `[n, uid]` of the dispatches that bind uid at an argument their kernel declares and
  uses. A pending command buffer accesses a buffer (A-ACCESS) when one of its blits copies from
  or to it (a range that is not empty, read here) or one of these dispatches binds it; a pair
  not named there is no access, which only weakens a verdict.
Fields `apicheck.table` reads as numbers are refused here when they are not. Nothing here is
proved: `tests/lean/test_lean_rec_read.py` compares the table with Python's.
-/

namespace AIRLean.Rec
open Lean Std

/-- Python's `int(x or 0)` of a thread id. -/
def tidOf (w k : String) (e : Json) : Except String Nat :=
  match get? e k with
  | none | some .null => pure 0
  | some (.bool false) => pure 0
  | some v => asNat w k v

/-- The table `apicheck.table` builds for the image `t` (`validation`: its meta messages), with
each `concurrent` row's event `n` third. A command buffer's row comes once, at the place of its
first line, with the fields of its last (a Python dict). -/
def apiTable (w : String) (t : TraceAcc) (validation : Array String) (quiet : HashSet Nat)
    (uses : HashSet (Nat × Nat)) : Except String Json := do
  let rel := t.api.filter fun (_, e) =>
    let ev := get? e "ev"
    ev == some (.str "release") || ev == some (.str "allocator_reset")
  let sig : HashSet Nat := Id.run do
    let mut s : HashSet Nat := {}
    for r in t.signals do
      if let .arr #[_, .num c, _, _] := r then s := s.insert c.mantissa.toNat
    for r in t.qSignals do
      if let .arr #[.num sn, .num sq, _, _] := r then
        let qn := sq.mantissa.toNat
        let tn := sn.mantissa.toNat
        if qn != 0 then
          for (cb, c) in t.cbs.toList do
            if c.q == qn && c.commit.any (· < tn) then s := s.insert cb
    for op in t.opRows do
      if op.dispatch && !quiet.contains op.n then s := s.insert op.cb
    return s
  let accessed (cb u : Nat) : Bool := t.opRows.any fun op =>
    op.cb == cb && (op.bid? u).isSome &&
      (if op.dispatch then uses.contains (op.n, u) else op.moved.contains u)
  let cbs := if rel.isEmpty then #[] else
    (t.cbIds.foldl (fun (seen, out) cb => if seen.contains cb then (seen, out) else
      (seen.insert cb, out.push cb)) (({} : HashSet Nat), (#[] : Array Nat))).2.filterMap fun cb =>
      (t.cbs.get? cb).map fun c => Json.arr #[nj cb, nj c.q, .bool c.unretained, oj c.commit,
        oj c.enqueue, oj c.host, oj c.complete, .bool (sig.contains cb)]
  let releases ← rel.mapM fun (n, e) => do
    let uid ← asNat w "uid" (field e "uid")
    let isAlloc := get? e "ev" == some (.str "allocator_reset")
    let how := if isAlloc then "allocator_reset" else
      match get? e "how" with | none => "" | some (.str s) => s | some v => v.compress
    let pend ← match field e "pending" with
      | .arr ps => ps.mapM fun p => do
        let .arr #[cb, st, cm] := p | throw s!"{w}: a pending entry is not [cb, status, committed]"
        let cb ← asNat w "pending" cb
        pure (Json.arr #[nj cb, .num (← asInt w "pending" st), .bool (truthy cm),
          .bool (isAlloc || accessed cb uid)])
      | v => if truthy v then throw s!"{w}: pending is not a list" else pure #[]
    pure (Json.arr #[nj n, nj uid, .str how, .arr pend])
  let conc ← (t.api.filter fun (_, e) => get? e "ev" == some (.str "concurrent")).mapM fun (n, e) => do
    pure (Json.arr #[nj (← tidOf w "tid" e), nj (← tidOf w "other_tid" e), nj n])
  return Json.mkObj [("cbs", .arr cbs), ("releases", .arr releases), ("concurrent", .arr conc),
    ("validation", .arr (validation.map .str))]

/-- A census as `airlean/record/reader.py` (`_census`) / `airlean/hazard/apicheck.py` keeps it, as the residency row reads it: whether it is
complete (`true`, nothing else) and the selectors of its calls, once per (class, selector) in
first-seen order; none when it is absent or malformed (a call that is not
`[class, selector, count]` with a whole-number count; Python's `str` of a class or selector that
is not a string is not mirrored: it is refused). -/
def censusRow (c : Json) : Option (Bool × Array String) := do
  let .arr calls := field c "calls" | none
  let mut seen : Array (String × String) := #[]
  for x in calls do
    let .arr #[.str k, .str s, .num n] := x | none
    unless n.exponent == 0 do none
    unless seen.contains (k, s) do seen := seen.push (k, s)
  return (field c "complete" == .bool true, seen.map (·.2))

/-- The residency row `[census, late]` of launch (pid, epoch, seq) (`apicheck.promote_residency`). -/
def residencyRow (ims : HashMap Image MetaImage) (pid epoch seq : Nat) : Json :=
  let im := ims.getD (pid, epoch) {}
  let census := match im.census.bind censusRow with
    | some (c, sels) => Json.arr #[.bool c, .arr (sels.map .str)]
    | none => .null
  .arr #[census, .bool (im.late.contains seq)]

/-- The command buffer ids of `t` are unique (an exec recorded before format 1.1 repeats them). -/
def TraceAcc.cbsUnique (t : TraceAcc) : Bool :=
  (t.cbIds.foldl (fun (s : HashSet Nat) c => s.insert c) {}).size == t.cbIds.size

end AIRLean.Rec
