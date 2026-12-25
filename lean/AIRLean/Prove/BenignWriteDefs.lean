import AIRLean.Prove.Run

/-!
# Executable definitions for symbolic same-value write-write tolerance (`BenignWriteDefs`)

Decouples `benignWriteObl`, `insertWriteVal`, `writeValMap`, and `benignRaceCheck` from
`Model.BenignRaces` and `Prove.DagSem` proofs.
-/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

/-- Symbolic same-value write-write obligation for two writes guarded by `wc1`, `wc2` with
8-bit values `v1`, `v2`. -/
def benignWriteObl (d : Dag) (wc1 wc2 v1 v2 : Arg) : Dag × Arg :=
  if v1 == v2 then
    (d, .imm 1)
  else
    let (d, both) := d.and1 wc1 wc2
    let (d, eq) := d.eq 8 v1 v2
    d.imp both eq

/-- Insert one `(loc, val)` write into the per-location value map. -/
def insertWriteVal (m : Std.HashMap Loc (Option Arg)) (e : Loc × Arg) :
    Std.HashMap Loc (Option Arg) :=
  let (l, v) := e
  match m.get? l with
  | none => m.insert l (some v)
  | some (some v0) => if v0 == v then m else m.insert l none
  | some none => m

/-- Map each byte location in `s.writes` to its unique symbolic byte expression (`some v`), or
`none` if `s.writes` contains two distinct `Arg`s for the same `Loc`. -/
def writeValMap (s : TSum) : Std.HashMap Loc (Option Arg) :=
  s.writes.foldl insertWriteVal {}

/-- Accumulator for write-write benign/disjoint checking across threads `0 .. k-1`. -/
structure BenignWWAcc where
  writers : Std.HashMap Loc (Array (Nat × Arg × Option Arg)) := {}
  regWriters : Std.HashMap (Nat × Nat) (Array (Loc × Nat × Arg)) := {}
  obls : Array (Arg × String) := #[]

/-- Check one prior writer `(i, gi, vi?)` against thread `j`'s write `(gj, vj?)` at byte `l`. -/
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
      let vj? := (vmap.get? l).join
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

end AIRLean.Prove
