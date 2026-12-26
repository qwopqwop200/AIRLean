import AIRLean.Prove.Run

/-! Executable definitions for symbolic same-value write-write tolerance (`BenignWriteDefs`). -/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

def benignWriteObl (d : Dag) (wc1 wc2 v1 v2 : Arg) : Dag × Arg :=
  if v1 == v2 then (d, .imm 1)
  else let (d, both) := d.and1 wc1 wc2; let (d, eq) := d.eq 8 v1 v2; d.imp both eq

def insertWriteVal (m : Std.HashMap Loc (Option Arg)) (e : Loc × Arg) : Std.HashMap Loc (Option Arg) :=
  let (l, v) := e
  match m.get? l with
  | none => m.insert l (some v)
  | some (some v0) => if v0 == v then m else m.insert l none
  | some none => m

def writeValMap (s : TSum) : Std.HashMap Loc (Option Arg) := s.writes.foldl insertWriteVal {}

structure BenignWWAcc where
  writers : Std.HashMap Loc (Array (Nat × Arg × Option Arg)) := {}
  regWriters : Std.HashMap (Nat × Nat) (Array (Loc × Nat × Arg)) := {}
  obls : Array (Arg × String) := #[]

def benignWWPair (l : Loc) (j : Nat) (gj : Arg) (vj? : Option Arg)
    (obls : Array (Arg × String)) (w : Nat × Arg × Option Arg) : DM (Array (Arg × String)) := do
  let (i, gi, vi?) := w
  if i == j || gi == .imm 0 || gj == .imm 0 then pure obls
  else
    let msg := s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"
    match vi?, vj? with
    | some vi, some vj =>
      let obl ← dm (fun d => benignWriteObl d gi gj vi vj)
      if obl == .imm 1 then pure obls else if obl == .imm 0 then throw msg else pure (obls.push (obl, msg))
    | _, _ =>
      if gi == .imm 1 && gj == .imm 1 then throw msg
      else if gj == .imm 1 then pure (obls.push (← dm (·.not1 gi), msg))
      else if gi == .imm 1 then pure (obls.push (← dm (·.not1 gj), msg))
      else pure (obls.push (← dm (·.not1 (← dm (·.and1 gi gj))), msg))

def benignRaceWWThread (ts : Array TSum) (acc : BenignWWAcc) (j : Nat) : DM BenignWWAcc := do
  let s := ts[j]!; let vmap := writeValMap s
  s.wset.toList.foldlM (fun acc l => do
    let gj := s.wcond.getD l (.imm 0)
    if gj == .imm 0 then pure acc
    else
      let vj? := (vmap.get? l).join; let prior := acc.writers.getD l #[]
      let obls' ← prior.toList.foldlM (benignWWPair l j gj vj?) acc.obls
      pure { writers := acc.writers.insert l (prior.push (j, gj, vj?)),
             regWriters := acc.regWriters.insert (l.space, l.alloc) ((acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, gj)),
             obls := obls' }) acc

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
