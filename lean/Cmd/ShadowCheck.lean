import AIRLean.Sem.Shadow

namespace AIRLean.Cmd.ShadowCheck

/-! `lake exe airlean-test shadowcheck < CASES`: post-dominators, regions and memory shadows
(`AIRLean.IR.CFG`, `AIRLean.Sem.Shadow`) for differential tests (`cfg`, `mem`, `store`, `taint`, `load`). -/

open AIRLean.Sem.Shadow AIRLean.IR

private def kindTable : List (Kind × String) :=
  [(.overflow, "int-overflow"), (.undef, "undef"), (.gepOob, "gep-oob"),
   (.uninit, "uninit"), (.inactive, "inactive"), (.stale, "stale"), (.race, "race")]

private def lvlTable : List (Lvl × Nat) :=
  [(.exact, 0), (.apx, 1), (.gen, 2), (.both, 3)]

def kindName (k : Kind) : String := (kindTable.find? (·.1 == k)).map (·.2) |>.getD ""
def kindOfName? (s : String) : Option Kind := (kindTable.find? (·.2 == s)).map (·.1)
def lvlNum (l : Lvl) : Nat := (lvlTable.find? (·.1 == l)).map (·.2) |>.getD 0
def lvlOfNum? (n : Nat) : Option Lvl := (lvlTable.find? (·.2 == n)).map (·.1)

private def splitWords (s : String) : List String := (s.splitOn " ").filter (· ≠ "")
private def fmtOptNat (o : Option Nat) : String := o.elim "-" toString

private def reqNatE (s : String) : Except String Nat :=
  match s.toNat? with | some n => pure n | none => throw s!"bad nat: {s}"

def nats? (s : String) : Except String (Array Nat) :=
  List.toArray <$> (splitWords s).mapM reqNatE

def loop (h out : IO.FS.Stream) (mem0 : MemSh) : IO Unit := do
  let reqNat (s : String) : IO Nat := IO.ofExcept (reqNatE s)
  let mut mem := mem0
  while true do
    let line ← h.getLine
    if line.isEmpty then break
    match splitWords line.trimAscii.toString with
    | [] => pure ()
    | ["cfg", n] =>
      let n ← reqNat n
      let mut g : CFG.Graph := #[]
      for _ in [0:n] do
        let sl ← h.getLine
        if sl.isEmpty then throw (IO.userError "unexpected EOF in cfg")
        let succs ← IO.ofExcept (nats? sl.trimAscii.toString)
        for v in succs do
          unless v < n do throw (IO.userError s!"cfg successor out of range: {v} >= {n}")
        g := g.push succs
      out.putStrLn ("ipdom " ++ " ".intercalate ((CFG.ipdoms g).toList.map fmtOptNat))
      let rs := CFG.regions g (g.map (·.isEmpty))
      for b in [0:n] do
        if g[b]!.size ≥ 2 then
          let (r, J) := rs[b]!
          out.putStrLn s!"region {b} {String.ofList (r.toList.map fun x => if x then '1' else '0')} {fmtOptNat J}"
      out.flush
    | ["mem", size, init, lo, hi] =>
      let size ← reqNat size; let init ← reqNat init
      unless init ≤ 2 do throw (IO.userError s!"bad init: {init}")
      let m := MemSh.new size (init ≥ 1) (init == 2)
      mem ← match lo, hi with
        | "-", "-" => pure m
        | _, _ => pure (m.withExtent (← reqNat lo) (← reqNat hi))
    | ["store", off, n, lvl, kind, taint] =>
      let off ← reqNat off; let n ← reqNat n
      let some lvlVal := lvlOfNum? (← reqNat lvl) | throw (IO.userError s!"bad lvl: {lvl}")
      let taintVal ← match taint with
        | "0" => pure false | "1" => pure true | _ => throw (IO.userError s!"bad taint: {taint}")
      let bad? ← if kind == "-" then pure none else
        match kindOfName? kind with
        | some k => pure (some { kind := k, line := 1, taint := taintVal })
        | none => throw (IO.userError s!"bad kind: {kind}")
      mem := mem.store off n { lvl := lvlVal, bad := bad? }
    | ["taint", off, n] => mem := mem.taint (← reqNat off) (← reqNat n)
    | ["load", off, n] =>
      let s := mem.load (← reqNat off) (← reqNat n) 7 (int := true)
      let (k, t, p) := match s.bad with
        | some b => (kindName b.kind, if b.taint then "1" else "0",
                     b.part.elim "-" fun (u, t) => s!"{u},{t}")
        | none => ("-", "0", "-")
      out.putStrLn s!"load {lvlNum s.lvl} {k} {t} {p}"
      out.flush
    | _ => throw (IO.userError s!"bad line: {line}")

def main : IO UInt32 := do
  try loop (← IO.getStdin) (← IO.getStdout) (MemSh.new 0 false false); return 0
  catch e => IO.eprintln e; return 2

end AIRLean.Cmd.ShadowCheck
