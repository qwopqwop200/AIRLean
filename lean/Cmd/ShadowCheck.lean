import AIRLean.Sem.Shadow

namespace AIRLean.Cmd.ShadowCheck

/-!
`lake exe airlean-test shadowcheck < CASES`: the taint monitor's post-dominators, regions and memory shadows
(`AIRLean.IR.CFG`, `AIRLean.Sem.Shadow`) on cases from `tests/lean/test_lean_shadow.py`, which compares
them with `tests/sem_ref/compile.py` and `tests/sem_ref/machine.py`. One command per line:

* `cfg N` and N lines of successor indices (empty line: none); prints `ipdom` with each block's
  immediate post-dominator (`-`: none), then `region B bits J` for each block with at least two
  successors (`J` `-`: none).
* `mem SIZE INIT LO HI`: a new allocation, bytes uninitialised (`INIT` 0), exact (1) or generated
  (2), stale outside `[LO, HI)` unless `LO` is `-`.
* `store OFF N LVL KIND TAINT`: a store with level `LVL` (0 exact, 1 apx, 2 gen, 3 both) and
  poison-like kind `KIND` (Python's name, `-` for none).
* `taint OFF N`: a may-write.
* `load OFF N`: prints `load LVL KIND TAINT PART`, `PART` `U,T` or `-` (integer loads).
-/

open AIRLean.Sem.Shadow AIRLean.IR

def kindName : Kind → String
  | .overflow => "int-overflow" | .undef => "undef" | .gepOob => "gep-oob" | .uninit => "uninit"
  | .inactive => "inactive" | .stale => "stale" | .race => "race"

def kindOfName? (s : String) : Option Kind :=
  [Kind.overflow, .undef, .gepOob, .uninit, .inactive, .stale, .race].find? (kindName · == s)

def lvlNum : Lvl → Nat | .exact => 0 | .apx => 1 | .gen => 2 | .both => 3

def lvlOfNum? : Nat → Option Lvl
  | 0 => some .exact
  | 1 => some .apx
  | 2 => some .gen
  | 3 => some .both
  | _ => none

def nats? (s : String) : Except String (Array Nat) := do
  let toks := (s.splitOn " ").filter (· ≠ "")
  let xs ← toks.mapM fun t => match t.toNat? with
    | some v => pure v
    | none => throw s!"bad nat: {t}"
  pure xs.toArray

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) (mem : MemSh) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let reqNat (s : String) : IO Nat :=
    match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"bad nat: {s}")
  match ws with
  | [] => loop h out mem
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
    let ip := CFG.ipdoms g
    out.putStrLn ("ipdom " ++ " ".intercalate (ip.toList.map fun
      | some d => toString d
      | none => "-"))
    let rs := CFG.regions g (g.map (·.isEmpty))
    for b in [0:n] do
      if g[b]!.size ≥ 2 then
        let (r, J) := rs[b]!
        out.putStrLn s!"region {b} {String.ofList (r.toList.map fun x => if x then '1' else '0')} {match J with | some j => toString j | none => "-"}"
    out.flush
    loop h out mem
  | ["mem", size, init, lo, hi] =>
    let size ← reqNat size
    let init ← reqNat init
    unless init ≤ 2 do throw (IO.userError s!"bad init: {init}")
    let m := MemSh.new size (init ≥ 1) (init == 2)
    let m ← match lo, hi with
      | "-", "-" => pure m
      | _, _ => do
        let l ← reqNat lo
        let u ← reqNat hi
        pure (m.withExtent l u)
    loop h out m
  | ["store", off, n, lvl, kind, taint] =>
    let off ← reqNat off
    let n ← reqNat n
    let lvlNumVal ← reqNat lvl
    let some lvlVal := lvlOfNum? lvlNumVal | throw (IO.userError s!"bad lvl: {lvl}")
    let taintVal ← match taint with
      | "0" => pure false
      | "1" => pure true
      | _ => throw (IO.userError s!"bad taint: {taint}")
    let bad? ← if kind == "-" then pure none else
      match kindOfName? kind with
      | some k => pure (some { kind := k, line := 1, taint := taintVal })
      | none => throw (IO.userError s!"bad kind: {kind}")
    let s : Sh := { lvl := lvlVal, bad := bad? }
    loop h out (mem.store off n s)
  | ["taint", off, n] =>
    let off ← reqNat off
    let n ← reqNat n
    loop h out (mem.taint off n)
  | ["load", off, n] =>
    let off ← reqNat off
    let n ← reqNat n
    let s := mem.load off n 7 (int := true)
    let (k, t, p) := match s.bad with
      | some b => (kindName b.kind, if b.taint then "1" else "0",
                   match b.part with | some (u, t) => s!"{u},{t}" | none => "-")
      | none => ("-", "0", "-")
    out.putStrLn s!"load {lvlNum s.lvl} {k} {t} {p}"
    out.flush
    loop h out mem
  | _ => throw (IO.userError s!"bad line: {line}")

def main : IO UInt32 := do
  try
    loop (← IO.getStdin) (← IO.getStdout) (MemSh.new 0 false false)
    return 0
  catch e =>
    IO.eprintln e
    return 2

end AIRLean.Cmd.ShadowCheck
