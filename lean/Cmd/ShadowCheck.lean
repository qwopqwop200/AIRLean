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

def lvlOfNum : Nat → Lvl | 0 => .exact | 1 => .apx | 2 => .gen | _ => .both

def nats (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?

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
      g := g.push (nats (← h.getLine).trimAscii.toString).toArray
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
    let m := MemSh.new size (init ≥ 1) (init == 2)
    let m := match lo.toNat?, hi.toNat? with
      | some l, some u => m.withExtent l u
      | _, _ => m
    loop h out m
  | ["store", off, n, lvl, kind, taint] =>
    let off ← reqNat off
    let n ← reqNat n
    let lvl ← reqNat lvl
    let s : Sh := { lvl := lvlOfNum lvl,
                    bad := (kindOfName? kind).map fun k => { kind := k, line := 1, taint := taint == "1" } }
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
