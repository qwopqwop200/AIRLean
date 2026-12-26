import AIRLean.Overflow.Term
import AIRLean.Symb.Solve

/-!
# The overflow search's queries

Translates hash-consed `OvfSearch.TS` terms (`Overflow/Term.lean`) into `AIRLean.Symb.Prog`
formulas, runs CaDiCaL under a conflict limit, and checks UNSAT proofs via `AIRLean.Symb.checkProof`
(Lean's verified LRAT checker) in a dedicated task. Also implements Python's MT19937 `shuffle` for
reproducible query-conjunct retries.
-/

namespace AIRLean.OvfSearch
open AIRLean.Symb Std.Sat Std.Tactic.BVDecide

private def binSymbOp : TOp → Op
  | .add => .add | .sub => .sub | .mul => .mul | .udiv => .udiv | .urem => .urem
  | .sdiv => .sdiv | .srem => .srem | .smod => .smod | .and => .and | .or => .or
  | .xor => .xor | .shl => .shl | .lshr => .lshr | .ashr => .ashr
  | .eq => .eq | .ult => .ult | .ule => .ule | .slt => .slt | .sle => .sle
  | _ => .ashr

/-- The formula "not (conjunction of `cs`)" of the terms `cs`: its nodes in `bv.topo` order and
the var term of each `var` node. -/
def toProg (ts : TS) (goal : Nat) : Prog × Array (Nat × Nat) := Id.run do
  let mut num : Std.HashMap Nat Nat := {}
  let mut nodes : Array Node := #[]
  let mut vars := #[]
  for t in topo ts #[goal] do
    let n := ts.nodes[t]!
    let arg (i : Nat) : Arg := .node (num.getD n.a[i]! 0)
    let aw := if n.a.isEmpty then 0 else ts.nodes[n.a[0]!]!.w
    let node : Node := match n.op with
      | .var => { op := .var, w := n.w }
      | .const => { op := .const n.p, w := n.w }
      | .not => { op := .not, w := n.w, a := arg 0 }
      | .zext => { op := .zext, w := n.w, aw, a := arg 0 }
      | .sext => { op := .sext, w := n.w, aw, a := arg 0 }
      | .extract => { op := .extract n.p, w := n.w, aw, a := arg 0 }
      | .concat => { op := .concat, w := n.w, aw, a := arg 0, b := arg 1 }
      | .ite => { op := .ite, w := n.w, a := arg 1, b := arg 2, c := arg 0 }
      | op =>
        if op.isCmp then { op := binSymbOp op, w := 1, aw, a := arg 0, b := arg 1 }
        else { op := binSymbOp op, w := n.w, a := arg 0, b := arg 1 }
    if n.op == .var then vars := vars.push (nodes.size, t)
    num := num.insert t nodes.size
    nodes := nodes.push node
  return ({ nodes, goal := .node (num.getD goal 0) }, vars)

/-- The text `bv.to_query` sends to symbcheck for the same formula (search trace). -/
def queryText (ts : TS) (goal : Nat) : String := Id.run do
  let mut names : Std.HashSet String := {}
  let mut num : Std.HashMap Nat Nat := {}
  let mut lines : Array String := #[]
  for t in topo ts #[goal] do
    let n := ts.nodes[t]!
    let line ← match n.op with
      | .const => pure s!"const {n.w} {n.p}"
      | .var =>
        let s := String.ofList (n.name.toList.map fun c => if c.isAlphanum || c == '_' || c == '.' then c else '_')
        let mut nm := if s.isEmpty then "v" else s
        while names.contains nm do nm := nm ++ "_"
        names := names.insert nm
        pure s!"var {n.w} {nm}"
      | .extract => pure s!"extract {n.w} {n.p} {num.getD n.a[0]! 0}"
      | op => pure (s!"{op.str} {n.w} " ++ " ".intercalate (n.a.toList.map fun x => toString (num.getD x 0)))
    num := num.insert t lines.size
    lines := lines.push line
  return "\n".intercalate lines.toList ++ s!"\ngoal {num.getD goal 0}\n"

/-- symbcheck's answer: `valid` (no model; LRAT checked), `invalid` (a model of the negated goal,
checked), `unknown` (limit, or a proof or model that did not check), `error`; with the CNF size. -/
inductive Answer where
  | valid (clauses : Nat)
  | invalid (env : Nat → Nat) (clauses : Nat)
  | unknown (clauses : Nat) (why : String)
  | error (msg : String)

/-- Lean's LRAT checker on CaDiCaL's proof, trimmed first (delegated to `AIRLean.Symb.checkProof`). -/
def checkProof (cnf : CNF Nat) (proof : ByteArray) : Bool :=
  AIRLean.Symb.checkProof cnf proof true

/-- `symbcheck`'s `solve` on a formula in-process, returning timing info and an async LRAT task. -/
def solveProg (cadical : String) (timeout conflicts : Nat) (p : Prog) :
    IO (Answer × String × Option (Task Bool)) := do
  unless p.wf do return (.error "not well formed", "", none)
  let t0 ← IO.monoMsNow
  let pd := p.withDivFacts
  let ent := (pd.encodeS pd.simp).bitblast
  let cnf := AIG.toCNF ent.relabelNat
  let rmQuiet (path : System.FilePath) : IO Unit := try IO.FS.removeFile path catch _ => pure ()
  let (h, cnfPath) ← IO.FS.createTempFile
  try
    h.putStr cnf.dimacs; h.flush
    let t1 ← IO.monoMsNow
    let (h2, lratPath) ← IO.FS.createTempFile
    try
      h2.flush
      let out ← IO.Process.output { cmd := cadical, args := #[cnfPath.toString,
        lratPath.toString, "--lrat", "--binary=true", "-q", "-t", toString timeout, "--shrink=0",
        "-c", toString conflicts] }
      let t2 ← IO.monoMsNow
      let times := s!"blast={t1 - t0} sat={t2 - t1} clauses={cnf.clauses.size}"
      match out.exitCode with
      | 20 =>
        let proof ← IO.FS.readBinFile lratPath
        return (.valid cnf.clauses.size, times, some (Task.spawn (prio := .dedicated) fun _ => checkProof cnf proof))
      | 10 =>
        let env := modelVars p.nodes ent (parseModel out.stdout)
        if p.goalBit env then return (.unknown 0 "model does not falsify the goal", times, none)
        return (.invalid env cnf.clauses.size, times, none)
      | 0 => return (.unknown cnf.clauses.size "limit", times, none)
      | c => return (.error s!"cadical exit {c}: {out.stderr.take 200}", times, none)
    finally rmQuiet lratPath
  finally rmQuiet cnfPath

/-! ## Python's `random.Random(seed).shuffle` -/

structure MT where
  mt : Array UInt32
  i : Nat

def MT.initGenrand (s : UInt32) : Array UInt32 := Id.run do
  let mut mt := (Array.replicate 624 (0 : UInt32)).set! 0 s
  for i in [1:624] do
    let p := mt[i - 1]!
    mt := mt.set! i ((1812433253 : UInt32) * (p ^^^ (p >>> 30)) + i.toUInt32)
  return mt

/-- `random.seed(n)` for a seed below 2^32 (`init_by_array([n])`). -/
def MT.seed (n : UInt32) : MT := Id.run do
  let mut mt := MT.initGenrand 19650218
  let mut i := 1
  for (iters, mulC, isAdd) in [(624, (1664525 : UInt32), true), (623, (1566083941 : UInt32), false)] do
    for _ in [0:iters] do
      let p := mt[i - 1]!
      let mixed := mt[i]! ^^^ ((p ^^^ (p >>> 30)) * mulC)
      mt := mt.set! i (if isAdd then mixed + n else mixed - i.toUInt32)
      i := i + 1
      if i ≥ 624 then mt := mt.set! 0 mt[623]!; i := 1
  return { mt := mt.set! 0 0x80000000, i := 624 }

def MT.next (g : MT) : UInt32 × MT := Id.run do
  let mut mt := g.mt
  let mut i := g.i
  if i ≥ 624 then
    for k in [0:624] do
      let y := (mt[k]! &&& 0x80000000) ||| (mt[(k + 1) % 624]! &&& 0x7fffffff)
      let v := mt[(k + 397) % 624]! ^^^ (y >>> 1)
      mt := mt.set! k (if y &&& 1 == 1 then v ^^^ 0x9908b0df else v)
    i := 0
  let mut y := mt[i]!
  y := y ^^^ (y >>> 11)
  y := y ^^^ ((y <<< 7) &&& 0x9d2c5680)
  y := y ^^^ ((y <<< 15) &&& 0xefc60000)
  return (y ^^^ (y >>> 18), { mt, i := i + 1 })

/-- `random.Random(seed).shuffle(xs)` (lists shorter than 2^32). -/
def shuffle {α} (seed : UInt32) (xs : Array α) : Array α := Id.run do
  let mut g := MT.seed seed
  let mut xs := xs
  for k in [0:xs.size - 1] do
    let i := xs.size - 1 - k
    let bound := i + 1
    let bits := bound.log2 + 1
    let mut r := bound
    while r ≥ bound do
      let (v, g') := g.next; g := g'
      r := (v >>> (32 - bits).toUInt32).toNat
    xs := xs.swapIfInBounds i r
  return xs

-- Python 3.12: `[random.Random(1).getrandbits(32) for _ in range(3)]`,
-- `random.Random(2).shuffle(x := list(range(10)))`
#guard (let (a, g) := (MT.seed 1).next; let (b, g) := g.next; [a, b, (g.next).1]) ==
  [577090037, 2444712010, 3639700191]
#guard shuffle 2 (Array.range 10) == #[5, 9, 3, 4, 6, 7, 2, 8, 1, 0]

end AIRLean.OvfSearch
