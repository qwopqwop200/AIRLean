import AIRLean.Prove.Goal
import AIRLean.Prove.Equiv
import AIRLean.Prove.Prune
import AIRLean.Rec.Sha256
import AIRLean.Symb.DivFact
import AIRLean.IR.Parse
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

namespace AIRLean.Cmd.ProveCheck

/-!
`lake exe airlean-bin proveCheck SPEC KERNEL.ll [--equiv KERNEL2.ll] [--kernel2 NAME]
[--uncompared NAME] [--cadical PATH] [--timeout S] [--conflicts N] [--samples N] [--seed N]
[--jobs N] [--slice|--no-slice] [--only PAT] [--fc INDEX=HEX] [--cert DIR] [--check-cert DIR]
[--cache-dir DIR] [--max-steps N] [--max-unroll K]`: prove mode (docs/analyses.md).

Decides whether the kernel of `KERNEL.ll` (AIR text) meets the specification `SPEC` for every
content of its input buffers under every schedule, in the semantics of `AIRLean.Sem`, and prints
one JSON object:

* `proved`: the goal `requires → obligations ∧ ensures` over the symbolic evaluation of the
  launch (`Prove.symLaunch`) is valid: CaDiCaL found its negation unsatisfiable and Lean's
  verified LRAT checker accepted the proof (`Symb.holds_of_check_simp`). With `--cert DIR` the
  CNF (DIMACS, `DIR/formula.cnf`) and CaDiCaL's binary LRAT proof of it (`DIR/proof.lrat`) are
  saved; `--check-cert DIR` derives the formula and its CNF again and checks the saved proof on
  it (the saved CNF is for external checkers and is not read).
* `refuted`: inputs on which the concrete semantics (`Prove.concreteRun`) faults or ends with
  memory that breaks an `ensure`, while every `require` holds. They come from `--samples` random
  inputs or from the solver's model, and are always confirmed by the concrete run. A kernel the
  symbolic evaluation does not model is still run on the random inputs (`symbolic` says why it
  is not proved).
* `unknown`: an unsupported construct, a race the check cannot exclude, a time limit, a model
  the concrete run does not confirm, or a disagreement between the symbolic evaluation and the
  concrete runs (each sample compares every byte of every buffer).
-/

open Lean (Json)
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Prove Std.Tactic.BVDecide Std.Sat
open AIRLean.Sem.Group (Loc)

namespace ProveCheck

structure Opts where
  spec : String := ""
  air : String := ""
  cadical : String := "cadical"
  timeout : Nat := 60
  conflicts : Option Nat := none
  samples : Nat := 16
  seed : Nat := 1
  cert : Option String := none
  checkCert : Option String := none
  maxSteps : Nat := 100000
  maxUnroll : Nat := 32
  jobs : Nat := 4
  slice : Option Bool := none
  only : List String := []
  fcs : List String := []
  cacheDir : Option String := none
  equiv : Option String := none
  kernel2 : Option String := none
  uncompared : List String := []

def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexBytes (s : String) : Option ByteArray := do
  let cs := s.toList
  if cs.length % 2 != 0 then none
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | h :: l :: rest, acc => do
      let hi ← hexNibble h
      let lo ← hexNibble l
      go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
    | _, _ => none
  go cs .empty

def parseFcs (specs : List String) : Except String (Std.HashMap Nat ByteArray) := do
  let mut out : Std.HashMap Nat ByteArray := {}
  for sp in specs do
    match sp.splitOn "=" with
    | [idxS, hexS] =>
      let some idx := idxS.toNat? | throw s!"bad --fc {sp}: expected INDEX=HEX"
      let some bs := parseHexBytes hexS | throw s!"bad --fc {sp}: invalid hex bytes"
      out := out.insert idx bs
    | _ => throw s!"bad --fc {sp}: expected INDEX=HEX"
  pure out

abbrev M := ExceptT Json IO

def result (status : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("status", Json.str status) :: fields)

def unknown {α : Type} (why : String) (fields : List (String × Json) := []) : M α :=
  throw (result "unknown" (("reason", Json.str why) :: fields))

/-! ## Inputs -/

/-- xorshift64 -/
def rnd (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- Contents of the free buffers for sample `k`: random bytes, or small element values (indices
in range, small counts). -/
def sampleInputs (c : Ctx) (seed k : Nat) : Std.HashMap Nat ByteArray := Id.run do
  let mut s : UInt64 := UInt64.ofNat (seed * 1000003 + k * 7919 + 1)
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b, _, al) in c.setup.bufAt do
    if b.fixed.isSome then continue
    let mut d : ByteArray := .empty
    for _ in [0:b.count] do
      s := rnd s
      let v : UInt64 := match k % 3, b.ty with
        | 0, _ => s
        | 1, .flt kind => (Float.itof false 64 kind (s % 16)).bits
        | 1, _ => s % (2 * b.count.toUInt64 + 2)
        | _, .flt kind => (Float.itof true 64 kind ((s % 9) - 4)).bits
        | _, _ => s % 4
      for i in [0:b.ty.size] do
        d := d.push (v >>> (8 * i).toUInt64).toUInt8
    out := out.insert al d
  out

/-- Buffer contents from a solver model: the input bytes it gives, zero elsewhere. -/
def modelInputs (c : Ctx) (d : Dag) (env : Nat → Nat) : Std.HashMap Nat ByteArray := Id.run do
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b, _, al) in c.setup.bufAt do
    if b.fixed.isSome then continue
    out := out.insert al (zeros (b.count * b.ty.size))
  for (k, l) in d.inputs.toList do
    match out.get? l.alloc with
    | some bs => if l.off < bs.size then out := out.insert l.alloc (bs.set! l.off (env k).toUInt8)
    | none => pure ()
  out

def bufJson (c : Ctx) (m : Mem) : Json :=
  Json.mkObj (c.setup.bufAt.toList.map fun (b, _, al) =>
    (b.name, Json.mkObj [("slot", b.slot), ("type", b.ty.name),
      ("hex", Group.hex ((m.get? al).map (·.data) |>.getD .empty))]))

/-! ## Concrete runs -/

/-- What a concrete run on inputs `data` shows. -/
inductive Shown where
  /-- The kernel breaks the spec on these inputs. -/
  | cex (j : Json)
  | fine
  /-- The run says nothing (a `require` fails, an unsupported operation, undef). -/
  | nothing
  /-- The symbolic evaluation disagrees with the run. -/
  | disagree (why : String)

def failedConds (cs : Array Cond) (vs : Array (Option Bool)) : Json :=
  Json.arr ((cs.zip vs).filterMap fun (c, v) => if v == some false then some (Json.str c.text) else none)

/-- What the concrete run on `m0` (every `require` holding) shows about the spec: a fault, or
an `ensure` broken by its final memory (`none`: it meets the spec, or says nothing). `broken`:
the symbolic obligations the inputs break, reported with a fault. -/
def cexOf (c : Ctx) (m0 : Mem) (r : CEnd) (origin : String) (broken : Array String) :
    Except String (Option Json) := do
  match r with
  | .other _ => pure none
  | .fault why =>
    pure (some (Json.mkObj [("kind", "fault"), ("fault", why), ("origin", origin),
      ("inputs", bufJson c m0), ("obligations", Json.arr (broken.map Json.str))]))
  | .ok m1 undef =>
    if undef then return none
    let ens ← c.condsC m0 m1 c.spec.ensures true
    if ens.all (· == some true) then return none
    pure (some (Json.mkObj [("kind", "wrong result"), ("origin", origin),
      ("failed", failedConds c.spec.ensures ens), ("inputs", bufJson c m0),
      ("outputs", bufJson c m1)]))

/-- Do the inputs of `m0` meet every `require`? -/
def reqsHold (c : Ctx) (m0 : Mem) : Except String Bool := do
  pure ((← c.condsC m0 m0 c.spec.requires false).all (· == some true))

def runOn (c : Ctx) (s : Sym) (data : Std.HashMap Nat ByteArray) (origin : String) :
    Except String (Bool × Shown) := do
  let m0 ← withInputs c data
  let vals := s.dag.evalC m0
  let oblOk := s.res.obls.all fun (o, _) => argNat vals 1 o == 1
  let reqOk ← reqsHold c m0
  let r := concreteRun c m0
  match r with
  | .other why =>
    -- the budget or an operation the semantics does not support: when every obligation holds,
    -- the symbolic evaluation claimed a run the semantics does not make
    if oblOk then return (reqOk, .disagree s!"the concrete run stops ({why}), every obligation holds")
    return (reqOk, .nothing)
  | .fault why =>
    if oblOk then return (reqOk, .disagree s!"the concrete run faults ({why}), every obligation holds")
  | .ok m1 _ =>
    if oblOk && !s.res.stuck then
      for i in [0:c.setup.mem.allocs.size] do
        let a := c.setup.mem.allocs[i]!
        if a.kind == .threadgroup then continue
        for off in [0:a.data.size] do
          let l : Loc := { space := a.as, alloc := firstId + i, off }
          let want := match s.res.mem.get? l with
            | some x => argNat vals 8 x
            | none => memByte m0 l
          if want != memByte m1 l then
            return (reqOk, .disagree s!"byte {off} of {a.name}: symbolic {want}, concrete {memByte m1 l}")
  if !reqOk then return (reqOk, .nothing)
  let broken := (s.res.obls.filterMap fun (o, w) =>
    if argNat vals 1 o == 1 then none else some w).toList.eraseDups.toArray
  if broken.contains udivCondWhy then return (reqOk, .nothing)
  match ← cexOf c m0 r origin broken with
  | some j => pure (reqOk, .cex j)
  | none => pure (reqOk, if r matches .ok .. then .fine else .nothing)

/-- A kernel the symbolic evaluation does not model: the first of `--samples` random inputs on
which the concrete semantics faults or breaks an `ensure` while every `require` holds. -/
def witness (o : Opts) (c : Ctx) : Except String (Option Json) := do
  for k in [0:o.samples] do
    let m0 ← withInputs c (sampleInputs c o.seed k)
    if !(← reqsHold c m0) then continue
    if let some j ← cexOf c m0 (concreteRun c m0) s!"sample {k}" #[] then return some j
  pure none

/-! ## Solving -/

/-- Lean's verified LRAT checker (`LRAT.check`, the hypothesis of `holds_of_check_simp`) on a
proof, trimmed first (trimming is untrusted: the trimmed proof is what is checked). -/
def proofSteps (proof : ByteArray) : Option (Array LRAT.IntAction) :=
  match LRAT.parseLRATProof proof with
  | .ok steps => some ((Lean.Meta.Tactic.BVDecide.LRAT.trim steps).toOption.getD steps)
  | .error _ => none

/-- `proved` rests on this check (`Prove.proveOKSym`, the hypothesis of `Prove.prove_sound`). -/
def certified (s : Sym) (proof : ByteArray) : Bool :=
  match proofSteps proof with
  | some steps => proveOKSym s steps
  | none => false

/-- Check one slice proof (`checkGoalArg`, used inside `Prove.proveOKSliced`). -/
def certifiedSlice (nodes : Array Node) (g : Arg) (proof : ByteArray) : Option (Array LRAT.IntAction) :=
  match proofSteps proof with
  | some steps => if checkGoalArg nodes g steps then some steps else none
  | none => none

inductive Sat where
  | constTrue (blastMs : Nat)
  | valid (cnf : String) (proof : ByteArray) (steps : Array LRAT.IntAction)
      (clauses : Nat) (cached : Bool) (times : List (String × Json))
  | model (env : Nat → Nat)
  | unknown (why : String)

/-- Write a verified LRAT proof to the untrusted local cache atomically (best-effort). -/
def writeCacheAtomic (dir : String) (cp : System.FilePath) (proof : ByteArray) : IO Unit := do
  let n ← IO.monoNanosNow
  let tmp : System.FilePath := s!"{cp}.tmp.{n}"
  try
    IO.FS.createDirAll dir
    IO.FS.writeBinFile tmp proof
    IO.FS.rename tmp cp
  catch _ =>
    try IO.FS.removeFile tmp catch _ => pure ()

/-- Remove stale certificate files (`formula.cnf`, `proof.lrat`, and `slices/`) before writing
a fresh certificate into `dir`, so an older run cannot shadow a new one. -/
def pruneCertDir (dir : String) : IO Unit := do
  let rmFile (p : System.FilePath) : IO Unit := do
    try
      if ← p.pathExists then IO.FS.removeFile p
    catch _ => pure ()
  rmFile (dir ++ "/formula.cnf")
  rmFile (dir ++ "/proof.lrat")
  let slicesDir : System.FilePath := dir ++ "/slices"
  try
    if ← slicesDir.pathExists then IO.FS.removeDirAll slicesDir
  catch _ => pure ()

/-- Simplify, bitblast once, check the optional untrusted LRAT cache (always re-running Lean's
verified `LRAT.check`), and otherwise invoke CaDiCaL and verify its LRAT proof once. -/
def solve (o : Opts) (p : Prog) : IO Sat := do
  let t0 ← IO.monoMsNow
  let pf := p.withDivFacts
  let st := pf.simp
  if let .imm v := pf.goal.rep st.reps then
    if v % 2 == 1 then
      -- When `--cert` is not requested, short-circuit without bitblasting or invoking CaDiCaL.
      -- When `--cert` IS requested, emit DIMACS + LRAT proof for external checkers.
      if o.cert.isNone then
        let t1 ← IO.monoMsNow
        return .constTrue (t1 - t0)
    else
      return .model (fun _ => 0)
  let bb := (pf.encodeS st).bitblast
  let cnf := AIG.toCNF bb.relabelNat
  let text := cnf.dimacs
  let t1 ← IO.monoMsNow
  let cachePath? : Option System.FilePath := o.cacheDir.map fun dir =>
    let key := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash text.toUTF8)
    System.FilePath.mk s!"{dir}/{key}.lrat"
  if let some cp := cachePath? then
    if ← cp.pathExists then
      let cached? ← try some <$> IO.FS.readBinFile cp catch _ => pure none
      if let some cproof := cached? then
        let tC0 ← IO.monoMsNow
        let steps? ← IO.lazyPure fun _ =>
          match proofSteps cproof with
          | some steps => if LRAT.check steps cnf then some steps else none
          | none => none
        let tC1 ← IO.monoMsNow
        if let some steps := steps? then
          return .valid text cproof steps cnf.clauses.size true
            [("blast_ms", ((t1 - t0 : Nat) : Json)), ("sat_ms", (0 : Json)),
             ("check_ms", ((tC1 - tC0 : Nat) : Json)), ("clauses", (cnf.clauses.size : Json)),
             ("proof_bytes", (cproof.size : Json)), ("cache_hits", (1 : Json))]
  let rmQuiet (path : System.FilePath) : IO Unit :=
    try IO.FS.removeFile path catch _ => pure ()
  let (h, cnfPath) ← IO.FS.createTempFile
  try
    h.putStr text
    h.flush
    let (h2, lratPath) ← IO.FS.createTempFile
    try
      h2.flush
      let tS0 ← IO.monoMsNow
      let mut cadArgs : Array String := #[cnfPath.toString,
        lratPath.toString, "--lrat", "--binary=true", "-q", "-t", toString o.timeout, "--shrink=0"]
      if let some cLim := o.conflicts then
        cadArgs := cadArgs ++ #["-c", toString cLim]
      let out ← IO.Process.output { cmd := o.cadical, args := cadArgs }
      let tS1 ← IO.monoMsNow
      match out.exitCode with
      | 20 =>
        let proof ← IO.FS.readBinFile lratPath
        let steps? ← IO.lazyPure fun _ =>
          match proofSteps proof with
          | some steps => if LRAT.check steps cnf then some steps else none
          | none => none
        let t3 ← IO.monoMsNow
        let some steps := steps? | return .unknown "the LRAT proof was rejected"
        if let (some dir, some cp) := (o.cacheDir, cachePath?) then
          writeCacheAtomic dir cp proof
        return .valid text proof steps cnf.clauses.size false
          [("blast_ms", ((t1 - t0 : Nat) : Json)),
           ("sat_ms", ((tS1 - tS0 : Nat) : Json)), ("check_ms", ((t3 - tS1 : Nat) : Json)),
           ("clauses", (cnf.clauses.size : Json)), ("proof_bytes", (proof.size : Json)),
           ("cache_hits", (0 : Json))]
      | 10 => return .model (modelVars pf.nodes bb (parseModel out.stdout))
      | 0 =>
        let msg := if o.conflicts.isSome then "solver conflict or time limit" else "solver time limit"
        return .unknown msg
      | c => return .unknown s!"cadical exit {c}: {out.stderr.take 200}"
    finally
      rmQuiet lratPath
  finally
    rmQuiet cnfPath

inductive SliceOut where
  | constTrue (ms : Nat)
  | valid (cnf : String) (proof : ByteArray) (steps : Array LRAT.IntAction)
      (clauses : Nat) (proofBytes : Nat) (cached : Bool) (ms : Nat)
  | model (old : Array Nat) (env : Nat → Nat) (ms : Nat)
  | unknown (why : String) (ms : Nat)

/-- Solve and verify one pruned slice goal once (with `withDivFacts`, `simp` `.imm 1` short-circuit,
and optional untrusted LRAT cache), returning a checked LRAT step array or a counterexample model. -/
def solveOneSlice (o : Opts) (nodes : Array Node) (g : Arg) : IO SliceOut := do
  let t0 ← IO.monoMsNow
  let (pk, oldk) := prune nodes g
  unless pk.wf do
    let t1 ← IO.monoMsNow
    return .unknown "internal: a sliced formula is not well formed" (t1 - t0)
  if let .imm v := pk.goal then
    let t1 ← IO.monoMsNow
    if v % 2 == 1 then return .constTrue (t1 - t0)
    else return .model oldk (fun _ => 0) (t1 - t0)
  match ← solve o pk with
  | .constTrue _ =>
    let t1 ← IO.monoMsNow
    return .constTrue (t1 - t0)
  | .valid cnf proof steps clauses cached _ =>
    let t1 ← IO.monoMsNow
    return .valid cnf proof steps clauses proof.size cached (t1 - t0)
  | .model env =>
    let t1 ← IO.monoMsNow
    return .model oldk env (t1 - t0)
  | .unknown why =>
    let t1 ← IO.monoMsNow
    return .unknown why (t1 - t0)

/-- Solve the selected slice indices `idxs` in parallel batches of `max 1 o.jobs` using `IO.asTask`. -/
def solveSliceIndicesRaw (o : Opts) (nodes : Array Node) (goals : Array Arg) (idxs : Array Nat) :
    IO (Array (Nat × SliceOut)) := do
  let n := idxs.size
  let batch := max 1 o.jobs
  let mut outs : Array (Nat × SliceOut) := Array.mkEmpty n
  let mut i := 0
  while i < n do
    let hi := min n (i + batch)
    let mut tasks : Array (Nat × Task (Except IO.Error SliceOut)) := Array.mkEmpty (hi - i)
    for j in [i:hi] do
      let k := idxs[j]!
      let g := goals[k]!
      tasks := tasks.push (k, ← IO.asTask (solveOneSlice o nodes g))
    let mut stop := false
    let mut err? : Option IO.Error := none
    for (k, t) in tasks do
      match t.get with
      | .ok r =>
        outs := outs.push (k, r)
        match r with
        | .model .. | .unknown .. => stop := true
        | _ => pure ()
      | .error e =>
        if err?.isNone then err? := some e
        stop := true
    if let some e := err? then throw e
    if stop then break
    i := hi
  pure outs

def solveSliceIndices (o : Opts) (s : Sym) (idxs : Array Nat) : IO (Array (Nat × SliceOut)) :=
  solveSliceIndicesRaw o s.dag.nodes s.sliceGoals idxs

def sliceLabelRaw (labels : Array String) (k : Nat) : String :=
  labels.getD k s!"slice[{k}]"

def sliceLabel (s : Sym) (k : Nat) : String :=
  sliceLabelRaw s.sliceLabels k

def sliceDetailJsonRaw (labels : Array String) (k : Nat) (out : SliceOut) : Json :=
  let lbl := sliceLabelRaw labels k
  match out with
  | .constTrue ms =>
    Json.mkObj [("index", (k : Json)), ("label", Json.str lbl), ("status", Json.str "trivial"),
      ("ms", (ms : Json)), ("cached", Json.bool false), ("clauses", (0 : Json))]
  | .valid _ _ _ clauses _ cached ms =>
    Json.mkObj [("index", (k : Json)), ("label", Json.str lbl), ("status", Json.str "valid"),
      ("ms", (ms : Json)), ("cached", Json.bool cached), ("clauses", (clauses : Json))]
  | .model _ _ ms =>
    Json.mkObj [("index", (k : Json)), ("label", Json.str lbl), ("status", Json.str "counterexample"),
      ("ms", (ms : Json)), ("cached", Json.bool false), ("clauses", (0 : Json))]
  | .unknown why ms =>
    Json.mkObj [("index", (k : Json)), ("label", Json.str lbl), ("status", Json.str "unknown"),
      ("reason", Json.str why), ("ms", (ms : Json)), ("cached", Json.bool false), ("clauses", (0 : Json))]

def sliceDetailJson (s : Sym) (k : Nat) (out : SliceOut) : Json :=
  sliceDetailJsonRaw s.sliceLabels k out

def containsSubstr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

def matchOnlyRaw (o : Opts) (nGoals : Nat) (labels : Array String) : Array Nat := Id.run do
  let mut idxs : Array Nat := #[]
  for k in [0:nGoals] do
    let lbl := sliceLabelRaw labels k
    let kStr := toString k
    if o.only.any fun pat => !pat.isEmpty && (pat == kStr || containsSubstr lbl pat) then
      idxs := idxs.push k
  idxs

def matchOnly (o : Opts) (s : Sym) : Array Nat :=
  matchOnlyRaw o s.sliceGoals.size s.sliceLabels

def modelCheck (c : Ctx) (s : Sym) (old : Array Nat) (env : Nat → Nat)
    (base : List (String × Json)) (times : List (String × Json) → Json) : M Json := do
  let envOld : Std.HashMap Nat Nat := (List.range old.size).foldl
    (fun m k => m.insert old[k]! (env k)) {}
  match runOn c s (modelInputs c s.dag (envOld.getD · 0)) "solver" with
  | .ok (_, .cex j) => return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
  | .ok _ => unknown "the solver's counterexample is not confirmed by the concrete semantics (float operations are unknowns of the formula)" base
  | .error e => unknown e base

/-- Check whether `¬requires` is valid (meaning the `require` preconditions are unsatisfiable and
the proof is vacuous). Called only when no concrete sample passed `requires`. -/
def checkVacuousRaw (o : Opts) (dag : Dag) (reqs : Array Arg) : IO (Option Bool) := do
  if reqs.isEmpty then return some false
  let (d1, pre) := dag.all reqs.toList
  let (d2, negPre) := d1.not1 pre
  let (pv, _) := prune d2.nodes negPre
  unless pv.wf do return none
  if let .imm v := pv.goal then
    return some (v % 2 == 1)
  match ← solve { o with timeout := min 10 o.timeout, cacheDir := none, cert := none } pv with
  | .constTrue _ | .valid .. => return some true
  | .model .. => return some false
  | .unknown .. => return none

def vacuityFieldsRaw (o : Opts) (dag : Dag) (reqs : Array Arg) (samplesPassedReq : Nat) :
    IO (List (String × Json)) := do
  if reqs.isEmpty || samplesPassedReq > 0 then
    return [("vacuous", Json.bool false)]
  match ← checkVacuousRaw o dag reqs with
  | some true =>
    return [("vacuous", Json.bool true),
      ("warning", Json.str "precondition (requires) is unsatisfiable; proof is vacuous")]
  | some false => return [("vacuous", Json.bool false)]
  | none => return []

def vacuityFields (o : Opts) (s : Sym) (samplesPassedReq : Nat) : IO (List (String × Json)) :=
  vacuityFieldsRaw o s.dag s.reqs samplesPassedReq

/-! ## Equivalence mode (`--equiv`) -/

def certifiedEquiv (s : EquivSym) (proof : ByteArray) : Bool :=
  match proofSteps proof with
  | some steps => proveEquivOKSym s steps
  | none => false

def checkSymConcrete (c : Ctx) (m0 : Mem) (vals : Array PBV) (res : GRes) (r : CEnd) (tag : String) :
    Option String := Id.run do
  let oblOk := res.obls.all fun (o, _) => argNat vals 1 o == 1
  match r with
  | .other why =>
    if oblOk then return some s!"{tag}: concrete run stops ({why}), every obligation holds"
    return none
  | .fault why =>
    if oblOk then return some s!"{tag}: concrete run faults ({why}), every obligation holds"
    return none
  | .ok m1 _ =>
    if oblOk && !res.stuck then
      for i in [0:c.setup.mem.allocs.size] do
        let a := c.setup.mem.allocs[i]!
        if a.kind == .threadgroup then continue
        for off in [0:a.data.size] do
          let l : Loc := { space := a.as, alloc := firstId + i, off }
          let want := match res.mem.get? l with
            | some x => argNat vals 8 x
            | none => memByte m0 l
          if want != memByte m1 l then
            return some s!"{tag}: byte {off} of {a.name}: symbolic {want}, concrete {memByte m1 l}"
    return none

def remapInputs (c1 c2 : Ctx) (data1 : Std.HashMap Nat ByteArray) : Std.HashMap Nat ByteArray := Id.run do
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b1, _, al1) in c1.setup.bufAt do
    if let some bs := data1.get? al1 then
      if let some (_, _, al2) := findBufByName c2 b1.name then
        out := out.insert al2 bs
  out

def equivMemByte (c1 : Ctx) (base : Nat) (m0 : Mem) (l : Loc) : Nat :=
  if base ≤ l.alloc then
    match c1.setup.bufAt[l.alloc - base]? with
    | some (_, _, al1) => memByte m0 { l with alloc := al1 }
    | none => 0
  else memByte m0 l

def evalCEquiv (c1 : Ctx) (s : EquivSym) (m0 : Mem) : Array PBV := Id.run do
  let mut vals : Array PBV := Array.mkEmpty s.dag.nodes.size
  for k in [0:s.dag.nodes.size] do
    let n := s.dag.nodes[k]!
    let get := getA vals
    let v : PBV := match n.op with
      | .var =>
        match s.dag.inputs.get? k, s.dag.opq.get? k with
        | some l, _ => ⟨BitVec.ofNat n.w (equivMemByte c1 s.canonBase m0 l)⟩
        | none, some o =>
          let x := (n.a.val get (o.argWidth 0)).toNat
          let y := (n.b.val get (o.argWidth 1)).toNat
          let z := (n.c.val get (o.argWidth 2)).toNat
          ⟨BitVec.ofNat n.w (o.eval (UInt64.ofNat x) (UInt64.ofNat y) (UInt64.ofNat z)).toNat⟩
        | none, none => ⟨BitVec.ofNat n.w 0⟩
      | _ => ⟨n.sem k (fun _ => 0) get⟩
    vals := vals.push v
  vals

def modelInputsEquiv (c1 : Ctx) (s : EquivSym) (env : Nat → Nat) : Std.HashMap Nat ByteArray := Id.run do
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b, _, al) in c1.setup.bufAt do
    if b.fixed.isSome then continue
    out := out.insert al (zeros (b.count * b.ty.size))
  for (k, l) in s.dag.inputs.toList do
    let al := if s.canonBase ≤ l.alloc then
      match c1.setup.bufAt[l.alloc - s.canonBase]? with
      | some (_, _, al1) => al1
      | none => l.alloc
    else l.alloc
    match out.get? al with
    | some bs => if l.off < bs.size then out := out.insert al (bs.set! l.off (env k).toUInt8)
    | none => pure ()
  out

def diffBuffers (c1 c2 : Ctx) (uncompared : List String) (m1 m2 : Mem) : Array String := Id.run do
  let mut out : Array String := #[]
  for (b1, as1, al1) in c1.setup.bufAt do
    if !comparedBuf uncompared b1 then continue
    let some (_, as2, al2) := findBufByName c2 b1.name | continue
    let n := b1.count * b1.ty.size
    let mut bad := false
    for off in [0:n] do
      let l1 : Loc := { space := as1, alloc := al1, off }
      let l2 : Loc := { space := as2, alloc := al2, off }
      if memByte m1 l1 != memByte m2 l2 then
        bad := true
        break
    if bad then out := out.push b1.name
  out

def cexOfEquiv (c1 c2 : Ctx) (uncompared : List String) (m0 : Mem) (r1 r2 : CEnd)
    (origin : String) (broken : Array String) : Option Json :=
  match r1, r2 with
  | .fault w, _ =>
    some (Json.mkObj [("kind", "fault"), ("fault", s!"kernel1: {w}"), ("origin", origin),
      ("inputs", bufJson c1 m0), ("obligations", Json.arr (broken.map Json.str))])
  | _, .fault w =>
    some (Json.mkObj [("kind", "fault"), ("fault", s!"kernel2: {w}"), ("origin", origin),
      ("inputs", bufJson c1 m0), ("obligations", Json.arr (broken.map Json.str))])
  | .ok m1 u1, .ok m2 u2 =>
    if u1 || u2 then none
    else
      let diffs := diffBuffers c1 c2 uncompared m1 m2
      if diffs.isEmpty then none
      else
        some (Json.mkObj [("kind", "equiv-mismatch"), ("origin", origin),
          ("diff_buffers", Json.arr (diffs.map Json.str)),
          ("inputs", bufJson c1 m0), ("outputs1", bufJson c1 m1), ("outputs2", bufJson c2 m2)])
  | _, _ => none

def runOnEquiv (c1 c2 : Ctx) (uncompared : List String) (s : EquivSym)
    (data : Std.HashMap Nat ByteArray) (origin : String) :
    Except String (Bool × Shown) := do
  let m0_1 ← withInputs c1 data
  let m0_2 ← withInputs c2 (remapInputs c1 c2 data)
  let vals := evalCEquiv c1 s m0_1
  let reqOk ← reqsHold c1 m0_1
  let r1 := concreteRun c1 m0_1
  let r2 := concreteRun c2 m0_2
  if let some why := checkSymConcrete c1 m0_1 vals s.res1 r1 "kernel1" then
    return (reqOk, .disagree why)
  if let some why := checkSymConcrete c2 m0_2 vals s.res2 r2 "kernel2" then
    return (reqOk, .disagree why)
  if !reqOk then return (reqOk, .nothing)
  let b1 := s.res1.obls.filterMap fun (o, w) => if argNat vals 1 o == 1 then none else some s!"kernel1: {w}"
  let b2 := s.res2.obls.filterMap fun (o, w) => if argNat vals 1 o == 1 then none else some s!"kernel2: {w}"
  let broken := (b1.toList ++ b2.toList).eraseDups.toArray
  if b1.any (· == s!"kernel1: {udivCondWhy}") || b2.any (· == s!"kernel2: {udivCondWhy}") then
    return (reqOk, .nothing)
  match cexOfEquiv c1 c2 uncompared m0_1 r1 r2 origin broken with
  | some j => pure (reqOk, .cex j)
  | none => pure (reqOk, if (r1 matches .ok ..) && (r2 matches .ok ..) then .fine else .nothing)

def witnessEquiv (o : Opts) (c1 c2 : Ctx) : Except String (Option Json) := do
  for k in [0:o.samples] do
    let data1 := sampleInputs c1 o.seed k
    let m0_1 ← withInputs c1 data1
    if !(← reqsHold c1 m0_1) then continue
    let m0_2 ← withInputs c2 (remapInputs c1 c2 data1)
    if let some j := cexOfEquiv c1 c2 o.uncompared m0_1 (concreteRun c1 m0_1) (concreteRun c2 m0_2) s!"sample {k}" #[] then
      return some j
  pure none

def modelCheckEquiv (c1 c2 : Ctx) (uncompared : List String) (s : EquivSym) (old : Array Nat)
    (env : Nat → Nat) (base : List (String × Json)) (times : List (String × Json) → Json) : M Json := do
  let envOld : Std.HashMap Nat Nat := (List.range old.size).foldl
    (fun m k => m.insert old[k]! (env k)) {}
  match runOnEquiv c1 c2 uncompared s (modelInputsEquiv c1 s (envOld.getD · 0)) "solver" with
  | .ok (_, .cex j) => return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
  | .ok _ => unknown "the solver's counterexample is not confirmed by the concrete semantics (float operations are unknowns of the formula)" base
  | .error e => unknown e base

def runEquiv (o : Opts) (air2 : String) : M Json := do
  let t0 ← IO.monoMsNow
  let fcs ← match parseFcs o.fcs with
    | .ok m => pure m
    | .error e => throw (result "error" [("reason", Json.str e)])
  let sp ← match parseSpec (← IO.FS.readFile o.spec) with
    | .ok s => pure s
    | .error e => throw (result "error" [("reason", Json.str s!"spec: {e}")])
  for u in o.uncompared do
    unless sp.bufs.any (·.name == u) do
      throw (result "error" [("reason", Json.str s!"unknown --uncompared buffer: {u}")])
  let mod1 ← match Parse.parseModule (← IO.FS.readBinFile o.air) with
    | .ok m => pure m
    | .error e => unknown s!"kernel1 parse error at line {e.line}: {e.msg}"
  let mod2 ← match Parse.parseModule (← IO.FS.readBinFile air2) with
    | .ok m => pure m
    | .error e => unknown s!"kernel2 parse error at line {e.line}: {e.msg}"
  let k2Name := o.kernel2.getD sp.kernel
  let sp2 : Spec := { sp with kernel := k2Name }
  let c1 ← match mkCtx sp mod1 o.maxSteps fcs o.maxUnroll with
    | .ok c => pure c
    | .error e => throw (result "error" [("reason", Json.str s!"kernel1: {e}")])
  let c2 ← match mkCtx sp2 mod2 o.maxSteps fcs o.maxUnroll with
    | .ok c => pure c
    | .error e => throw (result "error" [("reason", Json.str s!"kernel2: {e}")])
  unless equivLayoutOK c1 c2 do
    unknown "kernels have incompatible memory layouts (spec buffer bindings differ)"
      [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name)]
  let s ← if hasApproxUdiv c1.prog || hasApproxUdiv c2.prog then
      let e := "integer division subject to hardware constant-dividend anomaly"
      let fields := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name), ("symbolic", Json.str e)]
      match witnessEquiv o c1 c2 with
      | .ok (some j) => return result "refuted" (fields ++ [("counterexample", j)])
      | .ok none => unknown e fields
      | .error e' => unknown s!"{e}; {e'}" fields
    else match symEquiv c1 c2 o.uncompared with
    | .ok s => pure s
    | .error e =>
      if e.startsWith "spec: " then throw (result "error" [("reason", Json.str e)])
      let fields := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name), ("symbolic", Json.str e)]
      match witnessEquiv o c1 c2 with
      | .ok (some j) => return result "refuted" (fields ++ [("counterexample", j)])
      | .ok none => unknown e fields
      | .error e' => unknown s!"{e}; {e'}" fields
  let t1 ← IO.monoMsNow
  let base : List (String × Json) := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
    ("equiv", Json.bool true), ("out_bytes", (s.outLocs.size : Json)),
    ("dag_nodes", (s.dag.nodes.size : Json)),
    ("obligations", ((s.res1.obls.size + s.res2.obls.size : Nat) : Json))] ++
    (if o.uncompared.isEmpty then [] else [("uncompared", Json.arr (o.uncompared.toArray.map Json.str))])
  let mut eqCex : Option Json := none
  let mut samplesPassedReq : Nat := 0
  for k in [0:o.samples] do
    match runOnEquiv c1 c2 o.uncompared s (sampleInputs c1 o.seed k) s!"sample {k}" with
    | .ok (reqOk, .cex j) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
      if eqCex.isNone then eqCex := some j
    | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok (reqOk, _) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
    | .error e => unknown e base
  let base := base ++ [("samples_passed_req", (samplesPassedReq : Json))]
  let t2 ← IO.monoMsNow
  let times (more : List (String × Json)) : Json :=
    Json.mkObj ([("symbolic_ms", ((t1 - t0 : Nat) : Json)), ("samples_ms", ((t2 - t1 : Nat) : Json))] ++ more)
  if let some j := eqCex then
    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  let (p, old) := prune s.dag.nodes s.goal
  unless p.wf do unknown "internal: the formula is not well formed" base
  let base := base ++ [("formula_nodes", (p.nodes.size : Json))]
  if let .imm v := p.goal then
    if v % 2 == 1 && proveEquivOKSym s #[] then
      let cert ← match o.cert with
        | some dir =>
          IO.FS.createDirAll dir
          pruneCertDir dir
          pure (Json.str dir)
        | none =>
          match o.checkCert with
          | some dir =>
            unless ← (System.FilePath.mk dir).pathExists do
              unknown s!"certificate directory does not exist: {dir}" base
            pure (Json.str dir)
          | none => pure (Json.str "none: the goal is the constant true")
      let vac ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
      return result "proved" (base ++ vac ++ [("mode", Json.str "trivial"), ("certificate", cert),
        ("times", times [])])
  if let some dir := o.checkCert then
    unless ← (System.FilePath.mk dir).pathExists do
      unknown s!"certificate directory does not exist: {dir}" base
    let slicesDir : System.FilePath := dir ++ "/slices"
    if ← slicesDir.pathExists then
      let mut stepsArr : Array (Array LRAT.IntAction) := Array.mkEmpty s.sliceGoals.size
      for k in [0:s.sliceGoals.size] do
        let lp : System.FilePath := s!"{dir}/slices/{k}.lrat"
        if ← lp.pathExists then
          let raw ← IO.FS.readBinFile lp
          match proofSteps raw with
          | some st => stepsArr := stepsArr.push st
          | none => unknown s!"the certificate's slice {k} proof could not be parsed (rejected)" base
        else
          stepsArr := stepsArr.push #[]
      let ok ← (IO.lazyPure fun _ => proveEquivOKSliced s stepsArr : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ [("mode", Json.str "sliced"),
          ("slices", (s.sliceGoals.size : Json)), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the sliced certificate's proof was rejected" base
    else
      let lp : System.FilePath := dir ++ "/proof.lrat"
      let eqOk ← if ← lp.pathExists then
          let proof ← IO.FS.readBinFile lp
          (IO.lazyPure fun _ => certifiedEquiv s proof : IO Bool)
        else
          (IO.lazyPure fun _ => proveEquivOKSym s #[] : IO Bool)
      let t3 ← IO.monoMsNow
      if eqOk then
        return result "proved" (base ++ [("mode", Json.str "single"), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the certificate's proof was rejected" base
  unless proveEquivHeaderOK s do
    unknown "internal: symbolic DAG well-formedness check failed" base
  if !o.only.isEmpty then
    if o.cert.isSome || o.checkCert.isSome then
      throw (result "error" [("reason", Json.str "--only cannot be combined with --cert or --check-cert")])
    let sel := matchOnlyRaw o s.sliceGoals.size s.sliceLabels
    if sel.isEmpty then
      unknown "no slices matched --only" (base ++ [("total_slices", (s.sliceGoals.size : Json)),
        ("slice_labels", Json.arr (s.sliceLabels.map Json.str))])
    let tS0 ← IO.monoMsNow
    let outs ← solveSliceIndicesRaw o s.dag.nodes s.sliceGoals sel
    let tS1 ← IO.monoMsNow
    let details := Json.arr (outs.map fun (k, out) => sliceDetailJsonRaw s.sliceLabels k out)
    let withDet := base ++ [("slice_details", details), ("selected_slices", (sel.size : Json)),
      ("total_slices", (s.sliceGoals.size : Json)), ("partial", Json.bool true)]
    for (_, out) in outs do
      match out with
      | .model oldk env _ => return ← modelCheckEquiv c1 c2 o.uncompared s oldk env withDet times
      | .unknown why _ => unknown why withDet
      | _ => pure ()
    let totalClauses : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ cl _ _ _ => acc + cl | _ => acc) 0
    let totalBytes : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ pb _ _ => acc + pb | _ => acc) 0
    let cacheHits : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ _ true _ => acc + 1 | _ => acc) 0
    return result "partial" (withDet ++ [("mode", Json.str "only"),
      ("reason", Json.str s!"checked {sel.size} of {s.sliceGoals.size} slices (--only); not a full proof"),
      ("times", times [("sat_ms", ((tS1 - tS0 : Nat) : Json)),
        ("check_ms", (0 : Json)),
        ("clauses", (totalClauses : Json)), ("proof_bytes", (totalBytes : Json)),
        ("cache_hits", (cacheHits : Json))])])
  let useSlice := match o.slice with
    | some b => b && s.sliceGoals.size > 0
    | none => o.cert.isNone && s.sliceGoals.size > 1
  if useSlice then
    let tS0 ← IO.monoMsNow
    let allIdxs := Array.range s.sliceGoals.size
    let outs ← solveSliceIndicesRaw o s.dag.nodes s.sliceGoals allIdxs
    let tS1 ← IO.monoMsNow
    let details := Json.arr (outs.map fun (k, out) => sliceDetailJsonRaw s.sliceLabels k out)
    let withDet := base ++ [("slice_details", details)]
    for (_, out) in outs do
      match out with
      | .model oldk env _ => return ← modelCheckEquiv c1 c2 o.uncompared s oldk env withDet times
      | .unknown why _ => unknown why withDet
      | _ => pure ()
    if outs.size != s.sliceGoals.size then
      unknown "internal: incomplete slice results" withDet
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        pruneCertDir dir
        IO.FS.createDirAll (dir ++ "/slices")
        for (k, out) in outs do
          match out with
          | .valid cnf proof _ _ _ _ _ =>
            IO.FS.writeFile s!"{dir}/slices/{k}.cnf" cnf
            IO.FS.writeBinFile s!"{dir}/slices/{k}.lrat" proof
          | _ => pure ()
        pure (Json.str dir)
      | none => pure Json.null
    let totalClauses : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ cl _ _ _ => acc + cl | _ => acc) 0
    let totalBytes : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ pb _ _ => acc + pb | _ => acc) 0
    let cacheHits : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ _ true _ => acc + 1 | _ => acc) 0
    let vac ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
    return result "proved" (withDet ++ vac ++ [("mode", Json.str "sliced"),
      ("slices", (s.sliceGoals.size : Json)), ("certificate", cert),
      ("times", times [("sat_ms", ((tS1 - tS0 : Nat) : Json)),
        ("check_ms", (0 : Json)),
        ("clauses", (totalClauses : Json)), ("proof_bytes", (totalBytes : Json)),
        ("cache_hits", (cacheHits : Json))])])
  match ← solve o p with
  | .constTrue blastMs =>
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        pruneCertDir dir
        pure (Json.str dir)
      | none => pure (Json.str "none: the goal simplified to true")
    let vac ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
    return result "proved" (base ++ vac ++ [("mode", Json.str "trivial"), ("certificate", cert),
      ("times", times [("blast_ms", (blastMs : Json)), ("sat_ms", (0 : Json)),
        ("check_ms", (0 : Json)), ("clauses", (0 : Json)), ("proof_bytes", (0 : Json)),
        ("cache_hits", (0 : Json))])])
  | .valid cnf proof _ _ _ tm =>
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        pruneCertDir dir
        IO.FS.writeFile (dir ++ "/formula.cnf") cnf
        IO.FS.writeBinFile (dir ++ "/proof.lrat") proof
        pure (Json.str dir)
      | none => pure Json.null
    let vac ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
    return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", cert),
      ("times", times tm)])
  | .unknown why => unknown why base
  | .model env => modelCheckEquiv c1 c2 o.uncompared s old env base times

/-! ## Main -/

def run (o : Opts) : M Json := do
  let t0 ← IO.monoMsNow
  let fcs ← match parseFcs o.fcs with
    | .ok m => pure m
    | .error e => throw (result "error" [("reason", Json.str e)])
  let sp ← match parseSpec (← IO.FS.readFile o.spec) with
    | .ok s => pure s
    | .error e => throw (result "error" [("reason", Json.str s!"spec: {e}")])
  let mod ← match Parse.parseModule (← IO.FS.readBinFile o.air) with
    | .ok m => pure m
    | .error e => unknown s!"parse error at line {e.line}: {e.msg}"
  let c ← match mkCtx sp mod o.maxSteps fcs o.maxUnroll with
    | .ok c => pure c
    | .error e => throw (result "error" [("reason", Json.str e)])
  let s ← if hasApproxUdiv c.prog then
      let e := "integer division subject to hardware constant-dividend anomaly"
      let fields := [("kernel", Json.str sp.kernel), ("symbolic", Json.str e)]
      match witness o c with
      | .ok (some j) => return result "refuted" (fields ++ [("counterexample", j)])
      | .ok none => unknown e fields
      | .error e' => unknown s!"{e}; {e'}" fields
    else match symGoal c with
    | .ok s => pure s
    | .error e =>
      if e.startsWith "spec: " then throw (result "error" [("reason", Json.str e)])
      -- not modelled: the concrete runs may still show inputs on which the kernel breaks the spec
      let fields := [("kernel", Json.str sp.kernel), ("symbolic", Json.str e)]
      match witness o c with
      | .ok (some j) => return result "refuted" (fields ++ [("counterexample", j)])
      | .ok none => unknown e fields
      | .error e' => unknown s!"{e}; {e'}" fields
  let t1 ← IO.monoMsNow
  let base : List (String × Json) := [("kernel", Json.str sp.kernel),
    ("intervals", (s.res.intervals : Json)), ("dag_nodes", (s.dag.nodes.size : Json)),
    ("obligations", (s.res.obls.size : Json))]
  -- concrete samples: check the symbolic evaluation, look for a counterexample
  let mut cex : Option Json := none
  let mut samplesPassedReq : Nat := 0
  for k in [0:o.samples] do
    match runOn c s (sampleInputs c o.seed k) s!"sample {k}" with
    | .ok (reqOk, .cex j) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
      if cex.isNone then cex := some j
    | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok (reqOk, _) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
    | .error e => unknown e base
  let base := base ++ [("samples_passed_req", (samplesPassedReq : Json))]
  let t2 ← IO.monoMsNow
  let times (more : List (String × Json)) : Json :=
    Json.mkObj ([("symbolic_ms", ((t1 - t0 : Nat) : Json)), ("samples_ms", ((t2 - t1 : Nat) : Json))] ++ more)
  if let some j := cex then
    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  let (p, old) := prune s.dag.nodes s.goal
  unless p.wf do unknown "internal: the formula is not well formed" base
  let base := base ++ [("formula_nodes", (p.nodes.size : Json))]
  if let .imm v := p.goal then
    if v % 2 == 1 && proveOKSym s #[] then
      let cert ← match o.cert with
        | some dir =>
          IO.FS.createDirAll dir
          pruneCertDir dir
          pure (Json.str dir)
        | none =>
          match o.checkCert with
          | some dir =>
            unless ← (System.FilePath.mk dir).pathExists do
              unknown s!"certificate directory does not exist: {dir}" base
            pure (Json.str dir)
          | none => pure (Json.str "none: the goal is the constant true")
      let vac ← vacuityFields o s samplesPassedReq
      return result "proved" (base ++ vac ++ [("mode", Json.str "trivial"), ("certificate", cert),
        ("times", times [])])
  -- a saved certificate: single or sliced
  if let some dir := o.checkCert then
    unless ← (System.FilePath.mk dir).pathExists do
      unknown s!"certificate directory does not exist: {dir}" base
    let slicesDir : System.FilePath := dir ++ "/slices"
    if ← slicesDir.pathExists then
      let mut stepsArr : Array (Array LRAT.IntAction) := Array.mkEmpty s.sliceGoals.size
      for k in [0:s.sliceGoals.size] do
        let lp : System.FilePath := s!"{dir}/slices/{k}.lrat"
        if ← lp.pathExists then
          let raw ← IO.FS.readBinFile lp
          match proofSteps raw with
          | some st => stepsArr := stepsArr.push st
          | none => unknown s!"the certificate's slice {k} proof could not be parsed (rejected)" base
        else
          stepsArr := stepsArr.push #[]
      let ok ← (IO.lazyPure fun _ => proveOKSliced s stepsArr : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ [("mode", Json.str "sliced"),
          ("slices", (s.sliceGoals.size : Json)), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the sliced certificate's proof was rejected" base
    else
      let lp : System.FilePath := dir ++ "/proof.lrat"
      let ok ← if ← lp.pathExists then
          let proof ← IO.FS.readBinFile lp
          (IO.lazyPure fun _ => certified s proof : IO Bool)
        else
          (IO.lazyPure fun _ => proveOKSym s #[] : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ [("mode", Json.str "single"), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the certificate's proof was rejected" base
  -- Structural checks shared by single-goal and sliced proofs (`proveHeaderOK`, checked once;
  -- combined with each goal's `solve` LRAT check, equivalent to `proveOKSym` / `proveOKSliced`).
  unless proveHeaderOK s do
    unknown "internal: symbolic DAG or spec typing check failed" base
  -- Filtered `--only` mode: solve only matching slices and NEVER return `"proved"` when partial
  -- (or write a full certificate).
  if !o.only.isEmpty then
    if o.cert.isSome || o.checkCert.isSome then
      throw (result "error" [("reason", Json.str "--only cannot be combined with --cert or --check-cert")])
    let sel := matchOnly o s
    if sel.isEmpty then
      unknown "no slices matched --only" (base ++ [("total_slices", (s.sliceGoals.size : Json)),
        ("slice_labels", Json.arr (s.sliceLabels.map Json.str))])
    unless proveHeaderOK s do
      unknown "internal: symbolic DAG or spec typing check failed" base
    let tS0 ← IO.monoMsNow
    let outs ← solveSliceIndices o s sel
    let tS1 ← IO.monoMsNow
    let details := Json.arr (outs.map fun (k, out) => sliceDetailJson s k out)
    let withDet := base ++ [("slice_details", details), ("selected_slices", (sel.size : Json)),
      ("total_slices", (s.sliceGoals.size : Json)), ("partial", Json.bool true)]
    for (_, out) in outs do
      match out with
      | .model oldk env _ => return ← modelCheck c s oldk env withDet times
      | .unknown why _ => unknown why withDet
      | _ => pure ()
    let totalClauses : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ cl _ _ _ => acc + cl | _ => acc) 0
    let totalBytes : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ pb _ _ => acc + pb | _ => acc) 0
    let cacheHits : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ _ true _ => acc + 1 | _ => acc) 0
    return result "partial" (withDet ++ [("mode", Json.str "only"),
      ("reason", Json.str s!"checked {sel.size} of {s.sliceGoals.size} slices (--only); not a full proof"),
      ("times", times [("sat_ms", ((tS1 - tS0 : Nat) : Json)),
        ("check_ms", (0 : Json)),
        ("clauses", (totalClauses : Json)), ("proof_bytes", (totalBytes : Json)),
        ("cache_hits", (cacheHits : Json))])])
  -- Decide whether to use per-goal parallel slicing:
  -- explicit --slice / --no-slice overrides; default uses slicing when no --cert and >1 goal.
  let useSlice := match o.slice with
    | some b => b && s.sliceGoals.size > 0
    | none => o.cert.isNone && s.sliceGoals.size > 1
  if useSlice then
    let tS0 ← IO.monoMsNow
    let allIdxs := Array.range s.sliceGoals.size
    let outs ← solveSliceIndices o s allIdxs
    let tS1 ← IO.monoMsNow
    let details := Json.arr (outs.map fun (k, out) => sliceDetailJson s k out)
    let withDet := base ++ [("slice_details", details)]
    for (_, out) in outs do
      match out with
      | .model oldk env _ => return ← modelCheck c s oldk env withDet times
      | .unknown why _ => unknown why withDet
      | _ => pure ()
    if outs.size != s.sliceGoals.size then
      unknown "internal: incomplete slice results" withDet
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        pruneCertDir dir
        IO.FS.createDirAll (dir ++ "/slices")
        for (k, out) in outs do
          match out with
          | .valid cnf proof _ _ _ _ _ =>
            IO.FS.writeFile s!"{dir}/slices/{k}.cnf" cnf
            IO.FS.writeBinFile s!"{dir}/slices/{k}.lrat" proof
          | _ => pure ()
        pure (Json.str dir)
      | none => pure Json.null
    let totalClauses : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ cl _ _ _ => acc + cl | _ => acc) 0
    let totalBytes : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ pb _ _ => acc + pb | _ => acc) 0
    let cacheHits : Nat := outs.foldl (fun (acc : Nat) (_, x) => match x with | .valid _ _ _ _ _ true _ => acc + 1 | _ => acc) 0
    let vac ← vacuityFields o s samplesPassedReq
    return result "proved" (withDet ++ vac ++ [("mode", Json.str "sliced"),
      ("slices", (s.sliceGoals.size : Json)), ("certificate", cert),
      ("times", times [("sat_ms", ((tS1 - tS0 : Nat) : Json)),
        ("check_ms", (0 : Json)),
        ("clauses", (totalClauses : Json)), ("proof_bytes", (totalBytes : Json)),
        ("cache_hits", (cacheHits : Json))])])
  match ← solve o p with
  | .constTrue blastMs =>
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        pruneCertDir dir
        pure (Json.str dir)
      | none => pure (Json.str "none: the goal simplified to true")
    let vac ← vacuityFields o s samplesPassedReq
    return result "proved" (base ++ vac ++ [("mode", Json.str "trivial"), ("certificate", cert),
      ("times", times [("blast_ms", (blastMs : Json)), ("sat_ms", (0 : Json)),
        ("check_ms", (0 : Json)), ("clauses", (0 : Json)), ("proof_bytes", (0 : Json)),
        ("cache_hits", (0 : Json))])])
  | .valid cnf proof _ _ _ tm =>
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        pruneCertDir dir
        IO.FS.writeFile (dir ++ "/formula.cnf") cnf
        IO.FS.writeBinFile (dir ++ "/proof.lrat") proof
        pure (Json.str dir)
      | none => pure Json.null
    let vac ← vacuityFields o s samplesPassedReq
    return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", cert),
      ("times", times tm)])
  | .unknown why => unknown why base
  | .model env => modelCheck c s old env base times

end ProveCheck

def main (args : List String) : IO UInt32 := do
  let sysroot ← IO.getEnv "LEAN_SYSROOT"
  let checkVal (flag v : String) : Except String String :=
    if v.isEmpty || v.startsWith "--" then .error s!"missing value for {flag}"
    else .ok v
  let rec opts : List String → ProveCheck.Opts → Except String ProveCheck.Opts
    | "--cadical" :: p :: r, o => do let p ← checkVal "--cadical" p; opts r { o with cadical := p }
    | "--timeout" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with timeout := n }
      | none => .error s!"invalid --timeout: {t}"
    | "--conflicts" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with conflicts := some n }
      | none => .error s!"invalid --conflicts: {t}"
    | "--samples" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with samples := n }
      | none => .error s!"invalid --samples: {t}"
    | "--seed" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with seed := n }
      | none => .error s!"invalid --seed: {t}"
    | "--max-steps" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with maxSteps := n }
      | none => .error s!"invalid --max-steps: {t}"
    | "--max-unroll" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with maxUnroll := n }
      | none => .error s!"invalid --max-unroll: {t}"
    | "--jobs" :: t :: r, o =>
      match t.toNat? with
      | some n => opts r { o with jobs := n }
      | none => .error s!"invalid --jobs: {t}"
    | "--slice" :: r, o => opts r { o with slice := some true }
    | "--no-slice" :: r, o => opts r { o with slice := some false }
    | "--only" :: pat :: r, o => do let pat ← checkVal "--only" pat; opts r { o with only := o.only ++ [pat] }
    | "--fc" :: fc :: r, o => do let fc ← checkVal "--fc" fc; opts r { o with fcs := o.fcs ++ [fc] }
    | "--cert" :: d :: r, o => do let d ← checkVal "--cert" d; opts r { o with cert := some d }
    | "--check-cert" :: d :: r, o => do let d ← checkVal "--check-cert" d; opts r { o with checkCert := some d }
    | "--cache-dir" :: d :: r, o => do let d ← checkVal "--cache-dir" d; opts r { o with cacheDir := some d }
    | "--equiv" :: p :: r, o => do let p ← checkVal "--equiv" p; opts r { o with equiv := some p }
    | "--kernel2" :: k :: r, o => do let k ← checkVal "--kernel2" k; opts r { o with kernel2 := some k }
    | "--uncompared" :: u :: r, o => do let u ← checkVal "--uncompared" u; opts r { o with uncompared := o.uncompared ++ [u] }
    | a :: r, o =>
      if a.startsWith "-" then .error s!"unknown or incomplete option: {a}"
      else if o.spec.isEmpty then opts r { o with spec := a }
      else if o.air.isEmpty then opts r { o with air := a }
      else .error s!"unexpected positional argument: {a}"
    | [], o => .ok o
  let usage := "usage: proveCheck SPEC KERNEL.ll [--equiv KERNEL2.ll] [--kernel2 NAME] [--uncompared NAME] [--cadical PATH] [--timeout S] [--conflicts N] [--samples N] [--seed N] [--jobs N] [--slice|--no-slice] [--only PAT] [--fc INDEX=HEX] [--cert DIR] [--check-cert DIR] [--cache-dir DIR] [--max-steps N] [--max-unroll K]"
  let o ← match opts args { cadical := (sysroot.map (· ++ "/bin/cadical")).getD "cadical" } with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"proveCheck: {e}\n{usage}"
      return 2
  if o.spec.isEmpty || o.air.isEmpty then
    IO.eprintln usage
    return 2
  if o.cert.isSome && o.checkCert.isSome then
    IO.println (ProveCheck.result "error"
      [("reason", Json.str "--cert and --check-cert cannot be combined")]).compress
    return 0
  if !o.only.isEmpty && (o.cert.isSome || o.checkCert.isSome) then
    IO.println (ProveCheck.result "error"
      [("reason", Json.str "--only cannot be combined with --cert or --check-cert")]).compress
    return 0
  let r ← try
      (match o.equiv with
       | some air2 => ProveCheck.runEquiv o air2
       | none => ProveCheck.run o).run
    catch e =>
    pure (.error (ProveCheck.result "error" [("reason", Json.str (toString e))]))
  let j := match r with
    | .ok j => j
    | .error j => j
  IO.println j.compress
  return 0

end AIRLean.Cmd.ProveCheck
