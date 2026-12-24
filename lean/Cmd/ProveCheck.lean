import AIRLean.Prove.Goal
import AIRLean.Prove.Equiv
import AIRLean.Prove.PrecisionGate
import AIRLean.Prove.RealBridgeDefs
import AIRLean.Prove.Prune
import AIRLean.Prove.FpCertDefs
import AIRLean.Prove.RelSimCheckDefs
import AIRLean.Prove.UniversalSafetyDefs
import AIRLean.Prove.VerifiedRewritesDefs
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
  equivTier : String := "bit-exact"
  allowUnprovenSat : Bool := false
  fpCert : Option String := none
  symbolicN : Option String := none
  safetyCert : Option String := none
  safetyAll : Option String := none
  safetyKernel : Option String := none
  safetyGrid : Nat := 1
  safetyBufSizes : List (Nat × Nat) := []
  verifyRewrite : Option String := none
  atol : Option String := none
  rtol : Option String := none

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

/-- Bit patterns of small signed dyadic rationals in `[-1, 1]`:
`0.0, 0.5, -0.5, 0.25, -0.25, 1.0, -1.0, 0.125`. -/
def dyadicFloatBits (kind : FKind) (idx : Nat) : UInt64 :=
  match kind, idx % 8 with
  | .float, 0 => 0x00000000
  | .float, 1 => 0x3f000000
  | .float, 2 => 0xbf000000
  | .float, 3 => 0x3e800000
  | .float, 4 => 0xbe800000
  | .float, 5 => 0x3f800000
  | .float, 6 => 0xbf800000
  | .float, _ => 0x3e000000
  | .half, 0 => 0x0000
  | .half, 1 => 0x3800
  | .half, 2 => 0xb800
  | .half, 3 => 0x3400
  | .half, 4 => 0xb400
  | .half, 5 => 0x3c00
  | .half, 6 => 0xbc00
  | .half, _ => 0x3000
  | .bfloat, 0 => 0x0000
  | .bfloat, 1 => 0x3f00
  | .bfloat, 2 => 0xbf00
  | .bfloat, 3 => 0x3e80
  | .bfloat, 4 => 0xbe80
  | .bfloat, 5 => 0x3f80
  | .bfloat, 6 => 0xbf80
  | .bfloat, _ => 0x3e00
  | .double, 0 => 0x0000000000000000
  | .double, 1 => 0x3fe0000000000000
  | .double, 2 => 0xbfe0000000000000
  | .double, 3 => 0x3fd0000000000000
  | .double, 4 => 0xbfd0000000000000
  | .double, 5 => 0x3ff0000000000000
  | .double, 6 => 0xbff0000000000000
  | .double, _ => 0x3fc0000000000000

/-- Contents of the free buffers for sample `k`: random bytes, small unsigned/signed values,
and (rotation 3 for floats) signed dyadic rationals in `[-1, 1]`. -/
def sampleInputs (c : Ctx) (seed k : Nat) : Std.HashMap Nat ByteArray := Id.run do
  let mut s : UInt64 := UInt64.ofNat (seed * 1000003 + k * 7919 + 1)
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b, _, al) in c.setup.bufAt do
    if b.fixed.isSome then continue
    let mut d : ByteArray := .empty
    for _ in [0:b.count] do
      s := rnd s
      let v : UInt64 := match k % 4, b.ty with
        | 0, _ => s
        | 1, .flt kind => (Float.itof false 64 kind (s % 16)).bits
        | 1, _ => s % (2 * b.count.toUInt64 + 2)
        | 2, .flt kind => (Float.itof true 64 kind ((s % 9) - 4)).bits
        | 2, _ => s % 4
        | _, .flt kind => dyadicFloatBits kind (s % 8).toNat
        | _, _ => s % 16
      for i in [0:b.ty.size] do
        d := d.push (v >>> (8 * i).toUInt64).toUInt8
    out := out.insert al d
  out

/-- Zero-initialized contents for every non-fixed buffer in `c`. -/
def zeroNonFixedData (c : Ctx) : Std.HashMap Nat ByteArray := Id.run do
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b, _, al) in c.setup.bufAt do
    if b.fixed.isSome then continue
    out := out.insert al (zeros (b.count * b.ty.size))
  out

/-- Input assignment seeded from declared `witness BUF[IDX] = VAL` statements (zeros elsewhere). -/
def witnessInputs (c : Ctx) : Std.HashMap Nat ByteArray := Id.run do
  let mut out := zeroNonFixedData c
  for (bname, idx, val) in c.spec.witnesses do
    match c.setup.bufAt.find? (·.1.name == bname) with
    | some (b, _, al) =>
      if b.fixed.isSome || idx ≥ b.count then continue
      let bs := out.getD al (zeros (b.count * b.ty.size))
      let bits : UInt64 := match b.ty with
        | .int w _ =>
          let m := 2 ^ w
          let u : Nat := if val ≥ 0 then val.toNat % m else (m - ((-val).toNat % m)) % m
          UInt64.ofNat u
        | .flt kind =>
          let u : UInt64 := if val ≥ 0 then UInt64.ofNat val.toNat else (0 : UInt64) - UInt64.ofNat (-val).toNat
          (Float.itof true 64 kind u).bits
        | .bool => if val == 0 then 0 else 1
      let mut bs' := bs
      for i in [0:b.ty.size] do
        let off := idx * b.ty.size + i
        if off < bs'.size then
          bs' := bs'.set! off (bits >>> (8 * i).toUInt64).toUInt8
      out := out.insert al bs'
    | none => pure ()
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

/-- Canonical structural key for a pruned slice formula (`prune` already alpha-normalizes `var`
nodes to `{ op := .var, w }` in deterministic topological order). -/
structure ProgKey where
  nodes : Array Node
  goal : Arg
  deriving BEq, Hashable, Inhabited

/-- Solve and verify an already-pruned slice formula `(pk, oldk)`. -/
def solveOnePruned (o : Opts) (pk : Prog) (oldk : Array Nat) : IO SliceOut := do
  let t0 ← IO.monoMsNow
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

/-- Solve and verify one pruned slice goal once (with `withDivFacts`, `simp` `.imm 1` short-circuit,
and optional untrusted LRAT cache), returning a checked LRAT step array or a counterexample model. -/
def solveOneSlice (o : Opts) (nodes : Array Node) (g : Arg) : IO SliceOut := do
  let (pk, oldk) := prune nodes g
  solveOnePruned o pk oldk

/-- Adapt a solved `SliceOut` for an alpha-equivalent sibling slice with its own `oldk` mapping.
Disk cache hits are NOT double-counted (`cached := false`). -/
def adaptDupSliceOut (oldk : Array Nat) : SliceOut → SliceOut
  | .constTrue _ => .constTrue 0
  | .valid cnf proof steps clauses proofBytes _ _ =>
    .valid cnf proof steps clauses proofBytes false 0
  | .model _ env _ => .model oldk env 0
  | .unknown why _ => .unknown why 0

/-- Solve the selected slice indices `idxs` in parallel batches of `max 1 o.jobs` using `IO.asTask`,
deduplicating alpha-equivalent pruned slice formulas in memory so identical sibling sub-DAGs are
solved only once. -/
def solveSliceIndicesRaw (o : Opts) (nodes : Array Node) (goals : Array Arg) (idxs : Array Nat) :
    IO (Array (Nat × SliceOut)) := do
  let n := idxs.size
  let mut allItems : Array (Nat × ProgKey × Array Nat) := Array.mkEmpty n
  let mut unique : Array (ProgKey × Prog × Array Nat) := #[]
  let mut seen : Std.HashSet ProgKey := {}
  for k in idxs do
    let (pk, oldk) := prune nodes goals[k]!
    let key : ProgKey := ⟨pk.nodes, pk.goal⟩
    allItems := allItems.push (k, key, oldk)
    if !seen.contains key then
      seen := seen.insert key
      unique := unique.push (key, pk, oldk)
  let batch := max 1 o.jobs
  let mut solved : Std.HashMap ProgKey SliceOut := {}
  let mut i := 0
  while i < unique.size do
    let hi := min unique.size (i + batch)
    let mut tasks : Array (ProgKey × Task (Except IO.Error SliceOut)) := Array.mkEmpty (hi - i)
    for j in [i:hi] do
      if let some (key, pk, oldk) := unique[j]? then
        tasks := tasks.push (key, ← IO.asTask (solveOnePruned o pk oldk))
    let mut stop := false
    let mut err? : Option IO.Error := none
    for (key, t) in tasks do
      match t.get with
      | .ok r =>
        solved := solved.insert key r
        match r with
        | .model .. | .unknown .. => stop := true
        | _ => pure ()
      | .error e =>
        if err?.isNone then err? := some e
        stop := true
    if let some e := err? then throw e
    if stop then break
    i := hi
  let mut outs : Array (Nat × SliceOut) := Array.mkEmpty n
  let mut emitted : Std.HashSet ProgKey := {}
  for (k, key, oldk) in allItems do
    if let some r := solved.get? key then
      if emitted.contains key then
        outs := outs.push (k, adaptDupSliceOut oldk r)
      else
        emitted := emitted.insert key
        outs := outs.push (k, r)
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

/-- Return `(failReason?, extraFields)` for non-vacuity checking:
- `none`: `requires` is proved satisfiable (empty, concrete sample/witness passed, or SAT model
  found) or `--allow-unproven-sat` explicitly permitted an unknown SAT check;
- `some reason`: fail closed because `requires` is proved unsatisfiable (`vacuous: true`) or
  could not be proved satisfiable (`vacuous: "unknown"`). -/
def vacuityFieldsRaw (o : Opts) (dag : Dag) (reqs : Array Arg) (samplesPassedReq : Nat) :
    IO (Option String × List (String × Json)) := do
  if reqs.isEmpty || samplesPassedReq > 0 then
    return (none, [("vacuous", Json.bool false)])
  match ← checkVacuousRaw o dag reqs with
  | some true =>
    return (some "precondition (requires) is unsatisfiable (vacuous)",
      [("vacuous", Json.bool true),
       ("warning", Json.str "precondition (requires) is unsatisfiable (vacuous)")])
  | some false => return (none, [("vacuous", Json.bool false)])
  | none =>
    if o.allowUnprovenSat then
      return (none, [("vacuous", Json.str "unknown"),
        ("warning", Json.str "precondition (requires) satisfiability could not be proved (allowed by --allow-unproven-sat)")])
    else
      return (some "precondition (requires) satisfiability could not be proved (vacuous: unknown; add a witness or pass --allow-unproven-sat)",
        [("vacuous", Json.str "unknown"),
         ("warning", Json.str "precondition (requires) satisfiability could not be proved")])

def vacuityFields (o : Opts) (s : Sym) (samplesPassedReq : Nat) :
    IO (Option String × List (String × Json)) :=
  vacuityFieldsRaw o s.dag s.reqs samplesPassedReq

/-- Backing (non-aliased-view) buffers declared in `sp`: excludes any `buffer` whose name is
declared as an aliased view (`alias VIEW = BASE + OFF`). -/
def backingBufs (sp : Spec) : Array Buf :=
  sp.bufs.filter fun b => !sp.aliases.any (·.1 == b.name)

/-- Explicit modeling assumptions emitted in prove JSON results: emits `"A-PROVE-DISJOINT-BUFS"`
whenever at least 2 distinct backing buffers exist (filtering out aliased view names), NOT only
when `sp.aliases.isEmpty`. -/
def assumptionFields (sp : Spec) : List (String × Json) :=
  if (backingBufs sp).size >= 2 then
    [("assumptions", Json.arr #[Json.str "A-PROVE-DISJOINT-BUFS"])]
  else []

/-- Enforce optional `ensure_written BUF[LO..HI]` coverage on symbolic final memory `res`. -/
def checkEnsureWritten (c : Ctx) (res : GRes) (tag : String) : Option String := Id.run do
  for (bname, lo, hi) in c.spec.ensureWritten do
    let hit : Option (Buf × Nat × Nat × Nat) :=
      match c.setup.bufAt.find? (·.1.name == bname) with
      | some (b, as, al) => some (b, as, al, 0)
      | none => c.setup.aliasAt.find? (·.1.name == bname)
    match hit with
    | none => return some s!"ensure_written: unknown buffer {bname}"
    | some (b, as, al, baseOff) =>
      if hi > b.count then
        return some s!"ensure_written: range {bname}[{lo}..{hi}] exceeds buffer count {b.count}"
      for elem in [lo:hi] do
        for bi in [0:b.ty.size] do
          let loc : Loc := { space := as, alloc := al, off := baseOff + elem * b.ty.size + bi }
          if !res.mem.contains loc then
            return some s!"ensure_written violated ({tag}): {bname}[{elem}] was not written"
  none

/-- Build concrete memory `m0` with every byte written by `res` overwritten to `0` (leaving
read-only input buffers at their `m0` values). -/
def zeroWrittenMem (m0 : Mem) (res : GRes) : Mem := Id.run do
  let mut allocs := m0.allocs
  for (l, _) in res.mem.toList do
    if firstId ≤ l.alloc then
      let idx := l.alloc - firstId
      if h : idx < allocs.size then
        let a := allocs[idx]
        if hOff : l.off < a.data.data.size then
          if a.kind != .threadgroup then
            allocs := allocs.set! idx { a with
              data := ⟨a.data.data.set l.off 0 hOff⟩
              wf := a.wf.trans (Array.size_set hOff).symm }
  { m0 with allocs }

/-- Advisory tightness check: returns `weak_spec_warning` if replacing every kernel-written byte
with constant `0` (keeping read-only input buffers symbolic) still satisfies `requires → ensures`.
Never blocks or downgrades valid specs. -/
def checkSpecTightnessRaw (o : Opts) (c : Ctx) (s : Sym) (zeroFalsified : Bool) :
    IO (List (String × Json)) := do
  if s.ens.isEmpty || zeroFalsified then return []
  let m : DM Arg := do
    let map ← copySpec s.specDag fun l =>
      if s.res.mem.contains l then pure (.imm 0) else c.initByte l
    let pre ← dm (·.all s.reqs.toList)
    let zeroEns := s.ens.toList.map (mapArg map)
    let post ← dm (·.all zeroEns)
    dm (·.imp pre post)
  match m.run s.specDag with
  | .error _ => return []
  | .ok (g, d) =>
    let (pz, _) := prune d.nodes g
    unless pz.wf do return []
    if let .imm v := pz.goal then
      if v % 2 == 1 then
        return [("weak_spec_warning",
          Json.str "constant-zero outputs satisfy requires -> ensures (spec may be under-constrained)")]
      else return []
    match ← solve { o with timeout := min 2 o.timeout, cacheDir := none, cert := none } pz with
    | .constTrue _ | .valid .. =>
      return [("weak_spec_warning",
        Json.str "constant-zero outputs satisfy requires -> ensures (spec may be under-constrained)")]
    | .model .. | .unknown .. => return []

/-- Compute lowercase SHA-256 hex digest of a file on disk using `AIRLean.Rec.Sha256`. -/
def sha256FileHex (path : System.FilePath) : IO (Except String String) := do
  try
    let bytes ← IO.FS.readBinFile path
    return .ok (AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash bytes))
  catch e =>
    return .error s!"cannot read {path}: {e}"

def isSafeRelPath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" && !p.startsWith "\\" &&
    (p.splitOn "..").length == 1

/-- Lean-side verification of `DIR/manifest.json` during `--check-cert DIR`.
When `manifest.json` exists, verifies schema, `kernel`/`kernel2`, `spec_sha256`, `air_sha256`,
`equiv_air_sha256` (when `--equiv`), and SHA-256 of every listed artifact file.
When `manifest.json` does not exist (legacy certificate directory), returns `none` so callers
still strictly verify `proof.lrat` / `slices/*.lrat`. -/
def verifyCertManifest (dir : String) (o : Opts) (kernel1 : String) (kernel2? : Option String) :
    IO (Option String) := do
  let mpath : System.FilePath := dir ++ "/manifest.json"
  if !(← mpath.pathExists) then
    return none
  let raw ← try
      IO.FS.readFile mpath
    catch e =>
      return some s!"certificate manifest rejected: cannot read manifest.json ({e})"
  let j ← match Json.parse raw with
    | .ok j => pure j
    | .error e => return some s!"certificate manifest rejected: malformed JSON ({e})"
  let .obj _ := j | return some "certificate manifest rejected: manifest root is not a JSON object"
  match j.getObjValAs? String "schema" with
  | .ok "airlean.checks.prove.cert/v1" => pure ()
  | _ => return some "certificate manifest rejected: unknown or missing schema"
  match j.getObjValAs? String "kernel" with
  | .ok k =>
    if k != kernel1 then
      return some s!"certificate manifest rejected: kernel '{k}' does not match spec kernel '{kernel1}'"
  | .error _ => return some "certificate manifest rejected: missing kernel"
  let wantSpecSha ← match ← sha256FileHex o.spec with
    | .ok h => pure h
    | .error e => return some s!"certificate manifest rejected: {e}"
  match j.getObjValAs? String "spec_sha256" with
  | .ok h =>
    if h != wantSpecSha then
      return some "certificate manifest rejected: spec_sha256 mismatch"
  | .error _ => return some "certificate manifest rejected: missing spec_sha256"
  let wantAirSha ← match ← sha256FileHex o.air with
    | .ok h => pure h
    | .error e => return some s!"certificate manifest rejected: {e}"
  match j.getObjValAs? String "air_sha256" with
  | .ok h =>
    if h != wantAirSha then
      return some "certificate manifest rejected: air_sha256 mismatch"
  | .error _ => return some "certificate manifest rejected: missing air_sha256"
  match o.equiv with
  | some air2 =>
    let wantAir2Sha ← match ← sha256FileHex air2 with
      | .ok h => pure h
      | .error e => return some s!"certificate manifest rejected: {e}"
    match j.getObjValAs? String "equiv_air_sha256" with
    | .ok h =>
      if h != wantAir2Sha then
        return some "certificate manifest rejected: equiv_air_sha256 mismatch"
    | .error _ => return some "certificate manifest rejected: missing equiv_air_sha256"
    let k2Eff := kernel2?.getD kernel1
    match j.getObjValAs? String "kernel2" with
    | .ok k2 =>
      let okK2 := match o.kernel2 with
        | some wantK2 => k2 == wantK2
        | none => k2 == "" || k2 == k2Eff
      if !okK2 then
        return some s!"certificate manifest rejected: kernel2 '{k2}' does not match expected '{k2Eff}'"
    | .error _ => return some "certificate manifest rejected: missing kernel2"
  | none =>
    match j.getObjVal? "equiv_air_sha256" with
    | .ok .null | .error _ => pure ()
    | .ok _ => return some "certificate manifest rejected: unexpected equiv_air_sha256 for single-kernel check"
  let artsObj ← match j.getObjVal? "artifacts" with
    | .ok (.obj m) => pure m
    | _ => return some "certificate manifest rejected: missing or malformed artifacts table"
  let mut artMap : Std.HashMap String String := {}
  for (rel, v) in artsObj.toList do
    unless isSafeRelPath rel do
      return some s!"certificate manifest rejected: unsafe artifact path '{rel}'"
    let .str wantHash := v
      | return some s!"certificate manifest rejected: non-string digest for artifact '{rel}'"
    let full : System.FilePath := s!"{dir}/{rel}"
    unless ← full.pathExists do
      return some s!"certificate manifest rejected: missing artifact file '{rel}'"
    match ← sha256FileHex full with
    | .ok gotHash =>
      if gotHash != wantHash then
        return some s!"certificate manifest rejected: artifact '{rel}' sha256 mismatch"
      artMap := artMap.insert rel wantHash
    | .error e => return some s!"certificate manifest rejected: {e}"
  let mode := (j.getObjValAs? String "mode").toOption.getD "single"
  if mode == "single" && !artMap.contains "proof.lrat" then
    return some "certificate manifest rejected: single-mode manifest missing proof.lrat artifact"
  return none

/-- True iff `prune nodes g` yields a syntactic constant-true goal `.imm v` (`v % 2 == 1`) before
simplification/SAT. Only such slices omit a `.lrat` file in `--cert --slice`. -/
def isSyntacticTrueSlice (nodes : Array Node) (g : Arg) : Bool :=
  match (prune nodes g).1.goal with
  | .imm v => v % 2 == 1
  | .node _ => false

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

/-- Collect all defined functions in `mod` reachable via direct calls from `entry` (fuel-bounded). -/
def reachableFunctions (mod : Module) (entry : String) : List IR.Function := Id.run do
  let mut visited : Std.HashSet String := {}
  let mut work : List String := [entry]
  let mut out : List IR.Function := []
  let mut fuel := mod.functions.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | name :: rest =>
      work := rest
      if visited.contains name then continue
      visited := visited.insert name
      match mod.function? name with
      | none => pure ()
      | some fn =>
        out := out ++ [fn]
        for blk in fn.blocks do
          for ins in blk.instrs do
            match ins.op with
            | .call callee _ _ _ =>
              if !visited.contains callee && (mod.function? callee).isSome then
                work := callee :: work
            | _ => pure ()
  out

def precisionFindingJson (f : PrecisionFinding) : Json :=
  Json.mkObj [
    ("function", Json.str f.function),
    ("block", Json.str f.block),
    ("line", (f.line : Json)),
    ("pattern", Json.str f.pattern.code),
    ("fkind", Json.str (fkindLabel f.fkind)),
    ("trunc_line", (f.truncLine : Json)),
    ("detail", Json.str f.detail)
  ]

/-- Run `AIRLean.Prove.precGateOk` on `entry` and all defined helper functions reachable from it. -/
def checkPrecisionGate (mod : Module) (entry : String) : List PrecisionFinding :=
  (reachableFunctions mod entry).flatMap fun fn =>
    if precGateOk fn then [] else analyzeFunction fn

/-- Deterministic multi-seed non-constant `RealBridge.ExpDualEnv` list over `Dual3 = Q[ε]/(ε³)`
for `schwartzZippelRefuteExpDualB` (so `exp(a) ≠ exp(b)`, `exp2(a) ≠ exp2(b)`, and
`exp(a) ≠ exp2(a)` are actually refuted instead of collapsing `exp`/`exp2` to `1`). -/
def defaultExpSeeds (count : Nat := 8) : List RealBridge.ExpDualEnv :=
  RealBridge.defaultExpDualSeeds count

def diffNonFloatBuffers (c1 c2 : Ctx) (uncompared : List String) (m1 m2 : Mem) : Array String := Id.run do
  let mut out : Array String := #[]
  for (b1, as1, al1) in c1.setup.bufAt do
    if !comparedBuf uncompared b1 then continue
    if b1.ty matches .flt _ then continue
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

def cexOfEquivIdealReal (c1 c2 : Ctx) (uncompared : List String) (m0 : Mem) (r1 r2 : CEnd)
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
      let diffs := diffNonFloatBuffers c1 c2 uncompared m1 m2
      if diffs.isEmpty then none
      else
        some (Json.mkObj [("kind", "equiv-mismatch"), ("origin", origin),
          ("diff_buffers", Json.arr (diffs.map Json.str)),
          ("inputs", bufJson c1 m0), ("outputs1", bufJson c1 m1), ("outputs2", bufJson c2 m2)])
  | _, _ => none

def runOnEquivIdealReal (c1 c2 : Ctx) (uncompared : List String) (s : EquivSym)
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
  match cexOfEquivIdealReal c1 c2 uncompared m0_1 r1 r2 origin broken with
  | some j => pure (reqOk, .cex j)
  | none => pure (reqOk, if (r1 matches .ok ..) && (r2 matches .ok ..) then .fine else .nothing)

def assumptionFieldsIdealReal (sp : Spec) : List (String × Json) :=
  let extra := if (backingBufs sp).size >= 2 then #[Json.str "A-PROVE-DISJOINT-BUFS"] else #[]
  [("assumptions", Json.arr (#[Json.str "A-IDEAL-REAL"] ++ extra))]

/-- Opt-in `--equiv-tier ideal-real` equivalence pipeline:
1. `PrecisionGate.precGateOk` on both kernels (fail closed on loop-carried or exp-input narrowing).
2. Symbolic evaluation + safety obligations & non-float byte checks.
3. For each compared float output element `(a1, a2)`: lift via `RealBridge.dagPairToExpReal`,
   fast-refute via `RealBridge.schwartzZippelRefuteExpB`, and prove exact algebraic + exponential
   equivalence via `RealBridge.expPolyEquivB`. -/
def runEquivIdealReal (o : Opts) (air2 : String) : M Json := do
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
      [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
       ("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real")]
  -- Step 1: PrecisionGate on both kernels (fail closed on narrowing fptrunc in loops or exp inputs).
  let pfind1 := checkPrecisionGate mod1 sp.kernel
  let pfind2 := checkPrecisionGate mod2 k2Name
  if !pfind1.isEmpty || !pfind2.isEmpty then
    unknown "precision gate failed: loop-carried or exp-input narrowing fptrunc detected"
      ([("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
        ("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real"),
        ("precision_findings", Json.arr ((pfind1 ++ pfind2).toArray.map precisionFindingJson))] ++
       assumptionFieldsIdealReal sp)
  -- Step 2: Symbolic equivalence evaluation.
  let s ← if hasApproxUdiv c1.prog || hasApproxUdiv c2.prog then
      let e := "integer division subject to hardware constant-dividend anomaly"
      let fields := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
        ("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real"), ("symbolic", Json.str e)]
      unknown e fields
    else match symEquiv c1 c2 o.uncompared with
    | .ok s => pure s
    | .error e =>
      if e.startsWith "spec: " then throw (result "error" [("reason", Json.str e)])
      let fields := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
        ("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real"), ("symbolic", Json.str e)]
      unknown e fields
  let t1 ← IO.monoMsNow
  let base : List (String × Json) := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
    ("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real"),
    ("out_bytes", (s.outLocs.size : Json)),
    ("dag_nodes", (s.dag.nodes.size : Json)),
    ("obligations", ((s.res1.obls.size + s.res2.obls.size : Nat) : Json))] ++
    assumptionFieldsIdealReal sp ++
    (if o.uncompared.isEmpty then [] else [("uncompared", Json.arr (o.uncompared.toArray.map Json.str))])
  -- Step 3: Concrete fault & symbolic-agreement samples (do not refute on float ULP differences).
  let mut eqCex : Option Json := none
  let mut samplesPassedReq : Nat := 0
  if !sp.witnesses.isEmpty then
    match runOnEquivIdealReal c1 c2 o.uncompared s (witnessInputs c1) "witness" with
    | .ok (reqOk, .cex j) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
      eqCex := some j
    | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok (reqOk, _) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
    | .error e => unknown e base
  if eqCex.isNone then
    for k in [0:o.samples] do
      match runOnEquivIdealReal c1 c2 o.uncompared s (sampleInputs c1 o.seed k) s!"sample {k}" with
      | .ok (reqOk, .cex j) =>
        if reqOk then samplesPassedReq := samplesPassedReq + 1
        eqCex := some j
        break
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
  -- Hard non-vacuity gate.
  let (vacErr?, vac) ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
  if let some why := vacErr? then
    unknown why (base ++ vac ++ [("times", times [])])
  -- Empty-write and asymmetric-empty-write guards.
  if s.emptyWrites && !sp.allowNoop then
    unknown "both kernels produced zero writes to compared buffers (add allow_noop to permit)"
      (base ++ [("empty_writes", Json.bool true), ("times", times [])])
  if s.asymmetricEmptyWrites && !sp.allowNoop then
    unknown "only one kernel produced memory writes (asymmetric empty writes; add allow_noop to permit)"
      (base ++ [("asymmetric_empty_writes", Json.bool true), ("times", times [])])
  -- Optional `ensure_written` coverage enforcement.
  if !sp.ensureWritten.isEmpty then
    if let some err := checkEnsureWritten c1 s.res1 "kernel1" then
      unknown err (base ++ [("times", times [])])
    if let some err := checkEnsureWritten c2 s.res2 "kernel2" then
      unknown err (base ++ [("times", times [])])
  unless proveEquivHeaderOK s do
    unknown "internal: symbolic DAG well-formedness check failed" base
  -- Step 4: Verify all safety obligations and non-float compared buffer byte equalities via SAT/LRAT.
  let init1 := equivInitByte c1 c1 s.canonBase
  let init2 := equivInitByte c1 c2 s.canonBase
  let buildSafeGoal : DM Arg := do
    let mut nonFloatEqs : List Arg := []
    for (l1, l2) in s.outPairs do
      let isFlt := match findBufByAlloc c1 l1.alloc with
        | some (b1, _, _) => (b1.ty matches .flt _)
        | none => false
      if !isFlt then
        let b1 ← finalByteWith init1 s.res1 l1
        let b2 ← finalByteWith init2 s.res2 l2
        nonFloatEqs := nonFloatEqs ++ [← dm (·.eq 8 b1 b2)]
    let pre ← dm (·.all s.reqs.toList)
    let obl1 := s.res1.obls.toList.map (·.1)
    let obl2 := s.res2.obls.toList.map (·.1)
    let concl ← dm (·.all (obl1 ++ obl2 ++ nonFloatEqs))
    dm (·.imp pre concl)
  let (safeGoal, dag1) ← match buildSafeGoal.run s.dag with
    | .ok r => pure r
    | .error e => unknown s!"ideal-real safety goal construction failed: {e}" base
  let (pSafe, oldSafe) := prune dag1.nodes safeGoal
  unless pSafe.wf do
    unknown "internal: ideal-real safety formula is not well formed" base
  let mut satPassed := false
  if let .imm v := pSafe.goal then
    if v % 2 == 1 then satPassed := true
  if !satPassed then
    match ← solve o pSafe with
    | .constTrue _ | .valid .. => satPassed := true
    | .unknown why => unknown why base
    | .model env =>
      let envOld : Std.HashMap Nat Nat := (List.range oldSafe.size).foldl
        (fun m k => m.insert oldSafe[k]! (env k)) {}
      match runOnEquivIdealReal c1 c2 o.uncompared s (modelInputsEquiv c1 s (envOld.getD · 0)) "solver" with
      | .ok (_, .cex j) => return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
      | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
      | .ok _ => unknown "safety obligation or non-float buffer equivalence not confirmed" base
      | .error e => unknown e base
  -- Step 5: Check every compared float output element via RealBridge (`schwartzZippelRefuteExpB` + `expPolyEquivB`).
  let seeds := defaultExpSeeds 8
  let mut curDag := dag1
  let mut checkedFloatElems : Nat := 0
  for (b1, as1, al1) in c1.setup.bufAt do
    if !comparedBuf o.uncompared b1 then continue
    let .flt fk := b1.ty | continue
    let some (_, as2, al2) := findBufByName c2 b1.name | continue
    let sz := fk.bits / 8
    for elem in [0:b1.count] do
      let mut touched := false
      for bi in [0:sz] do
        let l1 : Loc := { space := as1, alloc := al1, off := elem * sz + bi }
        let l2 : Loc := { space := as2, alloc := al2, off := elem * sz + bi }
        if s.res1.mem.contains l1 || s.res2.mem.contains l2 then
          touched := true
          break
      if !touched then continue
      let mkElem : DM (Arg × Arg) := do
        let bs1 ← (Array.range sz).mapM fun bi =>
          finalByteWith init1 s.res1 { space := as1, alloc := al1, off := elem * sz + bi }
        let bs2 ← (Array.range sz).mapM fun bi =>
          finalByteWith init2 s.res2 { space := as2, alloc := al2, off := elem * sz + bi }
        let a1 ← concatBytes bs1
        let a2 ← concatBytes bs2
        pure (a1, a2)
      let ((a1, a2), dagNext) ← match mkElem.run curDag with
        | .ok r => pure r
        | .error e => unknown s!"ideal-real float output reconstruction failed for {b1.name}[{elem}]: {e}" base
      curDag := dagNext
      let (_, e1, e2) ← match RealBridge.dagPairToExpReal? curDag a1 curDag a2 (some fk) with
        | .ok r => pure r
        | .error e =>
          unknown s!"ideal-real lifting failed for {b1.name}[{elem}]: {e}" (base ++ [("times", times [])])
      if (RealBridge.schwartzZippelRefuteExpDualB e1 e2 seeds).isSome then
        let cex := Json.mkObj [
          ("kind", Json.str "ideal-real-mismatch"),
          ("origin", Json.str "schwartz-zippel"),
          ("buffer", Json.str b1.name),
          ("element", (elem : Json)),
          ("diff_buffers", Json.arr #[Json.str b1.name])
        ]
        return result "refuted" (base ++ [("counterexample", cex), ("times", times [])])
      if !RealBridge.expPolyEquivB e1 e2 then
        unknown s!"ideal-real equivalence not proved for {b1.name}[{elem}]" (base ++ [("times", times [])])
      checkedFloatElems := checkedFloatElems + 1
  let t3 ← IO.monoMsNow
  return result "proved" (base ++ vac ++ [("mode", Json.str "ideal-real"),
    ("ideal_real_elements", (checkedFloatElems : Json)),
    ("certificate", Json.str "none: ideal-real algebraic equivalence"),
    ("times", times [("ideal_real_ms", ((t3 - t2 : Nat) : Json))])])

def runEquiv (o : Opts) (air2 : String) : M Json := do
  if o.equivTier == "ideal-real" then
    return ← runEquivIdealReal o air2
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
    assumptionFields sp ++
    (if o.uncompared.isEmpty then [] else [("uncompared", Json.arr (o.uncompared.toArray.map Json.str))])
  -- Lean-side manifest verification on `--check-cert` before any proof acceptance or short-circuit.
  if let some dir := o.checkCert then
    unless ← (System.FilePath.mk dir).pathExists do
      throw (result "error" (("reason", Json.str s!"certificate directory does not exist: {dir}") :: base))
    if let some err ← verifyCertManifest dir o sp.kernel (some k2Name) then
      throw (result "error" (("reason", Json.str err) :: base))
  -- Refute-first concrete sample checks (witness first if declared, break on first counterexample).
  let mut eqCex : Option Json := none
  let mut samplesPassedReq : Nat := 0
  if !sp.witnesses.isEmpty then
    match runOnEquiv c1 c2 o.uncompared s (witnessInputs c1) "witness" with
    | .ok (reqOk, .cex j) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
      eqCex := some j
    | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok (reqOk, _) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
    | .error e => unknown e base
  if eqCex.isNone then
    for k in [0:o.samples] do
      match runOnEquiv c1 c2 o.uncompared s (sampleInputs c1 o.seed k) s!"sample {k}" with
      | .ok (reqOk, .cex j) =>
        if reqOk then samplesPassedReq := samplesPassedReq + 1
        eqCex := some j
        break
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
  -- Hard non-vacuity gate: fail closed (status: unknown, no cert written) if requires is UNSAT or unproven SAT.
  let (vacErr?, vac) ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
  if let some why := vacErr? then
    unknown why (base ++ vac ++ [("times", times [])])
  -- Empty-write and asymmetric-empty-write guards: fail closed unless `allow_noop` is declared.
  if s.emptyWrites && !sp.allowNoop then
    unknown "both kernels produced zero writes to compared buffers (add allow_noop to permit)"
      (base ++ [("empty_writes", Json.bool true), ("times", times [])])
  if s.asymmetricEmptyWrites && !sp.allowNoop then
    unknown "only one kernel produced memory writes (asymmetric empty writes; add allow_noop to permit)"
      (base ++ [("asymmetric_empty_writes", Json.bool true), ("times", times [])])
  -- Optional `ensure_written` coverage enforcement.
  if !sp.ensureWritten.isEmpty then
    if let some err := checkEnsureWritten c1 s.res1 "kernel1" then
      unknown err (base ++ [("times", times [])])
    if let some err := checkEnsureWritten c2 s.res2 "kernel2" then
      unknown err (base ++ [("times", times [])])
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
          | some dir => pure (Json.str dir)
          | none => pure (Json.str "none: the goal is the constant true")
      return result "proved" (base ++ vac ++ [("mode", Json.str "trivial"), ("certificate", cert),
        ("times", times [])])
  if let some dir := o.checkCert then
    let slicesDir : System.FilePath := dir ++ "/slices"
    if ← slicesDir.pathExists then
      let mut stepsArr : Array (Array LRAT.IntAction) := Array.mkEmpty s.sliceGoals.size
      for k in [0:s.sliceGoals.size] do
        let lp : System.FilePath := s!"{dir}/slices/{k}.lrat"
        if ← lp.pathExists then
          let raw ← IO.FS.readBinFile lp
          match proofSteps raw with
          | some st => stepsArr := stepsArr.push st
          | none =>
            throw (result "error" (("reason", Json.str s!"the certificate's slice {k} proof could not be parsed (rejected)") :: base))
        else if isSyntacticTrueSlice s.dag.nodes s.sliceGoals[k]! then
          stepsArr := stepsArr.push #[]
        else
          throw (result "error" (("reason", Json.str s!"certificate rejected: missing slice {k} proof ({dir}/slices/{k}.lrat)") :: base))
      let ok ← (IO.lazyPure fun _ => proveEquivOKSliced s stepsArr : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ vac ++ [("mode", Json.str "sliced"),
          ("slices", (s.sliceGoals.size : Json)), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the sliced certificate's proof was rejected" base
    else
      let lp : System.FilePath := dir ++ "/proof.lrat"
      unless ← lp.pathExists do
        throw (result "error" (("reason", Json.str s!"certificate rejected: missing proof.lrat in {dir}") :: base))
      let proof ← IO.FS.readBinFile lp
      let eqOk ← (IO.lazyPure fun _ => certifiedEquiv s proof : IO Bool)
      let t3 ← IO.monoMsNow
      if eqOk then
        return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", Json.str dir),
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
    ("obligations", (s.res.obls.size : Json))] ++ assumptionFields sp
  -- Lean-side manifest verification on `--check-cert` before any proof acceptance or short-circuit.
  if let some dir := o.checkCert then
    unless ← (System.FilePath.mk dir).pathExists do
      throw (result "error" (("reason", Json.str s!"certificate directory does not exist: {dir}") :: base))
    if let some err ← verifyCertManifest dir o sp.kernel none then
      throw (result "error" (("reason", Json.str err) :: base))
  -- Refute-first concrete samples: check symbolic agreement, witness first, break on first cex.
  let mut cex : Option Json := none
  let mut samplesPassedReq : Nat := 0
  let mut zeroFalsified : Bool := false
  let checkZeroFalsified (data : Std.HashMap Nat ByteArray) : Bool :=
    if sp.ensures.isEmpty then false
    else match withInputs c data with
      | .ok m0 =>
        let mZero := zeroWrittenMem m0 s.res
        match c.condsC m0 mZero c.spec.ensures true with
        | .ok ens => ens.any (· == some false)
        | .error _ => false
      | .error _ => false
  if !sp.witnesses.isEmpty then
    let wData := witnessInputs c
    match runOn c s wData "witness" with
    | .ok (reqOk, .cex j) =>
      if reqOk then samplesPassedReq := samplesPassedReq + 1
      cex := some j
    | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok (reqOk, _) =>
      if reqOk then
        samplesPassedReq := samplesPassedReq + 1
        if !zeroFalsified && checkZeroFalsified wData then zeroFalsified := true
    | .error e => unknown e base
  if cex.isNone then
    for k in [0:o.samples] do
      let data := sampleInputs c o.seed k
      match runOn c s data s!"sample {k}" with
      | .ok (reqOk, .cex j) =>
        if reqOk then samplesPassedReq := samplesPassedReq + 1
        cex := some j
        break
      | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
      | .ok (reqOk, _) =>
        if reqOk then
          samplesPassedReq := samplesPassedReq + 1
          if !zeroFalsified && checkZeroFalsified data then zeroFalsified := true
      | .error e => unknown e base
  let base := base ++ [("samples_passed_req", (samplesPassedReq : Json))]
  let t2 ← IO.monoMsNow
  let times (more : List (String × Json)) : Json :=
    Json.mkObj ([("symbolic_ms", ((t1 - t0 : Nat) : Json)), ("samples_ms", ((t2 - t1 : Nat) : Json))] ++ more)
  if let some j := cex then
    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  -- Hard non-vacuity gate: fail closed (status: unknown, no cert written) if requires is UNSAT or unproven SAT.
  let (vacErr?, vac) ← vacuityFields o s samplesPassedReq
  if let some why := vacErr? then
    unknown why (base ++ vac ++ [("times", times [])])
  -- Optional `ensure_written` coverage enforcement.
  if !sp.ensureWritten.isEmpty then
    if let some err := checkEnsureWritten c s.res sp.kernel then
      unknown err (base ++ [("times", times [])])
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
          | some dir => pure (Json.str dir)
          | none => pure (Json.str "none: the goal is the constant true")
      let tight ← if o.checkCert.isNone then checkSpecTightnessRaw o c s zeroFalsified else pure []
      return result "proved" (base ++ vac ++ tight ++ [("mode", Json.str "trivial"), ("certificate", cert),
        ("times", times [])])
  -- a saved certificate: single or sliced
  if let some dir := o.checkCert then
    let slicesDir : System.FilePath := dir ++ "/slices"
    if ← slicesDir.pathExists then
      let mut stepsArr : Array (Array LRAT.IntAction) := Array.mkEmpty s.sliceGoals.size
      for k in [0:s.sliceGoals.size] do
        let lp : System.FilePath := s!"{dir}/slices/{k}.lrat"
        if ← lp.pathExists then
          let raw ← IO.FS.readBinFile lp
          match proofSteps raw with
          | some st => stepsArr := stepsArr.push st
          | none =>
            throw (result "error" (("reason", Json.str s!"the certificate's slice {k} proof could not be parsed (rejected)") :: base))
        else if isSyntacticTrueSlice s.dag.nodes s.sliceGoals[k]! then
          stepsArr := stepsArr.push #[]
        else
          throw (result "error" (("reason", Json.str s!"certificate rejected: missing slice {k} proof ({dir}/slices/{k}.lrat)") :: base))
      let ok ← (IO.lazyPure fun _ => proveOKSliced s stepsArr : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ vac ++ [("mode", Json.str "sliced"),
          ("slices", (s.sliceGoals.size : Json)), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the sliced certificate's proof was rejected" base
    else
      let lp : System.FilePath := dir ++ "/proof.lrat"
      unless ← lp.pathExists do
        throw (result "error" (("reason", Json.str s!"certificate rejected: missing proof.lrat in {dir}") :: base))
      let proof ← IO.FS.readBinFile lp
      let ok ← (IO.lazyPure fun _ => certified s proof : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", Json.str dir),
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
    let tight ← checkSpecTightnessRaw o c s zeroFalsified
    return result "proved" (withDet ++ vac ++ tight ++ [("mode", Json.str "sliced"),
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
    let tight ← checkSpecTightnessRaw o c s zeroFalsified
    return result "proved" (base ++ vac ++ tight ++ [("mode", Json.str "trivial"), ("certificate", cert),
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
    let tight ← checkSpecTightnessRaw o c s zeroFalsified
    return result "proved" (base ++ vac ++ tight ++ [("mode", Json.str "single"), ("certificate", cert),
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
    | "--equiv-tier" :: t :: r, o => do
      let t ← checkVal "--equiv-tier" t
      if t == "bit-exact" || t == "ideal-real" || t == "bounded-error" then
        opts r { o with equivTier := t }
      else
        .error s!"invalid --equiv-tier: {t} (expected bit-exact, ideal-real, or bounded-error)"
    | "--atol" :: v :: r, o => do let v ← checkVal "--atol" v; opts r { o with atol := some v }
    | "--rtol" :: v :: r, o => do let v ← checkVal "--rtol" v; opts r { o with rtol := some v }
    | "--fp-cert" :: p :: r, o => do let p ← checkVal "--fp-cert" p; opts r { o with fpCert := some p }
    | "--symbolic-n" :: p :: r, o => do let p ← checkVal "--symbolic-n" p; opts r { o with symbolicN := some p }
    | "--safety-cert" :: p :: r, o => do let p ← checkVal "--safety-cert" p; opts r { o with safetyCert := some p }
    | "--safety-all" :: p :: r, o => do let p ← checkVal "--safety-all" p; opts r { o with safetyAll := some p }
    | "--kernel" :: k :: r, o => do let k ← checkVal "--kernel" k; opts r { o with safetyKernel := some k }
    | "--grid" :: g :: r, o =>
      match g.toNat? with
      | some n => opts r { o with safetyGrid := n }
      | none => .error s!"invalid --grid: {g}"
    | "--buf-size" :: b :: r, o => do
      let b ← checkVal "--buf-size" b
      match b.splitOn "=" with
      | [idxS, szS] =>
        match idxS.toNat?, szS.toNat? with
        | some i, some sz => opts r { o with safetyBufSizes := o.safetyBufSizes ++ [(i, sz)] }
        | _, _ => .error s!"invalid --buf-size: {b} (expected INDEX=BYTES)"
      | _ => .error s!"invalid --buf-size: {b} (expected INDEX=BYTES)"
    | "--verify-rewrite" :: p :: r, o => do let p ← checkVal "--verify-rewrite" p; opts r { o with verifyRewrite := some p }
    | "--kernel2" :: k :: r, o => do let k ← checkVal "--kernel2" k; opts r { o with kernel2 := some k }
    | "--uncompared" :: u :: r, o => do let u ← checkVal "--uncompared" u; opts r { o with uncompared := o.uncompared ++ [u] }
    | "--allow-unproven-sat" :: r, o => opts r { o with allowUnprovenSat := true }
    | a :: r, o =>
      if a.startsWith "-" then .error s!"unknown or incomplete option: {a}"
      else if o.spec.isEmpty then opts r { o with spec := a }
      else if o.air.isEmpty then opts r { o with air := a }
      else .error s!"unexpected positional argument: {a}"
    | [], o => .ok o
  let usage := "usage: proveCheck SPEC KERNEL.ll [--equiv KERNEL2.ll] [--equiv-tier bit-exact|ideal-real|bounded-error] [--atol V] [--rtol V] [--fp-cert FILE.json] [--symbolic-n FILE.json] [--safety-cert FILE.json] [--safety-all KERNEL.ll --kernel NAME --grid N --buf-size IDX=BYTES] [--verify-rewrite FILE.json] [--kernel2 NAME] [--uncompared NAME] [--allow-unproven-sat] [--cadical PATH] [--timeout S] [--conflicts N] [--samples N] [--seed N] [--jobs N] [--slice|--no-slice] [--only PAT] [--fc INDEX=HEX] [--cert DIR] [--check-cert DIR] [--cache-dir DIR] [--max-steps N] [--max-unroll K]"
  let o ← match opts args { cadical := (sysroot.map (· ++ "/bin/cadical")).getD "cadical" } with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"proveCheck: {e}\n{usage}"
      return 2
  -- Standalone proof-carrying certificate & universal safety modes (zero SAT needed)
  if let some fpPath := o.fpCert then
    let text ← IO.FS.readFile fpPath
    IO.println (AIRLean.Prove.FpCert.verifyFpCertJson text).compress
    return 0
  if let some symNPath := o.symbolicN then
    let text ← IO.FS.readFile symNPath
    IO.println (AIRLean.Prove.RelSimCheck.verifyParamNCertJson text).compress
    return 0
  if let some rwPath := o.verifyRewrite then
    let text ← IO.FS.readFile rwPath
    let outJson := match Json.parse text with
      | .error e => ProveCheck.result "error" [("reason", Json.str s!"invalid rewrite cert JSON: {e}")]
      | .ok j =>
        match AIRLean.Prove.VerifiedRewrites.RewriteCert.ofJson? j with
        | .error e => ProveCheck.result "error" [("reason", Json.str s!"bad rewrite cert: {e}")]
        | .ok cert =>
          let ok := AIRLean.Prove.VerifiedRewrites.checkRewriteCertB cert
          let errBound := AIRLean.Prove.VerifiedRewrites.totalErrorBound cert
          ProveCheck.result (if ok then "proved" else "refuted") [
            ("mode", Json.str "verified-rewrite"),
            ("steps", (cert.steps.length : Json)),
            ("exact", Json.bool (errBound.m == 0)),
          ]
    IO.println outJson.compress
    return 0
  if let some scPath := o.safetyCert then
    let text ← IO.FS.readFile scPath
    let outJson := match Json.parse text with
      | .error e => ProveCheck.result "error" [("reason", Json.str s!"invalid safety cert JSON: {e}")]
      | .ok j =>
        match AIRLean.Prove.UniversalSafety.UniversalSafetyCert.ofJson? j with
        | .error e => ProveCheck.result "error" [("reason", Json.str s!"bad safety cert: {e}")]
        | .ok cert =>
          let ok := AIRLean.Prove.UniversalSafety.checkUniversalSafetyB cert
          ProveCheck.result (if ok then "proved" else "refuted") [
            ("mode", Json.str "universal-safety-cert"),
            ("grid_dim", (cert.gridDim : Json)),
          ]
    IO.println outJson.compress
    return 0
  if let some airPath := o.safetyAll then
    let text ← IO.FS.readFile airPath
    let kname := o.safetyKernel.getD ""
    let outJson := match AIRLean.IR.Parse.parseModule text.toUTF8 with
      | .error e => ProveCheck.result "error" [("reason", Json.str s!"AIR parse failed: {e.msg}")]
      | .ok m =>
        let rep := AIRLean.Prove.UniversalSafety.analyzeModuleUniversalSafety m kname o.safetyGrid o.safetyBufSizes
        rep.toJson
    IO.println outJson.compress
    return 0
  if o.spec.isEmpty || o.air.isEmpty then
    IO.eprintln usage
    return 2
  if o.equivTier == "bounded-error" then
    IO.println (ProveCheck.result "unknown" [
      ("equiv_tier", Json.str "bounded-error"),
      ("reason", Json.str "bounded-error equivalence requires an explicit --fp-cert FpErrorCert JSON for Lean roundoff certification"),
    ]).compress
    return 0
  if o.cert.isSome && o.checkCert.isSome then
    IO.println (ProveCheck.result "error"
      [("reason", Json.str "--cert and --check-cert cannot be combined")]).compress
    return 0
  if !o.only.isEmpty && (o.cert.isSome || o.checkCert.isSome) then
    IO.println (ProveCheck.result "error"
      [("reason", Json.str "--only cannot be combined with --cert or --check-cert")]).compress
    return 0
  if o.equivTier != "bit-exact" && o.equiv.isNone then
    IO.println (ProveCheck.result "error"
      [("reason", Json.str "--equiv-tier requires --equiv")]).compress
    return 0
  if o.equivTier == "ideal-real" && (o.cert.isSome || o.checkCert.isSome) then
    IO.println (ProveCheck.result "error"
      [("reason", Json.str "--cert and --check-cert are only supported for --equiv-tier bit-exact")]).compress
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
