import AIRLean.Prove.Goal
import AIRLean.Prove.Equiv
import AIRLean.Prove.PrecisionGateDefs
import AIRLean.Prove.RealBridgeDefs
import AIRLean.Prove.PruneDefs
import AIRLean.Prove.FpCertDefs
import AIRLean.Prove.RelSimCheckDefs
import AIRLean.Prove.UniversalSafetyDefs
import AIRLean.Prove.VerifiedRewritesDefs
import AIRLean.Rec.Sha256
import AIRLean.Rec.Codec
import AIRLean.Symb.DivFactDefs
import AIRLean.IR.Parse
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

namespace AIRLean.Cmd.ProveCheck

/-! `lake exe airlean-bin proveCheck`: proves or refutes whether a Metal AIR kernel satisfies a
specification (or equivalence with `--equiv`) using symbolic evaluation (`AIRLean.Prove`),
concrete sampling, CaDiCaL + Lean-verified LRAT proofs, and standalone proof-carrying certificates. -/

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

def parseHexBytes (s : String) : Option ByteArray :=
  (AIRLean.Rec.Codec.unhex s).toOption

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

private def errM {α : Type} (why : String) (extra : List (String × Json) := []) : M α :=
  throw (result "error" (("reason", Json.str why) :: extra))

/-! ## Inputs -/

def rnd (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

private def dyadicF32 : Array UInt64 :=
  #[0x00000000, 0x3f000000, 0xbf000000, 0x3e800000, 0xbe800000, 0x3f800000, 0xbf800000, 0x3e000000]
private def dyadicF16 : Array UInt64 :=
  #[0x0000, 0x3800, 0xb800, 0x3400, 0xb400, 0x3c00, 0xbc00, 0x3000]
private def dyadicF64 : Array UInt64 :=
  #[0x0000000000000000, 0x3fe0000000000000, 0xbfe0000000000000, 0x3fd0000000000000,
    0xbfd0000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x3fc0000000000000]

/-- Bit patterns of small signed dyadic rationals in `[-1, 1]`. -/
def dyadicFloatBits (kind : FKind) (idx : Nat) : UInt64 :=
  let i := idx % 8
  match kind with
  | .float => dyadicF32[i]! | .half => dyadicF16[i]!
  | .bfloat => dyadicF32[i]! >>> 16 | .double => dyadicF64[i]!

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
      for i in [0:b.ty.size] do d := d.push (v >>> (8 * i).toUInt64).toUInt8
    out := out.insert al d
  out

/-- Zero-initialized contents for every non-fixed buffer in `c`. -/
def zeroNonFixedData (c : Ctx) : Std.HashMap Nat ByteArray := Id.run do
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b, _, al) in c.setup.bufAt do
    if b.fixed.isNone then out := out.insert al (zeros (b.count * b.ty.size))
  out

/-- Input assignment seeded from declared `witness BUF[IDX] = VAL` statements (zeros elsewhere). -/
def witnessInputs (c : Ctx) : Std.HashMap Nat ByteArray := Id.run do
  let mut out := zeroNonFixedData c
  for (bname, idx, val) in c.spec.witnesses do
    if let some (b, _, al) := c.setup.bufAt.find? (·.1.name == bname) then
      if b.fixed.isSome || idx ≥ b.count then continue
      let mut bs := out.getD al (zeros (b.count * b.ty.size))
      let bits : UInt64 := match b.ty with
        | .int w _ =>
          let m := 2 ^ w
          UInt64.ofNat (if val ≥ 0 then val.toNat % m else (m - ((-val).toNat % m)) % m)
        | .flt kind =>
          let u : UInt64 := if val ≥ 0 then UInt64.ofNat val.toNat else (0 : UInt64) - UInt64.ofNat (-val).toNat
          (Float.itof true 64 kind u).bits
        | .bool => if val == 0 then 0 else 1
      for i in [0:b.ty.size] do
        let off := idx * b.ty.size + i
        if off < bs.size then bs := bs.set! off (bits >>> (8 * i).toUInt64).toUInt8
      out := out.insert al bs
  out

private def modelInputsWith (c : Ctx) (inputs : Std.HashMap Nat Loc) (env : Nat → Nat)
    (canonBase? : Option Nat := none) : Std.HashMap Nat ByteArray := Id.run do
  let mut out := zeroNonFixedData c
  for (k, l) in inputs.toList do
    let al := match canonBase? with
      | some base =>
        if base ≤ l.alloc then (c.setup.bufAt[l.alloc - base]?).map (·.2.2) |>.getD l.alloc
        else l.alloc
      | none => l.alloc
    if let some bs := out.get? al then
      if l.off < bs.size then out := out.insert al (bs.set! l.off (env k).toUInt8)
  out

def modelInputs (c : Ctx) (d : Dag) (env : Nat → Nat) : Std.HashMap Nat ByteArray :=
  modelInputsWith c d.inputs env

def modelInputsEquiv (c1 : Ctx) (s : EquivSym) (env : Nat → Nat) : Std.HashMap Nat ByteArray :=
  modelInputsWith c1 s.dag.inputs env (some s.canonBase)

def bufJson (c : Ctx) (m : Mem) : Json :=
  Json.mkObj (c.setup.bufAt.toList.map fun (b, _, al) =>
    (b.name, Json.mkObj [("slot", b.slot), ("type", b.ty.name),
      ("hex", Group.hex ((m.get? al).map (·.data) |>.getD .empty))]))

/-! ## Concrete runs -/

inductive Shown where
  | cex (j : Json) | fine | nothing | disagree (why : String)

def failedConds (cs : Array Cond) (vs : Array (Option Bool)) : Json :=
  Json.arr ((cs.zip vs).filterMap fun (c, v) => if v == some false then some (Json.str c.text) else none)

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
      ("failed", failedConds c.spec.ensures ens), ("inputs", bufJson c m0), ("outputs", bufJson c m1)]))

def reqsHold (c : Ctx) (m0 : Mem) : Except String Bool :=
  (·.all (· == some true)) <$> c.condsC m0 m0 c.spec.requires false

def checkSymConcrete (c : Ctx) (m0 : Mem) (vals : Array PBV) (res : GRes) (r : CEnd)
    (tag : String := "") : Option String := Id.run do
  let oblOk := res.obls.all fun (o, _) => argNat vals 1 o == 1
  let pfx := if tag.isEmpty then "the " else s!"{tag}: "
  match r with
  | .other why => if oblOk then return some s!"{pfx}concrete run stops ({why}), every obligation holds" else none
  | .fault why => if oblOk then return some s!"{pfx}concrete run faults ({why}), every obligation holds" else none
  | .ok m1 _ =>
    if oblOk && !res.stuck then
      for i in [0:c.setup.mem.allocs.size] do
        let a := c.setup.mem.allocs[i]!
        if a.kind == .threadgroup then continue
        for off in [0:a.data.size] do
          let l : Loc := { space := a.as, alloc := firstId + i, off }
          let want := (res.mem.get? l).elim (memByte m0 l) (argNat vals 8)
          if want != memByte m1 l then
            let bp := if tag.isEmpty then "" else s!"{tag}: "
            return some s!"{bp}byte {off} of {a.name}: symbolic {want}, concrete {memByte m1 l}"
    return none

def runOn (c : Ctx) (s : Sym) (data : Std.HashMap Nat ByteArray) (origin : String) :
    Except String (Bool × Shown) := do
  let m0 ← withInputs c data
  let vals := s.dag.evalC m0
  let reqOk ← reqsHold c m0
  let r := concreteRun c m0
  if let some why := checkSymConcrete c m0 vals s.res r then return (reqOk, .disagree why)
  if !reqOk then return (reqOk, .nothing)
  let broken := (s.res.obls.filterMap fun (o, w) =>
    if argNat vals 1 o == 1 then none else some w).toList.eraseDups.toArray
  if broken.contains udivCondWhy then return (reqOk, .nothing)
  match ← cexOf c m0 r origin broken with
  | some j => pure (reqOk, .cex j)
  | none => pure (reqOk, if r matches .ok .. then .fine else .nothing)

def witness (o : Opts) (c : Ctx) : Except String (Option Json) := do
  for k in [0:o.samples] do
    let m0 ← withInputs c (sampleInputs c o.seed k)
    if !(← reqsHold c m0) then continue
    if let some j ← cexOf c m0 (concreteRun c m0) s!"sample {k}" #[] then return some j
  pure none

/-! ## Solving -/

def proofSteps (proof : ByteArray) : Option (Array LRAT.IntAction) :=
  match LRAT.parseLRATProof proof with
  | .ok steps => some ((Lean.Meta.Tactic.BVDecide.LRAT.trim steps).toOption.getD steps)
  | .error _ => none

def certified (s : Sym) (proof : ByteArray) : Bool :=
  (proofSteps proof).elim false (proveOKSym s)

inductive Sat where
  | constTrue (blastMs : Nat)
  | valid (cnf : String) (proof : ByteArray) (steps : Array LRAT.IntAction)
      (clauses : Nat) (cached : Bool) (times : List (String × Json))
  | model (env : Nat → Nat)
  | unknown (why : String)

def writeCacheAtomic (dir : String) (cp : System.FilePath) (proof : ByteArray) : IO Unit := do
  let tmp : System.FilePath := s!"{cp}.tmp.{← IO.monoNanosNow}"
  try IO.FS.createDirAll dir; IO.FS.writeBinFile tmp proof; IO.FS.rename tmp cp
  catch _ => try IO.FS.removeFile tmp catch _ => pure ()

def pruneCertDir (dir : String) : IO Unit := do
  for f in ["formula.cnf", "proof.lrat"] do
    let p : System.FilePath := s!"{dir}/{f}"
    try if ← p.pathExists then IO.FS.removeFile p catch _ => pure ()
  let slicesDir : System.FilePath := dir ++ "/slices"
  try if ← slicesDir.pathExists then IO.FS.removeDirAll slicesDir catch _ => pure ()

def solve (o : Opts) (p : Prog) : IO Sat := do
  let t0 ← IO.monoMsNow
  let pf := p.withDivFacts
  let st := pf.simp
  if let .imm v := pf.goal.rep st.reps then
    if v % 2 == 1 then
      if o.cert.isNone then return .constTrue ((← IO.monoMsNow) - t0)
    else return .model (fun _ => 0)
  let bb := (pf.encodeS st).bitblast
  let cnf := AIG.toCNF bb.relabelNat
  let text := cnf.dimacs
  let blastMs := (← IO.monoMsNow) - t0
  let checkLrat (proof : ByteArray) : IO (Option (Array LRAT.IntAction)) :=
    IO.lazyPure fun _ => (proofSteps proof).bind fun steps => if LRAT.check steps cnf then some steps else none
  let mkTimes (satMs checkMs proofBytes cacheHits : Nat) : List (String × Json) :=
    [("blast_ms", (blastMs : Json)), ("sat_ms", (satMs : Json)), ("check_ms", (checkMs : Json)),
     ("clauses", (cnf.clauses.size : Json)), ("proof_bytes", (proofBytes : Json)), ("cache_hits", (cacheHits : Json))]
  let cachePath? : Option System.FilePath := o.cacheDir.map fun dir =>
    System.FilePath.mk s!"{dir}/{AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash text.toUTF8)}.lrat"
  if let some cp := cachePath? then
    if ← cp.pathExists then
      if let some cproof ← (try some <$> IO.FS.readBinFile cp catch _ => pure none) then
        let tC0 ← IO.monoMsNow
        if let some steps ← checkLrat cproof then
          return .valid text cproof steps cnf.clauses.size true (mkTimes 0 ((← IO.monoMsNow) - tC0) cproof.size 1)
  let rmQuiet (path : System.FilePath) : IO Unit := try IO.FS.removeFile path catch _ => pure ()
  let (h, cnfPath) ← IO.FS.createTempFile
  try
    h.putStr text; h.flush
    let (h2, lratPath) ← IO.FS.createTempFile
    try
      h2.flush
      let tS0 ← IO.monoMsNow
      let cadArgs := #[cnfPath.toString, lratPath.toString, "--lrat", "--binary=true", "-q", "-t", toString o.timeout, "--shrink=0"]
        ++ (o.conflicts.elim #[] fun cLim => #["-c", toString cLim])
      let out ← IO.Process.output { cmd := o.cadical, args := cadArgs }
      let tS1 ← IO.monoMsNow
      match out.exitCode with
      | 20 =>
        let proof ← IO.FS.readBinFile lratPath
        let some steps ← checkLrat proof | return .unknown "the LRAT proof was rejected"
        let t3 ← IO.monoMsNow
        if let (some dir, some cp) := (o.cacheDir, cachePath?) then writeCacheAtomic dir cp proof
        return .valid text proof steps cnf.clauses.size false (mkTimes (tS1 - tS0) (t3 - tS1) proof.size 0)
      | 10 => return .model (modelVars pf.nodes bb (parseModel out.stdout))
      | 0 => return .unknown (if o.conflicts.isSome then "solver conflict or time limit" else "solver time limit")
      | c => return .unknown s!"cadical exit {c}: {out.stderr.take 200}"
    finally rmQuiet lratPath
  finally rmQuiet cnfPath

inductive SliceOut where
  | constTrue (ms : Nat)
  | valid (cnf : String) (proof : ByteArray) (steps : Array LRAT.IntAction)
      (clauses : Nat) (proofBytes : Nat) (cached : Bool) (ms : Nat)
  | model (old : Array Nat) (env : Nat → Nat) (ms : Nat)
  | unknown (why : String) (ms : Nat)

structure ProgKey where
  nodes : Array Node
  goal : Arg
  deriving BEq, Hashable, Inhabited

def solveOnePruned (o : Opts) (pk : Prog) (oldk : Array Nat) : IO SliceOut := do
  let t0 ← IO.monoMsNow
  let raw : SliceOut ←
    if !pk.wf then pure (.unknown "internal: a sliced formula is not well formed" 0)
    else if let .imm v := pk.goal then pure (if v % 2 == 1 then .constTrue 0 else .model oldk (fun _ => 0) 0)
    else match ← solve o pk with
      | .constTrue _ => pure (.constTrue 0)
      | .valid cnf proof steps clauses cached _ => pure (.valid cnf proof steps clauses proof.size cached 0)
      | .model env => pure (.model oldk env 0)
      | .unknown why => pure (.unknown why 0)
  let ms := (← IO.monoMsNow) - t0
  return match raw with
    | .constTrue _ => .constTrue ms
    | .valid cnf proof steps clauses pb cached _ => .valid cnf proof steps clauses pb cached ms
    | .model old env _ => .model old env ms
    | .unknown why _ => .unknown why ms

def adaptDupSliceOut (oldk : Array Nat) : SliceOut → SliceOut
  | .constTrue _ => .constTrue 0
  | .valid cnf proof steps clauses proofBytes _ _ => .valid cnf proof steps clauses proofBytes false 0
  | .model _ env _ => .model oldk env 0
  | .unknown why _ => .unknown why 0

def solveSliceIndicesRaw (o : Opts) (nodes : Array Node) (goals : Array Arg) (idxs : Array Nat) :
    IO (Array (Nat × SliceOut)) := do
  let mut allItems : Array (Nat × ProgKey × Array Nat) := Array.mkEmpty idxs.size
  let mut unique : Array (ProgKey × Prog × Array Nat) := #[]
  let mut seen : Std.HashSet ProgKey := {}
  for k in idxs do
    let (pk, oldk) := prune nodes goals[k]!
    let key : ProgKey := ⟨pk.nodes, pk.goal⟩
    allItems := allItems.push (k, key, oldk)
    if !seen.contains key then seen := seen.insert key; unique := unique.push (key, pk, oldk)
  let batch := max 1 o.jobs
  let mut solved : Std.HashMap ProgKey SliceOut := {}
  let mut i := 0
  while i < unique.size do
    let hi := min unique.size (i + batch)
    let mut tasks : Array (ProgKey × Task (Except IO.Error SliceOut)) := Array.mkEmpty (hi - i)
    for j in [i:hi] do
      if let some (key, pk, oldk) := unique[j]? then tasks := tasks.push (key, ← IO.asTask (solveOnePruned o pk oldk))
    let mut stop := false; let mut err? : Option IO.Error := none
    for (key, t) in tasks do
      match t.get with
      | .ok r =>
        solved := solved.insert key r
        if r matches .model .. | .unknown .. then stop := true
      | .error e => if err?.isNone then err? := some e; stop := true
    if let some e := err? then throw e
    if stop then break
    i := hi
  let mut outs : Array (Nat × SliceOut) := Array.mkEmpty idxs.size
  let mut emitted : Std.HashSet ProgKey := {}
  for (k, key, oldk) in allItems do
    if let some r := solved.get? key then
      if emitted.contains key then outs := outs.push (k, adaptDupSliceOut oldk r)
      else emitted := emitted.insert key; outs := outs.push (k, r)
  pure outs

def sliceLabelRaw (labels : Array String) (k : Nat) : String := labels.getD k s!"slice[{k}]"

def sliceStats (outs : Array (Nat × SliceOut)) : Nat × Nat × Nat :=
  outs.foldl (fun (cl, pb, ch) (_, x) => match x with
    | .valid _ _ _ c b cached _ => (cl + c, pb + b, ch + if cached then 1 else 0)
    | _ => (cl, pb, ch)) (0, 0, 0)

def sliceDetailJsonRaw (labels : Array String) (k : Nat) (out : SliceOut) : Json :=
  let (status, ms, cached, clauses, extra) := match out with
    | .constTrue ms => ("trivial", ms, false, 0, [])
    | .valid _ _ _ clauses _ cached ms => ("valid", ms, cached, clauses, [])
    | .model _ _ ms => ("counterexample", ms, false, 0, [])
    | .unknown why ms => ("unknown", ms, false, 0, [("reason", Json.str why)])
  Json.mkObj ([("index", (k : Json)), ("label", Json.str (sliceLabelRaw labels k)),
    ("status", Json.str status)] ++ extra ++
    [("ms", (ms : Json)), ("cached", Json.bool cached), ("clauses", (clauses : Json))])

def containsSubstr (s pat : String) : Bool := (s.splitOn pat).length > 1

def matchOnlyRaw (o : Opts) (nGoals : Nat) (labels : Array String) : Array Nat := Id.run do
  let mut idxs : Array Nat := #[]
  for k in [0:nGoals] do
    let lbl := sliceLabelRaw labels k; let kStr := toString k
    if o.only.any fun pat => !pat.isEmpty && (pat == kStr || containsSubstr lbl pat) then idxs := idxs.push k
  idxs

private def buildEnvOld (old : Array Nat) (env : Nat → Nat) : Nat → Nat :=
  let envOld : Std.HashMap Nat Nat := (List.range old.size).foldl (fun m k => m.insert old[k]! (env k)) {}
  (envOld.getD · 0)

private def checkModelOutcome (res : Except String (Bool × Shown))
    (base : List (String × Json)) (times : List (String × Json) → Json)
    (unconfirmedMsg : String := "the solver's counterexample is not confirmed by the concrete semantics (float operations are unknowns of the formula)") :
    M Json :=
  match res with
  | .ok (_, .cex j) => return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
  | .ok _ => unknown unconfirmedMsg base
  | .error e => unknown e base

private def solveBool (o : Opts) (timeoutCap : Nat) (p : Prog) : IO (Option Bool) := do
  unless p.wf do return none
  if let .imm v := p.goal then return some (v % 2 == 1)
  match ← solve { o with timeout := min timeoutCap o.timeout, cacheDir := none, cert := none } p with
  | .constTrue _ | .valid .. => return some true
  | .model .. => return some false
  | .unknown .. => return none

def checkVacuousRaw (o : Opts) (dag : Dag) (reqs : Array Arg) : IO (Option Bool) := do
  if reqs.isEmpty then return some false
  let (d1, pre) := dag.all reqs.toList
  let (d2, negPre) := d1.not1 pre
  solveBool o 10 (prune d2.nodes negPre).1

def vacuityFieldsRaw (o : Opts) (dag : Dag) (reqs : Array Arg) (samplesPassedReq : Nat) :
    IO (Option String × List (String × Json)) := do
  if reqs.isEmpty || samplesPassedReq > 0 then return (none, [("vacuous", Json.bool false)])
  match ← checkVacuousRaw o dag reqs with
  | some true =>
    return (some "precondition (requires) is unsatisfiable (vacuous)",
      [("vacuous", Json.bool true), ("warning", Json.str "precondition (requires) is unsatisfiable (vacuous)")])
  | some false => return (none, [("vacuous", Json.bool false)])
  | none =>
    if o.allowUnprovenSat then
      return (none, [("vacuous", Json.str "unknown"),
        ("warning", Json.str "precondition (requires) satisfiability could not be proved (allowed by --allow-unproven-sat)")])
    else
      return (some "precondition (requires) satisfiability could not be proved (vacuous: unknown; add a witness or pass --allow-unproven-sat)",
        [("vacuous", Json.str "unknown"), ("warning", Json.str "precondition (requires) satisfiability could not be proved")])

/-- Backing (non-aliased-view) buffers declared in `sp`. -/
def backingBufs (sp : Spec) : Array Buf :=
  sp.bufs.filter fun b => !sp.aliases.any (·.1 == b.name)

/-- Explicit modeling assumptions emitted in prove JSON results. -/
def assumptionFields (sp : Spec) : List (String × Json) :=
  if (backingBufs sp).size >= 2 then [("assumptions", Json.arr #[Json.str "A-PROVE-DISJOINT-BUFS"])] else []

def checkEnsureWritten (c : Ctx) (res : GRes) (tag : String) : Option String := Id.run do
  for (bname, lo, hi) in c.spec.ensureWritten do
    let hit := (c.setup.bufAt.find? (·.1.name == bname)).map (fun (b, as, al) => (b, as, al, 0))
      <|> c.setup.aliasAt.find? (·.1.name == bname)
    match hit with
    | none => return some s!"ensure_written: unknown buffer {bname}"
    | some (b, as, al, baseOff) =>
      if hi > b.count then return some s!"ensure_written: range {bname}[{lo}..{hi}] exceeds buffer count {b.count}"
      for elem in [lo:hi] do
        for bi in [0:b.ty.size] do
          if !res.mem.contains { space := as, alloc := al, off := baseOff + elem * b.ty.size + bi } then
            return some s!"ensure_written violated ({tag}): {bname}[{elem}] was not written"
  none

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
              data := ⟨a.data.data.set l.off 0 hOff⟩, wf := a.wf.trans (Array.size_set hOff).symm }
  { m0 with allocs }

def checkSpecTightnessRaw (o : Opts) (c : Ctx) (s : Sym) (zeroFalsified : Bool) :
    IO (List (String × Json)) := do
  if s.ens.isEmpty || zeroFalsified then return []
  let m : DM Arg := do
    let map ← copySpec s.specDag fun l => if s.res.mem.contains l then pure (.imm 0) else c.initByte l
    let pre ← dm (·.all s.reqs.toList)
    let post ← dm (·.all (s.ens.toList.map (mapArg map)))
    dm (·.imp pre post)
  match m.run s.specDag with
  | .error _ => return []
  | .ok (g, d) =>
    if (← solveBool o 2 (prune d.nodes g).1) == some true then
      return [("weak_spec_warning",
        Json.str "constant-zero outputs satisfy requires -> ensures (spec may be under-constrained)")]
    return []

def sha256FileHex (path : System.FilePath) : IO (Except String String) := do
  try return .ok (AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash (← IO.FS.readBinFile path)))
  catch e => return .error s!"cannot read {path}: {e}"

def isSafeRelPath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" && !p.startsWith "\\" && (p.splitOn "..").length == 1

def verifyCertManifest (dir : String) (o : Opts) (kernel1 : String) (kernel2? : Option String) :
    IO (Option String) := do
  let mpath : System.FilePath := dir ++ "/manifest.json"
  if !(← mpath.pathExists) then return none
  let rej (msg : String) := s!"certificate manifest rejected: {msg}"
  let raw ← try IO.FS.readFile mpath catch e => return some (rej s!"cannot read manifest.json ({e})")
  let j ← match Json.parse raw with | .ok j => pure j | .error e => return some (rej s!"malformed JSON ({e})")
  let .obj _ := j | return some (rej "manifest root is not a JSON object")
  let reqStr (k : String) : Except String String :=
    (j.getObjValAs? String k).mapError fun _ => rej s!"missing {k}"
  let checkFieldSha (field : String) (path : System.FilePath) : IO (Option String) := do
    let want ← match ← sha256FileHex path with | .ok h => pure h | .error e => return some (rej e)
    match reqStr field with
    | .error e => return some e
    | .ok h => return if h == want then none else some (rej s!"{field} mismatch")
  if (j.getObjValAs? String "schema").toOption != some "airlean.checks.prove.cert/v1" then
    return some (rej "unknown or missing schema")
  match reqStr "kernel" with
  | .error e => return some e
  | .ok k => if k != kernel1 then return some (rej s!"kernel '{k}' does not match spec kernel '{kernel1}'")
  for (field, path) in [("spec_sha256", o.spec), ("air_sha256", o.air)] do
    if let some err ← checkFieldSha field path then return some err
  match o.equiv with
  | some air2 =>
    if let some err ← checkFieldSha "equiv_air_sha256" air2 then return some err
    let k2Eff := kernel2?.getD kernel1
    match reqStr "kernel2" with
    | .error e => return some e
    | .ok k2 =>
      let okK2 := match o.kernel2 with | some wantK2 => k2 == wantK2 | none => k2 == "" || k2 == k2Eff
      if !okK2 then return some (rej s!"kernel2 '{k2}' does not match expected '{k2Eff}'")
  | none =>
    match j.getObjVal? "equiv_air_sha256" with
    | .ok .null | .error _ => pure ()
    | .ok _ => return some (rej "unexpected equiv_air_sha256 for single-kernel check")
  let .ok (.obj artsObj) := j.getObjVal? "artifacts"
    | return some (rej "missing or malformed artifacts table")
  let mut artMap : Std.HashMap String String := {}
  for (rel, v) in artsObj.toList do
    unless isSafeRelPath rel do return some (rej s!"unsafe artifact path '{rel}'")
    let .str wantHash := v | return some (rej s!"non-string digest for artifact '{rel}'")
    let full : System.FilePath := s!"{dir}/{rel}"
    unless ← full.pathExists do return some (rej s!"missing artifact file '{rel}'")
    match ← sha256FileHex full with
    | .ok gotHash =>
      if gotHash != wantHash then return some (rej s!"artifact '{rel}' sha256 mismatch")
      artMap := artMap.insert rel wantHash
    | .error e => return some (rej e)
  let mode := (j.getObjValAs? String "mode").toOption.getD "single"
  if mode == "single" && !artMap.contains "proof.lrat" then
    return some (rej "single-mode manifest missing proof.lrat artifact")
  return none

def isSyntacticTrueSlice (nodes : Array Node) (g : Arg) : Bool :=
  match (prune nodes g).1.goal with | .imm v => v % 2 == 1 | .node _ => false

/-! ## Equivalence mode (`--equiv`) -/

def certifiedEquiv (s : EquivSym) (proof : ByteArray) : Bool :=
  (proofSteps proof).elim false (proveEquivOKSym s)

def remapInputs (c1 c2 : Ctx) (data1 : Std.HashMap Nat ByteArray) : Std.HashMap Nat ByteArray := Id.run do
  let mut out : Std.HashMap Nat ByteArray := {}
  for (b1, _, al1) in c1.setup.bufAt do
    if let some bs := data1.get? al1 then
      if let some (_, _, al2) := findBufByName c2 b1.name then out := out.insert al2 bs
  out

def equivMemByte (c1 : Ctx) (base : Nat) (m0 : Mem) (l : Loc) : Nat :=
  if base ≤ l.alloc then
    (c1.setup.bufAt[l.alloc - base]?).elim 0 fun (_, _, al1) => memByte m0 { l with alloc := al1 }
  else memByte m0 l

def evalCEquiv (c1 : Ctx) (s : EquivSym) (m0 : Mem) : Array PBV := Id.run do
  let mut vals : Array PBV := Array.mkEmpty s.dag.nodes.size
  for k in [0:s.dag.nodes.size] do
    let n := s.dag.nodes[k]!; let get := getA vals
    let v : PBV := match n.op with
      | .var =>
        match s.dag.inputs.get? k, s.dag.opq.get? k with
        | some l, _ => ⟨BitVec.ofNat n.w (equivMemByte c1 s.canonBase m0 l)⟩
        | none, some o =>
          let a (i : Nat) (arg : Arg) := UInt64.ofNat (arg.val get (o.argWidth i)).toNat
          ⟨BitVec.ofNat n.w (o.eval (a 0 n.a) (a 1 n.b) (a 2 n.c)).toNat⟩
        | none, none => ⟨BitVec.ofNat n.w 0⟩
      | _ => ⟨n.sem k (fun _ => 0) get⟩
    vals := vals.push v
  vals

def diffBuffers (c1 c2 : Ctx) (uncompared : List String) (m1 m2 : Mem) (skipFloat : Bool := false) :
    Array String := Id.run do
  let mut out : Array String := #[]
  for (b1, as1, al1) in c1.setup.bufAt do
    if !comparedBuf uncompared b1 then continue
    if skipFloat && (b1.ty matches .flt _) then continue
    let some (_, as2, al2) := findBufByName c2 b1.name | continue
    let mut bad := false
    for off in [0:b1.count * b1.ty.size] do
      if memByte m1 { space := as1, alloc := al1, off } != memByte m2 { space := as2, alloc := al2, off } then
        bad := true; break
    if bad then out := out.push b1.name
  out

def cexOfEquiv (c1 c2 : Ctx) (uncompared : List String) (m0 : Mem) (r1 r2 : CEnd)
    (origin : String) (broken : Array String) (skipFloat : Bool := false) : Option Json :=
  let faultObj (tag w : String) := some (Json.mkObj [("kind", "fault"), ("fault", s!"{tag}: {w}"),
    ("origin", origin), ("inputs", bufJson c1 m0), ("obligations", Json.arr (broken.map Json.str))])
  match r1, r2 with
  | .fault w, _ => faultObj "kernel1" w
  | _, .fault w => faultObj "kernel2" w
  | .ok m1 u1, .ok m2 u2 =>
    if u1 || u2 then none
    else
      let diffs := diffBuffers c1 c2 uncompared m1 m2 skipFloat
      if diffs.isEmpty then none
      else some (Json.mkObj [("kind", "equiv-mismatch"), ("origin", origin),
        ("diff_buffers", Json.arr (diffs.map Json.str)),
        ("inputs", bufJson c1 m0), ("outputs1", bufJson c1 m1), ("outputs2", bufJson c2 m2)])
  | _, _ => none

def runOnEquiv (c1 c2 : Ctx) (uncompared : List String) (s : EquivSym)
    (data : Std.HashMap Nat ByteArray) (origin : String) (skipFloat : Bool := false) :
    Except String (Bool × Shown) := do
  let m0_1 ← withInputs c1 data
  let m0_2 ← withInputs c2 (remapInputs c1 c2 data)
  let vals := evalCEquiv c1 s m0_1
  let reqOk ← reqsHold c1 m0_1
  let r1 := concreteRun c1 m0_1; let r2 := concreteRun c2 m0_2
  if let some why := checkSymConcrete c1 m0_1 vals s.res1 r1 "kernel1" then return (reqOk, .disagree why)
  if let some why := checkSymConcrete c2 m0_2 vals s.res2 r2 "kernel2" then return (reqOk, .disagree why)
  if !reqOk then return (reqOk, .nothing)
  let oblsOf (tag : String) (res : GRes) :=
    res.obls.filterMap fun (o, w) => if argNat vals 1 o == 1 then none else some s!"{tag}: {w}"
  let b1 := oblsOf "kernel1" s.res1; let b2 := oblsOf "kernel2" s.res2
  if b1.any (· == s!"kernel1: {udivCondWhy}") || b2.any (· == s!"kernel2: {udivCondWhy}") then
    return (reqOk, .nothing)
  let broken := (b1.toList ++ b2.toList).eraseDups.toArray
  match cexOfEquiv c1 c2 uncompared m0_1 r1 r2 origin broken skipFloat with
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

def reachableFunctions (mod : Module) (entry : String) : List IR.Function := Id.run do
  let mut visited : Std.HashSet String := {}; let mut work : List String := [entry]
  let mut out : List IR.Function := []; let mut fuel := mod.functions.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | name :: rest =>
      work := rest
      if visited.contains name then continue
      visited := visited.insert name
      if let some fn := mod.function? name then
        out := out ++ [fn]
        for blk in fn.blocks do
          for ins in blk.instrs do
            if let .call callee _ _ _ := ins.op then
              if !visited.contains callee && (mod.function? callee).isSome then work := callee :: work
  out

def precisionFindingJson (f : PrecisionFinding) : Json :=
  Json.mkObj [("function", Json.str f.function), ("block", Json.str f.block), ("line", (f.line : Json)),
    ("pattern", Json.str f.pattern.code), ("fkind", Json.str (fkindLabel f.fkind)),
    ("trunc_line", (f.truncLine : Json)), ("detail", Json.str f.detail)]

def checkPrecisionGate (mod : Module) (entry : String) : List PrecisionFinding :=
  (reachableFunctions mod entry).flatMap fun fn => if precGateOk fn then [] else analyzeFunction fn

def defaultExpSeeds (count : Nat := 8) : List RealBridge.ExpDualEnv :=
  RealBridge.defaultExpDualSeeds count

def assumptionFieldsIdealReal (sp : Spec) : List (String × Json) :=
  let extra := if (backingBufs sp).size >= 2 then #[Json.str "A-PROVE-DISJOINT-BUFS"] else #[]
  [("assumptions", Json.arr (#[Json.str "A-IDEAL-REAL"] ++ extra))]

/-! ## Shared Pipeline Helpers -/

private def loadCoreInputs (o : Opts) (parsePfx : String) : M (Std.HashMap Nat ByteArray × Spec × Module) := do
  let fcs ← match parseFcs o.fcs with | .ok m => pure m | .error e => errM e
  let sp ← match parseSpec (← IO.FS.readFile o.spec) with | .ok s => pure s | .error e => errM s!"spec: {e}"
  let mod ← match Parse.parseModule (← IO.FS.readBinFile o.air) with
    | .ok m => pure m | .error e => unknown s!"{parsePfx}parse error at line {e.line}: {e.msg}"
  pure (fcs, sp, mod)

private def loadEquivCtxs (o : Opts) (air2 : String) (layoutExtra : List (String × Json) := []) :
    M (Spec × String × Module × Module × Ctx × Ctx) := do
  let (fcs, sp, mod1) ← loadCoreInputs o "kernel1 "
  for u in o.uncompared do
    unless sp.bufs.any (·.name == u) do errM s!"unknown --uncompared buffer: {u}"
  let mod2 ← match Parse.parseModule (← IO.FS.readBinFile air2) with
    | .ok m => pure m | .error e => unknown s!"kernel2 parse error at line {e.line}: {e.msg}"
  let k2Name := o.kernel2.getD sp.kernel
  let c1 ← match mkCtx sp mod1 o.maxSteps fcs o.maxUnroll with | .ok c => pure c | .error e => errM s!"kernel1: {e}"
  let c2 ← match mkCtx { sp with kernel := k2Name } mod2 o.maxSteps fcs o.maxUnroll with
    | .ok c => pure c | .error e => errM s!"kernel2: {e}"
  unless equivLayoutOK c1 c2 do
    unknown "kernels have incompatible memory layouts (spec buffer bindings differ)"
      ([("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name)] ++ layoutExtra)
  pure (sp, k2Name, mod1, mod2, c1, c2)

private def symbolicOrWitness {α : Type} (approxUdiv : Bool) (symRes : Unit → Except String α)
    (baseFields : List (String × Json)) (wit? : Option (Unit → Except String (Option Json))) : M α := do
  let failSym (e : String) : M α := do
    let fields := baseFields ++ [("symbolic", Json.str e)]
    match wit? with
    | none => unknown e fields
    | some runWit => match runWit () with
      | .ok (some j) => throw (result "refuted" (fields ++ [("counterexample", j)]))
      | .ok none => unknown e fields
      | .error e' => unknown s!"{e}; {e'}" fields
  if approxUdiv then failSym "integer division subject to hardware constant-dividend anomaly"
  else match symRes () with
    | .ok s => pure s
    | .error e =>
      if e.startsWith "spec: " then errM e
      failSym e

private def checkCertManifestGuard (o : Opts) (kernel1 : String) (kernel2? : Option String)
    (base : List (String × Json)) : M Unit := do
  if let some dir := o.checkCert then
    unless ← (System.FilePath.mk dir).pathExists do
      errM s!"certificate directory does not exist: {dir}" base
    if let some err ← verifyCertManifest dir o kernel1 kernel2? then errM err base

private def runSamples (c : Ctx) (o : Opts)
    (runFn : Std.HashMap Nat ByteArray → String → Except String (Bool × Shown))
    (base : List (String × Json)) (onPass : Std.HashMap Nat ByteArray → Bool := fun _ => false) :
    M (Option Json × Nat × Bool) := do
  let mut cex : Option Json := none
  let mut passed : Nat := 0
  let mut flag : Bool := false
  let inputs : List (Std.HashMap Nat ByteArray × String) :=
    (if c.spec.witnesses.isEmpty then [] else [(witnessInputs c, "witness")]) ++
    (List.range o.samples).map fun k => (sampleInputs c o.seed k, s!"sample {k}")
  for (data, origin) in inputs do
    match runFn data origin with
    | .ok (reqOk, .cex j) =>
      if reqOk then passed := passed + 1
      cex := some j; break
    | .ok (_, .disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok (reqOk, _) =>
      if reqOk then
        passed := passed + 1
        if !flag && onPass data then flag := true
    | .error e => unknown e base
  pure (cex, passed, flag)

private def checkEquivPreSolveGuards (o : Opts) (c1 c2 : Ctx) (sp : Spec) (s : EquivSym)
    (samplesPassedReq : Nat) (base : List (String × Json)) (times : List (String × Json) → Json) :
    M (List (String × Json)) := do
  let (vacErr?, vac) ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
  if let some why := vacErr? then unknown why (base ++ vac ++ [("times", times [])])
  if s.emptyWrites && !sp.allowNoop then
    unknown "both kernels produced zero writes to compared buffers (add allow_noop to permit)"
      (base ++ [("empty_writes", Json.bool true), ("times", times [])])
  if s.asymmetricEmptyWrites && !sp.allowNoop then
    unknown "only one kernel produced memory writes (asymmetric empty writes; add allow_noop to permit)"
      (base ++ [("asymmetric_empty_writes", Json.bool true), ("times", times [])])
  if !sp.ensureWritten.isEmpty then
    if let some err := checkEnsureWritten c1 s.res1 "kernel1" then unknown err (base ++ [("times", times [])])
    if let some err := checkEnsureWritten c2 s.res2 "kernel2" then unknown err (base ++ [("times", times [])])
  pure vac

private def loadSlicedCertSteps (dir : String) (nodes : Array Node) (sliceGoals : Array Arg)
    (base : List (String × Json)) : M (Array (Array LRAT.IntAction)) := do
  let mut stepsArr : Array (Array LRAT.IntAction) := Array.mkEmpty sliceGoals.size
  for k in [0:sliceGoals.size] do
    let lp : System.FilePath := s!"{dir}/slices/{k}.lrat"
    if ← lp.pathExists then
      match proofSteps (← IO.FS.readBinFile lp) with
      | some st => stepsArr := stepsArr.push st
      | none => errM s!"the certificate's slice {k} proof could not be parsed (rejected)" base
    else if isSyntacticTrueSlice nodes sliceGoals[k]! then stepsArr := stepsArr.push #[]
    else errM s!"certificate rejected: missing slice {k} proof ({dir}/slices/{k}.lrat)" base
  pure stepsArr

private def readSingleCertProof (dir : String) (base : List (String × Json)) : M ByteArray := do
  let lp : System.FilePath := dir ++ "/proof.lrat"
  unless ← lp.pathExists do errM s!"certificate rejected: missing proof.lrat in {dir}" base
  IO.FS.readBinFile lp

private def sliceTimesFields (satMs : Nat) (outs : Array (Nat × SliceOut)) : List (String × Json) :=
  let (totalClauses, totalBytes, cacheHits) := sliceStats outs
  [("sat_ms", (satMs : Json)), ("check_ms", (0 : Json)),
   ("clauses", (totalClauses : Json)), ("proof_bytes", (totalBytes : Json)), ("cache_hits", (cacheHits : Json))]

private def runSatBackend (o : Opts) (nodes : Array Node) (p : Prog) (old : Array Nat)
    (sliceGoals : Array Arg) (sliceLabels : Array String)
    (onModel : Array Nat → (Nat → Nat) → List (String × Json) → M Json)
    (extraProved : IO (List (String × Json)))
    (base vac : List (String × Json)) (times : List (String × Json) → Json) : M Json := do
  let checkSliceOuts (outs : Array (Nat × SliceOut)) (withDet : List (String × Json)) : M (Option Json) := do
    for (_, out) in outs do
      match out with
      | .model oldk env _ => return some (← onModel oldk env withDet)
      | .unknown why _ => unknown why withDet
      | _ => pure ()
    pure none
  if !o.only.isEmpty then
    if o.cert.isSome || o.checkCert.isSome then errM "--only cannot be combined with --cert or --check-cert"
    let sel := matchOnlyRaw o sliceGoals.size sliceLabels
    if sel.isEmpty then
      unknown "no slices matched --only" (base ++ [("total_slices", (sliceGoals.size : Json)),
        ("slice_labels", Json.arr (sliceLabels.map Json.str))])
    let tS0 ← IO.monoMsNow
    let outs ← solveSliceIndicesRaw o nodes sliceGoals sel
    let satMs := (← IO.monoMsNow) - tS0
    let withDet := base ++ [("slice_details", Json.arr (outs.map fun (k, out) => sliceDetailJsonRaw sliceLabels k out)),
      ("selected_slices", (sel.size : Json)), ("total_slices", (sliceGoals.size : Json)), ("partial", Json.bool true)]
    if let some r ← checkSliceOuts outs withDet then return r
    return result "partial" (withDet ++ [("mode", Json.str "only"),
      ("reason", Json.str s!"checked {sel.size} of {sliceGoals.size} slices (--only); not a full proof"),
      ("times", times (sliceTimesFields satMs outs))])
  let useSlice := match o.slice with | some b => b && sliceGoals.size > 0 | none => o.cert.isNone && sliceGoals.size > 1
  if useSlice then
    let tS0 ← IO.monoMsNow
    let outs ← solveSliceIndicesRaw o nodes sliceGoals (Array.range sliceGoals.size)
    let satMs := (← IO.monoMsNow) - tS0
    let withDet := base ++ [("slice_details", Json.arr (outs.map fun (k, out) => sliceDetailJsonRaw sliceLabels k out))]
    if let some r ← checkSliceOuts outs withDet then return r
    if outs.size != sliceGoals.size then unknown "internal: incomplete slice results" withDet
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir; pruneCertDir dir; IO.FS.createDirAll (dir ++ "/slices")
        for (k, out) in outs do
          if let .valid cnf proof _ _ _ _ _ := out then
            IO.FS.writeFile s!"{dir}/slices/{k}.cnf" cnf
            IO.FS.writeBinFile s!"{dir}/slices/{k}.lrat" proof
        pure (Json.str dir)
      | none => pure Json.null
    return result "proved" (withDet ++ vac ++ (← extraProved) ++ [("mode", Json.str "sliced"),
      ("slices", (sliceGoals.size : Json)), ("certificate", cert), ("times", times (sliceTimesFields satMs outs))])
  match ← solve o p with
  | .constTrue blastMs =>
    let cert ← match o.cert with
      | some dir => IO.FS.createDirAll dir; pruneCertDir dir; pure (Json.str dir)
      | none => pure (Json.str "none: the goal simplified to true")
    return result "proved" (base ++ vac ++ (← extraProved) ++ [("mode", Json.str "trivial"), ("certificate", cert),
      ("times", times [("blast_ms", (blastMs : Json)), ("sat_ms", (0 : Json)),
        ("check_ms", (0 : Json)), ("clauses", (0 : Json)), ("proof_bytes", (0 : Json)), ("cache_hits", (0 : Json))])])
  | .valid cnf proof _ _ _ tm =>
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir; pruneCertDir dir
        IO.FS.writeFile (dir ++ "/formula.cnf") cnf; IO.FS.writeBinFile (dir ++ "/proof.lrat") proof
        pure (Json.str dir)
      | none => pure Json.null
    return result "proved" (base ++ vac ++ (← extraProved) ++ [("mode", Json.str "single"), ("certificate", cert),
      ("times", times tm)])
  | .unknown why => unknown why base
  | .model env => onModel old env base

/-! ## Ideal-Real, Bit-Exact Equivalence, and Single-Kernel Runners -/

def runEquivIdealReal (o : Opts) (air2 : String) : M Json := do
  let t0 ← IO.monoMsNow
  let (sp, k2Name, mod1, mod2, c1, c2) ← loadEquivCtxs o air2 [("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real")]
  let hdr : List (String × Json) := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
    ("equiv", Json.bool true), ("equiv_tier", Json.str "ideal-real")]
  let pfind := checkPrecisionGate mod1 sp.kernel ++ checkPrecisionGate mod2 k2Name
  if !pfind.isEmpty then
    unknown "precision gate failed: loop-carried or exp-input narrowing fptrunc detected"
      (hdr ++ [("precision_findings", Json.arr (pfind.toArray.map precisionFindingJson))] ++ assumptionFieldsIdealReal sp)
  let s ← symbolicOrWitness (hasApproxUdiv c1.prog || hasApproxUdiv c2.prog)
    (fun _ => symEquiv c1 c2 o.uncompared) hdr none
  let t1 ← IO.monoMsNow
  let base : List (String × Json) := hdr ++ [("out_bytes", (s.outLocs.size : Json)),
    ("dag_nodes", (s.dag.nodes.size : Json)), ("obligations", ((s.res1.obls.size + s.res2.obls.size : Nat) : Json))] ++
    assumptionFieldsIdealReal sp ++
    (if o.uncompared.isEmpty then [] else [("uncompared", Json.arr (o.uncompared.toArray.map Json.str))])
  let (eqCex, samplesPassedReq, _) ← runSamples c1 o (fun d org => runOnEquiv c1 c2 o.uncompared s d org true) base
  let base := base ++ [("samples_passed_req", (samplesPassedReq : Json))]
  let t2 ← IO.monoMsNow
  let times (more : List (String × Json)) : Json :=
    Json.mkObj ([("symbolic_ms", ((t1 - t0 : Nat) : Json)), ("samples_ms", ((t2 - t1 : Nat) : Json))] ++ more)
  if let some j := eqCex then
    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  let vac ← checkEquivPreSolveGuards o c1 c2 sp s samplesPassedReq base times
  unless proveEquivHeaderOK s do unknown "internal: symbolic DAG well-formedness check failed" base
  let init1 := equivInitByte c1 c1 s.canonBase; let init2 := equivInitByte c1 c2 s.canonBase
  let buildSafeGoal : DM Arg := do
    let mut nonFloatEqs : List Arg := []
    for (l1, l2) in s.outPairs do
      let isFlt := (findBufByAlloc c1 l1.alloc).elim false fun (b1, _, _) => (b1.ty matches .flt _)
      if !isFlt then
        nonFloatEqs := nonFloatEqs ++ [← dm (·.eq 8 (← finalByteWith init1 s.res1 l1) (← finalByteWith init2 s.res2 l2))]
    dm (·.imp (← dm (·.all s.reqs.toList))
      (← dm (·.all (s.res1.obls.toList.map (·.1) ++ s.res2.obls.toList.map (·.1) ++ nonFloatEqs))))
  let (safeGoal, dag1) ← match buildSafeGoal.run s.dag with
    | .ok r => pure r | .error e => unknown s!"ideal-real safety goal construction failed: {e}" base
  let (pSafe, oldSafe) := prune dag1.nodes safeGoal
  unless pSafe.wf do unknown "internal: ideal-real safety formula is not well formed" base
  if !(match pSafe.goal with | .imm v => v % 2 == 1 | _ => false) then
    match ← solve o pSafe with
    | .constTrue _ | .valid .. => pure ()
    | .unknown why => unknown why base
    | .model env =>
      return ← checkModelOutcome
        (runOnEquiv c1 c2 o.uncompared s (modelInputsEquiv c1 s (buildEnvOld oldSafe env)) "solver" true)
        base times "safety obligation or non-float buffer equivalence not confirmed"
  let seeds := defaultExpSeeds 8
  let mut curDag := dag1; let mut checkedFloatElems : Nat := 0
  for (b1, as1, al1) in c1.setup.bufAt do
    if !comparedBuf o.uncompared b1 then continue
    let .flt fk := b1.ty | continue
    let some (_, as2, al2) := findBufByName c2 b1.name | continue
    let sz := fk.bits / 8
    for elem in [0:b1.count] do
      let touched := (List.range sz).any fun bi =>
        s.res1.mem.contains { space := as1, alloc := al1, off := elem * sz + bi } ||
        s.res2.mem.contains { space := as2, alloc := al2, off := elem * sz + bi }
      if !touched then continue
      let mkElem : DM (Arg × Arg) := do
        let bs1 ← (Array.range sz).mapM fun bi => finalByteWith init1 s.res1 { space := as1, alloc := al1, off := elem * sz + bi }
        let bs2 ← (Array.range sz).mapM fun bi => finalByteWith init2 s.res2 { space := as2, alloc := al2, off := elem * sz + bi }
        pure (← concatBytes bs1, ← concatBytes bs2)
      let ((a1, a2), dagNext) ← match mkElem.run curDag with
        | .ok r => pure r | .error e => unknown s!"ideal-real float output reconstruction failed for {b1.name}[{elem}]: {e}" base
      curDag := dagNext
      let (_, e1, e2) ← match RealBridge.dagPairToExpReal? curDag a1 curDag a2 (some fk) with
        | .ok r => pure r | .error e => unknown s!"ideal-real lifting failed for {b1.name}[{elem}]: {e}" (base ++ [("times", times [])])
      if (RealBridge.schwartzZippelRefuteExpDualB e1 e2 seeds).isSome then
        let cex := Json.mkObj [("kind", Json.str "ideal-real-mismatch"), ("origin", Json.str "schwartz-zippel"),
          ("buffer", Json.str b1.name), ("element", (elem : Json)), ("diff_buffers", Json.arr #[Json.str b1.name])]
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
  if o.equivTier == "ideal-real" then return ← runEquivIdealReal o air2
  let t0 ← IO.monoMsNow
  let (sp, k2Name, _, _, c1, c2) ← loadEquivCtxs o air2
  let s ← symbolicOrWitness (hasApproxUdiv c1.prog || hasApproxUdiv c2.prog)
    (fun _ => symEquiv c1 c2 o.uncompared) [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name)]
    (some fun _ => witnessEquiv o c1 c2)
  let t1 ← IO.monoMsNow
  let base : List (String × Json) := [("kernel", Json.str sp.kernel), ("kernel2", Json.str k2Name),
    ("equiv", Json.bool true), ("out_bytes", (s.outLocs.size : Json)), ("dag_nodes", (s.dag.nodes.size : Json)),
    ("obligations", ((s.res1.obls.size + s.res2.obls.size : Nat) : Json))] ++ assumptionFields sp ++
    (if o.uncompared.isEmpty then [] else [("uncompared", Json.arr (o.uncompared.toArray.map Json.str))])
  checkCertManifestGuard o sp.kernel (some k2Name) base
  let (eqCex, samplesPassedReq, _) ← runSamples c1 o (fun d org => runOnEquiv c1 c2 o.uncompared s d org) base
  let base := base ++ [("samples_passed_req", (samplesPassedReq : Json))]
  let t2 ← IO.monoMsNow
  let times (more : List (String × Json)) : Json :=
    Json.mkObj ([("symbolic_ms", ((t1 - t0 : Nat) : Json)), ("samples_ms", ((t2 - t1 : Nat) : Json))] ++ more)
  if let some j := eqCex then
    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  let vac ← checkEquivPreSolveGuards o c1 c2 sp s samplesPassedReq base times
  let (p, old) := prune s.dag.nodes s.goal
  unless p.wf do unknown "internal: the formula is not well formed" base
  let base := base ++ [("formula_nodes", (p.nodes.size : Json))]
  if let .imm v := p.goal then
    if v % 2 == 1 && proveEquivOKSym s #[] then
      let cert ← match o.cert with
        | some dir => IO.FS.createDirAll dir; pruneCertDir dir; pure (Json.str dir)
        | none => pure (Json.str (o.checkCert.getD "none: the goal is the constant true"))
      return result "proved" (base ++ vac ++ [("mode", Json.str "trivial"), ("certificate", cert), ("times", times [])])
  if let some dir := o.checkCert then
    if ← (System.FilePath.mk (dir ++ "/slices")).pathExists then
      let stepsArr ← loadSlicedCertSteps dir s.dag.nodes s.sliceGoals base
      let ok ← (IO.lazyPure fun _ => proveEquivOKSliced s stepsArr : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ vac ++ [("mode", Json.str "sliced"),
          ("slices", (s.sliceGoals.size : Json)), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the sliced certificate's proof was rejected" base
    else
      let proof ← readSingleCertProof dir base
      let eqOk ← (IO.lazyPure fun _ => certifiedEquiv s proof : IO Bool)
      let t3 ← IO.monoMsNow
      if eqOk then
        return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the certificate's proof was rejected" base
  unless proveEquivHeaderOK s do unknown "internal: symbolic DAG well-formedness check failed" base
  runSatBackend o s.dag.nodes p old s.sliceGoals s.sliceLabels
    (fun oldk env b => checkModelOutcome (runOnEquiv c1 c2 o.uncompared s (modelInputsEquiv c1 s (buildEnvOld oldk env)) "solver") b times)
    (pure []) base vac times

/-! ## Main -/

def run (o : Opts) : M Json := do
  let t0 ← IO.monoMsNow
  let (fcs, sp, mod) ← loadCoreInputs o ""
  let c ← match mkCtx sp mod o.maxSteps fcs o.maxUnroll with | .ok c => pure c | .error e => errM e
  let s ← symbolicOrWitness (hasApproxUdiv c.prog) (fun _ => symGoal c)
    [("kernel", Json.str sp.kernel)] (some fun _ => witness o c)
  let t1 ← IO.monoMsNow
  let base : List (String × Json) := [("kernel", Json.str sp.kernel),
    ("intervals", (s.res.intervals : Json)), ("dag_nodes", (s.dag.nodes.size : Json)),
    ("obligations", (s.res.obls.size : Json))] ++ assumptionFields sp
  checkCertManifestGuard o sp.kernel none base
  let checkZeroFalsified (data : Std.HashMap Nat ByteArray) : Bool :=
    if sp.ensures.isEmpty then false
    else match withInputs c data with
      | .ok m0 => match c.condsC m0 (zeroWrittenMem m0 s.res) c.spec.ensures true with
        | .ok ens => ens.any (· == some false) | .error _ => false
      | .error _ => false
  let (cex, samplesPassedReq, zeroFalsified) ← runSamples c o (runOn c s) base checkZeroFalsified
  let base := base ++ [("samples_passed_req", (samplesPassedReq : Json))]
  let t2 ← IO.monoMsNow
  let times (more : List (String × Json)) : Json :=
    Json.mkObj ([("symbolic_ms", ((t1 - t0 : Nat) : Json)), ("samples_ms", ((t2 - t1 : Nat) : Json))] ++ more)
  if let some j := cex then
    return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
  let (vacErr?, vac) ← vacuityFieldsRaw o s.dag s.reqs samplesPassedReq
  if let some why := vacErr? then unknown why (base ++ vac ++ [("times", times [])])
  if !sp.ensureWritten.isEmpty then
    if let some err := checkEnsureWritten c s.res sp.kernel then unknown err (base ++ [("times", times [])])
  let (p, old) := prune s.dag.nodes s.goal
  unless p.wf do unknown "internal: the formula is not well formed" base
  let base := base ++ [("formula_nodes", (p.nodes.size : Json))]
  if let .imm v := p.goal then
    if v % 2 == 1 && proveOKSym s #[] then
      let cert ← match o.cert with
        | some dir => IO.FS.createDirAll dir; pruneCertDir dir; pure (Json.str dir)
        | none => pure (Json.str (o.checkCert.getD "none: the goal is the constant true"))
      let tight ← if o.checkCert.isNone then checkSpecTightnessRaw o c s zeroFalsified else pure []
      return result "proved" (base ++ vac ++ tight ++ [("mode", Json.str "trivial"), ("certificate", cert), ("times", times [])])
  if let some dir := o.checkCert then
    if ← (System.FilePath.mk (dir ++ "/slices")).pathExists then
      let stepsArr ← loadSlicedCertSteps dir s.dag.nodes s.sliceGoals base
      let ok ← (IO.lazyPure fun _ => proveOKSliced s stepsArr : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ vac ++ [("mode", Json.str "sliced"),
          ("slices", (s.sliceGoals.size : Json)), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the sliced certificate's proof was rejected" base
    else
      let proof ← readSingleCertProof dir base
      let ok ← (IO.lazyPure fun _ => certified s proof : IO Bool)
      let t3 ← IO.monoMsNow
      if ok then
        return result "proved" (base ++ vac ++ [("mode", Json.str "single"), ("certificate", Json.str dir),
          ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
      unknown "the certificate's proof was rejected" base
  unless proveHeaderOK s do unknown "internal: symbolic DAG or spec typing check failed" base
  runSatBackend o s.dag.nodes p old s.sliceGoals s.sliceLabels
    (fun oldk env b => checkModelOutcome (runOn c s (modelInputs c s.dag (buildEnvOld oldk env)) "solver") b times)
    (checkSpecTightnessRaw o c s zeroFalsified) base vac times

end ProveCheck

private def runJsonCert {α : Type} (path tag mode : String)
    (ofJson : Json → Except String α) (check : α → Bool) (extra : α → List (String × Json)) : IO Json := do
  let text ← IO.FS.readFile path
  pure <| match Json.parse text with
    | .error e => ProveCheck.result "error" [("reason", Json.str s!"invalid {tag} cert JSON: {e}")]
    | .ok j => match ofJson j with
      | .error e => ProveCheck.result "error" [("reason", Json.str s!"bad {tag} cert: {e}")]
      | .ok cert => ProveCheck.result (if check cert then "proved" else "refuted")
          (("mode", Json.str mode) :: extra cert)

def main (args : List String) : IO UInt32 := do
  let sysroot ← IO.getEnv "LEAN_SYSROOT"
  let checkVal (flag v : String) : Except String String :=
    if v.isEmpty || v.startsWith "--" then .error s!"missing value for {flag}" else .ok v
  let natFlags : List (String × (ProveCheck.Opts → Nat → ProveCheck.Opts)) := [
    ("--timeout", fun o n => { o with timeout := n }), ("--conflicts", fun o n => { o with conflicts := some n }),
    ("--samples", fun o n => { o with samples := n }), ("--seed", fun o n => { o with seed := n }),
    ("--max-steps", fun o n => { o with maxSteps := n }), ("--max-unroll", fun o n => { o with maxUnroll := n }),
    ("--jobs", fun o n => { o with jobs := n }), ("--grid", fun o n => { o with safetyGrid := n })]
  let strFlags : List (String × (ProveCheck.Opts → String → ProveCheck.Opts)) := [
    ("--cadical", fun o v => { o with cadical := v }), ("--only", fun o v => { o with only := o.only ++ [v] }),
    ("--fc", fun o v => { o with fcs := o.fcs ++ [v] }), ("--cert", fun o v => { o with cert := some v }),
    ("--check-cert", fun o v => { o with checkCert := some v }), ("--cache-dir", fun o v => { o with cacheDir := some v }),
    ("--equiv", fun o v => { o with equiv := some v }), ("--atol", fun o v => { o with atol := some v }),
    ("--rtol", fun o v => { o with rtol := some v }), ("--fp-cert", fun o v => { o with fpCert := some v }),
    ("--symbolic-n", fun o v => { o with symbolicN := some v }), ("--safety-cert", fun o v => { o with safetyCert := some v }),
    ("--safety-all", fun o v => { o with safetyAll := some v }), ("--kernel", fun o v => { o with safetyKernel := some v }),
    ("--verify-rewrite", fun o v => { o with verifyRewrite := some v }), ("--kernel2", fun o v => { o with kernel2 := some v }),
    ("--uncompared", fun o v => { o with uncompared := o.uncompared ++ [v] })]
  let rec opts : List String → ProveCheck.Opts → Except String ProveCheck.Opts
    | [], o => .ok o
    | "--slice" :: r, o => opts r { o with slice := some true }
    | "--no-slice" :: r, o => opts r { o with slice := some false }
    | "--allow-unproven-sat" :: r, o => opts r { o with allowUnprovenSat := true }
    | "--equiv-tier" :: t :: r, o => do
      let t ← checkVal "--equiv-tier" t
      if t == "bit-exact" || t == "ideal-real" || t == "bounded-error" then opts r { o with equivTier := t }
      else .error s!"invalid --equiv-tier: {t} (expected bit-exact, ideal-real, or bounded-error)"
    | "--buf-size" :: b :: r, o => do
      let b ← checkVal "--buf-size" b
      match b.splitOn "=" with
      | [idxS, szS] => match idxS.toNat?, szS.toNat? with
        | some i, some sz => opts r { o with safetyBufSizes := o.safetyBufSizes ++ [(i, sz)] }
        | _, _ => .error s!"invalid --buf-size: {b} (expected INDEX=BYTES)"
      | _ => .error s!"invalid --buf-size: {b} (expected INDEX=BYTES)"
    | flag :: val :: r, o =>
      if let some setNat := natFlags.lookup flag then
        match val.toNat? with | some n => opts r (setNat o n) | none => .error s!"invalid {flag}: {val}"
      else if let some setStr := strFlags.lookup flag then do
        opts r (setStr o (← checkVal flag val))
      else if flag.startsWith "-" then .error s!"unknown or incomplete option: {flag}"
      else if o.spec.isEmpty then opts (val :: r) { o with spec := flag }
      else if o.air.isEmpty then opts (val :: r) { o with air := flag }
      else .error s!"unexpected positional argument: {flag}"
    | [a], o =>
      if a.startsWith "-" then .error s!"unknown or incomplete option: {a}"
      else if o.spec.isEmpty then .ok { o with spec := a }
      else if o.air.isEmpty then .ok { o with air := a }
      else .error s!"unexpected positional argument: {a}"
  let usage := "usage: proveCheck SPEC KERNEL.ll [--equiv KERNEL2.ll] [--equiv-tier bit-exact|ideal-real|bounded-error] [--atol V] [--rtol V] [--fp-cert FILE.json] [--symbolic-n FILE.json] [--safety-cert FILE.json] [--safety-all KERNEL.ll --kernel NAME --grid N --buf-size IDX=BYTES] [--verify-rewrite FILE.json] [--kernel2 NAME] [--uncompared NAME] [--allow-unproven-sat] [--cadical PATH] [--timeout S] [--conflicts N] [--samples N] [--seed N] [--jobs N] [--slice|--no-slice] [--only PAT] [--fc INDEX=HEX] [--cert DIR] [--check-cert DIR] [--cache-dir DIR] [--max-steps N] [--max-unroll K]"
  let o ← match opts args { cadical := (sysroot.map (· ++ "/bin/cadical")).getD "cadical" } with
    | .ok o => pure o
    | .error e => IO.eprintln s!"proveCheck: {e}\n{usage}"; return 2
  if let some fpPath := o.fpCert then
    IO.println (AIRLean.Prove.FpCert.verifyFpCertJson (← IO.FS.readFile fpPath)).compress; return 0
  if let some symNPath := o.symbolicN then
    IO.println (AIRLean.Prove.RelSimCheck.verifyParamNCertJson (← IO.FS.readFile symNPath)).compress; return 0
  if let some rwPath := o.verifyRewrite then
    IO.println (← runJsonCert rwPath "rewrite" "verified-rewrite" AIRLean.Prove.VerifiedRewrites.RewriteCert.ofJson?
      AIRLean.Prove.VerifiedRewrites.checkRewriteCertB fun c =>
        [("steps", (c.steps.length : Json)), ("exact", Json.bool ((AIRLean.Prove.VerifiedRewrites.totalErrorBound c).m == 0))]).compress
    return 0
  if let some scPath := o.safetyCert then
    IO.println (← runJsonCert scPath "safety" "universal-safety-cert" AIRLean.Prove.UniversalSafety.UniversalSafetyCert.ofJson?
      AIRLean.Prove.UniversalSafety.checkUniversalSafetyB fun c => [("grid_dim", (c.gridDim : Json))]).compress
    return 0
  if let some airPath := o.safetyAll then
    let text ← IO.FS.readFile airPath
    let outJson := match AIRLean.IR.Parse.parseModule text.toUTF8 with
      | .error e => ProveCheck.result "error" [("reason", Json.str s!"AIR parse failed: {e.msg}")]
      | .ok m => (AIRLean.Prove.UniversalSafety.analyzeModuleUniversalSafety m (o.safetyKernel.getD "") o.safetyGrid o.safetyBufSizes).toJson
    IO.println outJson.compress; return 0
  if o.spec.isEmpty || o.air.isEmpty then IO.eprintln usage; return 2
  if o.equivTier == "bounded-error" then
    IO.println (ProveCheck.result "unknown" [("equiv_tier", Json.str "bounded-error"),
      ("reason", Json.str "bounded-error equivalence requires an explicit --fp-cert FpErrorCert JSON for Lean roundoff certification")]).compress
    return 0
  for (cond, msg) in [
    (o.cert.isSome && o.checkCert.isSome, "--cert and --check-cert cannot be combined"),
    (!o.only.isEmpty && (o.cert.isSome || o.checkCert.isSome), "--only cannot be combined with --cert or --check-cert"),
    (o.equivTier != "bit-exact" && o.equiv.isNone, "--equiv-tier requires --equiv"),
    (o.equivTier == "ideal-real" && (o.cert.isSome || o.checkCert.isSome), "--cert and --check-cert are only supported for --equiv-tier bit-exact")
  ] do
    if cond then IO.println (ProveCheck.result "error" [("reason", Json.str msg)]).compress; return 0
  let r ← try (match o.equiv with | some air2 => ProveCheck.runEquiv o air2 | none => ProveCheck.run o).run
    catch e => pure (.error (ProveCheck.result "error" [("reason", Json.str (toString e))]))
  IO.println (match r with | .ok j => j | .error j => j).compress
  return 0

end AIRLean.Cmd.ProveCheck
