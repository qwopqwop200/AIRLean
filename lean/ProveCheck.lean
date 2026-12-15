import AIRLean.Prove.Goal
import AIRLean.Prove.Prune
import AIRLean.Symb.Simp
import AIRLean.IR.Parse
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

/-!
`lake exe proveCheck SPEC KERNEL.ll [--cadical PATH] [--timeout S] [--samples N] [--seed N]
[--cert DIR] [--check-cert DIR] [--max-steps N]`: prove mode (docs/prove.md).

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
  samples : Nat := 16
  seed : Nat := 1
  cert : Option String := none
  checkCert : Option String := none
  maxSteps : Nat := 100000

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
    Except String Shown := do
  let m0 ← withInputs c data
  let vals := s.dag.evalC m0
  let oblOk := s.res.obls.all fun (o, _) => argNat vals 1 o == 1
  let reqOk ← reqsHold c m0
  let r := concreteRun c m0
  match r with
  | .other why =>
    -- the budget or an operation the semantics does not support: when every obligation holds,
    -- the symbolic evaluation claimed a run the semantics does not make
    if oblOk then return .disagree s!"the concrete run stops ({why}), every obligation holds"
    return .nothing
  | .fault why =>
    if oblOk then return .disagree s!"the concrete run faults ({why}), every obligation holds"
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
            return .disagree s!"byte {off} of {a.name}: symbolic {want}, concrete {memByte m1 l}"
  if !reqOk then return .nothing
  let broken := (s.res.obls.filterMap fun (o, w) =>
    if argNat vals 1 o == 1 then none else some w).toList.eraseDups.toArray
  match ← cexOf c m0 r origin broken with
  | some j => pure (.cex j)
  | none => pure (if r matches .ok .. then .fine else .nothing)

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

inductive Sat where
  | valid (cnf : String) (proof : ByteArray) (times : List (String × Json))
  | model (env : Nat → Nat)
  | unknown (why : String)

def solve (o : Opts) (p : Prog) (check : ByteArray → Bool) : IO Sat := do
  let t0 ← IO.monoMsNow
  let cnf := p.cnfS
  let text := cnf.dimacs
  let (h, cnfPath) ← IO.FS.createTempFile
  h.putStr text
  h.flush
  let (h2, lratPath) ← IO.FS.createTempFile
  h2.flush
  try
    let t1 ← IO.monoMsNow
    let out ← IO.Process.output { cmd := o.cadical, args := #[cnfPath.toString,
      lratPath.toString, "--lrat", "--binary=true", "-q", "-t", toString o.timeout, "--shrink=0"] }
    let t2 ← IO.monoMsNow
    match out.exitCode with
    | 20 =>
      let proof ← IO.FS.readBinFile lratPath
      let ok ← IO.lazyPure fun _ => check proof
      let t3 ← IO.monoMsNow
      if !ok then return .unknown "the LRAT proof was rejected"
      return .valid text proof [("blast_ms", ((t1 - t0 : Nat) : Json)),
        ("sat_ms", ((t2 - t1 : Nat) : Json)), ("check_ms", ((t3 - t2 : Nat) : Json)),
        ("clauses", (cnf.clauses.size : Json)), ("proof_bytes", (proof.size : Json))]
    | 10 => return .model (modelVars p.nodes (p.encodeS p.simp).bitblast (parseModel out.stdout))
    | 0 => return .unknown "solver time limit"
    | c => return .unknown s!"cadical exit {c}: {out.stderr.take 200}"
  finally
    IO.FS.removeFile cnfPath
    IO.FS.removeFile lratPath

/-! ## Main -/

def run (o : Opts) : M Json := do
  let t0 ← IO.monoMsNow
  let sp ← match parseSpec (← IO.FS.readFile o.spec) with
    | .ok s => pure s
    | .error e => throw (result "error" [("reason", Json.str s!"spec: {e}")])
  let mod ← match Parse.parseModule (← IO.FS.readBinFile o.air) with
    | .ok m => pure m
    | .error e => unknown s!"parse error at line {e.line}: {e.msg}"
  let c ← match mkCtx sp mod o.maxSteps with
    | .ok c => pure c
    | .error e => throw (result "error" [("reason", Json.str e)])
  let s ← match symGoal c with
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
  for k in [0:o.samples] do
    match runOn c s (sampleInputs c o.seed k) s!"sample {k}" with
    | .ok (.cex j) => if cex.isNone then cex := some j
    | .ok (.disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok _ => pure ()
    | .error e => unknown e base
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
      return result "proved" (base ++ [("certificate", Json.str "none: the goal is the constant true"),
        ("times", times [])])
  -- a saved certificate: a proof the checker accepts for the CNF derived again
  if let some dir := o.checkCert then
    let proof ← IO.FS.readBinFile (dir ++ "/proof.lrat")
    let ok ← (IO.lazyPure fun _ => certified s proof : IO Bool)
    let t3 ← IO.monoMsNow
    if ok then
      return result "proved" (base ++ [("certificate", Json.str dir),
        ("times", times [("check_ms", ((t3 - t2 : Nat) : Json))])])
    unknown "the certificate's proof was rejected" base
  match ← solve o p (certified s) with
  | .valid cnf proof tm =>
    let cert ← match o.cert with
      | some dir =>
        IO.FS.createDirAll dir
        IO.FS.writeFile (dir ++ "/formula.cnf") cnf
        IO.FS.writeBinFile (dir ++ "/proof.lrat") proof
        pure (Json.str dir)
      | none => pure Json.null
    return result "proved" (base ++ [("certificate", cert), ("times", times tm)])
  | .unknown why => unknown why base
  | .model env =>
    -- the model's input bytes, by their nodes before renumbering
    let envOld : Std.HashMap Nat Nat := (List.range old.size).foldl
      (fun m k => m.insert old[k]! (env k)) {}
    match runOn c s (modelInputs c s.dag (envOld.getD · 0)) "solver" with
    | .ok (.cex j) => return result "refuted" (base ++ [("counterexample", j), ("times", times [])])
    | .ok (.disagree why) => unknown s!"the symbolic evaluation disagrees with the semantics: {why}" base
    | .ok _ => unknown "the solver's counterexample is not confirmed by the concrete semantics (float operations are unknowns of the formula)" base
    | .error e => unknown e base

end ProveCheck

def main (args : List String) : IO UInt32 := do
  let sysroot ← IO.getEnv "LEAN_SYSROOT"
  let rec opts : List String → ProveCheck.Opts → ProveCheck.Opts
    | "--cadical" :: p :: r, o => opts r { o with cadical := p }
    | "--timeout" :: t :: r, o => opts r { o with timeout := t.toNat?.getD o.timeout }
    | "--samples" :: t :: r, o => opts r { o with samples := t.toNat?.getD o.samples }
    | "--seed" :: t :: r, o => opts r { o with seed := t.toNat?.getD o.seed }
    | "--max-steps" :: t :: r, o => opts r { o with maxSteps := t.toNat?.getD o.maxSteps }
    | "--cert" :: d :: r, o => opts r { o with cert := some d }
    | "--check-cert" :: d :: r, o => opts r { o with checkCert := some d }
    | a :: r, o => if o.spec.isEmpty then opts r { o with spec := a }
        else opts r { o with air := a }
    | [], o => o
  let o := opts args { cadical := (sysroot.map (· ++ "/bin/cadical")).getD "cadical" }
  if o.spec.isEmpty || o.air.isEmpty then
    IO.eprintln "usage: proveCheck SPEC KERNEL.ll [--cadical PATH] [--timeout S] [--samples N] [--seed N] [--cert DIR] [--check-cert DIR] [--max-steps N]"
    return 2
  let r ← try (ProveCheck.run o).run catch e =>
    pure (.error (ProveCheck.result "error" [("reason", Json.str (toString e))]))
  let j := match r with
    | .ok j => j
    | .error j => j
  IO.println j.compress
  return 0
