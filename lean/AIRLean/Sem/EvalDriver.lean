import Lean.Data.Json
import AIRLean.IR.Dump
import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.Sem.Concrete
import AIRLean.Sem.FastGep
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Finder
import AIRLean.Sem.Render
import AIRLean.Sem.MathTab
import AIRLean.Sem.ApproxRules
import AIRLean.Sem.DiffExec
import AIRLean.Rec.Codec
import AIRLean.Rec.FinderCase
import AIRLean.Rec.Sha256
import AIRLean.IR.Diverge
import AIRLean.Nan.BirthRun
import AIRLean.Symb.Sizes

/-!
# Lean evaluator driver (`leaneval`)

`lake exe airlean-bin leaneval`: the Lean evaluator as a `leandiff` evaluator (docs/developer.md):
reads case directories from stdin, one per line, and prints one JSON line per case. It is
stage B's engine (`airlean/lean/stageb.py`), and `tests/leandiff.py` compares it with the
reference interpreter (`tests/sem_ref/`).

A case is run from its own files: its AIR (`air`, `kernel.ll` in a committed case, the `.ll`
file itself in a launch directory) parsed by the Lean parser (`IR.Kernel.parseKernel`), the
allocations' bytes, the bindings, the function constants and the threadgroups to run. A launch
directory (launch.json, `airlean/lean/stageb.py`: the AIR, the dispatch line and the run's
parameters) is run from the case `Rec.FinderCase` builds from it, as the interpreter's setup
makes it; the answer then has `setup`, what Python's messages need of it. Memory is
set up in the interpreter's order (`Machine.setup`: globals by line, threadgroup arguments, then
the buffer arguments), so allocation ids, and with them pointer values, are the interpreter's.
Threadgroups run one after another under the default schedule of `Sem.Group` with
`Sem.GroupEval` threads and the concrete primitives (`Sem.Concrete`); a threadgroup that
spin-waits for a later one is parked and resumed as `Machine._run` does.

Output: `status` `ok` with `threadgroups`, `steps`, `steps_per_threadgroup`, `memory` (changed
allocations as hex) and `inexact` (why the run is one of several the semantics allows: an undef
or a frozen poison was replaced by zero, an approximate float operation ran, a collective read
an inactive lane or was not computed); or `unsupported` with a `reason`. A run that stops at a
fault (out of bounds, division by zero, poison used as an address or stored to shared memory,
...) is `unsupported` too, since what the interpreter does after a finding is not modelled, and
carries `fault`: `{kind, line}` in the interpreter's finding kinds, which `leandiff.compare`
checks against the interpreter's findings. The instruction trace is not produced; `--trace`
adds `events`, the shared accesses and barriers in the order they ran. `--rcp FILE`: the GPU's
reciprocal table (`Sem.FastDiv`), for the fast fp32 divisions the interpreter models with it.
`--math FILE`: the GPU's math tables (`Sem.MathTab`), for the tabled calls the interpreter
computes from them. `--births`, `--precision`: the searches of `nan-origin --instr` and
`analyze --precision` instead of a stage B run (`observe`, `Nan/Run.lean`). `--layout`: layout
facts of a module instead (`layoutFacts`, the advisory patch's element sizes).

An access-set case (key `access`, `hazard.access.run_access`) also writes the access masks
(`hzOut`); with `access.simd`, the SIMD access counts of `airlean perf` (`Sem.PerfFacts`).

Findings come from `Sem.Finder` (docs/lean.md, "Taint monitor and stage B finder"): a run it
decides as the interpreter does gives `findings`; else the evaluator's run above with the
reason in `findings_unsupported`, or, for a case with `findings_only`, `unsupported`. A case
with `trace` (`airlean explain`) also gives one thread's last steps up to a finding
(`Sem.WitTrace`, `traceJson`).
-/

open Lean (Json)
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

namespace LeanEval

abbrev E := ExceptT String IO

def fld (j : Json) (k : String) : E Json := liftExcept (j.getObjVal? k)
def nat (j : Json) (k : String) : E Nat := do liftExcept ((← fld j k).getNat?)
def str (j : Json) (k : String) : E String := do liftExcept ((← fld j k).getStr?)
def arr (j : Json) (k : String) : E (Array Json) := do liftExcept ((← fld j k).getArr?)
def dim3 (j : Json) (k : String) : E Dim3 := do
  let a ← arr j k
  let n (i : Nat) : E Nat := liftExcept ((a[i]?.getD 1).getNat?)
  pure ⟨← n 0, ← n 1, ← n 2⟩
def dim3Of (j : Json) : E Dim3 := do
  let a ← liftExcept j.getArr?
  let n (i : Nat) : E Nat := liftExcept ((a[i]?.getD 1).getNat?)
  pure ⟨← n 0, ← n 1, ← n 2⟩

/-- A fault as the interpreter's finding kind. -/
def faultKind : Fault → Option String
  | .oob _ _ _ _ w | .nullDeref w | .dead _ w => some (if w then "oob-write" else "oob-read")
  | .constWrite .. => some "oob-write"
  | .divByZero | .divOverflow => some "div-by-zero"
  | .unreachable | .poisonUse _ => some "poison-use"
  | .uninit .. => some "uninit-read"
  -- the step budget is not a finding here: `Machine` reports a spin-wait it gives up on as
  -- `nonterminating` after its own budget
  | .budget => none
  | .unsupported _ => none

/-- Stop with this result (the case's JSON line). -/
def stop {α : Type} (j : Json) : E α := throw j.compress

def unsupported {α : Type} (reason : String) : E α :=
  stop (Json.mkObj [("status", "unsupported"), ("reason", reason)])

def faulted {α : Type} (f : Fault) (line : Nat) : E α :=
  match f, faultKind f with
  | .unsupported w, _ => unsupported w
  | _, none => unsupported (Finder.faultText f)
  | _, some k => stop (Json.mkObj [("status", "unsupported"),
      ("reason", s!"stopped at a fault (line {line}): {Finder.faultText f}"),
      ("fault", Json.mkObj [("kind", k), ("line", line)])])

def ok {α : Type} (r : R α) : E α :=
  match r with
  | .ok x => pure x
  | .error f => faulted f 0

/-! ## Memory setup -/

/-- A kernel parameter's value: fixed, approximate (e.g. interpolated graphics input), or a builtin computed per thread. -/
inductive Arg where
  | val (v : Val)
  | approxVal (v : Val)
  | builtin (name : String) (ty : Ty)

structure Setup where
  mem : Mem := {}
  globals : Std.HashMap String Val := {}
  /-- Threadgroup memory (globals in address space 3, threadgroup arguments): fresh per
  threadgroup. -/
  tgAllocs : Array Nat := #[]
  /-- Byte sizes of `tgAllocs`, by allocation id (`withSetup`). -/
  tgSizes : Std.HashMap Nat Nat := {}
  /-- The allocation id of case allocation `K`. -/
  caseIds : Std.HashMap Nat Nat := {}
  /-- Case allocations in creation order. -/
  created : Array Nat := #[]
  init : Std.HashMap Nat ByteArray := {}
  /-- The interpreter's name of each allocation (`Alloc.name`), for findings. -/
  pyNames : Std.HashMap Nat String := {}
  /-- Globals whose bytes the interpreter generates (`Machine._init_function_constant`: a
  function constant the case does not provide, an externally initialised global). -/
  genGlobals : Array Nat := #[]
  /-- Function constant global allocation id -> whether defined in `function_constants`. -/
  fcDefined : Std.HashMap Nat Bool := {}
  /-- Raytracing acceleration-structure handle allocation ids (`Sem.Raytracing`). -/
  rtHandles : Std.HashSet Nat := {}
  /-- Sparse buffers (`Sem.Sparse`), by allocation id (whose `Mem` allocation is empty), and the
  pages the interpreter may fill in all (`limit`). -/
  sparse : Std.HashMap Nat Sparse.Spec := {}
  limit : Nat := 0
  /-- The launch's textures (`setupTextures`). -/
  tex : Array AIRLean.Check.Texture.Tex := #[]
  /-- The setup generated bytes (`Machine.generated`; a case built from a launch says). -/
  generated : Bool := false
  /-- The used buffer arguments the launch never binds (neither a buffer nor `setBuffer:nil`):
  kernel parameter index to its empty allocation (`Finder.Cfg.unbound`). -/
  unbound : Std.HashMap Nat Nat := {}

/-- A case's files by name. -/
abbrev Files := String → E ByteArray

/-- A new allocation: `name` in the trace, `pyName` in findings. -/
def newAlloc (s : Setup) (kind : AllocKind) (as size : Nat) (init : Option ByteArray := none)
    (name : String := "") (pyName : String := name) : Setup × Ptr :=
  let (m, p) := s.mem.alloc kind as size init name
  ({ s with mem := m, pyNames := s.pyNames.insert p.alloc pyName }, p)

/-- A JSON number or one of the recorder's strings as a binary64 bit pattern. -/
def f64Bits (j : Json) : E UInt64 :=
  match j with
  | .num n => pure n.toFloat.toBits
  | .bool b => pure (if b then (1.0 : Float).toBits else 0)
  | .str "inf" => pure 0x7FF0000000000000
  | .str "-inf" => pure 0xFFF0000000000000
  | .str "nan" => pure 0x7FF8000000000000
  | _ => unsupported "function constant value"

private def fcValueAux (fuel : Nat) (L : Layout) (t : Ty) (v : Json) : E Val := do
  match fuel with
  | 0 => unsupported "function constant nesting depth exceeded"
  | fuel + 1 =>
    match L.resolve t, v with
    | .int w, .bool b =>
      if 1 ≤ w ∧ w ≤ 64 then pure (.int w (if b then 1 else 0))
      else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w (if b then 1 else 0))
      else unsupported s!"function constant integer width i{w}"
    | .int w, .num n =>
      if n.exponent = 0 then
        if 1 ≤ w ∧ w ≤ 64 then pure (.int w (Float.intBits w n.mantissa))
        else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w n.mantissa)
        else unsupported s!"function constant integer width i{w}"
      else unsupported "non-integral function constant for an integer"
    | .float k, _ =>
      let b ← f64Bits v
      pure (.flt k (if k == .double then b else Float.cvtR .double k (Float.rndFor k) b))
    | .vec n e, .arr xs =>
      let xs := (xs.toList ++ List.replicate n (Json.num 0)).take n
      pure (.vec (← xs.toArray.mapM (fcValueAux fuel L e)))
    | .vec n e, x => pure (.vec (Array.replicate n (← fcValueAux fuel L e x)))
    | _, _ => unsupported "function constant type"

/-- The value of function constant `v` for a global of type `t` (`Machine._init_function_constant`
`conv`). -/
def fcValue (L : Layout) (t : Ty) (v : Json) : E Val := fcValueAux 1024 L t v

/-- Store `v : t` into allocation `p` as initialised bytes. -/
def initStore (L : Layout) (s : Setup) (t : Ty) (v : Val) (p : Ptr) : E Setup := do
  pure { s with mem := ← ok (Mem.store L s.mem t v p) }

/-- One unit of the multi-fill pattern `fill` for `n` generated bytes of no element type
(`machine._fill_unit(fill, "", n)`, `n` taken as 4 unless 1, 2, 4 or 8); none: zero bytes. -/
def fillUnit (fill : String) (n : Nat) : Array UInt8 :=
  let n := if n == 1 || n == 2 || n == 4 || n == 8 then n else 4
  match fill with
  | "ones" => #[0xFF]
  | "max" => Array.replicate (n - 1) 0xFF |>.push 0x7F
  | _ => #[]

/-- Globals (`Machine.setup`): ids in source order, then the initialisers. A function constant
the case does not provide is generated: zero, or under a multi-fill re-run the pattern `fill`
over its whole units (`Machine._gen_fill`). -/
def setupGlobals (mod : Module) (L : Layout) (ops : Ops Concrete.Priv) (fcs : Json) (s : Setup)
    (fill : String := "") : E Setup := do
  let gs := (mod.globals.toArray.qsort fun a b => a.line < b.line || (a.line == b.line && a.name < b.name))
  let mut s := s
  for g in gs do
    if g.name.startsWith "llvm." then continue
    if let .func .. := L.resolve g.ty then continue
    let .ok i := L.info g.ty | continue
    if g.as == 3 then
      let (s', p) := newAlloc s .threadgroup 3 i.alloc (name := s!"@{g.name}")
        (pyName := s!"threadgroup global @{g.name}")
      s := { s' with globals := s'.globals.insert g.name (.ptr 3 p), tgAllocs := s'.tgAllocs.push p.alloc,
                     tgSizes := s'.tgSizes.insert p.alloc i.alloc }
    else
      let (s', p) := newAlloc s .global g.as i.alloc (name := s!"@{g.name}")
        (pyName := s!"global @{g.name}")
      s := { s' with globals := s'.globals.insert g.name (.ptr g.as p) }
  let gv (n : String) : Option Val :=
    s.globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none)
  for g in gs do
    let some (.ptr _ p) := s.globals.get? g.name | continue
    if g.as == 3 then continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if fc.isSome || g.externallyInitialized then
      let v := (fc.bind (·.index)).bind fun i => (fcs.getObjVal? (toString i)).toOption
      match v with
      | none =>
        let n := (← ok (L.info g.ty)).size
        let u := fillUnit fill n
        let k := if u.isEmpty then 0 else n / u.size * u.size
        let b : ByteArray := ⟨(Array.range n).map fun i => if i < k then u.getD (i % u.size) 0 else 0⟩
        let allocs := s.mem.allocs.modify (p.alloc - firstId) (·.put 0 b ⟨Array.replicate n stInit⟩ n)
        s := { s with genGlobals := s.genGlobals.push p.alloc, fcDefined := s.fcDefined.insert p.alloc false,
                      mem := { allocs } }
      | some e =>
        s := { s with fcDefined := s.fcDefined.insert p.alloc true }
        match (e.getObjVal? "raw").toOption with
        | some (.str r) =>
          -- given as bytes (`Machine._init_function_constant`), zero-padded or cut to the size
          let .ok b := AIRLean.Rec.Codec.base64 r | unsupported "function constant raw bytes"
          let n := (← ok (L.info g.ty)).size
          let b : ByteArray := ⟨((b.toList ++ List.replicate n 0).take n).toArray⟩
          s ← initStore L s g.ty (← ok (L.decode g.ty b ⟨Array.replicate n stInit⟩ 0)) p
        | some .null | none =>
          s ← initStore L s g.ty (← fcValue L g.ty ((e.getObjVal? "value").toOption.getD e)) p
        | some _ => unsupported "function constant raw bytes"
    else if let some init := g.init then
      s ← initStore L s g.ty (← ok (Eval.constVal ops mod gv 64 init)) p
  pure s

/-- The bytes of case allocation `a`: its file; zero bytes for a view, whose bytes another
allocation holds (`view`, `LeanEval.stored`). -/
def allocBytes (files : Files) (a : Json) : E ByteArray := do
  match (a.getObjValAs? String "file").toOption with
  | some f => files f
  | none => pure (zeros (← nat a "size"))

/-- A sparse buffer of the case (`leandiff._sparse`): its page fill and snapshot windows. -/
def sparseSpec (files : Files) (size : Nat) (j : Json) : E Sparse.Spec := do
  let pair (r : Json) : E (Nat × Nat) := do
    pure ((← liftExcept ((r.getArrVal? 0) >>= (·.getNat?))), (← liftExcept ((r.getArrVal? 1) >>= (·.getNat?))))
  let mut windows := #[]
  for w in ← arr j "windows" do
    windows := windows.push ((← nat w "offset"), (← files (← str w "file")),
      (← nat w "state").toUInt8)
  pure { size, page := ← nat j "page", seed := ← str j "seed", typeName := ← str j "type_name",
         typeSize := ← nat j "type_size", fill := ← str j "fill",
         gen := ← (← arr j "gen").mapM pair, windows,
         ext := ← match j.getObjVal? "ext" with
           | .ok (.arr _) => do pure (some (← pair (← fld j "ext")))
           | _ => pure none }

/-- Kernel arguments (`Machine._setup_args`): threadgroup arguments first, then the buffers in
argument order; case allocations must come out in their case order. -/
def setupArgs (files : Files) (case : Json) (mod : Module) (L : Layout) (kfn : Function)
    (ki : KernelInfo) (s : Setup) : E (Setup × Array Arg) := do
  let params := kfn.params.toArray
  let mut args : Array Arg := #[]
  for p in params do
    args := args.push (.val (← ok (Eval.build mod zeroLeaf 32 p.ty)))
  let tm ← fld case "threadgroup_memory"
  let allocs ← arr case "allocs"
  let binds ← arr case "bindings"
  let mut s := s
  let mut bufs : Array KernelArg := #[]
  for ka in ki.args do
    let some p := params[ka.index]? | unsupported "kernel argument index"
    match ka.kind with
    | .buffer => bufs := bufs.push ka
    | .threadgroup =>
      let idx := ka.location.getD 0
      let size? := (tm.getObjVal? (toString idx)).toOption
      if size?.isNone && ka.unused then continue
      let size ← match size? with
        | some j => liftExcept j.getNat?
        | none => pure 0
      let (s', q) := newAlloc s .threadgroup 3 size (name := s!"threadgroup({idx})")
        (pyName := s!"threadgroup({idx}) '{ka.name}'")
      s := { s' with tgAllocs := s'.tgAllocs.push q.alloc, tgSizes := s'.tgSizes.insert q.alloc size }
      let as := match L.resolve p.ty with | .ptr _ as => as | _ => 3
      args := args.set! ka.index (.val (.ptr as q))
    | .builtin =>
      let nm := ka.builtin.getD ""
      let pty := L.resolve p.ty
      if Render.isApproxBuiltin nm then
        args := args.set! ka.index (.approxVal (← ok (Eval.build mod zeroLeaf 32 pty)))
      else if Render.isHandleBuiltin nm then
        -- `air.payload` (`object_data`, IR `addrspace(6)`) maps to shared space 3 (per-object-TG
        -- memory, avoiding collision with `Sparse`'s `s + 4` state channels).
        let as := if nm == "air.payload" then 3 else match pty with | .ptr _ as => as | _ => 3
        let size := if nm == "air.payload" then ka.typeSize.getD 64 else 0
        let init : Option ByteArray := some (ByteArray.mk (Array.replicate size 0))
        let (s', q) := newAlloc s (.buffer ka.index) as size init (name := s!"{nm}({ka.index})")
          (pyName := s!"{nm} '{ka.name}'")
        s := if nm == "air.payload" && ka.access != some "write" then
            { s' with genGlobals := s'.genGlobals.push q.alloc }
          else s'
        args := args.set! ka.index (.val (.ptr as q))
      else
        args := args.set! ka.index (.builtin nm pty)
    | .sampler => pure ()
    | .texture => pure ()   -- `setupTextures`
    | .raytracing =>
      let idx := ka.location.getD 0
      let as := match L.resolve p.ty with | .ptr _ as => as | _ => 1
      let isAccel := ka.raw.any fun s =>
        s == "air.primitive_acceleration_structure" || s == "air.instance_acceleration_structure"
      let (s', q) := newAlloc s (.buffer idx) as 0 (some .empty) (name := s!"raytracing({idx})")
        (pyName := s!"raytracing({idx}) '{ka.name}'")
      s := if isAccel then { s' with rtHandles := s'.rtHandles.insert q.alloc } else s'
      args := args.set! ka.index (.val (.ptr as q))
    | .other => if !ka.unused then unsupported s!"kernel argument kind of {ka.name}"
  for ka in bufs do
    let p := params[ka.index]!
    let as := match L.resolve p.ty with | .ptr _ as => as | _ => 1
    let idx := ka.location.getD 0
    let b := binds.find? fun b => (b.getObjValAs? Nat "index").toOption == some idx
    match b with
    | none =>
      if ka.unused then continue
      -- Metal passes address 0 for an unbound buffer (`compile._gpu_addr`); the interpreter's
      -- empty allocation still takes an id
      let (s', q) := newAlloc s (.buffer idx) as 0 (name := s!"unbound({idx})")
        (pyName := s!"unbound buffer({idx}) '{ka.name}'")
      s := { s' with unbound := s'.unbound.insert ka.index q.alloc }
      args := args.set! ka.index (.val (.ptr as Ptr.null))
    | some b =>
      let kind ← str b "kind"
      if kind == "nil" then continue
      let k ← nat b "alloc"
      -- (a binding with a logical length is its own allocation, from its first byte: its
      -- `offset` is where it starts in its store, `Machine.view_start`)
      let off ← if kind == "buffer" && (b.getObjValAs? Bool "whole").toOption.getD true then nat b "offset"
        else pure 0
      let id ← match s.caseIds.get? k with
        | some id => pure id
        | none =>
          let some a := allocs.find? fun a => (a.getObjValAs? Nat "id").toOption == some k
            | unsupported s!"case allocation {k}"
          if let .ok sp := a.getObjVal? "sparse" then
            let (s', q) := newAlloc s (.buffer idx) (← nat a "space") 0 (name := s!"a{k}")
              (pyName := ← str a "name")
            s := { s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                           sparse := s'.sparse.insert q.alloc (← sparseSpec files (← nat a "size") sp),
                           limit := ← nat sp "limit" }
            args := args.set! ka.index (.val (.ptr as ⟨q.alloc, off⟩))
            continue
          let data ← allocBytes files a
          let (s', q) := newAlloc s (.buffer idx) (← nat a "space") data.size (some data)
            (name := s!"a{k}") (pyName := ← str a "name")
          s := { s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                         init := s'.init.insert k data }
          pure q.alloc
      args := args.set! ka.index (.val (.ptr as ⟨id, off⟩))
  pure (s, args)

/-! ## Stored pointers and views of one MTLBuffer (docs/developer.md) -/

/-- The buffers only pointers stored in memory reach (`resource`,
`Machine._setup_pointer_targets`), made after the arguments in case order; then every case
allocation exists, in case order (`writeSlots` then writes the stored pointers in these ids). -/
def setupResources (files : Files) (case : Json) (s : Setup) : E Setup := do
  let allocs ← arr case "allocs"
  let mut s := s
  for a in allocs do
    -- (and the holders made for views no device view covers, `Rec.Views`)
    unless (a.getObjValAs? Bool "resource").toOption.getD false || (a.getObjVal? "holder").isOk do continue
    let k ← nat a "id"
    let data ← allocBytes files a
    let (s', q) := newAlloc s (.buffer 0) (← nat a "space") data.size (some data)
      (name := s!"a{k}") (pyName := ← str a "name")
    s := { s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                   init := s'.init.insert k data }
  unless s.created == (Array.range allocs.size) do
    unsupported s!"case allocations created in another order: {s.created}"
  pure s

/-- The pointers the host stored (`slots` of a case built from a launch, `Rec.FinderCase`):
`[holder, offset, target, target offset]` in case allocations, written into the holder's bytes as
the address of the target in this setup (`Mem`'s encoding, `Machine._setup_pointer_targets`'). -/
def writeSlots (case : Json) (s : Setup) : E Setup := do
  let mut s := s
  for sl in (case.getObjValAs? (Array (Array Int)) "slots").toOption.getD #[] do
    let (some h, some pos, some t, some toff) := (sl[0]?, sl[1]?, sl[2]?, sl[3]?)
      | unsupported "a stored pointer"
    if h < 0 || pos < 0 || t < 0 then unsupported "a stored pointer"
    let (some hid, some tid) := (s.caseIds.get? h.toNat, s.caseIds.get? t.toNat)
      | unsupported "a stored pointer in or into memory the case does not hold"
    let some a := s.mem.get? hid | unsupported "a stored pointer"
    let pos := pos.toNat
    if pos + 8 > a.data.size then unsupported "a stored pointer outside its holder"
    let some addr := ({ alloc := tid, off := toff } : Ptr).toAddr?
      | unsupported "a stored pointer outside its allocation's address window"
    let dc := putLE (ByteArray.mk (Array.replicate 8 0)) 0 addr 8
    let a' := a.put pos dc (a.state.extract pos (pos + 8)) 8
    s := { s with mem := { allocs := s.mem.allocs.set! (hid - firstId) a' },
                  init := s.init.insert h.toNat a'.data }
  pure s

/-- What the finder needs of stored pointers and views (`Finder.Cfg.gpu`, `view`, `Monitor.Env.nonres`): the
recorded MTLBuffers' GPU address ranges `[lo, hi)` with the allocation and the offset of its first
byte in the MTLBuffer (`Machine.ga_table`), the ranges of buffers not made resident
(`Machine.nonres`), each view's holder and offset in it, and the holders. -/
structure Stored where
  gpu : Array (Int × Int × Nat × Int) := #[]
  nonres : Array (Int × Int) := #[]
  views : Std.HashMap Nat (Nat × Nat) := {}
  holders : Std.HashSet Nat := {}

def stored (case : Json) (s : Setup) : E Stored := do
  let id (k : Nat) : Nat := s.caseIds.getD k 0
  let num (j : Json) (i : Nat) : E Int := liftExcept ((j.getArrVal? i) >>= (·.getInt?))
  let list (k : String) : Array Json := (case.getObjValAs? (Array Json) k).toOption.getD #[]
  let mut st : Stored := {}
  for g in list "gpu_addresses" do
    st := { st with gpu := st.gpu.push (← num g 0, ← num g 1, id (← num g 2).toNat, ← num g 3) }
  for r in list "non_resident" do
    st := { st with nonres := st.nonres.push (← num r 0, ← num r 1) }
  for a in ← arr case "allocs" do
    let some v := (a.getObjValAs? (Array Nat) "view").toOption | continue
    let (some h, some at_) := (v[0]?, v[1]?) | unsupported "a view without its holder"
    st := { st with views := st.views.insert (id (← nat a "id")) (id h, at_),
                    holders := st.holders.insert (id h) }
  pure st

/-- The pointer GPU address `p` lies at (`Machine.translate_gpu_address`), if any. -/
def Stored.at? (st : Stored) (p : Int) : Option Ptr :=
  (st.gpu.find? fun (lo, hi, _, _) => lo ≤ p && p < hi).map fun (lo, _, id, start) =>
    ⟨id, p - lo - start⟩

/-- The texture arguments (`texture.setup`, after the buffers; case key `texture_args`,
`leandiff._textures`): each a handle, an allocation of no bytes in the argument's address space
(`Sem.Texture`), with what the interpreter's setup made of its recorded entry, and the case
allocation span a 2D texture is made from (`_place`) with its bytes at the start. -/
def setupTextures (case : Json) (L : Layout) (kfn : Function) (ki : KernelInfo) (s : Setup)
    (args : Array Arg) : E (Setup × Array Arg) := do
  let params := kfn.params.toArray
  let es := match case.getObjVal? "texture_args" with
    | .ok (.arr a) => a
    | _ => #[]
  let mut s := s
  let mut args := args
  for ka in ki.args do
    if ka.kind != .texture then continue
    let some e := es.find? fun e => (e.getObjValAs? Nat "arg").toOption == some ka.index
      | unsupported s!"texture argument {ka.name} without its case entry"
    let some p := params[ka.index]? | unsupported "kernel argument index"
    let .ptr _ as := L.resolve p.ty | unsupported s!"texture argument {ka.name} of a non-pointer type"
    let idx := ka.location.getD 0
    let (s', h) := newAlloc s (.buffer idx) as 0 (some .empty) (name := s!"texture({idx})")
    s := s'
    args := args.set! ka.index (.val (.ptr as h))
    let n (k : String) (d : Nat) : Nat := (e.getObjValAs? Nat k).toOption.getD d
    let b (k : String) : Bool := (e.getObjValAs? Bool k).toOption.getD false
    let mut t : AIRLean.Check.Texture.Tex :=
      { alloc := h.alloc, name := ← str e "name", bound := b "bound", described := b "described",
        type := n "type" 0, fmt := n "pixel_format" 0,
        size := #[n "width" 0, n "height" 0, n "depth" 0], mips := n "mipmap_levels" 1,
        slices := n "array_length" 1, samples := n "sample_count" 1 }
    if let .ok bk@(.obj _) := e.getObjVal? "back" then
      let k ← nat bk "alloc"
      let off ← nat bk "offset"
      let bpr ← nat bk "bytes_per_row"
      let (some id, some f, some data) := (s.caseIds.get? k, AIRLean.Check.Texture.format? t.fmt, s.init.get? k)
        | unsupported s!"{t.name}: its backing"
      if t.size[0]! == 0 || t.size[1]! == 0 || bpr == 0 then unsupported s!"{t.name}: its backing"
      let span := (t.size[1]! - 1) * bpr + t.size[0]! * f.bpp
      let some a := s.mem.get? id | unsupported s!"{t.name}: its backing"
      if off + span > data.size then unsupported s!"{t.name}: its backing"
      t := { t with back := some (⟨a.as, id, off⟩, bpr, data.extract off (off + span)) }
    s := { s with tex := s.tex.push t }
  pure (s, args)

/-- Fresh threadgroup memory: zero bytes, uninitialised. -/
def freshTg (s : Setup) (m : Mem) : R Mem :=
  s.tgAllocs.foldlM (fun m id =>
    Concrete.setBytes m (id - firstId) (fun d => zeros d.size) (fun st => zeros st.size) (some true)) m

/-! ## Output -/

def coords (d : Dim3) : Json := Json.arr #[d.x, d.y, d.z]

/-! ## Running a case -/

abbrev Th := GroupEval.Th Concrete.Priv
abbrev GSt := Group.St Th Mem

/-- Thread `j`'s start state. -/
def thread (t : Thread) (j : Nat) : Th := { t, pm := { base := 2 ^ 23 + Concrete.privMax * j } }

private def runTgAux (fuel : Nat) (nx : Th → Group.Yield Th Mem) (st : GSt) :
    Except (Group.Stopped Th Mem) (GSt × Bool) :=
  match fuel with
  | 0 => .error (.fault st.tg none 0 .budget, st)
  | fuel + 1 =>
    match Group.move nx Concrete.bytes { st with log := #[] } [] with
    | .ok (.step st _) => runTgAux fuel nx st
    | .ok (.stop st b) => .ok (st, b)
    | .error e => .error e

/-- `Group.loop` under the default schedule, without the access log (not compared, and it would
grow with every access): the final state, and whether every thread returned (`false`: the
threadgroup is parked on a spin-wait). -/
def runTg (nx : Th → Group.Yield Th Mem) (st : GSt) : Except (Group.Stopped Th Mem) (GSt × Bool) :=
  runTgAux 100000000 nx st

/-! ## Threadgroups waiting for others (`Machine._run`'s parking) -/

/-- A threadgroup parked on a spin-wait: its state, its threadgroup memory, its index in the
output. -/
structure Parked where
  st : GSt
  tgMem : Array (Nat × Alloc)
  idx : Nat

/-- At most this many events in `events` (`--trace`). -/
def traceLimit : Nat := 100000

/-- The run of the threadgroups so far. -/
structure Grid where
  m : Mem
  /-- Threadgroup coordinates and size, per entry of the output. -/
  shape : Array (Dim3 × Dim3) := #[]
  /-- The trace (`--trace`): events in the order they happened, and how many more may come. -/
  events : Array Json := #[]
  evLeft : Nat := 0
  total : Nat := 0
  notes : UInt8 := 0
  inactive : Bool := false
  uncomputed : Bool := false
  uninit : Bool := false
  perTg : Array Nat := #[]
  parked : Array Parked := #[]

def stash (tgAllocs : Array Nat) (m : Mem) : Array (Nat × Alloc) :=
  tgAllocs.filterMap fun id => (m.get? id).map (id, ·)

def restore (m : Mem) (saved : Array (Nat × Alloc)) : Mem :=
  saved.foldl (fun m (id, a) => { allocs := m.allocs.set! (id - firstId) a }) m

/-- Fault `f` of thread `j` as the interpreter reports it: an access fault of an atomic that
may write is a write fault (`GroupEval.faultAt`). -/
def faultOf (st : GSt) (j : Option Nat) (f : Fault) : Fault :=
  (j.bind (st.ths[·]?)).elim f (GroupEval.faultAt · f)

/-- Threadgroup `idx` ran to its end. -/
def Grid.finish (g : Grid) (idx : Nat) (st : GSt) : Grid :=
  let ths := st.ths.map (·.state)
  let steps := ths.foldl (fun a th => a + th.t.steps) 0
  { g with m := st.mem, total := g.total + steps, perTg := g.perTg.set! idx steps,
           notes := ths.foldl (fun a th => a ||| th.t.notes) g.notes,
           inactive := g.inactive || ths.any (!·.inactive.isEmpty),
           uncomputed := g.uncomputed || ths.any (!·.approx.isEmpty),
           uninit := g.uninit || ths.any (!·.uninit.isEmpty) }

def dimJ (d : Dim3) : Json := Json.arr #[d.x, d.y, d.z]

/-- An event of threadgroup `idx` as `[tg, thread, kind, region, offset, read, wrote, line]`:
coordinates as in findings, the region as in the trace's pointers (`aK`, `@name`,
`threadgroup(N)`), bytes as hex; `null` thread and region for a barrier. -/
def Grid.event (g : Grid) (m : Mem) (idx : Nat) (e : Group.Event) : Json :=
  let (c, tsz) := g.shape.getD idx (⟨0, 0, 0⟩, ⟨1, 1, 1⟩)
  let lid (t : Nat) : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
  let bar := e.kind == .barrier
  Json.arr #[dimJ c, (e.thread.map fun t => dimJ (lid t)).getD Json.null, e.kind.str,
    if bar then Json.null else ((m.get? e.loc.alloc).map (·.name)).getD s!"#{e.loc.alloc}",
    if bar then Json.null else e.loc.off, Group.hex e.read, Group.hex e.wrote, e.line]

/-- Move the events of `st` (threadgroup `idx`) to the output. -/
def Grid.takeTrace (g : Grid) (idx : Nat) (st : GSt) : Grid × GSt :=
  let evs := st.trace.map (g.event st.mem idx)
  ({ g with events := g.events ++ evs, evLeft := g.evLeft - evs.size }, { st with trace := #[] })

/-- The memory, taken out of `g` so that a run updates it in place. -/
def Grid.take (g : Grid) : Mem × Grid := (g.m, { g with m := {} })

/-- Run threadgroup `idx` from `st` (the memory taken out of `g`) to its end, or park it. -/
def Grid.run (nx : Th → Group.Yield Th Mem) (tgAllocs : Array Nat) (g : Grid) (idx : Nat)
    (st : GSt) : E Grid :=
  match runTg nx { st with traceCap := g.evLeft } with
  | .ok (st, true) => let (g, st) := g.takeTrace idx st; pure (g.finish idx st)
  | .ok (st, false) =>
    let (g, st) := g.takeTrace idx st
    pure { g with m := st.mem, parked := g.parked.push ⟨{ st with mem := {} }, stash tgAllocs st.mem, idx⟩ }
  | .error (.fault _ j line f, st) => faulted (faultOf st j f) line
  | .error (.badChoice .., _) => unsupported "scheduler: bad choice"

private def Grid.resumeAux (fuel : Nat) (nx : Th → Group.Yield Th Mem) (tgAllocs : Array Nat) (g : Grid) : E Grid := do
  match fuel with
  | 0 => unsupported "parked threadgroup resume limit exceeded"
  | fuel + 1 =>
    let mut g := g
    let mut progress := false
    for p in g.parked do
      unless p.st.ths.any (·.woken Concrete.bytes (restore g.m p.tgMem)) do continue
      progress := true
      let (m, g') := g.take
      g := { g' with parked := g'.parked.filter (·.idx != p.idx) }
      g ← g.run nx tgAllocs p.idx { p.st with mem := restore m p.tgMem, cur := 0 }
    if progress then g.resumeAux fuel nx tgAllocs else pure g

/-- Resume parked threadgroups whose polled bytes changed, until none does
(`Machine._resume_parked`: in parking order, a threadgroup parked again goes to the end). A
threadgroup's spin on its own threadgroup memory reads its own copy. -/
def Grid.resume (nx : Th → Group.Yield Th Mem) (tgAllocs : Array Nat) (g : Grid) : E Grid :=
  g.resumeAux 1000000 nx tgAllocs

/-- Nothing left can change what a parked threadgroup polls (`Machine._finish_stuck`): its
spinning threads go on without counting polls for `spinBudget` more steps; a threadgroup still
stuck then is a spin-wait nothing in the dispatch releases. -/
def Grid.finishStuck (nx : Th → Group.Yield Th Mem) (g : Grid) (p : Parked) : E Grid := do
  let (m, g) := g.take
  let m := restore m p.tgMem
  let ths := p.st.ths.map fun
    | .spin _ _ _ th =>
      nx { th with spinOff := true, stepCap := some (th.t.steps + GroupEval.spinBudget) }
    | y => y
  -- the line of thread `j`'s spin-wait, or of the first spinner's (`info` in machine.py)
  let spinLine (j : Nat) : Nat :=
    let lineOf : Group.Yield Th Mem → Option Nat
      | .spin _ _ l _ => some l
      | _ => none
    ((p.st.ths[j]?.bind lineOf) <|> p.st.ths.findSome? lineOf).getD 0
  match runTg nx { p.st with mem := m, ths, cur := 0, traceCap := g.evLeft } with
  | .ok (st, true) => let (g, st) := g.takeTrace p.idx st; pure (g.finish p.idx st)
  | .ok (_, false) => unsupported "a spin-wait after the spinning threads were given up"
  | .error (.fault _ j _ .budget, _) =>
    let line := spinLine (j.getD 0)
    stop (Json.mkObj [("status", "unsupported"),
      ("reason", s!"a spin-wait (line {line}) that nothing in the dispatch releases"),
      ("fault", Json.mkObj [("kind", "nonterminating"), ("line", line)])])
  | .error (.fault _ j line f, st) => faulted (faultOf st j f) line
  | .error (.badChoice .., _) => unsupported "scheduler: bad choice"

def optBool (o : Json) (k : String) (d : Bool) : Bool := (o.getObjValAs? Bool k).toOption.getD d

/-- The interpreter's name of the allocation an `alloca` at each line makes
(`FnCompiler.c_alloca`). -/
def allocaNames (mod : Module) : Std.HashMap Nat String := Id.run do
  let mut m := {}
  for f in mod.functions do
    for b in f.blocks do
      for i in b.instrs do
        if let .alloca ty _ _ := i.op then
          m := m.insert i.line s!"alloca %{i.res.getD ""} ({AIRLean.IR.Dump.ty ty}) in {f.name}"
  return m

/-- A finding in the `leandiff` result format (`kind tier line thread other_thread fact`) with
what the interpreter's message needs under `extra`. -/
def findingJson (names : Std.HashMap Nat String) (info : Std.HashMap Nat Finder.AInfo)
    (allocas : Std.HashMap Nat String) (ovf : Array String) (f : Finder.Fnd) : Json :=
  let name (a : Nat) := (names.get? a).getD s!"allocation {a}"
  let aname (l : Nat) := (allocas.get? l).getD s!"alloca at line {l}"
  let wit (tg lid : Dim3) := Json.arr #[coords tg, coords lid]
  let abase (a : Nat) : Nat := if f.allocaLine.isSome then 0 else ((info.get? a).map (·.abase)).getD 0
  let fact : List (String × Json) :=
    if f.rule.isEmpty then [] else
    if f.race.isSome then [("rule", f.rule)] else
    if f.rule == "gep-roundtrip" || f.rule == "barrier-divergence" || f.rule == "simdgroup-barrier-divergence" || f.rule == "race-texture" then [("rule", f.rule)] else
    if f.rule == "misaligned" then
      [("offset", f.offset + (((f.alloc.map abase).getD 0 : Nat) : Int)), ("rule", f.rule)] else
    match f.alloc with
    | some a => [("alloc", match f.allocaLine with
          | some l => aname l ++ (if f.afterReturn then " (after return)" else "")
          | none => name a),
        ("size", match f.allocaLine with
          | some _ => f.allocaSize
          | none => ((info.get? a).map (·.size)).getD 0),
        ("offset", f.offset), ("bytes", f.bytes), ("rule", f.rule)]
    | none =>
      if f.useWhat.isEmpty then [("rule", f.rule)] else
      let use : List (String × Json) := [("rule", f.rule), ("use", match f.useAlloc with
        | some a =>
          if f.useWhat.endsWith Finder.dataOnly then
            s!"{f.useWhat.dropEnd Finder.dataOnly.length} to {name a}{Finder.dataOnly}"
          else s!"{f.useWhat} to {name a}"
        | none => f.useWhat)]
      match f.origin with
      | some o => if f.rule == "stale-tensor-use" then use ++ [("offset", (o.off : Json)), ("bytes", (o.bytes : Json))]
        else use
      | none => use
  Json.mkObj [("kind", f.kind), ("tier", if f.definite then "definite" else "suspect"),
    ("line", f.line), ("thread", wit f.tg f.lid),
    ("other_thread", match f.other with
      | some (tg, lid) => wit tg lid
      | none => Json.null),
    ("fact", Json.mkObj fact),
    ("extra", Json.mkObj [("origin_line", f.originLine), ("zero", f.originZero), ("use_line", f.useLine),
      ("ovf_msg", match f.ovf.bind (ovf[·]?) with
        | some m => m
        | none => Json.null),
      ("taint_fallback", match f.definite, f.mw with
        | false, some 1 => "allocation"
        | false, some 2 => "all"
        | _, _ => Json.null),
      ("count", f.count), ("sizes", Json.arr (f.sizes.toArray.map fun (x : Nat) => (x : Json))),
      ("gep_line", f.gepLine), ("low_line", f.lowLine), ("approximate", f.approx), ("align", f.align), ("elem_aligned", f.elemAligned),
      ("note", f.note), ("alloc", match f.alloc with
        | some a => match f.allocaLine with
          | some l => aname l
          | none => name a
        | none => Json.null),
      ("abase", (f.alloc.map abase).getD 0),
      ("race", match f.race with
        | some i => Json.mkObj [("tmpl", i.tmpl.name), ("write", i.write), ("atomic", i.atomic),
            ("rwrite", i.rwrite), ("ratomic", i.ratomic),
            ("access_kind", if i.rwrite && i.write then "WAW" else if i.rwrite then "RAW" else "WAR"),
            ("other_line", i.rline),
            ("sync_note", i.syncNote), ("aread", i.aread), ("relaxed", i.relaxed),
            ("benign", i.benign),
            ("alloc", name i.alloc), ("size", ((info.get? i.alloc).map (·.size)).getD 0),
            ("word_offset", i.wordOff), ("suffix", i.suffix.name),
            ("use", match i.suffix with
              | .use w a _ => match a with
                | some a => s!"{w} to {name a}"
                | none => w
              | _ => ""),
            ("use_line", match i.suffix with
              | .use _ _ l => l
              | _ => 0)]
        | none => Json.null),
      ("offset", f.offset), ("bytes", f.bytes),
      ("lines", Json.arr (f.lines.toArray.map fun (x : Nat) => (x : Json))),
      ("origin", match f.origin with
        | some o => Json.mkObj [("alloc", match o.allocaLine with
            | some l => aname l
            | none => name o.alloc), ("offset", o.off), ("bytes", o.bytes),
            ("size", match o.allocaLine with
              | some _ => o.allocaSize
              | none => ((info.get? o.alloc).map (·.size)).getD 0)]
        | none => Json.null),
      ("texture", match f.texture with
        | some (k, coord, lod, sl) => Json.mkObj [("index", k),
            ("coord", Json.arr (coord.map fun (x : Nat) => (x : Json))), ("lod", lod), ("slice", sl)]
        | none => Json.null)])]

/-- A finding of an access through a raw GPU address (`Finder.rawAcc`), `j` its `findingJson`:
`fact` as the interpreter's (`report_unresolved`); `extra` adds the address, whether it writes
and whether the address is exact. -/
def rawJson (st : Stored) (j : Json) (f : Finder.Fnd) : Json :=
  let (write, exact) := f.raw.getD (false, false)
  let fact : List (String × Json) :=
    match f.kind, st.nonres.find? fun (lo, hi) => lo ≤ f.offset && f.offset < hi with
    | "non-resident", some (lo, _) => [("offset", f.offset - lo), ("bytes", f.bytes)]
    | _, _ => [("bytes", f.bytes)]
  let extra := (((j.getObjValD "extra").setObjVal! "raw" (Json.arr #[write, exact])).setObjVal!
    "offset" f.offset).setObjVal! "bytes" f.bytes
  (j.setObjVal! "fact" (Json.mkObj fact)).setObjVal! "extra" extra

private def hasPtrToIntAux (fuel : Nat) (v : Value) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match v with
    | .cexpr _ (.cast op v) => op == "ptrtoint" || hasPtrToIntAux fuel v
    | .cexpr _ (.gep _ _ b idx) => hasPtrToIntAux fuel b || idx.any (hasPtrToIntAux fuel)
    | .cexpr _ (.bin _ _ a b) | .cexpr _ (.icmp _ a b) | .cexpr _ (.fcmp _ a b) =>
      hasPtrToIntAux fuel a || hasPtrToIntAux fuel b
    | .cexpr _ (.select x a b) => hasPtrToIntAux fuel x || hasPtrToIntAux fuel a || hasPtrToIntAux fuel b
    | .agg _ es => es.any (hasPtrToIntAux fuel)
    | _ => false

/-- Does `v` hold a `ptrtoint` constant expression? -/
def hasPtrToInt (v : Value) : Bool := hasPtrToIntAux 10000 v

/-- The lines of the instructions with a `ptrtoint` constant operand, the interpreter's address of
a global (`Machine.const_expr` taints it): integer operations whose result's shadow joins the
operands' (`Finder.Cfg.ptrLines`). `none` when one is elsewhere: the run falls back. -/
def ptrLines (mod : Module) : Option (Std.HashSet Nat) := Id.run do
  -- the global's address, or one into it
  let rec addr : Value → Bool
    | .global n _ => (mod.globals.find? (·.name == n)).isSome
    | .cexpr _ (.gep _ _ b idx) => addr b && !idx.any hasPtrToInt
    | .cexpr _ (.cast op v) => (op == "bitcast" || op == "addrspacecast") && addr v
    | _ => false
  let isPtrInt : Value → Bool
    | .cexpr (.int _) (.cast "ptrtoint" v) => addr v
    | _ => false
  if mod.globals.any fun g => g.init.any hasPtrToInt then return none
  let mut out : Std.HashSet Nat := {}
  for f in mod.functions do
    for b in f.blocks do
      for i in b.instrs do
        let ops : List Value := match i.op with
          | .bin op a b' =>
            if [.add, .sub, .and, .or, .xor, .shl, .lshr, .ashr].contains op then [a, b'] else []
          | .icmp _ a b' => [a, b']
          | .cast op v _ =>
            if [.trunc, .zext, .sext, .inttoptr, .bitcast].contains op then [v] else []
          | _ => []
        let all : List Value := match i.op with
          | .bin _ a b' | .icmp _ a b' | .fcmp _ a b' => [a, b']
          | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .extractelement a _ => [a]
          | .select x a b' => [x, a, b']
          | .phi inc => inc.map (·.1)
          | .gep _ b' idx => b' :: idx
          | .store v p _ => [v, p]
          | .alloca _ c _ => c.toList
          | .call _ _ as _ => as
          | .condbr x _ _ | .switch x _ _ => [x]
          | .ret v => v.toList
          | .insertelement a e x => [a, e, x]
          | .shufflevector a b' _ => [a, b']
          | .extractvalue a _ => [a]
          | .insertvalue a e _ => [a, e]
          | .atomicrmw _ p v _ => [p, v]
          | .cmpxchg p x y _ _ _ => [p, x, y]
          | _ => []
        if !all.any hasPtrToInt then continue
        if ops.any isPtrInt && (all.filter hasPtrToInt).all isPtrInt then out := out.insert i.line
        else return none
  return some out

/-- `compile._READ_ONLY`: an intrinsic whose pointer operands are read (`load` between `.`, `_`
or the ends). -/
def readOnlyName (n : String) : Bool :=
  let sep (c : Char) := c == '.' || c == '_'
  let cs := n.toList.toArray
  (List.range cs.size).any fun i =>
    cs.size ≥ i + 4 && String.ofList (cs.extract i (i + 4)).toList == "load" &&
      (i == 0 || sep cs[i - 1]!) && (i + 4 == cs.size || sep cs[i + 4]!)

/-- `compile._TEX_READ`: a texture call that writes nothing. -/
def texReadName (n : String) : Bool :=
  let r := (n.drop 4).toString
  n.startsWith "air." &&
    (["read_texture", "sample_texture", "gather_texture", "is_null_texture", "fence_texture"].any
      (fun (x : String) => r.startsWith x) ||
     (r.startsWith "get_" &&
      let w := (r.drop 4).toString
      let ok (c : Char) := c.isAlphanum || c == '_'
      (List.range w.length).any fun k => k ≥ 1 &&
        ((w.drop k).toString.startsWith "_texture") && ((w.take k).toString.all ok)))

/-- The roots of every write of the kernel `f` (`loops._written`: `FnCompiler.write_targets` and
`roots`), as registers of the program (the monitor's numbering plus one) or the allocations of
constant addresses; none when one is unknown (a call of a defined function, a loaded pointer). -/
def writtenRoots (mod : Module) (gv : String → Option Val) (f : Function) :
    Option (Array Finder.WRoot) := do
  let fi ← Shadow.FnInfo.build f
  let mut defs : Std.HashMap String Instr := {}
  for b in f.blocks do
    for i in b.instrs do
      if let some n := i.res then defs := defs.insert n i
  let constRoot (v : Value) : Option Nat := match v with
    | .global n _ | .cexpr _ (.gep _ _ (.global n _) _) | .cexpr _ (.cast _ (.global n _)) =>
      match gv n with
      | some (.ptr _ q) => some q.alloc
      | _ => none
    | .null _ | .undef _ | .poison _ | .zero _ => some 0
    | _ => none
  let roots (v : Value) : Option (Array Finder.WRoot) := Id.run do
    let mut out : Array Finder.WRoot := #[]
    let mut seen : Std.HashSet String := {}
    let mut stack := [v]
    let mut fuel := defs.size + 1024
    while fuel > 0 do
      fuel := fuel - 1
      match stack with
      | [] => return some out
      | x :: rest =>
        stack := rest
        match x with
        | .local n _ =>
          match defs.get? n with
          | none => match fi.regs.get? n with
            | some r => out := out.push (.reg (r + 1))
            | none => return none
          | some ins =>
            if ins.op matches .alloca .. then
              match fi.regs.get? n with
              | some r => out := out.push (.reg (r + 1))
              | none => return none
            else if seen.contains n then pure ()
            else
              match ins.op with
              | .gep _ b _ => stack := b :: stack
              | .cast .bitcast v _ | .cast .addrspacecast v _ => stack := v :: stack
              | .select _ a b => stack := a :: b :: stack
              | .phi inc => stack := inc.map (·.1) ++ stack
              | _ => return none
              seen := seen.insert n
        | c => match constRoot c with
          | some a => out := out.push (.alloc a)
          | none => return none
    return none
  let mut out : Array Finder.WRoot := #[]
  for b in f.blocks do
    for i in b.instrs do
      let ptrs : List Value ← match i.op with
        | .store _ p _ => pure [p]
        | .atomicrmw _ p _ _ => pure [p]
        | .cmpxchg p _ _ _ _ _ => pure [p]
        | .call name _ args _ =>
          if (mod.function? name).any (!·.isDecl) || name == Parse.indirectCallee then none
          else if name.startsWith "llvm.lifetime" || readOnlyName name || texReadName name then pure []
          else if name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" ||
              name.startsWith "llvm.memset" then pure (args.take 1)
          else pure (args.filter fun a => AIRLean.IR.Dump.valTy a matches .ptr ..)
        | _ => pure []
      for p in ptrs do
        out := out ++ (← roots p)
  return out

/-- Lines of the `volatile` loads of the kernel (`loops._checks`). -/
def volatileLines (f : Function) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for b in f.blocks do
    for i in b.instrs do
      if i.op matches .load .. && i.flags.contains "volatile" then out := out.insert i.line
  return out

/-- Static kernel analyses cached per `(airKey, ftz, hasRcp, hasMath)`. -/
structure Prepared where
  L : Layout
  prog : Prog
  rules : Array (Array ApproxRules.ARule)
  needRcp : Bool
  ptrConst : Bool
  ptrLines : Option (Std.HashSet Nat)
  mp : Monitor.MProg
  ctlSync : Array (Array Bool)
  flags : Std.HashMap Nat Nat
  unsure : Std.HashSet Nat
  usesAtomics : Bool
  written : Option (Array Finder.WRoot)
  volatile : Std.HashSet Nat
  allocas : Std.HashMap Nat String

/-- A case read and set up: what both runs start from. -/
structure Case where
  case : Json
  /-- What Python needs of the setup of a case built from a launch (`Rec.FinderCase`); null for a
  case directory. -/
  info : Json := .null
  mod : Module
  kernel : String
  L : Layout
  ops : Ops Concrete.Priv
  s : Setup
  args : Array Arg
  gv : String → Option Val
  prog : Prog
  /-- The approximation rules of `prog`'s functions (`ApproxRules.withRules`). -/
  rules : Array (Array ApproxRules.ARule)
  ftz : Bool
  nax : Bool := false
  naxCoopVerified : Bool := false
  naxConvVerified : Bool := false
  /-- Fast fp32 divisions the interpreter computes with the reciprocal table, which is missing. -/
  needRcp : Bool
  cap : Nat
  cd : GroupEval.Codec
  ptrConst : Bool
  prep : Prepared
  rcp? : Option ByteArray := none
  math? : Option MathTab.Tab := none

/-- The indices after the first of a GEP into `t` (`Layout.gepRest`): the constant offset they
add, and the others with the stride each is scaled by; none if one is not an integer of a width
`Concrete.gep` takes. -/
def gepTerms (L : Layout) (t : Ty) : List Opnd → Option (Int × List (Opnd × Nat))
  | [] => some (0, [])
  | x :: rest => do
    let w ← match x with
      | .const (.int w _) => if Concrete.okW w then some w else none
      | .reg _ => some 0
      | .const _ => none
    match L.resolve t with
    | .struct fs packed => do
      let .const (.int _ b) := x | none
      let k := (b &&& mask w).toNat
      let f ← fs[k]?
      let offs ← (L.fieldOffsets fs packed).toOption
      let (c, rs) ← gepTerms L f rest
      some (offs.getD k 0 + c, rs)
    | .arr _ e => do
      let s := (← (L.info e).toOption).alloc
      let (c, rs) ← gepTerms L e rest
      match x with
      | .const (.int _ b) => some (sextIdx w b * s + c, rs)
      | _ => some (c, (x, s) :: rs)
    | .vec _ e =>
      match L.resolve e with
      | .int 1 => none
      | _ => do
        let s := (← (L.info e).toOption).size
        let (c, rs) ← gepTerms L e rest
        match x with
        | .const (.int _ b) => some (sextIdx w b * s + c, rs)
        | _ => some (c, (x, s) :: rs)
    | _ => none

/-- `prog` with each GEP made one with the same offset (`Layout.gepOffset`) into nested byte
arrays, `[A/s1 x [s1/s2 x ... [sk x i8]]]` for `srcTy`'s allocation size `A` and the strides
`s1, s2, ...` of its other variable indices, the constant ones added as the last index: a step
then computes no struct layout. A GEP whose strides do not divide so is kept. -/
def flatGeps (L : Layout) (prog : Prog) : Prog :=
  { prog with fns := prog.fns.map fun f => { f with code := f.code.map fun i =>
    match i.op with
    | .gep src fl b idx pz =>
      let flat := do
        let i0 ← idx[0]?
        if idx.size < 2 then none
        let a := (← (L.info src).toOption).alloc
        let (c, rs) ← gepTerms L src (idx.toList.drop 1)
        if c.natAbs ≥ 2 ^ 62 then none
        let strides := a :: rs.map (·.2)
        let ok := (strides.zip (strides.drop 1)).all fun (x, y) => y != 0 && x % y == 0
        if !ok then none
        -- the innermost level counts bytes; each outer one, how many of the next fit in it
        let last := strides.getLast!
        let ty := ((strides.zip (strides.drop 1)).reverse.foldl
          (fun t (x, y) => (Ty.arr (x / y) t)) (Ty.arr last (.int 8)))
        some (.gep ty fl b ((#[i0] ++ rs.toArray.map (·.1)).push (.const (.int 64 (intBits 64 c)))) pz)
      match flat with
      | some op => { i with op }
      | none => i
    | _ => i } }

private def lruCap : Nat := 256

private def lruGet {κ α : Type} [BEq κ] (ref : IO.Ref (Array (κ × α))) (key : κ) : IO (Option α) := do
  let a ← ref.get
  match a.findIdx? (·.1 == key) with
  | none => pure none
  | some idx =>
    match a[idx]? with
    | none => pure none
    | some entry =>
      if idx + 1 < a.size then
        ref.set ((a.eraseIdx! idx).push entry)
      pure (some entry.2)

private def lruPut {κ α : Type} [BEq κ] (ref : IO.Ref (Array (κ × α))) (key : κ) (val : α) : IO Unit := do
  ref.modify fun a =>
    let a := match a.findIdx? (·.1 == key) with
      | some idx => a.eraseIdx! idx
      | none => if a.size ≥ lruCap then a.extract 1 a.size else a
    a.push (key, val)

abbrev AirKey := String × Nat × Int × UInt32 × String × String

/-- The modules `Kernel.parseKernel` gave in this process, by file (path, size, modification
time, SHA-256 content digest) and kernel, the last 256 (LRU): the launches of a kernel parse its
AIR file once while preventing stale hits after in-place file rewrites. -/
initialize airCache : IO.Ref (Array (AirKey × Module)) ←
  IO.mkRef #[]

/-- Canonical SHA-256 fingerprint of `s.globals` (sorted global names and pointer bindings),
function constants, and multi-fill pattern, preventing stale cross-launch `prepCache` hits. -/
def globalsFingerprint (globals : Std.HashMap String Val) (fcs : Json) (fill : String) : String :=
  let entries := (globals.toArray.qsort fun a b => a.1 < b.1).map fun (k, v) =>
    match v with
    | .ptr as p => s!"{k}:p{as}:{p.alloc}:{p.off}"
    | _ => s!"{k}:{reprStr v}"
  let raw := s!"{String.intercalate ";" entries.toList}|{fcs.compress}|{fill}"
  AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash raw.toUTF8)

abbrev PrepKey := AirKey × Bool × Option String × Option (Bool × Bool) × String

/-- Cached static analysis bundles (`Prepared`), by `(airKey, ftz, rcpDigest?, mathFlags?,
globalsFp)`, the last 256 (LRU). -/
initialize prepCache : IO.Ref (Array (PrepKey × Prepared)) ←
  IO.mkRef #[]

/-- What `kernel` uses of the AIR file `path` (`Kernel.parseKernel`). -/
def parseAir (path : System.FilePath) (kernel : String) : E (AirKey × Module) := do
  let md ← path.metadata
  let bytes ← IO.FS.readBinFile path
  let digest := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash bytes)
  let key : AirKey := (path.toString, md.byteSize.toNat, md.modified.sec, md.modified.nsec, digest, kernel)
  if let some m := ← lruGet airCache key then return (key, m)
  match Kernel.parseKernel bytes kernel with
  | .ok m =>
    lruPut airCache key m
    pure (key, m)
  | .error e => unsupported s!"parse error at line {e.line}: {e.msg}"

/-- The case in `dir`, its files, its AIR text and module, and what Python needs of its setup: a
launch directory's (launch.json: built by `Rec.FinderCase`) or a case directory's (case.json). -/
def readCase (dir : System.FilePath) : E (Json × Files × Module × Json × AirKey) := do
  if ← (dir / "launch.json").pathExists then
    let run ← liftExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
    let (key, mod) ← parseAir (dir / (← str run "air")) (← str run "kernel")
    match ← (AIRLean.Rec.FinderCase.build dir mod).toBaseIO with
    | .ok (.ok (c, fs, info)) =>
      let files : Files := fun k => match fs.find? (·.1 == k) with
        | some (_, b) => pure b
        | none => stop (Json.mkObj [("status", "error"), ("reason", s!"no case file {k}")])
      return (c, files, mod, info, key)
    | .ok (.error e) => unsupported s!"case: {e}"
    | .error e => stop (Json.mkObj [("status", "error"), ("reason", s!"cannot read the launch: {e}")])
  let case ← liftExcept (Json.parse (← IO.FS.readFile (dir / "case.json")))
  let (key, mod) ← parseAir (dir / (← str case "air")) (← str case "kernel")
  pure (case, fun k => IO.FS.readBinFile (dir / k), mod, .null, key)

/-- Build concrete + fast-div + math-table + texture-sampler + raytracing `Ops` for `(mod, L, ftz, rcp?, math?)`. -/
def makeOps (mod : Module) (L : Layout) (ftz : Bool) (rcp? : Option ByteArray) (math? : Option MathTab.Tab) :
    Ops Concrete.Priv :=
  let ops := FastGep.ops L ftz   -- `Concrete.ops` (`FastGep.ops_gep`)
  let ops := match rcp? with
    | some t => { ops with fbin := fun op fl k x y => match op, x, y with
        | .fdiv, .flt _ a, .flt _ b =>
          if fl.contains FastDiv.fastFlag then pure (.flt k (FastDiv.fdiv t a b))
          else ops.fbin op fl k x y
        | _, _, _ => ops.fbin op fl k x y }
    | none => ops
  -- the tabled math functions from the GPU's tables, as `monitorcheck --math` (`opsM`)
  let ops := match math? with
    | some t => MathTab.ops t ftz ops
    | none => ops
  -- `air.get_read_sampler()`, local raytracing intrinsics, and render/mesh output intrinsics
  Render.renderOps (Raytracing.rtOps (fun ty => Eval.build mod zeroLeaf 32 ty) (AIRLean.Check.Texture.samplerOps ops))

def load (dir : System.FilePath) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) : E Case := do
  let (case, files, mod, info, airKey) ← readCase dir
  let kernel ← str case "kernel"
  let opts ← fld case "options"
  let ftz ← liftExcept ((← fld opts "ftz").getBool?)
  let nax := optBool opts "nax" false
  let naxCoopVerified := nax && optBool opts "nax_coop_verified" false
  let naxConvVerified := nax && optBool opts "nax_conv2d_verified" false
  let L := Layout.ofModule mod
  let ops := makeOps mod L ftz rcp? math?
  let some kfn := mod.function? kernel | unsupported s!"kernel {kernel} not defined"
  let some ki := mod.kernels.find? (·.name == kernel) | unsupported s!"kernel {kernel} not in !air.kernel"
  let fcs ← fld case "function_constants"
  let fill := (case.getObjValAs? String "fill").toOption.getD ""
  let s ← setupGlobals mod L ops fcs {} fill
  let (s, args) ← setupArgs files case mod L kfn ki s
  let s ← setupResources files case s
  let s ← writeSlots case s
  let s := { s with generated := (info.getObjValAs? Bool "generated").toOption.getD false }
  let (s, args) ← setupTextures case L kfn ki s args
  let noMem := optBool case "no_memory" false
  let s := if noMem then { s with init := {} } else s
  let gv (n : String) : Option Val :=
    s.globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 ⟨Eval.unlinkedFnAlloc, 0⟩) else none)
  let rcpDigest? := rcp?.map fun b => AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash b)
  let mathFlags? := math?.map fun t => (t.hasExp2, t.tableFtz)
  let prepKey : PrepKey := (airKey, ftz, rcpDigest?, mathFlags?, globalsFingerprint s.globals fcs fill)
  let cached? ← lruGet prepCache prepKey
  let prep ← match cached? with
    | some p => pure p
    | none =>
      let prog0 := flatGeps L (Eval.prepare ops mod gv)
      let needRcp := ftz && rcp?.isNone && (ApproxRules.withRules prog0 true).1.fns.any fun f =>
        f.code.any fun i => match i.op with
          | .fbin .fdiv fl .. => fl.contains FastDiv.fastFlag
          | _ => false
      let (prog0, rules) := ApproxRules.withRules prog0 (ftz && rcp?.isSome)
      let prog0 := match math? with
        | some t => MathTab.markProg ftz prog0 t.hasExp2 t.tableFtz
        | none => prog0
      let ptrConst := Kernel.ptrtointConst mod
      let ptrL := if ptrConst then ptrLines mod else some {}
      let mp := Monitor.MProg.build mod
      let ctlSync := RaceDet.ctlSync mod mp
      let (flags, unsure) := RaceDet.flagReads mod
      let usesAtomics := RaceDet.usesAtomics mod
      let written := (mod.function? kernel).bind (writtenRoots mod gv)
      let volatile := ((mod.function? kernel).map volatileLines).getD {}
      let allocas := allocaNames mod
      let p : Prepared := { L, prog := prog0, rules, needRcp, ptrConst, ptrLines := ptrL, mp, ctlSync,
                            flags, unsure, usesAtomics, written, volatile, allocas }
      lruPut prepCache prepKey p
      pure p
  -- a global declared in address space 0 is shared memory all the same (`Machine.setup`);
  -- store only the id set and sizes so the closures do not retain `s.mem`
  let (genericSet, sharedSet, spaceMap) : Std.HashSet Nat × Std.HashSet Nat × Std.HashMap Nat AddrSpace := Id.run do
    let mut g : Std.HashSet Nat := {}
    let mut sh : Std.HashSet Nat := {}
    let mut sp : Std.HashMap Nat AddrSpace := {}
    for h : i in [0:s.mem.allocs.size] do
      let id := firstId + i
      let as := s.mem.allocs[i].as
      if as == 0 then g := g.insert id
      sh := sh.insert id
      sp := sp.insert id as
    for (id, _) in s.sparse.toList do
      sh := sh.insert id
      sp := sp.insert id 1
    return (g, sh, sp)
  let generic (a : Nat) : Bool := genericSet.contains a
  let prog := { prep.prog with sharedAlloc := sharedSet.contains }
  let cap ← nat case "max_steps_per_thread"
  -- an access at a negative offset of a shared allocation is out of bounds (`GroupEval.locAt`)
  let allocSizes : Array Nat := s.mem.allocs.map (·.data.size)
  let sparseSizes : Std.HashMap Nat Nat := s.sparse.fold (fun m id sp => m.insert id sp.size) {}
  let size (a : Nat) : Option Nat :=
    sparseSizes.get? a <|> (if a < firstId then none else allocSizes[a - firstId]?)
  let cd := { Concrete.codec L ftz with allocSize := size, generic, allocSpace := spaceMap.get? }
  pure { case, info, mod, kernel, L, ops, s, args, gv, prog, rules := prep.rules, ftz, nax,
         naxCoopVerified, naxConvVerified,
         needRcp := prep.needRcp, cap, cd, ptrConst := prep.ptrConst, prep, rcp?, math? }

/-- Launch grid geometry and kernel function index, hoisted out of the per-threadgroup loop. -/
structure GroupSpec where
  T : Dim3
  G : Dim3
  tpg : Dim3
  threads : Bool
  kfi : Nat

def groupSpec (c : Case) : E GroupSpec := do
  let case := c.case
  let T ← dim3 case "threadgroup_size"
  let grid ← dim3 case "grid"
  let threads := (← str case "dispatch") == "threads"
  let G : Dim3 := if threads then grid else ⟨grid.x * T.x, grid.y * T.y, grid.z * T.z⟩
  let tpg ← dim3 case "threadgroups_per_grid"
  let some kfi := c.prog.find? c.kernel | unsupported "kernel not compiled"
  pure { T, G, tpg, threads, kfi }

/-- Threadgroup `tg` of the case using pre-parsed `gs`: coordinates, linear index and the threads'
start states; none when it has no threads. -/
def groupAtDim (c : Case) (gs : GroupSpec) (tg : Dim3) : E (Option (Dim3 × Nat × Array Th)) := do
  let tsz : Dim3 := if gs.threads then
      ⟨min gs.T.x (gs.G.x - tg.x * gs.T.x), min gs.T.y (gs.G.y - tg.y * gs.T.y),
       min gs.T.z (gs.G.z - tg.z * gs.T.z)⟩
    else gs.T
  let n := tsz.x * tsz.y * tsz.z
  if n == 0 then return none
  let lin := tg.x + gs.tpg.x * (tg.y + gs.tpg.y * tg.z)
  let mut init : Array Th := Array.mkEmpty n
  for t in [0:n] do
    let lid : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
    let ctx : ThreadCtx :=
      { tg, lid, tsz, dispatchTsz := gs.T, tgs := gs.tpg, grid := gs.G, tidx := t }
    let vs ← c.args.mapM fun
      | .val v | .approxVal v => pure v
      | .builtin nm ty =>
        match Render.builtinVal (fun ty => Eval.build c.mod zeroLeaf 32 ty) ctx nm ty with
        | some r => ok r
        | none => ok (ctx.builtin nm ty)
    init := init.push (thread (← ok (Eval.start c.prog ctx gs.kfi vs)) t)
  return some (tg, lin, init)

/-- Threadgroup `cj` of the case using pre-parsed `gs`: coordinates, linear index and the threads'
start states; none when it has no threads. -/
def groupAtSpec (c : Case) (gs : GroupSpec) (cj : Json) : E (Option (Dim3 × Nat × Array Th)) := do
  groupAtDim c gs (← dim3Of cj)

/-- Threadgroup `cj` of the case: coordinates, linear index and the threads' start states; none
when it has no threads. (Made one at a time: an access-set run takes up to 65,536.) -/
def groupAt (c : Case) (cj : Json) : E (Option (Dim3 × Nat × Array Th)) := do
  groupAtSpec c (← groupSpec c) cj

/-- All threadgroups of the case (`groupAt` for each; the ones without threads left out). -/
def groups (c : Case) : E (Array (Dim3 × Nat × Array Th)) := do
  let gs ← groupSpec c
  let mut out := #[]
  for cj in ← arr c.case "threadgroups" do
    if let some g ← groupAtSpec c gs cj then out := out.push g
  return out

/-- One thread of each static initialiser. -/
def inits (c : Case) : E (Array Th) := do
  let one : Dim3 := ⟨1, 1, 1⟩
  let ctx : ThreadCtx :=
    { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz := one, dispatchTsz := one, tgs := one, grid := one, tidx := 0 }
  c.mod.staticInits.toArray.filterMapM fun name => do
    let some fi := c.prog.find? name | return none
    return some (thread (← ok (Eval.start c.prog ctx fi #[])) 0)

/-- The case's allocations that changed, as hex. -/
def changed (c : Case) (m : Mem) : Json := Id.run do
  let mut memory : Array (String × Json) := #[]
  for k in c.s.created do
    let some a := m.get? (c.s.caseIds.getD k 0) | continue
    if a.data != (c.s.init.get? k).getD .empty then
      memory := memory.push (toString k, Group.hex a.data)
  return Json.mkObj memory.toList

/-- The evaluator alone: memory and steps (and the events, with `trace`). -/
def plain (c : Case) (trace : Bool) : E Json := do
  let ⟨case, _, mod, kernel, _L, ops, s, args, _gv, prog, _, _, _, _, _, _, cap, cd, _, _, _, _⟩ := c
  if !s.sparse.isEmpty then unsupported "a sparse buffer (the finder only)"
  let nx := GroupEval.next ops prog cd cap
  let mut g : Grid := { m := s.mem }
  -- static initialisers: one thread each, before the threadgroups (not in the output)
  for name in mod.staticInits do
    let some fi := prog.find? name | continue
    let one : Dim3 := ⟨1, 1, 1⟩
    let ctx : ThreadCtx :=
      { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz := one, dispatchTsz := one, tgs := one, grid := one, tidx := 0 }
    let th := thread (← ok (Eval.start prog ctx fi #[])) 0
    let (m, g') := g.take
    -- an output entry the static initialiser's steps go to (dropped below)
    g ← { g' with perTg := #[0] }.run nx #[] 0 (Group.start nx (fun _ => th) 1 0 m)
    unless g.parked.isEmpty do unsupported s!"static initialiser {name} spin-waits"
    g := { g with perTg := #[] }
  -- the trace leaves the static initialisers out
  g := { g with evLeft := if trace then traceLimit else 0 }
  let T ← dim3 case "threadgroup_size"
  let grid ← dim3 case "grid"
  let threads := (← str case "dispatch") == "threads"
  let G : Dim3 := if threads then grid else ⟨grid.x * T.x, grid.y * T.y, grid.z * T.z⟩
  let tpg ← dim3 case "threadgroups_per_grid"
  let some kfi := prog.find? kernel | unsupported "kernel not compiled"
  let mut ran : Array Json := #[]
  for cj in ← arr case "threadgroups" do
    let c ← dim3Of cj
    let tsz : Dim3 := if threads then
        ⟨min T.x (G.x - c.x * T.x), min T.y (G.y - c.y * T.y), min T.z (G.z - c.z * T.z)⟩
      else T
    let n := tsz.x * tsz.y * tsz.z
    if n == 0 then continue
    let lin := c.x + tpg.x * (c.y + tpg.y * c.z)
    let mut init : Array Th := #[]
    for t in [0:n] do
      let lid : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
      let ctx : ThreadCtx :=
        { tg := c, lid := lid, tsz := tsz, dispatchTsz := T, tgs := tpg, grid := G, tidx := t }
      let vs ← args.mapM fun
        | .val v | .approxVal v => pure v
        | .builtin nm ty =>
          match Render.builtinVal (fun ty => Eval.build mod zeroLeaf 32 ty) ctx nm ty with
          | some r => ok r
          | none => ok (ctx.builtin nm ty)
      init := init.push (thread (← ok (Eval.start prog ctx kfi vs)) t)
    ran := ran.push (coords c)
    let idx := g.perTg.size
    g := { g with perTg := g.perTg.push 0, shape := g.shape.push (c, tsz) }
    let (m, g') := g.take
    let m ← ok (freshTg s m)
    g ← g'.run nx s.tgAllocs idx (Group.start nx (fun j => init[j]!) init.size lin m)
    if !g.parked.isEmpty then g ← g.resume nx s.tgAllocs
  if !g.parked.isEmpty then
    g ← g.resume nx s.tgAllocs
    for p in g.parked do
      g ← g.finishStuck nx p
  let m := g.m
  -- changed allocations
  let mut memory : Array (String × Json) := #[]
  for k in s.created do
    let some a := m.get? (s.caseIds.getD k 0) | continue
    if a.data != (s.init.get? k).getD .empty then
      memory := memory.push (toString k, Group.hex a.data)
  let inexact := #[(g.notes &&& noteUndef != 0, "undef"), (g.notes &&& noteApprox != 0, "approx"),
    (g.inactive, "inactive-lane"), (g.uncomputed, "collective"),
    (g.uninit, "uninit")].filterMap fun (b, w) =>
      if b then some (Json.str w) else none
  let evs : List (String × Json) := if !trace then [] else
    ("events", Json.arr g.events) ::
      (if g.events.size ≥ traceLimit then [("events_truncated", Json.bool true)] else [])
  pure (Json.mkObj ([("status", Json.str "ok"), ("threadgroups", Json.arr ran), ("steps", g.total),
    ("steps_per_threadgroup", Json.arr (g.perTg.map Lean.toJson)), ("memory", Json.mkObj memory.toList),
    ("inexact", Json.arr inexact)] ++ evs))


mutual
private def hasUndefAux (fuel : Nat) (v : Value) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match v with
    | .undef _ | .poison _ => true
    | .agg _ es => es.any (hasUndefAux fuel)
    | .cexpr _ e => cexprUndefAux fuel e
    | _ => false

private def cexprUndefAux (fuel : Nat) (e : ConstExpr) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match e with
    | .gep _ _ b is => hasUndefAux fuel b || is.any (hasUndefAux fuel)
    | .cast _ v => hasUndefAux fuel v
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => hasUndefAux fuel a || hasUndefAux fuel b
    | .select x a b => hasUndefAux fuel x || hasUndefAux fuel a || hasUndefAux fuel b
end

/-- Does a constant hold `undef` or `poison` (`Machine._init_from_const` leaves such leaves
uninitialised, the evaluator's memory holds them as values)? -/
def hasUndef (v : Value) : Bool := hasUndefAux 10000 v

def cexprUndef (e : ConstExpr) : Bool := cexprUndefAux 10000 e

/-! ## The finder's threadgroups (`Machine._run`, with parking) -/

/-- A threadgroup the finder parked on a spin-wait: its state, threadgroup memory and part of
the run, linear index and entry in the output. -/
structure FParked where
  st : Finder.GSt
  tgMem : Array (Nat × Alloc)
  part : Finder.TgPart
  lin : Nat
  idx : Nat

/-- The finder's run so far. -/
structure FGrid where
  m : Mem
  r : Finder.Run
  total : Nat := 0
  notes : UInt8 := 0
  inactive : Bool := false
  perTg : Array Nat := #[]
  parked : Array FParked := #[]
  /-- The linear index of each threadgroup by serial (`RaceDet.St.tg`; none: a static
  initialiser, the interpreter's threadgroup -1). -/
  lins : Array (Option Nat) := #[]
  /-- A thread ran past its step budget (`Machine._nonterminating`): the launch stopped; the
  threadgroup it was in, and those parked then, did not run whole (`_cut`). -/
  stopped : Bool := false
  cut : Array Nat := #[]

/-- A spinner's poll: where, the bytes it read, the line. -/
def spinOf : Group.Yield Finder.FT Mem → Option (Group.Loc × ByteArray × Nat)
  | .spin l v line _ => some (l, v, line)
  | _ => none

/-- A finding of a spin-wait of thread state `s` polling `l` (`occupancy-hang`,
`nonterminating`: SUSPECT, the poll's line). -/
def spinFnd (kind : String) (s : Finder.FT) (w : Group.Loc × ByteArray × Nat) : Finder.Fnd :=
  let (l, v, line) := w
  { kind, line, definite := false, tg := s.g.t.ctx.tg, lid := s.g.t.ctx.lid, rule := "",
    alloc := some l.alloc, offset := l.off, bytes := v.size }

section
variable (cfg : Finder.Cfg) (tgAllocs : Array Nat)

/-- Threadgroup `idx` ended in state `st`: its steps. -/
def FGrid.ended (g : FGrid) (idx : Nat) (st : Finder.GSt) : FGrid :=
  let ths := st.ths.map (·.state)
  let steps := ths.foldl (fun a th => a + th.g.t.steps) 0
  { g with m := st.mem, total := g.total + steps, perTg := g.perTg.set! idx steps,
           notes := ths.foldl (fun a th => a ||| th.g.t.notes) g.notes,
           inactive := g.inactive || ths.any (!·.g.inactive.isEmpty) }

/-- Run threadgroup `idx` (linear index `lin`) from `st` with `g.r` to its end, or park it.
`spins`: the polls of the spinners given up on (`_finish_stuck`), for the finding of one that
runs past its budget. -/
def FGrid.run (g : FGrid) (idx lin : Nat) (st : Finder.GSt)
    (spins : Array (Option (Group.Loc × ByteArray × Nat)) := #[]) : Except String FGrid := do
  -- `g` is taken apart so that the run is not shared while the threadgroup runs: a shared
  -- run's tables (the race records) would be copied whole
  let ⟨m, r, total, notes, inactive, perTg, parked, lins, stopped, cut⟩ := g
  let (st, r, e) ← Finder.runTg cfg st r
  let g : FGrid := ⟨m, r, total, notes, inactive, perTg, parked, lins, stopped, cut⟩
  -- a finished threadgroup's SIMD accesses (`PerfFacts`; not one stopped by a step budget)
  let g := if e matches .done || e matches .stuck .. then
      { g with r := { g.r with pf := g.r.pf.map (·.finish st.tg) } } else g
  match e with
  | .done => pure (g.ended idx st)
  | .parked =>
    if !spins.isEmpty then throw "a spin-wait after the spinning threads were given up"
    let p : FParked := { st := { st with mem := {} }, tgMem := stash tgAllocs st.mem,
                         part := r.park tgAllocs, lin, idx }
    pure { g with m := st.mem, parked := g.parked.push p }
  | .stuck j =>
    let some w := (spins[j]?.getD none) <|> spins.findSome? id
      | throw "a spinner past its budget without its poll"
    let r ← r.addAll #[spinFnd "nonterminating" st.ths[j]!.state w]
    pure ({ g with r := ← r.flush }.ended idx st)
  | .budget j p =>
    -- `Machine._nonterminating`: DEFINITE `infinite-loop` when the registers repeat and no
    -- out-of-bounds write was made (`loops.prove_cycle`), else SUSPECT `nonterminating`
    let s := st.ths[j]!.state
    let base : Finder.Fnd := { kind := "nonterminating", line := p.line, definite := false,
                               tg := s.g.t.ctx.tg, lid := s.g.t.ctx.lid, rule := "" }
    let f := match p.result with
      | some (some (period, steps, lines)) =>
        if r.oobw then base
        else { base with kind := "infinite-loop", definite := true, rule := "infinite-loop",
                         sizes := [period, steps], lines := lines.toList }
      | _ => base
    let r ← r.addAll #[f] (defer := false)
    let g := { g with r }.ended idx st
    -- the parked threadgroups' steps so far
    let parkedSteps := g.parked.foldl (fun a q =>
      q.st.ths.foldl (fun a th => a + th.state.g.t.steps) a) 0
    let g := { g with total := g.total + parkedSteps }
    pure { g with stopped := true, cut := (g.parked.map (·.idx)).push idx, parked := #[] }

private def FGrid.resumeAux (fuel : Nat) (g : FGrid) : Except String FGrid := do
  match fuel with
  | 0 => throw "parked threadgroup resume limit exceeded"
  | fuel + 1 =>
    let mut g := g
    let mut progress := false
    for p in g.parked do
      if g.r.done then return g
      let mem := restore g.m p.tgMem
      let woken := (List.range p.st.ths.size).filter fun j => p.st.ths[j]!.woken Concrete.bytes mem
      if woken.isEmpty then continue
      progress := true
      let mut r := g.r
      for j in woken do
        let some w := spinOf p.st.ths[j]! | continue
        let (l, _, _) := w
        let key := (if l.space == 3 then p.part.rd.tg + 1 else 0, l.alloc, l.off)
        -- released by an earlier threadgroup (or a static initialiser): launch order is fine
        let earlier := match r.rd.sync.get? key with
          | some (_, _, some ser) => (g.lins.getD ser none).all (· < p.lin)
          | _ => false
        if !earlier then r ← r.addAll #[spinFnd "occupancy-hang" p.st.ths[j]!.state w]
      g := { g with r := r.unpark p.part, parked := g.parked.filter (·.idx != p.idx) }
      g ← FGrid.run cfg tgAllocs g p.idx p.lin { p.st with mem := mem, cur := 0 }
      if g.stopped then return g
    if progress && !g.r.done then FGrid.resumeAux fuel g else pure g

/-- Resume parked threadgroups whose polled bytes changed (`Machine._resume_parked`), each
spinner woken by a threadgroup launched after it an `occupancy-hang`. -/
def FGrid.resume (g : FGrid) : Except String FGrid :=
  FGrid.resumeAux cfg tgAllocs 1000000 g

/-- Nothing left can change what a parked threadgroup polls (`Machine._finish_stuck`): its
spinners go on without counting polls for `spinBudget` more steps. -/
def FGrid.finishStuck (g : FGrid) (p : FParked) : Except String FGrid :=
  let spins := p.st.ths.map spinOf
  let ths := p.st.ths.map fun
    | .spin _ _ _ s => Finder.lazyNext
      { s with g := { s.g with spinOff := true, stepCap := some (s.g.t.steps + GroupEval.spinBudget) } }
    | y => y
  FGrid.run cfg tgAllocs { g with r := g.r.unpark p.part, parked := g.parked.filter (·.idx != p.idx) } p.idx p.lin
    { p.st with mem := restore g.m p.tgMem, ths, cur := 0 } spins

end

/-- The length of `b` without its trailing zero bytes. -/
def lenNZ (b : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 => if b.get! i != 0 then i + 1 else lenNZ b i

/-- An access-set run's masks and final bytes (`Finder.Hz`, for `airlean/hazard/access.py`):
per tracked case allocation `k`, the files `hz{k}r.bin`, `hz{k}w.bin` and `hz{k}x.bin` hold its
read, write and atomic masks up to their last byte accessed, and where it wrote, `hz{k}d.bin`
and `hz{k}s.bin` its bytes and byte states (`Shadow.MemSh`: 1 is exact) as far as the write
mask reaches. The rows: `[k, read, write, atomic]` lengths. -/
def hzOut (dir : System.FilePath) (s : Setup) (track : Array Nat) (r : Finder.Run) (m : Mem) :
    IO Json := do
  let mut rows : Array Json := #[]
  for k in track do
    let some id := s.caseIds.get? k | continue
    let mut lens : Array Nat := #[]
    for (kind, tag) in [(0, "r"), (1, "w"), (2, "x")] do
      let b := (r.hz.masks.get? (id, kind)).getD .empty
      let n := lenNZ b b.size
      if n > 0 then IO.FS.writeBinFile (dir / s!"hz{k}{tag}.bin") (b.extract 0 n)
      lens := lens.push n
    let w := lens[1]!
    if w > 0 then
      let data : ByteArray := match m.get? id with
        | some a => a.data
        | none => .empty
      let st : ByteArray := match r.ms.get? id with
        | some (sh, _) => sh.st
        | none => .empty
      IO.FS.writeBinFile (dir / s!"hz{k}d.bin") (data.extract 0 w)
      IO.FS.writeBinFile (dir / s!"hz{k}s.bin") (st.extract 0 w)
    rows := rows.push (Json.arr #[k, lens[0]!, w, lens[2]!])
  return Json.arr rows

/-- Stage D's output (`Sem.DiffExec`): for every buffer allocation of the case the run's bytes
(`dx<K>.data` in `dir`) and a class per byte (`dx<K>.cls`): 0 not written (the race detector's
device records, `Machine.rec`, but no word a threadgroup in `cut` wrote), 1 written and exact,
2 written and approximate only, 3 written otherwise; and the probes. -/
def dxViews (dir : System.FilePath) (c : Case) (m : Mem) (r : Finder.Run) (cut : Array Dim3) :
    E (List (String × Json)) := do
  let mut ids : Array (Nat × Nat) := #[]
  for a in ← arr c.case "allocs" do
    let some k := (a.getObjValAs? Nat "id").toOption | continue
    if (a.getObjValAs? String "kind").toOption != some "buffer" || !(a.getObjVal? "file" matches .ok _) then
      continue
    let id := c.s.caseIds.getD k 0
    if !c.s.sparse.contains id then ids := ids.push (k, id)
  let mut wr : Std.HashMap Nat ByteArray := {}
  for (_, id) in ids do
    wr := wr.insert id (ByteArray.mk (Array.replicate (((m.get? id).map (·.data.size)).getD 0) 0))
  for (key, recs) in r.rd.dev.toList do
    let id := (key >>> 40).toNat
    let some w0 := wr.get? id | continue
    let w := (key &&& 0xFFFFFFFFFF).toNat
    -- a word the cut threadgroup wrote is not written: it may have left a value it would
    -- overwrite later (`Machine._cut`)
    if recs.any fun rc => rc.write && cut.any (· == rc.wit.1) then continue
    let w0 := recs.foldl (init := w0) fun w0 rc =>
      if !rc.write then w0 else Id.run do
        let mut w0 := w0
        for i in [0:4] do
          if RaceDet.bit rc.mask i && w * 4 + i < w0.size then w0 := w0.set! (w * 4 + i) 1
        return w0
    wr := wr.insert id w0
  let mut out : Array Json := #[]
  for (k, id) in ids do
    let (some a, some (sh, _)) := (m.get? id, r.ms.get? id) | continue
    let w := wr.getD id .empty
    let mut cls := ByteArray.emptyWithCapacity w.size
    for h : i in [0:w.size] do
      let x := sh.byte i
      cls := cls.push (if w[i] == 0 then 0
        else if x &&& Shadow.fInit == 0 || x &&& (Shadow.fGen ||| Shadow.fBad ||| Shadow.fStale) != 0 then 3
        else if x &&& Shadow.fApx != 0 then 2 else 1)
    IO.FS.writeBinFile (dir / s!"dx{k}.data") a.data
    IO.FS.writeBinFile (dir / s!"dx{k}.cls") cls
    out := out.push (toString k)
  let line (x : Option Nat) : Json := (x.map (Json.num ·)).getD Json.null
  let p := r.dx
  pure [("dx_views", Json.arr out), ("dx", Json.mkObj [("branch", line p.branch), ("dst", line p.dst),
    ("rounded", p.rounded), ("round_failed", p.roundFailed)])]

/-- The allocations an access-set run tracks when the case does not list them (`hazard.access.tracked`):
the device views of the bound `MTLBuffer`s, in binding order, then the buffers only stored pointers
reach. -/
def trackedAllocs (case : Json) : E (Array Nat) := do
  let allocs ← arr case "allocs"
  let space (k : Nat) : Option Nat := (allocs.find? fun a => (a.getObjValAs? Nat "id").toOption == some k).bind
    fun a => (a.getObjValAs? Nat "space").toOption
  let mut out : Array Nat := #[]
  for b in ← arr case "bindings" do
    if (b.getObjValAs? String "kind").toOption != some "buffer" then continue
    let some k := (b.getObjValAs? Nat "alloc").toOption | continue
    if space k == some 1 && !out.contains k then out := out.push k
  for a in allocs do
    if (a.getObjValAs? Bool "resource").toOption.getD false then
      let k ← nat a "id"
      if !out.contains k then out := out.push k
  return out

/-- A same-SIMD-group race's finding with `divergent` (`IR.Diverge.divergentLines`), which the
message says (`Machine._same_sg_msg`). -/
def divergentJson (mod : Module) (j : Json) (line other : Nat) : Json :=
  let x := j.getObjValD "extra"
  j.setObjVal! "extra" (x.setObjVal! "race" ((x.getObjValD "race").setObjVal! "divergent"
    (AIRLean.IR.Diverge.divergentLines mod line other)))

/-! ## The trace of one thread (`airlean explain`, `Sem.WitTrace`) -/

private def traceValAux (fuel : Nat) (v : Val) : Json :=
  match fuel with
  | 0 => Json.null
  | fuel + 1 =>
    match v with
    | .int _ b => (b.toNat : Json)
    | .wide w lo hi => (wideToNat w lo hi : Json)
    | .flt k b => Json.mkObj [("f", (b.toNat : Json)), ("k", match k with
        | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double")]
    | .ptr _ p => match p.toAddr? with
      | some x => (x.toNat : Json)
      | none => if p.alloc == 0 then (p.off : Json) else Json.null
    | .poison _ | .undef _ => (0 : Nat)
    | .vec es | .agg es => Json.arr (es.map (traceValAux fuel))

/-- A register value as `airlean/report/explain.py` prints it: an integer's bits, a float's bits and
format, a pointer's address (`Ptr.toAddr?`, the interpreter's; a raw or wild one its offset),
undef and poison as 0 (the interpreter's register holds 0 there), lanes and elements as lists. -/
def traceVal (v : Val) : Json := traceValAux 10000 v

/-- The case's `trace`: {"thread": [[tg], [lid]], "last": N, "stop": [kind, line] or null}. -/
def traceOf (c : Case) : E (Option WitTrace) := do
  let some j := (c.case.getObjVal? "trace").toOption | return none
  let th ← arr j "thread"
  let (some tg, some lid) := (th[0]?, th[1]?) | unsupported "trace: a thread"
  let stop := (j.getObjValAs? (String × Nat) "stop").toOption
  pure (some { tg := ← dim3Of tg, lid := ← dim3Of lid, last := ← nat j "last",
               kind := (stop.map (·.1)).getD "", line := (stop.map (·.2)).getD 0,
               late := c.s.tgAllocs })

/-- The trace's answer: the steps ([line, value or null]) and whether the finding happened. -/
def traceJson (w : WitTrace) : Json :=
  let w := w.commit none
  Json.mkObj [("steps", Json.arr (w.steps.map fun (l, v) =>
    Json.arr #[(l : Json), (v.map traceVal).getD Json.null])), ("hit", w.hit)]

/-- Result of one speculatively parallel threadgroup, holding no references to base `Mem` or
base `MemSh.st` so commits update the live state in place. -/
structure ParOut where
  tg : Dim3
  lin : Nat
  steps : Nat
  notes : UInt8
  inactive : Bool
  devOv : Finder.DevOv
  shDiffs : Array (Nat × Shadow.ShOverlay × Std.HashMap Nat Shadow.Bad)
  found : Std.HashMap (String × Nat) Finder.Fnd
  order : Array (String × Nat)
  ovf : Array String
  rt : Bool
  mw : Nat
  mwLvl : UInt8
  oobw : Bool
  frees : Nat
  nanSize : Nat
  racyEmpty : Bool
  emu64Empty : Bool
  stopped : Option String
  done : Bool
  rdDev : Std.HashMap UInt64 RaceDet.WordSlot
  hzLog : Array (Nat × Nat × Nat × Nat × UInt8)
  hzUses : Array Finder.Fnd
  pf : Option PerfFacts.St

/-- Wrap every non-threadgroup shared allocation in `ms` with an empty `ShOverlay` so parallel
tasks read `st` directly and write only modified 4 KiB pages. -/
def wrapMsOv (ms : Monitor.MemShs) (tgIds : Std.HashSet Nat) : Monitor.MemShs × Array Nat :=
  ms.fold (fun (acc, ids) id (cell, sp) =>
    if id ≥ 2 ^ 23 || tgIds.contains id then (acc, ids)
    else (acc.insert id ({ cell with ov := some {} }, sp), ids.push id)) ({}, #[])

/-- Run one threadgroup against a read-only `(mBase, msBase)` snapshot; returns `none` when the
threadgroup must be re-run sequentially (error, park, budget, stuck). -/
def runParTg (cfg : Finder.Cfg) (s : Setup) (mBase : Mem) (msBase : Monitor.MemShs)
    (devIds : Array Nat) (baseRun : Finder.Run) (freshSh : Monitor.MemShs → Monitor.MemShs)
    (start : Array Th → Nat → Mem → Finder.GSt) (tg : Dim3) (lin : Nat) (init : Array Th)
    (tgSerial : Nat) : Option ParOut :=
  match freshTg s mBase with
  | .error _ => none
  | .ok mTg =>
    let st := start init lin mTg
    let rTg : Finder.Run :=
      { ms := freshSh msBase,
        races := baseRun.races,
        exitBeforeBarrier := baseRun.exitBeforeBarrier,
        reportSuspect := baseRun.reportSuspect,
        rc := baseRun.rc,
        tgIds := baseRun.tgIds,
        viewHolders := baseRun.viewHolders,
        nan := baseRun.nan,
        rd := ({} : RaceDet.St).start tgSerial init.size,
        tgs := tgSerial + 1,
        hz := { track := baseRun.hz.track, seeded := baseRun.hz.seeded, log := some #[] },
        pf := baseRun.pf.map fun p => { abase := p.abase },
        devOv := some { tgIds := baseRun.tgIds } }
    match Finder.runTg cfg st rTg with
    | .ok (st, rTg, .done) =>
      let pf := rTg.pf.map (·.finish lin)
      let ths := st.ths.map (·.state)
      let steps := ths.foldl (fun a th => a + th.g.t.steps) 0
      let notes := ths.foldl (fun a th => a ||| th.g.t.notes) 0
      let inactive := ths.any (!·.g.inactive.isEmpty)
      let shDiffs := devIds.foldl (fun acc id =>
        match rTg.ms.get? id with
        | some (cell, _) => match cell.ov with
          | some shOv => if shOv.ranges.isEmpty then acc else acc.push (id, shOv, cell.bads)
          | none => acc
        | none => acc) #[]
      some { tg, lin, steps, notes, inactive,
             devOv := rTg.devOv.getD {}, shDiffs,
             found := rTg.found, order := rTg.order, ovf := rTg.ovf,
             rt := rTg.rt, mw := rTg.mw, mwLvl := rTg.mwLvl, oobw := rTg.oobw,
             frees := rTg.frees, nanSize := rTg.nan.size,
             racyEmpty := rTg.racy.isEmpty, emu64Empty := rTg.emu64.isEmpty,
             stopped := rTg.stopped, done := rTg.done,
             rdDev := rTg.rd.dev,
             hzLog := rTg.hz.log.getD #[], hzUses := rTg.hz.uses, pf }
    | _ => none

abbrev BatchWrites := Std.HashMap (Nat × Nat) (Array (Nat × Nat))

def addBatchRange (bw : BatchWrites) (alloc lo hi : Nat) : BatchWrites :=
  if lo ≥ hi then bw else Id.run do
    let mut bw := bw
    for p in [lo / Finder.devOvPage : (hi - 1) / Finder.devOvPage + 1] do
      let key := (alloc, p)
      let ivs := (bw.get? key).getD #[]
      bw := bw.erase key
      bw := bw.insert key (ivs.push (lo, hi))
    return bw

/-- True when `o` can commit onto `g` with exact sequential parity (no conflicts with `batchW`
or `g.r.rd.dev`, no fallback-requiring events). -/
def canCommit (g : FGrid) (baseNanSize : Nat) (batchW : BatchWrites) (o : ParOut) : Bool := Id.run do
  if o.stopped.isSome || o.done || o.mwLvl != 0 || o.mw != 0 || o.oobw || !o.racyEmpty || !o.emu64Empty ||
      o.nanSize != baseNanSize || o.devOv.spun then
    return false
  if o.order.any fun k => k.1 == "race" || (o.found.get? k).any (·.afterReturn) then
    return false
  if !batchW.isEmpty then
    let overlaps (alloc lo hi : Nat) : Bool :=
      if lo ≥ hi then false else Id.run do
        for p in [lo / Finder.devOvPage : (hi - 1) / Finder.devOvPage + 1] do
          if let some ivs := batchW.get? (alloc, p) then
            if ivs.any fun (a, b) => a < hi && lo < b then return true
        return false
    if o.devOv.reads.any fun (a, off, n) => overlaps a off (off + n) then return false
    if o.devOv.writes.any fun (a, off, n) => overlaps a off (off + n) then return false
    if o.shDiffs.any fun (a, shOv, _) => shOv.ranges.any fun (lo, hi) => overlaps a lo hi then
      return false
  for (k, localRecs) in o.rdDev.toList do
    if let some prevRecs := g.r.rd.dev.get? k then
      if prevRecs.any (·.write) || localRecs.any (·.write) then return false
  return true

/-- Commit `o` into `(g, batchW)` in place. -/
def commitPar (g : FGrid) (batchW : BatchWrites) (o : ParOut) : FGrid × BatchWrites := Id.run do
  let mut bw := batchW
  for (a, off, n) in o.devOv.writes do
    bw := addBatchRange bw a off (off + n)
  for (a, shOv, _) in o.shDiffs do
    for (lo, hi) in shOv.ranges do
      bw := addBatchRange bw a lo hi
  let ⟨m0, r0, total, notes, inactive, perTg, parked, lins, stopped, cut⟩ := g
  let allocs := Id.run do
    let mut allocs := m0.allocs
    for (alloc, off, n) in o.devOv.writes do
      if n == 0 || alloc < firstId then continue
      let k := alloc - firstId
      if k ≥ allocs.size then continue
      let a := allocs[k]!
      allocs := allocs.set! k default
      let ⟨kind, sp, data, state, live, name, _⟩ := a
      let mut data := data
      let mut state := state
      let hi := min (off + n) data.size
      if off < hi then
        for p in [off / Finder.devOvPage : (hi - 1) / Finder.devOvPage + 1] do
          if let some (dp, spg) := o.devOv.pages.get? (alloc, p) then
            let pLo := p * Finder.devOvPage
            let segLo := max off pLo
            let segHi := min hi (pLo + dp.size)
            if segLo < segHi then
              let len := segHi - segLo
              data := dp.copySlice (segLo - pLo) data segLo len
              state := spg.copySlice (segLo - pLo) state segLo len
      let a' : Alloc := if h : state.size = data.size then
          ⟨kind, sp, data, state, live, name, h⟩
        else ⟨kind, sp, data, ⟨Array.replicate data.size stInit⟩, live, name, Array.size_replicate⟩
      allocs := allocs.set! k a'
    return allocs
  let msMap := r0.ms.m
  let r0 := { r0 with ms := {} }
  let ms : Monitor.MemShs := ⟨Id.run do
    let mut ms := msMap
    for (id, shOv, tgBads) in o.shDiffs do
      let aid : Monitor.AId := ⟨id⟩
      let some (dst, sp) := ms.get? aid | continue
      ms := ms.erase aid
      let ⟨sz, st, bads, pg, ov⟩ := dst
      let mut st := st
      let mut bads := bads
      for (lo, hi) in shOv.ranges do
        let hi := min hi st.size
        if lo < hi then
          for p in [lo / Shadow.ovPage : (hi - 1) / Shadow.ovPage + 1] do
            if let some pgData := shOv.pages.get? p then
              let pLo := p * Shadow.ovPage
              let segLo := max lo pLo
              let segHi := min hi (pLo + pgData.size)
              if segLo < segHi then
                st := pgData.copySlice (segLo - pLo) st segLo (segHi - segLo)
          if !tgBads.isEmpty || !bads.isEmpty then
            for idx in [lo : hi] do
              match tgBads.get? idx with
              | some b => bads := bads.insert idx b
              | none => bads := bads.erase idx
      ms := ms.insert aid (⟨sz, st, bads, pg, ov⟩, sp)
    return ms⟩
  let rd0 := r0.rd
  let r0 := { r0 with rd := {} }
  let dev0 := rd0.dev
  let rd0 := { rd0 with dev := {} }
  let dev := Id.run do
    let mut dev := dev0
    for (k, localRecs) in o.rdDev.toList do
      match dev.get? k with
      | none => dev := dev.insert k localRecs
      | some prevRecs =>
        dev := dev.erase k
        let merged := localRecs.foldl (init := prevRecs) fun m rec =>
          if m.size < r0.rc.maxRecs then m.push rec else m
        dev := dev.insert k merged
    return dev
  let ovfBase := r0.ovf.size
  let ovf := if o.ovf.isEmpty then r0.ovf else r0.ovf ++ o.ovf
  let (found0, order0) := (r0.found, r0.order)
  let r0 := { r0 with found := {}, order := #[] }
  let (found, order) := Id.run do
    let mut found := found0
    let mut order := order0
    for k in o.order do
      let some f := o.found.get? k | continue
      let f := match f.ovf with
        | some i => { f with ovf := some (i + ovfBase) }
        | none => f
      match found.get? k with
      | some prev =>
        let g' := if !prev.definite && f.definite then f else prev
        found := found.insert k { g' with count := prev.count + f.count }
      | none =>
        found := found.insert k f
        order := order.push k
    return (found, order)
  let hz0 := r0.hz
  let r0 := { r0 with hz := {} }
  let masks0 := hz0.masks
  let hz0 := { hz0 with masks := {} }
  let masks := Id.run do
    let mut masks := masks0
    for (alloc, kind, off, n, bit) in o.hzLog do
      let some size := hz0.track.get? alloc | continue
      let key := (alloc, kind)
      let m := (masks.get? key).getD (Shadow.fillBytes 0 size)
      masks := masks.erase key
      masks := masks.insert key (Shadow.setBytes m off (off + n) 0xFF bit)
    return masks
  let hz := { hz0 with masks, uses := if o.hzUses.isEmpty then hz0.uses else hz0.uses ++ o.hzUses }
  let pf0 := r0.pf
  let r0 := { r0 with pf := none }
  let pf := match pf0, o.pf with
    | some p, some op =>
      let lines := op.lines.fold (fun m ck c =>
        match m.get? ck with
        | some cur =>
          let merged := (Array.range 8).map fun i =>
            if i == 5 then max cur[i]! c[i]! else cur[i]! + c[i]!
          m.insert ck merged
        | none => m.insert ck c) p.lines
      some { p with lines, dropped := p.dropped + op.dropped }
    | p, _ => p
  let r := { r0 with ms, rd := { rd0 with dev }, found, order, ovf, hz, pf,
                     rt := r0.rt || o.rt, mw := r0.mw + o.mw,
                     frees := r0.frees + o.frees, tgs := r0.tgs + 1 }
  let g' : FGrid := ⟨{ allocs }, r, total + o.steps, notes ||| o.notes, inactive || o.inactive,
                     perTg.push o.steps, parked, lins.push (some o.lin), stopped, cut⟩
  return (g', bw)

/-- Build one threadgroup's threads on a worker's own `prog` (avoids MT RC on `Thread`/`regs`). -/
def makeTgInit (prog : Prog) (args : Array Arg) (gs : GroupSpec) (tg : Dim3) :
    Option (Nat × Array Th) := do
  let tsz : Dim3 := if gs.threads then
      ⟨min gs.T.x (gs.G.x - tg.x * gs.T.x), min gs.T.y (gs.G.y - tg.y * gs.T.y),
       min gs.T.z (gs.G.z - tg.z * gs.T.z)⟩
    else gs.T
  let n := tsz.x * tsz.y * tsz.z
  if n == 0 then none
  let lin := tg.x + gs.tpg.x * (tg.y + gs.tpg.y * tg.z)
  let mut init : Array Th := Array.mkEmpty n
  for t in [0:n] do
    let lid : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
    let ctx : ThreadCtx :=
      { tg, lid, tsz, dispatchTsz := gs.T, tgs := gs.tpg, grid := gs.G, tidx := t }
    let mut vs : Array Val := Array.mkEmpty args.size
    for a in args do
      match a with
      | .val v | .approxVal v => vs := vs.push v
      | .builtin nm ty =>
        let r := match Render.builtinVal (fun _ => throw (.unsupported s!"builtin {nm}")) ctx nm ty with
          | some r => r
          | none => ctx.builtin nm ty
        match r with
        | .ok v => vs := vs.push v
        | .error _ => none
    match Eval.start prog ctx gs.kfi vs with
    | .ok th => init := init.push (thread th t)
    | .error _ => none
  return (lin, init)

/-- Build a thread-local `Finder.Cfg` inside a worker task so `prog`, `mp`, `ops`, `rules`, `cd`,
`env` stay single-threaded (non-atomic RC) with zero cross-core cache-line contention. -/
def buildWorkerCfg (mod : Module) (kernel : String) (ftz : Bool) (nax : Bool)
    (naxCoopVerified : Bool) (naxConvVerified : Bool)
    (rcp? : Option ByteArray)
    (math? : Option MathTab.Tab) (globals : Std.HashMap String Val)
    (genericSet : Std.HashSet Nat) (allocSizes : Array Nat) (cap : Nat)
    (info : Std.HashMap Nat Finder.AInfo) (extents : Std.HashMap Nat (Nat × Nat))
    (stores : Std.HashMap Nat (String × Option Nat)) (annotated : Std.HashSet Nat)
    (pl : Std.HashSet Nat) (st : Stored) (written : Option (Array Finder.WRoot))
    (volatile : Std.HashSet Nat) (unbound : Std.HashMap Nat Nat)
    (fcDefined : Std.HashMap Nat Bool) (rtHandles : Std.HashSet Nat) : Finder.Cfg :=
  let L := Layout.ofModule mod
  let ops := makeOps mod L ftz rcp? math?
  let gv (n : String) : Option Val :=
    globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none)
  let prog0 := flatGeps L (Eval.prepare ops mod gv)
  let (prog0, rules) := ApproxRules.withRules prog0 (ftz && rcp?.isSome)
  let prog0 := match math? with
    | some t => MathTab.markProg ftz prog0 t.hasExp2 t.tableFtz
    | none => prog0
  let generic (a : Nat) : Bool := genericSet.contains a
  let infoL : Std.HashMap Nat Finder.AInfo :=
    info.fold (fun m k v => m.insert k { size := v.size, space := v.space, abase := v.abase }) {}
  let q := { prog0 with sharedAlloc := fun a => generic a || infoL.contains a, yieldShared := true }
  let size (a : Nat) : Option Nat :=
    if a < firstId then none else allocSizes[a - firstId]?
  let cd := { Concrete.codec L ftz with allocSize := size, generic, allocSpace := fun a => (infoL.get? a).map (·.space) }
  let extL : Std.HashMap Nat (Nat × Nat) := extents.fold (fun m k v => m.insert k v) {}
  let stL : Std.HashMap Nat (String × Option Nat) := stores.fold (fun m k v => m.insert k v) {}
  let annL : Std.HashSet Nat := annotated.fold (fun s k => s.insert k) {}
  let plL : Std.HashSet Nat := pl.fold (fun s k => s.insert k) {}
  let volL : Std.HashSet Nat := volatile.fold (fun s k => s.insert k) {}
  let unbL : Std.HashMap Nat Nat := unbound.fold (fun m k v => m.insert k v) {}
  let fcL : Std.HashMap Nat Bool := fcDefined.fold (fun m k v => m.insert k v) {}
  let rtL : Std.HashSet Nat := rtHandles.fold (fun s k => s.insert k) {}
  let rawExact (p : Int) : Bool := st.nonres.any (fun (lo, hi) => lo ≤ p && p < hi) || (st.at? p).isSome
  let env : Monitor.Env Concrete.Priv :=
    { layout := L, global? := gv, extent? := (extL.get? ·), store? := (stL.get? ·),
      abase? := fun id => (infoL.get? id).map (·.abase),
      approxAt := ApproxRules.approxAt ftz rules, nonres := rawExact,
      alloc? := fun pm id => match infoL.get? id with
        | some i => some (i.size, i.space)
        | none => match pm.loc ⟨id, 0⟩ with
          | .ok p => (pm.mem.get? p.alloc).bind fun a => if a.live then some (a.size, a.as) else none
          | .error _ => none }
  let mp := Monitor.MProg.build mod
  { ops, prog := q, mp, env, cd, cap,
    shared := infoL, zero := fun ty => Eval.build mod zeroLeaf 32 ty,
    annotated := annL, ctlSync := RaceDet.ctlSync mod mp, ptrLines := plL,
    gpu := st.at?, view := (st.views.get? ·), written, volatile := volL,
    tex := #[], dx := none, unbound := unbL, fcDefined := fcL, rtHandles := rtL, nax,
    naxCoopVerified, naxConvVerified, kfn := (q.find? kernel).getD 0 }

/-- Run a contiguous chunk of threadgroups on a worker's thread-local `cfg`. -/
def runParChunk (cfg : Finder.Cfg) (s : Setup) (args : Array Arg) (gs : GroupSpec)
    (mBase : Mem) (msBase : Monitor.MemShs) (devIds : Array Nat) (baseRun : Finder.Run)
    (tgAllocsInfo : Array (Nat × Nat)) (slice : Array Dim3) (ser0 : Nat) : Array (Option ParOut) := Id.run do
  let q := cfg.prog
  -- rebuild small maps locally so `ms`, `nan`, `tgIds`, `rc`, `hz`, `pf` stay single-threaded
  let msLocal : Monitor.MemShs := msBase.fold (fun m id v => m.insert id v) {}
  let nanLocal : Std.HashSet Nat := baseRun.nan.fold (fun h k => h.insert k) {}
  let tgIdsLocal : Std.HashSet Nat := baseRun.tgIds.fold (fun h k => h.insert k) {}
  let vhLocal : Std.HashSet Nat := baseRun.viewHolders.fold (fun h k => h.insert k) {}
  let rcLocal : RaceDet.Cfg :=
    { maxRecs := baseRun.rc.maxRecs,
      flags := baseRun.rc.flags.fold (fun m k v => m.insert k v) {},
      unsure := baseRun.rc.unsure.fold (fun h k => h.insert k) {},
      usesAtomics := baseRun.rc.usesAtomics,
      trkR := baseRun.rc.trkR.fold (fun h k => h.insert k) {},
      trkW := baseRun.rc.trkW.fold (fun h k => h.insert k) {},
      strict := baseRun.rc.strict }
  let hzLocal : Finder.Hz :=
    { track := baseRun.hz.track.fold (fun m k v => m.insert k v) {},
      seeded := baseRun.hz.seeded.fold (fun h k => h.insert k) {} }
  let pfLocal : Option PerfFacts.St := baseRun.pf.map fun p =>
    { abase := p.abase.fold (fun m k v => m.insert k v) {} }
  let baseRun : Finder.Run :=
    { ms := {}, races := baseRun.races, exitBeforeBarrier := baseRun.exitBeforeBarrier,
      reportSuspect := baseRun.reportSuspect, rc := rcLocal, tgIds := tgIdsLocal,
      viewHolders := vhLocal, nan := nanLocal, hz := hzLocal, pf := pfLocal }
  let gsLocal : GroupSpec :=
    { T := ⟨gs.T.x, gs.T.y, gs.T.z⟩, G := ⟨gs.G.x, gs.G.y, gs.G.z⟩,
      tpg := ⟨gs.tpg.x, gs.tpg.y, gs.tpg.z⟩, threads := gs.threads, kfi := gs.kfi }
  let freshSh (ms : Monitor.MemShs) : Monitor.MemShs := tgAllocsInfo.foldl (fun ms (id, sz) =>
    ms.insert id (Shadow.MemSh.new sz false false, 3)) ms
  let start (ths : Array Th) (lin : Nat) (m : Mem) : Finder.GSt :=
    let init (j : Nat) : Finder.FT :=
      let th := ths[j]!
      let sh0 := Monitor.TSh.start ((q.fns.getD th.t.fn default).nregs)
      let regs := if th.t.fn == gsLocal.kfi then
          args.zipIdx.foldl (fun rs (a, i) => match a with
            | .approxVal _ => rs.setIfInBounds (i + 1) (.one Render.approxSh)
            | _ => rs) sh0.regs
        else sh0.regs
      { g := th, sh := { sh0 with regs } }
    Group.start Finder.lazyNext init ths.size lin m
  let mut out := Array.mkEmpty slice.size
  for i in [0 : slice.size] do
    let tg := slice[i]!
    match makeTgInit q args gsLocal tg with
    | some (lin, init) =>
      -- copy the tiny outer map per TG so each TG mutates its own ST `MemShs`
      let msTg := msLocal.fold (fun m id (cell, sp) => m.insert id ({ cell with ov := some {} }, sp)) {}
      out := out.push (runParTg cfg s mBase msTg devIds baseRun freshSh start tg lin init (ser0 + i))
    | none => out := out.push none
  return out

/-- The finder (`Sem.Finder`): memory, steps and findings; `.error` when it cannot decide the
launch as the interpreter does (the caller falls back). With `dx`, stage D's reference run
(`dxViews` in `dir`); with `stopAfterMs`, no threadgroup starts after that many milliseconds. -/
def finder (c : Case) (dir : System.FilePath := ".") (dx : Option DiffExec.Opts := none)
    (stopAfterMs : Option Nat := none) (mem0 : Option Mem := none)
    (forceSeq : Bool := false) (onlyTgs : Option (Array Json) := none) :
    E (Except String (Json × Bool × Array Json)) := do
  let t0 ← IO.monoMsNow
  let ⟨case, _, mod, kernel, L, ops, s, args, gv, prog, _, ftz, nax, naxCoopVerified, naxConvVerified, _, cap, cd, _, prep, rcp?, math?⟩ := c
  let m0 := mem0.getD s.mem
  let noMem := optBool case "no_memory" false
  let tgThreads := if forceSeq then 1 else (case.getObjValAs? Nat "tg_threads").toOption.getD 1
  let opts ← fld case "options"
  -- an access-set run of the inter-dispatch checker (`hzOut`): the case allocations it tracks,
  -- its time limit (a stage B run's: `time_limit_ms` of the case)
  let hzCase := (case.getObjVal? "access").toOption
  let hzTrack ← match hzCase.bind (·.getObjValAs? (Array Nat) "track" |>.toOption) with
    | some t => pure t
    | none => if hzCase.isNone then pure #[] else trackedAllocs case
  let deadline ← if onlyTgs.isSome then pure none else
    match (hzCase.getD case).getObjValAs? Nat "time_limit_ms" |>.toOption with
    | some ms => pure (some ((← IO.monoMsNow) + ms))
    | none => pure none
  let mut timedOut := false
  let some pl := prep.ptrLines
    | return .error "ptrtoint constant expression"
  if c.needRcp then return .error "a fast fp32 division without the reciprocal table (--rcp)"
  let q := { prog with yieldShared := true }
  -- shared allocations: size, space, view offset, name, and their byte shadows
  let allocs ← arr case "allocs"
  let mut info : Std.HashMap Nat Finder.AInfo := {}
  -- the interpreter's null allocation (`Machine.null`), named by a `null-access` finding
  let mut names : Std.HashMap Nat String := ({} : Std.HashMap Nat String).insert 0 "null pointer"
  let mut ms0 : Monitor.MemShs := {}
  for h : i in [0:m0.allocs.size] do
    let a := m0.allocs[i]
    let id := firstId + i
    names := names.insert id ((s.pyNames.get? id).getD a.name)
    match s.sparse.get? id with
    | some sp =>
      info := info.insert id { size := sp.size, space := a.as }
      ms0 := ms0.insert id (Sparse.shadow sp s.limit, a.as)
    | none =>
      info := info.insert id { size := a.data.size, space := a.as }
      ms0 := ms0.insert id (Shadow.MemSh.new a.data.size true false, a.as)
  -- the undef and poison leaves of a global's initialiser are uninitialised bytes
  -- (`Machine._init_from_const`)
  for g in mod.globals do
    if g.as == 3 || g.externallyInitialized || mod.functionConstants.any (·.global == some g.name) then
      continue
    let some init := g.init | continue
    if !hasUndef init then continue
    let some (.ptr _ p) := s.globals.get? g.name | continue
    let (some lt, some (sh, sp)) := (Monitor.ltree L 64 g.ty 0, ms0.get? p.alloc)
      | return .error s!"the initialiser of @{g.name}"
    let v ← ok (Eval.constVal ops mod gv 64 init)
    let sh := (Monitor.leafShs (Monitor.constSh v) lt).foldl (init := sh) fun sh (x, o, n) =>
      if x.bad.isSome then sh.setBits o n Shadow.fInit false else sh
    ms0 := ms0.insert p.alloc (sh, sp)
  -- bytes the interpreter generates: unknown, as generated inputs
  for id in s.genGlobals do
    ms0 := ms0.insert id (Shadow.MemSh.new ((info.get? id).map (·.size) |>.getD 0) true true,
      (info.get? id).map (·.space) |>.getD 1)
  let mut seeded : Std.HashSet Nat := {}
  let range (r : Json) : E (Nat × Nat) := do
    pure ((← liftExcept ((r.getArrVal? 0) >>= (·.getNat?))), (← liftExcept ((r.getArrVal? 1) >>= (·.getNat?))))
  for k in s.created do
    let some a := allocs.find? fun a => (a.getObjValAs? Nat "id").toOption == some k | continue
    let id := s.caseIds.getD k 0
    let abase := (a.getObjValAs? Nat "abase").toOption.getD 0
    info := info.modify id fun i => { i with abase }
    if s.sparse.contains id then continue     -- its shadow's pages say it (`Sparse.shadow`)
    let mut sh := Shadow.MemSh.new ((info.get? id).map (·.size) |>.getD 0) true false
    for r in ← arr a "generated" do
      let (lo, hi) ← range r
      sh := sh.setBits lo (hi - lo) Shadow.fGen true
    for r in ← arr a "stale" do
      let (lo, hi) ← range r
      sh := sh.setBits lo (hi - lo) Shadow.fStale true
    -- bytes an access-set run seeds uninitialised (`unwritten.py`): their uses are `Hz.uses`
    for r in (a.getObjValAs? (Array Json) "uninit").toOption.getD #[] do
      let (lo, hi) ← range r
      sh := sh.setRange lo hi 0 0
      seeded := seeded.insert id
    ms0 := ms0.insert id (sh, (info.get? id).map (·.space) |>.getD 1)
  let freshSh (ms : Monitor.MemShs) : Monitor.MemShs := s.tgAllocs.foldl (fun ms id =>
    ms.insert id (Shadow.MemSh.new ((info.get? id).map (·.size) |>.getD 0) false false, 3)) ms
  let info' := info
  -- tensor extents of whole MTLBuffers (`machine._storage_extent`): their union, and whether the
  -- program declared one (`oob-annotated`)
  let mut extents : Std.HashMap Nat (Nat × Nat) := {}
  let mut annotated : Std.HashSet Nat := {}
  for b in ← arr case "bindings" do
    let some k := (b.getObjValAs? Nat "alloc").toOption | continue
    if !((b.getObjValAs? Bool "whole").toOption.getD false) then continue
    let some e := (b.getObjValAs? (Array Int) "extent").toOption | continue
    let (some lo, some hi) := (e[0]?, e[1]?) | continue
    if lo < 0 || hi < lo then continue
    let (lo, hi) := (lo.toNat, hi.toNat)
    let id := s.caseIds.getD k 0
    extents := extents.insert id (match extents.get? id with
      | some (a, b) => (min a lo, max b hi)
      | none => (lo, hi))
    if (b.getObjValAs? String "extent_src").toOption == some "annotation" then
      annotated := annotated.insert id
  -- views of one MTLBuffer and their holder: the interpreter's extent is the store's, over all
  -- its bindings (`_storage_extent`, `_apply_extent` on each whole allocation)
  let mut members : Std.HashMap Nat (Array Nat) := {}
  for a in allocs do
    let (some k, some v) := ((a.getObjValAs? Nat "id").toOption, (a.getObjValAs? (Array Nat) "view").toOption)
      | continue
    let some h := v[0]? | continue
    let (vid, hid) := (s.caseIds.getD k 0, s.caseIds.getD h 0)
    members := members.insert hid (((members.get? hid).getD #[hid]).push vid)
  for (_, ids) in members.toList do
    let es := ids.filterMap extents.get?
    if let some e0 := es[0]? then
      let e := es.foldl (fun (a, b) (c, d) => (min a c, max b d)) e0
      for id in ids do extents := extents.insert id e
    if ids.any annotated.contains then
      for id in ids do annotated := annotated.insert id
  let extents' := extents
  -- the interpreter's kind and MTLBuffer of each shared allocation (`compile._addr_exact`): a
  -- case allocation without `store` is alone in its MTLBuffer
  let mut stores : Std.HashMap Nat (String × Option Nat) := {}
  let mut storeIds : Std.HashMap String Nat := {}
  for h : i in [0:m0.allocs.size] do
    let id := firstId + i
    let own := some (2 ^ 32 + id)
    match m0.allocs[i].kind with
    | .global => stores := stores.insert id ("global", own)
    | .threadgroup => stores := stores.insert id ("tg", own)
    | .buffer _ => if !s.caseIds.values.contains id then stores := stores.insert id ("buffer", own)
    | _ => pure ()
  for k in s.created do
    let some a := allocs.find? fun a => (a.getObjValAs? Nat "id").toOption == some k | continue
    let id := s.caseIds.getD k 0
    let kind := (a.getObjValAs? String "kind").toOption.getD ""
    match (a.getObjValAs? String "store").toOption with
    | some st =>
      let n := (storeIds.get? st).getD storeIds.size
      storeIds := storeIds.insert st n
      stores := stores.insert id (kind, some n)
    | none => stores := stores.insert id (kind, some (2 ^ 32 + id))
  let stores' := stores
  let env : Monitor.Env Concrete.Priv :=
    { layout := L, global? := gv, extent? := (extents'.get? ·), store? := (stores'.get? ·),
      abase? := fun id => (info'.get? id).map (·.abase),
      approxAt := ApproxRules.approxAt c.ftz c.rules,
      alloc? := fun pm id => match info'.get? id with
        | some i => some (i.size, i.space)
        | none => match pm.loc ⟨id, 0⟩ with
          | .ok p => (pm.mem.get? p.alloc).bind fun a => if a.live then some (a.size, a.as) else none
          | .error _ => none }
  let st ← stored case s
  -- `Monitor.inside` keeps an `inbounds` step from a raw address exact in a buffer not made
  -- resident or one the recording maps (`Machine.gep_oob`; `Finder.rawAcc` follows the latter
  -- first, so the kind it names is unchanged)
  let rawExact (p : Int) : Bool := st.nonres.any (fun (lo, hi) => lo ≤ p && p < hi) || (st.at? p).isSome
  let env := { env with nonres := rawExact }
  let cfg : Finder.Cfg := { ops, prog := q, mp := prep.mp, env, cd, cap,
                            shared := info, zero := fun ty => Eval.build mod zeroLeaf 32 ty,
                            annotated, ctlSync := prep.ctlSync, ptrLines := pl,
                            gpu := st.at?,
                            view := (st.views.get? ·),
                            written := prep.written,
                            volatile := prep.volatile,
                            tex := s.tex, dx, unbound := s.unbound, fcDefined := s.fcDefined,
                            rtHandles := s.rtHandles, nax, naxCoopVerified, naxConvVerified,
                            kfn := (q.find? kernel).getD 0 }
  -- the accesses the interpreter records for race detection (`Alloc.trk_r`, `trk_w`): writes of
  -- device buffers, reads of those bound writable, threadgroup memory
  let mut trkR : Std.HashSet Nat := Std.HashSet.ofList s.tgAllocs.toList
  let mut trkW := trkR
  for k in s.created do
    let some a := allocs.find? fun a => (a.getObjValAs? Nat "id").toOption == some k | continue
    -- a holder made for views (`Rec.Views.tracks`): its device views' records
    if let .ok (.arr #[.bool w, .bool rd]) := a.getObjVal? "holder" then
      let id := s.caseIds.getD k 0
      if w then trkW := trkW.insert id
      if rd then trkR := trkR.insert id
      continue
    if (a.getObjValAs? String "kind").toOption != some "buffer" || (a.getObjValAs? Nat "space").toOption != some 1 then
      continue
    let id := s.caseIds.getD k 0
    trkW := trkW.insert id
    let writable := (← arr case "bindings").any fun b =>
      (b.getObjValAs? Nat "alloc").toOption == some k && (b.getObjValAs? String "kind").toOption == some "buffer" &&
        (b.getObjValAs? Bool "writable").toOption.getD false
    -- a buffer only stored pointers reach: both (`_setup_pointer_targets`)
    if writable || (a.getObjValAs? Bool "resource").toOption.getD false then trkR := trkR.insert id
  -- an access-set run tracks every access of its allocations, for race detection too
  -- (`AccessMachine.hz_arm`)
  let mut track : Std.HashMap Nat Nat := {}
  for k in hzTrack do
    let some id := s.caseIds.get? k | return .error s!"case allocation {k} is not set up"
    if s.sparse.contains id then return .error "a sparse buffer in an access-set run"
    track := track.insert id ((info.get? id).map (·.size) |>.getD 0)
    trkR := trkR.insert id
    trkW := trkW.insert id
  let rc : RaceDet.Cfg := { maxRecs := (opts.getObjValAs? Nat "max_records_per_word").toOption.getD 256,
                            flags := prep.flags, unsure := prep.unsure,
                            usesAtomics := prep.usesAtomics, trkR, trkW,
                            strict := optBool opts "strict_memflags" false }
  let mut r : Finder.Run := { ms := ms0, races := optBool opts "races" true,
                              exitBeforeBarrier := optBool opts "exit_before_barrier" true,
                              reportSuspect := optBool opts "report_suspect" true,
                              wanted := ((case.getObjValAs? (Array (String × Nat)) "wanted").toOption.getD #[]),
                              rc, tgIds := Std.HashSet.ofList s.tgAllocs.toList,
                              viewHolders := st.holders,
                              sparse := s.sparse.fold (fun m id sp =>
                                m.insert id (Sparse.data sp s.limit, Sparse.states sp s.limit)) {},
                              hz := { track, seeded }, tr := ← traceOf c,
                              pf := if hzCase.any (optBool · "simd" false) then
                                some { abase := info.fold (fun m id i => m.insert id i.abase) {} } else none }
  -- more pages of the sparse buffers filled than the interpreter fills before it stops the
  -- launch (`Machine._fill_page`): the pages of their shadows count (every access fills those
  -- too); `over`, an operation that would have filled more of one, which then did nothing
  let tooLarge (r : Finder.Run) : Bool :=
    let pgs := s.sparse.fold (fun acc id _ => match r.ms.get? id with
      | some (c, _) => acc ++ c.pg.toArray
      | none => acc) #[]
    pgs.any (·.over) || pgs.foldl (· + ·.touched) 0 > s.limit
  let start (ths : Array Th) (lin : Nat) (m : Mem) : Finder.GSt :=
    let init (j : Nat) : Finder.FT :=
      let th := ths[j]!
      let sh0 := Monitor.TSh.start ((q.fns.getD th.t.fn default).nregs)
      let regs := if th.t.fn == cfg.kfn then
          args.zipIdx.foldl (fun rs (a, i) => match a with
            | .approxVal _ => rs.setIfInBounds (i + 1) (.one Render.approxSh)
            | _ => rs) sh0.regs
        else sh0.regs
      { g := th, sh := { sh0 with regs } }
    Group.start Finder.lazyNext init ths.size lin m
  let mut g : FGrid := { m := m0, r }
  for th in ← inits c do
    -- an output entry for the initialiser's steps, dropped: they count in `total` only
    g := { g with r := { g.r with epoch := 0, init := true }.startTg 1, perTg := #[0] }
    match FGrid.run { cfg with inInit := true } s.tgAllocs g 0 0 (start #[th] 0 g.m) with
    | .error why => return .error why
    | .ok g' =>
      if !g'.parked.isEmpty then return .error "a static initialiser spin-waits"
      if g'.stopped then return .error "a static initialiser past its step budget"
      if !g'.r.order.isEmpty then return .error "a finding in a static initialiser"
      g := { g' with r := { g'.r with init := false }, perTg := #[], lins := g.lins.push none }
  let maxTotal := (case.getObjValAs? Nat "max_total_steps").toOption
  let mut ran : Array Json := #[]
  let mut usedPar := false
  let tgsArr ← match onlyTgs with
    | some ts => pure ts
    | none => arr case "threadgroups"
  let gs ← groupSpec c
  let rasterRest := onlyTgs.isNone && optBool case "raster_rest" false
  let headTgs ← tgsArr.mapM dim3Of
  let headSet : Std.HashSet (Nat × Nat × Nat) := Id.run do
    let mut hs : Std.HashSet (Nat × Nat × Nat) := {}
    if rasterRest then
      for tg in headTgs do hs := hs.insert (tg.x, tg.y, tg.z)
    return hs
  let totalTgs := gs.tpg.x * gs.tpg.y * gs.tpg.z
  let totalLen := if rasterRest then headTgs.size + totalTgs else headTgs.size
  let xy := gs.tpg.x * gs.tpg.y
  let tgAt (idx : Nat) : Option Dim3 :=
    if idx < headTgs.size then some headTgs[idx]!
    else
      let r := idx - headTgs.size
      let x := r % gs.tpg.x
      let y := (r / gs.tpg.x) % gs.tpg.y
      let z := r / xy
      if headSet.contains (x, y, z) then none else some ⟨x, y, z⟩
  let runSeqTg (g : FGrid) (lin : Nat) (init : Array Th) : E (Except String FGrid) := do
    let idx := g.perTg.size
    let (m0, r0) := (g.m, g.r)
    let g := { g with m := {}, r := { ms := {} } }
    let st := start init lin (← ok (freshTg s m0))
    let ms := r0.ms
    let r0 := { r0 with ms := {} }
    let r0 := { r0 with ms := freshSh ms, epoch := 0 }.startTg init.size
    let g1 := { g with r := r0, perTg := g.perTg.push 0, lins := g.lins.push (some lin) }
    pure (FGrid.run cfg s.tgAllocs g1 idx lin st >>= fun g =>
      if g.parked.isEmpty || g.r.done || g.stopped then pure g else FGrid.resume cfg s.tgAllocs g)
  let parBase := tgThreads > 1 && !rc.usesAtomics && s.sparse.isEmpty && s.tex.isEmpty && dx.isNone
  let extraStart : Option Nat := if onlyTgs.isSome then none else (case.getObjValAs? Nat "extra_start").toOption
  let extraTimeMs : Option Nat := if onlyTgs.isSome then none else (case.getObjValAs? Nat "extra_time_ms").toOption
  let extraFactorMilli : Nat := (case.getObjValAs? Nat "extra_factor_milli").toOption.getD 500
  let maxPerWorker := if deadline.isSome || stopAfterMs.isSome || extraTimeMs.isSome then 8 else 64
  let mut perWorker := 4
  let mut seqCooldown := 0
  let mut extraDeadline : Option Nat := none
  let genericSet : Std.HashSet Nat := Id.run do
    let mut gs0 : Std.HashSet Nat := {}
    for h : i in [0:m0.allocs.size] do
      if m0.allocs[i].as == 0 then gs0 := gs0.insert (firstId + i)
    return gs0
  let allocSizes : Array Nat := m0.allocs.map (·.data.size)
  let tgAllocsInfo : Array (Nat × Nat) :=
    s.tgAllocs.map fun id => (id, ((info.get? id).map (·.size)).getD 0)
  let tgNonEmpty (tg : Dim3) : Bool :=
    let tsz : Dim3 := if gs.threads then
        ⟨min gs.T.x (gs.G.x - tg.x * gs.T.x), min gs.T.y (gs.G.y - tg.y * gs.T.y),
         min gs.T.z (gs.G.z - tg.z * gs.T.z)⟩
      else gs.T
    tsz.x * tsz.y * tsz.z > 0
  let mut pos := 0
  let mut stopLoop := false
  let mut workerCfgs : Array Finder.Cfg := #[]
  while pos < totalLen && !stopLoop do
    -- an access-set run stops at its time limit (`Machine.run`), between threadgroups
    if let some dl := deadline then
      if (← IO.monoMsNow) ≥ dl then
        timedOut := true
        break
    if let (some es, some ems) := (extraStart, extraTimeMs) then
      if pos ≥ es then
        if extraDeadline.isNone then
          let now ← IO.monoMsNow
          let spent := now - t0
          let budget := min ems (max 10 (spent * extraFactorMilli / 1000))
          extraDeadline := some (now + budget)
        if let some edl := extraDeadline then
          if (← IO.monoMsNow) ≥ edl then
            break
    let scanEnd := match extraStart with
      | some es => if pos < es then min totalLen es else totalLen
      | none => totalLen
    let canPar := parBase && seqCooldown == 0 && g.parked.isEmpty && g.r.tr.isNone &&
      g.r.mwLvl == 0 && g.r.wanted.isEmpty && !g.r.done && !g.stopped && scanEnd - pos ≥ 2
    if canPar then
      let waveCap := tgThreads * perWorker
      let mut items : Array (Nat × Dim3) := Array.mkEmpty (min waveCap (scanEnd - pos))
      let mut scan := pos
      while scan < scanEnd && items.size < waveCap do
        let cur := scan
        scan := scan + 1
        if let some tg := tgAt cur then
          if tgNonEmpty tg then items := items.push (cur, tg)
      if items.size ≥ 2 then
        let baseNanSize := g.r.nan.size
        let (outs, workerCfgs') : Array (Option ParOut) × Array Finder.Cfg ← do
          let (msBase, devIds) := wrapMsOv g.r.ms g.r.tgIds
          let mBase := g.m
          let tgs0 := g.r.tgs
          let rSnap : Finder.Run :=
            { g.r with ms := {}, rd := {}, found := {}, order := #[],
                       hz := { track := g.r.hz.track, seeded := g.r.hz.seeded },
                       pf := g.r.pf.map fun p => { abase := p.abase } }
          let nw := min tgThreads items.size
          let baseChunk := items.size / nw
          let rem := items.size % nw
          let sliceOf (w : Nat) : Nat × Nat :=
            let lo := w * baseChunk + min w rem
            let len := baseChunk + (if w < rem then 1 else 0)
            (lo, lo + len)
          let mut tasks : Array (Task (Finder.Cfg × Array (Option ParOut))) := Array.mkEmpty (nw - 1)
          for w in [1 : nw] do
            let (lo, hi) := sliceOf w
            let slice := (items.extract lo hi).map (·.2)
            let ser0 := tgs0 + lo
            let cachedCfg? := workerCfgs[w - 1]?
            tasks := tasks.push (Task.spawn fun _ =>
              let wCfg := match cachedCfg? with
                | some c => c
                | none => buildWorkerCfg mod kernel ftz nax naxCoopVerified naxConvVerified rcp? math? s.globals genericSet
                    allocSizes cap info' extents' stores' annotated pl st prep.written
                    prep.volatile s.unbound s.fcDefined s.rtHandles
              (wCfg, runParChunk wCfg s args gs mBase msBase devIds rSnap tgAllocsInfo slice ser0))
          let (lo0, hi0) := sliceOf 0
          let slice0 := (items.extract lo0 hi0).map (·.2)
          let out0 := runParChunk cfg s args gs mBase msBase devIds rSnap tgAllocsInfo slice0 tgs0
          let mut outs := out0
          let mut cfgs := workerCfgs
          for h : i in [0 : tasks.size] do
            let (wCfg, wOut) := tasks[i].get
            if i ≥ cfgs.size then
              cfgs := cfgs.push wCfg
            outs := outs ++ wOut
          pure (outs, cfgs)
        workerCfgs := workerCfgs'
        let mut batchW : BatchWrites := {}
        let mut fellBack := false
        for i in [0 : items.size] do
          if i > 0 then
            if let some dl := deadline then
              if (← IO.monoMsNow) ≥ dl then
                timedOut := true
                stopLoop := true
                break
            if let some edl := extraDeadline then
              if (← IO.monoMsNow) ≥ edl then
                stopLoop := true
                break
          let (cur, tg) := items[i]!
          match outs[i]! with
          | some o =>
            if canCommit g baseNanSize batchW o then
              usedPar := true
              ran := ran.push (coords tg)
              let g1 := g
              g := { m := {}, r := { ms := {} } }
              let (g', bw') := commitPar g1 batchW o
              g := g'
              batchW := bw'
              pos := cur + 1
            else
              let some (_, lin, init) ← groupAtDim c gs tg | pos := cur + 1; continue
              ran := ran.push (coords tg)
              let g1 := g
              g := { m := {}, r := { ms := {} } }
              match ← runSeqTg g1 lin init with
              | .error why => return .error why
              | .ok g' => g := g'
              pos := cur + 1
              fellBack := true
          | none =>
            let some (_, lin, init) ← groupAtDim c gs tg | pos := cur + 1; continue
            ran := ran.push (coords tg)
            let g1 := g
            g := { m := {}, r := { ms := {} } }
            match ← runSeqTg g1 lin init with
            | .error why => return .error why
            | .ok g' => g := g'
            pos := cur + 1
            fellBack := true
          if g.r.done || g.stopped then
            stopLoop := true
            break
          if maxTotal.any (g.total > ·) then return .error "total step limit"
          if let some ms := stopAfterMs then
            if (← IO.monoMsNow) - t0 > ms then
              stopLoop := true
              break
          if fellBack then break
        if !fellBack && !stopLoop then
          pos := scan
          perWorker := min maxPerWorker (perWorker * 2)
        else if fellBack then
          perWorker := 1
          seqCooldown := 4
        continue
      else if items.isEmpty then
        pos := scan
        continue
      else
        let (_, tg0) := items[0]!
        let some (tg, lin, init) ← groupAtDim c gs tg0 | pos := scan; continue
        ran := ran.push (coords tg)
        let g1 := g
        g := { m := {}, r := { ms := {} } }
        match ← runSeqTg g1 lin init with
        | .error why => return .error why
        | .ok g' => g := g'
        pos := scan
        if g.r.done || g.stopped then break
        if maxTotal.any (g.total > ·) then return .error "total step limit"
        if let some ms := stopAfterMs then
          if (← IO.monoMsNow) - t0 > ms then break
        continue
    if seqCooldown > 0 then seqCooldown := seqCooldown - 1
    let cur := pos
    pos := pos + 1
    let some tg0 := tgAt cur | continue
    let some (tg, lin, init) ← groupAtDim c gs tg0 | continue
    ran := ran.push (coords tg)
    -- (`g` is moved out of the loop's state, which would keep it alive through the call)
    let g1 := g
    g := { m := {}, r := { ms := {} } }
    match ← runSeqTg g1 lin init with
    | .error why => return .error why
    | .ok g' => g := g'
    if g.r.done || g.stopped then break
    if maxTotal.any (g.total > ·) then return .error "total step limit"
    -- stage D's first run: the threadgroups run whole until then (the interpreter's time limit)
    if let some ms := stopAfterMs then
      if (← IO.monoMsNow) - t0 > ms then break
  if !g.parked.isEmpty && !g.r.done && !g.stopped then
    match FGrid.resume cfg s.tgAllocs g with
    | .error why => return .error why
    | .ok g' => g := g'
    for p in g.parked do
      if g.r.done || g.stopped then break
      match FGrid.finishStuck cfg s.tgAllocs g p with
      | .error why => return .error why
      | .ok g' => g := g'
  if tooLarge g.r then return .error "buffer too large: the pages of the sparse buffers it touches"
  r := g.r
  let (m, total, notes, inactive) := (g.m, g.total, g.notes, g.inactive)
  let perTg := g.perTg.map fun (n : Nat) => (n : Json)
  let inexact := #[(notes &&& noteUndef != 0, "undef"), (notes &&& noteApprox != 0, "approx"),
    (inactive, "inactive-lane")].filterMap fun (b, w) =>
      if b then some (Json.str w) else none
  -- a value read through a view names its holder where the interpreter names the view
  if r.order.any fun k => (r.found.get? k).any fun f => f.origin.any (st.holders.contains ·.alloc) then
    return .error "a value read from a view of an MTLBuffer"
  let findings := r.order.filterMap fun k => (r.found.get? k).map fun f =>
    let j := findingJson names info prep.allocas r.ovf f
    let j := match f.race with
      | some i => if i.tmpl.name == "tg_sg" then divergentJson mod j f.line i.rline else j
      | none => j
    if f.raw.isSome then rawJson st j f else j
  -- a nonterminating thread stopped the launch: the threadgroups that did not run whole
  let cutAt := g.cut.back?.bind (ran[·]?)
  let cutTgs ← (g.cut.filterMap (ran[·]?)).mapM dim3Of
  let dxOut ← match dx with
    | some _ => dxViews dir c g.m r cutTgs
    | none => pure []
  let ranW := (List.range ran.size).toArray.filterMap fun i => if g.cut.contains i then none else ran[i]?
  -- an access-set run: its masks and final bytes (`hzOut`), the uses of seeded bytes
  -- (`[use line, use, origin line, tainted, case allocation, offset, bytes]`), whether the
  -- interpreter's may-write budget may be spent (an upper bound) and whether it timed out
  let hzJ : List (String × Json) ← if hzCase.isNone then pure [] else do
    let kOf := s.created.foldl (fun h k => match s.caseIds.get? k with
      | some id => if h.contains id then h else h.insert id k
      | none => h) ({} : Std.HashMap Nat Nat)
    let uses := r.hz.uses.filterMap fun f => f.origin.bind fun o => (kOf.get? o.alloc).map fun k =>
      let use := ((findingJson names info prep.allocas r.ovf f).getObjValD "fact").getObjValD "use"
      Json.arr #[f.useLine, use, f.originLine, !f.definite || !f.note.isEmpty, k, o.off, o.bytes]
    let simd : List (String × Json) := match r.pf with
      | some pf =>
        let rows := pf.lines.toArray.qsort fun ((s1, l1, w1), _) ((s2, l2, w2), _) =>
          if s1 != s2 then s1 < s2 else if l1 != l2 then l1 < l2 else (!w1 && w2)
        [("simd", Json.arr (rows.map fun ((sp, line, w), c) =>
          Json.arr (#[(sp : Json), line, w] ++ c.map (fun (x : Nat) => (x : Json))))),
         ("simd_dropped", pf.dropped)]
      | none => []
    pure ([("access", ← hzOut dir s hzTrack r m), ("unwritten", Json.arr uses),
          ("mw_saturated", decide (r.mw > Finder.mwBudget)), ("timed_out", timedOut)] ++ simd)
  pure (.ok (Json.mkObj (([("status", "ok"), ("threadgroups", Json.arr ranW), ("steps", total),
    ("stopped_nonterminating", g.stopped), ("cut", cutAt.getD Json.null),
    ("steps_per_threadgroup", Json.arr perTg),
    ("memory", if noMem then Json.mkObj [] else changed c m),
    ("findings", Json.arr findings), ("inexact", Json.arr inexact), ("read_tainted", r.rt),
    ("generated", Json.bool (s.generated || s.sparse.fold (fun g id sp => g || match r.ms.get? id with
      | some (c, _) => Sparse.touchedGenerated sp c
      | none => false) false)),
    ("reproduced", r.done && r.stopped.isNone)] : List (String × Json)) ++ hzJ ++
    (if timedOut && hzCase.isNone then [("timed_out", Json.bool true)] else []) ++
    (r.tr.map fun w => [("trace", traceJson w)]).getD [] ++
    -- the interpreter's stop (`StopDispatch`): its reason, with the findings so far
    (r.stopped.map fun w => [("stopped", Json.str w)]).getD [] ++ dxOut), usedPar, ran))

/-- What Python's messages and its choice of monitor read of the kernel's module (`Launch` in
`airlean/lean/stageb.py`): the names of its functions, its texture arguments (`[slot, name]`) and
the instruction at each line the findings of `j` name (`[line, op, flags, callee]`). -/
def airFacts (mod : Module) (kernel : String) (j : Json) : Json := Id.run do
  let mut lines : Std.HashSet Nat := {}
  for f in (j.getObjValAs? (Array Json) "findings").toOption.getD #[] do
    for l in [(f.getObjValAs? Nat "line").toOption,
              ((f.getObjValD "extra").getObjValAs? Nat "origin_line").toOption] do
      if let some l := l then lines := lines.insert l
  let mut instrs : Array Json := #[]
  if !lines.isEmpty then
    for f in mod.functions do
      for b in f.blocks do
        for i in b.instrs do
          if lines.contains i.line then
            let callee : Json := match i.op with
              | .call g .. => if g == Parse.indirectCallee then .null else Json.str g
              | _ => .null
            instrs := instrs.push (Json.arr #[i.line, (AIRLean.IR.Dump.op i.op).1,
              Json.arr (i.flags.toArray.map Json.str), callee])
  let tex := ((mod.kernels.find? (·.name == kernel)).map (·.args)).getD [] |>.filterMap fun a =>
    if a.kind == .texture then some (Json.arr #[(a.location.map fun (n : Nat) => (n : Json)).getD .null,
      Json.str a.name]) else none
  return Json.mkObj [("functions", Json.arr (mod.functions.toArray.map (Json.str ·.name))),
    ("textures", Json.arr tex.toArray), ("instrs", Json.arr instrs)]

/-- `j` with what Python needs of the setup of a case built from a launch (`Case.info`), and the
threadgroup allocations (name, size) with it. -/
def withSetup (c : Case) (j : Json) : Json :=
  if c.info.isNull then j else
  let tg := c.s.tgAllocs.map fun id => Json.arr #[Json.str ((c.s.pyNames.get? id).getD ""),
    ((c.s.tgSizes.get? id).getD 0 : Nat)]
  j.setObjVal! "setup" ((c.info.setObjVal! "tg" (Json.arr tg)).setObjVal! "air" (airFacts c.mod c.kernel j))

/-- Stage D's reference run (`Sem.DiffExec`), for a case with key `diffexec`: `mc_seed` (a
Monte-Carlo run), `mc_rel`, `noapprox` (the 'noapprox' run), `round` (the merged-load model) and
`stop_after_ms` (no threadgroup starts after that many milliseconds). The finder's run with `dxViews`; a launch
the finder does not take is `unsupported`, never the evaluator's run alone. -/
def dxRun (dir : System.FilePath) (c : Case) (j : Json) : E Json := do
  -- `dxViews` writes no bytes of a paged sparse buffer
  if !c.s.sparse.isEmpty then unsupported "a sparse buffer binding"
  let o := DiffExec.prepare c.mod c.prog c.rules c.ftz
  let o := { o with mc := (j.getObjValAs? Nat "mc_seed").toOption.map (·.toUInt64),
                    round := (j.getObjValAs? Nat "round").toOption.getD 0,
                    mcRel := (j.getObjValAs? Float "mc_rel").toOption.getD o.mcRel,
                    noapx := (j.getObjValAs? Bool "noapprox").toOption.getD false }
  match ← finder c dir (some o) ((j.getObjValAs? Nat "stop_after_ms").toOption) with
  | .ok (j, _, _) => pure (withSetup c j)
  | .error why => unsupported s!"finder: {why}"

def hasDefinite (j : Json) : Bool :=
  ((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).any fun f =>
    (f.getObjValAs? String "tier").toOption == some "definite"

/-- True when `j` reports any finding (of any kind or tier: OOB, race, barrier, simdgroup barrier,
texture, tensor-op, misaligned, overflow, poison, uninit, infinite-loop, non-resident), any
unwritten-read use, or a stopped / nonterminating launch. Every such parallel-TG run must be
re-verified sequentially (`tg_threads = 1`). -/
def needsSeqRecheck (j : Json) : Bool :=
  !((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).isEmpty ||
  !((j.getObjValAs? (Array Json) "unwritten").toOption.getD #[]).isEmpty ||
  j.getObjValD "stopped" != .null ||
  j.getObjValD "stopped_nonterminating" == .bool true

theorem hasDefinite_implies_needsSeqRecheck (j : Json) (h : hasDefinite j = true) :
    needsSeqRecheck j = true := by
  unfold hasDefinite at h
  unfold needsSeqRecheck
  obtain ⟨i, hi, _⟩ := Array.any_eq_true.mp h
  have hne : ((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).isEmpty = false := by
    cases he : ((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).isEmpty with
    | false => rfl
    | true =>
      have := Array.isEmpty_iff.mp he
      rw [this] at hi
      simp at hi
  simp [hne]

def parSeqAgree (j jSeq : Json) : Bool :=
  j.getObjValD "findings" == jSeq.getObjValD "findings" &&
  j.getObjValD "threadgroups" == jSeq.getObjValD "threadgroups" &&
  j.getObjValD "steps" == jSeq.getObjValD "steps" &&
  j.getObjValD "steps_per_threadgroup" == jSeq.getObjValD "steps_per_threadgroup" &&
  j.getObjValD "read_tainted" == jSeq.getObjValD "read_tainted" &&
  j.getObjValD "generated" == jSeq.getObjValD "generated" &&
  j.getObjValD "stopped" == jSeq.getObjValD "stopped" &&
  j.getObjValD "stopped_nonterminating" == jSeq.getObjValD "stopped_nonterminating" &&
  j.getObjValD "cut" == jSeq.getObjValD "cut" &&
  j.getObjValD "inexact" == jSeq.getObjValD "inexact" &&
  j.getObjValD "memory" == jSeq.getObjValD "memory" &&
  j.getObjValD "reproduced" == jSeq.getObjValD "reproduced" &&
  j.getObjValD "access" == jSeq.getObjValD "access" &&
  j.getObjValD "unwritten" == jSeq.getObjValD "unwritten" &&
  j.getObjValD "mw_saturated" == jSeq.getObjValD "mw_saturated" &&
  j.getObjValD "simd" == jSeq.getObjValD "simd" &&
  j.getObjValD "simd_dropped" == jSeq.getObjValD "simd_dropped"

/-- Pure decision step of `recheckPar`: when `usedPar` is true and `needsSeqRecheck j` holds
(any finding of any kind/tier, any unwritten-read use, or a stopped/nonterminating run), accept
the result only if the sequential recheck (`tg_threads = 1`) succeeded and agreed on all checked
fields (`parSeqAgree`), tagging it with `used_par = true` and `seq_rechecked = true`. Otherwise
reject with a tool-error JSON payload. -/
def recheckParVerdict (usedPar : Bool) (j : Json) (seq : Option (Except String Json)) :
    Except String Json :=
  if !usedPar then .ok j
  else
    let jPar := j.setObjVal! "used_par" (Json.bool true)
    if !needsSeqRecheck j then .ok jPar
    else match seq with
      | some (.ok jSeq) =>
        if parSeqAgree j jSeq then
          .ok (jPar.setObjVal! "seq_rechecked" (Json.bool true))
        else
          .error (Json.mkObj [("status", "error"),
            ("reason", "parallel-tg finding disagreed with sequential recheck")]).compress
      | some (.error why) =>
        .error (Json.mkObj [("status", "error"),
          ("reason", s!"parallel-tg finding failed sequential recheck: {why}")]).compress
      | none =>
        .error (Json.mkObj [("status", "error"),
          ("reason", "parallel-tg finding missing sequential recheck")]).compress

theorem parSeqAgree_findings_eq (j jSeq : Json) (h : parSeqAgree j jSeq = true) :
    (j.getObjValD "findings" == jSeq.getObjValD "findings") = true := by
  unfold parSeqAgree at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem recheckParVerdict_needs_agreed (j out : Json) (seq : Option (Except String Json))
    (hneed : needsSeqRecheck j = true) (hok : recheckParVerdict true j seq = .ok out) :
    ∃ jSeq, seq = some (.ok jSeq) ∧ parSeqAgree j jSeq = true ∧
      (j.getObjValD "findings" == jSeq.getObjValD "findings") = true := by
  unfold recheckParVerdict at hok
  simp [hneed] at hok
  cases seq with
  | none => simp at hok
  | some r =>
    cases r with
    | error why => simp at hok
    | ok jSeq =>
      simp only at hok
      split at hok
      · next hagree =>
        exact ⟨jSeq, rfl, hagree, parSeqAgree_findings_eq j jSeq hagree⟩
      · simp at hok

theorem recheckParVerdict_definite_agreed (j out : Json) (seq : Option (Except String Json))
    (hdef : hasDefinite j = true) (hok : recheckParVerdict true j seq = .ok out) :
    ∃ jSeq, seq = some (.ok jSeq) ∧ parSeqAgree j jSeq = true ∧
      (j.getObjValD "findings" == jSeq.getObjValD "findings") = true :=
  recheckParVerdict_needs_agreed j out seq (hasDefinite_implies_needsSeqRecheck j hdef) hok

/-- An un-rechecked parallel-TG run (`seq = none`) that `recheckParVerdict` accepts cannot carry
any finding (in particular, no DEFINITE finding), unwritten-read use, or stopped state. -/
theorem recheckParVerdict_unrechecked_no_definite (j out : Json)
    (hok : recheckParVerdict true j none = .ok out) :
    hasDefinite j = false ∧ needsSeqRecheck j = false := by
  have hneed : needsSeqRecheck j = false := by
    cases hn : needsSeqRecheck j with
    | false => rfl
    | true =>
      obtain ⟨_, hsome, _, _⟩ := recheckParVerdict_needs_agreed j out none hn hok
      cases hsome
  have hdef : hasDefinite j = false := by
    cases hd : hasDefinite j with
    | false => rfl
    | true =>
      have := hasDefinite_implies_needsSeqRecheck j hd
      rw [hneed] at this; cases this
  exact ⟨hdef, hneed⟩

/-- Re-run any parallel-TG launch with findings, unwritten uses, or a stopped run sequentially
(`tg_threads = 1`) on the same threadgroups; disagreeing is a tool error (exit 4). -/
def recheckPar (dir : System.FilePath) (rcp? : Option ByteArray) (math? : Option MathTab.Tab)
    (j : Json) (usedPar : Bool) (ranTgs : Array Json) : E Json := do
  if !usedPar || !needsSeqRecheck j then
    match recheckParVerdict usedPar j none with
    | .ok out => return out
    | .error err => throw err
  let cSeq ← load dir rcp? math?
  let m0 := cSeq.s.mem
  let cSeq := { cSeq with s := { cSeq.s with mem := {} } }
  let seq ← match ← finder cSeq dir none none (some m0) true (some ranTgs) with
    | .ok (jSeq, _, _) => pure (some (.ok jSeq))
    | .error why => pure (some (.error why))
  match recheckParVerdict usedPar j seq with
  | .ok out => pure out
  | .error err => throw err

/-- The finder's result, else the evaluator's with the reason the finder gave up
(`findings_unsupported`); with `findings_only` set in the case, the reason alone. -/
def run (dir : System.FilePath) (trace : Bool := false) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) : E Json := do
  let c ← load dir rcp? math?
  if trace then return ← plain c true
  if let .ok j := c.case.getObjVal? "diffexec" then return ← dxRun dir c j
  if optBool c.case "findings_only" false then
    let m0 := c.s.mem
    let c := { c with s := { c.s with mem := {} } }
    match ← finder c dir none none (some m0) with
    | .ok (j, usedPar, ranTgs) =>
      let j ← recheckPar dir rcp? math? j usedPar ranTgs
      pure (withSetup c j)
    | .error why => unsupported s!"finder: {why}"
  else
    match ← finder c dir with
    | .ok (j, usedPar, ranTgs) =>
      let j ← recheckPar dir rcp? math? j usedPar ranTgs
      pure (withSetup c j)
    | .error why =>
      let j ← tryCatch (plain c false) fun e => match Json.parse e with
        | .ok j => throw (j.setObjVal! "findings_unsupported" why).compress
        | .error _ => throw e
      pure (j.setObjVal! "findings_unsupported" why)

/-- `--births`, `--precision`: the launch run with the NaN-birth or shadow-precision observer
(`Nan.Run`, `Nan.BirthRun`, `Nan.ShadowRun`); `births` or `sites`, and `stopped` when the run
ended early (a fault, a spin-wait, enough births). The case's `bits` sets the precision
threshold `k` (default: half the format's significand bits). -/
def observe (dir : System.FilePath) (mode : String) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) : E Json := do
  let c ← load dir rcp? math?
  let s := c.s
  if !s.sparse.isEmpty then unsupported "a sparse buffer"
  if c.needRcp then unsupported "a fast fp32 division without the reciprocal table (--rcp)"
  let prog := { c.prog with yieldShared := true }
  let approxAt := ApproxRules.approxAt c.ftz c.rules
  let cfg : AIRLean.Nan.Run.Cfg := { ops := c.ops, prog, cd := c.cd, cap := c.cap, approxAt }
  let tgs := (← groups c).map fun (_, lin, ths) => (lin, ths)
  let ins ← inits c
  let fresh := freshTg s
  let stopped (w : Option String) : Json := match w with
    | some w => Json.str w
    | none => Json.null
  if mode == "births" then
    let mut gen : Std.HashMap Nat (Array (Nat × Nat)) := {}
    for id in s.genGlobals do
      gen := gen.insert id #[(0, ((s.mem.get? id).map (·.data.size)).getD 0)]
    for a in ← arr c.case "allocs" do
      let some id := (a.getObjValAs? Nat "id").toOption.bind s.caseIds.get? | continue
      let rs := ((a.getObjValAs? (Array (Array Nat)) "generated").toOption.getD #[]).filterMap fun r =>
        match r[0]?, r[1]? with
        | some lo, some hi => some (lo, hi)
        | _, _ => none
      if !rs.isEmpty then gen := gen.insert id rs
    let fresh' (a : Nat) : Bool := s.tgAllocs.contains a || a ≥ 2 ^ 23
    let callFlags := AIRLean.Nan.BirthRun.callFlagsOf c.mod
    let g0 : AIRLean.Nan.BirthRun.G := { size := c.cd.size, gen, fresh := fresh', callFlags }
    let r := AIRLean.Nan.Run.runAll cfg AIRLean.Nan.BirthRun.obs s.mem fresh ins tgs g0
    pure (Json.mkObj [("status", "ok"), ("births", r.g.json), ("stopped", stopped r.stopped)])
  else
    let g0 : AIRLean.Nan.ShadowRun.G := { bits := (c.case.getObjValAs? Nat "bits").toOption }
    let r := AIRLean.Nan.Run.runAll cfg AIRLean.Nan.ShadowRun.obs s.mem fresh ins tgs g0
    pure (Json.mkObj [("status", "ok"), ("sites", r.g.json), ("precursors", r.g.precursorsJson),
      ("stopped", stopped r.stopped)])

/-- The symbolic executor's input of the launch in `dir` (`check._machine`: its static
initialisers run first); its finder runs one threadgroup of the launch. -/
def symbInput (dir : System.FilePath) (c : Case) (cadical : String) : E AIRLean.Symb.Search.Input := do
  -- the static initialisers run first, as `check._machine`'s `run_static_inits`
  let nx := GroupEval.next c.ops c.prog c.cd c.cap
  let mut g : Grid := { m := c.s.mem }
  for th in ← inits c do
    let (m, g') := g.take
    g ← { g' with perTg := #[0] }.run nx #[] 0 (Group.start nx (fun _ => th) 1 0 m)
    unless g.parked.isEmpty do unsupported "a static initialiser spin-waits"
    g := { g with perTg := #[] }
  let mem := g.m
  let finderOn (tg : Dim3) : IO (Except String Json) := do
    let case := (c.case.setObjVal! "threadgroups" (Json.arr #[coords tg])).setObjVal! "findings_only" true
    match ← (finder { c with case } dir).run with
    | .ok (.ok (j, _, _)) => match j.getObjValAs? String "stopped" with
      | .ok w => pure (.error w)
      | .error _ => pure (.ok j)
    | .ok (.error why) => pure (.error s!"finder: {why}")
    | .error e => pure (.error (match Json.parse e with
        | .ok j => (j.getObjValAs? String "reason").toOption.getD e
        | .error _ => e))
  let run ← liftExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
  let dfile := (run.getObjValAs? String "dispatch").toOption.getD "dispatch.json"
  let dispatch ← liftExcept (Json.parse (← IO.FS.readFile (dir / dfile)))
  return { mod := c.mod, kernel := c.kernel, L := c.L, ops := c.ops, ftz := c.ftz, gv := c.gv,
           mem, names := c.s.pyNames, case := c.case, info := c.info,
           args := c.args.map fun a => match a with
             | .val v | .approxVal v => .inl v
             | .builtin n t => .inr (n, t),
           caseIds := c.s.caseIds, sparse := c.s.sparse.fold (fun m id sp => m.insert id sp.size) {},
           tgAllocs := c.s.tgAllocs, finder := finderOn, cadical, dispatch }

/-- Size mode's concrete launch (`check.concretize`): the launch directory `dir` with the
dispatch `dc` and the buffers `resized` (position, length) holding the recorded bytes repeated
(or zeros), written to a new temporary directory (added to `tmps`) and loaded. -/
def symbReload (dir : System.FilePath) (cadical : String) (rcp? : Option ByteArray)
    (math? : Option MathTab.Tab) (tmps : IO.Ref (Array System.FilePath)) (dc : Json)
    (resized : Array (Nat × Nat)) : IO (Except String AIRLean.Symb.Search.Input) := do
  try
    let tmp ← IO.FS.createTempDir
    tmps.modify (·.push tmp)
    let run ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
    let air := (run.getObjValAs? String "air").toOption.getD "kernel.ll"
    if !(System.FilePath.mk air).isAbsolute then   -- an AIR file outside the launch stays there
      IO.FS.writeBinFile (tmp / air) (← IO.FS.readBinFile (dir / air))
    let snaps := (run.getObjValAs? (Array Json) "snapshots").toOption.getD #[]
    let mut out : Array Json := #[]
    let mut src : Std.HashMap Nat ByteArray := {}
    for e in snaps do
      let .arr #[.str kind, posJ, .str k, .str f] := e | continue
      let .ok pos := posJ.getNat? | continue
      let bytes ← IO.FS.readBinFile (dir / f)
      if kind == "buffers" && k == "data" && resized.any (·.1 == pos) then
        src := src.insert pos bytes
        continue
      IO.FS.writeBinFile (tmp / f) bytes
      out := out.push e
    for (pos, v) in resized do
      let s := src.getD pos .empty
      let mut data := ByteArray.emptyWithCapacity v
      if s.isEmpty then data := ⟨Array.replicate v 0⟩
      else
        while data.size + s.size ≤ v do data := data ++ s
        data := data ++ s.extract 0 (v - data.size)
      let f := s!"b{pos}.bin"
      IO.FS.writeBinFile (tmp / f) data
      out := out.push (Json.arr #[Json.str "buffers", (pos : Json), Json.str "data", Json.str f])
    let dfile := (run.getObjValAs? String "dispatch").toOption.getD "dispatch.json"
    IO.FS.writeFile (tmp / dfile) (dc.compress ++ "\n")
    IO.FS.writeFile (tmp / "launch.json") (run.setObjVal! "snapshots" (Json.arr out)).compress
    match ← (do symbInput tmp (← load tmp rcp? math?) cadical).run with
    | .ok i => pure (.ok i)
    | .error e => pure (.error (match Json.parse e with
        | .ok j => (j.getObjValAs? String "reason").toOption.getD e
        | .error _ => e))
  catch e => pure (.error s!"concrete launch: {e}")

/-- `--symb`: stage C's all-threads check of the launch in `dir` (`AIRLean.Symb.Search.checkAllThreads`,
options from the case key `symb`), or its symbolic-size mode when that key has `sizes`
(`checkSymbolicSizes`); a candidate is confirmed with `finder` on its witness threadgroup
alone. `--symb-debug` adds the candidates (`cands_debug`). -/
def symb (dir : System.FilePath) (cadical : String) (debug : Bool) (rcp? : Option ByteArray)
    (math? : Option MathTab.Tab) : E Json := do
  let c ← load dir rcp? math?
  let inp ← symbInput dir c cadical
  let key := (c.case.getObjVal? "symb").toOption.getD (Json.mkObj [])
  let o := AIRLean.Symb.Search.SOpts.ofJson key
  match key.getObjVal? "sizes" with
  | .ok sj =>
    let so ← liftExcept (AIRLean.Symb.Search.SizeOpts.ofJson sj)
    -- `check_symbolic_sizes`'s defaults
    let o := { o with
      budgetS := if (key.getObjVal? "budget_s").isOk then o.budgetS else 120
      conflicts := if (key.getObjVal? "conflicts").isOk then o.conflicts else 2 * AIRLean.Symb.Search.CONFLICTS }
    let tmps ← IO.mkRef #[]
    let r ← (AIRLean.Symb.Search.checkSymbolicSizes inp o so
      (symbReload dir cadical rcp? math? tmps)).toBaseIO
    for t in ← tmps.get do
      try IO.FS.removeDirAll t catch _ => pure ()
    let j ← (show IO Json from IO.ofExcept r)
    pure (withSetup c j)
  | .error _ => pure (withSetup c (← AIRLean.Symb.Search.checkAllThreads inp o debug))

/-- The CaDiCaL of the project's toolchain (`leanexe.cadical`): `AIRLEAN_CADICAL`, sibling
`cadical` next to this executable (wheel install), `$LEAN_SYSROOT/bin/cadical`, else `elan which
cadical` (catching errors if `elan` is absent), else `"cadical"`. -/
def cadicalPath : IO String := do
  if let some p ← IO.getEnv "AIRLEAN_CADICAL" then
    if !p.isEmpty then return p
  if let some dir := (← IO.appPath).parent then
    let sib := dir / "cadical"
    if ← sib.pathExists then return sib.toString
  if let some sr ← IO.getEnv "LEAN_SYSROOT" then
    let p : System.FilePath := sr / "bin" / "cadical"
    if ← p.pathExists then return p.toString
  let lean := ((← IO.appPath).parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)).getD "."
  let elan ← do
    if let some home ← IO.getEnv "HOME" then
      let p : System.FilePath := home / ".elan" / "bin" / "elan"
      if ← p.pathExists then pure p.toString else pure "elan"
    else pure "elan"
  try
    let out ← IO.Process.output { cmd := elan, args := #["which", "cadical"], cwd := lean }
    if out.exitCode == 0 then
      let s := out.stdout.trimAscii.toString
      if !s.isEmpty then return s
  catch _ => pure ()
  return "cadical"



/-- `leaneval --case`: the finder's case of each launch directory read from stdin
(`Rec.FinderCase.build`), written to DIR/case/ with what Python needs of the setup
(setup.json), for the differential test against `leandiff`'s export
(tests/lean/test_lean_finder_case.py). -/
def dumpCases : IO UInt32 := do
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let dir : System.FilePath := line.trimAscii.toString
    let r ← try (do
        let run ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
        let air ← IO.FS.readBinFile (dir / ((run.getObjValAs? String "air").toOption.getD "kernel.ll"))
        let mod ← match Kernel.parseKernel air (← IO.ofExcept (run.getObjValAs? String "kernel")) with
          | .ok m => pure m
          | .error e => throw (IO.userError s!"parse error at line {e.line}: {e.msg}")
        match ← AIRLean.Rec.FinderCase.build dir mod with
        | .error e => pure (Json.mkObj [("status", "unsupported"), ("reason", e)])
        | .ok (c, files, info) =>
          IO.FS.createDirAll (dir / "case")
          IO.FS.writeFile (dir / "case" / "case.json") c.compress
          IO.FS.writeFile (dir / "case" / "setup.json") info.compress
          for (f, b) in files do IO.FS.writeBinFile (dir / "case" / f) b
          pure (Json.mkObj [("status", "ok")]))
      catch e => pure (Json.mkObj [("status", "error"), ("reason", toString e)])
    out.putStrLn (r.setObjVal! "case" (Json.str dir.toString)).compress
    out.flush
  return 0

/-- `leaneval --layout`: layout facts of a module for Python's messages and edits (the advisory
patch's bounds guard, `airlean/report/patch.py`). Each stdin line is a JSON request `{"air": PATH,
"lines": [N, ...]}`; the answer is `alloc`: per line, the allocation size (`Layout.info`'s
`alloc`) of the source element type of the `getelementptr` at that AIR line, `null` where there
is none or its layout is unknown. -/
def layoutFacts : IO UInt32 := do
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let r ← try (do
        let q ← IO.ofExcept (Json.parse line)
        let air ← IO.FS.readBinFile (← IO.ofExcept (q.getObjValAs? String "air"))
        let lines ← IO.ofExcept (q.getObjValAs? (Array Nat) "lines")
        match Parse.parseModule air with
        | .error e => pure (Json.mkObj [("status", "unsupported"),
            ("reason", s!"parse error at line {e.line}: {e.msg}")])
        | .ok mod =>
          let L := Layout.ofModule mod
          let mut src : Std.HashMap Nat Ty := {}
          for f in mod.functions do
            for b in f.blocks do
              for i in b.instrs do
                if let .gep ty _ _ := i.op then src := src.insert i.line ty
          let alloc := lines.map fun n => match src.get? n with
            | some ty => match L.info ty with
              | .ok info => Json.num info.alloc
              | .error _ => Json.null
            | none => Json.null
          pure (Json.mkObj [("status", "ok"), ("alloc", Json.arr alloc)]))
      catch e => pure (Json.mkObj [("status", "error"), ("reason", toString e)])
    out.putStrLn r.compress
    out.flush
  return 0

inductive CliMode where
  | run | finder | births | precision | symb (debug : Bool) | dumpCase | layout
  deriving BEq

structure CliOpts where
  mode : Option CliMode := none
  trace : Bool := false
  rcpPath : Option String := none
  mathPath : Option String := none
  cadicalPath : Option String := none

private def setCliMode (o : CliOpts) (m : CliMode) (flag : String) : Except String CliOpts :=
  match o.mode with
  | none => .ok { o with mode := some m }
  | some _ => .error s!"conflicting mode flag: {flag}"

private def parseCliArgs : List String → CliOpts → Except String CliOpts
  | [], o => .ok o
  | "--case" :: rest, o => setCliMode o .dumpCase "--case" >>= parseCliArgs rest
  | "--layout" :: rest, o => setCliMode o .layout "--layout" >>= parseCliArgs rest
  | "--finder" :: rest, o => setCliMode o .finder "--finder" >>= parseCliArgs rest
  | "--births" :: rest, o => setCliMode o .births "--births" >>= parseCliArgs rest
  | "--precision" :: rest, o => setCliMode o .precision "--precision" >>= parseCliArgs rest
  | "--symb" :: rest, o => setCliMode o (.symb false) "--symb" >>= parseCliArgs rest
  | "--symb-debug" :: rest, o => setCliMode o (.symb true) "--symb-debug" >>= parseCliArgs rest
  | "--trace" :: rest, o => parseCliArgs rest { o with trace := true }
  | "--rcp" :: f :: rest, o =>
    if o.rcpPath.isSome then .error "duplicate option: --rcp"
    else if f.isEmpty || f.startsWith "--" then .error "missing value for --rcp"
    else parseCliArgs rest { o with rcpPath := some f }
  | "--math" :: f :: rest, o =>
    if o.mathPath.isSome then .error "duplicate option: --math"
    else if f.isEmpty || f.startsWith "--" then .error "missing value for --math"
    else parseCliArgs rest { o with mathPath := some f }
  | "--cadical" :: p :: rest, o =>
    if o.cadicalPath.isSome then .error "duplicate option: --cadical"
    else if p.isEmpty || p.startsWith "--" then .error "missing value for --cadical"
    else parseCliArgs rest { o with cadicalPath := some p }
  | a :: _, _ => .error s!"unknown or incomplete option: {a}"

private def validateCliOpts (o : CliOpts) : Except String CliOpts :=
  match o.mode.getD .run with
  | .dumpCase | .layout =>
    if o.trace || o.rcpPath.isSome || o.mathPath.isSome || o.cadicalPath.isSome then
      .error "--case and --layout cannot be combined with other options"
    else .ok o
  | .run | .finder =>
    if o.cadicalPath.isSome then .error "--cadical requires --symb or --symb-debug"
    else .ok o
  | .births | .precision =>
    if o.trace then .error "--trace cannot be combined with --births or --precision"
    else if o.cadicalPath.isSome then .error "--cadical requires --symb or --symb-debug"
    else .ok o
  | .symb _ =>
    if o.trace then .error "--trace cannot be combined with --symb"
    else .ok o

def runCli (args : List String) : IO UInt32 := do
  let opts ← match parseCliArgs args {} >>= validateCliOpts with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"leaneval: {e}"
      IO.eprintln "usage: leaneval [--finder | --births | --precision | --symb | --symb-debug | --case | --layout] [--trace] [--rcp FILE] [--math FILE] [--cadical PATH]"
      return 2
  let mode := opts.mode.getD .run
  match mode with
  | .dumpCase => return ← dumpCases
  | .layout => return ← layoutFacts
  | _ => pure ()
  let rcp? ← match opts.rcpPath with
    | some f => do
      let t ← IO.FS.readBinFile f
      if t.size != 1 <<< 23 then throw (IO.userError s!"{f}: not a reciprocal table")
      pure (some t)
    | none => pure none
  let math? ← match opts.mathPath with
    | some f => match AIRLean.Sem.MathTab.Tab.ofBytes (← IO.FS.readBinFile f) with
      | .ok t => pure (some t)
      | .error e => throw (IO.userError s!"{f}: {e}")
    | none => pure none
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  let mut failed := false
  let cad ← match mode with
    | .symb _ => match opts.cadicalPath with
      | some p => pure p
      | none => cadicalPath
    | _ => pure ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    if path.isEmpty then continue
    let r ← try (match mode with
        | .symb dbg => symb path cad dbg rcp? math?
        | .births => observe path "births" rcp? math?
        | .precision => observe path "precision" rcp? math?
        | _ => run path opts.trace rcp? math?).run catch e => pure (.error
      (Json.mkObj [("status", "error"), ("reason", toString e)]).compress)
    let outJson : Json := match r with
      | .ok j@(.obj _) => j.setObjVal! "case" (Json.str path)
      | .ok j => Json.mkObj [("case", Json.str path), ("value", j)]
      | .error s =>
        match Json.parse s with
        | .ok j@(.obj _) => j.setObjVal! "case" (Json.str path)
        | _ => Json.mkObj [("case", Json.str path), ("status", "error"), ("reason", s)]
    if let .error s := r then
      let isErr := match Json.parse s with
        | .ok j => (j.getObjValAs? String "status").toOption == some "error"
        | .error _ => true
      if isErr then failed := true
    out.putStrLn outJson.compress
    out.flush
  return if failed then 4 else 0

end LeanEval
