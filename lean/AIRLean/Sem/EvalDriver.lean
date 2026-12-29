import Lean.Data.Json
import Std.Sync.Mutex
import AIRLean.JsonUtil
import AIRLean.IR.Dump
import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.IR.LowerDefs
import AIRLean.IR.EvalDomainDefs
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

`lake exe airlean-bin leaneval`: reads case/launch directories from stdin, runs Stage B (`Sem.Finder`
or plain `Sem.GroupEval`), Stage C (`--symb`), Stage D (`diffexec`), `--births`/`--precision`,
`--case`, or `--layout`, and emits one JSON line per input.
-/

open Lean (Json)
open AIRLean.JsonUtil
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

namespace LeanEval

abbrev E := ExceptT String IO

def fld (j : Json) (k : String) : E Json := liftExcept (reqField j k)
def nat (j : Json) (k : String) : E Nat := liftExcept (reqNat j k)
def str (j : Json) (k : String) : E String := liftExcept (reqStr j k)
def arr (j : Json) (k : String) : E (Array Json) := liftExcept ((reqArr j k).map List.toArray)
def dim3Of (j : Json) : E Dim3 := do
  let a ← liftExcept j.getArr?
  let n (i : Nat) : E Nat := liftExcept ((a[i]?.getD 1).getNat?)
  pure ⟨← n 0, ← n 1, ← n 2⟩
def dim3 (j : Json) (k : String) : E Dim3 := fld j k >>= dim3Of

/-- A fault as the interpreter's finding kind. -/
def faultKind : Fault → Option String
  | .oob _ _ _ _ w | .nullDeref w | .dead _ w => some (if w then "oob-write" else "oob-read")
  | .constWrite .. => some "oob-write"
  | .divByZero | .divOverflow => some "div-by-zero"
  | .unreachable | .poisonUse _ => some "poison-use"
  | .uninit .. => some "uninit-read"
  | .budget | .unsupported _ => none

private def statusJson (status reason : String) (extra : List (String × Json) := []) : Json :=
  Json.mkObj (("status", status) :: ("reason", reason) :: extra)

private def errJson (reason : String) : Json := statusJson "error" reason
private def unsupportedJson (reason : String) : Json := statusJson "unsupported" reason
private def errReason (e : String) : String := match Json.parse e with | .ok j => jStr j "reason" e | .error _ => e
private def sha256Hex (b : ByteArray) : String := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash b)

/-- Stop with this result (the case's JSON line). -/
def stop {α : Type} (j : Json) : E α := throw j.compress

def unsupported {α : Type} (reason : String) : E α := stop (unsupportedJson reason)

def faulted {α : Type} (f : Fault) (line : Nat) : E α :=
  match f, faultKind f with
  | .unsupported w, _ => unsupported w
  | _, none => unsupported (Finder.faultText f)
  | _, some k => stop (statusJson "unsupported" s!"stopped at a fault (line {line}): {Finder.faultText f}"
      [("fault", Json.mkObj [("kind", k), ("line", line)])])

def ok {α : Type} (r : R α) : E α := match r with | .ok x => pure x | .error f => faulted f 0

/-! ## Memory setup -/

/-- Kernel parameter value: fixed, approximate (e.g. interpolated graphics input), or per-thread builtin. -/
inductive Arg where | val (v : Val) | approxVal (v : Val) | builtin (name : String) (ty : Ty)

structure Setup where
  mem : Mem := {}
  globals : Std.HashMap String Val := {}
  tgAllocs : Array Nat := #[]
  ibAllocs : Array Nat := #[]
  tgSizes : Std.HashMap Nat Nat := {}
  caseIds : Std.HashMap Nat Nat := {}
  created : Array Nat := #[]
  init : Std.HashMap Nat ByteArray := {}
  pyNames : Std.HashMap Nat String := {}
  genGlobals : Array Nat := #[]
  fcDefined : Std.HashMap Nat Bool := {}
  rtHandles : Std.HashSet Nat := {}
  sparse : Std.HashMap Nat Sparse.Spec := {}
  autoSparse : Std.HashSet Nat := {}
  limit : Nat := 0
  tex : Array AIRLean.Check.Texture.Tex := #[]
  generated : Bool := false
  unbound : Std.HashMap Nat Nat := {}

abbrev Files := String → E ByteArray

def newAlloc (s : Setup) (kind : AllocKind) (as size : Nat) (init : Option ByteArray := none)
    (name : String := "") (pyName : String := name) : Setup × Ptr :=
  let (m, p) := s.mem.alloc kind as size init name
  ({ s with mem := m, pyNames := s.pyNames.insert p.alloc pyName }, p)

/-- A JSON number or one of the recorder's strings as a binary64 bit pattern. -/
def f64Bits : Json → E UInt64
  | .num n => pure n.toFloat.toBits
  | .bool b => pure (if b then (1.0 : Float).toBits else 0)
  | .str "inf" => pure 0x7FF0000000000000
  | .str "-inf" => pure 0xFFF0000000000000
  | .str "nan" => pure 0x7FF8000000000000
  | _ => unsupported "function constant value"

private def fcIntVal (w : Nat) (n : Int) : E Val :=
  if 1 ≤ w ∧ w ≤ 64 then pure (.int w (Float.intBits w n))
  else if 64 < w ∧ w ≤ 128 then pure (wideOfInt w n)
  else unsupported s!"function constant integer width i{w}"

private def fcValueAux : Nat → Layout → Ty → Json → E Val
  | 0, _, _, _ => unsupported "function constant nesting depth exceeded"
  | fuel + 1, L, t, v => do
    match L.resolve t, v with
    | .int w, .bool b => fcIntVal w (if b then 1 else 0)
    | .int w, .num n =>
      if n.exponent = 0 then fcIntVal w n.mantissa
      else unsupported "non-integral function constant for an integer"
    | .float k, _ =>
      let b ← f64Bits v
      pure (.flt k (if k == .double then b else Float.cvtR .double k (Float.rndFor k) b))
    | .vec n e, .arr xs =>
      pure (.vec (← ((xs.toList ++ List.replicate n (Json.num 0)).take n).toArray.mapM (fcValueAux fuel L e)))
    | .vec n e, x => pure (.vec (Array.replicate n (← fcValueAux fuel L e x)))
    | _, _ => unsupported "function constant type"

/-- The value of function constant `v` for a global of type `t`. -/
def fcValue (L : Layout) (t : Ty) (v : Json) : E Val := fcValueAux 1024 L t v

/-- Store `v : t` into allocation `p` as initialised bytes. -/
def initStore (L : Layout) (s : Setup) (t : Ty) (v : Val) (p : Ptr) : E Setup := do
  pure { s with mem := ← ok (Mem.store L s.mem t v p) }

/-- One unit of the multi-fill pattern `fill` for `n` generated bytes (empty: zero bytes). -/
def fillUnit (fill : String) (n : Nat) : Array UInt8 :=
  if fill == "ones" || fill == "max" then
    (Sparse.fillUnit fill "" (if n == 1 || n == 2 || n == 4 || n == 8 then n else 4)).data
  else #[]

/-- Globals (`Machine.setup`): ids in source order, then initialisers. -/
def setupGlobals (mod : Module) (L : Layout) (ops : Ops Concrete.Priv) (fcs : Json) (s : Setup)
    (fill : String := "") : E Setup := do
  let gs := mod.globals.toArray.qsort fun a b => a.line < b.line || (a.line == b.line && a.name < b.name)
  let mut s := s
  for g in gs do
    if g.name.startsWith "llvm." || (L.resolve g.ty matches .func ..) then continue
    let .ok i := L.info g.ty | continue
    let tg := g.as == 3
    let (s', p) := newAlloc s (if tg then .threadgroup else .global) g.as i.alloc
      (name := s!"@{g.name}") (pyName := s!"{if tg then "threadgroup " else ""}global @{g.name}")
    s := { s' with globals := s'.globals.insert g.name (.ptr g.as p),
                   tgAllocs := if tg then s'.tgAllocs.push p.alloc else s'.tgAllocs,
                   tgSizes := if tg then s'.tgSizes.insert p.alloc i.alloc else s'.tgSizes }
  let gv (n : String) : Option Val :=
    s.globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none)
  for g in gs do
    let some (.ptr _ p) := s.globals.get? g.name | continue
    if g.as == 3 then continue
    let fc := mod.functionConstants.find? (·.global == some g.name)
    if fc.isSome || g.externallyInitialized then
      match (fc.bind (·.index)).bind fun i => jGet? fcs (toString i) with
      | none =>
        let n := (← ok (L.info g.ty)).size
        let u := fillUnit fill n
        let k := if u.isEmpty then 0 else n / u.size * u.size
        let b : ByteArray := ⟨(Array.range n).map fun i => if i < k then u.getD (i % u.size) 0 else 0⟩
        let allocs := s.mem.allocs.modify (p.alloc - firstId) (·.put 0 b ⟨Array.replicate n stInit⟩ n)
        s := { s with genGlobals := s.genGlobals.push p.alloc, fcDefined := s.fcDefined.insert p.alloc false, mem := { allocs } }
      | some e =>
        s := { s with fcDefined := s.fcDefined.insert p.alloc true }
        match jGet? e "raw" with
        | some (.str r) =>
          let .ok b := AIRLean.Rec.Codec.base64 r | unsupported "function constant raw bytes"
          let n := (← ok (L.info g.ty)).size
          let b : ByteArray := ⟨((b.toList ++ List.replicate n 0).take n).toArray⟩
          s ← initStore L s g.ty (← ok (L.decode g.ty b ⟨Array.replicate n stInit⟩ 0)) p
        | some .null | none => s ← initStore L s g.ty (← fcValue L g.ty ((jGet? e "value").getD e)) p
        | some _ => unsupported "function constant raw bytes"
    else if let some init := g.init then
      s ← initStore L s g.ty (← ok (Eval.constVal ops mod gv 64 init)) p
  pure s

/-- The bytes of case allocation `a`: its file, or zero bytes for a view. -/
def allocBytes (files : Files) (a : Json) : E ByteArray :=
  match jStr? a "file" with | some f => files f | none => do pure (zeros (← nat a "size"))

private def natPair (r : Json) : E (Nat × Nat) := do
  pure ((← liftExcept ((r.getArrVal? 0) >>= (·.getNat?))), (← liftExcept ((r.getArrVal? 1) >>= (·.getNat?))))

private def ptrSpace (L : Layout) (p : Param) (d : Nat) : Nat :=
  match L.resolve p.ty with | .ptr _ as => as | _ => d

private def autoSparseMinBytes : Nat := 524_288
private def autoSparsePage : Nat := 65536

private def autoSparseLimit (sp : Sparse.Spec) : Nat :=
  max 1 ((sp.size + sp.page - 1) / sp.page)

private def pinnedCaseAllocs (case : Json) : Std.HashSet Nat := Id.run do
  let mut pinned : Std.HashSet Nat := {}
  for sl in (case.getObjValAs? (Array (Array Int)) "slots").toOption.getD #[] do
    if let some h := sl[0]? then
      if h ≥ 0 then pinned := pinned.insert h.toNat
  for e in jArr case "texture_args" do
    if let some sl := (e.getObjValAs? (Array Nat) "slot").toOption then
      if let some h := sl[0]? then pinned := pinned.insert h
    if let .ok bk@(.obj _) := e.getObjVal? "back" then
      if let some k := jNat? bk "alloc" then pinned := pinned.insert k
  for a in jArr case "allocs" do
    if let some v := (a.getObjValAs? (Array Nat) "view").toOption then
      if let (some k, some h) := (jNat? a "id", v[0]?) then
        if pinned.contains h || pinned.contains k then
          pinned := (pinned.insert h).insert k
  return pinned

private def autoSparseShadow (sp : Sparse.Spec) (lim : Nat)
    (gens stales uninits : Array (Nat × Nat)) : Shadow.MemSh :=
  let tmpl (k : Nat) : ByteArray := Id.run do
    let (lo, hi) := sp.bounds k
    let mut b := Sparse.bytesOf (hi - lo) Shadow.fInit
    for (g0, g1) in gens do
      let a0 := max lo g0; let a1 := min hi g1
      if a0 < a1 then b := Shadow.setBytes b (a0 - lo) (a1 - lo) 0xFF Shadow.fGen
    for (s0, s1) in stales do
      let a0 := max lo s0; let a1 := min hi s1
      if a0 < a1 then b := Shadow.setBytes b (a0 - lo) (a1 - lo) 0xFF Shadow.fStale
    for (u0, u1) in uninits do
      let a0 := max lo u0; let a1 := min hi u1
      if a0 < a1 then b := Shadow.setBytes b (a0 - lo) (a1 - lo) 0 0
    return b
  { size := sp.size, st := .empty, pg := some (Paged.new sp.size sp.page lim tmpl) }

private def addCaseAlloc (files : Files) (s : Setup) (idx k : Nat) (a : Json)
    (autoSparse : Bool := false) (pinned : Std.HashSet Nat := {}) : E (Setup × Ptr) := do
  let space ← nat a "space"
  let pyName ← str a "name"
  let sz ← nat a "size"
  let viewHolderPinned := ((a.getObjValAs? (Array Nat) "view").toOption.bind (·[0]?)).any pinned.contains
  if autoSparse && !pinned.contains k && !viewHolderPinned && sz > autoSparseMinBytes && (jGet? a "sparse").isNone then
    match jStr? a "file" with
    | some f =>
      let data ← files f
      if data.size > autoSparseMinBytes then
        let (s', q) := newAlloc s (.buffer idx) space 0 (name := s!"a{k}") (pyName := pyName)
        let spec : Sparse.Spec := {
          size := data.size, page := autoSparsePage, seed := "", gen := #[],
          windows := #[(0, data, 1)], ext := none
        }
        return ({ s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                          sparse := s'.sparse.insert q.alloc spec,
                          autoSparse := s'.autoSparse.insert q.alloc }, q)
      else
        let (s', q) := newAlloc s (.buffer idx) space data.size (some data) (name := s!"a{k}") (pyName := pyName)
        return ({ s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                          init := s'.init.insert k data }, q)
    | none =>
      if (jGet? a "view").isSome then
        let (s', q) := newAlloc s (.buffer idx) space 0 (name := s!"a{k}") (pyName := pyName)
        let spec : Sparse.Spec := {
          size := sz, page := autoSparsePage, seed := "", gen := #[],
          windows := #[], ext := none
        }
        return ({ s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                          sparse := s'.sparse.insert q.alloc spec,
                          autoSparse := s'.autoSparse.insert q.alloc }, q)
  let data ← allocBytes files a
  let (s', q) := newAlloc s (.buffer idx) space data.size (some data) (name := s!"a{k}") (pyName := pyName)
  pure ({ s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k, init := s'.init.insert k data }, q)

/-- A sparse buffer of the case (`leandiff._sparse`). -/
def sparseSpec (files : Files) (size : Nat) (j : Json) : E Sparse.Spec := do
  let windows ← (← arr j "windows").mapM fun w => do
    pure (← nat w "offset", ← files (← str w "file"), (← nat w "state").toUInt8)
  pure { size, page := ← nat j "page", seed := ← str j "seed", typeName := ← str j "type_name",
         typeSize := ← nat j "type_size", fill := ← str j "fill",
         gen := ← (← arr j "gen").mapM natPair, windows,
         ext := ← match j.getObjVal? "ext" with
           | .ok (.arr _) => do pure (some (← natPair (← fld j "ext")))
           | _ => pure none }

private def isImageblockArg (ka : KernelArg) : Bool :=
  let hit (s : String) := s == "air.imageblock" || s == "air.imageblock_data" ||
    s == "air.explicit_imageblock" || s == "air.implicit_imageblock"
  ka.builtin.any hit || ka.raw.any hit

private def ibScanMaxStride (mod : Module) (L : Layout) : Nat := Id.run do
  let tyBytes (t : Ty) : Nat :=
    match L.resolve t with
    | .int 8 | .void => 0
    | rt => match (L.info rt).toOption with
      | some info => max info.alloc info.size
      | none => 0
  let mut best : Nat := 64
  for fn in mod.functions do
    for blk in fn.blocks do
      for ins in blk.instrs do
        match ins.op with
        | .call callee _ args _ =>
          if callee == "air.imageblock_data" || callee.startsWith "air.imageblock_data." then
            match L.resolve ins.ty with
            | .ptr elem _ => best := max best (tyBytes elem)
            | _ => pure ()
          else if callee.startsWith "air.load.implicit_imageblock." then
            best := max best (tyBytes ins.ty)
          else if callee.startsWith "air.store.implicit_imageblock." then
            for a in args do
              match L.resolve (Eval.valTy a) with
              | .ptr .. => pure ()
              | t => best := max best (tyBytes t)
        | _ => pure ()
  return best

private def imageblockSize (case : Json) (mod : Module) (L : Layout) (ka : KernelArg) (p : Param) : Nat :=
  let pixels := match jGet? case "threadgroup_size" with
    | some (.arr a) =>
      let n (i : Nat) := (a[i]?.bind (·.getNat?.toOption)).getD 1
      max 1 (n 0 * n 1 * max 1 (n 2))
    | _ => 1024
  let argStride := match ka.typeSize with
    | some n => if n > 0 then n else 64
    | none => match L.resolve p.ty with
      | .ptr elem _ =>
        match elem with
        | .int 8 | .void => 64
        | _ => ((L.info elem).toOption.map (·.alloc)).filter (· > 0) |>.getD 64
      | _ => 64
  let maxPixelStride := max argStride (ibScanMaxStride mod L)
  let minNeeded := max 1 (pixels * maxPixelStride)
  match jNat? case "imageblock_size" <|> ka.bufferSize with
  | some sz => if sz > 0 then max sz minNeeded else max 16384 minNeeded
  | none => minNeeded

/-- Kernel arguments (`Machine._setup_args`): threadgroup arguments first, then buffers in argument order. -/
def setupArgs (files : Files) (case : Json) (mod : Module) (L : Layout) (kfn : Function)
    (ki : KernelInfo) (s : Setup) (autoSparse : Bool := false)
    (pinned : Std.HashSet Nat := {}) : E (Setup × Array Arg) := do
  let params := kfn.params.toArray
  let mut args : Array Arg ← params.mapM fun p => do pure (.val (← ok (Eval.build mod zeroLeaf 32 p.ty)))
  let (tm, allocs, binds) := (← fld case "threadgroup_memory", ← arr case "allocs", ← arr case "bindings")
  let mut s := s
  let mut bufs : Array KernelArg := #[]
  let allocImageblock (s : Setup) (ka : KernelArg) (p : Param) : E (Setup × Arg) := do
    let idx := ka.location.getD ka.index
    let size := imageblockSize case mod L ka p
    let (s', q) := newAlloc s .threadgroup 3 size (some (zeros size))
      (name := s!"imageblock({idx})") (pyName := s!"imageblock({idx}) '{ka.name}'")
    let s' := { s' with ibAllocs := s'.ibAllocs.push q.alloc, tgSizes := s'.tgSizes.insert q.alloc size }
    let arg ← match L.resolve p.ty with
      | .ptr _ pas => pure (.val (.ptr pas q))
      | pty => pure (.approxVal (← ok (Eval.build mod zeroLeaf 32 pty)))
    pure (s', arg)
  for ka in ki.args do
    let some p := params[ka.index]? | unsupported "kernel argument index"
    match ka.kind with
    | .buffer => bufs := bufs.push ka
    | .threadgroup =>
      let idx := ka.location.getD 0
      let size? := jGet? tm (toString idx)
      if size?.isNone && ka.unused then continue
      let size ← match size? with | some j => liftExcept j.getNat? | none => pure 0
      let (s', q) := newAlloc s .threadgroup 3 size (name := s!"threadgroup({idx})") (pyName := s!"threadgroup({idx}) '{ka.name}'")
      s := { s' with tgAllocs := s'.tgAllocs.push q.alloc, tgSizes := s'.tgSizes.insert q.alloc size }
      args := args.set! ka.index (.val (.ptr (ptrSpace L p 3) q))
    | .builtin =>
      let (nm, pty) := (ka.builtin.getD "", L.resolve p.ty)
      if isImageblockArg ka then
        let (s', arg) ← allocImageblock s ka p
        s := s'; args := args.set! ka.index arg
      else if Render.isApproxBuiltin nm || nm == "air.sample_mask" || nm == "air.sample_mask_in" then
        args := args.set! ka.index (.approxVal (← ok (Eval.build mod zeroLeaf 32 pty)))
      else if Render.isHandleBuiltin nm then
        -- `air.payload` (`object_data`, IR `addrspace(6)`) maps to shared space 3.
        let as := if nm == "air.payload" then 3 else ptrSpace L p 3
        let size := if nm == "air.payload" then ka.typeSize.getD 64 else 0
        let (s', q) := newAlloc s (.buffer ka.index) as size (some ⟨Array.replicate size 0⟩)
          (name := s!"{nm}({ka.index})") (pyName := s!"{nm} '{ka.name}'")
        s := if nm == "air.payload" && ka.access != some "write" then { s' with genGlobals := s'.genGlobals.push q.alloc } else s'
        args := args.set! ka.index (.val (.ptr as q))
      else args := args.set! ka.index (.builtin nm pty)
    | .sampler | .texture => pure ()
    | .raytracing =>
      let idx := ka.location.getD 0
      let as := ptrSpace L p 1
      let isAccel := ka.raw.any fun s => s == "air.primitive_acceleration_structure" || s == "air.instance_acceleration_structure"
      let (s', q) := newAlloc s (.buffer idx) as 0 (some .empty) (name := s!"raytracing({idx})") (pyName := s!"raytracing({idx}) '{ka.name}'")
      s := if isAccel then { s' with rtHandles := s'.rtHandles.insert q.alloc } else s'
      args := args.set! ka.index (.val (.ptr as q))
    | .other =>
      if isImageblockArg ka then
        let (s', arg) ← allocImageblock s ka p
        s := s'; args := args.set! ka.index arg
      else if ka.raw.any fun r => Render.isApproxBuiltin r || r == "air.sample_mask" || r == "air.sample_mask_in" then
        args := args.set! ka.index (.approxVal (← ok (Eval.build mod zeroLeaf 32 (L.resolve p.ty))))
      else if !ka.unused then unsupported s!"kernel argument kind of {ka.name}"
  for ka in bufs do
    let (as, idx) := (ptrSpace L params[ka.index]! 1, ka.location.getD 0)
    match binds.find? fun b => jNat? b "index" == some idx with
    | none =>
      if ka.unused then continue
      let (s', q) := newAlloc s (.buffer idx) as 0 (name := s!"unbound({idx})") (pyName := s!"unbound buffer({idx}) '{ka.name}'")
      s := { s' with unbound := s'.unbound.insert ka.index q.alloc }
      args := args.set! ka.index (.val (.ptr as Ptr.null))
    | some b =>
      let kind ← str b "kind"
      if kind == "nil" then continue
      let k ← nat b "alloc"
      let off ← if kind == "buffer" && jBool b "whole" true then nat b "offset" else pure 0
      let id ← match s.caseIds.get? k with
        | some id => pure id
        | none =>
          let some a := allocs.find? fun a => jNat? a "id" == some k | unsupported s!"case allocation {k}"
          if let .ok sp := a.getObjVal? "sparse" then
            let (s', q) := newAlloc s (.buffer idx) (← nat a "space") 0 (name := s!"a{k}") (pyName := ← str a "name")
            s := { s' with caseIds := s'.caseIds.insert k q.alloc, created := s'.created.push k,
                           sparse := s'.sparse.insert q.alloc (← sparseSpec files (← nat a "size") sp),
                           limit := ← nat sp "limit" }
            args := args.set! ka.index (.val (.ptr as ⟨q.alloc, off⟩))
            continue
          let (s', q) ← addCaseAlloc files s idx k a autoSparse pinned
          s := s'; pure q.alloc
      args := args.set! ka.index (.val (.ptr as ⟨id, off⟩))
  pure (s, args)

/-! ## Stored pointers and views of one MTLBuffer (docs/developer.md) -/

/-- Buffers only pointers stored in memory reach, plus view holders, made in case order. -/
def setupResources (files : Files) (case : Json) (s : Setup) (autoSparse : Bool := false)
    (pinned : Std.HashSet Nat := {}) : E Setup := do
  let allocs ← arr case "allocs"
  let mut s := s
  for a in allocs do
    unless jBool a "resource" || (jGet? a "holder").isSome do continue
    let (s', _) ← addCaseAlloc files s 0 (← nat a "id") a autoSparse pinned
    s := s'
  unless s.created == Array.range allocs.size do
    unsupported s!"case allocations created in another order: {s.created}"
  pure s

/-- Host-stored pointers `[holder, offset, target, target offset]` written into holder bytes. -/
def writeSlots (case : Json) (s : Setup) : E Setup := do
  let mut s := s
  for sl in (case.getObjValAs? (Array (Array Int)) "slots").toOption.getD #[] do
    let (some h, some pos, some t, some toff) := (sl[0]?, sl[1]?, sl[2]?, sl[3]?) | unsupported "a stored pointer"
    if h < 0 || pos < 0 || t < 0 then unsupported "a stored pointer"
    let (some hid, some tid) := (s.caseIds.get? h.toNat, s.caseIds.get? t.toNat)
      | unsupported "a stored pointer in or into memory the case does not hold"
    let some a := s.mem.get? hid | unsupported "a stored pointer"
    let pos := pos.toNat
    if pos + 8 > a.data.size then unsupported "a stored pointer outside its holder"
    let some addr := ({ alloc := tid, off := toff } : Ptr).toAddr?
      | unsupported "a stored pointer outside its allocation's address window"
    let a' := a.put pos (putLE ⟨Array.replicate 8 0⟩ 0 addr 8) (a.state.extract pos (pos + 8)) 8
    s := { s with mem := { allocs := s.mem.allocs.set! (hid - firstId) a' }, init := s.init.insert h.toNat a'.data }
  pure s

/-- Stored-pointer address ranges, non-resident ranges, and buffer views for the finder. -/
structure Stored where
  gpu : Array (Int × Int × Nat × Int) := #[]
  nonres : Array (Int × Int) := #[]
  views : Std.HashMap Nat (Nat × Nat) := {}
  holders : Std.HashSet Nat := {}

def stored (case : Json) (s : Setup) : E Stored := do
  let id (k : Nat) := s.caseIds.getD k 0
  let num (j : Json) (i : Nat) : E Int := liftExcept ((j.getArrVal? i) >>= (·.getInt?))
  let mut st : Stored := {}
  for g in jArr case "gpu_addresses" do
    st := { st with gpu := st.gpu.push (← num g 0, ← num g 1, id (← num g 2).toNat, ← num g 3) }
  for r in jArr case "non_resident" do
    st := { st with nonres := st.nonres.push (← num r 0, ← num r 1) }
  for a in ← arr case "allocs" do
    let some v := (a.getObjValAs? (Array Nat) "view").toOption | continue
    let (some h, some at_) := (v[0]?, v[1]?) | unsupported "a view without its holder"
    st := { st with views := st.views.insert (id (← nat a "id")) (id h, at_), holders := st.holders.insert (id h) }
  pure st

/-- The pointer GPU address `p` lies at, if any. -/
def Stored.at? (st : Stored) (p : Int) : Option Ptr :=
  (st.gpu.find? fun (lo, hi, _, _) => lo ≤ p && p < hi).map fun (lo, _, id, start) => ⟨id, p - lo - start⟩

private def parseTexEntry (s : Setup) (e : Json) (alloc idx : Nat) : E AIRLean.Check.Texture.Tex := do
  let mut t : AIRLean.Check.Texture.Tex :=
    { alloc, idx, name := jStr e "name" s!"texture({idx})", bound := jBool e "bound", described := jBool e "described",
      type := jNat e "type", fmt := jNat e "pixel_format",
      size := #[jNat e "width", jNat e "height", jNat e "depth"], mips := jNat e "mipmap_levels" 1,
      slices := jNat e "array_length" 1, samples := jNat e "sample_count" 1 }
  if let .ok bk@(.obj _) := e.getObjVal? "back" then
    let bad {α : Type} : E α := unsupported s!"{t.name}: its backing"
    let (k, off, bpr) := (← nat bk "alloc", ← nat bk "offset", ← nat bk "bytes_per_row")
    let (some id, some f, some data) := (s.caseIds.get? k, AIRLean.Check.Texture.format? t.fmt, s.init.get? k) | bad
    if t.size[0]! == 0 || t.size[1]! == 0 || bpr == 0 then bad
    let span := (t.size[1]! - 1) * bpr + t.size[0]! * f.bpp
    let some a := s.mem.get? id | bad
    if off + span > data.size then bad
    t := { t with back := some (⟨a.as, id, off⟩, bpr, data.extract off (off + span)) }
  pure t

/-- Texture arguments (`texture.setup`, case key `texture_args`), including bindless `slot` entries. -/
def setupTextures (case : Json) (L : Layout) (kfn : Function) (ki : KernelInfo) (s : Setup)
    (args : Array Arg) : E (Setup × Array Arg) := do
  let (params, es) := (kfn.params.toArray, jArr case "texture_args")
  let mut (s, args) := (s, args)
  for ka in ki.args do
    if ka.kind != .texture then continue
    let some e := es.find? fun e => jNat? e "arg" == some ka.index
      | unsupported s!"texture argument {ka.name} without its case entry"
    let some p := params[ka.index]? | unsupported "kernel argument index"
    let .ptr _ as := L.resolve p.ty | unsupported s!"texture argument {ka.name} of a non-pointer type"
    let idx := ka.location.getD 0
    let (s', h) := newAlloc s (.buffer idx) as 0 (some .empty) (name := s!"texture({idx})")
    s := s'; args := args.set! ka.index (.val (.ptr as h))
    let t ← parseTexEntry s e h.alloc idx
    s := { s with tex := s.tex.push t }
  -- Bindless texture handles patched into argument-buffer slots (`"slot": [holderAlloc, byteOffset]`).
  for e in es do
    let some sl := (e.getObjValAs? (Array Nat) "slot").toOption | continue
    let (some h, some pos) := (sl[0]?, sl[1]?) | continue
    let some hid := s.caseIds.get? h | continue
    let some a := s.mem.get? hid | continue
    if pos + 8 > a.data.size then continue
    let idx := (jNat? e "index").getD s.tex.size
    let (s', q) := newAlloc s (.buffer idx) 1 0 (some .empty) (name := s!"bindless_texture({idx})")
    let some addr := q.toAddr? | continue
    let a' := a.put pos (putLE ⟨Array.replicate 8 0⟩ 0 addr 8) (a.state.extract pos (pos + 8)) 8
    s := { s' with mem := { allocs := s'.mem.allocs.set! (hid - firstId) a' }, init := s'.init.insert h a'.data }
    let t ← parseTexEntry s e q.alloc idx
    s := { s with tex := s.tex.push t }
  pure (s, args)

/-- Fresh threadgroup memory: zero bytes, uninitialised for `tgAllocs` and initialised for `ibAllocs`. -/
def freshTg (s : Setup) (m : Mem) : R Mem := do
  let m ← s.tgAllocs.foldlM (fun m id =>
    Concrete.setBytes m (id - firstId) (fun d => zeros d.size) (fun st => zeros st.size) (some true)) m
  s.ibAllocs.foldlM (fun m id =>
    Concrete.setBytes m (id - firstId) (fun d => zeros d.size) (fun st => ⟨Array.replicate st.size stInit⟩) (some true)) m

def coords (d : Dim3) : Json := Json.arr #[d.x, d.y, d.z]

abbrev Th := GroupEval.Th Concrete.Priv
abbrev GSt := Group.St Th Mem

def thread (t : Thread) (j : Nat) : Th := { t, pm := { base := 2 ^ 23 + Concrete.privMax * j } }

private def runTgAux : Nat → (Th → Group.Yield Th Mem) → GSt → Except (Group.Stopped Th Mem) (GSt × Bool)
  | 0, _, st => .error (.fault st.tg none 0 .budget, st)
  | fuel + 1, nx, st => match Group.move nx Concrete.bytes { st with log := #[] } [] with
    | .ok (.step st _) => runTgAux fuel nx st | .ok (.stop st b) => .ok (st, b) | .error e => .error e

def runTg (nx : Th → Group.Yield Th Mem) (st : GSt) : Except (Group.Stopped Th Mem) (GSt × Bool) :=
  runTgAux 100000000 nx st

structure Parked where
  st : GSt
  tgMem : Array (Nat × Alloc)
  idx : Nat

def traceLimit : Nat := 100000

structure Grid where
  m : Mem
  shape : Array (Dim3 × Dim3) := #[]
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

def faultOf (st : GSt) (j : Option Nat) (f : Fault) : Fault :=
  (j.bind (st.ths[·]?)).elim f (GroupEval.faultAt · f)

private def tgSummary {α : Type} (ths : Array α) (of : α → Th) : Nat × UInt8 × Bool :=
  ths.foldl (fun (st, ns, ina) x => let th := of x; (st + th.t.steps, ns ||| th.t.notes, ina || !th.inactive.isEmpty)) (0, 0, false)

private def inexactJson (notes : UInt8) (inactive : Bool) (uncomputed : Bool := false) (uninit : Bool := false) : Json :=
  Json.arr (#[(notes &&& noteUndef != 0, "undef"), (notes &&& noteApprox != 0, "approx"),
    (inactive, "inactive-lane"), (uncomputed, "collective"), (uninit, "uninit")].filterMap fun (b, w) =>
      if b then some (Json.str w) else none)

/-- A spinner's poll: where, the bytes it read, the line. -/
def spinOf {α M : Type} : Group.Yield α M → Option (Group.Loc × ByteArray × Nat)
  | .spin l v line _ => some (l, v, line)
  | _ => none

/-- Threadgroup `idx` ran to its end. -/
def Grid.finish (g : Grid) (idx : Nat) (st : GSt) : Grid :=
  let ths := st.ths.map (·.state)
  let (steps, notes, inactive) := tgSummary ths id
  { g with m := st.mem, total := g.total + steps, perTg := g.perTg.set! idx steps,
           notes := g.notes ||| notes, inactive := g.inactive || inactive,
           uncomputed := g.uncomputed || ths.any (!·.approx.isEmpty),
           uninit := g.uninit || ths.any (!·.uninit.isEmpty) }

/-- An event of threadgroup `idx` as `[tg, thread, kind, region, offset, read, wrote, line]`. -/
def Grid.event (g : Grid) (m : Mem) (idx : Nat) (e : Group.Event) : Json :=
  let (c, tsz) := g.shape.getD idx (⟨0, 0, 0⟩, ⟨1, 1, 1⟩)
  let lid (t : Nat) : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
  let bar := e.kind == .barrier
  Json.arr #[coords c, jOpt (fun t => coords (lid t)) e.thread, e.kind.str,
    if bar then Json.null else ((m.get? e.loc.alloc).map (·.name)).getD s!"#{e.loc.alloc}",
    if bar then Json.null else e.loc.off, Group.hex e.read, Group.hex e.wrote, e.line]

/-- Move the events of `st` (threadgroup `idx`) to the output. -/
def Grid.takeTrace (g : Grid) (idx : Nat) (st : GSt) : Grid × GSt :=
  let evs := st.trace.map (g.event st.mem idx)
  ({ g with events := g.events ++ evs, evLeft := g.evLeft - evs.size }, { st with trace := #[] })

/-- The memory, taken out of `g` so that a run updates it in place. -/
def Grid.take (g : Grid) : Mem × Grid := (g.m, { g with m := {} })

/-- Run threadgroup `idx` from `st` to its end, or park it. -/
def Grid.run (nx : Th → Group.Yield Th Mem) (tgAllocs : Array Nat) (g : Grid) (idx : Nat) (st : GSt) : E Grid :=
  match runTg nx { st with traceCap := g.evLeft } with
  | .ok (st, true) => let (g, st) := g.takeTrace idx st; pure (g.finish idx st)
  | .ok (st, false) =>
    let (g, st) := g.takeTrace idx st
    pure { g with m := st.mem, parked := g.parked.push ⟨{ st with mem := {} }, stash tgAllocs st.mem, idx⟩ }
  | .error (.fault _ j line f, st) => faulted (faultOf st j f) line
  | .error (.badChoice .., _) => unsupported "scheduler: bad choice"

private def Grid.resumeAux : Nat → (Th → Group.Yield Th Mem) → Array Nat → Grid → E Grid
  | 0, _, _, _ => unsupported "parked threadgroup resume limit exceeded"
  | fuel + 1, nx, tgAllocs, g => do
    let mut (g, progress) := (g, false)
    for p in g.parked do
      unless p.st.ths.any (·.woken Concrete.bytes (restore g.m p.tgMem)) do continue
      progress := true
      let (m, g') := g.take
      g ← { g' with parked := g'.parked.filter (·.idx != p.idx) }.run nx tgAllocs p.idx { p.st with mem := restore m p.tgMem, cur := 0 }
    if progress then g.resumeAux fuel nx tgAllocs else pure g

/-- Resume parked threadgroups whose polled bytes changed, until none does. -/
def Grid.resume (nx : Th → Group.Yield Th Mem) (tgAllocs : Array Nat) (g : Grid) : E Grid :=
  g.resumeAux 1000000 nx tgAllocs

/-- Run a still-parked threadgroup's spinners for `spinBudget` more steps without counting polls. -/
def Grid.finishStuck (nx : Th → Group.Yield Th Mem) (g : Grid) (p : Parked) : E Grid := do
  let (m, g) := g.take
  let ths := p.st.ths.map fun
    | .spin _ _ _ th => nx { th with spinOff := true, stepCap := some (th.t.steps + GroupEval.spinBudget) }
    | y => y
  let lineOf (y : Group.Yield Th Mem) := (spinOf y).map (·.2.2)
  match runTg nx { p.st with mem := restore m p.tgMem, ths, cur := 0, traceCap := g.evLeft } with
  | .ok (st, true) => let (g, st) := g.takeTrace p.idx st; pure (g.finish p.idx st)
  | .ok (_, false) => unsupported "a spin-wait after the spinning threads were given up"
  | .error (.fault _ j _ .budget, _) =>
    let line := ((p.st.ths[j.getD 0]?.bind lineOf) <|> p.st.ths.findSome? lineOf).getD 0
    stop (statusJson "unsupported" s!"a spin-wait (line {line}) that nothing in the dispatch releases"
      [("fault", Json.mkObj [("kind", "nonterminating"), ("line", line)])])
  | .error (.fault _ j line f, st) => faulted (faultOf st j f) line
  | .error (.badChoice .., _) => unsupported "scheduler: bad choice"

/-- The interpreter's name of each `alloca` by line (`FnCompiler.c_alloca`). -/
def allocaNames (mod : Module) : Std.HashMap Nat String := Id.run do
  let mut m := {}
  for f in mod.functions do
    for b in f.blocks do
      for i in b.instrs do
        if let .alloca ty _ _ := i.op then
          m := m.insert i.line s!"alloca %{i.res.getD ""} ({AIRLean.IR.Dump.ty ty}) in {f.name}"
  return m

/-- A finding in the `leandiff` result format (`kind tier line thread other_thread fact`) plus `extra`. -/
def findingJson (names : Std.HashMap Nat String) (info : Std.HashMap Nat Finder.AInfo)
    (allocas : Std.HashMap Nat String) (ovf : Array String) (f : Finder.Fnd)
    (tex : Array AIRLean.Check.Texture.Tex := #[]) : Json :=
  let name (a : Nat) := (names.get? a).getD s!"allocation {a}"
  let allocName (a : Nat) (al : Option Nat) (afterRet : Bool := false) :=
    match al with
    | some l => (allocas.get? l).getD s!"alloca at line {l}" ++ (if afterRet then " (after return)" else "")
    | none => name a
  let allocSize (a : Nat) (al : Option Nat) (sz : Nat) :=
    if al.isSome then sz else ((info.get? a).map (·.size)).getD 0
  let wit (tg lid : Dim3) := Json.arr #[coords tg, coords lid]
  let abase (a : Nat) : Nat := if f.allocaLine.isSome then 0 else ((info.get? a).map (·.abase)).getD 0
  let ruleOnly := ["gep-roundtrip", "barrier-divergence", "simdgroup-barrier-divergence", "race-texture"]
  let fact : List (String × Json) :=
    if f.rule.isEmpty then []
    else if f.race.isSome || ruleOnly.contains f.rule then [("rule", f.rule)]
    else if f.rule == "misaligned" then
      [("offset", f.offset + (((f.alloc.map abase).getD 0 : Nat) : Int)), ("rule", f.rule)]
    else match f.alloc with
    | some a =>
      [("alloc", allocName a f.allocaLine f.afterReturn), ("size", allocSize a f.allocaLine f.allocaSize),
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
      | some o => if f.rule == "stale-tensor-use" then use ++ [("offset", (o.off : Json)), ("bytes", (o.bytes : Json))] else use
      | none => use
  Json.mkObj [("kind", f.kind), ("tier", if f.definite then "definite" else "suspect"),
    ("line", f.line), ("thread", wit f.tg f.lid),
    ("other_thread", jOpt (fun (tg, lid) => wit tg lid) f.other),
    ("fact", Json.mkObj fact),
    ("extra", Json.mkObj [("origin_line", f.originLine), ("zero", f.originZero), ("use_line", f.useLine),
      ("ovf_msg", jOptStr (f.ovf.bind (ovf[·]?))),
      ("taint_fallback", match f.definite, f.mw with
        | false, some 1 => "allocation" | false, some 2 => "all" | _, _ => Json.null),
      ("count", f.count), ("sizes", jNatArr f.sizes),
      ("gep_line", f.gepLine), ("low_line", f.lowLine), ("approximate", f.approx), ("align", f.align), ("elem_aligned", f.elemAligned),
      ("note", f.note), ("alloc", jOpt (fun a => allocName a f.allocaLine) f.alloc),
      ("abase", (f.alloc.map abase).getD 0),
      ("race", jOpt (fun i => Json.mkObj [("tmpl", i.tmpl.name), ("write", i.write), ("atomic", i.atomic),
          ("rwrite", i.rwrite), ("ratomic", i.ratomic),
          ("access_kind", if i.rwrite && i.write then "WAW" else if i.rwrite then "RAW" else "WAR"),
          ("other_line", i.rline), ("sync_note", i.syncNote), ("aread", i.aread), ("relaxed", i.relaxed),
          ("benign", i.benign), ("alloc", name i.alloc), ("size", allocSize i.alloc none 0),
          ("word_offset", i.wordOff), ("suffix", i.suffix.name),
          ("use", match i.suffix with | .use w (some a) _ => s!"{w} to {name a}" | .use w none _ => w | _ => ""),
          ("use_line", match i.suffix with | .use _ _ l => l | _ => 0)]) f.race),
      ("offset", f.offset), ("bytes", f.bytes), ("lines", jNatArr f.lines),
      ("origin", jOpt (fun o => Json.mkObj [("alloc", allocName o.alloc o.allocaLine), ("offset", o.off),
          ("bytes", o.bytes), ("size", allocSize o.alloc o.allocaLine o.allocaSize)]) f.origin),
      ("texture", jOpt (fun (k, coord, lod, sl) =>
          let tidx := ((tex[k]?).map (·.idx)).getD k
          Json.mkObj [("index", tidx), ("coord", jNatArr coord.toList),
            ("lod", lod), ("slice", sl)]) f.texture)])]

/-- Raw GPU address finding (`Finder.rawAcc`): adjusts `fact` and `extra` of `findingJson`. -/
def rawJson (st : Stored) (j : Json) (f : Finder.Fnd) : Json :=
  let (write, exact) := f.raw.getD (false, false)
  let fact : List (String × Json) :=
    match f.kind, st.nonres.find? fun (lo, hi) => lo ≤ f.offset && f.offset < hi with
    | "non-resident", some (lo, _) => [("offset", f.offset - lo), ("bytes", f.bytes)]
    | _, _ => [("bytes", f.bytes)]
  let extra := (((j.getObjValD "extra").setObjVal! "raw" (Json.arr #[write, exact])).setObjVal!
    "offset" f.offset).setObjVal! "bytes" f.bytes
  (j.setObjVal! "fact" (Json.mkObj fact)).setObjVal! "extra" extra

private def valueAnyAux : Nat → (Value → Bool) → (String → Bool) → Value → Bool
  | 0, _, _, _ => true
  | fuel + 1, leaf, castHit, v =>
    let go := valueAnyAux fuel leaf castHit
    if leaf v then true else match v with
    | .cexpr _ (.cast op x) => castHit op || go x
    | .cexpr _ (.gep _ _ b idx) => go b || idx.any go
    | .cexpr _ (.bin _ _ a b) | .cexpr _ (.icmp _ a b) | .cexpr _ (.fcmp _ a b) => go a || go b
    | .cexpr _ (.select x a b) => go x || go a || go b
    | .agg _ es => es.any go
    | _ => false

/-- Does `v` hold a `ptrtoint` constant expression? -/
def hasPtrToInt (v : Value) : Bool := valueAnyAux 10000 (fun _ => false) (· == "ptrtoint") v

/-- Does a constant hold `undef` or `poison`? -/
def hasUndef (v : Value) : Bool :=
  valueAnyAux 10000 (fun | .undef _ | .poison _ => true | _ => false) (fun _ => false) v

/-- Lines of instructions with a `ptrtoint` constant operand; `none` when one is unsupported. -/
def ptrLines (mod : Module) : Option (Std.HashSet Nat) := Id.run do
  let rec addr : Value → Bool
    | .global n _ => (mod.globals.find? (·.name == n)).isSome
    | .cexpr _ (.gep _ _ b idx) => addr b && !idx.any hasPtrToInt
    | .cexpr _ (.cast op v) => (op == "bitcast" || op == "addrspacecast") && addr v
    | _ => false
  let isPtrInt : Value → Bool | .cexpr (.int _) (.cast "ptrtoint" v) => addr v | _ => false
  if mod.globals.any fun g => g.init.any hasPtrToInt then return none
  let mut out : Std.HashSet Nat := {}
  for f in mod.functions do
    for b in f.blocks do
      for i in b.instrs do
        let ops : List Value := match i.op with
          | .bin op a b' => if [.add, .sub, .and, .or, .xor, .shl, .lshr, .ashr].contains op then [a, b'] else []
          | .icmp _ a b' => [a, b']
          | .cast op v _ => if [.trunc, .zext, .sext, .inttoptr, .bitcast].contains op then [v] else []
          | _ => []
        let all : List Value := match i.op with
          | .bin _ a b' | .icmp _ a b' | .fcmp _ a b' | .store a b' _ | .shufflevector a b' _
          | .insertvalue a b' _ | .atomicrmw _ a b' _ => [a, b']
          | .fneg a | .freeze a | .cast _ a _ | .load _ a _ | .extractelement a _
          | .extractvalue a _ | .condbr a _ _ | .switch a _ _ => [a]
          | .select x a b' | .insertelement x a b' | .cmpxchg x a b' _ _ _ => [x, a, b']
          | .phi inc => inc.map (·.1)
          | .gep _ b' idx => b' :: idx
          | .alloca _ c _ | .ret c => c.toList
          | .call _ _ as _ => as
          | _ => []
        if !all.any hasPtrToInt then continue
        if ops.any isPtrInt && (all.filter hasPtrToInt).all isPtrInt then out := out.insert i.line
        else return none
  return some out

def readOnlyName (n : String) : Bool :=
  let sep (c : Char) := c == '.' || c == '_'
  let cs := n.toList.toArray
  (List.range cs.size).any fun i =>
    cs.size ≥ i + 4 && String.ofList (cs.extract i (i + 4)).toList == "load" &&
      (i == 0 || sep cs[i - 1]!) && (i + 4 == cs.size || sep cs[i + 4]!)

def texReadName (n : String) : Bool :=
  let r := (n.drop 4).toString
  n.startsWith "air." &&
    (["read_texture", "sample_texture", "gather_texture", "is_null_texture", "fence_texture"].any (fun (x : String) => r.startsWith x) ||
     (r.startsWith "get_" &&
      let w := (r.drop 4).toString
      (List.range w.length).any fun k => k ≥ 1 && ((w.drop k).toString.startsWith "_texture") && ((w.take k).toString.all fun c => c.isAlphanum || c == '_')))

/-- Write roots of kernel `f` (`loops._written`), or `none` if unknown. -/
def writtenRoots (mod : Module) (gv : String → Option Val) (f : Function) : Option (Array Finder.WRoot) := do
  let fi ← Shadow.FnInfo.build f
  let mut defs : Std.HashMap String Instr := {}
  for b in f.blocks do for i in b.instrs do if let some n := i.res then defs := defs.insert n i
  let constRoot : Value → Option Nat
    | .global n _ | .cexpr _ (.gep _ _ (.global n _) _) | .cexpr _ (.cast _ (.global n _)) =>
      match gv n with | some (.ptr _ q) => some q.alloc | _ => none
    | .null _ | .undef _ | .poison _ | .zero _ => some 0
    | _ => none
  let roots (v : Value) : Option (Array Finder.WRoot) := Id.run do
    let mut (out, seen, stack, fuel) : Array Finder.WRoot × Std.HashSet String × List Value × Nat := (#[], {}, [v], defs.size + 1024)
    while fuel > 0 do
      fuel := fuel - 1
      match stack with
      | [] => return some out
      | x :: rest =>
        stack := rest
        match x with
        | .local n _ =>
          match (defs.get? n).bind fun ins => if ins.op matches .alloca .. then none else some ins with
          | none =>
            let some r := fi.regs.get? n | return none
            out := out.push (.reg (r + 1))
          | some ins => if !seen.contains n then
            match ins.op with
            | .gep _ b _ | .cast .bitcast b _ | .cast .addrspacecast b _ => stack := b :: stack
            | .select _ a b => stack := a :: b :: stack
            | .phi inc => stack := inc.map (·.1) ++ stack
            | _ => return none
            seen := seen.insert n
        | c => match constRoot c with | some a => out := out.push (.alloc a) | none => return none
    return none
  let mut out : Array Finder.WRoot := #[]
  for b in f.blocks do
    for i in b.instrs do
      let ptrs : List Value ← match i.op with
        | .store _ p _ | .atomicrmw _ p _ _ | .cmpxchg p _ _ _ _ _ => pure [p]
        | .call name _ args _ =>
          if (mod.function? name).any (!·.isDecl) || name == Parse.indirectCallee then none
          else match AIRLean.IR.Lower.classifyIntrinsic name with
            | .lifetime _ => pure []
            | .memOp _ => pure (args.take 1)
            | _ =>
              if name.startsWith "llvm.lifetime" || name.startsWith "llvm.experimental.noalias" ||
                 name.startsWith "air.get_imageblock_" || readOnlyName name || texReadName name then pure []
              else pure (args.filter fun a => AIRLean.IR.Lower.valueTy a matches .ptr ..)
        | _ => pure []
      for p in ptrs do out := out ++ (← roots p)
  return out

def volatileLines (f : Function) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for b in f.blocks do for i in b.instrs do
    if i.op matches .load .. && i.flags.contains "volatile" then out := out.insert i.line
  return out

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

structure Case where
  case : Json
  info : Json := .null
  mod : Module
  kernel : String
  L : Layout
  ops : Ops Concrete.Priv
  s : Setup
  args : Array Arg
  gv : String → Option Val
  prog : Prog
  rules : Array (Array ApproxRules.ARule)
  ftz : Bool
  nax : Bool := false
  naxCoopVerified : Bool := false
  naxConvVerified : Bool := false
  needRcp : Bool
  cap : Nat
  cd : GroupEval.Codec
  ptrConst : Bool
  prep : Prepared
  rcp? : Option ByteArray := none
  math? : Option MathTab.Tab := none
  draw : Render.DrawCtx := {}

/-- Plan post-first GEP indices into constant offset + `(reg, stride)` terms. -/
def gepTerms (L : Layout) (t : Ty) (idx : List Opnd) : Option (Int × List (Opnd × Nat)) := do
  let arr := idx.toArray
  if !arr.all (fun | .const (.int w _) => Concrete.okW w | .reg _ => true | _ => false) then none
  let constIdx (pos : Nat) := match arr[pos]? with | some (.const (.int w b)) => some ((b &&& mask w).toNat : Int) | _ => none
  let (steps, _) ← (AIRLean.IR.EvalDomain.planGepRest L layoutFuel arr.size t 0 constIdx).toOption
  let (c, rs) ← steps.foldlM (init := ((0 : Int), (#[] : Array (Opnd × Nat)))) fun (c, rs) (pos, st) =>
    match st with
    | .structField off => some (c + off, rs)
    | .baseStride s | .seqStride s => match arr[pos]? with
      | some (.const (.int w b)) => some (c + sextIdx w b * s, rs)
      | some x@(.reg _) => some (c, rs.push (x, s))
      | _ => none
  some (c, rs.toList)

/-- Flatten struct/nested GEPs into nested byte arrays so steps skip struct layout lookup. -/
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
        if !((strides.zip (strides.drop 1)).all fun (x, y) => y != 0 && x % y == 0) then none
        let ty := (strides.zip (strides.drop 1)).reverse.foldl (fun t (x, y) => Ty.arr (x / y) t) (Ty.arr strides.getLast! (.int 8))
        some (.gep ty fl b ((#[i0] ++ rs.toArray.map (·.1)).push (.const (.int 64 (intBits 64 c)))) pz)
      match flat with | some op => { i with op } | none => i
    | _ => i } }

structure LruCache (κ α : Type) [BEq κ] [Hashable κ] where
  map : Std.HashMap κ (Nat × α) := {}
  clock : Nat := 0

def LruCache.empty {κ α : Type} [BEq κ] [Hashable κ] : LruCache κ α := {}

instance {κ α : Type} [BEq κ] [Hashable κ] : Nonempty (LruCache κ α) := ⟨{}⟩

private def lruCap : Nat := 256

private def lruGet {κ α : Type} [BEq κ] [Hashable κ] (mtx : Std.Mutex (LruCache κ α)) (key : κ) : IO (Option α) :=
  mtx.atomically do
    modifyGet fun c =>
      match c.map.get? key with
      | none => (none, c)
      | some (_, v) =>
        let clk := c.clock + 1
        (some v, { map := c.map.insert key (clk, v), clock := clk })

private def lruPut {κ α : Type} [BEq κ] [Hashable κ] (mtx : Std.Mutex (LruCache κ α)) (key : κ) (val : α) : IO Unit :=
  mtx.atomically do
    modify fun c =>
      let clk := c.clock + 1
      let m :=
        if c.map.contains key || c.map.size < lruCap then c.map
        else
          match c.map.fold (init := (none : Option (κ × Nat))) fun best k (t, _) =>
            match best with
            | none => some (k, t)
            | some (_, bt) => if t < bt then some (k, t) else best
          with
          | some (evKey, _) => c.map.erase evKey
          | none => c.map
      { map := m.insert key (clk, val), clock := clk }

abbrev AirKey := String × String

/-- Canonical SHA-256 fingerprint of `s.globals`, function constants, and multi-fill pattern. -/
def globalsFingerprint (globals : Std.HashMap String Val) (fcs : Json) (fill : String) : String :=
  let entries := (globals.toArray.qsort fun a b => a.1 < b.1).map fun (k, v) =>
    match v with | .ptr as p => s!"{k}:p{as}:{p.alloc}:{p.off}" | _ => s!"{k}:{reprStr v}"
  sha256Hex s!"{String.intercalate ";" entries.toList}|{fcs.compress}|{fill}".toUTF8

/-- Content digest of a `MathTab.Tab` covering `hasExp2`, `tableFtz`, `raw`, and `exp2T`. -/
def mathTabDigest (t : MathTab.Tab) : Bool × Bool × UInt64 × UInt64 := Id.run do
  let mut h1 : UInt64 := 0xcbf29ce484222325
  let mut h2 : UInt64 := 0x84222325cbf29ce4
  let flags : UInt64 := (if t.hasExp2 then 1 else 0) ||| (if t.tableFtz then 2 else 0)
  h1 := (h1 ^^^ flags) * 0x100000001b3
  h2 := (h2 + flags + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  h1 := (h1 ^^^ t.raw.size.toUInt64) * 0x100000001b3
  h2 := (h2 + t.raw.size.toUInt64 + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  for i in [0:t.raw.size] do
    let x := (t.raw[i]!).toUInt64
    h1 := (h1 ^^^ x) * 0x100000001b3
    h2 := (h2 ^^^ (x <<< ((i &&& 7) * 8).toUInt64)) * 0x9e3779b97f4a7c15 + 1
  h1 := (h1 ^^^ t.exp2T.size.toUInt64) * 0x100000001b3
  h2 := (h2 + t.exp2T.size.toUInt64 + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  for i in [0:t.exp2T.size] do
    let x := (t.exp2T[i]!).toUInt64
    h1 := (h1 ^^^ x) * 0x100000001b3
    h2 := (h2 ^^^ (x <<< ((i &&& 7) * 8).toUInt64)) * 0x9e3779b97f4a7c15 + 1
  return (t.hasExp2, t.tableFtz, h1, h2)

abbrev PrepKey := AirKey × Bool × Option String × Option (Bool × Bool × UInt64 × UInt64) × String

/-- Locally-scoped thread-safe LRU cache handle for parsed AIR modules and `Prepared` bundles. -/
structure EvalCache where
  air  : Std.Mutex (LruCache AirKey Module)
  prep : Std.Mutex (LruCache PrepKey Prepared)

def EvalCache.new : IO EvalCache := do
  pure {
    air  := ← Std.Mutex.new LruCache.empty
    prep := ← Std.Mutex.new LruCache.empty
  }

/-- Parse what `kernel` uses of AIR file `path` (`Kernel.parseKernel`), optionally cached in `cache?`. -/
def parseAir (path : System.FilePath) (kernel : String) (cache? : Option EvalCache := none) : E (AirKey × Module) := do
  let bytes ← IO.FS.readBinFile path
  let key : AirKey := (sha256Hex bytes, kernel)
  if let some c := cache? then
    if let some m := ← lruGet c.air key then return (key, m)
  match Kernel.parseKernel bytes kernel with
  | .ok m =>
    if let some c := cache? then lruPut c.air key m
    pure (key, m)
  | .error e => unsupported s!"parse error at line {e.line}: {e.msg}"

/-- Read a launch directory (`launch.json` via `Rec.FinderCase`) or case directory (`case.json`). -/
def readCase (dir : System.FilePath) (cache? : Option EvalCache := none) : E (Json × Files × Module × Json × AirKey) := do
  if ← (dir / "launch.json").pathExists then
    let run ← liftExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
    let (key, mod) ← parseAir (dir / (← str run "air")) (← str run "kernel") cache?
    match ← (AIRLean.Rec.FinderCase.build dir mod).toBaseIO with
    | .ok (.ok (c, fs, info)) =>
      let files : Files := fun k => match fs.find? (·.1 == k) with
        | some (_, b) => pure b | none => stop (errJson s!"no case file {k}")
      return (c, files, mod, info, key)
    | .ok (.error e) => unsupported s!"case: {e}"
    | .error e => stop (errJson s!"cannot read the launch: {e}")
  let case ← liftExcept (Json.parse (← IO.FS.readFile (dir / "case.json")))
  let (key, mod) ← parseAir (dir / (← str case "air")) (← str case "kernel") cache?
  pure (case, fun k => IO.FS.readBinFile (dir / k), mod, .null, key)

/-- Build concrete + fast-div + math-table + texture-sampler + raytracing `Ops`. -/
def makeOps (mod : Module) (L : Layout) (ftz : Bool) (rcp? : Option ByteArray) (math? : Option MathTab.Tab) :
    Ops Concrete.Priv :=
  let ops := FastGep.ops L ftz
  let ops := match rcp? with
    | some t => { ops with fbin := fun op fl k x y => match op, x, y with
        | .fdiv, .flt _ a, .flt _ b =>
          let isFast := match fl with | [] => false | f :: rest => f == FastDiv.fastFlag || rest.contains FastDiv.fastFlag
          if isFast then pure (.flt k (FastDiv.fdiv t a b)) else ops.fbin op fl k x y
        | _, _, _ => ops.fbin op fl k x y }
    | none => ops
  let ops := match math? with | some t => MathTab.ops t ftz ops | none => ops
  Render.renderOps (Raytracing.rtOps (fun ty => Eval.build mod zeroLeaf 32 ty) (AIRLean.Check.Texture.samplerOps ops))

/-- Compile, flatten GEPs, attach approximation rules, and mark math-table ops. -/
def prepareProg (L : Layout) (ops : Ops Concrete.Priv) (mod : Module) (gv : String → Option Val)
    (ftz : Bool) (rcp? : Option ByteArray) (math? : Option MathTab.Tab)
    (checkNeedRcp : Bool := false) : Prog × Array (Array ApproxRules.ARule) × Bool :=
  let prog0 := flatGeps L (Eval.prepare ops mod gv)
  let needRcp := checkNeedRcp && ftz && rcp?.isNone && (ApproxRules.withRules prog0 true).1.fns.any fun f =>
    f.code.any fun i => match i.op with | .fbin .fdiv fl .. => fl.contains FastDiv.fastFlag | _ => false
  let (prog0, rules) := ApproxRules.withRules prog0 (ftz && rcp?.isSome)
  (match math? with | some t => MathTab.markProg ftz prog0 t.hasExp2 t.tableFtz | none => prog0, rules, needRcp)

private def drawCtxOf (case : Json) (files : Files) : E Render.DrawCtx := do
  let ro := (jGet? case "render").getD (.obj {})
  let optNat (k : String) (d : Nat) : Nat := ((jNat? case k).orElse fun () => jNat? ro k).getD d
  let optInt (k : String) (d : Int) : Int := ((jInt? case k).orElse fun () => jInt? ro k).getD d
  let drawKind := ((jStr? case "draw_kind").orElse fun () => jStr? ro "draw_kind").getD ""
  let indexed := drawKind == "indexed"
  let vertexIdTainted := jBool case "vertex_id_tainted" || jBool ro "vertex_id_tainted"
  let ib? ← match (jGet? case "index_buffer").orElse fun () => jGet? ro "index_buffer" with
    | some ib@(.obj _) =>
      let valid := jBool ib "data_valid"
      let clamp (bs : ByteArray) : ByteArray :=
        match jNat? ib "length" with
        | some len => bs.extract 0 (min bs.size len)
        | none => bs
      match jStr? ib "data" with
      | some b64 => match AIRLean.Rec.Codec.base64 b64 with
        | .ok bs => pure (some (clamp bs, valid))
        | .error _ => pure none
      | none => match jStr? ib "file" with
        | some f =>
          let bs ← files f
          pure (some (clamp bs, valid))
        | none => pure none
    | _ => pure none
  pure {
    indexed,
    vertexStart := optNat "vertex_start" 0,
    baseVertex := optInt "base_vertex" 0,
    baseInstance := optNat "base_instance" 0,
    indexType := optNat "index_type" 1,
    indexBuf? := ib?,
    vertexIdTainted := vertexIdTainted || (indexed && !(ib?.any (·.2)))
  }

def loadCore (case : Json) (files : Files) (mod : Module) (info : Json) (airSha256 : String)
    (rcp? : Option ByteArray := none) (math? : Option MathTab.Tab := none)
    (allowAutoSparse : Bool := false) (cache? : Option EvalCache := none) : E Case := do
  let (kernel, opts) := (← str case "kernel", ← fld case "options")
  let (ftz, nax) := (← liftExcept (reqBool opts "ftz"), jBool opts "nax")
  let (naxCoopVerified, naxConvVerified) := (nax && jBool opts "nax_coop_verified", nax && jBool opts "nax_conv2d_verified")
  let L := Layout.ofModule mod
  let ops := makeOps mod L ftz rcp? math?
  let some kfn := mod.function? kernel | unsupported s!"kernel {kernel} not defined"
  let some ki := mod.kernels.find? (·.name == kernel) | unsupported s!"kernel {kernel} not in !air.kernel"
  let (fcs, fill) := (← fld case "function_constants", jStr case "fill")
  let autoSparse := allowAutoSparse && jBool case "findings_only" && jBool case "no_memory" &&
    jNat case "tg_threads" 1 ≤ 1 &&
    (jGet? case "diffexec").isNone && (jGet? case "access").isNone && !RaceDet.usesAtomics mod
  let pinned := if autoSparse then pinnedCaseAllocs case else {}
  let draw ← drawCtxOf case files
  let s ← setupGlobals mod L ops fcs {} fill
  let (s, args) ← setupArgs files case mod L kfn ki s autoSparse pinned
  let s ← setupResources files case s autoSparse pinned >>= writeSlots case
  let (s, args) ← setupTextures case L kfn ki { s with generated := jBool info "generated" } args
  let s := if jBool case "no_memory" then { s with init := {} } else s
  let gv (n : String) : Option Val :=
    s.globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 ⟨Eval.unlinkedFnAlloc, 0⟩) else none)
  let prepKey : PrepKey := ((airSha256, kernel), ftz, rcp?.map sha256Hex, math?.map mathTabDigest,
    globalsFingerprint s.globals fcs fill)
  let cachedPrep? ← match cache?, airSha256.isEmpty with
    | some c, false => lruGet c.prep prepKey
    | _, _ => pure none
  let prep ← match cachedPrep? with
    | some p => pure p
    | none =>
      let (prog0, rules, needRcp) := prepareProg L ops mod gv ftz rcp? math? true
      let ptrConst := Kernel.ptrtointConst mod
      let mp := Monitor.MProg.build mod
      let (flags, unsure) := RaceDet.flagReads mod
      let p : Prepared := {
        L, prog := prog0, rules, needRcp, ptrConst,
        ptrLines := if ptrConst then ptrLines mod else some {}, mp, ctlSync := RaceDet.ctlSync mod mp,
        flags, unsure, usesAtomics := RaceDet.usesAtomics mod,
        written := (mod.function? kernel).bind (writtenRoots mod gv),
        volatile := ((mod.function? kernel).map volatileLines).getD {}, allocas := allocaNames mod }
      if let some c := cache? then
        if !airSha256.isEmpty then lruPut c.prep prepKey p
      pure p
  -- Store only id sets and sizes so closures do not retain `s.mem`.
  let (genericSet, sharedSet, spaceMap) : Std.HashSet Nat × Std.HashSet Nat × Std.HashMap Nat AddrSpace := Id.run do
    let mut (g, sh, sp) := ({}, {}, {})
    for h : i in [0:s.mem.allocs.size] do
      let (id, as) := (firstId + i, s.mem.allocs[i].as)
      if as == 0 then g := g.insert id
      sh := sh.insert id; sp := sp.insert id as
    for (id, _) in s.sparse.toList do
      sh := sh.insert id
      if !sp.contains id then sp := sp.insert id 1
    return (g, sh, sp)
  let allocSizes : Array Nat := s.mem.allocs.map (·.data.size)
  let sparseSizes : Std.HashMap Nat Nat := s.sparse.fold (fun m id sp => m.insert id sp.size) {}
  let size (a : Nat) : Option Nat := sparseSizes.get? a <|> (if a < firstId then none else allocSizes[a - firstId]?)
  let cd := { Concrete.codec L ftz with allocSize := size, generic := genericSet.contains, allocSpace := spaceMap.get? }
  pure { case, info, mod, kernel, L, ops, s, args, gv, prog := { prep.prog with sharedAlloc := sharedSet.contains },
         rules := prep.rules, ftz, nax, naxCoopVerified, naxConvVerified, needRcp := prep.needRcp,
         cap := ← nat case "max_steps_per_thread", cd, ptrConst := prep.ptrConst, prep, rcp?, math?, draw }

def load (dir : System.FilePath) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) (allowAutoSparse : Bool := false)
    (cache? : Option EvalCache := none) : E Case := do
  let (case, files, mod, info, airKey) ← readCase dir cache?
  loadCore case files mod info airKey.1 rcp? math? allowAutoSparse cache?

/-- Pure in-memory case loader (zero disk I/O), optionally sharing a locally-scoped `EvalCache`. -/
def loadInMemory (caseJson : Json) (files : Std.HashMap String ByteArray) (mod : AIRLean.IR.Module)
    (airSha256 : String) (info : Json := .null) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) (allowAutoSparse : Bool := false)
    (cache? : Option EvalCache := none) : E Case :=
  let lookup : Files := fun k => match files.get? k with
    | some b => pure b
    | none => stop (errJson s!"no case file {k}")
  loadCore caseJson lookup mod info airSha256 rcp? math? allowAutoSparse cache?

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
  let disp ← str case "dispatch"
  let ro := (jGet? case "render").getD (.obj {})
  let drawKind := ((jStr? case "draw_kind").orElse fun () => jStr? ro "draw_kind").getD ""
  let threads := disp == "threads" || (disp == "render" && drawKind != "mesh_threadgroups")
  let G : Dim3 := if threads then grid else ⟨grid.x * T.x, grid.y * T.y, grid.z * T.z⟩
  let tpg ← dim3 case "threadgroups_per_grid"
  let some kfi := c.prog.find? c.kernel | unsupported "kernel not compiled"
  pure { T, G, tpg, threads, kfi }

def tgShape (gs : GroupSpec) (tg : Dim3) : Dim3 :=
  if gs.threads then
    ⟨min gs.T.x (gs.G.x - tg.x * gs.T.x), min gs.T.y (gs.G.y - tg.y * gs.T.y),
     min gs.T.z (gs.G.z - tg.z * gs.T.z)⟩
  else gs.T

def tgLin (gs : GroupSpec) (tg : Dim3) : Nat := tg.x + gs.tpg.x * (tg.y + gs.tpg.y * tg.z)

/-- Build thread start states for threadgroup `tg` under `gs` (shared by `groupAtDim`, `plain`, and `makeTgInit`). -/
def mkTgThreads (prog : Prog) (args : Array Arg) (gs : GroupSpec) (tg : Dim3)
    (zeroOf : Ty → R Val) (draw : Render.DrawCtx := {}) : R (Option (Dim3 × Nat × Array Th)) := do
  let tsz := tgShape gs tg
  let n := tsz.x * tsz.y * tsz.z
  if n == 0 then return none
  let lin := tgLin gs tg
  let mut init : Array Th := Array.mkEmpty n
  for t in [0:n] do
    let lid : Dim3 := ⟨t % tsz.x, t / tsz.x % tsz.y, t / (tsz.x * tsz.y)⟩
    let ctx : ThreadCtx := { tg, lid, tsz, dispatchTsz := gs.T, tgs := gs.tpg, grid := gs.G, tidx := t }
    let rawIdx := ctx.tg.x * ctx.dispatchTsz.x + ctx.lid.x
    let isRestart := draw.indexed && (Render.vertexIdOf draw rawIdx).isNone
    let vs ← args.mapM fun
      | .val v | .approxVal v => pure v
      | .builtin nm ty => match Render.builtinValWithDraw draw zeroOf ctx nm ty with
        | some r => r
        | none => ctx.builtin nm ty
    let th0 := { thread (← Eval.start prog ctx gs.kfi vs) t with prioAt := prog.prioAt }
    init := init.push (if isRestart then { th0 with stage := .skip } else th0)
  return some (tg, lin, init)

/-- Threadgroup `tg` of the case using pre-parsed `gs`: coordinates, linear index and the threads'
start states; none when it has no threads. -/
def groupAtDim (c : Case) (gs : GroupSpec) (tg : Dim3) : E (Option (Dim3 × Nat × Array Th)) :=
  ok (mkTgThreads c.prog c.args gs tg (Eval.build c.mod zeroLeaf 32) c.draw)

/-- Threadgroup `cj` of the case using pre-parsed `gs`; none when it has no threads. -/
def groupAtSpec (c : Case) (gs : GroupSpec) (cj : Json) : E (Option (Dim3 × Nat × Array Th)) :=
  dim3Of cj >>= groupAtDim c gs

/-- All threadgroups of the case (omitting empty ones). -/
def groups (c : Case) : E (Array (Dim3 × Nat × Array Th)) := do
  let gs ← groupSpec c
  (← arr c.case "threadgroups").filterMapM (groupAtSpec c gs)

/-- One thread of each static initialiser. -/
def inits (c : Case) : E (Array Th) := do
  let one : Dim3 := ⟨1, 1, 1⟩
  let ctx : ThreadCtx := { tg := ⟨0, 0, 0⟩, lid := ⟨0, 0, 0⟩, tsz := one, dispatchTsz := one, tgs := one, grid := one, tidx := 0 }
  c.mod.staticInits.toArray.filterMapM fun name => do
    let some fi := c.prog.find? name | return none
    return some { thread (← ok (Eval.start c.prog ctx fi #[])) 0 with prioAt := c.prog.prioAt }

/-- The case's allocations that changed, as hex. -/
def changed (c : Case) (m : Mem) : Json := Id.run do
  let mut memory : Array (String × Json) := #[]
  for k in c.s.created do
    let some a := m.get? (c.s.caseIds.getD k 0) | continue
    if a.data != (c.s.init.get? k).getD .empty then memory := memory.push (toString k, Group.hex a.data)
  return Json.mkObj memory.toList

/-- Run static initialisers on a plain `Grid` (shared by `plain` and `symbInput`). -/
def runPlainInits (c : Case) (nx : Th → Group.Yield Th Mem) (g : Grid) : E Grid := do
  let mut g := g
  for th in ← inits c do
    let (m, g') := g.take
    g ← { g' with perTg := #[0] }.run nx #[] 0 (Group.start nx (fun _ => th) 1 0 m)
    unless g.parked.isEmpty do unsupported "a static initialiser spin-waits"
    g := { g with perTg := #[] }
  pure g

/-- The evaluator alone: memory and steps (and events, with `trace`). -/
def plain (c : Case) (trace : Bool) : E Json := do
  let s := c.s
  let tgAllocsAll := s.tgAllocs ++ s.ibAllocs
  if !s.sparse.isEmpty then unsupported "a sparse buffer (the finder only)"
  let nx := GroupEval.next c.ops c.prog c.cd c.cap
  let mut g := { ← runPlainInits c nx { m := s.mem } with evLeft := if trace then traceLimit else 0 }
  let gs ← groupSpec c
  let mut ran : Array Json := #[]
  for cj in ← arr c.case "threadgroups" do
    let some (tg, lin, init) ← groupAtSpec c gs cj | continue
    ran := ran.push (coords tg)
    let idx := g.perTg.size
    g := { g with perTg := g.perTg.push 0, shape := g.shape.push (tg, tgShape gs tg) }
    let (m, g') := g.take
    g ← g'.run nx tgAllocsAll idx (Group.start nx (fun j => init[j]!) init.size lin (← ok (freshTg s m)))
    if !g.parked.isEmpty then g ← g.resume nx tgAllocsAll
  if !g.parked.isEmpty then
    g ← g.resume nx tgAllocsAll
    for p in g.parked do g ← g.finishStuck nx p
  let evs : List (String × Json) := if !trace then [] else
    ("events", Json.arr g.events) :: (if g.events.size ≥ traceLimit then [("events_truncated", Json.bool true)] else [])
  pure (Json.mkObj ([("status", Json.str "ok"), ("threadgroups", Json.arr ran), ("steps", g.total),
    ("steps_per_threadgroup", jNatArr g.perTg.toList), ("memory", changed c g.m),
    ("inexact", inexactJson g.notes g.inactive g.uncomputed g.uninit)] ++ evs))

/-! ## The finder's threadgroups (`Machine._run`, with parking) -/

structure FParked where
  st : Finder.GSt
  tgMem : Array (Nat × Alloc)
  part : Finder.TgPart
  lin : Nat
  idx : Nat

structure FGrid where
  m : Mem
  r : Finder.Run
  total : Nat := 0
  notes : UInt8 := 0
  inactive : Bool := false
  perTg : Array Nat := #[]
  parked : Array FParked := #[]
  lins : Array (Option Nat) := #[]
  stopped : Bool := false
  cut : Array Nat := #[]

/-- A finding of a spin-wait of thread state `s` polling `l` (`occupancy-hang`, `nonterminating`). -/
def spinFnd (kind : String) (s : Finder.FT) (w : Group.Loc × ByteArray × Nat) : Finder.Fnd :=
  let (l, v, line) := w
  { kind, line, definite := false, tg := s.g.t.ctx.tg, lid := s.g.t.ctx.lid, rule := "",
    alloc := some l.alloc, offset := l.off, bytes := v.size }

section
variable (cfg : Finder.Cfg) (tgAllocs : Array Nat)

/-- Threadgroup `idx` ended in state `st`: its steps. -/
def FGrid.ended (g : FGrid) (idx : Nat) (st : Finder.GSt) : FGrid :=
  let (steps, notes, inactive) := tgSummary st.ths (·.state.g)
  { g with m := st.mem, total := g.total + steps, perTg := g.perTg.set! idx steps,
           notes := g.notes ||| notes, inactive := g.inactive || inactive }

/-- Run threadgroup `idx` (linear index `lin`) from `st` with `g.r` to its end, or park it. -/
def FGrid.run (g : FGrid) (idx lin : Nat) (st : Finder.GSt)
    (spins : Array (Option (Group.Loc × ByteArray × Nat)) := #[]) : Except String FGrid := do
  -- Take `g` apart so `r` is not shared while the threadgroup runs (RC=1 in-place table updates).
  let ⟨m, r, total, notes, inactive, perTg, parked, lins, stopped, cut⟩ := g
  let (st, r, e) ← Finder.runTg cfg st r
  let g : FGrid := ⟨m, r, total, notes, inactive, perTg, parked, lins, stopped, cut⟩
  let g := if e matches .done || e matches .stuck .. then { g with r := { g.r with pf := g.r.pf.map (·.finish st.tg) } } else g
  match e with
  | .done => pure (g.ended idx st)
  | .parked =>
    if !spins.isEmpty then throw "a spin-wait after the spinning threads were given up"
    pure { g with m := st.mem, parked := g.parked.push { st := { st with mem := {} }, tgMem := stash tgAllocs st.mem, part := r.park tgAllocs, lin, idx } }
  | .stuck j =>
    let some w := (spins[j]?.getD none) <|> spins.findSome? id | throw "a spinner past its budget without its poll"
    let r ← r.addAll #[spinFnd "nonterminating" st.ths[j]!.state w]
    pure ({ g with r := ← r.flush }.ended idx st)
  | .budget j p =>
    let s := st.ths[j]!.state
    let base : Finder.Fnd := { kind := "nonterminating", line := p.line, definite := false, tg := s.g.t.ctx.tg, lid := s.g.t.ctx.lid, rule := "" }
    let f := match p.result with
      | some (some (period, steps, lines)) =>
        if r.oobw then base else { base with kind := "infinite-loop", definite := true, rule := "infinite-loop", sizes := [period, steps], lines := lines.toList }
      | _ => base
    let g := { g with r := ← r.addAll #[f] (defer := false) }.ended idx st
    let parkedSteps := g.parked.foldl (fun a q => q.st.ths.foldl (fun a th => a + th.state.g.t.steps) a) 0
    pure { g with total := g.total + parkedSteps, stopped := true, cut := (g.parked.map (·.idx)).push idx, parked := #[] }

private def FGrid.resumeAux : Nat → FGrid → Except String FGrid
  | 0, _ => throw "parked threadgroup resume limit exceeded"
  | fuel + 1, g => do
    let mut (g, progress) := (g, false)
    for p in g.parked do
      if g.r.done then return g
      let mem := restore g.m p.tgMem
      let woken := (List.range p.st.ths.size).filter fun j => p.st.ths[j]!.woken Concrete.bytes mem
      if woken.isEmpty then continue
      progress := true
      let mut r := g.r
      for j in woken do
        let some w := spinOf p.st.ths[j]! | continue
        let key := (if w.1.space == 3 then p.part.rd.tg + 1 else 0, w.1.alloc, w.1.off)
        let earlier := match r.rd.sync.get? key with | some (_, _, some ser) => (g.lins.getD ser none).all (· < p.lin) | _ => false
        if !earlier then r ← r.addAll #[spinFnd "occupancy-hang" p.st.ths[j]!.state w]
      g ← FGrid.run cfg tgAllocs { g with r := r.unpark p.part, parked := g.parked.filter (·.idx != p.idx) } p.idx p.lin { p.st with mem, cur := 0 }
      if g.stopped then return g
    if progress && !g.r.done then FGrid.resumeAux fuel g else pure g

/-- Resume parked threadgroups whose polled bytes changed. -/
def FGrid.resume (g : FGrid) : Except String FGrid := FGrid.resumeAux cfg tgAllocs 1000000 g

/-- Run a still-parked threadgroup's spinners for `spinBudget` more steps. -/
def FGrid.finishStuck (g : FGrid) (p : FParked) : Except String FGrid :=
  let ths := p.st.ths.map fun
    | .spin _ _ _ s => Finder.lazyNext { s with g := { s.g with spinOff := true, stepCap := some (s.g.t.steps + GroupEval.spinBudget) } }
    | y => y
  FGrid.run cfg tgAllocs { g with r := g.r.unpark p.part, parked := g.parked.filter (·.idx != p.idx) } p.idx p.lin
    { p.st with mem := restore g.m p.tgMem, ths, cur := 0 } (p.st.ths.map spinOf)

end

/-- The length of `b` without its trailing zero bytes. -/
def lenNZ (b : ByteArray) : Nat → Nat
  | 0 => 0
  | i + 1 => if b.get! i != 0 then i + 1 else lenNZ b i

/-- Pure access-set summary rows `[k, r, w, x]` (without disk I/O). -/
def hzRows (s : Setup) (track : Array Nat) (r : Finder.Run) : Json := Id.run do
  let mut rows : Array Json := #[]
  for k in track do
    let some id := s.caseIds.get? k | continue
    let mut lens : Array Nat := #[]
    for kind in [0, 1, 2] do
      let b := (r.hz.masks.get? (id, kind)).getD .empty
      lens := lens.push (lenNZ b b.size)
    rows := rows.push (Json.arr #[k, lens[0]!, lens[1]!, lens[2]!])
  return Json.arr rows

/-- Write an access-set run's masks and final bytes (`hz{k}{r,w,x,d,s}.bin`) and return `[k, r, w, x]` rows. -/
def hzOut (dir : System.FilePath) (s : Setup) (track : Array Nat) (r : Finder.Run) (m : Mem) : IO Json := do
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
      IO.FS.writeBinFile (dir / s!"hz{k}d.bin") ((match m.get? id with | some a => a.data | none => .empty).extract 0 w)
      IO.FS.writeBinFile (dir / s!"hz{k}s.bin") ((match r.ms.get? id with | some x => x.1.st | none => .empty).extract 0 w)
    rows := rows.push (Json.arr #[k, lens[0]!, w, lens[2]!])
  return Json.arr rows

/-- Stage D's pure output (`Sem.DiffExec`): builds `(data, cls)` byte buffers in memory plus probe JSON fields. -/
def dxViewsData (c : Case) (m : Mem) (r : Finder.Run) (cut : Array Dim3) :
    E (List (String × Json) × Std.HashMap Nat (ByteArray × ByteArray)) := do
  let mut ids : Array (Nat × Nat) := #[]
  for a in ← arr c.case "allocs" do
    let some k := jNat? a "id" | continue
    if jStr? a "kind" != some "buffer" || (jGet? a "file").isNone then continue
    let id := c.s.caseIds.getD k 0
    if !c.s.sparse.contains id then ids := ids.push (k, id)
  let mut wr : Std.HashMap Nat ByteArray := {}
  for (_, id) in ids do wr := wr.insert id ⟨Array.replicate (((m.get? id).map (·.data.size)).getD 0) 0⟩
  for (key, recs) in r.rd.dev.toList do
    let (id, w) := ((key >>> 40).toNat, (key &&& 0xFFFFFFFFFF).toNat)
    let some w0 := wr.get? id | continue
    if recs.any fun rc => rc.write && cut.any (· == rc.wit.1) then continue
    let w0 := recs.foldl (init := w0) fun w0 rc =>
      if !rc.write then w0 else Id.run do
        let mut w0 := w0
        for i in [0:4] do
          if RaceDet.bit rc.mask i && w * 4 + i < w0.size then w0 := w0.set! (w * 4 + i) 1
        return w0
    wr := wr.insert id w0
  let mut out : Array Json := #[]
  let mut views : Std.HashMap Nat (ByteArray × ByteArray) := {}
  for (k, id) in ids do
    let (some a, some (sh, _)) := (m.get? id, r.ms.get? id) | continue
    let w := wr.getD id .empty
    let mut cls := ByteArray.emptyWithCapacity w.size
    for h : i in [0:w.size] do
      let x := sh.byte i
      cls := cls.push (if w[i] == 0 then 0
        else if x &&& Shadow.fInit == 0 || x &&& (Shadow.fGen ||| Shadow.fBad ||| Shadow.fStale) != 0 then 3
        else if x &&& Shadow.fApx != 0 then 2 else 1)
    views := views.insert k (a.data, cls)
    out := out.push (toString k)
  let p := r.dx
  pure ([("dx_views", Json.arr out), ("dx", Json.mkObj [("branch", jOptNat p.branch), ("dst", jOptNat p.dst),
    ("rounded", p.rounded), ("round_failed", p.roundFailed)])], views)

/-- Stage D's output (`Sem.DiffExec`): writes `dx<K>.data` and `dx<K>.cls` and returns probe JSON fields. -/
def dxViews (dir : System.FilePath) (c : Case) (m : Mem) (r : Finder.Run) (cut : Array Dim3) :
    E (List (String × Json)) := do
  let (fields, views) ← dxViewsData c m r cut
  for (k, (data, cls)) in views.toList do
    IO.FS.writeBinFile (dir / s!"dx{k}.data") data
    IO.FS.writeBinFile (dir / s!"dx{k}.cls") cls
  pure fields

/-- Default allocations tracked by an access-set run: bound device/constant buffers plus resource buffers. -/
def trackedAllocs (case : Json) : E (Array Nat) := do
  let allocs ← arr case "allocs"
  let space (k : Nat) := (allocs.find? fun a => jNat? a "id" == some k).bind (jNat? · "space")
  let mut out : Array Nat := #[]
  for b in ← arr case "bindings" do
    if jStr? b "kind" != some "buffer" then continue
    let some k := jNat? b "alloc" | continue
    if (space k == some 1 || space k == some 2) && !out.contains k then out := out.push k
  for a in allocs do
    if jBool a "resource" then
      let k ← nat a "id"
      if !out.contains k then out := out.push k
  return out

/-- Attach `divergent` (`IR.Diverge.divergentLines`) to a same-SIMD-group race finding. -/
def divergentJson (mod : Module) (j : Json) (line other : Nat) : Json :=
  let x := j.getObjValD "extra"
  j.setObjVal! "extra" (x.setObjVal! "race" ((x.getObjValD "race").setObjVal! "divergent"
    (AIRLean.IR.Diverge.divergentLines mod line other)))

/-! ## The trace of one thread (`airlean explain`, `Sem.WitTrace`) -/

private def traceValAux : Nat → Val → Json
  | 0, _ => Json.null
  | fuel + 1, v => match v with
    | .int _ b => (b.toNat : Json)
    | .wide w lo hi => (wideToNat w lo hi : Json)
    | .flt k b => Json.mkObj [("f", (b.toNat : Json)), ("k", match k with
        | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double")]
    | .ptr _ p => match p.toAddr? with
      | some x => (x.toNat : Json) | none => if p.alloc == 0 then (p.off : Json) else Json.null
    | .poison _ | .undef _ => (0 : Nat)
    | .vec es | .agg es => Json.arr (es.map (traceValAux fuel))

/-- Register value JSON for `airlean explain`. -/
def traceVal (v : Val) : Json := traceValAux 10000 v

/-- Parse the case's `trace` field into a `WitTrace`. -/
def traceOf (c : Case) : E (Option WitTrace) := do
  let some j := (c.case.getObjVal? "trace").toOption | return none
  let th ← arr j "thread"
  let (some tg, some lid) := (th[0]?, th[1]?) | unsupported "trace: a thread"
  let stop := (j.getObjValAs? (String × Nat) "stop").toOption
  pure (some { tg := ← dim3Of tg, lid := ← dim3Of lid, last := ← nat j "last",
               kind := (stop.map (·.1)).getD "", line := (stop.map (·.2)).getD 0, late := c.s.tgAllocs ++ c.s.ibAllocs })

/-- The trace's answer: `steps` (`[line, value|null]`) and `hit`. -/
def traceJson (w : WitTrace) : Json :=
  let w := w.commit none
  Json.mkObj [("steps", Json.arr (w.steps.map fun (l, v) => Json.arr #[(l : Json), jOpt traceVal v])), ("hit", w.hit)]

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
  dx : DiffExec.Probe := {}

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
        rd := ({ hasIb := !baseRun.rc.ibAllocs.isEmpty } : RaceDet.St).start tgSerial init.size,
        tgs := tgSerial + 1,
        hz := { track := baseRun.hz.track, seeded := baseRun.hz.seeded, log := some #[] },
        pf := baseRun.pf.map fun p => { abase := p.abase },
        devOv := some { tgIds := baseRun.tgIds } }
    match Finder.runTg cfg st rTg with
    | .ok (st, rTg, .done) =>
      let (steps, notes, inactive) := tgSummary st.ths (·.state.g)
      let shDiffs := devIds.foldl (fun acc id =>
        match rTg.ms.get? id with
        | some (cell, _) => match cell.ov with
          | some shOv => if shOv.ranges.isEmpty then acc else acc.push (id, shOv, cell.bads)
          | none => acc
        | none => acc) #[]
      some { tg, lin, steps, notes, inactive, devOv := rTg.devOv.getD {}, shDiffs,
             found := rTg.found, order := rTg.order, ovf := rTg.ovf,
             rt := rTg.rt, mw := rTg.mw, mwLvl := rTg.mwLvl, oobw := rTg.oobw,
             frees := rTg.frees, nanSize := rTg.nan.size,
             racyEmpty := rTg.racy.isEmpty, emu64Empty := rTg.emu64.isEmpty,
             stopped := rTg.stopped, done := rTg.done, rdDev := rTg.rd.dev,
             hzLog := rTg.hz.log.getD #[], hzUses := rTg.hz.uses, pf := rTg.pf.map (·.finish lin), dx := rTg.dx }
    | _ => none

abbrev BatchWrites := Std.HashMap (Nat × Nat) (Array (Nat × Nat))

@[inline] private def pageRange (pageSz lo hi : Nat) :=
  [lo / pageSz : (hi - 1) / pageSz + 1]

@[inline] private def copyPageSeg (pageSz p lo hi : Nat) (pg dst : ByteArray) : ByteArray :=
  let pLo := p * pageSz
  let segLo := max lo pLo
  let segHi := min hi (pLo + pg.size)
  if segLo < segHi then pg.copySlice (segLo - pLo) dst segLo (segHi - segLo) else dst

def addBatchRange (bw : BatchWrites) (alloc lo hi : Nat) : BatchWrites :=
  if lo ≥ hi then bw else Id.run do
    let mut bw := bw
    for p in pageRange Finder.devOvPage lo hi do
      let key := (alloc, p)
      let ivs := (bw.get? key).getD #[]
      bw := (bw.erase key).insert key (ivs.push (lo, hi))
    return bw

/-- True when `o` can commit onto `g` with exact sequential parity. -/
def canCommit (g : FGrid) (baseNanSize : Nat) (batchW : BatchWrites) (o : ParOut) : Bool := Id.run do
  if o.stopped.isSome || o.done || o.mwLvl != 0 || o.mw != 0 || o.oobw || !o.racyEmpty || !o.emu64Empty ||
      o.nanSize != baseNanSize || o.devOv.spun then return false
  if o.order.any fun k => k.1 == "race" || (o.found.get? k).any (·.afterReturn) then return false
  if !batchW.isEmpty then
    let overlaps (alloc lo hi : Nat) : Bool :=
      if lo ≥ hi then false else Id.run do
        for p in pageRange Finder.devOvPage lo hi do
          if let some ivs := batchW.get? (alloc, p) then
            if ivs.any fun (a, b) => a < hi && lo < b then return true
        return false
    if o.devOv.reads.any fun (a, off, n) => overlaps a off (off + n) then return false
    if o.devOv.writes.any fun (a, off, n) => overlaps a off (off + n) then return false
    if o.shDiffs.any fun (a, shOv, _) => shOv.ranges.any fun (lo, hi) => overlaps a lo hi then return false
  for (k, localRecs) in o.rdDev.toList do
    if let some prevRecs := g.r.rd.dev.get? k then
      if prevRecs.any (·.write) || localRecs.any (·.write) then return false
  return true

/-- Commit `o` into `(g, batchW)` in place. -/
def commitPar (g : FGrid) (batchW : BatchWrites) (o : ParOut) : FGrid × BatchWrites := Id.run do
  let mut bw := batchW
  for (a, off, n) in o.devOv.writes do bw := addBatchRange bw a off (off + n)
  for (a, shOv, _) in o.shDiffs do
    for (lo, hi) in shOv.ranges do bw := addBatchRange bw a lo hi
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
      let mut (data, state) := (data, state)
      let hi := min (off + n) data.size
      if off < hi then
        for p in pageRange Finder.devOvPage off hi do
          if let some (dp, spg) := o.devOv.pages.get? (alloc, p) then
            data := copyPageSeg Finder.devOvPage p off hi dp data
            state := copyPageSeg Finder.devOvPage p off hi spg state
      let a' : Alloc := if h : state.size = data.size then ⟨kind, sp, data, state, live, name, h⟩
        else ⟨kind, sp, data, ⟨Array.replicate data.size stInit⟩, live, name, Array.size_replicate⟩
      allocs := allocs.set! k a'
    return allocs
  let (msMap, r0) := (r0.ms.m, { r0 with ms := {} })
  let ms : Monitor.MemShs := ⟨Id.run do
    let mut ms := msMap
    for (id, shOv, tgBads) in o.shDiffs do
      let aid : Monitor.AId := ⟨id⟩
      let some (dst, sp) := ms.get? aid | continue
      ms := ms.erase aid
      let ⟨sz, st, bads, pg, ov⟩ := dst
      let mut (st, bads) := (st, bads)
      for (lo, hi) in shOv.ranges do
        let hi := min hi st.size
        if lo < hi then
          for p in pageRange Shadow.ovPage lo hi do
            if let some pgData := shOv.pages.get? p then
              st := copyPageSeg Shadow.ovPage p lo hi pgData st
          if !tgBads.isEmpty || !bads.isEmpty then
            for idx in [lo : hi] do
              bads := match tgBads.get? idx with | some b => bads.insert idx b | none => bads.erase idx
      ms := ms.insert aid (⟨sz, st, bads, pg, ov⟩, sp)
    return ms⟩
  let (rd0, r0) := (r0.rd, { r0 with rd := {} })
  let (dev0, rd0) := (rd0.dev, { rd0 with dev := {} })
  let dev := Id.run do
    let mut dev := dev0
    for (k, localRecs) in o.rdDev.toList do
      match dev.get? k with
      | none => dev := dev.insert k localRecs
      | some prevRecs =>
        dev := (dev.erase k).insert k (localRecs.foldl (init := prevRecs) fun m rec => if m.size < r0.rc.maxRecs then m.push rec else m)
    return dev
  let ovfBase := r0.ovf.size
  let ovf := if o.ovf.isEmpty then r0.ovf else r0.ovf ++ o.ovf
  let (found0, order0, r0) := (r0.found, r0.order, { r0 with found := {}, order := #[] })
  let (found, order) := Id.run do
    let mut (found, order) := (found0, order0)
    for k in o.order do
      let some f := o.found.get? k | continue
      let f := match f.ovf with | some i => { f with ovf := some (i + ovfBase) } | none => f
      match found.get? k with
      | some prev => found := found.insert k { (if !prev.definite && f.definite then f else prev) with count := prev.count + f.count }
      | none => found := found.insert k f; order := order.push k
    return (found, order)
  let (hz0, r0) := (r0.hz, { r0 with hz := {} })
  let (masks0, hz0) := (hz0.masks, { hz0 with masks := {} })
  let masks := Id.run do
    let mut masks := masks0
    for (alloc, kind, off, n, bit) in o.hzLog do
      let some size := hz0.track.get? alloc | continue
      let key := (alloc, kind)
      let m := (masks.get? key).getD (Shadow.fillBytes 0 size)
      masks := (masks.erase key).insert key (Shadow.setBytes m off (off + n) 0xFF bit)
    return masks
  let hz := { hz0 with masks, uses := if o.hzUses.isEmpty then hz0.uses else hz0.uses ++ o.hzUses }
  let (pf0, r0) := (r0.pf, { r0 with pf := none })
  let pf := match pf0, o.pf with
    | some p, some op =>
      let lines := op.lines.fold (fun m ck c => match m.get? ck with
        | some cur => m.insert ck ((Array.range 8).map fun i => if i == 5 then max cur[i]! c[i]! else cur[i]! + c[i]!)
        | none => m.insert ck c) p.lines
      some { p with lines, dropped := p.dropped + op.dropped }
    | p, _ => p
  let dx : DiffExec.Probe :=
    { branch := r0.dx.branch <|> o.dx.branch, dst := r0.dx.dst <|> o.dx.dst,
      rounded := r0.dx.rounded + o.dx.rounded, roundFailed := r0.dx.roundFailed + o.dx.roundFailed }
  let r := { r0 with ms, rd := { rd0 with dev }, found, order, ovf, hz, pf, dx,
                     rt := r0.rt || o.rt, mw := r0.mw + o.mw, frees := r0.frees + o.frees, tgs := r0.tgs + 1 }
  return (⟨{ allocs }, r, total + o.steps, notes ||| o.notes, inactive || o.inactive,
           perTg.push o.steps, parked, lins.push (some o.lin), stopped, cut⟩, bw)

private def cloneMap {κ ν : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ ν) : Std.HashMap κ ν :=
  m.fold (fun a k v => a.insert k v) {}

private def cloneSet {κ : Type} [BEq κ] [Hashable κ] (s : Std.HashSet κ) : Std.HashSet κ :=
  s.fold (fun a k => a.insert k) {}

/-- Shared `Monitor.Env` builder for sequential `finder` and parallel `buildWorkerCfg`. -/
def mkMonitorEnv (L : Layout) (gv : String → Option Val) (ftz : Bool)
    (rules : Array (Array ApproxRules.ARule)) (info : Std.HashMap Nat Finder.AInfo)
    (extents : Std.HashMap Nat (Nat × Nat)) (stores : Std.HashMap Nat (String × Option Nat))
    (st : Stored) : Monitor.Env Concrete.Priv :=
  { layout := L, global? := gv, extent? := (extents.get? ·), store? := (stores.get? ·),
    abase? := fun id => (info.get? id).map (·.abase),
    approxAt := ApproxRules.approxAt ftz rules,
    nonres := fun p => st.nonres.any (fun (lo, hi) => lo ≤ p && p < hi) || (st.at? p).isSome,
    alloc? := fun pm id => match info.get? id with
      | some i => some (i.size, i.space)
      | none => match pm.loc ⟨id, 0⟩ with
        | .ok p => (pm.mem.get? p.alloc).bind fun a => if a.live then some (a.size, a.as) else none
        | .error _ => none }

/-- Shared `Finder.GSt` initializer for sequential `finder` and parallel `runParChunk`. -/
def mkFinderStart (q : Prog) (kfn : Nat) (args : Array Arg) (draw : Render.DrawCtx := {})
    (ths : Array Th) (lin : Nat) (m : Mem) : Finder.GSt :=
  let init (j : Nat) : Finder.FT :=
    let th := ths[j]!
    let sh0 := Monitor.TSh.start ((q.fns.getD th.t.fn default).nregs)
    let regs := if th.t.fn == kfn then
        args.zipIdx.foldl (fun rs (a, i) => match a with
          | .approxVal _ => rs.setIfInBounds (i + 1) (.one Render.approxSh)
          | .builtin "air.vertex_id" _ =>
            let rawIdx := th.t.ctx.tg.x * th.t.ctx.dispatchTsz.x + th.t.ctx.lid.x
            match Render.vertexIdOf draw rawIdx with
            | some (none, true) => rs.setIfInBounds (i + 1) (.one Render.approxSh)
            | _ => rs
          | _ => rs) sh0.regs
      else sh0.regs
    { g := th, sh := { sh0 with regs } }
  Group.start Finder.lazyNext init ths.size lin m

/-- Build one threadgroup's threads on a worker's own `prog`. -/
def makeTgInit (prog : Prog) (args : Array Arg) (gs : GroupSpec) (tg : Dim3)
    (zeroOf : Ty → R Val := fun _ => throw (.unsupported "builtin"))
    (draw : Render.DrawCtx := {}) : Option (Nat × Array Th) :=
  (mkTgThreads prog args gs tg zeroOf draw).toOption.bind (·.map fun (_, lin, init) => (lin, init))

private def cloneDxOpts (o : DiffExec.Opts) : DiffExec.Opts :=
  { ftz := o.ftz, flags := cloneMap o.flags, twins := cloneSet o.twins,
    collF := cloneSet o.collF, truncs := cloneSet o.truncs, untie := cloneSet o.untie,
    mc := o.mc, noapx := o.noapx, mcRel := o.mcRel, round := o.round }

/-- Build a worker-local `Finder.Cfg` reusing compiled `Prepared` tables (avoids recompiling
`prepareProg`/`MProg.build`/`ctlSync` on every worker thread). -/
def buildWorkerCfgFromPrep (mod : Module) (kernel : String) (ftz nax naxCoopVerified naxConvVerified : Bool)
    (rcp? : Option ByteArray) (math? : Option MathTab.Tab) (globals : Std.HashMap String Val)
    (prep : Prepared) (genericSet : Std.HashSet Nat) (allocSizes : Array Nat) (cap : Nat)
    (info : Std.HashMap Nat Finder.AInfo) (extents : Std.HashMap Nat (Nat × Nat))
    (stores : Std.HashMap Nat (String × Option Nat)) (annotated : Std.HashSet Nat)
    (pl : Std.HashSet Nat) (st : Stored) (unbound : Std.HashMap Nat Nat)
    (fcDefined : Std.HashMap Nat Bool) (rtHandles : Std.HashSet Nat)
    (dx : Option DiffExec.Opts := none) : Finder.Cfg :=
  let L := prep.L
  let ops := makeOps mod L ftz rcp? math?
  let gv (n : String) := globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 ⟨Eval.unlinkedFnAlloc, 0⟩) else none)
  let generic := genericSet.contains
  let infoL := info.fold (fun m k v => m.insert k { size := v.size, space := v.space, abase := v.abase }) {}
  let q := { prep.prog with sharedAlloc := fun a => generic a || infoL.contains a, yieldShared := true }
  let cd := { Concrete.codec L ftz with
    allocSize := fun a => if a < firstId then none else allocSizes[a - firstId]?,
    generic, allocSpace := fun a => (infoL.get? a).map (·.space) }
  { ops, prog := q, mp := prep.mp, env := mkMonitorEnv L gv ftz prep.rules infoL (cloneMap extents) (cloneMap stores) st, cd, cap,
    shared := infoL, zero := fun ty => Eval.build mod zeroLeaf 32 ty,
    annotated := cloneSet annotated, ctlSync := prep.ctlSync, ptrLines := cloneSet pl,
    gpu := st.at?, view := (st.views.get? ·), written := prep.written, volatile := cloneSet prep.volatile,
    tex := #[], dx := dx.map cloneDxOpts, unbound := cloneMap unbound, fcDefined := cloneMap fcDefined,
    rtHandles := cloneSet rtHandles, nax, naxCoopVerified, naxConvVerified, kfn := (q.find? kernel).getD 0 }

/-- Build a thread-local `Finder.Cfg` inside a worker task (zero cross-core RC contention). -/
def buildWorkerCfg (mod : Module) (kernel : String) (ftz nax naxCoopVerified naxConvVerified : Bool)
    (rcp? : Option ByteArray) (math? : Option MathTab.Tab) (globals : Std.HashMap String Val)
    (genericSet : Std.HashSet Nat) (allocSizes : Array Nat) (cap : Nat)
    (info : Std.HashMap Nat Finder.AInfo) (extents : Std.HashMap Nat (Nat × Nat))
    (stores : Std.HashMap Nat (String × Option Nat)) (annotated : Std.HashSet Nat)
    (pl : Std.HashSet Nat) (st : Stored) (written : Option (Array Finder.WRoot))
    (volatile : Std.HashSet Nat) (unbound : Std.HashMap Nat Nat)
    (fcDefined : Std.HashMap Nat Bool) (rtHandles : Std.HashSet Nat) : Finder.Cfg :=
  let L := Layout.ofModule mod
  let ops := makeOps mod L ftz rcp? math?
  let gv (n : String) := globals.get? n <|> (if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none)
  let (prog0, rules, _) := prepareProg L ops mod gv ftz rcp? math?
  let generic := genericSet.contains
  let infoL := info.fold (fun m k v => m.insert k { size := v.size, space := v.space, abase := v.abase }) {}
  let q := { prog0 with sharedAlloc := fun a => generic a || infoL.contains a, yieldShared := true }
  let cd := { Concrete.codec L ftz with
    allocSize := fun a => if a < firstId then none else allocSizes[a - firstId]?,
    generic, allocSpace := fun a => (infoL.get? a).map (·.space) }
  let mp := Monitor.MProg.build mod
  { ops, prog := q, mp, env := mkMonitorEnv L gv ftz rules infoL (cloneMap extents) (cloneMap stores) st, cd, cap,
    shared := infoL, zero := fun ty => Eval.build mod zeroLeaf 32 ty,
    annotated := cloneSet annotated, ctlSync := RaceDet.ctlSync mod mp, ptrLines := cloneSet pl,
    gpu := st.at?, view := (st.views.get? ·), written, volatile := cloneSet volatile,
    tex := #[], dx := none, unbound := cloneMap unbound, fcDefined := cloneMap fcDefined,
    rtHandles := cloneSet rtHandles, nax, naxCoopVerified, naxConvVerified, kfn := (q.find? kernel).getD 0 }

/-- Run a contiguous chunk of threadgroups on a worker's thread-local `cfg`. -/
def runParChunk (cfg : Finder.Cfg) (s : Setup) (args : Array Arg) (gs : GroupSpec)
    (mBase : Mem) (msBase : Monitor.MemShs) (devIds : Array Nat) (baseRun : Finder.Run)
    (tgAllocsInfo : Array (Nat × Nat)) (slice : Array Dim3) (ser0 : Nat)
    (ibAllocsInfo : Array (Nat × Nat) := #[]) (draw : Render.DrawCtx := {}) : Array (Option ParOut) := Id.run do
  let q := cfg.prog
  let msLocal : Monitor.MemShs := ⟨cloneMap msBase.m⟩
  let rcLocal : RaceDet.Cfg :=
    { maxRecs := baseRun.rc.maxRecs, flags := cloneMap baseRun.rc.flags, unsure := cloneSet baseRun.rc.unsure,
      usesAtomics := baseRun.rc.usesAtomics, trkR := cloneSet baseRun.rc.trkR, trkW := cloneSet baseRun.rc.trkW,
      ibAllocs := cloneSet baseRun.rc.ibAllocs, strict := baseRun.rc.strict }
  let baseRun : Finder.Run :=
    { ms := {}, races := baseRun.races, exitBeforeBarrier := baseRun.exitBeforeBarrier,
      reportSuspect := baseRun.reportSuspect, rc := rcLocal, tgIds := cloneSet baseRun.tgIds,
      viewHolders := cloneSet baseRun.viewHolders, nan := cloneSet baseRun.nan,
      hz := { track := cloneMap baseRun.hz.track, seeded := cloneSet baseRun.hz.seeded },
      pf := baseRun.pf.map fun p => { abase := cloneMap p.abase } }
  let gsLocal : GroupSpec :=
    { T := ⟨gs.T.x, gs.T.y, gs.T.z⟩, G := ⟨gs.G.x, gs.G.y, gs.G.z⟩,
      tpg := ⟨gs.tpg.x, gs.tpg.y, gs.tpg.z⟩, threads := gs.threads, kfi := gs.kfi }
  let freshSh (ms : Monitor.MemShs) :=
    let ms := tgAllocsInfo.foldl (fun ms (id, sz) => ms.insert id (Shadow.MemSh.new sz false false, 3)) ms
    ibAllocsInfo.foldl (fun ms (id, sz) => ms.insert id ((Shadow.MemSh.new sz true false).setBits 0 sz Shadow.fApx true, 3)) ms
  let start := mkFinderStart q gsLocal.kfi args draw
  let mut out := Array.mkEmpty slice.size
  for i in [0 : slice.size] do
    let tg := slice[i]!
    out := out.push <| match makeTgInit q args gsLocal tg cfg.zero draw with
      | some (lin, init) =>
        let msTg := msLocal.fold (fun m id (cell, sp) => m.insert id ({ cell with ov := some {} }, sp)) {}
        runParTg cfg s mBase msTg devIds baseRun freshSh start tg lin init (ser0 + i)
      | none => none
  return out

/-- Core finder (`Sem.Finder`): returns JSON, `usedPar`, `ranTgs`, and optional in-memory Stage D views. -/
def finderCore (c : Case) (dir : System.FilePath := ".") (dx : Option DiffExec.Opts := none)
    (stopAfterMs : Option Nat := none) (mem0 : Option Mem := none)
    (forceSeq : Bool := false) (onlyTgs : Option (Array Json) := none)
    (writeDisk : Bool := true) :
    E (Except String (Json × Bool × Array Json × Std.HashMap Nat (ByteArray × ByteArray))) := do
  let t0 ← IO.monoMsNow
  let ⟨case, _, mod, kernel, L, ops, s, args, gv, prog, _, ftz, nax, naxCoopVerified, naxConvVerified, _, cap, cd, _, prep, rcp?, math?, draw⟩ := c
  let m0 := mem0.getD s.mem
  let tgAllocsAll := s.tgAllocs ++ s.ibAllocs
  let (noMem, tgThreads, opts) := (jBool case "no_memory", if forceSeq then 1 else jNat case "tg_threads" 1, ← fld case "options")
  let hzCase := jGet? case "access"
  let hzTrack ← match hzCase.bind (·.getObjValAs? (Array Nat) "track" |>.toOption) with
    | some t => pure t | none => if hzCase.isNone then pure #[] else trackedAllocs case
  let deadline ← if onlyTgs.isSome then pure none else
    match jNat? (hzCase.getD case) "time_limit_ms" with
    | some ms => pure (some ((← IO.monoMsNow) + ms)) | none => pure none
  let mut timedOut := false
  let some pl := prep.ptrLines | return .error "ptrtoint constant expression"
  if c.needRcp then return .error "a fast fp32 division without the reciprocal table (--rcp)"
  let q := { prog with yieldShared := true }
  let allocs ← arr case "allocs"
  let allocById : Std.HashMap Nat Json := allocs.foldl (fun m a => match jNat? a "id" with | some k => m.insert k a | none => m) {}
  let mut (info, names, ms0) : Std.HashMap Nat Finder.AInfo × Std.HashMap Nat String × Monitor.MemShs :=
    ({}, ({} : Std.HashMap Nat String).insert 0 "null pointer", {})
  for h : i in [0:m0.allocs.size] do
    let (a, id) := (m0.allocs[i], firstId + i)
    names := names.insert id ((s.pyNames.get? id).getD a.name)
    match s.sparse.get? id with
    | some sp =>
      info := info.insert id { size := sp.size, space := a.as }
      if !s.autoSparse.contains id then ms0 := ms0.insert id (Sparse.shadow sp s.limit, a.as)
    | none => info := info.insert id { size := a.data.size, space := a.as }; ms0 := ms0.insert id (Shadow.MemSh.new a.data.size true false, a.as)
  let infoSize (id : Nat) := ((info.get? id).map (·.size)).getD 0
  let infoSpace (id : Nat) := ((info.get? id).map (·.space)).getD 1
  for g in mod.globals do
    if g.as == 3 || g.externallyInitialized || mod.functionConstants.any (·.global == some g.name) then continue
    let some init := g.init | continue
    if !hasUndef init then continue
    let some (.ptr _ p) := s.globals.get? g.name | continue
    let (some lt, some (sh, sp)) := (Monitor.ltree L 64 g.ty 0, ms0.get? p.alloc) | return .error s!"the initialiser of @{g.name}"
    let v ← ok (Eval.constVal ops mod gv 64 init)
    let sh := (Monitor.leafShs (Monitor.constSh v) lt).foldl (init := sh) fun sh (x, o, n) =>
      if x.bad.isSome then sh.setBits o n Shadow.fInit false else sh
    ms0 := ms0.insert p.alloc (sh, sp)
  for id in s.genGlobals do ms0 := ms0.insert id (Shadow.MemSh.new (infoSize id) true true, infoSpace id)
  for id in s.ibAllocs do
    let sz := infoSize id
    ms0 := ms0.insert id ((Shadow.MemSh.new sz true false).setBits 0 sz Shadow.fApx true, 3)
  let mut seeded : Std.HashSet Nat := {}
  for k in s.created do
    let some a := allocById.get? k | continue
    let id := s.caseIds.getD k 0
    info := info.modify id fun i => { i with abase := jNat a "abase" }
    if s.autoSparse.contains id then
      if let some sp := s.sparse.get? id then
        let gens ← (← arr a "generated").mapM natPair
        let stales ← (← arr a "stale").mapM natPair
        let uninits ← (jArr a "uninit").toArray.mapM natPair
        if !uninits.isEmpty then seeded := seeded.insert id
        ms0 := ms0.insert id (autoSparseShadow sp (autoSparseLimit sp) gens stales uninits, infoSpace id)
      continue
    if s.sparse.contains id then continue
    let gens ← arr a "generated"
    let stales ← arr a "stale"
    let uninits := jArr a "uninit"
    if gens.isEmpty && stales.isEmpty && uninits.isEmpty then continue
    let mut sh := match ms0.get? id with | some (sh, _) => sh | none => Shadow.MemSh.new (infoSize id) true false
    ms0 := ⟨ms0.m.erase ⟨id⟩⟩
    for r in gens do let (lo, hi) ← natPair r; sh := sh.setBits lo (hi - lo) Shadow.fGen true
    for r in stales do let (lo, hi) ← natPair r; sh := sh.setBits lo (hi - lo) Shadow.fStale true
    for r in uninits do let (lo, hi) ← natPair r; sh := sh.setRange lo hi 0 0; seeded := seeded.insert id
    ms0 := ms0.insert id (sh, infoSpace id)
  let freshSh (ms : Monitor.MemShs) :=
    let ms := s.tgAllocs.foldl (fun ms id => ms.insert id (Shadow.MemSh.new (infoSize id) false false, 3)) ms
    s.ibAllocs.foldl (fun ms id =>
      let sz := infoSize id
      ms.insert id ((Shadow.MemSh.new sz true false).setBits 0 sz Shadow.fApx true, 3)) ms
  let info' := info
  let mut (extents, annotated) : Std.HashMap Nat (Nat × Nat) × Std.HashSet Nat := ({}, {})
  for b in ← arr case "bindings" do
    let some k := jNat? b "alloc" | continue
    if !jBool b "whole" then continue
    let some e := (b.getObjValAs? (Array Int) "extent").toOption | continue
    let (some lo, some hi) := (e[0]?, e[1]?) | continue
    if lo < 0 || hi < lo then continue
    let (lo, hi, id) := (lo.toNat, hi.toNat, s.caseIds.getD k 0)
    extents := extents.insert id (match extents.get? id with | some (a, b) => (min a lo, max b hi) | none => (lo, hi))
    if jStr? b "extent_src" == some "annotation" then annotated := annotated.insert id
  let mut members : Std.HashMap Nat (Array Nat) := {}
  for a in allocs do
    let (some k, some v) := (jNat? a "id", (a.getObjValAs? (Array Nat) "view").toOption) | continue
    let some h := v[0]? | continue
    let (vid, hid) := (s.caseIds.getD k 0, s.caseIds.getD h 0)
    members := members.insert hid (((members.get? hid).getD #[hid]).push vid)
  for (_, ids) in members.toList do
    if let some e0 := (ids.filterMap extents.get?)[0]? then
      let e := (ids.filterMap extents.get?).foldl (fun (a, b) (c, d) => (min a c, max b d)) e0
      for id in ids do extents := extents.insert id e
    if ids.any annotated.contains then for id in ids do annotated := annotated.insert id
  let extents' := extents
  let mut (stores, storeIds) : Std.HashMap Nat (String × Option Nat) × Std.HashMap String Nat := ({}, {})
  for h : i in [0:m0.allocs.size] do
    let (id, own) := (firstId + i, some (2 ^ 32 + firstId + i))
    match m0.allocs[i].kind with
    | .global => stores := stores.insert id ("global", own)
    | .threadgroup => stores := stores.insert id ("tg", own)
    | .buffer _ => if !s.caseIds.values.contains id then stores := stores.insert id ("buffer", own)
    | _ => pure ()
  for k in s.created do
    let some a := allocById.get? k | continue
    let (id, kind) := (s.caseIds.getD k 0, jStr a "kind")
    match jStr? a "store" with
    | some st => let n := (storeIds.get? st).getD storeIds.size; storeIds := storeIds.insert st n; stores := stores.insert id (kind, some n)
    | none => stores := stores.insert id (kind, some (2 ^ 32 + id))
  let (stores', st) := (stores, ← stored case s)
  let cfg : Finder.Cfg := {
    ops, prog := q, mp := prep.mp, env := mkMonitorEnv L gv c.ftz c.rules info' extents' stores' st,
    cd, cap, shared := info, zero := fun ty => Eval.build mod zeroLeaf 32 ty,
    annotated, ctlSync := prep.ctlSync, ptrLines := pl, gpu := st.at?, view := (st.views.get? ·),
    written := prep.written, volatile := prep.volatile, tex := s.tex, dx, unbound := s.unbound,
    fcDefined := s.fcDefined, rtHandles := s.rtHandles, nax, naxCoopVerified, naxConvVerified, kfn := (q.find? kernel).getD 0 }
  let ibSet : Std.HashSet Nat := Std.HashSet.ofList s.ibAllocs.toList
  let mut trkR : Std.HashSet Nat := Std.HashSet.ofList tgAllocsAll.toList
  let mut trkW := trkR
  let bindsArr ← arr case "bindings"
  for k in s.created do
    let some a := allocById.get? k | continue
    let id := s.caseIds.getD k 0
    if let .ok (.arr #[.bool w, .bool rd]) := a.getObjVal? "holder" then
      if w then trkW := trkW.insert id
      if rd then trkR := trkR.insert id
      continue
    if jStr? a "kind" != some "buffer" || jNat? a "space" != some 1 then continue
    trkW := trkW.insert id
    let writable := bindsArr.any fun b => jNat? b "alloc" == some k && jStr? b "kind" == some "buffer" && jBool b "writable"
    if writable || jBool a "resource" then trkR := trkR.insert id
  let mut track : Std.HashMap Nat Nat := {}
  for k in hzTrack do
    let some id := s.caseIds.get? k | return .error s!"case allocation {k} is not set up"
    if s.sparse.contains id then return .error "a sparse buffer in an access-set run"
    track := track.insert id (infoSize id); trkR := trkR.insert id; trkW := trkW.insert id
  let rc : RaceDet.Cfg := { maxRecs := jNat opts "max_records_per_word" 256, flags := prep.flags, unsure := prep.unsure,
                            usesAtomics := prep.usesAtomics, trkR, trkW, ibAllocs := ibSet,
                            strict := jBool opts "strict_memflags" }
  let mut r : Finder.Run := {
    ms := ms0, races := jBool opts "races" true, exitBeforeBarrier := jBool opts "exit_before_barrier" true,
    reportSuspect := jBool opts "report_suspect" true,
    wanted := (case.getObjValAs? (Array (String × Nat)) "wanted").toOption.getD #[],
    rc, rd := { hasIb := !s.ibAllocs.isEmpty }, tgIds := Std.HashSet.ofList tgAllocsAll.toList, viewHolders := st.holders,
    sparse := s.sparse.fold (fun m id sp =>
      let lim := if s.autoSparse.contains id then autoSparseLimit sp else s.limit
      m.insert id (Sparse.data sp lim, Sparse.states sp lim)) {},
    hz := { track, seeded }, tr := ← traceOf c,
    pf := if hzCase.any (jBool · "simd") then some { abase := info.fold (fun m id i => m.insert id i.abase) {} } else none }
  let tooLarge (r : Finder.Run) : Bool :=
    let pgs := s.sparse.fold (fun acc id _ =>
      if s.autoSparse.contains id then acc
      else match r.ms.get? id with | some (c, _) => acc ++ c.pg.toArray | none => acc) #[]
    !pgs.isEmpty && (pgs.any (·.over) || pgs.foldl (· + ·.touched) 0 > s.limit)
  let start := mkFinderStart q cfg.kfn args draw
  let mut g : FGrid := { m := m0, r }
  for th in ← inits c do
    g := { g with r := { g.r with epoch := 0, init := true }.startTg 1, perTg := #[0] }
    match FGrid.run { cfg with inInit := true } tgAllocsAll g 0 0 (start #[th] 0 g.m) with
    | .error why => return .error why
    | .ok g' =>
      if !g'.parked.isEmpty then return .error "a static initialiser spin-waits"
      if g'.stopped then return .error "a static initialiser past its step budget"
      if !g'.r.order.isEmpty then return .error "a finding in a static initialiser"
      g := { g' with r := { g'.r with init := false }, perTg := #[], lins := g.lins.push none }
  let maxTotal := jNat? case "max_total_steps"
  let mut (ran, usedPar) : Array Json × Bool := (#[], false)
  let tgsArr ← match onlyTgs with | some ts => pure ts | none => arr case "threadgroups"
  let gs ← groupSpec c
  let rasterRest := onlyTgs.isNone && jBool case "raster_rest"
  let headTgs ← tgsArr.mapM dim3Of
  let headSet : Std.HashSet (Nat × Nat × Nat) :=
    if rasterRest then headTgs.foldl (fun hs tg => hs.insert (tg.x, tg.y, tg.z)) {} else {}
  let totalLen := if rasterRest then headTgs.size + gs.tpg.x * gs.tpg.y * gs.tpg.z else headTgs.size
  let xy := gs.tpg.x * gs.tpg.y
  let tgAt (idx : Nat) : Option Dim3 :=
    if idx < headTgs.size then some headTgs[idx]!
    else
      let r := idx - headTgs.size
      let (x, y, z) := (r % gs.tpg.x, (r / gs.tpg.x) % gs.tpg.y, r / xy)
      if headSet.contains (x, y, z) then none else some ⟨x, y, z⟩
  let runSeqTg (g : FGrid) (lin : Nat) (init : Array Th) : E (Except String FGrid) := do
    let (idx, m0, r0) := (g.perTg.size, g.m, g.r)
    let g := { g with m := {}, r := { ms := {} } }
    let st := start init lin (← ok (freshTg s m0))
    let (ms, r0) := (r0.ms, { r0 with ms := {} })
    let g1 := { g with r := { r0 with ms := freshSh ms, epoch := 0 }.startTg init.size,
                       perTg := g.perTg.push 0, lins := g.lins.push (some lin) }
    pure (FGrid.run cfg tgAllocsAll g1 idx lin st >>= fun g =>
      if g.parked.isEmpty || g.r.done || g.stopped then pure g else FGrid.resume cfg tgAllocsAll g)
  let checkLimits (edl : Option Nat) : IO (Bool × Bool) := do
    let now ← IO.monoMsNow
    if deadline.any (now ≥ ·) then return (true, true)
    if edl.any (now ≥ ·) then return (false, true)
    return (false, false)
  let checkPost (g : FGrid) : IO (Sum String Bool) := do
    if g.r.done || g.stopped then return .inr true
    if maxTotal.any (g.total > ·) then return .inl "total step limit"
    if let some ms := stopAfterMs then if (← IO.monoMsNow) - t0 > ms then return .inr true
    return .inr false
  let runOneSeq (g : FGrid) (tg0 : Dim3) : E (Except String (FGrid × Option (Dim3 × Bool))) := do
    let some (tg, lin, init) ← groupAtDim c gs tg0 | return .ok (g, none)
    match ← runSeqTg g lin init with
    | .error why => return .error why
    | .ok g' => match ← checkPost g' with
      | .inl why => return .error why
      | .inr stop => return .ok (g', some (tg, stop))
  let parBase := tgThreads > 1 && !rc.usesAtomics && s.sparse.isEmpty && s.tex.isEmpty
  let extraStart := if onlyTgs.isSome then none else jNat? case "extra_start"
  let extraTimeMs := if onlyTgs.isSome then none else jNat? case "extra_time_ms"
  let extraFactorMilli := jNat case "extra_factor_milli" 500
  let maxPerWorker := if deadline.isSome || stopAfterMs.isSome || extraTimeMs.isSome then 8 else 64
  let mut (perWorker, seqCooldown, extraDeadline) : Nat × Nat × Option Nat := (4, 0, none)
  let genericSet : Std.HashSet Nat := Id.run do
    let mut gs0 := {}
    for h : i in [0:m0.allocs.size] do if m0.allocs[i].as == 0 then gs0 := gs0.insert (firstId + i)
    return gs0
  let allocSizes := m0.allocs.map (·.data.size)
  let tgAllocsInfo := s.tgAllocs.map fun id => (id, infoSize id)
  let ibAllocsInfo := s.ibAllocs.map fun id => (id, infoSize id)
  let tgNonEmpty (tg : Dim3) := let tsz := tgShape gs tg; tsz.x * tsz.y * tsz.z > 0
  let mut (pos, stopLoop, workerCfgs) : Nat × Bool × Array Finder.Cfg := (0, false, #[])
  while pos < totalLen && !stopLoop do
    if let (some es, some ems) := (extraStart, extraTimeMs) then
      if pos ≥ es && extraDeadline.isNone then
        let now ← IO.monoMsNow
        extraDeadline := some (now + min ems (max 10 ((now - t0) * extraFactorMilli / 1000)))
    let (to, lim) ← checkLimits extraDeadline
    if lim then timedOut := timedOut || to; break
    let scanEnd := match extraStart with | some es => if pos < es then min totalLen es else totalLen | none => totalLen
    let canPar := parBase && seqCooldown == 0 && g.parked.isEmpty && g.r.tr.isNone &&
      g.r.mwLvl == 0 && g.r.wanted.isEmpty && !g.r.done && !g.stopped && scanEnd - pos ≥ 2
    if canPar then
      let waveCap := tgThreads * perWorker
      let mut items : Array (Nat × Dim3) := Array.mkEmpty (min waveCap (scanEnd - pos))
      let mut scan := pos
      while scan < scanEnd && items.size < waveCap do
        let cur := scan; scan := scan + 1
        if let some tg := tgAt cur then if tgNonEmpty tg then items := items.push (cur, tg)
      if items.size ≥ 2 then
        let baseNanSize := g.r.nan.size
        let (outs, workerCfgs') : Array (Option ParOut) × Array Finder.Cfg ← do
          let ((msBase, devIds), mBase, tgs0) := (wrapMsOv g.r.ms g.r.tgIds, g.m, g.r.tgs)
          let rSnap : Finder.Run := { g.r with
            ms := {}, rd := {}, found := {}, order := #[],
            hz := { track := g.r.hz.track, seeded := g.r.hz.seeded }, pf := g.r.pf.map fun p => { abase := p.abase } }
          let nw := min tgThreads items.size
          let (baseChunk, rem) := (items.size / nw, items.size % nw)
          let sliceOf (w : Nat) := let lo := w * baseChunk + min w rem; (lo, lo + baseChunk + (if w < rem then 1 else 0))
          let mut tasks : Array (Task (Finder.Cfg × Array (Option ParOut))) := Array.mkEmpty (nw - 1)
          for w in [1 : nw] do
            let (lo, hi) := sliceOf w
            let slice := (items.extract lo hi).map (·.2)
            let cachedCfg? := workerCfgs[w - 1]?
            tasks := tasks.push (Task.spawn fun _ =>
              let wCfg := cachedCfg?.getD (buildWorkerCfgFromPrep mod kernel ftz nax naxCoopVerified naxConvVerified rcp? math? s.globals
                prep genericSet allocSizes cap info' extents' stores' annotated pl st s.unbound s.fcDefined s.rtHandles dx)
              (wCfg, runParChunk wCfg s args gs mBase msBase devIds rSnap tgAllocsInfo slice (tgs0 + lo) ibAllocsInfo draw))
          let (lo0, hi0) := sliceOf 0
          let mut outs := runParChunk cfg s args gs mBase msBase devIds rSnap tgAllocsInfo ((items.extract lo0 hi0).map (·.2)) tgs0 ibAllocsInfo draw
          let mut cfgs := workerCfgs
          for h : i in [0 : tasks.size] do
            let (wCfg, wOut) := tasks[i].get
            if i ≥ cfgs.size then cfgs := cfgs.push wCfg
            outs := outs ++ wOut
          pure (outs, cfgs)
        workerCfgs := workerCfgs'
        let mut (batchW, fellBack) : BatchWrites × Bool := ({}, false)
        for i in [0 : items.size] do
          if i > 0 then
            let (to, lim) ← checkLimits extraDeadline
            if lim then timedOut := timedOut || to; stopLoop := true; break
          let (cur, tg) := items[i]!
          let committed := outs[i]!.bind fun o => if canCommit g baseNanSize batchW o then some o else none
          if let some o := committed then
            usedPar := true; ran := ran.push (coords tg)
            let g1 := g; g := { m := {}, r := { ms := {} } }
            let (g', bw') := commitPar g1 batchW o
            g := g'; batchW := bw'; pos := cur + 1
            match ← checkPost g with
            | .inl why => return .error why
            | .inr stop => if stop then stopLoop := true; break
          else
            let g1 := g; g := { m := {}, r := { ms := {} } }
            match ← runOneSeq g1 tg with
            | .error why => return .error why
            | .ok (g', none) => g := g'; pos := cur + 1; continue
            | .ok (g', some (tg', stop)) =>
              g := g'; ran := ran.push (coords tg'); pos := cur + 1; fellBack := true
              if stop then stopLoop := true
              break
        if !fellBack && !stopLoop then pos := scan; perWorker := min maxPerWorker (perWorker * 2)
        else if fellBack then perWorker := 1; seqCooldown := 4
        continue
      else if items.isEmpty then pos := scan; continue
      else
        let g1 := g; g := { m := {}, r := { ms := {} } }
        match ← runOneSeq g1 items[0]!.2 with
        | .error why => return .error why
        | .ok (g', none) => g := g'; pos := scan; continue
        | .ok (g', some (tg', stop)) =>
          g := g'; ran := ran.push (coords tg'); pos := scan
          if stop then break
          continue
    if seqCooldown > 0 then seqCooldown := seqCooldown - 1
    let cur := pos; pos := pos + 1
    let some tg0 := tgAt cur | continue
    -- Move `g` out of loop state so `runSeqTg` keeps RC=1 uniqueness.
    let g1 := g; g := { m := {}, r := { ms := {} } }
    match ← runOneSeq g1 tg0 with
    | .error why => return .error why
    | .ok (g', none) => g := g'; continue
    | .ok (g', some (tg', stop)) =>
      g := g'; ran := ran.push (coords tg')
      if stop then break
  if !g.parked.isEmpty && !g.r.done && !g.stopped then
    match FGrid.resume cfg tgAllocsAll g with
    | .error why => return .error why
    | .ok g' => g := g'
    for p in g.parked do
      if g.r.done || g.stopped then break
      match FGrid.finishStuck cfg tgAllocsAll g p with
      | .error why => return .error why
      | .ok g' => g := g'
  if tooLarge g.r then return .error "buffer too large: the pages of the sparse buffers it touches"
  r := g.r
  let (m, total, notes, inactive) := (g.m, g.total, g.notes, g.inactive)
  if r.order.any fun k => (r.found.get? k).any fun f => f.origin.any (st.holders.contains ·.alloc) then
    return .error "a value read from a view of an MTLBuffer"
  let findings := r.order.filterMap fun k => (r.found.get? k).map fun f =>
    let j := findingJson names info prep.allocas r.ovf f s.tex
    let j := match f.race with | some i => if i.tmpl.name == "tg_sg" then divergentJson mod j f.line i.rline else j | none => j
    if f.raw.isSome then rawJson st j f else j
  let cutAt := g.cut.back?.bind (ran[·]?)
  let (dxOut, dxViewMap) ← match dx with
    | some _ =>
      let (fields, views) ← dxViewsData c g.m r (← (g.cut.filterMap (ran[·]?)).mapM dim3Of)
      if writeDisk then
        for (k, (data, cls)) in views.toList do
          IO.FS.writeBinFile (dir / s!"dx{k}.data") data
          IO.FS.writeBinFile (dir / s!"dx{k}.cls") cls
      pure (fields, views)
    | none => pure ([], ({} : Std.HashMap Nat (ByteArray × ByteArray)))
  let ranW := (List.range ran.size).toArray.filterMap fun i => if g.cut.contains i then none else ran[i]?
  let hzJ : List (String × Json) ← if hzCase.isNone then pure [] else do
    let kOf := s.created.foldl (fun h k => match s.caseIds.get? k with | some id => if h.contains id then h else h.insert id k | none => h) ({} : Std.HashMap Nat Nat)
    let uses := r.hz.uses.filterMap fun f => f.origin.bind fun o => (kOf.get? o.alloc).map fun k =>
      let use := ((findingJson names info prep.allocas r.ovf f).getObjValD "fact").getObjValD "use"
      Json.arr #[f.useLine, use, f.originLine, !f.definite || !f.note.isEmpty, k, o.off, o.bytes]
    let simd : List (String × Json) := match r.pf with
      | some pf =>
        let rows := pf.lines.toArray.qsort fun ((s1, l1, w1), _) ((s2, l2, w2), _) =>
          if s1 != s2 then s1 < s2 else if l1 != l2 then l1 < l2 else (!w1 && w2)
        [("simd", Json.arr (rows.map fun ((sp, line, w), c) => Json.arr (#[(sp : Json), line, w] ++ c.map (fun (x : Nat) => (x : Json))))),
         ("simd_dropped", pf.dropped)]
      | none => []
    let accJ ← if writeDisk then hzOut dir s hzTrack r m else pure (hzRows s hzTrack r)
    pure ([("access", accJ), ("unwritten", Json.arr uses),
           ("mw_saturated", decide (r.mw > Finder.mwBudget)), ("timed_out", timedOut)] ++ simd)
  pure (.ok (Json.mkObj (([("status", "ok"), ("threadgroups", Json.arr ranW), ("steps", total),
    ("stopped_nonterminating", g.stopped), ("cut", cutAt.getD Json.null),
    ("steps_per_threadgroup", jNatArr g.perTg.toList),
    ("memory", if noMem then Json.mkObj [] else changed c m),
    ("findings", Json.arr findings), ("inexact", inexactJson notes inactive), ("read_tainted", r.rt),
    ("generated", Json.bool (s.generated || s.sparse.fold (fun g id sp => g || match r.ms.get? id with
      | some (c, _) => Sparse.touchedGenerated sp c | none => false) false)),
    ("reproduced", r.done && r.stopped.isNone)] : List (String × Json)) ++ hzJ ++
    (if timedOut && hzCase.isNone then [("timed_out", Json.bool true)] else []) ++
    jOptField "trace" traceJson r.tr ++ jOptField "stopped" Json.str r.stopped ++ dxOut), usedPar, ran, dxViewMap))

/-- The finder (`Sem.Finder`): memory, steps and findings; `.error` when it falls back. -/
def finder (c : Case) (dir : System.FilePath := ".") (dx : Option DiffExec.Opts := none)
    (stopAfterMs : Option Nat := none) (mem0 : Option Mem := none)
    (forceSeq : Bool := false) (onlyTgs : Option (Array Json) := none) :
    E (Except String (Json × Bool × Array Json)) := do
  match ← finderCore c dir dx stopAfterMs mem0 forceSeq onlyTgs true with
  | .ok (j, usedPar, ranTgs, _) => pure (.ok (j, usedPar, ranTgs))
  | .error why => pure (.error why)

/-- Module facts for Python messages/monitor selection: functions, textures, and finding-referenced instructions. -/
def airFacts (mod : Module) (kernel : String) (j : Json) : Json := Id.run do
  let mut lines : Std.HashSet Nat := {}
  for f in jArr j "findings" do
    for l in [jNat? f "line", jNat? (f.getObjValD "extra") "origin_line"] do
      if let some l := l then lines := lines.insert l
  let mut instrs : Array Json := #[]
  if !lines.isEmpty then
    for f in mod.functions do
      for b in f.blocks do
        for i in b.instrs do
          if lines.contains i.line then
            let callee : Json := match i.op with | .call g .. => if g == Parse.indirectCallee then .null else Json.str g | _ => .null
            instrs := instrs.push (Json.arr #[i.line, (AIRLean.IR.Dump.op i.op).1, jStrArr i.flags, callee])
  let tex := ((mod.kernels.find? (·.name == kernel)).map (·.args)).getD [] |>.filterMap fun a =>
    if a.kind == .texture then some (Json.arr #[jOptNat a.location, Json.str a.name]) else none
  return Json.mkObj [("functions", jStrArr (mod.functions.map (·.name))), ("textures", Json.arr tex.toArray), ("instrs", Json.arr instrs)]

/-- Attach `setup` (`Case.info`, threadgroup allocations, `airFacts`) when built from a launch. -/
def withSetup (c : Case) (j : Json) : Json :=
  if c.info.isNull then j else
  let tg := c.s.tgAllocs.map fun id => Json.arr #[Json.str ((c.s.pyNames.get? id).getD ""), ((c.s.tgSizes.get? id).getD 0 : Nat)]
  j.setObjVal! "setup" ((c.info.setObjVal! "tg" (Json.arr tg)).setObjVal! "air" (airFacts c.mod c.kernel j))

def hasDefinite (j : Json) : Bool :=
  ((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).any fun f =>
    (f.getObjValAs? String "tier").toOption == some "definite"

/-- True when a Stage D (`diffexec`) run recorded any differential probe hit. -/
def hasDxProbeHit (j : Json) : Bool :=
  match j.getObjVal? "dx" with
  | .ok dx@(.obj _) =>
    dx.getObjValD "branch" != .null || dx.getObjValD "dst" != .null ||
    jNat dx "rounded" 0 > 0 || jNat dx "round_failed" 0 > 0
  | _ => false

/-- True when a Stage D (`diffexec`) run produced view buffers used for GPU comparison. -/
def hasDxViews (j : Json) : Bool :=
  !((j.getObjValAs? (Array Json) "dx_views").toOption.getD #[]).isEmpty

/-- True when a parallel-TG run has findings, unwritten uses, Stage D probe hits/views, or a stopped/nonterminating state and must be rechecked sequentially. -/
def needsSeqRecheck (j : Json) : Bool :=
  !((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).isEmpty ||
  !((j.getObjValAs? (Array Json) "unwritten").toOption.getD #[]).isEmpty ||
  j.getObjValD "stopped" != .null || j.getObjValD "stopped_nonterminating" == .bool true ||
  hasDxProbeHit j || hasDxViews j

theorem hasDefinite_implies_needsSeqRecheck (j : Json) (h : hasDefinite j = true) : needsSeqRecheck j = true := by
  unfold hasDefinite at h; unfold needsSeqRecheck
  obtain ⟨_, hi, _⟩ := Array.any_eq_true.mp h
  have hne : ((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).isEmpty = false := by
    cases he : ((j.getObjValAs? (Array Json) "findings").toOption.getD #[]).isEmpty with
    | false => rfl | true => rw [Array.isEmpty_iff.mp he] at hi; simp at hi
  simp [hne]

def parSeqAgree (j jSeq : Json) : Bool :=
  ["findings", "threadgroups", "steps", "steps_per_threadgroup", "read_tainted", "generated",
   "stopped", "stopped_nonterminating", "cut", "inexact", "memory", "reproduced", "access",
   "unwritten", "mw_saturated", "simd", "simd_dropped", "dx", "dx_views"].all fun k => j.getObjValD k == jSeq.getObjValD k

private def parErrJson (reason : String) : String := (errJson reason).compress

/-- Pure decision step of `recheckPar`. -/
def recheckParVerdict (usedPar : Bool) (j : Json) (seq : Option (Except String Json)) : Except String Json :=
  if !usedPar then .ok j
  else
    let jPar := j.setObjVal! "used_par" (Json.bool true)
    if !needsSeqRecheck j then .ok jPar
    else match seq with
      | some (.ok jSeq) =>
        if parSeqAgree j jSeq then .ok (jPar.setObjVal! "seq_rechecked" (Json.bool true))
        else .error (parErrJson "parallel-tg finding disagreed with sequential recheck")
      | some (.error why) => .error (parErrJson s!"parallel-tg finding failed sequential recheck: {why}")
      | none => .error (parErrJson "parallel-tg finding missing sequential recheck")

theorem parSeqAgree_findings_eq (j jSeq : Json) (h : parSeqAgree j jSeq = true) :
    (j.getObjValD "findings" == jSeq.getObjValD "findings") = true :=
  List.all_eq_true.mp h "findings" (by simp)

theorem recheckParVerdict_needs_agreed (j out : Json) (seq : Option (Except String Json))
    (hneed : needsSeqRecheck j = true) (hok : recheckParVerdict true j seq = .ok out) :
    ∃ jSeq, seq = some (.ok jSeq) ∧ parSeqAgree j jSeq = true ∧
      (j.getObjValD "findings" == jSeq.getObjValD "findings") = true := by
  unfold recheckParVerdict at hok; simp [hneed] at hok
  cases seq with
  | none => simp at hok
  | some r => cases r with
    | error _ => simp at hok
    | ok jSeq =>
      simp only at hok; split at hok
      · next hagree => exact ⟨jSeq, rfl, hagree, parSeqAgree_findings_eq j jSeq hagree⟩
      · simp at hok

theorem recheckParVerdict_definite_agreed (j out : Json) (seq : Option (Except String Json))
    (hdef : hasDefinite j = true) (hok : recheckParVerdict true j seq = .ok out) :
    ∃ jSeq, seq = some (.ok jSeq) ∧ parSeqAgree j jSeq = true ∧
      (j.getObjValD "findings" == jSeq.getObjValD "findings") = true :=
  recheckParVerdict_needs_agreed j out seq (hasDefinite_implies_needsSeqRecheck j hdef) hok

theorem recheckParVerdict_unrechecked_no_definite (j out : Json)
    (hok : recheckParVerdict true j none = .ok out) :
    hasDefinite j = false ∧ needsSeqRecheck j = false := by
  have hneed : needsSeqRecheck j = false := by
    cases hn : needsSeqRecheck j with
    | false => rfl | true => obtain ⟨_, hs, _, _⟩ := recheckParVerdict_needs_agreed j out none hn hok; cases hs
  exact ⟨(by cases hd : hasDefinite j with
    | false => rfl | true => have := hasDefinite_implies_needsSeqRecheck j hd; rw [hneed] at this; cases this), hneed⟩

/-- Byte-for-byte equality of Stage D `(data, cls)` view maps. -/
def dxViewsEqual (a b : Std.HashMap Nat (ByteArray × ByteArray)) : Bool :=
  a.size == b.size &&
  a.toList.all fun (k, (da, ca)) =>
    match b.get? k with
    | some (db, cb) => da.data == db.data && ca.data == cb.data
    | none => false

/-- Re-run parallel-TG launches that need verification sequentially using `reload`, also returning
any sequential Stage D view buffers; disagreement exits 4. -/
def recheckParWithViews (reload : E Case) (dir : System.FilePath) (j : Json) (usedPar : Bool)
    (ranTgs : Array Json) (writeDisk : Bool := true) (dx : Option DiffExec.Opts := none)
    (parViews? : Option (Std.HashMap Nat (ByteArray × ByteArray)) := none) :
    E (Json × Option (Std.HashMap Nat (ByteArray × ByteArray))) := do
  let mustRecheck := needsSeqRecheck j || dx.isSome
  if !usedPar || !mustRecheck then
    return (← liftExcept (recheckParVerdict usedPar j none), none)
  let cSeq ← reload
  let m0 := cSeq.s.mem
  let (seq, seqViews) := match ← finderCore { cSeq with s := { cSeq.s with mem := {} } } dir dx none (some m0) true (some ranTgs) writeDisk with
    | .ok (jSeq, _, _, viewsSeq) => (some (.ok jSeq), some viewsSeq)
    | .error why => (some (.error why), none)
  let checked ←
    if needsSeqRecheck j then liftExcept (recheckParVerdict usedPar j seq)
    else match seq with
      | some (.ok jSeq) =>
        if parSeqAgree j jSeq then
          pure ((j.setObjVal! "used_par" (Json.bool true)).setObjVal! "seq_rechecked" (Json.bool true))
        else throw (parErrJson "parallel-tg Stage D run disagreed with sequential recheck")
      | some (.error why) => throw (parErrJson s!"parallel-tg Stage D run failed sequential recheck: {why}")
      | none => throw (parErrJson "parallel-tg Stage D run missing sequential recheck")
  if let (some pv, some sv) := (parViews?, seqViews) then
    if !dxViewsEqual pv sv then
      throw (parErrJson "parallel-tg Stage D view bytes disagreed with sequential recheck")
  pure (checked, seqViews)

/-- Re-run parallel-TG launches that need verification sequentially using `reload`; disagreement exits 4. -/
def recheckParWith (reload : E Case) (dir : System.FilePath) (j : Json) (usedPar : Bool)
    (ranTgs : Array Json) (writeDisk : Bool := true) (dx : Option DiffExec.Opts := none) : E Json := do
  return (← recheckParWithViews reload dir j usedPar ranTgs writeDisk dx).1

/-- Re-run parallel-TG launches that need verification sequentially; disagreement exits 4. -/
def recheckPar (dir : System.FilePath) (rcp? : Option ByteArray) (math? : Option MathTab.Tab)
    (j : Json) (usedPar : Bool) (ranTgs : Array Json) (cache? : Option EvalCache := none) : E Json :=
  recheckParWith (load dir rcp? math? true cache?) dir j usedPar ranTgs true

/-- Stage D's reference run (`Sem.DiffExec`, case key `diffexec`), with sequential recheck on parallel hits. -/
def dxRun (dir : System.FilePath) (c : Case) (j : Json) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) (cache? : Option EvalCache := none) : E Json := do
  if !c.s.sparse.isEmpty then unsupported "a sparse buffer binding"
  let o := DiffExec.prepare c.mod c.prog c.rules c.ftz
  let o := { o with mc := (jNat? j "mc_seed").map (·.toUInt64), round := jNat j "round" 0,
                    mcRel := (j.getObjValAs? Float "mc_rel").toOption.getD o.mcRel, noapx := jBool j "noapprox" }
  match ← finderCore c dir (some o) (jNat? j "stop_after_ms") none false none true with
  | .ok (jOut, usedPar, ranTgs, views) =>
    let (jChecked, _) ← recheckParWithViews (load dir rcp? math? false cache?) dir jOut usedPar ranTgs true (some o) (some views)
    pure (withSetup c jChecked)
  | .error why => unsupported s!"finder: {why}"

/-- Run the finder, falling back to plain evaluator with `findings_unsupported` (unless `findings_only`). -/
def run (dir : System.FilePath) (trace : Bool := false) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) (cache? : Option EvalCache := none) : E Json := do
  let c ← load dir rcp? math? (!trace) cache?
  if trace then return ← plain c true
  if let .ok j := c.case.getObjVal? "diffexec" then return ← dxRun dir c j rcp? math? cache?
  let findingsOnly := jBool c.case "findings_only"
  let (cRun, mem0) := if findingsOnly then ({ c with s := { c.s with mem := {} } }, some c.s.mem) else (c, none)
  match ← finder cRun dir none none mem0 with
  | .ok (j, usedPar, ranTgs) => pure (withSetup cRun (← recheckPar dir rcp? math? j usedPar ranTgs cache?))
  | .error why =>
    if findingsOnly then unsupported s!"finder: {why}"
    else
      let j ← tryCatch (plain c false) fun e => match Json.parse e with
        | .ok j => throw (j.setObjVal! "findings_unsupported" why).compress | .error _ => throw e
      pure (j.setObjVal! "findings_unsupported" why)

/-- Pure in-memory Stage B / Stage D runner (zero disk I/O, including on `recheckPar`).
Returns the result JSON and optional in-memory Stage D `(data, cls)` view buffers. -/
def runInMemory (caseJson : Json) (files : Std.HashMap String ByteArray) (mod : AIRLean.IR.Module)
    (airSha256 : String) (info : Json := .null) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) (cache? : Option EvalCache := none) :
    E (Json × Std.HashMap Nat (ByteArray × ByteArray)) := do
  let reload := loadInMemory caseJson files mod airSha256 info rcp? math? true cache?
  let c ← reload
  if let .ok j := c.case.getObjVal? "diffexec" then
    if !c.s.sparse.isEmpty then unsupported "a sparse buffer binding"
    let o := DiffExec.prepare c.mod c.prog c.rules c.ftz
    let o := { o with mc := (jNat? j "mc_seed").map (·.toUInt64), round := jNat j "round" 0,
                      mcRel := (j.getObjValAs? Float "mc_rel").toOption.getD o.mcRel, noapx := jBool j "noapprox" }
    match ← finderCore c "." (some o) (jNat? j "stop_after_ms") none false none false with
    | .ok (jOut, usedPar, ranTgs, views) =>
      let (jChecked, seqViews?) ← recheckParWithViews reload "." jOut usedPar ranTgs false (some o) (some views)
      return (withSetup c jChecked, seqViews?.getD views)
    | .error why => unsupported s!"finder: {why}"
  let findingsOnly := jBool c.case "findings_only"
  let (cRun, mem0) := if findingsOnly then ({ c with s := { c.s with mem := {} } }, some c.s.mem) else (c, none)
  match ← finderCore cRun "." none none mem0 false none false with
  | .ok (j, usedPar, ranTgs, views) =>
    let jChecked ← recheckParWith reload "." j usedPar ranTgs false
    pure (withSetup cRun jChecked, views)
  | .error why =>
    if findingsOnly then unsupported s!"finder: {why}"
    else
      let j ← tryCatch (plain c false) fun e => match Json.parse e with
        | .ok j => throw (j.setObjVal! "findings_unsupported" why).compress | .error _ => throw e
      pure (j.setObjVal! "findings_unsupported" why, {})

/-- `--births` / `--precision`: NaN-birth or shadow-precision observer run. -/
def observe (dir : System.FilePath) (mode : String) (rcp? : Option ByteArray := none)
    (math? : Option MathTab.Tab := none) (cache? : Option EvalCache := none) : E Json := do
  let c ← load dir rcp? math? false cache?
  let s := c.s
  if !s.sparse.isEmpty then unsupported "a sparse buffer"
  if c.needRcp then unsupported "a fast fp32 division without the reciprocal table (--rcp)"
  let cfg : AIRLean.Nan.Run.Cfg := {
    ops := c.ops, prog := { c.prog with yieldShared := true }, cd := c.cd,
    cap := c.cap, approxAt := ApproxRules.approxAt c.ftz c.rules }
  let (tgs, ins, fresh) := ((← groups c).map fun (_, lin, ths) => (lin, ths), ← inits c, freshTg s)
  if mode == "births" then
    let mut gen : Std.HashMap Nat (Array (Nat × Nat)) := {}
    for id in s.genGlobals do gen := gen.insert id #[(0, ((s.mem.get? id).map (·.data.size)).getD 0)]
    for a in ← arr c.case "allocs" do
      let some id := (jNat? a "id").bind s.caseIds.get? | continue
      let rs := ((a.getObjValAs? (Array (Array Nat)) "generated").toOption.getD #[]).filterMap fun r =>
        match r[0]?, r[1]? with | some lo, some hi => some (lo, hi) | _, _ => none
      if !rs.isEmpty then gen := gen.insert id rs
    let g0 : AIRLean.Nan.BirthRun.G := {
      size := c.cd.size, gen,
      fresh := fun a => s.tgAllocs.contains a || s.ibAllocs.contains a || a ≥ 2 ^ 23, callFlags := AIRLean.Nan.BirthRun.callFlagsOf c.mod }
    let r := AIRLean.Nan.Run.runAll cfg AIRLean.Nan.BirthRun.obs s.mem fresh ins tgs g0
    pure (Json.mkObj [("status", "ok"), ("births", r.g.json), ("stopped", jOptStr r.stopped)])
  else
    let r := AIRLean.Nan.Run.runAll cfg AIRLean.Nan.ShadowRun.obs s.mem fresh ins tgs { bits := jNat? c.case "bits" }
    pure (Json.mkObj [("status", "ok"), ("sites", r.g.json), ("precursors", r.g.precursorsJson), ("stopped", jOptStr r.stopped)])

/-- Build symbolic executor input for `dir` (after running static initialisers). -/
def symbInput (dir : System.FilePath) (c : Case) (cadical : String) : E AIRLean.Symb.Search.Input := do
  let mem := (← runPlainInits c (GroupEval.next c.ops c.prog c.cd c.cap) { m := c.s.mem }).m
  let finderOn (tg : Dim3) : IO (Except String Json) := do
    let case := (c.case.setObjVal! "threadgroups" (Json.arr #[coords tg])).setObjVal! "findings_only" true
    match ← (finder { c with case } dir).run with
    | .ok (.ok (j, _, _)) => pure (match j.getObjValAs? String "stopped" with | .ok w => .error w | .error _ => .ok j)
    | .ok (.error why) => pure (.error s!"finder: {why}")
    | .error e => pure (.error (errReason e))
  let run ← liftExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
  let dispatch ← liftExcept (Json.parse (← IO.FS.readFile (dir / jStr run "dispatch" "dispatch.json")))
  return { mod := c.mod, kernel := c.kernel, L := c.L, ops := c.ops, ftz := c.ftz, gv := c.gv,
           mem, names := c.s.pyNames, case := c.case, info := c.info,
           args := c.args.map fun | .val v | .approxVal v => .inl v | .builtin n t => .inr (n, t),
           caseIds := c.s.caseIds, sparse := c.s.sparse.fold (fun m id sp => m.insert id sp.size) {},
           tgAllocs := c.s.tgAllocs ++ c.s.ibAllocs, finder := finderOn, cadical, dispatch }

/-- Materialise a concrete resized launch into a temp directory for symbolic-size mode. -/
def symbReload (dir : System.FilePath) (cadical : String) (rcp? : Option ByteArray)
    (math? : Option MathTab.Tab) (tmps : IO.Ref (Array System.FilePath)) (dc : Json)
    (resized : Array (Nat × Nat)) (cache? : Option EvalCache := none) : IO (Except String AIRLean.Symb.Search.Input) := do
  try
    let tmp ← IO.FS.createTempDir
    tmps.modify (·.push tmp)
    let run ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
    let air := jStr run "air" "kernel.ll"
    if !(System.FilePath.mk air).isAbsolute then IO.FS.writeBinFile (tmp / air) (← IO.FS.readBinFile (dir / air))
    let mut (out, src) : Array Json × Std.HashMap Nat ByteArray := (#[], {})
    for e in jArr run "snapshots" do
      let .arr #[.str kind, posJ, .str k, .str f] := e | continue
      let .ok pos := posJ.getNat? | continue
      let bytes ← IO.FS.readBinFile (dir / f)
      if kind == "buffers" && k == "data" && resized.any (·.1 == pos) then src := src.insert pos bytes; continue
      IO.FS.writeBinFile (tmp / f) bytes; out := out.push e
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
    IO.FS.writeFile (tmp / jStr run "dispatch" "dispatch.json") (dc.compress ++ "\n")
    IO.FS.writeFile (tmp / "launch.json") (run.setObjVal! "snapshots" (Json.arr out)).compress
    match ← (do symbInput tmp (← load tmp rcp? math? false cache?) cadical).run with
    | .ok i => pure (.ok i) | .error e => pure (.error (errReason e))
  catch e => pure (.error s!"concrete launch: {e}")

/-- `--symb` / `--symb-debug`: Stage C all-threads or symbolic-size check. -/
def symb (dir : System.FilePath) (cadical : String) (debug : Bool) (rcp? : Option ByteArray)
    (math? : Option MathTab.Tab) (emitSeal : Bool := true) (cache? : Option EvalCache := none) : E Json := do
  let c ← load dir rcp? math? false cache?
  let inp ← symbInput dir c cadical
  let key := (c.case.getObjVal? "symb").toOption.getD (Json.mkObj [])
  let o := AIRLean.Symb.Search.SOpts.ofJson key
  match key.getObjVal? "sizes" with
  | .ok sj =>
    let so ← liftExcept (AIRLean.Symb.Search.SizeOpts.ofJson sj)
    let o := { o with
      budgetS := if (key.getObjVal? "budget_s").isOk then o.budgetS else 120
      conflicts := if (key.getObjVal? "conflicts").isOk then o.conflicts else 2 * AIRLean.Symb.Search.CONFLICTS }
    let tmps ← IO.mkRef #[]
    let r ← (AIRLean.Symb.Search.checkSymbolicSizes inp o so (fun dc resized => symbReload dir cadical rcp? math? tmps dc resized cache?) emitSeal).toBaseIO
    for t in ← tmps.get do try IO.FS.removeDirAll t catch _ => pure ()
    pure (withSetup c (← (show IO Json from IO.ofExcept r)))
  | .error _ => pure (withSetup c (← AIRLean.Symb.Search.checkAllThreads inp o debug emitSeal))

/-- Locate `cadical`: `AIRLEAN_CADICAL`, sibling binary, `$LEAN_SYSROOT/bin/cadical`, `elan which`, else `"cadical"`. -/
def cadicalPath : IO String := do
  if let some p ← IO.getEnv "AIRLEAN_CADICAL" then if !p.isEmpty then return p
  let app ← IO.appPath
  if let some dir := app.parent then
    let sib := dir / "cadical"
    if ← sib.pathExists then return sib.toString
  if let some sr ← IO.getEnv "LEAN_SYSROOT" then
    let p : System.FilePath := sr / "bin" / "cadical"
    if ← p.pathExists then return p.toString
  let lean := (app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)).getD "."
  let elan ← match ← IO.getEnv "HOME" with
    | some h => let p : System.FilePath := h / ".elan" / "bin" / "elan"; pure (if ← p.pathExists then p.toString else "elan")
    | none => pure "elan"
  try
    let out ← IO.Process.output { cmd := elan, args := #["which", "cadical"], cwd := lean }
    if out.exitCode == 0 then
      let s := out.stdout.trimAscii.toString
      if !s.isEmpty then return s
  catch _ => pure ()
  return "cadical"

private def jsonlLoop (handle : String → IO (Json × Bool)) : IO UInt32 := do
  let (stdin, out) := (← IO.getStdin, ← IO.getStdout)
  let mut failed := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let (j, isErr) ← handle trimmed
    if isErr then failed := true
    out.putStrLn j.compress
    out.flush
  return if failed then 4 else 0

/-- `leaneval --case`: export each launch directory's finder case to `DIR/case/`. -/
def dumpCases : IO UInt32 := jsonlLoop fun s => do
  let dir : System.FilePath := s
  let r ← try (do
      let run ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "launch.json")))
      let air ← IO.FS.readBinFile (dir / jStr run "air" "kernel.ll")
      let mod ← match Kernel.parseKernel air (← IO.ofExcept (reqStr run "kernel")) with
        | .ok m => pure m | .error e => throw (IO.userError s!"parse error at line {e.line}: {e.msg}")
      match ← AIRLean.Rec.FinderCase.build dir mod with
      | .error e => pure (unsupportedJson e)
      | .ok (c, files, info) =>
        IO.FS.createDirAll (dir / "case")
        IO.FS.writeFile (dir / "case" / "case.json") c.compress
        IO.FS.writeFile (dir / "case" / "setup.json") info.compress
        for (f, b) in files do IO.FS.writeBinFile (dir / "case" / f) b
        pure (Json.mkObj [("status", "ok")]))
    catch e => pure (errJson (toString e))
  pure (r.setObjVal! "case" (Json.str dir.toString), false)

/-- `leaneval --layout`: emit GEP source-element allocation sizes for requested AIR lines. -/
def layoutFacts : IO UInt32 := jsonlLoop fun line => do
  let r ← try (do
      let q ← IO.ofExcept (Json.parse line)
      let air ← IO.FS.readBinFile (← IO.ofExcept (q.getObjValAs? String "air"))
      let lines ← IO.ofExcept (q.getObjValAs? (Array Nat) "lines")
      match Parse.parseModule air with
      | .error e => pure (unsupportedJson s!"parse error at line {e.line}: {e.msg}")
      | .ok mod =>
        let L := Layout.ofModule mod
        let mut src : Std.HashMap Nat Ty := {}
        for f in mod.functions do for b in f.blocks do for i in b.instrs do
          if let .gep ty _ _ := i.op then src := src.insert i.line ty
        let alloc := lines.map fun n => jOptNat (src.get? n |>.bind fun ty => (L.info ty).toOption.map (·.alloc))
        pure (Json.mkObj [("status", "ok"), ("alloc", Json.arr alloc)]))
    catch e => pure (errJson (toString e))
  pure (r, false)

inductive CliMode where
  | run | finder | births | precision | symb (debug : Bool) | dumpCase | layout
  deriving BEq

structure CliOpts where
  mode : Option CliMode := none
  trace : Bool := false
  rcpPath : Option String := none
  mathPath : Option String := none
  cadicalPath : Option String := none

private def modeFlags : List (String × CliMode) :=
  [("--case", .dumpCase), ("--layout", .layout), ("--finder", .finder), ("--births", .births),
   ("--precision", .precision), ("--symb", .symb false), ("--symb-debug", .symb true)]

private def setOptPath (flag : String) (cur : Option String) (v : String) (upd : String → CliOpts) : Except String CliOpts :=
  if cur.isSome then .error s!"duplicate option: {flag}"
  else if v.isEmpty || v.startsWith "--" then .error s!"missing value for {flag}"
  else .ok (upd v)

private def parseCliArgs : List String → CliOpts → Except String CliOpts
  | [], o => .ok o
  | "--trace" :: rest, o => parseCliArgs rest { o with trace := true }
  | "--rcp" :: f :: rest, o => setOptPath "--rcp" o.rcpPath f (fun p => { o with rcpPath := some p }) >>= parseCliArgs rest
  | "--math" :: f :: rest, o => setOptPath "--math" o.mathPath f (fun p => { o with mathPath := some p }) >>= parseCliArgs rest
  | "--cadical" :: p :: rest, o => setOptPath "--cadical" o.cadicalPath p (fun v => { o with cadicalPath := some v }) >>= parseCliArgs rest
  | a :: rest, o => match modeFlags.lookup a with
    | some m => match o.mode with
      | none => parseCliArgs rest { o with mode := some m }
      | some _ => .error s!"conflicting mode flag: {a}"
    | none => .error s!"unknown or incomplete option: {a}"

private def validateCliOpts (o : CliOpts) : Except String CliOpts :=
  let (allowTrace, allowOther, allowCad, traceErr) := match o.mode.getD .run with
    | .dumpCase | .layout => (false, false, false, "")
    | .run | .finder => (true, true, false, "")
    | .births | .precision => (false, true, false, "--trace cannot be combined with --births or --precision")
    | .symb _ => (false, true, true, "--trace cannot be combined with --symb")
  if !allowOther && (o.trace || o.rcpPath.isSome || o.mathPath.isSome || o.cadicalPath.isSome) then
    .error "--case and --layout cannot be combined with other options"
  else if !allowTrace && o.trace then .error traceErr
  else if !allowCad && o.cadicalPath.isSome then .error "--cadical requires --symb or --symb-debug"
  else .ok o

def runCli (args : List String) : IO UInt32 := do
  let opts ← match parseCliArgs args {} >>= validateCliOpts with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"leaneval: {e}"
      IO.eprintln "usage: leaneval [--finder | --births | --precision | --symb | --symb-debug | --case | --layout] [--trace] [--rcp FILE] [--math FILE] [--cadical PATH]"
      return 2
  let mode := opts.mode.getD .run
  match mode with | .dumpCase => return ← dumpCases | .layout => return ← layoutFacts | _ => pure ()
  let rcp? ← opts.rcpPath.mapM fun f => do
    let t ← IO.FS.readBinFile f
    if t.size != 1 <<< 23 then throw (IO.userError s!"{f}: not a reciprocal table")
    pure t
  let math? ← opts.mathPath.mapM fun f => do
    match AIRLean.Sem.MathTab.Tab.ofBytes (← IO.FS.readBinFile f) with
    | .ok t => pure t | .error e => throw (IO.userError s!"{f}: {e}")
  let cad ← match mode with | .symb _ => opts.cadicalPath.getDM cadicalPath | _ => pure ""
  let cache ← EvalCache.new
  jsonlLoop fun path => do
    let r ← try (match mode with
        | .symb dbg => symb path cad dbg rcp? math? true (some cache)
        | .births => observe path "births" rcp? math? (some cache)
        | .precision => observe path "precision" rcp? math? (some cache)
        | _ => run path opts.trace rcp? math? (some cache)).run
      catch e => pure (.error (errJson (toString e)).compress)
    let (outJson, isErr) : Json × Bool := match r with
      | .ok j@(.obj _) => (j.setObjVal! "case" (Json.str path), false)
      | .ok j => (Json.mkObj [("case", Json.str path), ("value", j)], false)
      | .error s => match Json.parse s with
        | .ok j@(.obj _) => (j.setObjVal! "case" (Json.str path), jStr? j "status" == some "error")
        | .ok j => (Json.mkObj [("case", Json.str path), ("status", "error"), ("reason", s)], jStr? j "status" == some "error")
        | .error _ => (Json.mkObj [("case", Json.str path), ("status", "error"), ("reason", s)], true)
    pure (outJson, isErr)

end LeanEval
