import AIRLean.Symb.Exec
import AIRLean.Symb.Solve
import AIRLean.Symb.SymEval
import AIRLean.Rec.Codec
import AIRLean.Verdict.Seal

/-!
# Stage C's all-threads check (`airlean/symb/check.py` `check_all_threads`, `airlean/symb/lean.py`)

`checkAllThreads` explores the kernel for one symbolic thread of the launch (`Search.run`), then
confirms each candidate as the reference `tests/symb_ref/check.py` `_confirm` does: a model of its formula gives a witness
threadgroup (at most `attempts` per candidate, excluding the threadgroups already tried); the
case's finder runs on that one threadgroup and must report a DEFINITE finding of the same kind
and line; and Lean must prove that the fault happens for every value of the unknown data: from
the AIR of the witness thread (`SymEval.formula`, path `air`) when it can build the formula, else
from the search's own terms (`faultQuery`, path `to_query`: the launch's constraints imply the
candidate's formula for the witness thread). Only then is the finding DEFINITE; every other
candidate is a SUSPECT with the reasons. In symbolic-size mode (`Symb/Sizes.lean`) the witness
also gives the host parameters' values: the finder and Lean's proof run on that concrete launch
(`concretize`, loaded by the caller's `Reload`).
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open Lean (Json)

/-- A tool bug (a mismatch between the search and Lean, `airlean/symb/lean.py` `_mismatch`): status `error`. -/
def mismatch {α : Type} (why : String) : IO α :=
  throw (IO.userError s!"tool bug, please report: {why}")

def AIR_KNOWN_LIMIT : Nat := 1 <<< 26
def AIR_FUEL : Nat := 2000000
def PROOF_TIMEOUT : Nat := 20
def REPLAY_LIMIT : Nat := 1 <<< 30

/-- Options of a check (case key `symb`). -/
structure SOpts where
  budgetS : Float := 30
  unroll : Nat := 64
  conflicts : Nat := CONFLICTS
  confirm : Bool := true
  confirmBudgetS : Option Float := none
  attempts : Nat := 3
  /-- the wall clock stops at `wallCap * budgetS` seconds (`engine.WALL_CAP`) -/
  wallCap : Float := WALL_CAP.toFloat
  /-- the directory every query is written to (`engine.DUMP_DIR`, `AIRLEAN_SYMB_DUMP`) -/
  dump : Option String := none

def SOpts.ofJson (j : Json) : SOpts :=
  let num (k : String) : Option Float := match j.getObjVal? k with
    | .ok (.num n) => some n.toFloat
    | _ => none
  let nat (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
  { budgetS := (num "budget_s").getD 30, unroll := (nat "unroll").getD 64,
    conflicts := (nat "conflicts").getD CONFLICTS,
    confirm := (j.getObjValAs? Bool "confirm").toOption.getD true,
    confirmBudgetS := num "confirm_budget_s", attempts := (nat "attempts").getD 3,
    wallCap := (num "wall_cap").getD WALL_CAP.toFloat,
    dump := (j.getObjValAs? String "dump").toOption.filter (!·.isEmpty) }

/-- Maximal runs `[lo, hi)` of bytes whose state is 1 (`ranges` of tests/trim_ref.py). -/
def knownRanges (state : ByteArray) (lo n : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < n do
    if state[lo + i]! == 1 then
      let s := i
      while i < n && state[lo + i]! == 1 do i := i + 1
      out := out.push (s, i)
    else i := i + 1
  return out

/-! ## The engine's context from the case -/

/-- The shared allocations of the case (`Machine.allocs`): size, name and bytes (a view's are
its holder's). -/
def allocInfos (inp : Input) : Std.HashMap Nat AInfo := Id.run do
  -- views: their bytes are their holder's
  let caseAllocs := (inp.case.getObjValAs? (Array Json) "allocs").toOption.getD #[]
  let mut views : Std.HashMap Nat (Nat × Nat) := {}
  for a in caseAllocs do
    let some k := (a.getObjValAs? Nat "id").toOption | continue
    let some v := (a.getObjValAs? (Array Nat) "view").toOption | continue
    if let (some h, some at_) := (v[0]?, v[1]?) then
      views := views.insert (inp.caseIds.getD k 0) (inp.caseIds.getD h 0, at_)
  let mut allocs : Std.HashMap Nat AInfo := {}
  for (a, i) in inp.mem.allocs.zipIdx do
    let id := firstId + i
    let size := (inp.sparse.get? id).getD a.data.size
    let name := (inp.names.get? id).getD a.name
    let (data, state, base) := match views.get? id with
      | some (h, at_) => match inp.mem.get? h with
        | some ha => (ha.data, ha.state, at_)
        | none => (ByteArray.empty, ByteArray.empty, 0)
      | none => (a.data, a.state, 0)
    allocs := allocs.insert id { size, name, data, state, base }
  return allocs

/-- The engine's context (`Engine.__init__`, `_setup_regions`); `sizeMode`: buffers are never
read as recorded (`check_symbolic_sizes`). -/
def buildCtx (inp : Input) (o : SOpts) (t0 : Nat) (dump : Option String := none)
    (sizeMode : Bool := false) (workLimit : Option Nat := none) (wallMs : Option Nat := none) :
    Ctx := Id.run do
  let fns := (inp.mod.functions.filter (!·.isDecl)).toArray
  let fis := fns.map buildFn
  let mut fnIdx : Std.HashMap String Nat := {}
  for (f, i) in fns.zipIdx do fnIdx := fnIdx.insert f.name i
  let nAllocs := firstId + inp.mem.allocs.size
  let allocs := allocInfos inp
  -- `Engine._setup_regions`
  let mut concOk : Std.HashMap Nat Bool := {}
  for g in inp.mod.globals do
    if g.as == 3 then continue
    if let some (.ptr _ p) := inp.gv g.name then
      concOk := concOk.insert p.alloc (g.isConst || g.as == 2)
  for b in (inp.info.getObjValAs? (Array Json) "bindings").toOption.getD #[] do
    let some arr := b.getArr?.toOption | continue
    let k := (arr[1]?.bind (·.getNat?.toOption)).getD 0
    let w := (arr[3]?.bind (·.getBool?.toOption)).getD true
    concOk := concOk.insert (inp.caseIds.getD k 0) (!w && !sizeMode)
  let table := (inp.info.getObjValAs? (Array Json) "allocs").toOption.getD #[]
  let mut bytesIdx : Std.HashMap Nat Nat := {}
  for (a, k) in table.zipIdx do
    if (a.getObjValAs? String "kind").toOption == some "bytes" then
      concOk := concOk.insert (inp.caseIds.getD k 0) true
      -- `setBytes(IDX) 'name'` (`Rec.Case`)
      let name := (a.getObjValAs? String "name").toOption.getD ""
      if let some i := ((name.drop "setBytes(".length).takeWhile Char.isDigit).toString.toNat? then
        bytesIdx := bytesIdx.insert (inp.caseIds.getD k 0) i
  for (id, _) in inp.sparse.toList do concOk := concOk.insert id false
  let wall := o.wallCap * o.budgetS
  let wallMs := wallMs.getD (wall * 1000).toUInt64.toNat
  -- Python's `f"{wall_s:.0f}"` (round half to even aside)
  let wallS := toString ((wallMs.toFloat / 1000) + 0.5).floor.toUInt64
  return { inp, fis, fnIdx, t0, workLimit := workLimit.getD (o.budgetS * WORK_PER_S.toFloat).toUInt64.toNat,
           wallMs, wallS, unroll := o.unroll, concOk, allocs,
           nAllocs, codec := Concrete.codec inp.L inp.ftz, dump, bytesIdx }

/-! ## Lean's proof (`check_air`, `check_fault` of tests/symb_ref/lean.py) -/

def answerText (ans : Answer) (names : Nat → String) : String :=
  match ans with
  | .valid info _ => s!"valid {info}"
  | .invalid model n =>
    " ".intercalate ("invalid" :: (model.toList.map fun (k, v) => s!"{names k}={v}") ++ [s!"clauses={n}"])
  | .unknown reason _ => s!"unknown {reason}"
  | .error e => s!"error {e}"

/-- `fault_query`: (hypotheses, claim) with the witness thread's coordinates substituted. -/
def faultQuery (formula : Tm) (tg lid : Array Nat) (symVals : Array (String × Nat) := #[])
    (loopVals : Array (Nat × Nat) := #[]) :
    EM (Array Tm × Tm) := do
  let e ← get
  let mut sub : Std.HashMap Nat Tm := {}
  for (k, v) in e.tgVars do sub := sub.insert v (Tm.c tg[k]! (e.tab.node! v).w)
  for (k, v) in e.lidVars do sub := sub.insert v (Tm.c lid[k]! (e.tab.node! v).w)
  for (v, val) in loopVals do sub := sub.insert v (Tm.c val (e.tab.node! v).w)
  if let some sp := e.sym then
    for (n, x) in sp.names.zip (sp.inputs e.tab) do
      let v := ((symVals.find? (·.1 == n)).map (·.2)).getD 0
      sub := sub.insert x (Tm.c v (e.tab.node! x).w)
  if sub.isEmpty then return (e.base, formula)
  let hyps ← e.base.mapM fun c => tm (substitute c sub)
  return (hyps, ← tm (substitute formula sub))

def cadicalOpts (timeout : Nat) : EM Opts := do
  return { cadical := (← read).inp.cadical, timeout }

/-- `check_fault` (tests/symb_ref/lean.py). -/
def checkFault (hyps : Array Tm) (claim : Tm) : EM (Bool × String) := do
  let neg := hyps.push (← tm (notT claim))
  let o ← cadicalOpts PROOF_TIMEOUT
  let t := (← get).tab
  let ask (cs : Array Tm) : IO (String × Answer) := do
    let (p, ins) := t.query cs
    let t0 ← IO.monoMsNow
    let ans ← AIRLean.Symb.solve o p
    let t1 ← IO.monoMsNow
    let nm : Std.HashMap Nat Nat := Std.HashMap.ofList ins.toList
    let names (k : Nat) : String := match nm.get? k with
      | some v => t.varName v
      | none => s!"n{k}"
    match ans with
    | .error e => mismatch s!"symbcheck rejects a query of the symbolic engine: {e}"
    | .invalid model _ =>
      let m : Std.HashMap Nat Nat := model.foldl (fun m (k, v) => m.insert (nm.getD k 0) v) {}
      unless cs.all (t.value (m.getD · 0) · == 1) do
        mismatch s!"symbcheck's model `{answerText ans names}` does not satisfy the query"
    | _ => pure ()
    return (s!"{answerText ans names} ms={t1 - t0}", ans)
  let (proof, pa) ← ask neg
  let (model, ma) ← ask hyps
  match pa with
  | .valid .. => pure ()
  | .invalid .. => return (false, s!"the fault does not happen for every value of the unknown data (Lean: {proof})")
  | _ => return (false, s!"unchecked: {proof}")
  match ma with
  | .valid .. => return (false, "unchecked: the hypotheses of the witness are unsatisfiable")
  | .invalid .. => return (true, proof)
  | _ => return (false, s!"unchecked: hypotheses: {model}")

def airEnv (L : Layout) (ftz : Bool) (allocs : Std.HashMap Nat (Nat × ByteArray × Array (Nat × Nat))) :
    SymEval.Env where
  size a := (allocs.get? a).map (·.1)
  bytes := Concrete.size L
  known t q := do
    let (_, data, known) ← allocs.get? q.alloc
    let n := Concrete.size L t
    if q.off < 0 || n = 0 then none
    let lo := q.off.toNat
    if !(known.any fun (l, h) => l ≤ lo && lo + n ≤ h) || data.size < lo + n then none
    ((Concrete.codec L ftz).dec t (data.extract lo (lo + n))).toOption
  fixed a := ((allocs.get? a).map (!·.2.2.isEmpty)).getD false
  layout := L

def AIR_KINDS : List String := ["oob-read", "oob-write", "div-by-zero", "int-overflow", "dead-object"]

/-- The formula of the claim that thread (tg, lid) reaches `kind` at `line`, from the AIR
(`air_claim` of tests/symb_ref/lean.py and `symbcheck --air`'s `Air.build`); none when Lean's evaluator cannot build it. -/
def airFormula (inp : Input) (kind : String) (line : Nat) (tg lid : Array Nat) :
    EM (Option AIRLean.Symb.Prog) := do
  let c ← read
  -- size mode: the concrete launch's allocations (same ids)
  let cAllocs := if (← get).sym.isSome then allocInfos inp else c.allocs
  let tk : SymEval.Kind ← match kind with
    | "oob-read" => pure .read
    | "oob-write" => pure .write
    | "div-by-zero" => pure .div
    | "int-overflow" => pure .ovf
    | "dead-object" =>
      let isWrite := inp.mod.functions.any fun fn =>
        fn.blocks.any fun blk =>
          blk.instrs.any fun ins =>
            ins.line == line && (ins.op matches .store .. | .atomicrmw .. | .cmpxchg ..)
      pure (if isWrite then .write else .read)
    | _ => return none
  let L := inp.L
  let mut allocs : Std.HashMap Nat (Nat × ByteArray × Array (Nat × Nat)) := {}
  let mut total := 0
  for (a, i) in inp.mem.allocs.zipIdx do
    let id := firstId + i
    if !a.live || a.kind matches .alloca then continue
    let some ai := cAllocs.get? id | continue
    let mut ent := (ai.size, ByteArray.empty, #[])
    if c.concOk.getD id false && !inp.sparse.contains id then
      let n := if ai.base + ai.size ≤ ai.state.size then ai.size else 0
      let rs := knownRanges ai.state ai.base n
      if !rs.isEmpty then
        total := total + ai.size
        if total > AIR_KNOWN_LIMIT then return none
        ent := (ai.size, ai.data.extract ai.base (ai.base + ai.size), rs)
    allocs := allocs.insert id ent
  let ops := Concrete.ops L inp.ftz
  let prog := { Eval.prepare ops inp.mod inp.gv with yieldShared := true }
  let some kfi := prog.find? inp.kernel | return none
  let some kfn := inp.mod.function? inp.kernel | return none
  let d3 (k : String) : Dim3 :=
    let a := (inp.case.getObjValAs? (Array Nat) k).toOption.getD #[]
    ⟨a.getD 0 1, a.getD 1 1, a.getD 2 1⟩
  let T := d3 "threadgroup_size"
  let grid := d3 "grid"
  let threads := (inp.case.getObjValAs? String "dispatch").toOption == some "threads"
  let G : Dim3 := if threads then grid else ⟨grid.x * T.x, grid.y * T.y, grid.z * T.z⟩
  let cc : Dim3 := ⟨tg[0]!, tg[1]!, tg[2]!⟩
  let l : Dim3 := ⟨lid[0]!, lid[1]!, lid[2]!⟩
  let tsz : Dim3 := if threads then
      ⟨min T.x (G.x - cc.x * T.x), min T.y (G.y - cc.y * T.y), min T.z (G.z - cc.z * T.z)⟩
    else T
  let cdiv (a b : Nat) : Nat := if b == 0 then 0 else (a + b - 1) / b
  let tgs : Dim3 := if threads then ⟨cdiv grid.x T.x, cdiv grid.y T.y, cdiv grid.z T.z⟩ else grid
  let ctx : ThreadCtx :=
    { tg := cc
      lid := l
      tsz
      dispatchTsz := T
      tgs
      grid := G
      tidx := l.x + tsz.x * (l.y + tsz.y * l.z) }
  let params := kfn.params.toArray
  let mut vs : Array Val := #[]
  for i in [0:params.size] do
    let ty := L.resolve params[i]!.ty
    let v? : Option Val := match inp.args[i]? with
      | some (.inr (nm, _)) => (ctx.builtin nm ty).toOption
      | some (.inl v) => some v
      | none => (Eval.build inp.mod Eval.zeroLeaf 32 ty).toOption
    let some v := v? | return none
    vs := vs.push v
  let .ok t := Eval.start prog ctx kfi vs | return none
  let pm : Concrete.Priv := { base := 2 ^ 23 }
  match SymEval.formula ops prog (airEnv L inp.ftz allocs) { kind := tk, line } AIR_FUEL t pm with
  | .ok (p, _) => return some p
  | .error _ => return none

/-- `check_air` (tests/symb_ref/lean.py): none when the AIR's formula cannot be built or decided. -/
def checkAir (inp : Input) (kind : String) (line : Nat) (tg lid : Array Nat) (hyps : Array Tm)
    (claim : Tm) : EM (Option (Bool × String)) := do
  let some p ← airFormula inp kind line tg lid | return none
  let o ← cadicalOpts PROOF_TIMEOUT
  let t0 ← IO.monoMsNow
  let ans ← AIRLean.Symb.solve o p
  let t1 ← IO.monoMsNow
  let text := s!"{answerText ans (s!"n{·}")} ms={t1 - t0}"
  match ans with
  | .error _ => mismatch s!"symbcheck --air fails on a claim of the symbolic engine: {text}"
  | .valid .. => return some (true, text)
  | .invalid .. =>
    let neg := hyps.push (← tm (notT claim))
    let s : Solver := { opts := ← cadicalOpts 60 }
    let t := (← get).tab
    let (r, _, _) ← s.check t (some (← tm (andT neg.toList)))
    if r == .unsat then
      mismatch s!"symbcheck from the AIR answers `{text}` where the search answers unsat on the stage-C query"
    return some (false, s!"the fault does not happen for every value of the unknown data (Lean, from the AIR: {text})")
  | .unknown .. => return none

/-- Mirrors `tests/symb_ref/check.py` `_lean_check`: (may the finding be DEFINITE, symbcheck's answer, path); `inp`: the
launch of the witness (in size mode the concrete one, `concretize`). -/
def leanCheck (inp : Input) (cand : Cand) (tg lid : Array Nat) (symVals : Array (String × Nat))
    (loopVals : Array (Nat × Nat) := #[]) (finderKind : Option String := none) :
    EM (Bool × String × String) := do
  let (hyps, claim) ← faultQuery cand.formula tg lid symVals loopVals
  -- the allocation ids of the engine's `concOk`
  if inp.mem.allocs.size == (← read).inp.mem.allocs.size then
    let airLine := if cand.kind == "int-overflow" then cand.useLine else cand.line
    let airKind := if cand.kind == "dead-object" then
        finderKind.getD (if cand.msg.startsWith "write" then "oob-write" else "oob-read")
      else cand.kind
    if let some (ok, text) ← checkAir inp airKind airLine tg lid hyps claim then
      return (ok, text, "air")
  let (ok, text) ← checkFault hyps claim
  if ok then
    return (false, s!"proved --air check did not complete (to_query fallback capped to SUSPECT: {text})", "to_query")
  return (false, text, "to_query")

/-! ## Confirmation (`check._confirm`) -/

def tupStr (a : Array Nat) : String := "(" ++ ", ".intercalate (a.toList.map toString) ++ ")"

def natArr (a : Array Nat) : Json := Json.arr (a.map fun (n : Nat) => (n : Json))

/-- `_solve`: a model of the conjunction; in size mode buffers of at most 1 MiB, 64 MiB, 1 GiB
first. (model, too big: only a model with buffers over 1 GiB). -/
def solveFor (extra : Array Tm) : EM (Option Model × Bool) := do
  let caps : Array (Option Nat) ← match (← get).sym with
    | some sp => pure (if sp.descs.any (· matches .bufLen _) then
        #[some (1 <<< 20), some (1 <<< 26), some (1 <<< 30), none] else #[none])
    | none => pure #[none]
  for cap in caps do
    let mut e := extra
    if let (some cap, some sp) := (cap, (← get).sym) then
      for (d, v) in sp.descs.zip sp.V do
        if d matches .bufLen _ then e := e.push (← tm (uleT v (Tm.c cap 64)))
    let (r, m) ← query #[] (some (← tm (andT e.toList)))
    if r == .sat then
      if cap.isNone && caps.size > 1 then return (none, true)
      return (m, false)
  return (none, false)

/-! ## Size mode's concrete launches (`check.concretize`) -/

def b64chars : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

/-- Base64 with padding. -/
def b64enc (b : ByteArray) : String := Id.run do
  let cs := b64chars.toList.toArray
  let mut out := ""
  let mut i := 0
  while i + 3 ≤ b.size do
    let n := (b[i]!.toNat <<< 16) ||| (b[i+1]!.toNat <<< 8) ||| b[i+2]!.toNat
    out := out.push cs[n >>> 18]! |>.push cs[(n >>> 12) % 64]! |>.push cs[(n >>> 6) % 64]! |>.push cs[n % 64]!
    i := i + 3
  let r := b.size - i
  if r == 1 then
    let n := b[i]!.toNat <<< 16
    out := out.push cs[n >>> 18]! |>.push cs[(n >>> 12) % 64]! |>.push '=' |>.push '='
  else if r == 2 then
    let n := (b[i]!.toNat <<< 16) ||| (b[i+1]!.toNat <<< 8)
    out := out.push cs[n >>> 18]! |>.push cs[(n >>> 12) % 64]! |>.push cs[(n >>> 6) % 64]! |>.push '='
  return out

def jnat (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

/-- `check._replay_bytes`: the buffers' bytes a concrete replay of the dispatch allocates. -/
def replayBytes (d : Json) : Nat :=
  ((d.getObjValAs? (Array Json) "buffers").toOption.getD #[]).foldl (fun s b =>
    s + max ((jnat b "alloc_length").getD 0) ((jnat b "offset").getD 0 + (jnat b "length").getD 0)) 0

/-- `check.concretize`: the dispatch with the parameters' values (`setBytes` fields patched, grid
and threadgroup size set, buffers resized and marked valid), and the buffers resized (position
in `buffers`, new length): their bytes are the recorded ones repeated, or zeros (the caller's
`reload` writes them). -/
def concretize (d : Json) (sp : Spec) (vals : Array (String × Nat)) : Json × Array (Nat × Nat) := Id.run do
  let mut d := d
  let mut grid := ((d.getObjValAs? (Array Nat) "grid").toOption.getD #[1, 1, 1])
  let mut tptg := ((d.getObjValAs? (Array Nat) "threads_per_threadgroup").toOption.getD #[1, 1, 1])
  let mut resized : Array (Nat × Nat) := #[]
  let mut touchedBufIdx : Array Nat := #[]
  for (n, desc) in sp.names.zip sp.descs do
    let v := ((vals.find? (·.1 == n)).map (·.2)).getD 0
    match desc with
    | .bytes idx off bits =>
      let bas := (d.getObjValAs? (Array Json) "bytes_args").toOption.getD #[]
      let bas := bas.map fun bb => Id.run do
        if jnat bb "index" != some idx then return bb
        let raw := ((bb.getObjValAs? String "data").toOption.bind (AIRLean.Rec.Codec.base64 · |>.toOption)).getD .empty
        let nb := bits / 8
        let mut raw := raw
        while raw.size < off + nb do raw := raw.push 0
        let x := v % 2 ^ bits
        for k in [0:nb] do raw := raw.set! (off + k) ((x >>> (8 * k)) % 256).toUInt8
        return bb.setObjVal! "data" (Json.str (b64enc raw))
      d := d.setObjVal! "bytes_args" (Json.arr bas)
    | .grid a => grid := grid.set! a v
    | .tptg a => tptg := tptg.set! a v
    | .tgmem idx =>
      let tm := match d.getObjVal? "threadgroup_memory" with
        | .ok (.obj m) => Json.obj m
        | _ => Json.mkObj []
      d := d.setObjVal! "threadgroup_memory" (tm.setObjVal! (toString idx) (v : Json))
    | .bufLen idx =>
      touchedBufIdx := touchedBufIdx.push idx
      let bs := (d.getObjValAs? (Array Json) "buffers").toOption.getD #[]
      let mut out := #[]
      for (b, i) in bs.zipIdx do
        if jnat b "index" == some idx then
          let off := (jnat b "offset").getD 0
          out := out.push ((((b.setObjVal! "length" (v : Json)).setObjVal! "alloc_length" ((off + v : Nat) : Json)).setObjVal!
            "data_valid" (Json.bool true)).setObjVal! "logical_length" Json.null)
          resized := (resized.filter (·.1 != i)).push (i, v)
        else out := out.push b
      d := d.setObjVal! "buffers" (Json.arr out)
  -- Synchronize aliased buffer bindings that share a non-empty `buffer_id`.
  if !touchedBufIdx.isEmpty then
    let bs := (d.getObjValAs? (Array Json) "buffers").toOption.getD #[]
    let bid (b : Json) : String := (b.getObjValAs? String "buffer_id").toOption.getD ""
    let mut groupMax : Std.HashMap String Nat := {}
    for b in bs do
      let id := bid b
      if id == "" then continue
      let idx := (jnat b "index").getD 0
      if touchedBufIdx.contains idx then
        let ext := (jnat b "offset").getD 0 + (jnat b "length").getD 0
        groupMax := groupMax.insert id (max (groupMax.getD id 0) ext)
    if !groupMax.isEmpty then
      for b in bs do
        let id := bid b
        if !groupMax.contains id then continue
        let idx := (jnat b "index").getD 0
        let off := (jnat b "offset").getD 0
        if !touchedBufIdx.contains idx && off > 0 then
          let ext := off + (jnat b "length").getD 0
          groupMax := groupMax.insert id (max (groupMax.getD id 0) ext)
      let mut out := #[]
      for (b, i) in bs.zipIdx do
        let id := bid b
        match groupMax.get? id with
        | none => out := out.push b
        | some maxAlloc =>
          let idx := (jnat b "index").getD 0
          let off := (jnat b "offset").getD 0
          if !touchedBufIdx.contains idx && off == 0 then
            out := out.push ((((b.setObjVal! "length" (maxAlloc : Json)).setObjVal! "alloc_length" (maxAlloc : Json)).setObjVal!
              "data_valid" (Json.bool true)).setObjVal! "logical_length" Json.null)
            resized := (resized.filter (·.1 != i)).push (i, maxAlloc)
          else
            out := out.push (b.setObjVal! "alloc_length" (maxAlloc : Json))
      d := d.setObjVal! "buffers" (Json.arr out)
  d := (d.setObjVal! "grid" (Json.arr (grid.map fun (n : Nat) => (n : Json)))).setObjVal!
    "threads_per_threadgroup" (Json.arr (tptg.map fun (n : Nat) => (n : Json)))
  return (d, resized)

/-- A concrete launch of size mode: its case (`Input`), from the concrete dispatch and the
resized buffers (`concretize`). -/
abbrev Reload := Json → Array (Nat × Nat) → IO (Except String Input)

structure Confirmer where
  deadline : Nat
  /-- (parameter values, threadgroup) to the finder's result (`_Confirmer.runs`) -/
  runs : Std.HashMap (List (String × Nat) × List Nat) (Except String Json) := {}
  /-- size mode: the concrete launch of each parameter values -/
  loaded : Std.HashMap (List (String × Nat)) (Except String Input) := {}
  concreteRuns : Nat := 0

def findingsOf (j : Json) : Array Json := (j.getObjValAs? (Array Json) "findings").toOption.getD #[]

def symJson (vals : Array (String × Nat)) : Json :=
  Json.mkObj (vals.toList.map fun (n, v) => (n, (v : Json)))

def matchesFinder (kind : String) (line : Nat) (f : Json) : Bool :=
  (f.getObjValAs? Nat "line").toOption == some line &&
  ((f.getObjValAs? String "kind").toOption == some kind ||
    (kind == "dead-object" &&
      ((f.getObjValD "fact").getObjValAs? String "rule").toOption == some "dead-object"))

def confirm (attempts : Nat) (confRef : IO.Ref Confirmer) (reload : Option Reload := none) :
    EM (Array Json) := do
  let e ← get
  let inp := (← read).inp
  let spec := e.sym
  let sorted := e.cands.toList.mergeSort fun a b =>
    a.1.2 < b.1.2 || (a.1.2 == b.1.2 && a.1.1 ≤ b.1.1)
  let mut out := #[]
  for ((kind, line), cl) in sorted do
    let mut tried : Array (Array Nat) := #[]
    let mut reasons : Array String := #[]
    let mut firstW : Option (Array Nat × Array Nat × Array (String × Nat)) := none
    let mut done : Option (Cand × Array Nat × Array Nat × Json × String × String ×
      Array (String × Nat) × Json) := none
    for cand in cl do
      if done.isSome then break
      for _ in [0:attempts] do
        let tgVars := (← get).tgVars
        let mut extra := #[cand.formula]
        for tg in tried do
          let mut ors := #[]
          for (k, v) in tgVars do
            let w := ((← get).tab.node! v).w
            ors := ors.push (← tm (neT ⟨w, .node v⟩ (Tm.c tg[k]! w)))
          extra := extra.push (← if ors.isEmpty then pure Tm.ff else tm (orT ors.toList))
        let (m?, tooBig) ← solveFor extra
        let some m := m? | do
          if tooBig then reasons := reasons.push "counterexample needs buffers > 1 GiB"
          break
        let (tg, lid) ← witness m
        let sv ← symValues m
        if firstW.isNone then firstW := some (tg, lid, sv)
        tried := tried.push tg
        let (dc, resized, sig) := match spec with
          | some sp =>
            let (dc, rs) := concretize inp.dispatch sp sv
            (dc, rs, (sv.toList.mergeSort fun a b => a.1 ≤ b.1))
          | none => (inp.dispatch, #[], [])
        if replayBytes dc > REPLAY_LIMIT then
          reasons := reasons.push "buffers too large for a concrete replay"
          break
        let conf ← confRef.get
        let r ← match conf.runs.get? (sig, tg.toList) with
          | some r => pure (some r)
          | none =>
            if (← IO.monoMsNow) ≥ conf.deadline then pure none
            else
              let li ← match spec, reload with
                | some _, some rl => match conf.loaded.get? sig with
                  | some li => pure li
                  | none =>
                    let li ← rl dc resized
                    confRef.modify fun c => { c with loaded := c.loaded.insert sig li }
                    pure li
                | _, _ => pure (.ok inp)
              let r ← match li with
                | .ok i => i.finder ⟨tg[0]!, tg[1]!, tg[2]!⟩
                | .error why => pure (.error why)
              confRef.modify fun c => { c with runs := c.runs.insert (sig, tg.toList) r,
                                               concreteRuns := c.concreteRuns + 1 }
              pure (some r)
        let some r := r | reasons := reasons.push "confirmation time budget exhausted"; break
        let j ← match r with
          | .error why =>
            reasons := reasons.push s!"concrete run unsupported: {why}"
            continue
          | .ok j => pure j
        let fs := findingsOf j
        let hit := fs.filter fun f =>
          (f.getObjValAs? String "tier").toOption == some "definite" &&
          matchesFinder kind line f
        if !hit.isEmpty && spec.isSome && cand.dd then
          -- the replay buffers are synthesized: a witness that depends on buffer contents proves
          -- nothing about data the host would really pass
          reasons := reasons.push s!"tg {tupStr tg}: reproduced, but the path depends on buffer contents (synthesized for the replay)"
          break
        if let some f := hit[0]? then
          let loaded := (← confRef.get).loaded
          let inpC := match spec with
            | some _ => match loaded.get? sig with
              | some (.ok i) => i
              | _ => inp
            | none => inp
          let loopVals := (← get).loopVars.map fun v => (v, m.getD v 0)
          let finderKind := (f.getObjValAs? String "kind").toOption
          let (ok, text, path) ← leanCheck inpC cand tg lid sv loopVals finderKind
          let lane : Option (Array Nat) := (f.getObjValAs? (Array (Array Nat)) "thread").toOption.bind (·[1]?)
          let mut res := (ok, text, path, lid)
          if !ok then
            if let some ln := lane then
              if ln != lid then
                let (ok2, text2, path2) ← leanCheck inpC cand tg ln sv loopVals finderKind
                if ok2 then res := (ok2, text2, path2, ln)
          let (ok, text, path, wl) := res
          if ok then
            done := some (cand, tg, wl, f, text, path, sv, dc)
            break
          reasons := reasons.push s!"tg {tupStr tg}: reproduced, but {text}"
          continue
        let weak := fs.any fun f => matchesFinder kind line f
        if weak then reasons := reasons.push s!"tg {tupStr tg}: concrete run reports it only as SUSPECT"
        else if cand.dd then reasons := reasons.push s!"tg {tupStr tg}: witness depends on unknown data; not reproduced"
        else reasons := reasons.push s!"tg {tupStr tg}: concrete run did not reproduce it"
    match done with
    | some (cand, tg, lid, f, text, path, sv, dc) =>
      let sealKind := (f.getObjValAs? String "kind").toOption.getD kind
      AIRLean.Verdict.Seal.appendRecord
        { decider := "leaneval", source := "symb", kind := sealKind, tier := "definite",
          kernel := inp.kernel, line := some line }
      let mut fields : List (String × Json) := [("tier", "definite"), ("finding", f), ("msg", cand.msg),
        ("witness_tg", natArr tg), ("witness_lid", natArr lid),
        ("region", match cand.region with | some r => Json.str r | none => Json.null),
        ("symbcheck", text), ("symbcheck_path", path)]
      if let some sp := spec then
        let bufs := (dc.getObjValAs? (Array Json) "buffers").toOption.getD #[]
        let mut dfields : List (String × Json) := [("grid", (dc.getObjValD "grid")),
            ("threads_per_threadgroup", dc.getObjValD "threads_per_threadgroup"),
            ("buffer_lengths", Json.mkObj (bufs.toList.map fun b =>
              (toString ((jnat b "index").getD 0), b.getObjValD "length")))]
        if sp.descs.any (· matches .tgmem _) then
          if let .ok tm := dc.getObjVal? "threadgroup_memory" then
            dfields := dfields ++ [("threadgroup_memory", tm)]
        fields := fields ++ [("symbolic_values", symJson sv), ("dispatch", Json.mkObj dfields)]
      out := out.push (Json.mkObj fields)
    | none =>
      let c0 := cl[0]!
      let uniq := reasons.foldl (fun acc r => if acc.contains r then acc else acc.push r) #[]
      let why := if uniq.isEmpty then "no model found" else "; ".intercalate uniq.toList
      let mut fields : List (String × Json) := [("tier", "suspect"), ("kind", kind), ("line", line),
        ("msg", c0.msg), ("reason", why), ("data_dependent", cl.any (·.dd)),
        ("thread", match firstW with
          | some (tg, lid, _) => Json.arr #[natArr tg, natArr lid]
          | none => Json.null)]
      if let (some _, some (_, _, sv)) := (spec, firstW) then
        fields := fields ++ [("symbolic_values", symJson sv)]
      out := out.push (Json.mkObj fields)
  return out

/-! ## The check (`check.check_all_threads`) -/

def roundMs (ms : Nat) : Json :=
  Json.num (Lean.JsonNumber.mk (Int.ofNat ms) 3)

def countsJson (xs : Array (String × Nat)) : Json :=
  Json.mkObj (xs.toList.map fun (k, v) => (k, (v : Json)))

def checkAllThreads (inp : Input) (o : SOpts) (debugCands : Bool := false) : IO Json := do
  let t0 ← IO.monoMsNow
  let ctx := buildCtx inp o t0 o.dump
  let eng : Eng := { solver := { opts := { cadical := inp.cadical, timeout := 60 }, conflicts := o.conflicts } }
  let act : EM (Array Json × Option Nat × Nat) := do
    setupThreads
    run
    let tExplore ← IO.monoMsNow
    if !o.confirm || (← get).cands.isEmpty then return (#[], none, tExplore)
    let budget := o.confirmBudgetS.getD o.budgetS
    let confRef ← IO.mkRef ({ deadline := (← IO.monoMsNow) + (budget * 1000).toUInt64.toNat } : Confirmer)
    let fs ← confirm o.attempts confRef
    return (fs, some (← confRef.get).concreteRuns, tExplore)
  let (r, e) ← (act.run ctx).run.run eng
  let (fs, runs, tExplore) ← match r with
    | .ok x => pure x
    | .error (.abort why) => throw (IO.userError s!"tool bug, please report: abort outside a path: {why}")
    | .error (.budget why) => throw (IO.userError s!"tool bug, please report: budget outside a path: {why}")
    | .error _ => throw (IO.userError "tool bug, please report: a merge exception outside a merge")
  let t1 ← IO.monoMsNow
  let verdict := if fs.any (fun f => (f.getObjValAs? String "tier").toOption == some "definite") then
      "violation-confirmed"
    else if e.incomplete.isEmpty && e.cands.isEmpty then "safe-for-this-launch" else "incomplete"
  let mut stats := e.stats.toList.map fun (k, v) => (k, (v : Json))
  if e.solver.satCacheHits > 0 then
    stats := stats ++ [("sat-cache-hits", (e.solver.satCacheHits : Json))]
  stats := stats ++ [("incomplete_reasons", countsJson e.incomplete),
    ("candidates", Json.mkObj (e.cands.toList.map fun ((k, l), cs) => (s!"{k}@{l}", (cs.size : Json)))),
    ("explore_s", roundMs (tExplore - t0)), ("elapsed_s", roundMs (t1 - t0))]
  -- `_Confirmer.stats`, a Counter: no key before the first run
  if let some n := runs then
    if n > 0 then stats := stats ++ [("confirm:concrete-runs", (n : Json))]
  let mut fields : List (String × Json) := [("status", "ok"), ("verdict", verdict),
    ("stats", Json.mkObj stats), ("findings", Json.arr fs)]
  if debugCands then
    let cj := e.cands.toList.map fun ((k, l), cs) => Json.mkObj [("kind", k), ("line", l),
      ("n", cs.size), ("dd", cs.any (·.dd)), ("msg", (cs[0]?.map (·.msg)).getD "")]
    fields := fields ++ [("cands_debug", Json.arr cj.toArray)]
  return Json.mkObj fields

end AIRLean.Symb.Search
