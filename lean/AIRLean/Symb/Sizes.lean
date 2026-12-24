import AIRLean.Symb.Search
import AIRLean.Rec.Sha256

/-!
# Stage C's symbolic-size mode (`airlean/symb/check.py` `check_symbolic_sizes`)

The host parameters named in the case key `symb.sizes.sym` (`setBytes` fields, buffer lengths,
grid and threadgroup size: `SymDesc`) are symbolic, constrained only by the host contract
`symb.sizes.pre` (a symbcheck query whose goal is the contract's negation, `bv.to_query`); buffer
contents are unknown. As `tests/symb_ref/check.py` (`SymSpec.narrowed`), each 64-bit parameter the contract bounds below
`2 ^ k` becomes a zero-extended `k`-bit input once the solver proves the bound. As
`tests/symb_ref/check.py` (`_launch_shapes`), the feasible threadgroup sizes (at most `max_splits`) are explored one by one,
sharing the work budget. A candidate's witness model gives the parameters' values: the concrete
launch (`concretize`, written and loaded by the caller's `Reload`) must reproduce it in the
finder on the witness threadgroup, and Lean must prove it (`leanCheck`), as in all-threads mode.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.Sem
open Lean (Json)

/-- The case key `symb.sizes`. -/
structure SizeOpts where
  sym : Array (String × SymDesc)
  pre : Option String := none
  split : Bool := true
  maxSplits : Nat := 256

def descOfJson (j : Json) : Except String SymDesc := do
  let a ← j.getArr?
  let k ← (a[0]?.getD Json.null).getStr?
  let n (i : Nat) : Except String Nat := (a[i]?.getD Json.null).getNat?
  match k with
  | "bytes" => return .bytes (← n 1) (← n 2) (← n 3)
  | "buffer_length" => return .bufLen (← n 1)
  | "tgmem" | "threadgroup_memory" => return .tgmem (← n 1)
  | "grid" => return .grid (← n 1)
  | "tptg" => return .tptg (← n 1)
  | _ => throw s!"unknown symbolic parameter kind {k}"

/-- `sym`: an object {name: desc} (its keys in sorted order) or a list of [name, desc] (in the
host's order, as Python's dict). -/
def SizeOpts.ofJson (j : Json) : Except String SizeOpts := do
  let symJ ← j.getObjVal? "sym"
  let sym ← match symJ with
    | .arr xs => xs.mapM fun x => do
      let a ← x.getArr?
      return (← (a[0]?.getD Json.null).getStr?, ← descOfJson (a[1]?.getD Json.null))
    | .obj kvs => kvs.toArray.mapM fun ⟨k, v⟩ => do return (k, ← descOfJson v)
    | _ => throw "sizes.sym is not an object"
  let pre := match j.getObjVal? "pre" with
    | .ok (.str s) => some s
    | _ => none
  return { sym, pre, split := (j.getObjValAs? Bool "split").toOption.getD true,
           maxSplits := (j.getObjValAs? Nat "max_splits").toOption.getD 256 }

/-! ## The host contract -/

/-- The contract of `bv.to_query([pre])`: the term the goal's `not` negates (else the goal's
negation). -/
def parsePre (text : String) : TM (Except String Tm) := do
  let mut nodes : Array Tm := #[]
  let mut ops : Array (String × List String) := #[]
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let toks := (line.splitOn " ").filter (· ≠ "")
    match toks with
    | ["goal", g] =>
      let some i := g.toNat? | return .error s!"goal {g}"
      let some t := nodes[i]? | return .error s!"goal {g}"
      unless t.w == 1 do return .error s!"goal of width other than 1: {t.w}"
      match ops[i]? with
      | some ("not", [x]) =>
        match x.toNat?.bind (nodes[·]?) with
        | some c => return .ok c
        | none => return .ok (← notT t)
      | _ => return .ok (← notT t)
    | k :: ws :: args =>
      let some w := ws.toNat? | return .error s!"malformed line: {line}"
      unless 0 < w do return .error s!"width 0: {line}"
      let nodeArg (s : String) : Option Tm :=
        if s.startsWith "#" then none else s.toNat?.bind (nodes[·]?)
      let expectArg (s : String) (ew : Nat) : Option Tm :=
        if s.startsWith "#" then
          match (s.drop 1).toString.toNat? with
          | some v => if v < 2 ^ ew then some (Tm.c v ew) else none
          | none => none
        else
          match s.toNat?.bind (nodes[·]?) with
          | some t => if t.w == ew then some t else none
          | none => none
      let r : Option Tm ← match k, args with
        | "var", [name] => some <$> var name w
        | "const", [v] => pure (match v.toNat? with
          | some n => if n < 2 ^ w then some (Tm.c n w) else none
          | none => none)
        | "neg", [x] => match expectArg x w with
          | some x => some <$> bin .sub (Tm.c 0 w) x
          | none => pure none
        | "not", [x] => match expectArg x w with
          | some x => some <$> (if w == 1 then notT x else bin .xor x (Tm.c (mask w) w))
          | none => pure none
        | "zext", [x] => match nodeArg x with
          | some x => if x.w ≤ w then some <$> zextT (w - x.w) x else pure none
          | none => pure none
        | "sext", [x] => match nodeArg x with
          | some x => if x.w ≤ w then some <$> sextT (w - x.w) x else pure none
          | none => pure none
        | "extract", [lo, x] => match lo.toNat?, nodeArg x with
          | some lo, some x => if lo + w ≤ x.w then some <$> extractT (lo + w - 1) lo x else pure none
          | _, _ => pure none
        | "concat", [x, y] => match nodeArg x with
          | some x =>
            if x.w < w then
              match expectArg y (w - x.w) with
              | some y => some <$> concatT x y
              | none => pure none
            else pure none
          | none => pure none
        | "ite", [c, x, y] => match expectArg c 1, expectArg x w, expectArg y w with
          | some c, some x, some y => some <$> iteT c x y
          | _, _, _ => pure none
        | cmp, [x, y] =>
          let op? : Option Op := match cmp with
            | "eq" => some .eq | "ult" => some .ult | "ule" => some .ule | "slt" => some .slt
            | "sle" => some .sle | "add" => some .add | "sub" => some .sub | "mul" => some .mul
            | "udiv" => some .udiv | "urem" => some .urem | "sdiv" => some .sdiv
            | "srem" => some .srem | "smod" => some .smod | "and" => some .and | "or" => some .or
            | "xor" => some .xor | "shl" => some .shl | "lshr" => some .lshr | "ashr" => some .ashr
            | _ => none
          match op? with
          | none => pure none
          | some op =>
            let isCmp := op matches .eq | .ult | .ule | .slt | .sle
            if isCmp then
              if w != 1 then pure none
              else
                match (nodeArg x).orElse (fun _ => nodeArg y) with
                | none => pure none
                | some n =>
                  match expectArg x n.w, expectArg y n.w with
                  | some x, some y => some <$> bin op x y
                  | _, _ => pure none
            else
              match expectArg x w, expectArg y w with
              | some x, some y => some <$> bin op x y
              | _, _ => pure none
        | _, _ => pure none
      let some r := r | return .error s!"cannot read the contract's line: {line}"
      nodes := nodes.push r
      ops := ops.push (k, args)
    | _ => return .error s!"malformed line: {line}"
  return .error "the contract has no goal"

/-! ## Narrowing and launch shapes -/

/-- `check.contract_bounds`: {input node: upper bound} from the conjuncts `v <= e`, `v < e`,
`v == e` of `cs` (`upper` of `e`), to a fixed point. -/
def contractBounds (t : Tab) (cs : Array Tm) : Std.HashMap Nat Nat := Id.run do
  let ks := cs.flatMap t.conjuncts
  let mut his : Std.HashMap Nat Nat := {}
  for _ in [0:ks.size + 1] do
    let mut changed := false
    for k in ks do
      let .node i := k.a | continue
      let n := t.nodes[i]!
      unless n.op matches .ule | .ult | .eq do continue
      let pairs := if n.op == .eq then #[(n.a, n.b), (n.b, n.a)] else #[(n.a, n.b)]
      for (v, e) in pairs do
        let .node vi := v | continue
        let vn := t.nodes[vi]!
        unless vn.op == .var do continue
        let ub : Int := (t.upper ⟨n.aw, e⟩ his : Int) - (if n.op == .ult then 1 else 0)
        if 0 ≤ ub && ub < (his.getD vi (mask vn.w) : Int) then
          his := his.insert vi ub.toNat
          changed := true
    if !changed then break
  return his

structure SizeRun where
  tab : Tab
  cadical : String

/-- Run a term builder on the table. -/
def SizeRun.tm {α : Type} (r : SizeRun) (x : TM α) : α × SizeRun :=
  let (a, t) := x.run r.tab
  (a, { r with tab := t })

/-- `SymSpec.narrowed`. -/
def narrowed (sp : Spec) (conflicts : Nat) (r : SizeRun) : IO (Spec × SizeRun) := do
  let (cs, r) := r.tm sp.constraints
  let his := contractBounds r.tab cs
  let sorted := his.toList.toArray.qsort fun a b => r.tab.varName a.1 < r.tab.varName b.1
  let mut pairs : Array (Nat × Tm) := #[]
  let mut r := r
  for (v, hi) in sorted do
    let k := max 1 (bitLen hi)
    let w := r.tab.nodes[v]!.w
    if w == 64 && k < 64 then
      let (z, r') := r.tm (do zextT (64 - k) (← var (r.tab.varName v) k))
      r := r'
      pairs := pairs.push (v, z)
  if pairs.isEmpty then return (sp, r)
  let mut s : Solver := { opts := { cadical := r.cadical, timeout := 60 }, conflicts }
  for c in cs do s := s.push c
  let (over, r') := r.tm (do
    let mut xs := #[]
    for (v, z) in pairs do
      let t ← get
      let n := t.nodes[v]!
      let narrowW := match z.a with
        | .node j => match t.nodes[j]!.a with
          | .node k => t.nodes[k]!.w
          | _ => 64
        | _ => 64
      xs := xs.push (← ugtT ⟨n.w, .node v⟩ (Tm.c (mask narrowW) 64))
    orT xs.toList)
  r := r'
  let (res, _, _) ← s.check r.tab (some over)
  if res != .unsat then return (sp, r)
  let sub := Std.HashMap.ofList pairs.toList
  let (V, r') := r.tm (sp.V.mapM (substitute · sub))
  return ({ sp with sub := pairs, V }, r')

/-- `check._launch_shapes`: the feasible threadgroup sizes, or none (more than `maxSplits`, or the
solver cannot enumerate them, or no threadgroup size is symbolic). -/
def launchShapes (sp : Spec) (maxSplits conflicts : Nat) (r : SizeRun) :
    IO (Option (Array (Array (String × Nat))) × SizeRun) := do
  let names := (sp.names.zip sp.descs).filterMap fun (n, d) => if d matches .tptg _ then some n else none
  if names.isEmpty then return (none, r)
  let (cs, r) := r.tm sp.constraints
  let mut r := r
  let mut s : Solver := { opts := { cadical := r.cadical, timeout := 60 }, conflicts }
  for c in cs do s := s.push c
  let mut out : Array (Array (String × Nat)) := #[]
  while out.size ≤ maxSplits do
    let (res, m, s') ← s.check r.tab none
    s := s'
    if res == .unsat then return (some out, r)
    if res != .sat then return (none, r)
    let vals := names.map fun n =>
      let i := (sp.names.findIdx? (· == n)).getD 0
      (n, r.tab.value (m.getD · 0) sp.V[i]!)
    out := out.push vals
    let (c, r') := r.tm (do
      let mut xs := #[]
      for (n, v) in vals do
        let i := (sp.names.findIdx? (· == n)).getD 0
        xs := xs.push (← neT sp.V[i]! (Tm.c v 64))
      orT xs.toList)
    r := r'
    s := s.push c
  return (none, r)

/-! ## The check -/

/-- Unsigned maximum of two 64-bit terms. -/
def umaxT (a b : Tm) : TM Tm := do
  iteT (← ultT a b) b a

/-- `SymSpec.bind`: the symbolic size of each buffer (including aliased buffers sharing a
`buffer_id`) and dynamic threadgroup memory allocation whose length is a parameter. -/
def bindSizes : EM Unit := do
  let some sp := (← get).sym | return
  let inp := (← read).inp
  let binds := (inp.info.getObjValAs? (Array Json) "bindings").toOption.getD #[]
  let views : Array (Nat × Nat) := binds.filterMap fun b => do
    let a ← b.getArr?.toOption
    let idx ← (a[0]?.bind (·.getNat?.toOption))
    let k ← (a[1]?.bind (·.getNat?.toOption))
    return (idx, inp.caseIds.getD k 0)
  let bufs := (inp.dispatch.getObjValAs? (Array Json) "buffers").toOption.getD #[]
  let binding (idx : Nat) : Option Json := bufs.find? (jnat · "index" == some idx)
  let bid (b : Json) : String := (b.getObjValAs? String "buffer_id").toOption.getD ""
  -- Collect symbolic extents per alias group (keyed by non-empty `buffer_id`, else `uid`).
  let mut groupTerms : Array (String × Array Nat × Array Tm) := #[]
  let mut explicitIdxs : Array Nat := #[]
  for (d, v) in sp.descs.zip sp.V do
    match d with
    | .bufLen idx =>
      let some (_, uid) := views.find? (·.1 == idx) |
        throw (.abort s!"buffer({idx}) is not a device buffer of this dispatch")
      explicitIdxs := explicitIdxs.push idx
      let b := (binding idx).getD Json.null
      let id := bid b
      let off := (jnat b "offset").getD 0
      let size ← if off != 0 then tm (bin .add v (Tm.c off 64)) else pure v
      let key := if id != "" then s!"bid:{id}" else s!"uid:{uid}"
      let uids : Array Nat := if id != "" then
          views.filterMap fun (i, u) => if ((binding i).map bid) == some id then some u else none
        else #[uid]
      match groupTerms.findIdx? (·.1 == key) with
      | some gi =>
        groupTerms := groupTerms.modify gi fun (k, us, ts) => (k, us, ts.push size)
      | none =>
        -- Include constant extent floors from non-symbolic nonzero-offset aliases in the same buffer_id group.
        let mut ts := #[size]
        if id != "" then
          for (i, _) in views do
            if i == idx then continue
            let some bi := binding i | continue
            if bid bi != id then continue
            if sp.descs.any (· == .bufLen i) then continue
            let offi := (jnat bi "offset").getD 0
            if offi > 0 then
              let leni := (jnat bi "length").getD 0
              ts := ts.push (Tm.c (offi + leni) 64)
        groupTerms := groupTerms.push (key, uids, ts)
    | .tgmem idx =>
      let target := s!"threadgroup({idx})"
      let found := inp.mem.allocs.zipIdx.find? fun (a, _) =>
        a.kind == .threadgroup && a.name == target
      let some (_, i) := found |
        throw (.abort s!"threadgroup({idx}) is not a threadgroup memory allocation of this dispatch")
      let uid := firstId + i
      modify fun e => { e with symSize := e.symSize.insert uid v }
    | _ => continue
  for (_, uids, ts) in groupTerms do
    if ts.isEmpty then continue
    let mut size := ts[0]!
    for t in ts.extract 1 ts.size do
      size ← tm (umaxT size t)
    for uid in uids do
      modify fun e => { e with symSize := e.symSize.insert uid size }

def addCounts (acc xs : Array (String × Nat)) : Array (String × Nat) :=
  xs.foldl (fun acc (k, n) => bump acc k n) acc

/-- The (kind, line) of a finding of `confirm`. -/
def findingKey (f : Json) : String × Nat :=
  let g := if (f.getObjValAs? String "tier").toOption == some "definite" then f.getObjValD "finding" else f
  ((g.getObjValAs? String "kind").toOption.getD "", (g.getObjValAs? Nat "line").toOption.getD 0)

def isDefinite (f : Json) : Bool := (f.getObjValAs? String "tier").toOption == some "definite"

/-- SHA-256 hex digest of the symbolic-sizes host launch-contract (`pre`), or `none` when absent. -/
def preSha256 (pre : Option String) : Option String :=
  pre.map fun text => AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash text.toUTF8)

/-- `check.check_symbolic_sizes`. -/
def checkSymbolicSizes (inp : Input) (o : SOpts) (so : SizeOpts) (reload : Reload) : IO Json := do
  let t0 ← IO.monoMsNow
  let preDigestJson : Json := match preSha256 so.pre with
    | some h => Json.str h
    | none => Json.null
  let mut r : SizeRun := { tab := {}, cadical := inp.cadical }
  let (V, r') := r.tm (so.sym.mapM fun (n, _) => var n 64)
  r := r'
  let mut pre : Option Tm := none
  if let some text := so.pre then
    let (p, r') := r.tm (parsePre text)
    r := r'
    match p with
    | .ok c => pre := some c
    | .error e => throw (IO.userError s!"tool bug, please report: size mode's contract: {e}")
  let spec0 : Spec := { names := so.sym.map (·.1), descs := so.sym.map (·.2), V, pre }
  let (spec, r') ← narrowed spec0 o.conflicts r
  r := r'
  let (shapes, r') ← if so.split then launchShapes spec so.maxSplits (2 * CONFLICTS) r
    else pure (none, r)
  r := r'
  if let some #[] := shapes then
    return Json.mkObj [("status", "ok"), ("mode", "symbolic-sizes"), ("verdict", "incomplete"),
      ("pre_sha256", preDigestJson),
      ("stats", Json.mkObj [("incomplete_reasons", Json.mkObj [("precondition unsat", (1 : Nat))]),
        ("pre_sha256", preDigestJson)]),
      ("findings", Json.arr #[])]
  let specs := match shapes with
    | some vs => vs.map fun v => { spec with fixed := v }
    | none => #[spec]
  let mut findings : Array Json := #[]
  let mut stats : Array (String × Nat) := #[]
  let mut inc : Array (String × Nat) := #[]
  let mut ncand := 0
  let mut workLeft : Int := (o.budgetS * WORK_PER_S.toFloat).toUInt64.toNat
  let deadline := t0 + (o.wallCap * o.budgetS * 1000).toUInt64.toNat
  let budget := o.confirmBudgetS.getD o.budgetS
  let confRef ← IO.mkRef ({ deadline := (← IO.monoMsNow) + (budget * 1000).toUInt64.toNat } : Confirmer)
  let mut explored := 0
  let mut seen : Array (String × Nat) := #[]
  let mut ids := 0
  for sp in specs do
    let now ← IO.monoMsNow
    if workLeft ≤ 0 || now ≥ deadline then
      inc := bump inc (if workLeft ≤ 0 then "work budget (launch shapes left)"
        else "wall-clock cap (launch shapes left)") 1
      break
    let ctx := buildCtx inp o now o.dump (sizeMode := true) (workLimit := some workLeft.toNat)
      (wallMs := some (deadline - now))
    let eng : Eng := { tab := r.tab, ids, sym := some sp,
                       solver := { opts := { cadical := inp.cadical, timeout := 60 }, conflicts := o.conflicts } }
    let seen' := seen
    let act : EM (Nat × Nat × Array (String × Nat) × Array Json) := do
      bindSizes
      setupThreads
      run
      let w ← work
      let nc := (← get).cands.size
      -- the statistics of the exploration (Python copies them before the confirmation)
      let st := (← get).stats
      if !o.confirm || (← get).cands.isEmpty then return (w, nc, st, #[])
      -- one confirmed witness per (kind, line) is enough
      modify fun e => { e with cands := e.cands.filter fun (k, _) => !seen'.contains k }
      return (w, nc, st, ← confirm o.attempts confRef (some reload))
    let (res, e) ← (act.run ctx).run.run eng
    let (w, nc, est, fs) ← match res with
      | .ok x => pure x
      | .error (.abort why) =>
        -- `SymSpec.bind`'s ValueError (or a tool bug outside a path)
        return Json.mkObj [("status", "unsupported"), ("reason", why)]
      | .error (.budget why) => throw (IO.userError s!"tool bug, please report: budget outside a path: {why}")
      | .error _ => throw (IO.userError "tool bug, please report: a merge exception outside a merge")
    r := { r with tab := e.tab }
    ids := e.ids
    workLeft := workLeft - w
    explored := explored + 1
    stats := addCounts stats est
    if e.solver.satCacheHits > 0 then
      stats := bump stats "sat-cache-hits" e.solver.satCacheHits
    inc := addCounts inc e.incomplete
    ncand := ncand + nc
    for f in fs do
      if isDefinite f then seen := seen.push (findingKey f)
    findings := findings ++ fs
  -- one finding per (kind, line): DEFINITE over SUSPECT
  let mut best : Array ((String × Nat) × Json) := #[]
  for f in findings do
    let k := findingKey f
    match best.findIdx? (·.1 == k) with
    | none => best := best.push (k, f)
    | some i => if !isDefinite best[i]!.2 && isDefinite f then best := best.set! i (k, f)
  let fsOut := best.map fun (_, f) =>
    match f with
    | .obj _ => f.setObjVal! "pre_sha256" preDigestJson
    | _ => f
  let verdict := if fsOut.any isDefinite then "violation-confirmed"
    else if inc.isEmpty && ncand == 0 && explored == specs.size then "safe-for-this-launch"
    else "incomplete"
  let t1 ← IO.monoMsNow
  let mut st := stats.toList.map fun (k, v) => (k, (v : Json))
  st := st ++ [("incomplete_reasons", countsJson inc),
    ("launch_shapes", if shapes.isSome then (specs.size : Json) else Json.null),
    ("shapes_explored", (explored : Json)), ("candidates", (ncand : Json)),
    ("pre_sha256", preDigestJson),
    ("elapsed_s", roundMs (t1 - t0))]
  let runs := (← confRef.get).concreteRuns
  if runs > 0 then st := st ++ [("confirm:concrete-runs", (runs : Json))]
  return Json.mkObj [("status", "ok"), ("mode", "symbolic-sizes"), ("verdict", verdict),
    ("pre_sha256", preDigestJson),
    ("stats", Json.mkObj st), ("findings", Json.arr fsOut)]

end AIRLean.Symb.Search
