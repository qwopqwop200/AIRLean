import AIRLean.Symb.Search
import AIRLean.Rec.Sha256

/-!
# Stage C symbolic-size mode (`Symb.Search`)

Explores symbolic host launch parameters (`SymDesc`) constrained by a host contract (`pre`),
narrowing bounded 64-bit inputs (`narrowed`), optionally splitting feasible threadgroup shapes
(`launchShapes`), and confirming witnesses via `concretize` + `leanCheck`.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.Sem
open Lean (Json)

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

def SizeOpts.ofJson (j : Json) : Except String SizeOpts := do
  let sym ← match ← j.getObjVal? "sym" with
    | .arr xs => xs.mapM fun x => do let a ← x.getArr?; return (← (a[0]?.getD Json.null).getStr?, ← descOfJson (a[1]?.getD Json.null))
    | .obj kvs => kvs.toArray.mapM fun ⟨k, v⟩ => do return (k, ← descOfJson v)
    | _ => throw "sizes.sym is not an object"
  return { sym, pre := jstr j "pre",
           split := (j.getObjValAs? Bool "split").toOption.getD true,
           maxSplits := (jnat j "max_splits").getD 256 }

/-! ## Host Contract Parser -/

private def preBinOpTable : List (String × Op) :=
  [("eq", .eq), ("ult", .ult), ("ule", .ule), ("slt", .slt), ("sle", .sle),
   ("add", .add), ("sub", .sub), ("mul", .mul), ("udiv", .udiv), ("urem", .urem),
   ("sdiv", .sdiv), ("srem", .srem), ("smod", .smod), ("and", .and), ("or", .or),
   ("xor", .xor), ("shl", .shl), ("lshr", .lshr), ("ashr", .ashr)]

def parsePre (text : String) : TM (Except String Tm) := do
  let mut nodes : Array Tm := #[]; let mut ops : Array (String × List String) := #[]
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match (line.splitOn " ").filter (· ≠ "") with
    | ["goal", g] =>
      let some i := g.toNat? | return .error s!"goal {g}"
      let some t := nodes[i]? | return .error s!"goal {g}"
      unless t.w == 1 do return .error s!"goal of width other than 1: {t.w}"
      match ops[i]? with
      | some ("not", [x]) =>
        if let some c := x.toNat?.bind (nodes[·]?) then return .ok c
      | _ => pure ()
      return .ok (← notT t)
    | k :: ws :: args =>
      let some w := ws.toNat? | return .error s!"malformed line: {line}"
      unless 0 < w do return .error s!"width 0: {line}"
      let nodeArg (s : String) : Option Tm := if s.startsWith "#" then none else s.toNat?.bind (nodes[·]?)
      let expectArg (s : String) (ew : Nat) : Option Tm :=
        if s.startsWith "#" then (s.drop 1).toString.toNat?.bind fun v => if v < 2 ^ ew then some (Tm.c v ew) else none
        else s.toNat?.bind (nodes[·]?) |>.bind fun t => if t.w == ew then some t else none
      let r : Option Tm ← match k, args with
        | "var", [name] => some <$> var name w
        | "const", [v] => pure (v.toNat?.bind fun n => if n < 2 ^ w then some (Tm.c n w) else none)
        | "neg", [x] => (expectArg x w).mapM (bin .sub (Tm.c 0 w) ·)
        | "not", [x] => (expectArg x w).mapM fun x => if w == 1 then notT x else bin .xor x (Tm.c (mask w) w)
        | "zext", [x] => (nodeArg x |>.filter (·.w ≤ w)).mapM fun x => zextT (w - x.w) x
        | "sext", [x] => (nodeArg x |>.filter (·.w ≤ w)).mapM fun x => sextT (w - x.w) x
        | "extract", [lo, x] => match lo.toNat?, nodeArg x with
          | some lo, some x => if lo + w ≤ x.w then some <$> extractT (lo + w - 1) lo x else pure none
          | _, _ => pure none
        | "concat", [x, y] => match nodeArg x with
          | some x => if x.w < w then (expectArg y (w - x.w)).mapM (concatT x ·) else pure none
          | none => pure none
        | "ite", [c, x, y] => match expectArg c 1, expectArg x w, expectArg y w with
          | some c, some x, some y => some <$> iteT c x y | _, _, _ => pure none
        | cmp, [x, y] => match preBinOpTable.lookup cmp with
          | none => pure none
          | some op =>
            let ew? := if isCmp op then (if w != 1 then none else ((nodeArg x).orElse fun _ => nodeArg y).map (·.w)) else some w
            match ew?.bind fun ew => (expectArg x ew).bind fun tx => (expectArg y ew).map (tx, ·) with
            | some (tx, ty) => some <$> bin op tx ty | none => pure none
        | _, _ => pure none
      let some r := r | return .error s!"cannot read the contract's line: {line}"
      nodes := nodes.push r; ops := ops.push (k, args)
    | _ => return .error s!"malformed line: {line}"
  return .error "the contract has no goal"

/-! ## Narrowing and Launch Shapes -/

def contractBounds (t : Tab) (cs : Array Tm) : Std.HashMap Nat Nat := Id.run do
  let ks := cs.flatMap t.conjuncts; let mut his : Std.HashMap Nat Nat := {}
  for _ in [0:ks.size + 1] do
    let mut changed := false
    for k in ks do
      let .node i := k.a | continue
      let n := t.nodes[i]!
      unless n.op matches .ule | .ult | .eq do continue
      for (v, e) in (if n.op == .eq then #[(n.a, n.b), (n.b, n.a)] else #[(n.a, n.b)]) do
        let .node vi := v | continue
        let vn := t.nodes[vi]!
        unless vn.op == .var do continue
        let ub : Int := (t.upper ⟨n.aw, e⟩ his : Int) - (if n.op == .ult then 1 else 0)
        if 0 ≤ ub && ub < (his.getD vi (mask vn.w) : Int) then his := his.insert vi ub.toNat; changed := true
    if !changed then break
  return his

structure SizeRun where
  tab : Tab
  cadical : String

def SizeRun.tm {α : Type} (r : SizeRun) (x : TM α) : α × SizeRun :=
  let (a, t) := x.run r.tab; (a, { r with tab := t })

def narrowed (sp : Spec) (conflicts : Nat) (r : SizeRun) : IO (Spec × SizeRun) := do
  let (cs, r0) := r.tm sp.constraints; let mut r := r0
  let sorted := (contractBounds r.tab cs).toList.toArray.qsort fun a b => r.tab.varName a.1 < r.tab.varName b.1
  let mut pairs : Array (Nat × Tm) := #[]
  for (v, hi) in sorted do
    let (k, w) := (max 1 (bitLen hi), r.tab.nodes[v]!.w)
    if w == 64 && k < 64 then
      let (z, r') := r.tm (do zextT (64 - k) (← var (r.tab.varName v) k))
      r := r'; pairs := pairs.push (v, z)
  if pairs.isEmpty then return (sp, r)
  let s : Solver := cs.foldl (·.push ·) { opts := { cadical := r.cadical, timeout := 60 }, conflicts }
  let (over, r') := r.tm do
    orT (← pairs.toList.mapM fun (v, z) => do
      let t ← get
      let narrowW := match z.a with
        | .node j => (match t.nodes[j]!.a with | .node k => t.nodes[k]!.w | _ => 64) | _ => 64
      ugtT ⟨t.nodes[v]!.w, .node v⟩ (Tm.c (mask narrowW) 64))
  r := r'
  if (← s.check r.tab (some over)).1 != .unsat then return (sp, r)
  let (V, r') := r.tm (sp.V.mapM (substitute · (Std.HashMap.ofList pairs.toList)))
  return ({ sp with sub := pairs, V }, r')

def launchShapes (sp : Spec) (maxSplits conflicts : Nat) (r : SizeRun) :
    IO (Option (Array (Array (String × Nat))) × SizeRun) := do
  let names := (sp.names.zip sp.descs).filterMap fun (n, d) => if d matches .tptg _ then some n else none
  if names.isEmpty then return (none, r)
  let (cs, r0) := r.tm sp.constraints; let mut r := r0
  let mut s : Solver := cs.foldl (·.push ·) { opts := { cadical := r.cadical, timeout := 60 }, conflicts }
  let mut out : Array (Array (String × Nat)) := #[]
  while out.size ≤ maxSplits do
    let (res, m, s') ← s.check r.tab none; s := s'
    if res == .unsat then return (some out, r)
    if res != .sat then return (none, r)
    let vals := names.map fun n => (n, r.tab.value (m.getD · 0) sp.V[(sp.names.findIdx? (· == n)).getD 0]!)
    out := out.push vals
    let (c, r') := r.tm do orT (← vals.toList.mapM fun (n, v) => neT sp.V[(sp.names.findIdx? (· == n)).getD 0]! (Tm.c v 64))
    r := r'; s := s.push c
  return (none, r)

/-! ## Symbolic-Size Check -/

def umaxT (a b : Tm) : TM Tm := do iteT (← ultT a b) b a

def bindSizes : EM Unit := do
  let some sp := (← get).sym | return
  let inp := (← read).inp
  let views : Array (Nat × Nat) := (jarr inp.info "bindings").filterMap fun b => do
    let a ← b.getArr?.toOption; return (← a[0]?.bind (·.getNat?.toOption), inp.caseIds.getD (← a[1]?.bind (·.getNat?.toOption)) 0)
  let bufs := jarr inp.dispatch "buffers"
  let binding (idx : Nat) := bufs.find? (jnat · "index" == some idx)
  let bid (b : Json) := (jstr b "buffer_id").getD ""
  let mut groupTerms : Array (String × Array Nat × Array Tm) := #[]
  for (d, v) in sp.descs.zip sp.V do
    match d with
    | .bufLen idx =>
      let some (_, uid) := views.find? (·.1 == idx) | throw (.abort s!"buffer({idx}) is not a device buffer of this dispatch")
      let b := (binding idx).getD Json.null; let (id, off) := (bid b, (jnat b "offset").getD 0)
      let size ← if off != 0 then tm (bin .add v (Tm.c off 64)) else pure v
      let key := if id != "" then s!"bid:{id}" else s!"uid:{uid}"
      let uids := if id != "" then views.filterMap fun (i, u) => if ((binding i).map bid) == some id then some u else none else #[uid]
      match groupTerms.findIdx? (·.1 == key) with
      | some gi => groupTerms := groupTerms.modify gi fun (k, us, ts) => (k, us, ts.push size)
      | none =>
        let mut ts := #[size]
        if id != "" then
          for (i, _) in views do
            if i == idx || sp.descs.any (· == .bufLen i) then continue
            let some bi := binding i | continue
            let offi := (jnat bi "offset").getD 0
            if bid bi == id && offi > 0 then ts := ts.push (Tm.c (offi + (jnat bi "length").getD 0) 64)
        groupTerms := groupTerms.push (key, uids, ts)
    | .tgmem idx =>
      let some (_, i) := inp.mem.allocs.zipIdx.find? fun (a, _) => a.kind == .threadgroup && a.name == s!"threadgroup({idx})" |
        throw (.abort s!"threadgroup({idx}) is not a threadgroup memory allocation of this dispatch")
      modify fun e => { e with symSize := e.symSize.insert (firstId + i) v }
    | _ => continue
  for (_, uids, ts) in groupTerms do
    if ts.isEmpty then continue
    let size ← (ts.extract 1 ts.size).foldlM (fun acc t => tm (umaxT acc t)) ts[0]!
    for uid in uids do modify fun e => { e with symSize := e.symSize.insert uid size }

def addCounts (acc xs : Array (String × Nat)) : Array (String × Nat) := xs.foldl (fun acc (k, n) => bump acc k n) acc

def isDefinite (f : Json) : Bool := jstr f "tier" == some "definite"

def findingKey (f : Json) : String × Nat :=
  let g := if isDefinite f then f.getObjValD "finding" else f
  ((jstr g "kind").getD "", (jnat g "line").getD 0)

def preSha256 (pre : Option String) : Option String :=
  pre.map fun text => AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash text.toUTF8)

def checkSymbolicSizes (inp : Input) (o : SOpts) (so : SizeOpts) (reload : Reload)
    (emitSeal : Bool := true) : IO Json := do
  let t0 ← IO.monoMsNow
  let preDigestJson := match preSha256 so.pre with | some h => Json.str h | none => Json.null
  let (V, r0) := ({ tab := {}, cadical := inp.cadical } : SizeRun).tm (so.sym.mapM fun (n, _) => var n 64); let mut r := r0
  let mut pre : Option Tm := none
  if let some text := so.pre then
    let (p, r') := r.tm (parsePre text); r := r'
    match p with | .ok c => pre := some c | .error e => throw (IO.userError s!"tool bug, please report: size mode's contract: {e}")
  let (spec, r') ← narrowed { names := so.sym.map (·.1), descs := so.sym.map (·.2), V, pre } o.conflicts r
  let (shapes, r') ← if so.split then launchShapes spec so.maxSplits (2 * CONFLICTS) r' else pure (none, r')
  r := r'
  if let some #[] := shapes then
    return Json.mkObj [("status", "ok"), ("mode", "symbolic-sizes"), ("verdict", "incomplete"),
      ("pre_sha256", preDigestJson), ("findings", Json.arr #[]),
      ("stats", Json.mkObj [("incomplete_reasons", Json.mkObj [("precondition unsat", (1 : Nat))]), ("pre_sha256", preDigestJson)])]
  let specs := match shapes with | some vs => vs.map fun v => { spec with fixed := v } | none => #[spec]
  let mut findings : Array Json := #[]; let mut stats : Array (String × Nat) := #[]; let mut inc : Array (String × Nat) := #[]
  let mut ncand := 0; let mut explored := 0; let mut seen : Array (String × Nat) := #[]; let mut ids := 0
  let mut workLeft : Int := (o.budgetS * WORK_PER_S.toFloat).toUInt64.toNat
  let deadline := t0 + (o.wallCap * o.budgetS * 1000).toUInt64.toNat
  let confRef ← IO.mkRef ({ deadline := (← IO.monoMsNow) + (o.confirmBudgetS.getD o.budgetS * 1000).toUInt64.toNat } : Confirmer)
  for sp in specs do
    let now ← IO.monoMsNow
    if workLeft ≤ 0 || now ≥ deadline then
      inc := bump inc (if workLeft ≤ 0 then "work budget (launch shapes left)" else "wall-clock cap (launch shapes left)") 1; break
    let ctx := buildCtx inp o now o.dump (sizeMode := true) (workLimit := some workLeft.toNat) (wallMs := some (deadline - now))
    let eng : Eng := { tab := r.tab, ids, sym := some sp, solver := { opts := { cadical := inp.cadical, timeout := 60 }, conflicts := o.conflicts } }
    let seen' := seen
    let act : EM (Nat × Nat × Array (String × Nat) × Array Json) := do
      bindSizes; setupThreads; run
      let (w, nc, st) := (← work, (← get).cands.size, (← get).stats)
      if !o.confirm || (← get).cands.isEmpty then return (w, nc, st, #[])
      modify fun e => { e with cands := e.cands.filter fun (k, _) => !seen'.contains k }
      return (w, nc, st, ← confirm o.attempts confRef (some reload) emitSeal)
    let (res, e) ← (act.run ctx).run.run eng
    let (w, nc, est, fs) ← match res with
      | .ok x => pure x
      | .error (.abort why) => return Json.mkObj [("status", "unsupported"), ("reason", why)]
      | .error (.budget why) => throw (IO.userError s!"tool bug, please report: budget outside a path: {why}")
      | .error _ => throw (IO.userError "tool bug, please report: a merge exception outside a merge")
    r := { r with tab := e.tab }; ids := e.ids; workLeft := workLeft - w; explored := explored + 1
    stats := addCounts stats est
    if e.solver.satCacheHits > 0 then stats := bump stats "sat-cache-hits" e.solver.satCacheHits
    inc := addCounts inc e.incomplete; ncand := ncand + nc
    for f in fs do if isDefinite f then seen := seen.push (findingKey f)
    findings := findings ++ fs
  let mut best : Array ((String × Nat) × Json) := #[]
  for f in findings do
    let k := findingKey f
    match best.findIdx? (·.1 == k) with
    | none => best := best.push (k, f)
    | some i => if !isDefinite best[i]!.2 && isDefinite f then best := best.set! i (k, f)
  let fsOut := best.map fun (_, f) => match f with | .obj _ => f.setObjVal! "pre_sha256" preDigestJson | _ => f
  let verdict := if fsOut.any isDefinite then "violation-confirmed"
    else if inc.isEmpty && ncand == 0 && explored == specs.size then "safe-for-this-launch" else "incomplete"
  let t1 ← IO.monoMsNow
  let mut st := stats.toList.map fun (k, v) => (k, (v : Json))
  st := st ++ [("incomplete_reasons", countsJson inc),
    ("launch_shapes", if shapes.isSome then (specs.size : Json) else Json.null),
    ("shapes_explored", (explored : Json)), ("candidates", (ncand : Json)),
    ("pre_sha256", preDigestJson), ("elapsed_s", roundMs (t1 - t0))]
  let runs := (← confRef.get).concreteRuns
  if runs > 0 then st := st ++ [("confirm:concrete-runs", (runs : Json))]
  return Json.mkObj [("status", "ok"), ("mode", "symbolic-sizes"), ("verdict", verdict),
    ("pre_sha256", preDigestJson), ("stats", Json.mkObj st), ("findings", Json.arr fsOut)]

end AIRLean.Symb.Search
