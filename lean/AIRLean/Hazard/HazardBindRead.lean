import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Hazard.HazardBind
import AIRLean.Hazard.HazardAirFile
import AIRLean.Rec.Trace
import AIRLean.Bounds.KernelExtent

/-!
# `hazardcheck`'s binding facts read from the recording (`AIRLean.HazardBindRead`)
-/

namespace AIRLean.HazardBindRead
open Lean Std AIRLean.JsonUtil AIRLean.HazardBind AIRLean.Rec

abbrev Key := Nat × Nat × Nat

structure Cache where
  air : IO.Ref (HashMap (String × String × String) (Option Air))
  lines : IO.Ref (HashMap String ((Nat × String) × HashMap Key Line))
  extents : IO.Ref (HashMap String (List (Nat × String) × Json))

def Cache.new : IO Cache := do
  return { air := ← IO.mkRef {}, lines := ← IO.mkRef {}, extents := ← IO.mkRef {} }

private def nat2 (r : Json) : Except String (Nat × Nat) := do pure (← natAt r 0, ← natAt r 1)
private def nat3 (r : Json) : Except String Key := do pure (← natAt r 0, ← natAt r 1, ← natAt r 2)
private def nat4 (r : Json) : Except String (Nat × Nat × Nat × Nat) := do
  pure (← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3)

def stampOf (p : String) : IO (Nat × String) := do
  if !(← System.FilePath.pathExists p) then return (0, "")
  let md ← System.FilePath.metadata p
  return (md.byteSize.toNat, s!"{md.modified.sec}.{md.modified.nsec}")

def airOfAnswer (j : Json) : Option Air := do
  let m := j.getObjValD "modes"
  let .obj _ := m | none
  let forms ← jBool? j "forms_pointers"
  let types := (jObjEntries (m.getObjValD "types")).filterMap fun (k, v) => do pure (← k.toNat?, ← asStr? v)
  return { ro := jNatList m "ro", declared := jNatList m "declared", unused := jNatList m "unused",
           declaredRo := jNatList m "declared_ro", types, forms,
           texRo := jNatList m "tex_ro", texDeclared := jNatList m "tex_declared",
           texUnused := jNatList m "tex_unused", texDeclaredRo := jNatList m "tex_declared_ro" }

def kernelAir (c : Cache) (j : Json) : IO (HashMap Key (Option Air)) := do
  let ka := j.getObjValD "kernel_air"
  let mut airs : Array (Option Air) := #[]
  for t in jArr ka "files" do
    let path := ((t.getArrVal? 0).toOption.bind asStr?).getD ""
    let (size, time) ← stampOf path
    let k := (s!"{path}\x00{size}\x00{time}", ((t.getArrVal? 1).toOption.bind asStr?).getD "",
              ((t.getArrVal? 2).toOption.getD .null).compress)
    match (← c.air.get)[k]? with
    | some a => airs := airs.push a
    | none =>
      let a := airOfAnswer (← HazardAirFile.answer t)
      c.air.modify (·.insert k a); airs := airs.push a
  let mut out : HashMap Key (Option Air) := {}
  for r in jArr ka "of" do
    if let .ok (p, e, s, i) := nat4 r then out := out.insert (p, e, s) (airs[i]?.getD none)
  return out

def bindOf (b : Rec.Binding) : Bind :=
  { index := b.index, bid := b.bufferId, offset := b.offset, length := b.length, alloc := b.allocLength,
    gpu := b.gpuAddress, extent := b.extent, extentSrc := b.extentSrc, stored := b.data.isSome,
    unordered := b.unordered.map (·.toList) }

def fixupOf : Json → Option HazardBind.Fixup
  | f@(.obj _) => some {
      target := jStr? f "target", inBuffer := jStr? f "in" == some "buffer",
      index := match f.getObjValD "index" with | .null => none | v => some (asNat? v) }
  | _ => none

def texBindsOf (o : Json) : List (Nat × String) :=
  (jArr o "textures").filterMap fun t => do
    pure (← jNat? t "index", ← jStrNE? t "buffer" <|> jStrNE? t "tex_id")

def lineOf (d : Rec.Dispatch) (o : Json) : Line :=
  let v1 := (d.bytesArgs.find? (·.1 == 1)).bind fun (_, b) => if b.size ≥ 4 then some (Codec.le32 b 0) else none
  { kernel := d.kernel, origin := d.origin, source := !(d.source.getD "").isEmpty,
    buffers := (d.buffers.map bindOf).toList, resources := (d.resources.map bindOf).toList,
    fixups := (jArr o "pointer_fixups").filterMap fixupOf, value1 := v1, texBindings := texBindsOf o }

def readLines (c : Cache) (rec : String) : IO (HashMap Key Line) := do
  let stamp ← stampOf rec
  if let some (s, m) := (← c.lines.get)[rec]? then if s == stamp then return m
  let r ← Recording.open rec
  let (m, _) ← forLines rec r.notes (({} : HashMap Key Line), ({} : HashSet Key)) fun (m, dup) no _ _ o => do
    let w := s!"{rec}:{no}"
    if !(← lift (icbRan r.ranges w o)) then return (m, dup)
    let d ← r.dispatch w o; let k := d.key
    if dup.contains k then return (m, dup)
    if m.contains k then return (m.erase k, dup.insert k)
    return (m.insert k (lineOf d o), dup)
  c.lines.modify (·.insert rec (stamp, m)); return m

def kernelExtents (c : Cache) (rec : String) : IO Json := do
  let stamp := [← stampOf rec, ← stampOf (rec ++ ".meta.jsonl")]
  if let some (s, a) := (← c.extents.get)[rec]? then if s == stamp then return a
  let r ← Recording.open rec
  let rows ← if r.md.calls.isEmpty then pure #[] else do
    let n ← countLaunches rec r.ranges
    forLines rec r.notes #[] fun acc no ofs _ o => do
      let w := s!"{rec}:{no}"
      if !(← lift (icbRan r.ranges w o)) then return acc
      let d ← parseDispatch w r.store o
      if !d.kernel.startsWith "custom_kernel_" then return acc
      return (KernelExtent.rows r.md d (attachKernelExtents r.md n d)).foldl (init := acc)
        fun acc (k, i, lo, hi) => acc.push (toJson [(ofs : Int), (k : Int), i, lo, hi])
  let a := Json.arr rows; c.extents.modify (·.insert rec (stamp, a)); return a

def givenLines (j : Json) : IO (HashMap Key Line) := do
  let mut m : HashMap Key Line := {}
  for r in jArr j "lines" do
    let k ← IO.ofExcept (nat3 r)
    let o := (r.getArrVal? 3).toOption.getD .null
    m := m.insert k (lineOf (← parseDispatch "lines" none o) o)
  return m

def imageLines (m : HashMap Key Line) (pid epoch : Nat) : HashMap Key Line :=
  if m.toList.any (·.1.1 != 0) then m
  else m.fold (init := {}) fun acc (_, _, s) l => acc.insert (pid, epoch, s) l

structure BOp where
  n : Nat
  enc : Nat
  cb : Nat
  dispatch : Bool
  seq : Option Nat
  bufs : List (Nat × String)
  dst : Option Nat

def strBufs (bs : Array (Nat × Json)) : List (Nat × String) :=
  bs.toList.map fun (u, b) => (u, (asStr? b).getD "\x00")

def opsOfAcc (t : TraceAcc) : List BOp :=
  let enc : HashMap Nat Nat := HashMap.ofList (t.ops.toList.filterMap fun r => (nat2 r).toOption)
  t.opRows.toList.map fun o =>
    { n := o.n, enc := enc.getD o.n 0, cb := o.cb, dispatch := o.dispatch, seq := o.seq,
      bufs := strBufs o.bufs, dst := o.dst }

def opsOfRows (trace : Json) : Except String (List BOp) :=
  (jArr trace "ops").mapM fun r => do
    let bufs ← match (r.getArrVal? 6).toOption with
      | some (.arr a) => a.toList.mapM fun p => do pure (← natAt p 0, ((p.getArrVal? 1).toOption.bind asStr?).getD "\x00")
      | _ => throw "an in-memory trace's ops need their bindings"
    pure { n := ← natAt r 0, enc := ← natAt r 1, cb := ← natAt r 2, dispatch := ← boolAt r 4,
           seq := ← optAt r 5, bufs, dst := ← optAt r 7 }

def kindOf (lines : HashMap Key Line) (airs : HashMap Key (Option Air)) (pid epoch : Nat) (o : BOp) :
    OpK × Option Line :=
  if o.dispatch then
    let k := (pid, epoch, o.seq.getD 0)
    let l := o.seq.bind fun _ => lines[k]?
    (.dispatch l ((airs[k]?).getD none), l)
  else (.blit o.dst, none)

def nj (n : Nat) : Json := toJson n

def fill (j : Json) (ops : List BOp) (lines : HashMap Key Line) (airs : HashMap Key (Option Air))
    (pid epoch : Nat) : Json × Json × Json := Id.run do
  let ks := ops.map fun o => (o, kindOf lines airs pid epoch o)
  let scanOps (f : BOp → OpK → Nat → String → Option Json) :=
    ks.flatMap fun (o, k, _) => o.bufs.filterMap fun (u, b) => f o k u b
  let mwTracked := scanOps fun o k u b => if opTrackedMayWrite k u b then some (.arr #[nj o.n, nj u]) else none
  let mwAll := scanOps fun o k u b => if opMayWrite k u b then some (.arr #[nj o.n, nj u]) else none
  let modes := scanOps fun o k u b =>
    let c := raceMode k u b; if c != 3 then some (.arr #[nj o.n, nj u, nj c]) else none
  let fences := ks.filterMap fun (o, _, l) => do let (upd, f, v) ← fenceOf (← l) o.bufs; pure (o, upd, f, v)
  let mlx := fences.map fun (o, upd, f, v) => Json.arr #[nj o.enc, .bool upd, jOptNat f, jOptNat v, nj o.n]
  let fops := fences.filterMap fun (o, _, f, _) => f.map fun u => Json.arr #[nj o.n, nj u]
  let trace := ((j.getObjValD "trace").setObjVal! "may_write" (.arr mwTracked.toArray)).setObjVal! "mlx" (.arr mlx.toArray)
  let mut j := (j.setObjVal! "trace" trace).setObjVal! "fence_ops" (.arr fops.toArray)
  if let .obj _ := j.getObjValD "pairs" then
    j := j.setObjVal! "pairs" ((j.getObjValD "pairs").setObjVal! "modes" (.arr modes.toArray))
  let byN : HashMap Nat (BOp × OpK × Option Line) := HashMap.ofList (ks.map fun (o, k, l) => (o.n, (o, k, l)))
  if let some ws := jArr? j "unwritten_walk" then
    let ws := ws.map fun w =>
      match jArr? w "ops" with
      | none => w
      | some rows =>
        let rows := rows.map fun r => match r with
          | .arr a =>
            match (a[6]?.bind asNat?).bind (byN[·]?) with
            | none => r
            | some (o, k, l) =>
              let binds : Array Json := match (a[3]? : Option Json) with
                | some (.arr bs) => bs.filterMap fun b => do
                  let u ← (b.getArrVal? 0).toOption.bind asNat?
                  let bid := (o.bufs.lookup u).getD "\x00"
                  let na := match k, l with | .dispatch _ ai, some l => noAccess l ai bid | _, _ => false
                  pure (Json.arr #[nj u, .bool na, .bool (opMayWrite k u bid)])
                | _ => #[]
              let kind : Json := match (a[2]? : Option Json) with
                | some (.str "line") | some (.str "dispatch") => .str (if l.isSome then "line" else "dispatch")
                | some x => x | none => .null
              .arr ((a.set! 2 kind).set! 3 (.arr binds))
          | _ => r
        w.setObjVal! "ops" (.arr rows.toArray)
    j := j.setObjVal! "unwritten_walk" (.arr ws.toArray)
  return (j, .arr mwAll.toArray, .arr modes.toArray)

def uncommitted (trace : Json) (cb : Nat) : Bool :=
  (jArr trace "cbs").any fun c => (natAt c 0).toOption == some cb && (c.getArrVal? 2).toOption == some .null

def outputsAnswer (trace : Json) (ops : List BOp) (lines : HashMap Key Line)
    (airs : HashMap Key (Option Air)) (pid epoch : Nat) : Json :=
  .arr (ops.flatMap fun o =>
    match kindOf lines airs pid epoch o with
    | (.dispatch _ a, some l) =>
      if uncommitted trace o.cb then [] else
      let uidOf (b : String) : Option Nat := (o.bufs.reverse.find? (·.2 == b)).map (·.1)
      (outputs l a).filterMap fun x => (uidOf x.bid).map fun u =>
        Json.arr #[nj o.n, nj u, .str x.bid, toJson x.index, toJson x.lo, toJson x.hi, jOptStr x.ty]
    | _ => []).toArray

def untaintAnswer (keys : List Key) (lines : HashMap Key Line) (airs : HashMap Key (Option Air)) : Json :=
  .arr (keys.flatMap fun (p, e, s) =>
    match lines[(p, e, s)]? with
    | none => []
    | some l =>
      let peer (q : Int) : Option (Line × Option Air) :=
        if q < 0 then none else (lines[(p, e, q.toNat)]?).map fun x => (x, (airs[(p, e, q.toNat)]?).getD none)
      let one (kind : Nat) (bs : List Bind) : List Json :=
        bs.zipIdx.filterMap fun (b, i) => (untaint b peer).map fun (n, keep) =>
          Json.arr #[nj p, nj e, nj s, nj kind, nj i, toJson n, .bool keep, .str b.bid]
      one 0 l.buffers ++ one 1 l.resources).toArray

def asked (j : Json) (k : String) : Bool := !(j.getObjValD k).isNull

def request (c : Cache) (j : Json) (ev : Option (String × TraceAcc × Nat × Nat)) :
    IO (Json × List (String × Json)) := do
  let ke ← match jStr? j "kernel_extents" with
    | some rec => pure [("kernel_extents", ← kernelExtents c rec)] | none => pure []
  if !asked j "kernel_air" then return (j, ke)
  let airs ← kernelAir c j
  let mut j := j; let mut out := []
  let given ← givenLines j
  let tr ← match ev with
    | some (rec, t, pid, epoch) => pure (some (opsOfAcc t, imageLines (← readLines c rec) pid epoch, pid, epoch))
    | none =>
      if asked j "trace" then
        let (pid, epoch) ← IO.ofExcept (nat2 (j.getObjValD "image"))
        pure (some (← IO.ofExcept (opsOfRows (j.getObjValD "trace")), given, pid, epoch))
      else pure none
  if let some (ops, lines, pid, epoch) := tr then
    let (j', mwAll, modes) := fill j ops lines airs pid epoch; j := j'
    if asked j "binding_rows" then
      let tr := j.getObjValD "trace"
      out := out ++ [("binding_rows", Json.mkObj [("may_write", mwAll),
        ("mlx", tr.getObjValD "mlx"), ("fence_ops", j.getObjValD "fence_ops"), ("modes", modes)])]
    if asked j "unwritten_outputs" then
      out := out ++ [("unwritten_outputs", outputsAnswer (j.getObjValD "trace") ops lines airs pid epoch)]
  if asked j "untaint" then
    let u := j.getObjValD "untaint"
    let lines ← match jStr? u "rec" with | some rec => readLines c rec | none => pure given
    let keys := (jArr u "keys").filterMap fun k => (nat3 k).toOption
    out := out ++ [("untaint", untaintAnswer keys lines airs)]
  return (j, ke ++ out)

end AIRLean.HazardBindRead
