import Lean.Data.Json
import AIRLean.Hazard.HazardRules
import AIRLean.Hazard.CmdOrderKeys
import AIRLean.Hazard.HazardPairsDefs
import AIRLean.Rec.Trace
import AIRLean.Hazard.HazardWhy
import AIRLean.Hazard.HeapAlias
import AIRLean.Rec.Observe
import AIRLean.Hazard.HazardAir
import AIRLean.Hazard.HazardConflict
import AIRLean.Hazard.HazardUnwritten
import AIRLean.Hazard.HazardCaps
import AIRLean.Hazard.HazardWalk
import AIRLean.Access.PerfWrites
import AIRLean.Hazard.HazardBindRead
import AIRLean.Hazard.HazardAirFile
import AIRLean.Verdict.Seal
import AIRLean.Verdict.HwProfiles

namespace AIRLean.Cmd.HazardCheck

/-!
`lake exe airlean-bin hazardcheck`: the inter-dispatch decider. Reads one JSON object per
line on stdin (one process's trace and the questions about it) and writes one per line.

Input keys (each optional but `trace` when `order` or `race` is given):
* `events`: `[rec, pid, epoch]`: the trace of that process image is read from the recording's
  events file (`AIRLean.Rec.readTraces`); `trace` then gives only `may_write`
  and `mlx` (from the AIR), and `ctx` nothing. A repeated command buffer or encoder id there
  leaves every question undecided. The answer then has `lost`: the runs `[a, b]` of `n` missing
  from that image's events (the Lean-native hazard/reporting layer caps the tiers across them). The recorded parts of the
  questions are read there too (`AIRLean.Rec.Observe`): the indirect commands (`ctx.icb`); a
  `gpu_error`'s code and domain (a command buffer the recording shows no failure of is
  undecided); a `host` row's trap, which must be the recording's (row `n`, cb, status, write,
  uid and the offset, a 16th field), whether its operation is a known dispatch, and the byte
  before it (for an exact hit, `hit` 1); a `race` byte's previous values (`aiD`, `aiV`, `biD`,
  `biV`) at its offset, a 17th field (none without it); a `launch` row's limits from the dispatch
  line and event of its operation, a 6th field (`launchRow`; undecided without it, or when the
  lines that share its key give other tiers);
* `trace`: an object with the lists (`null` = unknown) `cbs [[cb, q, commit, host, complete,
  enqueue]]`, `encs [[enc, cb, n, compute, concurrent]]`, `ops [[n, enc, cb, [uid, ...]]]`,
  `may_write [[n, uid]]`, `untracked [uid]`, `barriers [[enc, n, buffers, [uid, ...]]]`,
  `fence_updates` / `fence_waits [[n, enc, fence]]`, `signals` / `waits [[n, cb, event, value]]`,
  `host_events` / `host_signals [[n, event, value]]`, `mlx [[enc, update, fence, value[, n]]]`
  (`parseTrace`), `icb_calls [[enc, lo, hi]]` (the positions of the first and last command of
  each `executeCommandsInBuffer` call, `CmdOrder.IcbCall`; absent: none); `ctx`: `{"blits":
  [n], "icb": [n], "mtl4": b, "efault": b}` (`HazardRules.Ctx`);
* `order`: `[[n_a, n_b, uid]]`, answered `"o"` (ordered), `"s"` (-serialized), `"u"`
  (unordered) by `CmdOrder.verdictFast` (`verdictFast_sound`, `verdictFast_eq`; a trace with a repeated command buffer or encoder id is an error);
* `race`: `[[n_a, n_b, uid, [byte]]]`, `byte` the 16 fields of `HazardRules.Byte` in order,
  answered `[v, relation, tier]` (`raceTier`, `race_definite`);
* `launch`: `[[tpt, max_threads, grid, static, dynamic]]` → `[threads tier, memory tier]`;
* `pairs`: `{"modes": [[n, uid, code]], "cap": c, "budget": b}` (`HazardPairs.Obs`): every
  candidate pair the ordering does not settle, `{"pairs": [[n_a, n_b, uid, "s" | "u" | "!why",
  relation, text]],
  "found": k, "decided": d, "trusted": b}` (`pairs_complete`; `found > cap`: only the first
  `cap` kept; beyond `budget` full verdicts the answer is `"!not decided"`; not `trusted`
  (repeated ids, `HazardPairs.trust`): every candidate, undecided);
* `fence_ops`: `[[n, uid]]`, the fence word of each MLX fence kernel (`HazardBind.fenceOf`);
* `kernel_air`: `{"files": [[path, kernel, function constants]], "of": [[pid, epoch, seq, i]]}`,
  the AIR file of each dispatch's kernel (what the kernel uses of it, `AIRLean/Hazard/HazardAirFile.lean`): with it Lean reads the binding facts itself
  (`AIRLean/Hazard/HazardBindRead.lean`) from the dispatch lines of the recording (`events`) or of
  `lines` (`[[pid, epoch, seq, line]]`, with `image [pid, epoch]`, a trace built in memory),
  and fills in `trace`'s `may_write` and `mlx`, `fence_ops`, the `pairs` codes and the facts of
  the `unwritten_walk` bindings (an `ops` row's 7th field its `n`; the `trace` `ops` rows then
  carry `[seq, [[uid, buffer id]], destination uid]`); it also answers `binding_rows`,
  `unwritten_outputs` (`HazardBind.outputs`) and `untaint` (`{"rec", "keys"}`,
  `HazardBind.untaint`);
* `kernel_extents`: a recording's path → `[[byte offset of the line, position, index, lo, hi]]`,
  the extents of `mx.fast.metal_kernel` arrays from the call marks (`Rec.attachKernelExtents`,
  each checked: `KernelExtent.rows_sound`);
* `gpu_error`: `[[cb, code, domain ok]]` → tier; `host`: `[[n, n_op, cb, status, write,
  dispatch, hit, exact set, complete, fin, fin state, in, in valid, host sync, uid]]` → tier
  (`HazardPairs.hostTierW`);
  `unwritten`: `[[hold, sees, generated, saturated, reader writes, clean]]` → tier;
* `air`: `[[text, kernel, function constants]]` (a kernel's AIR text) → `{"forms_pointers",
  "host_sync", "modes"}` (`AIRLean/Hazard/HazardAir.lean`; `modes` the bindings' facts or `"!why"`),
  or `"!why"` when the text does not parse;
* `air_file`: `[[path, kernel, function constants]]`: the same facts of what the kernel uses of
  the AIR file (`AIRLean/Hazard/HazardAirFile.lean`);
* `conflict`: `[[a, b, inputs sent]]`, two access sets of one buffer as files
  (`AIRLean/Hazard/HazardConflict.lean` `readSide`) → `{"tier", "what", "bytes", "reason",
  "directions", "witness"}` (`HazardConflict.conflict`, `conflict_definite`; the witness bytes
  are the `race` question's), or `{"need": n}` when the verdict needs the first `n` bytes each
  side saw before it ran and they were not sent; `host_obs`: `[[side, off, write]]` → a host
  trap's observations of the operation's access set at the byte (`HazardConflict.hostObs`), or
  null when it is unknown;
* `unwritten_gap`: `[[producer side, lo, hi]]` → the runs of `[lo, hi)` the producer left
  unwritten, or null; `unwritten_read`: `[{"p", "q", "gap", "lo", "hi", "ty", "via", "run"}]` →
  the reader's seeded bytes before its run, its observations, tier and reasons after it
  (`AIRLean/Hazard/HazardUnwritten.lean` `readRow`); `unwritten_walk`: `[{"ops", "q"}]` → per
  `[producer position, uid]` of `q`, `{"filled", "reads": [[position, via]]}` (the readers up to
  the first operation that may write the buffer, `HazardWalk.reads`, `walk_sound`);
* `perf_dead`: `[{"sides", "n", "order"}]` → per row `[[writer, overwriter, dead bytes, written
  bytes]]`; `perf_noop`: `[[side, ...]]` → per row the bytes of a no-op write, 0 for none
  (`AIRLean/Access/PerfWrites.lean`, `airlean perf`'s dead and no-op writes; facts, no tier);
* `cap`: `[[kind, tier, generated, lost]]` → the tier without DEFINITE or CONFIRMED from a run
  that read generated bytes or across a gap in the events (`HazardCaps.capTier`); `confirm`:
  `[["race", tier, ok, stable, differs[, rule]]]` → tier, `[["launch", tier, ok, unchanged, control
  changed]]` → `[tier, skipped]` (the GPU replays, `raceConfirm`, `launchConfirm`).
Tiers are `"none"`, `"suspect"`, `"definite"`, `"confirmed"`; a question that cannot be decided
is answered `"!<why>"`; malformed input `{"error": "..."}`. `race_why` and `host_why` say, for
each `race` and `host` question, why a conflict its observations show is only SUSPECT (`""`:
nothing beyond them); a pair's `text` says why it is not ordered. All three are built in
`AIRLean/Hazard/HazardWhy.lean` from the data the decision read (`raceWhy_holds`, `hostWhy_holds`:
the reason given is true of it).
-/

open Lean AIRLean.CmdOrder AIRLean.HazardRules
open AIRLean.Rec (natAt boolAt optAt)

def arr (j : Json) (k : String) : Except String (Array Json) := (j.getObjValD k).getArr?

def natsAt (r : Json) (i : Nat) : Except String (List Nat) := do
  (← (← r.getArrVal? i).getArr?).toList.mapM Json.getNat?

def rows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) :=
  do (← arr j k).toList.mapM f

def parseTrace (j : Json) : Except String (Trace × (Op → Nat → Bool)) := do
  let untr : Std.HashSet Nat := Std.HashSet.ofList (← (← arr j "untracked").toList.mapM Json.getNat?)
  let texs : Std.HashSet Nat := Std.HashSet.ofList (← match j.getObjValD "textures" with
    | .null => pure []
    | v => (← v.getArr?).toList.mapM Json.getNat?)
  let mwl : Std.HashSet (Nat × Nat) := Std.HashSet.ofList (← rows j "may_write" fun r => do pure (← natAt r 0, ← natAt r 1))
  let evc (r : Json) : Except String EvCmd := do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let qevc (r : Json) : Except String QEvCmd := do
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3⟩
  let hev (r : Json) : Except String HostEv := do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
  let fev (r : Json) : Except String FenceEv := do
    let st ← match r.getArrVal? 3 with
      | .ok .null | .error _ => pure none
      | .ok v => some <$> v.getNat?
    pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, st⟩
  let boolD (r : Json) (i : Nat) : Except String Bool :=
    match r.getArrVal? i with | .ok v => v.getBool? | .error _ => pure false
  let natD0 (r : Json) (i : Nat) : Except String Nat :=
    match r.getArrVal? i with | .ok v => v.getNat? | .error _ => pure 0
  let opStage (r : Json) : Except String Nat :=
    match r.getArrVal? 8 with
    | .ok (.num _) => (r.getArrVal? 8).bind Json.getNat?
    | _ =>
      match r.getArrVal? 4 with
      | .ok (.num _) => (r.getArrVal? 4).bind Json.getNat?
      | .ok (.bool b) => pure (if b then stageDispatch else stageBlit)
      | _ => pure stageDispatch
  let t : Trace := {
    cbs := ← rows j "cbs" fun r => do
      pure (← natAt r 0, ⟨← natAt r 1, ← optAt r 2, ← optAt r 3, ← optAt r 4, ← optAt r 5, ← boolD r 6⟩)
    encs := ← rows j "encs" fun r => do
      pure (← natAt r 0, ⟨← natAt r 1, ← natAt r 2, ← boolAt r 3, ← boolAt r 4, ← boolD r 5⟩)
    ops := ← rows j "ops" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natsAt r 3, ← opStage r⟩
    barriers := ← rows j "barriers" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← boolAt r 2, ← natsAt r 3,
        ← boolD r 4, ← natD0 r 5, ← natD0 r 6, ← natD0 r 7, ← boolD r 8⟩
    untracked := fun u => untr.contains u
    isTex := fun u => texs.contains u
    fenceUpd := ← rows j "fence_updates" fev
    fenceWait := ← rows j "fence_waits" fev
    signals := ← rows j "signals" evc
    waits := ← rows j "waits" evc
    hostEv := ← rows j "host_events" hev
    hostSig := ← rows j "host_signals" hev
    mlx := ← rows j "mlx" fun r => do
      let mn ← match r.getArrVal? 4 with
        | .ok .null | .error _ => pure none
        | .ok v => some <$> v.getNat?
      pure ⟨← natAt r 0, ← boolAt r 1, ← optAt r 2, ← optAt r 3, mn⟩
    -- absent (a trace without indirect command buffer calls): every serial encoder orders all
    calls := ← match j.getObjValD "icb_calls" with
      | Json.null => pure []
      | _ => rows j "icb_calls" fun r => do pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2⟩
    qBarriers := ← match j.getObjValD "q_barriers" with
      | Json.null => pure []
      | _ => rows j "q_barriers" fun r => do
          pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← boolAt r 3, ← natAt r 4, ← natAt r 5, ← natAt r 6⟩
    qSignals := ← match j.getObjValD "q_signals" with
      | Json.null => pure []
      | _ => rows j "q_signals" qevc
    qWaits := ← match j.getObjValD "q_waits" with
      | Json.null => pure []
      | _ => rows j "q_waits" qevc }
  return (t, fun o u => mwl.contains (o.n, u))

/-- The rows of question `k`; none when the key is absent. (The trace's keys are all required:
a missing list would drop synchronisation.) -/
def qrows {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (List β) :=
  match j.getObjValD k with
  | Json.null => pure []
  | _ => rows j k f

def badMap (bad : List (String × Nat × String)) (k : String) : Std.HashMap Nat String :=
  bad.foldl (fun m (k', i, why) => if k' == k then m.insert i why else m) {}

/-- Like `qrows`, skipping row indices recorded in `skip` (answering them with `onSkip why`). -/
def qrowsSkip {β : Type} (j : Json) (k : String) (skip : Std.HashMap Nat String)
    (onSkip : String → β) (f : Json → Except String β) : Except String (List β) :=
  match j.getObjValD k with
  | Json.null => pure []
  | _ => do
    let rs ← arr j k
    rs.toList.zipIdx.mapM fun (r, i) =>
      match skip[i]? with
      | some why => pure (onSkip why)
      | none => f r

def tierS : Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

def relS : Rel → String
  | .concurrent => "concurrent-encoder" | .partialBarrier => "concurrent-encoder-partial-barrier"
  | .crossEncoder => "cross-encoder" | .crossEncoderMtl4 => "cross-encoder-mtl4"
  | .crossCB => "cross-command-buffer"
  | .crossQueue => "cross-queue" | .crossQueueTracked => "cross-queue-tracked"
  | .icbCall => "icb-call"

def verdictS : Verdict → String
  | .ordered => "o" | .serialized => "s" | .unordered => "u"

def optBoolAt (r : Json) (i : Nat) : Except String (Option Bool) := do
  match ← r.getArrVal? i with
  | Json.null => pure none
  | v => some <$> v.getBool?

def byteOf (r : Json) : Except String Byte := do
  pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5, ← boolAt r 6,
    ← boolAt r 7, ← natAt r 8, ← natAt r 9, ← natAt r 10, ← natAt r 11, ← natAt r 12, ← natAt r 13,
    ← natAt r 14, ← natAt r 15⟩

def tierAt (r : Json) (i : Nat) : Except String Tier := do
  match ← (← r.getArrVal? i).getStr? with
  | "none" => pure .none | "suspect" => pure .suspect | "definite" => pure .definite
  | "confirmed" => pure .confirmed
  | t => throw s!"tier {t}"

def ctxOf (j : Json) : Except String Ctx := do
  let nats (k : String) : Except String (List Nat) := do
    match j.getObjValD k with
    | Json.null => pure []
    | v => (← v.getArr?).toList.mapM Json.getNat?
  let flag (k : String) : Except String Bool := do
    match j.getObjValD k with
    | Json.null => pure false
    | v => v.getBool?
  pure ⟨← nats "blits", ← nats "icb", ← flag "mtl4", ← flag "efault", ← flag "opaque"⟩

def strs (l : List String) : Json := Json.arr (l.map Json.str).toArray

/-- A reported pair with its relation (`HazardRules.relation`, which needs no verdict) and its
text (`pairWhy`). -/
def pairS (t : Trace) (byN : Std.HashMap Nat Op) : Nat × Nat × Nat × Except String Verdict → Json
  | (a, b, u, r) =>
    let rel := match byN[a]?, byN[b]? with
      | some oa, some ob => some (relation t oa ob u)
      | _, _ => none
    Json.arr #[toJson a, toJson b, toJson u, Json.str (match r with
      | .ok v => verdictS v
      | .error e => "!" ++ e), Json.str ((rel.map relS).getD ""),
      Json.str ((rel.map (pairWhy · r)).getD "")]

def bufRangesOf (j : Json) : Except String (List AIRLean.HeapAlias.BufRange) := do
  match j.getObjValD "buf_ranges" with
  | Json.null => pure []
  | _ => rows j "buf_ranges" fun r => do
      pure ⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5,
            ← boolAt r 6, ← boolAt r 7⟩

def aliasPairS (ap : AIRLean.HeapAlias.AliasPair) : Json :=
  Json.arr #[toJson ap.na, toJson ap.nb, toJson ap.ov.u1, toJson ap.ov.u2, toJson ap.ov.heapUid,
    .bool ap.ov.exact, toJson ap.ov.offA, toJson ap.ov.offB, toJson ap.ov.span,
    Json.str (match ap.verdict with | .ok v => verdictS v | .error e => "!" ++ e),
    Json.str (relS ap.rel), Json.str ap.why]

/-- The answers about the trace (`order`, `race`, `alias_race`, `pairs`, `host`, `gpu_error`). -/
def traceAnswers (j : Json) (bad : List (String × Nat × String) := []) : Except String (List (String × Json)) := do
  let tj := j.getObjValD "trace"
  let (t, mw) ← parseTrace tj
  let branges ← bufRangesOf tj
  let cx ← ctxOf (j.getObjValD "ctx")
  let ix := index t
  let byN : Std.HashMap Nat Op := Std.HashMap.ofList (t.ops.map fun o => (o.n, o))
  let qs ← qrows j "order" fun r => do pure (← natAt r 0, ← natAt r 1, ← natAt r 2)
  let rs ← qrowsSkip j "race" (badMap bad "race") Except.error fun r => do
    pure (.ok (← natAt r 0, ← natAt r 1, ← natAt r 2, ← (← (← r.getArrVal? 3).getArr?).toList.mapM byteOf))
  let ars ← qrowsSkip j "alias_race" (badMap bad "alias_race") Except.error fun r => do
    pure (.ok (← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5,
          ← boolAt r 6, ← (← (← r.getArrVal? 7).getArr?).toList.mapM byteOf))
  let pq := j.getObjValD "pairs"
  let modes ← qrows pq "modes" fun r => do pure ((← natAt r 0, ← natAt r 1), ← natAt r 2)
  let fws ← qrows j "fence_ops" fun r => do pure (← natAt r 0, ← natAt r 1)
  let x : AIRLean.HazardPairs.Obs := ⟨Std.HashMap.ofList modes, Std.HashMap.ofList fws⟩
  let cap := (pq.getObjValD "cap").getNat?.toOption.getD 100000
  let budget := (pq.getObjValD "budget").getNat?.toOption.getD 100000
  -- the graphs only when a question needs them
  let isOk {α : Type} : Except String α → Bool
    | .ok _ => true
    | .error _ => false
  let asked := !(qs.isEmpty && !(rs.any isOk) && !(ars.any isOk))
  let (gt, gf) := if !asked then (⟨{}, {}, 0, true, none⟩, ⟨{}, {}, 0, true, none⟩)
    else (graph t mw ix true, graph t mw ix false)
  let pairs := if pq.isNull then [] else
    let k := AIRLean.HazardPairs.ctx t mw cap budget
    let st : AIRLean.HazardPairs.St := AIRLean.HazardPairs.pairsWith k x
    let aps := AIRLean.HeapAlias.aliasPairs t mw x branges cap budget
    let pairFields := [("pairs", Json.arr (st.out.reverse.map (pairS t byN)).toArray),
      ("found", toJson st.n), ("decided", toJson st.spent), ("trusted", toJson k.ok)] ++
      (if aps.isEmpty then [] else [("alias_pairs", Json.arr (aps.map aliasPairS).toArray)])
    [("pairs", Json.mkObj pairFields)]
  let ok := !asked || trackedOk t ix
  -- `verdictFast_eq` needs `KeysUnique`
  let uniq := !asked || keysUniqueB t
  let pair {β : Type} (na nb : Nat) (f : Op → Op → Except String β) : Except String β :=
    if !ok then .error "tracked groups not strictly ordered" else
    if !uniq then .error "a command buffer or encoder id is repeated" else
    match byN[na]?, byN[nb]? with
    | some a, some b => f a b
    | _, _ => .error "unknown operation"
  let order := (qs.foldl (fun (acc, rc) (na, nb, u) =>
    match pair na nb fun a b =>
      let (r, rc') := verdictFastCached t ix gt gf rc a b u
      pure (r, rc') with
    | .ok (.ok v, rc') => (Json.str (verdictS v) :: acc, rc')
    | .ok (.error e, rc') => (Json.str ("!" ++ e) :: acc, rc')
    | .error e => (Json.str ("!" ++ e) :: acc, rc)) ([], ReachCache.empty)).1.reverse
  let raced := rs.map fun
    | .error why => Except.error why
    | .ok (na, nb, u, ws) =>
      pair na nb fun a b => do
        let (v, r, k) ← raceTier t ix gt gf cx ws a b u
        pure (v, r, k, if k == Tier.suspect then ((raceWhy t cx ws a b r v gf.acyclic).map (RaceWhy.text r)).getD "" else "")
  let race := raced.map fun
    | .ok (v, r, k, _) => Json.arr #[Json.str (verdictS v),
        Json.str (relS r ++ if v == Verdict.serialized then "-serialized" else ""), Json.str (tierS k)]
    | .error e => Json.str ("!" ++ e)
  let raceW := raced.map fun | .ok (_, _, _, w) => w | .error _ => ""
  let araced := ars.map fun
    | .error why => Except.error why
    | .ok (na, nb, u1, u2, offA, offB, exact, ws) =>
      pair na nb fun a b => do
        let ov : AIRLean.HeapAlias.AliasOverlap := ⟨u1, u2, 0, exact, offA, offB, 1⟩
        let (v, r, k) ← AIRLean.HeapAlias.aliasRaceTier t ix gt gf cx ov ws a b
        let why :=
          if k != Tier.suspect then ""
          else if !exact then "aliasing heap offsets are unknown"
          else ((raceWhy t cx ws a b r v gf.acyclic).map (RaceWhy.text r)).getD ""
        pure (v, r, k, why)
  let arace := araced.map fun
    | .ok (v, r, k, _) => Json.arr #[Json.str (verdictS v),
        Json.str (relS r ++ if v == Verdict.serialized then "-serialized" else ""), Json.str (tierS k)]
    | .error e => Json.str ("!" ++ e)
  let araceW := araced.map fun | .ok (_, _, _, w) => w | .error _ => ""
  let ids := keysUniqueB t
  let gpu ← qrowsSkip j "gpu_error" (badMap bad "gpu_error") (fun why => "!" ++ why) fun r => do
    if !ids then return "!a command buffer or encoder id is repeated"
    pure (tierS (gpuErrorTier t ⟨← natAt r 0, ← optAt r 1, ← boolAt r 2⟩))
  let host ← qrowsSkip j "host" (badMap bad "host") (fun why => ("!" ++ why, "")) fun r => do
    match byN[← natAt r 1]? with
    | none => pure ("!unknown operation", "")
    | some o =>
      if !ids then return ("!a command buffer or encoder id is repeated", "")
      let tr : Trap := ⟨← natAt r 0, o, ← natAt r 2, ← optAt r 3, ← boolAt r 4, ← boolAt r 5,
        ← natAt r 6, ← boolAt r 7, ← boolAt r 8, ← natAt r 9, ← natAt r 10, ← natAt r 11,
        ← natAt r 12, ← boolAt r 13⟩
      let k := AIRLean.HazardPairs.hostTierW t cx x (← natAt r 14) tr
      pure (tierS k, if k == .suspect then ((hostWhy t cx tr).map HostWhy.text).getD "" else "")
  let aliasOut := if (j.getObjValD "alias_race").isNull then [] else
    [("alias_race", Json.arr arace.toArray), ("alias_race_why", strs araceW)]
  return [("order", Json.arr order.toArray), ("race", Json.arr race.toArray),
    ("race_why", strs raceW), ("gpu_error", strs gpu), ("host", strs (host.map (·.1))),
    ("host_why", strs (host.map (·.2)))] ++ aliasOut ++ pairs

/-- Lowest `tgMemoryWorks` across committed hardware profiles that verified `launch-tg-memory`. -/
def minProfileTgWorks : Nat :=
  AIRLean.Verdict.testedProfiles.foldl (fun acc p =>
    if p.verifiedRules.contains "launch-tg-memory" && p.tgMemoryWorks > 0 then
      min acc p.tgMemoryWorks.toNat
    else acc) tgWorks

/-- The answer to a `launch` row: `[threads tier, memory tier]`. Index 5 is the event `n` (read by
`Observe.lean`); optional index 6 overrides the hardware profile's working threadgroup memory
ceiling (clamped to `≥ minProfileTgWorks`). -/
def launchTiers (r : Json) : Except String Json := do
  let tgLim ← match r.getArrVal? 6 with
    | .ok (.num _) => do
      let n ← natAt r 6
      pure (max n minProfileTgWorks)
    | _ => pure tgWorks
  let l : Launch := ⟨← natsAt r 0, ← natAt r 1, ← boolAt r 2, ← natAt r 3, ← optAt r 4, tgLim⟩
  pure (Json.arr #[Json.str (tierS l.threadsTier), Json.str (tierS l.tgTier)])

def answer (j : Json) (bad : List (String × Nat × String) := []) : Except String Json := do
  let _ ← j.getObj?
  let launch ← qrowsSkip j "launch" (badMap bad "launch") (fun why => Json.str ("!" ++ why)) launchTiers
  let unw ← qrows j "unwritten" fun r => do
    pure (tierS (unwrittenTier ⟨← boolAt r 0, ← optBoolAt r 1, ← boolAt r 2, ← boolAt r 3,
      ← boolAt r 4, ← boolAt r 5⟩))
  let air ← qrows j "air" AIRLean.HazardAir.answer
  let cap ← qrows j "cap" fun r => do
    pure (tierS (AIRLean.HazardCaps.capTier (← (← r.getArrVal? 0).getStr?) (← tierAt r 1) (← boolAt r 2)
      (← boolAt r 3)))
  let confirm ← qrows j "confirm" fun r => do
    match ← (← r.getArrVal? 0).getStr? with
    | "race" => pure (Json.str (tierS (AIRLean.HazardCaps.raceConfirm (← tierAt r 1) (← boolAt r 2)
        (← boolAt r 3) (← natAt r 4))))
    | "launch" =>
      let (t, ok, u, c) := (← tierAt r 1, ← boolAt r 2, ← boolAt r 3, ← boolAt r 4)
      pure (Json.arr #[Json.str (tierS (AIRLean.HazardCaps.launchConfirm t ok u c)),
        ((AIRLean.HazardCaps.skipped ok u c).map Json.bool).getD .null])
    | k => throw s!"confirm: {k}"
  let tr ← match j.getObjValD "trace" with
    | Json.null => pure []
    | _ => traceAnswers j bad
  return Json.mkObj (tr ++ [("launch", Json.arr launch.toArray), ("unwritten", strs unw),
    ("air", Json.arr air.toArray), ("cap", strs cap), ("confirm", Json.arr confirm.toArray)])

/-- Element `i` of the array `k` of `a` set to `v`. -/
def setAt (a : Json) (k : String) (i : Nat) (v : Json) : Json :=
  match a.getObjValD k with
  | .arr xs => a.setObjVal! k (.arr (xs.set! i v))
  | _ => a

/-- The rows of question `k` of request `j`, each rewritten by `f` (none: refused, with why). -/
def rewrite (j : Json) (k : String) (f : Json → IO (Except String Json)) :
    IO (Json × List (String × Nat × String)) := do
  match j.getObjValD k with
  | .arr rs =>
    let mut out := #[]
    let mut bad := []
    for r in rs do
      match ← f r with
      | .ok r' => out := out.push r'
      | .error why => bad := (k, out.size, why) :: bad; out := out.push r
    return (j.setObjVal! k (.arr out), bad)
  | _ => return (j, [])

/-- Request `j` with the trace, the context and the recorded observations its `events` names read
from the recording, what the answer adds (`lost`), and the questions refused (`[(key, i, why)]`:
what the recording does not show). -/
def withEvents (j : Json) :
    IO (Json × List (String × Json) × List (String × Nat × String) × Option (String × AIRLean.Rec.TraceAcc × Nat × Nat)) := do
  match j.getObjValD "events" with
  | Json.null => pure (j, [], [], none)
  | ev =>
    let (rec, pid, epoch) ← IO.ofExcept (do
      pure (← (← ev.getArrVal? 0).getStr?, ← natAt ev 1, ← natAt ev 2) : Except String _)
    let ims ← AIRLean.Rec.readImages rec (← IO.mkRef #[])
    let some (_, im) := ims.find? (·.1 == (pid, epoch))
      | throw (IO.userError s!"{rec}: no events of process {pid} epoch {epoch}")
    let t := im.acc
    let tj := t.json
    let asked (k : String) := match j.getObjValD k with | .arr rs => !rs.isEmpty | _ => false
    let idx ← if asked "race" || asked "alias_race" || asked "host" || asked "launch" then AIRLean.Rec.lineIndex rec (ims.map (·.1)) else pure {}
    let snaps ← IO.mkRef (none : Option AIRLean.Rec.Snapshots)
    let snap : IO AIRLean.Rec.Snapshots := do
      match ← snaps.get with
      | some s => pure s
      | none => do let s ← AIRLean.Rec.Snapshots.open rec idx pid epoch; snaps.set (some s); pure s
    let before (op : AIRLean.Rec.OpRow) (bid : Json) (off : Nat) : IO (Nat × Nat) := do
      (← snap).before op bid off
    let opOf (n : Nat) := t.opRows.find? (·.n == n)
    let known (op : AIRLean.Rec.OpRow) : Bool := op.dispatch && match op.seq with
      | some q => (idx.getD (pid, epoch, q) #[]).size == 1
      | none => false
    let nat (v : Nat) : Json := toJson v
    let (j, bad1) ← rewrite j "gpu_error" fun r => do
      return (do
        let cb ← natAt r 0
        let (code, dom) ← AIRLean.Rec.cbError t cb
        pure (Json.arr #[nat cb, (code.map nat).getD .null, .bool dom]))
    let (j, bad2) ← rewrite j "host" fun r => do
      match (do
        let a ← r.getArr?
        unless a.size ≥ 16 do throw "the trap has no offset"
        pure (a, (⟨← natAt r 0, ← natAt r 1, ← natAt r 2, ← optAt r 3, ← boolAt r 4, ← natAt r 14,
          ← natAt r 15⟩ : AIRLean.Rec.TrapObs), ← natAt r 6) : Except String _) with
      | .error e => return .error e
      | .ok (a, x, hit) =>
        if let some why := AIRLean.Rec.trapMismatch t x then return .error why
        let some op := opOf x.op | return .error "unknown operation"
        let disp := known op
        -- `HazardRules.Exact` reads the byte only for an exact CPU read of a dispatch's write
        let (d, v) ← if !x.write && disp && hit == 1 then before op ((op.bid? x.uid).getD .null) x.off
          else pure (0, 0)
        return .ok (.arr ((a.set! 5 (.bool disp)).set! 11 (nat d) |>.set! 12 (nat v)))
    let (j, bad3) ← rewrite j "race" fun r => do
      match (do pure (← natAt r 0, ← natAt r 1, ← natAt r 2, ← (← r.getArrVal? 3).getArr?) :
          Except String _) with
      | .error e => return .error e
      | .ok (na, nb, u, ws) =>
        let ops := (opOf na, opOf nb)
        let bid := match ops with
          | (oa, some ob) => match ob.bid? u with
            | some b => if AIRLean.Rec.truthy b then b else ((oa.bind (·.bid? u)).getD .null)
            | none => (oa.bind (·.bid? u)).getD .null
          | (oa, none) => (oa.bind (·.bid? u)).getD .null
        let ws ← ws.mapM fun w => do
          let some a := w.getArr?.toOption | return w
          let (ai, bi) ← match a[16]?.bind (·.getNat?.toOption), ops with
            | some off, (some oa, some ob) => pure (← before oa bid off, ← before ob bid off)
            | _, _ => pure ((0, 0), (0, 0))
          return Json.arr ((a.extract 0 12).push (nat ai.1) |>.push (nat ai.2) |>.push (nat bi.1)
            |>.push (nat bi.2))
        return .ok (.arr #[nat na, nat nb, nat u, .arr ws])
    let (j, bad3b) ← rewrite j "alias_race" fun r => do
      match (do pure (← natAt r 0, ← natAt r 1, ← natAt r 2, ← natAt r 3, ← natAt r 4, ← natAt r 5,
                      ← boolAt r 6, ← (← r.getArrVal? 7).getArr?) : Except String _) with
      | .error e => return .error e
      | .ok (na, nb, u1, u2, offA, offB, exact, ws) =>
        let ops := (opOf na, opOf nb)
        let bid1 := (ops.1.bind (·.bid? u1)).getD .null
        let bid2 := (ops.2.bind (·.bid? u2)).getD .null
        let ws ← ws.mapM fun w => do
          let some a := w.getArr?.toOption | return w
          let (ai, bi) ← match a[16]?.bind (·.getNat?.toOption), ops with
            | some relOff, (some oa, some ob) =>
              pure (← before oa bid1 (offA + relOff), ← before ob bid2 (offB + relOff))
            | _, _ => pure ((0, 0), (0, 0))
          return Json.arr ((a.extract 0 12).push (nat ai.1) |>.push (nat ai.2) |>.push (nat bi.1)
            |>.push (nat bi.2))
        return .ok (.arr #[nat na, nat nb, nat u1, nat u2, nat offA, nat offB, .bool exact, .arr ws])
    let (j, bad4) ← rewrite j "launch" fun r => do
      let some a := r.getArr?.toOption | return .error "not a launch row"
      let some n := a[5]?.bind (·.getNat?.toOption) | return .error "the launch names no operation"
      let some op := opOf n | return .error "unknown operation"
      let some q := op.seq | return .error "not a dispatch"
      let rows ← (← snap).launchRows q op.pso (a[4]?.bind (·.getNat?.toOption))
      let withTail : Except String Json → Except String Json
        | .ok (.arr xs) =>
          let xs := match a[5]? with | some v => xs.push v | none => xs
          let xs := match a[6]? with | some v => xs.push v | none => xs
          .ok (.arr xs)
        | other => other
      let rows := rows.map withTail
      -- lines that share the key (an exec recorded before format 1.1) must agree on the tiers
      match rows[0]? with
      | none => return .error "no dispatch line has this launch's key"
      | some r0 =>
        if rows.all (fun r => (r >>= launchTiers).toOption == (r0 >>= launchTiers).toOption) then return r0
        return .error "the dispatch lines that share this launch's key give other tiers"
    let icb := if asked "race" || asked "alias_race" then AIRLean.Rec.icbOps t idx pid epoch else []
    let cx := Json.mkObj ((["blits", "mtl4", "efault", "opaque"].map fun k => (k, tj.getObjValD k)) ++
      [("icb", toJson icb)])
    pure ((j.setObjVal! "trace" ((j.getObjValD "trace").mergeObj tj)).setObjVal! "ctx" cx,
      [("lost", AIRLean.Rec.lostJson im.lost)], bad1 ++ bad2 ++ bad3 ++ bad3b ++ bad4, some (rec, t, pid, epoch))

def sealAnswer (req out : Json) : IO Unit := do
  let reqKernel := (req.getObjValAs? String "kernel").toOption.getD ""
  let emit (source kind tier rule : String) (kernel : String := reqKernel) : IO Unit :=
    if AIRLean.Verdict.Seal.isStrong tier then
      AIRLean.Verdict.Seal.appendRecord
        { decider := "hazardcheck", source, kind, tier, kernel, rule }
    else pure ()
  let raceRule (wsJson : Json) : String :=
    let hasRaw : Bool := match wsJson with
      | .arr ws => ws.any fun w => match byteOf w with
        | .ok b => b.backs == some .raw
        | .error _ => false
      | _ => false
    if hasRaw then "dispatch-race" else "dispatch-race-war-waw"
  let raceReqs := (req.getObjValD "race").getArr?.toOption.getD #[]
  let raceOuts := (out.getObjValD "race").getArr?.toOption.getD #[]
  for i in [0:min raceReqs.size raceOuts.size] do
    if let .ok (.str t) := raceOuts[i]!.getArrVal? 2 then
      emit "hazard" "dispatch-race" t (raceRule ((raceReqs[i]!.getArrVal? 3).toOption.getD .null))
  let araceReqs := (req.getObjValD "alias_race").getArr?.toOption.getD #[]
  let araceOuts := (out.getObjValD "alias_race").getArr?.toOption.getD #[]
  for i in [0:min araceReqs.size araceOuts.size] do
    if let .ok (.str t) := araceOuts[i]!.getArrVal? 2 then
      emit "hazard" "dispatch-race" t (raceRule ((araceReqs[i]!.getArrVal? 7).toOption.getD .null))
  for r in (out.getObjValD "launch").getArr?.toOption.getD #[] do
    if let .ok (.str t) := r.getArrVal? 0 then emit "hazard-launch" "launch-limit" t "launch-threads"
    if let .ok (.str t) := r.getArrVal? 1 then emit "hazard-launch" "launch-limit" t "launch-tg-memory"
  for r in (out.getObjValD "gpu_error").getArr?.toOption.getD #[] do
    if let .str t := r then emit "hazard-gpu-error" "gpu-error" t "gpu-error"
  for r in (out.getObjValD "host").getArr?.toOption.getD #[] do
    if let .str t := r then emit "hazard-host" "host-race" t "host-race"
  for r in (out.getObjValD "unwritten").getArr?.toOption.getD #[] do
    if let .str t := r then emit "hazard-unwritten" "unwritten-read" t "unwritten-read"
  for r in (out.getObjValD "unwritten_read").getArr?.toOption.getD #[] do
    if (r.getObjValAs? Bool "drop").toOption != some true then
      if let .ok t := r.getObjValAs? String "tier" then emit "hazard-unwritten" "unwritten-read" t "unwritten-read"
  let creqs := (req.getObjValD "confirm").getArr?.toOption.getD #[]
  let cans := (out.getObjValD "confirm").getArr?.toOption.getD #[]
  for i in [0:min creqs.size cans.size] do
    match creqs[i]!.getArrVal? 0, cans[i]! with
    | .ok (.str "race"), .str t =>
      let rule := match creqs[i]!.getArrVal? 5 with
        | .ok (.str r) => if r == "dispatch-race" || r == "dispatch-race-war-waw" then r else "dispatch-race"
        | _ => "dispatch-race"
      emit "hazard" "dispatch-race" t rule
    | .ok (.str "launch"), .arr #[.str t, _] => emit "hazard-launch" "launch-limit" t "launch-threads"
    | _, _ => pure ()

partial def loop (c : AIRLean.HazardBindRead.Cache) (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then return ← loop c h o
  let out ← try
      match Json.parse line with
      | .ok j@(.obj _) =>
        let (j, extra, bad, ev) ← withEvents j
        let (j, facts) ← AIRLean.HazardBindRead.request c j ev
        let extra := extra ++ facts ++ (← AIRLean.HazardConflict.answers j) ++
          (← AIRLean.HazardUnwritten.answers j) ++ AIRLean.HazardWalk.answers j ++
          (← AIRLean.PerfWrites.answers j) ++ (← AIRLean.HazardAirFile.answers j)
        match answer j bad with
        | .ok a =>
          let a := bad.foldl (fun a (k, i, why) =>
            let a := setAt a k i (Json.str ("!" ++ why))
            setAt a (k ++ "_why") i (Json.str "")) a
          let full := a.mergeObj (Json.mkObj extra)
          sealAnswer j full
          pure full
        | .error e => pure (Json.mkObj [("error", Json.str e)])
      | .ok _ => pure (Json.mkObj [("error", Json.str "request must be a JSON object")])
      | .error e => pure (Json.mkObj [("error", Json.str e)])
    catch e => pure (Json.mkObj [("error", Json.str (toString e))])
  o.putStrLn out.compress
  o.flush
  loop c h o

def main : IO UInt32 := do
  loop (← AIRLean.HazardBindRead.Cache.new) (← IO.getStdin) (← IO.getStdout)
  return 0

end AIRLean.Cmd.HazardCheck
