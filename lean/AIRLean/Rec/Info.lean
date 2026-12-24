import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Rec.Validate

/-!
# Pure Lean 4 Recording Info, Kernel Census, Dispatch Filter & Stream Segment Tracker

Replaces the pure-data query, info, kernel-census, dispatch-filtering, and rotated segment
state-machine logic from `airlean/record/validate.py` (`info()`), `airlean/record/reader.py`,
and `airlean/record/stream.py` (`StreamAnalyzer` / `_segment_closed`):

- `RecordingInfo`: PIDs, `(pid, epoch)` images, launch count, unique kernels, sorted kernel
  frequency table (`kernelCensus`), event counts & event kind breakdown, recording gaps,
  timestamp span (`minTimestampNs`, `maxTimestampNs`, `timeSpanNs`), and total bytes.
- `DispatchFilter` & `filterDispatches`: range filtering (`seqMin`, `seqMax`, `pid`, `epoch`,
  `dispatchKind`, `limit`) and pure total kernel pattern matching (`^`, `$`, `.*`, `*`, `?`,
  `|`, and substring matching, zero `partial def`).
- `StreamTracker` & `planStreamPoll`: rotated segment completion state machine (`openSeg` /
  `closed` / `processed` / `dropped`) with `maxPending` backpressure and guaranteed
  no-double-processing.

Headline theorems (standard 3 axioms only, zero `sorry`, zero `partial def`):
- `kernelCensus_sum_eq_launches`
- `streamTracker_no_double_process`
- `filterDispatches_subset`
-/

namespace AIRLean.Rec.Info
open Lean
open AIRLean.Rec.Validate

/-! ## Core Summary & Census Structures -/

structure DispatchSummary where
  pid : Nat := 0
  epoch : Nat := 0
  seq : Nat := 0
  kernel : String := ""
  dispatchKind : String := "threadgroups"
  grid : List Nat := [1, 1, 1]
  threadgroup : List Nat := [1, 1, 1]
  timestampNs : Option Nat := none
  byteSize : Nat := 0
  origin : String := ""
  deriving Repr, BEq, DecidableEq

def DispatchSummary.toJson (d : DispatchSummary) : Json :=
  Json.mkObj [
    ("pid", .num d.pid),
    ("epoch", .num d.epoch),
    ("seq", .num d.seq),
    ("kernel", .str d.kernel),
    ("dispatch_kind", .str d.dispatchKind),
    ("grid", .arr (d.grid.map fun (n : Nat) => (n : Json)).toArray),
    ("threads_per_threadgroup", .arr (d.threadgroup.map fun (n : Nat) => (n : Json)).toArray),
    ("timestamp_ns", match d.timestampNs with | some t => .num t | none => .null),
    ("byte_size", .num d.byteSize),
    ("origin", .str d.origin)
  ]

structure KernelCount where
  kernel : String
  count : Nat
  deriving Repr, BEq, DecidableEq

def KernelCount.toJson (kc : KernelCount) : Json :=
  Json.mkObj [("kernel", .str kc.kernel), ("count", .num kc.count)]

structure ImageCount where
  pid : Nat
  epoch : Nat
  dispatches : Nat
  deriving Repr, BEq, DecidableEq

def ImageCount.toJson (ic : ImageCount) : Json :=
  Json.mkObj [("pid", .num ic.pid), ("epoch", .num ic.epoch), ("dispatches", .num ic.dispatches)]

structure EventKindCount where
  eventKind : String
  count : Nat
  deriving Repr, BEq, DecidableEq

def EventKindCount.toJson (ek : EventKindCount) : Json :=
  Json.mkObj [("ev", .str ek.eventKind), ("count", .num ek.count)]

structure RecordingInfo where
  pids : List Nat := []
  images : List ImageCount := []
  launchCount : Nat := 0
  uniqueKernels : Nat := 0
  kernels : List KernelCount := []
  eventCount : Nat := 0
  eventKinds : List EventKindCount := []
  gapCount : Nat := 0
  gaps : List String := []
  minTimestampNs : Option Nat := none
  maxTimestampNs : Option Nat := none
  timeSpanNs : Nat := 0
  totalBytes : Nat := 0
  deriving Repr, BEq

def RecordingInfo.toJson (info : RecordingInfo) : Json :=
  Json.mkObj [
    ("pids", .arr (info.pids.map fun (p : Nat) => (p : Json)).toArray),
    ("process_count", .num info.pids.length),
    ("images", .arr (info.images.map ImageCount.toJson).toArray),
    ("image_count", .num info.images.length),
    ("launch_count", .num info.launchCount),
    ("unique_kernels", .num info.uniqueKernels),
    ("kernels", .arr (info.kernels.map KernelCount.toJson).toArray),
    ("event_count", .num info.eventCount),
    ("event_kinds", .arr (info.eventKinds.map EventKindCount.toJson).toArray),
    ("gap_count", .num info.gapCount),
    ("gaps", .arr (info.gaps.map Json.str).toArray),
    ("min_timestamp_ns", match info.minTimestampNs with | some t => .num t | none => .null),
    ("max_timestamp_ns", match info.maxTimestampNs with | some t => .num t | none => .null),
    ("time_span_ns", .num info.timeSpanNs),
    ("total_bytes", .num info.totalBytes)
  ]

/-! ## Kernel Census (with Conservation Proof) -/

def incKernelCount (k : String) : List KernelCount → List KernelCount
  | [] => [{ kernel := k, count := 1 }]
  | kc :: rest =>
    if kc.kernel == k then { kc with count := kc.count + 1 } :: rest
    else kc :: incKernelCount k rest

def censusBefore (a b : KernelCount) : Bool :=
  a.count > b.count || (a.count == b.count && decide (a.kernel ≤ b.kernel))

def insertCensusSorted (x : KernelCount) : List KernelCount → List KernelCount
  | [] => [x]
  | y :: ys =>
    if censusBefore x y then x :: y :: ys
    else y :: insertCensusSorted x ys

def sortCensus : List KernelCount → List KernelCount
  | [] => []
  | x :: xs => insertCensusSorted x (sortCensus xs)

def rawKernelCensus : List DispatchSummary → List KernelCount
  | [] => []
  | d :: rest => incKernelCount d.kernel (rawKernelCensus rest)

/-- Sorted kernel frequency table (descending by launch count, tie-breaking by kernel name). -/
def kernelCensus (ds : List DispatchSummary) : List KernelCount :=
  sortCensus (rawKernelCensus ds)

/-- Total launches represented by a kernel frequency table. -/
def sumCensusCounts : List KernelCount → Nat
  | [] => 0
  | kc :: rest => kc.count + sumCensusCounts rest

private theorem sumCensusCounts_incKernelCount (k : String) (xs : List KernelCount) :
    sumCensusCounts (incKernelCount k xs) = sumCensusCounts xs + 1 := by
  induction xs with
  | nil => simp [incKernelCount, sumCensusCounts]
  | cons kc rest ih =>
    by_cases h : (kc.kernel == k) = true
    · simp [incKernelCount, h, sumCensusCounts]
      omega
    · simp [incKernelCount, h, sumCensusCounts, ih]
      omega

private theorem sumCensusCounts_insertCensusSorted (x : KernelCount) (ys : List KernelCount) :
    sumCensusCounts (insertCensusSorted x ys) = x.count + sumCensusCounts ys := by
  induction ys with
  | nil => simp [insertCensusSorted, sumCensusCounts]
  | cons y rest ih =>
    by_cases h : censusBefore x y = true
    · simp [insertCensusSorted, h, sumCensusCounts]
    · simp [insertCensusSorted, h, sumCensusCounts, ih]
      omega

private theorem sumCensusCounts_sortCensus (xs : List KernelCount) :
    sumCensusCounts (sortCensus xs) = sumCensusCounts xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [sortCensus, sumCensusCounts_insertCensusSorted, ih, sumCensusCounts]

private theorem sumCensusCounts_rawKernelCensus (ds : List DispatchSummary) :
    sumCensusCounts (rawKernelCensus ds) = ds.length := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp [rawKernelCensus, sumCensusCounts_incKernelCount, ih]

/-- Headline theorem 1: the sum of frequencies in `kernelCensus ds` equals `ds.length`. -/
theorem kernelCensus_sum_eq_launches (ds : List DispatchSummary) :
    sumCensusCounts (kernelCensus ds) = ds.length := by
  unfold kernelCensus
  rw [sumCensusCounts_sortCensus, sumCensusCounts_rawKernelCensus]

/-! ## Pure Total Kernel Pattern Matcher & Dispatch Filter -/

private def matchStarPattern (pat s : List Char) : Bool :=
  -- Simple total wildcard matcher supporting `.*`, `*`, `?`, `.` over full string.
  let rec go (fuel : Nat) (p t : List Char) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p, t with
      | [], [] => true
      | [], _ :: _ => false
      | '.' :: '*' :: ps, [] => go fuel' ps []
      | '.' :: '*' :: ps, c :: cs => go fuel' ps (c :: cs) || go fuel' ('.' :: '*' :: ps) cs
      | '*' :: ps, [] => go fuel' ps []
      | '*' :: ps, c :: cs => go fuel' ps (c :: cs) || go fuel' ('*' :: ps) cs
      | '?' :: ps, _ :: cs => go fuel' ps cs
      | '.' :: ps, _ :: cs => go fuel' ps cs
      | c1 :: ps, c2 :: cs => c1 == c2 && go fuel' ps cs
      | _, [] => false
  go (pat.length + s.length + 2) pat s

private def hasSubstrChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | needle, c :: cs =>
    let rec isPre : List Char → List Char → Bool
      | [], _ => true
      | _ :: _, [] => false
      | a :: as, b :: bs => a == b && isPre as bs
    isPre needle (c :: cs) || hasSubstrChars needle cs

/-- Pure total kernel regex/glob/substring matcher (supports `|`, `^`, `$`, `.*`, `*`, `?`). -/
def matchKernelBranch (branch text : String) : Bool :=
  if branch.isEmpty then true
  else
    let anchoredStart := branch.startsWith "^"
    let anchoredEnd := branch.endsWith "$"
    let b1 := if anchoredStart then (branch.drop 1).toString else branch
    let b2 := if anchoredEnd && !b1.isEmpty then (b1.dropEnd 1).toString else b1
    let hasMeta := b2.toList.any (fun c => c == '*' || c == '?' || c == '.')
    if !hasMeta then
      if anchoredStart && anchoredEnd then text == b2
      else if anchoredStart then text.startsWith b2
      else if anchoredEnd then text.endsWith b2
      else hasSubstrChars b2.toList text.toList
    else
      let patChars :=
        (if anchoredStart then [] else ['*']) ++
        b2.toList ++
        (if anchoredEnd then [] else ['*'])
      matchStarPattern patChars text.toList

def matchKernelPattern (pattern text : String) : Bool :=
  if pattern.isEmpty then true
  else (pattern.splitOn "|").any (fun branch => matchKernelBranch branch text)

structure DispatchFilter where
  seqMin : Option Nat := none
  seqMax : Option Nat := none
  pid : Option Nat := none
  epoch : Option Nat := none
  kernelPattern : Option String := none
  dispatchKind : Option String := none
  limit : Option Nat := none
  deriving Repr, BEq, DecidableEq

def matchesFilter (flt : DispatchFilter) (d : DispatchSummary) : Bool :=
  let okMin := match flt.seqMin with | none => true | some lo => decide (lo ≤ d.seq)
  let okMax := match flt.seqMax with | none => true | some hi => decide (d.seq ≤ hi)
  let okPid := match flt.pid with | none => true | some p => d.pid == p
  let okEp := match flt.epoch with | none => true | some e => d.epoch == e
  let okKind := match flt.dispatchKind with | none => true | some k => d.dispatchKind == k
  let okPat := match flt.kernelPattern with
    | none => true
    | some pat => matchKernelPattern pat d.kernel
  okMin && okMax && okPid && okEp && okKind && okPat

def filterDispatches (flt : DispatchFilter) (ds : List DispatchSummary) : List DispatchSummary :=
  let matched := ds.filter (matchesFilter flt)
  match flt.limit with
  | none => matched
  | some lim => matched.take lim

/-- Headline theorem 2: every dispatch returned by `filterDispatches` belongs to the input list
and satisfies `matchesFilter`. -/
theorem filterDispatches_subset (flt : DispatchFilter) (ds : List DispatchSummary)
    (d : DispatchSummary) (h : d ∈ filterDispatches flt ds) :
    d ∈ ds ∧ matchesFilter flt d = true := by
  unfold filterDispatches at h
  cases hlim : flt.limit with
  | none =>
    simp only [hlim] at h
    exact List.mem_filter.mp h
  | some lim =>
    simp only [hlim] at h
    have hm : d ∈ ds.filter (matchesFilter flt) := List.mem_of_mem_take h
    exact List.mem_filter.mp hm

/-! ## Rotated Segment Completion State Machine (`stream.py`) -/

def sideSuffixes : List String :=
  [".meta.jsonl", ".events.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs"]

/-- True iff filename is a primary recording segment (ends with `.jsonl`, not a sidecar). -/
def isSegmentFile (name : String) : Bool :=
  name.endsWith ".jsonl" && !(sideSuffixes.any (fun suf => name.endsWith suf))

inductive SegmentState where
  | openSeg
  | closed
  | processed
  | dropped (reason : String)
  deriving Repr, BEq, DecidableEq

def SegmentState.toString : SegmentState → String
  | .openSeg => "open"
  | .closed => "closed"
  | .processed => "processed"
  | .dropped r => s!"dropped:{r}"

structure SegmentInfo where
  name : String
  hasExitOrCrashMeta : Bool := false
  hasMetaFile : Bool := false
  mtimeMs : Nat := 0
  isLatest : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Matches `airlean/record/stream.py::_segment_closed`. -/
def isSegmentClosed (seg : SegmentInfo) (nowMs settleMs : Nat) (forceAll : Bool) : Bool :=
  if forceAll then true
  else if seg.hasExitOrCrashMeta then true
  else if !seg.isLatest then true
  else if seg.hasMetaFile then false
  else decide (nowMs ≥ seg.mtimeMs + settleMs)

structure StreamTracker where
  processed : List String := []
  states : List (String × SegmentState) := []
  maxPending : Nat := 8
  analysedCount : Nat := 0
  droppedCount : Nat := 0
  deriving Repr, BEq

def StreamTracker.toJson (t : StreamTracker) : Json :=
  Json.mkObj [
    ("processed", .arr (t.processed.map Json.str).toArray),
    ("states", .arr (t.states.map fun (n, st) =>
      Json.mkObj [("segment", .str n), ("state", .str st.toString)]).toArray),
    ("max_pending", .num t.maxPending),
    ("analysed_count", .num t.analysedCount),
    ("dropped_count", .num t.droppedCount)
  ]

structure StreamPlanStep where
  toProcess : List String
  toDrop : List (String × String)
  stillOpen : List String
  skippedAlreadyProcessed : List String
  nextTracker : StreamTracker
  deriving Repr, BEq

def StreamPlanStep.toJson (s : StreamPlanStep) : Json :=
  Json.mkObj [
    ("to_process", .arr (s.toProcess.map Json.str).toArray),
    ("to_drop", .arr (s.toDrop.map fun (n, why) =>
      Json.mkObj [("segment", .str n), ("reason", .str why)]).toArray),
    ("still_open", .arr (s.stillOpen.map Json.str).toArray),
    ("skipped_already_processed", .arr (s.skippedAlreadyProcessed.map Json.str).toArray),
    ("tracker", s.nextTracker.toJson)
  ]

def dedupPreserveOrder (seen : List String) : List String → List String
  | [] => []
  | x :: xs =>
    if seen.contains x then dedupPreserveOrder seen xs
    else x :: dedupPreserveOrder (x :: seen) xs

private def upsertSegState (states : List (String × SegmentState)) (name : String)
    (st : SegmentState) : List (String × SegmentState) :=
  match states with
  | [] => [(name, st)]
  | (k, v) :: rest =>
    if k == name then (name, st) :: rest
    else (k, v) :: upsertSegState rest name st

/-- Compute the next streaming poll plan: select unseen closed segments (up to `maxPending`,
dropping oldest overflow under backpressure), leave unclosed segments `openSeg`, and mark all
scheduled/dropped segments as `processed`/`dropped` so they can never be double-processed. -/
def planStreamPoll (tracker : StreamTracker) (segs : List SegmentInfo)
    (nowMs settleMs : Nat) (forceAll : Bool := false) : StreamPlanStep :=
  let validSegs := segs.filter (fun s => isSegmentFile s.name)
  let skipped := (validSegs.filter (fun s => tracker.processed.contains s.name)).map (·.name)
  let unseen := validSegs.filter (fun s => !tracker.processed.contains s.name)
  let readyNames := dedupPreserveOrder tracker.processed
    ((unseen.filter (fun s => isSegmentClosed s nowMs settleMs forceAll)).map (·.name))
  let openNames := dedupPreserveOrder tracker.processed
    ((unseen.filter (fun s => !isSegmentClosed s nowMs settleMs forceAll)).map (·.name))
  let cap := max 1 tracker.maxPending
  let (toProcess, toDrop) :=
    if readyNames.length > cap then
      let nDrop := readyNames.length - cap
      let overflow := readyNames.take nDrop
      let kept := readyNames.drop nDrop
      let reason := s!"dropped due to backpressure (max_pending={cap})"
      (kept, overflow.map (fun n => (n, reason)))
    else
      (readyNames, [])
  let st1 := openNames.foldl (fun acc n => upsertSegState acc n .openSeg) tracker.states
  let st2 := toDrop.foldl (fun acc (n, r) => upsertSegState acc n (.dropped r)) st1
  let st3 := toProcess.foldl (fun acc n => upsertSegState acc n .processed) st2
  let nextProcessed := tracker.processed ++ toProcess ++ toDrop.map (·.1)
  let nextTracker : StreamTracker := {
    processed := nextProcessed,
    states := st3,
    maxPending := cap,
    analysedCount := tracker.analysedCount + toProcess.length,
    droppedCount := tracker.droppedCount + toDrop.length
  }
  { toProcess, toDrop, stillOpen := openNames, skippedAlreadyProcessed := skipped, nextTracker }

private theorem mem_dedupPreserveOrder_not_seen (seen xs : List String) (name : String)
    (h : name ∈ dedupPreserveOrder seen xs) : seen.contains name = false := by
  induction xs generalizing seen with
  | nil => simp [dedupPreserveOrder] at h
  | cons x rest ih =>
    unfold dedupPreserveOrder at h
    split at h
    · exact ih seen h
    · simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · rename_i hnot
        cases hc : seen.contains name with
        | false => rfl
        | true => exact False.elim (hnot hc)
      · have h2 := ih (x :: seen) hrest
        simp only [List.contains_cons, Bool.or_eq_false_iff] at h2
        exact h2.2

private theorem planStreamPoll_not_in_prev_processed
    (tracker : StreamTracker) (segs : List SegmentInfo)
    (nowMs settleMs : Nat) (forceAll : Bool) (name : String)
    (h : name ∈ (planStreamPoll tracker segs nowMs settleMs forceAll).toProcess) :
    tracker.processed.contains name = false := by
  unfold planStreamPoll at h
  dsimp only at h
  split at h
  · have hmem : name ∈ dedupPreserveOrder tracker.processed
        (((segs.filter (fun s => isSegmentFile s.name)).filter
          (fun s => !tracker.processed.contains s.name)).filter
          (fun s => isSegmentClosed s nowMs settleMs forceAll) |>.map (·.name)) :=
      List.mem_of_mem_drop h
    exact mem_dedupPreserveOrder_not_seen tracker.processed _ name hmem
  · exact mem_dedupPreserveOrder_not_seen tracker.processed _ name h

private theorem planStreamPoll_toProcess_in_next_processed
    (tracker : StreamTracker) (segs : List SegmentInfo)
    (nowMs settleMs : Nat) (forceAll : Bool) (name : String)
    (h : name ∈ (planStreamPoll tracker segs nowMs settleMs forceAll).toProcess) :
    (planStreamPoll tracker segs nowMs settleMs forceAll).nextTracker.processed.contains name = true := by
  unfold planStreamPoll at h ⊢
  dsimp only at h ⊢
  simp only [List.contains_iff_mem, List.mem_append]
  left; right
  exact h

/-- Headline theorem 3: once a segment is scheduled for processing by `planStreamPoll`,
it is recorded in `nextTracker.processed` and can never be double-processed on a subsequent poll. -/
theorem streamTracker_no_double_process
    (tracker : StreamTracker) (segs1 segs2 : List SegmentInfo)
    (now1 settle1 now2 settle2 : Nat) (force1 force2 : Bool)
    (name : String)
    (h1 : name ∈ (planStreamPoll tracker segs1 now1 settle1 force1).toProcess) :
    name ∉ (planStreamPoll
      (planStreamPoll tracker segs1 now1 settle1 force1).nextTracker
      segs2 now2 settle2 force2).toProcess := by
  intro h2
  have hseen :
      (planStreamPoll tracker segs1 now1 settle1 force1).nextTracker.processed.contains name = true :=
    planStreamPoll_toProcess_in_next_processed tracker segs1 now1 settle1 force1 name h1
  have hnotseen :
      (planStreamPoll tracker segs1 now1 settle1 force1).nextTracker.processed.contains name = false :=
    planStreamPoll_not_in_prev_processed
      (planStreamPoll tracker segs1 now1 settle1 force1).nextTracker segs2 now2 settle2 force2 name h2
  rw [hseen] at hnotseen
  cases hnotseen

/-! ## Recording Info Computation & JSONL Parsing -/

private def insertNatSortedUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertNatSortedUnique x ys

private def incImageCount (pid epoch : Nat) : List ImageCount → List ImageCount
  | [] => [{ pid, epoch, dispatches := 1 }]
  | ic :: rest =>
    if ic.pid == pid && ic.epoch == epoch then { ic with dispatches := ic.dispatches + 1 } :: rest
    else ic :: incImageCount pid epoch rest

private def incEventKind (ev : String) : List EventKindCount → List EventKindCount
  | [] => [{ eventKind := ev, count := 1 }]
  | ek :: rest =>
    if ek.eventKind == ev then { ek with count := ek.count + 1 } :: rest
    else ek :: incEventKind ev rest

private def insertEventKindSorted (x : EventKindCount) : List EventKindCount → List EventKindCount
  | [] => [x]
  | y :: ys =>
    if x.count > y.count || (x.count == y.count && decide (x.eventKind ≤ y.eventKind)) then
      x :: y :: ys
    else
      y :: insertEventKindSorted x ys

private def sortEventKinds : List EventKindCount → List EventKindCount
  | [] => []
  | x :: xs => insertEventKindSorted x (sortEventKinds xs)

/-- Compute complete `RecordingInfo` from parsed dispatches, event kinds, gaps, and byte count. -/
def computeInfo (ds : List DispatchSummary) (events : List String)
    (gaps : List String) (totalBytes : Nat) : RecordingInfo :=
  let pids := ds.foldl (fun acc d => insertNatSortedUnique d.pid acc) []
  let images := ds.foldl (fun acc d => incImageCount d.pid d.epoch acc) []
  let kernels := kernelCensus ds
  let eventKinds := sortEventKinds (events.foldl (fun acc ev => incEventKind ev acc) [])
  let (minTs, maxTs) := ds.foldl (init := (none, none)) fun (lo, hi) d =>
    match d.timestampNs with
    | none => (lo, hi)
    | some t =>
      let lo' := match lo with | none => some t | some a => some (min a t)
      let hi' := match hi with | none => some t | some b => some (max b t)
      (lo', hi')
  let span := match minTs, maxTs with
    | some lo, some hi => hi - lo
    | _, _ => 0
  { pids,
    images,
    launchCount := ds.length,
    uniqueKernels := kernels.length,
    kernels,
    eventCount := events.length,
    eventKinds,
    gapCount := gaps.length,
    gaps,
    minTimestampNs := minTs,
    maxTimestampNs := maxTs,
    timeSpanNs := span,
    totalBytes }

private def getObj? (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

private def asNat? : Json → Option Nat
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

private def asStr? : Json → Option String
  | .str s => some s
  | _ => none

private def asNatList (j : Json) : List Nat :=
  match j with
  | .arr a => a.toList.filterMap asNat?
  | _ => []

/-- Parse dispatch summaries from a JSONL recording string. -/
def parseDispatchesJsonl (text : String) : List DispatchSummary :=
  let lines := splitNonEmptyLines text
  lines.filterMap fun (_, raw) =>
    match AIRLean.Verdict.JsonLax.parse raw with
    | .ok (.obj _) =>
      match AIRLean.Verdict.JsonLax.parse raw with
      | .ok j =>
        let origin := (getObj? j "origin" >>= asStr?).getD ""
        let pid := match getObj? j "pid" >>= asNat? with
          | some p => p
          | none => pidFromOrigin origin
        let epoch := (getObj? j "epoch" >>= asNat?).getD 0
        let seq := (getObj? j "seq" >>= asNat?).getD 0
        let kernel := (getObj? j "kernel" >>= asStr?).getD ""
        let dispatchKind := (getObj? j "dispatch_kind" >>= asStr?).getD "threadgroups"
        let grid := match getObj? j "grid" with | some g => asNatList g | none => [1, 1, 1]
        let tg := match getObj? j "threads_per_threadgroup" with
          | some t => asNatList t
          | none =>
            match getObj? j "threadgroup" with
            | some t => asNatList t
            | none => [1, 1, 1]
        let ts? := match getObj? j "timestamp_ns" >>= asNat? with
          | some t => some t
          | none => getObj? j "ts_ns" >>= asNat?
        some {
          pid, epoch, seq, kernel, dispatchKind, grid, threadgroup := tg,
          timestampNs := ts?, byteSize := raw.utf8ByteSize, origin
        }
      | .error _ => none
    | _ => none

/-- Parse event kinds from an `.events.jsonl` string. -/
def parseEventsJsonl (text : String) : List String :=
  (splitNonEmptyLines text).filterMap fun (_, raw) =>
    match AIRLean.Verdict.JsonLax.parse raw with
    | .ok j => getObj? j "ev" >>= asStr?
    | .error _ => none

/-- Compute `RecordingInfo` directly from raw JSONL texts (dispatches + optional meta & events). -/
def computeInfoFromJsonl (dispatchesText : String)
    (metaText? : Option String := none)
    (eventsText? : Option String := none) : RecordingInfo :=
  let ds := parseDispatchesJsonl dispatchesText
  let valRep := validateJsonl dispatchesText .dispatch
  let events := match eventsText? with
    | some et => parseEventsJsonl et
    | none => []
  let metaGaps := match metaText? with
    | some mt => (validateJsonl mt .metaRec).gaps.map (·.message)
    | none => []
  let evGaps := match eventsText? with
    | some et => (validateJsonl et .event).gaps.map (·.message)
    | none => []
  let gaps := valRep.gaps.map (·.message) ++ metaGaps ++ evGaps
  let totalBytes :=
    dispatchesText.utf8ByteSize +
    (metaText?.map String.utf8ByteSize |>.getD 0) +
    (eventsText?.map String.utf8ByteSize |>.getD 0)
  computeInfo ds events gaps totalBytes

end AIRLean.Rec.Info
