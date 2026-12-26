import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax
import AIRLean.Rec.ValidateDefs
import AIRLean.Rec.Redact

/-!
# Pure Lean 4 Recording Info, Kernel Census, Dispatch Filter & Stream Segment Tracker

Headline theorems (standard 3 axioms only, zero `sorry`, zero `partial def`):
- `kernelCensus_sum_eq_launches`
- `streamTracker_no_double_process`
- `filterDispatches_subset`
-/

namespace AIRLean.Rec.Info
open Lean AIRLean.JsonUtil AIRLean.Rec.Validate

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
    ("pid", .num d.pid), ("epoch", .num d.epoch), ("seq", .num d.seq), ("kernel", .str d.kernel),
    ("dispatch_kind", .str d.dispatchKind), ("grid", jNatArr d.grid),
    ("threads_per_threadgroup", jNatArr d.threadgroup), ("timestamp_ns", jOptNat d.timestampNs),
    ("byte_size", .num d.byteSize), ("origin", .str d.origin)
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
    ("pids", jNatArr info.pids), ("process_count", .num info.pids.length),
    ("images", .arr (info.images.map ImageCount.toJson).toArray), ("image_count", .num info.images.length),
    ("launch_count", .num info.launchCount), ("unique_kernels", .num info.uniqueKernels),
    ("kernels", .arr (info.kernels.map KernelCount.toJson).toArray),
    ("event_count", .num info.eventCount), ("event_kinds", .arr (info.eventKinds.map EventKindCount.toJson).toArray),
    ("gap_count", .num info.gapCount), ("gaps", jStrArr info.gaps),
    ("min_timestamp_ns", jOptNat info.minTimestampNs), ("max_timestamp_ns", jOptNat info.maxTimestampNs),
    ("time_span_ns", .num info.timeSpanNs), ("total_bytes", .num info.totalBytes)
  ]

/-! ## Kernel Census (with Conservation Proof) -/

private def incCount {α} (hit : α → Bool) (init : α) (bump : α → α) : List α → List α
  | [] => [init]
  | x :: rest => if hit x then bump x :: rest else x :: incCount hit init bump rest

private def insertSortedBy {α} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSortedBy le x ys

private def sortBy {α} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSortedBy le x (sortBy le xs)

def incKernelCount (k : String) : List KernelCount → List KernelCount :=
  incCount (·.kernel == k) { kernel := k, count := 1 } fun kc => { kc with count := kc.count + 1 }

def censusBefore (a b : KernelCount) : Bool :=
  a.count > b.count || (a.count == b.count && decide (a.kernel ≤ b.kernel))

def insertCensusSorted (x : KernelCount) : List KernelCount → List KernelCount :=
  insertSortedBy censusBefore x

def sortCensus : List KernelCount → List KernelCount := sortBy censusBefore

def rawKernelCensus : List DispatchSummary → List KernelCount
  | [] => []
  | d :: rest => incKernelCount d.kernel (rawKernelCensus rest)

/-- Sorted kernel frequency table (descending by launch count, tie-breaking by kernel name). -/
def kernelCensus (ds : List DispatchSummary) : List KernelCount := sortCensus (rawKernelCensus ds)

/-- Total launches represented by a kernel frequency table. -/
def sumCensusCounts : List KernelCount → Nat
  | [] => 0
  | kc :: rest => kc.count + sumCensusCounts rest

private theorem sumCensusCounts_incKernelCount (k : String) (xs : List KernelCount) :
    sumCensusCounts (incKernelCount k xs) = sumCensusCounts xs + 1 := by
  induction xs with
  | nil => rfl
  | cons kc rest ih =>
    simp only [incKernelCount, incCount] at ih ⊢
    by_cases h : (kc.kernel == k) = true <;> simp [sumCensusCounts, h, ih] <;> omega

private theorem sumCensusCounts_insertCensusSorted (x : KernelCount) (ys : List KernelCount) :
    sumCensusCounts (insertCensusSorted x ys) = x.count + sumCensusCounts ys := by
  induction ys with
  | nil => simp [insertCensusSorted, insertSortedBy, sumCensusCounts]
  | cons y rest ih =>
    simp only [insertCensusSorted, insertSortedBy] at ih ⊢
    by_cases h : censusBefore x y = true <;> simp [sumCensusCounts, h, ih] <;> omega

private theorem sumCensusCounts_sortCensus (xs : List KernelCount) :
    sumCensusCounts (sortCensus xs) = sumCensusCounts xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change sumCensusCounts (insertCensusSorted x (sortCensus rest)) = x.count + sumCensusCounts rest
    rw [sumCensusCounts_insertCensusSorted, ih]

private theorem sumCensusCounts_rawKernelCensus (ds : List DispatchSummary) :
    sumCensusCounts (rawKernelCensus ds) = ds.length := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => simp [rawKernelCensus, sumCensusCounts_incKernelCount, ih]

/-- Headline theorem 1: the sum of frequencies in `kernelCensus ds` equals `ds.length`. -/
theorem kernelCensus_sum_eq_launches (ds : List DispatchSummary) :
    sumCensusCounts (kernelCensus ds) = ds.length := by
  unfold kernelCensus; rw [sumCensusCounts_sortCensus, sumCensusCounts_rawKernelCensus]

/-! ## Pure Total Kernel Pattern Matcher & Dispatch Filter -/

private def matchStarPattern (pat s : List Char) : Bool :=
  let rec go (fuel : Nat) (p t : List Char) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match p, t with
      | [], [] => true
      | [], _ :: _ => false
      | '.' :: '*' :: ps, [] | '*' :: ps, [] => go fuel' ps []
      | '.' :: '*' :: ps, c :: cs => go fuel' ps (c :: cs) || go fuel' ('.' :: '*' :: ps) cs
      | '*' :: ps, c :: cs => go fuel' ps (c :: cs) || go fuel' ('*' :: ps) cs
      | '?' :: ps, _ :: cs | '.' :: ps, _ :: cs => go fuel' ps cs
      | c1 :: ps, c2 :: cs => c1 == c2 && go fuel' ps cs
      | _, [] => false
  go (pat.length + s.length + 2) pat s

/-- Pure total kernel regex/glob/substring matcher (supports `|`, `^`, `$`, `.*`, `*`, `?`). -/
def matchKernelBranch (branch text : String) : Bool :=
  if branch.isEmpty then true
  else
    let anchoredStart := branch.startsWith "^"
    let anchoredEnd := branch.endsWith "$"
    let b1 := if anchoredStart then (branch.drop 1).toString else branch
    let b2 := if anchoredEnd && !b1.isEmpty then (b1.dropEnd 1).toString else b1
    if !b2.toList.any (fun c => c == '*' || c == '?' || c == '.') then
      if anchoredStart && anchoredEnd then text == b2
      else if anchoredStart then text.startsWith b2
      else if anchoredEnd then text.endsWith b2
      else AIRLean.Rec.Redact.containsSubstrChars b2.toList text.toList
    else
      matchStarPattern ((if anchoredStart then [] else ['*']) ++ b2.toList ++ (if anchoredEnd then [] else ['*'])) text.toList

def matchKernelPattern (pattern text : String) : Bool :=
  pattern.isEmpty || (pattern.splitOn "|").any (matchKernelBranch · text)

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
  flt.seqMin.all (fun m => decide (m ≤ d.seq)) &&
  flt.seqMax.all (fun m => decide (d.seq ≤ m)) &&
  flt.pid.all (d.pid == ·) &&
  flt.epoch.all (d.epoch == ·) &&
  flt.dispatchKind.all (d.dispatchKind == ·) &&
  flt.kernelPattern.all (matchKernelPattern · d.kernel)

def filterDispatches (flt : DispatchFilter) (ds : List DispatchSummary) : List DispatchSummary :=
  let matched := ds.filter (matchesFilter flt)
  flt.limit.elim matched matched.take

/-- Headline theorem 2: every dispatch returned by `filterDispatches` belongs to the input list
and satisfies `matchesFilter`. -/
theorem filterDispatches_subset (flt : DispatchFilter) (ds : List DispatchSummary)
    (d : DispatchSummary) (h : d ∈ filterDispatches flt ds) :
    d ∈ ds ∧ matchesFilter flt d = true := by
  unfold filterDispatches at h
  cases hlim : flt.limit <;> simp only [hlim, Option.elim] at h
  · exact List.mem_filter.mp h
  · exact List.mem_filter.mp (List.mem_of_mem_take h)

/-! ## Rotated Segment Completion State Machine -/

def sideSuffixes : List String :=
  [".meta.jsonl", ".events.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs"]

/-- True iff filename is a primary recording segment (ends with `.jsonl`, not a sidecar). -/
def isSegmentFile (name : String) : Bool :=
  name.endsWith ".jsonl" && !(sideSuffixes.any fun s => name.endsWith s)

inductive SegmentState where
  | openSeg | closed | processed | dropped (reason : String)
  deriving Repr, BEq, DecidableEq

def SegmentState.toString : SegmentState → String
  | .openSeg => "open" | .closed => "closed" | .processed => "processed" | .dropped r => s!"dropped:{r}"

structure SegmentInfo where
  name : String
  hasExitOrCrashMeta : Bool := false
  hasMetaFile : Bool := false
  mtimeMs : Nat := 0
  isLatest : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Determine whether a rotated recording segment is closed and ready for analysis. -/
def isSegmentClosed (seg : SegmentInfo) (nowMs settleMs : Nat) (forceAll : Bool) : Bool :=
  forceAll || seg.hasExitOrCrashMeta || !seg.isLatest || (!seg.hasMetaFile && decide (nowMs ≥ seg.mtimeMs + settleMs))

structure StreamTracker where
  processed : List String := []
  states : List (String × SegmentState) := []
  maxPending : Nat := 8
  analysedCount : Nat := 0
  droppedCount : Nat := 0
  deriving Repr, BEq

def StreamTracker.toJson (t : StreamTracker) : Json :=
  Json.mkObj [
    ("processed", jStrArr t.processed),
    ("states", .arr (t.states.map fun (n, st) => Json.mkObj [("segment", .str n), ("state", .str st.toString)]).toArray),
    ("max_pending", .num t.maxPending), ("analysed_count", .num t.analysedCount), ("dropped_count", .num t.droppedCount)
  ]

structure StreamPlanStep where
  toProcess : List String
  toDrop : List (String × String)
  stillOpen : List String
  skippedAlreadyProcessed : List String
  nextTracker : StreamTracker
  deriving Repr, BEq

def dedupPreserveOrder (seen : List String) : List String → List String
  | [] => []
  | x :: xs => if seen.contains x then dedupPreserveOrder seen xs else x :: dedupPreserveOrder (x :: seen) xs

private def upsertSegState (states : List (String × SegmentState)) (name : String)
    (st : SegmentState) : List (String × SegmentState) :=
  match states with
  | [] => [(name, st)]
  | (k, v) :: rest => if k == name then (name, st) :: rest else (k, v) :: upsertSegState rest name st

/-- Compute the next streaming poll plan with `maxPending` backpressure and no-double-processing. -/
def planStreamPoll (tracker : StreamTracker) (segs : List SegmentInfo)
    (nowMs settleMs : Nat) (forceAll : Bool := false) : StreamPlanStep :=
  let (seenSegs, unseen) := (segs.filter fun s => isSegmentFile s.name).partition (fun s => tracker.processed.contains s.name)
  let (readySegs, openSegs) := unseen.partition (isSegmentClosed · nowMs settleMs forceAll)
  let readyNames := dedupPreserveOrder tracker.processed (readySegs.map (·.name))
  let openNames := dedupPreserveOrder tracker.processed (openSegs.map (·.name))
  let cap := max 1 tracker.maxPending
  let (toProcess, toDrop) :=
    if readyNames.length > cap then
      let nDrop := readyNames.length - cap
      (readyNames.drop nDrop, (readyNames.take nDrop).map (·, s!"dropped due to backpressure (max_pending={cap})"))
    else (readyNames, [])
  let st := openNames.foldl (fun acc n => upsertSegState acc n .openSeg) tracker.states
    |> fun s => toDrop.foldl (fun acc (n, r) => upsertSegState acc n (.dropped r)) s
    |> fun s => toProcess.foldl (fun acc n => upsertSegState acc n .processed) s
  let nextTracker : StreamTracker := {
    processed := tracker.processed ++ toProcess ++ toDrop.map (·.1), states := st,
    maxPending := cap, analysedCount := tracker.analysedCount + toProcess.length,
    droppedCount := tracker.droppedCount + toDrop.length
  }
  { toProcess, toDrop, stillOpen := openNames, skippedAlreadyProcessed := seenSegs.map (·.name), nextTracker }

private theorem mem_dedupPreserveOrder_not_seen (seen xs : List String) (name : String)
    (h : name ∈ dedupPreserveOrder seen xs) : seen.contains name = false := by
  induction xs generalizing seen with
  | nil => simp [dedupPreserveOrder] at h
  | cons x _ ih =>
    unfold dedupPreserveOrder at h; split at h
    · exact ih seen h
    · rcases List.mem_cons.mp h with rfl | hrest
      · cases hc : seen.contains name <;> simp_all
      · have h' := ih (x :: seen) hrest
        simp only [List.contains_cons, Bool.or_eq_false_iff] at h'
        exact h'.2

private theorem planStreamPoll_not_in_prev_processed (tracker : StreamTracker) (segs : List SegmentInfo)
    (nowMs settleMs : Nat) (forceAll : Bool) (name : String)
    (h : name ∈ (planStreamPoll tracker segs nowMs settleMs forceAll).toProcess) :
    tracker.processed.contains name = false := by
  unfold planStreamPoll at h; dsimp only at h
  split at h
  · exact mem_dedupPreserveOrder_not_seen tracker.processed _ name (List.mem_of_mem_drop h)
  · exact mem_dedupPreserveOrder_not_seen tracker.processed _ name h

private theorem planStreamPoll_toProcess_in_next_processed (tracker : StreamTracker) (segs : List SegmentInfo)
    (nowMs settleMs : Nat) (forceAll : Bool) (name : String)
    (h : name ∈ (planStreamPoll tracker segs nowMs settleMs forceAll).toProcess) :
    (planStreamPoll tracker segs nowMs settleMs forceAll).nextTracker.processed.contains name = true := by
  unfold planStreamPoll at h ⊢; dsimp only at h ⊢
  simp only [List.contains_iff_mem, List.mem_append]; exact .inl (.inr h)

/-- Headline theorem 3: once a segment is scheduled for processing by `planStreamPoll`,
it is recorded in `nextTracker.processed` and can never be double-processed on a subsequent poll. -/
theorem streamTracker_no_double_process (tracker : StreamTracker) (segs1 segs2 : List SegmentInfo)
    (now1 settle1 now2 settle2 : Nat) (force1 force2 : Bool) (name : String)
    (h1 : name ∈ (planStreamPoll tracker segs1 now1 settle1 force1).toProcess) :
    name ∉ (planStreamPoll (planStreamPoll tracker segs1 now1 settle1 force1).nextTracker
      segs2 now2 settle2 force2).toProcess := fun h2 => by
  have hseen := planStreamPoll_toProcess_in_next_processed tracker segs1 now1 settle1 force1 name h1
  have hnot := planStreamPoll_not_in_prev_processed _ segs2 now2 settle2 force2 name h2
  rw [hseen] at hnot; cases hnot

/-! ## Recording Info Computation & JSONL Parsing -/

private def insertNatSortedUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertNatSortedUnique x ys

/-- Compute complete `RecordingInfo` from parsed dispatches, event kinds, gaps, and byte count. -/
def computeInfo (ds : List DispatchSummary) (events : List String)
    (gaps : List String) (totalBytes : Nat) : RecordingInfo :=
  let pids := ds.foldl (fun acc d => insertNatSortedUnique d.pid acc) []
  let images := ds.foldl (fun acc d =>
    incCount (fun ic => ic.pid == d.pid && ic.epoch == d.epoch)
      { pid := d.pid, epoch := d.epoch, dispatches := 1 } (fun ic => { ic with dispatches := ic.dispatches + 1 }) acc) []
  let kernels := kernelCensus ds
  let eventKinds := sortBy (fun a b => a.count > b.count || (a.count == b.count && decide (a.eventKind ≤ b.eventKind))) <|
    events.foldl (fun acc ev => incCount (·.eventKind == ev) { eventKind := ev, count := 1 } (fun e => { e with count := e.count + 1 }) acc) []
  let (minTs, maxTs) := ds.foldl (init := (none, none)) fun (lo, hi) d =>
    d.timestampNs.elim (lo, hi) fun t => (some (lo.elim t (min · t)), some (hi.elim t (max · t)))
  { pids, images, launchCount := ds.length, uniqueKernels := kernels.length, kernels,
    eventCount := events.length, eventKinds, gapCount := gaps.length, gaps,
    minTimestampNs := minTs, maxTimestampNs := maxTs,
    timeSpanNs := match minTs, maxTs with | some lo, some hi => hi - lo | _, _ => 0, totalBytes }

/-- Parse dispatch summaries from a JSONL recording string. -/
def parseDispatchesJsonl (text : String) : List DispatchSummary :=
  (splitNonEmptyLines text).filterMap fun (_, raw) =>
    match AIRLean.Verdict.JsonLax.parse raw with
    | .ok j@(.obj _) =>
      let origin := jStr j "origin"
      some {
        pid := (jNat? j "pid").getD (pidFromOrigin origin), epoch := jNat j "epoch",
        seq := jNat j "seq", kernel := jStr j "kernel",
        dispatchKind := jStr j "dispatch_kind" "threadgroups",
        grid := (jGet? j "grid").elim [1, 1, 1] asNatList,
        threadgroup := (jGet? j "threads_per_threadgroup" <|> jGet? j "threadgroup").elim [1, 1, 1] asNatList,
        timestampNs := jNat? j "timestamp_ns" <|> jNat? j "ts_ns",
        byteSize := raw.utf8ByteSize, origin }
    | _ => none

/-- Parse event kinds from an `.events.jsonl` string. -/
def parseEventsJsonl (text : String) : List String :=
  (splitNonEmptyLines text).filterMap fun (_, raw) =>
    (AIRLean.Verdict.JsonLax.parse raw).toOption.bind (jStr? · "ev")

/-- Compute `RecordingInfo` directly from raw JSONL texts (dispatches + optional meta & events). -/
def computeInfoFromJsonl (dispatchesText : String)
    (metaText? : Option String := none) (eventsText? : Option String := none) : RecordingInfo :=
  let gapsOf (k : RecordKind) (s? : Option String) := s?.elim [] fun t => (validateJsonl t k).gaps.map (·.message)
  let gaps := (validateJsonl dispatchesText .dispatch).gaps.map (·.message) ++
    gapsOf .metaRec metaText? ++ gapsOf .event eventsText?
  let totalBytes := dispatchesText.utf8ByteSize +
    metaText?.elim 0 String.utf8ByteSize + eventsText?.elim 0 String.utf8ByteSize
  computeInfo (parseDispatchesJsonl dispatchesText) (eventsText?.elim [] parseEventsJsonl) gaps totalBytes

end AIRLean.Rec.Info
