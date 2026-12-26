import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax
import AIRLean.Rec.Info

/-!
# Pure Lean 4 Recording-v2 Reader & Dispatch Filter (`AIRLean.Native.RecReader`)

100% pure, total Lean 4 recording-v2 JSONL parser, schema-compatible `DispatchRec`
serializer/deserializer, and deterministic dispatch filter (glob/pattern kernel
allow/deny, mark window, per-kernel cap, deterministic shard partition).

TCB / proof invariants:
- Zero `sorry`, zero `partial def`, zero `unsafe`/`extern`/`implemented_by`/`native_decide`.
- Standard 3 axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AIRLean.Native.RecReader
open Lean
open AIRLean.JsonUtil

/-! ## Core Recording-v2 Structures -/

/-- A buffer or resource binding on a recorded dispatch (`airlean.dispatch.BufferBinding`). -/
structure BufferBinding where
  index : Int := 0
  length : Nat := 0
  offset : Nat := 0
  bufferId : String := ""
  allocLength : Option Nat := none
  dataB64 : Option String := none
  dataValid : Bool := false
  logicalLength : Option Nat := none
  gpuAddress : Option Nat := none
  dataBeforeB64 : Option String := none
  extent : Option (Nat × Nat) := none
  extentSrc : Option String := none
  blobId : Option String := none
  blobStart : Nat := 0
  blobLen : Nat := 0
  snap : Option String := none
  extra : List (String × String) := []
  deriving Repr, BEq, DecidableEq

/-- An inline `setBytes` argument (`airlean.dispatch.BytesBinding`). -/
structure BytesArg where
  index : Nat := 0
  dataB64 : String := ""
  attributeStride : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- A recorded compute dispatch (`airlean.dispatch.Dispatch`). -/
structure DispatchRec where
  kernel : String := ""
  libraryKind : String := "unknown"
  libraryPath : Option String := none
  source : Option String := none
  sourceBlob : Option String := none
  compileOptionsJson : String := "{}"
  functionConstantsJson : String := "{}"
  dispatchKind : String := "threadgroups"
  grid : Nat × Nat × Nat := (1, 1, 1)
  threadsPerThreadgroup : Nat × Nat × Nat := (1, 1, 1)
  threadgroupMemory : List (String × Nat) := []
  buffers : List BufferBinding := []
  bytesArgs : List BytesArg := []
  origin : String := ""
  seq : Nat := 0
  commandBuffer : Nat := 0
  pid : Nat := 0
  epoch : Nat := 0
  resources : List BufferBinding := []
  pointerFixupsJson : List String := []
  nilBuffers : List Nat := []
  fmt : Option Nat := none
  extra : List (String × String) := []
  deriving Repr, BEq, DecidableEq

/-- A recorded `mtlrec_mark(label)` entry from `.meta.jsonl`. -/
structure MarkRec where
  label : String := ""
  seq : Nat := 0
  pid : Nat := 0
  epoch : Nat := 0
  tsNs : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- A metadata entry from `.meta.jsonl` (`start`, `exit`, `exec`, `library`, `invalid`, `note`, ...). -/
structure MetaRec where
  phase : String := ""
  pid : Nat := 0
  epoch : Nat := 0
  format : Option String := none
  formatVersion : Option String := none
  requires : List String := []
  dispatches : Option Nat := none
  libraryPath : Option String := none
  sha256 : Option String := none
  noteWhat : Option String := none
  rawJson : String := "{}"
  deriving Repr, BEq, DecidableEq

/-- Options controlling `filterDispatches`. -/
structure FilterOpts where
  kernels : List String := []
  skipKernels : List String := []
  afterMark : Option String := none
  beforeMark : Option String := none
  maxPerKernel : Option Nat := none
  shardIdx : Option Nat := none
  shardTotal : Option Nat := none
  deriving Repr, BEq, DecidableEq

/-- Tagged result of parsing a single recording JSONL line. -/
inductive RecordEntry where
  | blank
  | dispatch (d : DispatchRec)
  | metaRec (m : MetaRec)
  | mark (mk : MarkRec)
  | blob (id : String) (start : Nat) (len : Nat) (rawJson : String)
  | event (ev : String) (pid : Nat) (epoch : Nat) (n : Nat) (rawJson : String)
  deriving Repr, BEq, DecidableEq

/-! ## JSON Helpers -/

private def reqOf {α : Type} (o : Option α) (msg : String) : Except String α :=
  o.elim (.error msg) .ok

private def parseDim3 (j : Json) (k : String) : Except String (Nat × Nat × Nat) :=
  match jGet? j k with
  | none => .ok (1, 1, 1)
  | some (.arr arr) =>
    let xs := arr.toList
    if xs.length > 3 then .error s!"{k}: expected at most 3 dimensions"
    else match xs.mapM asNat? with
      | some [] => .ok (1, 1, 1)
      | some [x] => .ok (x, 1, 1)
      | some [x, y] => .ok (x, y, 1)
      | some [x, y, z] => .ok (x, y, z)
      | _ => .error (if xs.length == 1 then s!"{k}: expected non-negative integer" else s!"{k}: expected non-negative integers")
  | some _ => .error s!"{k}: expected JSON array"

private def pidOfOrigin (origin : String) : Nat :=
  match (origin.splitOn " ").find? (·.startsWith "rec:pid=") with
  | some w => ((w.drop 8).toString.toNat?).getD 0
  | none => 0

private def bindingKnownKeys : List String :=
  [ "index", "length", "offset", "buffer_id", "alloc_length", "data", "data_valid",
    "logical_length", "gpu_address", "data_before", "extent", "extent_src", "blob", "snap" ]

private def dispatchKnownKeys : List String :=
  [ "kernel", "library_kind", "library_path", "source", "source_blob", "compile_options",
    "function_constants", "dispatch_kind", "grid", "threads_per_threadgroup",
    "threadgroup_memory", "buffers", "bytes_args", "origin", "seq", "command_buffer",
    "pid", "epoch", "resources", "pointer_fixups", "nil_buffers", "fmt" ]

private def extractExtra (j : Json) (known : List String) : List (String × String) :=
  (jObjEntries j).filterMap fun (k, v) => if known.contains k then none else some (k, v.compress)

private def parseJsonOr (fallback : Json) (s : String) : Json :=
  (AIRLean.Verdict.JsonLax.parse s).toOption.getD fallback

/-! ## BufferBinding & BytesArg JSON Codecs -/

def BufferBinding.fromJson : Json → Except String BufferBinding
  | j@(.obj _) => do
    let idx ← reqOf (jInt? j "index") "buffer binding missing integer 'index'"
    let len ← reqOf (jNat? j "length") "buffer binding missing non-negative integer 'length'"
    let extent? : Option (Nat × Nat) := match jGet? j "extent" with
      | some (.arr #[a, b]) => match asNat? a, asNat? b with | some lo, some hi => some (lo, hi) | _, _ => none
      | _ => none
    let (blobId?, blobStart, blobLen) : Option String × Nat × Nat := match jGet? j "blob" with
      | some bObj@(.obj _) => (jStr? bObj "id", jNat bObj "start", jNat bObj "len")
      | some (.str s) => (some s, 0, len)
      | _ => (none, 0, 0)
    .ok {
      index := idx, length := len, offset := jNat j "offset", bufferId := jStr j "buffer_id",
      allocLength := jNat? j "alloc_length", dataB64 := jStr? j "data",
      dataValid := jBool j "data_valid", logicalLength := jNat? j "logical_length",
      gpuAddress := jNat? j "gpu_address", dataBeforeB64 := jStr? j "data_before",
      extent := extent?, extentSrc := jStr? j "extent_src",
      blobId := blobId?, blobStart, blobLen, snap := jStr? j "snap",
      extra := extractExtra j bindingKnownKeys
    }
  | _ => .error "buffer binding must be a JSON object"

def BufferBinding.toJson (b : BufferBinding) : Json :=
  let base : List (String × Json) := [
    ("index", Json.num b.index), ("length", Json.num b.length), ("offset", Json.num b.offset),
    ("buffer_id", .str b.bufferId), ("alloc_length", jOptNat b.allocLength),
    ("data", jOptStr b.dataB64), ("data_valid", .bool b.dataValid),
    ("logical_length", jOptNat b.logicalLength), ("gpu_address", jOptNat b.gpuAddress),
    ("data_before", jOptStr b.dataBeforeB64),
    ("extent", jOpt (fun (lo, hi) => .arr #[Json.num lo, Json.num hi]) b.extent),
    ("extent_src", jOptStr b.extentSrc)
  ]
  let blobFields := jOptField "blob"
    (fun bid => Json.mkObj [("id", .str bid), ("start", Json.num b.blobStart), ("len", Json.num b.blobLen)])
    b.blobId
  Json.mkObj (base ++ blobFields ++ jOptField "snap" .str b.snap ++
    b.extra.map fun (k, v) => (k, parseJsonOr .null v))

def BytesArg.fromJson : Json → Except String BytesArg
  | j@(.obj _) => do
    let index ← reqOf (jNat? j "index") "bytes_args entry missing non-negative integer 'index'"
    let dataB64 ← reqOf (jStr? j "data") "bytes_args entry missing string 'data'"
    .ok { index, dataB64, attributeStride := jNat? j "attribute_stride" }
  | _ => .error "bytes_args entry must be a JSON object"

def BytesArg.toJson (b : BytesArg) : Json :=
  Json.mkObj ([("index", Json.num b.index), ("data", .str b.dataB64)] ++
    jOptField "attribute_stride" (fun n => Json.num n) b.attributeStride)

/-! ## DispatchRec JSON Codec (compatible with `airlean.dispatch.Dispatch`) -/

private def parseOptArray {α : Type} (j : Json) (k : String) (f : Json → Except String α) :
    Except String (List α) :=
  match jFirst? j [k] with
  | none => .ok []
  | some (.arr arr) => arr.toList.mapM f
  | some _ => .error s!"{k}: expected JSON array"

private def parseTgMem (j : Json) : List (String × Nat) :=
  (jObjEntries (jGet j "threadgroup_memory")).filterMap fun (k, v) => (asNat? v).map (k, ·)

/-- Deserialize a `DispatchRec` from a `Lean.Json` object (full `airlean.dispatch.Dispatch` schema). -/
def DispatchRec.fromJson : Json → Except String DispatchRec
  | j@(.obj _) => do
    let kernel ← reqOf (jStr? j "kernel") "dispatch missing string 'kernel'"
    let origin := jStr j "origin"
    let jCompObj k := (jGet? j k).map Json.compress |>.getD "{}"
    .ok {
      kernel, libraryKind := jStr j "library_kind" "unknown",
      libraryPath := jStr? j "library_path", source := jStr? j "source",
      sourceBlob := jStr? j "source_blob",
      compileOptionsJson := jCompObj "compile_options",
      functionConstantsJson := jCompObj "function_constants",
      dispatchKind := jStr j "dispatch_kind" "threadgroups",
      grid := ← parseDim3 j "grid",
      threadsPerThreadgroup := ← parseDim3 j "threads_per_threadgroup",
      threadgroupMemory := parseTgMem j,
      buffers := ← parseOptArray j "buffers" BufferBinding.fromJson,
      bytesArgs := ← parseOptArray j "bytes_args" BytesArg.fromJson,
      origin, seq := jNat j "seq", commandBuffer := jNat j "command_buffer",
      pid := jNat j "pid" (pidOfOrigin origin), epoch := jNat j "epoch",
      resources := ← parseOptArray j "resources" BufferBinding.fromJson,
      pointerFixupsJson := (jArr j "pointer_fixups").map Json.compress,
      nilBuffers := jNatList j "nil_buffers", fmt := jNat? j "fmt",
      extra := extractExtra j dispatchKnownKeys
    }
  | _ => .error "dispatch must be a JSON object"

/-- Serialize a `DispatchRec` to `Lean.Json` matching `airlean.dispatch.Dispatch.to_dict()`. -/
def DispatchRec.toJson (d : DispatchRec) : Json :=
  let (gx, gy, gz) := d.grid
  let (tx, ty, tz) := d.threadsPerThreadgroup
  let parseObj := parseJsonOr (Json.mkObj [])
  let base : List (String × Json) := [
    ("kernel", .str d.kernel), ("library_kind", .str d.libraryKind),
    ("library_path", jOptStr d.libraryPath), ("source", jOptStr d.source),
    ("compile_options", parseObj d.compileOptionsJson),
    ("function_constants", parseObj d.functionConstantsJson),
    ("dispatch_kind", .str d.dispatchKind),
    ("grid", .arr #[Json.num gx, Json.num gy, Json.num gz]),
    ("threads_per_threadgroup", .arr #[Json.num tx, Json.num ty, Json.num tz]),
    ("threadgroup_memory", Json.mkObj (d.threadgroupMemory.map fun (k, n) => (k, Json.num n))),
    ("buffers", .arr (d.buffers.map BufferBinding.toJson).toArray),
    ("bytes_args", .arr (d.bytesArgs.map BytesArg.toJson).toArray),
    ("origin", .str d.origin), ("seq", Json.num d.seq),
    ("command_buffer", Json.num d.commandBuffer), ("pid", Json.num d.pid), ("epoch", Json.num d.epoch),
    ("resources", .arr (d.resources.map BufferBinding.toJson).toArray),
    ("pointer_fixups", .arr (d.pointerFixupsJson.map parseObj).toArray),
    ("nil_buffers", jNatArr d.nilBuffers)
  ]
  Json.mkObj (base ++ jOptField "source_blob" .str d.sourceBlob ++
    jOptField "fmt" (fun n => Json.num n) d.fmt ++
    d.extra.map fun (k, v) => (k, parseJsonOr .null v))

/-! ## Meta, Mark, Event, Blob & Line Parsers -/

private def parseMarkRec (j : Json) : MarkRec :=
  { label := jStr j "label", seq := jNat j "seq", pid := jNat j "pid",
    epoch := jNat j "epoch", tsNs := jNat? j "ts_ns" }

private def parseMetaRec (phase : String) (j : Json) : MetaRec :=
  { phase, pid := jNat j "pid", epoch := jNat j "epoch", format := jStr? j "format",
    formatVersion := jStr? j "format_version", requires := jStrList j "requires",
    dispatches := jNat? j "dispatches", libraryPath := jStr? j "path",
    sha256 := jStr? j "sha256", noteWhat := jStr? j "what", rawJson := j.compress }

/-- Parse a single recording-v2 JSONL line (`dispatch`, `meta`, `mark`, `blob`, `event`, or blank). -/
def parseRecordingLine (line : String) : Except String RecordEntry :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then .ok .blank
  else match AIRLean.Verdict.JsonLax.parse trimmed with
    | .error e => .error s!"invalid JSON: {e}"
    | .ok j@(.obj _) =>
      let mkEv ev := RecordEntry.event ev (jNat j "pid") (jNat j "epoch") (jNat j "n") j.compress
      let mkBlob bid o := RecordEntry.blob bid (jNat o "start") (jNat o "len") j.compress
      match jStr? j "phase" with
      | some "mark" => .ok (.mark (parseMarkRec j))
      | some phase => .ok (.metaRec (parseMetaRec phase j))
      | none =>
        match jStr? j "ev" with
        | some ev => .ok (mkEv ev)
        | none =>
          if (jStr? j "kernel").isSome then (DispatchRec.fromJson j).map .dispatch
          else match jGet? j "blob" with
            | some (.str bid) => .ok (mkBlob bid j)
            | some bObj@(.obj _) => .ok (mkBlob (jStr bObj "id") bObj)
            | _ => match jStr? j "kind" with
              | some "mark" => .ok (.mark (parseMarkRec j))
              | some "meta" => .ok (.metaRec (parseMetaRec (jStr j "phase" "meta") j))
              | some "event" => .ok (mkEv (jStr j "ev" "event"))
              | some "blob" => .ok (mkBlob (jStr j "id") j)
              | _ => .error "unrecognized recording JSONL entry"
    | .ok _ => .error "recording line is not a JSON object"

private def parseLinesAux (lineNo : Nat)
    (ds : List DispatchRec) (ms : List MetaRec) (mks : List MarkRec) (ws : List String) :
    List String → (List DispatchRec × List MetaRec × List MarkRec × List String)
  | [] => (ds.reverse, ms.reverse, mks.reverse, ws.reverse)
  | ln :: rest =>
    match parseRecordingLine ln with
    | .ok (.dispatch d) => parseLinesAux (lineNo + 1) (d :: ds) ms mks ws rest
    | .ok (.metaRec m) => parseLinesAux (lineNo + 1) ds (m :: ms) mks ws rest
    | .ok (.mark mk) => parseLinesAux (lineNo + 1) ds ms (mk :: mks) ws rest
    | .ok _ => parseLinesAux (lineNo + 1) ds ms mks ws rest
    | .error msg => parseLinesAux (lineNo + 1) ds ms mks (s!"line {lineNo}: {msg}" :: ws) rest

/-- Parse recording-v2 JSONL text into `(dispatches, metas, marks, warnings)`. -/
def parseRecordingText (jsonl : String) :
    (List DispatchRec × List MetaRec × List MarkRec × List String) :=
  if jsonl.isEmpty then ([], [], [], [])
  else parseLinesAux 1 [] [] [] [] (jsonl.splitOn "\n")

/-! ## Deterministic Dispatch Filtering -/

/-- Find the first mark matching `(label, pid, epoch)` and return its `seq`. -/
def findMarkSeq (marks : List MarkRec) (label : String) (pid epoch : Nat) : Option Nat :=
  (marks.find? fun m => m.label == label && m.pid == pid && m.epoch == epoch).map (·.seq)

/-- Glob/pattern kernel allow/deny check via `AIRLean.Rec.Info.matchKernelPattern`. -/
def matchesKernelFilter (opts : FilterOpts) (d : DispatchRec) : Bool :=
  (opts.kernels.isEmpty || opts.kernels.any (AIRLean.Rec.Info.matchKernelPattern · d.kernel)) &&
  !opts.skipKernels.any (AIRLean.Rec.Info.matchKernelPattern · d.kernel)

/-- Mark window check (`--after-mark` and `--before-mark` within the marking `(pid, epoch)`). -/
def matchesMarkWindow (marks : List MarkRec) (opts : FilterOpts) (d : DispatchRec) : Bool :=
  let checkBound (lbl? : Option String) (p : Nat → Bool) : Bool :=
    lbl?.elim true fun lbl => (findMarkSeq marks lbl d.pid d.epoch).elim false p
  checkBound opts.afterMark (fun mseq => decide (mseq ≤ d.seq)) &&
  checkBound opts.beforeMark (fun mseq => decide (d.seq < mseq))

private def lookupCount (k : String) : List (String × Nat) → Nat
  | [] => 0
  | (k', n) :: rest => if k' == k then n else lookupCount k rest

private def incCount (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' == k then (k', n + 1) :: rest else (k', n) :: incCount k rest

/-- Enforce at most `cap` dispatches per kernel, preserving recording order. -/
def capPerKernelAux (cap : Nat) (counts : List (String × Nat)) : List DispatchRec → List DispatchRec
  | [] => []
  | d :: rest =>
    if lookupCount d.kernel counts < cap then
      d :: capPerKernelAux cap (incCount d.kernel counts) rest
    else
      capPerKernelAux cap counts rest

def applyMaxPerKernel (maxPerKernel : Option Nat) (ds : List DispatchRec) : List DispatchRec :=
  maxPerKernel.elim ds (capPerKernelAux · [] ds)

/-- Deterministic 1-based shard bucket of a dispatch (`1 .. total`). -/
def shardBucket (d : DispatchRec) (total : Nat) : Nat :=
  if total == 0 then 0 else (d.seq % total) + 1

/-- Predicate selecting dispatches belonging to shard `shardIdx` of `shardTotal`. -/
def matchesShard (shardIdx shardTotal : Option Nat) (d : DispatchRec) : Bool :=
  match shardIdx, shardTotal with
  | some idx, some total => if total > 0 then shardBucket d total == idx else true
  | _, _ => true

/-- Pure total dispatch filter: glob/pattern kernel allow/deny, mark window, max-per-kernel cap,
and deterministic shard partition. -/
def filterDispatches (ds : List DispatchRec) (marks : List MarkRec) (opts : FilterOpts) :
    List DispatchRec :=
  let base := ds.filter fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d
  (applyMaxPerKernel opts.maxPerKernel base).filter (matchesShard opts.shardIdx opts.shardTotal)

/-! ## Headline Theorems (Standard 3 Axioms Only, Zero `sorry`, Zero `partial def`) -/

private theorem capPerKernelAux_length_le (cap : Nat) (counts : List (String × Nat))
    (ds : List DispatchRec) : (capPerKernelAux cap counts ds).length ≤ ds.length := by
  induction ds generalizing counts with
  | nil => simp [capPerKernelAux]
  | cons d rest ih =>
    simp only [capPerKernelAux]; split <;> simp only [List.length_cons]
    · have := ih (incCount d.kernel counts); omega
    · have := ih counts; omega

private theorem capPerKernelAux_mem (cap : Nat) (counts : List (String × Nat))
    (ds : List DispatchRec) (d : DispatchRec) (h : d ∈ capPerKernelAux cap counts ds) : d ∈ ds := by
  induction ds generalizing counts with
  | nil => simp [capPerKernelAux] at h
  | cons x rest ih =>
    simp only [capPerKernelAux] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih _ hrest)
    · exact List.mem_cons_of_mem x (ih _ h)

private theorem applyMaxPerKernel_length_le (maxPerKernel : Option Nat) (ds : List DispatchRec) :
    (applyMaxPerKernel maxPerKernel ds).length ≤ ds.length := by
  cases maxPerKernel with
  | none => exact Nat.le_refl _
  | some cap => exact capPerKernelAux_length_le cap [] ds

private theorem applyMaxPerKernel_mem (maxPerKernel : Option Nat) (ds : List DispatchRec)
    (d : DispatchRec) (h : d ∈ applyMaxPerKernel maxPerKernel ds) : d ∈ ds := by
  cases maxPerKernel with
  | none => exact h
  | some cap => exact capPerKernelAux_mem cap [] ds d h

private theorem lookupCount_incCount_self (k : String) (counts : List (String × Nat)) :
    lookupCount k (incCount k counts) = lookupCount k counts + 1 := by
  induction counts with
  | nil => simp [incCount, lookupCount]
  | cons kv rest ih =>
    rcases kv with ⟨k', n⟩
    simp only [incCount, lookupCount]; split <;> simp_all [lookupCount]

private theorem lookupCount_incCount_ne (k k2 : String) (hne : k2 ≠ k)
    (counts : List (String × Nat)) :
    lookupCount k (incCount k2 counts) = lookupCount k counts := by
  induction counts with
  | nil => simp [incCount, lookupCount, beq_false_of_ne hne]
  | cons kv rest ih =>
    rcases kv with ⟨k', n⟩
    simp only [incCount, lookupCount]
    split
    · rename_i h1; have hne' : k' ≠ k := eq_of_beq h1 ▸ hne
      simp [lookupCount, beq_false_of_ne hne']
    · simp only [lookupCount]; split <;> simp_all

private theorem capPerKernelAux_count_bound (cap : Nat) (k : String)
    (counts : List (String × Nat)) (ds : List DispatchRec) (hinit : lookupCount k counts ≤ cap) :
    ((capPerKernelAux cap counts ds).filter (·.kernel == k)).length + lookupCount k counts ≤ cap := by
  induction ds generalizing counts with
  | nil => simpa [capPerKernelAux] using hinit
  | cons d rest ih =>
    simp only [capPerKernelAux]
    by_cases hlt : lookupCount d.kernel counts < cap
    · simp only [hlt, ↓reduceIte, List.filter_cons]
      by_cases heq : d.kernel = k
      · have hstep : lookupCount k (incCount d.kernel counts) = lookupCount k counts + 1 :=
          heq ▸ lookupCount_incCount_self k counts
        have hlt' : lookupCount k counts < cap := heq ▸ hlt
        have hrec := ih (incCount d.kernel counts) (by omega)
        simp only [beq_iff_eq.mpr heq, ↓reduceIte, List.length_cons]
        omega
      · have hsame := lookupCount_incCount_ne k d.kernel heq counts
        have hrec := ih (incCount d.kernel counts) (by omega)
        simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [hlt, ↓reduceIte]; exact ih counts hinit

private theorem mem_filterDispatches_kernelFilter (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (d : DispatchRec) (h : d ∈ filterDispatches ds marks opts) :
    matchesKernelFilter opts d = true := by
  have h1 := applyMaxPerKernel_mem opts.maxPerKernel _ d (List.mem_filter.mp h).1
  exact (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h1).2).1

/-- Headline theorem 1: filtering never increases the number of dispatches. -/
theorem filterDispatches_length_le (ds : List DispatchRec) (marks : List MarkRec) (opts : FilterOpts) :
    (filterDispatches ds marks opts).length ≤ ds.length :=
  Nat.le_trans (List.length_filter_le ..)
    (Nat.le_trans (applyMaxPerKernel_length_le opts.maxPerKernel _) (List.length_filter_le ..))

/-- Headline theorem 2: when `opts.kernels` is nonempty, every kept dispatch matches at least one
pattern in `opts.kernels`. -/
theorem filterDispatches_respects_kernel_allow (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (hne : opts.kernels ≠ []) (d : DispatchRec)
    (h : d ∈ filterDispatches ds marks opts) :
    ∃ pat ∈ opts.kernels, AIRLean.Rec.Info.matchKernelPattern pat d.kernel = true := by
  have hkf := mem_filterDispatches_kernelFilter ds marks opts d h
  unfold matchesKernelFilter at hkf
  have hallow := (Bool.and_eq_true _ _ |>.mp hkf).1
  cases hk : opts.kernels with
  | nil => exact absurd hk hne
  | cons _ _ =>
    rw [hk] at hallow
    exact List.any_eq_true.mp (by simpa using hallow)

/-- Headline theorem 3: no kept dispatch matches any pattern in `opts.skipKernels`. -/
theorem filterDispatches_respects_skip (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (d : DispatchRec) (h : d ∈ filterDispatches ds marks opts) :
    ∀ pat ∈ opts.skipKernels, AIRLean.Rec.Info.matchKernelPattern pat d.kernel = false := by
  have hkf := mem_filterDispatches_kernelFilter ds marks opts d h
  unfold matchesKernelFilter at hkf
  have hdeny := (Bool.and_eq_true _ _ |>.mp hkf).2
  intro pat hmem
  cases hm : AIRLean.Rec.Info.matchKernelPattern pat d.kernel with
  | false => rfl
  | true =>
    have : opts.skipKernels.any (AIRLean.Rec.Info.matchKernelPattern · d.kernel) = true :=
      List.any_eq_true.mpr ⟨pat, hmem, hm⟩
    simp [this] at hdeny

/-- Headline theorem 4: distinct shard indices produce disjoint dispatch sequence indices. -/
theorem filterDispatches_shard_disjoint (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (i1 i2 n : Nat) (hn : n > 0) (hne : i1 ≠ i2) (d1 d2 : DispatchRec)
    (h1 : d1 ∈ filterDispatches ds marks { opts with shardIdx := some i1, shardTotal := some n })
    (h2 : d2 ∈ filterDispatches ds marks { opts with shardIdx := some i2, shardTotal := some n }) :
    d1.seq ≠ d2.seq := by
  have hs1 := (List.mem_filter.mp h1).2
  have hs2 := (List.mem_filter.mp h2).2
  simp only [matchesShard, hn, ↓reduceIte, beq_iff_eq] at hs1 hs2
  intro hseq
  have hb : shardBucket d1 n = shardBucket d2 n := by unfold shardBucket; rw [hseq]
  rw [hs1, hs2] at hb; exact hne hb

/-- Headline theorem 5: when `opts.maxPerKernel = some cap`, at most `cap` dispatches of any
given kernel `k` survive `filterDispatches`. -/
theorem filterDispatches_maxPerKernel_bound (ds : List DispatchRec) (marks : List MarkRec)
    (opts : FilterOpts) (cap : Nat) (hcap : opts.maxPerKernel = some cap) (k : String) :
    ((filterDispatches ds marks opts).filter (fun d => d.kernel == k)).length ≤ cap := by
  unfold filterDispatches; rw [hcap]; simp only [applyMaxPerKernel, Option.elim]
  let base := ds.filter fun d => matchesKernelFilter opts d && matchesMarkWindow marks opts d
  let capped := capPerKernelAux cap [] base
  have hcomm : (capped.filter (matchesShard opts.shardIdx opts.shardTotal)).filter (·.kernel == k) =
      (capped.filter (·.kernel == k)).filter (matchesShard opts.shardIdx opts.shardTotal) := by
    rw [List.filter_filter, List.filter_filter]; congr 1; funext d; exact Bool.and_comm _ _
  change ((capped.filter (matchesShard opts.shardIdx opts.shardTotal)).filter (·.kernel == k)).length ≤ cap
  rw [hcomm]
  have hbound := capPerKernelAux_count_bound cap k [] base (by simp [lookupCount])
  simp only [lookupCount, Nat.add_zero] at hbound
  exact Nat.le_trans (List.length_filter_le ..) hbound

/-- Headline theorem 6: parsing empty recording text yields empty dispatches, metas, marks, and warnings. -/
theorem parseRecordingText_empty : parseRecordingText "" = ([], [], [], []) := rfl

end AIRLean.Native.RecReader
