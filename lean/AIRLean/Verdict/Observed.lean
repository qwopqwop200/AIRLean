import AIRLean.Verdict.Guards
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.Ggml
import AIRLean.Verdict.FuzzGate
import AIRLean.Verdict.CrossFrameworkGate

/-!
# CONFIRMED from GPU observations alone

Some CONFIRMED verdicts rest on what the GPU did, with no model of the kernel: a library raises
an internal error on the GPU and not on the CPU, an output is wrong past 2^31 and right below
it, a ggml test case aborts again in a fresh process. The observations (error texts, which run
was exact, the harness's comparison numbers) are trusted inputs: hashed and quoted, not
checked. The reasoning from them is here, one rule per producer, each a list of named
conditions: a finding is CONFIRMED exactly when every condition holds (`confirmed_all`), and
`lake exe airlean-bin verdictcheck` answers `observed` requests with the conditions that fail.

* `fuzz` (`fuzz/triage.py` `Triage.run`): a wrong output, in `Verdict/FuzzGate.lean`.
* `gpu-error` (`fuzz/triage.py` `_error_path`): the GPU run raised a library-internal error
  (`classify`, the allow- and denylists of `triage.classify_gpu_error`), three runs raised the
  same exception type and class, the CPU backend ran the same inputs without raising, and a
  standalone repro raised it again in a fresh process.
* `worker-crash` (`fuzz/driver.py` `crash_triage`): three GPU replays of the case each died from
  the same library-internal signal (SIGSEGV, SIGBUS, SIGABRT), the CPU replay exited cleanly
  (read here from its output: its last JSON line reports no error), and the worker did not hang.
* `metamorphic` (`fuzz/metamorphic.py`): an exact-class relation (not a shape difference)
  violated 3/3 on the GPU with finite inputs; the CPU backend satisfies it, or cannot run it while
  the float64 reference judges a GPU variant wrong; reproduced in a fresh process.
* `boundary-rows` (`fuzz/boundary.py` `check_rows`): replicated rows wrong (or a
  library-internal error) at R rows, again in a fresh process at the same first row (the same
  error), with the control at fewer rows and the CPU backend at R exact.
* `large-stride` (`fuzz/large_stride.py` `check_probe`): the trigger layout's largest row offset
  is past the 32-bit limit and its output is wrong; the control layout's stays at or below the
  limit and its output is exact; the CPU stream or a contiguous copy is exact; a second fresh
  process is wrong at the same positions; a landing layout's `same` run is exact.
* `large-tensor` (`bench.run_large`): the test fails on the GPU in three fresh processes and
  passes on the CPU.
* `ggml` (`targets/ggml_audit/runner.py` `audit`): the outcome kind `ggmlKind` derives from the
  harness record (`classify.classify`: a Metal-phase crash or abort, a compute error, NMSE
  above test-backend-ops' tolerance with a self-consistent CPU, a guard overwrite) is a reported
  one and the same in a re-run (at the same location unless a crash, `ggmlLoc`); a large-offset
  case's control below 2^31 is `ok`. The locations and the large-offset flag are read from the
  records and the case spec (`Verdict/Ggml.lean`).

Model choices (a difference from Python's producer makes the finding SUSPECT, never a false
CONFIRMED): `str.lower`
maps ASCII letters and the two other characters whose lower case holds an ASCII letter (U+0130,
U+212A); `_etype`'s `isalnum` takes every non-ASCII character as alphanumeric; JSON numbers compare as
exact decimals (the order of Python's floats, whose `repr` round-trips).
-/

namespace AIRLean.Verdict.Observed
open Lean AIRLean.Verdict

/-- The names of the conditions that do not hold. -/
def failing (cs : List (String × Bool)) : List String :=
  cs.filterMap fun p => if p.2 then none else some p.1

theorem failing_nil {cs : List (String × Bool)} (h : failing cs = []) : ∀ p ∈ cs, p.2 = true := by
  intro p hp
  unfold failing at h
  rw [List.filterMap_eq_nil_iff] at h
  have := h p hp
  by_cases hc : p.2 = true
  · exact hc
  · simp [hc] at this

/-! ## Python strings -/

/-- `str.lower()` of one character, for matching ASCII tokens. -/
def lowerChar (c : Char) : String :=
  if 'A' ≤ c && c ≤ 'Z' then c.toLower.toString
  else if c.toNat == 0x130 then "i̇"
  else if c.toNat == 0x212A then "k"
  else c.toString

def pyLower (s : String) : String := String.join (s.toList.map lowerChar)

/-- `str.strip()`. -/
def pyStrip (s : String) : String :=
  String.ofList ((s.toList.dropWhile pySpace).reverse.dropWhile pySpace).reverse

def str (j : Json) : String :=
  match j with
  | .str s => s
  | _ => ""

/-! ## GPU error classes (`triage.classify_gpu_error`) -/

def INTERNAL := "internal"
def REJECTION := "rejection"
def UNKNOWN := "unknown"

/-- `triage.INTERNAL_ERR_ALLOW`: texts of library-internal failures. -/
def internalAllow : List String :=
  ["unable to load kernel", "unable to load function", "failed to create pipeline",
   "failed to create function state object", "mtlcompiler", "program_source",
   "internal assert failed", "failed assertion"]

/-- `triage.REJECTION_DENY`: intended rejections; checked first, always wins. -/
def rejectionDeny : List String :=
  ["not supported on mps", "not implemented for", "not implemented", "notimplemented",
   "not supported", "unsupported", "not yet supported", "nyi:", "nyi ", "out of memory",
   "outofmemory", "insufficient memory", "bad_alloc", "failed to allocate", "memory allocation",
   "cannot allocate"]

/-- `triage.REJECTION_TYPES`. -/
def rejectionTypes : List String :=
  ["NotImplementedError", "ValueError", "TypeError", "MemoryError", "IndexError", "KeyError"]

/-- `triage.INTERNAL_SIGNALS`. -/
def internalSignal (s : Int) : Option String :=
  if s == 11 then some "SIGSEGV" else if s == 10 then some "SIGBUS"
  else if s == 6 then some "SIGABRT" else none

/-- `triage._etype`: the exception type an error text starts with, or "". `isalnum` is
Unicode in Python; a non-ASCII character counts as alphanumeric here, so Lean keeps a head that
Python may drop (two heads Python reads as "" may differ here: never more runs counted alike). -/
def etype (err : String) : String :=
  let head := pyStrip ((err.splitOn ":").headD "")
  let core := head.toList.filter fun c => c != '_' && c != '.'
  if !core.isEmpty && core.all (fun c => c.isAlphanum || c.toNat ≥ 128) then head else ""

/-- `triage.classify_gpu_error(err, kb, signal)`: (class, token). `kb`: the matched known bug's
`internal_error` text ("" for none). -/
def classify (err kb : String) (signal : Option Int) : String × String :=
  let text := pyLower err
  let et := etype err
  if signal.isNone && rejectionTypes.contains et then (REJECTION, et)
  else match rejectionDeny.find? (contains text ·) with
    | some t => (REJECTION, pyStrip t)
    | none =>
      match signal with
      | some s => match internalSignal s.natAbs with
        | some n => (INTERNAL, n)
        | none => (UNKNOWN, "")
      | none =>
        match internalAllow.find? (contains text ·) with
        | some t => (INTERNAL, t)
        | none => if kb != "" && contains text (pyLower kb) then (INTERNAL, pyLower kb) else (UNKNOWN, "")

/-! ## The rules -/

def arr (j : Json) (k : String) : List Json :=
  match get j k with
  | .arr a => a.toList
  | _ => []

def isFalse (j : Json) : Bool := j == .bool false

/-- `triage._error_path`: `errors` the three GPU runs' error texts (null: did not raise),
`kb_internal`, `cpu_error` (null: the CPU backend ran without raising), `fresh` the standalone
repro's result in a fresh process. -/
def gpuError (j : Json) : List (String × Bool) :=
  let kb := str (get j "kb_internal")
  let errs := arr j "errors"
  let e1 := str (errs.headD .null)
  let c := classify e1 kb none
  [("internal", c.1 == INTERNAL),
   ("3/3", errs.length == 3 && errs.all fun
      | .str s => etype s == etype e1 && classify s kb none == c
      | _ => false),
   ("cpu", get? j "cpu_error" == some .null),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- The class of one dead GPU replay `[rc, output tail]` (`crash_triage`: a signal, not the
hang marker -999). -/
def deathClass (g : Json) : String × String :=
  match g with
  | .arr #[rc, .str tail] => match strictInt rc with
    | some r => if r < 0 && r != -999 then classify tail "" (some (-r)) else (UNKNOWN, "")
    | none => (UNKNOWN, "")
  | _ => (UNKNOWN, "")

/-- `str.splitlines()`'s line boundaries. -/
def lineBreak (c : Char) : Bool :=
  let n := c.toNat
  (10 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 30) || n == 0x85 || n == 0x2028 || n == 0x2029

/-- `driver._cpu_replay_clean`: the CPU replay exited with 0 and the last line of its output that
starts with `{` (stripped) is a JSON object (as Python's `json.loads` reads it,
`JsonLax.parse`) whose `error` is null or absent. (`\r\n` is one boundary in Python and two
here: the empty line between them changes nothing.) -/
def cpuReplayClean (rc tail : Json) : Bool :=
  strictInt rc == some (0 : Int) &&
    match ((str tail).split lineBreak).toList.reverse.map (pyStrip ·.toString) |>.find? (startsWith · "{") with
    | some l => match JsonLax.parse l with
      | .ok (.obj o) => get (.obj o) "error" == .null
      | _ => false
    | none => false

/-- `driver.crash_triage`: `gpu` the GPU replays `[rc, tail]`, `cpu` the CPU replay's exit code
`rc` and output `tail` (`cpuReplayClean`), `hung`. -/
def workerCrash (j : Json) : List (String × Bool) :=
  let gpu := arr j "gpu"
  let cls := gpu.map deathClass
  let died := gpu.filter fun g => match g with
    | .arr #[rc, _] => strictInt rc != some (0 : Int)
    | _ => true
  let tok := (cls.headD (UNKNOWN, "")).2
  [("3/3", died.length == 3 && cls.all fun c => c.1 == INTERNAL && c.2 == tok),
   ("cpu", cpuReplayClean (get (get j "cpu") "rc") (get (get j "cpu") "tail")),
   ("no hang", !truthy (get j "hung"))]

/-- `metamorphic.MetaTriage.run`: the relation class, the mismatch kind, the GPU repetitions,
special inputs, the CPU backend's status, the variants the float64 reference judges wrong and
the fresh-process repro's result. -/
def metamorphic (j : Json) : List (String × Bool) :=
  let cpu := str (get j "cpu")
  [("exact relation", pyEq (get j "relation_class") (.str "exact")),
   ("not a shape mismatch", !pyEq (get j "mismatch_kind") (.str "shape")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("finite inputs", !truthy (get j "specials")),
   ("cpu", pyEq (get j "cpu") (.str "holds") || (startsWith cpu "error" && truthy (get j "wrong"))),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- `boundary.check_rows`: `fail` the first wrong or raising run of the R sweep, `again` the
fresh trigger run, `control` the run at fewer rows, `cpu` the CPU backend's run at R. -/
def boundaryRows (j : Json) : List (String × Bool) :=
  let f := get j "fail"
  let a := get j "again"
  let raised := (get? f "error").isSome
  let e := str (get f "error")
  let cls (r : Json) := classify (str (get r "error")) "" none
  let fcls := if startsWith e "OverflowError" then REJECTION else (cls f).1
  let same :=
    if raised then
      ((str (get a "error")).splitOn ":").headD "" == (e.splitOn ":").headD "" && cls a == cls f
    else truthy (get a "wrong") && pyEq (get a "first_diff") (get f "first_diff")
  [("wrong or internal", if raised then fcls == INTERNAL else truthy (get f "wrong")),
   ("again", same),
   ("control exact", truthy (get (get j "control") "ok")),
   ("cpu exact", truthy (get (get j "cpu") "ok"))]

/-- The run's largest row offset is past (`true`) or at most (`false`) its limit. -/
def pastLimit (r : Json) (past : Bool) : Bool :=
  match strictInt (get r "max_row_offset"), strictInt (get r "limit") with
  | some m, some l => if past then decide (l < m) else decide (m ≤ l)
  | _, _ => false

/-- `large_stride.check_probe`: the fresh-process runs `trigger`, `control`, `again` (the trigger
once more) and `same` (null without a landing layout; `landing`). -/
def largeStride (j : Json) : List (String × Bool) :=
  let t := get j "trigger"
  let c := get j "control"
  let a := get j "again"
  [("trigger wrong", (get? t "error").isNone && isFalse (get t "gpu_ok")),
   ("past the limit", pastLimit t true),
   ("control below the limit", pastLimit c false),
   ("control exact", isTrue (get c "gpu_ok")),
   ("cpu or copy exact", isTrue (get t "cpu_ok") || isTrue (get t "copy_ok")),
   ("wrong again", isFalse (get a "gpu_ok") && pyEq (get a "wrong_positions") (get t "wrong_positions")),
   ("landing", !isTrue (get j "landing") || isTrue (get (get j "same") "gpu_ok"))]

/-- `bench.run_large`: the GPU results of three fresh processes, the CPU's. -/
def largeTensor (j : Json) : List (String × Bool) :=
  let gpu := arr j "gpu"
  [("3/3", gpu.length == 3 && gpu.all isFalse), ("cpu", isTrue (get j "cpu"))]

/-! ### ggml outcomes (`targets/ggml_audit/classify.py`) -/

/-- `a < b` on JSON numbers, exactly. -/
def numLt (a b : JsonNumber) : Bool :=
  cmpJsonNumber a b == .lt

/-- `classify._differs`: test-backend-ops' verdict on one comparison: a size, NaN or Inf
mismatch, or an NMSE above the tolerance (a string NMSE is NaN or infinite). -/
def differs (cmp tol : Json) : Bool :=
  if !truthy cmp then false
  else if (get? cmp "size_mismatch").isSome then true
  else if truthy (get cmp "nan_mismatch") || truthy (get cmp "inf_mismatch") then true
  else
    let above (n : JsonNumber) := match tol with
      | .num t => numLt t n
      | _ => false
    match get cmp "nmse" with
    | .str _ => true
    | .num n => above n
    | .null => above 0
    | .bool b => above (if b then 1 else 0)
    | _ => false

/-- `classify._cpu_consistent`. -/
def cpuConsistent (chk tol : Json) (rowset : Bool) : Option Bool :=
  if !truthy chk then none
  else match tol with
    | .num _ =>
      some (!differs (get chk (if rowset then "cpu_vs_cpuref_rowsorted" else "cpu_vs_cpuref")) tol &&
        !truthy (get chk "guard_cpu") && !truthy (get chk "guard_cpuref"))
    | _ => some false

def positive : Json → Bool
  | .num n => decide (0 < n.mantissa)
  | .bool b => b
  | _ => false

/-- `classify.classify(...).kind` of one harness record: `timed_out`, `phase` (the last one),
`result`, `abort_msg` (the abort message), `crash_sig`, `returncode`, `cpu_check`, `tol`,
`rowset`. -/
def ggmlKind (o : Json) : String :=
  let tol := get o "tol"
  let rowset := isTrue (get o "rowset")
  let r := get o "result"
  let phase := get o "phase"
  let is (j : Json) (s : String) := pyEq j (.str s)
  if truthy (get o "timed_out") then "timeout"
  else if r == .null then
    if is phase "build" then "invalid"
    else if is phase "cpu" || is phase "cpuref" then "cpu-failure"
    else if is phase "mtl" || is phase "compare" then
      if truthy (get o "abort_msg") then "abort"
      else if cpuConsistent (get o "cpu_check") tol rowset == some false then "cpu-inconsistent"
      else if !truthy (get o "crash_sig") &&
          (pyEq (get o "returncode") (.num (-9)) || pyEq (get o "returncode") (.num (-15))) then "killed"
      else "crash"
    else "no-result"
  else
    let st := get r "status"
    if is st "mtl_unsupported" then "mtl-unsupported"
    else if is st "cpu_unsupported" then "cpu-unsupported"
    else if is st "cpu_fail" || is st "cpuref_fail" then "cpu-failure"
    else if is st "mtl_fail" && startsWith (str (get r "why")) "buffer allocation failed" then "alloc-failure"
    else if is st "mtl_fail" then "compute-error"
    else if !is st "ran" then "no-result"
    else
      let tolOk := match tol with | .num _ => true | _ => false
      let mc := get r (if rowset then "mtl_vs_cpu_rowsorted" else "mtl_vs_cpu")
      let cc := get r (if rowset then "cpu_vs_cpuref_rowsorted" else "cpu_vs_cpuref")
      let guards := !truthy (get r "guard_cpu") && !truthy (get r "guard_cpuref")
      let wrong := differs mc tol
      if !(tolOk && !differs cc tol && guards) then "cpu-inconsistent"
      else if wrong && truthy (get r "cpu_unwritten") then "cpu-failure"
      else if wrong then "wrong"
      else if positive (get r "guard_mtl") && guards then "stray-write"
      else "ok"

/-- `classify.REPORTED`. -/
def reported : List String := ["crash", "abort", "compute-error", "wrong", "stray-write"]

/-- `classify.classify(...).location` of a record of kind `k` (`Ggml.abortLoc`, `Ggml.kernelLoc`;
`logs` the harness's log lines), except a crash's, which the rule does not compare. -/
def ggmlLoc (o : Json) (k : String) : Json :=
  let r := get o "result"
  let stray := positive (get r "guard_mtl") && !truthy (get r "guard_cpu") && !truthy (get r "guard_cpuref")
  if k == "abort" || ((k == "invalid" || k == "cpu-failure") && r == .null) then
    Ggml.abortLoc (str (get o "abort_msg"))
  else if k == "compute-error" then
    match Ggml.kernelLoc ((arr o "logs").map str) with
    | .str "" => .str "graph_compute"
    | l => l
  else if k == "wrong" then .str ("wrong-output" ++ if stray then "+stray-write" else "")
  else if k == "stray-write" then .str "stray-write"
  else .str ""

/-- `runner.audit`: `main` the group representative's record (with its case `spec`), `kind` the
group's, `again` the re-run's record and `control` the same case below 2^31. The locations and
whether the case is a large-offset one are computed here from the records. -/
def ggml (j : Json) : List (String × Bool) :=
  let m := get j "main"
  let a := get j "again"
  let k := ggmlKind m
  [("reported", reported.contains k && pyEq (get j "kind") (.str k)),
   ("same outcome again", ggmlKind a == k && (ggmlLoc a k == ggmlLoc m k || k == "crash")),
   ("control ok", !Ggml.largeOffset (str (get m "spec")) || ggmlKind (get j "control") == "ok")]

/-- `targets/triage.py` (mismatch path): an exact-comparison harness mismatch (no float rounding
ambiguity) on finite inputs, reproduced 3/3 on the GPU with the same detail, CPU exact, and
reproduced in a fresh process. -/
def harness (j : Json) : List (String × Bool) :=
  [("exact comparison", isTrue (get j "exact")),
   ("finite inputs", !truthy (get j "specials")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("cpu", isTrue (get j "cpu_ok")),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- `fuzz/call_order.py`: `op(pA)` followed by `op(pB)` gives a different output for `pB` than
`op(pB)` alone in a fresh process: non-atomic op, finite inputs, differs from solo, 3/3 identical
polluted outputs, 2/2 consistent solo outputs, CPU sequence matches CPU solo, and the standalone
two-call repro reproduces in a fresh process. -/
def callOrder (j : Json) : List (String × Bool) :=
  [("non-atomic", !truthy (get j "atomic")),
   ("finite inputs", !truthy (get j "specials")),
   ("differs from solo", isTrue (get j "differs")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("solo consistent", isTrue (get j "solo_consistent")),
   ("cpu", isTrue (get j "cpu_ok")),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- `airlean/gpu/noninterference.py` (outside-view byte refill): refilling bytes strictly outside an input
view (or past its storage extent) with sentinels A, B, A, B changes the output 3/3 on exact
inputs while A1 == A2 and B1 == B2, and repeats in a fresh process. -/
def nonInterference (j : Json) : List (String × Bool) :=
  [("exact inputs", isTrue (get j "inputs_exact")),
   ("differs", isTrue (get j "differs")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("A/B/A/B stable", isTrue (get j "abab_stable")),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- `airlean/gpu/noninterference.py` (contiguous-copy layout replay): re-running a recorded exact op on
contiguous copies of its non-contiguous inputs differs 3/3 on finite inputs, passes A/B/A/B
stability, and repeats in a fresh process. -/
def layoutReplay (j : Json) : List (String × Bool) :=
  [("exact op", isTrue (get j "exact_op")),
   ("finite inputs", !truthy (get j "specials")),
   ("differs", isTrue (get j "differs")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("A/B/A/B stable", isTrue (get j "abab_stable")),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- The exact, non-statistical random-op invariant kinds accepted for CONFIRMED. Distribution or
statistical tests are never in this list. -/
def exactRandomInvariants : List String :=
  ["range", "permutation", "zero-support", "same-seed"]

/-- `fuzz/random_ops.py`: exact invariants on random ops (range bounds, exact permutations,
zero-probability support exclusion, and same-seed bitwise determinism; no statistical tests). -/
def randomInvariant (j : Json) : List (String × Bool) :=
  [("exact invariant", exactRandomInvariants.contains (str (get j "invariant"))),
   ("violated", isTrue (get j "violated")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("cpu", isTrue (get j "cpu_ok")),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- `targets/ggml_audit/exact.py`: exact integer-fill and strided-vs-contiguous value check on ggml
Metal: order-independent exact op with bounded integer fill (`< 2^p`), CPU strided/cont exact
agreement, exact-diff > 0 on Metal (vs CPU or vs Metal contiguous), 3/3 reproduction, and
fresh-process reproduction. -/
def ggmlExact (j : Json) : List (String × Bool) :=
  [("exact op", isTrue (get j "exact_op")),
   ("exact fill", isTrue (get j "exact_fill")),
   ("cpu consistent", isTrue (get j "cpu_consistent")),
   ("exact diff", match strictInt (get j "exact_diff") with | some d => decide (0 < d) | none => false),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- `fuzz/fused_dag.py`: fused compiled elementwise DAG (`mx.compile` / `torch.compile`) verified
by Lean `fuzzcheck` (`kDag`) against the eager/CPU baseline: `fuzzcheck` confirmed the compiled
output violates the proved interval bound, eager/CPU is within the bound, no NaN/Inf specials,
3/3 reproduction, and fresh-process reproduction. -/
def fusedDag (j : Json) : List (String × Bool) :=
  [("fuzzcheck confirmed", pyEq (get j "fuzzcheck") (.str "confirmed")),
   ("eager within", pyEq (get j "eager") (.str "within")),
   ("no specials", !truthy (get j "specials")),
   ("3/3", match strictInt (get j "reps") with | some r => decide (3 ≤ r) | none => false),
   ("fresh", pyEq (get j "fresh") (.str "REPRODUCED"))]

/-- The rule of each path. -/
def rules : List (String × (Json → List (String × Bool))) :=
  [("gpu-error", gpuError), ("worker-crash", workerCrash), ("metamorphic", metamorphic),
   ("boundary-rows", boundaryRows), ("large-stride", largeStride), ("large-tensor", largeTensor),
   ("ggml", ggml), ("fuzz", FuzzGate.rule), ("harness", harness), ("call-order", callOrder),
   ("non-interference", nonInterference), ("layout-replay", layoutReplay),
   ("random-invariant", randomInvariant), ("ggml-exact", ggmlExact), ("fused-dag", fusedDag),
   ("cross-framework", AIRLean.Verdict.CrossFrameworkGate.rule)]

/-- The conditions of path `p` that fail on the observations `j`; `none` for an unknown path. -/
def missing (p : String) (j : Json) : Option (List String) :=
  (rules.find? (·.1 == p)).map fun r => failing (r.2 j)

/-! ## Theorems -/

/-- A CONFIRMED answer (nothing missing) holds every condition of its path's rule. -/
theorem confirmed_all {p : String} {j : Json} (h : missing p j = some []) :
    ∃ r ∈ rules, r.1 = p ∧ ∀ c ∈ r.2 j, c.2 = true := by
  unfold missing at h
  cases hf : rules.find? (·.1 == p) with
  | none => simp [hf] at h
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    exact ⟨r, hm, by simpa using hp, failing_nil h⟩

theorem gpu_error_confirmed {j : Json} (h : failing (gpuError j) = []) :
    let e1 := str ((arr j "errors").headD .null)
    (classify e1 (str (get j "kb_internal")) none).1 = INTERNAL ∧ (arr j "errors").length = 3 ∧
      (get? j "cpu_error" == some .null) = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [gpuError, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    beq_iff_eq, Bool.and_eq_true] at this
  exact ⟨this.1, this.2.1.1, this.2.2.1, this.2.2.2⟩

theorem large_stride_confirmed {j : Json} (h : failing (largeStride j) = []) :
    isFalse (get (get j "trigger") "gpu_ok") = true ∧ pastLimit (get j "trigger") true = true ∧
      pastLimit (get j "control") false = true ∧ isTrue (get (get j "control") "gpu_ok") = true ∧
      isFalse (get (get j "again") "gpu_ok") = true := by
  have := failing_nil h
  simp only [largeStride, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true] at this
  exact ⟨this.1.2, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.2.1.1⟩

theorem large_tensor_confirmed {j : Json} (h : failing (largeTensor j) = []) :
    (arr j "gpu").length = 3 ∧ (∀ g ∈ arr j "gpu", isFalse g = true) ∧ isTrue (get j "cpu") = true := by
  have := failing_nil h
  simp only [largeTensor, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem ggml_confirmed {j : Json} (h : failing (ggml j) = []) :
    ggmlKind (get j "main") ∈ reported ∧ ggmlKind (get j "again") = ggmlKind (get j "main") ∧
      (ggmlKind (get j "main") ≠ "crash" →
        (ggmlLoc (get j "again") (ggmlKind (get j "main")) == ggmlLoc (get j "main") (ggmlKind (get j "main"))) = true) ∧
      (Ggml.largeOffset (str (get (get j "main") "spec")) = true → ggmlKind (get j "control") = "ok") := by
  have := failing_nil h
  simp only [ggml, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true'] at this
  obtain ⟨⟨hr, -⟩, ⟨hk, hl⟩, hc⟩ := this
  refine ⟨hr, hk, fun hn => ?_, fun ho => ?_⟩
  · rcases hl with h1 | h1
    · exact h1
    · exact absurd h1 hn
  · rcases hc with h1 | h1
    · simp [ho] at h1
    · exact h1

theorem harness_confirmed {j : Json} (h : failing (harness j) = []) :
    isTrue (get j "exact") = true ∧ (!truthy (get j "specials")) = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "cpu_ok") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [harness, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at this
  refine ⟨this.1, this.2.1, ?_, this.2.2.2.1, this.2.2.2.2⟩
  have h3 := this.2.2.1
  cases hr : strictInt (get j "reps") with
  | none => simp [hr] at h3
  | some r =>
    simp only [hr, decide_eq_true_eq] at h3
    exact ⟨r, rfl, h3⟩

theorem call_order_confirmed {j : Json} (h : failing (callOrder j) = []) :
    (!truthy (get j "atomic")) = true ∧ (!truthy (get j "specials")) = true ∧
      isTrue (get j "differs") = true ∧ (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "solo_consistent") = true ∧ isTrue (get j "cpu_ok") = true ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [callOrder, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at this
  refine ⟨this.1, this.2.1, this.2.2.1, ?_, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  have h3 := this.2.2.2.1
  cases hr : strictInt (get j "reps") with
  | none => simp [hr] at h3
  | some r =>
    simp only [hr, decide_eq_true_eq] at h3
    exact ⟨r, rfl, h3⟩

theorem non_interference_confirmed {j : Json} (h : failing (nonInterference j) = []) :
    isTrue (get j "inputs_exact") = true ∧ isTrue (get j "differs") = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "abab_stable") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [nonInterference, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at this
  refine ⟨this.1, this.2.1, ?_, this.2.2.2.1, this.2.2.2.2⟩
  have h3 := this.2.2.1
  cases hr : strictInt (get j "reps") with
  | none => simp [hr] at h3
  | some r =>
    simp only [hr, decide_eq_true_eq] at h3
    exact ⟨r, rfl, h3⟩

theorem layout_replay_confirmed {j : Json} (h : failing (layoutReplay j) = []) :
    isTrue (get j "exact_op") = true ∧ (!truthy (get j "specials")) = true ∧
      isTrue (get j "differs") = true ∧ (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "abab_stable") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [layoutReplay, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at this
  refine ⟨this.1, this.2.1, this.2.2.1, ?_, this.2.2.2.2.1, this.2.2.2.2.2⟩
  have h3 := this.2.2.2.1
  cases hr : strictInt (get j "reps") with
  | none => simp [hr] at h3
  | some r =>
    simp only [hr, decide_eq_true_eq] at h3
    exact ⟨r, rfl, h3⟩

theorem random_invariant_confirmed {j : Json} (h : failing (randomInvariant j) = []) :
    str (get j "invariant") ∈ exactRandomInvariants ∧
      isTrue (get j "violated") = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "cpu_ok") = true ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [randomInvariant, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    List.contains_iff_mem] at this
  refine ⟨this.1, this.2.1, ?_, this.2.2.2.1, this.2.2.2.2⟩
  have h3 := this.2.2.1
  cases hr : strictInt (get j "reps") with
  | none => simp [hr] at h3
  | some r =>
    simp only [hr, decide_eq_true_eq] at h3
    exact ⟨r, rfl, h3⟩

theorem ggml_exact_confirmed {j : Json} (h : failing (ggmlExact j) = []) :
    isTrue (get j "exact_op") = true ∧ isTrue (get j "exact_fill") = true ∧
      isTrue (get j "cpu_consistent") = true ∧
      (∃ d, strictInt (get j "exact_diff") = some d ∧ 0 < d) ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [ggmlExact, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at this
  refine ⟨this.1, this.2.1, this.2.2.1, ?_, ?_, this.2.2.2.2.2⟩
  · have hd := this.2.2.2.1
    cases hdv : strictInt (get j "exact_diff") with
    | none => simp [hdv] at hd
    | some d =>
      simp only [hdv, decide_eq_true_eq] at hd
      exact ⟨d, rfl, hd⟩
  · have hr := this.2.2.2.2.1
    cases hrv : strictInt (get j "reps") with
    | none => simp [hrv] at hr
    | some r =>
      simp only [hrv, decide_eq_true_eq] at hr
      exact ⟨r, rfl, hr⟩

theorem fused_dag_confirmed {j : Json} (h : failing (fusedDag j) = []) :
    pyEq (get j "fuzzcheck") (.str "confirmed") = true ∧
      pyEq (get j "eager") (.str "within") = true ∧
      (!truthy (get j "specials")) = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  have := failing_nil h
  simp only [fusedDag, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at this
  refine ⟨this.1, this.2.1, this.2.2.1, ?_, this.2.2.2.2⟩
  have hr := this.2.2.2.1
  cases hrv : strictInt (get j "reps") with
  | none => simp [hrv] at hr
  | some r =>
    simp only [hrv, decide_eq_true_eq] at hr
    exact ⟨r, rfl, hr⟩

end AIRLean.Verdict.Observed
