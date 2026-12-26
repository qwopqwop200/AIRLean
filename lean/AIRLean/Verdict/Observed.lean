import AIRLean.JsonUtil
import AIRLean.Verdict.Guards
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.Ggml
import AIRLean.Verdict.FuzzGate
import AIRLean.Verdict.CrossFrameworkGate

/-! # CONFIRMED from GPU observations alone (`AIRLean.Verdict.Observed`) -/

namespace AIRLean.Verdict.Observed
open Lean AIRLean.Verdict AIRLean.JsonUtil

/-- The names of the conditions that do not hold. -/
def failing (cs : List (String × Bool)) : List String :=
  cs.filterMap fun p => if p.2 then none else some p.1

theorem failing_nil {cs : List (String × Bool)} (h : failing cs = []) : ∀ p ∈ cs, p.2 = true := fun p hp => by
  have := (List.filterMap_eq_nil_iff.mp h) p hp; cases hc : p.2 <;> simp_all

/-! ## String & GPU error helpers -/

def lowerChar (c : Char) : String :=
  if 'A' ≤ c && c ≤ 'Z' then c.toLower.toString
  else if c.toNat == 0x130 then "i̇" else if c.toNat == 0x212A then "k" else c.toString

def pyLower (s : String) : String := String.join (s.toList.map lowerChar)

def pyStrip (s : String) : String :=
  String.ofList ((s.toList.dropWhile pySpace).reverse.dropWhile pySpace).reverse

def str (j : Json) : String := (asStr? j).getD ""

def INTERNAL := "internal"
def REJECTION := "rejection"
def UNKNOWN := "unknown"

def internalAllow : List String :=
  ["unable to load kernel", "unable to load function", "failed to create pipeline",
   "failed to create function state object", "mtlcompiler", "program_source",
   "internal assert failed", "failed assertion"]

def rejectionDeny : List String :=
  ["not supported on mps", "not implemented for", "not implemented", "notimplemented",
   "not supported", "unsupported", "not yet supported", "nyi:", "nyi ", "out of memory",
   "outofmemory", "insufficient memory", "bad_alloc", "failed to allocate", "memory allocation",
   "cannot allocate"]

def rejectionTypes : List String :=
  ["NotImplementedError", "ValueError", "TypeError", "MemoryError", "IndexError", "KeyError"]

def internalSignal (s : Int) : Option String :=
  ([(11, "SIGSEGV"), (10, "SIGBUS"), (6, "SIGABRT")].find? (·.1 == s)).map (·.2)

def etype (err : String) : String :=
  let head := pyStrip ((err.splitOn ":").headD "")
  let core := head.toList.filter fun c => c != '_' && c != '.'
  if !core.isEmpty && core.all (fun c => c.isAlphanum || c.toNat ≥ 128) then head else ""

def classify (err kb : String) (signal : Option Int) : String × String :=
  let text := pyLower err
  let et := etype err
  if signal.isNone && rejectionTypes.contains et then (REJECTION, et)
  else match rejectionDeny.find? (contains text ·) with
    | some t => (REJECTION, pyStrip t)
    | none => match signal with
      | some s => (internalSignal s.natAbs).map (INTERNAL, ·) |>.getD (UNKNOWN, "")
      | none => match internalAllow.find? (contains text ·) with
        | some t => (INTERNAL, t)
        | none => if kb != "" && contains text (pyLower kb) then (INTERNAL, pyLower kb) else (UNKNOWN, "")

/-! ## The rules -/

abbrev arr := jArr
def isFalse (j : Json) : Bool := j == .bool false

private def strictIntCmp (rel : Int → Int → Prop) [DecidableRel rel] (j : Json) (k : String) (lo : Int) : Bool :=
  (strictInt (get j k)).any fun r => decide (rel lo r)

private abbrev strictIntGe := strictIntCmp (· ≤ ·)
private abbrev strictIntGt := strictIntCmp (· < ·)
private def isFreshRepro (j : Json) : Bool := pyEq (get j "fresh") (.str "REPRODUCED")
private abbrev cTrue (l k : String) (j : Json) := (l, isTrue (get j k))
private abbrev cNot (l k : String) (j : Json) := (l, !truthy (get j k))
private abbrev cEq (l k v : String) (j : Json) := (l, pyEq (get j k) (.str v))
private abbrev cReps3 (j : Json) := ("3/3", strictIntGe j "reps" 3)
private abbrev cFresh (j : Json) := ("fresh", isFreshRepro j)

def gpuError (j : Json) : List (String × Bool) :=
  let kb := str (get j "kb_internal"); let errs := arr j "errors"
  let e1 := str (errs.headD .null); let c := classify e1 kb none
  [("internal", c.1 == INTERNAL),
   ("3/3", errs.length == 3 && errs.all fun | .str s => etype s == etype e1 && classify s kb none == c | _ => false),
   ("cpu", get? j "cpu_error" == some .null), cFresh j]

def deathClass : Json → String × String
  | .arr #[rc, .str tail] =>
    match strictInt rc with
    | some r => if r < 0 && r != -999 then classify tail "" (some (-r)) else (UNKNOWN, "")
    | none => (UNKNOWN, "")
  | _ => (UNKNOWN, "")

def lineBreak (c : Char) : Bool :=
  let n := c.toNat
  (10 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 30) || n == 0x85 || n == 0x2028 || n == 0x2029

def cpuReplayClean (rc tail : Json) : Bool :=
  strictInt rc == some (0 : Int) &&
    (((str tail).split lineBreak).toList.reverse.map (pyStrip ·.toString) |>.find? (startsWith · "{")).any fun l =>
      match JsonLax.parse l with | .ok (.obj o) => get (.obj o) "error" == .null | _ => false

def workerCrash (j : Json) : List (String × Bool) :=
  let gpu := arr j "gpu"; let cls := gpu.map deathClass
  let died := gpu.filter fun | .arr #[rc, _] => strictInt rc != some (0 : Int) | _ => true
  let tok := (cls.headD (UNKNOWN, "")).2
  [("3/3", died.length == 3 && cls.all fun c => c.1 == INTERNAL && c.2 == tok),
   ("cpu", cpuReplayClean (get (get j "cpu") "rc") (get (get j "cpu") "tail")),
   cNot "no hang" "hung" j]

def metamorphic (j : Json) : List (String × Bool) :=
  [cEq "exact relation" "relation_class" "exact" j,
   ("not a shape mismatch", !pyEq (get j "mismatch_kind") (.str "shape")),
   cReps3 j, cNot "finite inputs" "specials" j,
   ("cpu", pyEq (get j "cpu") (.str "holds") || (startsWith (str (get j "cpu")) "error" && truthy (get j "wrong"))),
   cFresh j]

def boundaryRows (j : Json) : List (String × Bool) :=
  let f := get j "fail"; let a := get j "again"
  let raised := (get? f "error").isSome; let e := str (get f "error")
  let cls (r : Json) := classify (str (get r "error")) "" none
  let fcls := if startsWith e "OverflowError" then REJECTION else (cls f).1
  let same := if raised then
      ((str (get a "error")).splitOn ":").headD "" == (e.splitOn ":").headD "" && cls a == cls f
    else truthy (get a "wrong") && pyEq (get a "first_diff") (get f "first_diff")
  [("wrong or internal", if raised then fcls == INTERNAL else truthy (get f "wrong")),
   ("again", same), ("control exact", truthy (get (get j "control") "ok")),
   ("cpu exact", truthy (get (get j "cpu") "ok"))]

def pastLimit (r : Json) (past : Bool) : Bool :=
  match strictInt (get r "max_row_offset"), strictInt (get r "limit") with
  | some m, some l => if past then decide (l < m) else decide (m ≤ l)
  | _, _ => false

def largeStride (j : Json) : List (String × Bool) :=
  let t := get j "trigger"; let c := get j "control"; let a := get j "again"
  [("trigger wrong", (get? t "error").isNone && isFalse (get t "gpu_ok")),
   ("past the limit", pastLimit t true), ("control below the limit", pastLimit c false),
   cTrue "control exact" "gpu_ok" c,
   ("cpu or copy exact", isTrue (get t "cpu_ok") || isTrue (get t "copy_ok")),
   ("wrong again", isFalse (get a "gpu_ok") && pyEq (get a "wrong_positions") (get t "wrong_positions")),
   ("landing", !isTrue (get j "landing") || isTrue (get (get j "same") "gpu_ok"))]

def largeTensor (j : Json) : List (String × Bool) :=
  let gpu := arr j "gpu"
  [("3/3", gpu.length == 3 && gpu.all isFalse), cTrue "cpu" "cpu" j]

/-! ### ggml outcomes (`targets/ggml_audit/classify.py`) -/

def differs (cmp tol : Json) : Bool :=
  if !truthy cmp then false
  else if (get? cmp "size_mismatch").isSome || truthy (get cmp "nan_mismatch") || truthy (get cmp "inf_mismatch") then true
  else
    let above (n : JsonNumber) := match tol with | .num t => cmpJsonNumber t n == .lt | _ => false
    match get cmp "nmse" with
    | .str _ => true | .num n => above n | .null => above 0
    | .bool b => above (if b then 1 else 0) | _ => false

private def rsKey (base : String) (rowset : Bool) : String :=
  if rowset then base ++ "_rowsorted" else base

private def cpuGuardsOk (x : Json) : Bool :=
  !truthy (get x "guard_cpu") && !truthy (get x "guard_cpuref")

def cpuConsistent (chk tol : Json) (rowset : Bool) : Option Bool :=
  if !truthy chk then none
  else match tol with
    | .num _ => some (!differs (get chk (rsKey "cpu_vs_cpuref" rowset)) tol && cpuGuardsOk chk)
    | _ => some false

def positive : Json → Bool
  | .num n => decide (0 < n.mantissa) | .bool b => b | _ => false

private def ggmlStatusTable : List (String × String) :=
  [("mtl_unsupported", "mtl-unsupported"), ("cpu_unsupported", "cpu-unsupported"),
   ("cpu_fail", "cpu-failure"), ("cpuref_fail", "cpu-failure")]

def ggmlKind (o : Json) : String :=
  let tol := get o "tol"; let rowset := isTrue (get o "rowset")
  let r := get o "result"; let phase := get o "phase"
  let is (j : Json) (s : String) := pyEq j (.str s)
  if truthy (get o "timed_out") then "timeout"
  else if r == .null then
    if is phase "build" then "invalid"
    else if is phase "cpu" || is phase "cpuref" then "cpu-failure"
    else if is phase "mtl" || is phase "compare" then
      if truthy (get o "abort_msg") then "abort"
      else if cpuConsistent (get o "cpu_check") tol rowset == some false then "cpu-inconsistent"
      else if !truthy (get o "crash_sig") && pyIn (get o "returncode") [.num (-9), .num (-15)] then "killed"
      else "crash"
    else "no-result"
  else
    let st := get r "status"
    match ggmlStatusTable.find? fun (s, _) => is st s with
    | some (_, k) => k
    | none =>
      if is st "mtl_fail" then
        if startsWith (str (get r "why")) "buffer allocation failed" then "alloc-failure" else "compute-error"
      else if !is st "ran" then "no-result"
      else
        let wrong := differs (get r (rsKey "mtl_vs_cpu" rowset)) tol
        if cpuConsistent r tol rowset != some true then "cpu-inconsistent"
        else if wrong && truthy (get r "cpu_unwritten") then "cpu-failure"
        else if wrong then "wrong"
        else if positive (get r "guard_mtl") && cpuGuardsOk r then "stray-write"
        else "ok"

def reported : List String := ["crash", "abort", "compute-error", "wrong", "stray-write"]

def ggmlLoc (o : Json) (k : String) : Json :=
  let r := get o "result"
  let stray := positive (get r "guard_mtl") && cpuGuardsOk r
  if k == "abort" || ((k == "invalid" || k == "cpu-failure") && r == .null) then
    Ggml.abortLoc (str (get o "abort_msg"))
  else if k == "compute-error" then
    match Ggml.kernelLoc ((arr o "logs").map str) with | .str "" => .str "graph_compute" | l => l
  else if k == "wrong" then .str ("wrong-output" ++ if stray then "+stray-write" else "")
  else if k == "stray-write" then .str "stray-write"
  else .str ""

def ggml (j : Json) : List (String × Bool) :=
  let m := get j "main"; let a := get j "again"; let k := ggmlKind m
  [("reported", reported.contains k && pyEq (get j "kind") (.str k)),
   ("same outcome again", ggmlKind a == k && (ggmlLoc a k == ggmlLoc m k || k == "crash")),
   ("control ok", !Ggml.largeOffset (str (get m "spec")) || ggmlKind (get j "control") == "ok")]

def harness (j : Json) : List (String × Bool) :=
  [cTrue "exact comparison" "exact" j, cNot "finite inputs" "specials" j, cReps3 j,
   cTrue "cpu" "cpu_ok" j, cFresh j]

def callOrder (j : Json) : List (String × Bool) :=
  [cNot "non-atomic" "atomic" j, cNot "finite inputs" "specials" j, cTrue "differs from solo" "differs" j,
   cReps3 j, cTrue "solo consistent" "solo_consistent" j, cTrue "cpu" "cpu_ok" j, cFresh j]

def nonInterference (j : Json) : List (String × Bool) :=
  [cTrue "exact inputs" "inputs_exact" j, cTrue "differs" "differs" j, cReps3 j,
   cTrue "A/B/A/B stable" "abab_stable" j, cFresh j]

def layoutReplay (j : Json) : List (String × Bool) :=
  [cTrue "exact op" "exact_op" j, cNot "finite inputs" "specials" j, cTrue "differs" "differs" j,
   cReps3 j, cTrue "A/B/A/B stable" "abab_stable" j, cFresh j]

def exactRandomInvariants : List String := ["range", "permutation", "zero-support", "same-seed"]

def randomInvariant (j : Json) : List (String × Bool) :=
  [("exact invariant", exactRandomInvariants.contains (str (get j "invariant"))),
   cTrue "violated" "violated" j, cReps3 j, cTrue "cpu" "cpu_ok" j, cFresh j]

def ggmlExact (j : Json) : List (String × Bool) :=
  [cTrue "exact op" "exact_op" j, cTrue "exact fill" "exact_fill" j,
   cTrue "cpu consistent" "cpu_consistent" j, ("exact diff", strictIntGt j "exact_diff" 0),
   cReps3 j, cFresh j]

def fusedDag (j : Json) : List (String × Bool) :=
  [cEq "fuzzcheck confirmed" "fuzzcheck" "confirmed" j, cEq "eager within" "eager" "within" j,
   cNot "no specials" "specials" j, cReps3 j, cFresh j]

def rules : List (String × (Json → List (String × Bool))) :=
  [("gpu-error", gpuError), ("worker-crash", workerCrash), ("metamorphic", metamorphic),
   ("boundary-rows", boundaryRows), ("large-stride", largeStride), ("large-tensor", largeTensor),
   ("ggml", ggml), ("fuzz", FuzzGate.rule), ("harness", harness), ("call-order", callOrder),
   ("non-interference", nonInterference), ("layout-replay", layoutReplay),
   ("random-invariant", randomInvariant), ("ggml-exact", ggmlExact), ("fused-dag", fusedDag),
   ("cross-framework", AIRLean.Verdict.CrossFrameworkGate.rule)]

def missing (p : String) (j : Json) : Option (List String) :=
  (rules.find? (·.1 == p)).map fun r => failing (r.2 j)

/-! ## Theorems -/

theorem confirmed_all {p : String} {j : Json} (h : missing p j = some []) :
    ∃ r ∈ rules, r.1 = p ∧ ∀ c ∈ r.2 j, c.2 = true := by
  obtain ⟨r, hf, hnil⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
  exact ⟨r, List.mem_of_find?_eq_some hf, hp, failing_nil hnil⟩

private theorem strictIntCmp_true {rel : Int → Int → Prop} [DecidableRel rel]
    {j : Json} {k : String} {lo : Int} (h : strictIntCmp rel j k lo = true) :
    ∃ r, strictInt (get j k) = some r ∧ rel lo r := by
  unfold strictIntCmp at h; cases hr : strictInt (get j k) <;> simp_all

local macro "prove_confirmed" h:ident "[" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    have h_all := failing_nil $h
    simp only [$rs,*, isFreshRepro, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h_all
    grind [strictIntCmp_true]))

theorem gpu_error_confirmed {j : Json} (h : failing (gpuError j) = []) :
    let e1 := str ((arr j "errors").headD .null)
    (classify e1 (str (get j "kb_internal")) none).1 = INTERNAL ∧ (arr j "errors").length = 3 ∧
      (get? j "cpu_error" == some .null) = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [gpuError]

theorem large_stride_confirmed {j : Json} (h : failing (largeStride j) = []) :
    isFalse (get (get j "trigger") "gpu_ok") = true ∧ pastLimit (get j "trigger") true = true ∧
      pastLimit (get j "control") false = true ∧ isTrue (get (get j "control") "gpu_ok") = true ∧
      isFalse (get (get j "again") "gpu_ok") = true := by
  prove_confirmed h [largeStride]

theorem large_tensor_confirmed {j : Json} (h : failing (largeTensor j) = []) :
    (arr j "gpu").length = 3 ∧ (∀ g ∈ arr j "gpu", isFalse g = true) ∧ isTrue (get j "cpu") = true := by
  prove_confirmed h [largeTensor]

theorem ggml_confirmed {j : Json} (h : failing (ggml j) = []) :
    ggmlKind (get j "main") ∈ reported ∧ ggmlKind (get j "again") = ggmlKind (get j "main") ∧
      (ggmlKind (get j "main") ≠ "crash" →
        (ggmlLoc (get j "again") (ggmlKind (get j "main")) == ggmlLoc (get j "main") (ggmlKind (get j "main"))) = true) ∧
      (Ggml.largeOffset (str (get (get j "main") "spec")) = true → ggmlKind (get j "control") = "ok") := by
  prove_confirmed h [ggml]

theorem harness_confirmed {j : Json} (h : failing (harness j) = []) :
    isTrue (get j "exact") = true ∧ (!truthy (get j "specials")) = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "cpu_ok") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [harness]

theorem call_order_confirmed {j : Json} (h : failing (callOrder j) = []) :
    (!truthy (get j "atomic")) = true ∧ (!truthy (get j "specials")) = true ∧
      isTrue (get j "differs") = true ∧ (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "solo_consistent") = true ∧ isTrue (get j "cpu_ok") = true ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [callOrder]

theorem non_interference_confirmed {j : Json} (h : failing (nonInterference j) = []) :
    isTrue (get j "inputs_exact") = true ∧ isTrue (get j "differs") = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "abab_stable") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [nonInterference]

theorem layout_replay_confirmed {j : Json} (h : failing (layoutReplay j) = []) :
    isTrue (get j "exact_op") = true ∧ (!truthy (get j "specials")) = true ∧
      isTrue (get j "differs") = true ∧ (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "abab_stable") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [layoutReplay]

theorem random_invariant_confirmed {j : Json} (h : failing (randomInvariant j) = []) :
    str (get j "invariant") ∈ exactRandomInvariants ∧ isTrue (get j "violated") = true ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      isTrue (get j "cpu_ok") = true ∧ pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [randomInvariant]

theorem ggml_exact_confirmed {j : Json} (h : failing (ggmlExact j) = []) :
    isTrue (get j "exact_op") = true ∧ isTrue (get j "exact_fill") = true ∧
      isTrue (get j "cpu_consistent") = true ∧ (∃ d, strictInt (get j "exact_diff") = some d ∧ 0 < d) ∧
      (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [ggmlExact]

theorem fused_dag_confirmed {j : Json} (h : failing (fusedDag j) = []) :
    pyEq (get j "fuzzcheck") (.str "confirmed") = true ∧ pyEq (get j "eager") (.str "within") = true ∧
      (!truthy (get j "specials")) = true ∧ (∃ r, strictInt (get j "reps") = some r ∧ 3 ≤ r) ∧
      pyEq (get j "fresh") (.str "REPRODUCED") = true := by
  prove_confirmed h [fusedDag]

end AIRLean.Verdict.Observed
