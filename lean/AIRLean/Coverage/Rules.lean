/-!
# The coverage claims of a run

Every analysis prints a coverage block (`docs/usage.md`): how many launches were
recorded (M), how many had every threadgroup analysed with exact inputs (N), and for every
other launch the first reason that applies. `lake exe airlean-bin coveragecheck` (`lean/Cmd/CoverageCheck.lean`)
computes the block from the facts Python gathers per launch (`airlean/lean/covcheck.py`): what the
filters chose, the interpreter report of the launch's signature, whether the recorder kept its
snapshots, and why stage A did not replay it. `classify`, `claims` and `below` are the only
form of these rules (the Python forms were removed); `analyze.coverage` gathers
the facts.

The theorems (`AIRLean.Coverage.Proofs`) are about these definitions: N counts exactly the
launches whose facts say every threadgroup ran with exact inputs, every launch is counted once,
every reason is kept with its exact count, and the fraction test is exact.
-/

namespace AIRLean.Coverage

/-- What the launch filters did with a launch. -/
inductive Sel where
  | chosen
  /-- left out by `--kernel`, `--skip-kernel`, the marks, `--max-per-kernel`, the caller -/
  | filtered
  /-- left out by `--changed-since` (its code is unchanged since the baseline) -/
  | unchanged
  deriving DecidableEq, Repr

/-- The interpreter report of a launch signature (`pipeline.DispatchReport`), as seen from one
launch with that signature. -/
structure Rep where
  how : String
  /-- the construct the interpreter stopped at; empty when none -/
  unsupported : String
  /-- the interpreter error; empty when none -/
  error : String
  /-- the report names an AIR file -/
  ll : Bool
  /-- the report is this launch's own run, not another launch of its signature -/
  own : Bool
  /-- threadgroups the interpreter ran -/
  run : Nat
  /-- threadgroups in this launch's grid -/
  total : Nat
  /-- the time limit or a thread's step budget stopped the run -/
  timeLimited : Bool
  /-- every input byte of the run was the recorded one -/
  exact : Bool
  deriving Repr

/-- What Python knows about one recorded launch. -/
structure Fact where
  sel : Sel
  /-- the report of the launch's signature; none when the interpreter returned none -/
  rep : Option Rep
  /-- the recorder kept no snapshots of this launch (dedupe, budget) -/
  skipped : Bool
  /-- for Apple code: why stage A did not replay the launch, `""` when it did; none when stage A
  has no entry for it -/
  replay : Option String
  deriving Repr

/-- The line of the coverage block a launch is counted on. -/
inductive Cls where
  | full
  | sampled
  | timeLimited
  | generated
  | represented
  | appleReplayed
  /-- not analysed, for `reason`; for Apple code also why stage A did not replay it -/
  | gap (reason : String) (replay : Option String)
  deriving DecidableEq, Repr

def appleCode : String := "Apple code"
def tensorOps : String := "tensor ops (OOB not checked)"
def tooLarge : String := "buffer too large"
def filtered : String := "filtered"
def unchanged : String := "code unchanged since the baseline"
def semOff : String := "interpreter off (--no-sem)"
def interpError : String := "interpreter error"
def interrupted : String := "interrupted"
def budget : String := "budget"
def noReplay : String := "no GPU replay"

/-- The reason category of a report that stopped (formerly Python's covcheck.category). -/
def category (r : Rep) : String :=
  if r.how == appleCode then appleCode
  else if r.how == interrupted then interrupted
  else if r.how == budget then budget
  else if (if r.unsupported.isEmpty then r.error else r.unsupported).contains "tensor" then tensorOps
  else if r.unsupported.startsWith tooLarge then tooLarge
  else if !r.unsupported.isEmpty then "unsupported construct"
  else if !r.ll && r.how != "worker crashed" then "no AIR"
  else interpError

/-- The class of a launch whose report has no stop and no error. -/
def ranCls (r : Rep) (skipped : Bool) : Cls :=
  if !r.own then .represented
  else if r.run < r.total then (if r.timeLimited then .timeLimited else .sampled)
  else if !r.exact || skipped then .generated
  else .full

/-- The class of a launch whose report stopped or failed: a gap, unless it is Apple code stage A
replayed (`replay` = `""`). -/
def stopCls (r : Rep) (replay : Option String) : Cls :=
  if category r == appleCode then
    (if (replay.getD noReplay).isEmpty then .appleReplayed
     else .gap appleCode (some (replay.getD noReplay)))
  else .gap (category r) none

/-- The class of a launch (formerly Python's covcheck.classify): the first that applies. `sem`: the interpreter ran. -/
def classify (sem : Bool) (f : Fact) : Cls :=
  match f.sel, sem, f.rep with
  | .filtered, _, _ => .gap filtered none
  | .unchanged, _, _ => .gap unchanged none
  | .chosen, false, _ => .gap semOff none
  | .chosen, true, none => .gap interpError none
  | .chosen, true, some r =>
    if r.unsupported.isEmpty && r.error.isEmpty then ranCls r f.skipped else stopCls r f.replay

/-- The reason of a gap. -/
def Cls.reason? : Cls → Option String
  | .gap c _ => some c
  | _ => none

/-- Why stage A did not replay an Apple launch that is a gap. -/
def Cls.replay? : Cls → Option String
  | .gap _ g => g
  | _ => none

/-! ## Counting -/

/-- `Counter[k] += 1` on an association list. -/
def bump (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: r => if k' = k then (k', n + 1) :: r else (k', n) :: bump k r

/-- `Counter(xs)`. -/
def tally : List String → List (String × Nat)
  | [] => []
  | x :: xs => bump x (tally xs)

/-- `counter[k]` (0 when absent). -/
def look (m : List (String × Nat)) (k : String) : Nat :=
  match m.find? (·.1 = k) with
  | some p => p.2
  | none => 0

/-- `sum(counter.values())`. -/
def total (m : List (String × Nat)) : Nat := (m.map (·.2)).sum

/-- The positions (from `i`) of the classes `p` holds for. -/
def indices (p : Cls → Bool) : List Cls → Nat → List Nat
  | [], _ => []
  | c :: cs, i => if p c then i :: indices p cs (i + 1) else indices p cs (i + 1)

/-- The coverage block's counts. -/
structure Claims where
  launches : Nat
  full : Nat
  /-- positions of the launches analysed on a sample of their threadgroups -/
  sampled : List Nat
  /-- positions of the launches cut by the time or step limit -/
  timeLimited : List Nat
  generated : Nat
  represented : Nat
  appleReplayed : Nat
  notAnalysed : List (String × Nat)
  appleNotReplayed : List (String × Nat)

def claimsOf (cs : List Cls) : Claims where
  launches := cs.length
  full := cs.count .full
  sampled := indices (· == .sampled) cs 0
  timeLimited := indices (· == .timeLimited) cs 0
  generated := cs.count .generated
  represented := cs.count .represented
  appleReplayed := cs.count .appleReplayed
  notAnalysed := tally (cs.filterMap Cls.reason?)
  appleNotReplayed := tally (cs.filterMap Cls.replay?)

/-- The coverage block of a run. -/
def claims (sem : Bool) (fs : List Fact) : Claims := claimsOf (fs.map (classify sem))

/-- No launch was analysed at all, not even on a sample of its threadgroups or as a represented
signature (`Coverage.none_analysed`, a reason for exit 3). -/
def Claims.nothing (c : Claims) : Bool :=
  total c.notAnalysed + c.appleReplayed == c.launches

/-- `--require-coverage num/den`: N/M is below num/den (N/M is 0 without launches). -/
def below (full launches num den : Nat) : Bool :=
  if launches = 0 then 0 < num else full * den < num * launches

end AIRLean.Coverage
