/-!
# Coverage claims rules (`AIRLean.Coverage.Rules`)
-/

namespace AIRLean.Coverage

inductive Sel where
  | chosen | filtered | unchanged
  deriving DecidableEq, Repr

structure Rep where
  how : String
  unsupported : String
  error : String
  ll : Bool
  own : Bool
  run : Nat
  total : Nat
  timeLimited : Bool
  exact : Bool
  deriving Repr

structure Fact where
  sel : Sel
  rep : Option Rep
  skipped : Bool
  replay : Option String
  deriving Repr

inductive Cls where
  | full | sampled | timeLimited | generated | represented | appleReplayed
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

def category (r : Rep) : String :=
  if r.how == appleCode then appleCode
  else if r.how == interrupted then interrupted
  else if r.how == budget then budget
  else if (if r.unsupported.isEmpty then r.error else r.unsupported).contains "tensor" then tensorOps
  else if r.unsupported.startsWith tooLarge then tooLarge
  else if !r.unsupported.isEmpty then "unsupported construct"
  else if !r.ll && r.how != "worker crashed" then "no AIR"
  else interpError

def ranCls (r : Rep) (skipped : Bool) : Cls :=
  if !r.own then .represented
  else if r.run < r.total then (if r.timeLimited then .timeLimited else .sampled)
  else if !r.exact || skipped then .generated
  else .full

def stopCls (r : Rep) (replay : Option String) : Cls :=
  if category r == appleCode then
    let g := replay.getD noReplay
    if g.isEmpty then .appleReplayed else .gap appleCode (some g)
  else .gap (category r) none

def classify (sem : Bool) (f : Fact) : Cls :=
  match f.sel, sem, f.rep with
  | .filtered, _, _ => .gap filtered none
  | .unchanged, _, _ => .gap unchanged none
  | .chosen, false, _ => .gap semOff none
  | .chosen, true, none => .gap interpError none
  | .chosen, true, some r =>
    if r.unsupported.isEmpty && r.error.isEmpty then ranCls r f.skipped else stopCls r f.replay

def Cls.reason? : Cls → Option String | .gap c _ => some c | _ => none
def Cls.replay? : Cls → Option String | .gap _ g => g | _ => none

/-! ## Counting -/

def bump (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: r => if k' = k then (k', n + 1) :: r else (k', n) :: bump k r

def tally : List String → List (String × Nat)
  | [] => []
  | x :: xs => bump x (tally xs)

def look (m : List (String × Nat)) (k : String) : Nat :=
  (m.find? (·.1 = k)).elim 0 Prod.snd

def total (m : List (String × Nat)) : Nat := (m.map (·.2)).sum

def indices (p : Cls → Bool) : List Cls → Nat → List Nat
  | [], _ => []
  | c :: cs, i => if p c then i :: indices p cs (i + 1) else indices p cs (i + 1)

structure Claims where
  launches : Nat
  full : Nat
  sampled : List Nat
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

def claims (sem : Bool) (fs : List Fact) : Claims := claimsOf (fs.map (classify sem))

def Claims.nothing (c : Claims) : Bool := total c.notAnalysed + c.appleReplayed == c.launches

def below (full launches num den : Nat) : Bool :=
  if launches = 0 then 0 < num else full * den < num * launches

end AIRLean.Coverage
