/-!
# Metal API misuse rules (`Cmd.ApiCheck` / `Cmd.HazardExtCmd`)

Runtime rules and trace types for `Cmd.ApiCheck`, `AIRLean.Api.ApiRulesCheck`, and
`AIRLean.Verdict.Guards`. Formal semantics and soundness proofs live in the proof-only
module `AIRLean.Api.ApiRulesProofs` under the same `AIRLean.ApiRules` namespace.
-/

namespace AIRLean.ApiRules

/-! ## Trace model (`hazard.Trace`, `apicheck.table`) -/

structure CB where
  q : Nat
  unretained : Bool
  commit : Option Nat
  enqueue : Option Nat
  host : Option Nat
  complete : Option Nat
  sig : Bool
  deriving DecidableEq, Repr

def CB.unknown : CB := ⟨0, false, none, none, none, none, false⟩

def CB.queued (c : CB) : Option Nat := c.enqueue.orElse fun _ => c.commit

inductive How where
  | free | allocatorReset | aliasable | volatile | empty | other
  deriving DecidableEq, Repr

def How.ofString? : String → Option How
  | "free" => some .free | "allocator_reset" => some .allocatorReset
  | "aliasable" => some .aliasable | "volatile" => some .volatile
  | "empty" => some .empty | _ => none

def How.isDestroy : How → Bool
  | .free | .allocatorReset => true
  | _ => false

structure Pending where
  cb : Nat
  status : Int
  committed : Bool
  access : Bool
  aliasOverlapExact : Bool := false
  deriving DecidableEq, Repr

structure Release where
  n : Nat
  uid : Nat
  how : How
  pending : List Pending
  deriving Repr

structure Signal where
  cb : Nat
  ev : Nat
  v : Nat

structure Wait where
  cb : Nat
  ev : Nat
  v : Nat

structure HostSet where
  n : Nat
  ev : Nat
  v : Nat

structure Trace where
  cbs : List (Nat × CB)
  releases : List Release
  signals : List Signal := []
  waits : List Wait := []
  hostSets : List HostSet := []

def Trace.cb (t : Trace) (c : Nat) : Option CB := t.cbs.lookup c

/-! ## The use-after-free rule -/

def atOrBefore : Option Nat → Nat → Bool
  | some m, n => decide (m ≤ n)
  | none, _ => false

def badStatus (s : Int) : Bool := decide (s < 0) || decide (4 ≤ s)

def badReads (t : Trace) : List (Nat × Nat) :=
  t.releases.flatMap fun r => (r.pending.filter fun p => badStatus p.status).map fun p => (p.cb, r.n)

def seenE (bads : List (Nat × Nat)) (n : Nat) (e : Nat × CB) : Bool :=
  atOrBefore e.2.host n || atOrBefore e.2.complete n || bads.any fun b => b.1 == e.1 && decide (b.2 ≤ n)

def commitAfter (ci : CB) (n : Nat) : Bool :=
  match ci.commit with | some k => decide (n < k) | none => false

def sameQ (a b : CB) : Bool := a.q == 0 || b.q == 0 || a.q == b.q

def behind (ci oi : CB) : Bool :=
  sameQ ci oi && match oi.queued, ci.queued with
    | some k, some j => decide (j < k)
    | some _, none => true
    | none, _ => false

def downE (c : Nat) (ci : CB) (e : Nat × CB) : Bool := e.1 == c || behind ci e.2

structure Flags where
  seen : Bool
  sig : Bool
  deriving DecidableEq, Repr

def flags (t : Trace) (bads : List (Nat × Nat)) (c : Nat) (ci : CB) (n : Nat) : Flags :=
  ⟨t.cbs.any fun e => downE c ci e && seenE bads n e,
   t.cbs.any fun e => downE c ci e && e.2.sig && !commitAfter e.2 n⟩

inductive Tier where
  | none | suspect | definite
  deriving DecidableEq, Repr

def reclaims (r : Release) (p : Pending) : Bool :=
  r.how.isDestroy || (r.how == .aliasable && p.aliasOverlapExact)

/-- The rule for one command buffer of a release (`bads := badReads t`, computed once). -/
def uafTier (t : Trace) (bads : List (Nat × Nat)) (r : Release) (p : Pending) : Tier × Flags :=
  let ci := (t.cb p.cb).getD CB.unknown
  let f := flags t bads p.cb ci r.n
  if !(p.committed || ci.commit.isSome) || badStatus p.status then (.none, f)
  else if !reclaims r p then (.suspect, f)
  else if r.how.isDestroy && !ci.unretained then (.none, f)
  else if (t.cb p.cb).isSome && p.access && (commitAfter ci r.n || !(f.seen || f.sig)) then (.definite, f)
  else (.suspect, f)

/-! ## api-concurrent-use & Residency rules -/

def concurrentTier (tid other : Nat) : Tier :=
  if tid ≠ 0 ∧ other ≠ 0 ∧ tid ≠ other then .definite else .suspect

def resWords : List String := ["esidency", "useResource", "useHeap", "Allocation"]

def isInfix (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || isInfix p cs

def hasResWord (sel : String) : Bool := resWords.any fun w => isInfix w.toList sel.toList

inductive ResWhy where
  | complete | noCensus | incomplete | unhooked (idx : List Nat) | late
  deriving DecidableEq, Repr

def resWhy (census : Option (Bool × List String)) (late : Bool) : ResWhy :=
  match census with
  | none => .noCensus
  | some (false, _) => .incomplete
  | some (true, sels) =>
    if sels.any hasResWord then
      .unhooked ((List.range sels.length).filter fun i => hasResWord (sels.getD i ""))
    else if late then .late else .complete

/-! ## API validation (`apicheck.check_validation`) -/

def validation : List (String × String) :=
  [("The following Metal object is being destroyed while still required to be alive by the " ++
    "command buffer", "use-after-free"),
   ("): missing Buffer binding at index ", "gpu-validation")]

def kindOf (m : String) : Option String :=
  (validation.find? fun e => isInfix e.1.toList m.toList).map Prod.snd

end AIRLean.ApiRules
