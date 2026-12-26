/-!
# Metal API misuse rules (`Cmd.ApiCheck` / `Cmd.HazardExtCmd`)

Runtime rules and trace types for `Cmd.ApiCheck`, `AIRLean.Api.ApiRulesCheck`, and
`AIRLean.Verdict.Guards`. The execution semantics (`UseAfterFree`, `Consistent`, `LStep`,
`Faithful`) and formal soundness proofs (`definite_sound`, `excluded_*`, `concurrent_sound`,
`residency_complete`, `aliasable_*`) live in the proof-only module `AIRLean.Api.ApiRulesProofs`
under the same `AIRLean.ApiRules` namespace so `airlean-bin` compiles only runtime code.
-/

namespace AIRLean.ApiRules

/-! ## Trace model (`hazard.Trace`, `apicheck.table`) -/

/-- A command buffer (`Trace.cbs` entry). `q = 0`: queue unknown. `sig`: it has a command that
can tell the program (or other GPU work) that its work before that command is done (A-OBS). -/
structure CB where
  q : Nat
  unretained : Bool
  commit : Option Nat
  enqueue : Option Nat
  host : Option Nat        -- the program saw it complete (`host_wait`)
  complete : Option Nat    -- the recorder's completion handler ran
  sig : Bool
  deriving DecidableEq, Repr

/-- Default values for a command buffer the trace has no line for. -/
def CB.unknown : CB := ⟨0, false, none, none, none, none, false⟩

/-- `Trace.queued`: the position in its queue, its explicit enqueue, else its commit. -/
def CB.queued (c : CB) : Option Nat :=
  match c.enqueue with
  | some k => some k
  | none => c.commit

/-- How a buffer or command allocator went away: freed (its dealloc), a Metal 4 command allocator
reset (`allocator_reset`), marked aliasable on a heap (`makeAliasable`), or made purgeable. -/
inductive How where
  | free | allocatorReset | aliasable | volatile | empty | other
  deriving DecidableEq, Repr

/-- Parse the recorded `how` string into `How`. -/
def How.ofString? : String → Option How
  | "free" => some .free
  | "allocator_reset" => some .allocatorReset
  | "aliasable" => some .aliasable
  | "volatile" => some .volatile
  | "empty" => some .empty
  | _ => none

/-- Whether `how` immediately destroys or reclaims the underlying memory on its own
(not deferred purging or standalone `makeAliasable` without overlapping heap reuse). -/
def How.isDestroy : How → Bool
  | .free | .allocatorReset => true
  | _ => false

/-- A command buffer that used the buffer, as the release event names it: its status read at
the release (-1: the object was gone), whether the recorder had seen it committed, whether a
command of it reads or writes the buffer (A-ACCESS; `apicheck.table` adds it), and (for
`how = .aliasable`) whether a distinct heap allocation with exact physical overlap
(grounded in `AIRLean.HeapAlias.aliasOverlap_exact_sound`) occurred before completion. -/
structure Pending where
  cb : Nat
  status : Int
  committed : Bool
  access : Bool
  aliasOverlapExact : Bool := false
  deriving DecidableEq, Repr

/-- A "release" event at position `n`. -/
structure Release where
  n : Nat
  uid : Nat
  how : How
  pending : List Pending
  deriving Repr

/-- An event signal (or another signalling command) in command buffer `cb`. -/
structure Signal where
  cb : Nat
  ev : Nat
  v : Nat

/-- A GPU event wait in command buffer `cb`. -/
structure Wait where
  cb : Nat
  ev : Nat
  v : Nat

/-- A host `setSignaledValue:` at position `n`. -/
structure HostSet where
  n : Nat
  ev : Nat
  v : Nat

/-- The events of one process image. The rules read `cbs` and `releases`; `signals`, `waits`
and `hostSets` are used only by the semantics (`Consistent`). -/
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

/-- A status read that does not say "not yet completed": Completed (4), Error (5), or -1. -/
def badStatus (s : Int) : Bool := decide (s < 0) || decide (4 ≤ s)

/-- `(cb, n)` of every such status read. -/
def badReads (t : Trace) : List (Nat × Nat) :=
  t.releases.flatMap fun r => (r.pending.filter fun p => badStatus p.status).map fun p => (p.cb, r.n)

/-- Command buffer `e` was seen done at or before `n`: by the program, by the recorder's
completion handler, or by a status read at a release. -/
def seenE (bads : List (Nat × Nat)) (n : Nat) (e : Nat × CB) : Bool :=
  atOrBefore e.2.host n || atOrBefore e.2.complete n || bads.any fun b => b.1 == e.1 && decide (b.2 ≤ n)

/-- Committed after position `n`. -/
def commitAfter (ci : CB) (n : Nat) : Bool :=
  match ci.commit with
  | some k => decide (n < k)
  | none => false

/-- The two may be on one queue. -/
def sameQ (a b : CB) : Bool := a.q == 0 || b.q == 0 || a.q == b.q

/-- `oi` may be queued behind `ci` (any queued one when `ci`'s position is not known). -/
def behind (ci oi : CB) : Bool :=
  sameQ ci oi && match oi.queued, ci.queued with
    | some k, some j => decide (j < k)
    | some _, none => true
    | none, _ => false

/-- Entry `e` is command buffer `c` or may be queued behind it. -/
def downE (c : Nat) (ci : CB) (e : Nat × CB) : Bool := e.1 == c || behind ci e.2

/-- What the program may have learnt before the free about `c`: a command buffer that is `c`
or behind it was seen done (`seen`), or signals and was committed before the free (`sig`). -/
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

/-- Whether release `r` on pending command buffer `p` immediately destroys/reclaims or
provably aliases the buffer's backing memory before completion:
* `r.how.isDestroy = true` (`free`, `allocator_reset`), or
* `r.how = .aliasable` with a proven exact overlapping heap allocation (`p.aliasOverlapExact = true`,
  grounded in `AIRLean.HeapAlias.aliasOverlap_exact_sound`).
Standalone `makeAliasable` (`p.aliasOverlapExact = false`) returns `false` and stays capped at
`SUSPECT` (zero false positives). -/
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

/-- The rule: DEFINITE for two known, different thread ids (the event alone already implies
two threads, by `concurrent_sound`); SUSPECT otherwise. -/
def concurrentTier (tid other : Nat) : Tier :=
  if tid ≠ 0 ∧ other ≠ 0 ∧ tid ≠ other then .definite else .suspect

/-- The selector words of the calls that can make a resource resident. -/
def resWords : List String := ["esidency", "useResource", "useHeap", "Allocation"]

def isInfix (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || isInfix p cs

def hasResWord (sel : String) : Bool := resWords.any fun w => isInfix w.toList sel.toList

/-- Why the residency information of a launch may be incomplete. `census`: `none` when the
image was recorded without it, else (complete, selectors of the unhooked calls). -/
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

/-- `apicheck.VALIDATION`: curated message substring, finding kind. -/
def validation : List (String × String) :=
  [("The following Metal object is being destroyed while still required to be alive by the " ++
    "command buffer", "use-after-free"),
   ("): missing Buffer binding at index ", "gpu-validation")]

/-- The kind of a curated message. -/
def kindOf (m : String) : Option String :=
  (validation.find? fun e => isInfix e.1.toList m.toList).map Prod.snd

theorem kindOf_sound {m k : String} (h : kindOf m = some k) :
    ∃ p, (p, k) ∈ validation ∧ isInfix p.toList m.toList = true := by
  unfold kindOf at h
  cases hf : validation.find? (fun e => isInfix e.1.toList m.toList) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; simp at h; subst h
    exact ⟨e.1, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

end AIRLean.ApiRules
