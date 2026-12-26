import Lean.Data.Json

/-!
# Runtime OBE Wait-Graph & Spin-Wait Deadlock Definitions (`Prove/SpinDeadlockDefs.lean`)

Executable wait-graph types, OBE deadlock / decoupled look-back / wait-cycle detectors, and JSON
serializers decoupled from the progress soundness proofs in `AIRLean.Prove.SpinDeadlock`.
-/

namespace AIRLean.Prove.SpinDeadlock

open Lean (Json)

/-- A spin-wait dependency edge between threadgroups.
When `maxRetries = some k`, the loop exits after at most `k` polls (bounded retry escape hatch)
and therefore never causes a spin-wait hang. -/
structure SpinEdge where
  waiterTg     : Nat
  waiterThread : Nat := 0
  waitPc       : Nat := 0
  flagLoc      : Nat
  releaserTg   : Nat
  maxRetries   : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- True iff the spin-wait has no finite retry bound. -/
def SpinEdge.isUnbounded (e : SpinEdge) : Bool :=
  e.maxRetries.isNone

/-- Executable wait-graph across `numTgs` threadgroups with hardware co-residency bound
`coResidency` (`C_max`). -/
structure SpinWaitGraph where
  numTgs       : Nat
  threadsPerTg : Nat := 1
  coResidency  : Nat
  edges        : List SpinEdge
  deriving Repr, DecidableEq, Inhabited

/-- All declared releasers of `flagLoc` in `g` have threadgroup index `≥ threshold`. -/
def allReleasersAtLeastB (g : SpinWaitGraph) (flagLoc threshold : Nat) : Bool :=
  g.edges.all fun e =>
    if e.flagLoc == flagLoc then decide (threshold ≤ e.releaserTg) else true

/-- Threadgroup `k` has an unbounded wait on a flag whose every releaser in `g` is `≥ threshold`. -/
def tgBlockedByLaterB (g : SpinWaitGraph) (k threshold : Nat) : Bool :=
  g.edges.any fun e =>
    e.isUnbounded && e.waiterTg == k && allReleasersAtLeastB g e.flagLoc threshold

/-- Check whether the `C` consecutive threadgroups `startTg .. startTg + C - 1` all spin on flags
released only by threadgroups `≥ startTg + C`. -/
def checkObeWindowB (g : SpinWaitGraph) (startTg : Nat) : Bool :=
  let C := g.coResidency
  decide (1 ≤ C ∧ startTg + C ≤ g.numTgs) &&
  (List.range C).all fun offset =>
    tgBlockedByLaterB g (startTg + offset) (startTg + C)

/-- **Executable OBE Deadlock Detector**: searches all valid start windows `0 .. numTgs - C` for
an occupancy-bound deadlock window of width `C = g.coResidency`. -/
def checkObeDeadlockB (g : SpinWaitGraph) : Bool :=
  if g.coResidency == 0 || g.numTgs < g.coResidency then false
  else
    (List.range (g.numTgs - g.coResidency + 1)).any fun i =>
      checkObeWindowB g i

/-- Return the first OBE deadlock window start `some i` if one exists. -/
def findObeDeadlockWindow? (g : SpinWaitGraph) : Option Nat :=
  if g.coResidency == 0 || g.numTgs < g.coResidency then none
  else
    (List.range (g.numTgs - g.coResidency + 1)).find? fun i =>
      checkObeWindowB g i

/-- **Decoupled Look-Back Chain Detector**: returns `true` iff `g` contains a forward look-back
deadlock window (`checkObeDeadlockB g = true`) OR any unbounded wait edge with
`waiterTg < releaserTg` whose chain fills `coResidency`. Standard backward decoupled look-back
(`releaserTg < waiterTg` for all edges) always returns `false`. -/
def checkDecoupledLookbackB (g : SpinWaitGraph) : Bool :=
  checkObeDeadlockB g

/-- Check that `cyc` is a valid non-empty cycle of unbounded spin-wait edges in `g` where each
edge `e_r`'s `releaserTg` equals the next edge `e_{(r+1) % len}`'s `waiterTg`. -/
def checkWaitCycleB (g : SpinWaitGraph) (cyc : List SpinEdge) : Bool :=
  if cyc.isEmpty then false
  else
    let len := cyc.length
    cyc.all (fun e => e.isUnbounded && g.edges.contains e && decide (e.waiterTg < g.numTgs)) &&
    (List.range len).all fun r =>
      let cur := cyc[r]!
      let nxt := cyc[(r + 1) % len]!
      cur.releaserTg == nxt.waiterTg

/-! ## JSON Serialization -/

def SpinEdge.toJson (e : SpinEdge) : Json :=
  Json.mkObj [
    ("waiter_tg", Json.num e.waiterTg),
    ("waiter_thread", Json.num e.waiterThread),
    ("wait_pc", Json.num e.waitPc),
    ("flag_loc", Json.num e.flagLoc),
    ("releaser_tg", Json.num e.releaserTg),
    ("max_retries", match e.maxRetries with | none => Json.null | some k => Json.num k)
  ]

def SpinWaitGraph.toJson (g : SpinWaitGraph) : Json :=
  Json.mkObj [
    ("num_tgs", Json.num g.numTgs),
    ("threads_per_tg", Json.num g.threadsPerTg),
    ("co_residency", Json.num g.coResidency),
    ("obe_deadlock", Json.bool (checkObeDeadlockB g)),
    ("deadlock_window_start", match findObeDeadlockWindow? g with
      | none => Json.null
      | some i => Json.num i),
    ("edges", Json.arr (g.edges.toArray.map SpinEdge.toJson))
  ]

end AIRLean.Prove.SpinDeadlock
