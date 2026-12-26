import Lean.Data.Json

namespace AIRLean.Prove.SpinDeadlock
open Lean (Json)

structure SpinEdge where
  waiterTg     : Nat
  waiterThread : Nat := 0
  waitPc       : Nat := 0
  flagLoc      : Nat
  releaserTg   : Nat
  maxRetries   : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

def SpinEdge.isUnbounded (e : SpinEdge) : Bool := e.maxRetries.isNone

structure SpinWaitGraph where
  numTgs       : Nat
  threadsPerTg : Nat := 1
  coResidency  : Nat
  edges        : List SpinEdge
  deriving Repr, DecidableEq, Inhabited

def allReleasersAtLeastB (g : SpinWaitGraph) (flagLoc threshold : Nat) : Bool :=
  g.edges.all fun e => if e.flagLoc == flagLoc then decide (threshold ≤ e.releaserTg) else true

def tgBlockedByLaterB (g : SpinWaitGraph) (k threshold : Nat) : Bool :=
  g.edges.any fun e => e.isUnbounded && e.waiterTg == k && allReleasersAtLeastB g e.flagLoc threshold

def checkObeWindowB (g : SpinWaitGraph) (startTg : Nat) : Bool :=
  let C := g.coResidency
  decide (1 ≤ C ∧ startTg + C ≤ g.numTgs) &&
  (List.range C).all fun offset => tgBlockedByLaterB g (startTg + offset) (startTg + C)

def checkObeDeadlockB (g : SpinWaitGraph) : Bool :=
  if g.coResidency == 0 || g.numTgs < g.coResidency then false
  else (List.range (g.numTgs - g.coResidency + 1)).any (checkObeWindowB g)

def findObeDeadlockWindow? (g : SpinWaitGraph) : Option Nat :=
  if g.coResidency == 0 || g.numTgs < g.coResidency then none
  else (List.range (g.numTgs - g.coResidency + 1)).find? (checkObeWindowB g)

def checkWaitCycleB (g : SpinWaitGraph) (cyc : List SpinEdge) : Bool :=
  if cyc.isEmpty then false
  else
    let len := cyc.length
    cyc.all (fun e => e.isUnbounded && g.edges.contains e && decide (e.waiterTg < g.numTgs)) &&
    (List.range len).all fun r => cyc[r]!.releaserTg == cyc[(r + 1) % len]!.waiterTg

def SpinEdge.toJson (e : SpinEdge) : Json :=
  Json.mkObj [("waiter_tg", .num e.waiterTg), ("waiter_thread", .num e.waiterThread),
    ("wait_pc", .num e.waitPc), ("flag_loc", .num e.flagLoc), ("releaser_tg", .num e.releaserTg),
    ("max_retries", match e.maxRetries with | none => .null | some k => .num k)]

def SpinWaitGraph.toJson (g : SpinWaitGraph) : Json :=
  Json.mkObj [("num_tgs", .num g.numTgs), ("threads_per_tg", .num g.threadsPerTg),
    ("co_residency", .num g.coResidency), ("obe_deadlock", .bool (checkObeDeadlockB g)),
    ("deadlock_window_start", match findObeDeadlockWindow? g with | none => .null | some i => .num i),
    ("edges", .arr (g.edges.toArray.map SpinEdge.toJson))]

end AIRLean.Prove.SpinDeadlock
