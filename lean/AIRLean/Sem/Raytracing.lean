import Std.Data.HashSet
import AIRLean.Sem.Ops

/-!
# Raytracing unknown / taint model (Zero-FP)

Models Apple Metal raytracing intrinsics (`air.intersect.*`, `air.*_intersection_query.*`,
`air.get_null_intersection_function_table`) conservatively using AIRLean's taint/approximate
framework (`Sem.Shadow.Lvl.apx`, `TaintNIFull.ni`):

* Acceleration structures (`air.primitive_acceleration_structure`,
  `air.instance_acceleration_structure`) and intersection function tables
  (`air.intersection_function_table`) are bound as opaque 0-byte handles, mirroring
  `Sem.Texture`.
* Hardware triangle / bounding-box / curve intersection calls (`air.intersect.*` with a null
  intersection function table and null user payload pointer) return deterministic zero-filled
  placeholder values whose shadow is `Lvl.apx` (approximate/unknown). Any fault or branch
  depending on the intersection result is therefore tainted (`SUSPECT`, never a false-positive
  `DEFINITE`), while faults on independent addresses/paths remain `DEFINITE` and replay cleanly.
* Calls that pass a non-null custom intersection function table or non-null user payload pointer
  are conservatively rejected (`unsupported`) so unmodelled user intersection shader mutations
  can never cause false positives.
* `intersection_query` lifecycle intrinsics (`allocate`, `deallocate`, `reset`, `commit_*`,
  `abort`) run without side effects on caller memory; `next_intersection_query` returns `false`
  with `Lvl.apx` (terminating `while (q.next())` cleanly while tainting the loop body's may-write
  set via `Monitor.atBranch`), and `get_*_intersection_query` returns zero with `Lvl.apx`.
-/

namespace AIRLean.Sem.Raytracing
open AIRLean.IR AIRLean.Sem

private def hasSub (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Is `name` a Metal `intersection_query` intrinsic? -/
def isQueryIntrinsic (name : String) : Bool :=
  name.startsWith "air.allocate_intersection_query." ||
  name.startsWith "air.deallocate_intersection_query." ||
  name.startsWith "air.reset_intersection_query." ||
  name.startsWith "air.next_intersection_query." ||
  name.startsWith "air.abort_intersection_query." ||
  ((name.startsWith "air.commit_" || name.startsWith "air.get_") &&
    hasSub name "_intersection_query")

/-- Raytracing intrinsics that accept a shared acceleration-structure handle (yielded as `.call`
events by `Eval.step` and intercepted by `Finder.fnextCall` / `Replay.rgo`). -/
def isHandleCall (name : String) : Bool :=
  name.startsWith "air.intersect." ||
  name.startsWith "air.reset_intersection_query."

/-- Raytracing intrinsics with no shared-memory pointer operands (handled directly in `Ops.call`
via `rtOps`). -/
def isLocalCall (name : String) : Bool :=
  name == "air.get_null_intersection_function_table" ||
  (isQueryIntrinsic name && !name.startsWith "air.reset_intersection_query.")

/-- Local raytracing intrinsics whose return value is unknown/approximate (`Lvl.apx`). -/
def isLocalApprox (name : String) : Bool :=
  name.startsWith "air.allocate_intersection_query." ||
  name.startsWith "air.next_intersection_query." ||
  (name.startsWith "air.get_" && hasSub name "_intersection_query")

/-- All raytracing intrinsics whose return value is unknown/approximate (`Lvl.apx`). -/
def isApproxCall (name : String) : Bool :=
  name.startsWith "air.intersect." || isLocalApprox name

/-- Reject calls that pass a non-null pointer other than a known acceleration-structure handle
(e.g., a custom intersection function table or user payload buffer that could mutate memory). -/
def checkNoCustomIft (rtHandles : Std.HashSet Nat) (name : String) (args : Array Val) :
    Except String Unit := do
  for v in args do
    match v with
    | .ptr _ q =>
      if !(q.alloc == 0 && q.off == 0) && !rtHandles.contains q.alloc then
        throw s!"{name}: custom intersection function table or payload pointer is not modelled"
    | _ => pure ()

/-- Evaluate a local raytracing intrinsic (`isLocalCall`), wrapping `o : Ops P`. -/
def rtOps {P : Type} (zero : Ty → R Val) (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      if name == "air.get_null_intersection_function_table" then
        pure (some (.ptr 1 Ptr.null), m)
      else if name.startsWith "air.allocate_intersection_query." then
        pure (some (.ptr 0 Ptr.null), m)
      else if name.startsWith "air.deallocate_intersection_query." ||
              name.startsWith "air.abort_intersection_query." ||
              (name.startsWith "air.commit_" && hasSub name "_intersection_query") then
        if rty == .void then pure (none, m)
        else throw (.unsupported s!"{name}: non-void raytracing intrinsic")
      else if name.startsWith "air.next_intersection_query." then
        pure (some (.int 1 0), m)
      else if name.startsWith "air.get_" && hasSub name "_intersection_query" then
        if rty == .void then pure (none, m)
        else do pure (some (← zero rty), m)
      else o.call ctx name rty args m }

end AIRLean.Sem.Raytracing
