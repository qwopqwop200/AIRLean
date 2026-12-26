import Std.Data.HashSet
import AIRLean.Sem.Ops

/-! Raytracing unknown / taint model (Zero-FP). -/

namespace AIRLean.Sem.Raytracing
open AIRLean.IR AIRLean.Sem

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
private def isGetQuery (n : String) : Bool := n.startsWith "air.get_" && hasSub n "_intersection_query"
private def isVoidQuery (n : String) : Bool :=
  n.startsWith "air.deallocate_intersection_query." || n.startsWith "air.abort_intersection_query." ||
  (n.startsWith "air.commit_" && hasSub n "_intersection_query")

def isHandleCall (name : String) : Bool :=
  name.startsWith "air.intersect." || name.startsWith "air.reset_intersection_query."

def isLocalApprox (name : String) : Bool :=
  name.startsWith "air.allocate_intersection_query." || name.startsWith "air.next_intersection_query." ||
  isGetQuery name

def isApproxCall (name : String) : Bool := name.startsWith "air.intersect." || isLocalApprox name

def checkNoCustomIft (rtHandles : Std.HashSet Nat) (name : String) (args : Array Val) : Except String Unit := do
  for v in args do
    if let .ptr _ q := v then
      if !(q.alloc == 0 && q.off == 0) && !rtHandles.contains q.alloc then
        throw s!"{name}: custom intersection function table or payload pointer is not modelled"

def rtOps {P : Type} (zero : Ty → R Val) (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m =>
      if name == "air.get_null_intersection_function_table" then pure (some (.ptr 1 Ptr.null), m)
      else if name.startsWith "air.allocate_intersection_query." then pure (some (.ptr 0 Ptr.null), m)
      else if isVoidQuery name then
        if rty == .void then pure (none, m) else throw (.unsupported s!"{name}: non-void raytracing intrinsic")
      else if name.startsWith "air.next_intersection_query." then pure (some (.int 1 0), m)
      else if isGetQuery name then
        if rty == .void then pure (none, m) else do pure (some (← zero rty), m)
      else o.call ctx name rty args m }

end AIRLean.Sem.Raytracing
