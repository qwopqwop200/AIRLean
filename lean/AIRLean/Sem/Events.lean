import AIRLean.Sem.Value

/-!
# Thread events

Events yielded by a single thread's evaluator (`AIRLean.Sem.Eval`) to the threadgroup scheduler.
-/

namespace AIRLean.Sem
open AIRLean.IR

inductive AtomicOp where
  | rmw (op : RmwOp) (ord : IR.Ordering)
  | cmpxchg (succ fail : IR.Ordering) (weak : Bool)
  | air (name : String)
  deriving Repr, Inhabited

inductive ThreadEvent where
  | barrier (simd : Bool) (args : Array Val) (prio line : Nat)
  | simd (op : String) (ty : Ty) (args : Array Val) (consts : Array Bool) (prio line : Nat)
  | load (ty : Ty) (ptr : Val) (align : Option Nat) (line : Nat)
  | store (ty : Ty) (v : Val) (ptr : Val) (align : Option Nat) (line : Nat)
  | call (name : String) (ty : Ty) (args : Array Val) (line : Nat)
  | atomic (op : AtomicOp) (ty : Ty) (ptr : Val) (vals : Array Val) (line : Nat)
  | fence (ord : Option IR.Ordering) (args : Array Val) (line : Nat)
  | done (ret : Option Val)
  | fault (f : Fault) (line : Nat)
  deriving Repr, Inhabited

end AIRLean.Sem
