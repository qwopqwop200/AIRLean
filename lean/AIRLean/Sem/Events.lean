import AIRLean.Sem.Value

/-!
# Thread events

What a single thread's evaluator (`AIRLean.Sem.Eval`) hands to the threadgroup scheduler. The
evaluator runs a thread until it reaches something that involves other threads or shared
ordering (a barrier, a SIMD-group collective, an atomic, a fence), returns, faults or runs out
of steps. With `Prog.yieldShared` it also stops at every access to shared memory (address
spaces other than 0: device, constant, threadgroup), so that its own memory state is
thread-private. The scheduler answers an event with `Eval.resume` (the value the instruction
produces, if any).

`prio` orders call sites as `Machine.run_tg` does (`(reverse post-order index of the block,
line)`), encoded as `rpo * 2^32 + line` (`Eval.prioOf`).
-/

namespace AIRLean.Sem
open AIRLean.IR

/-- What an atomic instruction or call does. -/
inductive AtomicOp where
  /-- LLVM `atomicrmw op ptr, v ord`: `vals = #[v]`; the answer is the old value. -/
  | rmw (op : RmwOp) (ord : IR.Ordering)
  /-- LLVM `cmpxchg ptr, cmp, new succ fail`: `vals = #[cmp, new]`; the answer is the
  `{ old, success }` aggregate. -/
  | cmpxchg (succ fail : IR.Ordering) (weak : Bool)
  /-- An `air.atomic.<space>.<op>...` call, by name. `vals` holds every argument after the
  pointer as AIR lays them out (value or expected pointer, desired value, memory order, scope,
  memory flags, volatile); the scheduler decodes them. The answer is the call's result, if any. -/
  | air (name : String)
  deriving Repr, Inhabited

inductive ThreadEvent where
  /-- `air.wg.barrier(flags, scope)` (`simd = false`) or `air.simdgroup.barrier(...)`
  (`simd = true`), with the call's arguments. No answer. -/
  | barrier (simd : Bool) (args : Array Val) (prio line : Nat)
  /-- A SIMD-group or quad-group collective (`air.simd_*`, `air.quad_*`), by callee name, with
  its result type and this lane's arguments; `consts[i]` says argument `i` is a constant of the
  program (the same in every lane). The answer is this lane's result. -/
  | simd (op : String) (ty : Ty) (args : Array Val) (consts : Array Bool) (prio line : Nat)
  /-- `load ty, ptr, align` of shared memory (`ptr` a `Val.ptr` of address space 1, 2 or 3).
  The answer is the loaded value. -/
  | load (ty : Ty) (ptr : Val) (align : Option Nat) (line : Nat)
  /-- `store ty v, ptr, align` to shared memory (`v` may hold poison or undef). No answer. -/
  | store (ty : Ty) (v : Val) (ptr : Val) (align : Option Nat) (line : Nat)
  /-- A call of a declared function (not a barrier, collective, atomic or fence) with a
  shared-memory pointer among its arguments (`llvm.memcpy`, `llvm.memset`, ...). The answer is
  the call's result, if any. -/
  | call (name : String) (ty : Ty) (args : Array Val) (line : Nat)
  /-- An atomic on memory `ptr` (never poison or undef: that is a fault). `ty` is the
  instruction's result type. -/
  | atomic (op : AtomicOp) (ty : Ty) (ptr : Val) (vals : Array Val) (line : Nat)
  /-- LLVM `fence ord` (`args` empty) or `air.atomic.fence(flags, order, scope)` (`ord` none,
  the scheduler decodes `args`). No answer. -/
  | fence (ord : Option IR.Ordering) (args : Array Val) (line : Nat)
  /-- The thread's entry function returned. -/
  | done (ret : Option Val)
  /-- The thread stopped at a fault at `line`. `Fault.budget` when the step budget ran out. -/
  | fault (f : Fault) (line : Nat)
  deriving Repr, Inhabited

end AIRLean.Sem
