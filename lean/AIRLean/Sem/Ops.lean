import AIRLean.Sem.Value

/-!
# Primitive operations the evaluator calls

Generic scalar-lane interface `Ops σ` used by `AIRLean.Sem.Eval`, plus `Dim3` and `ThreadCtx`.
-/

namespace AIRLean.Sem
open AIRLean.IR

structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, BEq, Inhabited

structure ThreadCtx where
  tg : Dim3
  lid : Dim3
  tsz : Dim3
  dispatchTsz : Dim3
  tgs : Dim3
  grid : Dim3
  tidx : Nat
  simdWidth : Nat := 32
  deriving Repr, Inhabited

namespace ThreadCtx

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def builtin (c : ThreadCtx) (name : String) (ty : Ty) : R Val := do
  let nm := if name.startsWith "air." then (name.drop 4).toString else name
  let n := c.tsz.x * c.tsz.y * c.tsz.z
  let nd := c.dispatchTsz.x * c.dispatchTsz.y * c.dispatchTsz.z
  let w := c.simdWidth
  let pos : Dim3 := ⟨c.tg.x * c.dispatchTsz.x + c.lid.x, c.tg.y * c.dispatchTsz.y + c.lid.y,
    c.tg.z * c.dispatchTsz.z + c.lid.z⟩
  let d ← match nm with
    | "thread_position_in_grid" => pure pos
    | "thread_position_in_threadgroup" => pure c.lid
    | "threadgroup_position_in_grid" => pure c.tg
    | "threads_per_threadgroup" => pure c.tsz
    | "dispatch_threads_per_threadgroup" => pure c.dispatchTsz
    | "threadgroups_per_grid" => pure c.tgs
    | "threads_per_grid" | "grid_size" => pure c.grid
    | "grid_origin" => pure ⟨0, 0, 0⟩
    | "thread_index_in_threadgroup" => pure ⟨c.tidx, 0, 0⟩
    | "thread_index_in_simdgroup" => pure ⟨c.tidx % w, 0, 0⟩
    | "simdgroup_index_in_threadgroup" => pure ⟨c.tidx / w, 0, 0⟩
    | "simdgroups_per_threadgroup" => pure ⟨ceilDiv n w, 0, 0⟩
    | "dispatch_simdgroups_per_threadgroup" => pure ⟨ceilDiv nd w, 0, 0⟩
    | "threads_per_simdgroup" | "thread_execution_width" => pure ⟨w, 0, 0⟩
    | "thread_index_in_quadgroup" => pure ⟨c.tidx % 4, 0, 0⟩
    | "quadgroup_index_in_threadgroup" => pure ⟨c.tidx / 4, 0, 0⟩
    | "quadgroups_per_threadgroup" => pure ⟨ceilDiv n 4, 0, 0⟩
    | "dispatch_quadgroups_per_threadgroup" => pure ⟨ceilDiv nd 4, 0, 0⟩
    | _ => throw (.unsupported s!"builtin {name}")
  let lane (w k : Nat) : Val :=
    .int w ((UInt64.ofNat (match k with | 0 => d.x | 1 => d.y | _ => d.z)) &&& mask w)
  match ty with
  | .int w => if 1 ≤ w ∧ w ≤ 64 then pure (lane w 0) else throw (.unsupported s!"builtin {name} type")
  | .vec n (.int w) =>
    if n ≤ 3 ∧ 1 ≤ w ∧ w ≤ 64 then pure (.vec ((List.range n).map (lane w)).toArray)
    else throw (.unsupported s!"builtin {name} type")
  | _ => throw (.unsupported s!"builtin {name} type")

end ThreadCtx

structure Ops (σ : Type) where
  ibin : BinOp → Flags → Ty → Val → Val → R Val
  icmp : ICmp → Ty → Val → Val → R Val
  fbin : BinOp → Flags → FKind → Val → Val → R Val
  fneg : Flags → FKind → Val → R Val
  fcmp : FCmp → Flags → FKind → Val → Val → R Val
  icast : CastOp → Ty → Ty → Val → R Val
  fcast : CastOp → Flags → Ty → Ty → Val → R Val
  pcast : CastOp → Ty → Ty → Val → R Val
  bitcast : Ty → Ty → Val → R Val
  pcmp : ICmp → Val → Val → R Val
  gep : Ty → Flags → Val → Array Val → R Val
  alloca : σ → Ty → Nat → Option Nat → R (σ × Val)
  free : σ → Val → σ
  load : σ → Ty → Val → Option Nat → R Val
  store : σ → Ty → Val → Val → Option Nat → R σ
  call : ThreadCtx → String → Ty → Array Val → σ → R (Option Val × σ)
  approx : Instr → Bool

end AIRLean.Sem
