import AIRLean.Sem.Value

/-!
# Primitive operations the evaluator calls

`AIRLean.Sem.Eval` is generic over the integer (`Sem.Int`), float (`Sem.Float`), layout and
memory (`Sem.Layout`, `Sem.Mem`) modules: it calls them through the record `Ops σ`, where `σ`
is the memory state. The evaluator does the parts that are the same for every operation, so
that each `Ops` function sees one scalar lane of plain values:

* vectors are split into lanes (except `bitcast`, `gep`, memory and calls, which take whole
  values);
* a poison operand makes the lane's result poison; poison or undef in a divisor, a branch
  condition or an address is `Fault.poisonUse`;
* an undef operand is replaced by zero of its type (a deterministic choice) and the thread
  notes that it chose (`Eval.noteUndef`);
* so `ibin`, `icmp`, `fbin`, `fneg`, `fcmp` and the casts other than `bitcast` receive only
  `Val.int`, `Val.flt` or `Val.ptr` operands.

`approx` is asked once per instruction when the program is prepared (never on the hot path):
it says whether the instruction's result is only approximately known (transcendentals,
fast-math), which monitors treat as "not exact".
-/

namespace AIRLean.Sem
open AIRLean.IR

structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, BEq, Inhabited

/-- Where a thread sits in the dispatch: the values of the AIR builtin parameters. -/
structure ThreadCtx where
  /-- `threadgroup_position_in_grid` -/
  tg : Dim3
  /-- `thread_position_in_threadgroup` -/
  lid : Dim3
  /-- `threads_per_threadgroup` (this threadgroup's actual size) -/
  tsz : Dim3
  /-- `dispatch_threads_per_threadgroup` (the size the dispatch asked for) -/
  dispatchTsz : Dim3
  /-- `threadgroups_per_grid` -/
  tgs : Dim3
  /-- `threads_per_grid` -/
  grid : Dim3
  /-- `thread_index_in_threadgroup` -/
  tidx : Nat
  simdWidth : Nat := 32
  deriving Repr, Inhabited

namespace ThreadCtx

private def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The value of builtin `name` (`air.` prefix optional) at parameter type `ty` (an integer
or an integer vector: lane `k` is component `k`, scalars take `x`), as
`tests/sem_ref/machine.py` `Machine.builtin_value` computes it. -/
def builtin (c : ThreadCtx) (name : String) (ty : Ty) : R Val := do
  let nm := if name.startsWith "air." then (name.drop 4).toString else name
  let n := c.tsz.x * c.tsz.y * c.tsz.z
  let nd := c.dispatchTsz.x * c.dispatchTsz.y * c.dispatchTsz.z
  let w := c.simdWidth
  let pos : Dim3 := ⟨c.tg.x * c.dispatchTsz.x + c.lid.x, c.tg.y * c.dispatchTsz.y + c.lid.y,
    c.tg.z * c.dispatchTsz.z + c.lid.z⟩
  let v3 : Option Dim3 := match nm with
    | "thread_position_in_grid" => some pos
    | "thread_position_in_threadgroup" => some c.lid
    | "threadgroup_position_in_grid" => some c.tg
    | "threads_per_threadgroup" => some c.tsz
    | "dispatch_threads_per_threadgroup" => some c.dispatchTsz
    | "threadgroups_per_grid" => some c.tgs
    | "threads_per_grid" | "grid_size" => some c.grid
    | "grid_origin" => some ⟨0, 0, 0⟩
    | _ => none
  let sc : Option Nat := match nm with
    | "thread_index_in_threadgroup" => some c.tidx
    | "thread_index_in_simdgroup" => some (c.tidx % w)
    | "simdgroup_index_in_threadgroup" => some (c.tidx / w)
    | "simdgroups_per_threadgroup" => some (ceilDiv n w)
    | "dispatch_simdgroups_per_threadgroup" => some (ceilDiv nd w)
    | "threads_per_simdgroup" | "thread_execution_width" => some w
    | "thread_index_in_quadgroup" => some (c.tidx % 4)
    | "quadgroup_index_in_threadgroup" => some (c.tidx / 4)
    | "quadgroups_per_threadgroup" => some (ceilDiv n 4)
    | "dispatch_quadgroups_per_threadgroup" => some (ceilDiv nd 4)
    | _ => none
  let d ← match v3, sc with
    | some d, _ => pure d
    | none, some s => pure ⟨s, 0, 0⟩
    | none, none => throw (.unsupported s!"builtin {name}")
  let lane (w : Nat) (k : Nat) : Val :=
    .int w ((UInt64.ofNat (match k with | 0 => d.x | 1 => d.y | _ => d.z)) &&& mask w)
  match ty with
  | .int w => if 1 ≤ w ∧ w ≤ 64 then pure (lane w 0) else throw (.unsupported s!"builtin {name} type")
  | .vec n (.int w) =>
    if n ≤ 3 ∧ 1 ≤ w ∧ w ≤ 64 then pure (.vec ((List.range n).map (lane w)).toArray)
    else throw (.unsupported s!"builtin {name} type")
  | _ => throw (.unsupported s!"builtin {name} type")

end ThreadCtx

/-- The primitives of the evaluator; `σ` is the memory state (thread-private, threadgroup,
device and constant memory together). Scalar functions get the lane type `ty` (an `int`,
`float` or `ptr` type, never a vector). -/
structure Ops (σ : Type) where
  /-- `add sub mul sdiv udiv srem urem shl lshr ashr and or xor` with flags
  `nsw nuw exact`. Poison for a flag violation or an oversized shift; `Fault.divByZero`,
  `Fault.divOverflow` for division. -/
  ibin : BinOp → Flags → Ty → Val → Val → R Val
  /-- Integer comparison; the result is `Val.int 1 _`. -/
  icmp : ICmp → Ty → Val → Val → R Val
  /-- `fadd fsub fmul fdiv frem` with fast-math flags, on format `k`. -/
  fbin : BinOp → Flags → FKind → Val → Val → R Val
  fneg : Flags → FKind → Val → R Val
  /-- Float comparison; the result is `Val.int 1 _`. -/
  fcmp : FCmp → Flags → FKind → Val → Val → R Val
  /-- `zext sext trunc` from lane type `src` to lane type `dst`. -/
  icast : CastOp → Ty → Ty → Val → R Val
  /-- `fpext fptrunc fptosi fptoui sitofp uitofp` (poison when `fptosi`/`fptoui` is out of
  range). -/
  fcast : CastOp → Flags → Ty → Ty → Val → R Val
  /-- `ptrtoint inttoptr addrspacecast` on one lane. -/
  pcast : CastOp → Ty → Ty → Val → R Val
  /-- `bitcast` of a whole value between two non-pointer types of the same size (vectors
  included, e.g. `<2 x half>` to `i32`). Undef lanes are already zero, but vector lanes may be
  poison (a whole-poison scalar never gets here). Pointer-to-pointer bitcasts never get here:
  they keep the value. -/
  bitcast : Ty → Ty → Val → R Val
  /-- `icmp` on two pointers (one lane). -/
  pcmp : ICmp → Val → Val → R Val
  /-- `getelementptr srcTy, base, idx...` with flags (`inbounds`): the base and indices have
  no poison or undef lanes. -/
  gep : Ty → Flags → Val → Array Val → R Val
  /-- `alloca ty, count, align` in thread-private memory: the new memory and the pointer. -/
  alloca : σ → Ty → Nat → Option Nat → R (σ × Val)
  /-- The end of an alloca's lifetime (its function returned): later accesses are
  `Fault.dead`. -/
  free : σ → Val → σ
  /-- `load ty, ptr, align` (the pointer is a `Val.ptr`). -/
  load : σ → Ty → Val → Option Nat → R Val
  /-- `store ty v, ptr, align`; `v` is passed as it is (it may hold poison or undef). -/
  store : σ → Ty → Val → Val → Option Nat → R σ
  /-- A call of a declared (not defined) function that is not a barrier, SIMD collective,
  atomic or fence: `air.*` and `llvm.*` intrinsics. Arguments are passed as they are. The
  result is `none` for `void`. -/
  call : ThreadCtx → String → Ty → Array Val → σ → R (Option Val × σ)
  /-- Is this instruction's result only approximately known (asked once per instruction when
  the program is prepared)? -/
  approx : Instr → Bool

end AIRLean.Sem
