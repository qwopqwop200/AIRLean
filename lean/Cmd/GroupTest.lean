import Std.Data.HashMap
import AIRLean.Sem.Group
import AIRLean.Sem.GroupEval

namespace AIRLean.Cmd.GroupTest

/-!
`lake exe airlean-test grouptest`: tests of the threadgroup scheduler (`AIRLean.Sem.Group`) with stub threads,
driven by `tests/lean/test_lean_group.py`.

* `grouptest check`: runs the scenarios below, one line `ok NAME` or `FAIL NAME: why` each.
* `grouptest table NAME`: prints the access table of scenario `NAME` (`accesscheck`'s input).
* `grouptest eval`: evaluator threads (`AIRLean.Sem.GroupEval`) on hand-built IR programs with
  stub primitives, `ok NAME` / `FAIL NAME: why` per case; `grouptest table eval-NAME` prints
  the access table of case `NAME`.
* `grouptest coll`: reads collectives from stdin, one per line, and prints each lane's result
  (the differential test against `intrinsics._collective_impl`). Line:
  `KIND QUAD W SIGNED INCL CONSTFILL MASK NARGS v...`, `KIND` a `CollKind` name, `MASK` the
  active lanes (bit per lane), then `NARGS` operands of each active lane in lane order
  (unsigned `W`-bit integers). Output: per lane `-` (inactive), `v` or `v!` (read from an
  inactive lane), space separated; `approx` for an approximate result; `err` for a fault.
-/

open AIRLean.Sem AIRLean.Sem.Group AIRLean.IR

/-! ## Stub threads and memory -/

/-- A stub thread: a program written as a Lean term. -/
inductive Prog where
  | load (l : Loc) (n : Nat) (k : ByteArray → Prog)
  | store (l : Loc) (b : ByteArray) (k : Prog)
  | atomic (l : Loc) (n : Nat) (upd : ByteArray → Option ByteArray) (k : ByteArray → Prog)
  | coll (site prio : Nat) (c : Coll) (args : Array Val) (k : Out → Prog)
  | bar (site : Nat) (k : Prog)
  /-- Wait until the bytes at `l` are no longer `v` (a spin-wait). -/
  | spin (l : Loc) (v : ByteArray) (k : Prog)
  | done
  | fault

instance : Inhabited Prog := ⟨.done⟩

/-- Allocations by (space, id); bounds checked. -/
abbrev Heap := Std.HashMap (Nat × Nat) ByteArray

def next : Prog → Yield Prog Heap
  | .load l n k => .load l n 0 .done fun _ b => k b
  | .store l b k => .store l b 0 k
  | .atomic l n u k => .atomic l n u .seq_cst 2 0 .done fun _ b => k b
  | .coll s p c a k => .coll s p c a .done fun _ o => k o
  | .bar s k => .barrier s s 3 k
  | .spin l v k => .spin l v 0 k
  | .done => .done .done
  | .fault => .fault .unreachable 0 .done

/-- The end of a run: the final state, or the state it stopped in and why. -/
def ended {σ M : Type} : Except (Stopped σ M) (St σ M × Bool) → St σ M × Option Stop
  | .ok (st, _) => (st, none)
  | .error (e, st) => (st, some e)

def heap : Mem Heap where
  load m l n := match m[(l.space, l.alloc)]? with
    | some b => if l.off + n ≤ b.size then pure (b.extract l.off (l.off + n))
        else throw (.oob l.alloc l.off n b.size false)
    | none => throw (.nullDeref false)
  store m l bs := match m[(l.space, l.alloc)]? with
    | some b => if l.off + bs.size ≤ b.size then
        pure (m.insert (l.space, l.alloc) (bs.copySlice 0 b l.off bs.size))
        else throw (.oob l.alloc l.off bs.size b.size true)
    | none => throw (.nullDeref true)

def u32 (x : Nat) : ByteArray := ⟨#[x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]⟩
def toU32 (b : ByteArray) : Nat := (List.range b.size).foldr (fun i acc => acc * 256 + b[i]!.toNat) 0
def dev (a off : Nat) : Loc := ⟨1, a, off⟩
def tgm (off : Nat) : Loc := ⟨3, 0, off⟩

def words (m : Heap) (sp a : Nat) : List Nat :=
  match m[(sp, a)]? with
  | some b => (List.range (b.size / 4)).map fun i => toU32 (b.extract (4 * i) (4 * i + 4))
  | none => []

def withBuf (m : Heap) (sp a bytes : Nat) : Heap := m.insert (sp, a) (ByteArray.mk (Array.replicate bytes 0))

/-- One threadgroup of `n` threads running `prog`, buffers 0 and 1 (device) of `bytes` bytes. -/
def run1 (prog : Nat → Prog) (n : Nat) (sch : List Choice := []) (bytes := 1024) :
    St Prog Heap × Option Stop :=
  let m := withBuf (withBuf (withBuf {} 1 0 bytes) 1 1 bytes) 3 0 bytes
  ended (loop next heap 100000 (start next prog n 0 m) sch)

def tblOf (st : St Prog Heap) : String := String.join (st.log.toList.map (·.line ++ "\n"))

/-! ## Scenarios -/

def i32 (x : Nat) : Val := .int 32 x.toUInt64
def valNat : Val → Nat
  | .int _ b => b.toNat
  | _ => 999999

/-- Write `a[t] = t`, barrier, `b[t] = a[t+1 mod n]`. Race free. -/
def exchange (n : Nat) (t : Nat) : Prog :=
  .store (dev 0 (4 * t)) (u32 t) <| .bar 1 <|
  .load (dev 0 (4 * ((t + 1) % n))) 4 fun v => .store (dev 1 (4 * t)) v .done

/-- The same without the barrier: a race. -/
def exchangeRacy (n : Nat) (t : Nat) : Prog :=
  .store (dev 0 (4 * t)) (u32 (t + 1)) <|
  .load (dev 0 (4 * ((t + 1) % n))) 4 fun v => .store (dev 1 (4 * t)) v .done

def addOne (old : ByteArray) : Option ByteArray := some (u32 (toU32 old + 1))

/-- `b[t] = atomic_fetch_add(&a[0], 1)`. -/
def counter (t : Nat) : Prog :=
  .atomic (dev 0 0) 4 addOne fun old => .store (dev 1 (4 * t)) old .done

def coll1 (site : Nat) (k : CollKind) (args : Array Val) (out : Nat) (t : Nat) : Prog :=
  .coll site site { kind := k } args fun o => .store (dev 1 (4 * (out + t))) (u32 (valNat o.val)) .done

/-- Threads below `cut` take the collective at site 1, the others at site 2. -/
def divergent (cut : Nat) (t : Nat) : Prog :=
  .coll (if t < cut then 1 else 2) (if t < cut then 1 else 2) { kind := .reduce .sum false } #[i32 t]
    fun o => .store (dev 1 (4 * t)) (u32 (valNat o.val + if o.inactive then 1000 else 0)) .done

def shuffleDiv (t : Nat) : Prog :=
  if t < 16 then
    .coll 1 1 { kind := .shuffleXor } #[i32 (100 + t), i32 16]
      fun o => .store (dev 1 (4 * t)) (u32 (valNat o.val + if o.inactive then 1000 else 0)) .done
  else .done

def check (name : String) (ok : Bool) (why : String := "") : IO Bool := do
  IO.println (if ok then s!"ok {name}" else s!"FAIL {name}: {why}")
  return ok

def range (n : Nat) : List Nat := List.range n

def scenarios : IO Bool := do
  let mut all := true
  -- default order = Machine.run_tg: thread 0 first; race-free result
  let (st, stop) := run1 (exchange 64) 64
  all := all && (← check "exchange" (stop.isNone && (words st.mem 1 1).take 64 == (range 64).map (fun t => (t + 1) % 64))
    s!"{repr stop} {(words st.mem 1 1).take 8}")
  -- every schedule gives the same memory (reverse order, interleaved)
  let rev := ((range 64).reverse.map Choice.run)
  let (st2, stop2) := run1 (exchange 64) 64 (rev ++ rev ++ rev)
  all := all && (← check "exchange-reversed" (stop2.isNone && words st2.mem 1 1 == words st.mem 1 1 && st2.log.size == st.log.size)
    s!"{repr stop2}")
  all := all && (← check "exchange-epochs" (st.epoch == 1 && st.log.toList.all (fun r => r.epoch == (if r.loc.alloc == 1 || r.kind == .r then 1 else 0))))
  -- racy: the order changes the result
  let (r1, _) := run1 (exchangeRacy 4) 4
  let (r2, _) := run1 (exchangeRacy 4) 4 ([3, 2, 1, 0, 3, 2, 1, 0].map Choice.run)
  all := all && (← check "racy-schedules-differ" ((words r1.mem 1 1).take 4 != (words r2.mem 1 1).take 4)
    s!"{(words r1.mem 1 1).take 4}")
  -- atomics in thread order (Machine.run_tg), or in the schedule's order
  let (a1, s1) := run1 counter 8
  let (a2, _) := run1 counter 8 ((range 8).reverse.map Choice.run)
  all := all && (← check "atomic-order" (s1.isNone && (words a1.mem 1 1).take 8 == range 8 &&
    (words a2.mem 1 1).take 8 == (range 8).reverse && (words a1.mem 1 0).take 1 == [8] && a1.syncs == 8)
    s!"{(words a1.mem 1 1).take 8} {(words a2.mem 1 1).take 8}")
  all := all && (← check "atomic-kinds" ((a1.log.toList.filter (·.kind == .a)).length == 8))
  -- collectives, two SIMD groups
  let (c1, _) := run1 (fun t => coll1 1 (.reduce .sum false) #[i32 t] 0 t) 64
  all := all && (← check "simd-sum" ((words c1.mem 1 1).take 64 ==
    (range 64).map (fun t => if t < 32 then 496 else 1520)) s!"{(words c1.mem 1 1).take 4}")
  let (c2, _) := run1 (fun t => coll1 1 (.scan .sum false false) #[i32 t] 0 t) 40
  all := all && (← check "simd-prefix" ((words c2.mem 1 1).take 40 ==
    (range 40).map (fun t => if t < 32 then t * (t - 1) / 2 else (t - 32) * (t + 31) / 2)))
  let (c3, _) := run1 (fun t => coll1 1 (.ballot 64) #[i32 (t % 2)] 0 t) 32
  all := all && (← check "simd-ballot" ((words c3.mem 1 1).take 1 == [0xAAAAAAAA]))
  let (c4, _) := run1 (fun t => coll1 1 .shuffleDown #[i32 (10 + t), i32 1] 0 t) 32
  all := all && (← check "simd-shuffle-down" ((words c4.mem 1 1).take 32 ==
    (range 32).map (fun t => if t < 31 then 11 + t else 41)))
  -- divergence: two sites in one SIMD group fire one after the other, the others inactive
  let (d1, _) := run1 (divergent 10) 32
  all := all && (← check "simd-divergent" ((words d1.mem 1 1).take 32 ==
    (range 32).map (fun t => if t < 10 then 45 else 451) && d1.notes.toList == [.partialColl 0 0 1])
    s!"{(words d1.mem 1 1).take 12} {repr d1.notes}")
  let (d2, _) := run1 shuffleDiv 32
  all := all && (← check "simd-inactive-read" ((words d2.mem 1 1).take 16 ==
    (range 16).map (fun t => 1100 + t)) s!"{(words d2.mem 1 1).take 4}")
  -- a collective can fire before another SIMD group reaches its own (choice `fire`)
  let pre (t : Nat) : Prog := .store (dev 0 (4 * t)) (u32 t) (coll1 1 (.reduce .sum false) #[i32 t] 0 t)
  let (f1, fs) := run1 pre 64 ((range 32).map Choice.run ++ [.fire 0] ++ (range 32).map Choice.run)
  all := all && (← check "fire-choice" (fs.isNone && words f1.mem 1 1 == words c1.mem 1 1 &&
    (f1.log.toList.map (·.loc.alloc)).take 66 == List.replicate 32 0 ++ List.replicate 32 1 ++ [0, 0])
    s!"{repr fs}")
  let (_, bad) := run1 pre 64 [.fire 0]
  all := all && (← check "bad-choice" (bad matches some (.badChoice 0 (.fire 0))))
  -- barrier divergence (Machine.run_tg reports it and fires the barrier)
  let (b1, bs) := run1 (fun t => .bar (if t < 3 then 1 else 2) (.store (dev 1 (4 * t)) (u32 7) .done)) 8
  all := all && (← check "barrier-divergence" (bs.isNone && (words b1.mem 1 1).take 8 == List.replicate 8 7 &&
    b1.notes.toList == [.barrierDivergence 0 0 [1, 2]]) s!"{repr b1.notes}")
  let (b2, _) := run1 (fun t => if t == 0 then .done else .bar 1 .done) 4
  all := all && (← check "exit-before-barrier" (b2.notes.toList == [.exitBeforeBarrier 0 0 1 3]))
  -- faults stop the run
  let (_, o1) := run1 (fun t => .load (dev 0 (1024 + t)) 4 fun _ => .done) 4
  all := all && (← check "oob" (o1 matches some (.fault 0 (some 0) _ (.oob ..))))
  let (_, o2) := run1 (fun t => if t == 2 then .fault else .done) 4
  all := all && (← check "fault" (o2 matches some (.fault 0 (some 2) _ .unreachable)))
  -- spin-waits: woken when the bytes change (a move outside the model), parked otherwise
  let flag := dev 0 0
  let (s1, ss) := run1 (fun t => if t == 0 then .spin flag (u32 0) (.store (dev 1 0) (u32 5) .done)
    else .store flag (u32 1) .done) 2
  all := all && (← check "spin-wake" (ss.isNone && (words s1.mem 1 1).take 1 == [5] &&
    s1.syncs == 1 && s1.ths.all (·.isDone)) s!"{repr ss} {s1.syncs}")
  let parked := loop next heap 1000 (start next (fun _ => .spin flag (u32 0) .done) 2 0
    (withBuf (withBuf {} 1 0 64) 1 1 64)) []
  all := all && (← check "spin-park" (parked matches .ok (_, false)))
  let gp := runGrid next heap (fun tg _ => if tg == 0 then .spin flag (u32 0) .done else .done)
    (fun _ m => m) (fun _ => []) 1000 (fun _ _ _ => ()) () [(0, 1), (1, 1)] (withBuf {} 1 0 64)
  all := all && (← check "spin-grid-unsupported"
    (gp.stop matches some (.fault 0 none _ (.unsupported _))))
  -- the grid: device memory carries over, threadgroup memory is fresh
  let fresh (_ : Nat) (m : Heap) : Heap := withBuf m 3 0 64
  let init (tg t : Nat) : Prog :=
    .load (tgm (4 * t)) 4 fun old =>
    .store (tgm (4 * t)) (u32 (toU32 old + 1)) <|
    .load (dev 0 (4 * t)) 4 fun v => .store (dev 0 (4 * t)) (u32 (toU32 v + 10 * tg + 1)) .done
  let g := runGrid next heap init fresh (fun _ => []) 1000 (fun _ _ _ => ()) () [(0, 4), (1, 4)]
    (withBuf {} 1 0 64)
  all := all && (← check "grid" (g.stop.isNone && g.done.toList == [0, 1] &&
    (words g.mem 1 0).take 4 == [12, 12, 12, 12] && (words g.mem 3 0).take 4 == [1, 1, 1, 1])
    s!"{(words g.mem 1 0).take 4} {(words g.mem 3 0).take 4}")
  return all

/-! ## Evaluator threads (`GroupEval`) -/

namespace EvalCase
open AIRLean.Sem.GroupEval

def I32 : Ty := .int 32

/-- `x` as a signed 32-bit number. -/
def sx (b : UInt64) : Int := b.toUInt32.toInt32.toInt

def size : Ty → Nat
  | .int w => (w + 7) / 8
  | .arr n t => n * size t
  | _ => 0

/-- Integers and arrays of integers as little-endian bytes; poison and undef are refused. -/
def enc : Ty → Val → R ByteArray
  | .int w, .int _ b => pure (leBytes ((w + 7) / 8) b)
  | .arr _ t, .agg es => es.foldlM (fun acc e => do pure (acc ++ (← enc t e))) ByteArray.empty
  | _, _ => throw (.unsupported "stub: encode")

def dec : Ty → ByteArray → R Val
  | .int w, b => pure (.int w (leWord b))
  | .arr n (.int 8), b => pure (.agg ((Array.range n).map fun i => .int 8 b[i]!.toUInt64))
  | _, _ => throw (.unsupported "stub: decode")

def cd : Codec := { size, enc, dec }

/-- A private pointer's location in the private heap (space 0); a shared pointer here would
mean the evaluator did not hand a shared access to the scheduler. -/
def privLoc (p : Val) : R Loc := match p with
  | .ptr 0 ⟨a, off⟩ => if off ≥ 0 then pure ⟨0, a, off.toNat⟩ else throw (.unsupported "stub: offset")
  | _ => throw (.unsupported "stub: shared pointer in private memory")

/-- i32 arithmetic and comparisons, `gep i32`; private memory: a `Heap` of allocas (space 0). -/
def stub : Ops Heap where
  ibin op _ _ x y := match op, x, y with
    | .add, .int 32 a, .int 32 b => pure (.int 32 ((a + b) &&& mask 32))
    | .sub, .int 32 a, .int 32 b => pure (.int 32 ((a - b) &&& mask 32))
    | .mul, .int 32 a, .int 32 b => pure (.int 32 ((a * b) &&& mask 32))
    | .urem, .int 32 a, .int 32 b => if b == 0 then throw .divByZero else pure (.int 32 (a % b))
    | _, _, _ => throw (.unsupported "stub: ibin")
  icmp pr _ x y := match pr, x, y with
    | .eq, .int 32 a, .int 32 b => pure (.int 1 (if a == b then 1 else 0))
    | .ult, .int 32 a, .int 32 b => pure (.int 1 (if a < b then 1 else 0))
    | _, _, _ => throw (.unsupported "stub: icmp")
  fbin _ _ _ _ _ := throw (.unsupported "stub: fbin")
  fneg _ _ _ := throw (.unsupported "stub: fneg")
  fcmp _ _ _ _ _ := throw (.unsupported "stub: fcmp")
  icast op _ d x := match op, d, x with
    | .trunc, .int w, .int _ b => pure (.int w (b &&& mask w))
    | _, _, _ => throw (.unsupported "stub: icast")
  fcast _ _ _ _ _ := throw (.unsupported "stub: fcast")
  pcast _ _ _ _ := throw (.unsupported "stub: pcast")
  bitcast _ _ _ := throw (.unsupported "stub: bitcast")
  pcmp _ _ _ := throw (.unsupported "stub: pcmp")
  gep src _ b idx := match b, src, idx.toList with
    | .ptr as ⟨a, off⟩, .int 32, [.int _ i] => pure (.ptr as ⟨a, off + 4 * sx i⟩)
    | _, _, _ => throw (.unsupported "stub: gep")
  alloca m ty n _ :=
    let a := m.size + 1
    pure (withBuf m 0 a (size ty * n), .ptr 0 ⟨a, 0⟩)
  free m _ := m
  load m ty p _ := do dec ty (← heap.load m (← privLoc p) (size ty))
  store m ty v p _ := do heap.store m (← privLoc p) (← enc ty v)
  call _ name _ _ _ := throw (.unsupported s!"stub: call {name}")
  approx _ := false

def c (n : Int) : Value := .int I32 n
def l (n : String) : Value := .local n I32
def pTg : Ty := .ptr I32 3
def pDev : Ty := .ptr I32 1
def pPriv : Ty := .ptr I32 0
def lp (n : String) (t : Ty) : Value := .local n t
def I (res : String) (ty : Ty) (op : Op) (line : Nat) : Instr := { res := some res, ty, op, line }
def S (op : Op) (line : Nat) : Instr := { res := none, ty := .void, op, line }
def call (f : String) (ret : Ty) (args : List (Ty × Value)) : Op :=
  .call f (.func ret (args.map (·.1)) false) (args.map (·.2)) []
def params : List Param := [⟨I32, "tid", []⟩, ⟨pTg, "tg", []⟩, ⟨pDev, "out", []⟩]
/-- A kernel `name(i32 %tid, i32 addrspace(3)* %tg, i32 addrspace(1)* %out)` of one block. -/
def K (name : String) (is : List Instr) : Function :=
  { name, ret := .void, params, blocks := #[⟨"entry", (is ++ [S (.ret none) 99]).toArray⟩] }
def tg := lp "tg" pTg
def out := lp "out" pDev

/-- `tg[tid] = tid + 100; barrier; out[tid] = tg[(tid + 1) % n]` -/
def exchangeFn (n : Nat) : Function := K "exchange" [
  I "v" I32 (.bin .add (l "tid") (c 100)) 1,
  I "p" pTg (.gep I32 tg [l "tid"]) 2,
  S (.store (l "v") (lp "p" pTg) none) 3,
  S (call "air.wg.barrier" .void [(I32, c 2), (I32, c 1)]) 4,
  I "t1" I32 (.bin .add (l "tid") (c 1)) 5,
  I "j" I32 (.bin .urem (l "t1") (c n)) 6,
  I "q" pTg (.gep I32 tg [l "j"]) 7,
  I "w" I32 (.load I32 (lp "q" pTg) none) 8,
  I "o" pDev (.gep I32 out [l "tid"]) 9,
  S (.store (l "w") (lp "o" pDev) none) 10]

/-- `out[tid] = simd_sum(tid)` -/
def sumFn : Function := K "sum" [
  I "s" I32 (call "air.simd_sum.s.i32" I32 [(I32, l "tid")]) 20,
  I "o" pDev (.gep I32 out [l "tid"]) 21,
  S (.store (l "s") (lp "o" pDev) none) 22]

/-- `atomicrmw add out[0], 1`; `air.atomic.global.add.u.i32(out + 1, 1)`; a compare-exchange
of `out[2]` from `tid` to `tid + 1` with the expected value at `tg[tid]`. -/
def atomicFn : Function := K "atomic" [
  I "a" I32 (.atomicrmw .add out (c 1) .monotonic) 30,
  I "p1" pDev (.gep I32 out [c 1]) 31,
  I "b" I32 (call "air.atomic.global.add.u.i32" I32
    [(pDev, lp "p1" pDev), (I32, c 1), (I32, c 0), (I32, c 2), (I32, c 1)]) 32,
  I "e" pTg (.gep I32 tg [l "tid"]) 33,
  S (.store (l "tid") (lp "e" pTg) none) 34,
  I "p2" pDev (.gep I32 out [c 2]) 35,
  I "t1" I32 (.bin .add (l "tid") (c 1)) 36,
  I "x" I32 (call "air.atomic.global.cmpxchg.weak.i32" I32
    [(pDev, lp "p2" pDev), (pTg, lp "e" pTg), (I32, l "t1"), (I32, c 0), (I32, c 0), (I32, c 2),
     (I32, c 1)]) 37]

/-- A compare-exchange of `out[2]` from `tid` to `tid + 2` with the expected value in an alloca;
`out[3 + tid]` gets the expected value after it (the old value on failure). -/
def casPrivFn : Function := K "caspriv" [
  I "e" pPriv (.alloca I32 none none) 120,
  S (.store (l "tid") (lp "e" pPriv) none) 121,
  I "p2" pDev (.gep I32 out [c 2]) 122,
  I "t1" I32 (.bin .add (l "tid") (c 2)) 123,
  I "x" I32 (call "air.atomic.global.cmpxchg.weak.i32" I32
    [(pDev, lp "p2" pDev), (pPriv, lp "e" pPriv), (I32, l "t1"), (I32, c 0), (I32, c 0),
     (I32, c 2), (I32, c 1)]) 124,
  I "v" I32 (.load I32 (lp "e" pPriv) none) 125,
  I "t3" I32 (.bin .add (l "tid") (c 3)) 126,
  I "o" pDev (.gep I32 out [l "t3"]) 127,
  S (.store (l "v") (lp "o" pDev) none) 128]

/-- A float atomic: `out[0] += 1.0`. -/
def faddFn : Function := K "fadd" [
  I "f" (.float .float) (call "air.atomic.global.add.f32" (.float .float)
    [(pDev, out), (.float .float, .float (.float .float) 0x3f800000), (I32, c 0), (I32, c 2),
     (I32, c 1)]) 40]

def i8p (as : Nat) : Ty := .ptr (.int 8) as
def memTy : Ty := .func .void [i8p 1, i8p 3, .int 64, .int 1] false

/-- `memset(tg + 4 tid, tid, 4)`; barrier; `memcpy(out + 4 tid, tg + 4 (n - 1 - tid), 4)` (one
side private and one side shared too: `memcpy(alloca, tg + 4 tid, 4)`, then the alloca to
`out[n + tid]`). -/
def copyFn (n : Nat) : Function := K "copy" [
  I "p" pTg (.gep I32 tg [l "tid"]) 50,
  I "pb" (i8p 3) (.cast .bitcast (lp "p" pTg) (i8p 3)) 51,
  I "tb" (.int 8) (.cast .trunc (l "tid") (.int 8)) 52,
  S (.call "llvm.memset.p3i8.i64" (.func .void [i8p 3, .int 8, .int 64, .int 1] false)
    [lp "pb" (i8p 3), .local "tb" (.int 8), .int (.int 64) 4, .int (.int 1) 0] []) 53,
  S (call "air.wg.barrier" .void [(I32, c 2), (I32, c 1)]) 54,
  I "r" I32 (.bin .sub (c (n - 1)) (l "tid")) 55,
  I "q" pTg (.gep I32 tg [l "r"]) 56,
  I "qb" (i8p 3) (.cast .bitcast (lp "q" pTg) (i8p 3)) 57,
  I "o" pDev (.gep I32 out [l "tid"]) 58,
  I "ob" (i8p 1) (.cast .bitcast (lp "o" pDev) (i8p 1)) 59,
  S (.call "llvm.memcpy.p1i8.p3i8.i64" memTy
    [lp "ob" (i8p 1), lp "qb" (i8p 3), .int (.int 64) 4, .int (.int 1) 0] []) 60,
  I "a" pPriv (.alloca I32 none none) 61,
  I "ab" (i8p 0) (.cast .bitcast (lp "a" pPriv) (i8p 0)) 62,
  S (.call "llvm.memcpy.p0i8.p3i8.i64" memTy
    [lp "ab" (i8p 0), lp "pb" (i8p 3), .int (.int 64) 4, .int (.int 1) 0] []) 63,
  I "v" I32 (.load I32 (lp "a" pPriv) none) 64,
  I "t2" I32 (.bin .add (l "tid") (c n)) 65,
  I "o2" pDev (.gep I32 out [l "t2"]) 66,
  S (.store (l "v") (lp "o2" pDev) none) 67]

def lb (n : String) : Value := .local n (.int 1)

/-- Lanes below 10 take a `simd_sum` at line 70 in block `a`, the others one at line 80 in block
`b`. The depth-first search visits `a` first, so `b` comes first in reverse post-order: the
interpreter fires `b`'s collective first although its line is later. -/
def prioFn : Function :=
  { name := "prio", ret := .void, params, blocks := #[
    ⟨"entry", #[I "c" (.int 1) (.icmp .ult (l "tid") (c 10)) 69, S (.condbr (lb "c") "a" "b") 69]⟩,
    ⟨"a", #[I "s" I32 (call "air.simd_sum.s.i32" I32 [(I32, l "tid")]) 70, S (.ret none) 71]⟩,
    ⟨"b", #[I "s2" I32 (call "air.simd_sum.s.i32" I32 [(I32, l "tid")]) 80, S (.ret none) 81]⟩] }

/-- Thread 0 returns; threads 1 to 7 store `shuffle_and_fill_down(tid, 99, 1, 8)` to
`out[tid]`. Lane 7's fill source, lane 0, is inactive: it gets the constant fill operand. -/
def fillFn : Function :=
  { name := "fill", ret := .void, params, blocks := #[
    ⟨"entry", #[I "z" (.int 1) (.icmp .eq (l "tid") (c 0)) 90, S (.condbr (lb "z") "x" "f") 90]⟩,
    ⟨"x", #[S (.ret none) 91]⟩,
    ⟨"f", #[I "s" I32 (call "air.simd_shuffle_and_fill_down.i32" I32
        [(I32, l "tid"), (I32, c 99), (I32, c 1), (I32, c 8)]) 92,
      I "o" pDev (.gep I32 out [l "tid"]) 93,
      S (.store (l "s") (lp "o" pDev) none) 94, S (.ret none) 95]⟩] }

def mod : Module :=
  { functions := [exchangeFn 64, sumFn, atomicFn, casPrivFn, faddFn, copyFn 8, prioFn, fillFn] }
def prog : Eval.Prog := Eval.prepare stub mod (fun _ => none)

def ctx (n j : Nat) : ThreadCtx :=
  { tg := ⟨0, 0, 0⟩, lid := ⟨j, 0, 0⟩, tsz := ⟨n, 1, 1⟩, dispatchTsz := ⟨n, 1, 1⟩,
    tgs := ⟨1, 1, 1⟩, grid := ⟨n, 1, 1⟩, tidx := j }

def thread (fn : String) (n j : Nat) : Th Heap :=
  match Eval.start prog (ctx n j) ((prog.find? fn).getD 0)
      #[.int 32 j.toUInt64, .ptr 3 ⟨0, 0⟩, .ptr 1 ⟨1, 0⟩] with
  | .ok t => { t, pm := {} }
  | .error _ => default

def nx : Th Heap → Yield (Th Heap) Heap := GroupEval.next stub prog cd 100000

/-- Kernel `fn` on one threadgroup of `n` threads; `out` is device buffer 1, `tg` threadgroup 0. -/
def run (fn : String) (n : Nat) (sch : List Choice := []) : St (Th Heap) Heap × Option Stop :=
  let m := withBuf (withBuf {} 1 1 1024) 3 0 1024
  ended (loop nx heap 100000 (start nx (thread fn n) n 0 m) sch)

def cases : IO Bool := do
  let mut all := true
  let (st, stop) := run "exchange" 64
  all := all && (← check "eval-exchange" (stop.isNone &&
    (words st.mem 1 1).take 64 == (range 64).map (fun t => (t + 1) % 64 + 100))
    s!"{repr stop} {(words st.mem 1 1).take 4}")
  -- every shared access is one move and one row; no other move outside the model (`syncs`)
  all := all && (← check "eval-exchange-clean" (st.syncs == 0 && st.notes.isEmpty &&
    st.log.size == 3 * 64 && st.log.toList.all (fun r => r.epoch == (if r.loc.alloc == 1 ||
      r.kind == .r then 1 else 0))) s!"{st.syncs} {st.log.size}")
  -- another schedule (threads in reverse order, one shared access per choice): same memory
  let rev := (range 64).reverse.map Choice.run
  let (st2, stop2) := run "exchange" 64 (rev ++ rev ++ rev)
  all := all && (← check "eval-exchange-reversed" (stop2.isNone && words st2.mem 1 1 ==
    words st.mem 1 1 && st2.log.size == st.log.size && (st2.log[0]?.map (·.thread)) == some 63)
    s!"{repr stop2}")
  let (st, stop) := run "sum" 40
  let want := (range 40).map fun t => if t < 32 then 496 else 284
  all := all && (← check "eval-simd-sum" (stop.isNone && (words st.mem 1 1).take 40 == want &&
    st.ths.all (·.state.inactive.isEmpty)) s!"{repr stop} {(words st.mem 1 1).take 40}")
  let (st, stop) := run "atomic" 8
  all := all && (← check "eval-atomic" (stop.isNone && (words st.mem 1 1).take 3 == [8, 8, 8] &&
    st.syncs == 8 * 3) s!"{repr stop} {(words st.mem 1 1).take 3} {st.syncs}")
  -- in thread order: 0 swaps 0 for 2, 1 fails (finds 2), 2 swaps 2 for 4, 3 fails (finds 4)
  let (st, stop) := run "caspriv" 4
  all := all && (← check "eval-cmpxchg-private-expected" (stop.isNone &&
    (words st.mem 1 1).take 7 == [0, 0, 4, 0, 2, 2, 4]) s!"{repr stop} {(words st.mem 1 1).take 7}")
  let (st, stop) := run "fadd" 3
  all := all && (← check "eval-float-atomic" (stop.isNone &&
    (words st.mem 1 1).take 1 == [0x40400000]) s!"{repr stop} {(words st.mem 1 1).take 1}")
  let (st, stop) := run "copy" 8
  let rep (t : Nat) : Nat := t * 0x01010101
  all := all && (← check "eval-memcpy-memset" (stop.isNone && st.syncs == 0 &&
    (words st.mem 1 1).take 16 == (range 8).map (fun t => rep (7 - t)) ++ (range 8).map rep &&
    st.log.toList.map (·.kind) == List.replicate 8 .w ++
      (List.range 8).flatMap (fun _ => [.r, .w, .r, .w]))
    s!"{repr stop} {(words st.mem 1 1).take 16} {st.log.size}")
  -- collective sites fire in reverse post-order, not in line order: site 80 first, while the
  -- lanes at site 70 wait (a partial collective); site 70 then fires after the others returned
  let (st, stop) := run "prio" 32
  all := all && (← check "eval-collective-priority" (stop.isNone &&
    st.notes.toList == [.partialColl 0 0 80]) s!"{repr st.notes}")
  -- the constant fill operand reaches lane 7, whose fill source returned; the grid keeps the mark
  let g := runGrid nx heap (fun _ j => thread "fill" 8 j) (fun _ m => m) (fun _ => []) 100000
    (fun acc _ ths => acc ++ ths.toList.flatMap (·.state.inactive.toList)) []
    [(0, 8)] (withBuf (withBuf {} 1 1 1024) 3 0 1024)
  all := all && (← check "eval-fill-constant" (g.stop.isNone &&
    (words g.mem 1 1).take 8 == [0, 2, 3, 4, 5, 6, 7, 99] && g.out == [92])
    s!"{repr g.stop} {(words g.mem 1 1).take 8} {g.out}")
  return all

def table (name : String) : Option String :=
  match name with
  | "exchange" => some (tblOf' (run "exchange" 64).1)
  | "atomic" => some (tblOf' (run "atomic" 8).1)
  | "copy" => some (tblOf' (run "copy" 8).1)
  | _ => none
where tblOf' (st : St (Th Heap) Heap) : String := String.join (st.log.toList.map (·.line ++ "\n"))

end EvalCase

def table (name : String) : Option String :=
  match name with
  | "exchange" => some (tblOf (run1 (exchange 64) 64).1)
  | "racy" => some (tblOf (run1 (exchangeRacy 4) 4).1)
  | "counter" => some (tblOf (run1 counter 8).1)
  | "grid" =>
    let init (tg t : Nat) : Prog := .store (dev 0 (4 * t)) (u32 tg) .done
    let g := runGrid next heap init (fun _ m => m) (fun _ => []) 1000 (fun _ _ _ => ()) ()
      [(0, 2), (1, 2)] (withBuf {} 1 0 64)
    some (String.join (g.log.toList.map (·.line ++ "\n")))
  | _ => none

/-! ## Collectives from stdin -/

def kindOf (k : String) (w s incl cf : Nat) : Option CollKind :=
  let red (op : RedOp) := some (CollKind.reduce op (s == 1))
  let scan (op : RedOp) := some (CollKind.scan op (s == 1) (incl == 1))
  match k with
  | "sum" => red .sum | "product" => red .product | "min" => red .min | "max" => red .max
  | "and" => red .and | "or" => red .or | "xor" => red .xor
  | "prefix_sum" => scan .sum | "prefix_product" => scan .product
  | "any" => some .any | "all" => some .all | "ballot" => some (.ballot w)
  | "active_threads_mask" => some (.activeMask w) | "is_first" => some .isFirst
  | "shuffle" => some .shuffle | "broadcast" => some .broadcast
  | "shuffle_down" => some .shuffleDown | "shuffle_up" => some .shuffleUp
  | "shuffle_xor" => some .shuffleXor | "shuffle_rotate_down" => some .rotateDown
  | "shuffle_rotate_up" => some .rotateUp | "broadcast_first" => some .broadcastFirst
  | "shuffle_and_fill_up" => some (.fillUp (cf == 1))
  | "shuffle_and_fill_down" => some (.fillDown (cf == 1))
  | _ => none

def collLine (line : String) : String := Id.run do
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let some head := ws[0]? | return "err parse"
  let some nums := (ws.drop 1).mapM String.toNat? | return "err parse"
  let [quad, w, s, incl, cf, msk, nargs] := nums.take 7 | return "err parse"
  let some k := kindOf head w s incl cf | return "err kind"
  let mut vals := nums.drop 7
  let mut act : Array (Option (Array Val)) := Array.replicate SIMD none
  for l in [0:SIMD] do
    if (msk >>> l) % 2 == 1 then
      if vals.length < nargs then return "err parse"
      act := act.set! l (some ((vals.take nargs).toArray.map fun v => .int w v.toUInt64))
      vals := vals.drop nargs
  match collAll { kind := k, quad := quad == 1 } act with
  | .error _ => return "err"
  | .ok outs => return " ".intercalate <| (List.range SIMD).map fun l =>
      if (msk >>> l) % 2 == 0 then "-" else
      let o := outs[l]!
      if o.approx then "approx" else s!"{valNat o.val}{if o.inactive then "!" else ""}"

/-- A float collective: `kind quad fmt ftz incl mask` (`fmt` 0 float, 1 half, 2 bfloat; `kind`
`sum product min max prefix_sum prefix_product`), then the active lanes' operand bits (`p`:
poison); or `mma fmt ftz` and 32 lanes of `a0 a1 b0 b1 c0 c1`. Per lane the result bits in hex
(`P` poison, `-` inactive), two per lane for `mma`. -/
def fcollLine (line : String) : String := Id.run do
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let some head := ws[0]? | return "err parse"
  let fmt? (n : String) : Option FKind := match n with
    | "0" => some .float | "1" => some .half | "2" => some .bfloat | _ => none
  let leaf? (k : FKind) (x : String) : Option Val :=
    if x == "p" then some (.poison (.float k))
    else x.toNat?.map fun n => .flt k n.toUInt64
  let hexOf : Val → String
    | .flt _ b => String.ofList (Nat.toDigits 16 b.toNat)
    | .poison _ => "P"
    | _ => "?"
  if head == "mma" then
    let some fStr := ws[1]? | return "err parse"
    let some ftzStr := ws[2]? | return "err parse"
    let some k := fmt? fStr | return "err parse"
    let vals := (ws.drop 3).toArray
    if vals.size < 6 * SIMD then return "err parse"
    let mut act : Array (Option (Array Val)) := #[]
    for l in [0:SIMD] do
      let mut mat : Array Val := #[]
      for i in [0:3] do
        let some v0 := (vals[6 * l + 2 * i]?).bind (leaf? k) | return "err parse"
        let some v1 := (vals[6 * l + 2 * i + 1]?).bind (leaf? k) | return "err parse"
        mat := mat.push (Val.vec #[v0, v1])
      act := act.push (some mat)
    match collAll { kind := .mma k, ftz := ftzStr == "1" } act with
    | .error _ => return "err"
    | .ok outs => return " ".intercalate <| outs.toList.map fun o => match o.val with
      | .vec es => match es[0]?, es[1]? with
        | some e0, some e1 => s!"{hexOf e0} {hexOf e1}"
        | _, _ => "?"
      | _ => "?"
  let [kd, quad, f, ftz, incl, mskStr] := ws.take 6 | return "err parse"
  let some k := fmt? f | return "err parse"
  let some msk := mskStr.toNat? | return "err parse"
  let op? : Option RedOp := match kd with
    | "sum" | "prefix_sum" => some .sum
    | "product" | "prefix_product" => some .product
    | "min" | "prefix_min" => some .min
    | "max" | "prefix_max" => some .max
    | _ => none
  let some op := op? | return "err kind"
  let kind := if kd.startsWith "prefix_" then CollKind.scan op false (incl == "1")
    else .reduce op false
  let mut vals := ws.drop 6
  let mut act : Array (Option (Array Val)) := Array.replicate SIMD none
  for l in [0:SIMD] do
    if (msk >>> l) % 2 == 1 then
      let some tok := vals.head? | return "err parse"
      let some v := leaf? k tok | return "err parse"
      act := act.set! l (some #[v])
      vals := vals.drop 1
  match collAll { kind, quad := quad == "1", ftz := ftz == "1" } act with
  | .error _ => return "err"
  | .ok outs => return " ".intercalate <| (List.range SIMD).map fun l =>
      if (msk >>> l) % 2 == 0 then "-" else hexOf outs[l]!.val

partial def fcollLoop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  out.putStrLn (fcollLine line)
  out.flush
  fcollLoop h out

partial def collLoop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  out.putStrLn (collLine line)
  out.flush
  collLoop h out

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check"] => return (if ← scenarios then 0 else 1)
  | ["eval"] => return (if ← EvalCase.cases then 0 else 1)
  | ["table", n] => match (if n.startsWith "eval-" then EvalCase.table (n.drop 5).toString else table n) with
    | some t => IO.print t; return 0
    | none => IO.eprintln s!"unknown table {n}"; return 2
  | ["coll"] => collLoop (← IO.getStdin) (← IO.getStdout); return 0
  | ["fcoll"] => fcollLoop (← IO.getStdin) (← IO.getStdout); return 0
  | _ => IO.eprintln "usage: grouptest check | eval | table NAME | coll | fcoll"; return 2

end AIRLean.Cmd.GroupTest
