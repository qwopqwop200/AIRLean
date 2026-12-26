import Std.Data.HashMap
import AIRLean.Sem.Group
import AIRLean.Sem.GroupEval
import Cmd.JsonRpc

namespace AIRLean.Cmd.GroupTest

/-! `lake exe airlean-test grouptest check | eval | table NAME | coll | fcoll`:
tests of the threadgroup scheduler (`AIRLean.Sem.Group`), evaluator threads (`GroupEval`),
and batch collective drivers. -/

open AIRLean.Sem AIRLean.Sem.Group AIRLean.IR AIRLean.Cmd.JsonRpc

inductive Prog where
  | load (l : Loc) (n : Nat) (k : ByteArray → Prog)
  | store (l : Loc) (b : ByteArray) (k : Prog)
  | atomic (l : Loc) (n : Nat) (upd : ByteArray → Option ByteArray) (k : ByteArray → Prog)
  | coll (site prio : Nat) (c : Coll) (args : Array Val) (k : Out → Prog)
  | bar (site : Nat) (k : Prog)
  | spin (l : Loc) (v : ByteArray) (k : Prog)
  | done | fault

instance : Inhabited Prog := ⟨.done⟩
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

def ended {σ M : Type} : Except (Stopped σ M) (St σ M × Bool) → St σ M × Option Stop
  | .ok (st, _) => (st, none) | .error (e, st) => (st, some e)

def heap : Mem Heap where
  load m l n := match m[(l.space, l.alloc)]? with
    | some b => if l.off + n ≤ b.size then pure (b.extract l.off (l.off + n)) else throw (.oob l.alloc l.off n b.size false)
    | none => throw (.nullDeref false)
  store m l bs := match m[(l.space, l.alloc)]? with
    | some b => if l.off + bs.size ≤ b.size then pure (m.insert (l.space, l.alloc) (bs.copySlice 0 b l.off bs.size))
                else throw (.oob l.alloc l.off bs.size b.size true)
    | none => throw (.nullDeref true)

def u32 (x : Nat) : ByteArray := GroupEval.leBytes 4 x.toUInt64
def toU32 (b : ByteArray) : Nat := (GroupEval.leWord b).toNat
def dev (a off : Nat) : Loc := ⟨1, a, off⟩
def tgm (off : Nat) : Loc := ⟨3, 0, off⟩

def words (m : Heap) (sp a : Nat) : List Nat :=
  match m[(sp, a)]? with
  | some b => (List.range (b.size / 4)).map fun i => toU32 (b.extract (4 * i) (4 * i + 4))
  | none => []

def withBuf (m : Heap) (sp a bytes : Nat) : Heap := m.insert (sp, a) (ByteArray.mk (Array.replicate bytes 0))

def run1 (prog : Nat → Prog) (n : Nat) (sch : List Choice := []) (bytes := 1024) : St Prog Heap × Option Stop :=
  ended (loop next heap 100000 (start next prog n 0 (withBuf (withBuf (withBuf {} 1 0 bytes) 1 1 bytes) 3 0 bytes)) sch)

def tblOf (log : Array Row) : String := String.join (log.toList.map fun r =>
  let ks := match r.kind with | .r => "r" | .w => "w" | .a => "a" | .l => "l"
  s!"{r.tg} {r.epoch} {r.loc.space} {r.loc.alloc} {r.loc.off} {r.size} {ks} {if r.kind == .w then hex r.val else "-"} {r.thread}\n")

def i32 (x : Nat) : Val := .int 32 x.toUInt64
def valNat : Val → Nat | .int _ b => b.toNat | _ => 999999

def exchange (n t : Nat) : Prog :=
  .store (dev 0 (4 * t)) (u32 t) <| .bar 1 <| .load (dev 0 (4 * ((t + 1) % n))) 4 fun v => .store (dev 1 (4 * t)) v .done

def exchangeRacy (n t : Nat) : Prog :=
  .store (dev 0 (4 * t)) (u32 (t + 1)) <| .load (dev 0 (4 * ((t + 1) % n))) 4 fun v => .store (dev 1 (4 * t)) v .done

def addOne (old : ByteArray) : Option ByteArray := some (u32 (toU32 old + 1))
def counter (t : Nat) : Prog := .atomic (dev 0 0) 4 addOne fun old => .store (dev 1 (4 * t)) old .done
def coll1 (site : Nat) (k : CollKind) (args : Array Val) (out t : Nat) : Prog :=
  .coll site site { kind := k } args fun o => .store (dev 1 (4 * (out + t))) (u32 (valNat o.val)) .done

def divergent (cut t : Nat) : Prog :=
  .coll (if t < cut then 1 else 2) (if t < cut then 1 else 2) { kind := .reduce .sum false } #[i32 t]
    fun o => .store (dev 1 (4 * t)) (u32 (valNat o.val + if o.inactive then 1000 else 0)) .done

def shuffleDiv (t : Nat) : Prog :=
  if t < 16 then .coll 1 1 { kind := .shuffleXor } #[i32 (100 + t), i32 16]
    fun o => .store (dev 1 (4 * t)) (u32 (valNat o.val + if o.inactive then 1000 else 0)) .done
  else .done

def check (name : String) (ok : Bool) (why : String := "") : IO Bool := do
  IO.println (if ok then s!"ok {name}" else s!"FAIL {name}: {why}"); return ok

def checkAll (cs : List (String × Bool × String)) : IO Bool := do
  let mut all := true
  for (name, ok, why) in cs do all := all && (← check name ok why)
  return all

def scenarios : IO Bool := do
  let (st, stop) := run1 (exchange 64) 64
  let rev := (List.range 64).reverse.map Choice.run
  let (st2, stop2) := run1 (exchange 64) 64 (rev ++ rev ++ rev)
  let ((r1, _), (r2, _)) := (run1 (exchangeRacy 4) 4, run1 (exchangeRacy 4) 4 ([3, 2, 1, 0, 3, 2, 1, 0].map Choice.run))
  let ((a1, s1), (a2, _)) := (run1 counter 8, run1 counter 8 ((List.range 8).reverse.map Choice.run))
  let (c1, _) := run1 (fun t => coll1 1 (.reduce .sum false) #[i32 t] 0 t) 64
  let (c2, _) := run1 (fun t => coll1 1 (.scan .sum false false) #[i32 t] 0 t) 40
  let (c3, _) := run1 (fun t => coll1 1 (.ballot 64) #[i32 (t % 2)] 0 t) 32
  let (c4, _) := run1 (fun t => coll1 1 .shuffleDown #[i32 (10 + t), i32 1] 0 t) 32
  let ((d1, _), (d2, _)) := (run1 (divergent 10) 32, run1 shuffleDiv 32)
  let pre (t : Nat) : Prog := .store (dev 0 (4 * t)) (u32 t) (coll1 1 (.reduce .sum false) #[i32 t] 0 t)
  let (f1, fs) := run1 pre 64 ((List.range 32).map Choice.run ++ [.fire 0] ++ (List.range 32).map Choice.run)
  let (_, bad) := run1 pre 64 [.fire 0]
  let (b1, bs) := run1 (fun t => .bar (if t < 3 then 1 else 2) (.store (dev 1 (4 * t)) (u32 7) .done)) 8
  let (b2, _) := run1 (fun t => if t == 0 then .done else .bar 1 .done) 4
  let (_, o1) := run1 (fun t => .load (dev 0 (1024 + t)) 4 fun _ => .done) 4
  let (_, o2) := run1 (fun t => if t == 2 then .fault else .done) 4
  let flag := dev 0 0
  let (sp1, ss) := run1 (fun t => if t == 0 then .spin flag (u32 0) (.store (dev 1 0) (u32 5) .done) else .store flag (u32 1) .done) 2
  let parked := loop next heap 1000 (start next (fun _ => .spin flag (u32 0) .done) 2 0 (withBuf (withBuf {} 1 0 64) 1 1 64)) []
  let gp := runGrid next heap (fun tg _ => if tg == 0 then .spin flag (u32 0) .done else .done)
    (fun _ m => m) (fun _ => []) 1000 (fun _ _ _ => ()) () [(0, 1), (1, 1)] (withBuf {} 1 0 64)
  let init (tg t : Nat) : Prog := .load (tgm (4 * t)) 4 fun old => .store (tgm (4 * t)) (u32 (toU32 old + 1)) <|
    .load (dev 0 (4 * t)) 4 fun v => .store (dev 0 (4 * t)) (u32 (toU32 v + 10 * tg + 1)) .done
  let g := runGrid next heap init (fun _ m => withBuf m 3 0 64) (fun _ => []) 1000 (fun _ _ _ => ()) ()
    [(0, 4), (1, 4)] (withBuf {} 1 0 64)
  checkAll [
    ("exchange", stop.isNone && (words st.mem 1 1).take 64 == (List.range 64).map (fun t => (t + 1) % 64), s!"{repr stop} {(words st.mem 1 1).take 8}"),
    ("exchange-reversed", stop2.isNone && words st2.mem 1 1 == words st.mem 1 1 && st2.log.size == st.log.size, s!"{repr stop2}"),
    ("exchange-epochs", st.epoch == 1 && st.log.toList.all (fun r => r.epoch == (if r.loc.alloc == 1 || r.kind == .r then 1 else 0)), ""),
    ("racy-schedules-differ", (words r1.mem 1 1).take 4 != (words r2.mem 1 1).take 4, s!"{(words r1.mem 1 1).take 4}"),
    ("atomic-order", s1.isNone && (words a1.mem 1 1).take 8 == List.range 8 && (words a2.mem 1 1).take 8 == (List.range 8).reverse && (words a1.mem 1 0).take 1 == [8] && a1.syncs == 8, s!"{(words a1.mem 1 1).take 8} {(words a2.mem 1 1).take 8}"),
    ("atomic-kinds", (a1.log.toList.filter (·.kind == .a)).length == 8, ""),
    ("simd-sum", (words c1.mem 1 1).take 64 == (List.range 64).map (fun t => if t < 32 then 496 else 1520), s!"{(words c1.mem 1 1).take 4}"),
    ("simd-prefix", (words c2.mem 1 1).take 40 == (List.range 40).map (fun t => if t < 32 then t * (t - 1) / 2 else (t - 32) * (t + 31) / 2), ""),
    ("simd-ballot", (words c3.mem 1 1).take 1 == [0xAAAAAAAA], ""),
    ("simd-shuffle-down", (words c4.mem 1 1).take 32 == (List.range 32).map (fun t => if t < 31 then 11 + t else 41), ""),
    ("simd-divergent", (words d1.mem 1 1).take 32 == (List.range 32).map (fun t => if t < 10 then 45 else 451) && d1.notes.toList == [.partialColl 0 0 1], s!"{(words d1.mem 1 1).take 12} {repr d1.notes}"),
    ("simd-inactive-read", (words d2.mem 1 1).take 16 == (List.range 16).map (fun t => 1100 + t), s!"{(words d2.mem 1 1).take 4}"),
    ("fire-choice", fs.isNone && words f1.mem 1 1 == words c1.mem 1 1 && (f1.log.toList.map (·.loc.alloc)).take 66 == List.replicate 32 0 ++ List.replicate 32 1 ++ [0, 0], s!"{repr fs}"),
    ("bad-choice", bad matches some (.badChoice 0 (.fire 0)), ""),
    ("barrier-divergence", bs.isNone && (words b1.mem 1 1).take 8 == List.replicate 8 7 && b1.notes.toList == [.barrierDivergence 0 0 [1, 2]], s!"{repr b1.notes}"),
    ("exit-before-barrier", b2.notes.toList == [.exitBeforeBarrier 0 0 1 3], ""),
    ("oob", o1 matches some (.fault 0 (some 0) _ (.oob ..)), ""),
    ("fault", o2 matches some (.fault 0 (some 2) _ .unreachable), ""),
    ("spin-wake", ss.isNone && (words sp1.mem 1 1).take 1 == [5] && sp1.syncs == 1 && sp1.ths.all (·.isDone), s!"{repr ss} {sp1.syncs}"),
    ("spin-park", parked matches .ok (_, false), ""),
    ("spin-grid-unsupported", gp.stop matches some (.fault 0 none _ (.unsupported _)), ""),
    ("grid", g.stop.isNone && g.done.toList == [0, 1] && (words g.mem 1 0).take 4 == [12, 12, 12, 12] && (words g.mem 3 0).take 4 == [1, 1, 1, 1], s!"{(words g.mem 1 0).take 4} {(words g.mem 3 0).take 4}")]

namespace EvalCase
open AIRLean.Sem.GroupEval

def I32 : Ty := .int 32
def sx (b : UInt64) : Int := b.toUInt32.toInt32.toInt
def size : Ty → Nat | .int w => (w + 7) / 8 | .arr n t => n * size t | _ => 0

def enc : Ty → Val → R ByteArray
  | .int w, .int _ b => pure (leBytes ((w + 7) / 8) b)
  | .arr _ t, .agg es => es.foldlM (fun acc e => do pure (acc ++ (← enc t e))) ByteArray.empty
  | _, _ => throw (.unsupported "stub: encode")

def dec : Ty → ByteArray → R Val
  | .int w, b => pure (.int w (leWord b))
  | .arr n (.int 8), b => pure (.agg ((Array.range n).map fun i => .int 8 b[i]!.toUInt64))
  | _, _ => throw (.unsupported "stub: decode")

def cd : Codec := { size, enc, dec }

def privLoc : Val → R Loc
  | .ptr 0 ⟨a, off⟩ => if off ≥ 0 then pure ⟨0, a, off.toNat⟩ else throw (.unsupported "stub: offset")
  | _ => throw (.unsupported "stub: shared pointer in private memory")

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
  alloca m ty n _ := let a := m.size + 1; pure (withBuf m 0 a (size ty * n), .ptr 0 ⟨a, 0⟩)
  free m _ := m
  load m ty p _ := do dec ty (← heap.load m (← privLoc p) (size ty))
  store m ty v p _ := do heap.store m (← privLoc p) (← enc ty v)
  call _ name _ _ _ := throw (.unsupported s!"stub: call {name}")
  approx _ := false

def c (n : Int) : Value := .int I32 n
def l (n : String) : Value := .local n I32
def lb (n : String) : Value := .local n (.int 1)
def pTg : Ty := .ptr I32 3
def pDev : Ty := .ptr I32 1
def pPriv : Ty := .ptr I32 0
def i8p (as : Nat) : Ty := .ptr (.int 8) as
def memTy : Ty := .func .void [i8p 1, i8p 3, .int 64, .int 1] false
def lp (n : String) (t : Ty) : Value := .local n t
def I (res : String) (ty : Ty) (op : Op) (line : Nat) : Instr := { res := some res, ty, op, line }
def S (op : Op) (line : Nat) : Instr := { res := none, ty := .void, op, line }
def call (f : String) (ret : Ty) (args : List (Ty × Value)) : Op :=
  .call f (.func ret (args.map (·.1)) false) (args.map (·.2)) []
def params : List Param := [⟨I32, "tid", []⟩, ⟨pTg, "tg", []⟩, ⟨pDev, "out", []⟩]
def K (name : String) (is : List Instr) : Function :=
  { name, ret := .void, params, blocks := #[⟨"entry", (is ++ [S (.ret none) 99]).toArray⟩] }
def tg := lp "tg" pTg
def out := lp "out" pDev

def mod : Module := { functions := [
  K "exchange" [I "v" I32 (.bin .add (l "tid") (c 100)) 1, I "p" pTg (.gep I32 tg [l "tid"]) 2,
    S (.store (l "v") (lp "p" pTg) none) 3, S (call "air.wg.barrier" .void [(I32, c 2), (I32, c 1)]) 4,
    I "t1" I32 (.bin .add (l "tid") (c 1)) 5, I "j" I32 (.bin .urem (l "t1") (c 64)) 6,
    I "q" pTg (.gep I32 tg [l "j"]) 7, I "w" I32 (.load I32 (lp "q" pTg) none) 8,
    I "o" pDev (.gep I32 out [l "tid"]) 9, S (.store (l "w") (lp "o" pDev) none) 10],
  K "sum" [I "s" I32 (call "air.simd_sum.s.i32" I32 [(I32, l "tid")]) 20,
    I "o" pDev (.gep I32 out [l "tid"]) 21, S (.store (l "s") (lp "o" pDev) none) 22],
  K "atomic" [I "a" I32 (.atomicrmw .add out (c 1) .monotonic) 30, I "p1" pDev (.gep I32 out [c 1]) 31,
    I "b" I32 (call "air.atomic.global.add.u.i32" I32 [(pDev, lp "p1" pDev), (I32, c 1), (I32, c 0), (I32, c 2), (I32, c 1)]) 32,
    I "e" pTg (.gep I32 tg [l "tid"]) 33, S (.store (l "tid") (lp "e" pTg) none) 34, I "p2" pDev (.gep I32 out [c 2]) 35,
    I "t1" I32 (.bin .add (l "tid") (c 1)) 36,
    I "x" I32 (call "air.atomic.global.cmpxchg.weak.i32" I32 [(pDev, lp "p2" pDev), (pTg, lp "e" pTg), (I32, l "t1"), (I32, c 0), (I32, c 0), (I32, c 2), (I32, c 1)]) 37],
  K "caspriv" [I "e" pPriv (.alloca I32 none none) 120, S (.store (l "tid") (lp "e" pPriv) none) 121,
    I "p2" pDev (.gep I32 out [c 2]) 122, I "t1" I32 (.bin .add (l "tid") (c 2)) 123,
    I "x" I32 (call "air.atomic.global.cmpxchg.weak.i32" I32 [(pDev, lp "p2" pDev), (pPriv, lp "e" pPriv), (I32, l "t1"), (I32, c 0), (I32, c 0), (I32, c 2), (I32, c 1)]) 124,
    I "v" I32 (.load I32 (lp "e" pPriv) none) 125, I "t3" I32 (.bin .add (l "tid") (c 3)) 126,
    I "o" pDev (.gep I32 out [l "t3"]) 127, S (.store (l "v") (lp "o" pDev) none) 128],
  K "fadd" [I "f" (.float .float) (call "air.atomic.global.add.f32" (.float .float)
    [(pDev, out), (.float .float, .float (.float .float) 0x3f800000), (I32, c 0), (I32, c 2), (I32, c 1)]) 40],
  K "copy" [I "p" pTg (.gep I32 tg [l "tid"]) 50, I "pb" (i8p 3) (.cast .bitcast (lp "p" pTg) (i8p 3)) 51,
    I "tb" (.int 8) (.cast .trunc (l "tid") (.int 8)) 52,
    S (.call "llvm.memset.p3i8.i64" (.func .void [i8p 3, .int 8, .int 64, .int 1] false) [lp "pb" (i8p 3), .local "tb" (.int 8), .int (.int 64) 4, .int (.int 1) 0] []) 53,
    S (call "air.wg.barrier" .void [(I32, c 2), (I32, c 1)]) 54, I "r" I32 (.bin .sub (c 7) (l "tid")) 55,
    I "q" pTg (.gep I32 tg [l "r"]) 56, I "qb" (i8p 3) (.cast .bitcast (lp "q" pTg) (i8p 3)) 57,
    I "o" pDev (.gep I32 out [l "tid"]) 58, I "ob" (i8p 1) (.cast .bitcast (lp "o" pDev) (i8p 1)) 59,
    S (.call "llvm.memcpy.p1i8.p3i8.i64" memTy [lp "ob" (i8p 1), lp "qb" (i8p 3), .int (.int 64) 4, .int (.int 1) 0] []) 60,
    I "a" pPriv (.alloca I32 none none) 61, I "ab" (i8p 0) (.cast .bitcast (lp "a" pPriv) (i8p 0)) 62,
    S (.call "llvm.memcpy.p0i8.p3i8.i64" memTy [lp "ab" (i8p 0), lp "pb" (i8p 3), .int (.int 64) 4, .int (.int 1) 0] []) 63,
    I "v" I32 (.load I32 (lp "a" pPriv) none) 64, I "t2" I32 (.bin .add (l "tid") (c 8)) 65,
    I "o2" pDev (.gep I32 out [l "t2"]) 66, S (.store (l "v") (lp "o2" pDev) none) 67],
  { name := "prio", ret := .void, params, blocks := #[
    ⟨"entry", #[I "c" (.int 1) (.icmp .ult (l "tid") (c 10)) 69, S (.condbr (lb "c") "a" "b") 69]⟩,
    ⟨"a", #[I "s" I32 (call "air.simd_sum.s.i32" I32 [(I32, l "tid")]) 70, S (.ret none) 71]⟩,
    ⟨"b", #[I "s2" I32 (call "air.simd_sum.s.i32" I32 [(I32, l "tid")]) 80, S (.ret none) 81]⟩] },
  { name := "fill", ret := .void, params, blocks := #[
    ⟨"entry", #[I "z" (.int 1) (.icmp .eq (l "tid") (c 0)) 90, S (.condbr (lb "z") "x" "f") 90]⟩,
    ⟨"x", #[S (.ret none) 91]⟩,
    ⟨"f", #[I "s" I32 (call "air.simd_shuffle_and_fill_down.i32" I32 [(I32, l "tid"), (I32, c 99), (I32, c 1), (I32, c 8)]) 92,
      I "o" pDev (.gep I32 out [l "tid"]) 93, S (.store (l "s") (lp "o" pDev) none) 94, S (.ret none) 95]⟩] }] }

def prog : Eval.Prog := Eval.prepare stub mod (fun _ => none)
def ctx (n j : Nat) : ThreadCtx :=
  { tg := ⟨0, 0, 0⟩, lid := ⟨j, 0, 0⟩, tsz := ⟨n, 1, 1⟩, dispatchTsz := ⟨n, 1, 1⟩, tgs := ⟨1, 1, 1⟩, grid := ⟨n, 1, 1⟩, tidx := j }

def thread (fn : String) (n j : Nat) : Th Heap :=
  match Eval.start prog (ctx n j) ((prog.find? fn).getD 0) #[.int 32 j.toUInt64, .ptr 3 ⟨0, 0⟩, .ptr 1 ⟨1, 0⟩] with
  | .ok t => { t, pm := {} } | .error _ => default

def nx : Th Heap → Yield (Th Heap) Heap := GroupEval.next stub prog cd 100000

def run (fn : String) (n : Nat) (sch : List Choice := []) : St (Th Heap) Heap × Option Stop :=
  ended (loop nx heap 100000 (start nx (thread fn n) n 0 (withBuf (withBuf {} 1 1 1024) 3 0 1024)) sch)

def cases : IO Bool := do
  let (st, stop) := run "exchange" 64
  let rev := (List.range 64).reverse.map Choice.run
  let (st2, stop2) := run "exchange" 64 (rev ++ rev ++ rev)
  let (ss, sstop) := run "sum" 40
  let (sa, astop) := run "atomic" 8
  let (sc, cstop) := run "caspriv" 4
  let (sf, fstop) := run "fadd" 3
  let (scp, cpstop) := run "copy" 8
  let rep (t : Nat) : Nat := t * 0x01010101
  let (sp, pstop) := run "prio" 32
  let g := runGrid nx heap (fun _ j => thread "fill" 8 j) (fun _ m => m) (fun _ => []) 100000
    (fun acc _ ths => acc ++ ths.toList.flatMap (·.state.inactive.toList)) []
    [(0, 8)] (withBuf (withBuf {} 1 1 1024) 3 0 1024)
  checkAll [
    ("eval-exchange", stop.isNone && (words st.mem 1 1).take 64 == (List.range 64).map (fun t => (t + 1) % 64 + 100), s!"{repr stop} {(words st.mem 1 1).take 4}"),
    ("eval-exchange-clean", st.syncs == 0 && st.notes.isEmpty && st.log.size == 3 * 64 && st.log.toList.all (fun r => r.epoch == (if r.loc.alloc == 1 || r.kind == .r then 1 else 0)), s!"{st.syncs} {st.log.size}"),
    ("eval-exchange-reversed", stop2.isNone && words st2.mem 1 1 == words st.mem 1 1 && st2.log.size == st.log.size && st2.log[0]?.map (·.thread) == some 63, s!"{repr stop2}"),
    ("eval-simd-sum", sstop.isNone && (words ss.mem 1 1).take 40 == (List.range 40).map (fun t => if t < 32 then 496 else 284) && ss.ths.all (·.state.inactive.isEmpty), s!"{repr sstop} {(words ss.mem 1 1).take 40}"),
    ("eval-atomic", astop.isNone && (words sa.mem 1 1).take 3 == [8, 8, 8] && sa.syncs == 24, s!"{repr astop} {(words sa.mem 1 1).take 3} {sa.syncs}"),
    ("eval-cmpxchg-private-expected", cstop.isNone && (words sc.mem 1 1).take 7 == [0, 0, 4, 0, 2, 2, 4], s!"{repr cstop} {(words sc.mem 1 1).take 7}"),
    ("eval-float-atomic", fstop.isNone && (words sf.mem 1 1).take 1 == [0x40400000], s!"{repr fstop} {(words sf.mem 1 1).take 1}"),
    ("eval-memcpy-memset", cpstop.isNone && scp.syncs == 0 && (words scp.mem 1 1).take 16 == (List.range 8).map (fun t => rep (7 - t)) ++ (List.range 8).map rep && scp.log.toList.map (·.kind) == List.replicate 8 .w ++ (List.range 8).flatMap (fun _ => [.r, .w, .r, .w]), s!"{repr cpstop} {(words scp.mem 1 1).take 16} {scp.log.size}"),
    ("eval-collective-priority", pstop.isNone && sp.notes.toList == [.partialColl 0 0 80], s!"{repr sp.notes}"),
    ("eval-fill-constant", g.stop.isNone && (words g.mem 1 1).take 8 == [0, 2, 3, 4, 5, 6, 7, 99] && g.out == [92], s!"{repr g.stop} {(words g.mem 1 1).take 8} {g.out}")]

def table : String → Option String
  | "exchange" => some (tblOf (run "exchange" 64).1.log)
  | "atomic" => some (tblOf (run "atomic" 8).1.log)
  | "copy" => some (tblOf (run "copy" 8).1.log)
  | _ => none

end EvalCase

def table : String → Option String
  | "exchange" => some (tblOf (run1 (exchange 64) 64).1.log)
  | "racy" => some (tblOf (run1 (exchangeRacy 4) 4).1.log)
  | "counter" => some (tblOf (run1 counter 8).1.log)
  | "grid" =>
    let g := runGrid next heap (fun tg t => .store (dev 0 (4 * t)) (u32 tg) .done) (fun _ m => m) (fun _ => [])
      1000 (fun _ _ _ => ()) () [(0, 2), (1, 2)] (withBuf {} 1 0 64)
    some (tblOf g.log)
  | _ => none

private def fixedKinds : List (String × CollKind) := [
  ("any", .any), ("all", .all), ("is_first", .isFirst), ("shuffle", .shuffle), ("broadcast", .broadcast),
  ("shuffle_down", .shuffleDown), ("shuffle_up", .shuffleUp), ("shuffle_xor", .shuffleXor),
  ("shuffle_rotate_down", .rotateDown), ("shuffle_rotate_up", .rotateUp), ("broadcast_first", .broadcastFirst)]

private def redOps : List (String × RedOp) := [
  ("sum", .sum), ("product", .product), ("min", .min), ("max", .max), ("and", .and), ("or", .or), ("xor", .xor)]

def kindOf (k : String) (w s incl cf : Nat) : Option CollKind :=
  if let some fk := fixedKinds.lookup k then some fk
  else if let some op := redOps.lookup k then some (.reduce op (s == 1))
  else match k with
    | "prefix_sum" => some (.scan .sum (s == 1) (incl == 1))
    | "prefix_product" => some (.scan .product (s == 1) (incl == 1))
    | "ballot" => some (.ballot w) | "active_threads_mask" => some (.activeMask w)
    | "shuffle_and_fill_up" => some (.fillUp (cf == 1)) | "shuffle_and_fill_down" => some (.fillDown (cf == 1))
    | _ => none

private def runMaskColl (spec : Coll) (msk nargs : Nat) (toks : List String)
    (parseArg : String → Option Val) (fmtOut : Out → String) : String := Id.run do
  let mut vals := toks
  let mut act : Array (Option (Array Val)) := Array.replicate SIMD none
  for l in [0:SIMD] do
    if (msk >>> l) % 2 == 1 then
      if vals.length < nargs then return "err parse"
      let some vs := (vals.take nargs).mapM parseArg | return "err parse"
      act := act.set! l (some vs.toArray)
      vals := vals.drop nargs
  match collAll spec act with
  | .error _ => "err"
  | .ok outs => " ".intercalate <| (List.range SIMD).map fun l =>
      if (msk >>> l) % 2 == 0 then "-" else fmtOut outs[l]!

def collLine (line : String) : String := Id.run do
  let ws := splitWords line
  let some head := ws[0]? | return "err parse"
  let some nums := (ws.drop 1).mapM String.toNat? | return "err parse"
  let [quad, w, s, incl, cf, msk, nargs] := nums.take 7 | return "err parse"
  let some k := kindOf head w s incl cf | return "err kind"
  runMaskColl { kind := k, quad := quad == 1 } msk nargs (ws.drop 8)
    (fun t => t.toNat?.map fun v => .int w v.toUInt64)
    (fun o => if o.approx then "approx" else s!"{valNat o.val}{if o.inactive then "!" else ""}")

def fcollLine (line : String) : String := Id.run do
  let ws := splitWords line
  let some head := ws[0]? | return "err parse"
  let fmt? : String → Option FKind | "0" => some .float | "1" => some .half | "2" => some .bfloat | _ => none
  let leaf? (k : FKind) (x : String) : Option Val :=
    if x == "p" then some (.poison (.float k)) else x.toNat?.map fun n => .flt k n.toUInt64
  let hexOf : Val → String | .flt _ b => String.ofList (Nat.toDigits 16 b.toNat) | .poison _ => "P" | _ => "?"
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
    return match collAll { kind := .mma k, ftz := ftzStr == "1" } act with
      | .error _ => "err"
      | .ok outs => " ".intercalate <| outs.toList.map fun o => match o.val with
        | .vec es => match es[0]?, es[1]? with | some e0, some e1 => s!"{hexOf e0} {hexOf e1}" | _, _ => "?"
        | _ => "?"
  let [kd, quad, f, ftz, incl, mskStr] := ws.take 6 | return "err parse"
  let some k := fmt? f | return "err parse"
  let some msk := mskStr.toNat? | return "err parse"
  let some op := (match kd with
    | "sum" | "prefix_sum" => some .sum | "product" | "prefix_product" => some .product
    | "min" | "prefix_min" => some .min | "max" | "prefix_max" => some .max | _ => none : Option RedOp)
    | return "err kind"
  let kind := if kd.startsWith "prefix_" then CollKind.scan op false (incl == "1") else .reduce op false
  runMaskColl { kind, quad := quad == "1", ftz := ftz == "1" } msk 1 (ws.drop 6) (leaf? k) (fun o => hexOf o.val)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check"] => return (if ← scenarios then 0 else 1)
  | ["eval"] => return (if ← EvalCase.cases then 0 else 1)
  | ["table", n] => match (if n.startsWith "eval-" then EvalCase.table (n.drop 5).toString else table n) with
    | some t => IO.print t; return 0
    | none => IO.eprintln s!"unknown table {n}"; return 2
  | ["coll"] => runLinesIO fun line => pure (some (collLine line))
  | ["fcoll"] => runLinesIO fun line => pure (some (fcollLine line))
  | _ => IO.eprintln "usage: grouptest check | eval | table NAME | coll | fcoll"; return 2

end AIRLean.Cmd.GroupTest
