import AIRLean.Sem.Eval

namespace AIRLean.Cmd.EvalTest

/-!
`lake exe airlean-test evaltest`: the single-thread evaluator (`AIRLean.Sem.Eval`) on hand-built programs,
with stub primitives (i32 `add sub mul`, `icmp`, and a memory of 4-byte cells). Prints
`ok NAME` or `FAIL NAME: ...` per case and exits 1 on a failure.
`lake exe airlean-test evaltest bench N`: steps per second of a loop of `N` iterations (4 steps each).
-/

open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-! ## Stub primitives -/

/-- Allocation `k` is cell array `k - 1`; `none` once freed. Cells hold 4 bytes. -/
abbrev Mem := Array (Option (Array Val))

def i32 : Ty := .int 32

def cells : Ty → Option Nat
  | .int 32 => some 1
  | .arr n (.int 32) => some n
  | _ => none

def access (m : Mem) (p : Val) (write : Bool) : R (Nat × Array Val × Nat) :=
  match p with
  | .ptr _ ⟨a, off⟩ =>
    if a == 0 then throw (.nullDeref write) else
    match m[a - 1]? with
    | some (some cs) =>
      if off ≥ 0 ∧ off % 4 = 0 ∧ off.toNat / 4 < cs.size then pure (a - 1, cs, off.toNat / 4)
      else throw (.oob a off 4 (4 * cs.size) write)
    | some none => throw (.dead a write)
    | none => throw (.unsupported "no such allocation")
  | _ => throw (.unsupported "stub: address")

/-- Comparison results as shared constants: no allocation per `icmp`. -/
def okTrue : R Val := .ok (.int 1 1)
def okFalse : R Val := .ok (.int 1 0)

def stub : Ops Mem where
  ibin op _ _ x y := match op, x, y with
    | .add, .int 32 a, .int 32 b => pure (.int 32 ((a + b) &&& mask 32))
    | .sub, .int 32 a, .int 32 b => pure (.int 32 ((a - b) &&& mask 32))
    | .mul, .int 32 a, .int 32 b => pure (.int 32 ((a * b) &&& mask 32))
    | _, _, _ => throw (.unsupported "stub: ibin")
  icmp p _ x y := match x, y with
    | .int 32 a, .int 32 b =>
      let sa := a.toUInt32.toInt32
      let sb := b.toUInt32.toInt32
      let r := match p with
        | .eq => a == b | .ne => a != b | .ult => a < b | .ule => a ≤ b
        | .ugt => a > b | .uge => a ≥ b | .slt => sa < sb | .sle => sa ≤ sb
        | .sgt => sa > sb | .sge => sa ≥ sb
      if r then okTrue else okFalse
    | _, _ => throw (.unsupported "stub: icmp")
  fbin _ _ _ _ _ := throw (.unsupported "stub: fbin")
  fneg _ _ _ := throw (.unsupported "stub: fneg")
  fcmp _ _ _ _ _ := throw (.unsupported "stub: fcmp")
  icast _ _ _ _ := throw (.unsupported "stub: icast")
  fcast _ _ _ _ _ := throw (.unsupported "stub: fcast")
  pcast _ _ _ _ := throw (.unsupported "stub: pcast")
  bitcast _ _ _ := throw (.unsupported "stub: bitcast")
  pcmp _ _ _ := throw (.unsupported "stub: pcmp")
  gep src _ b idx := match b, src, idx.toList with
    | .ptr as ⟨a, off⟩, .int 32, [.int _ i] => pure (.ptr as ⟨a, off + 4 * (i.toUInt32.toInt32.toInt)⟩)
    | .ptr as ⟨a, off⟩, .arr n (.int 32), [.int _ i, .int _ j] =>
      pure (.ptr as ⟨a, off + 4 * n * i.toUInt32.toInt32.toInt + 4 * j.toUInt32.toInt32.toInt⟩)
    | _, _, _ => throw (.unsupported "stub: gep")
  alloca m ty n _ := match cells ty with
    | some k => pure (m.push (some (Array.replicate (k * n) (.undef i32))), .ptr 0 ⟨m.size + 1, 0⟩)
    | none => throw (.unsupported "stub: alloca type")
  free m p := match p with
    | .ptr _ ⟨a, _⟩ => m.set! (a - 1) none
    | _ => m
  load m ty p _ := do
    unless ty == i32 do throw (.unsupported "stub: load type")
    let (_, cs, i) ← access m p false
    pure cs[i]!
  store m ty v p _ := do
    unless ty == i32 do throw (.unsupported "stub: store type")
    let (a, cs, i) ← access m p true
    pure (m.set! a (some (cs.set! i v)))
  call ctx name ty _ m := match name with
    | "test.gid" => do pure (some (← ctx.builtin "air.thread_position_in_grid" ty), m)
    | _ => throw (.unsupported s!"stub: call {name}")
  approx _ := false

/-! ## Program builders -/

def c (n : Int) : Value := .int i32 n
def b1 (n : Int) : Value := .int (.int 1) n
def l (n : String) : Value := .local n i32
def lb (n : String) : Value := .local n (.int 1)
def p32 : Ty := .ptr i32 0
def lp (n : String) : Value := .local n p32
def I (res : String) (ty : Ty) (op : Op) (line : Nat) : Instr := { res := some res, ty, op, line }
def S (op : Op) (line : Nat) : Instr := { res := none, ty := .void, op, line }
def B (label : String) (is : List Instr) : Block := ⟨label, is.toArray⟩
def F (name : String) (ret : Ty) (params : List String) (bs : List Block) : Function :=
  { name, ret, params := params.map fun n => { ty := i32, name := n }, blocks := bs.toArray }

/-- `sum(n) = 0 + 1 + ... + (n - 1)` (for `n ≥ 1`), 4 steps per iteration. -/
def sumFn : Function := F "sum" i32 ["n"] [
  B "entry" [S (.br "loop") 1],
  B "loop" [
    I "i" i32 (.phi [(c 0, "entry"), (l "i1", "loop")]) 2,
    I "s" i32 (.phi [(c 0, "entry"), (l "s1", "loop")]) 3,
    I "s1" i32 (.bin .add (l "s") (l "i")) 4,
    I "i1" i32 (.bin .add (l "i") (c 1)) 5,
    I "c" (.int 1) (.icmp .slt (l "i1") (l "n")) 6,
    S (.condbr (lb "c") "loop" "exit") 7],
  B "exit" [S (.ret (some (l "s1"))) 8]]

/-- `a` and `b` swap through phis each iteration: returns 1 for odd `n`, 2 for even `n`. -/
def swapFn : Function := F "swap" i32 ["n"] [
  B "entry" [S (.br "loop") 10],
  B "loop" [
    I "a" i32 (.phi [(c 1, "entry"), (l "b", "loop")]) 11,
    I "b" i32 (.phi [(c 2, "entry"), (l "a", "loop")]) 12,
    I "i" i32 (.phi [(c 0, "entry"), (l "i1", "loop")]) 13,
    I "i1" i32 (.bin .add (l "i") (c 1)) 14,
    I "c" (.int 1) (.icmp .slt (l "i1") (l "n")) 15,
    S (.condbr (lb "c") "loop" "exit") 16],
  B "exit" [S (.ret (some (l "a"))) 17]]

def fnTy : Ty := .func i32 [i32] false

def incFn : Function := F "inc" i32 ["x"] [
  B "entry" [I "y" i32 (.bin .add (l "x") (c 1)) 20, S (.ret (some (l "y"))) 21]]

def twiceFn : Function := F "twice" i32 ["n"] [
  B "entry" [
    I "a" i32 (.call "inc" fnTy [l "n"] []) 22,
    I "b" i32 (.call "inc" fnTy [l "a"] []) 23,
    S (.ret (some (l "b"))) 24]]

/-- `rec(n) = n == 0 ? 0 : rec(n - 1) + 1` -/
def recFn : Function := F "rec" i32 ["n"] [
  B "entry" [
    I "z" (.int 1) (.icmp .eq (l "n") (c 0)) 30,
    S (.condbr (lb "z") "base" "step") 31],
  B "base" [S (.ret (some (c 0))) 32],
  B "step" [
    I "m" i32 (.bin .sub (l "n") (c 1)) 33,
    I "r" i32 (.call "rec" fnTy [l "m"] []) 34,
    I "r1" i32 (.bin .add (l "r") (c 1)) 35,
    S (.ret (some (l "r1"))) 36]]

def memFn : Function := F "mem" i32 [] [
  B "entry" [
    I "p" p32 (.alloca i32 none none) 40,
    S (.store (c 7) (lp "p") none) 41,
    I "v" i32 (.load i32 (lp "p") none) 42,
    S (.ret (some (l "v"))) 43]]

def escFn : Function := { F "esc" p32 [] [
  B "entry" [
    I "p" p32 (.alloca i32 none none) 44,
    S (.store (c 5) (lp "p") none) 45,
    S (.ret (some (lp "p"))) 46]] with ret := p32 }

def uafFn : Function := F "uaf" i32 [] [
  B "entry" [
    I "p" p32 (.call "esc" (.func p32 [] false) [] []) 47,
    I "v" i32 (.load i32 (lp "p") none) 48,
    S (.ret (some (l "v"))) 49]]

def arr4 : Ty := .arr 4 i32

def oobFn : Function := F "oob" i32 [] [
  B "entry" [
    I "a" (.ptr arr4 0) (.alloca arr4 none none) 50,
    I "q" p32 (.gep arr4 (.local "a" (.ptr arr4 0)) [c 0, c 5]) 51,
    I "v" i32 (.load i32 (lp "q") none) 52,
    S (.ret (some (l "v"))) 53]]

def uninitFn : Function := F "uninit" i32 [] [
  B "entry" [
    I "p" p32 (.alloca i32 none none) 54,
    I "v" i32 (.load i32 (lp "p") none) 55,
    I "w" i32 (.bin .add (l "v") (c 1)) 56,
    S (.ret (some (l "w"))) 57]]

def poisonBrFn : Function := F "poisonbr" i32 [] [
  B "entry" [
    I "x" (.int 1) (.icmp .eq (.poison i32) (c 1)) 60,
    S (.condbr (lb "x") "a" "a") 61],
  B "a" [S (.ret (some (c 0))) 62]]

def undefAddFn : Function := F "undefadd" i32 [] [
  B "entry" [I "x" i32 (.bin .add (.undef i32) (c 5)) 63, S (.ret (some (l "x"))) 64]]

def poisonAddFn : Function := F "poisonadd" i32 [] [
  B "entry" [I "x" i32 (.bin .add (.poison i32) (c 5)) 65, S (.ret (some (l "x"))) 66]]

def undefDivFn : Function := F "undefdiv" i32 [] [
  B "entry" [I "x" i32 (.bin .udiv (c 5) (.undef i32)) 67, S (.ret (some (l "x"))) 68]]

def selectFn : Function := F "select" i32 [] [
  B "entry" [
    I "a" i32 (.select (b1 1) (c 3) (c 4)) 69,
    I "b" i32 (.select (.poison (.int 1)) (c 3) (c 4)) 70,
    I "f" i32 (.freeze (l "b")) 71,
    I "r" i32 (.bin .add (l "a") (l "f")) 72,
    S (.ret (some (l "r"))) 73]]

def spinFn : Function := F "spin" .void [] [B "entry" [S (.br "entry") 80]]

def syncFn : Function := F "sync" i32 [] [
  B "entry" [
    S (.call "air.wg.barrier" (.func .void [i32, i32] false) [c 2, c 1] []) 81,
    I "r" i32 (.call "air.simd_sum.s.i32" fnTy [c 9] []) 82,
    S (.ret (some (l "r"))) 83]]

def gidFn : Function := F "gid" i32 [] [
  B "entry" [I "g" i32 (.call "test.gid" (.func i32 [] false) [] []) 84,
    S (.ret (some (l "g"))) 85]]

def badFn : Function := F "bad" i32 [] [
  B "entry" [S (.ret (some (l "nope"))) 90]]

/-- `%z` is defined only in a block the run never enters. -/
def beforeDefFn : Function := F "beforedef" i32 [] [
  B "entry" [S (.br "b") 91],
  B "a" [I "z" i32 (.bin .add (c 1) (c 1)) 92, S (.br "b") 93],
  B "b" [I "w" i32 (.phi [(l "z", "a"), (l "z", "entry")]) 94,
    I "v" i32 (.bin .add (l "w") (c 0)) 95, S (.ret (some (l "v"))) 96]]

def switchFn : Function := F "sw" i32 ["n"] [
  B "entry" [S (.switch (l "n") "d" [(1, "one"), (-1, "neg")]) 100],
  B "one" [S (.ret (some (c 10))) 101],
  B "neg" [S (.ret (some (c 20))) 102],
  B "d" [S (.ret (some (c 30))) 103]]

def v2 : Ty := .vec 2 i32
def lv (n : String) : Value := .local n v2

/-- Lane-wise `add`, `insertelement`, `shufflevector` (with an undef lane), `extractelement`. -/
def vecFn : Function := F "vec" i32 [] [
  B "entry" [
    I "v" v2 (.bin .add (.agg v2 [c 1, c 2]) (.agg v2 [c 10, c 20])) 110,
    I "w" v2 (.insertelement (lv "v") (c 5) (c 0)) 111,
    I "s" (.vec 3 i32) (.shufflevector (lv "w") (lv "w") [some 1, some 0, none]) 112,
    I "e" i32 (.extractelement (.local "s" (.vec 3 i32)) (c 1)) 113,
    I "u" i32 (.extractelement (.local "s" (.vec 3 i32)) (c 2)) 114,
    I "x" i32 (.extractelement (lv "w") (c 1)) 115,
    I "y" i32 (.bin .add (l "e") (l "x")) 116,
    I "z" i32 (.bin .add (l "y") (l "u")) 117,
    S (.ret (some (l "z"))) 118]]

def atomicFn : Function := F "atomic" i32 [] [
  B "entry" [
    I "p" p32 (.alloca i32 none none) 120,
    I "o" i32 (.atomicrmw .add (lp "p") (c 1) .monotonic) 121,
    S (.ret (some (l "o"))) 122]]

def pDev : Ty := .ptr i32 1
def i8p (as : Nat) : Ty := .ptr (.int 8) as

/-- A private store and load, then a load and a store of device memory and a `memcpy` from it:
events under `yieldShared`. -/
def sharedFn : Function := { F "shared" i32 [] [
  B "entry" [
    I "p" p32 (.alloca i32 none none) 130,
    S (.store (c 7) (lp "p") none) 131,
    I "v" i32 (.load i32 (lp "p") none) 132,
    I "w" i32 (.load i32 (.local "d" pDev) none) 133,
    S (.store (c 5) (.local "d" pDev) none) 134,
    S (.call "llvm.memcpy.p0i8.p1i8.i64" (.func .void [i8p 0, i8p 1, .int 64, .int 1] false)
      [.local "pb" (i8p 0), .local "db" (i8p 1), .int (.int 64) 4, .int (.int 1) 0] []) 135,
    S (.ret (some (l "v"))) 136]] with params := [{ ty := pDev, name := "d" },
      { ty := i8p 0, name := "pb" }, { ty := i8p 1, name := "db" }] }

/-- Collectives in blocks whose reverse post-order differs from their order in the function:
the search goes `entry → a → join`, then `b`, so the order is entry, b, a, join. -/
def rpoFn : Function := F "rpo" i32 ["x"] [
  B "entry" [I "c" (.int 1) (.icmp .eq (l "x") (c 0)) 140, S (.condbr (lb "c") "a" "b") 141],
  B "a" [I "r" i32 (.call "air.simd_shuffle_and_fill_up.i32" (.func i32 [i32, i32, i32] false)
    [l "x", c 3, c 1] []) 142, S (.br "join") 143],
  B "b" [S (.call "air.simdgroup.barrier" (.func .void [i32, i32] false) [c 2, c 1] []) 144,
    S (.br "join") 145],
  B "join" [S (.call "air.wg.barrier" (.func .void [i32, i32] false) [c 2, c 1] []) 146,
    S (.ret (some (c 0))) 147]]

def testMod : Module := { functions := [sumFn, swapFn, incFn, twiceFn, recFn, memFn, escFn,
  uafFn, oobFn, uninitFn, poisonBrFn, undefAddFn, poisonAddFn, undefDivFn, selectFn, spinFn,
  syncFn, gidFn, badFn, beforeDefFn, switchFn, vecFn, atomicFn, sharedFn, rpoFn] }

def ctx0 : ThreadCtx where
  tg := ⟨2, 0, 0⟩
  lid := ⟨5, 0, 0⟩
  tsz := ⟨32, 1, 1⟩
  dispatchTsz := ⟨32, 1, 1⟩
  tgs := ⟨4, 1, 1⟩
  grid := ⟨128, 1, 1⟩
  tidx := 5

def prog : Prog := prepare stub testMod (fun _ => none)

def noHook : Hook Unit := fun _ _ _ _ => ()

/-- Run `fn(args)` to its first event (budget `n`). -/
def go (fn : String) (args : List Int) (n : Nat := 1000000) : ThreadEvent × Thread :=
  match prog.find? fn with
  | none => (.fault (.unsupported "no function") 0, default)
  | some i => match start prog ctx0 i (args.map (fun a => Val.int 32 (intBits 32 a))).toArray with
    | .error f => (.fault f 0, default)
    | .ok t => let (e, t, _, _) := runEvent stub prog noHook n t #[] (); (e, t)

def showEv (e : ThreadEvent) : String := match e with
  | .done (some (.int _ b)) => s!"ret {b}"
  | .done (some (.poison _)) => "ret poison"
  | .done none => "ret"
  | .fault f line => s!"fault {reprStr f} at {line}"
  | .barrier s _ prio line => s!"barrier simd={s} prio={prio} at {line}"
  | .simd op _ _ consts prio line => s!"simd {op} {consts} prio={prio} at {line}"
  | .load _ (.ptr as p) _ line => s!"load {as}:{p.alloc}:{p.off} at {line}"
  | .store _ (.int _ v) (.ptr as p) _ line => s!"store {v} to {as}:{p.alloc}:{p.off} at {line}"
  | .call name _ args line => s!"call {name} {args.size} at {line}"
  | .atomic (.rmw op _) _ (.ptr _ p) vs line => s!"atomic {reprStr op} {p.alloc} {vs.size} at {line}"
  | e => reprStr e

/-- The program with shared accesses as events. -/
def sprog : Prog := { prog with yieldShared := true }

/-- `shared(d, pb, db)` with `d` device word 0 of buffer 9, run event by event (answers: the
load gets 11), events joined by `; `. Without `yieldShared` the device load reaches the stub
memory, which has no buffer 9. -/
def sharedCase (q : Prog) : String := Id.run do
  let some i := q.find? "shared" | return "no function"
  let .ok t := start q ctx0 i #[.ptr 1 ⟨9, 0⟩, .ptr 0 ⟨1, 0⟩, .ptr 1 ⟨9, 0⟩] | return "start"
  let mut t := t
  let mut m : Mem := #[]
  let mut out : Array String := #[]
  for _ in [0:6] do
    let (e, t', m', _) := runEvent stub q noHook 100 t m ()
    out := out.push (showEv e)
    m := m'
    match e with
    | .load .. => t := resume t' (some (.int 32 11))
    | .done _ | .fault .. => break
    | _ => t := resume t' none
  return "; ".intercalate out.toList

def hi (rpo : Nat) (line : Nat) : String := toString (prioOf rpo line)

def cases : List (String × String × String) := [
  ("sum", showEv (go "sum" [10]).1, "ret 45"),
  ("sum-one", showEv (go "sum" [1]).1, "ret 0"),
  ("swap-odd", showEv (go "swap" [3]).1, "ret 1"),
  ("swap-even", showEv (go "swap" [4]).1, "ret 2"),
  ("calls", showEv (go "twice" [40]).1, "ret 42"),
  ("recursion", showEv (go "rec" [100]).1, "ret 100"),
  ("recursion-depth", showEv (go "rec" [1000]).1, "fault AIRLean.Sem.Fault.unsupported \"call depth above 256\" at 34"),
  ("alloca", showEv (go "mem" []).1, "ret 7"),
  ("use-after-return", showEv (go "uaf" []).1, "fault AIRLean.Sem.Fault.dead 1 false at 48"),
  ("oob", showEv (go "oob" []).1, "fault AIRLean.Sem.Fault.oob 1 20 4 16 false at 52"),
  ("uninit-load-is-undef", showEv (go "uninit" []).1, "ret 1"),
  ("poison-branch", showEv (go "poisonbr" []).1, "fault AIRLean.Sem.Fault.poisonUse \"branch condition\" at 61"),
  ("undef-add", showEv (go "undefadd" []).1, "ret 5"),
  ("undef-note", toString ((go "undefadd" []).2.notes &&& noteUndef), "1"),
  ("no-undef-note", toString ((go "sum" [3]).2.notes &&& noteUndef), "0"),
  ("poison-add", showEv (go "poisonadd" []).1, "ret poison"),
  ("undef-divisor", showEv (go "undefdiv" []).1, "fault AIRLean.Sem.Fault.poisonUse \"divisor\" at 67"),
  ("select-freeze", showEv (go "select" []).1, "ret 3"),
  ("budget", showEv (go "spin" [] 100).1, "fault AIRLean.Sem.Fault.budget at 0"),
  ("budget-steps", toString (go "spin" [] 100).2.steps, "100"),
  ("fault-steps", toString (go "poisonbr" []).2.steps, "2"),
  ("barrier", showEv (go "sync" []).1, s!"barrier simd=false prio={hi 0 81} at 81"),
  ("builtin", showEv (go "gid" []).1, "ret 69"),
  ("undefined-local", showEv (go "bad" []).1, "fault AIRLean.Sem.Fault.unsupported \"undefined local %nope\" at 90"),
  ("use-before-def", showEv (go "beforedef" []).1, "fault AIRLean.Sem.Fault.unsupported \"use of a local before its definition\" at 95"),
  ("switch", showEv (go "sw" [1]).1, "ret 10"),
  ("switch-neg", showEv (go "sw" [-1]).1, "ret 20"),
  ("switch-default", showEv (go "sw" [7]).1, "ret 30"),
  ("vector", showEv (go "vec" []).1, "ret 27"),
  ("vector-undef-note", toString ((go "vec" []).2.notes &&& noteUndef), "1"),
  ("atomic", showEv (go "atomic" []).1, "atomic AIRLean.IR.RmwOp.add 1 1 at 121"),
  ("shared-events", sharedCase sprog, "load 1:9:0 at 133; store 5 to 1:9:0 at 134; " ++
    "call llvm.memcpy.p0i8.p1i8.i64 4 at 135; ret 7"),
  ("shared-without-yield", sharedCase prog,
    "fault AIRLean.Sem.Fault.unsupported \"no such allocation\" at 133"),
  ("rpo", toString (rpoOf #[[1, 2], [3], [3], []]), "#[0, 2, 1, 3]"),
  ("rpo-unreachable", toString (rpoOf #[[2], [0], []]), "#[0, 0, 1]"),
  ("prio-simd-consts", showEv (go "rpo" [0]).1,
    s!"simd air.simd_shuffle_and_fill_up.i32 #[false, true, true] prio={hi 2 142} at 142"),
  ("prio-sgbarrier", showEv (go "rpo" [1]).1, s!"barrier simd=true prio={hi 1 144} at 144")]

/-- The scheduler's side: answer the barrier, then the collective with 42. -/
def resumeCase : String := Id.run do
  let (e1, t1) := go "sync" []
  let (e2, t2, m2, _) := runEvent stub prog noHook 100 (resume t1 none) #[] ()
  let (e3, _, _, _) := runEvent stub prog noHook 100 (resume t2 (some (.int 32 42))) m2 ()
  return s!"{showEv e1}; {showEv e2}; {showEv e3}"

/-- The trace hook sees every produced value: three per iteration of `sum(5)` (phis are
not steps of their own), then the value `ret` returns. -/
def traceCase : String :=
  match start prog ctx0 (prog.find? "sum").get! #[.int 32 5] with
  | .ok t =>
    let (_, _, _, lines) := runEvent stub prog (fun (acc : Array Nat) line _ _ => acc.push line)
      1000 t #[] #[]
    toString lines
  | .error _ => "start failed"

def bench (n : Nat) : IO Unit := do
  let some i := prog.find? "sum" | throw (IO.userError "no sum")
  let .ok t := start prog ctx0 i #[.int 32 (intBits 32 n)] | throw (IO.userError "start")
  let t0 ← IO.monoNanosNow
  let (e, t, _, _) := runEvent stub prog noHook (10 * n + 10) t #[] ()
  let t1 ← IO.monoNanosNow
  let ns := t1 - t0
  IO.println s!"bench {showEv e} steps={t.steps} ms={ns / 1000000} rate={t.steps * 1000000000 / max ns 1}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["bench", n] =>
    match n.toNat? with
    | some nVal => bench nVal; return 0
    | none => IO.eprintln s!"usage: evaltest bench N (bad N: {n})"; return 2
  | [] =>
    let all := cases ++ [("resume", resumeCase, s!"barrier simd=false prio={hi 0 81} at 81; " ++
        s!"simd air.simd_sum.s.i32 #[true] prio={hi 0 82} at 82; ret 42"),
      ("trace", traceCase, "#[4, 5, 6, 4, 5, 6, 4, 5, 6, 4, 5, 6, 4, 5, 6, 8]")]
    let mut bad := 0
    for (name, got, want) in all do
      if got == want then IO.println s!"ok {name}"
      else
        IO.println s!"FAIL {name}: got {got}, want {want}"
        bad := bad + 1
    IO.println s!"passed {all.length - bad} failed {bad}"
    return if bad == 0 then 0 else 1
  | _ =>
    IO.eprintln "usage: evaltest [bench N]"
    return 2

end AIRLean.Cmd.EvalTest
