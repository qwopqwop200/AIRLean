import AIRLean.Sem.ApproxRules
import AIRLean.Sem.Concrete

/-!
# Stage D's reference run (`airlean/gpu/diffexec.py`)

Stage D compares the GPU's output bytes with a reference run on the same AIR. The reference is
the finder's run (`Sem.Finder`; `lake exe airlean-bin leaneval` on a case with a `diffexec` key) with what
this file adds to it:

* **Approximations** (`mark`): results whose GPU value the back end may change although the
  model computes them exactly: float arithmetic with fast-math flags (`fast`, `reassoc`, `afn`,
  `arcp` always; `contract` on a product that is not exact; `nnan`/`ninf` when a NaN or
  infinity occurs; `nsz` when a zero occurs), `llvm.fmuladd` of a product that is not exact,
  calls with such flags, the back-end choices of docs/apple-gpu.md 4.4 and 4.5 (half negation
  and `fabs` of a NaN, fp32 `fmedian3` of two NaNs, an `fmin`/`fmax` tie between different bits
  when the function also has the call with its operands swapped), and float SIMD/quad sums,
  products and scans and `simdgroup_matrix` products (`Opts.collF`), whose order of operations
  the GPU does not specify.
* **The 'noapprox' run** (`Opts.noapx`): none of the above, and a result that is approximate only
  (no generated, stale or poison-like part) of a float `fadd`/`fsub`/`fdiv`/`frem`, a call or an
  approximate conversion to half is exact, as in the interpreter's 'noapprox' run
  (`DiffCompiler`). A byte approximate in the strict run and exact in this one is approximate
  only: stage D compares it with a tolerance. The other approximations of the finder (the bits
  of a NaN, `ApproxRules`) stay, so their bytes are not compared, as in the interpreter.
* **Monte-Carlo runs** (`Opts.mc`): every result whose shadow is approximate only (`apxOnly`) of
  a float operation, a float call, an approximate conversion to half (`Opts.truncs`) or a float
  collective is perturbed by a relative `mcRel` (calls of trigonometric and log functions also
  by an absolute term, `mcAbs`), with a pseudo-random number from the seed, the thread and its
  step (`key`, `unit`). How far the outputs move bounds how much the approximations matter.
* **The merged-load model** (`Opts.round`, `roundShift`): a load whose elements are naturally
  aligned but whose vector is not reads from its address rounded down to `min(R, align)` bytes,
  as a load Apple's back end merged does (docs/apple-gpu.md 3.4).
* **Untied minima and maxima** (`Opts.untie`, `untie`): the finder takes every float `fmin`/`fmax`
  of a constant and a register as approximate (`Concrete.swapsTie`: the back end swaps the
  operands, and a tie then gives the other operand). The interpreter models the swap, so a step
  whose lanes hold no tie and no NaN and whose operands are exact gives an exact result here.
* **Probes** (`Probe`): the first branch on a non-exact condition that controls device stores
  (or is in a called function), the first write through a non-exact address, and how many loads
  the model moved.

The rules are the interpreter's (`DiffCompiler`, `DiffMachine` in `tests/diffexec_ref.py`, stage
D's run before Lean took it over); `tests/lean/test_diffexec_lean.py` compares the two runs.
-/

namespace AIRLean.Sem.DiffExec
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow

structure Opts where
  ftz : Bool := false
  /-- The fast-math flags of the `select` and call instructions, by line (`PI` has none). -/
  flags : Std.HashMap Nat Flags := {}
  /-- Lines of `fmin`/`fmax`/`minnum`/`maxnum` calls with a twin: the function also calls the
  callee with the two operands swapped (`DiffCompiler._dx_twin`). -/
  twins : Std.HashSet Nat := {}
  /-- Lines of float SIMD/quad sums, products and scans and `simdgroup_matrix` products. -/
  collF : Std.HashSet Nat := {}
  /-- Lines of `fptrunc` to half the interpreter makes approximate (a min / max with a constant
  half cannot represent, `ApproxRules`): perturbed in a Monte-Carlo run. -/
  truncs : Std.HashSet Nat := {}
  /-- Lines of the `fmin`/`fmax`/`minnum`/`maxnum` calls of a constant and a register that only
  `Concrete.swapsTie` makes approximate (no approximation rule of their own, `ApproxRules`). -/
  untie : Std.HashSet Nat := {}
  /-- A Monte-Carlo run: its seed. -/
  mc : Option UInt64 := none
  /-- The 'noapprox' run (`cleanApx`): no approximation of this file, and the results the
  interpreter's 'noapprox' run cleans are exact when they are approximate only. -/
  noapx : Bool := false
  mcRel : Float := 2.0 ^ (-10 : Float)
  /-- The merged-load model: round to this many bytes (0: per element). -/
  round : Nat := 0
  deriving Inhabited

structure Probe where
  branch : Option Nat := none
  dst : Option Nat := none
  rounded : Nat := 0
  roundFailed : Nat := 0
  deriving Inhabited

def fmf : List String := ["fast", "reassoc", "contract", "nsz", "nnan", "ninf", "arcp", "afn"]

def has (fl : Flags) (xs : List String) : Bool := fl.any (xs.contains ·)

/-- The lanes of a value (a scalar is one). -/
def lanes : Val → Array Val
  | .vec es | .agg es => es
  | v => #[v]

def nonfinite (v : Val) : Bool := (lanes v).any fun
  | .flt k b => Float.isNaN k b || Float.isInf k b
  | _ => false

def hasZero (v : Val) : Bool := (lanes v).any fun
  | .flt k b => Float.isZero k b
  | _ => false

def hasNaN (v : Val) : Bool := (lanes v).any fun
  | .flt k b => Float.isNaN k b
  | _ => false

/-- binary64 `x` rounded to `k`. -/
def rnd (k : FKind) (x : _root_.Float) : _root_.Float :=
  if k == .double then x else Float.toF64 k (Float.ofF64 k false x)

/-- Fusing `a * b` into an add may change the result: the product of a lane is not exact in `k`,
or an fp32 denormal that unfused arithmetic flushes (`_fusion_visible`). -/
def fusionVisible (k : FKind) (a b : Val) : Bool :=
  ((lanes a).zip (lanes b)).any fun
    | (.flt ka x, .flt kb y) =>
      let p := Float.toF64 ka x * Float.toF64 kb y
      p == p && (rnd k p != p || (k != .half && 0 < p.abs && p.abs < 2.0 ^ (-126 : _root_.Float)))
    | _ => true

/-- `x` and `y` compare equal after flushing but have different bits (`_bit_tie`). -/
def bitTie (ftz : Bool) (x y : Val) : Bool :=
  match x, y with
  | .flt k a, .flt k' b => k == k' && a != b &&
      Float.fcmp .oeq k false (Float.fz32 k ftz a) (Float.fz32 k ftz b)
  | _, _ => false

def floatKind? : Ty → Option FKind
  | .float k => some k
  | .vec _ (.float k) => some k
  | _ => none

def valFloatKind? (v : Val) : Option FKind :=
  (lanes v).findSome? fun
    | .flt k _ => some k
    | .poison ty | .undef ty => floatKind? ty
    | _ => none

/-- `fam` of a call name (`air.fast_fabs.f16`: `fast_fabs`) without its precision prefix. -/
def family (name : String) : String × String :=
  let fam := ((ApproxRules.parts name)[1]?).getD ""
  (fam, ApproxRules.stripFP fam)

/-- Float arithmetic, compare or select with flags `fl` (`_dx_fp`'s test).
For `fcmp`, relaxed-math flags (`reassoc`/`nsz`/`arcp`/`contract`/`afn`) without `nnan` still fold
NaN comparisons on M4 Pro / macOS 27.2 (Mesa KK_WORKAROUND_14, docs/apple-gpu.md 12), so mark
relaxed `fcmp` approximate when an operand is NaN. -/
def fpInexact (fl : Flags) (cmp fmul : Bool) (k : FKind) (vals : Array Val) (res : Val) : Bool :=
  let relaxedCmpNan := cmp &&
    has fl ["reassoc", "nsz", "arcp", "contract", "afn"] && vals.any hasNaN
  let fl := if cmp then fl.filter (["fast", "nnan", "ninf"].contains ·) else fl
  relaxedCmpNan ||
  (!cmp && has fl ["fast", "reassoc", "afn", "arcp"]) ||
  (has fl ["nnan", "ninf", "fast"] && (nonfinite res || vals.any nonfinite)) ||
  (fl.contains "nsz" && (hasZero res || vals.any hasZero)) ||
  (fl.contains "contract" && fmul &&
    fusionVisible k (vals.getD 0 default) (vals.getD 1 default))

/-- A call stage D makes approximate (`_dx_backend`, `_dx_call`). -/
def callInexact (o : Opts) (line : Nat) (name : String) (ret : Ty) (args : Array Val) (res : Val) :
    Bool :=
  let (_, base) := family name
  let k := floatKind? ret
  let backend := match k with
    | some .half => (base == "fneg" || base == "fabs") && hasNaN (args.getD 0 default)
    | some .float => base == "fmedian3" &&
        ((lanes (args.getD 0 default)).zip ((lanes (args.getD 1 default)).zip (lanes (args.getD 2 default)))).any
          fun (a, b, c) => [a, b, c].countP (hasNaN ·) ≥ 2
    | _ => false
  let tie := ["fmin", "fmax", "minnum", "maxnum"].contains base && o.twins.contains line &&
    ((lanes (args.getD 0 default)).zip (lanes (args.getD 1 default))).any fun (x, y) =>
      bitTie (o.ftz && k == some .float) x y
  let fl := (o.flags.getD line []).filter (fmf.contains ·)
  let fmuladd := name.startsWith "llvm.fmuladd"
  backend || tie ||
    (fmuladd && k.any fun k => fusionVisible k (args.getD 0 default) (args.getD 1 default)) ||
    (has fl ["nnan", "ninf", "fast"] && (nonfinite res || args.any nonfinite)) ||
    (has fl ["nsz", "fast"] && (hasZero res || args.any hasZero))

/-- Does stage D make the result of `ins` approximate (`regs`: the registers after the step)? -/
def mark (o : Opts) (ins : PI) (regs : Array Val) : Bool :=
  let res := regs.getD ins.dst default
  let v (x : Opnd) : Val := fetch regs x
  match ins.op with
  | .fbin op fl k a b =>
    let fl := fl.filter (fmf.contains ·)
    !fl.isEmpty && fpInexact fl false (op == .fmul) k #[v a, v b] res
  | .fcmp _ fl k a b =>
    let fl := fl.filter (fmf.contains ·)
    !fl.isEmpty && fpInexact fl true false k #[v a, v b] res
  | .select _ t f pz =>
    let fl := (o.flags.getD ins.line []).filter (fmf.contains ·)
    match valFloatKind? (v t) <|> valFloatKind? (v f) <|> valFloatKind? res <|> valFloatKind? pz with
    | some k => !fl.isEmpty && fpInexact fl false false k #[v t, v f] res
    | none => false
  | .fneg fl k a =>
    let fl := fl.filter (fmf.contains ·)
    (k == .half && hasNaN (v a)) || (!fl.isEmpty && fpInexact fl false false k #[v a] res)
  | .ext name ret args => callInexact o ins.line name ret (args.map v) res
  | _ => false

private def fkindUnit : FKind → _root_.Float
  | .half => 2.0 ^ (-11 : _root_.Float)
  | .bfloat => 2.0 ^ (-8 : _root_.Float)
  | .float => 2.0 ^ (-24 : _root_.Float)
  | .double => 2.0 ^ (-53 : _root_.Float)

private def fkindEta : FKind → _root_.Float
  | .half => 2.0 ^ (-24 : _root_.Float)
  | .bfloat => 2.0 ^ (-133 : _root_.Float)
  | .float => 2.0 ^ (-149 : _root_.Float)
  | .double => 2.0 ^ (-1074 : _root_.Float)

/-- The absolute term of a call's perturbation (`_dx_call.mc_abs`): trigonometric functions,
fast ones absolute 2^-10 on [-pi, pi] and unbounded outside, logs, `gelu` (`8 * u * |z|`), and
non-`fast_` `sigmoid`/`exp` floor (`max(eta, 2^-96)`). -/
def mcAbs (o : Opts) (line : Nat) (name : String) (x : Val) : _root_.Float :=
  let (fam, base) := family name
  let trig := ["sin", "cos", "tan"].any fun t => base.startsWith t || base.startsWith ("a" ++ t)
  let fl := o.flags.getD line []
  let fast := fam.startsWith "fast_" || has fl ["fast", "afn"]
  if trig then
    if fast then
      let pi : _root_.Float := 3.141592653589793
      let big := (lanes x).any fun
        | .flt k b => !Float.isNaN k b && (Float.toF64 k b).abs > pi
        | _ => false
      if big || nonfinite x then 2.0 else 2.0 ^ (-10 : _root_.Float)
    else 2.0 ^ (-20 : _root_.Float)
  else if base.startsWith "log" then
    if fast then 2.0 ^ (-16 : _root_.Float) else 2.0 ^ (-20 : _root_.Float)
  else if base.startsWith "gelu" || Monitor.hasSub base "gelu" then
    let geluTerm := (lanes x).foldl (fun acc v => match v with
      | .flt k b =>
        if Float.isNaN k b || Float.isInf k b then acc
        else
          let t := 8.0 * fkindUnit k * (Float.toF64 k b).abs
          if acc < t then t else acc
      | _ => acc) 0.0
    if fast then
      let flr := 2.0 ^ (-12 : _root_.Float)
      if geluTerm < flr then flr else geluTerm
    else geluTerm
  else if base.startsWith "exp" || base.startsWith "sigmoid" then
    if fast then 2.0 ^ (-12 : _root_.Float)
    else
      let floor96 := 2.0 ^ (-96 : _root_.Float)
      let eta := (lanes x).foldl (fun acc v => match v with
        | .flt k _ =>
          let e := fkindEta k
          if acc < e then e else acc
        | _ => acc) 0.0
      if eta < floor96 then floor96 else eta
  else if fast then 2.0 ^ (-12 : _root_.Float) else 0

/-- The instruction's result is perturbed in a Monte-Carlo run, with this absolute term. -/
def mcTerm (o : Opts) (ins : PI) (regs : Array Val) : Option _root_.Float :=
  match ins.op with
  | .fbin .. => some 0
  | .select .. => if (o.flags.getD ins.line []).any (fmf.contains ·) then some 0 else none
  | .ext name ret args =>
    if (floatKind? ret).isSome then some (mcAbs o ins.line name (fetch regs (args.getD 0 (.const default))))
    else none
  | .cast .fptrunc .. => if o.truncs.contains ins.line then some 0 else none
  | _ => none

private def apxLeavesAux (fuel : Nat) (s : Shd) : Array Sh :=
  match fuel with
  | 0 => #[{ lvl := .gen }]
  | fuel + 1 =>
    match s with
    | .one x => #[x]
    | .many xs => xs.foldl (fun acc x => acc ++ apxLeavesAux fuel x) #[]

/-- Every non-exact element of `s` is approximate only, and there is one (`state.is_approx`). -/
def apxOnly (s : Shd) : Bool :=
  let xs := (apxLeavesAux 10000 s).filter fun x => x.lvl != .exact || x.bad.isSome
  !xs.isEmpty && xs.all fun x => x.lvl == .apx && x.bad.isNone

/-- splitmix64. -/
def mix (z : UInt64) : UInt64 :=
  let z := z + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The random stream of a thread's step (or a collective's lane). -/
def key (seed : UInt64) (ctx : ThreadCtx) (step : Nat) : UInt64 :=
  let d (x : Dim3) : UInt64 := x.x.toUInt64 + (x.y.toUInt64 <<< 21) + (x.z.toUInt64 <<< 42)
  mix (seed ^^^ mix (d ctx.tg ^^^ mix (d ctx.lid ^^^ mix step.toUInt64)))

/-- A number in [0, 1). -/
def unit (h : UInt64) : _root_.Float := (h >>> 11).toFloat / 9007199254740992.0

/-- `v` with every finite float lane `x` replaced by `x (1 + rel u) + absol u'` rounded to its
format, `u`, `u'` in [-1, 1), unless that overflows (`DiffMachine.perturb`). -/
def perturb (h : UInt64) (rel absol : _root_.Float) (v : Val) : Val :=
  let one (i : Nat) : Val → Val
    | .flt k b =>
      if Float.isNaN k b || Float.isInf k b then .flt k b else
      let u1 := 2 * unit (mix (h + 2 * i.toUInt64)) - 1
      let y := Float.toF64 k b * (1 + rel * u1)
      let y := if absol == 0 then y else y + absol * (2 * unit (mix (h + 2 * i.toUInt64 + 1)) - 1)
      let r := if k == .double then y.toBits else Float.ofF64 k false y
      -- a value the format cannot hold stays as it was (the interpreter's `OverflowError`)
      if Float.isInf k r then .flt k b else .flt k r
    | x => x
  match v with
  | .vec es => .vec (es.mapIdx one)
  | .agg es => .agg (es.mapIdx one)
  | x => one 0 x

/-- Instructions `post` looks at: their result is in the thread's frame after the step. -/
def applies : POp → Bool
  | .fbin .. | .fcmp .. | .select .. | .fneg .. | .ext .. | .cast .fptrunc .. => true
  | _ => false

/-- `s` without its approximate-only elements (`_clean_approx`). -/
def cleanApx (s : Shd) : Shd :=
  s.map fun x => if x.lvl == .apx && x.bad.isNone then {} else x

/-- Results the interpreter's 'noapprox' run cleans (`_dx_fp`, `_dx_call`, `_dx_trunc`). -/
def cleaned (o : Opts) (ins : PI) : Bool :=
  match ins.op with
  | .fbin op .. => op == .fadd || op == .fsub || op == .fdiv || op == .frem
  | .ext .. => true
  | .cast .fptrunc .. => o.truncs.contains ins.line
  | _ => false

/-- After `ins` ran (`regs`: the registers after the step; the operands are unchanged, the IR
being SSA), its result's shadow `s` and, in a Monte-Carlo run, its perturbed value
(`DiffCompiler`: approximate, then perturbed when approximate only). -/
def post (o : Opts) (ins : PI) (regs : Array Val) (s : Shd) (ctx : ThreadCtx) (step : Nat) :
    Shd × Option Val :=
  if o.noapx then (if cleaned o ins then cleanApx s else s, none) else
  let s := if mark o ins regs then s.approx else s
  match o.mc with
  | none => (s, none)
  | some seed => match mcTerm o ins regs with
    | some absol =>
      if apxOnly s then (s, some (perturb (key seed ctx step) o.mcRel absol (regs.getD ins.dst default)))
      else (s, none)
    | none => (s, none)

/-- A collective's result for one lane (`_dx_coll`): approximate at a float sum, product, scan or
matrix product; perturbed in a Monte-Carlo run. -/
def coll (o : Opts) (site : Nat) (s : Shd) (v : Val) (ctx : ThreadCtx) (step : Nat) :
    Shd × Option Val :=
  if o.noapx || !o.collF.contains site then (s, none) else
  let s := s.approx
  match o.mc with
  | some seed => if apxOnly s then (s, some (perturb (key seed ctx (step + 1000000007 * site)) o.mcRel 0 v))
    else (s, none)
  | none => (s, none)

/-- The result shadow `s` of `ins` (after the step, `regs`) without the finder's static tie
approximation (`Opts.untie`): exact when no lane of the operands is a NaN or a tie between
different bits (`bitTie`) and both operands are exact (`shOf`). -/
def untie (o : Opts) (ins : PI) (regs : Array Val) (shOf : Opnd → Shd) (s : Shd) : Shd :=
  match ins.op with
  | .ext _ _ args =>
    if !o.untie.contains ins.line || args.size != 2 || !args.all (fun a => (shOf a).clean) then s else
    let x := fetch regs args[0]!
    let y := fetch regs args[1]!
    let tie := ((lanes x).zip (lanes y)).any fun (a, b) => bitTie o.ftz a b
    let nan := (lanes x ++ lanes y).any fun
      | .flt k b => Float.isNaN k b
      | _ => true
    let sum := s.summary
    if tie || nan || sum.bad.isSome || sum.lvl != .apx then s else .exact
  | _ => s

/-- The probes of `ins` before it runs (`shOf`: its operands' shadows; `dev`: a branch there
controls a region that may write device memory; `kernel`: the thread is in the kernel's frame). -/
def probe (p : Probe) (ins : PI) (shOf : Opnd → Shd) (dev kernel : Bool) : Probe :=
  let bad (x : Opnd) : Bool := !(shOf x).clean
  match ins.op with
  | .condbr c .. | .switch c .. =>
    if p.branch.isNone && bad c && (dev || !kernel) then { p with branch := some ins.line } else p
  | _ =>
    if p.dst.isSome then p else
    let hit := match ins.op with
      | .store _ _ a _ | .atomicrmw _ _ _ a _ | .cmpxchg _ _ _ _ a _ _ => bad a
      | .sync (.atomic name) _ as _ =>
        let idx := if GroupEval.isCoherentStore name then 1 else 0
        as[idx]?.any bad
      | .ext name _ as =>
        (["llvm.memcpy", "llvm.memmove", "llvm.memset"].any (name.startsWith ·)) &&
          ((as[0]?.any bad) || (as[2]?.any bad))
      | _ => false
    if hit then { p with dst := some ins.line } else p

/-- The merged-load model of a load at offset `off` of an allocation of `size` bytes whose view
starts at `abase` in its MTLBuffer, of `n` bytes with element size `elem` claiming alignment
`al`, through an exact address (`exact`): how far back it reads (`DiffMachine.load_slow`). -/
def roundShift (o : Opts) (p : Probe) (exact : Bool) (off : Int) (abase n size elem al : Nat) :
    Nat × Probe :=
  if o.round == 0 || al == 0 || !exact || off < 0 || off.toNat + n > size then (0, p) else
  let addr := off.toNat + abase
  if addr % al == 0 || elem ≥ al || elem == 0 || addr % elem != 0 then (0, p) else
  let sh := addr % min o.round al
  if sh == 0 then (0, p)
  else if off.toNat ≥ sh then (sh, { p with rounded := p.rounded + 1 })
  else (0, { p with roundFailed := p.roundFailed + 1 })

/-! ## What a module says -/

/-- The options of a stage D run of module `mod` prepared as `prog` with approximation rules
`rules`. -/
def prepare (mod : Module) (prog : Prog) (rules : Array (Array ApproxRules.ARule)) (ftz : Bool) :
    Opts := Id.run do
  let mut flags : Std.HashMap Nat Flags := {}
  let mut twins : Std.HashSet Nat := {}
  let mut collF : Std.HashSet Nat := {}
  for f in mod.functions do
    -- (callee, first, second operand) of the calls with two local operands
    let mut pairs : Std.HashSet (String × String × String) := {}
    for b in f.blocks do
      for i in b.instrs do
        if let .call n _ [.local x _, .local y _] _ := i.op then pairs := pairs.insert (n, x, y)
    for b in f.blocks do
      for i in b.instrs do
        match i.op with
        | .select .. => flags := flags.insert i.line i.flags
        | .call n _ args _ =>
          flags := flags.insert i.line i.flags
          if let [.local x _, .local y _] := args then
            if pairs.contains (n, y, x) then twins := twins.insert i.line
          let (fam, _) := family n
          let k := floatKind? i.ty
          if k.isSome && (((fam.startsWith "simd_" || fam.startsWith "quad_") &&
                (Monitor.hasSub fam "sum" || Monitor.hasSub fam "product")) ||
              (fam.startsWith "simdgroup_matrix_8x8_" && Monitor.hasSub fam "multiply")) then
            collF := collF.insert i.line
        | _ => pure ()
  let mut truncs : Std.HashSet Nat := {}
  for h : fi in [0:prog.fns.size] do
    let f := prog.fns[fi]
    for h : pc in [0:f.code.size] do
      let i := f.code[pc]
      if i.op matches .cast .fptrunc .. then
        if ((rules.getD fi #[]).getD pc .none) matches .always then truncs := truncs.insert i.line
  -- minima and maxima approximate only by `Concrete.swapsTie` (`untie`)
  let mut untie : Std.HashSet Nat := {}
  for h : fi in [0:prog.fns.size] do
    let f := prog.fns[fi]
    for h : pc in [0:f.code.size] do
      let i := f.code[pc]
      if let .ext name ret #[.const _, .reg _] := i.op then
        let (_, base) := family name
        let free := match (rules.getD fi #[]).getD pc .none with
          | .none => true
          | .when cs _ => cs.isEmpty
          | .always => false
        if free && ["fmin", "fmax", "minnum", "maxnum"].contains base && (floatKind? ret).isSome &&
            !Concrete.callApprox name ret then
          untie := untie.insert i.line
  return { ftz, flags, twins, collF, truncs, untie }

end AIRLean.Sem.DiffExec
