import AIRLean.Sem.ApproxRules
import AIRLean.Sem.Concrete

/-! Stage D's reference run (`airlean/gpu/diffexec.py`): approximations, noapprox, Monte-Carlo, merged loads, untie, probes. -/

namespace AIRLean.Sem.DiffExec
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow

structure Opts where
  ftz : Bool := false
  flags : Std.HashMap Nat Flags := {}
  twins : Std.HashSet Nat := {}
  collF : Std.HashSet Nat := {}
  truncs : Std.HashSet Nat := {}
  untie : Std.HashSet Nat := {}
  mc : Option UInt64 := none
  noapx : Bool := false
  mcRel : Float := 2.0 ^ (-10 : Float)
  round : Nat := 0
  deriving Inhabited

structure Probe where
  branch : Option Nat := none
  dst : Option Nat := none
  rounded : Nat := 0
  roundFailed : Nat := 0
  deriving Inhabited

def fmf : List String := ["fast", "reassoc", "contract", "nsz", "nnan", "ninf", "arcp", "afn"]
private def minMaxNames : List String := ["fmin", "fmax", "minnum", "maxnum"]

def has (fl : Flags) (xs : List String) : Bool := fl.any (xs.contains ·)

def lanes : Val → Array Val
  | .vec es | .agg es => es
  | v => #[v]

def nonfinite (v : Val) : Bool := (lanes v).any fun | .flt k b => Float.isNaN k b || Float.isInf k b | _ => false
def hasZero (v : Val) : Bool := (lanes v).any fun | .flt k b => Float.isZero k b | _ => false
def hasNaN (v : Val) : Bool := (lanes v).any fun | .flt k b => Float.isNaN k b | _ => false

def rnd (k : FKind) (x : _root_.Float) : _root_.Float :=
  if k == .double then x else Float.toF64 k (Float.ofF64 k false x)

def fusionVisible (k : FKind) (a b : Val) : Bool :=
  ((lanes a).zip (lanes b)).any fun
    | (.flt ka x, .flt kb y) =>
      let p := Float.toF64 ka x * Float.toF64 kb y
      p == p && (rnd k p != p || (k != .half && 0 < p.abs && p.abs < 2.0 ^ (-126 : _root_.Float)))
    | _ => true

def bitTie (ftz : Bool) (x y : Val) : Bool :=
  match x, y with
  | .flt k a, .flt k' b => k == k' && a != b && Float.fcmp .oeq k false (Float.fz32 k ftz a) (Float.fz32 k ftz b)
  | _, _ => false

def floatKind? : Ty → Option FKind
  | .float k | .vec _ (.float k) => some k
  | _ => none

def valFloatKind? (v : Val) : Option FKind :=
  (lanes v).findSome? fun | .flt k _ => some k | .poison ty | .undef ty => floatKind? ty | _ => none

def family (name : String) : String × String :=
  let fam := ((ApproxRules.parts name)[1]?).getD ""
  (fam, ApproxRules.stripFP fam)

def fpInexact (fl : Flags) (cmp fmul : Bool) (k : FKind) (vals : Array Val) (res : Val) : Bool :=
  let relaxedCmpNan := cmp && has fl ["reassoc", "nsz", "arcp", "contract", "afn"] && vals.any hasNaN
  let fl := if cmp then fl.filter (["fast", "nnan", "ninf"].contains ·) else fl
  relaxedCmpNan || (!cmp && has fl ["fast", "reassoc", "afn", "arcp"]) ||
  (has fl ["nnan", "ninf", "fast"] && (nonfinite res || vals.any nonfinite)) ||
  (fl.contains "nsz" && (hasZero res || vals.any hasZero)) ||
  (fl.contains "contract" && fmul && fusionVisible k (vals.getD 0 default) (vals.getD 1 default))

def callInexact (o : Opts) (line : Nat) (name : String) (ret : Ty) (args : Array Val) (res : Val) : Bool :=
  let (_, base) := family name
  let k := floatKind? ret
  let a0 := args.getD 0 default
  let a1 := args.getD 1 default
  let backend := match k with
    | some .half => (base == "fneg" || base == "fabs") && hasNaN a0
    | some .float => base == "fmedian3" &&
        ((lanes a0).zip ((lanes a1).zip (lanes (args.getD 2 default)))).any
          fun (a, b, c) => [a, b, c].countP hasNaN ≥ 2
    | _ => false
  let tie := minMaxNames.contains base && o.twins.contains line &&
    ((lanes a0).zip (lanes a1)).any fun (x, y) => bitTie (o.ftz && k == some .float) x y
  let fl := (o.flags.getD line []).filter (fmf.contains ·)
  backend || tie ||
    (name.startsWith "llvm.fmuladd" && k.any fun k => fusionVisible k a0 a1) ||
    (has fl ["nnan", "ninf", "fast"] && (nonfinite res || args.any nonfinite)) ||
    (has fl ["nsz", "fast"] && (hasZero res || args.any hasZero))

def mark (o : Opts) (ins : PI) (regs : Array Val) : Bool :=
  let res := regs.getD ins.dst default
  let v (x : Opnd) : Val := fetch regs x
  let flOk (fl : Flags) (cmp fmul : Bool) (k : FKind) (vs : Array Val) : Bool :=
    let fl := fl.filter (fmf.contains ·)
    !fl.isEmpty && fpInexact fl cmp fmul k vs res
  match ins.op with
  | .fbin op fl k a b => flOk fl false (op == .fmul) k #[v a, v b]
  | .fcmp _ fl k a b => flOk fl true false k #[v a, v b]
  | .select _ t f pz =>
    (valFloatKind? (v t) <|> valFloatKind? (v f) <|> valFloatKind? res <|> valFloatKind? pz).any
      fun k => flOk (o.flags.getD ins.line []) false false k #[v t, v f]
  | .fneg fl k a => (k == .half && hasNaN (v a)) || flOk fl false false k #[v a]
  | .ext name ret args => callInexact o ins.line name ret (args.map v) res
  | _ => false

private def fkindUnit : FKind → _root_.Float
  | .half => 2.0 ^ (-11 : _root_.Float) | .bfloat => 2.0 ^ (-8 : _root_.Float)
  | .float => 2.0 ^ (-24 : _root_.Float) | .double => 2.0 ^ (-53 : _root_.Float)

private def fkindEta : FKind → _root_.Float
  | .half => 2.0 ^ (-24 : _root_.Float) | .bfloat => 2.0 ^ (-133 : _root_.Float)
  | .float => 2.0 ^ (-149 : _root_.Float) | .double => 2.0 ^ (-1074 : _root_.Float)

def mcAbs (o : Opts) (line : Nat) (name : String) (x : Val) : _root_.Float :=
  let (fam, base) := family name
  let trig := ["sin", "cos", "tan"].any fun t => base.startsWith t || base.startsWith ("a" ++ t)
  let fast := fam.startsWith "fast_" || has (o.flags.getD line []) ["fast", "afn"]
  let maxLane (init : _root_.Float) (f : FKind → UInt64 → _root_.Float) : _root_.Float :=
    (lanes x).foldl (fun acc v => match v with
      | .flt k b => let t := f k b; if acc < t then t else acc
      | _ => acc) init
  if trig then
    if fast then
      let big := (lanes x).any fun | .flt k b => !Float.isNaN k b && (Float.toF64 k b).abs > 3.141592653589793 | _ => false
      if big || nonfinite x then 2.0 else 2.0 ^ (-10 : _root_.Float)
    else 2.0 ^ (-20 : _root_.Float)
  else if base.startsWith "log" then
    if fast then 2.0 ^ (-16 : _root_.Float) else 2.0 ^ (-20 : _root_.Float)
  else if base.startsWith "gelu" || Monitor.hasSub base "gelu" then
    maxLane (if fast then 2.0 ^ (-12 : _root_.Float) else 0.0) fun k b =>
      if Float.isNaN k b || Float.isInf k b then 0.0 else 8.0 * fkindUnit k * (Float.toF64 k b).abs
  else if base.startsWith "exp" || base.startsWith "sigmoid" then
    if fast then 2.0 ^ (-12 : _root_.Float)
    else maxLane (2.0 ^ (-96 : _root_.Float)) fun k _ => fkindEta k
  else if fast then 2.0 ^ (-12 : _root_.Float) else 0

def mcTerm (o : Opts) (ins : PI) (regs : Array Val) : Option _root_.Float :=
  match ins.op with
  | .fbin .. => some 0
  | .select .. => if (o.flags.getD ins.line []).any (fmf.contains ·) then some 0 else none
  | .ext name ret args =>
    if (floatKind? ret).isSome then some (mcAbs o ins.line name (fetch regs (args.getD 0 (.const default)))) else none
  | .cast .fptrunc .. => if o.truncs.contains ins.line then some 0 else none
  | _ => none

private def apxLeavesAux : Nat → Shd → Array Sh
  | 0, _ => #[{ lvl := .gen }]
  | _, .one x => #[x]
  | fuel + 1, .many xs => xs.foldl (fun acc x => acc ++ apxLeavesAux fuel x) #[]

def apxOnly (s : Shd) : Bool :=
  let xs := (apxLeavesAux 10000 s).filter fun x => x.lvl != .exact || x.bad.isSome
  !xs.isEmpty && xs.all fun x => x.lvl == .apx && x.bad.isNone

def mix (z : UInt64) : UInt64 :=
  let z := z + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def key (seed : UInt64) (ctx : ThreadCtx) (step : Nat) : UInt64 :=
  let d (x : Dim3) : UInt64 := x.x.toUInt64 + (x.y.toUInt64 <<< 21) + (x.z.toUInt64 <<< 42)
  mix (seed ^^^ mix (d ctx.tg ^^^ mix (d ctx.lid ^^^ mix step.toUInt64)))

def unit (h : UInt64) : _root_.Float := (h >>> 11).toFloat / 9007199254740992.0

def perturb (h : UInt64) (rel absol : _root_.Float) (v : Val) : Val :=
  let one (i : Nat) : Val → Val
    | .flt k b =>
      if Float.isNaN k b || Float.isInf k b then .flt k b else
      let y := Float.toF64 k b * (1 + rel * (2 * unit (mix (h + 2 * i.toUInt64)) - 1))
      let y := if absol == 0 then y else y + absol * (2 * unit (mix (h + 2 * i.toUInt64 + 1)) - 1)
      let r := if k == .double then y.toBits else Float.ofF64 k false y
      if Float.isInf k r then .flt k b else .flt k r
    | x => x
  match v with | .vec es => .vec (es.mapIdx one) | .agg es => .agg (es.mapIdx one) | x => one 0 x

def applies : POp → Bool
  | .fbin .. | .fcmp .. | .select .. | .fneg .. | .ext .. | .cast .fptrunc .. => true
  | _ => false

def cleanApx (s : Shd) : Shd :=
  s.map fun x => if x.lvl == .apx && x.bad.isNone then {} else x

def cleaned (o : Opts) (ins : PI) : Bool :=
  match ins.op with
  | .fbin op .. => op == .fadd || op == .fsub || op == .fdiv || op == .frem
  | .ext .. => true
  | .cast .fptrunc .. => o.truncs.contains ins.line
  | _ => false

private def mcPerturb (o : Opts) (s : Shd) (v : Val) (ctx : ThreadCtx) (step : Nat) (absol : _root_.Float) :
    Shd × Option Val :=
  match o.mc with
  | some seed => if apxOnly s then (s, some (perturb (key seed ctx step) o.mcRel absol v)) else (s, none)
  | none => (s, none)

def post (o : Opts) (ins : PI) (regs : Array Val) (s : Shd) (ctx : ThreadCtx) (step : Nat) : Shd × Option Val :=
  if o.noapx then (if cleaned o ins then cleanApx s else s, none) else
  let s := if mark o ins regs then s.approx else s
  match o.mc, mcTerm o ins regs with
  | some _, some absol => mcPerturb o s (regs.getD ins.dst default) ctx step absol
  | _, _ => (s, none)

def coll (o : Opts) (site : Nat) (s : Shd) (v : Val) (ctx : ThreadCtx) (step : Nat) : Shd × Option Val :=
  if o.noapx || !o.collF.contains site then (s, none)
  else mcPerturb o s.approx v ctx (step + 1000000007 * site) 0

def untie (o : Opts) (ins : PI) (regs : Array Val) (shOf : Opnd → Shd) (s : Shd) : Shd :=
  match ins.op with
  | .ext _ _ args =>
    if !o.untie.contains ins.line || args.size != 2 || !args.all (fun a => (shOf a).clean) then s else
    let x := fetch regs args[0]!; let y := fetch regs args[1]!
    let tie := ((lanes x).zip (lanes y)).any fun (a, b) => bitTie o.ftz a b
    let nan := (lanes x ++ lanes y).any fun | .flt k b => Float.isNaN k b | _ => true
    let sum := s.summary
    if tie || nan || sum.bad.isSome || sum.lvl != .apx then s else .exact
  | _ => s

def probe (p : Probe) (ins : PI) (shOf : Opnd → Shd) (dev kernel : Bool) : Probe :=
  let bad (x : Opnd) : Bool := !(shOf x).clean
  match ins.op with
  | .condbr c .. | .switch c .. =>
    if p.branch.isNone && bad c && (dev || !kernel) then { p with branch := some ins.line } else p
  | _ =>
    if p.dst.isSome then p else
    let hit := match ins.op with
      | .store _ _ a _ | .atomicrmw _ _ _ a _ | .cmpxchg _ _ _ _ a _ _ => bad a
      | .sync (.atomic name) _ as _ => as[if GroupEval.isCoherentStore name then 1 else 0]?.any bad
      | .ext name _ as =>
        (["llvm.memcpy", "llvm.memmove", "llvm.memset"].any (name.startsWith ·)) &&
          (as[0]?.any bad || as[2]?.any bad)
      | _ => false
    if hit then { p with dst := some ins.line } else p

def roundShift (o : Opts) (p : Probe) (exact : Bool) (off : Int) (abase n size elem al : Nat) : Nat × Probe :=
  if o.round == 0 || al == 0 || !exact || off < 0 || off.toNat + n > size then (0, p) else
  let addr := off.toNat + abase
  if addr % al == 0 || elem ≥ al || elem == 0 || addr % elem != 0 then (0, p) else
  let sh := addr % min o.round al
  if sh == 0 then (0, p)
  else if off.toNat ≥ sh then (sh, { p with rounded := p.rounded + 1 })
  else (0, { p with roundFailed := p.roundFailed + 1 })

def prepare (mod : Module) (prog : Prog) (rules : Array (Array ApproxRules.ARule)) (ftz : Bool) : Opts := Id.run do
  let mut flags : Std.HashMap Nat Flags := {}
  let mut twins : Std.HashSet Nat := {}
  let mut collF : Std.HashSet Nat := {}
  for f in mod.functions do
    let mut pairs : Std.HashSet (String × String × String) := {}
    for b in f.blocks do for i in b.instrs do
      if let .call n _ [.local x _, .local y _] _ := i.op then pairs := pairs.insert (n, x, y)
    for b in f.blocks do for i in b.instrs do
      match i.op with
      | .select .. => flags := flags.insert i.line i.flags
      | .call n _ args _ =>
        flags := flags.insert i.line i.flags
        if let [.local x _, .local y _] := args then
          if pairs.contains (n, y, x) then twins := twins.insert i.line
        let (fam, _) := family n
        if (floatKind? i.ty).isSome &&
            (((fam.startsWith "simd_" || fam.startsWith "quad_") && (Monitor.hasSub fam "sum" || Monitor.hasSub fam "product")) ||
             (fam.startsWith "simdgroup_matrix_8x8_" && Monitor.hasSub fam "multiply")) then
          collF := collF.insert i.line
      | _ => pure ()
  let mut truncs : Std.HashSet Nat := {}
  let mut untie : Std.HashSet Nat := {}
  for h : fi in [0:prog.fns.size] do
    let f := prog.fns[fi]
    for h : pc in [0:f.code.size] do
      let i := f.code[pc]
      let rule := (rules.getD fi #[]).getD pc .none
      match i.op with
      | .cast .fptrunc .. => if rule matches .always then truncs := truncs.insert i.line
      | .ext name ret #[.const _, .reg _] =>
        let (_, base) := family name
        let free := match rule with | .none => true | .when cs _ => cs.isEmpty | .always => false
        if free && minMaxNames.contains base && (floatKind? ret).isSome && !Concrete.callApprox name ret then
          untie := untie.insert i.line
      | _ => pure ()
  return { ftz, flags, twins, collF, truncs, untie }

end AIRLean.Sem.DiffExec
