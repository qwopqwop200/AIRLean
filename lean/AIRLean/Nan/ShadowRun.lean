import Lean.Data.Json
import AIRLean.Nan.Run
import AIRLean.Nan.Precision

/-!
# The shadow-precision search

`analyze --precision` runs a launch with an exact rational / binary64 shadow per float register,
recording per-AIR-line crossings (`Site`) and non-tier-changing instability precursors (`Precursor`).
-/

namespace AIRLean.Nan.ShadowRun
open Lean AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Nan.Run
open AIRLean.Fuzz (pow2 flog2 FV decode)
open AIRLean.ErrorBounds (ab)

def maxBits : Nat := 4096

/-! ## Values -/

private def fkindBits : FKind → Nat × Nat
  | .half => (5, 10) | .bfloat => (8, 7) | .float => (8, 23) | .double => (11, 52)

private def expMant (k : FKind) (b : UInt64) : Nat × Nat :=
  let (eb, mb) := fkindBits k
  ((b >>> mb.toUInt64).toNat % 2 ^ eb, b.toNat % 2 ^ mb)

def decodeK (k : FKind) (b : UInt64) : FV :=
  let (eb, mb) := fkindBits k
  let (e, m) := expMant k b
  let neg := (b >>> (eb + mb).toUInt64).toNat % 2 == 1
  let bias : Int := 2 ^ (eb - 1) - 1
  if e == 2 ^ eb - 1 then (if m == 0 then .inf neg else .nan) else
  let v : Rat := if e == 0 then (m : Rat) * pow2 (1 - bias - mb)
    else ((m + 2 ^ mb : Nat) : Rat) * pow2 ((e : Int) - bias - mb)
  .num (if neg then -v else v)

def ratToF64? (q : Rat) : Option Float :=
  if q == 0 then some 0 else
  let n := q.num.natAbs; let d := q.den
  let ue : Int := max (flog2 (ab q)) (-1022) - 52
  let (nu, de) := if 0 ≤ ue then (n, d * 2 ^ ue.toNat) else (n * 2 ^ (-ue).toNat, d)
  let m0 := nu / de; let r := nu % de
  let m := if 2 * r > de || (2 * r == de && m0 % 2 == 1) then m0 + 1 else m0
  let (m, ue) := if m == 2 ^ 53 then (2 ^ 52, ue + 1) else (m, ue)
  let sign : UInt64 := if q < 0 then (1 : UInt64) <<< 63 else 0
  if m < 2 ^ 52 then some (Float.ofBits (sign ||| m.toUInt64)) else
  let be := ue + 52 + 1023
  if be ≥ 2047 then none
  else some (Float.ofBits (sign ||| (be.toNat.toUInt64 <<< 52) ||| (m - 2 ^ 52).toUInt64))

def f64 (x : Float) : FV := decode x.toBits

def toF64 (k : FKind) (b : UInt64) : Float :=
  let (eb, mb) := fkindBits k
  let ebU := eb.toUInt64; let mbU := mb.toUInt64
  let sign : UInt64 := ((b >>> (ebU + mbU)) &&& 1) <<< 63
  match decodeK k b with
  | .num q => if q == 0 then Float.ofBits sign else (ratToF64? q).getD 0
  | .inf _ => Float.ofBits (sign ||| (0x7ff0000000000000 : UInt64))
  | .nan => Float.ofBits (sign ||| (0x7ff8000000000000 : UInt64) ||| ((b &&& (((1 : UInt64) <<< mbU) - 1)) <<< (52 - mbU)))

/-! ## Shadows -/

inductive Sh where
  | q (r : Rat) | ap (x : Float) | nf (x : Float)
  deriving Inhabited

inductive PV where
  | num (s : Sh) | tup (ls : Array PV) | packed (ps : Array (Val × Sh)) | bad
  deriving Inhabited

private def rawAux (fuel : Nat) (v : Val) : PV :=
  match fuel with
  | 0 => .bad
  | fuel + 1 =>
    match v with
    | .flt k b => match decodeK k b with | .num q => .num (.q q) | _ => .num (.nf (toF64 k b))
    | .vec es => .tup (es.map (rawAux fuel))
    | _ => .bad

def raw (v : Val) : PV := rawAux 10000 v

def Sh.rat : Sh → Option Rat
  | .q r => some r
  | .ap x => match f64 x with | .num r => some r | _ => none
  | .nf _ => none

def lanRat : Val → Option Rat
  | .flt k b => match decodeK k b with | .num r => some r | _ => none
  | _ => none

private def PV.sameAux (fuel : Nat) (p : PV) (v : Val) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match p, v with
    | .num (.q r), .flt k b => match decodeK k b with | .num r' => r == r' | _ => false
    | .num (.ap f), .flt k b | .num (.nf f), .flt k b => f == toF64 k b
    | .tup ls, .vec es => ls.size == es.size && (ls.zip es).all fun (l, e) => l.sameAux fuel e
    | _, _ => false

def PV.same (p : PV) (v : Val) : Bool := p.sameAux 10000 v

def Sh.neg : Sh → Sh
  | .q r => .q (-r) | .ap x => .ap (-x) | .nf x => .nf (-x)

private def PV.negAux (fuel : Nat) (p : PV) : Option PV :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match p with
    | .num s => some (.num s.neg)
    | .tup ls => (ls.mapM (PV.negAux fuel)).map .tup
    | .packed _ | .bad => none

def PV.neg (p : PV) : Option PV := p.negAux 10000

def exactOps : List String := ["fadd", "fsub", "fmul", "fdiv", "divide", "fabs", "fma", "fmuladd"]

def mathFn (f : Float → Float) (x : Float) : Option Float :=
  let r := f x
  if (r.isNaN && !x.isNaN) || (r.isInf && x.isFinite) then none else some r

def mathFn2 (f : Float → Float → Float) (a b : Float) : Option Float :=
  let r := f a b
  if (r.isNaN && !a.isNaN && !b.isNaN) || (r.isInf && a.isFinite && b.isFinite) then none else some r

private def unaryApprox : List (String × (Float → Float)) :=
  [("sqrt", Float.sqrt), ("exp", Float.exp), ("exp2", Float.pow 2), ("exp10", Float.pow 10),
   ("log", Float.log), ("log2", Float.log2), ("log10", fun t => Float.log t / Float.log 10.0),
   ("sin", Float.sin), ("cos", Float.cos), ("tan", Float.tan),
   ("asin", Float.asin), ("acos", Float.acos), ("atan", Float.atan),
   ("sinh", Float.sinh), ("cosh", Float.cosh), ("tanh", Float.tanh)]

private def binaryApprox : List (String × (Float → Float → Float)) :=
  [("atan2", Float.atan2), ("pow", Float.pow)]

def approxOp (name : String) (xs : List Float) : Option Float :=
  match name, xs with
  | "fadd", [a, b] => some (a + b)
  | "fsub", [a, b] => some (a - b)
  | "fmul", [a, b] => some (a * b)
  | "fdiv", [a, b] | "divide", [a, b] => if b == 0 then none else some (a / b)
  | "fma", [a, b, c] | "fmuladd", [a, b, c] => some (a * b + c)
  | "fabs", [a] => some a.abs
  | "rsqrt", [a] => if a <= 0 then none else mathFn (fun t => 1.0 / Float.sqrt t) a
  | "powr", [a, b] => if a < 0 then none else mathFn2 Float.pow a b
  | _, [a] => (unaryApprox.lookup name).bind (mathFn · a)
  | _, [a, b] => (binaryApprox.lookup name).bind (mathFn2 · a b)
  | _, _ => none

def bitLen (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

def shadowOf (name : String) (shs : List Sh) : Option Sh :=
  let anyAp := shs.any fun | .ap _ => true | _ => false
  if exactOps.contains name && !anyAp then
    let qs := shs.filterMap fun | .q r => some r | _ => none
    if qs.length != shs.length then none else
    match Nan.opQ name qs with
    | none => none
    | some s =>
      if bitLen s.num.natAbs > maxBits || bitLen s.den > maxBits then (ratToF64? s).map .ap else some (.q s)
  else
    let fs := shs.mapM fun | .q r => ratToF64? r | .ap x | .nf x => some x
    (fs.bind (approxOp name)).map .ap

/-! ## Sites and Precursors -/

structure Worst where
  bits : Float
  vals : Array Val
  shs : Array Sh
  x : Val
  s : Sh
  tg : Dim3
  lid : Dim3

structure Site where
  name : String
  kind : Nan.PKind
  n : Nat := 0
  bad : Nat := 0
  cross : Nat := 0
  worst : Option Worst := none

structure Precursor where
  line : Nat
  tag : String
  op : String
  kind : Nan.PKind
  count : Nat := 1
  tg : Dim3
  lid : Dim3
  detail : String

def maxPrecursors : Nat := 64

structure G where
  bits : Option Nat
  sites : Std.HashMap Nat Site := {}
  mma : Std.HashMap (Array Nat) (Array (Option (Array (Array (Val × Sh))))) := {}
  precursors : Std.HashMap (Nat × String) Precursor := {}

structure ST where
  fs : Frames PV := [{}]
  runs : Std.HashMap Nat Nat := {}
  deriving Inhabited

def G.k (g : G) (kd : Nan.PKind) : Nat := g.bits.getD (kd.p / 2)

def pkind : FKind → Option Nan.PKind
  | .float => some .float | .half => some .half | .bfloat => some .bfloat | .double => none

def lostF (kd : Nan.PKind) (x s : Option Rat) : Float :=
  match x, s with
  | some x, some s =>
    if Nan.noLoss kd x s then 0 else
    let ulps := ab (x - s) / pow2 (Nan.ulpExp kd s - kd.p + 1)
    if ulps < 1 / 2 then 0 else
    let v := (ratToF64? ulps).elim (1 / 0) Float.log2 + 1
    if v < kd.p.toFloat then v else kd.p.toFloat
  | _, _ => 0

def emaxOf : Nan.PKind → Int
  | .float => 127 | .half => 15 | .bfloat => 127

def nearOvf (kd : Nan.PKind) (q : Rat) : Bool := decide (pow2 (emaxOf kd) ≤ ab q)

def infSign : Val → Option Bool
  | .flt k b => match decodeK k b with | .inf neg => some neg | _ => none
  | _ => none

def isNaNVal : Val → Bool
  | .flt k b => (decodeK k b matches .nan)
  | _ => false

def isSubnormalVal : Val → Bool
  | .flt k b => let (e, m) := expMant k b; e == 0 && m != 0
  | _ => false

def isZeroOrSubnormalVal : Val → Bool
  | .flt k b => (expMant k b).1 == 0
  | _ => false

def isInfCancel (name : String) (x : Val) (vals : Array Val) : Bool :=
  isNaNVal x &&
  match vals[0]?, vals[1]? with
  | some a, some b =>
    match infSign a, infSign b with
    | some sa, some sb => (name == "fsub" && sa == sb) || (name == "fadd" && sa != sb)
    | _, _ => false
  | _, _ => false

def isFtzZeroDivZero (name : String) (x : Val) (vals : Array Val) : Bool :=
  (name == "fdiv" || name == "divide") && isNaNVal x &&
  match vals[0]?, vals[1]? with
  | some a, some b => isZeroOrSubnormalVal a && isZeroOrSubnormalVal b && (isSubnormalVal a || isSubnormalVal b)
  | _, _ => false

def fcmpRat (p : FCmp) (a b : Rat) : Bool :=
  match p with
  | .false | .uno => false
  | .true | .ord => true
  | .oeq | .ueq => a == b
  | .one | .une => a != b
  | .olt | .ult => decide (a < b)
  | .ole | .ule => decide (a ≤ b)
  | .ogt | .ugt => decide (b < a)
  | .oge | .uge => decide (b ≤ a)

def unstableBranchLane (pred : FCmp) (got : Bool) (ra rb qsa qsb : Rat) : Bool :=
  got == fcmpRat pred ra rb && got != fcmpRat pred qsa qsb

def G.addPrecursor (g : G) (ctx : ThreadCtx) (line : Nat) (tag op : String) (kd : Nan.PKind)
    (detail : String) : G :=
  let key := (line, tag)
  match g.precursors.get? key with
  | some p => { g with precursors := g.precursors.insert key { p with count := p.count + 1 } }
  | none =>
    if g.precursors.size ≥ maxPrecursors then g
    else { g with precursors := g.precursors.insert key { line, tag, op, kind := kd, count := 1, tg := ctx.tg, lid := ctx.lid, detail } }

def recordNanPrecursors (g : G) (ctx : ThreadCtx) (line : Nat) (name : String) (kd : Nan.PKind)
    (x : Val) (vals : Array Val) : G :=
  if isInfCancel name x vals then g.addPrecursor ctx line "nan-precursor" name kd "inf-cancel"
  else if isFtzZeroDivZero name x vals then g.addPrecursor ctx line "nan-precursor" name kd "ftz-subnormal-zero-div-zero"
  else g

def recordLane (g : G) (ctx : ThreadCtx) (line : Nat) (name : String) (kd : Nan.PKind) (x : Val)
    (vals : Array Val) (nums : Array Sh) (s : Sh) : G × Option PV :=
  let g := recordNanPrecursors g ctx line name kd x vals
  let allOpsFin := vals.all fun v => (lanRat v).isSome
  let g :=
    if !allOpsFin then g
    else if (infSign x).isSome && s.rat.isSome then
      g.addPrecursor ctx line "overflow-precursor" name kd "finite-shadow-overflow"
    else match lanRat x, s.rat with
      | some rx, some sr =>
        let opsNear := vals.any fun v => (lanRat v).any (nearOvf kd)
        if !opsNear && (nearOvf kd rx || nearOvf kd sr) then
          g.addPrecursor ctx line "overflow-precursor" name kd "near-max-finite"
        else g
      | _, _ => g
  let sFin := match s with | .ap f => f.isFinite | .nf _ => false | .q _ => true
  if !sFin || (lanRat x).isNone then (g, some (.num s)) else
  let k := g.k kd
  let site := { (g.sites.get? line).getD { name, kind := kd } with n := ((g.sites.get? line).map (·.n)).getD 0 + 1 }
  let done (site : Site) : G × Option PV := ({ g with sites := g.sites.insert line site }, some (.num s))
  if !Nan.loses kd k (lanRat x) s.rat then done site else
  let site := { site with bad := site.bad + 1 }
  if (vals.zip nums).any (fun (v, t) => Nan.loses kd k (lanRat v) t.rat) then done site else
  let site := { site with cross := site.cross + 1 }
  let bits := lostF kd (lanRat x) s.rat
  if site.worst.any (bits ≤ ·.bits) then done site else
  done { site with worst := some { bits, vals, shs := nums, x, s, tg := ctx.tg, lid := ctx.lid } }

def lane (g : G) (ctx : ThreadCtx) (line : Nat) (name : String) (kd : Nan.PKind) (x : Val)
    (vals : Array Val) (shs : Array PV) : G × Option PV :=
  match x with
  | .flt _ _ =>
    let nums := shs.toList.filterMap fun | .num s => some s | _ => none
    if nums.length != shs.size then (g, none) else
    match shadowOf name nums with
    | none => (recordNanPrecursors g ctx line name kd x vals, none)
    | some s => recordLane g ctx line name kd x vals nums.toArray s
  | _ => (g, none)

private def modelIntrinsics : List String :=
  unaryApprox.map Prod.fst ++ binaryApprox.map Prod.fst ++ ["rsqrt", "divide", "fabs", "powr", "fma", "fmuladd"]

def base (callee : String) : Option String :=
  match callee.splitOn "." with
  | "air" :: "convert" :: "f" :: _ :: "f" :: _ => some "fpconvert"
  | p0 :: b :: _ :: _ =>
    if p0 != "air" && p0 != "llvm" then none else
    let b := AIRLean.Sem.Float.stripPrec b
    if modelIntrinsics.contains b then some b else none
  | _ => none

def tyKind (t : Ty) : Option Nan.PKind :=
  match laneOf t with | .float k => pkind k | _ => none

def pzKind : Val → Option Nan.PKind
  | .poison t => tyKind t
  | .vec es => es[0]?.bind fun | .poison t => tyKind t | _ => none
  | _ => none

def model : POp → Option (String × Nan.PKind)
  | .fbin op _ k _ _ => do
    let n ← match op with | .fadd => some "fadd" | .fsub => some "fsub" | .fmul => some "fmul" | .fdiv => some "fdiv" | _ => none
    pure (n, ← pkind k)
  | .fneg _ k _ => do pure ("fneg", ← pkind k)
  | .cast .fpext _ _ dst _ _ => do pure ("fpext", ← tyKind dst)
  | .cast .fptrunc _ _ dst _ _ => do pure ("fptrunc", ← tyKind dst)
  | .select _ _ _ pz => do pure ("select", ← pzKind pz)
  | .ext name rty _ => do pure (← base name, ← tyKind rty)
  | _ => none

def shOf (fs : Frames PV) (x : Opnd) (v : Val) : PV := (fs.opnd? x).getD (raw v)

def modelled (g : G) (fs : Frames PV) (s : Step) (name : String) (kd : Nan.PKind) : G × Option PV :=
  let shs := ((opnds s.ins.op).zip s.vals).map fun (o, v) => shOf fs o v
  match name with
  | "select" =>
    match (s.vals[0]? : Option Val), shs[1]?, shs[2]? with
    | some (.int _ c), some a, some b => (g, some (if c &&& 1 != 0 then a else b))
    | some (.vec cs), some (.tup as), some (.tup bs) =>
      if cs.size != as.size || cs.size != bs.size then (g, none) else
      let pick (i : Nat) : Option PV := match cs[i]! with | .int _ c => some (if c &&& 1 != 0 then as[i]! else bs[i]!) | _ => none
      (g, ((List.range cs.size).mapM pick).map (.tup ·.toArray))
    | _, _, _ => (g, none)
  | "fneg" => (g, shs[0]?.bind PV.neg)
  | "fpext" | "fptrunc" | "fpconvert" => (g, shs[0]?)
  | _ =>
    match s.res with
    | .vec xs =>
      let lanes := (List.range xs.size).foldl (fun (acc : G × Option (Array PV)) i =>
        let (g, out) := acc
        let lv := s.vals.map fun | .vec es => es.getD i default | v => v
        let ls := shs.map fun | .tup es => es.getD i .bad | _ => .bad
        let (g, r) := lane g s.ctx s.ins.line name kd xs[i]! lv ls
        (g, match out, r with | some a, some p => some (a.push p) | _, _ => none)) (g, some #[])
      (lanes.1, lanes.2.map .tup)
    | x => lane g s.ctx s.ins.line name kd x s.vals shs

def toApWit : Sh → Sh
  | .q r => match ratToF64? r with | some f => .ap f | none => .ap (if r < 0 then -1.0 / 0.0 else 1.0 / 0.0)
  | s => s

def packPairs (v : Val) (pv : PV) : Option PV :=
  match v, pv with
  | .vec vs, .tup ss =>
    if vs.size != ss.size then none else
    let ps := (vs.zip ss).filterMap fun | (x@(.flt _ _), .num sh) => some (x, sh) | _ => none
    if ps.size == vs.size then some (.packed ps) else none
  | x@(.flt _ _), .num sh => some (.packed #[(x, sh)])
  | _, _ => none

def mmaPair (v : Val) (pv : PV) : Option (Array (Val × Sh)) :=
  match v, pv with
  | .vec vs, .tup es =>
    match (vs[0]? : Option Val), (vs[1]? : Option Val), (es[0]? : Option PV), (es[1]? : Option PV) with
    | some v0@(.flt _ _), some v1@(.flt _ _), some (.num s0), some (.num s1) => some #[(v0, s0), (v1, s1)]
    | _, _, _, _ => none
  | _, _ => none

def mmaElemShadow (lanes : Array (Option (Array (Array (Val × Sh))))) (r c : Nat) :
    Option (Sh × Array Val × Array Sh) := Id.run do
  let z : Val × Sh := (default, Sh.q 0)
  let mut matA := Array.replicate 64 z; let mut matB := Array.replicate 64 z; let mut matC := Array.replicate 64 z
  for l in [0:Group.SIMD] do
    let some abc := lanes.getD l none | return none
    let p0 := Group.fragAt l
    for e in [0:2] do
      matA := matA.set! (p0 + e) (abc[0]![e]!)
      matB := matB.set! (p0 + e) (abc[1]![e]!)
      matC := matC.set! (p0 + e) (abc[2]![e]!)
  let (cVal, cSh) := matC[r * 8 + c]!
  let mut acc : Sh := cSh; let mut vals : Array Val := #[cVal]; let mut shs : Array Sh := #[cSh]
  for k in [0:8] do
    let (aVal, aSh) := matA[r * 8 + k]!; let (bVal, bSh) := matB[k * 8 + c]!
    vals := (vals.push aVal).push bVal; shs := (shs.push aSh).push bSh
    let some prod := shadowOf "fmul" [aSh, bSh] | return none
    let some nxt := shadowOf "fadd" [acc, prod] | return none
    acc := nxt
  return some (acc, vals, shs)

private def flatFloats : Nat → Val → Array Val
  | 0, _ => #[]
  | _ + 1, v@(.flt _ _) => #[v]
  | n + 1, .vec es => es.foldl (fun acc e => acc ++ flatFloats n e) #[]
  | _ + 1, _ => #[]

private def rawSh (v : Val) : Sh :=
  match rawAux 1 v with | .num s => s | _ => .nf 0.0

def collKey (ctx : ThreadCtx) (line n : Nat) : Array Nat :=
  #[ctx.tg.x, ctx.tg.y, ctx.tg.z, ctx.tidx / max ctx.simdWidth 1, line, n]

def checkUnstableBranch (g : G) (fs : Frames PV) (s : Step) (pred : FCmp) (k : FKind) : G :=
  if s.ev || s.ins.dst == 0 then g else
  match pkind k with
  | none => g
  | some kd =>
    let shs := ((opnds s.ins.op).zip s.vals).map fun (o, v) => shOf fs o v
    let checkLane (g : G) (resV aV bV : Val) (aS bS : PV) : G :=
      match resV, lanRat aV, lanRat bV, aS, bS with
      | .int _ b, some ra, some rb, .num sa, .num sb =>
        match sa.rat, sb.rat with
        | some qsa, some qsb =>
          let got := (b &&& 1) != 0
          if unstableBranchLane pred got ra rb qsa qsb then
            g.addPrecursor s.ctx s.ins.line "unstable-branch" "fcmp" kd
              (if got then "computed-true-exact-false" else "computed-false-exact-true")
          else g
        | _, _ => g
      | _, _, _, _, _ => g
    match s.res, (s.vals[0]? : Option Val), (s.vals[1]? : Option Val), (shs[0]? : Option PV), (shs[1]? : Option PV) with
    | .vec rs, some (.vec as_), some (.vec bs_), some (.tup aSs), some (.tup bSs) =>
      (List.range rs.size).foldl (fun g i =>
        checkLane g rs[i]! (as_.getD i default) (bs_.getD i default) (aSs.getD i .bad) (bSs.getD i .bad)) g
    | r, some aV, some bV, some aS, some bS => checkLane g r aV bV aS bS
    | _, _, _, _, _ => g

def obs : Obs ST G where
  init := {}
  step g st s :=
    let ops := opnds s.ins.op
    let fs := st.fs.track s (s.vals.map fun _ => none) none
    let g := match s.ins.op with | .fcmp pred _ k _ _ => checkUnstableBranch g st.fs s pred k | _ => g
    let (g, runs) := match s.ins.op with
      | .sync (.simd op _) _ _ _ =>
        if op.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then
          let n := st.runs.getD s.ins.line 0
          let k := collKey s.ctx s.ins.line n
          let laneIdx := s.ctx.tidx % max s.ctx.simdWidth 1
          let shs := (ops.zip s.vals).map fun (o, v) => shOf st.fs o v
          let entry : Option (Array (Array (Val × Sh))) := do
            pure #[← mmaPair (s.vals.getD 0 default) (shs.getD 0 .bad),
                   ← mmaPair (s.vals.getD 1 default) (shs.getD 1 .bad),
                   ← mmaPair (s.vals.getD 2 default) (shs.getD 2 .bad)]
          ({ g with mma := g.mma.insert k ((g.mma.getD k (Array.replicate Group.SIMD none)).set! laneIdx entry) },
           st.runs.insert s.ins.line (n + 1))
        else (g, st.runs)
      | _ => (g, st.runs)
    if s.ins.dst == 0 || s.ins.op matches .call .. then (g, { fs, runs }) else
    let finish (g' : G) (sh : Option PV) : G × ST :=
      (g', { fs := fs.set s.ins.dst (sh.bind fun p => if p.same s.res then none else some p), runs })
    let runModel : G × ST := match model s.ins.op with
      | some (mname, kd) =>
        if s.ev || s.res matches .undef .label then (g, { fs := fs.set s.ins.dst none, runs })
        else let (g', sh) := modelled g st.fs s mname kd; finish g' sh
      | none => (g, { fs := fs.set s.ins.dst none, runs })
    match s.ins.op with
    | .ext name rty _ =>
      match PackedFloat.packedOpInfo? name with
      | some (true, _, _) =>
        let sh := if !s.ev && !(s.res matches .undef .label) then
            ops[0]?.bind fun o => s.vals[0]?.bind fun v => packPairs v (shOf st.fs o v)
          else none
        (g, { fs := fs.set s.ins.dst sh, runs })
      | some (false, _, _) =>
        match tyKind rty, s.res, ops[0]?.bind st.fs.opnd? with
        | some kd, .vec xs, some (.packed ps) =>
          if s.ev || ps.size != xs.size then (g, { fs := fs.set s.ins.dst none, runs }) else
          let (g', out) := (List.range xs.size).foldl (fun (acc : G × Array PV) i =>
            let (g, out) := acc; let (vIn, sh) := ps[i]!
            ((recordLane g s.ctx s.ins.line "unpack" kd xs[i]! #[vIn] #[sh] (toApWit sh)).1, out.push (PV.num sh))) (g, #[])
          finish g' (some (PV.tup out))
        | some kd, x@(.flt _ _), some (.packed ps) =>
          if s.ev || ps.size != 1 then (g, { fs := fs.set s.ins.dst none, runs }) else
          let (vIn, sh) := ps[0]!
          finish (recordLane g s.ctx s.ins.line "unpack" kd x #[vIn] #[sh] (toApWit sh)).1 (some (PV.num sh))
        | _, _, _ => (g, { fs := fs.set s.ins.dst none, runs })
      | none => runModel
    | _ => runModel
  collResult g st s res :=
    match s.ins.op with
    | .sync (.simd op _) rty _ _ =>
      if op.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then
        match tyKind rty, res with
        | some kd, .vec xs =>
          let k := collKey s.ctx s.ins.line ((st.runs.getD s.ins.line 1) - 1)
          match g.mma.get? k with
          | some lanes =>
            let p0 := Group.fragAt (s.ctx.tidx % max s.ctx.simdWidth 1)
            let (g', shs) := (List.range (min 2 xs.size)).foldl (fun (acc : G × Array PV) e =>
              let (g, out) := acc; let pos := p0 + e
              match mmaElemShadow lanes (pos / 8) (pos % 8) with
              | some (sh, inVals, inShs) =>
                ((recordLane g s.ctx s.ins.line "mma" kd xs[e]! inVals inShs (toApWit sh)).1, out.push (PV.num sh))
              | none => (g, out.push (raw xs[e]!))) (g, #[])
            let tail := (List.range (xs.size - min 2 xs.size)).foldl (fun acc i => acc.push (raw xs[i + 2]!)) shs
            let sh := (some (PV.tup tail)).bind fun (p : PV) => if p.same res then none else some p
            (g', { st with fs := if s.ins.dst != 0 then st.fs.set s.ins.dst sh else st.fs })
          | none => (g, st)
        | _, _ => (g, st)
      else (g, st)
    | _ => (g, st)
  tensorResult g st s name reads pairs dstFk _readTainted :=
    match dstFk >>= pkind with
    | some kd =>
      let opName := if name.startsWith Tensor.CONV then "convolution2d" else "matmul2d"
      let inVals := reads.foldl (fun acc v => acc ++ flatFloats 16 v) #[]
      let witVals :=
        if inVals.size ≤ 64 then inVals
        else
          let head := inVals.extract 0 62
          let acc := (inVals.find? fun v => (lanRat v).isNone).elim head head.push
          (inVals.find? fun v => (lanRat v).any (nearOvf kd)).elim acc acc.push
      let witShs := witVals.map rawSh
      (pairs.foldl (fun g (v, refF) => (recordLane g s.ctx s.ins.line opName kd v witVals witShs (.ap refF)).1) g, st)
    | none => (g, st)

/-! ## Output -/

def dimJ (d : Dim3) : Json := Json.arr #[d.x, d.y, d.z]
def threadJ (tg lid : Dim3) : Json := Json.arr #[dimJ tg, dimJ lid]

def f64Bits : Val → Json
  | .flt k b => (toF64 k b).toBits.toNat
  | _ => .null

def shJson : Sh → Json
  | .q r => Json.arr #[r.num, r.den]
  | .ap x | .nf x => x.toBits.toNat

def kindStr : Nan.PKind → String
  | .float => "float" | .half => "half" | .bfloat => "bfloat"

def G.json (g : G) : Json :=
  let sites := g.sites.toArray.qsort (·.1 < ·.1)
  Json.arr (sites.map fun (line, st) =>
    Json.mkObj [("line", line), ("name", st.name), ("kind", kindStr st.kind), ("k", g.k st.kind),
      ("n", st.n), ("bad", st.bad), ("cross", st.cross),
      ("worst", match st.worst with
        | none => .null
        | some w => Json.mkObj [("vals", Json.arr (w.vals.map f64Bits)),
            ("shs", Json.arr (w.shs.map shJson)), ("x", f64Bits w.x), ("s", shJson w.s),
            ("thread", threadJ w.tg w.lid)])])

def G.precursorsJson (g : G) : Json :=
  let ps := g.precursors.toArray.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  Json.arr (ps.map fun (_, p) =>
    Json.mkObj [("line", p.line), ("tag", p.tag), ("op", p.op), ("kind", kindStr p.kind),
      ("count", p.count), ("thread", threadJ p.tg p.lid), ("detail", p.detail)])

/-! ## Precursor tag soundness -/

theorem unstableBranchLane_exact_false (pred : FCmp) (got : Bool) (a b : Rat) :
    unstableBranchLane pred got a b a b = false := by
  unfold unstableBranchLane; cases got <;> cases fcmpRat pred a b <;> rfl

theorem nearOvf_iff (kd : Nan.PKind) (q : Rat) :
    nearOvf kd q = true ↔ pow2 (emaxOf kd) ≤ ab q := by simp [nearOvf]

theorem isInfCancel_fsub_neg_inf :
    isInfCancel "fsub" (.flt .float 0x7fc00000) #[.flt .float 0xff800000, .flt .float 0xff800000] = true := by decide

theorem isInfCancel_fadd_opp_inf :
    isInfCancel "fadd" (.flt .float 0x7fc00000) #[.flt .float 0x7f800000, .flt .float 0xff800000] = true := by decide

theorem isFtzZeroDivZero_subnormal_true :
    isFtzZeroDivZero "fdiv" (.flt .float 0x7fc00000) #[.flt .float 0x00000001, .flt .float 0x00000001] = true := by decide

end AIRLean.Nan.ShadowRun
