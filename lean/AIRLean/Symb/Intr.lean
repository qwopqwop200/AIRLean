import AIRLean.Symb.Engine
import AIRLean.IR.LowerDefs
import AIRLean.IR.EvalDomainDefs

/-!
# Stage C `air.*` / `llvm.*` intrinsics (`Symb.Search`)

Integer, conversion, and min/max/clamp intrinsics via `AIRLean.IR.EvalDomain.IntDomain` and
`AIRLean.IR.Lower.classifyIntrinsic`; exact float intrinsics via `Sem.Float`; memory, atomic,
and simdgroup-matrix intrinsics with address checks.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.IR.Lower AIRLean.IR.EvalDomain AIRLean.Sem AIRLean.Sem.Eval

def elemTy (L : Layout) (t : Ty) : Ty := match L.resolve t with | .vec _ e => L.resolve e | t => t

def svVecDom : VecDomain SV EM where
  asVec? | .t es => some es | _ => none
  mkVec := SV.t
  fail msg := abort msg

def svIntDom : IntDomain SV TM where
  constInt w v := pure (.i (v % 2 ^ w))
  bin op w a b := binop op a b w
  icmp p w a b := icmp p a b w
  ite w c t f := ite c t f w
  resize w1 w2 signed x := if w2 < w1 then truncV x w1 w2 else resize x w1 w2 signed
  extractBit w i x := match x with
    | .i v => pure (.i ((v >>> i) % 2))
    | _ => do pure (mkS (← extractT i i (z x w)) 1 0 1 (ddOf #[x]))

def lift (L : Layout) (rt : Ty) (args : Array SV) (f : Array SV → EM SV) : EM SV :=
  match L.resolve rt with
  | .vec n _ =>
    if args.any (· matches .t _) then liftVecNM svVecDom true f args
    else .t <$> mapRangeM n fun _ _ => f args
  | _ => f args

def allPoi (evs : Array (SV × Poi)) : EM Poi :=
  evs.foldlM (fun p (_, q) => if q.isEmpty then pure p else pmerge p q) #[]

def isPtrLike : SV → Bool | .p .. | .pu _ => true | _ => false
def isFlt : SV → Bool | .f .. => true | _ => false

def unknownCall (name : String) (args : Array SV) (rt : Ty) : EM (Option (SV × Poi)) := do
  if args.any isPtrLike then abort s!"unmodelled call {name} with pointer argument"
  stat s!"unmodelled:{name}"
  if rt matches .void then return none
  return some (← fresh rt true "intr", #[])

def concCall (name : String) (rt : Ty) (tys : Array Ty) (args : Array SV) : EM (Option SV) := do
  let c ← read
  let L := c.inp.L
  let some vs := (tys.zip args).mapM (fun (t, a) => toValT L t a) | return none
  let (d0, d1) : Dim3 × Dim3 := (⟨0, 0, 0⟩, ⟨1, 1, 1⟩)
  let ctx : ThreadCtx := { tg := d0, lid := d0, tsz := d1, dispatchTsz := d1, tgs := d1, grid := d1, tidx := 0 }
  match c.inp.ops.call ctx name rt vs { base := 2 ^ 23 } with
  | .ok (some v, _) => return some (fromVal L c.nAllocs v)
  | _ => return none

/-- No NaN, no flushed denormal, no two operands equal with different signs. -/
def exactOperands (ftz : Bool) (k : FKind) (xs : Array UInt64) : Bool := Id.run do
  let zf := Sem.Float.fz32 k (ftz && k == .float)
  for x in xs do
    if Sem.Float.isNaN k x || zf x != x then return false
  for i in [0:xs.size] do
    for j in [i + 1:xs.size] do
      let (x, y) := (xs[i]!, xs[j]!)
      if Sem.Float.isZero k (zf x) && Sem.Float.isZero k (zf y) &&
          (x &&& Sem.Float.signBit k) != (y &&& Sem.Float.signBit k) then return false
  return true

def airFloat (fam : String) (llvm : Bool) (args : Array SV) (rt : Ty) (k : FKind) (exact : Bool) : EM SV := do
  let c ← read
  let ftz := c.inp.ftz
  let g (xs : Array SV) : EM SV := do
    if !xs.all isFlt then return .fs true
    let bs := xs.map fun | .f _ b => b | _ => 0
    if !exact || !exactOperands ftz k bs then return .fs true
    let r := if llvm then Sem.Float.llvmFloat fam k ftz bs else Sem.Float.airFloat fam k ftz bs
    return match r with | some r => if r.approx then .fs true else .f k r.bits | none => .fs false
  if args.any (· matches .t _) || (c.inp.L.resolve rt matches .vec ..) then lift c.inp.L rt args g else g args

/-! ## Conversions & Bit Manipulation -/

def convertSpec (spec : ConvertSpec) (args : Array SV) (rt : Ty) : EM SV := do
  let c ← read
  let ftz := c.inp.ftz
  let g (xs : Array SV) : EM SV := do
    let x := xs.getD 0 .none
    if spec.dk == "f" then
      let some k := fkindOfTok spec.dt | return .fs true
      if spec.sk == "f" then
        match x with
        | .f _ b =>
          let sk' := (fkindOfTok spec.st).getD .float
          let r := Sem.Float.convertF sk' k ftz (Sem.Float.fz32 sk' ftz b)
          return if r.approx then .fs true else .f k r.bits
        | x => return x
      match x with
      | .s sx => return .fs sx.dd
      | .i v =>
        let r := Sem.Float.itof (spec.sk == "s") ((tokBits spec.st).getD 0) k (UInt64.ofNat v)
        return if r.approx then .fs true else .f k (Sem.Float.fz32 k ftz r.bits)
      | _ => return .fs true
    if spec.sk == "f" then
      let w := (tokBits spec.dt).getD 0
      match x with
      | .f _ b => return .i (Sem.Float.fsat (spec.dk == "s") w ((fkindOfTok spec.st).getD .float) ftz b).toNat
      | .s sx => return ← freshInt w "cvt" sx.dd
      | .fs d => return ← freshInt w "cvt" d
      | _ => return ← freshInt w "cvt" true
    let (w1, w2) := ((tokBits spec.st).getD 0, (tokBits spec.dt).getD 0)
    if w2 == 0 then return .i 0
    tm (evalIntConvert svIntDom w1 w2 (spec.sk == "s") (spec.dk == "s") spec.sat x)
  lift c.inp.L rt (args.extract 0 1) g

def convert (parts : List String) (args : Array SV) (rt : Ty) : EM SV :=
  match parseConvert (parts.drop 2) with | some spec => convertSpec spec args rt | none => fresh rt true

private def bitBswap (x : SV) (w : Nat) : TM SV := do
  if w < 16 || w % 8 != 0 then return x
  let nb := w / 8
  match x with
  | .i v =>
    let mut out := 0
    for i in [0:nb] do out := out ||| (((v >>> (8 * i)) &&& 0xFF) <<< (8 * (nb - 1 - i)))
    return .i out
  | _ =>
    let ex := z x w
    let mut acc ← extractT 7 0 ex
    for i in [1:nb] do acc ← concatT acc (← extractT (8 * i + 7) (8 * i) ex)
    return mkS acc w 0 (mask w) (ddOf #[x])

private def bitExtract (signed : Bool) (x off bits : SV) (w ow bw : Nat) : TM (Option SV) := do
  if w == 0 then return some (.i 0)
  match off, bits with
  | .i o, .i b =>
    if o + b > w then return none
    if b == 0 then return some (.i 0)
    match x with
    | .i v =>
      let raw := (v >>> o) % (2 ^ b)
      return some (.i (if signed && raw >>> (b - 1) % 2 == 1 then toU ((raw : Int) - 2 ^ b) w else raw))
    | _ =>
      let slice ← extractT (o + b - 1) o (z x w)
      let full ← if b == w then pure slice else if signed then sextT (w - b) slice else zextT (w - b) slice
      return some (mkS full w 0 (if signed then mask w else mask b) (ddOf #[x, off, bits]))
  | _, _ =>
    if ow > w || bw > w then return none
    let (offW, bitsW) := (← resize off ow w false, ← resize bits bw w false)
    let shifted ← binop .lshr x offW w
    let rem ← binop .sub (.i w) bitsW w
    let extV ← binop (if signed then .ashr else .lshr) (← binop .shl shifted rem w) rem w
    let r1 ← ite (← icmp .uge bitsW (.i w) w) shifted extV w
    some <$> ite (← icmp .eq bitsW (.i 0) w) (.i 0) r1 w

private def bitInsert (base ins off bits : SV) (w ow bw : Nat) : TM (Option SV) := do
  if w == 0 then return some (.i 0)
  match off, bits with
  | .i o, .i b =>
    if o ≥ w || o + b > w then return none
    if b == 0 then return some base
    let m := ((2 ^ b - 1) <<< o) &&& mask w
    let kept ← binop .and base (.i (mask w ^^^ m)) w
    some <$> binop .or kept (← binop .and (← binop .shl ins (.i o) w) (.i m) w) w
  | _, _ =>
    if ow > w || bw > w then return none
    let (offW, bitsW) := (← resize off ow w false, ← resize bits bw w false)
    let rawM ← binop .sub (← binop .shl (.i 1) bitsW w) (.i 1) w
    let m ← binop .shl (← ite (← icmp .uge bitsW (.i w) w) (.i (mask w)) rawM w) offW w
    let kept ← binop .and base (← binop .xor m (.i (mask w)) w) w
    let r1 ← binop .or kept (← binop .and (← binop .shl ins offW w) m w) w
    some <$> ite (← icmp .eq bitsW (.i 0) w) base r1 w

private def condValPoison (line : Nat) (msg : String) (target : Nat) (arg0 arg1 : SV) (w : Nat)
    (poi : Poi) : EM Poi := do
  if !(arg1 matches .i 1) then return poi
  let xs := match arg0 with | .t es => es | a => #[a]
  let mut always := false; let mut cs : Array Tm := #[]
  for x in xs do
    match x with
    | .s sx =>
      let c ← tm (eqT sx.e (Tm.c target w))
      match c.cv? with | some 1 => always := true | some _ => pure () | none => cs := cs.push c
    | .i v => if v == target then always := true
    | _ => pure ()
  if always then pmerge poi #[(line, .t, msg)]
  else if !cs.isEmpty then pmerge poi #[(line, .c (← tm (orT cs.toList)), msg)]
  else pure poi

private def withOverflowScalar (bop : IR.BinOp) (signed : Bool) (a b : SV) (w : Nat) : TM (SV × SV) := do
  let res ← binop bop a b w
  if !a.isS && !b.isS then return (res, .i (if concPoison bop signed (!signed) false a.iv b.iv w then 1 else 0))
  let (ea, eb) := (z a w, z b w)
  let ovTm ← match bop, signed with
    | .add, false => uaddOvf ea eb | .sub, false => ultT ea eb
    | .add, true => saddOvf ea eb | .sub, true => ssubOvf ea eb
    | .mul, false => umulOvf ea eb | .mul, true => smulOvf ea eb | _, _ => pure Tm.ff
  return (res, mkS ovTm 1 0 1 (ddOf #[a, b]))

/-! ## Unified integer intrinsic evaluators (`EvalDomain.IntDomain`) -/

private def mul24Scalar (signed : Bool) (w : Nat) (a b : SV) : TM SV := do
  let to24 (v : SV) : TM SV := if w > 24 then do resize (← truncV v w 24) 24 w signed else pure v
  binop .mul (← to24 a) (← to24 b) w

private def evalIntUnOp (op : IntUnIntr) (w : Nat) (x : SV) : TM SV := match op with
  | .popcount => evalPopcount svIntDom w x | .clz => evalClz svIntDom w x
  | .ctz => evalCtz svIntDom w x | .bitreverse => evalBitReverse svIntDom w x
  | .bswap => bitBswap x w | .abs signed _ => if signed then evalAbs svIntDom w x else pure x

private def evalIntBinOp (op : IntBinIntr) (w : Nat) (a b : SV) : TM SV :=
  let nz (f : TM SV) := if w == 0 then pure (.i 0) else f
  match op with
  | .smin => evalMinMax svIntDom true false w a b | .smax => evalMinMax svIntDom true true w a b
  | .umin => evalMinMax svIntDom false false w a b | .umax => evalMinMax svIntDom false true w a b
  | .absdiff s => evalAbsDiff svIntDom s w a b
  | .haddS => evalHadd svIntDom true false w a b | .haddU => evalHadd svIntDom false false w a b
  | .rhaddS => evalHadd svIntDom true true w a b | .rhaddU => evalHadd svIntDom false true w a b
  | .addSatS => nz (evalSatAddSub svIntDom true false w a b)
  | .addSatU => nz (evalSatAddSub svIntDom false false w a b)
  | .subSatS => nz (evalSatAddSub svIntDom true true w a b)
  | .subSatU => nz (evalSatAddSub svIntDom false true w a b)
  | .mulHiS => nz (evalMulHi svIntDom true w a b) | .mulHiU => nz (evalMulHi svIntDom false w a b)
  | .mul24S => mul24Scalar true w a b | .mul24U => mul24Scalar false w a b
  | .rotate => nz (evalRotate svIntDom w a b)

private def evalIntTerOp? (op : IntTerIntr) (w : Nat) : Option (SV → SV → SV → TM SV) := match op with
  | .clampS => some (evalClamp svIntDom true w) | .clampU => some (evalClamp svIntDom false w)
  | .min3S => some (evalMinMax3 svIntDom true false w) | .min3U => some (evalMinMax3 svIntDom false false w)
  | .max3S => some (evalMinMax3 svIntDom true true w) | .max3U => some (evalMinMax3 svIntDom false true w)
  | .median3S => some (evalMedian3 svIntDom true w) | .median3U => some (evalMedian3 svIntDom false w)
  | .mad24S => some fun a b c => do binop .add (← mul24Scalar true w a b) c w
  | .mad24U => some fun a b c => do binop .add (← mul24Scalar false w a b) c w
  | .fshl => some fun a b c => if w == 0 then pure (.i 0) else evalFunnelShift svIntDom false w a b c
  | .fshr => some fun a b c => if w == 0 then pure (.i 0) else evalFunnelShift svIntDom true w a b c
  | .madHiS | .madHiU | .madSatS | .madSatU => none

/-! ## Memory, simdgroup matrix, and narrow-values -/

def memops (base : String) (line : Nat) (lenTy : Ty) (evs : Array (SV × Poi)) : EM Unit := do
  let L ← ctxL
  let lw := match L.resolve lenTy with | .int w => w | _ => 64
  let ((dv, dp), (nv, np)) := (evs[0]!, evs[2]!)
  let nl ← tm (resize nv lw 64)
  if base == "memset" then
    let .p duid doff := dv | abort "memset through unknown pointer"
    if nl matches .i 0 then return
    if !np.isEmpty then poisonUse np line "memset length"
    access dv dp nl true line
    if let some m := (← getSt).mem.get? duid then
      let m := match doff, nl, evs[1]!.1 with
        | .i o, .i n, .i v => let o := sextInt o 64; let m := m.cut o (o + n); { m with fills := m.fills.push (o, o + n, v % 256) }
        | _, _, _ => { m with cells := {}, fills := #[] }
      modSt fun s => { s with mem := s.mem.insert duid m }
    return
  let (sv, sp) := evs[1]!
  let (.p duid doff, .p suid soff) := (dv, sv) | abort s!"{base} through unknown pointer"
  if nl matches .i 0 then return
  if !np.isEmpty then poisonUse np line s!"{base} length"
  access sv sp nl false line; access dv dp nl true line
  let st ← getSt
  if let some m := st.mem.get? duid then
    let src := st.mem.get? suid
    let m := match doff, soff, nl with
      | .i d, .i s, .i n => Id.run do
        let (dO, sO) := (sextInt d 64, sextInt s 64)
        let mut m := m.cut dO (dO + n)
        for (o, cl) in (src.map (·.cells.toList)).getD [] do
          if sO ≤ o && o + cl.n ≤ sO + n then m := { m with cells := m.cells.insert (o - sO + dO) cl }
        for (a, b, byte) in (src.map (·.fills)).getD #[] do
          let (lo, hi) := (max a sO, min b (sO + n))
          if lo < hi then m := { m with fills := m.fills.push (lo - sO + dO, hi - sO + dO, byte) }
        return m
      | _, _, _ => { m with cells := {}, fills := #[] }
    modSt fun s => { s with mem := s.mem.insert duid m }

def sgmatrix (ins : Instr) (op : String) (tys : Array Ty) (evs : Array (SV × Poi)) (rt : Ty) :
    EM (Option (SV × Poi)) := do
  let (L, args) := (← ctxL, evs.map (·.1))
  if op == "init_filled" then
    let n := match L.resolve rt with | .vec n _ => n | _ => 0
    return some (.t (Array.replicate n (args.getD 0 .none)), #[])
  if op == "load" || op == "store" then
    let load := op == "load"
    let (pv, pp) := if load then evs[0]! else evs[1]!
    let rest := args.extract (if load then 1 else 2) args.size
    let restTy := tys.extract (if load then 1 else 2) tys.size
    let .p uid poff := pv | abort "simdgroup_matrix access through unknown pointer"
    let esz := tySize L (elemTy L (if load then rt else L.resolve (tys.getD 0 .void)))
    let asVec (v : SV) := match v with | .t es => es | x => #[x]
    let (stv, org) ← match L.resolve (restTy.getD 0 .void) with
      | .int _ =>
        let (epr, org) := (rest.getD 0 .none, asVec (rest.getD 1 .none))
        let .i trv := rest.getD 2 .none | abort "simdgroup_matrix with symbolic transpose flag"
        if trv != 0 then
          if org.any (fun | .i 0 => false | _ => true) then abort "transposed simdgroup_matrix access with origin"
          pure (#[epr, .i 1], org)
        else pure (#[.i 1, epr], org)
      | _ => pure (asVec (rest.getD 1 .none), asVec (rest.getD 2 .none))
    let lane ← tm (resize (← get).lane 32 64)
    let b (o : IR.BinOp) (x y : SV) : EM SV := tm (binop o x y 64)
    let qid ← b .udiv lane (.i 4)
    let r ← b .add (← b .and qid (.i 4)) (← b .urem (← b .udiv lane (.i 2)) (.i 4))
    let cc ← b .add (← b .mul (← b .and qid (.i 2)) (.i 2)) (← b .mul (← b .urem lane (.i 2)) (.i 2))
    for k in [0:2] do
      let idx ← b .add (← b .mul (← b .add (← b .add cc (.i k)) (org.getD 0 .none)) (stv.getD 0 .none))
        (← b .mul (← b .add r (org.getD 1 .none)) (stv.getD 1 .none))
      access (.p uid (← b .add poff (← b .mul idx (.i esz)))) pp (.i esz) (!load) ins.line
    if load then return some (← fresh rt true "sgm", #[]) else return none
  if rt matches .void then return none
  return some (← fresh rt true "sgm", #[])

def narrowValues (fn : Function) (L : Layout) : Std.HashSet String := Id.run do
  let instrs := fn.blocks.foldl (fun acc b => acc ++ b.instrs.filter (·.res.isSome)) #[]
  let mut s : Std.HashSet String := {}; let mut changed := true
  while changed do
    changed := false
    for ins in instrs do
      let some r := ins.res | continue
      if s.contains r then continue
      let n : Value → Bool | .local nm _ => s.contains nm | _ => false
      let ok : Bool := match ins.op with
        | .cast .fpext v _ => (elemTy L (valTy v) matches .float .half | .float .bfloat)
        | .fneg a | .extractelement a _ => n a
        | .phi inc => inc.any (n ·.1)
        | .insertelement a b _ | .shufflevector a b _ => n a || n b
        | .call callee _ args _ => match classifyIntrinsic callee with
          | .convert spec => !spec.sat && spec.dk == "f" && spec.sk == "f" &&
              fkindOfTok spec.dt == some .float && (fkindOfTok spec.st == some .half || fkindOfTok spec.st == some .bfloat)
          | .airFlt fam | .llvmFlt fam => ["fabs", "rint", "floor", "ceil", "trunc", "round"].contains fam && args.head?.any n
          | _ => false
        | _ => false
      if ok then s := s.insert r; changed := true
  return s

/-! ## `callIntrinsic` -/

private def outPtrCall (name : String) (line : Nat) (tys : Array Ty) (evs : Array (SV × Poi))
    (rt : Ty) : EM (Option (SV × Poi)) := do
  let (L, (pv, pp)) := (← ctxL, evs[1]!)
  unless pv matches .p .. do abort s!"{name} through unknown pointer (line {line})"
  let vt := match L.resolve (tys.getD 1 .void) with | .ptr t _ => L.resolve t | t => t
  access pv pp (.i (tySize L vt)) true line
  storeValue pv vt (← fresh vt) #[] none
  return some (← fresh rt, #[])

private def airFloatCall (fi : FnInfo) (name fam : String) (args : Array SV)
    (argVals : List Value) (rt : Ty) (k : FKind) (poi : Poi) : EM (Option (SV × Poi)) := do
  let (L, st) := (← ctxL, ← getSt)
  if args.any (fun | .p uid _ => st.mem.contains uid | _ => false) then
    abort s!"unmodelled intrinsic {name} with a pointer to thread memory"
  let nm := stripPrec fam; let mut exact := Sem.Float.exactAir fam k
  if exact && (nm == "sqrt" || nm == "rsqrt") && k == .float then
    if let some (.local v _) := argVals.head? then
      let key := fi.fn.name
      let ns ← match (← get).narrow.get? key with
        | some s => pure s
        | none => let s := narrowValues fi.fn L; modify fun e => { e with narrow := e.narrow.insert key s }; pure s
      if ns.contains v then exact := false
  return some (← airFloat fam false args rt k exact, poi)

def callIntrinsic (ins : Instr) (fi : FnInfo) (name : String) (tys : Array Ty)
    (evs : Array (SV × Poi)) (argVals : List Value) : EM (Option (SV × Poi)) := do
  let L ← ctxL
  let (rt, args, poi, line) := (L.resolve ins.ty, evs.map (·.1), ← allPoi evs, ins.line)
  let (et, isLlvm) := (elemTy L rt, name.startsWith "llvm.")
  let fallback : EM (Option (SV × Poi)) := do
    if rt matches .void then return ← unknownCall name args rt
    match et with
    | .float k =>
      let base := (name.splitOn ".").getD 1 ""
      if isLlvm then return some (← airFloat base true args rt k (Sem.Float.exactLlvm base), poi)
      else if name.startsWith "air." then airFloatCall fi name base args argVals rt k poi
      else unknownCall name args rt
    | _ => unknownCall name args rt
  match classifyIntrinsic name with
  | .nop =>
    if name.startsWith "llvm.assume" then
      if let .s cx := args.getD 0 .none then
        let (r, m) ← satModel cx.e
        if r == .sat then assume cx.e m
    return none
  | .lifetime isStart =>
    if let .p uid off := args.getD 1 .none then
      if let some m := (← getSt).mem.get? uid then
        let m' : AMem := if !isStart then { m with live := false, cells := {}, fills := #[] }
          else match args.getD 0 .none, off with
            | .i sz, .i o =>
              let oI := sextInt o 64
              let szI : Int := if sz ≥ 0x8000000000000000 then (m.size : Int) - oI else (sz : Int)
              if 0 ≤ oI && oI + szI ≤ (m.size : Int) then { m.cut oI (oI + szI) with live := true }
              else { m with live := true }
            | _, _ => { m with live := true, cells := {}, fills := #[] }
        modSt fun s => { s with mem := s.mem.insert uid m' }
    return none
  | .memOp kind => memops kind.llvmName line (tys.getD 2 (.int 64)) evs; return none
  | .expect => return some (args.getD 0 .none, poi)
  | .convert spec => return some (← convertSpec spec args rt, poi)
  | .simdMatrix8x8 op => sgmatrix ins op tys evs rt
  | .boolVecReduce isAny =>
    let lanes := match args.getD 0 .none with | .t es => es | a => #[a]
    let r ← tm (lanes.foldlM (fun acc x => binop (if isAny then .or else .and) acc x 1) (.i (if isAny then 0 else 1)))
    return some (r, poi)
  | .frexp | .sincos => if evs.size == 2 then outPtrCall name line tys evs rt else fallback
  | .builtinGetter fam => match fam with
    | "is_uniform" => return some (.i 1, #[])
    | "get_simdgroup_size" | "get_threads_per_simdgroup" => return some (.i SIMD, #[])
    | "get_thread_index_in_simdgroup" =>
      return some (← tm (resize (← get).lane 32 (match rt with | .int w => w | _ => 32)), #[])
    | "normalize_function_constant_predicate" =>
      let mut x := args.getD 0 .none
      if let .int b := L.resolve (tys.getD 0 .void) then if b > 1 then x ← tm (icmp .ne x (.i 0) b)
      return some (x, #[])
    | _ => fallback
  | .intUn op =>
    let .int w := et | return ← fallback
    let r ← lift L rt (args.extract 0 1) fun xs => tm (evalIntUnOp op w (xs.getD 0 .none))
    let poi ← if args.size > 1 then
      match op with
      | .clz => condValPoison line (if isLlvm then "llvm.ctlz of 0" else "air.clz of 0") 0 args[0]! args[1]! w poi
      | .ctz => condValPoison line (if isLlvm then "llvm.cttz of 0" else "air.ctz of 0") 0 args[0]! args[1]! w poi
      | .abs true true => condValPoison line "llvm.abs of INT_MIN" (2 ^ (w - 1)) args[0]! args[1]! w poi
      | _ => pure poi
      else pure poi
    return some (r, poi)
  | .intBin op =>
    let .int w := et | return ← fallback
    return some (← lift L rt (args.extract 0 2) fun xs => tm (evalIntBinOp op w (xs.getD 0 .none) (xs.getD 1 .none)), poi)
  | .intTer op =>
    let .int w := et | return ← fallback
    if let some f := evalIntTerOp? op w then
      return some (← lift L rt (args.extract 0 3) fun xs => tm (f (xs.getD 0 .none) (xs.getD 1 .none) (xs.getD 2 .none)), poi)
    match op with
    | .madSatS | .madSatU =>
      if args.all (·.isInt) then
        match ← concCall name rt tys args with | some v => return some (v, poi) | none => abort "mad_sat on concrete operands"
      return some (← fresh rt (ddOf args) "aint", poi)
    | _ => fallback
  | .intWithOvf bop signed =>
    if let .struct fs _ := L.resolve rt then
      if fs.length == 2 then
        match L.resolve fs[0]! with
        | .int sw =>
          let (res, ovf) ← tm (withOverflowScalar bop signed (args.getD 0 .none) (args.getD 1 .none) sw)
          return some (.t #[res, ovf], poi)
        | .vec n (.int sw) =>
          let asV (v : SV) := match v with | .t es => es | a => Array.replicate n a
          let (a0, b0) := (asV (args.getD 0 .none), asV (args.getD 1 .none)); let mut rs := #[]; let mut os := #[]
          for k in [0:n] do
            let (rv, ov) ← tm (withOverflowScalar bop signed (a0.getD k .none) (b0.getD k .none) sw)
            rs := rs.push rv; os := os.push ov
          return some (.t #[.t rs, .t os], poi)
        | _ => pure ()
    unknownCall name args rt
  | .llvmFlt base =>
    let .float k := et | return ← unknownCall name args rt
    if base == "fmuladd" || base == "fma" then
      let ftz := (← read).inp.ftz
      let r ← lift L rt (args.extract 0 3) fun xs => pure <|
        match xs.getD 0 .none, xs.getD 1 .none, xs.getD 2 .none with
        | .f _ a, .f _ b, .f _ c => let r := Sem.Float.fma k ftz a b c; if r.approx then .fs true else .f k r.bits
        | _, _, _ => .fs true
      return some (r, poi)
    return some (← airFloat base true args rt k (Sem.Float.exactLlvm base), poi)
  | .airFlt fam =>
    let .float k := et | return ← fallback
    airFloatCall fi name fam args argVals rt k poi
  | .dot | .vecReduce _ | .llvmPowi | .other _ =>
    if !name.startsWith "air." then return ← fallback
    let parts := name.splitOn "."
    let (fam, p2) := (parts.getD 1 "", parts.getD 2 "")
    if ((fam == "wg" || fam == "simdgroup") && parts.length > 2 && p2 == "barrier") ||
        fam == "mem_barrier" || (fam == "atomic" && parts.length > 2 && p2 == "fence") then return none
    if fam.startsWith "simd_" || fam.startsWith "quad_" then stat "collectives"; return some (← fresh rt true "coll", #[])
    if fam == "atomic" then
      let (pv, pp) := evs[0]!
      let .p uid _ := pv | abort s!"atomic through unknown pointer (line {line})"
      let vt := match L.resolve (tys.getD 0 .void) with | .ptr t _ => L.resolve t | t => t
      let isWr := parts.getD 3 "" != "load"
      access pv pp (.i (tySize L vt)) isWr line
      if (← getSt).mem.contains uid && isWr then storeValue pv vt (← fresh vt) #[] none
      if rt matches .void then return none else return some (← fresh rt true "atomic", #[])
    if (fam == "load" || fam == "store") && (parts.contains "system_coherent" || parts.contains "device_coherent") then
      let isLoad := fam == "load"
      let (pv, pp) := evs[if isLoad then 0 else 1]!
      unless pv matches .p .. do abort s!"coherent {fam} through unknown pointer"
      access pv pp (.i (tySize L (if isLoad then rt else tys.getD 0 .void))) (!isLoad) line
      if isLoad then return some (← fresh rt true, #[]) else return none
    if let .int w := et then
      let intW (i : Nat) := match elemTy L (tys.getD i (.int 32)) with | .int k => k | _ => 32
      if fam == "extract_bits" then
        let signed := (parts.drop 2).dropLast.contains "s"
        let (ow, bw) := (intW 1, intW 2)
        return some (← lift L rt (args.extract 0 3) fun xs => do
          match ← tm (bitExtract signed (xs.getD 0 .none) (xs.getD 1 .none) (xs.getD 2 .none) w ow bw) with
          | some v => pure v | none => fresh (.int w) (ddOf xs) "extbits", poi)
      if fam == "insert_bits" then
        let (ow, bw) := (intW 2, intW 3)
        return some (← lift L rt (args.extract 0 4) fun xs => do
          match ← tm (bitInsert (xs.getD 0 .none) (xs.getD 1 .none) (xs.getD 2 .none) (xs.getD 3 .none) w ow bw) with
          | some v => pure v | none => fresh (.int w) (ddOf xs) "insbits", poi)
    fallback

end AIRLean.Symb.Search
