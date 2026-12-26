import AIRLean.Symb.Engine
import AIRLean.IR.LowerDefs
import AIRLean.IR.EvalDomainDefs

/-!
# `air.*` / `llvm.*` intrinsics of the stage C executor (the port of `tests/symb_ref/intr.py`, formerly airlean/symb/)

Integer, conversion and min/max/clamp intrinsics are modelled on terms via shared
`AIRLean.IR.EvalDomain.IntDomain` builders and classified via `AIRLean.IR.Lower.classifyIntrinsic`.
Float functions are computed when the interpreter's value is the GPU's (`Sem.Float.exactAir`,
`Sem.Float.exactLlvm`) and the operands are exact (`exactOperands`), else they give an unknown
float. Collectives and simdgroup matrix multiplies give fresh data-dependent values; atomics,
coherent loads and stores and simdgroup matrix loads and stores check the addresses they touch.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.IR.Lower AIRLean.IR.EvalDomain AIRLean.Sem AIRLean.Sem.Eval

def elemTy (L : Layout) (t : Ty) : Ty :=
  match L.resolve t with
  | .vec _ e => L.resolve e
  | t => t

/-- `VecDomain` instance for Stage C symbolic values in `EM`. -/
def svVecDom : VecDomain SV EM where
  asVec? | .t es => some es | _ => none
  mkVec := SV.t
  fail msg := abort msg

/-- `IntDomain` instance for Stage C symbolic integers in `TM`. -/
def svIntDom : IntDomain SV TM where
  constInt w v := pure (.i (v % 2 ^ w))
  bin op w a b := binop op a b w
  icmp p w a b := icmp p a b w
  ite w c t f := ite c t f w
  resize w1 w2 signed x := if w2 < w1 then truncV x w1 w2 else resize x w1 w2 signed
  extractBit w i x := match x with
    | .i v => pure (.i ((v >>> i) % 2))
    | _ => do pure (mkS (← extractT i i (z x w)) 1 0 1 (ddOf #[x]))

/-- Apply a scalar function lane-wise when the result type is a vector (`intr._lift`). -/
def lift (L : Layout) (rt : Ty) (args : Array SV) (f : Array SV → EM SV) : EM SV :=
  match L.resolve rt with
  | .vec n _ =>
    if args.any (· matches .t _) then liftVecNM svVecDom true f args
    else .t <$> mapRangeM n fun _ _ => f args
  | _ => f args

def allPoi (evs : Array (SV × Poi)) : EM Poi := do
  let mut p : Poi := #[]
  for (_, q) in evs do
    if !q.isEmpty then p ← pmerge p q
  return p

def isPtrLike : SV → Bool
  | .p .. | .pu _ => true
  | _ => false

def isFlt : SV → Bool
  | .f .. => true
  | _ => false

def unknownCall (name : String) (args : Array SV) (rt : Ty) : EM (Option (SV × Poi)) := do
  if args.any isPtrLike then abort s!"unmodelled call {name} with pointer argument"
  stat s!"unmodelled:{name}"
  if rt matches .void then return none
  return some (← fresh rt true "intr", #[])

/-- The case's interpreter on concrete operands (an intrinsic Python computes concretely). -/
def concCall (name : String) (rt : Ty) (tys : Array Ty) (args : Array SV) : EM (Option SV) := do
  let c ← read
  let L := c.inp.L
  let some vs := (tys.zip args).mapM (fun (t, a) => toValT L t a) | return none
  let d0 : Dim3 := ⟨0, 0, 0⟩
  let d1 : Dim3 := ⟨1, 1, 1⟩
  let ctx : ThreadCtx :=
    { tg := d0, lid := d0, tsz := d1, dispatchTsz := d1, tgs := d1, grid := d1, tidx := 0 }
  let pm : Concrete.Priv := { base := 2 ^ 23 }
  match c.inp.ops.call ctx name rt vs pm with
  | .ok (some v, _) => return some (fromVal L c.nAllocs v)
  | _ => return none

/-- `intr._exact_operands`: no NaN, no flushed denormal, no two operands equal with different
signs. -/
def exactOperands (ftz : Bool) (k : FKind) (xs : Array UInt64) : Bool := Id.run do
  let fl := ftz && k == .float
  let zf (x : UInt64) : UInt64 := Sem.Float.fz32 k fl x
  for x in xs do
    if Sem.Float.isNaN k x || zf x != x then return false
  for i in [0:xs.size] do
    for j in [i + 1:xs.size] do
      let x := xs[i]!
      let y := xs[j]!
      let zero := Sem.Float.isZero k (zf x) && Sem.Float.isZero k (zf y)
      if zero && (x &&& Sem.Float.signBit k) != (y &&& Sem.Float.signBit k) then return false
  return true

/-- `intr._air_float` (`llvm`: `Sem.Float.llvmFloat` of `base`, else `Sem.Float.airFloat` of `fam`). -/
def airFloat (fam : String) (llvm : Bool) (args : Array SV) (rt : Ty) (k : FKind) (exact : Bool) :
    EM SV := do
  let c ← read
  let ftz := c.inp.ftz
  let g (xs : Array SV) : EM SV := do
    if !xs.all isFlt then return .fs true
    let bs := xs.map fun x => match x with | .f _ b => b | _ => 0
    if !exact || !exactOperands ftz k bs then return .fs true
    let r := if llvm then Sem.Float.llvmFloat fam k ftz bs else Sem.Float.airFloat fam k ftz bs
    match r with
    | some r => return if r.approx then .fs true else .f k r.bits
    | none => return .fs false
  if args.any (· matches .t _) || (c.inp.L.resolve rt matches .vec ..) then lift c.inp.L rt args g
  else g args

/-! ## Conversions (`intr._convert`) -/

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
        let w := (tokBits spec.st).getD 0
        let r := Sem.Float.itof (spec.sk == "s") w k (UInt64.ofNat v)
        if r.approx then return .fs true
        return .f k (Sem.Float.fz32 k ftz r.bits)
      | _ => return .fs true
    if spec.sk == "f" then
      let w := (tokBits spec.dt).getD 0
      match x with
      | .f _ b =>
        let sk' := (fkindOfTok spec.st).getD .float
        return .i (Sem.Float.fsat (spec.dk == "s") w sk' ftz b).toNat
      | .s sx => return ← freshInt w "cvt" sx.dd
      | .fs d => return ← freshInt w "cvt" d
      | _ => return ← freshInt w "cvt" true
    let w1 := (tokBits spec.st).getD 0
    let w2 := (tokBits spec.dt).getD 0
    if w2 == 0 then return .i 0
    tm (evalIntConvert svIntDom w1 w2 (spec.sk == "s") (spec.dk == "s") spec.sat x)
  lift c.inp.L rt (args.extract 0 1) g

def convert (parts : List String) (args : Array SV) (rt : Ty) : EM SV :=
  match parseConvert (parts.drop 2) with
  | some spec => convertSpec spec args rt
  | none => fresh rt true

/-! ## Specialized bit-manipulation & overflow helpers -/

private def bitBswap (x : SV) (w : Nat) : TM SV := do
  if w < 16 || w % 8 != 0 then return x
  let nb := w / 8
  let dd := ddOf #[x]
  match x with
  | .i v =>
    let mut out := 0
    for i in [0:nb] do
      let byte := (v >>> (8 * i)) &&& 0xFF
      out := out ||| (byte <<< (8 * (nb - 1 - i)))
    return .i out
  | _ =>
    let ex := z x w
    let mut acc ← extractT 7 0 ex
    for i in [1:nb] do
      let byte ← extractT (8 * i + 7) (8 * i) ex
      acc ← concatT acc byte
    return mkS acc w 0 (mask w) dd

private def bitExtract (signed : Bool) (x off bits : SV) (w ow bw : Nat) : TM (Option SV) := do
  if w == 0 then return some (.i 0)
  let dd := ddOf #[x, off, bits]
  match off, bits with
  | .i o, .i b =>
    if o + b > w then return none
    if b == 0 then return some (.i 0)
    match x with
    | .i v =>
      let raw := (v >>> o) % (2 ^ b)
      let res := if signed && raw >>> (b - 1) % 2 == 1 then toU ((raw : Int) - 2 ^ b) w else raw
      return some (.i res)
    | _ =>
      let slice ← extractT (o + b - 1) o (z x w)
      let full ← if b == w then pure slice
        else if signed then sextT (w - b) slice
        else zextT (w - b) slice
      return some (mkS full w 0 (if signed then mask w else mask b) dd)
  | _, _ =>
    if ow > w || bw > w then return none
    let offW ← resize off ow w false
    let bitsW ← resize bits bw w false
    let shifted ← binop .lshr x offW w
    let rem ← binop .sub (.i w) bitsW w
    let shlV ← binop .shl shifted rem w
    let extV ← binop (if signed then .ashr else .lshr) shlV rem w
    let zeroC ← icmp .eq bitsW (.i 0) w
    let fullC ← icmp .uge bitsW (.i w) w
    let r1 ← ite fullC shifted extV w
    some <$> ite zeroC (.i 0) r1 w

private def bitInsert (base ins off bits : SV) (w ow bw : Nat) : TM (Option SV) := do
  if w == 0 then return some (.i 0)
  match off, bits with
  | .i o, .i b =>
    if o ≥ w || o + b > w then return none
    if b == 0 then return some base
    let m : Nat := ((2 ^ b - 1) <<< o) &&& mask w
    let invM : Nat := (mask w) ^^^ m
    let kept ← binop .and base (.i invM) w
    let shifted ← binop .shl ins (.i o) w
    let masked ← binop .and shifted (.i m) w
    some <$> binop .or kept masked w
  | _, _ =>
    if ow > w || bw > w then return none
    let offW ← resize off ow w false
    let bitsW ← resize bits bw w false
    let oneSh ← binop .shl (.i 1) bitsW w
    let rawM ← binop .sub oneSh (.i 1) w
    let fullC ← icmp .uge bitsW (.i w) w
    let lowM ← ite fullC (.i (mask w)) rawM w
    let m ← binop .shl lowM offW w
    let invM ← binop .xor m (.i (mask w)) w
    let kept ← binop .and base invM w
    let shifted ← binop .shl ins offW w
    let masked ← binop .and shifted m w
    let r1 ← binop .or kept masked w
    let zeroC ← icmp .eq bitsW (.i 0) w
    some <$> ite zeroC base r1 w

/-- Emit a conditional poison entry when `flagArg` is `i1 1` and any lane of `arg0` equals `target`
(shared by `llvm.ctlz`/`llvm.cttz`/`air.clz`/`air.ctz` for `0` and `llvm.abs` for `INT_MIN`). -/
private def condValPoison (line : Nat) (msg : String) (target : Nat) (arg0 arg1 : SV) (w : Nat)
    (poi : Poi) : EM Poi := do
  let mut poi := poi
  if arg1 matches .i 1 then
    let xs := match arg0 with | .t es => es | a => #[a]
    let mut always := false
    let mut cs : Array Tm := #[]
    for x in xs do
      match x with
      | .s sx =>
        let c ← tm (eqT sx.e (Tm.c target w))
        match c.cv? with
        | some 1 => always := true
        | some _ => pure ()
        | none => cs := cs.push c
      | .i v => if v == target then always := true
      | _ => pure ()
    if always then poi ← pmerge poi #[(line, .t, msg)]
    else if !cs.isEmpty then poi ← pmerge poi #[(line, .c (← tm (orT cs.toList)), msg)]
  return poi

private def withOverflowScalar (bop : IR.BinOp) (signed : Bool) (a b : SV) (w : Nat) : TM (SV × SV) := do
  let res ← binop bop a b w
  if !a.isS && !b.isS then
    let ov := concPoison bop signed (!signed) false a.iv b.iv w
    return (res, .i (if ov then 1 else 0))
  let ea := z a w
  let eb := z b w
  let ovTm ← match bop, signed with
    | .add, false => uaddOvf ea eb
    | .sub, false => ultT ea eb
    | .add, true => saddOvf ea eb
    | .sub, true => ssubOvf ea eb
    | .mul, false => umulOvf ea eb
    | .mul, true => smulOvf ea eb
    | _, _ => pure Tm.ff
  return (res, mkS ovTm 1 0 1 (ddOf #[a, b]))

/-! ## Unified integer intrinsic evaluators (`EvalDomain.IntDomain`) -/

private def mul24Scalar (signed : Bool) (w : Nat) (a b : SV) : TM SV := do
  let to24 (v : SV) : TM SV := if w > 24 then do resize (← truncV v w 24) 24 w signed else pure v
  binop .mul (← to24 a) (← to24 b) w

private def evalIntUnOp (op : IntUnIntr) (w : Nat) (x : SV) : TM SV :=
  match op with
  | .popcount => evalPopcount svIntDom w x
  | .clz => evalClz svIntDom w x
  | .ctz => evalCtz svIntDom w x
  | .bitreverse => evalBitReverse svIntDom w x
  | .bswap => bitBswap x w
  | .abs signed _ => if signed then evalAbs svIntDom w x else pure x

private def evalIntBinOp (op : IntBinIntr) (w : Nat) (a b : SV) : TM SV :=
  match op with
  | .smin => evalMinMax svIntDom true false w a b
  | .smax => evalMinMax svIntDom true true w a b
  | .umin => evalMinMax svIntDom false false w a b
  | .umax => evalMinMax svIntDom false true w a b
  | .absdiff signed => evalAbsDiff svIntDom signed w a b
  | .haddS => evalHadd svIntDom true false w a b
  | .haddU => evalHadd svIntDom false false w a b
  | .rhaddS => evalHadd svIntDom true true w a b
  | .rhaddU => evalHadd svIntDom false true w a b
  | .addSatS => if w == 0 then pure (.i 0) else evalSatAddSub svIntDom true false w a b
  | .addSatU => if w == 0 then pure (.i 0) else evalSatAddSub svIntDom false false w a b
  | .subSatS => if w == 0 then pure (.i 0) else evalSatAddSub svIntDom true true w a b
  | .subSatU => if w == 0 then pure (.i 0) else evalSatAddSub svIntDom false true w a b
  | .mulHiS => if w == 0 then pure (.i 0) else evalMulHi svIntDom true w a b
  | .mulHiU => if w == 0 then pure (.i 0) else evalMulHi svIntDom false w a b
  | .mul24S => mul24Scalar true w a b
  | .mul24U => mul24Scalar false w a b
  | .rotate => if w == 0 then pure (.i 0) else evalRotate svIntDom w a b

private def evalIntTerOp? (op : IntTerIntr) (w : Nat) : Option (SV → SV → SV → TM SV) :=
  match op with
  | .clampS => some (evalClamp svIntDom true w)
  | .clampU => some (evalClamp svIntDom false w)
  | .min3S => some (evalMinMax3 svIntDom true false w)
  | .min3U => some (evalMinMax3 svIntDom false false w)
  | .max3S => some (evalMinMax3 svIntDom true true w)
  | .max3U => some (evalMinMax3 svIntDom false true w)
  | .median3S => some (evalMedian3 svIntDom true w)
  | .median3U => some (evalMedian3 svIntDom false w)
  | .mad24S => some fun a b c => do binop .add (← mul24Scalar true w a b) c w
  | .mad24U => some fun a b c => do binop .add (← mul24Scalar false w a b) c w
  | .fshl => some fun a b c => if w == 0 then pure (.i 0) else evalFunnelShift svIntDom false w a b c
  | .fshr => some fun a b c => if w == 0 then pure (.i 0) else evalFunnelShift svIntDom true w a b c
  | .madHiS | .madHiU | .madSatS | .madSatU => none

/-! ## Memory intrinsics (`intr._memops`) -/

def memops (base : String) (line : Nat) (lenTy : Ty) (evs : Array (SV × Poi)) : EM Unit := do
  let L ← ctxL
  let lw := match L.resolve lenTy with | .int w => w | _ => 64
  let (dv, dp) := evs[0]!
  let (nv, np) := evs[2]!
  let nl ← tm (resize nv lw 64)
  if base == "memset" then
    let (vv, _) := evs[1]!
    let .p duid doff := dv | abort "memset through unknown pointer"
    if nl matches .i 0 then return
    if !np.isEmpty then poisonUse np line "memset length"
    access dv dp nl true line
    if let some m := (← getSt).mem.get? duid then
      let m := match doff, nl, vv with
        | .i o, .i n, .i v =>
          let o := sextInt o 64
          let m := m.cut o (o + n)
          { m with fills := m.fills.push (o, o + n, v % 256) }
        | _, _, _ => { m with cells := {}, fills := #[] }
      modSt fun s => { s with mem := s.mem.insert duid m }
    return
  let (sv, sp) := evs[1]!
  let (.p duid doff, .p suid soff) := (dv, sv) | abort s!"{base} through unknown pointer"
  if nl matches .i 0 then return
  if !np.isEmpty then poisonUse np line s!"{base} length"
  access sv sp nl false line
  access dv dp nl true line
  let st ← getSt
  if let some m := st.mem.get? duid then
    let src := st.mem.get? suid
    let m ← match doff, soff, nl with
      | .i d, .i s, .i n => do
        let dO := sextInt d 64
        let sO := sextInt s 64
        let cells := (src.map (·.cells.toList)).getD []
        let fills := (src.map (·.fills)).getD #[]
        let mut m := m.cut dO (dO + n)
        for (o, cl) in cells do
          if sO ≤ o && o + cl.n ≤ sO + n then m := { m with cells := m.cells.insert (o - sO + dO) cl }
        for (a, b, byte) in fills do
          let lo := max a sO
          let hi := min b (sO + n)
          if lo < hi then m := { m with fills := m.fills.push (lo - sO + dO, hi - sO + dO, byte) }
        pure m
      | _, _, _ => pure { m with cells := {}, fills := #[] }
    modSt fun s => { s with mem := s.mem.insert duid m }

/-! ## simdgroup matrix (`intr._sgmatrix`) -/

def sgmatrix (ins : Instr) (op : String) (tys : Array Ty) (evs : Array (SV × Poi)) (rt : Ty) :
    EM (Option (SV × Poi)) := do
  let L ← ctxL
  let args := evs.map (·.1)
  if op == "init_filled" then
    let n := match L.resolve rt with | .vec n _ => n | _ => 0
    return some (.t (Array.replicate n (args.getD 0 .none)), #[])
  if op == "load" || op == "store" then
    let load := op == "load"
    let (pv, pp) := if load then evs[0]! else evs[1]!
    let rest := if load then args.extract 1 args.size else args.extract 2 args.size
    let restTy := if load then tys.extract 1 tys.size else tys.extract 2 tys.size
    let vt := if load then rt else L.resolve (tys.getD 0 .void)
    let .p uid poff := pv | abort "simdgroup_matrix access through unknown pointer"
    let et := elemTy L vt
    let esz := tySize L et
    let (stv, org) ← match L.resolve (restTy.getD 0 .void) with
      | .int _ =>
        let epr := rest.getD 0 .none
        let orgv := rest.getD 1 .none
        let .i trv := rest.getD 2 .none | abort "simdgroup_matrix with symbolic transpose flag"
        let org := match orgv with | .t es => es | x => #[x]
        if trv != 0 then
          if org.any (fun x => match x with | .i 0 => false | _ => true) then
            abort "transposed simdgroup_matrix access with origin"
          pure (#[epr, .i 1], org)
        else pure (#[.i 1, epr], org)
      | _ =>
        let stv := match rest.getD 1 .none with | .t es => es | x => #[x]
        let org := match rest.getD 2 .none with | .t es => es | x => #[x]
        pure (stv, org)
    let lane ← tm (resize (← get).lane 32 64)
    let b (o : IR.BinOp) (x y : SV) : EM SV := tm (binop o x y 64)
    let qid ← b .udiv lane (.i 4)
    let r ← b .add (← b .and qid (.i 4)) (← b .urem (← b .udiv lane (.i 2)) (.i 4))
    let cc ← b .add (← b .mul (← b .and qid (.i 2)) (.i 2)) (← b .mul (← b .urem lane (.i 2)) (.i 2))
    for k in [0:2] do
      let idx ← b .add (← b .mul (← b .add (← b .add cc (.i k)) (org.getD 0 .none)) (stv.getD 0 .none))
        (← b .mul (← b .add r (org.getD 1 .none)) (stv.getD 1 .none))
      let off ← b .add poff (← b .mul idx (.i esz))
      access (.p uid off) pp (.i esz) (!load) ins.line
    if load then return some (← fresh rt true "sgm", #[])
    return none
  if rt matches .void then return none
  return some (← fresh rt true "sgm", #[])

/-! ## `_narrow_values` (sqrt / rsqrt of a half converted to float) -/

def narrowValues (fn : Function) (L : Layout) : Std.HashSet String := Id.run do
  let instrs := fn.blocks.foldl (fun acc b => acc ++ b.instrs.filter (·.res.isSome)) #[]
  let mut s : Std.HashSet String := {}
  let mut changed := true
  while changed do
    changed := false
    for ins in instrs do
      let some r := ins.res | continue
      if s.contains r then continue
      let n (v : Value) : Bool := match v with | .local nm _ => s.contains nm | _ => false
      let ok : Bool := match ins.op with
        | .cast .fpext v _ => match elemTy L (valTy v) with
          | .float .half | .float .bfloat => true
          | _ => false
        | .fneg a | .extractelement a _ => n a
        | .phi inc => inc.any (n ·.1)
        | .insertelement a b _ | .shufflevector a b _ => n a || n b
        | .call callee _ args _ =>
          match classifyIntrinsic callee with
          | .convert spec =>
            !spec.sat && spec.dk == "f" && spec.sk == "f" &&
              fkindOfTok spec.dt == some .float &&
              (fkindOfTok spec.st == some .half || fkindOfTok spec.st == some .bfloat)
          | .airFlt fam | .llvmFlt fam =>
            ["fabs", "rint", "floor", "ceil", "trunc", "round"].contains fam && args.head?.any n
          | _ => false
        | _ => false
      if ok then s := s.insert r; changed := true
  return s

/-! ## `intr.call_intrinsic` -/

private def outPtrCall (name : String) (line : Nat) (tys : Array Ty) (evs : Array (SV × Poi))
    (rt : Ty) : EM (Option (SV × Poi)) := do
  let L ← ctxL
  let (pv, pp) := evs[1]!
  unless pv matches .p .. do abort s!"{name} through unknown pointer (line {line})"
  let vt := match L.resolve (tys.getD 1 .void) with | .ptr t _ => L.resolve t | t => t
  access pv pp (.i (tySize L vt)) true line
  storeValue pv vt (← fresh vt) #[] none
  return some (← fresh rt, #[])

private def airFloatCall (fi : FnInfo) (name fam : String) (args : Array SV)
    (argVals : List Value) (rt : Ty) (k : FKind) (poi : Poi) : EM (Option (SV × Poi)) := do
  let L ← ctxL
  let st ← getSt
  if args.any (fun a => match a with | .p uid _ => st.mem.contains uid | _ => false) then
    abort s!"unmodelled intrinsic {name} with a pointer to thread memory"
  let nm := stripPrec fam
  let mut exact := Sem.Float.exactAir fam k
  if exact && (nm == "sqrt" || nm == "rsqrt") && k == .float then
    if let some (.local v _) := argVals.head? then
      let key := fi.fn.name
      let ns ← match (← get).narrow.get? key with
        | some s => pure s
        | none =>
          let s := narrowValues fi.fn L
          modify fun e => { e with narrow := e.narrow.insert key s }
          pure s
      if ns.contains v then exact := false
  return some (← airFloat fam false args rt k exact, poi)

def callIntrinsic (ins : Instr) (fi : FnInfo) (name : String) (tys : Array Ty)
    (evs : Array (SV × Poi)) (argVals : List Value) : EM (Option (SV × Poi)) := do
  let L ← ctxL
  let rt := L.resolve ins.ty
  let args := evs.map (·.1)
  let poi ← allPoi evs
  let line := ins.line
  let et := elemTy L rt
  let isLlvm := name.startsWith "llvm."
  let fallback : EM (Option (SV × Poi)) := do
    if rt matches .void then return ← unknownCall name args rt
    match et with
    | .float k =>
      if isLlvm then
        let base := (name.splitOn ".").getD 1 ""
        return some (← airFloat base true args rt k (Sem.Float.exactLlvm base), poi)
      else if name.startsWith "air." then
        return ← airFloatCall fi name ((name.splitOn ".").getD 1 "") args argVals rt k poi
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
        if !isStart then
          modSt fun s => { s with mem := s.mem.insert uid { m with live := false, cells := {}, fills := #[] } }
        else
          let m' : AMem := match args.getD 0 .none, off with
            | .i sz, .i o =>
              let oI := sextInt o 64
              let szI : Int := if sz ≥ 0x8000000000000000 then (m.size : Int) - oI else (sz : Int)
              if 0 ≤ oI && oI + szI ≤ (m.size : Int) then { m.cut oI (oI + szI) with live := true }
              else { m with live := true }
            | _, _ => { m with live := true, cells := {}, fills := #[] }
          modSt fun s => { s with mem := s.mem.insert uid m' }
    return none
  | .memOp kind =>
    memops kind.llvmName line (tys.getD 2 (.int 64)) evs
    return none
  | .expect => return some (args.getD 0 .none, poi)
  | .convert spec => return some (← convertSpec spec args rt, poi)
  | .simdMatrix8x8 op => sgmatrix ins op tys evs rt
  | .boolVecReduce isAny =>
    let lanes := match args.getD 0 .none with | .t es => es | a => #[a]
    let init : SV := .i (if isAny then 0 else 1)
    let r ← tm (lanes.foldlM (fun acc x => binop (if isAny then .or else .and) acc x 1) init)
    return some (r, poi)
  | .frexp | .sincos =>
    if evs.size == 2 then outPtrCall name line tys evs rt else fallback
  | .builtinGetter fam =>
    match fam with
    | "is_uniform" => return some (.i 1, #[])
    | "get_simdgroup_size" | "get_threads_per_simdgroup" => return some (.i SIMD, #[])
    | "get_thread_index_in_simdgroup" =>
      let w := match rt with | .int w => w | _ => 32
      return some (← tm (resize (← get).lane 32 w), #[])
    | "normalize_function_constant_predicate" =>
      let mut x := args.getD 0 .none
      if let .int b := L.resolve (tys.getD 0 .void) then
        if b > 1 then x ← tm (icmp .ne x (.i 0) b)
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
    let r ← lift L rt (args.extract 0 2) fun xs =>
      tm (evalIntBinOp op w (xs.getD 0 .none) (xs.getD 1 .none))
    return some (r, poi)
  | .intTer op =>
    let .int w := et | return ← fallback
    if let some f := evalIntTerOp? op w then
      let r ← lift L rt (args.extract 0 3) fun xs =>
        tm (f (xs.getD 0 .none) (xs.getD 1 .none) (xs.getD 2 .none))
      return some (r, poi)
    match op with
    | .madSatS | .madSatU =>
      if args.all (·.isInt) then
        match ← concCall name rt tys args with
        | some v => return some (v, poi)
        | none => abort "mad_sat on concrete operands"
      return some (← fresh rt (ddOf args) "aint", poi)
    | _ => fallback
  | .intWithOvf bop signed =>
    match L.resolve rt with
    | .struct fs _ =>
      if fs.length == 2 then
        match L.resolve fs[0]! with
        | .int sw =>
          let (res, ovf) ← tm (withOverflowScalar bop signed (args.getD 0 .none) (args.getD 1 .none) sw)
          return some (.t #[res, ovf], poi)
        | .vec n (.int sw) =>
          let a0 := match args.getD 0 .none with | .t es => es | a => Array.replicate n a
          let b0 := match args.getD 1 .none with | .t es => es | b => Array.replicate n b
          let mut rs := #[]
          let mut os := #[]
          for k in [0:n] do
            let (rv, ov) ← tm (withOverflowScalar bop signed (a0.getD k .none) (b0.getD k .none) sw)
            rs := rs.push rv; os := os.push ov
          return some (.t #[.t rs, .t os], poi)
        | _ => pure ()
    | _ => pure ()
    unknownCall name args rt
  | .llvmFlt base =>
    let .float k := et | return ← unknownCall name args rt
    if base == "fmuladd" || base == "fma" then
      let ftz := (← read).inp.ftz
      let r ← lift L rt (args.extract 0 3) fun xs => do
        match xs.getD 0 .none, xs.getD 1 .none, xs.getD 2 .none with
        | .f _ a, .f _ b, .f _ c =>
          let r := Sem.Float.fma k ftz a b c
          return if r.approx then .fs true else .f k r.bits
        | _, _, _ => return .fs true
      return some (r, poi)
    return some (← airFloat base true args rt k (Sem.Float.exactLlvm base), poi)
  | .airFlt fam =>
    let .float k := et | return ← fallback
    airFloatCall fi name fam args argVals rt k poi
  | .dot | .vecReduce _ | .llvmPowi | .other _ =>
    if !name.startsWith "air." then return ← fallback
    let parts := name.splitOn "."
    let fam := parts.getD 1 ""
    let p2 := parts.getD 2 ""
    if (fam == "wg" || fam == "simdgroup") && parts.length > 2 && p2 == "barrier" then return none
    if fam == "mem_barrier" || (fam == "atomic" && parts.length > 2 && p2 == "fence") then return none
    if fam.startsWith "simd_" || fam.startsWith "quad_" then
      stat "collectives"
      return some (← fresh rt true "coll", #[])
    if fam == "atomic" then
      let (pv, pp) := evs[0]!
      let .p uid _ := pv | abort s!"atomic through unknown pointer (line {line})"
      let vt := match L.resolve (tys.getD 0 .void) with | .ptr t _ => L.resolve t | t => t
      let op := parts.getD 3 ""
      access pv pp (.i (tySize L vt)) (op != "load") line
      if (← getSt).mem.contains uid && op != "load" then storeValue pv vt (← fresh vt) #[] none
      if rt matches .void then return none
      return some (← fresh rt true "atomic", #[])
    if (fam == "load" || fam == "store") &&
        (parts.contains "system_coherent" || parts.contains "device_coherent") then
      if fam == "load" then
        let (pv, pp) := evs[0]!
        unless pv matches .p .. do abort "coherent load through unknown pointer"
        access pv pp (.i (tySize L rt)) false line
        return some (← fresh rt true, #[])
      let (pv, pp) := evs[1]!
      unless pv matches .p .. do abort "coherent store through unknown pointer"
      access pv pp (.i (tySize L (tys.getD 0 .void))) true line
      return none
    if let .int w := et then
      let signed := (parts.drop 2).dropLast.contains "s"
      if fam == "extract_bits" then
        let ow := match elemTy L (tys.getD 1 (.int 32)) with | .int k => k | _ => 32
        let bw := match elemTy L (tys.getD 2 (.int 32)) with | .int k => k | _ => 32
        let r ← lift L rt (args.extract 0 3) fun xs => do
          match ← tm (bitExtract signed (xs.getD 0 .none) (xs.getD 1 .none) (xs.getD 2 .none) w ow bw) with
          | some v => return v
          | none => fresh (.int w) (ddOf xs) "extbits"
        return some (r, poi)
      if fam == "insert_bits" then
        let ow := match elemTy L (tys.getD 2 (.int 32)) with | .int k => k | _ => 32
        let bw := match elemTy L (tys.getD 3 (.int 32)) with | .int k => k | _ => 32
        let r ← lift L rt (args.extract 0 4) fun xs => do
          match ← tm (bitInsert (xs.getD 0 .none) (xs.getD 1 .none) (xs.getD 2 .none) (xs.getD 3 .none) w ow bw) with
          | some v => return v
          | none => fresh (.int w) (ddOf xs) "insbits"
        return some (r, poi)
    fallback

end AIRLean.Symb.Search
