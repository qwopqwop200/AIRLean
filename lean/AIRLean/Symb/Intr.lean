import AIRLean.Symb.Engine

/-!
# `air.*` / `llvm.*` intrinsics of the stage C executor (the port of `tests/symb_ref/intr.py`, formerly airlean/symb/)

Integer, conversion and min/max/clamp intrinsics are modelled on terms as `intr.py` does; an
intrinsic whose operands are all concrete and that Python computes concretely is computed with
the interpreter's own functions (`Sem.Float`, the case's `Ops.call`), whose values are Python's
interpreter's. Float functions are computed when the interpreter's value is the GPU's
(`Sem.Float.exactAir`, `Sem.Float.exactLlvm`) and the operands are exact (`exactOperands`), else they
give an unknown float. Collectives and simdgroup matrix multiplies give fresh data-dependent
values; atomics, coherent loads and stores and simdgroup matrix loads and stores check the
addresses they touch.
-/

namespace AIRLean.Symb.Search
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

def elemTy (L : Layout) (t : Ty) : Ty :=
  match L.resolve t with
  | .vec _ e => L.resolve e
  | t => t

/-- Apply a scalar function lane-wise when the result type is a vector (`intr._lift`). -/
def lift (L : Layout) (rt : Ty) (args : Array SV) (f : Array SV → EM SV) : EM SV := do
  match L.resolve rt with
  | .vec n _ =>
    let cols := args.map fun a => match a with
      | .t es => es
      | a => Array.replicate n a
    let mut out := #[]
    for k in [0:n] do out := out.push (← f (cols.map (·.getD k .none)))
    return .t out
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
    { tg := d0
      lid := d0
      tsz := d1
      dispatchTsz := d1
      tgs := d1
      grid := d1
      tidx := 0 }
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

def ctype (tok : String) : String :=
  if tok.startsWith "v" then ((tok.drop 1).dropWhile Char.isDigit).toString else tok

def fkindOf : String → Option FKind
  | "f32" => some .float | "f16" => some .half | "bf16" => some .bfloat | "f64" => some .double
  | _ => none

def convert (parts : List String) (args : Array SV) (rt : Ty) : EM SV := do
  let c ← read
  let ftz := c.inp.ftz
  let mut p := parts.drop 2
  let mut sat := false
  if p.head? == some "sat" then sat := true; p := p.drop 1
  let [dk, dt0, sk, st0] := p | fresh rt true
  let dt := ctype dt0
  let stt := ctype st0
  let bits (t : String) : Nat := (t.drop 1).toString.toNat!
  let g (xs : Array SV) : EM SV := do
    let x := xs.getD 0 .none
    if dk == "f" then
      let some k := fkindOf dt | return .fs true
      if sk == "f" then
        match x with
        | .f _ b =>
          let sk' := (fkindOf stt).getD .float
          let r := Sem.Float.convertF sk' k ftz (Sem.Float.fz32 sk' ftz b)
          return if r.approx then .fs true else .f k r.bits
        | x => return x
      match x with
      | .s sx => return .fs sx.dd
      | .i v =>
        let w := bits stt
        let r := Sem.Float.itof (sk == "s") w k (UInt64.ofNat v)
        if r.approx then return .fs true
        return .f k (Sem.Float.fz32 k ftz r.bits)
      | _ => return .fs true
    if sk == "f" then
      let w := bits dt
      match x with
      | .f _ b =>
        let sk' := (fkindOf stt).getD .float
        return .i (Sem.Float.fsat (dk == "s") w sk' ftz b).toNat
      | .s sx => return ← freshInt w "cvt" sx.dd
      | .fs d => return ← freshInt w "cvt" d
      | _ => return ← freshInt w "cvt" true
    let w1 := bits stt
    let w2 := bits dt
    if !sat then return ← tm (resize x w1 w2 (sk == "s"))
    let (lo, hi) : Int × Int := if dk == "s" then (-(2 ^ (w2 - 1) : Int), 2 ^ (w2 - 1) - 1)
      else (0, 2 ^ w2 - 1)
    match x with
    | .i n =>
      let v : Int := if sk == "s" then sextInt n w1 else n
      return .i (toU (if v < lo then lo else if v > hi then hi else v) w2)
    | _ =>
      let ww := max w1 w2 + 2
      let xe ← tm (resize x w1 ww (sk == "s"))
      let lov := SV.i (toU lo ww)
      let hiv := SV.i (toU hi ww)
      tm do
        let inner ← ite (← icmp .sgt xe hiv ww) hiv xe ww
        let cv ← ite (← icmp .slt xe lov ww) lov inner ww
        truncV cv ww w2
  lift c.inp.L rt (args.extract 0 1) g

/-! ## Bit-manipulation symbolic builders -/

private def bitPopcount (x : SV) (w : Nat) : TM SV := do
  if w == 0 then return .i 0
  let dd := ddOf #[x]
  match x with
  | .i v =>
    let mut c := 0
    for i in [0:w] do
      if (v >>> i) % 2 == 1 then c := c + 1
    return .i c
  | _ =>
    let ex := z x w
    let mut acc : Tm := Tm.c 0 w
    for i in [0:w] do
      let b ← extractT i i ex
      let bz ← if w > 1 then zextT (w - 1) b else pure b
      acc ← bin .add acc bz
    return mkS acc w 0 w dd

private def bitClz (x : SV) (w : Nat) : TM SV := do
  if w == 0 then return .i 0
  let dd := ddOf #[x]
  match x with
  | .i v =>
    let mut c := w
    for i in [0:w] do
      if (v >>> (w - 1 - i)) % 2 == 1 then
        c := i
        break
    return .i c
  | _ =>
    let ex := z x w
    let mut acc : Tm := Tm.c w w
    for i in [0:w] do
      let b ← extractT i i ex
      acc ← iteT b (Tm.c (w - 1 - i) w) acc
    return mkS acc w 0 w dd

private def bitCtz (x : SV) (w : Nat) : TM SV := do
  if w == 0 then return .i 0
  let dd := ddOf #[x]
  match x with
  | .i v =>
    let mut c := w
    for i in [0:w] do
      if (v >>> i) % 2 == 1 then
        c := i
        break
    return .i c
  | _ =>
    let ex := z x w
    let mut acc : Tm := Tm.c w w
    for k in [0:w] do
      let i := w - 1 - k
      let b ← extractT i i ex
      acc ← iteT b (Tm.c i w) acc
    return mkS acc w 0 w dd

private def bitReverse (x : SV) (w : Nat) : TM SV := do
  if w ≤ 1 then return x
  let dd := ddOf #[x]
  match x with
  | .i v =>
    let mut out := 0
    for i in [0:w] do
      if (v >>> i) % 2 == 1 then out := out ||| (1 <<< (w - 1 - i))
    return .i out
  | _ =>
    let ex := z x w
    let mut acc ← extractT 0 0 ex
    for i in [1:w] do
      let b ← extractT i i ex
      acc ← concatT acc b
    return mkS acc w 0 (mask w) dd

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
      let hi := if signed then mask w else mask b
      return some (mkS full w 0 hi dd)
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
    let r2 ← ite zeroC (.i 0) r1 w
    return some r2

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

private def zeroPoison (line : Nat) (msg : String) (arg0 arg1 : SV) (w : Nat) (poi : Poi) : EM Poi := do
  let mut poi := poi
  if arg1 matches .i 1 then
    let xs := match arg0 with | .t es => es | a => #[a]
    let mut always := false
    let mut cs : Array Tm := #[]
    for x in xs do
      match x with
      | .s sx =>
        let c ← tm (eqT sx.e (Tm.c 0 w))
        match c.cv? with
        | some 1 => always := true
        | some _ => pure ()
        | none => cs := cs.push c
      | .i v => if v == 0 then always := true
      | _ => pure ()
    if always then poi ← pmerge poi #[(line, .t, msg)]
    else if !cs.isEmpty then poi ← pmerge poi #[(line, .c (← tm (orT cs.toList)), msg)]
  return poi

private def withOverflowScalar (base : String) (a b : SV) (w : Nat) : TM (SV × SV) := do
  let bop : IR.BinOp :=
    if base.endsWith "add" then .add
    else if base.endsWith "sub" then .sub
    else .mul
  let res ← binop bop a b w
  if !a.isS && !b.isS then
    let signed := base.startsWith "s"
    let ov := concPoison bop signed (!signed) false a.iv b.iv w
    return (res, .i (if ov then 1 else 0))
  let ea := z a w
  let eb := z b w
  let ovTm ← match base with
    | "uadd" => uaddOvf ea eb
    | "usub" => ultT ea eb
    | "sadd" => saddOvf ea eb
    | "ssub" => ssubOvf ea eb
    | "umul" => umulOvf ea eb
    | "smul" => smulOvf ea eb
    | _ => pure Tm.ff
  return (res, mkS ovTm 1 0 1 (ddOf #[a, b]))

/-! ## Integer `air.*` (`intr._air_int`) -/

def airInt (name fam : String) (parts : List String) (args : Array SV) (tys : Array Ty) (rt : Ty)
    (w : Nat) : EM (Option SV) := do
  let L ← ctxL
  let signed := (parts.drop 2).dropLast.contains "s"
  let lt (a b : SV) : TM SV := icmp (if signed then .slt else .ult) a b w
  let mx (a b : SV) : TM SV := do ite (← lt a b) b a w
  let mn (a b : SV) : TM SV := do ite (← lt b a) b a w
  let a3 (xs : Array SV) (i : Nat) : SV := xs.getD i .none
  match fam with
  | "max" => some <$> lift L rt (args.extract 0 2) fun xs => tm (mx (a3 xs 0) (a3 xs 1))
  | "min" => some <$> lift L rt (args.extract 0 2) fun xs => tm (mn (a3 xs 0) (a3 xs 1))
  | "max3" => some <$> lift L rt (args.extract 0 3) fun xs => tm do mx (← mx (a3 xs 0) (a3 xs 1)) (a3 xs 2)
  | "min3" => some <$> lift L rt (args.extract 0 3) fun xs => tm do mn (← mn (a3 xs 0) (a3 xs 1)) (a3 xs 2)
  | "median3" => some <$> lift L rt (args.extract 0 3) fun xs => tm do
      let (a, b, c) := (a3 xs 0, a3 xs 1, a3 xs 2)
      mx (← mn a b) (← mn (← mx a b) c)
  | "clamp" => some <$> lift L rt (args.extract 0 3) fun xs => tm do
      mn (← mx (a3 xs 0) (a3 xs 1)) (a3 xs 2)
  | "abs" => some <$> lift L rt (args.extract 0 1) fun xs => tm do
      let x := a3 xs 0
      if signed then ite (← icmp .slt x (.i 0) w) (← binop .sub (.i 0) x w) x w else pure x
  | "abs_diff" => some <$> lift L rt (args.extract 0 2) fun xs => tm do
      let (a, b) := (a3 xs 0, a3 xs 1)
      ite (← lt a b) (← binop .sub b a w) (← binop .sub a b w) w
  | "mul_hi" => some <$> lift L rt (args.extract 0 2) fun xs => do
      let (a, b) := (a3 xs 0, a3 xs 1)
      match a, b with
      | .i x, .i y =>
        let x' : Int := if signed then sextInt x w else x
        let y' : Int := if signed then sextInt y w else y
        return .i (toU ((x' * y') >>> w) w)
      | _, _ =>
        let e ← tm do
          let ext := if signed then sextT w else zextT w
          extractT (2 * w - 1) w (← bin .mul (← ext (z a w)) (← ext (z b w)))
        return .s ⟨e, w, 0, mask w, ddOf #[a, b]⟩
  | "add_sat" | "sub_sat" => some <$> lift L rt (args.extract 0 2) fun xs => tm do
      let (a, b) := (a3 xs 0, a3 xs 1)
      let ww := w + 2
      let ae ← resize a w ww signed
      let be ← resize b w ww signed
      let raw ← binop (if fam == "add_sat" then .add else .sub) ae be ww
      let (lo, hi) : Int × Int := if signed then (-(2 ^ (w - 1) : Int), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
      let lov := SV.i (toU lo ww)
      let hiv := SV.i (toU hi ww)
      let clampedHi ← ite (← icmp .sgt raw hiv ww) hiv raw ww
      let clamped ← ite (← icmp .slt clampedHi lov ww) lov clampedHi ww
      truncV clamped ww w
  | "hadd" | "rhadd" => some <$> lift L rt (args.extract 0 2) fun xs => tm do
      let (a, b) := (a3 xs 0, a3 xs 1)
      let ww := w + 1
      let ae ← resize a w ww signed
      let be ← resize b w ww signed
      let s0 ← binop .add ae be ww
      let s1 ← if fam == "rhadd" then binop .add s0 (.i 1) ww else pure s0
      let sh ← binop (if signed then .ashr else .lshr) s1 (.i 1) ww
      truncV sh ww w
  | "rotate" => some <$> lift L rt (args.extract 0 2) fun xs => tm do
      let (a, b) := (a3 xs 0, a3 xs 1)
      let s ← binop .urem b (.i w) w
      let inv ← binop .sub (.i w) s w
      let hi ← binop .shl a s w
      let lo ← binop .lshr a inv w
      binop .or hi lo w
  | "mul24" | "mad24" => some <$> lift L rt (args.extract 0 (if fam == "mad24" then 3 else 2)) fun xs => tm do
      let (a, b) := (a3 xs 0, a3 xs 1)
      let a24 ← if w > 24 then do let t ← truncV a w 24; resize t 24 w signed else pure a
      let b24 ← if w > 24 then do let t ← truncV b w 24; resize t 24 w signed else pure b
      let p ← binop .mul a24 b24 w
      if fam == "mad24" then binop .add p (a3 xs 2) w else pure p
  | "popcount" => some <$> lift L rt (args.extract 0 1) fun xs => tm (bitPopcount (a3 xs 0) w)
  | "clz" => some <$> lift L rt (args.extract 0 1) fun xs => tm (bitClz (a3 xs 0) w)
  | "ctz" => some <$> lift L rt (args.extract 0 1) fun xs => tm (bitCtz (a3 xs 0) w)
  | "reverse_bits" => some <$> lift L rt (args.extract 0 1) fun xs => tm (bitReverse (a3 xs 0) w)
  | "extract_bits" =>
    let ow := match elemTy L (tys.getD 1 (.int 32)) with | .int k => k | _ => 32
    let bw := match elemTy L (tys.getD 2 (.int 32)) with | .int k => k | _ => 32
    let r ← lift L rt (args.extract 0 3) fun xs => do
      match ← tm (bitExtract signed (a3 xs 0) (a3 xs 1) (a3 xs 2) w ow bw) with
      | some v => return v
      | none => fresh (.int w) (ddOf xs) "extbits"
    return some r
  | "insert_bits" =>
    let ow := match elemTy L (tys.getD 2 (.int 32)) with | .int k => k | _ => 32
    let bw := match elemTy L (tys.getD 3 (.int 32)) with | .int k => k | _ => 32
    let r ← lift L rt (args.extract 0 4) fun xs => do
      match ← tm (bitInsert (a3 xs 0) (a3 xs 1) (a3 xs 2) (a3 xs 3) w ow bw) with
      | some v => return v
      | none => fresh (.int w) (ddOf xs) "insbits"
    return some r
  | "mad_sat" =>
    if args.all (·.isInt) then
      match ← concCall name rt tys args with
      | some v => return some v
      | none => abort s!"{fam} on concrete operands"
    return some (← fresh rt (ddOf args) "aint")
  | _ => return none

/-! ## Memory intrinsics (`intr._memops`) -/

def memops (base : String) (line : Nat) (lenTy : Ty) (evs : Array (SV × Poi)) : EM Unit := do
  let L ← ctxL
  let lw := match L.resolve lenTy with | .int w => w | _ => 64
  if base == "memset" then
    let (dv, dp) := evs[0]!
    let (vv, _) := evs[1]!
    let (nv, np) := evs[2]!
    let .p duid doff := dv | abort "memset through unknown pointer"
    let nl ← tm (resize nv lw 64)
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
  let (dv, dp) := evs[0]!
  let (sv, sp) := evs[1]!
  let (nv, np) := evs[2]!
  let (.p duid doff, .p suid soff) := (dv, sv) | abort s!"{base} through unknown pointer"
  let nl ← tm (resize nv lw 64)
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

/-! ## `llvm.*` -/

def llvmCall (ins : Instr) (name : String) (parts : List String) (tys : Array Ty)
    (evs : Array (SV × Poi)) (rt : Ty) (poi : Poi) : EM (Option (SV × Poi)) := do
  let L ← ctxL
  let args := evs.map (·.1)
  let base := parts.getD 1 ""
  let line := ins.line
  if base == "lifetime" then
    let dir := parts.getD 2 ""
    if let .p uid off := args.getD 1 .none then
      if let some m := (← getSt).mem.get? uid then
        if dir == "end" then
          modSt fun s => { s with mem := s.mem.insert uid { m with live := false, cells := {}, fills := #[] } }
        else if dir == "start" then
          let m' : AMem := match args.getD 0 .none, off with
            | .i sz, .i o =>
              let oI := sextInt o 64
              let szI : Int := if sz ≥ 0x8000000000000000 then (m.size : Int) - oI else (sz : Int)
              if 0 ≤ oI && oI + szI ≤ (m.size : Int) then
                { m.cut oI (oI + szI) with live := true }
              else
                { m with live := true }
            | _, _ => { m with live := true, cells := {}, fills := #[] }
          modSt fun s => { s with mem := s.mem.insert uid m' }
    return none
  if base == "memset" || base == "memcpy" || base == "memmove" then
    memops base line (tys.getD 2 (.int 64)) evs
    return none
  if base == "assume" then
    if let .s cx := args.getD 0 .none then
      let (r, m) ← satModel cx.e
      if r == .sat then assume cx.e m
    return none
  if base == "expect" then return some (args.getD 0 .none, poi)
  let et := elemTy L rt
  let w := match et with | .int w => w | _ => 0
  match base with
  | "smax" | "smin" | "umax" | "umin" =>
    let f : SV → SV → Nat → TM SV := match base with
      | "smax" => smax | "smin" => smin | "umax" => umax | _ => umin
    return some (← lift L rt (args.extract 0 2) fun xs => tm (f (xs.getD 0 .none) (xs.getD 1 .none) w), poi)
  | "abs" =>
    let r ← lift L rt (args.extract 0 1) fun xs => tm do
      let x := xs.getD 0 .none
      ite (← icmp .slt x (.i 0) w) (← binop .sub (.i 0) x w) x w
    let mut poi := poi
    if args.size > 1 && (args[1]! matches .i 1) then
      let xs := match args[0]! with | .t es => es | a => #[a]
      let mut always := false
      let mut cs : Array Tm := #[]
      for x in xs do
        match x with
        | .s sx =>
          let c ← tm (eqT sx.e (Tm.c (2 ^ (w - 1)) w))
          match c.cv? with
          | some 1 => always := true
          | some _ => pure ()
          | none => cs := cs.push c
        | .i v => if v == 2 ^ (w - 1) then always := true
        | _ => pure ()
      if always then poi ← pmerge poi #[(line, .t, "llvm.abs of INT_MIN")]
      else if !cs.isEmpty then
        poi ← pmerge poi #[(line, .c (← tm (orT cs.toList)), "llvm.abs of INT_MIN")]
    return some (r, poi)
  | "fshl" | "fshr" =>
    let left := base == "fshl"
    let r ← lift L rt (args.extract 0 3) fun xs => tm do
      let (x, y, z) := (xs.getD 0 .none, xs.getD 1 .none, xs.getD 2 .none)
      let s ← binop .urem z (.i w) w
      let inv ← binop .sub (.i w) s w
      let (sl, sr) := if left then (s, inv) else (inv, s)
      let hi ← binop .shl x sl w
      let lo ← binop .lshr y sr w
      binop .or hi lo w
    return some (r, poi)
  | "uadd" | "usub" | "sadd" | "ssub" | "umul" | "smul" =>
    if parts.getD 2 "" == "sat" && base != "umul" && base != "smul" then
      let signed := base.startsWith "s"
      let isAdd := base.endsWith "add"
      let r ← lift L rt (args.extract 0 2) fun xs => tm do
        let (a, b) := (xs.getD 0 .none, xs.getD 1 .none)
        let ww := w + 2
        let ae ← resize a w ww signed
        let be ← resize b w ww signed
        let raw ← binop (if isAdd then .add else .sub) ae be ww
        let (lo, hi) : Int × Int := if signed then (-(2 ^ (w - 1) : Int), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
        let lov := SV.i (toU lo ww)
        let hiv := SV.i (toU hi ww)
        let clampedHi ← ite (← icmp .sgt raw hiv ww) hiv raw ww
        let clamped ← ite (← icmp .slt clampedHi lov ww) lov clampedHi ww
        truncV clamped ww w
      return some (r, poi)
    if parts.getD 2 "" == "with" && parts.getD 3 "" == "overflow" then
      match L.resolve rt with
      | .struct fs _ =>
        if fs.length == 2 then
          match L.resolve fs[0]! with
          | .int sw =>
            let (res, ovf) ← tm (withOverflowScalar base (args.getD 0 .none) (args.getD 1 .none) sw)
            return some (.t #[res, ovf], poi)
          | .vec n (.int sw) =>
            let a0 := match args.getD 0 .none with | .t es => es | a => Array.replicate n a
            let b0 := match args.getD 1 .none with | .t es => es | b => Array.replicate n b
            let mut rs := #[]
            let mut os := #[]
            for k in [0:n] do
              let (rv, ov) ← tm (withOverflowScalar base (a0.getD k .none) (b0.getD k .none) sw)
              rs := rs.push rv
              os := os.push ov
            return some (.t #[.t rs, .t os], poi)
          | _ => pure ()
      | _ => pure ()
    unknownCall name args rt
  | "ctpop" =>
    return some (← lift L rt (args.extract 0 1) fun xs => tm (bitPopcount (xs.getD 0 .none) w), poi)
  | "ctlz" =>
    let poi ← if args.size > 1 then zeroPoison line "llvm.ctlz of 0" args[0]! args[1]! w poi else pure poi
    return some (← lift L rt (args.extract 0 1) fun xs => tm (bitClz (xs.getD 0 .none) w), poi)
  | "cttz" =>
    let poi ← if args.size > 1 then zeroPoison line "llvm.cttz of 0" args[0]! args[1]! w poi else pure poi
    return some (← lift L rt (args.extract 0 1) fun xs => tm (bitCtz (xs.getD 0 .none) w), poi)
  | "bitreverse" =>
    return some (← lift L rt (args.extract 0 1) fun xs => tm (bitReverse (xs.getD 0 .none) w), poi)
  | "bswap" =>
    return some (← lift L rt (args.extract 0 1) fun xs => tm (bitBswap (xs.getD 0 .none) w), poi)
  | "fmuladd" | "fma" =>
    let .float k := et | return ← unknownCall name args rt
    let ftz := (← read).inp.ftz
    let r ← lift L rt (args.extract 0 3) fun xs => do
      match xs.getD 0 .none, xs.getD 1 .none, xs.getD 2 .none with
      | .f _ a, .f _ b, .f _ c =>
        let r := Sem.Float.fma k ftz a b c
        return if r.approx then .fs true else .f k r.bits
      | _, _, _ => return .fs true
    return some (r, poi)
  | _ =>
    if let .float k := et then
      return some (← airFloat base true args rt k (Sem.Float.exactLlvm base), poi)
    unknownCall name args rt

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
        let tr := rest.getD 2 .none
        let .i trv := tr | abort "simdgroup_matrix with symbolic transpose flag"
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
  if op == "multiply_accumulate" then return some (← fresh rt true "sgm", #[])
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
      let ok := match ins.op with
        | .cast .fpext v _ => match elemTy L (valTy v) with
          | .float .half | .float .bfloat => true
          | _ => false
        | .fneg a => n a
        | .extractelement a _ => n a
        | .phi inc => inc.any (n ·.1)
        | .insertelement a b _ => n a || n b
        | .shufflevector a b _ => n a || n b
        | .call callee _ args _ =>
          let p := callee.splitOn "."
          if p.take 3 == ["air", "convert", "f"] && p.length == 6 && p[4]! == "f" then
            p[3]!.endsWith "f32" && (p[5]!.endsWith "f16" || p[5]!.endsWith "bf16")
          else
            (p.head? == some "air" || p.head? == some "llvm") && p.length > 1 &&
              ["fabs", "rint", "floor", "ceil", "trunc", "round"].contains p[1]! &&
              (args.head?.any n)
        | _ => false
      if ok then s := s.insert r; changed := true
  return s

/-! ## `intr.call_intrinsic` -/

def callIntrinsic (ins : Instr) (fi : FnInfo) (name : String) (tys : Array Ty)
    (evs : Array (SV × Poi)) (argVals : List Value) : EM (Option (SV × Poi)) := do
  let L ← ctxL
  let rt := L.resolve ins.ty
  let args := evs.map (·.1)
  let poi ← allPoi evs
  let parts := name.splitOn "."
  let line := ins.line
  if name.startsWith "llvm." then return ← llvmCall ins name parts tys evs rt poi
  if name.startsWith "___metal_frexp_" && evs.size == 2 then
    let (pv, pp) := evs[1]!
    unless pv matches .p .. do abort s!"{name} through unknown pointer (line {line})"
    let vt := match L.resolve (tys.getD 1 .void) with | .ptr t _ => L.resolve t | t => t
    access pv pp (.i (tySize L vt)) true line
    storeValue pv vt (← fresh vt) #[] none
    return some (← fresh rt, #[])
  if !name.startsWith "air." then return ← unknownCall name args rt
  let fam := parts.getD 1 ""
  let p2 := parts.getD 2 ""
  if (fam == "wg" || fam == "simdgroup") && parts.length > 2 && p2 == "barrier" then return none
  if fam == "mem_barrier" || (fam == "atomic" && parts.length > 2 && p2 == "fence") then return none
  if fam.startsWith "simdgroup_matrix_8x8_" then
    return ← sgmatrix ins (fam.drop "simdgroup_matrix_8x8_".length).toString tys evs rt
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
  if fam == "convert" then return some (← convert parts args rt, poi)
  if fam == "is_uniform" then return some (.i 1, #[])
  if fam == "get_simdgroup_size" || fam == "get_threads_per_simdgroup" then return some (.i SIMD, #[])
  if fam == "get_thread_index_in_simdgroup" then
    let w := match rt with | .int w => w | _ => 32
    return some (← tm (resize (← get).lane 32 w), #[])
  if fam == "any" || fam == "all" then
    let isAny := fam == "any"
    let lanes := match args.getD 0 .none with | .t es => es | a => #[a]
    let init : SV := .i (if isAny then 0 else 1)
    let r ← tm (lanes.foldlM (fun acc x => binop (if isAny then .or else .and) acc x 1) init)
    return some (r, poi)
  if fam == "normalize_function_constant_predicate" then
    let mut x := args.getD 0 .none
    if let .int b := L.resolve (tys.getD 0 .void) then
      if b > 1 then x ← tm (icmp .ne x (.i 0) b)
    return some (x, #[])
  let nm := if fam.startsWith "fast_" || fam.startsWith "precise_" then
    ((fam.splitOn "_").drop 1 |> "_".intercalate) else fam
  if (nm == "sincos" || nm == "frexp") && evs.size == 2 then
    let (pv, pp) := evs[1]!
    unless pv matches .p .. do abort s!"{name} through unknown pointer (line {line})"
    let vt := match L.resolve (tys.getD 1 .void) with | .ptr t _ => L.resolve t | t => t
    access pv pp (.i (tySize L vt)) true line
    storeValue pv vt (← fresh vt) #[] none
    return some (← fresh rt, #[])
  if rt matches .void then return ← unknownCall name args rt
  match elemTy L rt with
  | .int w =>
    if let some r ← airInt name fam parts args tys rt w then
      let poi ← if (fam == "clz" || fam == "ctz") && args.size > 1 then
          zeroPoison line s!"air.{fam} of 0" args[0]! args[1]! w poi
        else pure poi
      return some (r, poi)
    if args.any isPtrLike then abort s!"unmodelled intrinsic {name} with pointer argument"
    stat s!"unmodelled:{name}"
    return some (← fresh rt true "intr", #[])
  | .float k =>
    let st ← getSt
    if args.any (fun a => match a with | .p uid _ => st.mem.contains uid | _ => false) then
      abort s!"unmodelled intrinsic {name} with a pointer to thread memory"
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
  | _ => unknownCall name args rt

end AIRLean.Symb.Search
