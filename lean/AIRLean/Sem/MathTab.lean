import AIRLean.Sem.Eval
import AIRLean.Sem.Float
import AIRLean.Sem.ApproxRules

/-! Math functions from the GPU's measured tables (`--math FILE`). -/

namespace AIRLean.Sem.MathTab
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

def halfFns : Array String :=
  #["exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan",
    "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "sinpi", "cospi", "tanpi"]
def f32FnsNoExp2 : List String := ["fast_rsqrt", "fast_sqrt"]
def f32Fns : List String := f32FnsNoExp2 ++ ["exp2", "fast_exp2", "fast_exp", "fast_exp10"]

def n16 : Nat := 65536
def n23 : Nat := 8388608
def magic : ByteArray := "AIRLMT01".toUTF8
def magicNoExp2 : ByteArray := "AIRLMT02".toUTF8
def magicNoFtz : ByteArray := "AIRLMT03".toUTF8
def halfAt : Nat := 8
def rsqAt : Nat := halfAt + 2 * n16 * 21
def exp2At : Nat := rsqAt + 2 * n23 / 4
def size : Nat := exp2At + n23 / 4
def log2e : UInt64 := 0x3FB8AA3B
def log2ten : UInt64 := 0x40549A78

structure Tab where
  raw : ByteArray
  exp2T : ByteArray
  hasExp2 : Bool := true
  tableFtz : Bool := true

@[inline] def two (b : ByteArray) (base i : Nat) : UInt64 :=
  ((b.get! (base + i / 4)).toUInt64 >>> (2 * (i % 4)).toUInt64) &&& 3

def Tab.ofBytes (b : ByteArray) : Except String Tab := Id.run do
  let hdr := b.extract 0 8
  let some (_, hasExp2, tableFtz) :=
    [(magic, true, true), (magicNoExp2, false, true), (magicNoFtz, true, false)].find? (·.1 == hdr)
    | return .error "not a math table file"
  if b.size != size then return .error "not a math table file"
  let mut e := ByteArray.emptyWithCapacity (4 * n23)
  let mut t : UInt64 := 0x3F800000
  for i in [0:n23] do
    t := t + two b exp2At i
    e := e.push t.toUInt8 |>.push (t >>> 8).toUInt8 |>.push (t >>> 16).toUInt8 |>.push (t >>> 24).toUInt8
  return .ok { raw := b, exp2T := e, hasExp2, tableFtz }

@[inline] def u32 (b : ByteArray) (i : Nat) : UInt64 :=
  (b.get! i).toUInt64 ||| (b.get! (i + 1)).toUInt64 <<< 8 ||| (b.get! (i + 2)).toUInt64 <<< 16 |||
    (b.get! (i + 3)).toUInt64 <<< 24

def half (t : Tab) (j : Nat) (x : UInt64) : UInt64 :=
  let i := halfAt + 2 * (j * n16 + (x &&& 0xFFFF).toNat)
  (t.raw.get! i).toUInt64 ||| (t.raw.get! (i + 1)).toUInt64 <<< 8

def subnormShift (m : UInt64) : Nat := Id.run do
  let mut x := m; let mut lz := 0
  for _ in [0:23] do
    if x &&& 0x800000 != 0 then break
    x := x <<< 1; lz := lz + 1
  return lz

def rsqrt (t : Tab) (ftz : Bool) (b : UInt64) : UInt64 :=
  let e := (b >>> 23) &&& 0xFF
  let m := b &&& 0x7FFFFF
  if e == 255 && m != 0 then Float.qnan .float
  else if e == 0 && (ftz || m == 0) then (b &&& 0x80000000) ||| 0x7F800000
  else if b >>> 31 == 1 then Float.qnan .float
  else if e == 255 then 0
  else
    let (normM, eEff) : UInt64 × Int :=
      if e == 0 then let lz := subnormShift m; ((m <<< lz.toUInt64) &&& 0x7FFFFF, 1 - (lz : Int))
      else (m, e.toNat)
    let p : UInt64 := if (eEff - 127) % 2 == 0 then 0 else 1
    let r := (Float.rsqrt .float false (normM ||| ((127 + p) <<< 23))).bits
    let v := r + two t.raw rsqAt (p.toNat * n23 + normM.toNat) - 1
    let ve : Int := ((v >>> 23) &&& 0xFF).toNat - (eEff - 127 - (p.toNat : Int)) / 2
    (v &&& (0x7FFFFF : UInt64)) ||| (ve.toNat.toUInt64 <<< (23 : UInt64))

def sqrt (t : Tab) (ftz : Bool) (b : UInt64) : UInt64 :=
  let e := (b >>> 23) &&& 0xFF; let m := b &&& 0x7FFFFF
  if (e == 255 && m != 0) || (b >>> 31 == 1 && (e != 0 || (!ftz && m != 0))) then Float.qnan .float
  else if e == 0 && (ftz || m == 0) then b &&& 0x80000000
  else if e == 255 then b
  else (Float.binop .mul .float ftz b (rsqrt t ftz b)).bits

def exp2 (t : Tab) (ftz : Bool) (b : UInt64) : UInt64 :=
  let e := (b >>> 23) &&& 0xFF; let neg := b >>> 31 == 1
  if e == 255 && b &&& 0x7FFFFF != 0 then Float.qnan .float
  else if e < 104 then 0x3F800000
  else if !neg && e ≥ 134 then 0x7F800000
  else if neg && e ≥ 135 then 0
  else
    let mant := (b &&& 0x7FFFFF) ||| 0x800000
    let a : Nat := if e ≥ 127 then (mant <<< (e - 127)).toNat else (mant >>> (127 - e)).toNat
    let exact := e ≥ 127 || mant &&& ((1 <<< (127 - e)) - 1) == 0
    let f : Int := if neg then -((a : Int) + (if exact then 0 else 1)) else a
    let v := u32 t.exp2T (4 * (f % (n23 : Int)).toNat)
    let ve : Int := ((v >>> 23) &&& 0xFF).toNat + f / (n23 : Int)
    if ve ≥ 1 then (v &&& (0x7FFFFF : UInt64)) ||| (ve.toNat.toUInt64 <<< (23 : UInt64))
    else if ftz then 0
    else let sh := (1 - ve).toNat; if sh ≥ 25 then 0 else ((v &&& (0x7FFFFF : UInt64)) ||| 0x800000) >>> sh.toUInt64

def exp2Of (t : Tab) (ftz : Bool) (c b : UInt64) : UInt64 :=
  exp2 t ftz (Float.binop .mul .float ftz b c).bits

private def f32Specs : List (String × Bool × (Tab → Bool → UInt64 → UInt64)) :=
  [("fast_rsqrt", false, rsqrt), ("fast_sqrt", false, sqrt),
   ("exp2", true, exp2), ("fast_exp2", true, exp2),
   ("fast_exp", true, fun t ftz => exp2Of t ftz log2e),
   ("fast_exp10", true, fun t ftz => exp2Of t ftz log2ten)]

private def tabledName? (name : String) : Option (FKind × String) :=
  match name.splitOn "." with
  | ["air", fam, ty] =>
    if ty.endsWith "f16" && !ty.endsWith "bf16" then some (.half, fam)
    else if ty.endsWith "f32" then some (.float, fam)
    else none
  | _ => none

def fn? (t : Tab) (ftz : Bool) (name : String) : Option (FKind × (UInt64 → UInt64)) :=
  match tabledName? name with
  | some (.half, fam) => (halfFns.idxOf? fam).map fun j => (.half, half t j)
  | some (.float, fam) =>
    if ftz != t.tableFtz then none
    else (f32Specs.find? fun (n, needExp2, _) => n == fam && (!needExp2 || t.hasExp2)).map fun (_, _, f) => (.float, f t ftz)
  | _ => none

def tabled (ftz : Bool) (name : String) (hasExp2 : Bool := true) (tableFtz : Bool := true) : Bool :=
  match tabledName? name with
  | some (.half, fam) => halfFns.contains fam
  | some (.float, fam) => ftz == tableFtz && (if hasExp2 then f32Fns else f32FnsNoExp2).contains fam
  | _ => false

def eval (t : Tab) (ftz : Bool) (name : String) (args : Array Val) : Option Val := do
  let (k, g) ← fn? t ftz name
  let lane : Val → Option Val | .flt k' x => if k' == k then some (.flt k (g x)) else none | _ => none
  if args.size != 1 then none else match args[0]! with | .vec es => .vec <$> es.mapM lane | v => lane v

def ops {P : Type} (t : Tab) (ftz : Bool) (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m => match eval t ftz name args with
    | some v => pure (some v, m) | none => o.call ctx name rty args m }

theorem ops_untabled {P : Type} (t : Tab) (ftz : Bool) (o : Ops P) (name : String)
    (h : fn? t ftz name = none) (ctx : ThreadCtx) (rty : Ty) (args : Array Val) (m : P) :
    (ops t ftz o).call ctx name rty args m = o.call ctx name rty args m := by
  simp [ops, eval, h, bind, Option.bind]

theorem ops_tabled {P : Type} (t : Tab) (ftz : Bool) (o : Ops P) (name : String) (args : Array Val)
    (v : Val) (h : eval t ftz name args = some v) (ctx : ThreadCtx) (rty : Ty) (m : P) :
    (ops t ftz o).call ctx name rty args m = pure (some v, m) := by simp [ops, h]

def mathFams : List String := halfFns.toList ++ ["sqrt", "rsqrt", "pow", "powr", "atan2", "sincos"]

def mathCall : POp → Bool
  | .ext n _ _ => match n.splitOn "." with
    | p0 :: p1 :: _ => (p0 == "air" || p0 == "llvm") && mathFams.contains (Float.stripPrec p1)
    | _ => false
  | .call .. => true
  | _ => false

def exactAt (folds : Opnd → Bool) (f : PFn) (pc : Nat) : Bool := Id.run do
  let some i := f.code[pc]? | return false
  let .ext name _ #[a@(.reg r)] := i.op | return false
  if folds a then return false
  let mut defs : Array (Option POp) := Array.replicate f.nregs none
  for j in f.code do if j.dst != 0 then defs := defs.setIfInBounds j.dst (some j.op)
  let defOf (r : Nat) : Option POp := (defs[r]?).getD none
  let param (r : Nat) : Bool := r ≥ 1 && r ≤ f.nparams
  let mut x := defOf r
  for _ in [0:8] do match x with | some (.fneg _ _ (.reg r')) => x := defOf r' | _ => break
  if x.any mathCall then return false
  let rec mulTree : Nat → Opnd → Bool
    | _, .const _ => false
    | d, .reg r => !param r && match defOf r, d with
      | none, _ | some _, 0 => true
      | some op, d + 1 => match op with
        | .fbin .fmul .. | .fbin .fdiv .. | .fbin .frem .. => true
        | .ext n _ _ => ["fma", "fmuladd"].contains (Float.stripPrec ((n.splitOn ".").getD 1 ""))
        | .fneg _ _ a => mulTree d a
        | .fbin .fadd _ _ a b | .fbin .fsub _ _ a b | .select _ a b _ => mulTree d a || mulTree d b
        | _ => false
  if ["exp", "exp10", "fast_exp", "fast_exp10"].contains ((name.splitOn ".").getD 1 "") && mulTree 4 a then
    return false
  let rec priv : Nat → Opnd → Bool
    | d + 1, .reg r => match defOf r with
      | some (.alloca ..) => true
      | some (.gep _ _ b _ _) | some (.cast .bitcast _ _ _ b _)
      | some (.cast .addrspacecast _ _ _ b _) => priv d b
      | _ => false
    | _, _ => false
  let isReg (r : Nat) : Opnd → Bool | .reg x => x == r | .const _ => false
  let rec bad : Nat → Nat → Bool
    | d, r => f.code.any fun j =>
      (ApproxRules.edgesOf j.op).any (·.moves.any (isReg r ·.2)) ||
      ((FastDiv.reads j).any (isReg r) && match j.op with
        | .fbin .fdiv .. | .fbin .frem .. => true
        | .fbin .fmul fl .. => fl.contains "fast" || fl.contains "reassoc"
        | .store _ _ p _ => priv 32 p
        | .fneg .. | .freeze _ | .select .. | .extractelement .. | .insertelement .. | .shufflevector .. =>
          match d with | 0 => true | d + 1 => bad d j.dst
        | op => mathCall op)
  return !bad 4 i.dst

theorem ops_noExp2_untabled {P : Type} (t : Tab) (ht : t.hasExp2 = false) (ftz : Bool)
    (o : Ops P) (fam ty : String)
    (hfam : fam = "exp2" ∨ fam = "fast_exp2" ∨ fam = "fast_exp" ∨ fam = "fast_exp10")
    (hty : ty.endsWith "f32" = true) (hnot16 : ty.endsWith "f16" = false)
    (hsplit : ("air." ++ fam ++ "." ++ ty).splitOn "." = ["air", fam, ty])
    (ctx : ThreadCtx) (rty : Ty) (args : Array Val) (m : P) :
    (ops t ftz o).call ctx ("air." ++ fam ++ "." ++ ty) rty args m =
      o.call ctx ("air." ++ fam ++ "." ++ ty) rty args m := by
  apply ops_untabled
  unfold fn? tabledName?
  rw [hsplit]
  rcases hfam with rfl | rfl | rfl | rfl <;> simp [f32Specs, hnot16, hty, ht]

def decided (ftz : Bool) (f : PFn) (hasExp2 : Bool := true) (tableFtz : Bool := true) : Array Bool :=
  let (rs, folds) := ApproxRules.rules f
  f.code.mapIdx fun pc i => match i.op with
    | .ext n _ _ => tabled ftz n hasExp2 tableFtz && !(rs[pc]? matches some .always) && exactAt folds f pc
    | _ => false

def mark (ftz : Bool) (f : PFn) (hasExp2 : Bool := true) (tableFtz : Bool := true) : PFn :=
  let d := decided ftz f hasExp2 tableFtz
  { f with code := f.code.mapIdx fun pc i => if d.getD pc false then { i with note := i.note &&& ~~~noteApprox } else i }

def markProg (ftz : Bool) (p : Prog) (hasExp2 : Bool := true) (tableFtz : Bool := true) : Prog :=
  { p with fns := p.fns.map (mark ftz · hasExp2 tableFtz) }

end AIRLean.Sem.MathTab
