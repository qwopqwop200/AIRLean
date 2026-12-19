import AIRLean.Sem.Eval
import AIRLean.Sem.Float
import AIRLean.Sem.ApproxRules

/-!
# Math functions from the GPU's measured tables (`tests/sem_ref/mathtab.py`)

The table file `mathtab.measure` writes (`--math FILE` of `monitorcheck` and `airlean-check`) holds,
for the GPU it was measured on (docs/apple-gpu.md 4.6, MEASURED on M4 Pro over every input):

* the result of half `air.<f>.f16` for every input, for the 21 functions `halfFns`;
* fp32 `air.fast_rsqrt` as offsets of -1, 0 or +1 ulp from `Float.rsqrt` of the mantissa, one
  table per exponent parity: `rsqrt(m * 2^e)` scales the entry of `m` by `2^-(e - (e odd)) / 2`;
* fp32 `air.exp2` / `air.fast_exp2`: the 2^23 values `T[i]` in `[1, 2)` (as steps of 0, 1 or 2
  ulp), `exp2 x = T[F mod 2^23] * 2^(F div 2^23)` with `F = floor(x * 2^23)`.

From them: fp32 `air.fast_sqrt x = x * fast_rsqrt x`, `air.fast_exp x = exp2 (x * log2 e)` and
`air.fast_exp10 x = exp2 (x * log2 10)`, the products rounded to fp32. fp32 flushes its inputs and
results. The Python interpreter has the same models (`mathtab.Tables`); `tests/lean/test_lean_mathtab.py`
compares the two bit for bit, `tests/sem/test_mathtab_hw.py` the models with the GPU.

Which calls the GPU computes as the table says depends on the code around them: `exactAt` is the
interpreter's `intrinsics._tab_exact`, and `mark` clears the approximate note of those calls.
`ops` computes every tabled call from the tables (an approximate one too: its value is then not
relied on).
-/

namespace AIRLean.Sem.MathTab
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

def halfFns : Array String :=
  #["exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan",
    "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "sinpi", "cospi", "tanpi"]
def f32Fns : List String := ["fast_rsqrt", "fast_sqrt", "exp2", "fast_exp2", "fast_exp", "fast_exp10"]

def n16 : Nat := 65536
def n23 : Nat := 8388608
def magic : ByteArray := "AIRLMT01".toUTF8
def halfAt : Nat := 8
def rsqAt : Nat := halfAt + 2 * n16 * 21
def exp2At : Nat := rsqAt + 2 * n23 / 4
def size : Nat := exp2At + n23 / 4

/-- fp32 `log2 e` and `log2 10`. -/
def log2e : UInt64 := 0x3FB8AA3B
def log2ten : UInt64 := 0x40549A78

structure Tab where
  raw : ByteArray
  /-- `T[i]` of `exp2`, 4 bytes each, little-endian. -/
  exp2T : ByteArray

/-- Entry `i` of the table of 2-bit values at byte `base`. -/
@[inline] def two (b : ByteArray) (base i : Nat) : UInt64 :=
  ((b.get! (base + i / 4)).toUInt64 >>> (2 * (i % 4)).toUInt64) &&& 3

def Tab.ofBytes (b : ByteArray) : Except String Tab := Id.run do
  if b.size != size || b.extract 0 8 != magic then return .error "not a math table file"
  let mut e := ByteArray.emptyWithCapacity (4 * n23)
  let mut t : UInt64 := 0x3F800000
  for i in [0:n23] do
    t := t + two b exp2At i
    e := e.push t.toUInt8 |>.push (t >>> 8).toUInt8 |>.push (t >>> 16).toUInt8 |>.push (t >>> 24).toUInt8
  return .ok { raw := b, exp2T := e }

@[inline] def u32 (b : ByteArray) (i : Nat) : UInt64 :=
  (b.get! i).toUInt64 ||| (b.get! (i + 1)).toUInt64 <<< 8 ||| (b.get! (i + 2)).toUInt64 <<< 16 |||
    (b.get! (i + 3)).toUInt64 <<< 24

/-- Half function `j` of `halfFns` on half bits `x`. -/
def half (t : Tab) (j : Nat) (x : UInt64) : UInt64 :=
  let i := halfAt + 2 * (j * n16 + (x &&& 0xFFFF).toNat)
  (t.raw.get! i).toUInt64 ||| (t.raw.get! (i + 1)).toUInt64 <<< 8

/-- `air.fast_rsqrt` on fp32 bits `b` (`mathtab.Tables.rsqrt`). -/
def rsqrt (t : Tab) (b : UInt64) : UInt64 :=
  let e := (b >>> 23) &&& 0xFF
  let m := b &&& 0x7FFFFF
  if e == 255 && m != 0 then Float.qnan .float
  else if e == 0 then (b &&& 0x80000000) ||| 0x7F800000
  else if b >>> 31 == 1 then Float.qnan .float
  else if e == 255 then 0
  else
    let p := (e + 1) &&& 1     -- (e - 127) mod 2
    let r := (Float.rsqrt .float false (m ||| ((127 + p) <<< 23))).bits
    let v := r + two t.raw rsqAt (p.toNat * n23 + m.toNat) - 1
    -- scaled by 2^-k, k = (e - 127 - p) / 2, without leaving the normal range
    let ve := (v >>> 23) &&& 0xFF
    let ve := if e ≥ 127 + p then ve - (e - 127 - p) / 2 else ve + (127 + p - e) / 2
    (v &&& (0x7FFFFF : UInt64)) ||| (ve <<< (23 : UInt64))

/-- `air.fast_sqrt`: `x * fast_rsqrt x`, rounded once; zeros and denormals give a zero of their
sign. -/
def sqrt (t : Tab) (b : UInt64) : UInt64 :=
  let e := (b >>> 23) &&& 0xFF
  if (e == 255 && b &&& 0x7FFFFF != 0) || (b >>> 31 == 1 && e != 0) then Float.qnan .float
  else if e == 0 then b &&& 0x80000000
  else if e == 255 then b
  else (Float.binop .mul .float true b (rsqrt t b)).bits

/-- `air.exp2` on fp32 bits `b` (`mathtab.Tables.exp2`). -/
def exp2 (t : Tab) (b : UInt64) : UInt64 :=
  let e := (b >>> 23) &&& 0xFF
  let neg := b >>> 31 == 1
  if e == 255 && b &&& 0x7FFFFF != 0 then Float.qnan .float
  else if e < 104 then 0x3F800000                -- |x| < 2^-23, zeros and denormals
  else if !neg && e ≥ 134 then 0x7F800000        -- x ≥ 128
  else if neg && e ≥ 135 then 0                  -- x ≤ -256
  else
    -- F = floor(x * 2^23) = floor(±mant * 2^(e - 127)), |F| < 2^31
    let mant := (b &&& 0x7FFFFF) ||| 0x800000
    let a : Nat := if e ≥ 127 then (mant <<< (e - 127)).toNat else (mant >>> (127 - e)).toNat
    let exact := e ≥ 127 || mant &&& ((1 <<< (127 - e)) - 1) == 0
    let f : Int := if neg then -((a : Int) + (if exact then 0 else 1)) else a
    let v := u32 t.exp2T (4 * (f % (n23 : Int)).toNat)
    let ve : Int := ((v >>> 23) &&& 0xFF).toNat + f / (n23 : Int)
    if ve ≥ 1 then (v &&& (0x7FFFFF : UInt64)) ||| (ve.toNat.toUInt64 <<< (23 : UInt64)) else 0

/-- `exp2 (x * c)`, the product rounded to fp32 and flushed (`air.fast_exp`, `air.fast_exp10`). -/
def exp2Of (t : Tab) (c b : UInt64) : UInt64 := exp2 t (Float.binop .mul .float true b c).bits

/-- The scalar function and lane kind of `air.<fam>.<type>` from the tables (fp32 only with
`ftz`). -/
def fn? (t : Tab) (ftz : Bool) (name : String) : Option (FKind × (UInt64 → UInt64)) :=
  match name.splitOn "." with
  | ["air", fam, ty] =>
    if ty.endsWith "f16" && !ty.endsWith "bf16" then
      (halfFns.idxOf? fam).map fun j => (.half, half t j)
    else if ty.endsWith "f32" && ftz then
      match fam with
      | "fast_rsqrt" => some (.float, rsqrt t)
      | "fast_sqrt" => some (.float, sqrt t)
      | "exp2" | "fast_exp2" => some (.float, exp2 t)
      | "fast_exp" => some (.float, exp2Of t log2e)
      | "fast_exp10" => some (.float, exp2Of t log2ten)
      | _ => none
    else none
  | _ => none

/-- A call of a tabled function by its name alone (`fn?` without the tables). -/
def tabled (ftz : Bool) (name : String) : Bool :=
  match name.splitOn "." with
  | ["air", fam, ty] =>
    (ty.endsWith "f16" && !ty.endsWith "bf16" && halfFns.contains fam) ||
      (ty.endsWith "f32" && ftz && f32Fns.contains fam)
  | _ => false

/-- The tables' result of a call of `name` on `args`, when every lane is a float of its kind. -/
def eval (t : Tab) (ftz : Bool) (name : String) (args : Array Val) : Option Val := do
  let (k, g) ← fn? t ftz name
  let lane : Val → Option Val
    | .flt k' x => if k' == k then some (.flt k (g x)) else none
    | _ => none
  if args.size != 1 then none else
  match args[0]! with
  | .vec es => .vec <$> es.mapM lane
  | v => lane v

/-- Primitives `o` with the tabled calls computed from `t`. -/
def ops {P : Type} (t : Tab) (ftz : Bool) (o : Ops P) : Ops P :=
  { o with call := fun ctx name rty args m => match eval t ftz name args with
    | some v => pure (some v, m)
    | none => o.call ctx name rty args m }

/-- The tables change only the calls of tabled functions: any other call is `o`'s. -/
theorem ops_untabled {P : Type} (t : Tab) (ftz : Bool) (o : Ops P) (name : String)
    (h : fn? t ftz name = none)
    (ctx : ThreadCtx) (rty : Ty) (args : Array Val) (m : P) :
    (ops t ftz o).call ctx name rty args m = o.call ctx name rty args m := by
  simp [ops, eval, h, bind, Option.bind]

/-- A tabled call's result is the tables' value, on every lane. -/
theorem ops_tabled {P : Type} (t : Tab) (ftz : Bool) (o : Ops P) (name : String) (args : Array Val)
    (v : Val) (h : eval t ftz name args = some v)
    (ctx : ThreadCtx) (rty : Ty) (m : P) :
    (ops t ftz o).call ctx name rty args m = pure (some v, m) := by
  simp [ops, h]

/-! ## Which calls the table decides (`intrinsics._tab_exact`) -/

/-- Float math functions the back end may rewrite together under fast math (`_MATH_FAMS`). -/
def mathFams : List String :=
  ["exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan",
   "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "sinpi", "cospi", "tanpi", "sqrt", "rsqrt",
   "pow", "powr", "atan2", "sincos"]

/-- A call of a float math function, or of a function the module defines (`_math_call`). -/
def mathCall : POp → Bool
  | .ext n _ _ => match n.splitOn "." with
    | p0 :: p1 :: _ => (p0 == "air" || p0 == "llvm") && mathFams.contains (Float.stripPrec p1)
    | _ => false
  | .call .. => true
  | _ => false

/-- Is the call at `pc` of `f` (a tabled function) computed as the table says: its operand is
not one the back end may fold (`folds`) or rewrite with it, and no use is (`_tab_exact`). Where
the interpreter follows a phi, this answers no. -/
def exactAt (folds : Opnd → Bool) (f : PFn) (pc : Nat) : Bool := Id.run do
  let some i := f.code[pc]? | return false
  let .ext name _ #[a@(.reg r)] := i.op | return false
  if folds a then return false
  let mut defs : Array (Option POp) := Array.replicate f.nregs none
  for j in f.code do
    if j.dst != 0 then defs := defs.setIfInBounds j.dst (some j.op)
  let defOf (r : Nat) : Option POp := (defs[r]?).getD none
  let param (r : Nat) : Bool := r ≥ 1 && r ≤ f.nparams
  -- the operand's definition through fneg
  let mut x := defOf r
  for _ in [0:8] do
    match x with
    | some (.fneg _ _ (.reg r')) => x := defOf r'
    | _ => break
  if x.any mathCall then return false
  -- a product, quotient or fma under fneg / fadd / fsub / select, or a phi (`_mul_tree`)
  let rec mulTree : Nat → Opnd → Bool
    | _, .const _ => false
    | d, .reg r => !param r && match defOf r, d with
      | none, _ | some _, 0 => true
      | some op, d + 1 => match op with
        | .fbin .fmul .. | .fbin .fdiv .. | .fbin .frem .. => true
        | .ext n _ _ => ["fma", "fmuladd"].contains ((n.splitOn ".").getD 1 "")
        | .fneg _ _ a => mulTree d a
        | .fbin .fadd _ _ a b | .fbin .fsub _ _ a b | .select _ a b _ => mulTree d a || mulTree d b
        | _ => false
  let fam := (name.splitOn ".").getD 1 ""
  if ["exp", "exp10", "fast_exp", "fast_exp10"].contains fam && mulTree 4 a then return false
  -- a use the back end may rewrite with the result (`_rewritable_use`)
  let rec priv : Nat → Opnd → Bool
    | d + 1, .reg r => match defOf r with
      | some (.alloca ..) => true
      | some (.gep _ _ b _ _) | some (.cast .bitcast _ _ _ b _)
      | some (.cast .addrspacecast _ _ _ b _) => priv d b
      | _ => false
    | _, _ => false
  let isReg (r : Nat) : Opnd → Bool
    | .reg x => x == r
    | .const _ => false
  let rec bad : Nat → Nat → Bool
    | d, r =>
    f.code.any fun j =>
      let uses := (FastDiv.reads j).any (isReg r)
      let move := match j.op with
        | .br e => e.moves.any (isReg r ·.2)
        | .condbr _ t e => (t.moves ++ e.moves).any (isReg r ·.2)
        | .switch _ e cs => (e.moves ++ cs.toList.flatMap (·.2.moves)).any (isReg r ·.2)
        | _ => false
      move || uses && match j.op with
        | .fbin .fdiv .. | .fbin .frem .. => true
        | .fbin .fmul fl .. => fl.contains "fast" || fl.contains "reassoc"
        | .store _ _ p _ => priv 32 p
        | .fneg .. | .freeze _ | .select .. | .extractelement .. | .insertelement ..
        | .shufflevector .. => match d with
          | 0 => true
          | d + 1 => bad d j.dst
        | op => mathCall op
  return !bad 4 i.dst

/-- The tabled calls of `f` the table decides: `exactAt`, and not approximate by
`ApproxRules.rules` whatever the value. -/
def decided (ftz : Bool) (f : PFn) : Array Bool :=
  let (rs, folds) := ApproxRules.rules f
  f.code.mapIdx fun pc i => match i.op with
    | .ext n _ _ => tabled ftz n && !(rs[pc]? matches some .always) && exactAt folds f pc
    | _ => false

/-- `f` with the approximate note of the `decided` calls cleared. -/
def mark (ftz : Bool) (f : PFn) : PFn :=
  let d := decided ftz f
  { f with code := f.code.mapIdx fun pc i =>
    if d.getD pc false then { i with note := i.note &&& ~~~noteApprox } else i }

def markProg (ftz : Bool) (p : Prog) : Prog := { p with fns := p.fns.map (mark ftz) }

end AIRLean.Sem.MathTab
