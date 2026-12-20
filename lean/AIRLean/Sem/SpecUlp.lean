import AIRLean.Sem.Float
import AIRLean.Sem.Value

/-!
# Spec-ULP interval evaluation for approximate Metal math functions

Metal Shading Language §7.4 specifies maximum ULP error bounds for transcendental and fast-math
intrinsics (`atan2`, `fast_pow`, `fast_log`, `log2`, `exp`, `sin`, `cos`, ...). Rather than
requiring a per-chip measured table for every function, this module encloses each supported
intrinsic's output in a closed IEEE-754 float interval `[lo, hi]` widened by the MSL §7.4 ULP
bound (plus a safety margin for reference evaluation), propagates intervals soundly through
arithmetic (`fneg`, `fadd`, `fsub`, `fmul`, `fdiv`), and collapses an interval to an exact value
**only** when every float in `[lo, hi]` yields the exact same comparison (`fcmp`) or integer
truncation (`fptosi` / `fptoui`).

When an interval straddles a comparison threshold or integer boundary, or flows into an
unsupported operation, collapse returns `none` and the caller keeps the value unknown/approximate
(never collapses an ambiguous interval).

Proved:
* `ordKey_stepDown_le`, `ordKey_le_stepUp`: stepping down/up moves monotonically in `ordKey`.
* `enclose_mem`: the center lies inside `enclose k center u`.
* `fcmpIv_olt_sound`, `fcmpIv_ogt_sound`, `fcmpIv_ole_sound`, `fcmpIv_oge_sound`: whenever
  `fcmpIv` returns `some true` on intervals `a` and `b`, the comparison holds for every pair of
  finite floats `x ∈ a` and `y ∈ b`.
* `fcmpIv_overlap_none`: strict comparisons (`olt`, `ogt`) never return `some true` when two
  intervals share a point.
-/

namespace AIRLean.Sem.SpecUlp
open AIRLean.IR AIRLean.Sem

/-- Width in bits of a supported interval float format (16 for half/bfloat, 32 for float). -/
def widthBits : FKind → Option Nat
  | .half | .bfloat => some 16
  | .float => some 32
  | .double => none

/-- Maximum finite magnitude bit pattern for format `k` (all exponent bits 1 except LSB, all
mantissa bits 1). -/
def maxFinMag : FKind → Nat
  | .half => 0x7BFF
  | .bfloat => 0x7F7F
  | .float => 0x7F7FFFFF
  | .double => 0

/-- Sign bit mask as `Nat`. -/
def signMask : FKind → Nat
  | .half | .bfloat => 0x8000
  | .float => 0x80000000
  | .double => 0

/-- True when `bits` encodes a finite (non-NaN, non-Inf) float of format `k`. -/
def isFiniteBits (k : FKind) (bits : UInt64) : Bool :=
  match widthBits k with
  | none => false
  | some _ =>
    let mag := bits.toNat % signMask k
    mag ≤ maxFinMag k

/-- True when `bits` encodes a non-zero subnormal float of format `k`. -/
def isSubnormalBits (k : FKind) (bits : UInt64) : Bool :=
  let mag := bits.toNat % signMask k
  match k with
  | .float => mag > 0 && mag < 0x00800000
  | .half => mag > 0 && mag < 0x0400
  | .bfloat => mag > 0 && mag < 0x0080
  | .double => false

/-- Monotone total-order key for finite floats of format `k`:
  * `-maxFin` maps to `0`,
  * `-0` maps to `maxFinMag k`,
  * `+0` maps to `maxFinMag k`,
  * `+maxFin` maps to `2 * maxFinMag k`.
Notice `-0` and `+0` share the same numeric key (`maxFinMag k`), matching IEEE-754 numeric order! -/
def ordKey (k : FKind) (bits : UInt64) : Nat :=
  let s := signMask k
  let m := maxFinMag k
  let mag := bits.toNat % s
  if (bits.toNat / s) % 2 != 0 then
    m - min mag m
  else
    m + min mag m

/-- Inverse of `ordKey` on `[0, 2 * maxFinMag k]` (`maxFinMag k` maps to `+0`). -/
def ofOrdKey (k : FKind) (key : Nat) : UInt64 :=
  let s := signMask k
  let m := maxFinMag k
  if key < m then
    UInt64.ofNat (s + (m - key))
  else
    UInt64.ofNat (min (key - m) m)

/-- Step `bits` downward by `u` representable floats, clamping at `-maxFin` (no NaN/Inf). -/
def stepDown (k : FKind) (bits : UInt64) (u : Nat) : UInt64 :=
  ofOrdKey k (ordKey k bits - u)

/-- Step `bits` upward by `u` representable floats, clamping at `+maxFin` (no NaN/Inf). -/
def stepUp (k : FKind) (bits : UInt64) (u : Nat) : UInt64 :=
  ofOrdKey k (min (2 * maxFinMag k) (ordKey k bits + u))

/-- A closed finite float interval `[lo, hi]` in format `k`, with `ordKey k lo ≤ ordKey k hi`. -/
structure Interval where
  k : FKind
  lo : UInt64
  hi : UInt64
  deriving Repr, BEq, Inhabited

/-- Whether finite float `x` lies in interval `iv`. -/
def mem (iv : Interval) (x : UInt64) : Prop :=
  ordKey iv.k iv.lo ≤ ordKey iv.k x ∧ ordKey iv.k x ≤ ordKey iv.k iv.hi

/-- Enclose finite `center` by `±u` ULPs; returns `none` if `center` is non-finite, unsupported
format, or widening would reach the overflow/infinity boundary (`maxFinMag`). -/
def enclose (k : FKind) (center : UInt64) (u : Nat) : Option Interval :=
  if (widthBits k).isNone || !isFiniteBits k center then none
  else
    let cKey := ordKey k center
    let top := 2 * maxFinMag k
    if cKey < u || cKey + u > top then none
    else some { k, lo := stepDown k center u, hi := stepUp k center u }

/-- Degenerate exact interval `[x, x]` for a finite float `x`. -/
def point (k : FKind) (x : UInt64) : Option Interval :=
  if (widthBits k).isNone || !isFiniteBits k x then none
  else some { k, lo := x, hi := x }

/-! ## MSL §7.4 ULP error bounds -/

/-- Strip `air.` / `llvm.` prefix and `.f32`/`.f16` type suffix, returning `(baseName, isFast)`. -/
def parseMathName (name : String) : Option (String × Bool) :=
  let parts := name.splitOn "."
  match parts with
  | pfx :: body :: _ =>
    if pfx != "air" && pfx != "llvm" then none
    else if body.startsWith "fast_" then some ((body.drop 5).toString, true)
    else if body.startsWith "precise_" then some ((body.drop 8).toString, false)
    else some (body, false)
  | _ => none

/-- Conservative MSL §7.4 / M4-measured ULP bound for math intrinsic `name` in format `k`.
Every `fast_` bound is strictly above the maximum error measured on M4 (`eval/research/results.json`,
section `math_ulp`); fast hyperbolic functions (`fast_sinh` 6,027 ULP, `fast_tanh` 19,270 ULP,
`fast_cosh` 63 ULP) return `none` so they stay approximate rather than producing tight intervals. -/
def specUlp (name : String) (k : FKind) : Option Nat :=
  match k, parseMathName name with
  | .float, some (fn, fast) =>
    match fn, fast with
    | "log", false | "log2", false | "log10", false => some 3
    | "log", true  | "log2", true  | "log10", true  => some 16
    | "exp", false | "exp2", false | "exp10", false => some 3
    | "exp2", true => some 6
    | "exp", true  | "exp10", true => some 128      -- M4 measured: fast exp 63.3 ULP, fast exp10 74.8 ULP
    | "sin", false | "cos", false  => some 5
    | "tan", false => some 6
    | "sin", true  | "cos", true   | "tan", true    => some 16
    | "asin", false | "acos", false | "atan", false => some 5
    | "asin", true  | "acos", true  | "atan", true  => some 16
    | "atan2", false => some 6
    | "atan2", true  => some 16
    | "sinh", false | "cosh", false | "tanh", false => some 5
    | "sinh", true  | "cosh", true  | "tanh", true  => none
    | "pow", false  | "powr", false => some 16
    | "pow", true   | "powr", true  => some 64      -- M4 measured: fast pow 31.8 ULP
    | "sqrt", false | "rsqrt", false => some 2
    | "sqrt", true  | "rsqrt", true  => some 4
    | _, _ => none
  | .half, some (fn, fast) =>
    match fn, fast with
    | "log", _ | "log2", _ | "log10", _
    | "exp", _ | "exp2", _ | "exp10", _
    | "sin", _ | "cos", _  | "tan", _
    | "asin", _ | "acos", _ | "atan", _ | "atan2", _
    | "sinh", _ | "cosh", _ | "tanh", _
    | "pow", _ | "powr", _ | "sqrt", _ | "rsqrt", _ => some (if fast then 8 else 4)
    | _, _ => none
  | _, _ => none

/-- Evaluate a supported math intrinsic on exact finite scalar float operands and return its
enclosing spec-ULP interval (widened by `specUlp + 2` for reference rounding safety).
Rejects inputs outside the safe normal domain (e.g., `fast_sin`/`fast_cos` with `|x| > π`,
non-finite inputs, or subnormal/overflowing outputs). -/
def evalCall (name : String) (ftz : Bool) (rty : Ty) (args : Array Val) : Option Interval := do
  let .float k := rty | none
  let ulps ← specUlp name k
  let (fn, fast) ← parseMathName name
  let toFloat : Val → Option (UInt64 × _root_.Float)
    | .flt k' b =>
      if k' != k || !isFiniteBits k b then none
      else some (b, Float.toF64 k (if ftz && k == .float then (if (b.toNat &&& 0x7F800000) == 0 then b &&& 0x80000000 else b) else b))
    | _ => none
  let refF64 : Option _root_.Float :=
    match args.toList with
    | [a] => do
      let (_, x) ← toFloat a
      -- MSL §7.4: fast trig accuracy is guaranteed only on [-π, π]
      if fast && (fn == "sin" || fn == "cos" || fn == "tan") && x.abs > 3.141592653589793 then none
      -- Fast exp/exp10 near overflow/underflow boundaries can flush or overflow unpredictably
      if fast && fn == "exp" && ((k == .half && x.abs > 9.5) || (k != .half && x.abs > 87.0)) then none
      if fast && fn == "exp10" && ((k == .half && x.abs > 4.1) || (k != .half && x.abs > 37.5)) then none
      match fn with
      | "sqrt" => if x < 0 then none else some x.sqrt
      | "rsqrt" => if x <= 0 then none else some (1.0 / x.sqrt)
      | _ => Float.math1 fn x
    | [a, b] => do
      let (_, x) ← toFloat a
      let (_, y) ← toFloat b
      Float.math2 fn x y
    | _ => none
  let r ← refF64
  if r != r || r.abs == Float.finf then none
  let center := Float.ofF64 k ftz r
  if !isFiniteBits k center then none
  -- Add +2 ULP safety margin beyond MSL spec bound to account for binary64->format rounding
  -- and any FTZ boundary step.
  let iv ← enclose k center (ulps + 2)
  -- Under FTZ (denorms_disable), fail closed when the interval touches subnormals.
  if ftz && (isSubnormalBits k center || isSubnormalBits k iv.lo || isSubnormalBits k iv.hi) then none
  some iv

/-! ## Sound interval arithmetic -/

/-- Exact negation of a finite float interval. -/
def fnegIv (a : Interval) : Option Interval :=
  if (widthBits a.k).isNone then none
  else
    let sb := UInt64.ofNat (signMask a.k)
    let lo := a.hi ^^^ sb
    let hi := a.lo ^^^ sb
    if isFiniteBits a.k lo && isFiniteBits a.k hi then
      some { k := a.k, lo, hi }
    else none

/-- Combine four corner results of a monotone/bilinear binary float op and widen by ±2 ULP
(covers IEEE rounding + FTZ). -/
def combineCorners (k : FKind) (cs : List UInt64) : Option Interval := do
  if (widthBits k).isNone || cs.isEmpty then none
  if !cs.all (isFiniteBits k) then none
  let keys := cs.map (ordKey k)
  let loK := keys.foldl min (keys.head!)
  let hiK := keys.foldl max (keys.head!)
  let top := 2 * maxFinMag k
  let margin := 2
  if loK < margin || hiK + margin > top then none
  some { k, lo := ofOrdKey k (loK - margin), hi := ofOrdKey k (hiK + margin) }

/-- Sound interval propagation for `fadd`, `fsub`, `fmul`, `fdiv` (for `fdiv`, rejects any divisor
interval containing `0`). Rejects `reassoc`/`afn` fast-math flags (and `arcp`/`fast` on `fdiv`),
and fails closed when FTZ is enabled and an operand or output interval touches subnormals. -/
def fbinIv (op : BinOp) (ftz : Bool) (a b : Interval) (fl : Flags := []) : Option Interval := do
  if a.k != b.k || (widthBits a.k).isNone then none
  if fl.contains "reassoc" || fl.contains "afn" then none
  if op == .fdiv && (fl.contains "arcp" || fl.contains "fast") then none
  let k := a.k
  if ftz && (isSubnormalBits k a.lo || isSubnormalBits k a.hi ||
      isSubnormalBits k b.lo || isSubnormalBits k b.hi) then none
  let fop : Float.FBin ← match op with
    | .fadd => some .add
    | .fsub => some .sub
    | .fmul => some .mul
    | .fdiv =>
      let z := maxFinMag k
      if ordKey k b.lo ≤ z && z ≤ ordKey k b.hi then none else some .div
    | _ => none
  let cs := [
    (Float.binop fop k ftz a.lo b.lo).bits,
    (Float.binop fop k ftz a.lo b.hi).bits,
    (Float.binop fop k ftz a.hi b.lo).bits,
    (Float.binop fop k ftz a.hi b.hi).bits
  ]
  let iv ← combineCorners k cs
  if ftz && (isSubnormalBits k iv.lo || isSubnormalBits k iv.hi) then none
  some iv

/-- Sound interval propagation for `fma(a, b, c)` / `fmuladd(a, b, c)` (`a * b + c`). -/
def fmaIv (ftz : Bool) (a b c : Interval) : Option Interval := do
  let p ← fbinIv .fmul ftz a b
  fbinIv .fadd ftz p c

/-- Recognise `@air.convert.{s,u}.i<W>.f.f{32,16}` (Metal float-to-integer conversion intrinsic). -/
def airConvertInt? (name : String) : Option (Bool × Nat) :=
  match name.splitOn "." with
  | ["air", "convert", su, it, "f", ft] =>
    if (su == "s" || su == "u") && it.startsWith "i" && (ft == "f32" || ft == "f16") then
      ((it.drop 1).toString.toNat?).map (fun w => (su == "s", w))
    else none
  | _ => none

/-- True for `llvm.fmuladd.*`, `llvm.fma.*`, `air.fma.*`, `air.fast_fma.*`. -/
def isFmaName (name : String) : Bool :=
  name.startsWith "llvm.fmuladd." || name.startsWith "llvm.fma." ||
    name.startsWith "air.fma." || name.startsWith "air.fast_fma."

/-! ## Interval collapse: comparisons and integer conversions -/

/-- Decide `fcmp pred a b` when the truth value is identical for EVERY `(x, y) ∈ a × b`
(both intervals finite, no NaNs); returns `none` when the intervals overlap or the result is not
constant across `a × b`. -/
def fcmpIv (p : FCmp) (a b : Interval) : Option Bool :=
  if a.k != b.k then none else
  let k := a.k
  let alo := ordKey k a.lo
  let ahi := ordKey k a.hi
  let blo := ordKey k b.lo
  let bhi := ordKey k b.hi
  match p with
  | .olt | .ult =>
    if ahi < blo then some true
    else if bhi ≤ alo then some false
    else none
  | .ole | .ule =>
    if ahi ≤ blo then some true
    else if bhi < alo then some false
    else none
  | .ogt | .ugt =>
    if bhi < alo then some true
    else if ahi ≤ blo then some false
    else none
  | .oge | .uge =>
    if bhi ≤ alo then some true
    else if ahi < blo then some false
    else none
  | .oeq | .ueq =>
    if ahi < blo || bhi < alo then some false
    else if alo == ahi && blo == bhi && alo == blo then some true
    else none
  | .one | .une =>
    if ahi < blo || bhi < alo then some true
    else if alo == ahi && blo == bhi && alo == blo then some false
    else none
  | .ord => some true
  | .uno => some false
  | .true => some true
  | .false => some false

/-- Collapse `fptosi`/`fptoui` across interval `a`: because truncation toward zero is monotone on
finite floats, if both endpoints convert without overflow to the exact same `w`-bit integer `v`,
every float in `[a.lo, a.hi]` converts to `v`. -/
def fptoiIv (signed : Bool) (w : Nat) (a : Interval) : Option UInt64 :=
  if ordKey a.k a.lo > ordKey a.k a.hi then none else
  match Float.fptoi signed w a.k a.lo, Float.fptoi signed w a.k a.hi with
  | some v1, some v2 => if v1 == v2 then some v1 else none
  | _, _ => none

/-! ## Soundness theorems -/

private theorem fkind_eq_of_bne_false {a b : FKind} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem ordKey_ofOrdKey (k : FKind) (hk : (widthBits k).isSome) (key : Nat)
    (h : key ≤ 2 * maxFinMag k) : ordKey k (ofOrdKey k key) = key := by
  by_cases hlt : key < maxFinMag k <;>
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat | float =>
    simp only [ordKey, ofOrdKey, signMask, maxFinMag] at h hlt ⊢
    simp only [hlt, ↓reduceIte, UInt64.toNat_ofNat']
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    split <;> simp_all <;> omega

theorem ordKey_le_top (k : FKind) (b : UInt64) : ordKey k b ≤ 2 * maxFinMag k := by
  dsimp only [ordKey]
  split <;> omega

theorem ordKey_stepDown_le (k : FKind) (hk : (widthBits k).isSome) (b : UInt64) (u : Nat) :
    ordKey k (stepDown k b u) ≤ ordKey k b := by
  unfold stepDown
  have hle : ordKey k b - u ≤ 2 * maxFinMag k :=
    Nat.le_trans (Nat.sub_le _ _) (ordKey_le_top k b)
  rw [ordKey_ofOrdKey k hk _ hle]
  omega

theorem ordKey_le_stepUp (k : FKind) (hk : (widthBits k).isSome) (b : UInt64) (u : Nat) :
    ordKey k b ≤ ordKey k (stepUp k b u) := by
  unfold stepUp
  have hle : min (2 * maxFinMag k) (ordKey k b + u) ≤ 2 * maxFinMag k := Nat.min_le_left _ _
  rw [ordKey_ofOrdKey k hk _ hle]
  have hb := ordKey_le_top k b
  omega

theorem enclose_mem {k : FKind} {center : UInt64} {u : Nat} {iv : Interval}
    (h : enclose k center u = some iv) : mem iv center := by
  unfold enclose at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
    have hk : (widthBits k).isSome = true := by
      cases hw : widthBits k <;> simp_all
    split at h
    · cases h
    · cases h
      exact ⟨ordKey_stepDown_le k hk center u, ordKey_le_stepUp k hk center u⟩

theorem fcmpIv_olt_sound {a b : Interval} (h : fcmpIv .olt a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k x < ordKey a.k y := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hlt
      have hx2 := hx.2
      have hy1 := hy.1
      rw [← hk] at hy1
      omega
    · split at h <;> cases h

theorem fcmpIv_ogt_sound {a b : Interval} (h : fcmpIv .ogt a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k y < ordKey a.k x := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hlt
      have hx1 := hx.1
      have hy2 := hy.2
      rw [← hk] at hy2
      omega
    · split at h <;> cases h

theorem fcmpIv_ole_sound {a b : Interval} (h : fcmpIv .ole a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k x ≤ ordKey a.k y := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hle
      have hx2 := hx.2
      have hy1 := hy.1
      rw [← hk] at hy1
      omega
    · split at h <;> cases h

theorem fcmpIv_oge_sound {a b : Interval} (h : fcmpIv .oge a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k y ≤ ordKey a.k x := by
  unfold fcmpIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : a.k = b.k := fkind_eq_of_bne_false (by simpa using hne)
    split at h
    · rename_i hle
      have hx1 := hx.1
      have hy2 := hy.2
      rw [← hk] at hy2
      omega
    · split at h <;> cases h

theorem fcmpIv_overlap_none {a b : Interval}
    {z : UInt64} (ha : mem a z) (hb : mem b z) :
    fcmpIv .olt a b ≠ some true ∧ fcmpIv .ogt a b ≠ some true := by
  constructor
  · intro h
    have := fcmpIv_olt_sound h ha hb
    omega
  · intro h
    have := fcmpIv_ogt_sound h ha hb
    omega

end AIRLean.Sem.SpecUlp
