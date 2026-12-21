import AIRLean.Sem.Float

/-!
# SIMD-group collectives

What a collective computes once every participating lane has arrived (`Group.combine`, called
by the scheduler `Sem.Group` when a SIMD group fires): `intrinsics._collective_impl` and
`intrinsics._simdgroup_matrix` of the Python interpreter, lane for lane. Inactive lanes are the
lanes of the SIMD group (or quad) not taking part.

* **Integer** reductions, prefix scans, votes, ballots and every shuffle are exact. A shuffle
  that reads an inactive or out-of-range lane returns the lane's own value (or the fill operand)
  marked `inactive`, as `intrinsics._inactive`.
* **Float** reductions and scans (binary16, bfloat16, binary32) are bit-exact in the order the
  M4 computes them (docs/apple-gpu.md 4.9, MEASURED): `sum` and `product` a butterfly over the
  full width with lane distances 1, 2, 4, ..., inactive lanes contributing the identity (`-0`,
  `1`); `min` and `max` a linear pass in lane order where NaN loses, fp32 and bfloat compare
  after flushing when the module flushes, the lowest lane wins ties and the operand is returned
  unflushed (4.4); prefix scans a Sklansky inclusive scan shifted by one lane, lane 0 getting
  the identity, inclusive = exclusive ⊕ own operand, every exclusive result flushed. Each step
  is the evaluator's `fadd`/`fmul` (`Float.binop`). binary64 follows the same orders; its NaN
  results are approximate, as in `Float.binop`.
* **Poison and undef operands** (Python: a value with a `Bad` shadow): a reduction with a poison
  operand is poison in every lane, a scan in the lanes at or after the poison lane (exclusive:
  after); undef is taken as zero and marks the same results approximate.
* **`simdgroup_matrix` multiply-accumulate** (`mma`, `tensorops.mma8`): `D = C + A·B` for the
  8×8 fragments the 32 lanes hold (two elements each, `fragAt`), every element an fma chain over
  `k` ascending from `C` (`Float.fma`); fp32 and bfloat results accumulate in fp32 (flushed when
  the module flushes) and bfloat is rounded once at the end, half results round every step to
  half (docs/apple-gpu.md 4.14, MEASURED). With fewer than 32 lanes every lane gets its `C`
  operand marked `inactive`. The result lanes beyond the two a lane holds are undef.

`approx` marks a result whose value is not determined by the operands alone (an undef operand,
a binary64 NaN). No float collective is left uncomputed.
-/

namespace AIRLean.Sem.Group
open AIRLean.IR AIRLean.Sem

/-- The SIMD-group width (`assumptions.SIMD_WIDTH`). -/
def SIMD : Nat := 32

inductive RedOp where
  | sum | product | min | max | and | or | xor
  deriving Repr, DecidableEq, Inhabited

inductive CollKind where
  /-- `simd_sum` and the other reductions; `signed` for `.s` min/max. -/
  | reduce (op : RedOp) (signed : Bool)
  | scan (op : RedOp) (signed : Bool) (inclusive : Bool)
  | any | all
  /-- `simd_ballot` (operand 0 the vote), result width `w`. -/
  | ballot (w : Nat)
  | activeMask (w : Nat)
  | isFirst
  /-- Operand 0 the value, operand 1 the lane (`shuffle`, `broadcast`), the delta or the mask. -/
  | shuffle | broadcast | shuffleDown | shuffleUp | shuffleXor | rotateDown | rotateUp
  | broadcastFirst
  /-- `shuffle_and_fill_up/down`: operands value, fill, delta and an optional modulo;
  `constFill` when the fill operand is a constant. -/
  | fillUp (constFill : Bool) | fillDown (constFill : Bool)
  /-- `simdgroup_barrier`: no result. -/
  | sync
  /-- `simdgroup_matrix_8x8_multiply_accumulate(A, B, C)` with result elements of format `k`. -/
  | mma (k : FKind)
  deriving Repr, DecidableEq, Inhabited

/-- A collective: its operation, whether it works per quad (4 lanes) instead of per SIMD group,
and whether the module flushes fp32 denormals (float reductions and `mma`). -/
structure Coll where
  kind : CollKind
  quad : Bool := false
  ftz : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A lane's result. `inactive`: read from an inactive lane (`Bad("inactive")` in machine.py);
`approx`: the value depends on more than the operands (an undef operand). -/
structure Out where
  val : Val
  inactive : Bool := false
  approx : Bool := false
  deriving Repr, Inhabited

/-! ## Reductions and scans -/

/-- Signed (`s`) or unsigned order on `w`-bit patterns. -/
@[inline] def le (s : Bool) (w : Nat) (a b : UInt64) : Bool :=
  if s then let sb := (1 : UInt64) <<< (w - 1).toUInt64; (a ^^^ sb) ≤ (b ^^^ sb) else a ≤ b

/-- `intrinsics._collective_impl`'s integer `bop`. -/
def redInt (op : RedOp) (s : Bool) (w : Nat) (a b : UInt64) : UInt64 :=
  match op with
  | .sum => (a + b) &&& mask w
  | .product => (a * b) &&& mask w
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .min => if le s w a b then a else b
  | .max => if le s w b a then a else b

/-- `intrinsics._collective_impl`'s integer `ident`. -/
def identInt (op : RedOp) (s : Bool) (w : Nat) : UInt64 :=
  match op with
  | .sum | .or | .xor => 0
  | .product => 1
  | .and => mask w
  | .min => if s then mask w >>> 1 else mask w
  | .max => if s then (1 : UInt64) <<< (w - 1).toUInt64 else 0

/-- Float `min`/`max` of two operands (`_lin` on a pair): NaN loses (both NaN: the canonical
NaN), compared after flushing when `fz`, the first wins a tie, the operand is returned as it
is. -/
def fpick (isMax fz : Bool) (k : FKind) (a b : UInt64) : UInt64 :=
  if Float.isNaN k a then (if Float.isNaN k b then Float.qnan k else b)
  else if Float.isNaN k b then a
  else
    let x := Float.key k (if fz then Float.flush k a else a)
    let y := Float.key k (if fz then Float.flush k b else b)
    if (if isMax then x < y else y < x) then b else a

/-- A float reduction step and its identity (`bop`, `ident`): `none` for `and`/`or`/`xor`. -/
def fop (op : RedOp) (k : FKind) (ftz : Bool) : Option ((UInt64 → UInt64 → Float.FRes) × UInt64) :=
  let fz := ftz && (k == .float || k == .bfloat)
  match op with
  | .sum => some (Float.binop .add k ftz, Float.signBit k)
  | .product => some (Float.binop .mul k ftz, Float.one k)
  | .min => some (fun a b => ⟨fpick false fz k a b,
      k == .double && Float.isNaN .double a && Float.isNaN .double b⟩, Float.qnan k)
  | .max => some (fun a b => ⟨fpick true fz k a b,
      k == .double && Float.isNaN .double a && Float.isNaN .double b⟩, Float.qnan k)
  | _ => none

/-- `intrinsics._sklansky_steps`: per distance `d = 1, 2, 4, ...`, the lanes in the upper half of
each block of `2d` lanes take the last lane of the lower half as their left operand. -/
def sklansky (g : UInt64 → UInt64 → Float.FRes) (xs : Array UInt64) : Array UInt64 × Bool := Id.run do
  let n := xs.size
  let mut v := xs
  let mut ap := false
  let mut d := 1
  for _ in [0:n] do
    if d ≥ n then break
    for i in [0:n] do
      if (i / d) % 2 == 1 then
        let r := g v[i / (2 * d) * (2 * d) + d - 1]! v[i]!
        v := v.set! i r.bits
        ap := ap || r.approx
    d := 2 * d
  (v, ap)

/-- The butterfly reduction (`reduce_vals`): `slots[i] := g slots[i] slots[i ^^^ d]` for
`d = 1, 2, 4, ...`; the result is slot 0. -/
def butterfly (g : UInt64 → UInt64 → Float.FRes) (xs : Array UInt64) : UInt64 × Bool := Id.run do
  let n := xs.size
  let mut v := xs
  let mut ap := false
  let mut d := 1
  for _ in [0:n] do
    if d ≥ n then break
    let mut w := v
    for i in [0:n] do
      let r := g v[i]! v[i ^^^ d]!
      w := w.set! i r.bits
      ap := ap || r.approx
    v := w
    d := 2 * d
  (v[0]!, ap)

/-- The results of a reduction (`scan = none`) or a scan over one group's slots `xs` (`W`
patterns, inactive slots holding the identity), per slot, and whether they are approximate. -/
def floatCol (op : RedOp) (k : FKind) (ftz : Bool) (scan : Option Bool) (xs : Array UInt64) :
    R (Array UInt64 × Bool) := do
  let some (g, idn) := fop op k ftz | throw (.unsupported "float SIMD and, or, xor")
  let fz := ftz && (k == .float || k == .bfloat)
  match scan with
  | none =>
    match op with
    | .min | .max =>
      let r := xs.foldl (fun a b => (g a b).bits) idn
      pure (Array.replicate xs.size r, k == .double && Float.isNaN .double r)
    | _ => let (r, ap) := butterfly g xs; pure (Array.replicate xs.size r, ap)
  | some incl =>
    let (sk, ap) := sklansky g xs
    -- exclusive[i] is the inclusive scan at i - 1, flushed (`_float_prefix`)
    let excl := (Array.range xs.size).map fun i =>
      if i == 0 then idn else let v := sk[i - 1]!; if fz then Float.flush k v else v
    if !incl then pure (excl, ap) else
    let rs := (Array.range xs.size).map fun i => g excl[i]! xs[i]!
    pure (rs.map (·.bits), ap || rs.any (·.approx))

/-- The results of a reduction or scan over one group's slots, all of type `t` (`.int w` or
`.float k`), per slot: the value and whether it is approximate. `xs[i]`: slot `i`'s operand
(`none`: inactive lane). Poison and undef operands follow the module note. -/
def column (op : RedOp) (s : Bool) (ftz : Bool) (scan : Option Bool) (t : Ty)
    (xs : Array (Option Val)) : R (Array (Val × Bool)) := do
  let W := xs.size
  -- the operands' bits (inactive: the identity, undef and poison: 0) and the first poison and
  -- undef slots
  let idn : UInt64 ← match t with
    | .int w => pure (identInt op s w)
    | .float k => match fop op k ftz with
      | some (_, i) => pure i
      | none => throw (.unsupported "float SIMD and, or, xor")
    | _ => throw (.unsupported "SIMD reduction operand type")
  let mut bs : Array UInt64 := Array.replicate W idn
  let mut poisonAt : Option Nat := none
  let mut undefAt : Option Nat := none
  for i in [0:W] do
    match xs[i]! with
    | none => pure ()
    | some (.poison _) => poisonAt := poisonAt <|> some i
    | some (.undef _) => bs := bs.set! i 0; undefAt := undefAt <|> some i
    | some x =>
      match x, t with
      | .int w' b, .int w =>
        unless w' = w do throw (.unsupported "SIMD reduction of mixed widths")
        bs := bs.set! i b
      | .flt k' b, .float k =>
        unless k' == k do throw (.unsupported "SIMD reduction of mixed formats")
        bs := bs.set! i b
      | _, _ => throw (.unsupported "SIMD reduction operand")
  let (rs, ap) ← match t with
    | .float k => floatCol op k ftz scan bs
    | .int w =>
      let g := redInt op s w
      match scan with
      | none => pure (Array.replicate W (bs.foldl g idn), false)
      | some incl =>
        let incls := bs.foldl (fun (acc : Array UInt64) b => acc.push (g (acc.back?.getD idn) b)) #[]
        pure (if incl then incls else (Array.range W).map fun i => if i == 0 then idn else incls[i - 1]!,
          false)
    | _ => throw (.unsupported "SIMD reduction operand type")
  -- which slots depend on a poison or undef operand (`acc_sh` in Python)
  let dep (at? : Option Nat) (i : Nat) : Bool := match at?, scan with
    | none, _ => false
    | some _, none => true
    | some p, some incl => if incl then p ≤ i else p < i
  pure <| (Array.range W).map fun i =>
    let v : Val := match t with
      | .int w => .int w rs[i]!
      | .float k => .flt k rs[i]!
      | _ => .poison t
    (if dep poisonAt i then .poison t else v, ap || dep undefAt i)

/-- The scalar type of a reduction operand. -/
def leafTy : Val → Option Ty
  | .int w _ => some (.int w)
  | .flt k _ => some (.float k)
  | .poison t | .undef t => some t
  | _ => none

/-- A reduction or scan of the group whose slots hold `xs` (`none`: inactive): scalars, or
vectors reduced element by element. -/
def reduceGroup (op : RedOp) (s ftz : Bool) (scan : Option Bool) (xs : Array (Option Val)) :
    R (Array Out) := do
  let some (some v0) := xs.find? Option.isSome | throw (.unsupported "collective without lanes")
  match v0 with
  | .vec es0 =>
    let n := es0.size
    let mut cols : Array (Array (Val × Bool)) := #[]
    for e in [0:n] do
      let col ← xs.mapM fun
        | none => pure none
        | some (.vec es) => if es.size = n then pure (some es[e]!)
            else throw (.unsupported "SIMD reduction of mixed vector sizes")
        | some _ => throw (.unsupported "SIMD reduction of a vector and a scalar")
      let some t := leafTy es0[e]! | throw (.unsupported "SIMD reduction operand")
      cols := cols.push (← column op s ftz scan t col)
    pure <| (Array.range xs.size).map fun i =>
      { val := .vec (cols.map (·[i]!.1)), approx := cols.any (·[i]!.2) }
  | v =>
    let some t := leafTy v | throw (.unsupported "SIMD reduction operand")
    let col ← column op s ftz scan t xs
    pure (col.map fun (v, ap) => { val := v, approx := ap })

/-! ## simdgroup_matrix -/

/-- `(row, column)` of the first of the two elements lane `l` holds in an 8×8 fragment
(`intrinsics._frag_coords`, MLX's `BaseMMAFrag` layout); the second is the next column. -/
def fragCoords (l : Nat) : Nat × Nat :=
  let q := l / 4
  ((q &&& 4) + (l / 2) % 4, (q &&& 2) * 2 + (l % 2) * 2)

/-- The row-major index of lane `l`'s first element (`_FRAG_AT`). -/
def fragAt (l : Nat) : Nat := let (r, c) := fragCoords l; r * 8 + c

/-- The byte offsets from the pointer of the two elements lane `l` reads or writes with
`air.simdgroup_matrix_8x8_load` / `_store` (`intrinsics._simdgroup_matrix`, docs/apple-gpu.md
4.17, MEASURED): element `(r, c + k)` is at `((c + k + origin.0) · stride.0 + (r + origin.1) ·
stride.1) · esz`, the operands signed 64-bit, the extent ignored. `rest` holds the operands after
the pointer: `(extent, stride, origin)`, or `(elements_per_row, origin, transpose)` with stride
`(1, epr)`, or `(epr, 1)` with swapped origin `(origin.1, origin.0)` when transposed (so `origin`
always indexes non-transposed memory `(x, y)` while the 8x8 tile is transposed; MEASURED on M4 Pro). -/
def matOffsets (l esz : Nat) (rest : Array Val) : R (Int × Int) := do
  let s64 (x : UInt64) : Int := if x ≥ 0x8000000000000000 then (x.toNat : Int) - 2 ^ 64 else x.toNat
  let pair (v : Val) : R (Int × Int) := match v with
    | .vec #[.int _ a, .int _ b] => pure (s64 a, s64 b)
    | _ => throw (.unsupported "simdgroup_matrix address operand")
  let (st, org) : (Int × Int) × (Int × Int) ← match (rest[0]? : Option Val) with
    | some (.int _ e) =>
      let org ← pair (rest.getD 1 default)
      match (rest[2]? : Option Val) with
      | some (.int _ 0) => pure ((1, s64 e), org)
      | some (.int _ _) => pure ((s64 e, 1), (org.2, org.1))
      | _ => throw (.unsupported "simdgroup_matrix transpose operand")
    | some (.vec _) => pure (← pair (rest.getD 1 default), ← pair (rest.getD 2 default))
    | _ => throw (.unsupported "simdgroup_matrix address operands")
  let (r, c) := fragCoords l
  let off (k : Nat) : Int := (((c + k : Nat) : Int) + org.1) * st.1 + ((r : Int) + org.2) * st.2
  pure (off 0 * esz, off 1 * esz)

/-- fp32 `a * b + c` of finite operands (bit patterns), correctly rounded as `tensorops.fma32`
computes it: the product is exact in binary64, the sum is rounded to odd (TwoSum) and then to
fp32. With `tiny`, a sum whose exact value is below `2^-126` gives a zero of its sign, also
where rounding would give `2^-126` (`tensorops._tiny`; MEASURED for `simdgroup_matrix`,
docs/apple-gpu.md 4.17). -/
def fma32Fin (a b c : UInt64) (tiny : Bool := false) : UInt64 :=
  let f (x : UInt64) : _root_.Float := (Float32.ofBits x.toUInt32).toFloat
  let p := f a * f b
  let z := f c
  let s := p + z
  let bb := s - p
  let e := (p - (s - bb)) + (z - bb)
  let sb := s.toBits
  let fmin : _root_.Float := (Float32.ofBits 0x00800000).toFloat
  let below := s.abs < fmin || (s.abs == fmin && e != 0 && (e.toBits >>> 63) != (sb >>> 63))
  if tiny && below then (sb >>> 32) &&& 0x80000000 else
  let sb := if e != 0 then (if (e.toBits >>> 63) != (sb >>> 63) then sb - 1 else sb) ||| 1
    else sb
  (_root_.Float.ofBits sb).toFloat32.toBits.toUInt64

/-- `Float.fma .float ftz`'s bits, in hardware binary64 arithmetic when the operands are finite
(`fma32Fin`, a step of `simdgroup_matrix`'s chain: `tiny` with `ftz`). -/
def fmaF32 (ftz : Bool) (a b c : UInt64) : UInt64 :=
  let fin (x : UInt64) : Bool := x &&& 0x7F800000 != 0x7F800000
  if fin a && fin b && fin c then
    let fl (x : UInt64) : UInt64 := if ftz then Float.flush .float x else x
    fl (fma32Fin (fl a) (fl b) (fl c) ftz)
  else (Float.fma .float ftz a b c).bits

/-- `D = C + A·B` (row-major 8×8 bit patterns in the accumulation format `ak`), each element an
fma chain over `k` ascending from `C` (`tensorops.mma8`). -/
def mma8 (ak : FKind) (ftz : Bool) (a b c : Array UInt64) : Array UInt64 :=
  (Array.range 64).map fun ij =>
    let i := ij / 8
    let j := ij % 8
    if ak == .float then Nat.fold 8 (fun k _ acc => fmaF32 ftz a[i * 8 + k]! b[k * 8 + j]! acc) c[ij]!
    else Nat.fold 8 (fun k _ acc => (Float.fma ak ftz a[i * 8 + k]! b[k * 8 + j]! acc).bits) c[ij]!

/-- `simdgroup_matrix_8x8_multiply_accumulate` over the 32 slots `act` (operands `A, B, C`). -/
def mmaAll (rk : FKind) (ftz : Bool) (act : Array (Option (Array Val))) : R (Array Out) := do
  let opnd (l i : Nat) : R Val := match act[l]? with
    | some (some a) => match a[i]? with
      | some v => pure v
      | none => throw (.unsupported "simdgroup_matrix multiply_accumulate operands")
    | _ => throw (.unsupported "operand of an inactive lane")
  if act.any Option.isNone then
    -- a partial SIMD group: each lane keeps its C, read from inactive lanes
    return ← (Array.range SIMD).mapM fun l => do
      if (act[l]!).isNone then pure default else pure { val := ← opnd l 2, inactive := true }
  -- the accumulation format: half results round to half, every other one accumulates in fp32
  let ak : FKind := if rk == .half then .half else .float
  let fz := ftz && ak == .float
  let mut m : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0,
    Array.replicate 64 0]
  let mut poison := false
  let mut undef := false
  let mut n := 2
  for l in [0:SIMD] do
    let p0 := fragAt l
    for i in [0:3] do
      let .vec es ← opnd l i | throw (.unsupported "simdgroup_matrix operand")
      if i == 2 then n := es.size
      for e in [0:2] do
        let x ← match es[e]? with
          | some (.flt k x) =>
            if k == ak then pure x
            else if ak == .float && (k == .half || k == .bfloat) then
              pure (Float.cvtR k .float (Float.roundE .float) x)
            else throw (.unsupported s!"simdgroup_matrix of {repr k} elements into {repr rk}")
          | some (.poison _) => poison := true; pure 0
          | some (.undef _) => undef := true; pure 0
          | _ => throw (.unsupported "simdgroup_matrix operand element")
        m := m.modify i (·.set! (p0 + e) x)
  let d := mma8 ak fz m[0]! m[1]! m[2]!
  let fin (x : UInt64) : Val :=
    if poison then .poison (.float rk)
    else if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf x)
    else .flt rk x
  -- the undef lanes, shared
  let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
  pure <| (Array.range SIMD).map fun l =>
    let p0 := fragAt l
    { val := .vec ((tail.set! 0 (fin d[p0]!)).set! 1 (fin d[p0 + 1]!)), approx := undef }

/-! ## All results -/

def truthy : Val → R Bool
  | .int _ b => pure (b != 0)
  | _ => throw (.unsupported "SIMD vote on a poison or undef operand")

def index : Val → R Nat
  | .int _ b => pure b.toNat
  | _ => throw (.unsupported "SIMD shuffle with a poison or undef lane operand")

/-- All results of a collective. `act[l]` holds lane `l`'s operands, `none` for an inactive lane
(size `SIMD`). The result has one entry per lane; inactive lanes get `default`. -/
def collAll (c : Coll) (act : Array (Option (Array Val))) : R (Array Out) := do
  if let .mma rk := c.kind then return ← mmaAll rk c.ftz act
  let W := if c.quad then 4 else SIMD
  let arg (l k : Nat) : R Val :=
    match act[l]? with
    | some (some a) => match a[k]? with
      | some v => pure v
      | none => throw (.unsupported "missing collective operand")
    | _ => throw (.unsupported "operand of an inactive lane")
  let on (l : Nat) : Bool := match act[l]? with | some (some _) => true | _ => false
  let mut outs : Array Out := Array.replicate SIMD default
  for gi in [0:SIMD / W] do
    let g := gi * W
    let lanes := (List.range' g W).filter on
    match lanes with
    | [] => pure ()
    | l0 :: _ =>
    let red (op : RedOp) (s : Bool) (scan : Option Bool) : R (Array Out) := do
      let xs ← (Array.range W).mapM fun j => if on (g + j) then some <$> arg (g + j) 0 else pure none
      reduceGroup op s c.ftz scan xs
    match c.kind with
    | .sync | .mma _ => pure ()
    | .reduce op s =>
      let rs ← red op s none
      for l in lanes do outs := outs.set! l rs[l - g]!
    | .scan op s incl =>
      let rs ← red op s (some incl)
      for l in lanes do outs := outs.set! l rs[l - g]!
    | .any | .all =>
      let mut r := c.kind == .all
      for l in lanes do
        let b ← truthy (← arg l 0)
        r := if c.kind == .all then r && b else r || b
      for l in lanes do outs := outs.set! l { val := .int 1 (if r then 1 else 0) }
    | .ballot w | .activeMask w =>
      let mut bits : UInt64 := 0
      for l in lanes do
        let onBit ← if c.kind == .activeMask w then pure true else truthy (← arg l 0)
        if onBit then
          bits := bits ||| ((1 : UInt64) <<< (l - g).toUInt64)
      for l in lanes do outs := outs.set! l { val := .int w (bits &&& mask w) }
    | .isFirst =>
      for l in lanes do outs := outs.set! l { val := .int 1 (if l == l0 then 1 else 0) }
    | .broadcastFirst =>
      let v ← arg l0 0
      for l in lanes do outs := outs.set! l { val := v }
    | k =>
      for l in lanes do
        let own ← arg l 0
        let j := l - g
        -- (source lane relative to the group, read the fill operand) or keep the own value
        let src : Option (Int × Bool) ← match k with
          | .shuffle | .broadcast => do pure (some (((← index (← arg l 1)) : Int), false))
          | .shuffleDown => do
            let d ← index (← arg l 1)
            pure (if j + d < W then some (((j + d : Nat) : Int), false) else none)
          | .shuffleUp => do
            let d ← index (← arg l 1)
            pure (if d ≤ j then some (((j - d : Nat) : Int), false) else none)
          | .shuffleXor => do pure (some (((j ^^^ (← index (← arg l 1)) : Nat) : Int), false))
          | .rotateDown => do pure (some ((((j + (← index (← arg l 1))) % W : Nat) : Int), false))
          | .rotateUp => do
            pure (some ((((j + W - (← index (← arg l 1)) % W) % W : Nat) : Int), false))
          | .fillUp _ | .fillDown _ => do
            let d ← index (← arg l 2)
            let m ← match act[l]? with
              | some (some a) => if a.size > 3 then index (← arg l 3) else pure W
              | _ => pure W
            let m := if m == 0 then W else m
            let base := j / m * m
            let kk := j - base
            if k matches .fillUp _ then
              pure (if kk ≥ d then some (((base + kk - d : Nat) : Int), false)
                else some ((base : Int) + kk - d + m, true))
            else
              pure (if kk + d < m then some (((base + kk + d : Nat) : Int), false)
                else some ((base : Int) + kk + d - m, true))
          | _ => throw (.unsupported "collective kind")
        match src with
        | none => outs := outs.set! l { val := own }
        | some (si, fill) =>
          let sl := g + si.toNat
          if 0 ≤ si ∧ si < W ∧ on sl then
            outs := outs.set! l { val := ← arg sl (if fill then 1 else 0) }
          else
            let constFill := match k with | .fillUp cf | .fillDown cf => cf | _ => false
            outs := outs.set! l
              { val := ← (if fill && constFill then arg l 1 else pure own), inactive := true }
  pure outs

/-- The participating lanes' operands by lane (`collAll`'s input): `cs` holds
`(thread, (collective, operands))` of the lanes of one SIMD group. -/
def slots (cs : List (Nat × (Coll × Array Val))) : Array (Option (Array Val)) :=
  cs.foldl (fun a (j, _, v) => a.set! (j % SIMD) (some v)) (Array.replicate SIMD none)

/-- The results of the collective the lanes `cs` take part in (the first lane's operation). -/
def combine (cs : List (Nat × (Coll × Array Val))) : R (Array Out) :=
  collAll ((cs.head?.map (·.2.1)).getD default) (slots cs)

end AIRLean.Sem.Group
