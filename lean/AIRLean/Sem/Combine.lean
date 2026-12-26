import AIRLean.Sem.Float

/-!
# SIMD-group collectives

Bit-exact integer and Apple-Silicon float reductions, scans, votes, shuffles, fills, and
`simdgroup_matrix_8x8_multiply_accumulate` (`Group.combine`).
-/

namespace AIRLean.Sem.Group
open AIRLean.IR AIRLean.Sem

def SIMD : Nat := 32

inductive RedOp where
  | sum | product | min | max | and | or | xor
  deriving Repr, DecidableEq, Inhabited

inductive CollKind where
  | reduce (op : RedOp) (signed : Bool)
  | scan (op : RedOp) (signed : Bool) (inclusive : Bool)
  | any | all
  | ballot (w : Nat) | activeMask (w : Nat) | isFirst
  | shuffle | broadcast | shuffleDown | shuffleUp | shuffleXor | rotateDown | rotateUp
  | broadcastFirst
  | fillUp (constFill : Bool) | fillDown (constFill : Bool)
  | sync | mma (k : FKind)
  deriving Repr, DecidableEq, Inhabited

structure Coll where
  kind : CollKind
  quad : Bool := false
  ftz : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure Out where
  val : Val
  inactive : Bool := false
  approx : Bool := false
  deriving Repr, Inhabited

/-! ## Reductions and scans -/

@[inline] def le (s : Bool) (w : Nat) (a b : UInt64) : Bool :=
  if s then let sb := (1 : UInt64) <<< (w - 1).toUInt64; (a ^^^ sb) ≤ (b ^^^ sb) else a ≤ b

def redInt (op : RedOp) (s : Bool) (w : Nat) (a b : UInt64) : UInt64 :=
  match op with
  | .sum => (a + b) &&& mask w | .product => (a * b) &&& mask w
  | .and => a &&& b | .or => a ||| b | .xor => a ^^^ b
  | .min => if le s w a b then a else b | .max => if le s w b a then a else b

def identInt (op : RedOp) (s : Bool) (w : Nat) : UInt64 :=
  match op with
  | .sum | .or | .xor => 0 | .product => 1 | .and => mask w
  | .min => if s then mask w >>> 1 else mask w
  | .max => if s then (1 : UInt64) <<< (w - 1).toUInt64 else 0

def fpick (isMax fz : Bool) (k : FKind) (a b : UInt64) : UInt64 :=
  if Float.isNaN k a then (if Float.isNaN k b then Float.qnan k else b)
  else if Float.isNaN k b then a
  else
    let x := Float.key k (if fz then Float.flush k a else a)
    let y := Float.key k (if fz then Float.flush k b else b)
    if (if isMax then x < y else y < x) then b else a

def fop (op : RedOp) (k : FKind) (ftz : Bool) : Option ((UInt64 → UInt64 → Float.FRes) × UInt64) :=
  let fz := ftz && (k == .float || k == .bfloat)
  match op with
  | .sum => some (Float.binop .add k ftz, Float.signBit k)
  | .product => some (Float.binop .mul k ftz, Float.one k)
  | .min | .max => some (fun a b => ⟨fpick (op == .max) fz k a b,
      k == .double && Float.isNaN .double a && Float.isNaN .double b⟩, Float.qnan k)
  | _ => none

def sklansky (g : UInt64 → UInt64 → Float.FRes) (xs : Array UInt64) : Array UInt64 × Bool := Id.run do
  let n := xs.size; let mut v := xs; let mut ap := false; let mut d := 1
  for _ in [0:n] do
    if d ≥ n then break
    for i in [0:n] do
      if (i / d) % 2 == 1 then
        let r := g v[i / (2 * d) * (2 * d) + d - 1]! v[i]!
        v := v.set! i r.bits; ap := ap || r.approx
    d := 2 * d
  (v, ap)

def butterfly (g : UInt64 → UInt64 → Float.FRes) (xs : Array UInt64) : UInt64 × Bool := Id.run do
  let n := xs.size; let mut v := xs; let mut ap := false; let mut d := 1
  for _ in [0:n] do
    if d ≥ n then break
    let mut w := v
    for i in [0:n] do
      let r := g v[i]! v[i ^^^ d]!; w := w.set! i r.bits; ap := ap || r.approx
    v := w; d := 2 * d
  (v[0]!, ap)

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
    let excl := (Array.range xs.size).map fun i =>
      if i == 0 then idn else let v := sk[i - 1]!; if fz then Float.flush k v else v
    if !incl then pure (excl, ap) else
    let rs := (Array.range xs.size).map fun i => g excl[i]! xs[i]!
    pure (rs.map (·.bits), ap || rs.any (·.approx))

def column (op : RedOp) (s ftz : Bool) (scan : Option Bool) (t : Ty) (xs : Array (Option Val)) :
    R (Array (Val × Bool)) := do
  let W := xs.size
  let idn : UInt64 ← match t with
    | .int w => pure (identInt op s w)
    | .float k => match fop op k ftz with
      | some (_, i) => pure i | none => throw (.unsupported "float SIMD and, or, xor")
    | _ => throw (.unsupported "SIMD reduction operand type")
  let mut bs : Array UInt64 := Array.replicate W idn
  let mut poisonAt : Option Nat := none; let mut undefAt : Option Nat := none
  for i in [0:W] do
    match xs[i]! with
    | none => pure ()
    | some (.poison _) => poisonAt := poisonAt <|> some i
    | some (.undef _) => bs := bs.set! i 0; undefAt := undefAt <|> some i
    | some x => match x, t with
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
        pure (if incl then incls else (Array.range W).map fun i => if i == 0 then idn else incls[i - 1]!, false)
    | _ => throw (.unsupported "SIMD reduction operand type")
  let dep (at? : Option Nat) (i : Nat) : Bool := match at?, scan with
    | none, _ => false | some _, none => true | some p, some incl => if incl then p ≤ i else p < i
  pure <| (Array.range W).map fun i =>
    let v : Val := match t with | .int w => .int w rs[i]! | .float k => .flt k rs[i]! | _ => .poison t
    (if dep poisonAt i then .poison t else v, ap || dep undefAt i)

def leafTy : Val → Option Ty
  | .int w _ => some (.int w) | .flt k _ => some (.float k) | .poison t | .undef t => some t | _ => none

def reduceGroup (op : RedOp) (s ftz : Bool) (scan : Option Bool) (xs : Array (Option Val)) :
    R (Array Out) := do
  let some (some v0) := xs.find? Option.isSome | throw (.unsupported "collective without lanes")
  match v0 with
  | .vec es0 =>
    let n := es0.size; let mut cols : Array (Array (Val × Bool)) := #[]
    for e in [0:n] do
      let col ← xs.mapM fun
        | none => pure none
        | some (.vec es) => if es.size = n then pure (some es[e]!)
            else throw (.unsupported "SIMD reduction of mixed vector sizes")
        | some _ => throw (.unsupported "SIMD reduction of a vector and a scalar")
      let some t := leafTy es0[e]! | throw (.unsupported "SIMD reduction operand")
      cols := cols.push (← column op s ftz scan t col)
    pure <| (Array.range xs.size).map fun i => { val := .vec (cols.map (·[i]!.1)), approx := cols.any (·[i]!.2) }
  | v =>
    let some t := leafTy v | throw (.unsupported "SIMD reduction operand")
    pure ((← column op s ftz scan t xs).map fun (v, ap) => { val := v, approx := ap })

/-! ## simdgroup_matrix -/

def fragCoords (l : Nat) : Nat × Nat :=
  let q := l / 4; ((q &&& 4) + (l / 2) % 4, (q &&& 2) * 2 + (l % 2) * 2)

def fragAt (l : Nat) : Nat := let (r, c) := fragCoords l; r * 8 + c

def matOffsets (l esz : Nat) (rest : Array Val) : R (Int × Int) := do
  let s64 (x : UInt64) : Int := if x ≥ 0x8000000000000000 then (x.toNat : Int) - 2 ^ 64 else x.toNat
  let pair : Val → R (Int × Int)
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

def fma32Fin (a b c : UInt64) (tiny : Bool := false) : UInt64 :=
  let f (x : UInt64) : _root_.Float := (Float32.ofBits x.toUInt32).toFloat
  let p := f a * f b; let z := f c; let s := p + z; let bb := s - p
  let e := (p - (s - bb)) + (z - bb); let sb := s.toBits
  let fmin : _root_.Float := (Float32.ofBits 0x00800000).toFloat
  if tiny && (s.abs < fmin || (s.abs == fmin && e != 0 && (e.toBits >>> 63) != (sb >>> 63))) then
    (sb >>> 32) &&& 0x80000000
  else
    let sb := if e != 0 then (if (e.toBits >>> 63) != (sb >>> 63) then sb - 1 else sb) ||| 1 else sb
    (_root_.Float.ofBits sb).toFloat32.toBits.toUInt64

def fmaF32 (ftz : Bool) (a b c : UInt64) : UInt64 :=
  let fin (x : UInt64) : Bool := x &&& 0x7F800000 != 0x7F800000
  if fin a && fin b && fin c then
    let fl (x : UInt64) : UInt64 := if ftz then Float.flush .float x else x
    fl (fma32Fin (fl a) (fl b) (fl c) ftz)
  else (Float.fma .float ftz a b c).bits

def mma8 (ak : FKind) (ftz : Bool) (a b c : Array UInt64) : Array UInt64 :=
  (Array.range 64).map fun ij =>
    let i := ij / 8; let j := ij % 8
    if ak == .float then Nat.fold 8 (fun k _ acc => fmaF32 ftz a[i * 8 + k]! b[k * 8 + j]! acc) c[ij]!
    else Nat.fold 8 (fun k _ acc => (Float.fma ak ftz a[i * 8 + k]! b[k * 8 + j]! acc).bits) c[ij]!

def mmaAll (rk : FKind) (ftz : Bool) (act : Array (Option (Array Val))) : R (Array Out) := do
  let opnd (l i : Nat) : R Val := match act[l]? with
    | some (some a) => match a[i]? with
      | some v => pure v | none => throw (.unsupported "simdgroup_matrix multiply_accumulate operands")
    | _ => throw (.unsupported "operand of an inactive lane")
  if act.any Option.isNone then
    return ← (Array.range SIMD).mapM fun l =>
      if (act[l]!).isNone then pure default else return { val := ← opnd l 2, inactive := true }
  let ak : FKind := if rk == .half then .half else .float; let fz := ftz && ak == .float
  let mut m : Array (Array UInt64) := #[Array.replicate 64 0, Array.replicate 64 0, Array.replicate 64 0]
  let mut poison := false; let mut undef := false; let mut n := 2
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
    else if rk == .bfloat then .flt rk (Float.cvtR .float .bfloat Float.roundBf x) else .flt rk x
  let tail : Array Val := Array.replicate (max n 2) (.undef (.float rk))
  pure <| (Array.range SIMD).map fun l =>
    let p0 := fragAt l
    { val := .vec ((tail.set! 0 (fin d[p0]!)).set! 1 (fin d[p0 + 1]!)), approx := undef }

/-! ## All results -/

def truthy : Val → R Bool
  | .int _ b => pure (b != 0) | _ => throw (.unsupported "SIMD vote on a poison or undef operand")

def index : Val → R Nat
  | .int _ b => pure b.toNat | _ => throw (.unsupported "SIMD shuffle with a poison or undef lane operand")

abbrev shuffleLaneTarget (k : CollKind) (W j d : Nat) : Option (Int × Bool) :=
  match k with
  | .shuffle | .broadcast => some ((d : Int), false)
  | .shuffleDown => if j + d < W then some (((j + d : Nat) : Int), false) else none
  | .shuffleUp => if d ≤ j then some (((j - d : Nat) : Int), false) else none
  | .shuffleXor => some (((j ^^^ d : Nat) : Int), false)
  | .rotateDown => some ((((j + d) % W : Nat) : Int), false)
  | .rotateUp => some ((((j + W - d % W) % W : Nat) : Int), false)
  | _ => none

abbrev fillLaneTarget (isUp : Bool) (W j d mRaw : Nat) : Int × Bool :=
  let m := if mRaw == 0 then W else mRaw; let base := j / m * m; let kk := j - base
  if isUp then if kk ≥ d then (((base + kk - d : Nat) : Int), false) else ((base : Int) + kk - d + m, true)
  else if kk + d < m then (((base + kk + d : Nat) : Int), false) else ((base : Int) + kk + d - m, true)

def collAll (c : Coll) (act : Array (Option (Array Val))) : R (Array Out) := do
  if let .mma rk := c.kind then return ← mmaAll rk c.ftz act
  let W := if c.quad then 4 else SIMD
  let arg (l k : Nat) : R Val := match act[l]? with
    | some (some a) => match a[k]? with | some v => pure v | none => throw (.unsupported "missing collective operand")
    | _ => throw (.unsupported "operand of an inactive lane")
  let on (l : Nat) : Bool := match act[l]? with | some (some _) => true | _ => false
  let mut outs : Array Out := Array.replicate SIMD default
  for gi in [0:SIMD / W] do
    let g := gi * W; let lanes := (List.range' g W).filter on
    match lanes with
    | [] => pure ()
    | l0 :: _ =>
    let red (op : RedOp) (s : Bool) (scan : Option Bool) : R (Array Out) := do
      let xs ← (Array.range W).mapM fun j => if on (g + j) then some <$> arg (g + j) 0 else pure none
      reduceGroup op s c.ftz scan xs
    match c.kind with
    | .sync | .mma _ => pure ()
    | .reduce op s => let rs ← red op s none; for l in lanes do outs := outs.set! l rs[l - g]!
    | .scan op s incl => let rs ← red op s (some incl); for l in lanes do outs := outs.set! l rs[l - g]!
    | .any | .all =>
      let mut r := c.kind == .all
      for l in lanes do let b ← truthy (← arg l 0); r := if c.kind == .all then r && b else r || b
      for l in lanes do outs := outs.set! l { val := .int 1 (if r then 1 else 0) }
    | .ballot w | .activeMask w =>
      let mut bits : UInt64 := 0
      for l in lanes do
        if (← if c.kind == .activeMask w then pure true else truthy (← arg l 0)) then
          bits := bits ||| ((1 : UInt64) <<< (l - g).toUInt64)
      for l in lanes do outs := outs.set! l { val := .int w (bits &&& mask w) }
    | .isFirst => for l in lanes do outs := outs.set! l { val := .int 1 (if l == l0 then 1 else 0) }
    | .broadcastFirst => let v ← arg l0 0; for l in lanes do outs := outs.set! l { val := v }
    | k =>
      for l in lanes do
        let own ← arg l 0; let j := l - g
        let src : Option (Int × Bool) ← match k with
          | .shuffle | .broadcast | .shuffleDown | .shuffleUp | .shuffleXor | .rotateDown | .rotateUp =>
            pure (shuffleLaneTarget k W j (← index (← arg l 1)))
          | .fillUp _ | .fillDown _ =>
            let d ← index (← arg l 2)
            let m ← match act[l]? with
              | some (some a) => if a.size > 3 then index (← arg l 3) else pure W | _ => pure W
            pure (some (fillLaneTarget (k matches .fillUp _) W j d m))
          | _ => throw (.unsupported "collective kind")
        match src with
        | none => outs := outs.set! l { val := own }
        | some (si, fill) =>
          let sl := g + si.toNat
          if 0 ≤ si ∧ si < W ∧ on sl then outs := outs.set! l { val := ← arg sl (if fill then 1 else 0) }
          else
            let constFill := match k with | .fillUp cf | .fillDown cf => cf | _ => false
            outs := outs.set! l { val := ← (if fill && constFill then arg l 1 else pure own), inactive := true }
  pure outs

def slots (cs : List (Nat × (Coll × Array Val))) : Array (Option (Array Val)) :=
  cs.foldl (fun a (j, _, v) => a.set! (j % SIMD) (some v)) (Array.replicate SIMD none)

def combine (cs : List (Nat × (Coll × Array Val))) : R (Array Out) :=
  collAll ((cs.head?.map (·.2.1)).getD default) (slots cs)

end AIRLean.Sem.Group
