import AIRLean.Prove.Exec

/-!
# Symbolic deterministic SIMD-group collectives

Models `Sem.Group.combine` (`Sem/Combine.lean`) on symbolic values (`SV`) inside `SM`:
- `simdgroup_barrier` (`.sync`);
- integer and float reductions & prefix scans (`.reduce`, `.scan` on scalars and vectors, using
  the exact butterfly / linear / Sklansky orders of `Combine.floatCol` and `Combine.column`);
- votes and masks (`.any`, `.all`, `.ballot`, `.activeMask`, `.isFirst`);
- shuffles and broadcasts (`.broadcastFirst`, `.shuffle`, `.broadcast`, `.shuffleDown`,
  `.shuffleUp`, `.shuffleXor`, `.rotateDown`, `.rotateUp`, `.fillUp`, `.fillDown`), for both
  constant and symbolic lane/delta indices with obligations ensuring every accessed source lane
  is in range and active (`Out.inactive = false`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Group

/-- `Combine.redInt` on `w`-bit DAG nodes. -/
def symRedInt (op : RedOp) (s : Bool) (w : Nat) (a b : Arg) : SM Arg :=
  match op with
  | .sum => bin .add w a b
  | .product => bin .mul w a b
  | .and => bin .and w a b
  | .or => bin .or w a b
  | .xor => bin .xor w a b
  | .min => do
    let le ← cmp (if s then .sle else .ule) w a b
    ite w le a b
  | .max => do
    let le ← cmp (if s then .sle else .ule) w b a
    ite w le a b

/-- `Combine.fop` on `k.bits`-bit float DAG nodes. -/
def symFop (op : RedOp) (k : FKind) (ftz : Bool) : Option ((Arg → Arg → SM Arg) × UInt64) :=
  let fz := ftz && (k == .float || k == .bfloat)
  match op with
  | .sum => some (fun a b => opq (.fbin .add k ftz) a b, Float.signBit k)
  | .product => some (fun a b => opq (.fbin .mul k ftz) a b, Float.one k)
  | .min => some (fun a b => opq (.fpick false fz k) a b, Float.qnan k)
  | .max => some (fun a b => opq (.fpick true fz k) a b, Float.qnan k)
  | _ => none

/-- `Combine.sklansky` on `Arg` arrays (explicit step count for clean structural induction). -/
def symSklanskyStep (g : Arg → Arg → SM Arg) (d : Nat) (v : Array Arg) : SM (Array Arg) :=
  (List.range v.size).foldlM (fun acc i => do
    if (i / d) % 2 == 1 then
      let r ← g acc[i / (2 * d) * (2 * d) + d - 1]! acc[i]!
      pure (acc.set! i r)
    else pure acc) v

def symSklanskyLoop (g : Arg → Arg → SM Arg) : Nat → Nat → Array Arg → SM (Array Arg)
  | 0, _, v => pure v
  | fuel + 1, d, v => do
    if d ≥ v.size then pure v
    else symSklanskyLoop g fuel (2 * d) (← symSklanskyStep g d v)

def symSklansky (g : Arg → Arg → SM Arg) (xs : Array Arg) : SM (Array Arg) :=
  symSklanskyLoop g xs.size 1 xs

/-- `Combine.butterfly` on `Arg` arrays. -/
def symButterflyStep (g : Arg → Arg → SM Arg) (d : Nat) (v : Array Arg) : SM (Array Arg) :=
  (List.range v.size).foldlM (fun w i => do
    let r ← g v[i]! v[i ^^^ d]!
    pure (w.set! i r)) v

def symButterflyLoop (g : Arg → Arg → SM Arg) : Nat → Nat → Array Arg → SM Arg
  | 0, _, v => pure v[0]!
  | fuel + 1, d, v => do
    if d ≥ v.size then pure v[0]!
    else symButterflyLoop g fuel (2 * d) (← symButterflyStep g d v)

def symButterfly (g : Arg → Arg → SM Arg) (xs : Array Arg) : SM Arg :=
  symButterflyLoop g xs.size 1 xs

/-- Symbolic `Combine.floatCol` over `W` slots (`k ≠ .double`). -/
def symFloatCol (op : RedOp) (k : FKind) (ftz : Bool) (scan : Option Bool) (xs : Array Arg) :
    SM (Array Arg) := do
  if k == .double then unsup "double SIMD collective"
  let some (g, idn) := symFop op k ftz | unsup "float SIMD and, or, xor"
  let fz := ftz && (k == .float || k == .bfloat)
  match scan with
  | none =>
    match op with
    | .min | .max =>
      let r ← xs.toList.foldlM g (.imm idn.toNat)
      pure (Array.replicate xs.size r)
    | _ =>
      let r ← symButterfly g xs
      pure (Array.replicate xs.size r)
  | some incl =>
    let sk ← symSklansky g xs
    let excl ← (List.range xs.size).mapM fun i => do
      if i == 0 then pure (.imm idn.toNat)
      else
        let v := sk[i - 1]!
        if fz then opq (.fflush k) v else pure v
    let exclA := excl.toArray
    if !incl then pure exclA
    else
      let rs ← (List.range xs.size).mapM fun i => g exclA[i]! xs[i]!
      pure rs.toArray

/-- Symbolic `Combine.column` on one scalar column of width `W`. -/
def symColumn (op : RedOp) (s ftz : Bool) (scan : Option Bool) (t : Ty)
    (xs : Array (Option SV)) : SM (Array SV) := do
  let W := xs.size
  match t with
  | .int w =>
    unless okW w do unsup "SIMD reduction integer width"
    let idn := identInt op s w
    let bs ← xs.toList.mapM fun
      | none => pure (.imm idn.toNat)
      | some (.int w' a) => do
        unless w' == w do unsup "SIMD reduction of mixed widths"
        pure a
      | some _ => unsup "SIMD reduction operand"
    let g := symRedInt op s w
    let rs ← match scan with
      | none => do
        let r ← bs.foldlM g (.imm idn.toNat)
        pure (Array.replicate W r)
      | some incl => do
        let incls ← bs.foldlM (fun (acc : Array Arg) b => do
          let prev := acc.back?.getD (.imm idn.toNat)
          pure (acc.push (← g prev b))) #[]
        if incl then pure incls
        else pure ((Array.range W).map fun i => if i == 0 then .imm idn.toNat else incls[i - 1]!)
    pure (rs.map (.int w))
  | .float k =>
    if k == .double then unsup "double SIMD reduction"
    let some (_, idn) := symFop op k ftz | unsup "float SIMD and, or, xor"
    let bs ← xs.toList.mapM fun
      | none => pure (.imm idn.toNat)
      | some (.flt k' a) => do
        unless k' == k do unsup "SIMD reduction of mixed formats"
        pure a
      | some _ => unsup "SIMD reduction operand"
    let rs ← symFloatCol op k ftz scan bs.toArray
    pure (rs.map (.flt k))
  | _ => unsup "SIMD reduction operand type"

def svLeafTy : SV → Option Ty
  | .int w _ => some (.int w)
  | .flt k _ => some (.float k)
  | _ => none

/-- Symbolic `Combine.reduceGroup`: scalars or element-by-element vectors. -/
def symReduceGroup (op : RedOp) (s ftz : Bool) (scan : Option Bool) (xs : Array (Option SV)) :
    SM (Array SV) := do
  let some (some v0) := xs.find? Option.isSome | unsup "collective without lanes"
  match v0 with
  | .vec es0 =>
    let n := es0.length
    unless n > 0 do unsup "empty vector SIMD reduction"
    let cols ← (List.range n).mapM fun e => do
      let col ← xs.toList.mapM fun
        | none => pure none
        | some (.vec es) =>
          if es.length == n then pure (some es[e]!)
          else unsup "SIMD reduction of mixed vector sizes"
        | some _ => unsup "SIMD reduction of a vector and a scalar"
      let some t := svLeafTy es0[e]! | unsup "SIMD reduction vector element"
      symColumn op s ftz scan t col.toArray
    pure ((Array.range xs.size).map fun i => .vec (cols.map (·[i]!)))
  | v =>
    let some t := svLeafTy v | unsup "SIMD reduction operand"
    symColumn op s ftz scan t xs

/-- Select the value for relative lane `target` (64-bit) from `alanes` (non-empty list of active
absolute lane indices in group `g`), given `valOf`. Also returns a 1-bit predicate asserting
`target` hits one of `alanes`. -/
def selectActiveLane (g : Nat) (target : Arg) (alanes : List Nat) (valOf : Nat → SM SV) :
    SM (SV × Arg) := do
  match alanes with
  | [] => unsup "collective without active lanes"
  | l0 :: rest =>
    let hit0 ← eqN 64 target (.imm (l0 - g))
    let acc0 ← valOf l0
    rest.foldlM (fun (acc, hit) l => do
      let eq ← eqN 64 target (.imm (l - g))
      let hit' ← liftD (·.or1 hit eq)
      let acc' ← iteSV eq (← valOf l) acc
      pure (acc', hit')) (acc0, hit0)

/-- Zero-extend `a` from `iw` bits (with `iw ≤ 64`) to 64 bits. -/
def zextTo64 (iw : Nat) (a : Arg) : SM Arg :=
  if iw < 64 then zext iw 64 a else pure a

/-- Constant subgroup modulo for `simd_shuffle_and_fill_*`, defaulting to `W`. -/
def fillModulo (act : Array (Option (Array SV))) (W l : Nat) : SM Nat :=
  match act[l]? with
  | some (some a) =>
    if a.size > 3 then
      match a[3]! with
      | .int mw (.imm mv) =>
        if okW mw && mv < 2 ^ mw then pure mv else unsup "SIMD shuffle_and_fill modulo"
      | _ => unsup "SIMD shuffle_and_fill non-constant modulo"
    else pure W
  | _ => pure W

/-- Result value for one lane of a symbolic shuffle/broadcast/rotate/fill collective. -/
def symCollShuffleLane (c : Coll) (act : Array (Option (Array SV))) (g W : Nat)
    (alanes : List Nat) (own : SV) (l : Nat) : SM SV := do
  let on (l : Nat) : Bool := (act[l]?.getD none).isSome
  let arg (l k : Nat) : SM SV :=
    match act[l]? with
    | some (some a) =>
      match a[k]? with
      | some v => pure v
      | none => unsup "missing collective operand"
    | _ => unsup "operand of an inactive lane"
  let j := l - g
  match c.kind with
    | .shuffle | .broadcast => do
      let .int iw ia ← arg l 1 | unsup "SIMD shuffle lane operand"
      unless okW iw do unsup "SIMD shuffle lane width"
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup "SIMD shuffle lane imm"
        if d < W && on (g + d) then arg (g + d) 0
        else unsup "SIMD shuffle reads inactive or out-of-range lane"
      | _ =>
        let idx64 ← zextTo64 iw ia
        let (v, hit) ← selectActiveLane g idx64 alanes (fun sl => arg sl 0)
        oblige hit "SIMD shuffle reads inactive or out-of-range lane"
        pure v
    | .shuffleXor => do
      let .int iw ia ← arg l 1 | unsup "SIMD shuffle_xor mask operand"
      unless okW iw do unsup "SIMD shuffle_xor mask width"
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup "SIMD shuffle_xor mask imm"
        let si := j ^^^ d
        if si < W && on (g + si) then arg (g + si) 0
        else unsup "SIMD shuffle_xor reads inactive or out-of-range lane"
      | _ =>
        let idx64 ← zextTo64 iw ia
        let target ← bin .xor 64 (.imm j) idx64
        let (v, hit) ← selectActiveLane g target alanes (fun sl => arg sl 0)
        oblige hit "SIMD shuffle_xor reads inactive or out-of-range lane"
        pure v
    | .shuffleDown => do
      let .int iw ia ← arg l 1 | unsup "SIMD shuffle_down delta operand"
      unless okW iw do unsup "SIMD shuffle_down delta width"
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup "SIMD shuffle_down delta imm"
        if j + d < W then
          if on (g + j + d) then arg (g + j + d) 0
          else unsup "SIMD shuffle_down reads inactive lane"
        else pure own
      | _ =>
        let idx64 ← zextTo64 iw ia
        let inR ← cmp .ult 64 idx64 (.imm (W - j))
        let target ← bin .add 64 (.imm j) idx64
        let (v, hit) ← selectActiveLane g target alanes (fun sl => arg sl 0)
        oblige (← liftD (·.imp inR hit)) "SIMD shuffle_down reads inactive lane"
        iteSV inR v own
    | .shuffleUp => do
      let .int iw ia ← arg l 1 | unsup "SIMD shuffle_up delta operand"
      unless okW iw do unsup "SIMD shuffle_up delta width"
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup "SIMD shuffle_up delta imm"
        if d ≤ j then
          if on (g + (j - d)) then arg (g + (j - d)) 0
          else unsup "SIMD shuffle_up reads inactive lane"
        else pure own
      | _ =>
        let idx64 ← zextTo64 iw ia
        let inR ← cmp .ule 64 idx64 (.imm j)
        let target ← bin .sub 64 (.imm j) idx64
        let (v, hit) ← selectActiveLane g target alanes (fun sl => arg sl 0)
        oblige (← liftD (·.imp inR hit)) "SIMD shuffle_up reads inactive lane"
        iteSV inR v own
    | .rotateDown => do
      let .int iw ia ← arg l 1 | unsup "SIMD rotate_down delta operand"
      unless okW iw do unsup "SIMD rotate_down delta width"
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup "SIMD rotate_down delta imm"
        let si := (j + d) % W
        if on (g + si) then arg (g + si) 0
        else unsup "SIMD rotate_down reads inactive lane"
      | _ =>
        let idx64 ← zextTo64 iw ia
        let rem ← bin .urem 64 idx64 (.imm W)
        let sum ← bin .add 64 (.imm j) rem
        let target ← bin .urem 64 sum (.imm W)
        let (v, hit) ← selectActiveLane g target alanes (fun sl => arg sl 0)
        oblige hit "SIMD rotate_down reads inactive lane"
        pure v
    | .rotateUp => do
      let .int iw ia ← arg l 1 | unsup "SIMD rotate_up delta operand"
      unless okW iw do unsup "SIMD rotate_up delta width"
      match ia with
      | .imm d =>
        unless d < 2 ^ iw do unsup "SIMD rotate_up delta imm"
        let si := (j + W - d % W) % W
        if on (g + si) then arg (g + si) 0
        else unsup "SIMD rotate_up reads inactive lane"
      | _ =>
        let idx64 ← zextTo64 iw ia
        let rem ← bin .urem 64 idx64 (.imm W)
        let diff ← bin .sub 64 (.imm (j + W)) rem
        let target ← bin .urem 64 diff (.imm W)
        let (v, hit) ← selectActiveLane g target alanes (fun sl => arg sl 0)
        oblige hit "SIMD rotate_up reads inactive lane"
        pure v
    | .fillUp _ | .fillDown _ => do
      let .int iw (.imm d) ← arg l 2 | unsup "SIMD shuffle_and_fill non-constant delta"
      unless okW iw && d < 2 ^ iw do unsup "SIMD shuffle_and_fill delta"
      let m ← fillModulo act W l
      let m := if m == 0 then W else m
      let base := j / m * m
      let kk := j - base
      let (si, fill) : Int × Bool :=
        if c.kind matches .fillUp _ then
          if kk ≥ d then (((base + kk - d : Nat) : Int), false)
          else ((base : Int) + kk - d + m, true)
        else
          if kk + d < m then (((base + kk + d : Nat) : Int), false)
          else ((base : Int) + kk + d - m, true)
      if 0 ≤ si && si < W && on (g + si.toNat) then
        arg (g + si.toNat) (if fill then 1 else 0)
      else unsup "SIMD shuffle_and_fill reads inactive or out-of-range lane"
    | _ => unsup "collective kind"

/-- One lane step of a symbolic shuffle/broadcast/rotate/fill collective. -/
def symCollShuffleStep (c : Coll) (act : Array (Option (Array SV))) (g W : Nat)
    (alanes : List Nat) (outs : Array SV) (l : Nat) : SM (Array SV) := do
  let arg (l k : Nat) : SM SV :=
    match act[l]? with
    | some (some a) =>
      match a[k]? with
      | some v => pure v
      | none => unsup "missing collective operand"
    | _ => unsup "operand of an inactive lane"
  let own ← arg l 0
  let res ← symCollShuffleLane c act g W alanes own l
  pure (outs.set! l res)

/-- Symbolic `Combine.collAll` on one sub-group starting at lane `g` of width `W`. -/
def symCollSubgroup (c : Coll) (act : Array (Option (Array SV))) (g W : Nat)
    (outs : Array SV) : SM (Array SV) := do
  let on (l : Nat) : Bool := (act[l]?.getD none).isSome
  let arg (l k : Nat) : SM SV :=
    match act[l]? with
    | some (some a) =>
      match a[k]? with
      | some v => pure v
      | none => unsup "missing collective operand"
    | _ => unsup "operand of an inactive lane"
  let alanes := (List.range' g W).filter on
  match alanes with
  | [] => pure outs
  | l0 :: _ =>
    match c.kind with
    | .sync => pure outs
    | .mma _ => unsup "simdgroup_matrix multiply_accumulate"
    | .reduce op s =>
      let xs ← (List.range W).mapM fun j => if on (g + j) then some <$> arg (g + j) 0 else pure none
      let rs ← symReduceGroup op s c.ftz none xs.toArray
      pure (alanes.foldl (fun o l => o.set! l rs[l - g]!) outs)
    | .scan op s incl =>
      let xs ← (List.range W).mapM fun j => if on (g + j) then some <$> arg (g + j) 0 else pure none
      let rs ← symReduceGroup op s c.ftz (some incl) xs.toArray
      pure (alanes.foldl (fun o l => o.set! l rs[l - g]!) outs)
    | .any | .all =>
      let isAll := c.kind == .all
      let r ← alanes.foldlM (fun acc l => do
        let .int w x ← arg l 0 | unsup "SIMD vote operand"
        unless okW w do unsup "SIMD vote width"
        let b ← not1 (← eqN w x (.imm 0))
        if isAll then and1 acc b else liftD (·.or1 acc b)) (.imm (if isAll then 1 else 0))
      pure (alanes.foldl (fun o l => o.set! l (.int 1 r)) outs)
    | .ballot w | .activeMask w =>
      unless okW w do unsup "SIMD ballot width"
      let isMask := c.kind == .activeMask w
      let bits ← alanes.foldlM (fun acc l => do
        let bit := ((1 : Nat) <<< (l - g)) % 2 ^ w
        if isMask then
          bin .or w acc (.imm bit)
        else
          let .int aw x ← arg l 0 | unsup "SIMD ballot operand"
          unless okW aw do unsup "SIMD ballot operand width"
          let b ← not1 (← eqN aw x (.imm 0))
          let withBit ← bin .or w acc (.imm bit)
          ite w b withBit acc) (.imm 0)
      pure (alanes.foldl (fun o l => o.set! l (.int w bits)) outs)
    | .isFirst =>
      pure (alanes.foldl (fun o l => o.set! l (.int 1 (.imm (if l == l0 then 1 else 0)))) outs)
    | .broadcastFirst =>
      let v ← arg l0 0
      pure (alanes.foldl (fun o l => o.set! l v) outs)
    | _ => alanes.foldlM (symCollShuffleStep c act g W alanes) outs

/-- One FMA step of `Combine.mma8` on `Arg`s in accumulation format `ak` (`half` or `float`).
Passes the module's `ftz` flag to `Opq.fma` (which is a no-op on `half` in `Sem.Float.fma`) so
`simdgroup_half8x8` MMA builds the exact same DAG nodes as scalar `fma(half, half, half)`. -/
def symMmaFma (ak : FKind) (ftz : Bool) (a b c : Arg) : SM Arg :=
  if ak == .float then opq (.mmaFma32 ftz) a b c
  else opq (.fma ak ftz) a b c

/-- Convert one fragment element `SV` into accumulation format `ak` (`half` or `float`). -/
def symMmaElem (rk ak : FKind) (v : SV) : SM Arg :=
  match v with
  | .flt k x =>
    if k == ak then pure x
    else if ak == .float && (k == .half || k == .bfloat) then opq (.mmaCvtF32 k) x
    else unsup s!"simdgroup_matrix of {repr k} elements into {repr rk}"
  | _ => unsup "simdgroup_matrix operand element"

/-- Symbolic `Combine.mmaAll` over all 32 active lanes (operands `A, B, C`). -/
def symMmaAll (rk : FKind) (ftz : Bool) (act : Array (Option (Array SV))) : SM (Array SV) := do
  unless act.size == SIMD do unsup "SIMD lane array size"
  if rk == .double then unsup "double simdgroup_matrix"
  if act.any Option.isNone then unsup "simdgroup_matrix partial SIMD group"
  let ak : FKind := if rk == .half then .half else .float
  let initM : Array (Array Arg) := #[Array.replicate 64 (.imm 0), Array.replicate 64 (.imm 0),
    Array.replicate 64 (.imm 0)]
  let (m, n) ← (List.range SIMD).foldlM (fun (m, n) l => do
    let p0 := fragAt l
    ([0, 1, 2] : List Nat).foldlM (fun (m, n) i => do
      let v ← match act[l]? with
        | some (some a) =>
          match a[i]? with
          | some v => pure v
          | none => unsup "simdgroup_matrix multiply_accumulate operands"
        | _ => unsup "operand of an inactive lane"
      let .vec es := v | unsup "simdgroup_matrix operand"
      let n := if i == 2 then es.length else n
      let m ← ([0, 1] : List Nat).foldlM (fun m e => do
        match es[e]? with
        | some sv =>
          let x ← symMmaElem rk ak sv
          pure (m.modify i (·.set! (p0 + e) x))
        | none => unsup "simdgroup_matrix operand element") m
      pure (m, n)) (m, n)) (initM, 2)
  let d ← (List.range 64).mapM fun ij => do
    let i := ij / 8
    let j := ij % 8
    (List.range 8).foldlM (fun acc k =>
      symMmaFma ak ftz m[0]![i * 8 + k]! m[1]![k * 8 + j]! acc) m[2]![ij]!
  let d' ← if rk == .bfloat then d.mapM (fun x => opq .mmaCvtBf x) else pure d
  let dArr := d'.toArray
  let pad := List.replicate (max n 2 - 2) SV.unset
  pure <| (Array.range SIMD).map fun l =>
    let p0 := fragAt l
    .vec (.flt rk dArr[p0]! :: .flt rk dArr[p0 + 1]! :: pad)

/-- Symbolic `Combine.collAll` across all 32 lanes of a SIMD group. -/
def symCombine (c : Coll) (act : Array (Option (Array SV))) : SM (Array SV) := do
  unless act.size == SIMD do unsup "SIMD lane array size"
  if let .mma rk := c.kind then return ← symMmaAll rk c.ftz act
  let W := if c.quad then 4 else SIMD
  (List.range (SIMD / W)).foldlM (fun outs gi =>
    symCollSubgroup c act (gi * W) W outs) (Array.replicate SIMD .unset)

end AIRLean.Prove
