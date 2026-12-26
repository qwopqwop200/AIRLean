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

/-- Shared power-of-two doubling loop (`d = 1, 2, 4, ...`) for Sklansky and butterfly collectives. -/
def symDoubleLoop (step : Nat → Array Arg → SM (Array Arg)) :
    Nat → Nat → Array Arg → SM (Array Arg)
  | 0, _, v => pure v
  | fuel + 1, d, v =>
    if d ≥ v.size then pure v
    else do symDoubleLoop step fuel (2 * d) (← step d v)

/-- `Combine.sklansky` step on `Arg` arrays. -/
def symSklanskyStep (g : Arg → Arg → SM Arg) (d : Nat) (v : Array Arg) : SM (Array Arg) :=
  (List.range v.size).foldlM (fun acc i => do
    if (i / d) % 2 == 1 then
      let r ← g acc[i / (2 * d) * (2 * d) + d - 1]! acc[i]!
      pure (acc.set! i r)
    else pure acc) v

def symSklansky (g : Arg → Arg → SM Arg) (xs : Array Arg) : SM (Array Arg) :=
  symDoubleLoop (symSklanskyStep g) xs.size 1 xs

/-- `Combine.butterfly` step on `Arg` arrays. -/
def symButterflyStep (g : Arg → Arg → SM Arg) (d : Nat) (v : Array Arg) : SM (Array Arg) :=
  (List.range v.size).foldlM (fun w i => do
    let r ← g v[i]! v[i ^^^ d]!
    pure (w.set! i r)) v

def symButterfly (g : Arg → Arg → SM Arg) (xs : Array Arg) : SM Arg := do
  pure (← symDoubleLoop (symButterflyStep g) xs.size 1 xs)[0]!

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

/-! ## Lane environment & unified shuffle/broadcast/rotate/fill helpers -/

/-- Whether lane `l` is active in symbolic collective operand table `act`. -/
def symLaneOn (act : Array (Option (Array SV))) (l : Nat) : Bool :=
  (act[l]?.getD none).isSome

/-- Fetch operand `k` of active lane `l`, throwing `missingMsg` if missing. -/
def symArgMsg (act : Array (Option (Array SV))) (l k : Nat) (missingMsg : String) : SM SV :=
  match act[l]? with
  | some (some a) =>
    match a[k]? with
    | some v => pure v
    | none => unsup missingMsg
  | _ => unsup "operand of an inactive lane"

/-- Fetch operand `k` of active lane `l` with the default collective error message. -/
def symArg (act : Array (Option (Array SV))) (l k : Nat) : SM SV :=
  symArgMsg act l k "missing collective operand"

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

/-- Unified lane-index specification for the 7 non-fill shuffle/rotate/broadcast collectives. -/
inductive ShuffleSpec where
  /-- Unconditional target lane: reading an inactive or out-of-range lane is unsupported/obliged. -/
  | uncond (fImm : Nat → Nat) (fSym : Arg → SM Arg) (tag : String) (checkBound : Bool)
  /-- Conditional target lane: out-of-range returns `own` without triggering an obligation. -/
  | cond (inRange : Nat → Bool) (fImm : Nat → Nat) (fInR : Arg → SM Arg)
      (fSym : Arg → SM Arg) (tag : String)

/-- Classify the 7 non-fill shuffle/rotate/broadcast `CollKind`s into a single `ShuffleSpec`. -/
def shuffleSpec? (kind : CollKind) (j W : Nat) : Option ShuffleSpec :=
  match kind with
  | .shuffle | .broadcast =>
    some (.uncond id pure "SIMD shuffle" true)
  | .shuffleXor =>
    some (.uncond (j ^^^ ·) (bin .xor 64 (.imm j)) "SIMD shuffle_xor" true)
  | .rotateDown =>
    some (.uncond (fun d => (j + d) % W) (fun idx64 => do
      let rem ← bin .urem 64 idx64 (.imm W)
      let sum ← bin .add 64 (.imm j) rem
      bin .urem 64 sum (.imm W)) "SIMD rotate_down" false)
  | .rotateUp =>
    some (.uncond (fun d => (j + W - d % W) % W) (fun idx64 => do
      let rem ← bin .urem 64 idx64 (.imm W)
      let diff ← bin .sub 64 (.imm (j + W)) rem
      bin .urem 64 diff (.imm W)) "SIMD rotate_up" false)
  | .shuffleDown =>
    some (.cond (fun d => j + d < W) (fun d => j + d)
      (cmp .ult 64 · (.imm (W - j))) (bin .add 64 (.imm j)) "SIMD shuffle_down")
  | .shuffleUp =>
    some (.cond (fun d => d ≤ j) (fun d => j - d)
      (cmp .ule 64 · (.imm j)) (bin .sub 64 (.imm j)) "SIMD shuffle_up")
  | _ => none

/-- Execute one lane of any of the 7 non-fill shuffle/rotate/broadcast collectives. -/
def symShuffleBySpec (spec : ShuffleSpec) (act : Array (Option (Array SV))) (g W : Nat)
    (alanes : List Nat) (own : SV) (l : Nat) : SM SV := do
  let .int iw ia ← symArg act l 1 | unsup "SIMD shuffle operand"
  unless okW iw do unsup "SIMD shuffle width"
  match spec with
  | .uncond fImm fSym tag checkBound =>
    match ia with
    | .imm d =>
      unless d < 2 ^ iw do unsup s!"{tag} imm"
      let si := fImm d
      if (!checkBound || si < W) && symLaneOn act (g + si) then symArg act (g + si) 0
      else unsup s!"{tag} reads inactive or out-of-range lane"
    | _ =>
      let idx64 ← zextTo64 iw ia
      let target ← fSym idx64
      let (v, hit) ← selectActiveLane g target alanes (symArg act · 0)
      oblige hit s!"{tag} reads inactive or out-of-range lane"
      pure v
  | .cond inRange fImm fInR fSym tag =>
    match ia with
    | .imm d =>
      unless d < 2 ^ iw do unsup s!"{tag} imm"
      if inRange d then
        if symLaneOn act (g + fImm d) then symArg act (g + fImm d) 0
        else unsup s!"{tag} reads inactive lane"
      else pure own
    | _ =>
      let idx64 ← zextTo64 iw ia
      let inR ← fInR idx64
      let target ← fSym idx64
      let (v, hit) ← selectActiveLane g target alanes (symArg act · 0)
      oblige (← liftD (·.imp inR hit)) s!"{tag} reads inactive lane"
      iteSV inR v own

/-- Result value for one lane of a symbolic shuffle/broadcast/rotate/fill collective. -/
def symCollShuffleLane (c : Coll) (act : Array (Option (Array SV))) (g W : Nat)
    (alanes : List Nat) (own : SV) (l : Nat) : SM SV :=
  let j := l - g
  match shuffleSpec? c.kind j W with
  | some spec => symShuffleBySpec spec act g W alanes own l
  | none =>
    match c.kind with
    | .fillUp _ | .fillDown _ => do
      let .int iw (.imm d) ← symArg act l 2 | unsup "SIMD shuffle_and_fill non-constant delta"
      unless okW iw && d < 2 ^ iw do unsup "SIMD shuffle_and_fill delta"
      let m0 ← fillModulo act W l
      let (si, fill) := fillLaneTarget (c.kind matches .fillUp _) W j d m0
      if 0 ≤ si && si < W && symLaneOn act (g + si.toNat) then
        symArg act (g + si.toNat) (if fill then 1 else 0)
      else unsup "SIMD shuffle_and_fill reads inactive or out-of-range lane"
    | _ => unsup "collective kind"

/-- One lane step of a symbolic shuffle/broadcast/rotate/fill collective. -/
def symCollShuffleStep (c : Coll) (act : Array (Option (Array SV))) (g W : Nat)
    (alanes : List Nat) (outs : Array SV) (l : Nat) : SM (Array SV) := do
  let own ← symArg act l 0
  let res ← symCollShuffleLane c act g W alanes own l
  pure (outs.set! l res)

/-- Symbolic `Combine.collAll` on one sub-group starting at lane `g` of width `W`. -/
def symCollSubgroup (c : Coll) (act : Array (Option (Array SV))) (g W : Nat)
    (outs : Array SV) : SM (Array SV) := do
  let alanes := (List.range' g W).filter (symLaneOn act)
  match alanes with
  | [] => pure outs
  | l0 :: _ =>
    match c.kind with
    | .sync => pure outs
    | .mma _ => unsup "simdgroup_matrix multiply_accumulate"
    | .reduce op s | .scan op s _ =>
      let scan := match c.kind with | .scan _ _ incl => some incl | _ => none
      let xs ← (List.range W).mapM fun j =>
        if symLaneOn act (g + j) then some <$> symArg act (g + j) 0 else pure none
      let rs ← symReduceGroup op s c.ftz scan xs.toArray
      pure (alanes.foldl (fun o l => o.set! l rs[l - g]!) outs)
    | .any | .all =>
      let isAll := c.kind == .all
      let r ← alanes.foldlM (fun acc l => do
        let .int w x ← symArg act l 0 | unsup "SIMD vote operand"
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
          let .int aw x ← symArg act l 0 | unsup "SIMD ballot operand"
          unless okW aw do unsup "SIMD ballot operand width"
          let b ← not1 (← eqN aw x (.imm 0))
          let withBit ← bin .or w acc (.imm bit)
          ite w b withBit acc) (.imm 0)
      pure (alanes.foldl (fun o l => o.set! l (.int w bits)) outs)
    | .isFirst =>
      pure (alanes.foldl (fun o l => o.set! l (.int 1 (.imm (if l == l0 then 1 else 0)))) outs)
    | .broadcastFirst =>
      let v ← symArg act l0 0
      pure (alanes.foldl (fun o l => o.set! l v) outs)
    | _ => alanes.foldlM (symCollShuffleStep c act g W alanes) outs

/-- One FMA step of `Combine.mma8` on `Arg`s in accumulation format `ak` (`half` or `float`). -/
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
      let .vec es ← symArgMsg act l i "simdgroup_matrix multiply_accumulate operands"
        | unsup "simdgroup_matrix operand"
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
