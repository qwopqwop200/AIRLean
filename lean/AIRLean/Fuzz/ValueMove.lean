import AIRLean.Fuzz.Check

/-!
# Generic exact deciders for value-movement, indexing, shape, comparison, uint, search, and order ops

Every op modelled here computes its output element exactly (except even-length `mlx.median`,
which uses `ptModel` with `2 ulp + tau`) from a small set of inputs, accepting both inputs as
given and FTZ-flushed subnormals on flushing formats (`float32`, `bfloat16`).
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Typed exact value helpers -/

def Req.evAs (r : Req) (ty k : String) : M FV := do
  if (intBits ty).isSome then return .num ((← r.int k) : Rat)
  r.fv k

def Req.evsAs (r : Req) (ty k : String) : M (Array FV) := do
  if (intBits ty).isSome then return (← r.ints k).map fun (i : Int) => FV.num (i : Rat)
  r.fvs k

/-- Equal for exact comparison (NaN = NaN, -0 = +0, subnormals flushed on flushing formats). -/
def vmEq (f : Option Fmt) : FV → FV → Bool
  | .nan, .nan => true
  | .inf a, .inf b => a == b
  | .num a, .num b => match f with | some f => f.flush a == f.flush b | none => a == b
  | _, _ => false

def vmFlush (f : Option Fmt) : FV → FV
  | .num q => match f with | some f => .num (f.flush q) | none => .num q
  | v => v

def vmNum : FV → Rat | .num q => q | _ => 0

def vmHasSub (f : Option Fmt) (vs : List FV) : Bool :=
  match f with
  | some f => f.ftz && vs.any fun | .num q => q ≠ 0 && decide (ab q < f.mn) | _ => false
  | none => false

def withSubFlush (f : Option Fmt) (e : FV) : List FV :=
  if vmHasSub f [e] then [e, vmFlush f e] else [e]

def xvToFV : XV → FV
  | .fin q => .num q | .ninf => .inf true | .pinf => .inf false | .nan => .nan

/-- Pure decision core for `judgeExactAs`. -/
def decideExact (f : Option Fmt) (es : List FV) (g : FV) (what : String) : Outcome :=
  match es with
  | [] => { verdict := .unchecked, why := "no reference" }
  | e :: _ =>
    let o : Outcome := { verdict := .within, why := s!"the GPU value is {what}", lo := vmNum e, hi := vmNum e }
    if es.any (vmEq f g) then o else { o with verdict := .confirmed, why := s!"the GPU value is not {what}" }

/-- **Soundness of `decideExact`**: a `confirmed` GPU value is not equal (under `vmEq`) to any
accepted exact variant in `es`. -/
theorem decideExact_confirmed_ne {f : Option Fmt} {es : List FV} {g : FV} {what : String}
    (hc : (decideExact f es g what).verdict = .confirmed) :
    ∀ e ∈ es, vmEq f g e = false := by
  cases es with
  | nil => simp [decideExact] at hc
  | cons _ _ =>
    simp only [decideExact] at hc
    split at hc
    · simp at hc
    · rename_i hne
      intro e he
      cases hEq : vmEq f g e
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨e, he, hEq⟩) hne

/-- Exact judgement on output dtype `ty`. -/
def judgeExactAs (r : Req) (ty : String) (es : List FV) (what : String) : M Outcome := do
  let f := fmtOf ty
  let e ← match es with | e :: _ => pure e | [] => throw "no reference"
  if r.has "ref" then
    unless vmEq f (← r.evAs ty "ref") e do throw "the fuzzer's reference differs from the exact value"
  return decideExact f es (← r.evAs ty "gpu") what

/-- Pure decision core for `judgeIntList`. -/
def decideIntList (es : List Int) (g : Int) (what : String) : Outcome :=
  match es with
  | [] => { verdict := .unchecked, why := "no reference" }
  | e :: _ =>
    let o : Outcome := { verdict := .within, why := s!"the GPU value is {what}", lo := e, hi := e }
    if es.contains g then o else { o with verdict := .confirmed, why := s!"the GPU value {g} is not {what} ({e})" }

/-- **Soundness of `decideIntList`**: a `confirmed` GPU integer is not in the accepted list `es`. -/
theorem decideIntList_confirmed_not_mem {es : List Int} {g : Int} {what : String}
    (hc : (decideIntList es g what).verdict = .confirmed) :
    g ∉ es := by
  cases es with
  | nil => simp [decideIntList] at hc
  | cons _ _ =>
    simp only [decideIntList] at hc
    split at hc
    · simp at hc
    · rename_i hne
      intro hmem; exact hne (List.contains_iff_mem.mpr hmem)

/-- Exact judgement for an integer/bool output (`es`: accepted integer values). -/
def judgeIntList (r : Req) (es : List Int) (what : String) : M Outcome := do
  let e ← match es with | e :: _ => pure e | [] => throw "no reference"
  if r.has "ref" then
    unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact integer"
  return decideIntList es (← r.int "gpu") what

/-! ## Pure value movement, lookup, selection, masks, clamp, nan_to_num -/

def kMove (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  judgeExactAs r odt (withSubFlush (fmtOf odt) (← r.evAs odt "x")) "the moved source value"

def kLookup (r : Req) : M Outcome := do
  if !r.has "line" && r.has "x" then return ← kMove r
  let odt ← r.str "odt"; let line ← r.evsAs odt "line"; let idx ← r.int "idx"
  let n : Int := line.size; let k := if idx < 0 then idx + n else idx
  if k < 0 ∨ k ≥ n then throw "lookup index out of bounds"
  judgeExactAs r odt (withSubFlush (fmtOf odt) line[k.toNat]!) s!"the indexed value at position {k}"

def kSelect (r : Req) : M Outcome := do
  let odt ← r.str "odt"; let c ← r.int "c"; let x ← r.evAs odt "x"; let y ← r.evAs odt "y"
  judgeExactAs r odt (withSubFlush (fmtOf odt) (if c != 0 then x else y)) "the selected value"

def kTri (r : Req) : M Outcome := do
  let odt ← r.str "odt"; let row ← r.int "row"; let col ← r.int "col"; let k ← r.int "k"
  let keep := if (← r.flag "upper") then col - row ≥ k else col - row ≤ k
  let x ← r.evAs odt "x"
  let e := if keep then x else .num 0
  judgeExactAs r odt (withSubFlush (fmtOf odt) e)
    (if keep then "the retained triangular entry" else "0 (masked triangle)")

def kClamp (r : Req) : M Outcome := do
  let odt ← r.str "odt"; let f := fmtOf odt; let x ← r.evAs odt "x"
  let lo ← if r.has "lo" then some <$> r.evAs odt "lo" else pure none
  let hi ← if r.has "hi" then some <$> r.evAs odt "hi" else pure none
  let xv ← toXV "x" x; let lov ← lo.mapM (toXV "lo"); let hiv ← hi.mapM (toXV "hi")
  if let (some l, some h) := (lov, hiv) then
    if !l.le h then throw "lo > hi in clamp"
  let clamp1 (a : XV) (l h : Option XV) : FV :=
    let a1 := match l with | some lv => if a.le lv then lv else a | none => a
    let a2 := match h with | some hv => if hv.le a1 then hv else a1 | none => a1
    xvToFV a2
  let e0 := clamp1 xv lov hiv
  let es := if vmHasSub f ([x] ++ lo.toList ++ hi.toList) then
      [e0, clamp1 (ftzXV f xv) (lov.map (ftzXV f)) (hiv.map (ftzXV f))]
    else [e0]
  judgeExactAs r odt es "the clamped value"

def kNanToNum (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  let x ← r.evAs odt "x"; let nv ← r.evAs odt "nan"; let pv ← r.evAs odt "posinf"; let mv ← r.evAs odt "neginf"
  let e := match x with | .nan => nv | .inf false => pv | .inf true => mv | .num q => .num q
  judgeExactAs r odt (withSubFlush (fmtOf odt) e) "the nan_to_num result"

/-! ## Comparisons and logical ops -/

def cmpFV (cmp : String) (a b : FV) : Bool :=
  match a, b with
  | .nan, _ | _, .nan => cmp == "ne"
  | _, _ =>
    let xa := toXVN a; let xb := toXVN b
    match cmp with
    | "eq" => xa == xb | "ne" => xa != xb
    | "lt" => xa != xb && xa.le xb | "le" => xa.le xb
    | "gt" => xa != xb && xb.le xa | "ge" => xb.le xa
    | _ => false

def kCmp (r : Req) : M Outcome := do
  let dt ← r.str "dt"; let f := fmtOf dt
  let x ← r.evAs dt "x"; let y ← r.evAs dt "y"; let cmp ← r.str "cmp"
  if cmp ∉ ["eq", "ne", "lt", "le", "gt", "ge"] then throw s!"unknown comparison {cmp}"
  let ev (a b : FV) : Int := if cmpFV cmp a b then 1 else 0
  let es := if vmHasSub f [x, y] then [ev x y, ev (vmFlush f x) (vmFlush f y)] else [ev x y]
  judgeIntList r es s!"the {cmp} comparison result"

def kLogic (r : Req) : M Outcome := do
  let dt ← r.str "dt"; let f := fmtOf dt; let lop ← r.str "lop"; let x ← r.evAs dt "x"
  if isNaN x then throw "NaN in logical op"
  let truth (v : FV) : Bool := match v with | .num q => q != 0 | _ => true
  match lop with
  | "not" =>
    let ev (a : FV) : Int := if !truth a then 1 else 0
    judgeIntList r (if vmHasSub f [x] then [ev x, ev (vmFlush f x)] else [ev x]) "the logical_not result"
  | "and" | "or" | "xor" =>
    let y ← r.evAs dt "y"
    if isNaN y then throw "NaN in logical op"
    let ev (a b : FV) : Int :=
      let ta := truth a; let tb := truth b
      if (match lop with | "and" => ta && tb | "or" => ta || tb | _ => xor ta tb) then 1 else 0
    judgeIntList r (if vmHasSub f [x, y] then [ev x y, ev (vmFlush f x) (vmFlush f y)] else [ev x y])
      s!"the logical_{lop} result"
  | _ => throw s!"unknown logical op {lop}"

/-! ## Extended integer ops and count_nonzero -/

def kIntExt (r : Req) (iop : String) : M Outcome := do
  let (bits, signed) ← match intBits (← r.str "dt") with | some b => pure b | none => throw "not an integer type"
  let odt ← r.str "odt"
  let (obits, osigned) ← match intBits odt with | some b => pure b | none => throw "not an integer output type"
  let raw : Int ← match iop with
    | "cast" => let a ← r.int "x"; pure (if odt == "bool" then (if a != 0 then 1 else 0) else a)
    | "bitwise_not" =>
      let a ← r.int "x"
      pure (((2 ^ bits - 1) - (a % (2 ^ bits : Int)).toNat : Nat) : Int)
    | "prod" => return ← judgeIntList r [let p := (← r.ints "x").foldl (· * ·) 1;
        if odt == "bool" then (if p != 0 then 1 else 0) else wrap obits osigned p] s!"the exact integer {iop} result"
    | "scatter_sum" =>
      let s ← r.int "self"; pure ((← r.ints "hits").foldl (· + ·) s)
    | "divmod_q" => intRef r "floor_divide" bits signed
    | "divmod_r" => intRef r "remainder" bits signed
    | "left_shift" | "right_shift" => intRef r iop bits signed
    | _ =>
      let a ← r.int "x"; let b ← r.int "y"
      match iop with
      | "bitwise_or" => pure (bitop bits (· ||| ·) a b)
      | "minimum" => pure (min a b)
      | "gcd" => pure ((Nat.gcd a.natAbs b.natAbs : Nat) : Int)
      | "lcm" =>
        if a = 0 ∨ b = 0 then pure 0
        else
          let v : Nat := (a.natAbs / Nat.gcd a.natAbs b.natAbs) * b.natAbs
          let lim : Nat := if osigned then 2 ^ (obits - 1) - 1 else 2 ^ obits - 1
          if v > lim then throw "lcm overflows output dtype"
          pure (v : Int)
      | _ => throw s!"unknown extended integer op {iop}"
  let e := if odt == "bool" then (if raw != 0 then 1 else 0) else wrap obits osigned raw
  judgeIntList r [e] s!"the exact integer {iop} result"

def kCountNZ (r : Req) : M Outcome := do
  let f := fmtOf (← r.str "dt"); let xs ← r.xvs "x"
  let cnt (ys : Array XV) : Int := (ys.filter (· != .fin 0)).size
  let es := if subnormals f xs then [cnt xs, cnt (xs.map (ftzXV f))] else [cnt xs]
  judgeIntList r es "the count of nonzero elements"

/-! ## Search (`searchsorted`, `bucketize`) and `unique` -/

def isSortedXV (xs : Array XV) : Bool :=
  (List.range (xs.size - 1)).all fun i => xs[i]!.le xs[i + 1]!

def searchPos (s : Array XV) (v : XV) (right : Bool) : Int :=
  let rec go (i fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel' + 1 =>
      if h : i < s.size then
        let si := s[i]
        if (if right then v != si && v.le si else v.le si) then i else go (i + 1) fuel'
      else i
  (go 0 s.size : Int)

def kSearch (r : Req) : M Outcome := do
  let dt ← r.str "dt"; let f := fmtOf dt; let s ← r.xvs "s"
  let v ← toXV "query in searchsorted" (← r.evAs dt "v")
  if s.size ≥ 2 ∧ !isSortedXV s then throw "sequence is not sorted"
  let right ← r.flag "right"
  let e0 := searchPos s v right
  let es := if subnormals f (s.push v) then [e0, searchPos (s.map (ftzXV f)) (ftzXV f v) right] else [e0]
  judgeIntList r es s!"the searchsorted ({if right then "right" else "left"}) insertion index"

/-- Deduplicate a sorted array of `XV`. -/
def dedupSorted (xs : Array XV) : Array (XV × Nat) :=
  xs.foldl (fun acc v =>
    if acc.isEmpty then #[(v, 1)]
    else
      let (last, c) := acc.back!
      if last == v then acc.set! (acc.size - 1) (last, c + 1) else acc.push (v, 1)) #[]

def kUnique (r : Req) : M Outcome := do
  let dt ← r.str "dt"; let xs ← r.xvs "x"
  if subnormals (fmtOf dt) xs then throw "subnormal inputs (flush to zero)"
  let uniq := dedupSorted ((sortIdx xs false true).map fun i => xs[i]!)
  match ← r.str "what" with
  | "val" =>
    let j ← r.nat "j"; if j ≥ uniq.size then throw "unique position out of range"
    judgeExactAs r dt [xvToFV uniq[j]!.1] s!"the unique value at position {j}"
  | "cnt" =>
    let j ← r.nat "j"; if j ≥ uniq.size then throw "unique position out of range"
    judgeIntList r [(uniq[j]!.2 : Int)] s!"the unique count at position {j}"
  | "inv" =>
    let wv ← toXV "wval" (← r.evAs dt "wval")
    match uniq.findIdx? (fun p => p.1 == wv) with
    | some idx => judgeIntList r [(idx : Int)] "the unique inverse index"
    | none => throw "element not found in unique values"
  | w => throw s!"unknown unique output {w}"

/-! ## Order statistics: kthvalue, median, nanmedian, mode, unordered topk, argpartition -/

private def judgeOrderValIdx (r : Req) (dt : String) (f : Option Fmt) (xs : Array XV)
    (val : XV) (kind valLabel : String) : M Outcome := do
  let eqv (a b : XV) : Bool := ftzXV f a == ftzXV f b
  match ← r.str "what" with
  | "value" => judgeExactAs r dt [xvToFV val] s!"the {valLabel}"
  | "index" =>
    let g ← r.int "gpu"
    if r.has "ref" then
      let rf ← r.int "ref"
      unless 0 ≤ rf ∧ rf < xs.size ∧ eqv xs[rf.toNat]! val do
        throw s!"the fuzzer's reference is not a {kind} index"
    if 0 ≤ g ∧ g < xs.size ∧ eqv xs[g.toNat]! val then
      return { verdict := .within, why := s!"the GPU index holds the {valLabel}" }
    return { verdict := .confirmed, why := s!"the GPU index {g} does not hold the {valLabel}" }
  | w => throw s!"unknown {kind} output {w}"

def kOrder (r : Req) (kind : String) : M Outcome := do
  let dt ← r.str "dt"; let f := fmtOf dt; let xs ← r.xvs "x" (nan := true)
  if xs.isEmpty then throw "empty input to order op"
  let eqv (a b : XV) : Bool := ftzXV f a == ftzXV f b
  let hasSub := subnormals f xs
  let flushes := if hasSub then [false, true] else [false]
  match kind with
  | "kthvalue" =>
    if xs.any (· == .nan) then throw "NaN in kthvalue"
    if hasSub then throw "subnormal inputs (flush to zero)"
    let k ← r.nat "k"; if k = 0 ∨ k > xs.size then throw "k out of range"
    let val := xs[(sortIdx xs false true)[k - 1]!]!
    judgeOrderValIdx r dt f xs val "kthvalue" s!"{k}-th smallest value"
  | "median" | "median_dim" | "nanmedian_dim" =>
    if hasSub then throw "subnormal inputs (flush to zero)"
    let nonNan := (List.range xs.size).filter fun i => xs[i]! != .nan
    let target : XV :=
      if kind == "nanmedian_dim" then
        if nonNan.isEmpty then .nan
        else
          let vals := (nonNan.map fun i => xs[i]!).toArray
          vals[(sortIdx vals false true)[(vals.size - 1) / 2]!]!
      else if nonNan.length < xs.size then .nan
      else xs[(sortIdx xs false true)[(xs.size - 1) / 2]!]!
    judgeOrderValIdx r dt f xs target kind s!"{kind} value"
  | "mlx_median" =>
    if hasSub then throw "subnormal inputs (flush to zero)"
    if xs.any (· == .nan) then return ← judgeExactAs r dt [.nan] "NaN (NaN input to median)"
    let p := sortIdx xs false true; let n := xs.size
    if n % 2 = 1 then judgeExactAs r dt [xvToFV xs[p[n / 2]!]!] "the odd-length median"
    else
      let a := xs[p[n / 2 - 1]!]!; let b := xs[p[n / 2]!]!
      if eqv a b then
        if let (.fin qa, some fmt) := (a, f) then
          if fmt.mx ≤ ab (qa + qa) * (1 + fmt.u) then throw "median may overflow"
        judgeExactAs r dt [xvToFV a] "the even-length median (equal middle pair)"
      else
        match a, b, f with
        | .fin qa, .fin qb, some fmt =>
          let mid := (qa + qb) / 2; let B := 2 * fmt.ulp mid + fmt.tau
          if fmt.mx ≤ ab (qa + qb) * (1 + fmt.u) ∨ fmt.mx < ab mid + B then throw "median may overflow"
          judgeModel r (ptModel fmt mid B) "the fuzzer's float64 reference differs from the median"
        | _, _, _ => throw "non-finite even-length median"
  | "mode" =>
    if xs.any (· == .nan) then throw "NaN in mode"
    if hasSub then throw "subnormal inputs (flush to zero)"
    let counts := dedupSorted ((sortIdx xs false true).map fun i => xs[i]!)
    let best := counts.foldl (fun (bv, bc) (v, c) => if c > bc then (v, c) else (bv, bc)) counts[0]!
    judgeOrderValIdx r dt f xs best.1 "mode" "mode value"
  | "topk_unordered" =>
    let k ← r.nat "k"; if k = 0 ∨ k > xs.size then throw "k out of range"
    let allTops := (flushes.map fun fl =>
      let p := sortIdx (if fl then xs.map (ftzXV f) else xs) true true
      (List.range k).map fun i => xvToFV xs[p[i]!]!).flatten
    if allTops.any (vmEq f (← r.evAs dt "gpu")) then
      return { verdict := .within, why := s!"the GPU value is among the top-{k} values" }
    return { verdict := .confirmed, why := s!"the GPU value is not among the top-{k} values" }
  | "argpartition" =>
    let k ← r.nat "k"; let j ← r.nat "j"
    if k = 0 ∨ k > xs.size ∨ j ≥ xs.size then throw "k or j out of range"
    let g ← r.int "gpu"
    if g < 0 ∨ g ≥ xs.size then
      return { verdict := .confirmed, why := s!"the GPU partition index {g} is out of range [0, {xs.size})" }
    let okFl (fl : Bool) : Bool :=
      let ys := if fl then xs.map (ftzXV f) else xs
      let kth := ys[(sortIdx ys false true)[k - 1]!]!; let gv := ys[g.toNat]!
      if j = k - 1 then gv == kth else if j < k - 1 then gv.le kth else kth.le gv
    if flushes.any okFl then
      return { verdict := .within, why := "the GPU index satisfies the argpartition invariant" }
    return { verdict := .confirmed, why := s!"the GPU index {g} at position {j} violates argpartition(k={k})" }
  | _ => throw s!"unknown order op {kind}"

end AIRLean.Fuzz
