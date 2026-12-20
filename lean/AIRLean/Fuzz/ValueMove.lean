import AIRLean.Fuzz.Check

/-!
# Generic exact deciders for value-movement, indexing, shape, comparison, uint, search, and order ops

Every op modelled here computes its output element exactly (no rounding error, except even-length
`mlx.median`, which uses `ptModel` with `2 ulp + tau`) from a small set of inputs:

* `kMove`: pure value copy / move / permutation / reshape / pad / slice / cat / view / cast;
* `kLookup`: 1D indexed gather / take (`line[idx]` with negative index normalisation);
* `kSelect` / `kTri`: conditional `where` / `masked_fill` / `tril` / `triu`;
* `kClamp` / `kNanToNum`: exact clamping and non-finite replacement;
* `kCmp` / `kLogic`: IEEE-754 & integer comparisons and boolean logic;
* `kIntExt` / `kCountNZ`: extended integer ops (`bitwise_or`, `bitwise_not`, `minimum`, `gcd`,
  `lcm`, `divmod`, `prod`, `u_cast`, `count_nonzero`);
* `kSearch` / `kUnique`: `searchsorted` / `bucketize` and `unique`;
* `kOrder`: `kthvalue`, `median`, `median_dim`, `nanmedian_dim`, `mlx.median`, `mode`,
  unordered `mlx.topk`, and `mlx.argpartition`.

All float comparisons accept both the inputs as given and subnormals flushed to zero on flushing
formats (`float32`, `bfloat16`), matching `Fuzz.Check` and `Fuzz.More`.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-! ## Typed exact value helpers -/

/-- Parse one value according to explicit dtype `ty` (integer/bool as `Int`, float as hex64 `FV`). -/
def Req.evAs (r : Req) (ty k : String) : M FV := do
  if (intBits ty).isSome then return .num ((← r.int k) : Rat)
  r.fv k

/-- Parse a list of values according to explicit dtype `ty`. -/
def Req.evsAs (r : Req) (ty k : String) : M (Array FV) := do
  if (intBits ty).isSome then return (← r.ints k).map fun (i : Int) => FV.num (i : Rat)
  r.fvs k

/-- Equal for exact comparison (NaN = NaN, -0 = +0, subnormals flushed on flushing formats). -/
def vmEq (f : Option Fmt) : FV → FV → Bool
  | .nan, .nan => true
  | .inf a, .inf b => a == b
  | .num a, .num b => match f with
    | some f => f.flush a == f.flush b
    | none => a == b
  | _, _ => false

def vmFlush (f : Option Fmt) : FV → FV
  | .num q => match f with
    | some f => .num (f.flush q)
    | none => .num q
  | v => v

def vmNum : FV → Rat
  | .num q => q
  | _ => 0

def vmHasSub (f : Option Fmt) (vs : List FV) : Bool :=
  match f with
  | some f => f.ftz && vs.any fun
      | .num q => q ≠ 0 && decide (ab q < f.mn)
      | _ => false
  | none => false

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
  | cons e0 rest =>
    simp only [decideExact] at hc
    split at hc
    · simp at hc
    · rename_i hne
      intro e he
      cases hEq : vmEq f g e
      · rfl
      · exfalso
        exact hne (List.any_eq_true.mpr ⟨e, he, hEq⟩)

/-- Exact judgement on output dtype `ty`: `es` lists all accepted exact values (the first is the
un-flushed reference value, which `ref` must match). -/
def judgeExactAs (r : Req) (ty : String) (es : List FV) (what : String) : M Outcome := do
  let f := fmtOf ty
  let e ← match es with
    | e :: _ => pure e
    | [] => throw "no reference"
  if r.has "ref" then
    unless vmEq f (← r.evAs ty "ref") e do throw "the fuzzer's reference differs from the exact value"
  let g ← r.evAs ty "gpu"
  return decideExact f es g what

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
  | cons e0 rest =>
    simp only [decideIntList] at hc
    split at hc
    · simp at hc
    · rename_i hne
      intro hmem
      exact hne (List.contains_iff_mem.mpr hmem)

/-- Exact judgement for an integer/bool output (`es`: accepted integer values). -/
def judgeIntList (r : Req) (es : List Int) (what : String) : M Outcome := do
  let e ← match es with
    | e :: _ => pure e
    | [] => throw "no reference"
  if r.has "ref" then
    unless (← r.int "ref") = e do throw "the fuzzer's reference differs from the exact integer"
  let g ← r.int "gpu"
  return decideIntList es g what

/-! ## Pure value movement and 1D indexed lookup -/

/-- Exact value movement / copy (`x` in output dtype `odt`). -/
def kMove (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  let f := fmtOf odt
  let x ← r.evAs odt "x"
  let es := if vmHasSub f [x] then [x, vmFlush f x] else [x]
  judgeExactAs r odt es "the moved source value"

/-- 1D indexed gather / take (`line`, `idx`, `n` in `odt`, or single-value fallback `x`). -/
def kLookup (r : Req) : M Outcome := do
  if !r.has "line" && r.has "x" then
    return ← kMove r
  let odt ← r.str "odt"
  let f := fmtOf odt
  let line ← r.evsAs odt "line"
  let idx ← r.int "idx"
  let n : Int := line.size
  let k := if idx < 0 then idx + n else idx
  if k < 0 ∨ k ≥ n then throw "lookup index out of bounds"
  let e := line[k.toNat]!
  let es := if vmHasSub f [e] then [e, vmFlush f e] else [e]
  judgeExactAs r odt es s!"the indexed value at position {k}"

/-! ## Conditional selection, triangular masks, clamp, nan_to_num -/

/-- `where` / `masked_fill`: `c != 0 ? x : y` in `odt`. -/
def kSelect (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  let f := fmtOf odt
  let c ← r.int "c"
  let x ← r.evAs odt "x"
  let y ← r.evAs odt "y"
  let e := if c != 0 then x else y
  let es := if vmHasSub f [e] then [e, vmFlush f e] else [e]
  judgeExactAs r odt es "the selected value"

/-- `tril` / `triu`: keep `x` when `col - row >= k` (`upper=1`) or `col - row <= k` (`upper=0`),
else `0`. -/
def kTri (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  let f := fmtOf odt
  let row ← r.int "row"
  let col ← r.int "col"
  let k ← r.int "k"
  let upper := (← r.str "upper") == "1"
  let x ← r.evAs odt "x"
  let keep := if upper then col - row ≥ k else col - row ≤ k
  let e := if keep then x else .num 0
  let es := if vmHasSub f [e] then [e, vmFlush f e] else [e]
  judgeExactAs r odt es (if keep then "the retained triangular entry" else "0 (masked triangle)")

/-- Exact clamp `min(max(x, lo), hi)` on non-NaN inputs with `lo ≤ hi`. -/
def kClamp (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  let f := fmtOf odt
  let x ← r.evAs odt "x"
  let lo ← if r.has "lo" then some <$> r.evAs odt "lo" else pure none
  let hi ← if r.has "hi" then some <$> r.evAs odt "hi" else pure none
  let toX (nm : String) (v : FV) : M XV := toXV nm v
  let xv ← toX "x" x
  let lov ← lo.mapM (toX "lo")
  let hiv ← hi.mapM (toX "hi")
  if let (some l, some h) := (lov, hiv) then
    if !l.le h then throw "lo > hi in clamp"
  let clamp1 (a : XV) (l h : Option XV) : FV :=
    let a1 := match l with | some lv => if a.le lv then lv else a | none => a
    let a2 := match h with | some hv => if hv.le a1 then hv else a1 | none => a1
    match a2 with
    | .fin q => .num q
    | .ninf => .inf true
    | .pinf => .inf false
    | .nan => .nan
  let e0 := clamp1 xv lov hiv
  let allVs := [x] ++ lo.toList ++ hi.toList
  let es := if vmHasSub f allVs then
      [e0, clamp1 (ftzXV f xv) (lov.map (ftzXV f)) (hiv.map (ftzXV f))]
    else [e0]
  judgeExactAs r odt es "the clamped value"

/-- Exact `nan_to_num`: replaces NaN, +inf, -inf with the configured values. -/
def kNanToNum (r : Req) : M Outcome := do
  let odt ← r.str "odt"
  let f := fmtOf odt
  let x ← r.evAs odt "x"
  let nv ← r.evAs odt "nan"
  let pv ← r.evAs odt "posinf"
  let mv ← r.evAs odt "neginf"
  let e := match x with
    | .nan => nv
    | .inf false => pv
    | .inf true => mv
    | .num q => .num q
  let es := if vmHasSub f [e] then [e, vmFlush f e] else [e]
  judgeExactAs r odt es "the nan_to_num result"

/-! ## Comparisons and logical ops -/

def cmpFV (cmp : String) (a b : FV) : Bool :=
  match a, b with
  | .nan, _ | _, .nan => cmp == "ne"
  | _, _ =>
    let xa := toXVN a
    let xb := toXVN b
    match cmp with
    | "eq" => xa == xb
    | "ne" => xa != xb
    | "lt" => xa != xb && xa.le xb
    | "le" => xa.le xb
    | "gt" => xa != xb && xb.le xa
    | "ge" => xb.le xa
    | _ => false

/-- Exact comparison (`eq`, `ne`, `lt`, `le`, `gt`, `ge`) yielding `0`/`1`. -/
def kCmp (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let x ← r.evAs dt "x"
  let y ← r.evAs dt "y"
  let cmp ← r.str "cmp"
  if cmp ∉ ["eq", "ne", "lt", "le", "gt", "ge"] then throw s!"unknown comparison {cmp}"
  let e0 : Int := if cmpFV cmp x y then 1 else 0
  let es := if vmHasSub f [x, y] then
      [e0, if cmpFV cmp (vmFlush f x) (vmFlush f y) then 1 else 0]
    else [e0]
  judgeIntList r es s!"the {cmp} comparison result"

/-- Exact logical op (`and`, `or`, `xor`, `not`) yielding `0`/`1` (NaN unchecked). -/
def kLogic (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let lop ← r.str "lop"
  let x ← r.evAs dt "x"
  if isNaN x then throw "NaN in logical op"
  let truth (v : FV) : Bool := match v with | .num q => q != 0 | _ => true
  match lop with
  | "not" =>
    let e0 : Int := if !truth x then 1 else 0
    let es := if vmHasSub f [x] then [e0, if !truth (vmFlush f x) then 1 else 0] else [e0]
    judgeIntList r es "the logical_not result"
  | "and" | "or" | "xor" =>
    let y ← r.evAs dt "y"
    if isNaN y then throw "NaN in logical op"
    let ev (a b : FV) : Int :=
      let ta := truth a; let tb := truth b
      let res := match lop with
        | "and" => ta && tb
        | "or" => ta || tb
        | _ => xor ta tb
      if res then 1 else 0
    let e0 := ev x y
    let es := if vmHasSub f [x, y] then [e0, ev (vmFlush f x) (vmFlush f y)] else [e0]
    judgeIntList r es s!"the logical_{lop} result"
  | _ => throw s!"unknown logical op {lop}"

/-! ## Extended integer ops and count_nonzero -/

/-- Extended exact integer ops (`bitwise_or`, `bitwise_not`, `minimum`, `gcd`, `lcm`,
`divmod_q`, `divmod_r`, `prod`, `cast`, `left_shift`, `right_shift`, `scatter_sum`). -/
def kIntExt (r : Req) (iop : String) : M Outcome := do
  let (bits, signed) ← match intBits (← r.str "dt") with
    | some b => pure b
    | none => throw "not an integer type"
  let odt ← r.str "odt"
  let (obits, osigned) ← match intBits odt with
    | some b => pure b
    | none => throw "not an integer output type"
  let raw : Int ← match iop with
    | "cast" =>
      let a ← r.int "x"
      pure (if odt == "bool" then (if a != 0 then 1 else 0) else a)
    | "bitwise_not" =>
      let a ← r.int "x"
      let mask : Nat := 2 ^ bits - 1
      let ua : Nat := (a % (2 ^ bits : Int)).toNat
      pure ((mask - ua : Nat) : Int)
    | "prod" =>
      let xs ← r.ints "x"
      pure (xs.foldl (· * ·) 1)
    | "scatter_sum" =>
      let s ← r.int "self"
      let xs ← r.ints "hits"
      pure (xs.foldl (· + ·) s)
    | _ =>
      let a ← r.int "x"
      let b ← r.int "y"
      match iop with
      | "bitwise_or" => pure (bitop bits (· ||| ·) a b)
      | "minimum" => pure (min a b)
      | "gcd" => pure ((Nat.gcd a.natAbs b.natAbs : Nat) : Int)
      | "lcm" =>
        if a = 0 ∨ b = 0 then pure 0
        else
          let g := Nat.gcd a.natAbs b.natAbs
          let v : Nat := (a.natAbs / g) * b.natAbs
          let lim : Nat := if osigned then 2 ^ (obits - 1) - 1 else 2 ^ obits - 1
          if v > lim then throw "lcm overflows output dtype"
          pure (v : Int)
      | "divmod_q" =>
        if b = 0 then throw "division by zero"
        pure (a.fdiv b)
      | "divmod_r" =>
        if b = 0 then throw "division by zero"
        pure (a.fmod b)
      | "left_shift" =>
        if b < 0 then throw "negative shift"
        pure (if b ≥ bits then 0 else a * 2 ^ b.toNat)
      | "right_shift" =>
        if b < 0 then throw "negative shift"
        pure (if b ≥ bits then (if signed ∧ a < 0 then -1 else 0) else a.fdiv (2 ^ b.toNat))
      | _ => throw s!"unknown extended integer op {iop}"
  let e := if odt == "bool" then (if raw != 0 then 1 else 0) else wrap obits osigned raw
  judgeIntList r [e] s!"the exact integer {iop} result"

/-- Exact count of nonzero elements (int or float; NaN unchecked; FTZ variants accepted). -/
def kCountNZ (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let xs ← r.xvs "x"
  let cnt (ys : Array XV) : Int := (ys.filter (· != .fin 0)).size
  let e0 := cnt xs
  let es := if subnormals f xs then [e0, cnt (xs.map (ftzXV f))] else [e0]
  judgeIntList r es "the count of nonzero elements"

/-! ## Search (`searchsorted`, `bucketize`) and `unique` -/

def isSortedXV (xs : Array XV) : Bool :=
  (List.range (xs.size - 1)).all fun i => xs[i]!.le xs[i + 1]!

def searchPos (s : Array XV) (v : XV) (right : Bool) : Int :=
  let rec go (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel' + 1 =>
      if h : i < s.size then
        let si := s[i]
        let ok := if right then v != si && v.le si else v.le si
        if ok then i else go (i + 1) fuel'
      else i
  (go 0 s.size : Int)

/-- Exact `searchsorted` / `bucketize` on a sorted NaN-free sequence `s` and query `v`. -/
def kSearch (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let s ← r.xvs "s"
  let v ← match ← r.evAs dt "v" with
    | .num q => pure (XV.fin q)
    | .inf true => pure .ninf
    | .inf false => pure .pinf
    | .nan => throw "NaN query in searchsorted"
  if s.size ≥ 2 ∧ !isSortedXV s then throw "sequence is not sorted"
  let right := (← r.str "right") == "1"
  let e0 := searchPos s v right
  let sub := subnormals f (s.push v)
  let es := if sub then [e0, searchPos (s.map (ftzXV f)) (ftzXV f v) right] else [e0]
  judgeIntList r es s!"the searchsorted ({if right then "right" else "left"}) insertion index"

/-- Deduplicate a sorted array of `XV`. -/
def dedupSorted (xs : Array XV) : Array (XV × Nat) :=
  xs.foldl (fun acc v =>
    if acc.isEmpty then #[(v, 1)]
    else
      let (last, c) := acc.back!
      if last == v then acc.set! (acc.size - 1) (last, c + 1)
      else acc.push (v, 1)) #[]

def xvToFV : XV → FV
  | .fin q => .num q
  | .ninf => .inf true
  | .pinf => .inf false
  | .nan => .nan

/-- Exact `torch.unique` (`what` = `val` | `cnt` | `inv`, NaN and flushing subnormals unchecked). -/
def kUnique (r : Req) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let xs ← r.xvs "x"
  if subnormals f xs then throw "subnormal inputs (flush to zero)"
  let perm := sortIdx xs false true
  let sorted := perm.map fun i => xs[i]!
  let uniq := dedupSorted sorted
  match ← r.str "what" with
  | "val" =>
    let j := (← r.int "j").toNat
    if j ≥ uniq.size then throw "unique position out of range"
    judgeExactAs r dt [xvToFV uniq[j]!.1] s!"the unique value at position {j}"
  | "cnt" =>
    let j := (← r.int "j").toNat
    if j ≥ uniq.size then throw "unique position out of range"
    judgeIntList r [(uniq[j]!.2 : Int)] s!"the unique count at position {j}"
  | "inv" =>
    let wv ← toXV "wval" (← r.evAs dt "wval")
    match uniq.findIdx? (fun p => p.1 == wv) with
    | some idx => judgeIntList r [(idx : Int)] "the unique inverse index"
    | none => throw "element not found in unique values"
  | w => throw s!"unknown unique output {w}"

/-! ## Order statistics: kthvalue, median, nanmedian, mode, unordered topk, argpartition -/

/-- Exact `kthvalue`, `median`, `median_dim`, `nanmedian_dim`, `mlx.median`, `mode`,
unordered `mlx.topk`, and `mlx.argpartition`. -/
def kOrder (r : Req) (kind : String) : M Outcome := do
  let dt ← r.str "dt"
  let f := fmtOf dt
  let xs ← r.xvs "x" (nan := true)
  if xs.isEmpty then throw "empty input to order op"
  let eqv (a b : XV) : Bool := ftzXV f a == ftzXV f b
  let hasSub := subnormals f xs
  match kind with
  | "kthvalue" =>
    if xs.any (· == .nan) then throw "NaN in kthvalue"
    if hasSub then throw "subnormal inputs (flush to zero)"
    let k := (← r.int "k").toNat
    if k = 0 ∨ k > xs.size then throw "k out of range"
    let perm := sortIdx xs false true
    let val := xs[perm[k - 1]!]!
    match ← r.str "what" with
    | "value" => judgeExactAs r dt [xvToFV val] s!"the {k}-th smallest value"
    | "index" =>
      let g ← r.int "gpu"
      if r.has "ref" then
        let rf ← r.int "ref"
        unless 0 ≤ rf ∧ rf < xs.size ∧ eqv xs[rf.toNat]! val do
          throw "the fuzzer's reference is not a kthvalue index"
      if 0 ≤ g ∧ g < xs.size ∧ eqv xs[g.toNat]! val then
        return { verdict := .within, why := "the GPU index holds the k-th smallest value" }
      return { verdict := .confirmed, why := s!"the GPU index {g} does not hold the {k}-th smallest value" }
    | w => throw s!"unknown kthvalue output {w}"
  | "median" | "median_dim" | "nanmedian_dim" =>
    if hasSub then throw "subnormal inputs (flush to zero)"
    let nonNan := (List.range xs.size).filter fun i => xs[i]! != .nan
    let anyNan := nonNan.length < xs.size
    let target : XV ←
      if kind == "nanmedian_dim" then
        if nonNan.isEmpty then pure .nan
        else
          let vals := (nonNan.map fun i => xs[i]!).toArray
          let p := sortIdx vals false true
          pure vals[p[(vals.size - 1) / 2]!]!
      else
        if anyNan then pure .nan
        else
          let p := sortIdx xs false true
          pure xs[p[(xs.size - 1) / 2]!]!
    match ← r.str "what" with
    | "value" => judgeExactAs r dt [xvToFV target] s!"the {kind} value"
    | "index" =>
      let g ← r.int "gpu"
      if r.has "ref" then
        let rf ← r.int "ref"
        unless 0 ≤ rf ∧ rf < xs.size ∧ eqv xs[rf.toNat]! target do
          throw s!"the fuzzer's reference is not a {kind} index"
      if 0 ≤ g ∧ g < xs.size ∧ eqv xs[g.toNat]! target then
        return { verdict := .within, why := s!"the GPU index holds the {kind} value" }
      return { verdict := .confirmed, why := s!"the GPU index {g} does not hold the {kind} value" }
    | w => throw s!"unknown {kind} output {w}"
  | "mlx_median" =>
    if hasSub then throw "subnormal inputs (flush to zero)"
    if xs.any (· == .nan) then
      return ← judgeExactAs r dt [.nan] "NaN (NaN input to median)"
    let p := sortIdx xs false true
    let n := xs.size
    if n % 2 = 1 then
      judgeExactAs r dt [xvToFV xs[p[n / 2]!]!] "the odd-length median"
    else
      let a := xs[p[n / 2 - 1]!]!
      let b := xs[p[n / 2]!]!
      if eqv a b then
        match a, f with
        | .fin qa, some fmt =>
          if fmt.mx ≤ ab (qa + qa) * (1 + fmt.u) then throw "median may overflow"
        | _, _ => pure ()
        judgeExactAs r dt [xvToFV a] "the even-length median (equal middle pair)"
      else
        match a, b, f with
        | .fin qa, .fin qb, some fmt =>
          let mid := (qa + qb) / 2
          let B := 2 * fmt.ulp mid + fmt.tau
          if fmt.mx ≤ ab (qa + qb) * (1 + fmt.u) ∨ fmt.mx < ab mid + B then throw "median may overflow"
          let m := ptModel fmt mid B
          let ref ← if r.has "ref" then some <$> r.fv "ref" else pure none
          if ¬ refOk m ref then throw "the fuzzer's float64 reference differs from the median"
          return judge m (← r.fv "gpu")
        | _, _, _ => throw "non-finite even-length median"
  | "mode" =>
    if xs.any (· == .nan) then throw "NaN in mode"
    if hasSub then throw "subnormal inputs (flush to zero)"
    let p := sortIdx xs false true
    let sorted := p.map fun i => xs[i]!
    let counts := dedupSorted sorted
    let best := counts.foldl (fun (bv, bc) (v, c) => if c > bc then (v, c) else (bv, bc)) counts[0]!
    let val := best.1
    match ← r.str "what" with
    | "value" => judgeExactAs r dt [xvToFV val] "the mode value"
    | "index" =>
      let g ← r.int "gpu"
      if r.has "ref" then
        let rf ← r.int "ref"
        unless 0 ≤ rf ∧ rf < xs.size ∧ eqv xs[rf.toNat]! val do
          throw "the fuzzer's reference is not a mode index"
      if 0 ≤ g ∧ g < xs.size ∧ eqv xs[g.toNat]! val then
        return { verdict := .within, why := "the GPU index holds the mode value" }
      return { verdict := .confirmed, why := s!"the GPU index {g} does not hold the mode value" }
    | w => throw s!"unknown mode output {w}"
  | "topk_unordered" =>
    let k := (← r.int "k").toNat
    if k = 0 ∨ k > xs.size then throw "k out of range"
    let flushes := if hasSub then [false, true] else [false]
    let tops := flushes.map fun fl =>
      let ys := if fl then xs.map (ftzXV f) else xs
      let p := sortIdx ys true true
      (List.range k).map fun i => xvToFV xs[p[i]!]!
    let allTops := tops.flatten
    let g ← r.evAs dt "gpu"
    if allTops.any (vmEq f g) then
      return { verdict := .within, why := s!"the GPU value is among the top-{k} values" }
    return { verdict := .confirmed, why := s!"the GPU value is not among the top-{k} values" }
  | "argpartition" =>
    let k := (← r.int "k").toNat
    let j := (← r.int "j").toNat
    if k = 0 ∨ k > xs.size ∨ j ≥ xs.size then throw "k or j out of range"
    let g ← r.int "gpu"
    if g < 0 ∨ g ≥ xs.size then
      return { verdict := .confirmed, why := s!"the GPU partition index {g} is out of range [0, {xs.size})" }
    let flushes := if hasSub then [false, true] else [false]
    let okFl (fl : Bool) : Bool :=
      let ys := if fl then xs.map (ftzXV f) else xs
      let p := sortIdx ys false true
      let kth := ys[p[k - 1]!]!
      let gv := ys[g.toNat]!
      if j = k - 1 then gv == kth
      else if j < k - 1 then gv.le kth
      else kth.le gv
    if flushes.any okFl then
      return { verdict := .within, why := "the GPU index satisfies the argpartition invariant" }
    return { verdict := .confirmed, why := s!"the GPU index {g} at position {j} violates argpartition(k={k})" }
  | _ => throw s!"unknown order op {kind}"

end AIRLean.Fuzz
