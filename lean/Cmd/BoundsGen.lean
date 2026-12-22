import Lean
import AIRLean.Bounds.Fuzz

namespace AIRLean.Cmd.BoundsGen

/-!
`lake exe airlean-test boundsgen`: prints `airlean/fuzz/bounds_gen.py`, the fuzzer's bound formulas translated
from the definitions of `AIRLean.Bounds` (`lean/AIRLean/Bounds/Fuzz.lean`).

The translation reads each definition's elaborated term from the compiled environment, so the
Python is the definition, not a copy of it. A term may use `+ - * /` on `Rat`, numerals, `if
a ≤ b` / `if a < b`, `let` / `have` and the other definitions of the list; anything else stops
the generator. Each Python function `_f` maps intervals `(lo, hi)` to an interval holding the
exact rational value (every float64 operation rounded outward); the public `f` takes float64
points and returns `hi`.

`lake exe airlean-test boundsgen eval` reads lines `name q1 q2 ...` (rationals `p/q`) and prints the exact
value of each definition: the differential test of the translation (`tests/lean/test_lean.py`).
-/

open Lean AIRLean.Bounds

/-- The definitions emitted, in dependency order. -/
def emitted : List Name := [
  ``pos, ``atLeastOne, ``bmax, ``bmin, ``scaled, ``sqW, ``roundOut, ``roundRel, ``relStep,
  ``totalCoef, ``sumBound, ``meanErr, ``meanBound, ``ovfBound, ``dotCoef, ``dotBound,
  ``maskedCoef, ``maskedBound, ``qmmChunk, ``qmmCoef, ``addmmBound, ``addmmOvf, ``norm2Rel,
  ``norm2Bound, ``rsqrtRel, ``varTwoPass, ``varBound, ``varUpdating, ``varOvf, ``rescaledBeta,
  ``rescaledMax, ``softmaxBound, ``lseErr, ``lseBound, ``logSoftmaxBound, ``rmsG, ``rmsBound,
  ``lnG, ``lnBound, ``normRel, ``normBound, ``fftBound, ``sdpaDs, ``sdpaBound, ``cuBound,
  ``pertBound, ``complexExtra, ``igammaExtra]

/-- The compiled definitions, for `eval`. -/
def table : List (Name × Nat × (Array Rat → Rat)) := [
  (``pos, 1, fun a => pos a[0]!), (``atLeastOne, 1, fun a => atLeastOne a[0]!),
  (``bmax, 2, fun a => bmax a[0]! a[1]!), (``bmin, 2, fun a => bmin a[0]! a[1]!),
  (``scaled, 2, fun a => scaled a[0]! a[1]!), (``sqW, 1, fun a => sqW a[0]!),
  (``roundOut, 3, fun a => roundOut a[0]! a[1]! a[2]!), (``roundRel, 2, fun a => roundRel a[0]! a[1]!),
  (``relStep, 2, fun a => relStep a[0]! a[1]!), (``totalCoef, 3, fun a => totalCoef a[0]! a[1]! a[2]!),
  (``sumBound, 3, fun a => sumBound a[0]! a[1]! a[2]!), (``meanErr, 3, fun a => meanErr a[0]! a[1]! a[2]!),
  (``meanBound, 3, fun a => meanBound a[0]! a[1]! a[2]!),
  (``ovfBound, 4, fun a => ovfBound a[0]! a[1]! a[2]! a[3]!), (``dotCoef, 2, fun a => dotCoef a[0]! a[1]!),
  (``dotBound, 3, fun a => dotBound a[0]! a[1]! a[2]!), (``maskedCoef, 2, fun a => maskedCoef a[0]! a[1]!),
  (``maskedBound, 3, fun a => maskedBound a[0]! a[1]! a[2]!), (``qmmChunk, 2, fun a => qmmChunk a[0]! a[1]!),
  (``qmmCoef, 3, fun a => qmmCoef a[0]! a[1]! a[2]!),
  (``addmmBound, 8, fun a => addmmBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]!),
  (``addmmOvf, 6, fun a => addmmOvf a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!),
  (``norm2Rel, 2, fun a => norm2Rel a[0]! a[1]!), (``norm2Bound, 3, fun a => norm2Bound a[0]! a[1]! a[2]!),
  (``rsqrtRel, 2, fun a => rsqrtRel a[0]! a[1]!),
  (``varTwoPass, 4, fun a => varTwoPass a[0]! a[1]! a[2]! a[3]!),
  (``varBound, 6, fun a => varBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!),
  (``varUpdating, 6, fun a => varUpdating a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!),
  (``varOvf, 3, fun a => varOvf a[0]! a[1]! a[2]!),
  (``rescaledBeta, 4, fun a => rescaledBeta a[0]! a[1]! a[2]! a[3]!),
  (``rescaledMax, 3, fun a => rescaledMax a[0]! a[1]! a[2]!),
  (``softmaxBound, 9, fun a => softmaxBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]! a[8]!),
  (``lseErr, 6, fun a => lseErr a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!),
  (``lseBound, 7, fun a => lseBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]!),
  (``logSoftmaxBound, 9,
    fun a => logSoftmaxBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]! a[8]!),
  (``rmsG, 6, fun a => rmsG a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!),
  (``rmsBound, 8, fun a => rmsBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]!),
  (``lnG, 7, fun a => lnG a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]!),
  (``lnBound, 12, fun a => lnBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]! a[8]! a[9]! a[10]! a[11]!),
  (``normRel, 5, fun a => normRel a[0]! a[1]! a[2]! a[3]! a[4]!),
  (``normBound, 6, fun a => normBound a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!),
  (``fftBound, 4, fun a => fftBound a[0]! a[1]! a[2]! a[3]!),
  (``sdpaDs, 5, fun a => sdpaDs a[0]! a[1]! a[2]! a[3]! a[4]!),
  (``sdpaBound, 5, fun a => sdpaBound a[0]! a[1]! a[2]! a[3]! a[4]!),
  (``cuBound, 5, fun a => cuBound a[0]! a[1]! a[2]! a[3]! a[4]!),
  (``pertBound, 4, fun a => pertBound a[0]! a[1]! a[2]! a[3]!),
  (``complexExtra, 3, fun a => complexExtra a[0]! a[1]! a[2]!),
  (``igammaExtra, 5, fun a => igammaExtra a[0]! a[1]! a[2]! a[3]! a[4]!)]

/-! ## Translation -/

/-- `dotCoef` → `dot_coef`. -/
def snake (s : String) : String :=
  s.foldl (fun acc c => if c.isUpper then acc ++ "_" ++ c.toLower.toString else acc.push c) ""

/-- A Python identifier for a Lean binder name. -/
def pyIdent (s : String) : Except String String := do
  let s := s.foldl (fun acc c => acc ++ match c with
    | 'α' => "alpha" | 'β' => "beta" | 'δ' => "delta" | c => c.toString) ""
  unless s.all (fun c => c.isAlphanum || c == '_') && !s.isEmpty do
    throw s!"binder name {s} is not a Python identifier"
  return s

structure St where
  lines : Array String := #[]
  used : List String := []

abbrev M := StateT St (Except String)

/-- A fresh local name based on `s`. -/
def fresh (s : String) : M String := do
  let b ← liftExcept (pyIdent s)
  let st ← get
  let mut name := b
  let mut i := 1
  while st.used.contains name do
    name := s!"{b}_{i}"
    i := i + 1
  set { st with used := name :: st.used }
  return name
where liftExcept {α} (e : Except String α) : M α := match e with
  | .ok a => pure a
  | .error m => throw m

def binop : Name → Option String
  | ``HAdd.hAdd => some "_add" | ``HSub.hSub => some "_sub"
  | ``HMul.hMul => some "_mul" | ``HDiv.hDiv => some "_div" | _ => none

/-- The Python expression (an interval) of `e`; `ctx` names the bound variables. -/
partial def go (ctx : List String) (e : Expr) : M String := do
  match e with
  | .bvar i => match ctx[i]? with
    | some v => return v
    | none => throw s!"loose bound variable {i}"
  | .mdata _ b => go ctx b
  | .letE n _ v b _ =>
    let v' ← go ctx v
    let x ← fresh n.toString
    modify fun st => { st with lines := st.lines.push s!"    {x} = {v'}" }
    go (x :: ctx) b
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let some c := f.constName? | throw s!"unsupported term {e}"
    if let some op := binop c then
      if args.size == 6 then
        return s!"{op}({← go ctx args[4]!}, {← go ctx args[5]!})"
    if c == ``Neg.neg && args.size == 3 then
      return s!"_neg({← go ctx args[2]!})"
    if c == ``OfNat.ofNat && args.size == 3 then
      if let .lit (.natVal k) := args[1]! then
        if k < 2 ^ 53 then return s!"_c({k})"
    if c == ``ite && args.size == 5 then
      let cond := args[1]!
      let t ← go ctx args[3]!
      let el ← go ctx args[4]!
      let cf := cond.getAppFn.constName?
      let ca := cond.getAppArgs
      if cf == some ``LE.le && ca.size == 4 then
        return s!"_ite_le({← go ctx ca[2]!}, {← go ctx ca[3]!}, {t}, {el})"
      if cf == some ``LT.lt && ca.size == 4 then
        return s!"_ite_lt({← go ctx ca[2]!}, {← go ctx ca[3]!}, {t}, {el})"
      throw s!"unsupported condition {cond}"
    if emitted.contains c then
      let as ← args.toList.mapM (go ctx)
      return s!"_{snake c.getString!}({", ".intercalate as})"
    throw s!"unsupported constant {c}"

/-- The Python functions of one definition. -/
def emitDef (env : Environment) (n : Name) (doc : String) : Except String String := do
  let some ci := env.find? n | throw s!"unknown {n}"
  let some v := ci.value? | throw s!"{n} has no value"
  let mut body := v
  let mut params : Array String := #[]
  while body.isLambda do
    let .lam b _ bd _ := body | unreachable!
    params := params.push (← pyIdent b.toString)
    body := bd
  let ctx := params.toList.reverse
  let (r, st) ← (go ctx body).run { used := params.toList }
  let py := snake n.getString!
  let ps := ", ".intercalate params.toList
  let pts := ", ".intercalate (params.toList.map fun p => s!"_pt({p})")
  let doc := (doc.trimAscii.toString.replace "\\" "\\\\").replace "\n" "\n    "
  return s!"def _{py}({ps}):\n" ++ "\n".intercalate (st.lines.toList ++ [s!"    return {r}"]) ++
    s!"\n\n\ndef {py}({ps}):\n    \"\"\"{doc}\"\"\"\n    with np.errstate(all=\"ignore\"):\n" ++
    s!"        return _{py}({pts})[1][()]\n"

def header : String := "\"\"\"Bound formulas of the fuzzer, generated by `lake exe airlean-test boundsgen` from
lean/AIRLean/Bounds/Fuzz.lean. Do not edit: change the Lean definitions and
regenerate (`cd lean && lake exe airlean-test boundsgen > ../airlean/fuzz/bounds_gen.py`);
tests/lean/test_lean.py::test_bounds_gen_is_generated fails when this file differs.

Each `_f` maps intervals (lo, hi) of float64 values (or arrays) to an interval holding the exact
rational value of the Lean definition at every point of its arguments' intervals: each operation
rounds outward (np.nextafter), a division by an
interval holding 0 gives (-inf, inf) and an `if` whose condition the intervals do not decide gives
the hull of both branches. The public `f` takes float64 points and returns hi.
\"\"\"
from __future__ import annotations

import numpy as np

_INF = np.inf


def _pt(x):
    x = np.asarray(x, dtype=np.float64)
    return x, x


def _c(k):
    x = np.float64(k)
    return x, x


def _add(a, b):
    return np.nextafter(a[0] + b[0], -_INF), np.nextafter(a[1] + b[1], _INF)


def _neg(a):
    return -a[1], -a[0]


def _sub(a, b):
    return _add(a, _neg(b))


def _nonneg(x):
    return np.min(x, initial=_INF) >= 0


def _mul(a, b):
    \"\"\"0 times an infinite endpoint is 0 (the endpoint stands for an unbounded finite value);
    NaN operands stay NaN (no bound).\"\"\"
    if _nonneg(a[0]) and _nonneg(b[0]):    # no NaN here: a NaN product is 0 * inf
        p = a[1] * b[1]
        hi = np.nextafter(p, _INF)
        if not np.isfinite(np.sum(p)):
            hi = np.where(np.isnan(p), 0.0, hi)
        return np.fmax(np.nextafter(a[0] * b[0], -_INF), 0.0), hi
    nan = np.isnan(a[0]) | np.isnan(a[1]) | np.isnan(b[0]) | np.isnan(b[1])
    p = [np.where(np.isnan(q), 0.0, q) for q in (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])]
    return (np.where(nan, np.nan, np.nextafter(np.minimum.reduce(p), -_INF)),
            np.where(nan, np.nan, np.nextafter(np.maximum.reduce(p), _INF)))


def _div(a, b):
    \"\"\"inf / inf is anything in the quotient's range; NaN operands stay NaN.\"\"\"
    if np.min(b[0], initial=_INF) > 0 and _nonneg(a[0]):    # no NaN here: a NaN is inf / inf
        hi = a[1] / b[0]
        return np.fmax(np.nextafter(a[0] / b[1], -_INF), 0.0), np.where(np.isnan(hi), _INF, np.nextafter(hi, _INF))
    nan = np.isnan(a[0]) | np.isnan(a[1]) | np.isnan(b[0]) | np.isnan(b[1])
    q = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1])
    lo = np.nextafter(np.minimum.reduce([np.where(np.isnan(x), -_INF, x) for x in q]), -_INF)
    hi = np.nextafter(np.maximum.reduce([np.where(np.isnan(x), _INF, x) for x in q]), _INF)
    ok = b[0] > 0
    return np.where(nan, np.nan, np.where(ok, lo, -_INF)), np.where(nan, np.nan, np.where(ok, hi, _INF))


def _ite(yes, no, t, e):
    \"\"\"t where the condition surely holds, e where it surely fails, else the hull.\"\"\"
    lo, hi = np.minimum(t[0], e[0]), np.maximum(t[1], e[1])
    return (np.where(yes, t[0], np.where(no, e[0], lo)), np.where(yes, t[1], np.where(no, e[1], hi)))


def _ite_le(a, b, t, e):
    return _ite(a[1] <= b[0], a[0] > b[1], t, e)


def _ite_lt(a, b, t, e):
    return _ite(a[1] < b[0], a[0] >= b[1], t, e)
"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `AIRLean.Bounds.Fuzz }] {}
    let mut out := header
    for n in emitted do
      let doc := (← findDocString? env n).getD ""
      match emitDef env n doc with
      | .ok s => out := out ++ "\n\n" ++ s
      | .error m => IO.eprintln s!"boundsgen: {n}: {m}"; return 1
    IO.print out
    return 0
  | ["eval"] =>
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let mut line ← stdin.getLine
    while !line.isEmpty do
      let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
      match ws with
      | name :: qs =>
        let some (_, k, f) := table.find? (fun t => t.1.getString! == name)
          | IO.eprintln s!"boundsgen: unknown {name}"; return 2
        let some xs := qs.mapM parseRat
          | IO.eprintln s!"boundsgen: bad number in {line}"; return 2
        if xs.length != k then IO.eprintln s!"boundsgen: {name} takes {k}"; return 2
        stdout.putStrLn (toString (f xs.toArray))
        stdout.flush
      | [] => pure ()
      line ← stdin.getLine
    return 0
  | _ => IO.eprintln "usage: boundsgen [eval]"; return 2
where
  parseRat (s : String) : Option Rat := do
    match s.splitOn "/" with
    | [p] => return ((← p.toInt?) : Rat)
    | [p, q] =>
      let pn ← p.toInt?
      let qn ← q.toNat?
      if qn == 0 then none else return (pn : Rat) / (qn : Rat)
    | _ => none

end AIRLean.Cmd.BoundsGen
