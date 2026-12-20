import AIRLean.Sem.Int

namespace AIRLean.Cmd.IntCheck

/-!
`lake exe airlean-test intcheck`: the integer operations of `AIRLean.Sem.Int` in batch, for the differential
test against the Python interpreter (tests/lean/test_lean_int.py).

Input: one case per line, `NAME W ARG...`. `NAME` is a binary operation with its flags
(`add`, `add.nsw.nuw`, `sdiv.exact`), `icmp.PRED`, `select`, `trunc.V`, `zext.V`, `sext.V`,
`freeze`, or an intrinsic's full name (`llvm.smax.i32`, `air.min.s.i32`). Each `ARG` is a value of
width `W` (`WIDTH` after a colon overrides it, as in `1:1` for an `i1` flag): a decimal number
(its bits), `p` (poison), `u` (undef), or lanes separated by commas (a vector). The first operand
of `select` is `i1`.
Output: one line per case: the value (decimal bits; `p` for poison; lanes `<a,b>`; a struct
`{a,b}`), or `F KIND` for a fault (`divByZero`, `divOverflow`, `poisonUse`, `unsupported`).
-/

open AIRLean.Sem AIRLean.IR

def scalar (w : Nat) (t : String) : Option Val :=
  match t with
  | "p" => some (.poison (.int w))
  | "u" => some (.undef (.int w))
  | _ => t.toNat?.map fun n => .int w n.toUInt64

def arg (w : Nat) (t : String) : Option Val := do
  let (w, t) ← match t.splitOn ":" with
    | [v] => some (w, v)
    | [v, ww] => ww.toNat?.map fun w' => (w', v)
    | _ => none
  match t.splitOn "," with
  | [s] => scalar w s
  | ls => (ls.mapM (scalar w)).map fun xs => .vec xs.toArray

partial def render : Val → String
  | .int _ x => toString x.toNat
  | .poison _ => "p"
  | .undef _ => "u"
  | .vec xs => "<" ++ ",".intercalate (xs.toList.map render) ++ ">"
  | .agg xs => "{" ++ ",".intercalate (xs.toList.map render) ++ "}"
  | _ => "?"

def fault : Fault → String
  | .divByZero => "divByZero"
  | .divOverflow => "divOverflow"
  | .poisonUse _ => "poisonUse"
  | .unsupported _ => "unsupported"
  | _ => "other"

def flags (fs : List String) : IntSpec.IntFlags :=
  { nsw := fs.contains "nsw", nuw := fs.contains "nuw", exact := fs.contains "exact" }

def binOp? : String → Option BinOp
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "and" => some .and
  | "or" => some .or | "xor" => some .xor | "shl" => some .shl | "lshr" => some .lshr
  | "ashr" => some .ashr | "udiv" => some .udiv | "urem" => some .urem | "sdiv" => some .sdiv
  | "srem" => some .srem | _ => none

def run (name : String) (w : Nat) (args : Array Val) : Except String (R Val) := do
  let parts := name.splitOn "."
  let a (i : Nat) : Except String Val := match args[i]? with
    | some v => pure v
    | none => throw "missing operand"
  match parts with
  | op :: fs =>
    if let some o := binOp? op then return Int.V.binop o (flags fs) (← a 0) (← a 1)
    match op, fs with
    | "icmp", [p] => match icmp? p with
      | some p => return Int.V.icmpV p (← a 0) (← a 1)
      | none => throw "bad predicate"
    | "select", [] =>
      let ty := match (← a 1) with
        | .vec xs => Ty.vec xs.size (.int w)
        | _ => .int w
      return Int.V.select ty (← a 0) (← a 1) (← a 2)
    | "trunc", [v] => match v.toNat? with
      | some dw => return Int.V.cast .trunc dw (← a 0)
      | none => throw "bad cast width"
    | "zext", [v] => match v.toNat? with
      | some dw => return Int.V.cast .zext dw (← a 0)
      | none => throw "bad cast width"
    | "sext", [v] => match v.toNat? with
      | some dw => return Int.V.cast .sext dw (← a 0)
      | none => throw "bad cast width"
    | "freeze", [] => return Int.V.freeze 0 (← a 0)
    | _, _ => return Int.V.intrinsic name args
  | [] => throw "empty name"

def line (l : String) : String :=
  match l.splitOn " " |>.filter (· ≠ "") with
  | name :: w :: rest =>
    match w.toNat? with
    | none => "E bad width"
    | some w =>
      let w0 := if name == "select" then 1 else w
      let args := rest.toArray.mapIdx fun i t => arg (if i == 0 then w0 else w) t
      match args.mapM id with
      | none => "E bad operand"
      | some args =>
        match run name w args with
        | .error e => "E " ++ e
        | .ok (.ok v) => render v
        | .ok (.error f) => "F " ++ fault f
  | _ => "E bad line"

partial def loop (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let l ← inp.getLine
  if l.isEmpty then return
  let l := l.trimAsciiEnd.toString
  if !l.isEmpty then
    out.putStrLn (line l)
    out.flush
  loop inp out

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)

end AIRLean.Cmd.IntCheck
