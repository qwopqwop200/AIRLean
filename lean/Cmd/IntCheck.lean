import AIRLean.Sem.Int
import Cmd.JsonRpc

namespace AIRLean.Cmd.IntCheck

/-! `lake exe airlean-test intcheck`: batch driver for `AIRLean.Sem.Int` (`NAME W ARG...`). -/

open AIRLean.Sem AIRLean.IR AIRLean.Cmd.JsonRpc

def scalar (w : Nat) : String → Option Val
  | "p" => some (.poison (.int w)) | "u" => some (.undef (.int w))
  | t => t.toNat?.map fun n => .int w n.toUInt64

def arg (w : Nat) (t : String) : Option Val := do
  let (w, t) ← match t.splitOn ":" with
    | [v] => some (w, v) | [v, ww] => ww.toNat?.map (·, v) | _ => none
  match t.splitOn "," with
  | [s] => scalar w s | ls => (ls.mapM (scalar w)).map fun xs => .vec xs.toArray

partial def render : Val → String
  | .int _ x => toString x.toNat | .poison _ => "p" | .undef _ => "u"
  | .vec xs => "<" ++ ",".intercalate (xs.toList.map render) ++ ">"
  | .agg xs => "{" ++ ",".intercalate (xs.toList.map render) ++ "}"
  | _ => "?"

def fault : Fault → String
  | .divByZero => "divByZero" | .divOverflow => "divOverflow"
  | .poisonUse _ => "poisonUse" | .unsupported _ => "unsupported" | _ => "other"

def flags (fs : List String) : IntSpec.IntFlags :=
  { nsw := fs.contains "nsw", nuw := fs.contains "nuw", exact := fs.contains "exact" }

def run (name : String) (w : Nat) (args : Array Val) : Except String (R Val) := do
  let a (i : Nat) : Except String Val := match args[i]? with | some v => pure v | none => throw "missing operand"
  match name.splitOn "." with
  | op :: fs =>
    if let some o := binop? op then
      match o with
      | .fadd | .fsub | .fmul | .fdiv | .frem => pure ()
      | _ => return Int.V.binop o (flags fs) (← a 0) (← a 1)
    match op, fs with
    | "icmp", [p] => match icmp? p with | some p => return Int.V.icmpV p (← a 0) (← a 1) | none => throw "bad predicate"
    | "select", [] =>
      let ty := match (← a 1) with | .vec xs => Ty.vec xs.size (.int w) | _ => .int w
      return Int.V.select ty (← a 0) (← a 1) (← a 2)
    | "freeze", [] => return Int.V.freeze 0 (← a 0)
    | c, [v] => match castop? c with
      | some co =>
        if co == .trunc || co == .zext || co == .sext then
          match v.toNat? with | some dw => return Int.V.cast co dw (← a 0) | none => throw "bad cast width"
        else return Int.V.intrinsic name args
      | none => return Int.V.intrinsic name args
    | _, _ => return Int.V.intrinsic name args
  | [] => throw "empty name"

def line (l : String) : String :=
  match splitWords l with
  | name :: w :: rest =>
    match w.toNat? with
    | none => "E bad width"
    | some w =>
      let w0 := if name == "select" then 1 else w
      match (rest.toArray.mapIdx fun i t => arg (if i == 0 then w0 else w) t).mapM id with
      | none => "E bad operand"
      | some args => match run name w args with
        | .error e => "E " ++ e | .ok (.ok v) => render v | .ok (.error f) => "F " ++ fault f
  | _ => "E bad line"

def main : IO Unit := runLinesUnitIO fun l => pure (some (line l))

end AIRLean.Cmd.IntCheck
