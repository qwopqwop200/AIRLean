import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.IR.Syntax

/-!
# AIR modules from Python's JSON export

Reads the JSON that `tests/air_ref/tojson.py` writes for a parsed module into `AIRLean.IR.Syntax`.
No executable takes its program from it any more (they parse the `.ll` with `IR.Parse`); it is
the Python side of `airparse --json`, which checks that both parsers give the same module
(`IR/ParseJson.lean`).
-/

namespace AIRLean.IR.FromJson
open Lean (Json)
open AIRLean.JsonUtil

abbrev M := Except String

def arr (j : Json) : M (Array Json) := j.getArr?
def str (j : Json) : M String := j.getStr?
def nat (j : Json) : M Nat := j.getNat?
def int (j : Json) : M Int := j.getInt?
def at! (j : Json) (i : Nat) : M Json := j.getArrVal? i
def fld (j : Json) (k : String) : M Json := reqField j k
/-- An optional field: missing or `null` is `none`. -/
def opt (j : Json) (k : String) : Option Json := jFirst? j [k]

def fkind : String → M FKind
  | "half" => pure .half | "bfloat" => pure .bfloat | "float" => pure .float
  | "double" => pure .double | k => throw s!"float kind {k}"

private def tyAux (fuel : Nat) (j : Json) : M Ty := do
  match fuel with
  | 0 => throw "type nesting depth exceeded"
  | fuel + 1 =>
    let tag ← str (← at! j 0)
    match tag with
    | "i" => return .int (← nat (← at! j 1))
    | "f" => return .float (← fkind (← str (← at! j 1)))
    | "void" => return .void
    | "label" => return .label
    | "md" => return .metadata
    | "p" => return .ptr (← tyAux fuel (← at! j 1)) (← nat (← at! j 2))
    | "vec" => return .vec (← nat (← at! j 1)) (← tyAux fuel (← at! j 2))
    | "arr" => return .arr (← nat (← at! j 1)) (← tyAux fuel (← at! j 2))
    | "s" => return .struct ((← (← arr (← at! j 1)).mapM (tyAux fuel)).toList) (← (← at! j 2).getBool?)
    | "n" => return .named (← str (← at! j 1))
    | "fn" => return .func (← tyAux fuel (← at! j 1)) ((← (← arr (← at! j 2)).mapM (tyAux fuel)).toList)
                  (← (← at! j 3).getBool?)
    | t => throw s!"type tag {t}"

def ty (j : Json) : M Ty := tyAux 10000 j

def icmp : String → M ICmp
  | "eq" => pure .eq | "ne" => pure .ne | "ugt" => pure .ugt | "uge" => pure .uge
  | "ult" => pure .ult | "ule" => pure .ule | "sgt" => pure .sgt | "sge" => pure .sge
  | "slt" => pure .slt | "sle" => pure .sle | p => throw s!"icmp {p}"

def fcmp : String → M FCmp
  | "false" => pure .false | "oeq" => pure .oeq | "ogt" => pure .ogt | "oge" => pure .oge
  | "olt" => pure .olt | "ole" => pure .ole | "one" => pure .one | "ord" => pure .ord
  | "ueq" => pure .ueq | "ugt" => pure .ugt | "uge" => pure .uge | "ult" => pure .ult
  | "ule" => pure .ule | "une" => pure .une | "uno" => pure .uno | "true" => pure .true
  | p => throw s!"fcmp {p}"

private def valueAux (fuel : Nat) (j : Json) : M Value := do
  match fuel with
  | 0 => throw "value nesting depth exceeded"
  | fuel + 1 =>
    let tag ← str (← at! j 0)
    match tag with
    | "l" => return .local (← str (← at! j 1)) (← ty (← at! j 2))
    | "g" => return .global (← str (← at! j 1)) (← ty (← at! j 2))
    | "i" => return .int (← ty (← at! j 1)) (← int (← at! j 2))
    | "f" => return .float (← ty (← at! j 1)) (← nat (← at! j 2))
    | "null" => return .null (← ty (← at! j 1))
    | "undef" => return .undef (← ty (← at! j 1))
    | "poison" => return .poison (← ty (← at! j 1))
    | "zero" => return .zero (← ty (← at! j 1))
    | "agg" => return .agg (← ty (← at! j 1)) ((← (← arr (← at! j 2)).mapM (valueAux fuel)).toList)
    | "gep" => do
        let e := ConstExpr.gep (← ty (← at! j 2)) (← (← at! j 3).getBool?) (← valueAux fuel (← at! j 4))
          ((← (← arr (← at! j 5)).mapM (valueAux fuel)).toList)
        return .cexpr (← ty (← at! j 1)) e
    | "cast" => return .cexpr (← ty (← at! j 1)) (.cast (← str (← at! j 2)) (← valueAux fuel (← at! j 3)))
    | "bin" => do
        let some op := binop? (← str (← at! j 2)) | throw "constant expression opcode"
        let fl := (← (← arr (← at! j 3)).mapM str).toList
        let e := ConstExpr.bin op fl (← valueAux fuel (← at! j 4)) (← valueAux fuel (← at! j 5))
        return .cexpr (← ty (← at! j 1)) e
    | "icmp" => do
        let e := ConstExpr.icmp (← icmp (← str (← at! j 2))) (← valueAux fuel (← at! j 3)) (← valueAux fuel (← at! j 4))
        return .cexpr (← ty (← at! j 1)) e
    | "fcmp" => do
        let e := ConstExpr.fcmp (← fcmp (← str (← at! j 2))) (← valueAux fuel (← at! j 3)) (← valueAux fuel (← at! j 4))
        return .cexpr (← ty (← at! j 1)) e
    | "select" => do
        let e := ConstExpr.select (← valueAux fuel (← at! j 2)) (← valueAux fuel (← at! j 3)) (← valueAux fuel (← at! j 4))
        return .cexpr (← ty (← at! j 1)) e
    | "mdv" => return .md (← str (← at! j 1))
    | t => throw s!"value tag {t}"

def value (j : Json) : M Value := valueAux 10000 j

def rmw : String → M RmwOp
  | "xchg" => pure .xchg | "add" => pure .add | "sub" => pure .sub | "and" => pure .and
  | "nand" => pure .nand | "or" => pure .or | "xor" => pure .xor | "max" => pure .max
  | "min" => pure .min | "umax" => pure .umax | "umin" => pure .umin | "fadd" => pure .fadd
  | "fsub" => pure .fsub | "fmax" => pure .fmax | "fmin" => pure .fmin | o => throw s!"atomicrmw {o}"

def ordering (j : Option Json) : M Ordering := do
  match j with
  | none => return .seq_cst
  | some j => match ← str j with
    | "unordered" => return .unordered | "monotonic" => return .monotonic
    | "acquire" => return .acquire | "release" => return .release
    | "acq_rel" => return .acq_rel | "seq_cst" => return .seq_cst
    | o => throw s!"ordering {o}"

def optNat (j : Json) (k : String) : M (Option Nat) :=
  (jFirst? j [k]).mapM nat

def instr (j : Json) : M Instr := do
  let o ← reqStr j "o"
  let args ← (← reqArr j "a").toArray.mapM value
  let x ← reqField j "x"
  let a (i : Nat) : M Value := match args[i]? with
    | some v => pure v
    | none => throw s!"{o}: missing operand {i}"
  let op : Op ← match o with
    | "fneg" => pure (.fneg (← a 0))
    | "freeze" => pure (.freeze (← a 0))
    | "icmp" => pure (.icmp (← icmp (← reqStr j "p")) (← a 0) (← a 1))
    | "fcmp" => pure (.fcmp (← fcmp (← reqStr j "p")) (← a 0) (← a 1))
    | "select" => pure (.select (← a 0) (← a 1) (← a 2))
    | "phi" => do
        let inc ← (← reqArr x "incoming").mapM fun p => do
          return (← value (← at! p 0), ← str (← at! p 1))
        pure (.phi inc)
    | "getelementptr" => pure (.gep (← ty (← reqField x "src_ty")) (← a 0) (args.toList.drop 1))
    | "load" => pure (.load (← ty (← reqField j "t")) (← a 0) (← optNat x "align"))
    | "store" => pure (.store (← a 0) (← a 1) (← optNat x "align"))
    | "alloca" => pure (.alloca (← ty (← reqField x "alloc_ty")) args[0]? (← optNat x "align"))
    | "call" => pure (.call (← reqStr x "callee") (← ty (← reqField x "fn_ty")) args.toList
        (← (← reqArr x "attrs").mapM str))
    | "br" => pure (.br (← reqStr x "target"))
    | "condbr" => pure (.condbr (← a 0) (← reqStr x "true") (← reqStr x "false"))
    | "switch" => do
        let cs ← (← reqArr x "cases").mapM fun c => do
          return (← int (← at! c 0), ← str (← at! c 1))
        pure (.switch (← a 0) (← reqStr x "default") cs)
    | "ret" => pure (.ret args[0]?)
    | "unreachable" => pure .unreachable
    | "extractelement" => pure (.extractelement (← a 0) (← a 1))
    | "insertelement" => pure (.insertelement (← a 0) (← a 1) (← a 2))
    | "shufflevector" => do
        let m ← (← reqArr x "mask").mapM fun e => do
          let i ← int e
          return if i < 0 then none else some i.toNat
        pure (.shufflevector (← a 0) (← a 1) m)
    | "extractvalue" => pure (.extractvalue (← a 0) (← (← reqArr x "indices").mapM nat))
    | "insertvalue" => pure (.insertvalue (← a 0) (← a 1) (← (← reqArr x "indices").mapM nat))
    | "atomicrmw" => pure (.atomicrmw (← rmw (← reqStr x "op")) (← a 0) (← a 1)
        (← ordering (jFirst? x ["ordering"])))
    | "cmpxchg" => do
        let os ← reqArr x "ordering"
        pure (.cmpxchg (← a 0) (← a 1) (← a 2) (← ordering os[0]?) (← ordering os[1]?)
          (← reqBool x "weak"))
    | "fence" => pure (.fence (← ordering (jFirst? x ["ordering"])))
    | o => match binop? o, castop? o with
      | some b, _ => do pure (.bin b (← a 0) (← a 1))
      | none, some c => do pure (.cast c (← a 0) (← ty (← reqField j "t")))
      | none, none => throw s!"opcode {o}"
  let res ← (jFirst? j ["r"]).mapM str
  let t ← match jFirst? j ["t"] with
    | none => pure Ty.void
    | some t => ty t
  let flags ← match jFirst? j ["fl"] with
    | none => pure []
    | some f => do pure (← (← arr f).mapM str).toList
  return { res, ty := t, op, flags, line := ← reqNat j "ln" }

def argKind : String → ArgKind
  | "buffer" => .buffer | "builtin" => .builtin | "threadgroup" => .threadgroup
  | "texture" => .texture | "sampler" => .sampler | "raytracing" => .raytracing | _ => .other

def kernelArg (j : Json) : M KernelArg := do
  return { index := ← reqNat j "index", kind := argKind (← reqStr j "kind"),
           name := ← reqStr j "name", typeName := ← reqStr j "type_name",
           typeSize := ← optNat j "type_size", location := ← optNat j "location",
           bufferSize := ← optNat j "buffer_size", addressSpace := ← optNat j "address_space",
           builtin := ← (jFirst? j ["builtin"]).mapM str }

def function (j : Json) : M Function := do
  let params ← (← reqArr j "params").mapM fun p => do
    return ({ ty := ← ty (← at! p 0), name := ← str (← at! p 1) } : Param)
  let blocks ← (← reqArr j "blocks").toArray.mapM fun b => do
    return ({ label := ← str (← at! b 0), instrs := ← (← arr (← at! b 1)).mapM instr } : Block)
  return { name := ← reqStr j "name", ret := ← ty (← reqField j "ret"), params,
           blocks, line := ← reqNat j "line" }

def globalVar (j : Json) : M GlobalVar := do
  return { name := ← reqStr j "name", ty := ← ty (← reqField j "ty"), as := ← reqNat j "as",
           init := ← (jFirst? j ["init"]).mapM value, isConst := ← reqBool j "const",
           line := ← reqNat j "line" }

def module (j : Json) : M Module := do
  let types ← (← reqArr j "types").mapM fun p => do
    return (← str (← at! p 0), ← ty (← at! p 1))
  let kernels ← (← reqArr j "kernels").mapM fun k => do
    return ({ name := ← reqStr k "name",
              args := ← (← reqArr k "args").mapM kernelArg } : KernelInfo)
  return { datalayout := ← reqStr j "datalayout", types,
           globals := ← (← reqArr j "globals").mapM globalVar,
           functions := ← (← reqArr j "functions").mapM function,
           kernels }

end AIRLean.IR.FromJson
