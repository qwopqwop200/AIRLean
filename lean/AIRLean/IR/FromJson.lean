import Lean.Data.Json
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

abbrev M := Except String

def arr (j : Json) : M (Array Json) := j.getArr?
def str (j : Json) : M String := j.getStr?
def nat (j : Json) : M Nat := j.getNat?
def int (j : Json) : M Int := j.getInt?
def at! (j : Json) (i : Nat) : M Json := j.getArrVal? i
def fld (j : Json) (k : String) : M Json := j.getObjVal? k
/-- An optional field: missing or `null` is `none`. -/
def opt (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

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

def optNat (j : Json) (k : String) : M (Option Nat) := do
  match opt j k with
  | none => return none
  | some v => return some (← nat v)

def instr (j : Json) : M Instr := do
  let o ← str (← fld j "o")
  let args ← (← arr (← fld j "a")).mapM value
  let x ← fld j "x"
  let a (i : Nat) : M Value := match args[i]? with
    | some v => pure v
    | none => throw s!"{o}: missing operand {i}"
  let lbl (k : String) : M String := do str (← fld x k)
  let op : Op ← match o with
    | "fneg" => pure (.fneg (← a 0))
    | "freeze" => pure (.freeze (← a 0))
    | "icmp" => pure (.icmp (← icmp (← str (← fld j "p"))) (← a 0) (← a 1))
    | "fcmp" => pure (.fcmp (← fcmp (← str (← fld j "p"))) (← a 0) (← a 1))
    | "select" => pure (.select (← a 0) (← a 1) (← a 2))
    | "phi" => do
        let inc ← (← arr (← fld x "incoming")).mapM fun p => do
          return (← value (← at! p 0), ← str (← at! p 1))
        pure (.phi inc.toList)
    | "getelementptr" => pure (.gep (← ty (← fld x "src_ty")) (← a 0) (args.toList.drop 1))
    | "load" => pure (.load (← ty (← fld j "t")) (← a 0) (← optNat x "align"))
    | "store" => pure (.store (← a 0) (← a 1) (← optNat x "align"))
    | "alloca" => pure (.alloca (← ty (← fld x "alloc_ty")) args[0]? (← optNat x "align"))
    | "call" => pure (.call (← str (← fld x "callee")) (← ty (← fld x "fn_ty")) args.toList
        ((← (← arr (← fld x "attrs")).mapM str).toList))
    | "br" => pure (.br (← lbl "target"))
    | "condbr" => pure (.condbr (← a 0) (← lbl "true") (← lbl "false"))
    | "switch" => do
        let cs ← (← arr (← fld x "cases")).mapM fun c => do
          return (← int (← at! c 0), ← str (← at! c 1))
        pure (.switch (← a 0) (← lbl "default") cs.toList)
    | "ret" => pure (.ret args[0]?)
    | "unreachable" => pure .unreachable
    | "extractelement" => pure (.extractelement (← a 0) (← a 1))
    | "insertelement" => pure (.insertelement (← a 0) (← a 1) (← a 2))
    | "shufflevector" => do
        let m ← (← arr (← fld x "mask")).mapM fun e => do
          let i ← int e
          return if i < 0 then none else some i.toNat
        pure (.shufflevector (← a 0) (← a 1) m.toList)
    | "extractvalue" => pure (.extractvalue (← a 0) ((← (← arr (← fld x "indices")).mapM nat).toList))
    | "insertvalue" => pure (.insertvalue (← a 0) (← a 1)
        ((← (← arr (← fld x "indices")).mapM nat).toList))
    | "atomicrmw" => pure (.atomicrmw (← rmw (← str (← fld x "op"))) (← a 0) (← a 1)
        (← ordering (opt x "ordering")))
    | "cmpxchg" => do
        let os ← arr (← fld x "ordering")
        pure (.cmpxchg (← a 0) (← a 1) (← a 2) (← ordering os[0]?) (← ordering os[1]?)
          (← (← fld x "weak").getBool?))
    | "fence" => pure (.fence (← ordering (opt x "ordering")))
    | o => match binop? o, castop? o with
      | some b, _ => do pure (.bin b (← a 0) (← a 1))
      | none, some c => do pure (.cast c (← a 0) (← ty (← fld j "t")))
      | none, none => throw s!"opcode {o}"
  let res ← match opt j "r" with
    | none => pure none
    | some r => some <$> str r
  let t ← match opt j "t" with
    | none => pure Ty.void
    | some t => ty t
  let flags ← match opt j "fl" with
    | none => pure []
    | some f => do pure (← (← arr f).mapM str).toList
  return { res, ty := t, op, flags, line := ← nat (← fld j "ln") }

def argKind : String → ArgKind
  | "buffer" => .buffer | "builtin" => .builtin | "threadgroup" => .threadgroup
  | "texture" => .texture | "sampler" => .sampler | "raytracing" => .raytracing | _ => .other

def kernelArg (j : Json) : M KernelArg := do
  return { index := ← nat (← fld j "index"), kind := argKind (← str (← fld j "kind")),
           name := (← str (← fld j "name")), typeName := (← str (← fld j "type_name")),
           typeSize := ← optNat j "type_size", location := ← optNat j "location",
           bufferSize := ← optNat j "buffer_size", addressSpace := ← optNat j "address_space",
           builtin := ← (opt j "builtin").mapM str }

def function (j : Json) : M Function := do
  let params ← (← arr (← fld j "params")).mapM fun p => do
    return ({ ty := ← ty (← at! p 0), name := ← str (← at! p 1) } : Param)
  let blocks ← (← arr (← fld j "blocks")).mapM fun b => do
    return ({ label := ← str (← at! b 0), instrs := ← (← arr (← at! b 1)).mapM instr } : Block)
  return { name := ← str (← fld j "name"), ret := ← ty (← fld j "ret"), params := params.toList,
           blocks, line := ← nat (← fld j "line") }

def globalVar (j : Json) : M GlobalVar := do
  return { name := ← str (← fld j "name"), ty := ← ty (← fld j "ty"), as := ← nat (← fld j "as"),
           init := ← (opt j "init").mapM value, isConst := ← (← fld j "const").getBool?,
           line := ← nat (← fld j "line") }

def module (j : Json) : M Module := do
  let types ← (← arr (← fld j "types")).mapM fun p => do
    return (← str (← at! p 0), ← ty (← at! p 1))
  let kernels ← (← arr (← fld j "kernels")).mapM fun k => do
    return ({ name := ← str (← fld k "name"),
              args := (← (← arr (← fld k "args")).mapM kernelArg).toList } : KernelInfo)
  return { datalayout := ← str (← fld j "datalayout"), types := types.toList,
           globals := (← (← arr (← fld j "globals")).mapM globalVar).toList,
           functions := (← (← arr (← fld j "functions")).mapM function).toList,
           kernels := kernels.toList }

end AIRLean.IR.FromJson
