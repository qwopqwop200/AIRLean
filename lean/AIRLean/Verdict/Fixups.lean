import AIRLean.Rec.Case
import AIRLean.Verdict.Py

/-! # Which recorded pointer fixups are pointers (`verdictcheck` `fixups`) -/

namespace AIRLean.Verdict.Fixups
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec.Case

def holders (mod : IR.Module) (kname : String) : Except String (Array (Nat × String)) := do
  let L := Layout.ofModule mod
  let some f := mod.functions.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let some ki := mod.kernels.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let params := f.params.toArray; let mut out := #[]
  for ka in ki.args do
    if ka.kind != .buffer then continue
    let some p := params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
    out := out.push (ka.location.getD 0, holderType L ka.typeName (L.resolve p.ty))
  return out

def how (hs : Array (Nat × String)) (idx : Option Int) : Option String :=
  pointerHolder ((idx.bind fun i => (hs.reverse.find? fun (l, _) => Int.ofNat l == i).map (·.2)).getD "")

def answer (j : Json) : Except String Json := do
  let .str text := get j "text" | throw "text is not a string"
  let .str kernel := get j "kernel" | throw "kernel is not a string"
  let .arr idxs := get j "indices" | throw "indices is not a list"
  match AIRLean.IR.Parse.parseModule text.toUTF8 with
  | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
  | .ok m =>
    let hs ← holders m kernel
    pure (Json.mkObj [("how", .arr (idxs.map fun i => match how hs (strictInt i) with
      | some h => .str h | none => .null))])

end AIRLean.Verdict.Fixups
