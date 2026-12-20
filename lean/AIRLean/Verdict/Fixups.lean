import AIRLean.Rec.Case
import AIRLean.Verdict.Py

/-!
# Which recorded pointer fixups are pointers (`verdictcheck` `fixups`)

The recorder lists every aligned 8-byte value that equals a live GPU address as a pointer fixup,
also two `uint32` indices that happen to form one. Stage B's setup applies a fixup by the element
type of the binding or `setBytes` argument holding it (`Rec.Case.pointerHolder` of
`Rec.Case.holderType`): not at all in a holder of numbers narrower than a pointer, as a tainted
pointer in a byte buffer, as the raw number in an 8-byte integer, as a pointer otherwise. Stage A's
replay (`airlean/gpu/check.py` `replay_view`) and stage D's GPU run (`airlean/gpu/diffexec.py` `gpu_view_of_dispatch`) rewrite
only the fixups the setup applies, so the GPU runs on the bytes the analysis saw.

`fixups` `{text, kernel, indices}` -> `{how}`: for each fixup's binding index (null when it has
none), how the setup applies it (`"taint"`, `"raw"`, `"exact"`) or null (data).
-/

namespace AIRLean.Verdict.Fixups
open Lean AIRLean.IR AIRLean.Sem AIRLean.Rec.Case

/-- The holder type of each buffer argument of `kname` (its location, `holderType`), in argument
order; a later argument of the same location wins, as in the setup (`Case.setup`'s `holders`). -/
def holders (mod : IR.Module) (kname : String) : Except String (Array (Option Nat × String)) := do
  let L := Layout.ofModule mod
  let some f := mod.functions.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let some ki := mod.kernels.find? (·.name == kname) | throw s!"kernel {kname} not in module"
  let params := f.params.toArray
  let mut out := #[]
  for ka in ki.args do
    if ka.kind != .buffer then continue
    let some p := params[ka.index]? | throw s!"argument {ka.index} is not a parameter"
    out := out.push (ka.location, holderType L ka.typeName (L.resolve p.ty))
  return out

/-- How the setup applies a fixup in binding `idx` (`pointerHolder` of its holder type; a binding
the kernel does not declare has no type: `""`). -/
def how (hs : Array (Option Nat × String)) (idx : Option Int) : Option String :=
  let tn := match idx with
    | some i => ((hs.reverse.find? fun (l, _) => l.map (Int.ofNat ·) == some i).map (·.2)).getD ""
    | none => ""
  pointerHolder tn

def answer (j : Json) : Except String Json := do
  let .str text := get j "text" | throw "text is not a string"
  let .str kernel := get j "kernel" | throw "kernel is not a string"
  let .arr idxs := get j "indices" | throw "indices is not a list"
  match AIRLean.IR.Parse.parseModule text.toUTF8 with
  | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
  | .ok m =>
    let hs ← holders m kernel
    pure (Json.mkObj [("how", .arr (idxs.map fun i => match how hs (int? i) with
      | some h => .str h
      | none => .null))])

end AIRLean.Verdict.Fixups
