import Lean.Data.Json
import AIRLean.Hazard.HazardAir
import AIRLean.IR.Kernel

/-!
# The AIR facts of a kernel in an AIR file (`hazardcheck` `air_file`)

`HazardAir`'s facts (`forms_pointers`, `host_sync`, `modes`) of what a kernel uses of an AIR
file (`IR.Kernel.parseKernel`): Python names the file and the kernel (`airlean/hazard/
bindings.py`, `air_facts`) and no longer parses or trims the AIR itself. A row is `[path, kernel,
function constants]`; the answer is the facts, or `"!why"` when the file cannot be read or
parsed.
-/

namespace AIRLean.HazardAirFile
open Lean AIRLean.IR

/-- The answer to one `air_file` row. -/
def answer (r : Json) : IO Json := do
  let row : Except String (String × String × Json) := do
    pure (← (← r.getArrVal? 0).getStr?, ← (← r.getArrVal? 1).getStr?, (r.getArrVal? 2).toOption.getD .null)
  let (path, kname, fcs) ← match row with
    | .ok x => pure x
    | .error e => return Json.str s!"!{e}"
  let fcs := match fcs with
    | .obj o => Json.obj o
    | _ => Json.mkObj []
  let b ← try IO.FS.readBinFile path catch e => return Json.str s!"!cannot read {path}: {e}"
  match Kernel.parseKernel b kname with
  | .error e => return Json.str s!"!parse error at line {e.line}: {e.msg}"
  | .ok m =>
    let md := match HazardAir.modes m kname fcs with
      | .ok j => j
      | .error e => Json.str ("!" ++ e)
    return Json.mkObj [("forms_pointers", Json.bool (HazardAir.formsPointers m kname)),
      ("host_sync", Json.bool (HazardAir.hostSync m)), ("modes", md)]

/-- `[("air_file", answers)]` for a request with `air_file` rows, else nothing. -/
def answers (j : Json) : IO (List (String × Json)) := do
  match j.getObjValD "air_file" with
  | .arr rows => return [("air_file", Json.arr (← rows.mapM answer))]
  | _ => return []

end AIRLean.HazardAirFile
