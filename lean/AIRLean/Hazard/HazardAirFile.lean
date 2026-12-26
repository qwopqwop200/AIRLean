import Lean.Data.Json
import AIRLean.Hazard.HazardAir
import AIRLean.IR.Kernel

/-!
# The AIR facts of a kernel in an AIR file (`hazardcheck` `air_file`)
-/

namespace AIRLean.HazardAirFile
open Lean AIRLean.IR

/-- The answer to one `air_file` row `[path, kernel, function constants]`. -/
def answer (r : Json) : IO Json := do
  let (path, kname) ← match (do pure (← (← r.getArrVal? 0).getStr?, ← (← r.getArrVal? 1).getStr?) : Except String _) with
    | .ok x => pure x
    | .error e => return Json.str s!"!{e}"
  let b ← try IO.FS.readBinFile path catch e => return Json.str s!"!cannot read {path}: {e}"
  return HazardAir.answerModule kname (HazardAir.normFcs (r.getArrVal? 2).toOption) (Kernel.parseKernel b kname)

/-- `[("air_file", answers)]` for a request with `air_file` rows, else nothing. -/
def answers (j : Json) : IO (List (String × Json)) := do
  match j.getObjValD "air_file" with
  | .arr rows => return [("air_file", Json.arr (← rows.mapM answer))]
  | _ => return []

end AIRLean.HazardAirFile
