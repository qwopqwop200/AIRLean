import AIRLean.JsonUtil
import AIRLean.IR.Syntax
import AIRLean.IR.Parse
import AIRLean.Prove.PrecisionGateDefs

/-!
# Runtime mixed-precision narrowing lint definitions (`Verdict/PrecisionLintDefs.lean`)

Executable definitions (`PrecisionLead`, `ofFinding`, `ofFunction`, `ofModule`, `leadJson`,
`answer`) decoupled from the tier-safety and equivalence proofs in `AIRLean.Verdict.PrecisionLint`.
-/

namespace AIRLean.Verdict.PrecisionLint
open Lean AIRLean.IR AIRLean.Prove AIRLean.JsonUtil

/-- Canonical tier strings matching `AIRLean.Verdict.Guards`. -/
def tierSuspect : String := "suspect"
def tierDefinite : String := "definite"
def tierConfirmed : String := "confirmed"

/-- Lint finding kind and rule id for mixed-precision narrowing leads. -/
def precisionKind : String := "lint-lead"
def precisionRule : String := "precision-narrowing-lead"

/-- One mixed-precision narrowing lint lead emitted by Lean. Always tier `SUSPECT`. -/
structure PrecisionLead where
  function : String
  block : String
  line : Nat
  pattern : PrecisionPattern
  fkind : FKind
  truncLine : Nat
  tier : String
  kind : String
  rule : String
  detail : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Lift a `PrecisionFinding` from `PrecisionGate` into a strictly `SUSPECT` `PrecisionLead`. -/
def ofFinding (f : PrecisionFinding) : PrecisionLead :=
  { function := f.function
    block := f.block
    line := f.line
    pattern := f.pattern
    fkind := f.fkind
    truncLine := f.truncLine
    tier := tierSuspect
    kind := precisionKind
    rule := precisionRule
    detail := f.detail }

/-- Scan one IR function for mixed-precision narrowing leads (always `SUSPECT`). -/
def ofFunction (fn : Function) (fuel : Nat := defaultFuel) : List PrecisionLead :=
  (analyzeFunction fn fuel).map ofFinding

/-- Scan a module (or a single named kernel when `kernel = some k`) for mixed-precision narrowing
leads. Declarations with empty bodies are skipped when scanning the full module. -/
def ofModule (m : AIRLean.IR.Module) (kernel : Option String := none) (fuel : Nat := defaultFuel) :
    List (String × List PrecisionLead) :=
  let fns : List AIRLean.IR.Function := match kernel with
    | some k => m.functions.filter (fun (f : AIRLean.IR.Function) => f.name == k)
    | none => m.functions.filter (fun (f : AIRLean.IR.Function) => !f.isDecl)
  fns.map fun (f : AIRLean.IR.Function) => (f.name, ofFunction f fuel)

/-! ## JSON interface (`precision-leads`) -/

def leadJson (x : PrecisionLead) : Json :=
  Json.mkObj [
    ("function", .str x.function),
    ("block", .str x.block),
    ("line", .num x.line),
    ("pattern", .str x.pattern.code),
    ("fkind", .str (fkindLabel x.fkind)),
    ("trunc_line", .num x.truncLine),
    ("tier", .str x.tier),
    ("kind", .str x.kind),
    ("rule", .str x.rule),
    ("detail", .str x.detail),
  ]

def answer (j : Json) : Except String Json := do
  let text ← (reqStr j "text").mapError fun _ => "precision-leads: missing text"
  let kernel := jStrNE? j "kernel"
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m =>
    let ks := (ofModule m kernel).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]
    return Json.mkObj [("kernels", .arr ks.toArray)]

end AIRLean.Verdict.PrecisionLint
