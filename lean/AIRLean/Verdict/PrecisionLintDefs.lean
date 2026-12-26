import AIRLean.JsonUtil
import AIRLean.IR.Syntax
import AIRLean.IR.Parse
import AIRLean.Prove.PrecisionGateDefs

/-! # Runtime mixed-precision narrowing lint definitions (`Verdict/PrecisionLintDefs.lean`) -/

namespace AIRLean.Verdict.PrecisionLint
open Lean AIRLean.IR AIRLean.Prove AIRLean.JsonUtil

def tierSuspect : String := "suspect"
def tierDefinite : String := "definite"
def tierConfirmed : String := "confirmed"
def precisionKind : String := "lint-lead"
def precisionRule : String := "precision-narrowing-lead"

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

def ofFinding (f : PrecisionFinding) : PrecisionLead :=
  { function := f.function, block := f.block, line := f.line, pattern := f.pattern,
    fkind := f.fkind, truncLine := f.truncLine, tier := tierSuspect,
    kind := precisionKind, rule := precisionRule, detail := f.detail }

def ofFunction (fn : Function) (fuel : Nat := defaultFuel) : List PrecisionLead :=
  (analyzeFunction fn fuel).map ofFinding

def ofModule (m : AIRLean.IR.Module) (kernel : Option String := none) (fuel : Nat := defaultFuel) :
    List (String × List PrecisionLead) :=
  (m.functions.filter fun f => match kernel with | some k => f.name == k | none => !f.isDecl).map
    fun f => (f.name, ofFunction f fuel)

def leadJson (x : PrecisionLead) : Json :=
  Json.mkObj [("function", .str x.function), ("block", .str x.block), ("line", .num x.line),
    ("pattern", .str x.pattern.code), ("fkind", .str (fkindLabel x.fkind)),
    ("trunc_line", .num x.truncLine), ("tier", .str x.tier), ("kind", .str x.kind),
    ("rule", .str x.rule), ("detail", .str x.detail)]

def answer (j : Json) : Except String Json := do
  let text ← (reqStr j "text").mapError fun _ => "precision-leads: missing text"
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m => return Json.mkObj [("kernels", .arr ((ofModule m (jStrNE? j "kernel")).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]).toArray)]

end AIRLean.Verdict.PrecisionLint
