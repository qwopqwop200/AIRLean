import AIRLean.Prove.SweepDisjointDefs
import Lean.Data.Json
import AIRLean.JsonUtil

namespace AIRLean.Prove.RelSimCheck
open AIRLean.Prove.SweepDisjoint AIRLean.JsonUtil
open Lean (Json)

inductive SemiringKind where
  | rat | int | bv (width : Nat) | tropMax
  deriving BEq, DecidableEq, Repr, Inhabited

def SemiringKind.validB : SemiringKind → Bool | .bv w => decide (0 < w) | _ => true

inductive ParamNCert where
  | unroll (factor : Nat) (semiring : SemiringKind)
  | interchange (dimOuter dimInner : Nat) (semiring : SemiringKind := .int) (writeSpans : List SpanItem := [])
  | tile (tileSize : Nat) (semiring : SemiringKind := .int) (writeSpans : List SpanItem := [])
  | pingPong (unroll2 : Bool) (slots : Nat := 2) (stageSpans : List SpanItem := [])
  deriving BEq, DecidableEq, Repr

instance : Inhabited ParamNCert := ⟨.pingPong false 2 []⟩

def checkParamNCert : ParamNCert → Bool
  | .unroll factor sr => decide (0 < factor) && sr.validB
  | .interchange dimOuter dimInner sr writeSpans =>
    decide (0 < dimOuter) && decide (0 < dimInner) && sr.validB && allDisjointSweep writeSpans
  | .tile tileSize sr writeSpans => decide (0 < tileSize) && sr.validB && allDisjointSweep writeSpans
  | .pingPong _ slots stageSpans => decide (slots = 2) && allDisjointSweep stageSpans

def semiringKindToJson : SemiringKind → Json
  | .rat => .str "rat" | .int => .str "int" | .bv w => .str s!"bv{w}" | .tropMax => .str "tropMax"

def semiringKindOfJson? : Json → Except String SemiringKind
  | .str "rat" => .ok .rat
  | .str "int" => .ok .int
  | .str "tropMax" | .str "tropical" | .str "maxPlus" => .ok .tropMax
  | .str s =>
    if s.startsWith "bv" then
      match (s.drop 2).toString.toNat? with
      | some w => .ok (.bv w)
      | none => .error s!"invalid bitvector semiring width: {s}"
    else .error s!"unknown semiring kind: {s}"
  | j => do
    match ← reqStr j "kind" with
    | "rat" => .ok .rat | "int" => .ok .int | "tropMax" => .ok .tropMax
    | "bv" => .ok (.bv (← reqNat j "width"))
    | other => .error s!"unknown semiring kind: {other}"

def spanItemToJson (s : SpanItem) : Json :=
  Json.mkObj [("alloc", .num s.alloc), ("lo", .num s.lo), ("hi", .num s.hi),
    ("owner", .num s.owner), ("isWrite", .bool s.isWrite)]

def spanItemOfJson? (j : Json) : Except String SpanItem := do
  pure { alloc := ← reqNat j "alloc", lo := ← reqNat j "lo", hi := ← reqNat j "hi",
         owner := ← reqNat j "owner", isWrite := ← reqBool j "isWrite" }

private def optSpansField (j : Json) (key : String) : Except String (List SpanItem) :=
  if (jFirst? j [key]).isNone then .ok [] else reqArr j key >>= (·.mapM spanItemOfJson?)

private def optSemiringField (j : Json) (key : String) (default : SemiringKind) :
    Except String SemiringKind :=
  match jFirst? j [key] with | none => .ok default | some v => semiringKindOfJson? v

def ParamNCert.toJson : ParamNCert → Json
  | .unroll factor sr =>
    Json.mkObj [("kind", .str "unroll"), ("factor", .num factor), ("semiring", semiringKindToJson sr)]
  | .interchange dimOuter dimInner sr writeSpans =>
    Json.mkObj [("kind", .str "interchange"), ("dimOuter", .num dimOuter), ("dimInner", .num dimInner),
      ("semiring", semiringKindToJson sr), ("writeSpans", .arr (writeSpans.map spanItemToJson).toArray)]
  | .tile tileSize sr writeSpans =>
    Json.mkObj [("kind", .str "tile"), ("tileSize", .num tileSize),
      ("semiring", semiringKindToJson sr), ("writeSpans", .arr (writeSpans.map spanItemToJson).toArray)]
  | .pingPong unroll2 slots stageSpans =>
    Json.mkObj [("kind", .str "pingPong"), ("unroll2", .bool unroll2), ("slots", .num slots),
      ("stageSpans", .arr (stageSpans.map spanItemToJson).toArray)]

def ParamNCert.ofJson? (j : Json) : Except String ParamNCert := do
  match ← reqStr j "kind" with
  | "unroll" => .ok (.unroll (← reqNat j "factor") (← reqField j "semiring" >>= semiringKindOfJson?))
  | "interchange" =>
    .ok (.interchange (← reqNat j "dimOuter") (← reqNat j "dimInner")
      (← optSemiringField j "semiring" .int) (← optSpansField j "writeSpans"))
  | "tile" =>
    .ok (.tile (← reqNat j "tileSize") (← optSemiringField j "semiring" .int) (← optSpansField j "writeSpans"))
  | "pingPong" | "ping-pong" =>
    let slots ← if (jFirst? j ["slots"]).isNone then .ok 2 else reqNat j "slots"
    .ok (.pingPong (← reqBool j "unroll2") slots (← optSpansField j "stageSpans"))
  | other => .error s!"unknown ParamNCert kind: {other}"

def ParamNCert.parseJson? (s : String) : Except String ParamNCert := Json.parse s >>= ParamNCert.ofJson?

def verifyParamNCertJson (j : Json) : Json :=
  match ParamNCert.ofJson? j with
  | .error err => Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok cert =>
    let ok := checkParamNCert cert
    let kindStr := match cert with
      | .unroll _ _ => "unroll" | .interchange _ _ _ _ => "interchange"
      | .tile _ _ _ => "tile" | .pingPong _ _ _ => "pingPong"
    Json.mkObj [("ok", .bool ok), ("status", .str (if ok then "proved" else "rejected")),
      ("kind", .str kindStr), ("universalN", .bool ok)]

end AIRLean.Prove.RelSimCheck
