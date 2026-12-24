import AIRLean.Prove.SweepDisjoint
import Lean.Data.Json

namespace AIRLean.Prove.RelSimCheck
open AIRLean.Prove.SweepDisjoint
open Lean (Json)

/-- Verified algebraic semiring carriers supported by `ParamNCert`. -/
inductive SemiringKind where
  | rat
  | int
  | bv (width : Nat)
  | tropMax
  deriving BEq, DecidableEq, Repr, Inhabited


/-- Structural validity check on `SemiringKind` (rejects degenerate 0-bit bitvectors). -/
def SemiringKind.validB : SemiringKind → Bool
  | .bv w => decide (0 < w)
  | _ => true


/-- Self-contained, JSON-serializable certificate for arbitrary-`N` GPU loop optimizations. -/
inductive ParamNCert where
  /-- `factor`-way loop unrolling with scalar tail over a lawful semiring for ALL `n : Nat`. -/
  | unroll (factor : Nat) (semiring : SemiringKind)
  /-- 2D loop interchange over disjoint write footprints / commutative semiring reductions for ALL `n : Nat`. -/
  | interchange (dimOuter dimInner : Nat) (semiring : SemiringKind := .int)
      (writeSpans : List SpanItem := [])
  /-- Strip-mining / tiling with tile size `tileSize` (+ remainder tail) for ALL `n : Nat`. -/
  | tile (tileSize : Nat) (semiring : SemiringKind := .int)
      (writeSpans : List SpanItem := [])
  /-- 2-slot double-buffered ping-pong staged loop (`unroll2 = false`: 1-step parity; `true`:
  2-phase even/odd unrolled + parity tail) for ALL `n : Nat`. -/
  | pingPong (unroll2 : Bool) (slots : Nat := 2) (stageSpans : List SpanItem := [])
  deriving BEq, DecidableEq, Repr


instance : Inhabited ParamNCert := ⟨.pingPong false 2 []⟩


/-- Pure executable Lean checker for an arbitrary-`N` `ParamNCert`. -/
def checkParamNCert : ParamNCert → Bool
  | .unroll factor sr =>
    decide (0 < factor) && sr.validB
  | .interchange dimOuter dimInner sr writeSpans =>
    decide (0 < dimOuter) && decide (0 < dimInner) && sr.validB && allDisjointSweep writeSpans
  | .tile tileSize sr writeSpans =>
    decide (0 < tileSize) && sr.validB && allDisjointSweep writeSpans
  | .pingPong _ slots stageSpans =>
    decide (slots = 2) && allDisjointSweep stageSpans


def semiringKindToJson : SemiringKind → Json
  | .rat => Json.str "rat"
  | .int => Json.str "int"
  | .bv w => Json.str s!"bv{w}"
  | .tropMax => Json.str "tropMax"


private def jsonToNat? : Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"expected non-negative integer, got {n}"
  | other => .error s!"expected non-negative integer, got {other.compress}"


def semiringKindOfJson? : Json → Except String SemiringKind
  | .str "rat" => .ok .rat
  | .str "int" => .ok .int
  | .str "tropMax" | .str "tropical" | .str "maxPlus" => .ok .tropMax
  | .str s =>
    if s.startsWith "bv" then
      let rest := (s.drop 2).toString
      match rest.toNat? with
      | some w => .ok (.bv w)
      | none => .error s!"invalid bitvector semiring width: {s}"
    else
      .error s!"unknown semiring kind: {s}"
  | j => do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "rat" => .ok .rat
    | "int" => .ok .int
    | "tropMax" => .ok .tropMax
    | "bv" =>
      let w ← j.getObjVal? "width" >>= jsonToNat?
      .ok (.bv w)
    | other => .error s!"unknown semiring kind: {other}"


def spanItemToJson (s : SpanItem) : Json :=
  Json.mkObj
    [ ("alloc", Json.num s.alloc)
    , ("lo", Json.num s.lo)
    , ("hi", Json.num s.hi)
    , ("owner", Json.num s.owner)
    , ("isWrite", Json.bool s.isWrite)
    ]


def spanItemOfJson? (j : Json) : Except String SpanItem := do
  let alloc ← j.getObjVal? "alloc" >>= jsonToNat?
  let lo ← j.getObjVal? "lo" >>= jsonToNat?
  let hi ← j.getObjVal? "hi" >>= jsonToNat?
  let owner ← j.getObjVal? "owner" >>= jsonToNat?
  let isWrite ← j.getObjValAs? Bool "isWrite"
  .ok { alloc, lo, hi, owner, isWrite }


private def parseSpanList : List Json → Except String (List SpanItem)
  | [] => .ok []
  | j :: rest => do
    let hd ← spanItemOfJson? j
    let tl ← parseSpanList rest
    .ok (hd :: tl)


private def optSpansField (j : Json) (key : String) : Except String (List SpanItem) :=
  match j.getObjVal? key with
  | .error _ => .ok []
  | .ok .null => .ok []
  | .ok (.arr arr) => parseSpanList arr.toList
  | .ok other => .error s!"expected array for {key}, got {other.compress}"


private def optSemiringField (j : Json) (key : String) (default : SemiringKind) :
    Except String SemiringKind :=
  match j.getObjVal? key with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok v => semiringKindOfJson? v


private def optNatField (j : Json) (key : String) (default : Nat) : Except String Nat :=
  match j.getObjVal? key with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok v => jsonToNat? v


/-- Serialize a `ParamNCert` to canonical JSON. -/
def ParamNCert.toJson : ParamNCert → Json
  | .unroll factor sr =>
    Json.mkObj
      [ ("kind", Json.str "unroll")
      , ("factor", Json.num factor)
      , ("semiring", semiringKindToJson sr)
      ]
  | .interchange dimOuter dimInner sr writeSpans =>
    Json.mkObj
      [ ("kind", Json.str "interchange")
      , ("dimOuter", Json.num dimOuter)
      , ("dimInner", Json.num dimInner)
      , ("semiring", semiringKindToJson sr)
      , ("writeSpans", Json.arr (writeSpans.map spanItemToJson).toArray)
      ]
  | .tile tileSize sr writeSpans =>
    Json.mkObj
      [ ("kind", Json.str "tile")
      , ("tileSize", Json.num tileSize)
      , ("semiring", semiringKindToJson sr)
      , ("writeSpans", Json.arr (writeSpans.map spanItemToJson).toArray)
      ]
  | .pingPong unroll2 slots stageSpans =>
    Json.mkObj
      [ ("kind", Json.str "pingPong")
      , ("unroll2", Json.bool unroll2)
      , ("slots", Json.num slots)
      , ("stageSpans", Json.arr (stageSpans.map spanItemToJson).toArray)
      ]


/-- Parse a `ParamNCert` from JSON. -/
def ParamNCert.ofJson? (j : Json) : Except String ParamNCert := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "unroll" =>
    let factor ← j.getObjVal? "factor" >>= jsonToNat?
    let sr ← j.getObjVal? "semiring" >>= semiringKindOfJson?
    .ok (.unroll factor sr)
  | "interchange" =>
    let dimOuter ← j.getObjVal? "dimOuter" >>= jsonToNat?
    let dimInner ← j.getObjVal? "dimInner" >>= jsonToNat?
    let sr ← optSemiringField j "semiring" .int
    let writeSpans ← optSpansField j "writeSpans"
    .ok (.interchange dimOuter dimInner sr writeSpans)
  | "tile" =>
    let tileSize ← j.getObjVal? "tileSize" >>= jsonToNat?
    let sr ← optSemiringField j "semiring" .int
    let writeSpans ← optSpansField j "writeSpans"
    .ok (.tile tileSize sr writeSpans)
  | "pingPong" | "ping-pong" =>
    let unroll2 ← j.getObjValAs? Bool "unroll2"
    let slots ← optNatField j "slots" 2
    let stageSpans ← optSpansField j "stageSpans"
    .ok (.pingPong unroll2 slots stageSpans)
  | other => .error s!"unknown ParamNCert kind: {other}"


/-- Parse a `ParamNCert` from a JSON string. -/
def ParamNCert.parseJson? (s : String) : Except String ParamNCert :=
  Json.parse s >>= ParamNCert.ofJson?


/-- High-level JSON-in / JSON-out entry point for CLI integration (`proveCheck --param-n-cert`). -/
def verifyParamNCertJson (j : Json) : Json :=
  match ParamNCert.ofJson? j with
  | .error err =>
    Json.mkObj [("ok", Json.bool false), ("status", Json.str "invalid"), ("error", Json.str err)]
  | .ok cert =>
    let ok := checkParamNCert cert
    let kindStr := match cert with
      | .unroll _ _ => "unroll"
      | .interchange _ _ _ _ => "interchange"
      | .tile _ _ _ => "tile"
      | .pingPong _ _ _ => "pingPong"
    Json.mkObj
      [ ("ok", Json.bool ok)
      , ("status", Json.str (if ok then "proved" else "rejected"))
      , ("kind", Json.str kindStr)
      , ("universalN", Json.bool ok)
      ]

end AIRLean.Prove.RelSimCheck
