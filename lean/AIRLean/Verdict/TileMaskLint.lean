import AIRLean.JsonUtil
import AIRLean.IR.Syntax
import AIRLean.IR.Parse
import AIRLean.Verdict.Py

/-! # Static Padded-Tile `0 * NaN` Guard Linter (`TileMaskLint`, strictly `SUSPECT`) -/

namespace AIRLean.Verdict.TileMaskLint
open Lean AIRLean.IR AIRLean.JsonUtil

def tierSuspect : String := "suspect"
def tierDefinite : String := "definite"
def tierConfirmed : String := "confirmed"
def tileMaskKind : String := "lint-lead"
def tileMaskRule : String := "tile-mask-0-mul-nan"

inductive MulOpKind where | fmul | fma
  deriving Repr, BEq, DecidableEq, Inhabited

def MulOpKind.name : MulOpKind → String | .fmul => "fmul" | .fma => "fma"

structure TileMaskLead where
  function : String
  line : Nat
  mulRes : String
  loadLine : Nat
  loadRes : String
  opKind : MulOpKind
  tier : String
  kind : String
  rule : String
  deriving Repr, BEq, DecidableEq, Inhabited

structure LoadOrigin where
  loadRes : String
  loadLine : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def instrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

def isFloatOrFloatVec : Ty → Bool
  | .float _ | .vec _ (.float _) => true | _ => false

private def tileLoadPrefixes : List String :=
  ["air.simdgroup_matrix_load", "air.read_buffer", "air.load."]

def isTileLoadCallee (callee : String) : Bool :=
  tileLoadPrefixes.any (callee.startsWith ·) ||
    (callee.startsWith "air.tensor." && Verdict.contains callee "load")

def isTileLoadInstr (i : Instr) : Option String :=
  match i.res, i.op with
  | some r, .load ty _ _ => if isFloatOrFloatVec ty then some r else none
  | some r, .call callee _ _ _ => if isTileLoadCallee callee then some r else none
  | _, _ => none

private def fmaPrefixes : List String :=
  ["llvm.fma.", "llvm.fmuladd.", "air.fma.", "air.simdgroup_matrix_multiply_accumulate", "air.matmul2d"]

def isFmaCallee (callee : String) : Bool := fmaPrefixes.any (callee.startsWith ·)

def mulSinkInfo (i : Instr) : Option (String × MulOpKind × List Value) :=
  match i.res, i.op with
  | some r, .bin .fmul a b => some (r, .fmul, [a, b])
  | some r, .call callee _ args _ => if isFmaCallee callee then some (r, .fma, args) else none
  | _, _ => none

def isScalarPosZeroFloatVal : Value → Bool
  | .zero ty => isFloatOrFloatVec ty
  | .float (.float _) bits => bits == 0
  | _ => false

def isPosZeroFloatVal : Value → Bool
  | .agg (.vec _ (.float _)) elems => !elems.isEmpty && elems.all isScalarPosZeroFloatVal
  | v => isScalarPosZeroFloatVal v

def isLocalNamed (name : String) : Value → Bool | .local n _ => n == name | _ => false

def isPostMulZeroSelect (mulRes : String) (i : Instr) : Bool :=
  match i.op with
  | .select _ t f =>
    (isLocalNamed mulRes t && isPosZeroFloatVal f) || (isPosZeroFloatVal t && isLocalNamed mulRes f)
  | _ => false

def hasPostMulZeroSelect (xs : List Instr) (mulRes : String) : Bool := xs.any (isPostMulZeroSelect mulRes)

def lookupOrigin (env : List (String × LoadOrigin)) : Value → Option LoadOrigin
  | .local n _ => (env.find? (·.1 == n)).map (·.2)
  | _ => none

def firstOrigin (env : List (String × LoadOrigin)) (vs : List Value) : Option LoadOrigin :=
  vs.findSome? (lookupOrigin env)

def passThroughOperands : Op → List Value
  | .cast _ v _ | .fneg v | .freeze v | .extractelement v _ => [v]
  | .insertelement v elt _ => [v, elt]
  | .shufflevector a b _ => [a, b]
  | .extractvalue agg _ => [agg]
  | .phi inc => inc.map (·.1)
  | _ => []

private def collectOriginsStepOne (acc : List (String × LoadOrigin)) (i : Instr) : List (String × LoadOrigin) :=
  let addIfNew (r : String) (o : LoadOrigin) := if acc.any (·.1 == r) then acc else (r, o) :: acc
  match isTileLoadInstr i with
  | some r => addIfNew r ⟨r, i.line⟩
  | none => match i.res with
    | some r => match firstOrigin acc (passThroughOperands i.op) with
      | some orig => addIfNew r orig | none => acc
    | none => acc

def collectOriginsStep (xs : List Instr) (env : List (String × LoadOrigin)) : List (String × LoadOrigin) :=
  xs.foldl collectOriginsStepOne env

def collectTileLoadOrigins (xs : List Instr) : List (String × LoadOrigin) :=
  collectOriginsStep xs (collectOriginsStep xs [])

def ofFunction (f : Function) : List TileMaskLead :=
  let xs := instrs f
  let origins := collectTileLoadOrigins xs
  xs.filterMap fun i =>
    match mulSinkInfo i with
    | some (mulRes, opKind, args) =>
      if hasPostMulZeroSelect xs mulRes then none
      else (firstOrigin origins args).map fun orig =>
        { function := f.name, line := i.line, mulRes, loadLine := orig.loadLine, loadRes := orig.loadRes,
          opKind, tier := tierSuspect, kind := tileMaskKind, rule := tileMaskRule }
    | none => none

def leads (m : AIRLean.IR.Module) (kernel : Option String := none) : List (String × List TileMaskLead) :=
  (m.functions.filter fun f => match kernel with | some k => f.name == k | none => !f.isDecl).map
    fun f => (f.name, ofFunction f)

/-! ## Soundness & Zero-FP tier-safety proofs -/

theorem tileMaskLint_never_definite (f : Function) :
    ∀ x ∈ ofFunction f,
      x.tier = tierSuspect ∧ x.tier ≠ tierDefinite ∧ x.tier ≠ tierConfirmed ∧
      x.kind = tileMaskKind ∧ x.rule = tileMaskRule := fun x hx => by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hx
  cases hm : mulSinkInfo i with
  | none => simp [hm] at hi
  | some info =>
    rcases info with ⟨mulRes, opKind, args⟩; simp only [hm] at hi
    split at hi; · cases hi
    obtain ⟨orig, _, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨rfl, (by decide : tierSuspect ≠ tierDefinite), (by decide : tierSuspect ≠ tierConfirmed), rfl, rfl⟩

private theorem firstOrigin_mem {env : List (String × LoadOrigin)} {vs : List Value} {orig : LoadOrigin}
    (h : firstOrigin env vs = some orig) : ∃ p ∈ env, p.2 = orig := by
  obtain ⟨_, v, _, _, hv, _⟩ := List.findSome?_eq_some_iff.mp h
  cases v with
  | «local» n _ =>
    obtain ⟨p, hfind, hp⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨p, List.mem_of_find?_eq_some hfind, hp⟩
  | _ => simp [lookupOrigin] at hv

private theorem collectOriginsStep_valid (xs : List Instr) :
    ∀ (ys : List Instr) (env : List (String × LoadOrigin)),
      (∀ y ∈ ys, y ∈ xs) →
      (∀ p ∈ env, ∃ ld ∈ xs, ld.line = p.2.loadLine ∧ isTileLoadInstr ld = some p.2.loadRes) →
      ∀ p ∈ ys.foldl collectOriginsStepOne env,
        ∃ ld ∈ xs, ld.line = p.2.loadLine ∧ isTileLoadInstr ld = some p.2.loadRes
  | [], _, _, hinv, p, hp => hinv p hp
  | y :: rest, env, hsub, hinv, p, hp => by
    apply collectOriginsStep_valid xs rest _ (fun z hz => hsub z (.tail _ hz)) _ p hp
    intro q hq; unfold collectOriginsStepOne at hq; dsimp only at hq
    cases hld : isTileLoadInstr y with
    | some r =>
      simp only [hld] at hq; split at hq
      · exact hinv q hq
      · rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨y, hsub y (.head _), rfl, hld⟩
        · exact hinv q hm
    | none =>
      simp only [hld] at hq
      cases hres : y.res with
      | none => simp only [hres] at hq; exact hinv q hq
      | some r =>
        simp only [hres] at hq
        cases hfo : firstOrigin env (passThroughOperands y.op) with
        | none => simp only [hfo] at hq; exact hinv q hq
        | some orig =>
          simp only [hfo] at hq; split at hq
          · exact hinv q hq
          · rcases List.mem_cons.mp hq with rfl | hm
            · obtain ⟨pair, hp, horig⟩ := firstOrigin_mem hfo; rw [← horig]; exact hinv pair hp
            · exact hinv q hm

private theorem collectTileLoadOrigins_valid (xs : List Instr) :
    ∀ p ∈ collectTileLoadOrigins xs,
      ∃ ld ∈ xs, ld.line = p.2.loadLine ∧ isTileLoadInstr ld = some p.2.loadRes :=
  collectOriginsStep_valid xs xs _ (fun _ h => h)
    (collectOriginsStep_valid xs xs [] (fun _ h => h) (fun _ h => by cases h))

theorem tileMaskLint_sound_dataflow {f : Function} {x : TileMaskLead} (h : x ∈ ofFunction f) :
    x.function = f.name ∧ hasPostMulZeroSelect (instrs f) x.mulRes = false ∧
    (∃ i ∈ instrs f, i.line = x.line ∧
      ∃ args, mulSinkInfo i = some (x.mulRes, x.opKind, args) ∧
        firstOrigin (collectTileLoadOrigins (instrs f)) args = some ⟨x.loadRes, x.loadLine⟩) ∧
    (∃ ld ∈ instrs f, ld.line = x.loadLine ∧ isTileLoadInstr ld = some x.loadRes) := by
  obtain ⟨i, hi, heq⟩ := List.mem_filterMap.mp h
  cases hm : mulSinkInfo i with
  | none => simp [hm] at heq
  | some info =>
    rcases info with ⟨mulRes, opKind, args⟩; simp only [hm] at heq
    cases hguard : hasPostMulZeroSelect (instrs f) mulRes with
    | true => simp [hguard] at heq
    | false =>
      simp only [hguard, Bool.false_eq_true, ↓reduceIte] at heq
      obtain ⟨orig, ho, rfl⟩ := Option.map_eq_some_iff.mp heq
      obtain ⟨pair, hpmem, hpeq⟩ := firstOrigin_mem ho
      exact ⟨rfl, hguard, ⟨i, hi, rfl, args, hm, ho⟩, hpeq ▸ collectTileLoadOrigins_valid (instrs f) pair hpmem⟩

/-! ## JSON interface -/

def leadJson (x : TileMaskLead) : Json :=
  Json.mkObj [("line", .num x.line), ("mul_res", .str x.mulRes), ("load_line", .num x.loadLine),
    ("load_res", .str x.loadRes), ("op_kind", .str x.opKind.name),
    ("tier", .str x.tier), ("kind", .str x.kind), ("rule", .str x.rule)]

def answer (j : Json) : Except String Json := do
  let text ← (reqStr j "text").mapError fun _ => "tile-mask-leads: missing text"
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m => return Json.mkObj [("kernels", .arr ((leads m (jStrNE? j "kernel")).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]).toArray)]

end AIRLean.Verdict.TileMaskLint
