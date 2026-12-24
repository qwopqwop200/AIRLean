import AIRLean.IR.Syntax
import AIRLean.IR.Parse
import AIRLean.Verdict.Py

/-!
# Static Padded-Tile `0 * NaN` Guard Linter (`TileMaskLint`)

In tiled GPU matmul, attention, and quantized kernels, out-of-bounds tile lanes loaded from a
padded buffer (which may contain stale `NaN` or `±Inf`) and then multiplied by a `0.0` mask yield
`NaN` under IEEE 754 (`0.0 * NaN = NaN`, `0.0 * Inf = NaN`) unless either the load is masked or
the product is explicitly zeroed *after* the multiply via `select(inBounds, prod, +0.0)`.

**ZERO FALSE POSITIVES BY DESIGN**:
Every lead emitted by `TileMaskLint` is strictly tier `SUSPECT` (`"suspect"`), kind `"lint-lead"`,
and rule `"tile-mask-0-mul-nan"` — NEVER `DEFINITE` or `CONFIRMED` statically. Static detection
serves strictly as a lead for guard-band `NaN`/`Inf` replay or fuzzing to decide confirmation.

## Headline theorems
* `tileMaskLint_never_definite` — every lead from `ofFunction` strictly has `tier = tierSuspect`
  (`≠ tierDefinite` and `≠ tierConfirmed`), `kind = tileMaskKind`, and `rule = tileMaskRule`.
* `tileMaskLint_sound_dataflow` — every lead `x ∈ ofFunction f` corresponds to an actual `fmul`
  or `fma` instruction in `f` whose operand flows from an actual tile-load instruction in `f` and
  lacks a post-multiply `select(_, prod, +0.0)` guard.
-/

namespace AIRLean.Verdict.TileMaskLint

open Lean AIRLean.IR

/-- Canonical tier strings matching `AIRLean.Verdict.Guards`. -/
def tierSuspect : String := "suspect"
def tierDefinite : String := "definite"
def tierConfirmed : String := "confirmed"

/-- Finding kind and rule id for padded-tile `0 * NaN` lint leads. -/
def tileMaskKind : String := "lint-lead"
def tileMaskRule : String := "tile-mask-0-mul-nan"

/-- Classification of the floating-point multiply/FMA sink instruction. -/
inductive MulOpKind where
  | fmul
  | fma
  deriving Repr, BEq, DecidableEq, Inhabited

def MulOpKind.name : MulOpKind → String
  | .fmul => "fmul"
  | .fma => "fma"

/-- One static padded-tile `0 * NaN` lint lead. Strictly `SUSPECT`-only. -/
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

/-- Provenance of a tile-loaded value: `(sourceLoadRes, sourceLoadLine)`. -/
structure LoadOrigin where
  loadRes : String
  loadLine : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Instructions of a function in text order. -/
def instrs (f : Function) : List Instr :=
  f.blocks.toList.flatMap (·.instrs.toList)

/-- True when `ty` is a floating-point scalar or vector of floating-point elements. -/
def isFloatOrFloatVec : Ty → Bool
  | .float _ => true
  | .vec _ (.float _) => true
  | _ => false

/-- True when `callee` is a Metal/AIR tile or matrix load intrinsic. -/
def isTileLoadCallee (callee : String) : Bool :=
  callee.startsWith "air.simdgroup_matrix_load" ||
  (callee.startsWith "air.tensor." && Verdict.contains callee "load") ||
  callee.startsWith "air.read_buffer" ||
  callee.startsWith "air.load."

/-- True when `i` is a tile load producing a local result `some r`:
either a floating-point `load` instruction or a Metal tile/matrix load intrinsic call. -/
def isTileLoadInstr (i : Instr) : Option String :=
  match i.res, i.op with
  | some r, .load ty _ _ =>
    if isFloatOrFloatVec ty then some r else none
  | some r, .call callee _ _ _ =>
    if isTileLoadCallee callee then some r else none
  | _, _ => none

/-- True when `callee` is an FMA / multiply-accumulate intrinsic. -/
def isFmaCallee (callee : String) : Bool :=
  callee.startsWith "llvm.fma." ||
  callee.startsWith "llvm.fmuladd." ||
  callee.startsWith "air.fma." ||
  callee.startsWith "air.simdgroup_matrix_multiply_accumulate" ||
  callee.startsWith "air.matmul2d"

/-- If `i` is an `fmul` or `fma` instruction producing a local result `some r`, return
`(r, opKind, operands)`. -/
def mulSinkInfo (i : Instr) : Option (String × MulOpKind × List Value) :=
  match i.res, i.op with
  | some r, .bin .fmul a b => some (r, .fmul, [a, b])
  | some r, .call callee _ args _ =>
    if isFmaCallee callee then some (r, .fma, args) else none
  | _, _ => none

/-- True when scalar `v` is a floating-point `+0.0` constant. -/
def isScalarPosZeroFloatVal : Value → Bool
  | .zero ty => isFloatOrFloatVec ty
  | .float (.float _) bits => bits == 0
  | _ => false

/-- True when `v` is a floating-point `+0.0` constant (either `zeroinitializer`, IEEE bits `0`,
or a constant vector of `+0.0` lanes). -/
def isPosZeroFloatVal : Value → Bool
  | .agg (.vec _ (.float _)) elems => !elems.isEmpty && elems.all isScalarPosZeroFloatVal
  | v => isScalarPosZeroFloatVal v

/-- True when `v` references local `%name`. -/
def isLocalNamed (name : String) : Value → Bool
  | .local n _ => n == name
  | _ => false

/-- True when instruction `i` is a post-multiply zero-mask guard `select(cond, mulRes, +0.0)` or
`select(cond, +0.0, mulRes)`. -/
def isPostMulZeroSelect (mulRes : String) (i : Instr) : Bool :=
  match i.op with
  | .select _ t f =>
    (isLocalNamed mulRes t && isPosZeroFloatVal f) ||
    (isPosZeroFloatVal t && isLocalNamed mulRes f)
  | _ => false

/-- True when the function body contains a post-multiply `select(_, mulRes, +0.0)` guard for
`mulRes`. -/
def hasPostMulZeroSelect (xs : List Instr) (mulRes : String) : Bool :=
  xs.any (isPostMulZeroSelect mulRes)

/-- Lookup a local's `LoadOrigin` in an association list `env`. -/
def lookupOrigin (env : List (String × LoadOrigin)) (v : Value) : Option LoadOrigin :=
  match v with
  | .local n _ => (env.find? (fun p => p.1 == n)).map (·.2)
  | _ => none

/-- First `LoadOrigin` among a list of operand values. -/
def firstOrigin (env : List (String × LoadOrigin)) (vs : List Value) : Option LoadOrigin :=
  vs.findSome? (lookupOrigin env)

/-- Transparent pass-through instructions that propagate a tile-loaded value without neutralizing
NaN (casts, vector lane extracts/inserts/shuffles, freeze, fneg, phi). Note that a `select` with
`+0.0` does NOT neutralize a loaded NaN on the live arm if that arm is selected, unless the select
is specifically guarding the load; here we conservatively track transparent value forwarding
(`cast`, `extractelement`, `insertelement`, `shufflevector`, `extractvalue`, `freeze`, `fneg`,
`phi`) so dataflow provenance is exact and auditable. -/
def passThroughOperands (op : Op) : List Value :=
  match op with
  | .cast _ v _ => [v]
  | .fneg v => [v]
  | .freeze v => [v]
  | .extractelement v _ => [v]
  | .insertelement v elt _ => [v, elt]
  | .shufflevector a b _ => [a, b]
  | .extractvalue agg _ => [agg]
  | .phi inc => inc.map (·.1)
  | _ => []

/-- Single forward pass collecting tile-load origins and propagating them through pass-through
instructions. -/
def collectOriginsStep (xs : List Instr) (env : List (String × LoadOrigin)) :
    List (String × LoadOrigin) :=
  xs.foldl (fun acc i =>
    match isTileLoadInstr i with
    | some r =>
      if acc.any (fun p => p.1 == r) then acc
      else (r, { loadRes := r, loadLine := i.line }) :: acc
    | none =>
      match i.res with
      | some r =>
        if acc.any (fun p => p.1 == r) then acc
        else match firstOrigin acc (passThroughOperands i.op) with
          | some orig => (r, orig) :: acc
          | none => acc
      | none => acc) env

/-- Bounded fixed-point dataflow provenance of tile-loaded values (2 passes handle forward defs
plus loop-carried `phi` back-edges cleanly and totally). -/
def collectTileLoadOrigins (xs : List Instr) : List (String × LoadOrigin) :=
  collectOriginsStep xs (collectOriginsStep xs [])

/-- Scan one AIR `Function` for unguarded tile-load → `fmul`/`fma` `0 * NaN` risks.
Always emits strictly `SUSPECT` leads. -/
def ofFunction (f : Function) : List TileMaskLead :=
  let xs := instrs f
  let origins := collectTileLoadOrigins xs
  xs.filterMap fun i =>
    match mulSinkInfo i with
    | some (mulRes, opKind, args) =>
      if hasPostMulZeroSelect xs mulRes then
        none
      else
        match firstOrigin origins args with
        | some orig =>
          some {
            function := f.name
            line := i.line
            mulRes := mulRes
            loadLine := orig.loadLine
            loadRes := orig.loadRes
            opKind := opKind
            tier := tierSuspect
            kind := tileMaskKind
            rule := tileMaskRule
          }
        | none => none
    | none => none

/-- Scan all non-declaration functions in a module (or one named kernel). -/
def leads (m : AIRLean.IR.Module) (kernel : Option String := none) :
    List (String × List TileMaskLead) :=
  let fns : List AIRLean.IR.Function := match kernel with
    | some k => m.functions.filter (fun (f : AIRLean.IR.Function) => f.name == k)
    | none => m.functions.filter (fun (f : AIRLean.IR.Function) => !f.isDecl)
  fns.map fun (f : AIRLean.IR.Function) => (f.name, ofFunction f)

/-! ## Soundness & Zero-FP tier-safety proofs -/

/-- **Zero-FP tier invariant**: static `TileMaskLint` NEVER emits `DEFINITE` or `CONFIRMED`; every
lead strictly has `tier = tierSuspect` (`"suspect"`), `kind = tileMaskKind`, and
`rule = tileMaskRule`. -/
theorem tileMaskLint_never_definite (f : Function) :
    ∀ x ∈ ofFunction f,
      x.tier = tierSuspect ∧
      x.tier ≠ tierDefinite ∧
      x.tier ≠ tierConfirmed ∧
      x.kind = tileMaskKind ∧
      x.rule = tileMaskRule := by
  intro x hx
  unfold ofFunction at hx
  rw [List.mem_filterMap] at hx
  obtain ⟨i, _, hi⟩ := hx
  cases hm : mulSinkInfo i with
  | none => simp [hm] at hi
  | some info =>
    rcases info with ⟨mulRes, opKind, args⟩
    simp only [hm] at hi
    split at hi
    · cases hi
    · cases ho : firstOrigin (collectTileLoadOrigins (instrs f)) args with
      | none => simp [ho] at hi
      | some orig =>
        simp only [ho, Option.some.injEq] at hi
        subst hi
        exact ⟨rfl, (by decide : tierSuspect ≠ tierDefinite),
          (by decide : tierSuspect ≠ tierConfirmed), rfl, rfl⟩

/-- Every `(name, orig)` entry inserted into the dataflow map by `collectOriginsStep` corresponds
to an actual tile-load instruction in `xs` (assuming every pre-existing entry in `env` does). -/
private theorem collectOriginsStep_valid (xs : List Instr) :
    ∀ (ys : List Instr) (env : List (String × LoadOrigin)),
      (∀ y ∈ ys, y ∈ xs) →
      (∀ p ∈ env, ∃ ld ∈ xs, ld.line = p.2.loadLine ∧ isTileLoadInstr ld = some p.2.loadRes) →
      ∀ p ∈ ys.foldl (fun acc i =>
        match isTileLoadInstr i with
        | some r =>
          if acc.any (fun q => q.1 == r) then acc
          else (r, { loadRes := r, loadLine := i.line }) :: acc
        | none =>
          match i.res with
          | some r =>
            if acc.any (fun q => q.1 == r) then acc
            else match firstOrigin acc (passThroughOperands i.op) with
              | some orig => (r, orig) :: acc
              | none => acc
          | none => acc) env,
        ∃ ld ∈ xs, ld.line = p.2.loadLine ∧ isTileLoadInstr ld = some p.2.loadRes := by
  intro ys
  induction ys with
  | nil =>
    intro env _ hinv p hp
    exact hinv p hp
  | cons y rest ih =>
    intro env hsub hinv p hp
    simp only [List.foldl] at hp
    have hy : y ∈ xs := hsub y (List.mem_cons_self ..)
    have hrest : ∀ z ∈ rest, z ∈ xs := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
    apply ih _ hrest _ p hp
    intro q hq
    cases hld : isTileLoadInstr y with
    | some r =>
      simp only [hld] at hq
      split at hq
      · exact hinv q hq
      · rcases List.mem_cons.mp hq with rfl | hmem
        · exact ⟨y, hy, rfl, hld⟩
        · exact hinv q hmem
    | none =>
      simp only [hld] at hq
      cases hres : y.res with
      | none =>
        simp only [hres] at hq
        exact hinv q hq
      | some r =>
        simp only [hres] at hq
        split at hq
        · exact hinv q hq
        · cases hfo : firstOrigin env (passThroughOperands y.op) with
          | none =>
            simp only [hfo] at hq
            exact hinv q hq
          | some orig =>
            simp only [hfo] at hq
            rcases List.mem_cons.mp hq with rfl | hmem
            · unfold firstOrigin at hfo
              rw [List.findSome?_eq_some_iff] at hfo
              obtain ⟨_, v, _, _, hv, _⟩ := hfo
              cases v with
              | «local» n _ =>
                simp only [lookupOrigin, Option.map_eq_some_iff] at hv
                obtain ⟨pair, hfind, horig⟩ := hv
                have hpmem := List.mem_of_find?_eq_some hfind
                rw [← horig]
                exact hinv pair hpmem
              | _ => simp [lookupOrigin] at hv
            · exact hinv q hmem

private theorem collectTileLoadOrigins_valid (xs : List Instr) :
    ∀ p ∈ collectTileLoadOrigins xs,
      ∃ ld ∈ xs, ld.line = p.2.loadLine ∧ isTileLoadInstr ld = some p.2.loadRes := by
  unfold collectTileLoadOrigins collectOriginsStep
  have h1 := collectOriginsStep_valid xs xs [] (fun _ h => h) (fun _ h => by cases h)
  exact collectOriginsStep_valid xs xs _ (fun _ h => h) h1

/-- **Dataflow soundness of `TileMaskLint`**: every lead `x ∈ ofFunction f` corresponds to:
1. an actual `fmul`/`fma` sink instruction `i ∈ instrs f` at line `x.line` producing `x.mulRes`,
2. an actual tile-load instruction `ld ∈ instrs f` at line `x.loadLine` producing `x.loadRes`
   whose provenance reaches an operand of `i` in `collectTileLoadOrigins (instrs f)`, and
3. the absence of any post-multiply `select(_, x.mulRes, +0.0)` guard in `instrs f`. -/
theorem tileMaskLint_sound_dataflow {f : Function} {x : TileMaskLead} (h : x ∈ ofFunction f) :
    x.function = f.name ∧
    hasPostMulZeroSelect (instrs f) x.mulRes = false ∧
    (∃ i ∈ instrs f, i.line = x.line ∧
      ∃ args, mulSinkInfo i = some (x.mulRes, x.opKind, args) ∧
        firstOrigin (collectTileLoadOrigins (instrs f)) args = some ⟨x.loadRes, x.loadLine⟩) ∧
    (∃ ld ∈ instrs f, ld.line = x.loadLine ∧ isTileLoadInstr ld = some x.loadRes) := by
  unfold ofFunction at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, hi, heq⟩ := h
  cases hm : mulSinkInfo i with
  | none => simp [hm] at heq
  | some info =>
    rcases info with ⟨mulRes, opKind, args⟩
    simp only [hm] at heq
    cases hguard : hasPostMulZeroSelect (instrs f) mulRes with
    | true => simp [hguard] at heq
    | false =>
      simp only [hguard, Bool.false_eq_true, ↓reduceIte] at heq
      cases ho : firstOrigin (collectTileLoadOrigins (instrs f)) args with
      | none => simp [ho] at heq
      | some orig =>
        simp only [ho, Option.some.injEq] at heq
        subst heq
        refine ⟨rfl, hguard, ⟨i, hi, rfl, args, hm, ho⟩, ?_⟩
        unfold firstOrigin at ho
        rw [List.findSome?_eq_some_iff] at ho
        obtain ⟨_, v, _, _, hv, _⟩ := ho
        cases v with
        | «local» n _ =>
          simp only [lookupOrigin, Option.map_eq_some_iff] at hv
          obtain ⟨pair, hfind, hpair⟩ := hv
          have hmem := List.mem_of_find?_eq_some hfind
          have hld := collectTileLoadOrigins_valid (instrs f) pair hmem
          rw [hpair] at hld
          exact hld
        | _ => simp [lookupOrigin] at hv

/-! ## JSON interface (mirroring `SentinelLint.lean`) -/

def leadJson (x : TileMaskLead) : Json :=
  Json.mkObj [
    ("line", .num x.line),
    ("mul_res", .str x.mulRes),
    ("load_line", .num x.loadLine),
    ("load_res", .str x.loadRes),
    ("op_kind", .str x.opKind.name),
    ("tier", .str x.tier),
    ("kind", .str x.kind),
    ("rule", .str x.rule)
  ]

def answer (j : Json) : Except String Json := do
  let text ← match Verdict.get j "text" with
    | .str s => pure s
    | _ => throw "tile-mask-leads: missing text"
  let kernel : Option String := match Verdict.get j "kernel" with
    | .str s => if s.isEmpty then none else some s
    | _ => none
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m =>
    let ks := (leads m kernel).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]
    return Json.mkObj [("kernels", .arr ks.toArray)]

end AIRLean.Verdict.TileMaskLint
