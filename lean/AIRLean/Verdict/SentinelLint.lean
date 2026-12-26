import AIRLean.JsonUtil
import AIRLean.IR.Syntax
import AIRLean.IR.Parse

/-! # Identity-sentinel lint (`sentinel-leads`, strictly `SUSPECT`) -/

namespace AIRLean.Verdict.SentinelLint
open Lean AIRLean.IR AIRLean.JsonUtil

inductive Dir where | max | min
  deriving Repr, DecidableEq

def Dir.name : Dir → String | .max => "max" | .min => "min"

def fkindName : FKind → String
  | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"

def isFiniteSentinelBits (dir : Dir) (fk : FKind) (bits : Nat) : Bool :=
  let (signShift, expShift, expMask, minExp) := match fk with
    | .half => (15, 10, 0x1F, 28) | .bfloat => (15, 7, 0xFF, 140)
    | .float => (31, 23, 0xFF, 140) | .double => (63, 52, 0x7FF, 1036)
  let sign := (bits >>> signShift) &&& 1; let exp := (bits >>> expShift) &&& expMask
  sign == (match dir with | .max => 1 | .min => 0) && exp < expMask && minExp ≤ exp

def sentinelOfVal (dir : Dir) : Value → Option (FKind × Nat)
  | .float (.float fk) bits => if isFiniteSentinelBits dir fk bits then some (fk, bits) else none
  | _ => none

private def maxRedPrefixes : List String :=
  ["air.simd_max.", "air.quad_max.", "air.fmax.", "llvm.maxnum.", "llvm.maximum."]

private def minRedPrefixes : List String :=
  ["air.simd_min.", "air.quad_min.", "air.fmin.", "llvm.minnum.", "llvm.minimum."]

def redDir (callee : String) : Option Dir :=
  if maxRedPrefixes.any (callee.startsWith ·) then some .max
  else if minRedPrefixes.any (callee.startsWith ·) then some .min else none

structure SentinelLead where
  function : String
  line : Nat
  dir : Dir
  fkind : FKind
  bits : Nat
  seedLine : Nat
  callee : String
  deriving Repr, BEq

structure Seed where
  dir : Dir
  fkind : FKind
  bits : Nat
  line : Nat
  deriving Repr, BEq

def findSentinelIn (dir : Dir) (vs : List Value) : Option (FKind × Nat) :=
  vs.findSome? (sentinelOfVal dir)

private def seedsFromVals (r : String) (line : Nat) (vs : List Value) : List (String × Seed) :=
  ([.max, .min] : List Dir).filterMap fun dir =>
    (findSentinelIn dir vs).map fun (fk, b) => (r, ⟨dir, fk, b, line⟩)

def seedsOf (i : Instr) : List (String × Seed) :=
  match i.res, i.op with
  | some r, .phi inc => seedsFromVals r i.line (inc.map (·.1))
  | some r, .select _ t f => seedsFromVals r i.line [t, f]
  | _, _ => []

def operandSeed (dir : Dir) (seeds : List (String × Seed)) (callLine : Nat) : Value → Option (FKind × Nat × Nat)
  | .local n _ => (seeds.find? fun p => p.1 == n && p.2.dir == dir).map fun (_, s) => (s.fkind, s.bits, s.line)
  | v => (sentinelOfVal dir v).map fun (fk, b) => (fk, b, callLine)

def instrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

def ofFunction (f : Function) : List SentinelLead :=
  let xs := instrs f; let seeds := xs.flatMap seedsOf
  xs.filterMap fun i => match i.op with
    | .call callee _ args _ =>
      (redDir callee).bind fun dir =>
        (args.findSome? (operandSeed dir seeds i.line)).map fun (fk, bits, sl) =>
          ⟨f.name, i.line, dir, fk, bits, sl, callee⟩
    | _ => none

def leads (m : AIRLean.IR.Module) (kernel : Option String := none) : List (String × List SentinelLead) :=
  (m.functions.filter fun f => match kernel with | some k => f.name == k | none => !f.isDecl).map
    fun f => (f.name, ofFunction f)

/-! ## Soundness -/

private theorem sentinelOfVal_sound {dir : Dir} {v : Value} {fk : FKind} {b : Nat}
    (h : sentinelOfVal dir v = some (fk, b)) : isFiniteSentinelBits dir fk b = true := by
  cases v <;> simp only [sentinelOfVal] at h <;> try cases h
  rename_i ty _; cases ty <;> simp only [] at h <;> try cases h
  split at h <;> simp_all

private theorem findSentinelIn_sound {dir : Dir} {vs : List Value} {fk : FKind} {b : Nat}
    (h : findSentinelIn dir vs = some (fk, b)) : isFiniteSentinelBits dir fk b = true := by
  obtain ⟨_, _, _, _, hv, _⟩ := List.findSome?_eq_some_iff.mp h; exact sentinelOfVal_sound hv

private theorem seedsFromVals_sound {r : String} {line : Nat} {vs : List Value} {q : String × Seed}
    (h : q ∈ seedsFromVals r line vs) : isFiniteSentinelBits q.2.dir q.2.fkind q.2.bits = true := by
  obtain ⟨dir, _, hd⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨fk, b⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact findSentinelIn_sound hf

private theorem seedsOf_sound {j : Instr} {q : String × Seed} (h : q ∈ seedsOf j) :
    isFiniteSentinelBits q.2.dir q.2.fkind q.2.bits = true := by
  unfold seedsOf at h; split at h <;> first | exact seedsFromVals_sound h | cases h

theorem ofFunction_sound {f : Function} {x : SentinelLead} (h : x ∈ ofFunction f) :
    x.function = f.name ∧ isFiniteSentinelBits x.dir x.fkind x.bits = true ∧
    ∃ i ∈ instrs f, i.line = x.line ∧
      ∃ fnTy args attrs, i.op = .call x.callee fnTy args attrs ∧ redDir x.callee = some x.dir := by
  obtain ⟨i, hi, heq⟩ := List.mem_filterMap.mp h
  cases hop : i.op <;> simp only [hop] at heq <;> try cases heq
  rename_i callee fnTy args attrs
  obtain ⟨dir, hdir, hrest⟩ := Option.bind_eq_some_iff.mp heq
  obtain ⟨⟨fk, bits, sl⟩, hseed, rfl⟩ := Option.map_eq_some_iff.mp hrest
  refine ⟨rfl, ?_, i, hi, rfl, fnTy, args, attrs, hop, hdir⟩
  obtain ⟨_, v, _, _, hv, _⟩ := List.findSome?_eq_some_iff.mp hseed
  cases v with
  | «local» n _ =>
    simp only [operandSeed] at hv
    obtain ⟨q, hf, hq⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hp
    cases hq; simpa [hp.2] using seedsOf_sound hj
  | _ =>
    simp only [operandSeed] at hv
    obtain ⟨⟨fk', b'⟩, hs, hpeq⟩ := Option.map_eq_some_iff.mp hv
    cases hpeq; exact sentinelOfVal_sound hs

/-! ## JSON interface (`verdictcheck` `sentinel-leads`) -/

def leadJson (x : SentinelLead) : Json :=
  Json.mkObj [("line", .num x.line), ("dir", .str x.dir.name), ("fkind", .str (fkindName x.fkind)),
    ("bits", .num x.bits), ("seed_line", .num x.seedLine), ("callee", .str x.callee)]

def answer (j : Json) : Except String Json := do
  let text ← (reqStr j "text").mapError fun _ => "sentinel-leads: missing text"
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m => return Json.mkObj [("kernels", .arr ((leads m (jStrNE? j "kernel")).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]).toArray)]

end AIRLean.Verdict.SentinelLint
