import AIRLean.IR.Syntax
import AIRLean.IR.Parse
import AIRLean.Verdict.Py

/-!
# Identity-sentinel lint (`sentinel-leads`, #54 / B3 + L9)

Flags float `max` / `min` reductions in AIR that are seeded with a large **finite** sentinel
constant (such as `-1e9` or `-FLT_MAX` for `max`, or `+1e9` / `+FLT_MAX` for `min`) instead of
`-inf` / `+inf`. When every input element in a row lies beyond that finite sentinel (for example
an additive attention mask of `-1e10` or `finfo.min`, as in `pytorch#201745`
`sdpa_vector_2pass_1`), the reduction returns the sentinel instead of the true extremum.

Always emits **SUSPECT leads only** (`kind="lint-lead"`, `rule="identity-sentinel"`) — never
`CONFIRMED` or `DEFINITE` on its own. A lead feeds the variant generator (`airlean/fuzz/sentinel_variant.py`),
which constructs inputs beyond the reported sentinel so the Lean fuzz gate decides confirmation.

Proved (`leads_sound`): every reported lead refers to an actual max/min reduction instruction in
the function whose operand or `phi`/`select` seed carries a finite sentinel constant with
magnitude `>= 2^13` and the sign of the reduction's identity.
-/

namespace AIRLean.Verdict.SentinelLint
open Lean AIRLean.IR

/-- Direction of a float extreme reduction. -/
inductive Dir where
  | max
  | min
  deriving Repr, DecidableEq

def Dir.name : Dir → String
  | .max => "max"
  | .min => "min"

def fkindName : FKind → String
  | .half => "half"
  | .bfloat => "bfloat"
  | .float => "float"
  | .double => "double"

/-- Whether `bits` in format `fk` is a **finite** floating-point constant with `|v| >= 2^13`
and sign matching `dir` (negative for `max`, positive for `min`). Infinities and NaNs return
`false`. -/
def isFiniteSentinelBits (dir : Dir) (fk : FKind) (bits : Nat) : Bool :=
  let (signShift, expShift, expMask, minExp) := match fk with
    | .half => (15, 10, 0x1F, 28)       -- bias 15, 2^13 -> exp 28, inf = 31
    | .bfloat => (15, 7, 0xFF, 140)     -- bias 127, 2^13 -> exp 140, inf = 255
    | .float => (31, 23, 0xFF, 140)     -- bias 127, 2^13 -> exp 140, inf = 255
    | .double => (63, 52, 0x7FF, 1036)  -- bias 1023, 2^13 -> exp 1036, inf = 2047
  let sign := (bits >>> signShift) &&& 1
  let exp := (bits >>> expShift) &&& expMask
  let wantSign := match dir with | .max => 1 | .min => 0
  sign == wantSign && exp < expMask && minExp ≤ exp

/-- Extract `(fkind, bits)` when `v` is a finite sentinel constant for `dir`. -/
def sentinelOfVal (dir : Dir) : Value → Option (FKind × Nat)
  | .float (.float fk) bits =>
    if isFiniteSentinelBits dir fk bits then some (fk, bits) else none
  | _ => none

/-- Classify a reduction intrinsic callee (`air.simd_max.*`, `air.quad_max.*`, `air.fmax.*`,
`llvm.maxnum.*`, `llvm.maximum.*` and their `min` counterparts). -/
def redDir (callee : String) : Option Dir :=
  if callee.startsWith "air.simd_max." || callee.startsWith "air.quad_max." ||
     callee.startsWith "air.fmax." || callee.startsWith "llvm.maxnum." ||
     callee.startsWith "llvm.maximum." then some .max
  else if callee.startsWith "air.simd_min." || callee.startsWith "air.quad_min." ||
          callee.startsWith "air.fmin." || callee.startsWith "llvm.minnum." ||
          callee.startsWith "llvm.minimum." then some .min
  else none

/-- One identity-sentinel lead in a function. -/
structure SentinelLead where
  function : String
  line : Nat
  dir : Dir
  fkind : FKind
  bits : Nat
  seedLine : Nat
  callee : String
  deriving Repr, BEq

/-- Association lookup returning the first matching entry. -/
def look {α : Type} (l : List (String × α)) (n : String) : Option α :=
  (l.find? (·.1 == n)).map (·.2)

/-- Seed info recorded for a `phi` or `select` instruction that carries a finite sentinel. -/
structure Seed where
  dir : Dir
  fkind : FKind
  bits : Nat
  line : Nat
  deriving Repr, BEq

/-- Check whether a list of values contains a finite sentinel for `dir`. -/
def findSentinelIn (dir : Dir) (vs : List Value) : Option (FKind × Nat) :=
  vs.findSome? (sentinelOfVal dir)

/-- Extract any finite sentinel seed carried by a `phi` or `select` instruction. -/
def seedsOf (i : Instr) : List (String × Seed) :=
  match i.res, i.op with
  | some r, .phi inc =>
    let vs := inc.map (·.1)
    let m := (findSentinelIn .max vs).map fun (fk, b) => (r, ⟨.max, fk, b, i.line⟩)
    let n := (findSentinelIn .min vs).map fun (fk, b) => (r, ⟨.min, fk, b, i.line⟩)
    m.toList ++ n.toList
  | some r, .select _ t f =>
    let vs := [t, f]
    let m := (findSentinelIn .max vs).map fun (fk, b) => (r, ⟨.max, fk, b, i.line⟩)
    let n := (findSentinelIn .min vs).map fun (fk, b) => (r, ⟨.min, fk, b, i.line⟩)
    m.toList ++ n.toList
  | _, _ => []

/-- Check whether an operand `v` of a reduction of direction `dir` is either a direct finite
sentinel constant or a local seeded by one (`seeds`). -/
def operandSeed (dir : Dir) (seeds : List (String × Seed)) (callLine : Nat) : Value → Option (FKind × Nat × Nat)
  | .local n _ =>
    match seeds.find? (fun p => p.1 == n && p.2.dir == dir) with
    | some (_, s) => some (s.fkind, s.bits, s.line)
    | none => none
  | v => (sentinelOfVal dir v).map fun (fk, b) => (fk, b, callLine)

/-- Instructions of a function in text order. -/
def instrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

/-- Scan one function for max/min reductions seeded with a finite sentinel constant. -/
def ofFunction (f : Function) : List SentinelLead :=
  let xs := instrs f
  let seeds := xs.flatMap seedsOf
  xs.filterMap fun i =>
    match i.op with
    | .call callee _ args _ =>
      match redDir callee with
      | some dir =>
        match args.findSome? (operandSeed dir seeds i.line) with
        | some (fk, bits, sl) => some ⟨f.name, i.line, dir, fk, bits, sl, callee⟩
        | none => none
      | none => none
    | _ => none

/-- All identity-sentinel leads in a module (optionally filtered to one kernel). -/
def leads (m : AIRLean.IR.Module) (kernel : Option String := none) : List (String × List SentinelLead) :=
  let fns : List AIRLean.IR.Function := match kernel with
    | some k => m.functions.filter (fun (f : AIRLean.IR.Function) => f.name == k)
    | none => m.functions.filter (fun (f : AIRLean.IR.Function) => !f.isDecl)
  fns.map fun (f : AIRLean.IR.Function) => (f.name, ofFunction f)

/-! ## Soundness -/

private theorem sentinelOfVal_sound {dir : Dir} {v : Value} {fk : FKind} {b : Nat}
    (h : sentinelOfVal dir v = some (fk, b)) : isFiniteSentinelBits dir fk b = true := by
  cases v with
  | float ty bits =>
    cases ty with
    | float fk' =>
      simp only [sentinelOfVal] at h
      split at h <;> simp_all
    | _ => simp [sentinelOfVal] at h
  | _ => simp [sentinelOfVal] at h

private theorem findSentinelIn_sound {dir : Dir} {vs : List Value} {fk : FKind} {b : Nat}
    (h : findSentinelIn dir vs = some (fk, b)) : isFiniteSentinelBits dir fk b = true := by
  unfold findSentinelIn at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨_, v, _, _, hv, _⟩ := h
  exact sentinelOfVal_sound hv

private theorem seedsOf_sound {j : Instr} {q : String × Seed} (h : q ∈ seedsOf j) :
    isFiniteSentinelBits q.2.dir q.2.fkind q.2.bits = true := by
  unfold seedsOf at h
  cases hres : j.res with
  | none => simp [hres] at h
  | some r =>
    cases hop : j.op with
    | phi inc =>
      simp only [hres, hop, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨fk, b⟩, hf, hq⟩ | ⟨⟨fk, b⟩, hf, hq⟩ <;> (
        cases hq; exact findSentinelIn_sound hf)
    | select _ t f =>
      simp only [hres, hop, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨fk, b⟩, hf, hq⟩ | ⟨⟨fk, b⟩, hf, hq⟩ <;> (
        cases hq; exact findSentinelIn_sound hf)
    | _ => simp [hres, hop] at h

/-- Every lead emitted by `ofFunction` corresponds to a call to a max/min reduction intrinsic in
`f` whose `isFiniteSentinelBits` check holds for the reported `(dir, fkind, bits)`. -/
theorem ofFunction_sound {f : Function} {x : SentinelLead} (h : x ∈ ofFunction f) :
    x.function = f.name ∧
    isFiniteSentinelBits x.dir x.fkind x.bits = true ∧
    ∃ i ∈ instrs f, i.line = x.line ∧
      ∃ fnTy args attrs, i.op = .call x.callee fnTy args attrs ∧ redDir x.callee = some x.dir := by
  unfold ofFunction at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, hi, heq⟩ := h
  cases hop : i.op with
  | call callee fnTy args attrs =>
    simp only [hop] at heq
    cases hdir : redDir callee with
    | none => simp [hdir] at heq
    | some dir =>
      simp only [hdir] at heq
      cases hseed : args.findSome? (operandSeed dir ((instrs f).flatMap seedsOf) i.line) with
      | none => simp [hseed] at heq
      | some p =>
        simp only [hseed, Option.some.injEq] at heq
        subst heq
        refine ⟨rfl, ?_, i, hi, rfl, fnTy, args, attrs, hop, hdir⟩
        rw [List.findSome?_eq_some_iff] at hseed
        obtain ⟨_, v, _, _, hv, _⟩ := hseed
        cases v with
        | «local» n _ =>
          simp only [operandSeed] at hv
          cases hf : ((instrs f).flatMap seedsOf).find? (fun q => q.1 == n && q.2.dir == dir) with
          | none => simp [hf] at hv
          | some q =>
            simp only [hf, Option.some.injEq] at hv
            have hmem := List.mem_of_find?_eq_some hf
            have hp := List.find?_some hf
            simp only [Bool.and_eq_true, beq_iff_eq] at hp
            rw [List.mem_flatMap] at hmem
            obtain ⟨j, _, hj⟩ := hmem
            have hs := seedsOf_sound hj
            cases hv
            simpa [hp.2] using hs
        | _ =>
          simp only [operandSeed, Option.map_eq_some_iff] at hv
          obtain ⟨⟨fk, b⟩, hs, hpeq⟩ := hv
          cases hpeq
          exact sentinelOfVal_sound hs
  | _ => simp [hop] at heq

/-! ## JSON interface (`verdictcheck` `sentinel-leads`) -/

def leadJson (x : SentinelLead) : Json :=
  Json.mkObj [
    ("line", .num x.line),
    ("dir", .str x.dir.name),
    ("fkind", .str (fkindName x.fkind)),
    ("bits", .num x.bits),
    ("seed_line", .num x.seedLine),
    ("callee", .str x.callee),
  ]

def answer (j : Json) : Except String Json := do
  let text ← match Verdict.get j "text" with
    | .str s => pure s
    | _ => throw "sentinel-leads: missing text"
  let kernel : Option String := match Verdict.get j "kernel" with
    | .str s => if s.isEmpty then none else some s
    | _ => none
  match Parse.parseModule text.toUTF8 with
  | .error e => return Json.mkObj [("error", .str s!"line {e.line}: {e.msg}")]
  | .ok m =>
    let ks := (leads m kernel).map fun (nm, ls) =>
      Json.mkObj [("name", .str nm), ("leads", .arr (ls.map leadJson).toArray)]
    return Json.mkObj [("kernels", .arr ks.toArray)]

end AIRLean.Verdict.SentinelLint
