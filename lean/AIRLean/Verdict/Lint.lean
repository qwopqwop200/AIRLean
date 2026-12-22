import AIRLean.IR.Syntax
import AIRLean.IR.Dump
import AIRLean.IR.Parse
import AIRLean.Verdict.Py
import AIRLean.Verdict.Seal

/-!
# The float-CAS lint (`airlean/air/lint.py` `float_cas_compare` asks it, BUGS.md N11)

A compare-and-swap loop on `atomic<float>` must decide whether the exchange succeeded by
comparing bits. When it decides with an equality `fcmp` on the value the exchange returned, a
location that holds a value equal to the expected one but with other bits (+0.0 / -0.0, a
subnormal against 0 under flush-to-zero, NaN payloads) makes the exchange fail while the loop
exits, so that thread's update is lost (with `oeq` a stored NaN never compares equal and the
loop spins). The lint reports it DEFINITE: the AIR itself is the evidence.

`findings` is the lint's rule over a parsed module (`AIRLean.IR.Parse.parseModule`), function by
function in text order. It generates the findings: Python only words them (the former Python
scan of the text, frozen in `tests/fixtures/lean_answers/air_lint.json`):

* a CAS is a call to `@air.atomic.[\w.]*cmpxchg[\w.]*.f32` that returns `float`, its result a
  plain name `%[\w.]+` (`_CAS`);
* an equality test is an `fcmp oeq|ueq|one|une` on `float` operands, its result a plain name,
  whose first or else second operand is the result of an earlier CAS of the function (`_FCMP`;
  an ordering test of the returned value is the loop's own condition, not the success test);
* a finding is a conditional branch on such a test (`_BR`): the test's line and predicate and
  the line of the CAS it reads.

Model choices: `\w` is ASCII (letters, digits, `_`); the parsed name of a quoted local
(`%"x"`) loses its quotes, so such a CAS counts here where the reference's regexes miss it (the
finding holds all the same: `findings_sound`). A module the Lean parser rejects gets no lint
finding.

Proved (`findings_sound`): every finding is an equality predicate of an `fcmp` at its line whose
result a conditional branch of the same function tests and one of whose operands is the result
of a CAS call at the finding's CAS line.
-/

namespace AIRLean.Verdict.Lint
open AIRLean.IR

/-- One finding: the function, the `fcmp`'s line and predicate, the CAS call's line. -/
structure CasFinding where
  function : String
  line : Nat
  pred : FCmp
  cmpxchgLine : Nat
  deriving Repr, BEq

/-- `[\w.]` with ASCII `\w`. -/
def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- A local name the regex `%[\w.]+` matches whole. -/
def plain (n : String) : Bool := !n.isEmpty && n.toList.all nameChar

/-- `air\.atomic\.[\w.]*cmpxchg[\w.]*\.f32`, the whole callee name. -/
def casCallee (s : String) : Bool :=
  let cs := s.toList
  let rest := cs.drop 11
  "air.atomic.".toList.isPrefixOf cs && ".f32".toList.isSuffixOf rest && cs.all nameChar &&
    infixL "cmpxchg".toList (rest.take (rest.length - 4))

/-- The predicates that test equality (the negated forms included). -/
def eqPred : FCmp → Bool
  | .oeq | .ueq | .one | .une => true
  | _ => false

/-- The result name of a CAS call, `none` for any other instruction. -/
def casRes (i : Instr) : Option String :=
  match i.op, i.res with
  | .call callee _ _ _, some r =>
    if casCallee callee && i.ty == .float .float && plain r then some r else none
  | _, _ => none

/-- Local name of a value, if it is a `.local`. -/
def localName? : Value → Option String
  | .local n _ => some n
  | _ => none

/-- Bit pattern of an f32 float literal (including `zeroinitializer`). -/
def floatBits? : Value → Option Nat
  | .float (.float .float) b => some b
  | .zero (.float .float) => some 0
  | _ => none

/-- True when f32 bit pattern `b` has a unique bit representation among all f32 values
comparing equal to it (normal nonzero finite, or `±Inf` when `ninf` is absent). -/
def uniqueF32Bits (flags : Flags) (b : Nat) : Bool :=
  let exp := (b >>> 23) &&& 0xFF
  let mant := b &&& 0x7FFFFF
  0 < exp && (exp < 0xFF || (mant == 0 && !flags.contains "ninf"))

/-- Match two simple float values (`local` by name, or `float` literal by bit pattern). -/
def sameFloatVal (a b : Value) : Bool :=
  match a, b with
  | .local n1 _, .local n2 _ => n1 == n2
  | _, _ =>
    match floatBits? a, floatBits? b with
    | some b1, some b2 => b1 == b2
    | _, _ => false

/-- The `expected*` thread-private f32 pointer local name of a float CAS call (`args[1]`). -/
def casExpPtr (i : Instr) : Option String :=
  match i.op with
  | .call _ _ (_ :: .local n (.ptr (.float .float) 0) :: _) _ => some n
  | _ => none

/-- The value of `n` in an association list, the latest binding first. -/
def look {α : Type} (l : List (String × α)) (n : String) : Option α :=
  (l.find? (·.1 == n)).map (·.2)

/-- Metadata recorded for one float CAS call result: its line, optional `expected*` pointer local
name, optional float value last stored into that pointer in the same block before the CAS, and
local float values loaded from that pointer in the same block before the CAS (with no intervening
aliasing write or non-pure call). -/
structure CasInfo where
  line : Nat
  expPtr : Option String
  expVal : Option Value
  expLoads : List String := []
  deriving Repr

/-- Does `other` match the expected value of a CAS producing `c`?
Never a self-comparison (`other` = `%c`, e.g. `fcmp une %r, %r` / `isnan`). Requires a proven
link in the same basic block: `other` must either match the value stored into `expected*` before
the CAS (`info.expVal`) or be a local loaded from `expected*` before the CAS (`info.expLoads`). -/
def matchesExpected (c : String) (info : CasInfo) (other : Value) : Bool :=
  match other with
  | .local m _ =>
    if m == c then false
    else
      (match info.expVal with
       | some ev => sameFloatVal other ev
       | none => false) ||
      info.expLoads.contains m
  | _ =>
    match info.expVal with
    | some ev => sameFloatVal other ev
    | none => false

structure St where
  /-- Last value stored into each pointer local name (within the current basic block). -/
  stored : List (String × Value) := []
  /-- Pointer local name each float `load` read from (within the current basic block). -/
  loadedFrom : List (String × String) := []
  /-- CAS results: name, metadata. -/
  cas : List (String × CasInfo) := []
  /-- Equality tests of a CAS result: name, (line, predicate, CAS line). -/
  fc : List (String × (Nat × FCmp × Nat)) := []
  /-- The findings, the latest first. -/
  out : List CasFinding := []

/-- True when `fcmp oeq`/`une` (without `nnan`/`fast`) compares against a unique-bit f32 literal
stored into `expected*`, so float equality is exact bitwise equality on every f32 bit pattern. -/
def safeUniqueCmp (p : FCmp) (flags : Flags) (info : CasInfo) : Bool :=
  (p == .oeq || p == .une) && !flags.contains "nnan" && !flags.contains "fast" &&
    match info.expVal.bind floatBits? with
    | some b => uniqueF32Bits flags b
    | none => false

/-- If `v` is a CAS result whose expected operand matches `other` (and the comparison is not an
exact-bit `oeq`/`une` against a unique-bit f32 literal), return the CAS line. -/
def casMatch (s : St) (p : FCmp) (flags : Flags) (v other : Value) : Option Nat :=
  match v with
  | .local n _ =>
    match look s.cas n with
    | some info =>
      if !safeUniqueCmp p flags info && matchesExpected n info other then some info.line else none
    | none => none
  | _ => none

/-- The instructions of a function in text order. -/
def instrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

/-- Local names defined by `alloca` in `f` (distinct allocas do not alias each other or
non-thread/non-generic address spaces). -/
def fnAllocas (f : Function) : List String :=
  (instrs f).filterMap fun i =>
    match i.op, i.res with
    | .alloca .., some r => some r
    | _, _ => none

def isThreadOrGenericPtr (v : Value) : Bool :=
  match Dump.valTy v with
  | .ptr _ 0 | .ptr _ 4 => true
  | _ => false

/-- Pure scalar `air.`/`llvm.` intrinsic with no pointer arguments (cannot write local memory). -/
def pureScalarIntrinsic (c : String) (args : List Value) : Bool :=
  (startsWith c "air." || startsWith c "llvm.") &&
    !["atomic", "store", "barrier", "fence", "write", "texture", "tensor",
      "memcpy", "memmove", "memset"].any (contains c) &&
    args.all fun a => match Dump.valTy a with | .ptr .. => false | _ => true

/-- Per-block memory tracking update: updates `stored`/`loadedFrom` on loads and stores, clears
entries for `p` on writes to `p`, and clears memory state on calls, atomics, or aliasing writes. -/
def nextMem (allocas : List String) (stored : List (String × Value))
    (loadedFrom : List (String × String)) (i : Instr) :
    List (String × Value) × List (String × String) :=
  match i.op, i.res with
  | .store v (.local p ty) _, _ =>
    if allocas.contains p || !isThreadOrGenericPtr (.local p ty) then
      ((p, v) :: stored.filter (fun e => e.1 != p && allocas.contains e.1),
       loadedFrom.filter (fun e => e.2 != p && allocas.contains e.2))
    else
      ([(p, v)], [])
  | .store _ ptr _, _ =>
    if !isThreadOrGenericPtr ptr then
      (stored.filter (fun e => allocas.contains e.1),
       loadedFrom.filter (fun e => allocas.contains e.2))
    else
      ([], [])
  | .load (.float .float) (.local p _) _, some r =>
    (stored, (r, p) :: loadedFrom)
  | .call c _ args _, _ =>
    if pureScalarIntrinsic c args then (stored, loadedFrom) else ([], [])
  | .atomicrmw .., _ | .cmpxchg .., _ | .fence .., _ => ([], [])
  | _, _ => (stored, loadedFrom)

/-- Track stores into and float loads from pointer locals (never alters `cas`, `fc`, or `out`). -/
def trackMem (allocas : List String) (s : St) (i : Instr) : St :=
  let mem := nextMem allocas s.stored s.loadedFrom i
  { s with stored := mem.1, loadedFrom := mem.2 }

def step (fn : String) (allocas : List String) (s : St) (i : Instr) : St :=
  match casRes i with
  | some r =>
    let ep := casExpPtr i
    let ev := ep.bind (look s.stored)
    let expLoads := match ep with
      | some p => (s.loadedFrom.filter (·.2 == p)).map (·.1)
      | none => []
    { s with stored := [], loadedFrom := [], cas := (r, ⟨i.line, ep, ev, expLoads⟩) :: s.cas }
  | none =>
    match i.op, i.res with
    | .fcmp p a b, some r =>
      if eqPred p && Dump.valTy a == .float .float && plain r then
        match (casMatch s p i.flags a b).orElse fun _ => casMatch s p i.flags b a with
        | some cl => { s with fc := (r, (i.line, p, cl)) :: s.fc }
        | none => s
      else s
    | .condbr (.local n _) _ _, _ =>
      match look s.fc n with
      | some (l, p, cl) => { s with out := ⟨fn, l, p, cl⟩ :: s.out }
      | none => s
    | _, _ => trackMem allocas s i

/-- Scan one basic block with fresh per-block memory tracking (`stored`/`loadedFrom` cleared at
block entry so values never leak across CFG merges). -/
def stepBlock (fn : String) (allocas : List String) (s : St) (b : Block) : St :=
  b.instrs.toList.foldl (step fn allocas) { s with stored := [], loadedFrom := [] }

def ofFunction (f : Function) : List CasFinding :=
  (f.blocks.toList.foldl (stepBlock f.name (fnAllocas f)) {}).out.reverse

/-- The lint's findings in a module. -/
def findings (m : Module) : List CasFinding := m.functions.flatMap ofFunction

/-! ## Soundness -/

/-- What a finding claims about function `f`'s instructions. -/
def Holds (xs : List Instr) (x : CasFinding) : Prop :=
  eqPred x.pred = true ∧
  ∃ r a b c, (∃ i ∈ xs, i.line = x.line ∧ i.res = some r ∧ i.op = .fcmp x.pred a b) ∧
    (∃ j ∈ xs, ∃ ty t e, j.op = .condbr (.local r ty) t e) ∧
    (∃ k ∈ xs, k.line = x.cmpxchgLine ∧ casRes k = some c) ∧
    ((∃ ty, a = .local c ty ∧ localName? b ≠ some c) ∨
     (∃ ty, b = .local c ty ∧ localName? a ≠ some c))

/-- The invariant of the scan over `xs`. -/
def Inv (fn : String) (xs : List Instr) (s : St) : Prop :=
  (∀ e ∈ s.cas, ∃ k ∈ xs, k.line = e.2.line ∧ casRes k = some e.1) ∧
  (∀ e ∈ s.fc, eqPred e.2.2.1 = true ∧ ∃ a b c,
      (∃ i ∈ xs, i.line = e.2.1 ∧ i.res = some e.1 ∧ i.op = .fcmp e.2.2.1 a b) ∧
      (∃ k ∈ xs, k.line = e.2.2.2 ∧ casRes k = some c) ∧
      ((∃ ty, a = .local c ty ∧ localName? b ≠ some c) ∨
       (∃ ty, b = .local c ty ∧ localName? a ≠ some c))) ∧
  (∀ x ∈ s.out, x.function = fn ∧ Holds xs x)

theorem look_mem {α : Type} {l : List (String × α)} {n : String} {v : α}
    (h : look l n = some v) : (n, v) ∈ l := by
  unfold look at h
  cases hf : l.find? (·.1 == n) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    subst h hp
    exact hm

theorem matchesExpected_ne_self {c : String} {info : CasInfo}
    {other : Value} (h : matchesExpected c info other = true) :
    localName? other ≠ some c := by
  cases other with
  | «local» m ty =>
    intro heq
    simp only [localName?, Option.some.injEq] at heq
    subst heq
    simp [matchesExpected] at h
  | _ => simp [localName?]

theorem casMatch_mem {s : St} {p : FCmp} {flags : Flags} {v other : Value} {l : Nat}
    (h : casMatch s p flags v other = some l) :
    ∃ c ty info, v = .local c ty ∧ (c, info) ∈ s.cas ∧ info.line = l ∧
      localName? other ≠ some c := by
  cases v with
  | «local» n ty =>
    unfold casMatch at h
    cases hl : look s.cas n with
    | none => simp [hl] at h
    | some info =>
      simp only [hl] at h
      cases hu : safeUniqueCmp p flags info with
      | true => simp [hu] at h
      | false =>
        simp only [hu, Bool.not_false, Bool.true_and] at h
        cases hm : matchesExpected n info other with
        | false => simp [hm] at h
        | true =>
          simp only [hm, ↓reduceIte, Option.some.injEq] at h
          exact ⟨n, ty, info, rfl, look_mem hl, h, matchesExpected_ne_self hm⟩
  | _ => simp [casMatch] at h

theorem trackMem_inv {fn : String} {allocas : List String} {xs : List Instr} {s : St} {i : Instr}
    (h : Inv fn xs s) : Inv fn xs (trackMem allocas s i) := h

theorem Inv.mono {fn : String} {xs ys : List Instr} {s : St} (h : Inv fn xs s)
    (sub : ∀ i ∈ xs, i ∈ ys) : Inv fn ys s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e he => ?_, fun e he => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := h1 e he
    exact ⟨k, sub k hk, hk'⟩
  · obtain ⟨hp, a, b, c, ⟨i, hi, hi'⟩, ⟨k, hk, hk'⟩, hab⟩ := h2 e he
    exact ⟨hp, a, b, c, ⟨i, sub i hi, hi'⟩, ⟨k, sub k hk, hk'⟩, hab⟩
  · obtain ⟨hf, hp, r, a, b, c, ⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, ⟨k, hk, hk'⟩, hab⟩ := h3 x hx
    exact ⟨hf, hp, r, a, b, c, ⟨i, sub i hi, hi'⟩, ⟨j, sub j hj, hj'⟩, ⟨k, sub k hk, hk'⟩, hab⟩

theorem step_inv {fn : String} {allocas : List String} {xs : List Instr} {s : St} {i : Instr}
    (h : Inv fn xs s) (hi : i ∈ xs) : Inv fn xs (step fn allocas s i) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold step
  cases hc : casRes i with
  | some r =>
    refine ⟨fun e he => ?_, h2, h3⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨i, hi, rfl, hc⟩
    · exact h1 e he
  | none =>
    simp only
    split
    · rename_i p a b r hop hres
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        split
        · rename_i cl hcl
          refine ⟨h1, fun e he => ?_, h3⟩
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · refine ⟨hcond.1.1, a, b, ?_⟩
            cases ha : casMatch s p i.flags a b with
            | some l =>
              rw [ha] at hcl
              simp only [Option.orElse_some, Option.some.injEq] at hcl
              subst hcl
              obtain ⟨c, ty, info, rfl, hm, hline, hne⟩ := casMatch_mem ha
              obtain ⟨k, hk, hkl, hkc⟩ := h1 _ hm
              exact ⟨c, ⟨i, hi, rfl, hres, hop⟩, ⟨k, hk, hkl.trans hline, hkc⟩, Or.inl ⟨ty, rfl, hne⟩⟩
            | none =>
              rw [ha] at hcl
              simp only [Option.orElse_none] at hcl
              obtain ⟨c, ty, info, rfl, hm, hline, hne⟩ := casMatch_mem hcl
              obtain ⟨k, hk, hkl, hkc⟩ := h1 _ hm
              exact ⟨c, ⟨i, hi, rfl, hres, hop⟩, ⟨k, hk, hkl.trans hline, hkc⟩, Or.inr ⟨ty, rfl, hne⟩⟩
          · exact h2 e he
        · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, h3⟩
    · rename_i n ty t e hop
      split
      · rename_i l p cl hl
        refine ⟨h1, h2, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · obtain ⟨hp, a, b, c, hfc, hk, hab⟩ := h2 _ (look_mem hl)
          exact ⟨rfl, hp, n, a, b, c, hfc, ⟨i, hi, ty, t, e, hop⟩, hk, hab⟩
        · exact h3 x hx
      · exact ⟨h1, h2, h3⟩
    · exact trackMem_inv ⟨h1, h2, h3⟩

theorem foldl_inv {fn : String} {allocas : List String} {xs : List Instr} :
    ∀ (ys : List Instr) (s : St), (∀ i ∈ ys, i ∈ xs) → Inv fn xs s →
      Inv fn xs (ys.foldl (step fn allocas) s)
  | [], _, _, h => h
  | y :: ys, s, sub, h => by
    simp only [List.foldl_cons]
    exact foldl_inv ys _ (fun i hi => sub i (List.mem_cons_of_mem _ hi))
      (step_inv h (sub y List.mem_cons_self))

theorem stepBlock_inv {fn : String} {allocas : List String} {xs : List Instr} {s : St} {b : Block}
    (sub : ∀ i ∈ b.instrs.toList, i ∈ xs) (h : Inv fn xs s) :
    Inv fn xs (stepBlock fn allocas s b) :=
  foldl_inv b.instrs.toList { s with stored := [], loadedFrom := [] } sub h

theorem foldlBlocks_inv {fn : String} {allocas : List String} {xs : List Instr} :
    ∀ (bs : List Block) (s : St),
      (∀ b ∈ bs, ∀ i ∈ b.instrs.toList, i ∈ xs) → Inv fn xs s →
      Inv fn xs (bs.foldl (stepBlock fn allocas) s)
  | [], _, _, h => h
  | b :: bs, s, sub, h => by
    simp only [List.foldl_cons]
    exact foldlBlocks_inv bs _
      (fun b' hb' i hi => sub b' (List.mem_cons_of_mem _ hb') i hi)
      (stepBlock_inv (sub b List.mem_cons_self) h)

theorem ofFunction_sound {f : Function} {x : CasFinding} (h : x ∈ ofFunction f) :
    x.function = f.name ∧ Holds (instrs f) x := by
  have hsub : ∀ b ∈ f.blocks.toList, ∀ i ∈ b.instrs.toList, i ∈ instrs f := by
    intro b hb i hi
    exact List.mem_flatMap.mpr ⟨b, hb, hi⟩
  have hinv := foldlBlocks_inv (fn := f.name) (allocas := fnAllocas f) (xs := instrs f)
    f.blocks.toList {} hsub ⟨by simp, by simp, by simp⟩
  unfold ofFunction at h
  exact hinv.2.2 x (List.mem_reverse.mp h)

/-- Every finding of the lint names a function of the module and holds there: an equality
`fcmp` at its line, tested by a conditional branch, on the result of a CAS call at its CAS line. -/
theorem findings_sound {m : Module} {x : CasFinding} (h : x ∈ findings m) :
    ∃ f ∈ m.functions, x.function = f.name ∧ Holds (instrs f) x := by
  unfold findings at h
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp h
  exact ⟨f, hf, ofFunction_sound hx⟩

/-- A finding's predicate is an equality test (`oeq`, `ueq`, `one`, `une`). -/
theorem findings_eq_pred {m : Module} {x : CasFinding} (h : x ∈ findings m) :
    eqPred x.pred = true := by
  obtain ⟨_, _, _, hp, _⟩ := findings_sound h
  exact hp

/-! ## `verdictcheck` -/

def predName : FCmp → String
  | .oeq => "oeq" | .ueq => "ueq" | .one => "one" | .une => "une" | _ => "?"

/-- `lint` `{text, kernel?}` -> `(json, sealRecords)` (each DEFINITE: `findings_sound`). -/
def answerWithSeals (j : Lean.Json) : Except String (Lean.Json × List Seal.Record) := do
  let .str text := get j "text" | throw "text is not a string"
  match AIRLean.IR.Parse.parseModule text.toUTF8 with
  | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
  | .ok m =>
    let fs := findings m
    let reqKern := match get j "kernel" with
      | .str k => if (m.function? k).isSome then some k else none
      | _ => none
    let seals := fs.map fun x =>
      { decider := "verdictcheck", source := "lint", kind := "float-cas-compare",
        tier := Seal.DEFINITE, kernel := reqKern.getD x.function, line := some x.line : Seal.Record }
    let out := Lean.Json.mkObj [("findings", .arr (fs.map fun x => Lean.Json.mkObj [
      ("function", .str x.function), ("line", .num x.line), ("predicate", .str (predName x.pred)),
      ("cmpxchg_line", .num x.cmpxchgLine)]).toArray)]
    pure (out, seals)

/-- `lint` `{text}` -> `{findings}` (each DEFINITE: `findings_sound`), or `{error}` when the
module does not parse (fail closed: no finding then). -/
def answer (j : Lean.Json) : Except String Lean.Json :=
  (answerWithSeals j).map Prod.fst

end AIRLean.Verdict.Lint
