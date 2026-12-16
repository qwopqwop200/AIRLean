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
former Python scan of the text, frozen in `tests/fixtures/lean_answers/air_lint.json`):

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

/-- The value of `n` in an association list, the latest binding first. -/
def look {α : Type} (l : List (String × α)) (n : String) : Option α :=
  (l.find? (·.1 == n)).map (·.2)

/-- The line of the CAS whose result `v` is. -/
def casLine (cas : List (String × Nat)) : Value → Option Nat
  | .local n _ => look cas n
  | _ => none

structure St where
  /-- CAS results: name, line. -/
  cas : List (String × Nat) := []
  /-- Equality tests of a CAS result: name, (line, predicate, CAS line). -/
  fc : List (String × (Nat × FCmp × Nat)) := []
  /-- The findings, the latest first. -/
  out : List CasFinding := []

def step (fn : String) (s : St) (i : Instr) : St :=
  match casRes i with
  | some r => { s with cas := (r, i.line) :: s.cas }
  | none =>
    match i.op, i.res with
    | .fcmp p a b, some r =>
      if eqPred p && Dump.valTy a == .float .float && plain r then
        match (casLine s.cas a).orElse fun _ => casLine s.cas b with
        | some cl => { s with fc := (r, (i.line, p, cl)) :: s.fc }
        | none => s
      else s
    | .condbr (.local n _) _ _, _ =>
      match look s.fc n with
      | some (l, p, cl) => { s with out := ⟨fn, l, p, cl⟩ :: s.out }
      | none => s
    | _, _ => s

/-- The instructions of a function in text order. -/
def instrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

def ofFunction (f : Function) : List CasFinding :=
  ((instrs f).foldl (step f.name) {}).out.reverse

/-- The lint's findings in a module. -/
def findings (m : Module) : List CasFinding := m.functions.flatMap ofFunction

/-! ## Soundness -/

/-- What a finding claims about function `f`'s instructions. -/
def Holds (xs : List Instr) (x : CasFinding) : Prop :=
  eqPred x.pred = true ∧
  ∃ r a b c, (∃ i ∈ xs, i.line = x.line ∧ i.res = some r ∧ i.op = .fcmp x.pred a b) ∧
    (∃ j ∈ xs, ∃ ty t e, j.op = .condbr (.local r ty) t e) ∧
    (∃ k ∈ xs, k.line = x.cmpxchgLine ∧ casRes k = some c) ∧
    ((∃ ty, a = .local c ty) ∨ (∃ ty, b = .local c ty))

/-- The invariant of the scan over `xs`. -/
def Inv (fn : String) (xs : List Instr) (s : St) : Prop :=
  (∀ e ∈ s.cas, ∃ k ∈ xs, k.line = e.2 ∧ casRes k = some e.1) ∧
  (∀ e ∈ s.fc, eqPred e.2.2.1 = true ∧ ∃ a b c,
      (∃ i ∈ xs, i.line = e.2.1 ∧ i.res = some e.1 ∧ i.op = .fcmp e.2.2.1 a b) ∧
      (∃ k ∈ xs, k.line = e.2.2.2 ∧ casRes k = some c) ∧
      ((∃ ty, a = .local c ty) ∨ (∃ ty, b = .local c ty))) ∧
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

theorem casLine_mem {cas : List (String × Nat)} {v : Value} {l : Nat} (h : casLine cas v = some l) :
    ∃ c ty, v = .local c ty ∧ (c, l) ∈ cas := by
  cases v with
  | «local» n ty => exact ⟨n, ty, rfl, look_mem h⟩
  | _ => simp [casLine] at h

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

theorem step_inv {fn : String} {xs : List Instr} {s : St} {i : Instr} (h : Inv fn xs s)
    (hi : i ∈ xs) : Inv fn xs (step fn s i) := by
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
            cases ha : casLine s.cas a with
            | some l =>
              rw [ha] at hcl
              simp only [Option.orElse_some, Option.some.injEq] at hcl
              subst hcl
              obtain ⟨c, ty, rfl, hm⟩ := casLine_mem ha
              obtain ⟨k, hk, hk'⟩ := h1 _ hm
              exact ⟨c, ⟨i, hi, rfl, hres, hop⟩, ⟨k, hk, hk'⟩, Or.inl ⟨ty, rfl⟩⟩
            | none =>
              rw [ha] at hcl
              simp only [Option.orElse_none] at hcl
              obtain ⟨c, ty, rfl, hm⟩ := casLine_mem hcl
              obtain ⟨k, hk, hk'⟩ := h1 _ hm
              exact ⟨c, ⟨i, hi, rfl, hres, hop⟩, ⟨k, hk, hk'⟩, Or.inr ⟨ty, rfl⟩⟩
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
    · exact ⟨h1, h2, h3⟩

theorem foldl_inv {fn : String} {xs : List Instr} :
    ∀ (ys : List Instr) (s : St), (∀ i ∈ ys, i ∈ xs) → Inv fn xs s →
      Inv fn xs (ys.foldl (step fn) s)
  | [], _, _, h => h
  | y :: ys, s, sub, h => by
    simp only [List.foldl_cons]
    exact foldl_inv ys _ (fun i hi => sub i (List.mem_cons_of_mem _ hi))
      (step_inv h (sub y List.mem_cons_self))

theorem ofFunction_sound {f : Function} {x : CasFinding} (h : x ∈ ofFunction f) :
    x.function = f.name ∧ Holds (instrs f) x := by
  have hinv := foldl_inv (fn := f.name) (instrs f) {} (fun _ h => h)
    ⟨by simp, by simp, by simp⟩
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
