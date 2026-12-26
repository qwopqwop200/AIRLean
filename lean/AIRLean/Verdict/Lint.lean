import AIRLean.IR.Syntax
import AIRLean.IR.Dump
import AIRLean.IR.Parse
import AIRLean.JsonUtil
import AIRLean.Verdict.Py
import AIRLean.Verdict.Seal

/-! # The float-CAS lint (`Cmd.VerdictCheck` / `Cmd.NativeChecks`, docs/bugs.md N11) -/

namespace AIRLean.Verdict.Lint
open AIRLean.IR

structure CasFinding where
  function : String
  line : Nat
  pred : FCmp
  cmpxchgLine : Nat
  deriving Repr, BEq

def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'
def plain (n : String) : Bool := !n.isEmpty && n.toList.all nameChar

def casCallee (s : String) : Bool :=
  let cs := s.toList; let rest := cs.drop 11
  "air.atomic.".toList.isPrefixOf cs && ".f32".toList.isSuffixOf rest && cs.all nameChar &&
    infixL "cmpxchg".toList (rest.take (rest.length - 4))

def eqPred : FCmp → Bool | .oeq | .ueq | .one | .une => true | _ => false

def casRes (i : Instr) : Option String :=
  match i.op, i.res with
  | .call callee _ _ _, some r => if casCallee callee && i.ty == .float .float && plain r then some r else none
  | _, _ => none

def localName? : Value → Option String | .local n _ => some n | _ => none

def floatBits? : Value → Option Nat
  | .float (.float .float) b => some b | .zero (.float .float) => some 0 | _ => none

def uniqueF32Bits (flags : Flags) (b : Nat) : Bool :=
  let exp := (b >>> 23) &&& 0xFF; let mant := b &&& 0x7FFFFF
  0 < exp && (exp < 0xFF || (mant == 0 && !flags.contains "ninf"))

def sameFloatVal (a b : Value) : Bool :=
  match a, b with
  | .local n1 _, .local n2 _ => n1 == n2
  | _, _ => match floatBits? a, floatBits? b with | some b1, some b2 => b1 == b2 | _, _ => false

def casExpPtr (i : Instr) : Option String :=
  match i.op with | .call _ _ (_ :: .local n (.ptr (.float .float) 0) :: _) _ => some n | _ => none

def look {α : Type} (l : List (String × α)) (n : String) : Option α := (l.find? (·.1 == n)).map (·.2)

structure CasInfo where
  line : Nat
  expPtr : Option String
  expVal : Option Value
  expLoads : List String := []
  deriving Repr

def matchesExpected (c : String) (info : CasInfo) (other : Value) : Bool :=
  let eqExp := info.expVal.any (sameFloatVal other)
  match other with | .local m _ => m != c && (eqExp || info.expLoads.contains m) | _ => eqExp

structure St where
  stored : List (String × Value) := []
  loadedFrom : List (String × String) := []
  cas : List (String × CasInfo) := []
  fc : List (String × (Nat × FCmp × Nat)) := []
  out : List CasFinding := []

def safeUniqueCmp (p : FCmp) (flags : Flags) (info : CasInfo) : Bool :=
  (p == .oeq || p == .une) && !flags.contains "nnan" && !flags.contains "fast" &&
    (info.expVal.bind floatBits?).any (uniqueF32Bits flags)

def casMatch (s : St) (p : FCmp) (flags : Flags) (v other : Value) : Option Nat :=
  match v with
  | .local n _ =>
    (look s.cas n).bind fun info =>
      if !safeUniqueCmp p flags info && matchesExpected n info other then some info.line else none
  | _ => none

def instrs (f : Function) : List Instr := f.blocks.toList.flatMap (·.instrs.toList)

def fnAllocas (f : Function) : List String :=
  (instrs f).filterMap fun i => match i.op, i.res with | .alloca .., some r => some r | _, _ => none

def isThreadOrGenericPtr (v : Value) : Bool :=
  match Dump.valTy v with | .ptr _ 0 | .ptr _ 4 => true | _ => false

def pureScalarIntrinsic (c : String) (args : List Value) : Bool :=
  (startsWith c "air." || startsWith c "llvm.") &&
    !["atomic", "store", "barrier", "fence", "write", "texture", "tensor",
      "memcpy", "memmove", "memset"].any (contains c) &&
    args.all fun a => match Dump.valTy a with | .ptr .. => false | _ => true

def nextMem (allocas : List String) (stored : List (String × Value))
    (loadedFrom : List (String × String)) (i : Instr) :
    List (String × Value) × List (String × String) :=
  let keepAllocas (drop? : Option String) :=
    let ok (k : String) := drop?.all (k != ·) && allocas.contains k
    (stored.filter (ok ·.1), loadedFrom.filter (ok ·.2))
  match i.op, i.res with
  | .store v (.local p ty) _, _ =>
    if allocas.contains p || !isThreadOrGenericPtr (.local p ty) then
      let (s', l') := keepAllocas (some p); ((p, v) :: s', l')
    else ([(p, v)], [])
  | .store _ ptr _, _ => if !isThreadOrGenericPtr ptr then keepAllocas none else ([], [])
  | .load (.float .float) (.local p _) _, some r => (stored, (r, p) :: loadedFrom)
  | .call c _ args _, _ => if pureScalarIntrinsic c args then (stored, loadedFrom) else ([], [])
  | .atomicrmw .., _ | .cmpxchg .., _ | .fence .., _ => ([], [])
  | _, _ => (stored, loadedFrom)

def trackMem (allocas : List String) (s : St) (i : Instr) : St :=
  let (stored, loadedFrom) := nextMem allocas s.stored s.loadedFrom i
  { s with stored, loadedFrom }

def step (fn : String) (allocas : List String) (s : St) (i : Instr) : St :=
  match casRes i with
  | some r =>
    let ep := casExpPtr i
    let expLoads := match ep with | some p => (s.loadedFrom.filter (·.2 == p)).map (·.1) | none => []
    { s with stored := [], loadedFrom := [], cas := (r, ⟨i.line, ep, ep.bind (look s.stored), expLoads⟩) :: s.cas }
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

def stepBlock (fn : String) (allocas : List String) (s : St) (b : Block) : St :=
  b.instrs.toList.foldl (step fn allocas) { s with stored := [], loadedFrom := [] }

def ofFunction (f : Function) : List CasFinding :=
  (f.blocks.toList.foldl (stepBlock f.name (fnAllocas f)) {}).out.reverse

def findings (m : Module) : List CasFinding := m.functions.flatMap ofFunction

/-! ## Soundness -/

def Holds (xs : List Instr) (x : CasFinding) : Prop :=
  eqPred x.pred = true ∧
  ∃ r a b c, (∃ i ∈ xs, i.line = x.line ∧ i.res = some r ∧ i.op = .fcmp x.pred a b) ∧
    (∃ j ∈ xs, ∃ ty t e, j.op = .condbr (.local r ty) t e) ∧
    (∃ k ∈ xs, k.line = x.cmpxchgLine ∧ casRes k = some c) ∧
    ((∃ ty, a = .local c ty ∧ localName? b ≠ some c) ∨
     (∃ ty, b = .local c ty ∧ localName? a ≠ some c))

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
  obtain ⟨⟨k, w⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
  exact hp ▸ List.mem_of_find?_eq_some hf

theorem matchesExpected_ne_self {c : String} {info : CasInfo} {other : Value}
    (h : matchesExpected c info other = true) : localName? other ≠ some c := by
  cases other <;> simp_all [localName?, matchesExpected]

theorem casMatch_mem {s : St} {p : FCmp} {flags : Flags} {v other : Value} {l : Nat}
    (h : casMatch s p flags v other = some l) :
    ∃ c ty info, v = .local c ty ∧ (c, info) ∈ s.cas ∧ info.line = l ∧
      localName? other ≠ some c := by
  cases v <;> simp only [casMatch] at h <;> try cases h
  rename_i n ty
  obtain ⟨info, hl, hc⟩ := Option.bind_eq_some_iff.mp h
  split at hc
  · rename_i hcond; simp only [Bool.and_eq_true] at hcond
    exact ⟨n, ty, info, rfl, look_mem hl, Option.some.inj hc, matchesExpected_ne_self hcond.2⟩
  · cases hc

private theorem foldl_mem_inv {α β : Type} {P : β → Prop} {f : β → α → β} {ys : List α} {s : β}
    (hstep : ∀ y ∈ ys, ∀ acc, P acc → P (f acc y)) (h0 : P s) : P (ys.foldl f s) := by
  induction ys generalizing s with
  | nil => exact h0
  | cons y rest ih => exact ih (fun z hz => hstep z (List.mem_cons_of_mem y hz)) (hstep y List.mem_cons_self s h0)

theorem step_inv {fn : String} {allocas : List String} {xs : List Instr} {s : St} {i : Instr}
    (h : Inv fn xs s) (hi : i ∈ xs) : Inv fn xs (step fn allocas s i) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold step
  cases hc : casRes i with
  | some r =>
    refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨i, hi, rfl, hc⟩) (h1 e), h2, h3⟩
  | none =>
    simp only
    split <;> try exact ⟨h1, h2, h3⟩
    · rename_i p a b r hop hres
      split <;> try exact ⟨h1, h2, h3⟩
      rename_i hcond; simp only [Bool.and_eq_true] at hcond
      split <;> try exact ⟨h1, h2, h3⟩
      rename_i cl hcl
      refine ⟨h1, fun e he => (List.mem_cons.mp he).elim (fun he => ?_) (h2 e), h3⟩
      subst he
      refine ⟨hcond.1.1, a, b, ?_⟩
      have mkWitness {u w : Value} (hm : casMatch s p i.flags u w = some cl)
          (tag : ∀ c ty, u = .local c ty → localName? w ≠ some c →
            (∃ ty, a = .local c ty ∧ localName? b ≠ some c) ∨ (∃ ty, b = .local c ty ∧ localName? a ≠ some c)) :
          ∃ c, (∃ i' ∈ xs, i'.line = i.line ∧ i'.res = some r ∧ i'.op = .fcmp p a b) ∧
            (∃ k ∈ xs, k.line = cl ∧ casRes k = some c) ∧
            ((∃ ty, a = .local c ty ∧ localName? b ≠ some c) ∨ (∃ ty, b = .local c ty ∧ localName? a ≠ some c)) := by
        obtain ⟨c, ty, _, hu, hcas, hline, hne⟩ := casMatch_mem hm
        obtain ⟨k, hk, hkl, hkc⟩ := h1 _ hcas
        exact ⟨c, ⟨i, hi, rfl, hres, hop⟩, ⟨k, hk, hkl.trans hline, hkc⟩, tag c ty hu hne⟩
      cases ha : casMatch s p i.flags a b with
      | some l =>
        simp only [ha, Option.orElse_some, Option.some.injEq] at hcl; subst hcl
        exact mkWitness ha fun _ ty hu hne => .inl ⟨ty, hu, hne⟩
      | none =>
        simp only [ha, Option.orElse_none] at hcl
        exact mkWitness hcl fun _ ty hu hne => .inr ⟨ty, hu, hne⟩
    · rename_i n ty t e hop
      split <;> try exact ⟨h1, h2, h3⟩
      rename_i l p cl hl
      refine ⟨h1, h2, fun x hx => (List.mem_cons.mp hx).elim (fun hx => ?_) (h3 x)⟩
      subst hx; obtain ⟨hp, a, b, c, hfc, hk, hab⟩ := h2 _ (look_mem hl)
      exact ⟨rfl, hp, n, a, b, c, hfc, ⟨i, hi, ty, t, e, hop⟩, hk, hab⟩

theorem ofFunction_sound {f : Function} {x : CasFinding} (h : x ∈ ofFunction f) :
    x.function = f.name ∧ Holds (instrs f) x :=
  (foldl_mem_inv (P := Inv f.name (instrs f)) (f := stepBlock f.name (fnAllocas f)) (s := {})
    (fun b hb acc hacc => foldl_mem_inv (P := Inv f.name (instrs f)) (f := step f.name (fnAllocas f))
      (s := { acc with stored := [], loadedFrom := [] })
      (fun i hi _ hs => step_inv hs (List.mem_flatMap.mpr ⟨b, hb, hi⟩)) hacc)
    ⟨by simp, by simp, by simp⟩).2.2 x (List.mem_reverse.mp h)

theorem findings_sound {m : Module} {x : CasFinding} (h : x ∈ findings m) :
    ∃ f ∈ m.functions, x.function = f.name ∧ Holds (instrs f) x := by
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp h; exact ⟨f, hf, ofFunction_sound hx⟩

theorem findings_eq_pred {m : Module} {x : CasFinding} (h : x ∈ findings m) :
    eqPred x.pred = true := (findings_sound h).choose_spec.2.2.1

/-! ## `verdictcheck` -/

def predName (p : FCmp) : String := if eqPred p then Dump.fcmp p else "?"

def answerWithSeals (j : Lean.Json) : Except String (Lean.Json × List Seal.Record) := do
  let .str text := AIRLean.JsonUtil.jGet j "text" | throw "text is not a string"
  match AIRLean.IR.Parse.parseModule text.toUTF8 with
  | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
  | .ok m =>
    let fs := findings m
    let reqKern := (AIRLean.JsonUtil.jStr? j "kernel").filter fun k => (m.function? k).isSome
    let seals := fs.map fun x =>
      { decider := "verdictcheck", source := "lint", kind := "float-cas-compare",
        tier := Seal.DEFINITE, kernel := reqKern.getD x.function, line := some x.line : Seal.Record }
    let out := Lean.Json.mkObj [("findings", .arr (fs.map fun x => Lean.Json.mkObj [
      ("function", .str x.function), ("line", .num x.line), ("predicate", .str (predName x.pred)),
      ("cmpxchg_line", .num x.cmpxchgLine)]).toArray)]
    pure (out, seals)

def answer (j : Lean.Json) : Except String Lean.Json := (answerWithSeals j).map Prod.fst

end AIRLean.Verdict.Lint
