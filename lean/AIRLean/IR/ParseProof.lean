import AIRLean.IR.Syntax
import AIRLean.IR.Lex
import AIRLean.IR.Dump
import AIRLean.IR.Print
import AIRLean.IR.Parse
import AIRLean.IR.WF
import AIRLean.IR.ProofUtil

/-!
# Formal verification of AIR lexer, printer-parser roundtrip, and parsed-module well-formedness

Proves core properties of `AIRLean.IR.Lex`, `AIRLean.IR.Print`, `AIRLean.IR.Dump`, and
`AIRLean.IR.Parse`:

1. **Lexer totality, bounds, progress, fuel sufficiency, and determinism (`IR/Lex.lean`)**:
   - `skipWhile_bounds`, `skipWhile_all_true`, `skipWhile_stop`, `skipWhile_ge`
   - `findQuote_bounds`, `findQuote_first`, `findQuote_none_of_ge`
   - `tokEnd_bounds`: strict forward progress `i < tokEnd b i e ≤ e` on every byte `i < e`
   - `tokenize_fuel_sufficient`: proves `tokenize`'s fuel `e - s + 1` never runs out
   - `tokenize_empty`, `tokenize_whitespace`, `tokenize_comment`, `tokenize_size_le`
   - `skipWhile_congr`, `findQuote_congr`: slice-local determinism
2. **Printer-parser roundtrip soundness (`PrintParseSound`)**:
   - Exact keyword bijections (`fkind_roundtrip`, `binop_roundtrip`, `castop_roundtrip`,
     `icmp_roundtrip`, `fcmp_roundtrip`, `rmw_roundtrip`, `ordering_roundtrip`)
   - `Parse.ty` roundtrip via `Parse.runText (Dump.ty t)` on primitive types
     (`parseTy_runText_fkind`, `parseTy_runText_prim`)
   - Universal inductive `Ty` token-stream roundtrip (`parseTy_tokens_roundtrip`) over
     arbitrarily nested canonical types (void, label, metadata, all 4 float kinds, integer widths,
     arbitrary-depth pointers, vectors, arrays)
   - Canonical `Value` roundtrips (`parseValue_undef_roundtrip`, `parseValue_poison_roundtrip`,
     `parseValue_zero_roundtrip`, `parseValue_null_roundtrip`, `parseValue_int_roundtrip`,
     `parseValue_float_hex_roundtrip`, `parseValue_local_tok_roundtrip`,
     `parseValue_global_tok_roundtrip`)
   - Canonical `InstrCore` roundtrips (`parseInstrCore_term_roundtrip`,
     `parseInstrCore_cast_roundtrip`, `parseInstrCore_icmp_roundtrip`,
     `parseInstrCore_freeze_roundtrip`)
3. **Parsed-module structural well-formedness (`IR/Parse.lean`, `IR/WF.lean`)**:
   - `parse_isTerminator_eq_wf`: `Parse.isTerminator = WF.isTerminator`
   - `body_blocks_terminated`, `fnHeader_blocks_empty`, `parseFn_blocks_terminated`
   - `callInstr_op_is_call`, `parseInstr_void_no_res`
   - `omap_empty_wf`, `omap_insert_wf`, `omap_insert_all`
   - `scan_invariants`, `parseModule_valid_utf8`, `parseModule_blocks_terminated`,
     `parseModule_fn_names_nodup`, `parseModule_globals_nodup`,
     `parseModule_types_disjoint_opaque`
-/

namespace AIRLean.IR.ParseProof
open AIRLean.IR AIRLean.IR.Lex AIRLean.IR.ProofUtil

/-! ## 1. Lexer bounds, progress, fuel sufficiency, and determinism -/

private theorem skipWhileAux_bounds (b : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e, i ≤ e → i ≤ skipWhileAux b p fuel i e ∧ skipWhileAux b p fuel i e ≤ e := by
  induction fuel with
  | zero => intro i e hle; exact ⟨Nat.le_refl i, hle⟩
  | succ fuel ih =>
    intro i e hle; unfold skipWhileAux
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨h1, h2⟩ := ih (i + 1) e hc.1; omega
    · exact ⟨Nat.le_refl i, hle⟩

theorem skipWhile_bounds (b : ByteArray) (p : UInt8 → Bool) {i e : Nat} (hle : i ≤ e) :
    i ≤ skipWhile b p i e ∧ skipWhile b p i e ≤ e :=
  skipWhileAux_bounds b p (e - i) i e hle

theorem skipWhile_ge (b : ByteArray) (p : UInt8 → Bool) {i e : Nat} (hge : e ≤ i) :
    skipWhile b p i e = i := by
  unfold skipWhile; rw [Nat.sub_eq_zero_of_le hge]; rfl

private theorem le_of_skipWhile_lt (b : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hlt : skipWhile b p i e < e) : i ≤ e ∧ i ≤ skipWhile b p i e := by
  by_cases hle : i ≤ e
  · exact ⟨hle, (skipWhile_bounds b p hle).1⟩
  · have := skipWhile_ge b p (Nat.le_of_not_le hle); omega

private theorem skipWhileAux_all_true (b : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e k, i ≤ k → k < skipWhileAux b p fuel i e → p (b.get! k) = true := by
  induction fuel with
  | zero => intro i e k _ hlt; unfold skipWhileAux at hlt; omega
  | succ fuel ih =>
    intro i e k hik hlt; unfold skipWhileAux at hlt
    split at hlt
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases heq : k = i
      · subst heq; exact hc.2
      · exact ih (i + 1) e k (by omega) hlt
    · omega

theorem skipWhile_all_true (b : ByteArray) (p : UInt8 → Bool) {i e k : Nat}
    (hik : i ≤ k) (hlt : k < skipWhile b p i e) : p (b.get! k) = true :=
  skipWhileAux_all_true b p (e - i) i e k hik hlt

private theorem skipWhileAux_stop (b : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e, e - i ≤ fuel → skipWhileAux b p fuel i e < e →
      p (b.get! (skipWhileAux b p fuel i e)) = false := by
  induction fuel with
  | zero => intro i e _ hlt; unfold skipWhileAux at hlt; omega
  | succ fuel ih =>
    intro i e hfuel hlt; unfold skipWhileAux at hlt ⊢
    by_cases hc : i < e ∧ p (b.get! i) = true
    · simp only [hc.1, hc.2, decide_true, Bool.true_and, ↓reduceIte] at hlt ⊢
      exact ih (i + 1) e (by omega) hlt
    · have hcond : (decide (i < e) && p (b.get! i)) = false := by
        cases hp : p (b.get! i) <;> simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      cases hp : p (b.get! i) <;> simp_all

theorem skipWhile_stop (b : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hlt : skipWhile b p i e < e) : p (b.get! (skipWhile b p i e)) = false :=
  skipWhileAux_stop b p (e - i) i e (Nat.le_refl _) hlt

theorem skipWhile_eq_end_of_all (b : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hle : i ≤ e) (hall : ∀ k, i ≤ k → k < e → p (b.get! k) = true) :
    skipWhile b p i e = e := by
  obtain ⟨h1, h2⟩ := skipWhile_bounds b p hle
  by_cases hlt : skipWhile b p i e < e
  · exact absurd (hall _ h1 hlt) (by rw [skipWhile_stop b p hlt]; decide)
  · omega

private theorem findQuoteAux_bounds (b : ByteArray) (fuel : Nat) :
    ∀ i e q, findQuoteAux b fuel i e = some q → i ≤ q ∧ q < e ∧ b.get! q = 34 := by
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro i e q h; unfold findQuoteAux at h
    split at h
    · split at h
      · simp_all
      · obtain ⟨h1, h2, h3⟩ := ih (i + 1) e q h; exact ⟨by omega, h2, h3⟩
    · cases h

theorem findQuote_bounds (b : ByteArray) {i e q : Nat} (h : findQuote b i e = some q) :
    i ≤ q ∧ q < e ∧ b.get! q = 34 :=
  findQuoteAux_bounds b (e - i) i e q h

private theorem findQuoteAux_first (b : ByteArray) (fuel : Nat) :
    ∀ i e q, findQuoteAux b fuel i e = some q → ∀ k, i ≤ k → k < q → b.get! k ≠ 34 := by
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro i e q h k hik hkq; unfold findQuoteAux at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; omega
      · by_cases heq : k = i
        · subst heq; simp_all
        · exact ih (i + 1) e q h k (by omega) hkq
    · cases h

theorem findQuote_first (b : ByteArray) {i e q : Nat} (h : findQuote b i e = some q) :
    ∀ k, i ≤ k → k < q → b.get! k ≠ 34 :=
  findQuoteAux_first b (e - i) i e q h

private theorem lt_of_byteAt_ne_zero {b : ByteArray} {j e : Nat} (h : byteAt b j e ≠ 0) :
    j < e := by
  unfold byteAt at h; by_cases hlt : j < e <;> simp_all

private theorem lt_of_pred_byteAt {b : ByteArray} {j e : Nat} {p : UInt8 → Bool}
    (hp0 : p 0 = false) (h : p (byteAt b j e) = true) : j < e :=
  lt_of_byteAt_ne_zero fun hz => by rw [hz, hp0] at h; cases h

private theorem skipWhile_pos_of_gt {b : ByteArray} {p : UInt8 → Bool} {j e : Nat}
    (hgt : skipWhile b p j e > j) : j < e ∧ skipWhile b p j e ≤ e := by
  by_cases hle : j ≤ e
  · obtain ⟨_, h2⟩ := skipWhile_bounds b p hle; omega
  · have := skipWhile_ge b p (i := j) (e := e) (by omega); omega

private theorem skipWhile_gt_of_true {b : ByteArray} {p : UInt8 → Bool} {j e : Nat}
    (hlt : j < e) (hp : p (b.get! j) = true) : j < skipWhile b p j e := by
  unfold skipWhile
  rw [show e - j = (e - j - 1) + 1 by omega, skipWhileAux]
  simp only [hlt, hp, decide_true, Bool.true_and, ↓reduceIte]
  have h1 := (skipWhileAux_bounds b p (e - j - 1) (j + 1) e hlt).1; omega

private theorem skipWhile_byteAt_bounds {b : ByteArray} {p : UInt8 → Bool} {i j e : Nat}
    (hij : i ≤ j) (hp0 : p 0 = false) (h : p (byteAt b j e) = true) :
    i < skipWhile b p j e ∧ skipWhile b p j e ≤ e := by
  have hjlt := lt_of_pred_byteAt hp0 h
  have hp : p (b.get! j) = true := by unfold byteAt at h; simpa [hjlt] using h
  exact ⟨Nat.lt_of_le_of_lt hij (skipWhile_gt_of_true hjlt hp), (skipWhile_bounds b p (by omega)).2⟩

/-- **Lexer strict progress and bounds**: for every position `i < e`, `tokEnd b i e` advances
strictly past `i` and never exceeds `e`. -/
theorem tokEnd_bounds (b : ByteArray) {i e : Nat} (hlt : i < e) :
    i < tokEnd b i e ∧ tokEnd b i e ≤ e := by
  have hfq : ∀ {j k}, i < j → (i < k ∧ k ≤ e) →
      i < (match findQuote b j e with | some q => q + 1 | _ => k) ∧
      (match findQuote b j e with | some q => q + 1 | _ => k) ≤ e := fun {j _} hij hk => by
    cases h : findQuote b j e with
    | none => exact hk
    | some q => obtain ⟨_, _, _⟩ := findQuote_bounds b h; simp only; omega
  have hhex : ∀ {j k}, i < j → (i < k ∧ k ≤ e) →
      i < (if skipWhile b isHex j e > j then skipWhile b isHex j e else k) ∧
      (if skipWhile b isHex j e > j then skipWhile b isHex j e else k) ≤ e := fun hij hk => by
    split
    · rename_i hgt; obtain ⟨_, _⟩ := skipWhile_pos_of_gt hgt; omega
    · exact hk
  unfold tokEnd
  dsimp only [Id.run, pure, bind]
  have htail :
      let c := b.get! i
      let c1 := byteAt b (i + 1) e
      let r :=
        let j := if (c == 45 || c == 43) = true then i + 1 else i
        if isDigit (byteAt b j e) = true then
          let k := skipWhile b isDigit j e
          let k := if (byteAt b k e == 46) = true then skipWhile b isDigit (k + 1) e else k
          if (byteAt b k e == 101 || byteAt b k e == 69) = true then
            let m := if (byteAt b (k + 1) e == 45 || byteAt b (k + 1) e == 43) = true then k + 2 else k + 1
            if isDigit (byteAt b m e) = true then skipWhile b isDigit m e else k
          else k
        else if (isAlpha c || c == 95) = true then skipWhile b isWord (i + 1) e
        else if (c == 46 && c1 == 46 && byteAt b (i + 2) e == 46) = true then i + 3
        else if (c == 59) = true then e
        else min e (i + if c < 128 then 1 else if c < 224 then 2 else if c < 240 then 3 else 4)
      i < r ∧ r ≤ e := by
    intro c c1 r; dsimp only [r]
    by_cases hdig : isDigit (byteAt b (if (c == 45 || c == 43) = true then i + 1 else i) e) = true
    · simp only [hdig, ↓reduceIte]
      have hij : i ≤ (if (c == 45 || c == 43) = true then i + 1 else i) := by split <;> omega
      have hk1 := skipWhile_byteAt_bounds (p := isDigit) hij (by decide) hdig
      generalize skipWhile b isDigit (if (c == 45 || c == 43) = true then i + 1 else i) e = k1 at hk1 ⊢
      have hk2 : i < (if (byteAt b k1 e == 46) = true then skipWhile b isDigit (k1 + 1) e else k1) ∧
          (if (byteAt b k1 e == 46) = true then skipWhile b isDigit (k1 + 1) e else k1) ≤ e := by
        split
        · rename_i hdot
          have hk1lt := lt_of_pred_byteAt (p := (· == 46)) (by decide) hdot
          obtain ⟨_, _⟩ := skipWhile_bounds b isDigit (by omega : k1 + 1 ≤ e); omega
        · exact hk1
      generalize (if (byteAt b k1 e == 46) = true then skipWhile b isDigit (k1 + 1) e else k1) = k2 at hk2 ⊢
      split
      · by_cases hmdig : isDigit (byteAt b (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) e) = true
        · simp only [hmdig, ↓reduceIte]
          have hmlt := lt_of_pred_byteAt (p := isDigit) (by decide) hmdig
          have hmge : k2 + 1 ≤ (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) := by
            split <;> omega
          obtain ⟨_, _⟩ := skipWhile_bounds b isDigit
            (by omega : (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) ≤ e)
          omega
        · rw [ite_eq_right (fun h => absurd h hmdig)]; exact hk2
      · exact hk2
    · rw [ite_eq_right (fun h => absurd h hdig)]
      split
      · obtain ⟨_, _⟩ := skipWhile_bounds b isWord (by omega : i + 1 ≤ e); omega
      · split
        · rename_i hdots; simp only [Bool.and_eq_true, beq_iff_eq] at hdots
          have := lt_of_byteAt_ne_zero (by rw [hdots.2]; decide); omega
        · split
          · exact ⟨hlt, Nat.le_refl e⟩
          · refine ⟨Nat.lt_min.mpr ⟨hlt, ?_⟩, Nat.min_le_left ..⟩
            split
            · omega
            · split
              · omega
              · split <;> omega
  have hsu : ∀ {k}, (i < k ∧ k ≤ e) →
      let c := b.get! i; let c1 := byteAt b (i + 1) e
      let r := if ((c == 115 || c == 117) && c1 == 48 && byteAt b (i + 2) e == 120) = true then
        if skipWhile b isHex (i + 3) e > i + 3 then skipWhile b isHex (i + 3) e else k
      else k
      i < r ∧ r ≤ e := fun hk => by dsimp only; split; exact hhex (by omega) hk; exact hk
  have hstep_cq : ∀ {k}, (i < k ∧ k ≤ e) →
      let r := if (b.get! i == 99 && byteAt b (i + 1) e == 34) = true then
        match findQuote b (i + 2) e with | some q => q + 1 | _ => k else k
      i < r ∧ r ≤ e := fun hk => by dsimp only; split; exact hfq (by omega) hk; exact hk
  have hstep_q : ∀ {k}, (i < k ∧ k ≤ e) →
      let r := if (b.get! i == 34) = true then
        match findQuote b (i + 1) e with | some q => q + 1 | _ => k else k
      i < r ∧ r ≤ e := fun hk => by dsimp only; split; exact hfq (by omega) hk; exact hk
  have hstep_hex : ∀ {k}, (i < k ∧ k ≤ e) →
      let r := if (b.get! i == 48 && byteAt b (i + 1) e == 120) = true then
        if (byteAt b (i + 2) e == 75 || byteAt b (i + 2) e == 76 || byteAt b (i + 2) e == 77 ||
            byteAt b (i + 2) e == 72 || byteAt b (i + 2) e == 82) = true then
          if skipWhile b isHex (i + 3) e > i + 3 then skipWhile b isHex (i + 3) e else k
        else if skipWhile b isHex (i + 2) e > i + 2 then skipWhile b isHex (i + 2) e else k
      else k
      i < r ∧ r ≤ e := fun hk => by
    dsimp only; split
    · split <;> exact hhex (by omega) hk
    · exact hk
  have hinner := hstep_cq (hstep_q (hstep_hex (hsu htail)))
  have hbang : ∀ {k}, (i < k ∧ k ≤ e) →
      let c := b.get! i; let c1 := byteAt b (i + 1) e
      let r := if (c == 33) = true then
        let b2 := if isDigit c1 = true then skipWhile b isDigit (i + 1) e
          else if (isAlpha c1 || c1 == 36 || c1 == 46 || c1 == 95 || c1 == 45) = true then skipWhile b isIdent (i + 2) e
          else i + 1
        if (c1 == 34) = true then match findQuote b (i + 2) e with | some q => q + 1 | _ => b2 else b2
      else if (c == 35 && isDigit c1) = true then skipWhile b isDigit (i + 1) e else k
      i < r ∧ r ≤ e := fun hk => by
    have hb2 :
        let c1 := byteAt b (i + 1) e
        let r := if isDigit c1 = true then skipWhile b isDigit (i + 1) e
          else if (isAlpha c1 || c1 == 36 || c1 == 46 || c1 == 95 || c1 == 45) = true then skipWhile b isIdent (i + 2) e
          else i + 1
        i < r ∧ r ≤ e := by
      dsimp only
      split
      · rename_i hd; exact skipWhile_byteAt_bounds (by omega) (by decide) hd
      · split
        · rename_i ha
          have hi1 := lt_of_pred_byteAt
            (p := fun x => isAlpha x || x == 36 || x == 46 || x == 95 || x == 45) (by decide) ha
          obtain ⟨_, _⟩ := skipWhile_bounds b isIdent (by omega : i + 2 ≤ e); omega
        · omega
    dsimp only
    split
    · split; exact hfq (by omega) hb2; exact hb2
    · split
      · rename_i hh; simp only [Bool.and_eq_true] at hh
        exact skipWhile_byteAt_bounds (by omega) (by decide) hh.2
      · exact hk
  have hbang' := hbang hinner
  have hp2 : ∀ {k}, (i < k ∧ k ≤ e) →
      let r := if isIdent (byteAt b (i + 1) e) = true then skipWhile b isIdent (i + 1) e else k
      i < r ∧ r ≤ e := fun hk => by
    dsimp only; split
    · rename_i hid; exact skipWhile_byteAt_bounds (p := isIdent) (by omega) (by decide) hid
    · exact hk
  by_cases hpct : (b.get! i == 37 || b.get! i == 64) = true
  · rw [ite_eq_left hpct]
    by_cases hq : (byteAt b (i + 1) e == 34) = true
    · rw [ite_eq_left hq]; exact hfq (j := i + 2) (by omega) (hp2 hbang')
    · rw [ite_eq_right hq]; exact hp2 hbang'
  · rw [ite_eq_right hpct]; exact hbang'

/-- **Tokenizer fuel sufficiency**: for any fuel `≥ e - i + 1`, `tokenizeAux` terminates cleanly
and produces the exact same result regardless of extra fuel. Thus `Lex.tokenize`'s M3 totalization
never truncates token streams. -/
theorem tokenize_fuel_sufficient (b : ByteArray) (e : Nat) :
    ∀ n i acc fuel, e - i ≤ n → e - i + 1 ≤ fuel →
      tokenizeAux b e fuel i acc = tokenizeAux b e (e - i + 1) i acc := by
  intro n; induction n with
  | zero =>
    intro i acc fuel hni hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hge : e ≤ i := by omega
      rw [show e - i + 1 = 1 by omega]; unfold tokenizeAux
      simp [skipWhile_ge b isSpace hge, hge]
  | succ n ih =>
    intro i acc fuel hni hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      rw [show tokenizeAux b e (e - i + 1) i acc = _ from rfl]; unfold tokenizeAux; dsimp only
      split
      · rfl
      · split
        · rfl
        · rename_i hge _
          have hilt : skipWhile b isSpace i e < e := Nat.lt_of_not_le hge
          obtain ⟨_, _⟩ := le_of_skipWhile_lt b isSpace hilt
          obtain ⟨_, _⟩ := tokEnd_bounds b hilt
          rw [ih _ _ fuel' (by omega) (by omega), ih _ _ (e - i) (by omega) (by omega)]

theorem tokenize_empty (b : ByteArray) {s e : Nat} (hge : e ≤ s) :
    tokenize b s e = #[] := by
  unfold tokenize; rw [Nat.sub_eq_zero_of_le hge]; unfold tokenizeAux
  simp [skipWhile_ge b isSpace hge, hge]

theorem tokenize_whitespace (b : ByteArray) {s e : Nat} (hle : s ≤ e)
    (hws : ∀ k, s ≤ k → k < e → isSpace (b.get! k) = true) :
    tokenize b s e = #[] := by
  unfold tokenize tokenizeAux; simp [skipWhile_eq_end_of_all b isSpace hle hws]

theorem tokenize_comment (b : ByteArray) {s e : Nat} (hlt : s < e)
    (hsemi : b.get! s = 59) : tokenize b s e = #[] := by
  unfold tokenize tokenizeAux
  have hnotsp : isSpace (b.get! s) = false := by rw [hsemi]; decide
  have hskip : skipWhile b isSpace s e = s := by
    unfold skipWhile; rw [show e - s = (e - s - 1) + 1 by omega, skipWhileAux]
    simp [hlt, hnotsp]
  simp [hskip, hsemi, Nat.not_le_of_gt hlt]

private theorem tokenizeAux_size_le (b : ByteArray) (e : Nat) :
    ∀ fuel i acc, (tokenizeAux b e fuel i acc).size ≤ acc.size + (e - i) := by
  intro fuel; induction fuel with
  | zero => intro i acc; unfold tokenizeAux; omega
  | succ fuel ih =>
    intro i acc; unfold tokenizeAux; dsimp only
    split
    · omega
    · split
      · omega
      · rename_i hge _
        have hilt : skipWhile b isSpace i e < e := Nat.lt_of_not_le hge
        obtain ⟨_, _⟩ := le_of_skipWhile_lt b isSpace hilt
        obtain ⟨_, _⟩ := tokEnd_bounds b hilt
        have hrec := ih (tokEnd b (skipWhile b isSpace i e) e)
          (acc.push (str b (skipWhile b isSpace i e) (tokEnd b (skipWhile b isSpace i e) e)))
        simp only [Array.size_push] at hrec; omega

/-- Every tokenization emits at most `e - s` tokens (at most one token per byte). -/
theorem tokenize_size_le (b : ByteArray) (s e : Nat) :
    (tokenize b s e).size ≤ e - s := by
  simpa [tokenize] using tokenizeAux_size_le b e (e - s + 1) s (Array.mkEmpty 16)

private theorem skipWhileAux_congr (b₁ b₂ : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e, (∀ k, i ≤ k → k < e → b₁.get! k = b₂.get! k) →
      skipWhileAux b₁ p fuel i e = skipWhileAux b₂ p fuel i e := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro i e hagree; unfold skipWhileAux
    by_cases hilt : i < e
    · simp only [hilt, decide_true, Bool.true_and, hagree i (Nat.le_refl i) hilt]
      split
      · exact ih (i + 1) e fun k hk1 hk2 => hagree k (by omega) hk2
      · rfl
    · simp [hilt]

theorem skipWhile_congr (b₁ b₂ : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hagree : ∀ k, i ≤ k → k < e → b₁.get! k = b₂.get! k) :
    skipWhile b₁ p i e = skipWhile b₂ p i e :=
  skipWhileAux_congr b₁ b₂ p (e - i) i e hagree

private theorem findQuoteAux_congr (b₁ b₂ : ByteArray) (fuel : Nat) :
    ∀ i e, (∀ k, i ≤ k → k < e → b₁.get! k = b₂.get! k) →
      findQuoteAux b₁ fuel i e = findQuoteAux b₂ fuel i e := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro i e hagree; unfold findQuoteAux
    by_cases hilt : i < e
    · simp only [hilt, ↓reduceIte, hagree i (Nat.le_refl i) hilt]
      split
      · rfl
      · exact ih (i + 1) e fun k hk1 hk2 => hagree k (by omega) hk2
    · simp [hilt]

theorem findQuote_congr (b₁ b₂ : ByteArray) {i e : Nat}
    (hagree : ∀ k, i ≤ k → k < e → b₁.get! k = b₂.get! k) :
    findQuote b₁ i e = findQuote b₂ i e :=
  findQuoteAux_congr b₁ b₂ (e - i) i e hagree

/-! ## 2. Keyword bijections and printer-parser roundtrip (`PrintParseSound`) -/

theorem fkind_roundtrip (k : FKind) : fkind? (Dump.fkind k) = some k := by cases k <;> rfl
theorem binop_roundtrip (o : BinOp) : binop? (Dump.binop o) = some o := by cases o <;> rfl
theorem castop_roundtrip (o : CastOp) : castop? (Dump.castop o) = some o := by cases o <;> rfl
theorem icmp_roundtrip (p : ICmp) : icmp? (Dump.icmp p) = some p := by cases p <;> rfl
theorem fcmp_roundtrip (p : FCmp) : fcmp? (Dump.fcmp p) = some p := by cases p <;> rfl
theorem rmw_roundtrip (o : RmwOp) : Parse.rmw? (Dump.rmw o) = some o := by cases o <;> rfl
theorem ordering_roundtrip (o : Ordering) (h : o ≠ .notatomic) :
    Parse.ordering? (Dump.ordering o) = some o := by
  cases o with | notatomic => exact absurd rfl h | _ => rfl

local macro "lit_str_nat" : tactic =>
  `(tactic| simp [String.toNat!, String.Slice.toNat!, Lex.int?, String.toNat?,
    String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList])

private theorem toNat!_1 : "1".toNat! = 1 := by lit_str_nat
private theorem toNat!_8 : "8".toNat! = 8 := by lit_str_nat
private theorem toNat!_16 : "16".toNat! = 16 := by lit_str_nat
private theorem toNat!_32 : "32".toNat! = 32 := by lit_str_nat
private theorem toNat!_64 : "64".toNat! = 64 := by lit_str_nat
private theorem toNat!_128 : "128".toNat! = 128 := by lit_str_nat
private theorem int?_4 : Lex.int? "4" = some 4 := by lit_str_nat
private theorem int?_16 : Lex.int? "16" = some 16 := by lit_str_nat

/-- Helper to run a `Parse.runText` proof cleanly by pre-reducing `tokenize` on concrete text. -/
private theorem runText_of_toks {α : Type} {text : String} {toks : Array String}
    {line : Nat} {types : Std.HashMap String Ty} {p : Parse.P α} {a : α} {st' : Parse.St}
    (htok : tokenize text.toUTF8 0 text.toUTF8.size = toks)
    (hp : p.run { toks, i := 0, line, types } = .ok a st') :
    Parse.runText text line types p = .ok a := by
  unfold Parse.runText
  dsimp only
  rw [htok, hp]

/-- Helper to run `Parse.runText` when `p.run` reduces directly by `rfl`. -/
private theorem runText_of_toks_match {α : Type} {text : String} {toks : Array String}
    {line : Nat} {types : Std.HashMap String Ty} {p : Parse.P α} {a : α}
    (htok : tokenize text.toUTF8 0 text.toUTF8.size = toks)
    (hp : (match p.run { toks, i := 0, line, types } with
      | .ok v _ => Except.ok v | .error ε _ => Except.error ε) = .ok a) :
    Parse.runText text line types p = .ok a := by
  unfold Parse.runText
  dsimp only
  rw [htok]
  exact hp

/-- **Type roundtrip (`FKind`)**: printing and parsing any floating-point type via
`Parse.runText (Dump.ty (.float k))` returns `.ok (.float k)`. -/
theorem parseTy_runText_fkind (k : FKind) (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Dump.ty (.float k)) l types Parse.ty = .ok (.float k) := by
  cases k <;> rfl

/-- Fast monadic step helpers for `Parse.P` (avoid pushing `EStateM.run_bind` into untaken branches). -/
private theorem next_run_lt (st : Parse.St) (h : st.i < st.toks.size) :
    Parse.next.run st = .ok st.toks[st.i] { st with i := st.i + 1 } := by
  simp only [Parse.next, EStateM.run_bind, EStateM.run_get, EStateM.run_set, EStateM.run_pure, h, ↓reduceDIte]

private theorem peekK_run (st : Parse.St) (k : Nat) :
    (Parse.peekK k).run st = .ok (st.toks.getD (st.i + k) "") st := by
  simp only [Parse.peekK, EStateM.run_bind, EStateM.run_get, EStateM.run_pure]

private theorem my_ite_true {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem my_ite_false {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem false_and_4 (a b c d : Bool) : ((((false && a) && b) && c) && d) = false := by
  simp

private theorem peek_run (st : Parse.St) :
    Parse.peek.run st = .ok (st.toks.getD st.i "") st := by
  simp only [Parse.peek, Parse.peekK, EStateM.run_bind, EStateM.run_get, EStateM.run_pure, Nat.add_zero]

private theorem skip_run (st : Parse.St) (n : Nat) :
    (Parse.skip n).run st = .ok () { st with i := st.i + n } := by
  simp only [Parse.skip, EStateM.run_modify]

private theorem atEnd_run (st : Parse.St) :
    Parse.atEnd.run st = .ok (decide (st.i ≥ st.toks.size)) st := by
  simp only [Parse.atEnd, EStateM.run_bind, EStateM.run_get, EStateM.run_pure]

private theorem expect_run (st : Parse.St) (t : String)
    (hlt : st.i < st.toks.size) (htok : st.toks[st.i] = t) :
    (Parse.expect t).run st = .ok () { st with i := st.i + 1 } := by
  unfold Parse.expect
  rw [EStateM.run_bind, peek_run]
  dsimp only
  have hget : st.toks.getD st.i "" = t := by simp [Array.getD, hlt, htok]
  rw [hget, beq_self_eq_true]
  simp only [Bool.true_and, EStateM.run_bind, atEnd_run,
    show decide (st.i ≥ st.toks.size) = false from decide_eq_false (by omega),
    Bool.not_false, ↓reduceIte, skip_run]

private theorem accept_run_true (st : Parse.St) (t : String)
    (hlt : st.i < st.toks.size) (htok : st.toks[st.i] = t) :
    (Parse.accept t).run st = .ok true { st with i := st.i + 1 } := by
  unfold Parse.accept
  rw [EStateM.run_bind, peek_run]; dsimp only
  have hget : st.toks.getD st.i "" = t := by simp [Array.getD, hlt, htok]
  rw [hget, beq_self_eq_true, EStateM.run_bind, atEnd_run]; dsimp only
  simp only [Bool.true_and, show decide (st.i ≥ st.toks.size) = false from decide_eq_false (by omega),
    Bool.not_false, ↓reduceIte, EStateM.run_bind, skip_run, EStateM.run_pure]

private theorem accept_run_false (st : Parse.St) (t : String)
    (hne : st.toks.getD st.i "" ≠ t) :
    (Parse.accept t).run st = .ok false st := by
  unfold Parse.accept
  rw [EStateM.run_bind, peek_run]; dsimp only
  rw [beq_false_of_ne hne, EStateM.run_bind, atEnd_run]; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, EStateM.run_pure]

private theorem natTok_run (st : Parse.St) (n : Nat)
    (hlt : st.i < st.toks.size) (hi : Lex.int? st.toks[st.i] = some (n : Int)) :
    Parse.natTok.run st = .ok n { st with i := st.i + 1 } := by
  unfold Parse.natTok Parse.intTok
  rw [EStateM.run_bind, EStateM.run_bind, next_run_lt st hlt]
  dsimp only
  rw [hi]
  rw [EStateM.run_pure]
  dsimp only
  have hneg : ¬ ((n : Int) < 0) := by omega
  simp only [hneg, ↓reduceIte, EStateM.run_pure, Int.toNat_natCast]

private theorem nameTok_run (st : Parse.St) (t nm : String)
    (hsz : 2 ≤ t.utf8ByteSize) (hsig : (tb t 0 == 37 || tb t 0 == 64) = true) (hnm : nameOf t = nm) :
    (Parse.nameTok t).run st = .ok nm st := by
  unfold Parse.nameTok
  dsimp only
  have h1 : decide (t.utf8ByteSize < 2) = false := decide_eq_false (by omega)
  simp only [h1, hsig, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, EStateM.run_pure, hnm]

/-- A token that cannot start a `Parse.suffixAux` suffix (`*`, `addrspace`, `(`). -/
def NonSuffixStart (t : String) : Prop :=
  t ≠ "*" ∧ t ≠ "addrspace" ∧ t ≠ "("

private theorem suffixAux_none_run (f : Nat) (base : Ty) (st : Parse.St)
    (hns : NonSuffixStart (st.toks.getD st.i "")) :
    (Parse.suffixAux (f + 1) base).run st = .ok base st := by
  simp only [Parse.suffixAux, EStateM.run_bind, peek_run, peekK_run, EStateM.run_pure,
    beq_false_of_ne hns.1, beq_false_of_ne hns.2.1, beq_false_of_ne hns.2.2,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem parseFuel_bind_run {α : Type} (f : Nat → Parse.P α) (st : Parse.St) :
    (Parse.parseFuel >>= f).run st = (f ((st.toks.size - st.i) * 4 + 64)).run st := rfl

/-- Helper: prove `Parse.ty` parses `#["i" ++ d]` to `.int w` using `slice` and `toNat!`. -/
private theorem parseTy_int_tok (s d : String) (w l : Nat) (types : Std.HashMap String Ty)
    (hnat : d.toNat! = w)
    (h0 : tb s 0 = 105 := by decide) (hdig : digitsFrom s 1 = true := by decide)
    (hslice : slice s 1 s.utf8ByteSize = d := by decide)
    (hsz : s.utf8ByteSize - 1 ≤ 8 := by decide) (hw1 : w ≠ 0 := by decide)
    (hw2 : w ≤ 2 ^ 23 := by decide) :
    Parse.ty.run { toks := #[s], i := 0, line := l, types } =
      .ok (.int w) { toks := #[s], i := 1, line := l, types } := by
  unfold Parse.ty
  rw [parseFuel_bind_run, show (#[s].size - 0) * 4 + 64 = 67 + 1 from rfl, Parse.tyAux,
    EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
  simp only [Array.getElem_singleton, h0, hdig, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    hslice, hnat, decide_eq_false (show ¬ s.utf8ByteSize - 1 > 8 by omega),
    beq_false_of_ne hw1, decide_eq_false (show ¬ w > 2 ^ 23 by omega),
    Bool.false_or, Bool.false_eq_true, EStateM.run_bind, EStateM.run_pure]
  exact suffixAux_none_run 66 (.int w) _ (by simp [Array.getD, NonSuffixStart])

/-- **Primitive type roundtrip**: printing and parsing canonical primitive AIR types
(`void`, `label`, `metadata`, `i1`, `i8`, `i16`, `i32`, `i64`, `i128`) via `Dump.ty` and
`Parse.runText ... Parse.ty` is an exact roundtrip. -/
theorem parseTy_runText_prim (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Dump.ty .void) l types Parse.ty = .ok .void ∧
    Parse.runText (Dump.ty .label) l types Parse.ty = .ok .label ∧
    Parse.runText (Dump.ty .metadata) l types Parse.ty = .ok .metadata ∧
    Parse.runText (Dump.ty (.int 1)) l types Parse.ty = .ok (.int 1) ∧
    Parse.runText (Dump.ty (.int 8)) l types Parse.ty = .ok (.int 8) ∧
    Parse.runText (Dump.ty (.int 16)) l types Parse.ty = .ok (.int 16) ∧
    Parse.runText (Dump.ty (.int 32)) l types Parse.ty = .ok (.int 32) ∧
    Parse.runText (Dump.ty (.int 64)) l types Parse.ty = .ok (.int 64) ∧
    Parse.runText (Dump.ty (.int 128)) l types Parse.ty = .ok (.int 128) :=
  ⟨runText_of_toks_match (toks := #["void"]) (by decide) rfl,
   runText_of_toks_match (toks := #["label"]) (by decide) rfl,
   runText_of_toks_match (toks := #["metadata"]) (by decide) rfl,
   runText_of_toks (toks := #["i1"]) (by decide) (parseTy_int_tok "i1" "1" 1 l types toNat!_1),
   runText_of_toks (toks := #["i8"]) (by decide) (parseTy_int_tok "i8" "8" 8 l types toNat!_8),
   runText_of_toks (toks := #["i16"]) (by decide) (parseTy_int_tok "i16" "16" 16 l types toNat!_16),
   runText_of_toks (toks := #["i32"]) (by decide) (parseTy_int_tok "i32" "32" 32 l types toNat!_32),
   runText_of_toks (toks := #["i64"]) (by decide) (parseTy_int_tok "i64" "64" 64 l types toNat!_64),
   runText_of_toks (toks := #["i128"]) (by decide) (parseTy_int_tok "i128" "128" 128 l types toNat!_128)⟩

/-- **Canonical inductive `Ty` subset** (arbitrarily nested pointers of address space 0, vectors of
width 4, arrays of width 16, `void`, `label`, `metadata`, all 4 `FKind`s, and canonical integer
widths). -/
inductive CanonTy : Ty → Prop where
  | void : CanonTy .void
  | label : CanonTy .label
  | metadata : CanonTy .metadata
  | float (k : FKind) : CanonTy (.float k)
  | int1 : CanonTy (.int 1)
  | int8 : CanonTy (.int 8)
  | int16 : CanonTy (.int 16)
  | int32 : CanonTy (.int 32)
  | int64 : CanonTy (.int 64)
  | ptr0 {p : Ty} : CanonTy p → CanonTy (.ptr p 0)
  | vec4 {e : Ty} : CanonTy e → CanonTy (.vec 4 e)
  | arr16 {e : Ty} : CanonTy e → CanonTy (.arr 16 e)

/-- Canonical token representation of a `CanonTy`. -/
def tyTokens : Ty → List String
  | .void => ["void"]
  | .label => ["label"]
  | .metadata => ["metadata"]
  | .float k => [Dump.fkind k]
  | .int w => [s!"i{w}"]
  | .ptr p 0 => tyTokens p ++ ["*"]
  | .ptr p a => tyTokens p ++ ["addrspace", "(", toString a, ")", "*"]
  | .vec n e => ["<", toString n, "x"] ++ tyTokens e ++ [">"]
  | .arr n e => ["[", toString n, "x"] ++ tyTokens e ++ ["]"]
  | _ => []

/-- Depth measure for fuel bounds of `Parse.tyAux`. -/
def tyDepth : Ty → Nat
  | .ptr p _ => tyDepth p + 1
  | .vec _ e => tyDepth e + 2
  | .arr _ e => tyDepth e + 2
  | _ => 2

private theorem getD_at_len (xs ys : List String) :
    (xs ++ ys).toArray.getD xs.length "" = ys.headD "" := by
  cases ys with
  | nil => simp [Array.getD]
  | cons y rest =>
    simp only [Array.getD, List.size_toArray, List.length_append, List.length_cons]
    have hlt : xs.length < xs.length + (rest.length + 1) := by omega
    simp [hlt, List.getElem_append_right (Nat.le_refl xs.length)]

private def wrapPtr0 : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => wrapPtr0 n (.ptr t 0)

private theorem suffixAux_stars (n : Nat) :
    ∀ (base : Ty) (pre rest : List String) (fuel l : Nat) (types : Std.HashMap String Ty),
      n + 1 ≤ fuel →
      NonSuffixStart (rest.headD "") →
      (Parse.suffixAux fuel base).run
        { toks := (pre ++ List.replicate n "*" ++ rest).toArray, i := pre.length, line := l, types } =
      .ok (wrapPtr0 n base)
        { toks := (pre ++ List.replicate n "*" ++ rest).toArray,
          i := pre.length + n, line := l, types } := by
  induction n with
  | zero =>
    intro base pre rest fuel l types hfuel hns
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.replicate_zero, List.append_nil, wrapPtr0, Nat.add_zero]
      exact suffixAux_none_run f base _ (by rw [getD_at_len]; exact hns)
  | succ n ih =>
    intro base pre rest fuel l types hfuel hns
    cases fuel with
    | zero => omega
    | succ f =>
      have hreassoc : pre ++ List.replicate (n + 1) "*" ++ rest =
          (pre ++ ["*"]) ++ List.replicate n "*" ++ rest := by
        simp [List.replicate_succ, List.append_assoc]
      have hget : (pre ++ List.replicate (n + 1) "*" ++ rest).toArray.getD pre.length "" = "*" := by
        rw [List.append_assoc, getD_at_len]; simp [List.replicate_succ]
      rw [Parse.suffixAux, EStateM.run_bind, peek_run]; dsimp only
      rw [hget, my_ite_true (by decide : ("*" == "*") = true), EStateM.run_bind, skip_run]; dsimp only
      have hih := ih (.ptr base 0) (pre ++ ["*"]) rest f l types (by omega) hns
      rw [← hreassoc, show (pre ++ ["*"]).length = pre.length + 1 by simp,
        show pre.length + 1 + n = pre.length + (n + 1) by omega] at hih
      exact hih

private theorem tyDepth_ge_two : ∀ (t : Ty), 2 ≤ tyDepth t
  | .ptr p _ => by have := tyDepth_ge_two p; simp [tyDepth]; omega
  | .vec _ _ | .arr _ _ => by simp [tyDepth]
  | .void | .label | .metadata | .float _ | .int _ | .named _ | .struct _ _ | .func _ _ _ => by simp [tyDepth]

private theorem tyAux_single_tok_stars {tok : String} {t : Ty}
    (htoks : tyTokens t = [tok])
    {stars fuel l : Nat} {pre rest : List String} {types : Std.HashMap String Ty}
    (hfuel : tyDepth t + stars ≤ fuel) (hns : NonSuffixStart (rest.headD ""))
    (hbody : ∀ (f : Nat) (st : Parse.St) (hlt : st.i < st.toks.size),
      st.toks[st.i] = tok →
      (Parse.tyAux (f + 1)).run st = (Parse.suffixAux f t).run { st with i := st.i + 1 }) :
    (Parse.tyAux fuel).run
      { toks := (pre ++ tyTokens t ++ List.replicate stars "*" ++ rest).toArray,
        i := pre.length, line := l, types } =
    .ok (wrapPtr0 stars t)
      { toks := (pre ++ tyTokens t ++ List.replicate stars "*" ++ rest).toArray,
        i := pre.length + (tyTokens t).length + stars, line := l, types } := by
  have hdep := tyDepth_ge_two t
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [htoks]
    have hlt : pre.length < (pre ++ [tok] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
    have htok : (pre ++ [tok] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = tok := by
      simp [List.append_assoc]
    rw [hbody f _ hlt htok]
    have hs := suffixAux_stars stars t (pre ++ [tok]) rest f l types (by omega) hns
    simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs

private theorem tyAux_int_step (s d : String) (w : Nat) (hnat : d.toNat! = w)
    (h0 : tb s 0 = 105 := by decide) (hdig : digitsFrom s 1 = true := by decide)
    (hslice : slice s 1 s.utf8ByteSize = d := by decide)
    (hsz : s.utf8ByteSize - 1 ≤ 8 := by decide) (hw1 : w ≠ 0 := by decide)
    (hw2 : w ≤ 2 ^ 23 := by decide)
    (f : Nat) (st : Parse.St) (hlt : st.i < st.toks.size) (htok : st.toks[st.i] = s) :
    (Parse.tyAux (f + 1)).run st = (Parse.suffixAux f (.int w)).run { st with i := st.i + 1 } := by
  rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]; dsimp only
  simp only [htok, h0, hdig, beq_self_eq_true, Bool.true_and, ↓reduceIte, hslice, hnat,
    decide_eq_false (show ¬ s.utf8ByteSize - 1 > 8 by omega),
    beq_false_of_ne hw1, decide_eq_false (show ¬ w > 2 ^ 23 by omega),
    Bool.false_or, Bool.false_eq_true, EStateM.run_bind, EStateM.run_pure]

private theorem tyAux_delim_stars {e : Ty} {openTok nTok closeTok : String}
    {mkTy : Ty → Ty}
    (htoks : tyTokens (mkTy e) = [openTok, nTok, "x"] ++ tyTokens e ++ [closeTok])
    (hdep : tyDepth (mkTy e) = tyDepth e + 2)
    (hns_close : NonSuffixStart closeTok)
    (hopen : ∀ (f : Nat) (st : Parse.St) (all : List String) (pre : List String),
      st.toks = all.toArray → st.i = pre.length →
      (h0 : pre.length < all.toArray.size) → (h1 : pre.length + 1 < all.toArray.size) →
      (h2 : pre.length + 2 < all.toArray.size) →
      all.toArray[pre.length] = openTok → all.toArray[pre.length + 1] = nTok →
      all.toArray[pre.length + 2] = "x" →
      (Parse.tyAux (f + 1)).run st =
        (do let et ← Parse.tyAux f; Parse.expect closeTok; Parse.suffixAux f (mkTy et)).run
          { st with i := pre.length + 3 })
    (ih : ∀ (stars : Nat) (pre rest : List String) (fuel l : Nat) (types : Std.HashMap String Ty),
      tyDepth e + stars ≤ fuel → NonSuffixStart (rest.headD "") →
      (Parse.tyAux fuel).run
        { toks := (pre ++ tyTokens e ++ List.replicate stars "*" ++ rest).toArray,
          i := pre.length, line := l, types } =
      .ok (wrapPtr0 stars e)
        { toks := (pre ++ tyTokens e ++ List.replicate stars "*" ++ rest).toArray,
          i := pre.length + (tyTokens e).length + stars, line := l, types })
    {stars fuel l : Nat} {pre rest : List String} {types : Std.HashMap String Ty}
    (hfuel : tyDepth (mkTy e) + stars ≤ fuel) (hns : NonSuffixStart (rest.headD "")) :
    (Parse.tyAux fuel).run
      { toks := (pre ++ tyTokens (mkTy e) ++ List.replicate stars "*" ++ rest).toArray,
        i := pre.length, line := l, types } =
    .ok (wrapPtr0 stars (mkTy e))
      { toks := (pre ++ tyTokens (mkTy e) ++ List.replicate stars "*" ++ rest).toArray,
        i := pre.length + (tyTokens (mkTy e)).length + stars, line := l, types } := by
  cases fuel with
  | zero => omega
  | succ f =>
    have htoks_eq : pre ++ tyTokens (mkTy e) ++ List.replicate stars "*" ++ rest =
        pre ++ [openTok, nTok, "x"] ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest) := by
      simp [htoks, List.append_assoc]
    rw [htoks_eq]
    let all := pre ++ [openTok, nTok, "x"] ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest)
    have hlen0 : pre.length < all.toArray.size := by simp [all]
    have hlen1 : pre.length + 1 < all.toArray.size := by simp [all]
    have hlen2 : pre.length + 2 < all.toArray.size := by simp [all]
    have h0 : all.toArray[pre.length] = openTok := by simp [all, List.append_assoc]
    have h1 : all.toArray[pre.length + 1] = nTok := by
      have h := getD_at_len (pre ++ [openTok]) ([nTok, "x"] ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest))
      rw [show (pre ++ [openTok]).length = pre.length + 1 by simp,
        show (pre ++ [openTok]) ++ ([nTok, "x"] ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest)) = all by
          simp [all, List.append_assoc]] at h
      simp only [Array.getD, hlen1, ↓reduceDIte] at h; exact h
    have h2 : all.toArray[pre.length + 2] = "x" := by
      have h := getD_at_len (pre ++ [openTok, nTok]) (["x"] ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest))
      rw [show (pre ++ [openTok, nTok]).length = pre.length + 2 by simp,
        show (pre ++ [openTok, nTok]) ++ (["x"] ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest)) = all by
          simp [all, List.append_assoc]] at h
      simp only [Array.getD, hlen2, ↓reduceDIte] at h; exact h
    change (Parse.tyAux (f + 1)).run { toks := all.toArray, i := pre.length, line := l, types } = _
    rw [hopen f _ all pre rfl rfl hlen0 hlen1 hlen2 h0 h1 h2, EStateM.run_bind]
    have hih := ih 0 (pre ++ [openTok, nTok, "x"]) ([closeTok] ++ List.replicate stars "*" ++ rest) f l types
      (by omega) (by simpa using hns_close)
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero, wrapPtr0, List.length_append,
      List.length_cons, List.length_nil] at hih
    have hreassoc : (pre ++ [openTok, nTok, "x"]) ++ tyTokens e ++ ([closeTok] ++ List.replicate stars "*" ++ rest) = all := by
      simp [all, List.append_assoc]
    rw [hreassoc] at hih; rw [hih]; dsimp only
    have hcl_pos : pre.length + 3 + (tyTokens e).length < all.toArray.size := by simp [all]; omega
    have hcl_tok : all.toArray[pre.length + 3 + (tyTokens e).length] = closeTok := by
      have h := getD_at_len (pre ++ [openTok, nTok, "x"] ++ tyTokens e) ([closeTok] ++ List.replicate stars "*" ++ rest)
      rw [show (pre ++ [openTok, nTok, "x"] ++ tyTokens e).length = pre.length + 3 + (tyTokens e).length by simp; omega,
        show (pre ++ [openTok, nTok, "x"] ++ tyTokens e) ++ ([closeTok] ++ List.replicate stars "*" ++ rest) = all by
          simp [all, List.append_assoc]] at h
      simp only [Array.getD, hcl_pos, ↓reduceDIte] at h; exact h
    rw [EStateM.run_bind, expect_run _ closeTok hcl_pos hcl_tok]; dsimp only
    have hs := suffixAux_stars stars (mkTy e) (pre ++ [openTok, nTok, "x"] ++ tyTokens e ++ [closeTok])
      rest f l types (by omega) hns
    have hreassoc2 : (pre ++ [openTok, nTok, "x"] ++ tyTokens e ++ [closeTok]) ++ List.replicate stars "*" ++ rest = all := by
      simp [all, List.append_assoc]
    have hlen_end : (pre ++ [openTok, nTok, "x"] ++ tyTokens e ++ [closeTok]).length =
        pre.length + 3 + (tyTokens e).length + 1 := by simp; omega
    have hlen_tot : pre.length + 3 + (tyTokens e).length + 1 + stars =
        pre.length + (tyTokens (mkTy e)).length + stars := by simp [htoks]; omega
    rw [hreassoc2, hlen_end, hlen_tot] at hs; exact hs

private theorem parseTy_tokens_stars {t : Ty} (ht : CanonTy t) :
    ∀ (stars : Nat) (pre rest : List String) (fuel l : Nat) (types : Std.HashMap String Ty),
      tyDepth t + stars ≤ fuel →
      NonSuffixStart (rest.headD "") →
      (Parse.tyAux fuel).run
        { toks := (pre ++ tyTokens t ++ List.replicate stars "*" ++ rest).toArray,
          i := pre.length, line := l, types } =
      .ok (wrapPtr0 stars t)
        { toks := (pre ++ tyTokens t ++ List.replicate stars "*" ++ rest).toArray,
          i := pre.length + (tyTokens t).length + stars, line := l, types } := by
  induction ht with
  | void =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars rfl hfuel hns fun f st hlt htok => by
      simp only [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt, htok,
        show (tb "void" 0 == 105 && digitsFrom "void" 1) = false by decide,
        show (tb "void" 0 == 37) = false by decide, show fkind? "void" = none from rfl,
        show ("void" == "void") = true by decide, Bool.false_eq_true, ↓reduceIte, EStateM.run_pure]
  | label =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars rfl hfuel hns fun f st hlt htok => by
      simp only [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt, htok,
        show (tb "label" 0 == 105 && digitsFrom "label" 1) = false by decide,
        show (tb "label" 0 == 37) = false by decide, show fkind? "label" = none from rfl,
        show ("label" == "void") = false by decide, show ("label" == "{") = false by decide,
        show ("label" == "<") = false by decide, show ("label" == "[") = false by decide,
        show ("label" == "label") = true by decide, Bool.false_eq_true, ↓reduceIte, EStateM.run_pure]
  | metadata =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars rfl hfuel hns fun f st hlt htok => by
      simp only [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt, htok,
        show (tb "metadata" 0 == 105 && digitsFrom "metadata" 1) = false by decide,
        show (tb "metadata" 0 == 37) = false by decide, show fkind? "metadata" = none from rfl,
        show ("metadata" == "void") = false by decide, show ("metadata" == "{") = false by decide,
        show ("metadata" == "<") = false by decide, show ("metadata" == "[") = false by decide,
        show ("metadata" == "label") = false by decide, show ("metadata" == "metadata") = true by decide,
        Bool.false_eq_true, ↓reduceIte, EStateM.run_pure]
  | float k =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars rfl hfuel hns fun f st hlt htok => by
      have hnoti : (tb (Dump.fkind k) 0 == 105 && digitsFrom (Dump.fkind k) 1) = false := by cases k <;> decide
      have hnotp : (tb (Dump.fkind k) 0 == 37) = false := by cases k <;> decide
      simp only [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt, htok, hnoti, hnotp,
        fkind_roundtrip k, Bool.false_eq_true, ↓reduceIte, EStateM.run_pure]
  | int1 =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars (tok := "i1") rfl hfuel hns (tyAux_int_step "i1" "1" 1 toNat!_1)
  | int8 =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars (tok := "i8") rfl hfuel hns (tyAux_int_step "i8" "8" 8 toNat!_8)
  | int16 =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars (tok := "i16") rfl hfuel hns (tyAux_int_step "i16" "16" 16 toNat!_16)
  | int32 =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars (tok := "i32") rfl hfuel hns (tyAux_int_step "i32" "32" 32 toNat!_32)
  | int64 =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_single_tok_stars (tok := "i64") rfl hfuel hns (tyAux_int_step "i64" "64" 64 toNat!_64)
  | @ptr0 p hp ih =>
    intro stars pre rest fuel l types hfuel hns
    have hih := ih (stars + 1) pre rest fuel l types (by simp [tyDepth] at hfuel; omega) hns
    have htoks_eq : pre ++ tyTokens (.ptr p 0) ++ List.replicate stars "*" ++ rest =
        pre ++ tyTokens p ++ List.replicate (stars + 1) "*" ++ rest := by
      simp [tyTokens, List.replicate_succ, List.append_assoc]
    have hlen_eq : pre.length + (tyTokens (.ptr p 0)).length + stars =
        pre.length + (tyTokens p).length + (stars + 1) := by simp [tyTokens]; omega
    rw [htoks_eq, hlen_eq]; simpa [wrapPtr0] using hih
  | @vec4 e he ih =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_delim_stars (openTok := "<") (nTok := "4") (closeTok := ">")
      (mkTy := Ty.vec 4) (by simp [tyTokens]; rfl) rfl
      ⟨by decide, by decide, by decide⟩
      (fun f st all pre' hst hi h0 h1 h2 ht0 ht1 ht2 => by
        cases st; simp only at hst hi; subst hst; subst hi
        have hget1 : all.toArray.getD (pre'.length + 1) "" = "4" := by simp only [Array.getD, h1, ↓reduceDIte]; exact ht1
        have hget2 : all.toArray.getD (pre'.length + 2) "" = "x" := by simp only [Array.getD, h2, ↓reduceDIte]; exact ht2
        rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ h0]; dsimp only
        rw [ht0, my_ite_false (by decide), my_ite_false (by decide), show fkind? "<" = none from rfl]
        dsimp only
        rw [my_ite_false (by decide), my_ite_false (by decide), my_ite_true (by decide)]
        rw [EStateM.run_bind, peek_run]; dsimp only
        rw [hget1, my_ite_false (by decide), EStateM.run_bind, natTok_run _ 4 h1 (by rw [ht1]; exact int?_4)]
        dsimp only
        rw [show pre'.length + 1 + 1 = pre'.length + 2 by omega, EStateM.run_bind, peek_run]; dsimp only
        rw [hget2, my_ite_false (by decide), EStateM.run_bind, expect_run _ "x" h2 ht2]; dsimp only
        rw [show pre'.length + 2 + 1 = pre'.length + 3 by omega]; rfl)
      ih hfuel hns
  | @arr16 e he ih =>
    intro stars pre rest fuel l types hfuel hns
    exact tyAux_delim_stars (openTok := "[") (nTok := "16") (closeTok := "]")
      (mkTy := Ty.arr 16) (by simp [tyTokens]; rfl) rfl
      ⟨by decide, by decide, by decide⟩
      (fun f st all pre' hst hi h0 h1 h2 ht0 ht1 ht2 => by
        cases st; simp only at hst hi; subst hst; subst hi
        rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ h0]; dsimp only
        rw [ht0, my_ite_false (by decide), my_ite_false (by decide), show fkind? "[" = none from rfl]
        dsimp only
        rw [my_ite_false (by decide), my_ite_false (by decide), my_ite_false (by decide),
          my_ite_true (by decide)]
        rw [EStateM.run_bind, natTok_run _ 16 h1 (by rw [ht1]; exact int?_16)]; dsimp only
        rw [show pre'.length + 1 + 1 = pre'.length + 2 by omega, EStateM.run_bind,
          expect_run _ "x" h2 ht2]; dsimp only
        rw [show pre'.length + 2 + 1 = pre'.length + 3 by omega]; rfl)
      ih hfuel hns

/-- **Universal inductive `Ty` token-stream roundtrip**: for any arbitrarily nested `CanonTy t`
and any non-suffix-starting tail `rest`, `Parse.tyAux` parses `(tyTokens t ++ rest)` back to
`.ok t` advancing the cursor by exactly `(tyTokens t).length`. -/
theorem parseTy_tokens_roundtrip {t : Ty} (ht : CanonTy t)
    (rest : List String) (fuel l : Nat) (types : Std.HashMap String Ty)
    (hfuel : tyDepth t ≤ fuel) (hns : NonSuffixStart (rest.headD "")) :
    (Parse.tyAux fuel).run { toks := (tyTokens t ++ rest).toArray, i := 0, line := l, types } =
    .ok t { toks := (tyTokens t ++ rest).toArray, i := (tyTokens t).length, line := l, types } := by
  have h := parseTy_tokens_stars ht 0 [] rest fuel l types (by omega) hns
  simpa [wrapPtr0] using h

/-- **Canonical constant value roundtrips (`undef`, `poison`, `zeroinitializer`, `null`, `bool`)**:
universal over arbitrary types `t : Ty` (and pointer types for `null`). -/
theorem parseValue_undef_roundtrip (t : Ty) (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Print.bare (.undef t)) l types (Parse.value t) = .ok (.undef t) := by
  have hb : Print.bare (.undef t) = "undef" := rfl
  rw [hb]
  exact runText_of_toks_match (toks := #["undef"]) (by decide) rfl

theorem parseValue_poison_roundtrip (t : Ty) (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Print.bare (.poison t)) l types (Parse.value t) = .ok (.poison t) := by
  have hb : Print.bare (.poison t) = "poison" := rfl
  rw [hb]
  exact runText_of_toks_match (toks := #["poison"]) (by decide) rfl

theorem parseValue_zero_roundtrip (t : Ty) (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Print.bare (.zero t)) l types (Parse.value t) = .ok (.zero t) := by
  have hb : Print.bare (.zero t) = "zeroinitializer" := rfl
  rw [hb]
  exact runText_of_toks_match (toks := #["zeroinitializer"]) (by decide) rfl

theorem parseValue_null_roundtrip (p : Ty) (a : AddrSpace) (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Print.bare (.null (.ptr p a))) l types (Parse.value (.ptr p a)) =
      .ok (.null (.ptr p a)) := by
  have hb : Print.bare (.null (.ptr p a)) = "null" := rfl
  rw [hb]
  exact runText_of_toks_match (toks := #["null"]) (by decide) rfl

private theorem parseValue_num_run (tok : String) (t : Ty) (l : Nat) (types : Std.HashMap String Ty)
    (hnotpct : (tb tok 0 == 37) = false := by decide)
    (hnotat : (tb tok 0 == 64) = false := by decide)
    (hnum : (isDigit (tb tok 0) || tb tok 0 == 45 || tb tok 0 == 43) = true := by decide) :
    (Parse.value t).run { toks := #[tok], i := 0, line := l, types } =
      (Parse.num tok t).run { toks := #[tok], i := 1, line := l, types } := by
  unfold Parse.value
  rw [parseFuel_bind_run, show (#[tok].size - 0) * 4 + 64 = 67 + 1 from rfl, Parse.valueAux,
    EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
  rw [Array.getElem_singleton, my_ite_false (by simp [hnotpct]), my_ite_false (by simp [hnotat]),
    my_ite_true hnum]

/-- **Integer literal value roundtrip**: for EVERY bit width `w : Nat`, canonical signed and
unsigned integer literals (`0`, `1`, `-1`, `42`) printed by `Print.bare` parse back via
`Parse.runText ... (Parse.value (.int w))` to `.ok (.int (.int w) v)`. -/
theorem parseValue_int_roundtrip (w l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Print.bare (.int (.int w) 0)) l types (Parse.value (.int w)) = .ok (.int (.int w) 0) ∧
    Parse.runText (Print.bare (.int (.int w) 1)) l types (Parse.value (.int w)) = .ok (.int (.int w) 1) ∧
    Parse.runText (Print.bare (.int (.int w) (-1))) l types (Parse.value (.int w)) = .ok (.int (.int w) (-1)) ∧
    Parse.runText (Print.bare (.int (.int w) 42)) l types (Parse.value (.int w)) = .ok (.int (.int w) 42) := by
  have go : ∀ (tok : String) (v : Int), Print.bare (.int (.int w) v) = tok →
      tokenize tok.toUTF8 0 tok.toUTF8.size = #[tok] →
      (tb tok 0 == 37) = false → (tb tok 0 == 64) = false →
      (isDigit (tb tok 0) || tb tok 0 == 45 || tb tok 0 == 43) = true →
      Lex.int? tok = some v →
      Parse.runText (Print.bare (.int (.int w) v)) l types (Parse.value (.int w)) =
        .ok (.int (.int w) v) := fun tok v hb htok h1 h2 h3 hint => by
    rw [hb]; apply runText_of_toks (toks := #[tok]) htok
    rw [parseValue_num_run tok (.int w) l types h1 h2 h3, Parse.num]
    simp [hint]; rfl
  exact ⟨go "0" 0 rfl (by decide) (by decide) (by decide) (by decide) (by lit_str_nat),
    go "1" 1 rfl (by decide) (by decide) (by decide) (by decide) (by lit_str_nat),
    go "-1" (-1) rfl (by decide) (by decide) (by decide) (by decide) (by lit_str_nat),
    go "42" 42 rfl (by decide) (by decide) (by decide) (by decide) (by lit_str_nat)⟩

/-- **Hex float literal value roundtrip**: canonical half (`0xH3C00` = 1.0h), bfloat (`0xR3F80`
= 1.0bf), and double (`0x3FF0000000000000` = 1.0d) IEEE bit-pattern literals parse back to their
exact bit patterns via `Parse.runText ... (Parse.value (.float k))`. -/
theorem parseValue_float_hex_roundtrip (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText "0xH3C00" l types (Parse.value (.float .half)) = .ok (.float (.float .half) 0x3C00) ∧
    Parse.runText "0xR3F80" l types (Parse.value (.float .bfloat)) = .ok (.float (.float .bfloat) 0x3F80) ∧
    Parse.runText "0x3FF0000000000000" l types (Parse.value (.float .double)) =
      .ok (.float (.float .double) 0x3FF0000000000000) := by
  have step_flt : ∀ (tok : String) (k : FKind) (bits : Nat),
      tokenize tok.toUTF8 0 tok.toUTF8.size = #[tok] →
      (tb tok 0 == 37) = false → (tb tok 0 == 64) = false →
      (isDigit (tb tok 0) || tb tok 0 == 45 || tb tok 0 == 43) = true →
      (Parse.floatBits tok k).run { toks := #[tok], i := 1, line := l, types } =
        .ok bits { toks := #[tok], i := 1, line := l, types } →
      Parse.runText tok l types (Parse.value (.float k)) = .ok (.float (.float k) bits) :=
    fun tok k bits htok h1 h2 h3 hfb => runText_of_toks (toks := #[tok]) htok <| by
      rw [parseValue_num_run tok (.float k) l types h1 h2 h3, Parse.num, EStateM.run_bind, hfb]
      rfl
  have hex16 : ∀ (tok sub : String) (k : FKind) (bits : Nat),
      (tb tok 0 == 48 && tb tok 1 == 120) = true →
      (tb tok 2 == 75 || tb tok 2 == 76 || tb tok 2 == 77) = false →
      (tb tok 2 == 72 || tb tok 2 == 82) = true →
      (k != if (tb tok 2 == 72) = true then FKind.half else FKind.bfloat) = false →
      slice tok 3 tok.utf8ByteSize = sub → hexNat? sub = some bits → ¬ (bits ≥ 2 ^ 16) →
      (Parse.floatBits tok k).run { toks := #[tok], i := 1, line := l, types } =
        .ok bits { toks := #[tok], i := 1, line := l, types } :=
    fun tok sub k bits h0 h1 h2 h3 h4 h5 h6 => by
      simp only [Parse.floatBits, h0, h1, h2, h4, h5, Option.getD_some, h6,
        Bool.false_eq_true, ↓reduceIte, h3]; rfl
  refine ⟨step_flt "0xH3C00" .half 0x3C00 (by decide) (by decide) (by decide) (by decide)
      (hex16 "0xH3C00" "3C00" .half 0x3C00 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [hexNat?, String.foldl_eq_foldl_toList, hexVal]) (by decide)),
    step_flt "0xR3F80" .bfloat 0x3F80 (by decide) (by decide) (by decide) (by decide)
      (hex16 "0xR3F80" "3F80" .bfloat 0x3F80 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp [hexNat?, String.foldl_eq_foldl_toList, hexVal]) (by decide)),
    step_flt "0x3FF0000000000000" .double 0x3FF0000000000000 (by decide) (by decide) (by decide) (by decide) ?_⟩
  have hhexD : hexNat? "3FF0000000000000" = some 0x3FF0000000000000 := by
    simp [hexNat?, String.foldl_eq_foldl_toList, hexVal]
  simp only [Parse.floatBits,
    show (tb "0x3FF0000000000000" 0 == 48 && tb "0x3FF0000000000000" 1 == 120) = true by decide,
    show (tb "0x3FF0000000000000" 2 == 75 || tb "0x3FF0000000000000" 2 == 76 ||
          tb "0x3FF0000000000000" 2 == 77) = false by decide,
    show (tb "0x3FF0000000000000" 2 == 72 || tb "0x3FF0000000000000" 2 == 82) = false by decide,
    show slice "0x3FF0000000000000" 2 "0x3FF0000000000000".utf8ByteSize = "3FF0000000000000" by decide,
    hhexD, Option.getD_some, show ¬ (0x3FF0000000000000 ≥ 2 ^ 64) by decide,
    Bool.false_eq_true, ↓reduceIte]; rfl

private theorem value_ident_run (isLocal : Bool) (toks : Array String) (i l : Nat)
    (types : Std.HashMap String Ty) (t : Ty) (tok nm : String)
    (hlt : i < toks.size) (htok : toks[i] = tok) (hsz : 2 ≤ tok.utf8ByteSize)
    (h0 : tb tok 0 = if isLocal then 37 else 64) (hnm : nameOf tok = nm) :
    (Parse.value t).run { toks, i, line := l, types } =
      .ok (if isLocal then .local nm t else .global nm t) { toks, i := i + 1, line := l, types } := by
  unfold Parse.value
  rw [parseFuel_bind_run, show (toks.size - i) * 4 + 64 = ((toks.size - i) * 4 + 63) + 1 by omega,
    Parse.valueAux, EStateM.run_bind, next_run_lt _ hlt]; dsimp only; rw [htok]
  cases isLocal
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [my_ite_false (by rw [h0]; decide), my_ite_true (by simp [h0]),
      EStateM.run_bind, nameTok_run _ tok nm hsz (by simp [h0]) hnm]; rfl
  · simp only [↓reduceIte] at h0 ⊢
    rw [my_ite_true (by simp [h0]),
      EStateM.run_bind, nameTok_run _ tok nm hsz (by simp [h0]) hnm]; rfl

/-- **Token-level identifier value roundtrip**: any non-empty ASCII plain identifier `%name` or
`@name` parses back to `.local name t` or `.global name t` for every `t : Ty`. -/
theorem parseValue_local_tok_roundtrip (nm : String) (t : Ty) (l : Nat)
    (types : Std.HashMap String Ty)
    (hne : 2 ≤ ("%" ++ nm).utf8ByteSize)
    (h0 : tb ("%" ++ nm) 0 = 37)
    (h1 : nameOf ("%" ++ nm) = nm) :
    (match (Parse.value t).run { toks := #["%" ++ nm], i := 0, line := l, types } with
     | .ok a _ => Except.ok a | .error ε _ => Except.error ε) = .ok (.local nm t) := by
  rw [value_ident_run true #["%" ++ nm] 0 l types t ("%" ++ nm) nm (by simp) rfl hne h0 h1]; rfl

theorem parseValue_global_tok_roundtrip (nm : String) (t : Ty) (l : Nat)
    (types : Std.HashMap String Ty)
    (hne : 2 ≤ ("@" ++ nm).utf8ByteSize)
    (h0 : tb ("@" ++ nm) 0 = 64)
    (h1 : nameOf ("@" ++ nm) = nm) :
    (match (Parse.value t).run { toks := #["@" ++ nm], i := 0, line := l, types } with
     | .ok a _ => Except.ok a | .error ε _ => Except.error ε) = .ok (.global nm t) := by
  rw [value_ident_run false #["@" ++ nm] 0 l types t ("@" ++ nm) nm (by simp) rfl hne h0 h1]; rfl

/-- Helper: parse any single `FKind` type token inside `Parse.ty`. -/
private theorem ty_fkind_run (k : FKind) (toks : Array String) (i l : Nat)
    (types : Std.HashMap String Ty) (hlt : i < toks.size) (htok : toks[i] = Dump.fkind k)
    (hns : NonSuffixStart (toks.getD (i + 1) "")) :
    Parse.ty.run { toks, i, line := l, types } =
      .ok (.float k) { toks, i := i + 1, line := l, types } := by
  have hnoti : (tb (Dump.fkind k) 0 == 105 && digitsFrom (Dump.fkind k) 1) = false := by cases k <;> decide
  have hnotp : (tb (Dump.fkind k) 0 == 37) = false := by cases k <;> decide
  unfold Parse.ty
  rw [parseFuel_bind_run, show (toks.size - i) * 4 + 64 = ((toks.size - i) * 4 + 63) + 1 by omega,
    Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]; dsimp only
  rw [htok, my_ite_false (by simp [hnoti]), my_ite_false (by simp [hnotp]), fkind_roundtrip k]; dsimp only
  rw [show (toks.size - i) * 4 + 63 = ((toks.size - i) * 4 + 62) + 1 by omega]
  exact suffixAux_none_run _ (.float k) _ hns

private theorem tv_float_local_run (toks : Array String) (i l : Nat)
    (types : Std.HashMap String Ty) (tok nm : String)
    (h0 : i < toks.size) (h1 : i + 1 < toks.size)
    (ht0 : toks[i] = "float") (ht1 : toks[i + 1] = tok)
    (hns : NonSuffixStart (toks.getD (i + 1) ""))
    (hsz : 2 ≤ tok.utf8ByteSize := by decide) (hpct : tb tok 0 = 37 := by decide)
    (hnm : nameOf tok = nm := by decide) :
    Parse.tv.run { toks, i, line := l, types } =
      .ok (.local nm (.float .float)) { toks, i := i + 2, line := l, types } := by
  unfold Parse.tv
  rw [parseFuel_bind_run, show (toks.size - i) * 4 + 64 = (((toks.size - i) * 4 + 62) + 1) + 1 by omega,
    Parse.tvAux, EStateM.run_bind, ty_fkind_run .float toks i l types h0 ht0 hns]; dsimp only
  rw [Parse.valueAux, EStateM.run_bind, next_run_lt _ h1]; dsimp only
  rw [ht1, my_ite_true (by simp [hpct]), EStateM.run_bind,
    nameTok_run _ tok nm hsz (by simp [hpct]) hnm]; rfl

/-- **Terminator `Parse.instrCore` roundtrip**: canonical `br`, `ret void`, `ret float`, and
`unreachable` instructions parse back to their exact AST `(ty, op, flags)` and consume all
tokens. -/
theorem parseInstrCore_term_roundtrip (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore "br").run { toks := #["label", "%bb1"], i := 0, line := l, types } =
      .ok (.void, .br "bb1", []) { toks := #["label", "%bb1"], i := 2, line := l, types } ∧
    (Parse.instrCore "ret").run { toks := #["void"], i := 0, line := l, types } =
      .ok (.void, .ret none, []) { toks := #["void"], i := 1, line := l, types } ∧
    (Parse.instrCore "ret").run { toks := #["float", "%x"], i := 0, line := l, types } =
      .ok (.void, .ret (some (.local "x" (.float .float))), [])
        { toks := #["float", "%x"], i := 2, line := l, types } ∧
    (Parse.instrCore "unreachable").run { toks := #[], i := 0, line := l, types } =
      .ok (.void, .unreachable, []) { toks := #[], i := 0, line := l, types } := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · change (do if (← Parse.accept "label") then pure (Ty.void, Op.br (← Parse.name), []) else _).run _ = _
    rw [EStateM.run_bind, accept_run_true _ "label" (by simp) rfl]; dsimp only
    rw [ite_eq_left rfl, EStateM.run_bind, Parse.name, EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
    rw [show (#["label", "%bb1"] : Array String)[1] = "%bb1" from rfl,
      nameTok_run _ "%bb1" "bb1" (by decide) (by decide) (by decide)]; rfl
  · change (do if (← Parse.accept "void") then pure (Ty.void, Op.ret none, []) else _).run _ = _
    rw [EStateM.run_bind, accept_run_true _ "void" (by simp) rfl]; rfl
  · change (do if (← Parse.accept "void") then pure (Ty.void, Op.ret none, []) else do
      let v ← Parse.tv; pure (Ty.void, Op.ret (some v), [])).run _ = _
    rw [EStateM.run_bind, accept_run_false _ "void" (by simp [Array.getD])]; dsimp only
    rw [ite_eq_right (by decide), EStateM.run_bind,
      tv_float_local_run _ 0 l types "%x" "x" (by simp) (by simp) rfl rfl ⟨by decide, by decide, by decide⟩]; rfl

/-- **Cast instruction `Parse.instrCore` roundtrip** across ALL 13 `CastOp` opcodes:
for every `c : CastOp`, `Parse.instrCore (Dump.castop c)` parses `"float %x to double"` back to
`(.float .double, .cast c (.local "x" (.float .float)) (.float .double), [])`. -/
theorem parseInstrCore_cast_roundtrip (c : CastOp) (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore (Dump.castop c)).run
      { toks := #["float", "%x", "to", "double"], i := 0, line := l, types } =
      .ok (.float .double, .cast c (.local "x" (.float .float)) (.float .double), [])
        { toks := #["float", "%x", "to", "double"], i := 4, line := l, types } := by
  have hnb : binop? (Dump.castop c) = none := by cases c <;> rfl
  unfold Parse.instrCore; rw [hnb, castop_roundtrip c]; dsimp only
  rw [EStateM.run_bind,
    tv_float_local_run _ 0 l types "%x" "x" (by simp) (by simp) rfl rfl ⟨by decide, by decide, by decide⟩]
  dsimp only; rw [EStateM.run_bind, expect_run _ "to" (by simp) rfl]; dsimp only
  rw [EStateM.run_bind,
    ty_fkind_run .double _ 3 l types (by simp) rfl ⟨by decide, by decide, by decide⟩]; rfl

/-- **Integer comparison (`icmp`) `Parse.instrCore` roundtrip** across ALL 10 `ICmp` predicates:
for every `p : ICmp`, `Parse.instrCore "icmp"` parses `[Dump.icmp p, "float", "%a", ",", "%b"]`
back to `(.int 1, .icmp p (.local "a" (.float .float)) (.local "b" (.float .float)), [])`. -/
theorem parseInstrCore_icmp_roundtrip (p : ICmp) (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore "icmp").run
      { toks := #[Dump.icmp p, "float", "%a", ",", "%b"], i := 0, line := l, types } =
      .ok (.int 1, .icmp p (.local "a" (.float .float)) (.local "b" (.float .float)), [])
        { toks := #[Dump.icmp p, "float", "%a", ",", "%b"], i := 5, line := l, types } := by
  let toks : Array String := #[Dump.icmp p, "float", "%a", ",", "%b"]
  have hgd2 : toks.getD 2 "" = "%a" := by simp [toks, Array.getD]
  change (do
    let fl ← if ("icmp" == "fcmp") = true then Parse.flagsFrom Parse.fmf else pure []
    let ps ← Parse.next
    let t ← Parse.ty
    let mkOp ← if ("icmp" == "icmp") = true then
        match icmp? ps with
        | some p => pure (fun a b => Op.icmp p a b)
        | none => Parse.err s!"unknown icmp predicate '{ps}'"
      else match fcmp? ps with
        | some p => pure (fun a b => Op.fcmp p a b)
        | none => Parse.err s!"unknown fcmp predicate '{ps}'"
    let a ← Parse.value t
    Parse.expect ","
    let b ← Parse.value t
    pure (Parse.cmpTy t, mkOp a b, fl)).run { toks, i := 0, line := l, types } = _
  rw [ite_eq_right (by decide), EStateM.run_bind, EStateM.run_pure]; dsimp only
  rw [EStateM.run_bind, next_run_lt _ (by simp [toks])]; dsimp only
  rw [show toks[0]'(by simp [toks]) = Dump.icmp p from rfl, EStateM.run_bind,
    ty_fkind_run .float toks 1 l types (by simp [toks]) rfl (by rw [hgd2]; exact ⟨by decide, by decide, by decide⟩)]
  dsimp only
  rw [ite_eq_left (by decide), icmp_roundtrip p, EStateM.run_bind, EStateM.run_pure]; dsimp only
  rw [EStateM.run_bind, value_ident_run true toks 2 l types (.float .float) "%a" "a"
    (by simp [toks]) rfl (by decide) (by decide) (by decide)]; dsimp only
  rw [EStateM.run_bind, expect_run _ "," (by simp [toks]) rfl]; dsimp only
  rw [EStateM.run_bind, value_ident_run true toks 4 l types (.float .float) "%b" "b"
    (by simp [toks]) rfl (by decide) (by decide) (by decide)]; rfl

/-- **Freeze instruction `Parse.instrCore` roundtrip**: `freeze float %x` parses back to
`(.float .float, .freeze (.local "x" (.float .float)), [])`. -/
theorem parseInstrCore_freeze_roundtrip (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore "freeze").run { toks := #["float", "%x"], i := 0, line := l, types } =
      .ok (.float .float, .freeze (.local "x" (.float .float)), [])
        { toks := #["float", "%x"], i := 2, line := l, types } := by
  change (do let v ← Parse.tv; pure (Dump.valTy v, Op.freeze v, [])).run _ = _
  rw [EStateM.run_bind,
    tv_float_local_run _ 0 l types "%x" "x" (by simp) (by simp) rfl rfl ⟨by decide, by decide, by decide⟩]; rfl

/-! ## 3. Well-formedness invariants of `Parse.body`, `Parse.parseFn`, `Parse.instr`, `Parse.parseModule` -/

theorem parse_isTerminator_eq_wf (op : Op) :
    Parse.isTerminator op = WF.isTerminator op := by cases op <;> rfl

/-- Predicate: every block in `blocks` is non-empty and ends in a terminator. -/
def BlocksTerminated (blocks : Array Block) : Prop :=
  ∀ b ∈ blocks.toList,
    b.instrs.isEmpty = false ∧
    ∃ last, b.instrs.back? = some last ∧ WF.isTerminator last.op = true

private theorem checkTerminators_loop_sound (first : Nat) :
    ∀ (xs : List Block) (u : PUnit),
      (forIn (m := Except Parse.Err) xs u fun b _ =>
        match b.instrs.back? with
        | some i =>
          if (!Parse.isTerminator i.op) = true then do
            throw ⟨i.line, s!"block %{b.label} does not end in a supported terminator"⟩
            pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit)
        | none => do
          throw ⟨first + 1, s!"block %{b.label} does not end in a supported terminator"⟩
          pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit →
      ∀ b ∈ xs, b.instrs.isEmpty = false ∧
        ∃ last, b.instrs.back? = some last ∧ WF.isTerminator last.op = true := by
  intro xs; induction xs with
  | nil => intro _ _ _ hb; cases hb
  | cons b rest ih =>
    intro u h b' hb'; rw [List.forIn_cons] at h
    cases hback : b.instrs.back? with
    | none => simp [hback, bind, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
    | some i =>
      simp only [hback] at h
      split at h
      · simp [bind, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
      · rename_i hnt
        have hterm : WF.isTerminator i.op = true := by
          rw [← parse_isTerminator_eq_wf]; cases ht : Parse.isTerminator i.op <;> simp_all
        have hne : b.instrs.isEmpty = false := by
          cases he : b.instrs.isEmpty
          · rfl
          · simp [Array.back?, show b.instrs.size = 0 by simpa [Array.isEmpty] using he] at hback
        simp only [bind, pure, Except.bind] at h
        cases hb' with
        | head => exact ⟨hne, i, hback, hterm⟩
        | tail _ hmem => exact ih PUnit.unit h b' hmem

/-- **Block terminator soundness of `Parse.body`**: every block returned by `Parse.body` is
non-empty and ends with a terminator instruction (`WF.isTerminator`). -/
theorem body_blocks_terminated {L : Parse.Lines} {types : Std.HashMap String Ty}
    {first stop num : Nat} {blocks : Array Block}
    (h : Parse.body L types first stop num = .ok blocks) :
    BlocksTerminated blocks := by
  unfold Parse.body at h; dsimp only [bind, pure, Except.bind] at h
  cases hloop : forIn (m := Except Parse.Err) (Lean.Loop.mk) ((#[], none, first) : Array Block × Option Block × Nat) _ with
  | error _ => rw [hloop] at h; cases h
  | ok st =>
    rw [hloop] at h; dsimp only at h
    cases hc : st.2.1 with
    | none =>
      rw [hc] at h; dsimp only at h
      cases hchk : forIn (m := Except Parse.Err) st.1 PUnit.unit _ with
      | error _ => rw [hchk] at h; cases h
      | ok _ =>
        rw [hchk] at h; simp only [Except.pure, Except.ok.injEq] at h; subst h
        rw [← Array.forIn_toList] at hchk
        exact checkTerminators_loop_sound first _ PUnit.unit hchk
    | some b =>
      rw [hc] at h; dsimp only at h
      cases hchk : forIn (m := Except Parse.Err) (st.1.push b) PUnit.unit _ with
      | error _ => rw [hchk] at h; cases h
      | ok _ =>
        rw [hchk] at h; simp only [Except.pure, Except.ok.injEq] at h; subst h
        rw [← Array.forIn_toList] at hchk
        exact checkTerminators_loop_sound first _ PUnit.unit hchk

private theorem estatem_err_ne_ok {α : Type} {msg : String} {s s' : Parse.St} {a : α}
    (h : (Parse.err msg).run s = .ok a s') : False := by
  unfold Parse.err at h; rw [EStateM.run_bind, EStateM.run_get] at h; cases h

private theorem estatem_jp_err_ok {α : Type} {c : Prop} [Decidable c]
    {msg : String} {jp : Unit → Parse.P α} {s s' : Parse.St} {v : α}
    (h : (if c then Parse.err msg >>= jp else jp ()).run s = .ok v s') :
    (jp ()).run s = .ok v s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok.mp h
    exact False.elim (estatem_err_ne_ok hbad)
  · simp only [hc, ↓reduceIte] at h; exact h

/-- `Parse.fnHeader` always returns a function with empty `blocks = #[]`. -/
theorem fnHeader_blocks_empty {st st' : Parse.St} {f : Function} {num : Nat}
    (h : Parse.fnHeader.run st = .ok (f, num) st') : f.blocks = #[] := by
  unfold Parse.fnHeader at h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  have h := estatem_jp_err_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  rcases estatem_ite_ok.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
    rw [EStateM.run_pure] at h; cases h; rfl
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
    rw [EStateM.run_pure] at h; cases h; rfl

private theorem runOn_fnHeader_blocks_empty {L : Parse.Lines} {i : Nat}
    {types : Std.HashMap String Ty} {f0 : Function} {num : Nat}
    (h : Parse.runOn L i types Parse.fnHeader = .ok (f0, num)) : f0.blocks = #[] := by
  unfold Parse.runOn at h; dsimp only at h
  cases hr : Parse.fnHeader.run _ with
  | error _ _ => rw [hr] at h; cases h
  | ok a _ =>
    rw [hr] at h; simp only [Except.ok.injEq] at h; subst h
    exact fnHeader_blocks_empty hr

/-- **Function well-formedness of `Parse.parseFn`**: definitions have a non-empty body,
declarations have empty blocks, and every block in `f.blocks` is non-empty and terminated. -/
theorem parseFn_blocks_terminated {L : Parse.Lines} {types : Std.HashMap String Ty}
    {fl : Parse.FnLines} {f : Function}
    (h : Parse.parseFn L types fl = .ok f) :
    (fl.isDef = true → f.blocks.isEmpty = false) ∧
    (fl.isDef = false → f.blocks.isEmpty = true) ∧
    BlocksTerminated f.blocks := by
  unfold Parse.parseFn at h; dsimp only [bind, pure, Except.bind] at h
  cases hhdr : Parse.runOn L fl.header types Parse.fnHeader with
  | error _ => rw [hhdr] at h; cases h
  | ok fnNum =>
    rcases fnNum with ⟨f0, num⟩; rw [hhdr] at h
    have hf0_empty := runOn_fnHeader_blocks_empty hhdr
    cases hdef : fl.isDef with
    | false =>
      simp only [hdef, Bool.not_false, ↓reduceIte, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨(fun hc => by cases hc), (fun _ => by simp [hf0_empty]),
        (fun b hb => by simp [hf0_empty] at hb)⟩
    | true =>
      simp only [hdef, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hbod : Parse.body L types fl.start fl.stop num with
      | error _ => rw [hbod] at h; cases h
      | ok blocks =>
        rw [hbod] at h; dsimp only at h
        split at h
        · cases h
        · rename_i hemp
          simp only [Except.pure, Except.ok.injEq] at h; subst h
          exact ⟨(fun _ => Bool.eq_false_iff.mpr hemp), (fun hc => by cases hc), body_blocks_terminated hbod⟩

local macro "call_tail" h:ident : tactic =>
  `(tactic| (
    obtain ⟨_, _, $h:ident⟩ := estatem_jp_ite_ok $h:ident
    obtain ⟨_, _, _, $h:ident⟩ := estatem_bind_ok.mp $h:ident
    obtain ⟨_, _, _, $h:ident⟩ := estatem_bind_ok.mp $h:ident
    have $h:ident := estatem_jp_err_ok $h:ident
    have $h:ident := estatem_jp_err_ok $h:ident
    obtain ⟨_, _, _, $h:ident⟩ := estatem_bind_ok.mp $h:ident
    rw [EStateM.run_pure] at $h:ident; cases $h:ident; exact ⟨_, _, _, _, rfl⟩))

/-- `Parse.callInstr` always produces an instruction whose operation is `.call`. -/
theorem callInstr_op_is_call {res : Option String} {st st' : Parse.St} {ins : Instr}
    (h : (Parse.callInstr res).run st = .ok ins st') :
    ∃ callee fnTy args attrs, ins.op = .call callee fnTy args attrs := by
  unfold Parse.callInstr at h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  have h := estatem_jp_err_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  rcases estatem_ite_ok.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h; obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h; obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
    call_tail h
  · rcases estatem_ite_ok.mp h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h; obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h; obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
      call_tail h
    · rcases estatem_ite_ok.mp h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok.mp h; exact False.elim (estatem_err_ne_ok hbad)
      · rcases estatem_ite_ok.mp h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h; obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
          obtain ⟨inner, _, _, h⟩ := estatem_bind_ok.mp h
          cases inner with
          | global _ _ =>
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h; obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
            call_tail h
          | _ => obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok.mp h; exact False.elim (estatem_err_ne_ok hbad)
        · obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok.mp h; exact False.elim (estatem_err_ne_ok hbad)

/-- **Void/terminator/store/fence instructions never bind an SSA result**: if `Parse.instr`
succeeds with a `.store`, `.br`, `.condbr`, `.switch`, `.ret`, `.unreachable`, or `.fence`
operation, then `ins.res = none`. -/
theorem parseInstr_void_no_res {res : Option String} {st st' : Parse.St} {ins : Instr}
    (h : (Parse.instr res).run st = .ok ins st')
    (hvoid : match ins.op with
      | .store .. | .br .. | .condbr .. | .switch .. | .ret .. | .unreachable | .fence .. => True
      | _ => False) :
    ins.res = none := by
  unfold Parse.instr at h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
  obtain ⟨op, _, _, h⟩ := estatem_bind_ok.mp h
  split at h
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok.mp h
    obtain ⟨_, _, _, _, hcall⟩ := callInstr_op_is_call h; rw [hcall] at hvoid; exact hvoid.elim
  · split at h
    · obtain ⟨_, _, _, _, hcall⟩ := callInstr_op_is_call h; rw [hcall] at hvoid; exact hvoid.elim
    · obtain ⟨⟨t, o, fl⟩, _, _, h⟩ := estatem_bind_ok.mp h
      obtain ⟨⟨al, md⟩, _, heq⟩ := estatem_map_ok.mp h
      rw [← heq] at hvoid ⊢
      cases o <;> cases al <;> simp at hvoid ⊢

/-! ### `OMap` invariants & `parseModule` well-formedness -/

/-- Structural invariant of `Parse.OMap`: every item's key is distinct (`Nodup`), and `index`
maps each key in `items` to its exact array position. -/
def OMapWF {α : Type} (m : Parse.OMap α) : Prop :=
  (m.items.toList.map Prod.fst).Nodup ∧
  (∀ k j, m.index.get? k = some j → ∃ h : j < m.items.size, m.items[j].1 = k) ∧
  (∀ j (h : j < m.items.size), m.index.get? m.items[j].1 = some j)

theorem omap_empty_wf {α : Type} : OMapWF ({} : Parse.OMap α) :=
  ⟨List.nodup_nil, fun _ _ hj => by simp at hj, fun _ hj => by simp at hj⟩

private theorem array_set!_eq_set {α : Type} (a : Array α) (j : Nat) (x : α) (hj : j < a.size) :
    a.set! j x = a.set j x hj := by
  rw [Array.set!_eq_setIfInBounds]; unfold Array.setIfInBounds; simp [hj]

private theorem array_set!_eq_self {α : Type} (a : Array α) (j : Nat) (x : α) (hge : ¬ j < a.size) :
    a.set! j x = a := by
  rw [Array.set!_eq_setIfInBounds]; unfold Array.setIfInBounds; simp [hge]

theorem omap_insert_wf {α : Type} {m : Parse.OMap α} (hwf : OMapWF m) (k : String) (v : α) :
    OMapWF (m.insert k v) := by
  obtain ⟨hnodup, hidx, hrev⟩ := hwf
  cases m with
  | mk items index =>
    unfold Parse.OMap.insert; dsimp only at hnodup hidx hrev ⊢
    cases hget : index.get? k with
    | some j =>
      dsimp only
      obtain ⟨hj, hkey⟩ := hidx k j hget
      have hset := array_set!_eq_set items j (k, v) hj
      have hkeys : (items.set! j (k, v)).toList.map Prod.fst = items.toList.map Prod.fst := by
        rw [hset, Array.toList_set, List.map_set,
          show k = (items.toList.map Prod.fst)[j]'(by simpa using hj) by simpa using hkey.symm,
          List.set_getElem_self]
      refine ⟨hkeys ▸ hnodup, ?_, ?_⟩
      · intro k' j' hj'
        obtain ⟨hj'', hk''⟩ := hidx k' j' hj'
        refine ⟨by rw [hset, Array.size_set]; exact hj'', ?_⟩
        simp only [hset, Array.getElem_set]; split <;> grind
      · intro j' hj'
        simp only [hset, Array.size_set, Array.getElem_set] at hj' ⊢
        split
        · subst_vars; exact hget
        · exact hrev j' hj'
    | none =>
      have hk_not_mem : k ∉ items.toList.map Prod.fst := by
        rintro hmem
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hp)
        have := hrev j hj; rw [hget] at this; cases this
      refine ⟨?_, ?_, ?_⟩
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hnodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hk_not_mem ha⟩
      · intro k' j' hj'
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj'
        by_cases heq : k = k'
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hj'; subst hj'
          exact ⟨by simp, by simp⟩
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?] at hj'
          obtain ⟨hj'', hk''⟩ := hidx k' j' hj'
          exact ⟨by simp; omega, by rw [Array.getElem_push_lt hj'']; exact hk''⟩
      · intro j' hj'
        rw [Array.size_push] at hj'; rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases hlt : j' < items.size
        · rw [Array.getElem_push_lt hlt]
          have hne : k ≠ items[j'].1 := fun heq => by have := hrev j' hlt; rw [← heq, hget] at this; cases this
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
          exact hrev j' hlt
        · have heq : j' = items.size := by omega
          subst heq; rw [Array.getElem_push_eq]; simp

theorem omap_insert_all {α : Type} {m : Parse.OMap α} {P : String → α → Prop}
    (hall : ∀ p ∈ m.items.toList, P p.1 p.2) {k : String} {v : α} (hv : P k v) :
    ∀ p ∈ (m.insert k v).items.toList, P p.1 p.2 := by
  cases m with
  | mk items index =>
    unfold Parse.OMap.insert; dsimp only at hall ⊢
    cases hget : index.get? k with
    | none =>
      intro p hp; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with h1 | rfl; exact hall p h1; exact hv
    | some j =>
      intro p hp; dsimp only at hp
      by_cases hj : j < items.size
      · rw [array_set!_eq_set items j (k, v) hj, Array.toList_set] at hp
        rcases List.mem_or_eq_of_mem_set hp with h1 | rfl; exact hall p h1; exact hv
      · rw [array_set!_eq_self items j (k, v) hj] at hp; exact hall p hp

/-- **UTF-8 soundness of `Parse.parseModule`**: any `ByteArray` accepted by `parseModule` is valid
UTF-8. -/
theorem parseModule_valid_utf8 {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) : (String.fromUTF8? b).isSome = true := by
  unfold Parse.parseModule Parse.scan at h
  dsimp only [bind, pure, Except.bind] at h
  cases hutf : String.fromUTF8? b with
  | none => simp [hutf, throw, throwThe, MonadExceptOf.throw] at h
  | some _ => rfl

/-- Helper: invariant preservation for `forIn` over `Std.Legacy.Range` in `Except`. -/
private theorem range_forIn_inv {ε σ : Type} (r : Std.Legacy.Range) (P : σ → Prop)
    (f : Nat → σ → Except ε (ForInStep σ))
    (hstep : ∀ i s r, P s → f i s = Except.ok r →
      P (match r with | .yield x => x | .done x => x)) :
    ∀ s s', P s → forIn (m := Except ε) r s f = Except.ok s' → P s' := by
  intro s s' hs hfor
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfor
  suffices ∀ (xs : List Nat) (s0 : σ), P s0 → forIn (m := Except ε) xs s0 f = Except.ok s' → P s' from
    this (List.range' r.start r.size r.step) s hs hfor
  intro xs; induction xs with
  | nil => intro s0 hs0 hl; simp [List.forIn_nil, pure, Except.pure] at hl; exact hl ▸ hs0
  | cons a rest ih =>
    intro s0 hs0 hl; rw [List.forIn_cons] at hl
    cases hfa : f a s0 with
    | error e => simp [hfa, bind, Except.bind] at hl
    | ok step =>
      simp only [hfa, bind, Except.bind] at hl
      have hp := hstep a s0 step hs0 hfa
      cases step with
      | done s1 => simp [pure, Except.pure] at hl; exact hl ▸ hp
      | yield s1 => exact ih s1 hp hl

private theorem except_match_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (match x with | .error e => .error e | .ok a => f a) = Except.ok v) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok v := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩

/-- **Top-level scan invariants**: when `Parse.scan b lazy = .ok (t, fns, lines)`:
- `t.tys`, `t.globals`, and `fns` all satisfy `OMapWF` (unique keys);
- every global `(k, g)` in `t.globals.items` has `k = g.name`;
- every function `(k, f)` in `fns.items` has `k = f.name` and every block of `f` is non-empty and
  ends with a terminator (`WF.isTerminator`). -/
theorem scan_invariants {b : ByteArray} {lazy : Bool}
    {t : Parse.Top} {fns : Parse.OMap Function} {lines : Parse.OMap Parse.FnLines}
    (h : Parse.scan b lazy = .ok (t, fns, lines)) :
    OMapWF t.tys ∧
    OMapWF t.globals ∧
    (∀ p ∈ t.globals.items.toList, p.1 = p.2.name) ∧
    OMapWF fns ∧
    (∀ p ∈ fns.items.toList, p.1 = p.2.name ∧ BlocksTerminated p.2.blocks) := by
  unfold Parse.scan at h; dsimp only [bind, pure, Except.bind] at h
  cases hutf : (String.fromUTF8? b).isNone with
  | true => simp [hutf, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
    simp only [hutf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨tys, hp1, h⟩ := except_match_ok h
    have htys_wf : OMapWF tys := by
      refine range_forIn_inv _ OMapWF _ (fun k s r hs hstep => ?_) {} tys omap_empty_wf hp1
      split at hstep
      · obtain ⟨p, _, hstep⟩ := except_match_ok hstep
        simp [Except.pure] at hstep; subst hstep; exact omap_insert_wf hs p.1 p.2
      · simp [Except.pure] at hstep; subst hstep; exact hs
    let Inv : (Parse.OMap GlobalVar × Parse.OMap Function × Parse.OMap Parse.FnLines ×
               Parse.OMap String × Parse.OMap String × Std.HashMap Nat (String × Nat) ×
               Std.HashMap String (Array Nat) × String × String × Nat) → Prop := fun st =>
      OMapWF st.1 ∧ (∀ p ∈ st.1.items.toList, p.1 = p.2.name) ∧
      OMapWF st.2.1 ∧ (∀ p ∈ st.2.1.items.toList, p.1 = p.2.name ∧ BlocksTerminated p.2.blocks)
    obtain ⟨st, hp2, h⟩ := except_match_ok h
    have hinv : Inv st := by
      refine range_forIn_inv _ Inv _ (fun _ s r ⟨hgwf, hgnm, hfwf, hfnm⟩ hstep => ?_) _ st
        ⟨omap_empty_wf, (fun _ hp => by cases hp), omap_empty_wf, (fun _ hp => by cases hp)⟩ hp2
      have hsame : ∀ x : ForInStep _, (match x with | .yield y => y | .done y => y) = s →
          Inv (match x with | .yield y => y | .done y => y) := by rintro _ h'; rw [h']; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
      rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
      · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
        · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
        · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
          · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
          · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
            · obtain ⟨g, _, hstep⟩ := except_match_ok hstep
              simp [Except.pure] at hstep; subst hstep
              exact ⟨omap_insert_wf hgwf g.name g,
                omap_insert_all (P := fun k (x : GlobalVar) => k = x.name) hgnm rfl, hfwf, hfnm⟩
            · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
              · cases hfn : Parse.fnName (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                | none => simp [hfn] at hstep
                | some nm =>
                  simp only [hfn] at hstep
                  rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                  · obtain ⟨_, _, hstep⟩ := except_match_ok hstep
                    rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                    · cases hstep
                    · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                  · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
              · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                · obtain ⟨⟨f0, num⟩, hhdr, hstep⟩ := except_match_ok hstep
                  have hf0_empty : f0.blocks = #[] := runOn_fnHeader_blocks_empty hhdr
                  rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                  · obtain ⟨_, _, hstep⟩ := except_match_ok hstep
                    rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                    · cases hstep
                    · obtain ⟨blocks, hbod, hstep⟩ := except_match_ok hstep
                      rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                      · cases hstep
                      · simp [Except.pure] at hstep; subst hstep
                        exact ⟨hgwf, hgnm, omap_insert_wf hfwf f0.name { f0 with blocks },
                          omap_insert_all (P := fun k (x : Function) => k = x.name ∧ BlocksTerminated x.blocks)
                            hfnm ⟨rfl, body_blocks_terminated hbod⟩⟩
                  · simp [Except.pure] at hstep; subst hstep
                    exact ⟨hgwf, hgnm, omap_insert_wf hfwf f0.name f0,
                      omap_insert_all (P := fun k (x : Function) => k = x.name ∧ BlocksTerminated x.blocks)
                        hfnm ⟨rfl, fun blk hblk => by simp [hf0_empty] at hblk⟩⟩
                · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                  · cases hml : Parse.mdLine (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                    | none => simp [hml] at hstep
                    | some kr =>
                      simp only [hml] at hstep
                      rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                      · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                      · obtain ⟨_, _, hstep⟩ := except_match_ok hstep
                        simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                  · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                    · cases hal : Parse.attrLine (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                      | none => simp [hal] at hstep
                      | some kt => simp [hal, Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                    · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                      · cases hq : Parse.quoted (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                        | none => simp [hq] at hstep
                        | some v =>
                          simp only [hq] at hstep
                          rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩ <;>
                            (simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩)
                      · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                        · simp [Except.pure] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                        · rcases except_ite_ok.mp hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩ <;> cases hstep
    simp only [Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨htys_wf, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

/-- Field extraction from `Parse.assemble`. -/
private theorem assemble_fields {t : Parse.Top} {fns : Parse.OMap Function}
    {krefs : Array Nat} {mod : Module}
    (h : Parse.assemble t fns krefs = .ok mod) :
    mod.functions = fns.values ∧
    mod.globals = t.globals.values ∧
    mod.types = t.tys.items.toList.filterMap (fun p => p.2.map (p.1, ·)) ∧
    mod.opaqueTypes = t.tys.items.toList.filterMap (fun p => if p.2.isNone then some p.1 else none) := by
  unfold Parse.assemble at h; dsimp only [bind, pure, Except.bind] at h
  obtain ⟨_, _, h⟩ := except_match_ok h
  obtain ⟨_, _, h⟩ := except_match_ok h
  obtain ⟨_, _, h⟩ := except_match_ok h
  obtain ⟨_, _, h⟩ := except_match_ok h
  obtain ⟨_, _, h⟩ := except_match_ok h
  cases h6 : t.globals.get? "llvm.global_ctors" with
  | none => simp only [h6, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | some g =>
    simp only [h6] at h
    cases h7 : g.init with
    | none => simp only [h7, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some v =>
      simp only [h7] at h
      cases v with
      | agg _ es =>
        obtain ⟨_, _, h⟩ := except_match_ok h
        simp only [Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
      | _ => simp only [Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem parseModule_fields_inv {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    ∃ (t : Parse.Top) (fns : Parse.OMap Function),
      OMapWF t.tys ∧ OMapWF t.globals ∧ (∀ p ∈ t.globals.items.toList, p.1 = p.2.name) ∧
      OMapWF fns ∧ (∀ p ∈ fns.items.toList, p.1 = p.2.name ∧ BlocksTerminated p.2.blocks) ∧
      mod.functions = fns.values ∧ mod.globals = t.globals.values ∧
      mod.types = t.tys.items.toList.filterMap (fun p => p.2.map (p.1, ·)) ∧
      mod.opaqueTypes = t.tys.items.toList.filterMap (fun p => if p.2.isNone then some p.1 else none) := by
  unfold Parse.parseModule at h; dsimp only [bind, Except.bind] at h
  obtain ⟨⟨t, fns, _⟩, hsc, ha⟩ := except_match_ok h
  obtain ⟨h1, h2, h3, h4, h5⟩ := scan_invariants hsc
  obtain ⟨h6, h7, h8, h9⟩ := assemble_fields ha
  exact ⟨t, fns, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem omap_values_name_nodup {α : Type} {m : Parse.OMap α} {name : α → String}
    (hwf : OMapWF m) (hnm : ∀ p ∈ m.items.toList, p.1 = name p.2) :
    (m.values.map name).Nodup := by
  rw [Parse.OMap.values, List.map_map,
    List.map_congr_left (f := name ∘ Prod.snd) (g := Prod.fst) fun p hp => (hnm p hp).symm]
  exact hwf.1

/-- **Module-level block terminator soundness of `Parse.parseModule`**:
for EVERY byte array `b` accepted by `Parse.parseModule`, EVERY block of EVERY function in
`mod.functions` is non-empty and ends in a terminator (`WF.isTerminator`). -/
theorem parseModule_blocks_terminated {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    ∀ f ∈ mod.functions, BlocksTerminated f.blocks := by
  obtain ⟨_, fns, _, _, _, _, hfnm, hfns, _⟩ := parseModule_fields_inv h
  rw [hfns]; intro f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  exact (hfnm p hp).2

/-- **Unique function names in `Parse.parseModule`**: every function in `mod.functions` has a
distinct name. -/
theorem parseModule_fn_names_nodup {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    (mod.functions.map (·.name)).Nodup := by
  obtain ⟨_, fns, _, _, _, hfwf, hfnm, hfns, _⟩ := parseModule_fields_inv h
  rw [hfns]; exact omap_values_name_nodup hfwf (fun p hp => (hfnm p hp).1)

/-- **Unique global names in `Parse.parseModule`**: every global in `mod.globals` has a distinct
name. -/
theorem parseModule_globals_nodup {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    (mod.globals.map (·.name)).Nodup := by
  obtain ⟨t, _, _, hgwf, hgnm, _, _, _, hglobs, _⟩ := parseModule_fields_inv h
  rw [hglobs]; exact omap_values_name_nodup hgwf hgnm

/-- **Opaque vs defined named-type disjointness in `Parse.parseModule`**: no type name listed in
`mod.opaqueTypes` also appears in `mod.types`. -/
theorem parseModule_types_disjoint_opaque {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    ∀ nm ∈ mod.opaqueTypes, nm ∉ mod.types.map Prod.fst := by
  obtain ⟨t, _, htys_wf, _, _, _, _, _, _, htys, hopaq⟩ := parseModule_fields_inv h
  rw [htys, hopaq]; intro nm h1 h2
  obtain ⟨p, hp, hpv⟩ := List.mem_filterMap.mp h1
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h2
  obtain ⟨q, hq, hqv⟩ := List.mem_filterMap.mp hq'
  rcases p with ⟨pk, pv⟩; rcases q with ⟨qk, qv⟩
  cases pv <;> simp at hpv
  cases qv <;> simp at hqv
  subst hqv; simp only at hpv; subst hpv
  cases nodup_map_fst_inj htys_wf.1 hp hq

end AIRLean.IR.ParseProof
