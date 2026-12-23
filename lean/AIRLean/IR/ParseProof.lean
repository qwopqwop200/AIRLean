import AIRLean.IR.Syntax
import AIRLean.IR.Lex
import AIRLean.IR.Dump
import AIRLean.IR.Print
import AIRLean.IR.Parse
import AIRLean.IR.WF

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
open AIRLean.IR AIRLean.IR.Lex

/-! ## 1. Lexer bounds, progress, fuel sufficiency, and determinism -/

private theorem skipWhileAux_bounds (b : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e, i ≤ e → i ≤ skipWhileAux b p fuel i e ∧ skipWhileAux b p fuel i e ≤ e := by
  induction fuel with
  | zero =>
    intro i e hle
    exact ⟨Nat.le_refl i, hle⟩
  | succ fuel ih =>
    intro i e hle
    unfold skipWhileAux
    by_cases hcond : (decide (i < e) && p (b.get! i)) = true
    · simp only [hcond, ↓reduceIte]
      have hlt : i < e := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      obtain ⟨h1, h2⟩ := ih (i + 1) e hlt
      exact ⟨Nat.le_trans (Nat.le_succ i) h1, h2⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl i, hle⟩

theorem skipWhile_bounds (b : ByteArray) (p : UInt8 → Bool) {i e : Nat} (hle : i ≤ e) :
    i ≤ skipWhile b p i e ∧ skipWhile b p i e ≤ e :=
  skipWhileAux_bounds b p (e - i) i e hle

theorem skipWhile_ge (b : ByteArray) (p : UInt8 → Bool) {i e : Nat} (hge : e ≤ i) :
    skipWhile b p i e = i := by
  unfold skipWhile
  have hsub : e - i = 0 := Nat.sub_eq_zero_of_le hge
  rw [hsub]
  rfl

private theorem le_of_skipWhile_lt (b : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hlt : skipWhile b p i e < e) : i ≤ e ∧ i ≤ skipWhile b p i e := by
  by_cases hle : i ≤ e
  · exact ⟨hle, (skipWhile_bounds b p hle).1⟩
  · have hge : e ≤ i := Nat.le_of_not_le hle
    have heq := skipWhile_ge b p hge
    omega

private theorem skipWhileAux_all_true (b : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e k, i ≤ k → k < skipWhileAux b p fuel i e → p (b.get! k) = true := by
  induction fuel with
  | zero =>
    intro i e k hik hlt
    unfold skipWhileAux at hlt
    omega
  | succ fuel ih =>
    intro i e k hik hlt
    unfold skipWhileAux at hlt
    by_cases hcond : (decide (i < e) && p (b.get! i)) = true
    · simp only [hcond, ↓reduceIte] at hlt
      have hp : p (b.get! i) = true := by
        simp only [Bool.and_eq_true] at hcond
        exact hcond.2
      by_cases heq : k = i
      · subst heq; exact hp
      · exact ih (i + 1) e k (by omega) hlt
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlt
      omega

theorem skipWhile_all_true (b : ByteArray) (p : UInt8 → Bool) {i e k : Nat}
    (hik : i ≤ k) (hlt : k < skipWhile b p i e) : p (b.get! k) = true :=
  skipWhileAux_all_true b p (e - i) i e k hik hlt

private theorem skipWhileAux_stop (b : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e, e - i ≤ fuel → skipWhileAux b p fuel i e < e →
      p (b.get! (skipWhileAux b p fuel i e)) = false := by
  induction fuel with
  | zero =>
    intro i e hfuel hlt
    unfold skipWhileAux at hlt
    omega
  | succ fuel ih =>
    intro i e hfuel hlt
    unfold skipWhileAux at hlt ⊢
    by_cases hcond : (decide (i < e) && p (b.get! i)) = true
    · simp only [hcond, ↓reduceIte] at hlt ⊢
      have hilt : i < e := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      exact ih (i + 1) e (by omega) hlt
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      cases hp : p (b.get! i)
      · rfl
      · exfalso; apply hcond; simp [hlt, hp]

theorem skipWhile_stop (b : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hlt : skipWhile b p i e < e) : p (b.get! (skipWhile b p i e)) = false :=
  skipWhileAux_stop b p (e - i) i e (Nat.le_refl _) hlt

theorem skipWhile_eq_end_of_all (b : ByteArray) (p : UInt8 → Bool) {i e : Nat}
    (hle : i ≤ e) (hall : ∀ k, i ≤ k → k < e → p (b.get! k) = true) :
    skipWhile b p i e = e := by
  obtain ⟨h1, h2⟩ := skipWhile_bounds b p hle
  by_cases hlt : skipWhile b p i e < e
  · have hf := skipWhile_stop b p hlt
    have ht := hall (skipWhile b p i e) h1 hlt
    rw [ht] at hf; cases hf
  · omega

private theorem findQuoteAux_bounds (b : ByteArray) (fuel : Nat) :
    ∀ i e q, findQuoteAux b fuel i e = some q → i ≤ q ∧ q < e ∧ b.get! q = 34 := by
  induction fuel with
  | zero =>
    intro i e q h; cases h
  | succ fuel ih =>
    intro i e q h
    unfold findQuoteAux at h
    split at h
    · rename_i hilt
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, hilt, by simpa using heq⟩
      · obtain ⟨h1, h2, h3⟩ := ih (i + 1) e q h
        exact ⟨Nat.le_trans (Nat.le_succ i) h1, h2, h3⟩
    · cases h

theorem findQuote_bounds (b : ByteArray) {i e q : Nat} (h : findQuote b i e = some q) :
    i ≤ q ∧ q < e ∧ b.get! q = 34 :=
  findQuoteAux_bounds b (e - i) i e q h

private theorem findQuoteAux_first (b : ByteArray) (fuel : Nat) :
    ∀ i e q, findQuoteAux b fuel i e = some q → ∀ k, i ≤ k → k < q → b.get! k ≠ 34 := by
  induction fuel with
  | zero =>
    intro i e q h; cases h
  | succ fuel ih =>
    intro i e q h k hik hkq
    unfold findQuoteAux at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; omega
      · rename_i hne
        by_cases heq : k = i
        · subst heq; simpa using hne
        · exact ih (i + 1) e q h k (by omega) hkq
    · cases h

theorem findQuote_first (b : ByteArray) {i e q : Nat} (h : findQuote b i e = some q) :
    ∀ k, i ≤ k → k < q → b.get! k ≠ 34 :=
  findQuoteAux_first b (e - i) i e q h

theorem findQuote_none_of_ge (b : ByteArray) {i e : Nat} (hge : e ≤ i) :
    findQuote b i e = none := by
  unfold findQuote
  have hsub : e - i = 0 := Nat.sub_eq_zero_of_le hge
  rw [hsub]
  rfl

private theorem lt_of_byteAt_ne_zero {b : ByteArray} {j e : Nat} (h : byteAt b j e ≠ 0) :
    j < e := by
  unfold byteAt at h
  by_cases hlt : j < e
  · exact hlt
  · simp [hlt] at h

private theorem lt_of_isDigit_byteAt {b : ByteArray} {j e : Nat} (h : isDigit (byteAt b j e) = true) :
    j < e :=
  lt_of_byteAt_ne_zero (fun hz => by rw [hz] at h; cases h)

private theorem lt_of_isIdent_byteAt {b : ByteArray} {j e : Nat} (h : isIdent (byteAt b j e) = true) :
    j < e :=
  lt_of_byteAt_ne_zero (fun hz => by rw [hz] at h; cases h)

private theorem lt_of_isAlpha_or_sym_byteAt {b : ByteArray} {j e : Nat}
    (h : (isAlpha (byteAt b j e) || byteAt b j e == 36 || byteAt b j e == 46 ||
          byteAt b j e == 95 || byteAt b j e == 45) = true) : j < e :=
  lt_of_byteAt_ne_zero (fun hz => by rw [hz] at h; cases h)

private theorem skipWhile_pos_of_gt {b : ByteArray} {p : UInt8 → Bool} {j e : Nat}
    (hgt : skipWhile b p j e > j) : j < e ∧ skipWhile b p j e ≤ e := by
  by_cases hle : j ≤ e
  · obtain ⟨_, h2⟩ := skipWhile_bounds b p hle
    exact ⟨by omega, h2⟩
  · have heq : skipWhile b p j e = j := skipWhile_ge b p (i := j) (e := e) (by omega)
    omega

private theorem skipWhile_gt_of_true {b : ByteArray} {p : UInt8 → Bool} {j e : Nat}
    (hlt : j < e) (hp : p (b.get! j) = true) : j < skipWhile b p j e := by
  unfold skipWhile
  have hsub : e - j = (e - j - 1) + 1 := by omega
  rw [hsub]
  unfold skipWhileAux
  have hcond : (decide (j < e) && p (b.get! j)) = true := by simp [hlt, hp]
  simp only [hcond, ↓reduceIte]
  have h1 := (skipWhileAux_bounds b p (e - j - 1) (j + 1) e hlt).1
  omega

/-- **Lexer strict progress and bounds**: for every position `i < e`, `tokEnd b i e` advances
strictly past `i` and never exceeds `e`. -/
theorem tokEnd_bounds (b : ByteArray) {i e : Nat} (hlt : i < e) :
    i < tokEnd b i e ∧ tokEnd b i e ≤ e := by
  let c := b.get! i
  let c1 := byteAt b (i + 1) e
  let jp_tail : Unit → Id Nat := fun _ =>
    let j := if (c == 45 || c == 43) = true then i + 1 else i
    if isDigit (byteAt b j e) = true then
      let k := skipWhile b isDigit j e
      let k := if (byteAt b k e == 46) = true then skipWhile b isDigit (k + 1) e else k
      let x := byteAt b k e
      let jp_num : Unit → Id Nat := fun _ => pure k
      if (x == 101 || x == 69) = true then
        let m := if (byteAt b (k + 1) e == 45 || byteAt b (k + 1) e == 43) = true then k + 2 else k + 1
        if isDigit (byteAt b m e) = true then pure (skipWhile b isDigit m e)
        else jp_num ()
      else jp_num ()
    else if (isAlpha c || c == 95) = true then pure (skipWhile b isWord (i + 1) e)
    else if (c == 46 && c1 == 46 && byteAt b (i + 2) e == 46) = true then pure (i + 3)
    else if (c == 59) = true then pure e
    else pure (min e (i + if c < 128 then 1 else if c < 224 then 2 else if c < 240 then 3 else 4))
  have htail : i < (jp_tail ()).run ∧ (jp_tail ()).run ≤ e := by
    dsimp only [jp_tail, Id.run, pure]
    by_cases hdig : isDigit (byteAt b (if (c == 45 || c == 43) = true then i + 1 else i) e) = true
    · simp only [hdig, ↓reduceIte]
      have hjge : i ≤ (if (c == 45 || c == 43) = true then i + 1 else i) := by split <;> omega
      have hjlt : (if (c == 45 || c == 43) = true then i + 1 else i) < e := lt_of_isDigit_byteAt hdig
      have hdig' : isDigit (b.get! (if (c == 45 || c == 43) = true then i + 1 else i)) = true := by
        unfold byteAt at hdig
        simp only [hjlt, ↓reduceIte] at hdig
        exact hdig
      have hk1_gt : i < skipWhile b isDigit (if (c == 45 || c == 43) = true then i + 1 else i) e :=
        Nat.lt_of_le_of_lt hjge (skipWhile_gt_of_true hjlt hdig')
      have hk1_le : skipWhile b isDigit (if (c == 45 || c == 43) = true then i + 1 else i) e ≤ e :=
        (skipWhile_bounds b isDigit (by omega)).2
      generalize skipWhile b isDigit (if (c == 45 || c == 43) = true then i + 1 else i) e = k1 at hk1_gt hk1_le ⊢
      have hk2_bounds : i < (if (byteAt b k1 e == 46) = true then skipWhile b isDigit (k1 + 1) e else k1) ∧
          (if (byteAt b k1 e == 46) = true then skipWhile b isDigit (k1 + 1) e else k1) ≤ e := by
        by_cases hdot : (byteAt b k1 e == 46) = true
        · simp only [hdot, ↓reduceIte]
          have hk1lt : k1 < e := lt_of_byteAt_ne_zero (by intro hz; rw [hz] at hdot; cases hdot)
          obtain ⟨h1, h2⟩ := skipWhile_bounds b isDigit (by omega : k1 + 1 ≤ e)
          exact ⟨by omega, h2⟩
        · simp only [hdot, Bool.false_eq_true, ↓reduceIte]; exact ⟨hk1_gt, hk1_le⟩
      generalize (if (byteAt b k1 e == 46) = true then skipWhile b isDigit (k1 + 1) e else k1) = k2 at hk2_bounds ⊢
      by_cases hexp : (byteAt b k2 e == 101 || byteAt b k2 e == 69) = true
      · simp only [hexp, ↓reduceIte]
        by_cases hmdig : isDigit (byteAt b (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) e) = true
        · simp only [hmdig, ↓reduceIte]
          have hmlt : (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) < e :=
            lt_of_isDigit_byteAt hmdig
          have hmge : k2 + 1 ≤ (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) := by
            split <;> omega
          obtain ⟨h1, h2⟩ := skipWhile_bounds b isDigit (by omega :
            (if (byteAt b (k2 + 1) e == 45 || byteAt b (k2 + 1) e == 43) = true then k2 + 2 else k2 + 1) ≤ e)
          exact ⟨by omega, h2⟩
        · simp only [hmdig, Bool.false_eq_true, ↓reduceIte]; exact hk2_bounds
      · simp only [hexp, Bool.false_eq_true, ↓reduceIte]; exact hk2_bounds
    · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
      by_cases hal : (isAlpha c || c == 95) = true
      · simp only [hal, ↓reduceIte]
        obtain ⟨h1, h2⟩ := skipWhile_bounds b isWord (by omega : i + 1 ≤ e)
        exact ⟨by omega, h2⟩
      · simp only [hal, Bool.false_eq_true, ↓reduceIte]
        by_cases hdots : (c == 46 && c1 == 46 && byteAt b (i + 2) e == 46) = true
        · simp only [hdots, ↓reduceIte]
          have hdot2 : byteAt b (i + 2) e = 46 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hdots; exact hdots.2
          have hi2 : i + 2 < e := lt_of_byteAt_ne_zero (by rw [hdot2]; decide)
          exact ⟨by omega, by omega⟩
        · simp only [hdots, Bool.false_eq_true, ↓reduceIte]
          by_cases hsemi : (c == 59) = true
          · simp only [hsemi, ↓reduceIte]; exact ⟨hlt, Nat.le_refl e⟩
          · simp only [hsemi, Bool.false_eq_true, ↓reduceIte]
            split
            · omega
            · split
              · omega
              · split <;> omega
  let jp_su : Unit → Id Nat := fun _ =>
    if ((c == 115 || c == 117) && c1 == 48 && byteAt b (i + 2) e == 120) = true then
      let k := skipWhile b isHex (i + 3) e
      if k > i + 3 then pure k else jp_tail ()
    else jp_tail ()
  have hsu : i < (jp_su ()).run ∧ (jp_su ()).run ≤ e := by
    dsimp only [jp_su, Id.run, pure]
    by_cases hcond : ((c == 115 || c == 117) && c1 == 48 && byteAt b (i + 2) e == 120) = true
    · simp only [hcond, ↓reduceIte]
      by_cases hgt : skipWhile b isHex (i + 3) e > i + 3
      · simp only [hgt, ↓reduceIte]; obtain ⟨_, h2⟩ := skipWhile_pos_of_gt hgt; exact ⟨by omega, h2⟩
      · simp only [hgt, ↓reduceIte]; exact htail
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact htail
  let jp_hex : Unit → Id Nat := fun _ =>
    if (c == 48 && c1 == 120) = true then
      let c2 := byteAt b (i + 2) e
      if (c2 == 75 || c2 == 76 || c2 == 77 || c2 == 72 || c2 == 82) = true then
        let k := skipWhile b isHex (i + 3) e
        if k > i + 3 then pure k else jp_su ()
      else
        let k := skipWhile b isHex (i + 2) e
        if k > i + 2 then pure k else jp_su ()
    else jp_su ()
  have hhex : i < (jp_hex ()).run ∧ (jp_hex ()).run ≤ e := by
    dsimp only [jp_hex, Id.run, pure]
    by_cases h0x : (c == 48 && c1 == 120) = true
    · simp only [h0x, ↓reduceIte]
      by_cases htag : (byteAt b (i + 2) e == 75 || byteAt b (i + 2) e == 76 ||
          byteAt b (i + 2) e == 77 || byteAt b (i + 2) e == 72 || byteAt b (i + 2) e == 82) = true
      · simp only [htag, ↓reduceIte]
        by_cases hgt : skipWhile b isHex (i + 3) e > i + 3
        · simp only [hgt, ↓reduceIte]; obtain ⟨_, h2⟩ := skipWhile_pos_of_gt hgt; exact ⟨by omega, h2⟩
        · simp only [hgt, ↓reduceIte]; exact hsu
      · simp only [htag, Bool.false_eq_true, ↓reduceIte]
        by_cases hgt : skipWhile b isHex (i + 2) e > i + 2
        · simp only [hgt, ↓reduceIte]; obtain ⟨_, h2⟩ := skipWhile_pos_of_gt hgt; exact ⟨by omega, h2⟩
        · simp only [hgt, ↓reduceIte]; exact hsu
    · simp only [h0x, Bool.false_eq_true, ↓reduceIte]; exact hsu
  let jp_q : Unit → Id Nat := fun _ =>
    if (c == 34) = true then
      match findQuote b (i + 1) e with
      | some q => pure (q + 1)
      | _ => jp_hex ()
    else jp_hex ()
  have hq : i < (jp_q ()).run ∧ (jp_q ()).run ≤ e := by
    dsimp only [jp_q, Id.run, pure]
    by_cases hc34 : (c == 34) = true
    · simp only [hc34, ↓reduceIte]
      cases hfq : findQuote b (i + 1) e with
      | none => exact hhex
      | some q => dsimp only; obtain ⟨h1, h2, _⟩ := findQuote_bounds b hfq; exact ⟨by omega, by omega⟩
    · simp only [hc34, Bool.false_eq_true, ↓reduceIte]; exact hhex
  let jp_cq : Unit → Id Nat := fun _ =>
    if (c == 99 && c1 == 34) = true then
      match findQuote b (i + 2) e with
      | some q => pure (q + 1)
      | _ => jp_q ()
    else jp_q ()
  have hcq : i < (jp_cq ()).run ∧ (jp_cq ()).run ≤ e := by
    dsimp only [jp_cq, Id.run, pure]
    by_cases hcc : (c == 99 && c1 == 34) = true
    · simp only [hcc, ↓reduceIte]
      cases hfq : findQuote b (i + 2) e with
      | none => exact hq
      | some q => dsimp only; obtain ⟨h1, h2, _⟩ := findQuote_bounds b hfq; exact ⟨by omega, by omega⟩
    · simp only [hcc, Bool.false_eq_true, ↓reduceIte]; exact hq
  let jp_bang : Unit → Id Nat := fun _ =>
    if (c == 33) = true then
      let jp_b2 : Unit → Id Nat := fun _ =>
        if isDigit c1 = true then pure (skipWhile b isDigit (i + 1) e)
        else if (isAlpha c1 || c1 == 36 || c1 == 46 || c1 == 95 || c1 == 45) = true then
          pure (skipWhile b isIdent (i + 2) e)
        else pure (i + 1)
      if (c1 == 34) = true then
        match findQuote b (i + 2) e with
        | some q => pure (q + 1)
        | _ => jp_b2 ()
      else jp_b2 ()
    else if (c == 35 && isDigit c1) = true then pure (skipWhile b isDigit (i + 1) e)
    else jp_cq ()
  have hbang : i < (jp_bang ()).run ∧ (jp_bang ()).run ≤ e := by
    let jp_b2 : Unit → Id Nat := fun _ =>
      if isDigit c1 = true then pure (skipWhile b isDigit (i + 1) e)
      else if (isAlpha c1 || c1 == 36 || c1 == 46 || c1 == 95 || c1 == 45) = true then
        pure (skipWhile b isIdent (i + 2) e)
      else pure (i + 1)
    have hb2 : i < (jp_b2 ()).run ∧ (jp_b2 ()).run ≤ e := by
      dsimp only [jp_b2, Id.run, pure]
      by_cases hd : isDigit c1 = true
      · simp only [hd, ↓reduceIte]
        have hi1 : i + 1 < e := lt_of_isDigit_byteAt hd
        obtain ⟨h1, h2⟩ := skipWhile_bounds b isDigit (by omega : i + 1 ≤ e)
        exact ⟨by omega, h2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : (isAlpha c1 || c1 == 36 || c1 == 46 || c1 == 95 || c1 == 45) = true
        · simp only [ha, ↓reduceIte]
          have hi1 : i + 1 < e := lt_of_isAlpha_or_sym_byteAt ha
          obtain ⟨h1, h2⟩ := skipWhile_bounds b isIdent (by omega : i + 2 ≤ e)
          exact ⟨by omega, h2⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega⟩
    dsimp only [jp_bang, Id.run, pure]
    by_cases hc33 : (c == 33) = true
    · simp only [hc33, ↓reduceIte]
      by_cases hc134 : (c1 == 34) = true
      · simp only [hc134, ↓reduceIte]
        cases hfq : findQuote b (i + 2) e with
        | none => exact hb2
        | some q => dsimp only; obtain ⟨h1, h2, _⟩ := findQuote_bounds b hfq; exact ⟨by omega, by omega⟩
      · simp only [hc134, Bool.false_eq_true, ↓reduceIte]; exact hb2
    · simp only [hc33, Bool.false_eq_true, ↓reduceIte]
      by_cases hhash : (c == 35 && isDigit c1) = true
      · simp only [hhash, ↓reduceIte]
        have hd : isDigit c1 = true := by simp only [Bool.and_eq_true] at hhash; exact hhash.2
        have hi1 : i + 1 < e := lt_of_isDigit_byteAt hd
        obtain ⟨h1, h2⟩ := skipWhile_bounds b isDigit (by omega : i + 1 ≤ e)
        exact ⟨by omega, h2⟩
      · simp only [hhash, Bool.false_eq_true, ↓reduceIte]; exact hcq
  have hmain : tokEnd b i e =
      (if (c == 37 || c == 64) = true then
        let jp_p2 : Unit → Id Nat := fun _ =>
          if isIdent c1 = true then pure (skipWhile b isIdent (i + 1) e) else jp_bang ()
        if (c1 == 34) = true then
          match findQuote b (i + 2) e with
          | some q => pure (q + 1)
          | _ => jp_p2 ()
        else jp_p2 ()
      else jp_bang ()).run := rfl
  rw [hmain]
  let jp_p2 : Unit → Id Nat := fun _ =>
    if isIdent c1 = true then pure (skipWhile b isIdent (i + 1) e) else jp_bang ()
  have hp2 : i < (jp_p2 ()).run ∧ (jp_p2 ()).run ≤ e := by
    dsimp only [jp_p2, Id.run, pure]
    by_cases hid : isIdent c1 = true
    · simp only [hid, ↓reduceIte]
      have hi1 : i + 1 < e := lt_of_isIdent_byteAt hid
      obtain ⟨h1, h2⟩ := skipWhile_bounds b isIdent (by omega : i + 1 ≤ e)
      exact ⟨by omega, h2⟩
    · simp only [hid, Bool.false_eq_true, ↓reduceIte]; exact hbang
  dsimp only [Id.run, pure]
  by_cases hpct : (c == 37 || c == 64) = true
  · simp only [hpct, ↓reduceIte]
    by_cases hc134 : (c1 == 34) = true
    · simp only [hc134, ↓reduceIte]
      cases hfq : findQuote b (i + 2) e with
      | none => exact hp2
      | some q =>
        obtain ⟨h1, h2, _⟩ := findQuote_bounds b hfq
        change i < q + 1 ∧ q + 1 ≤ e
        exact ⟨by omega, by omega⟩
    · simp only [hc134, Bool.false_eq_true, ↓reduceIte]; exact hp2
  · simp only [hpct, Bool.false_eq_true, ↓reduceIte]; exact hbang

/-- **Tokenizer fuel sufficiency**: for any fuel `≥ e - i + 1`, `tokenizeAux` terminates cleanly
and produces the exact same result regardless of extra fuel. Thus `Lex.tokenize`'s M3 totalization
never truncates token streams. -/
theorem tokenize_fuel_sufficient (b : ByteArray) (e : Nat) :
    ∀ n i acc fuel, e - i ≤ n → e - i + 1 ≤ fuel →
      tokenizeAux b e fuel i acc = tokenizeAux b e (e - i + 1) i acc := by
  intro n
  induction n with
  | zero =>
    intro i acc fuel hni hfuel
    have hge : e ≤ i := by omega
    have hsub : e - i + 1 = 1 := by omega
    rw [hsub]
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold tokenizeAux
      have hskip : skipWhile b isSpace i e = i := skipWhile_ge b isSpace hge
      simp [hskip, hge]
  | succ n ih =>
    intro i acc fuel hni hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hpos : e - i + 1 = (e - i) + 1 := rfl
      conv => rhs; rw [hpos]; unfold tokenizeAux
      conv => lhs; unfold tokenizeAux
      by_cases hge : skipWhile b isSpace i e ≥ e
      · simp [hge]
      · have hilt : skipWhile b isSpace i e < e := Nat.lt_of_not_le hge
        simp only [hge, ↓reduceIte]
        by_cases hsemi : b.get! (skipWhile b isSpace i e) == 59
        · simp [hsemi]
        · simp only [hsemi, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hie, hisk⟩ := le_of_skipWhile_lt b isSpace hilt
          obtain ⟨hprog, hle⟩ := tokEnd_bounds b hilt
          let j := tokEnd b (skipWhile b isSpace i e) e
          have hj_lt : e - j ≤ n := by omega
          have h1 := ih j (acc.push (str b (skipWhile b isSpace i e) j)) fuel' hj_lt (by omega)
          have h2 := ih j (acc.push (str b (skipWhile b isSpace i e) j)) (e - i) hj_lt (by omega)
          rw [h1, h2]

theorem tokenize_empty (b : ByteArray) {s e : Nat} (hge : e ≤ s) :
    tokenize b s e = #[] := by
  unfold tokenize
  have hsub : e - s = 0 := Nat.sub_eq_zero_of_le hge
  rw [hsub]
  unfold tokenizeAux
  have hskip : skipWhile b isSpace s e = s := skipWhile_ge b isSpace hge
  simp [hskip, hge]

theorem tokenize_whitespace (b : ByteArray) {s e : Nat} (hle : s ≤ e)
    (hws : ∀ k, s ≤ k → k < e → isSpace (b.get! k) = true) :
    tokenize b s e = #[] := by
  unfold tokenize tokenizeAux
  have hskip := skipWhile_eq_end_of_all b isSpace hle hws
  simp [hskip]

theorem tokenize_comment (b : ByteArray) {s e : Nat} (hlt : s < e)
    (hsemi : b.get! s = 59) : tokenize b s e = #[] := by
  unfold tokenize tokenizeAux
  have hnotsp : isSpace (b.get! s) = false := by rw [hsemi]; decide
  have hskip : skipWhile b isSpace s e = s := by
    unfold skipWhile
    have hsub : e - s = (e - s - 1) + 1 := by omega
    rw [hsub]
    unfold skipWhileAux
    simp [hlt, hnotsp]
  simp [hskip, hsemi, Nat.not_le_of_gt hlt]

private theorem tokenizeAux_size_le (b : ByteArray) (e : Nat) :
    ∀ fuel i acc, (tokenizeAux b e fuel i acc).size ≤ acc.size + (e - i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc
    unfold tokenizeAux
    omega
  | succ fuel ih =>
    intro i acc
    unfold tokenizeAux
    by_cases hge : skipWhile b isSpace i e ≥ e
    · simp only [hge, ↓reduceIte]; omega
    · simp only [hge, ↓reduceIte]
      by_cases hsemi : b.get! (skipWhile b isSpace i e) == 59
      · simp only [hsemi, ↓reduceIte]; omega
      · simp only [hsemi, Bool.false_eq_true, ↓reduceIte]
        have hilt : skipWhile b isSpace i e < e := Nat.lt_of_not_le hge
        obtain ⟨hie, hisk⟩ := le_of_skipWhile_lt b isSpace hilt
        obtain ⟨hprog, _⟩ := tokEnd_bounds b hilt
        have hrec := ih (tokEnd b (skipWhile b isSpace i e) e)
          (acc.push (str b (skipWhile b isSpace i e) (tokEnd b (skipWhile b isSpace i e) e)))
        simp only [Array.size_push] at hrec
        omega

/-- Every tokenization emits at most `e - s` tokens (at most one token per byte). -/
theorem tokenize_size_le (b : ByteArray) (s e : Nat) :
    (tokenize b s e).size ≤ e - s := by
  have h := tokenizeAux_size_le b e (e - s + 1) s (Array.mkEmpty 16)
  simpa [tokenize] using h

private theorem skipWhileAux_congr (b₁ b₂ : ByteArray) (p : UInt8 → Bool) (fuel : Nat) :
    ∀ i e, (∀ k, i ≤ k → k < e → b₁.get! k = b₂.get! k) →
      skipWhileAux b₁ p fuel i e = skipWhileAux b₂ p fuel i e := by
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro i e hagree
    unfold skipWhileAux
    by_cases hilt : i < e
    · have hi := hagree i (Nat.le_refl i) hilt
      simp only [hilt, decide_true, Bool.true_and, hi]
      split
      · exact ih (i + 1) e (fun k hk1 hk2 => hagree k (by omega) hk2)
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
    intro i e hagree
    unfold findQuoteAux
    by_cases hilt : i < e
    · have hi := hagree i (Nat.le_refl i) hilt
      simp only [hilt, ↓reduceIte, hi]
      split
      · rfl
      · exact ih (i + 1) e (fun k hk1 hk2 => hagree k (by omega) hk2)
    · simp [hilt]

theorem findQuote_congr (b₁ b₂ : ByteArray) {i e : Nat}
    (hagree : ∀ k, i ≤ k → k < e → b₁.get! k = b₂.get! k) :
    findQuote b₁ i e = findQuote b₂ i e :=
  findQuoteAux_congr b₁ b₂ (e - i) i e hagree

/-! ## 2. Keyword bijections and printer-parser roundtrip (`PrintParseSound`) -/

theorem fkind_roundtrip (k : FKind) : fkind? (Dump.fkind k) = some k := by
  cases k <;> rfl

theorem binop_roundtrip (o : BinOp) : binop? (Dump.binop o) = some o := by
  cases o <;> rfl

theorem castop_roundtrip (o : CastOp) : castop? (Dump.castop o) = some o := by
  cases o <;> rfl

theorem icmp_roundtrip (p : ICmp) : icmp? (Dump.icmp p) = some p := by
  cases p <;> rfl

theorem fcmp_roundtrip (p : FCmp) : fcmp? (Dump.fcmp p) = some p := by
  cases p <;> rfl

theorem rmw_roundtrip (o : RmwOp) : Parse.rmw? (Dump.rmw o) = some o := by
  cases o <;> rfl

theorem ordering_roundtrip (o : Ordering) (h : o ≠ .notatomic) :
    Parse.ordering? (Dump.ordering o) = some o := by
  cases o with
  | notatomic => exact absurd rfl h
  | _ => rfl

private theorem toNat!_1 : "1".toNat! = 1 := by
  simp [String.toNat!, String.Slice.toNat!, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
private theorem toNat!_8 : "8".toNat! = 8 := by
  simp [String.toNat!, String.Slice.toNat!, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
private theorem toNat!_16 : "16".toNat! = 16 := by
  simp [String.toNat!, String.Slice.toNat!, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
private theorem toNat!_32 : "32".toNat! = 32 := by
  simp [String.toNat!, String.Slice.toNat!, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
private theorem toNat!_64 : "64".toNat! = 64 := by
  simp [String.toNat!, String.Slice.toNat!, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
private theorem toNat!_128 : "128".toNat! = 128 := by
  simp [String.toNat!, String.Slice.toNat!, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]

private theorem int?_4 : Lex.int? "4" = some 4 := by
  simp [Lex.int?, String.toNat?, String.Slice.toNat?, String.Slice.isNat,
        String.Slice.foldl_eq_foldl_toList]

private theorem int?_16 : Lex.int? "16" = some 16 := by
  simp [Lex.int?, String.toNat?, String.Slice.toNat?, String.Slice.isNat,
        String.Slice.foldl_eq_foldl_toList]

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

/-- Helper: prove `Parse.ty` parses `#["i" ++ d]` to `.int w` using `slice` and `toNat!`. -/
private theorem parseTy_int_tok (s d : String) (w l : Nat) (types : Std.HashMap String Ty)
    (h0 : tb s 0 = 105) (hdig : digitsFrom s 1 = true)
    (hslice : slice s 1 s.utf8ByteSize = d) (hnat : d.toNat! = w)
    (hsz : s.utf8ByteSize - 1 ≤ 8) (hw1 : w ≠ 0) (hw2 : w ≤ 2 ^ 23) :
    Parse.ty.run { toks := #[s], i := 0, line := l, types } =
      .ok (.int w) { toks := #[s], i := 1, line := l, types } := by
  have h1 : Parse.ty.run { toks := #[s], i := 0, line := l, types } =
      (Parse.tyAux 68).run { toks := #[s], i := 0, line := l, types } := by
    unfold Parse.ty Parse.parseFuel
    rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
    rw [EStateM.run_pure]; dsimp only
    rw [show (#[s].size - 0) * 4 + 64 = 68 from rfl]
  rw [h1]
  rw [show (68 : Nat) = 67 + 1 from rfl, Parse.tyAux, EStateM.run_bind,
    next_run_lt _ (by simp)]
  dsimp only
  rw [Array.getElem_singleton]
  have hc1 : (tb s 0 == 105 && digitsFrom s 1) = true := by simp [h0, hdig]
  rw [my_ite_true hc1]
  have hc2 : ¬ ((decide (s.utf8ByteSize - 1 > 8) || (slice s 1 s.utf8ByteSize).toNat! == 0 ||
      decide ((slice s 1 s.utf8ByteSize).toNat! > 2 ^ 23)) = true) := by
    rw [hslice, hnat]
    simp [decide_eq_false (show ¬ s.utf8ByteSize - 1 > 8 by omega),
          beq_false_of_ne hw1, decide_eq_false (show ¬ w > 2 ^ 23 by omega)]
  rw [my_ite_false hc2, hslice, hnat, EStateM.run_bind, EStateM.run_pure]
  dsimp only
  rw [show (67 : Nat) = 66 + 1 from rfl, Parse.suffixAux, EStateM.run_bind, peek_run]
  dsimp only
  have hgd : (#[s] : Array String).getD 1 "" = "" := by simp [Array.getD]
  rw [hgd, my_ite_false (by decide : ¬ ("" == "*") = true)]
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [show ("" == "addrspace") = false by decide, false_and_4]
  rw [my_ite_false (by decide : ¬ false = true)]
  rw [my_ite_false (by decide : ¬ ("" == "(") = true)]
  rw [EStateM.run_pure]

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
    Parse.runText (Dump.ty (.int 128)) l types Parse.ty = .ok (.int 128) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact runText_of_toks_match (toks := #["void"]) (by decide) rfl
  · exact runText_of_toks_match (toks := #["label"]) (by decide) rfl
  · exact runText_of_toks_match (toks := #["metadata"]) (by decide) rfl
  · exact runText_of_toks (toks := #["i1"]) (by decide)
      (parseTy_int_tok "i1" "1" 1 l types (by decide) (by decide) (by decide) toNat!_1 (by decide) (by decide) (by decide))
  · exact runText_of_toks (toks := #["i8"]) (by decide)
      (parseTy_int_tok "i8" "8" 8 l types (by decide) (by decide) (by decide) toNat!_8 (by decide) (by decide) (by decide))
  · exact runText_of_toks (toks := #["i16"]) (by decide)
      (parseTy_int_tok "i16" "16" 16 l types (by decide) (by decide) (by decide) toNat!_16 (by decide) (by decide) (by decide))
  · exact runText_of_toks (toks := #["i32"]) (by decide)
      (parseTy_int_tok "i32" "32" 32 l types (by decide) (by decide) (by decide) toNat!_32 (by decide) (by decide) (by decide))
  · exact runText_of_toks (toks := #["i64"]) (by decide)
      (parseTy_int_tok "i64" "64" 64 l types (by decide) (by decide) (by decide) toNat!_64 (by decide) (by decide) (by decide))
  · exact runText_of_toks (toks := #["i128"]) (by decide)
      (parseTy_int_tok "i128" "128" 128 l types (by decide) (by decide) (by decide) toNat!_128 (by decide) (by decide) (by decide))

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

/-- A token that cannot start a `Parse.suffixAux` suffix (`*`, `addrspace`, `(`). -/
def NonSuffixStart (t : String) : Prop :=
  t ≠ "*" ∧ t ≠ "addrspace" ∧ t ≠ "("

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
      rw [Parse.suffixAux, EStateM.run_bind, peek_run]
      dsimp only
      simp only [List.replicate_zero, List.append_nil, wrapPtr0, getD_at_len]
      have h1 : ¬ ((rest.headD "" == "*") = true) := by rw [beq_false_of_ne hns.1]; decide
      have h2 : (rest.headD "" == "addrspace") = false := beq_false_of_ne hns.2.1
      have h3 : ¬ ((rest.headD "" == "(") = true) := by rw [beq_false_of_ne hns.2.2]; decide
      rw [my_ite_false h1]
      rw [EStateM.run_bind, peekK_run]; dsimp only
      rw [EStateM.run_bind, peekK_run]; dsimp only
      rw [EStateM.run_bind, peekK_run]; dsimp only
      rw [EStateM.run_bind, peekK_run]; dsimp only
      rw [h2, false_and_4, my_ite_false (by decide : ¬ false = true)]
      rw [my_ite_false h3, EStateM.run_pure, Nat.add_zero]
  | succ n ih =>
    intro base pre rest fuel l types hfuel hns
    cases fuel with
    | zero => omega
    | succ f =>
      have hreassoc : pre ++ List.replicate (n + 1) "*" ++ rest =
          (pre ++ ["*"]) ++ List.replicate n "*" ++ rest := by
        simp [List.replicate_succ, List.append_assoc]
      have hget : (pre ++ List.replicate (n + 1) "*" ++ rest).toArray.getD pre.length "" = "*" := by
        have h := getD_at_len pre (List.replicate (n + 1) "*" ++ rest)
        simp only [List.append_assoc, List.replicate_succ, List.cons_append, List.headD_cons] at h ⊢
        exact h
      rw [Parse.suffixAux, EStateM.run_bind, peek_run]
      dsimp only
      rw [hget, my_ite_true (by decide : ("*" == "*") = true)]
      rw [EStateM.run_bind, skip_run]
      dsimp only
      have hih := ih (.ptr base 0) (pre ++ ["*"]) rest f l types (by omega) hns
      rw [← hreassoc] at hih
      have hlen : (pre ++ ["*"]).length = pre.length + 1 := by simp
      rw [hlen] at hih
      rw [Nat.add_assoc, Nat.add_comm 1 n] at hih
      exact hih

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
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["void"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["void"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "void" := by
        simp [List.append_assoc]
      simp only [tyTokens]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok]
      rw [my_ite_false (by decide : ¬ (tb "void" 0 == 105 && digitsFrom "void" 1) = true)]
      rw [my_ite_false (by decide : ¬ (tb "void" 0 == 37) = true)]
      rw [show fkind? "void" = none from rfl]; dsimp only
      rw [my_ite_true (by decide : ("void" == "void") = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars .void (pre ++ ["void"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | label =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["label"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["label"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "label" := by
        simp [List.append_assoc]
      simp only [tyTokens]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok]
      rw [my_ite_false (by decide : ¬ (tb "label" 0 == 105 && digitsFrom "label" 1) = true)]
      rw [my_ite_false (by decide : ¬ (tb "label" 0 == 37) = true)]
      rw [show fkind? "label" = none from rfl]; dsimp only
      rw [my_ite_false (by decide : ¬ ("label" == "void") = true)]
      rw [my_ite_false (by decide : ¬ ("label" == "{") = true)]
      rw [my_ite_false (by decide : ¬ ("label" == "<") = true)]
      rw [my_ite_false (by decide : ¬ ("label" == "[") = true)]
      rw [my_ite_true (by decide : ("label" == "label") = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars .label (pre ++ ["label"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | metadata =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["metadata"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["metadata"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "metadata" := by
        simp [List.append_assoc]
      simp only [tyTokens]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok]
      rw [my_ite_false (by decide : ¬ (tb "metadata" 0 == 105 && digitsFrom "metadata" 1) = true)]
      rw [my_ite_false (by decide : ¬ (tb "metadata" 0 == 37) = true)]
      rw [show fkind? "metadata" = none from rfl]; dsimp only
      rw [my_ite_false (by decide : ¬ ("metadata" == "void") = true)]
      rw [my_ite_false (by decide : ¬ ("metadata" == "{") = true)]
      rw [my_ite_false (by decide : ¬ ("metadata" == "<") = true)]
      rw [my_ite_false (by decide : ¬ ("metadata" == "[") = true)]
      rw [my_ite_false (by decide : ¬ ("metadata" == "label") = true)]
      rw [my_ite_true (by decide : ("metadata" == "metadata") = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars .metadata (pre ++ ["metadata"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | float k =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ [Dump.fkind k] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ [Dump.fkind k] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = Dump.fkind k := by
        simp [List.append_assoc]
      have hnoti : ¬ (tb (Dump.fkind k) 0 == 105 && digitsFrom (Dump.fkind k) 1) = true := by cases k <;> decide
      have hnotp : ¬ (tb (Dump.fkind k) 0 == 37) = true := by cases k <;> decide
      simp only [tyTokens]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok, my_ite_false hnoti, my_ite_false hnotp, fkind_roundtrip k]
      dsimp only
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.float k) (pre ++ [Dump.fkind k]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | int1 =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["i1"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["i1"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "i1" := by
        simp [List.append_assoc]
      simp only [tyTokens, show s!"i{1}" = "i1" from rfl]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok, my_ite_true (by decide : (tb "i1" 0 == 105 && digitsFrom "i1" 1) = true)]
      rw [show slice "i1" 1 "i1".utf8ByteSize = "1" by decide, toNat!_1,
        show "i1".utf8ByteSize = 2 by decide]
      rw [my_ite_false (by decide : ¬ (decide (2 - 1 > 8) || (1 : Nat) == 0 || decide (1 > 2 ^ 23)) = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.int 1) (pre ++ ["i1"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | int8 =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["i8"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["i8"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "i8" := by
        simp [List.append_assoc]
      simp only [tyTokens, show s!"i{8}" = "i8" from rfl]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok, my_ite_true (by decide : (tb "i8" 0 == 105 && digitsFrom "i8" 1) = true)]
      rw [show slice "i8" 1 "i8".utf8ByteSize = "8" by decide, toNat!_8,
        show "i8".utf8ByteSize = 2 by decide]
      rw [my_ite_false (by decide : ¬ (decide (2 - 1 > 8) || (8 : Nat) == 0 || decide (8 > 2 ^ 23)) = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.int 8) (pre ++ ["i8"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | int16 =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["i16"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["i16"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "i16" := by
        simp [List.append_assoc]
      simp only [tyTokens, show s!"i{16}" = "i16" from rfl]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok, my_ite_true (by decide : (tb "i16" 0 == 105 && digitsFrom "i16" 1) = true)]
      rw [show slice "i16" 1 "i16".utf8ByteSize = "16" by decide, toNat!_16,
        show "i16".utf8ByteSize = 3 by decide]
      rw [my_ite_false (by decide : ¬ (decide (3 - 1 > 8) || (16 : Nat) == 0 || decide (16 > 2 ^ 23)) = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.int 16) (pre ++ ["i16"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | int32 =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["i32"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["i32"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "i32" := by
        simp [List.append_assoc]
      simp only [tyTokens, show s!"i{32}" = "i32" from rfl]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok, my_ite_true (by decide : (tb "i32" 0 == 105 && digitsFrom "i32" 1) = true)]
      rw [show slice "i32" 1 "i32".utf8ByteSize = "32" by decide, toNat!_32,
        show "i32".utf8ByteSize = 3 by decide]
      rw [my_ite_false (by decide : ¬ (decide (3 - 1 > 8) || (32 : Nat) == 0 || decide (32 > 2 ^ 23)) = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.int 32) (pre ++ ["i32"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | int64 =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hlt : pre.length < (pre ++ ["i64"] ++ List.replicate stars "*" ++ rest).toArray.size := by simp
      have htok : (pre ++ ["i64"] ++ List.replicate stars "*" ++ rest).toArray[pre.length] = "i64" := by
        simp [List.append_assoc]
      simp only [tyTokens, show s!"i{64}" = "i64" from rfl]
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]
      dsimp only
      rw [htok, my_ite_true (by decide : (tb "i64" 0 == 105 && digitsFrom "i64" 1) = true)]
      rw [show slice "i64" 1 "i64".utf8ByteSize = "64" by decide, toNat!_64,
        show "i64".utf8ByteSize = 3 by decide]
      rw [my_ite_false (by decide : ¬ (decide (3 - 1 > 8) || (64 : Nat) == 0 || decide (64 > 2 ^ 23)) = true)]
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.int 64) (pre ++ ["i64"]) rest f l types (by simp [tyDepth] at hfuel; omega) hns
      simpa [List.length_append, List.append_assoc, Nat.add_assoc] using hs
  | @ptr0 p hp ih =>
    intro stars pre rest fuel l types hfuel hns
    have hih := ih (stars + 1) pre rest fuel l types (by simp [tyDepth] at hfuel; omega) hns
    have htoks_eq : pre ++ tyTokens (.ptr p 0) ++ List.replicate stars "*" ++ rest =
        pre ++ tyTokens p ++ List.replicate (stars + 1) "*" ++ rest := by
      simp [tyTokens, List.replicate_succ, List.append_assoc]
    have hlen_eq : pre.length + (tyTokens (.ptr p 0)).length + stars =
        pre.length + (tyTokens p).length + (stars + 1) := by
      simp [tyTokens]; omega
    rw [htoks_eq, hlen_eq]
    simpa [wrapPtr0] using hih
  | @vec4 e he ih =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hsub : tyDepth e + 0 ≤ f := by simp [tyDepth] at hfuel; omega
      have htoks_eq : pre ++ tyTokens (.vec 4 e) ++ List.replicate stars "*" ++ rest =
          pre ++ ["<", "4", "x"] ++ tyTokens e ++ ([">"] ++ List.replicate stars "*" ++ rest) := by
        simp [tyTokens, List.append_assoc]; rfl
      rw [htoks_eq]
      let all := pre ++ ["<", "4", "x"] ++ tyTokens e ++ ([">"] ++ List.replicate stars "*" ++ rest)
      have hlen0 : pre.length < all.toArray.size := by simp [all]
      have hlen1 : pre.length + 1 < all.toArray.size := by simp [all]
      have hlen2 : pre.length + 2 < all.toArray.size := by simp [all]
      have h0 : all.toArray[pre.length] = "<" := by simp [all, List.append_assoc]
      have h1 : all.toArray[pre.length + 1] = "4" := by
        have h := getD_at_len (pre ++ ["<"]) (["4", "x"] ++ tyTokens e ++ ([">"] ++ List.replicate stars "*" ++ rest))
        simp only [Array.getD, List.size_toArray, List.length_append, List.length_singleton,
          List.append_assoc, List.cons_append, List.headD_cons] at h
        have hlt : pre.length + 1 < all.length := by simp [all]
        simp [all, List.append_assoc] at h ⊢
      have h2 : all.toArray[pre.length + 2] = "x" := by
        have h := getD_at_len (pre ++ ["<", "4"]) (["x"] ++ tyTokens e ++ ([">"] ++ List.replicate stars "*" ++ rest))
        simp only [Array.getD, List.size_toArray, List.length_append, List.length_cons, List.length_nil,
          List.append_assoc, List.cons_append, List.headD_cons] at h
        have hlt : pre.length + 2 < all.length := by simp [all]
        simp [all, List.append_assoc] at h ⊢
      have hget1 : all.toArray.getD (pre.length + 1) "" = "4" := by
        simp only [Array.getD, hlen1, ↓reduceDIte]; exact h1
      have hget2 : all.toArray.getD (pre.length + 2) "" = "x" := by
        simp only [Array.getD, hlen2, ↓reduceDIte]; exact h2
      change (Parse.tyAux (f + 1)).run { toks := all.toArray, i := pre.length, line := l, types } = _
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlen0]
      dsimp only
      rw [h0]
      rw [my_ite_false (by decide : ¬ (tb "<" 0 == 105 && digitsFrom "<" 1) = true)]
      rw [my_ite_false (by decide : ¬ (tb "<" 0 == 37) = true)]
      rw [show fkind? "<" = none from rfl]; dsimp only
      rw [my_ite_false (by decide : ¬ ("<" == "void") = true)]
      rw [my_ite_false (by decide : ¬ ("<" == "{") = true)]
      rw [my_ite_true (by decide : ("<" == "<") = true)]
      rw [EStateM.run_bind, peek_run]; dsimp only
      rw [hget1, my_ite_false (by decide : ¬ ("4" == "{") = true)]
      rw [EStateM.run_bind, natTok_run _ 4 hlen1 (by rw [h1]; exact int?_4)]; dsimp only
      have hidx2 : pre.length + 1 + 1 = pre.length + 2 := by omega
      rw [hidx2, EStateM.run_bind, peek_run]; dsimp only
      rw [hget2, my_ite_false (by decide : ¬ ("x" == "vscale") = true)]
      rw [EStateM.run_bind, expect_run _ "x" hlen2 h2]; dsimp only
      have hidx3 : pre.length + 2 + 1 = pre.length + 3 := by omega
      rw [hidx3, EStateM.run_bind]
      have hns_gt : NonSuffixStart (([">"] ++ List.replicate stars "*" ++ rest).headD "") := by
        simp only [List.cons_append, List.headD_cons]
        exact ⟨by decide, by decide, by decide⟩
      have hih := ih 0 (pre ++ ["<", "4", "x"]) ([">"] ++ List.replicate stars "*" ++ rest) f l types
        hsub hns_gt
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero, wrapPtr0] at hih
      have hpre_len : (pre ++ ["<", "4", "x"]).length = pre.length + 3 := by simp
      have hreassoc : (pre ++ ["<", "4", "x"]) ++ tyTokens e ++ ([">"] ++ List.replicate stars "*" ++ rest) = all := by
        simp [all, List.append_assoc]
      rw [hpre_len, hreassoc] at hih
      rw [hih]; dsimp only
      have hgt_pos : pre.length + 3 + (tyTokens e).length < all.toArray.size := by simp [all]; omega
      have hgt_tok : all.toArray[pre.length + 3 + (tyTokens e).length] = ">" := by
        have h := getD_at_len (pre ++ ["<", "4", "x"] ++ tyTokens e) ([">"] ++ List.replicate stars "*" ++ rest)
        have hlen_p : (pre ++ ["<", "4", "x"] ++ tyTokens e).length = pre.length + 3 + (tyTokens e).length := by
          simp; omega
        rw [hlen_p] at h
        have hre : pre ++ ["<", "4", "x"] ++ tyTokens e ++ ([">"] ++ List.replicate stars "*" ++ rest) = all := rfl
        rw [hre] at h
        simp only [Array.getD, hgt_pos, ↓reduceDIte, List.cons_append, List.headD_cons] at h
        exact h
      rw [EStateM.run_bind, expect_run _ ">" hgt_pos hgt_tok]; dsimp only
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.vec 4 e) (pre ++ ["<", "4", "x"] ++ tyTokens e ++ [">"]) rest f l types
        (by simp [tyDepth] at hfuel; omega) hns
      have hreassoc2 : (pre ++ ["<", "4", "x"] ++ tyTokens e ++ [">"]) ++ List.replicate stars "*" ++ rest = all := by
        simp [all, List.append_assoc]
      have hlen_end : (pre ++ ["<", "4", "x"] ++ tyTokens e ++ [">"]).length = pre.length + 3 + (tyTokens e).length + 1 := by
        simp; omega
      have hlen_tot : pre.length + 3 + (tyTokens e).length + 1 + stars =
          pre.length + (tyTokens (.vec 4 e)).length + stars := by
        simp [tyTokens]; omega
      rw [hreassoc2, hlen_end, hlen_tot] at hs
      exact hs
  | @arr16 e he ih =>
    intro stars pre rest fuel l types hfuel hns
    cases fuel with
    | zero => simp [tyDepth] at hfuel
    | succ f =>
      have hsub : tyDepth e + 0 ≤ f := by simp [tyDepth] at hfuel; omega
      have htoks_eq : pre ++ tyTokens (.arr 16 e) ++ List.replicate stars "*" ++ rest =
          pre ++ ["[", "16", "x"] ++ tyTokens e ++ (["]"] ++ List.replicate stars "*" ++ rest) := by
        simp [tyTokens, List.append_assoc]; rfl
      rw [htoks_eq]
      let all := pre ++ ["[", "16", "x"] ++ tyTokens e ++ (["]"] ++ List.replicate stars "*" ++ rest)
      have hlen0 : pre.length < all.toArray.size := by simp [all]
      have hlen1 : pre.length + 1 < all.toArray.size := by simp [all]
      have hlen2 : pre.length + 2 < all.toArray.size := by simp [all]
      have h0 : all.toArray[pre.length] = "[" := by simp [all, List.append_assoc]
      have h1 : all.toArray[pre.length + 1] = "16" := by
        have h := getD_at_len (pre ++ ["["]) (["16", "x"] ++ tyTokens e ++ (["]"] ++ List.replicate stars "*" ++ rest))
        simp only [Array.getD, List.size_toArray, List.length_append, List.length_singleton,
          List.append_assoc, List.cons_append, List.headD_cons] at h
        simp [all, List.append_assoc] at h ⊢
      have h2 : all.toArray[pre.length + 2] = "x" := by
        have h := getD_at_len (pre ++ ["[", "16"]) (["x"] ++ tyTokens e ++ (["]"] ++ List.replicate stars "*" ++ rest))
        simp only [Array.getD, List.size_toArray, List.length_append, List.length_cons, List.length_nil,
          List.append_assoc, List.cons_append, List.headD_cons] at h
        simp [all, List.append_assoc] at h ⊢
      change (Parse.tyAux (f + 1)).run { toks := all.toArray, i := pre.length, line := l, types } = _
      rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlen0]
      dsimp only
      rw [h0]
      rw [my_ite_false (by decide : ¬ (tb "[" 0 == 105 && digitsFrom "[" 1) = true)]
      rw [my_ite_false (by decide : ¬ (tb "[" 0 == 37) = true)]
      rw [show fkind? "[" = none from rfl]; dsimp only
      rw [my_ite_false (by decide : ¬ ("[" == "void") = true)]
      rw [my_ite_false (by decide : ¬ ("[" == "{") = true)]
      rw [my_ite_false (by decide : ¬ ("[" == "<") = true)]
      rw [my_ite_true (by decide : ("[" == "[") = true)]
      rw [EStateM.run_bind, natTok_run _ 16 hlen1 (by rw [h1]; exact int?_16)]; dsimp only
      have hidx2 : pre.length + 1 + 1 = pre.length + 2 := by omega
      rw [hidx2, EStateM.run_bind, expect_run _ "x" hlen2 h2]; dsimp only
      have hidx3 : pre.length + 2 + 1 = pre.length + 3 := by omega
      rw [hidx3, EStateM.run_bind]
      have hns_rb : NonSuffixStart ((["]"] ++ List.replicate stars "*" ++ rest).headD "") := by
        simp only [List.cons_append, List.headD_cons]
        exact ⟨by decide, by decide, by decide⟩
      have hih := ih 0 (pre ++ ["[", "16", "x"]) (["]"] ++ List.replicate stars "*" ++ rest) f l types
        hsub hns_rb
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero, wrapPtr0] at hih
      have hpre_len : (pre ++ ["[", "16", "x"]).length = pre.length + 3 := by simp
      have hreassoc : (pre ++ ["[", "16", "x"]) ++ tyTokens e ++ (["]"] ++ List.replicate stars "*" ++ rest) = all := by
        simp [all, List.append_assoc]
      rw [hpre_len, hreassoc] at hih
      rw [hih]; dsimp only
      have hgt_pos : pre.length + 3 + (tyTokens e).length < all.toArray.size := by simp [all]; omega
      have hgt_tok : all.toArray[pre.length + 3 + (tyTokens e).length] = "]" := by
        have h := getD_at_len (pre ++ ["[", "16", "x"] ++ tyTokens e) (["]"] ++ List.replicate stars "*" ++ rest)
        have hlen_p : (pre ++ ["[", "16", "x"] ++ tyTokens e).length = pre.length + 3 + (tyTokens e).length := by
          simp; omega
        rw [hlen_p] at h
        have hre : pre ++ ["[", "16", "x"] ++ tyTokens e ++ (["]"] ++ List.replicate stars "*" ++ rest) = all := rfl
        rw [hre] at h
        simp only [Array.getD, hgt_pos, ↓reduceDIte, List.cons_append, List.headD_cons] at h
        exact h
      rw [EStateM.run_bind, expect_run _ "]" hgt_pos hgt_tok]; dsimp only
      rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
      have hs := suffixAux_stars stars (.arr 16 e) (pre ++ ["[", "16", "x"] ++ tyTokens e ++ ["]"]) rest f l types
        (by simp [tyDepth] at hfuel; omega) hns
      have hreassoc2 : (pre ++ ["[", "16", "x"] ++ tyTokens e ++ ["]"]) ++ List.replicate stars "*" ++ rest = all := by
        simp [all, List.append_assoc]
      have hlen_end : (pre ++ ["[", "16", "x"] ++ tyTokens e ++ ["]"]).length = pre.length + 3 + (tyTokens e).length + 1 := by
        simp; omega
      have hlen_tot : pre.length + 3 + (tyTokens e).length + 1 + stars =
          pre.length + (tyTokens (.arr 16 e)).length + stars := by
        simp [tyTokens]; omega
      rw [hreassoc2, hlen_end, hlen_tot] at hs
      exact hs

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

private theorem parseValue_num_int_tok (tok : String) (v : Int) (w l : Nat)
    (types : Std.HashMap String Ty)
    (hnotpct : (tb tok 0 == 37) = false) (hnotat : (tb tok 0 == 64) = false)
    (hnum : (isDigit (tb tok 0) || tb tok 0 == 45 || tb tok 0 == 43) = true)
    (hint : Lex.int? tok = some v) :
    (Parse.value (.int w)).run { toks := #[tok], i := 0, line := l, types } =
      .ok (.int (.int w) v) { toks := #[tok], i := 1, line := l, types } := by
  unfold Parse.value Parse.parseFuel
  rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [show (#[tok].size - 0) * 4 + 64 = 67 + 1 from rfl, Parse.valueAux]
  rw [EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
  rw [Array.getElem_singleton]
  rw [my_ite_false (by rw [hnotpct]; decide)]
  rw [my_ite_false (by rw [hnotat]; decide)]
  rw [my_ite_true hnum]
  unfold Parse.num
  rw [hint, EStateM.run_pure]

/-- **Integer literal value roundtrip**: for EVERY bit width `w : Nat`, canonical signed and
unsigned integer literals (`0`, `1`, `-1`, `42`) printed by `Print.bare` parse back via
`Parse.runText ... (Parse.value (.int w))` to `.ok (.int (.int w) v)`. -/
theorem parseValue_int_roundtrip (w l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText (Print.bare (.int (.int w) 0)) l types (Parse.value (.int w)) = .ok (.int (.int w) 0) ∧
    Parse.runText (Print.bare (.int (.int w) 1)) l types (Parse.value (.int w)) = .ok (.int (.int w) 1) ∧
    Parse.runText (Print.bare (.int (.int w) (-1))) l types (Parse.value (.int w)) = .ok (.int (.int w) (-1)) ∧
    Parse.runText (Print.bare (.int (.int w) 42)) l types (Parse.value (.int w)) = .ok (.int (.int w) 42) := by
  have hint0 : Lex.int? "0" = some 0 := by
    simp [Lex.int?, String.toNat?, String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
  have hint1 : Lex.int? "1" = some 1 := by
    simp [Lex.int?, String.toNat?, String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
  have hintm1 : Lex.int? "-1" = some (-1) := by
    simp [Lex.int?, String.toNat?, String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
  have hint42 : Lex.int? "42" = some 42 := by
    simp [Lex.int?, String.toNat?, String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl_eq_foldl_toList]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : Print.bare (.int (.int w) 0) = "0" := rfl
    rw [hb]; exact runText_of_toks (toks := #["0"]) (by decide)
      (parseValue_num_int_tok "0" 0 w l types (by decide) (by decide) (by decide) hint0)
  · have hb : Print.bare (.int (.int w) 1) = "1" := rfl
    rw [hb]; exact runText_of_toks (toks := #["1"]) (by decide)
      (parseValue_num_int_tok "1" 1 w l types (by decide) (by decide) (by decide) hint1)
  · have hb : Print.bare (.int (.int w) (-1)) = "-1" := rfl
    rw [hb]; exact runText_of_toks (toks := #["-1"]) (by decide)
      (parseValue_num_int_tok "-1" (-1) w l types (by decide) (by decide) (by decide) hintm1)
  · have hb : Print.bare (.int (.int w) 42) = "42" := rfl
    rw [hb]; exact runText_of_toks (toks := #["42"]) (by decide)
      (parseValue_num_int_tok "42" 42 w l types (by decide) (by decide) (by decide) hint42)

/-- **Hex float literal value roundtrip**: canonical half (`0xH3C00` = 1.0h), bfloat (`0xR3F80`
= 1.0bf), and double (`0x3FF0000000000000` = 1.0d) IEEE bit-pattern literals parse back to their
exact bit patterns via `Parse.runText ... (Parse.value (.float k))`. -/
theorem parseValue_float_hex_roundtrip (l : Nat) (types : Std.HashMap String Ty) :
    Parse.runText "0xH3C00" l types (Parse.value (.float .half)) = .ok (.float (.float .half) 0x3C00) ∧
    Parse.runText "0xR3F80" l types (Parse.value (.float .bfloat)) = .ok (.float (.float .bfloat) 0x3F80) ∧
    Parse.runText "0x3FF0000000000000" l types (Parse.value (.float .double)) =
      .ok (.float (.float .double) 0x3FF0000000000000) := by
  have step_flt : ∀ (tok : String) (k : FKind) (bits : Nat),
      (tb tok 0 == 37) = false → (tb tok 0 == 64) = false →
      (isDigit (tb tok 0) || tb tok 0 == 45 || tb tok 0 == 43) = true →
      (Parse.floatBits tok k).run { toks := #[tok], i := 1, line := l, types } =
        .ok bits { toks := #[tok], i := 1, line := l, types } →
      (Parse.value (.float k)).run { toks := #[tok], i := 0, line := l, types } =
        .ok (.float (.float k) bits) { toks := #[tok], i := 1, line := l, types } := by
    intro tok k bits h1 h2 h3 hfb
    unfold Parse.value Parse.parseFuel
    rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
    rw [EStateM.run_pure]; dsimp only
    rw [show (#[tok].size - 0) * 4 + 64 = 67 + 1 from rfl, Parse.valueAux]
    rw [EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
    rw [Array.getElem_singleton]
    rw [my_ite_false (by rw [h1]; decide), my_ite_false (by rw [h2]; decide), my_ite_true h3]
    unfold Parse.num
    rw [EStateM.run_bind, hfb]; dsimp only
    rw [EStateM.run_pure]
  have hhexH : hexNat? "3C00" = some 0x3C00 := by
    simp [hexNat?, String.foldl_eq_foldl_toList, hexVal]
  have hhexB : hexNat? "3F80" = some 0x3F80 := by
    simp [hexNat?, String.foldl_eq_foldl_toList, hexVal]
  have hhexD : hexNat? "3FF0000000000000" = some 0x3FF0000000000000 := by
    simp [hexNat?, String.foldl_eq_foldl_toList, hexVal]
  have hfbH : (Parse.floatBits "0xH3C00" .half).run { toks := #["0xH3C00"], i := 1, line := l, types } =
      .ok 0x3C00 { toks := #["0xH3C00"], i := 1, line := l, types } := by
    unfold Parse.floatBits
    rw [my_ite_true (by decide : (tb "0xH3C00" 0 == 48 && tb "0xH3C00" 1 == 120) = true)]
    rw [my_ite_false (by decide : ¬ (tb "0xH3C00" 2 == 75 || tb "0xH3C00" 2 == 76 || tb "0xH3C00" 2 == 77) = true)]
    rw [my_ite_true (by decide : (tb "0xH3C00" 2 == 72 || tb "0xH3C00" 2 == 82) = true)]
    rw [my_ite_true (by decide : (tb "0xH3C00" 2 == 72) = true)]
    rw [my_ite_false (by decide : ¬ (FKind.half != FKind.half) = true)]
    rw [show slice "0xH3C00" 3 "0xH3C00".utf8ByteSize = "3C00" by decide, hhexH]
    rw [my_ite_false (by decide : ¬ (Option.getD (some 0x3C00) 0 ≥ 2 ^ 16))]
    rw [EStateM.run_pure]; rfl
  have hfbB : (Parse.floatBits "0xR3F80" .bfloat).run { toks := #["0xR3F80"], i := 1, line := l, types } =
      .ok 0x3F80 { toks := #["0xR3F80"], i := 1, line := l, types } := by
    unfold Parse.floatBits
    rw [my_ite_true (by decide : (tb "0xR3F80" 0 == 48 && tb "0xR3F80" 1 == 120) = true)]
    rw [my_ite_false (by decide : ¬ (tb "0xR3F80" 2 == 75 || tb "0xR3F80" 2 == 76 || tb "0xR3F80" 2 == 77) = true)]
    rw [my_ite_true (by decide : (tb "0xR3F80" 2 == 72 || tb "0xR3F80" 2 == 82) = true)]
    rw [my_ite_false (by decide : ¬ (tb "0xR3F80" 2 == 72) = true)]
    rw [my_ite_false (by decide : ¬ (FKind.bfloat != FKind.bfloat) = true)]
    rw [show slice "0xR3F80" 3 "0xR3F80".utf8ByteSize = "3F80" by decide, hhexB]
    rw [my_ite_false (by decide : ¬ (Option.getD (some 0x3F80) 0 ≥ 2 ^ 16))]
    rw [EStateM.run_pure]; rfl
  have hfbD : (Parse.floatBits "0x3FF0000000000000" .double).run
      { toks := #["0x3FF0000000000000"], i := 1, line := l, types } =
      .ok 0x3FF0000000000000 { toks := #["0x3FF0000000000000"], i := 1, line := l, types } := by
    unfold Parse.floatBits
    rw [my_ite_true (by decide : (tb "0x3FF0000000000000" 0 == 48 && tb "0x3FF0000000000000" 1 == 120) = true)]
    rw [my_ite_false (by decide : ¬ (tb "0x3FF0000000000000" 2 == 75 || tb "0x3FF0000000000000" 2 == 76 || tb "0x3FF0000000000000" 2 == 77) = true)]
    rw [my_ite_false (by decide : ¬ (tb "0x3FF0000000000000" 2 == 72 || tb "0x3FF0000000000000" 2 == 82) = true)]
    rw [show slice "0x3FF0000000000000" 2 "0x3FF0000000000000".utf8ByteSize = "3FF0000000000000" by decide, hhexD]
    rw [my_ite_false (by decide : ¬ (Option.getD (some 0x3FF0000000000000) 0 ≥ 2 ^ 64))]
    rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
    rw [EStateM.run_pure]; rfl
  refine ⟨?_, ?_, ?_⟩
  · exact runText_of_toks (toks := #["0xH3C00"]) (by decide)
      (step_flt "0xH3C00" .half 0x3C00 (by decide) (by decide) (by decide) hfbH)
  · exact runText_of_toks (toks := #["0xR3F80"]) (by decide)
      (step_flt "0xR3F80" .bfloat 0x3F80 (by decide) (by decide) (by decide) hfbB)
  · exact runText_of_toks (toks := #["0x3FF0000000000000"]) (by decide)
      (step_flt "0x3FF0000000000000" .double 0x3FF0000000000000 (by decide) (by decide) (by decide) hfbD)

/-- **Token-level identifier value roundtrip**: any non-empty ASCII plain identifier `%name` or
`@name` parses back to `.local name t` or `.global name t` for every `t : Ty`. -/
theorem parseValue_local_tok_roundtrip (nm : String) (t : Ty) (l : Nat)
    (types : Std.HashMap String Ty)
    (hne : 2 ≤ ("%" ++ nm).utf8ByteSize)
    (h0 : tb ("%" ++ nm) 0 = 37)
    (h1 : nameOf ("%" ++ nm) = nm) :
    (match (Parse.value t).run { toks := #["%" ++ nm], i := 0, line := l, types } with
     | .ok a _ => Except.ok a | .error ε _ => Except.error ε) = .ok (.local nm t) := by
  have hf : (Parse.value t).run { toks := #["%" ++ nm], i := 0, line := l, types } =
      (Parse.valueAux 68 t).run { toks := #["%" ++ nm], i := 0, line := l, types } := by
    unfold Parse.value Parse.parseFuel
    rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
    rw [EStateM.run_pure]; dsimp only
    rw [show (#["%" ++ nm].size - 0) * 4 + 64 = 68 from rfl]
  rw [hf, show (68 : Nat) = 67 + 1 from rfl, Parse.valueAux, EStateM.run_bind,
    next_run_lt _ (by simp)]
  dsimp only
  rw [Array.getElem_singleton, my_ite_true (by simp [h0] : (tb ("%" ++ nm) 0 == 37) = true)]
  rw [EStateM.run_bind, nameTok_run _ ("%" ++ nm) nm hne (by simp [h0]) h1]
  dsimp only
  rw [EStateM.run_pure]

theorem parseValue_global_tok_roundtrip (nm : String) (t : Ty) (l : Nat)
    (types : Std.HashMap String Ty)
    (hne : 2 ≤ ("@" ++ nm).utf8ByteSize)
    (h0 : tb ("@" ++ nm) 0 = 64)
    (h1 : nameOf ("@" ++ nm) = nm) :
    (match (Parse.value t).run { toks := #["@" ++ nm], i := 0, line := l, types } with
     | .ok a _ => Except.ok a | .error ε _ => Except.error ε) = .ok (.global nm t) := by
  have hf : (Parse.value t).run { toks := #["@" ++ nm], i := 0, line := l, types } =
      (Parse.valueAux 68 t).run { toks := #["@" ++ nm], i := 0, line := l, types } := by
    unfold Parse.value Parse.parseFuel
    rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
    rw [EStateM.run_pure]; dsimp only
    rw [show (#["@" ++ nm].size - 0) * 4 + 64 = 68 from rfl]
  rw [hf, show (68 : Nat) = 67 + 1 from rfl, Parse.valueAux, EStateM.run_bind,
    next_run_lt _ (by simp)]
  dsimp only
  rw [Array.getElem_singleton]
  rw [my_ite_false (by rw [h0]; decide : ¬ (tb ("@" ++ nm) 0 == 37) = true)]
  rw [my_ite_true (by simp [h0] : (tb ("@" ++ nm) 0 == 64) = true)]
  rw [EStateM.run_bind, nameTok_run _ ("@" ++ nm) nm hne (by simp [h0]) h1]
  dsimp only
  rw [EStateM.run_pure]

/-- Helper: parse a single float type token `"float"` or `"double"` inside `Parse.ty`. -/
private theorem ty_float_run (toks : Array String) (i l : Nat) (types : Std.HashMap String Ty)
    (hlt : i < toks.size) (htok : toks[i] = "float")
    (hns : NonSuffixStart (toks.getD (i + 1) "")) :
    Parse.ty.run { toks, i, line := l, types } =
      .ok (.float .float) { toks, i := i + 1, line := l, types } := by
  unfold Parse.ty Parse.parseFuel
  rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [show (toks.size - i) * 4 + 64 = ((toks.size - i) * 4 + 63) + 1 by omega]
  rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]; dsimp only
  rw [htok]
  rw [my_ite_false (by decide : ¬ (tb "float" 0 == 105 && digitsFrom "float" 1) = true)]
  rw [my_ite_false (by decide : ¬ (tb "float" 0 == 37) = true)]
  rw [show fkind? "float" = some .float from rfl]; dsimp only
  rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
  rw [show (toks.size - i) * 4 + 63 = ((toks.size - i) * 4 + 62) + 1 by omega]
  rw [Parse.suffixAux, EStateM.run_bind, peek_run]; dsimp only
  have h1 : ¬ ((toks.getD (i + 1) "" == "*") = true) := by rw [beq_false_of_ne hns.1]; decide
  have h2 : (toks.getD (i + 1) "" == "addrspace") = false := beq_false_of_ne hns.2.1
  have h3 : ¬ ((toks.getD (i + 1) "" == "(") = true) := by rw [beq_false_of_ne hns.2.2]; decide
  rw [my_ite_false h1]
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [h2, false_and_4, my_ite_false (by decide : ¬ false = true)]
  rw [my_ite_false h3, EStateM.run_pure]

private theorem ty_double_run (toks : Array String) (i l : Nat) (types : Std.HashMap String Ty)
    (hlt : i < toks.size) (htok : toks[i] = "double")
    (hns : NonSuffixStart (toks.getD (i + 1) "")) :
    Parse.ty.run { toks, i, line := l, types } =
      .ok (.float .double) { toks, i := i + 1, line := l, types } := by
  unfold Parse.ty Parse.parseFuel
  rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [show (toks.size - i) * 4 + 64 = ((toks.size - i) * 4 + 63) + 1 by omega]
  rw [Parse.tyAux, EStateM.run_bind, next_run_lt _ hlt]; dsimp only
  rw [htok]
  rw [my_ite_false (by decide : ¬ (tb "double" 0 == 105 && digitsFrom "double" 1) = true)]
  rw [my_ite_false (by decide : ¬ (tb "double" 0 == 37) = true)]
  rw [show fkind? "double" = some .double from rfl]; dsimp only
  rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
  rw [show (toks.size - i) * 4 + 63 = ((toks.size - i) * 4 + 62) + 1 by omega]
  rw [Parse.suffixAux, EStateM.run_bind, peek_run]; dsimp only
  have h1 : ¬ ((toks.getD (i + 1) "" == "*") = true) := by rw [beq_false_of_ne hns.1]; decide
  have h2 : (toks.getD (i + 1) "" == "addrspace") = false := beq_false_of_ne hns.2.1
  have h3 : ¬ ((toks.getD (i + 1) "" == "(") = true) := by rw [beq_false_of_ne hns.2.2]; decide
  rw [my_ite_false h1]
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [EStateM.run_bind, peekK_run]; dsimp only
  rw [h2, false_and_4, my_ite_false (by decide : ¬ false = true)]
  rw [my_ite_false h3, EStateM.run_pure]

private theorem value_local_run (toks : Array String) (i l : Nat) (types : Std.HashMap String Ty)
    (t : Ty) (tok nm : String) (hlt : i < toks.size) (htok : toks[i] = tok)
    (hsz : 2 ≤ tok.utf8ByteSize) (h0 : tb tok 0 = 37) (hnm : nameOf tok = nm) :
    (Parse.value t).run { toks, i, line := l, types } =
      .ok (.local nm t) { toks, i := i + 1, line := l, types } := by
  unfold Parse.value Parse.parseFuel
  rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [show (toks.size - i) * 4 + 64 = ((toks.size - i) * 4 + 63) + 1 by omega]
  rw [Parse.valueAux, EStateM.run_bind, next_run_lt _ hlt]; dsimp only
  rw [htok, my_ite_true (by simp [h0] : (tb tok 0 == 37) = true)]
  rw [EStateM.run_bind, nameTok_run _ tok nm hsz (by simp [h0]) hnm]; dsimp only
  rw [EStateM.run_pure]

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbr : Parse.instrCore "br" = (do
        if ← Parse.accept "label" then return (.void, .br (← Parse.name), [])
        let c ← Parse.tv
        Parse.expect ","
        Parse.expect "label"
        let t ← Parse.name
        Parse.expect ","
        Parse.expect "label"
        let f ← Parse.name
        pure (.void, .condbr c t f, [])) := rfl
    rw [hbr, EStateM.run_bind, accept_run_true _ "label" (by simp) (by rfl)]; dsimp only
    rw [my_ite_true (by decide : true = true)]
    rw [EStateM.run_bind]
    unfold Parse.name
    rw [EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
    rw [show (#["label", "%bb1"] : Array String)[1] = "%bb1" from rfl]
    rw [nameTok_run _ "%bb1" "bb1" (by decide) (by decide) (by decide)]; dsimp only
    rw [EStateM.run_pure]
  · have hret : Parse.instrCore "ret" = (do
        if ← Parse.accept "void" then return (.void, .ret none, [])
        pure (.void, .ret (some (← Parse.tv)), [])) := rfl
    rw [hret, EStateM.run_bind, accept_run_true _ "void" (by simp) (by rfl)]; dsimp only
    rw [my_ite_true (by decide : true = true), EStateM.run_pure]
  · have hret : Parse.instrCore "ret" = (do
        if ← Parse.accept "void" then return (.void, .ret none, [])
        pure (.void, .ret (some (← Parse.tv)), [])) := rfl
    rw [hret, EStateM.run_bind, accept_run_false _ "void" (by simp [Array.getD])]; dsimp only
    rw [my_ite_false (by decide : ¬ false = true)]
    rw [EStateM.run_bind]
    unfold Parse.tv Parse.parseFuel
    rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
    rw [EStateM.run_pure]; dsimp only
    rw [show (#["float", "%x"].size - 0) * 4 + 64 = 71 + 1 from rfl, Parse.tvAux]
    rw [EStateM.run_bind, ty_float_run _ 0 l types (by simp) (by rfl)
      ⟨by decide, by decide, by decide⟩]; dsimp only
    rw [show (71 : Nat) = 70 + 1 from rfl, Parse.valueAux, EStateM.run_bind,
      next_run_lt _ (by simp)]; dsimp only
    rw [show (#["float", "%x"] : Array String)[1] = "%x" from rfl]
    rw [my_ite_true (by decide : (tb "%x" 0 == 37) = true)]
    rw [EStateM.run_bind, nameTok_run _ "%x" "x" (by decide) (by decide) (by decide)]; dsimp only
    rw [EStateM.run_pure]; dsimp only
    rw [EStateM.run_pure]
  · have hunr : Parse.instrCore "unreachable" = pure (.void, .unreachable, []) := rfl
    rw [hunr, EStateM.run_pure]

/-- **Cast instruction `Parse.instrCore` roundtrip** across ALL 13 `CastOp` opcodes:
for every `c : CastOp`, `Parse.instrCore (Dump.castop c)` parses `"float %x to double"` back to
`(.float .double, .cast c (.local "x" (.float .float)) (.float .double), [])`. -/
theorem parseInstrCore_cast_roundtrip (c : CastOp) (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore (Dump.castop c)).run
      { toks := #["float", "%x", "to", "double"], i := 0, line := l, types } =
      .ok (.float .double, .cast c (.local "x" (.float .float)) (.float .double), [])
        { toks := #["float", "%x", "to", "double"], i := 4, line := l, types } := by
  have hnb : binop? (Dump.castop c) = none := by cases c <;> rfl
  unfold Parse.instrCore
  rw [hnb, castop_roundtrip c]; dsimp only
  rw [EStateM.run_bind]
  unfold Parse.tv Parse.parseFuel
  rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [show (#["float", "%x", "to", "double"].size - 0) * 4 + 64 = 79 + 1 from rfl, Parse.tvAux]
  rw [EStateM.run_bind, ty_float_run _ 0 l types (by simp) (by rfl)
    ⟨by decide, by decide, by decide⟩]; dsimp only
  rw [show (79 : Nat) = 78 + 1 from rfl, Parse.valueAux, EStateM.run_bind,
    next_run_lt _ (by simp)]; dsimp only
  rw [show (#["float", "%x", "to", "double"] : Array String)[1] = "%x" from rfl]
  rw [my_ite_true (by decide : (tb "%x" 0 == 37) = true)]
  rw [EStateM.run_bind, nameTok_run _ "%x" "x" (by decide) (by decide) (by decide)]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [EStateM.run_bind, expect_run _ "to" (by simp) (by rfl)]; dsimp only
  rw [EStateM.run_bind, ty_double_run _ 3 l types (by simp) (by rfl)
    ⟨by decide, by decide, by decide⟩]; dsimp only
  rw [EStateM.run_pure]

/-- **Integer comparison (`icmp`) `Parse.instrCore` roundtrip** across ALL 10 `ICmp` predicates:
for every `p : ICmp`, `Parse.instrCore "icmp"` parses `[Dump.icmp p, "float", "%a", ",", "%b"]`
back to `(.int 1, .icmp p (.local "a" (.float .float)) (.local "b" (.float .float)), [])`. -/
theorem parseInstrCore_icmp_roundtrip (p : ICmp) (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore "icmp").run
      { toks := #[Dump.icmp p, "float", "%a", ",", "%b"], i := 0, line := l, types } =
      .ok (.int 1, .icmp p (.local "a" (.float .float)) (.local "b" (.float .float)), [])
        { toks := #[Dump.icmp p, "float", "%a", ",", "%b"], i := 5, line := l, types } := by
  let toks : Array String := #[Dump.icmp p, "float", "%a", ",", "%b"]
  have hsz : toks.size = 5 := rfl
  have h1 : toks[1]'(by omega) = "float" := rfl
  have h2 : toks[2]'(by omega) = "%a" := rfl
  have h3 : toks[3]'(by omega) = "," := rfl
  have h4 : toks[4]'(by omega) = "%b" := rfl
  have hgd2 : toks.getD 2 "" = "%a" := by simp [toks, Array.getD]
  have hicmp : Parse.instrCore "icmp" = (do
      let fl ← if "icmp" == "fcmp" then Parse.flagsFrom Parse.fmf else pure []
      let pred ← Parse.next
      let t ← Parse.ty
      let mkOp ← if "icmp" == "icmp" then
          match icmp? pred with
          | some q => pure (fun a b => Op.icmp q a b)
          | none => Parse.err s!"unknown icmp predicate '{pred}'"
        else match fcmp? pred with
          | some q => pure (fun a b => Op.fcmp q a b)
          | none => Parse.err s!"unknown fcmp predicate '{pred}'"
      let a ← Parse.value t
      Parse.expect ","
      let b ← Parse.value t
      pure (Parse.cmpTy t, mkOp a b, fl)) := rfl
  rw [hicmp]
  rw [my_ite_false (by decide : ¬ ("icmp" == "fcmp") = true)]
  rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
  rw [EStateM.run_bind, next_run_lt _ (by simp)]; dsimp only
  rw [show toks[0]'(by omega) = Dump.icmp p from rfl]
  rw [EStateM.run_bind, ty_float_run toks 1 l types (by omega) h1
    (by rw [hgd2]; exact ⟨by decide, by decide, by decide⟩)]; dsimp only
  rw [my_ite_true (by decide : ("icmp" == "icmp") = true)]
  rw [icmp_roundtrip p]; dsimp only
  rw [EStateM.run_bind, EStateM.run_pure]; dsimp only
  rw [EStateM.run_bind, value_local_run toks 2 l types (.float .float) "%a" "a"
    (by omega) h2 (by decide) (by decide) (by decide)]; dsimp only
  rw [EStateM.run_bind, expect_run _ "," (by simp [toks]) h3]; dsimp only
  rw [EStateM.run_bind, value_local_run toks 4 l types (.float .float) "%b" "b"
    (by omega) h4 (by decide) (by decide) (by decide)]; dsimp only
  rw [EStateM.run_pure]
  rfl

/-- **Freeze instruction `Parse.instrCore` roundtrip**: `freeze float %x` parses back to
`(.float .float, .freeze (.local "x" (.float .float)), [])`. -/
theorem parseInstrCore_freeze_roundtrip (l : Nat) (types : Std.HashMap String Ty) :
    (Parse.instrCore "freeze").run { toks := #["float", "%x"], i := 0, line := l, types } =
      .ok (.float .float, .freeze (.local "x" (.float .float)), [])
        { toks := #["float", "%x"], i := 2, line := l, types } := by
  have hfrz : Parse.instrCore "freeze" = (do
      let v ← Parse.tv
      pure (Dump.valTy v, .freeze v, [])) := rfl
  rw [hfrz, EStateM.run_bind]
  unfold Parse.tv Parse.parseFuel
  rw [EStateM.run_bind, EStateM.run_bind, EStateM.run_get]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [show (#["float", "%x"].size - 0) * 4 + 64 = 71 + 1 from rfl, Parse.tvAux]
  rw [EStateM.run_bind, ty_float_run _ 0 l types (by simp) (by rfl)
    ⟨by decide, by decide, by decide⟩]; dsimp only
  rw [show (71 : Nat) = 70 + 1 from rfl, Parse.valueAux, EStateM.run_bind,
    next_run_lt _ (by simp)]; dsimp only
  rw [show (#["float", "%x"] : Array String)[1] = "%x" from rfl]
  rw [my_ite_true (by decide : (tb "%x" 0 == 37) = true)]
  rw [EStateM.run_bind, nameTok_run _ "%x" "x" (by decide) (by decide) (by decide)]; dsimp only
  rw [EStateM.run_pure]; dsimp only
  rw [EStateM.run_pure]
  rfl

/-! ## 3. Well-formedness invariants of `Parse.body`, `Parse.parseFn`, `Parse.instr`, `Parse.parseModule` -/

theorem parse_isTerminator_eq_wf (op : Op) :
    Parse.isTerminator op = WF.isTerminator op := by
  cases op <;> rfl

/-- Predicate: every block in `blocks` is non-empty and ends in a terminator. -/
def BlocksTerminated (blocks : Array Block) : Prop :=
  ∀ b ∈ blocks.toList,
    b.instrs.isEmpty = false ∧
    ∃ last, b.instrs.back? = some last ∧ WF.isTerminator last.op = true

/-- Helper: if the terminator validation loop over `xs : List Block` succeeds in `Except Err`,
every block in `xs` is non-empty and ends with a terminator. -/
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
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ hb; cases hb
  | cons b rest ih =>
    intro u h b' hb'
    rw [List.forIn_cons] at h
    cases hback : b.instrs.back? with
    | none =>
      simp [hback, bind, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
    | some i =>
      simp only [hback] at h
      by_cases hnt : (!Parse.isTerminator i.op) = true
      · simp [hnt, bind, throw, throwThe, MonadExceptOf.throw, Except.bind] at h
      · have hterm : WF.isTerminator i.op = true := by
          rw [← parse_isTerminator_eq_wf]
          cases ht : Parse.isTerminator i.op
          · exfalso; apply hnt; simp [ht]
          · rfl
        have hne : b.instrs.isEmpty = false := by
          cases he : b.instrs.isEmpty
          · rfl
          · have hsz : b.instrs.size = 0 := by simpa [Array.isEmpty] using he
            have hnone : b.instrs.back? = none := by simp [Array.back?, hsz]
            rw [hnone] at hback; cases hback
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, bind, pure, Except.bind] at h
        cases hb' with
        | head => exact ⟨hne, i, hback, hterm⟩
        | tail _ hmem => exact ih PUnit.unit h b' hmem

/-- **Block terminator soundness of `Parse.body`**: every block returned by `Parse.body` is
non-empty and ends with a terminator instruction (`WF.isTerminator`). -/
theorem body_blocks_terminated {L : Parse.Lines} {types : Std.HashMap String Ty}
    {first stop num : Nat} {blocks : Array Block}
    (h : Parse.body L types first stop num = .ok blocks) :
    BlocksTerminated blocks := by
  unfold Parse.body at h
  dsimp only [bind, pure, Except.bind] at h
  cases hloop : forIn (m := Except Parse.Err) (Lean.Loop.mk) ((#[], none, first) : Array Block × Option Block × Nat) _ with
  | error e => rw [hloop] at h; cases h
  | ok st =>
    rw [hloop] at h
    dsimp only at h
    cases hc : st.2.1 with
    | none =>
      rw [hc] at h
      dsimp only at h
      cases hchk : forIn (m := Except Parse.Err) st.1 PUnit.unit _ with
      | error e => rw [hchk] at h; cases h
      | ok u =>
        rw [hchk] at h
        simp only [Except.pure, Except.ok.injEq] at h
        subst h
        rw [← Array.forIn_toList] at hchk
        exact checkTerminators_loop_sound first st.1.toList PUnit.unit hchk
    | some cb =>
      rw [hc] at h
      dsimp only at h
      cases hchk : forIn (m := Except Parse.Err) (st.1.push cb) PUnit.unit _ with
      | error e => rw [hchk] at h; cases h
      | ok u =>
        rw [hchk] at h
        simp only [Except.pure, Except.ok.injEq] at h
        subst h
        rw [← Array.forIn_toList] at hchk
        exact checkTerminators_loop_sound first (st.1.push cb).toList PUnit.unit hchk

/-- Helper: `EStateM.bind` succeeding implies both stages succeeded. -/
private theorem estatem_bind_ok {ε σ α β : Type} {x : EStateM ε σ α} {f : α → EStateM ε σ β}
    {s s' : σ} {b : β} (h : (x >>= f).run s = .ok b s') :
    ∃ a s1, x.run s = .ok a s1 ∧ (f a).run s1 = .ok b s' := by
  rw [EStateM.run_bind] at h
  cases hx : x.run s with
  | error e s1 => rw [hx] at h; cases h
  | ok a s1 => rw [hx] at h; exact ⟨a, s1, rfl, h⟩

private theorem estatem_map_ok {ε σ α β : Type} {f : α → β} {x : EStateM ε σ α}
    {s s' : σ} {b : β} (h : (f <$> x).run s = .ok b s') :
    ∃ a, x.run s = .ok a s' ∧ f a = b := by
  change (match x.run s with
    | EStateM.Result.ok a s1 => EStateM.Result.ok (f a) s1
    | EStateM.Result.error e s1 => EStateM.Result.error e s1) = EStateM.Result.ok b s' at h
  cases hx : x.run s with
  | error e s1 => rw [hx] at h; cases h
  | ok a s1 =>
    rw [hx] at h
    simp only [EStateM.Result.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨a, rfl, rfl⟩

private theorem estatem_err_ne_ok {α : Type} {msg : String} {s s' : Parse.St} {a : α}
    (h : (Parse.err msg).run s = .ok a s') : False := by
  unfold Parse.err at h
  rw [EStateM.run_bind, EStateM.run_get] at h
  cases h

private theorem estatem_jp_err_ok {α : Type} {c : Prop} [Decidable c]
    {msg : String} {jp : Unit → Parse.P α} {s s' : Parse.St} {v : α}
    (h : (if c then Parse.err msg >>= jp else jp ()).run s = .ok v s') :
    (jp ()).run s = .ok v s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok h
    exact False.elim (estatem_err_ne_ok hbad)
  · simp only [hc, ↓reduceIte] at h
    exact h

private theorem estatem_jp_ite_ok {ε σ α β : Type} {c : Prop} [Decidable c]
    {x : EStateM ε σ β} {jp : β → EStateM ε σ α} {b0 : β} {s s' : σ} {v : α}
    (h : (if c then x >>= jp else jp b0).run s = .ok v s') :
    ∃ b1 s1, (jp b1).run s1 = .ok v s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨b1, s1, _, hjp⟩ := estatem_bind_ok h
    exact ⟨b1, s1, hjp⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨b0, s, h⟩

private theorem estatem_ite_ok {ε σ α : Type} {c : Prop} [Decidable c] {a b : EStateM ε σ α}
    {s s' : σ} {v : α} (h : (if c then a else b).run s = .ok v s') :
    (c ∧ a.run s = .ok v s') ∨ (¬ c ∧ b.run s = .ok v s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact .inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact .inr ⟨hc, h⟩

/-- `Parse.fnHeader` always returns a function with empty `blocks = #[]`. -/
theorem fnHeader_blocks_empty {st st' : Parse.St} {f : Function} {num : Nat}
    (h : Parse.fnHeader.run st = .ok (f, num) st') : f.blocks = #[] := by
  unfold Parse.fnHeader at h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨nt, _, _, h⟩ := estatem_bind_ok h
  have h := estatem_jp_err_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨b7, _, _, h⟩ := estatem_bind_ok h
  rcases estatem_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    rw [EStateM.run_pure] at h
    cases h; rfl
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    rw [EStateM.run_pure] at h
    cases h; rfl

/-- **Function well-formedness of `Parse.parseFn`**: definitions have a non-empty body,
declarations have empty blocks, and every block in `f.blocks` is non-empty and terminated. -/
theorem parseFn_blocks_terminated {L : Parse.Lines} {types : Std.HashMap String Ty}
    {fl : Parse.FnLines} {f : Function}
    (h : Parse.parseFn L types fl = .ok f) :
    (fl.isDef = true → f.blocks.isEmpty = false) ∧
    (fl.isDef = false → f.blocks.isEmpty = true) ∧
    BlocksTerminated f.blocks := by
  unfold Parse.parseFn at h
  dsimp only [bind, pure, Except.bind] at h
  cases hhdr : Parse.runOn L fl.header types Parse.fnHeader with
  | error e => rw [hhdr] at h; cases h
  | ok fnNum =>
    rcases fnNum with ⟨f0, num⟩
    rw [hhdr] at h
    have hf0_empty : f0.blocks = #[] := by
      unfold Parse.runOn at hhdr
      dsimp only at hhdr
      cases hr : Parse.fnHeader.run _ with
      | error e s => rw [hr] at hhdr; cases hhdr
      | ok a s =>
        rw [hr] at hhdr
        simp only [Except.ok.injEq] at hhdr
        subst hhdr
        exact fnHeader_blocks_empty hr
    cases hdef : fl.isDef with
    | false =>
      simp only [hdef, Bool.not_false, ↓reduceIte, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨(fun hc => by cases hc), (fun _ => by simp [hf0_empty]), ?_⟩
      intro b hb; simp [hf0_empty] at hb
    | true =>
      simp only [hdef, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hbod : Parse.body L types fl.start fl.stop num with
      | error e => rw [hbod] at h; cases h
      | ok blocks =>
        rw [hbod] at h
        dsimp only at h
        by_cases hemp : blocks.isEmpty = true
        · simp only [hemp, ↓reduceIte] at h; cases h
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Except.pure, Except.ok.injEq] at h
          subst h
          have hneF : blocks.isEmpty = false := by
            cases he : blocks.isEmpty
            · rfl
            · exact absurd he hemp
          exact ⟨fun _ => hneF, (fun hc => by cases hc), body_blocks_terminated hbod⟩

/-- `Parse.callInstr` always produces an instruction whose operation is `.call`. -/
theorem callInstr_op_is_call {res : Option String} {st st' : Parse.St} {ins : Instr}
    (h : (Parse.callInstr res).run st = .ok ins st') :
    ∃ callee fnTy args attrs, ins.op = .call callee fnTy args attrs := by
  unfold Parse.callInstr at h
  obtain ⟨st0, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨fl, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨pk, _, _, h⟩ := estatem_bind_ok h
  have h := estatem_jp_err_ok h
  obtain ⟨rty, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨ck, _, _, h⟩ := estatem_bind_ok h
  rcases estatem_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, h⟩ := estatem_jp_ite_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    have h := estatem_jp_err_ok h
    have h := estatem_jp_err_ok h
    obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    rw [EStateM.run_pure] at h; cases h; exact ⟨_, _, _, _, rfl⟩
  · rcases estatem_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨_, _, h⟩ := estatem_jp_ite_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      have h := estatem_jp_err_ok h
      have h := estatem_jp_err_ok h
      obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
      rw [EStateM.run_pure] at h; cases h; exact ⟨_, _, _, _, rfl⟩
    · rcases estatem_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok h
        exact False.elim (estatem_err_ne_ok hbad)
      · rcases estatem_ite_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
          obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
          obtain ⟨inner, _, _, h⟩ := estatem_bind_ok h
          cases inner with
          | global _ _ =>
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
            obtain ⟨_, _, h⟩ := estatem_jp_ite_ok h
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
            have h := estatem_jp_err_ok h
            have h := estatem_jp_err_ok h
            obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
            rw [EStateM.run_pure] at h; cases h; exact ⟨_, _, _, _, rfl⟩
          | _ =>
            obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok h
            exact False.elim (estatem_err_ne_ok hbad)
        · obtain ⟨_, _, hbad, _⟩ := estatem_bind_ok h
          exact False.elim (estatem_err_ne_ok hbad)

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
  obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
  obtain ⟨op, _, _, h⟩ := estatem_bind_ok h
  split at h
  · obtain ⟨_, _, _, h⟩ := estatem_bind_ok h
    obtain ⟨_, _, _, _, hcall⟩ := callInstr_op_is_call h
    rw [hcall] at hvoid; exact False.elim hvoid
  · split at h
    · obtain ⟨_, _, _, _, hcall⟩ := callInstr_op_is_call h
      rw [hcall] at hvoid; exact False.elim hvoid
    · obtain ⟨⟨t, o, fl⟩, _, _, h⟩ := estatem_bind_ok h
      obtain ⟨⟨al, md⟩, _, heq⟩ := estatem_map_ok h
      rw [← heq] at hvoid ⊢
      cases o <;> cases al <;> simp at hvoid ⊢

/-! ### `OMap` invariants & `parseModule` well-formedness -/

/-- Structural invariant of `Parse.OMap`: every item's key is distinct (`Nodup`), and `index`
maps each key in `items` to its exact array position. -/
def OMapWF {α : Type} (m : Parse.OMap α) : Prop :=
  (m.items.toList.map Prod.fst).Nodup ∧
  (∀ k j, m.index.get? k = some j → ∃ h : j < m.items.size, m.items[j].1 = k) ∧
  (∀ j (h : j < m.items.size), m.index.get? m.items[j].1 = some j)

theorem omap_empty_wf {α : Type} : OMapWF ({} : Parse.OMap α) := by
  refine ⟨List.nodup_nil, ?_, ?_⟩
  · intro k j hj; simp at hj
  · intro j hj; simp at hj

private theorem list_map_set_eq_of_eq {α β : Type} (f : α → β) :
    ∀ (l : List α) (j : Nat) (x : α),
      (h : j < l.length) → f x = f l[j] →
      (l.set j x).map f = l.map f := by
  intro l
  induction l with
  | nil => intro j _ h; cases h
  | cons a rest ih =>
    intro j x h hfx
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons]
      simpa using hfx
    | succ j' =>
      simp only [List.set_cons_succ, List.map_cons]
      congr 1
      exact ih j' x (Nat.lt_of_succ_lt_succ h) hfx

private theorem array_set!_eq_set {α : Type} (a : Array α) (j : Nat) (x : α) (hj : j < a.size) :
    a.set! j x = a.set j x hj := by
  rw [Array.set!_eq_setIfInBounds]
  unfold Array.setIfInBounds
  simp [hj]

private theorem array_set!_eq_self {α : Type} (a : Array α) (j : Nat) (x : α) (hge : ¬ j < a.size) :
    a.set! j x = a := by
  rw [Array.set!_eq_setIfInBounds]
  unfold Array.setIfInBounds
  simp [hge]

theorem omap_insert_wf {α : Type} {m : Parse.OMap α} (hwf : OMapWF m) (k : String) (v : α) :
    OMapWF (m.insert k v) := by
  obtain ⟨hnodup, hidx, hrev⟩ := hwf
  cases m with
  | mk items index =>
    unfold Parse.OMap.insert
    dsimp only at hnodup hidx hrev ⊢
    cases hget : index.get? k with
    | some j =>
      dsimp only
      obtain ⟨hj, hkey⟩ := hidx k j hget
      have hset := array_set!_eq_set items j (k, v) hj
      have hkeys : ((items.set! j (k, v)).toList.map Prod.fst) = items.toList.map Prod.fst := by
        rw [hset, Array.toList_set]
        exact list_map_set_eq_of_eq Prod.fst items.toList j (k, v) (by simpa using hj) (by simpa using hkey.symm)
      refine ⟨hkeys ▸ hnodup, ?_, ?_⟩
      · intro k' j' hj'
        obtain ⟨hj'', hk''⟩ := hidx k' j' hj'
        refine ⟨by rw [hset, Array.size_set]; exact hj'', ?_⟩
        simp only [hset]
        by_cases heq : j' = j
        · subst heq
          rw [Array.getElem_set_self]
          rw [← hk'', hkey]
        · rw [Array.getElem_set_ne (h := by omega)]
          exact hk''
      · intro j' hj'
        simp only [hset, Array.size_set] at hj' ⊢
        by_cases heq : j' = j
        · subst heq
          rw [Array.getElem_set_self]
          exact hget
        · rw [Array.getElem_set_ne (h := by omega)]
          exact hrev j' hj'
    | none =>
      have hk_not_mem : k ∉ items.toList.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨p, hp, hpk⟩ := hmem
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hp
        obtain ⟨j, hj, hjp⟩ := hp
        have h1 := hrev j hj
        rw [hjp, hpk, hget] at h1
        cases h1
      refine ⟨?_, ?_, ?_⟩
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hnodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb
            intro heq; subst heq; exact hk_not_mem ha⟩
      · intro k' j' hj'
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj'
        by_cases heq : k = k'
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hj'
          subst hj'
          exact ⟨by simp, by simp⟩
        · have hne : (k == k') = false := beq_false_of_ne heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?] at hj'
          obtain ⟨hj'', hk''⟩ := hidx k' j' hj'
          exact ⟨by simp; omega, by rw [Array.getElem_push_lt hj'']; exact hk''⟩
      · intro j' hj'
        rw [Array.size_push] at hj'
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases hlt : j' < items.size
        · rw [Array.getElem_push_lt hlt]
          have hne : k ≠ items[j'].1 := by
            intro heq
            have h1 := hrev j' hlt
            rw [← heq, hget] at h1; cases h1
          have hbeq : (k == items[j'].1) = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
          exact hrev j' hlt
        · have heq : j' = items.size := by omega
          subst heq
          rw [Array.getElem_push_eq]
          simp

private theorem list_mem_of_mem_set {α : Type} :
    ∀ {l : List α} {j : Nat} {x y : α}, y ∈ l.set j x → y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => intro j x y h; cases h
  | cons a rest ih =>
    intro j x y h
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | hr
      · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem a hr)
    | succ j' =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hr
      · exact .inr (List.mem_cons_self)
      · rcases ih hr with rfl | hr'
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem a hr')

theorem omap_insert_all {α : Type} {m : Parse.OMap α} {P : String → α → Prop}
    (hall : ∀ p ∈ m.items.toList, P p.1 p.2) {k : String} {v : α} (hv : P k v) :
    ∀ p ∈ (m.insert k v).items.toList, P p.1 p.2 := by
  cases m with
  | mk items index =>
    unfold Parse.OMap.insert
    dsimp only at hall ⊢
    cases hget : index.get? k with
    | none =>
      intro p hp
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with h1 | rfl
      · exact hall p h1
      · exact hv
    | some j =>
      intro p hp
      dsimp only at hp
      by_cases hj : j < items.size
      · rw [array_set!_eq_set items j (k, v) hj, Array.toList_set] at hp
        have hmem := list_mem_of_mem_set hp
        rcases hmem with rfl | h1
        · exact hv
        · exact hall p h1
      · rw [array_set!_eq_self items j (k, v) hj] at hp
        exact hall p hp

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
    (hstep : ∀ i s, P s →
      (∀ s', f i s = Except.ok (.yield s') → P s') ∧
      (∀ s', f i s = Except.ok (.done s') → P s')) :
    ∀ s s', P s → forIn (m := Except ε) r s f = Except.ok s' → P s' := by
  intro s s' hs hfor
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfor
  suffices ∀ (xs : List Nat) (s0 : σ), P s0 → forIn (m := Except ε) xs s0 f = Except.ok s' → P s' from
    this (List.range' r.start r.size r.step) s hs hfor
  intro xs
  induction xs with
  | nil =>
    intro s0 hs0 hl
    rw [List.forIn_nil] at hl
    simp only [pure, Except.pure, Except.ok.injEq] at hl
    subst hl; exact hs0
  | cons a rest ih =>
    intro s0 hs0 hl
    rw [List.forIn_cons] at hl
    cases hfa : f a s0 with
    | error e => simp [hfa, bind, Except.bind] at hl
    | ok step =>
      simp only [hfa, bind, Except.bind] at hl
      cases step with
      | done s1 =>
        simp only [pure, Except.pure, Except.ok.injEq] at hl
        subst hl
        exact (hstep a s0 hs0).2 s1 hfa
      | yield s1 =>
        exact ih s1 ((hstep a s0 hs0).1 s1 hfa) hl

private theorem except_ite_ok {ε α : Type} {c : Prop} [Decidable c] {a b : Except ε α} {v : α}
    (h : (if c then a else b) = Except.ok v) : (c ∧ a = Except.ok v) ∨ (¬ c ∧ b = Except.ok v) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact .inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact .inr ⟨hc, h⟩

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (match x with | .error e => .error e | .ok a => f a) = Except.ok v) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok v := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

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
  unfold Parse.scan at h
  dsimp only [bind, pure, Except.bind] at h
  cases hutf : (String.fromUTF8? b).isNone with
  | true => simp [hutf, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
    simp only [hutf, Bool.false_eq_true, ↓reduceIte] at h
    cases hp1 : forIn (m := Except Parse.Err) [0:(Parse.Lines.of b).starts.size] ({} : Parse.OMap (Option Ty)) _ with
    | error e => rw [hp1] at h; cases h
    | ok tys =>
      rw [hp1] at h
      have htys_wf : OMapWF tys := by
        apply range_forIn_inv [0:(Parse.Lines.of b).starts.size] OMapWF _ _ {} tys omap_empty_wf hp1
        intro k s hs
        constructor
        · intro s' hstep
          split at hstep
          · cases hrun : Parse.runOn (Parse.Lines.of b) k {} Parse.typeDef with
            | error _ => simp [hrun] at hstep
            | ok p =>
              simp only [hrun, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep
              subst hstep
              exact omap_insert_wf hs p.1 p.2
          · simp only [Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at hstep
            subst hstep
            exact hs
        · intro s' hstep
          split at hstep
          · cases hrun : Parse.runOn (Parse.Lines.of b) k {} Parse.typeDef with
            | error _ => simp [hrun] at hstep
            | ok p => simp [hrun, Except.pure] at hstep
          · simp [Except.pure] at hstep
      dsimp only at h
      -- State tuple of pass 2: `(globals, fns, lines, metadata, attrGroups, mdRaw, namedMd, triple, datalayout, k)`
      let Inv : (Parse.OMap GlobalVar × Parse.OMap Function × Parse.OMap Parse.FnLines ×
                 Parse.OMap String × Parse.OMap String × Std.HashMap Nat (String × Nat) ×
                 Std.HashMap String (Array Nat) × String × String × Nat) → Prop :=
        fun st =>
          let globals := st.1
          let fns' := st.2.1
          OMapWF globals ∧
          (∀ p ∈ globals.items.toList, p.1 = p.2.name) ∧
          OMapWF fns' ∧
          (∀ p ∈ fns'.items.toList, p.1 = p.2.name ∧ BlocksTerminated p.2.blocks)
      cases hp2 : forIn (m := Except Parse.Err) [0:(Parse.Lines.of b).starts.size]
          (({}, {}, {}, {}, {}, {}, {}, "", "", 0) :
            Parse.OMap GlobalVar × Parse.OMap Function × Parse.OMap Parse.FnLines ×
            Parse.OMap String × Parse.OMap String × Std.HashMap Nat (String × Nat) ×
            Std.HashMap String (Array Nat) × String × String × Nat) _ with
      | error e => rw [hp2] at h; cases h
      | ok st =>
        rw [hp2] at h
        have hinv0 : Inv ({}, {}, {}, {}, {}, {}, {}, "", "", 0) :=
          ⟨omap_empty_wf, (fun _ hp => by cases hp), omap_empty_wf, (fun _ hp => by cases hp)⟩
        have hinv : Inv st := by
          apply range_forIn_inv [0:(Parse.Lines.of b).starts.size] Inv _ _ _ st hinv0 hp2
          intro _ s hs
          obtain ⟨hgwf, hgnm, hfwf, hfnm⟩ := hs
          suffices hboth : ∀ r, _ = Except.ok r →
              Inv (match r with | ForInStep.yield x => x | ForInStep.done x => x) from
            ⟨fun s' hstep => hboth (ForInStep.yield s') hstep, fun s' hstep => hboth (ForInStep.done s') hstep⟩
          intro r hstep
          rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
          · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
          · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
            · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
            · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
              · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
              · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                · obtain ⟨g, _, hstep⟩ := except_bind_ok hstep
                  simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep
                  exact ⟨omap_insert_wf hgwf g.name g,
                    omap_insert_all (P := fun k (x : GlobalVar) => k = x.name) hgnm rfl, hfwf, hfnm⟩
                · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                  · cases hfn : Parse.fnName (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                    | none => rw [hfn] at hstep; cases hstep
                    | some nm =>
                      rw [hfn] at hstep; dsimp only at hstep
                      rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                      · obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
                        rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                        · cases hstep
                        · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                      · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                  · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                    · obtain ⟨⟨f0, num⟩, hhdr, hstep⟩ := except_bind_ok hstep
                      have hf0_empty : f0.blocks = #[] := by
                        unfold Parse.runOn at hhdr; dsimp only at hhdr
                        cases hr : Parse.fnHeader.run _ with
                        | error _ _ => rw [hr] at hhdr; cases hhdr
                        | ok a _ =>
                          rw [hr] at hhdr; simp only [Except.ok.injEq] at hhdr
                          subst hhdr; exact fnHeader_blocks_empty hr
                      rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                      · obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
                        rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                        · cases hstep
                        · obtain ⟨blocks, hbod, hstep⟩ := except_bind_ok hstep
                          rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                          · cases hstep
                          · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep
                            exact ⟨hgwf, hgnm, omap_insert_wf hfwf f0.name { f0 with blocks },
                              omap_insert_all (P := fun k (x : Function) => k = x.name ∧ BlocksTerminated x.blocks)
                                hfnm ⟨rfl, body_blocks_terminated hbod⟩⟩
                      · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep
                        have hbt : BlocksTerminated f0.blocks := fun blk hblk => by simp [hf0_empty] at hblk
                        exact ⟨hgwf, hgnm, omap_insert_wf hfwf f0.name f0,
                          omap_insert_all (P := fun k (x : Function) => k = x.name ∧ BlocksTerminated x.blocks)
                            hfnm ⟨rfl, hbt⟩⟩
                    · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                      · cases hml : Parse.mdLine (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                        | none => rw [hml] at hstep; cases hstep
                        | some kr =>
                          rw [hml] at hstep; dsimp only at hstep
                          rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                          · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                          · obtain ⟨_, _, hstep⟩ := except_bind_ok hstep
                            simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                      · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                        · cases hal : Parse.attrLine (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                          | none => rw [hal] at hstep; cases hstep
                          | some kt =>
                            rw [hal] at hstep; simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep
                            exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                        · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                          · cases hq : Parse.quoted (Parse.Lines.of b) s.2.2.2.2.2.2.2.2.2 with
                            | none => rw [hq] at hstep; cases hstep
                            | some v =>
                              rw [hq] at hstep; dsimp only at hstep
                              rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                              · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                              · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                          · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
                            · simp only [Except.pure, Except.ok.injEq] at hstep; subst hstep; exact ⟨hgwf, hgnm, hfwf, hfnm⟩
                            · rcases except_ite_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩ <;> cases hstep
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
  unfold Parse.assemble at h
  dsimp only [bind, pure, Except.bind] at h
  cases h1 : forIn (m := Except Parse.Err) ((t.namedMd.get? "air.compile_options").getD #[]) (#[] : Array String) _ with
  | error _ => rw [h1] at h; cases h
  | ok _ =>
    rw [h1] at h
    cases h2 : forIn (m := Except Parse.Err) (((t.namedMd.get? "air.version").getD #[]).extract 0 1) PUnit.unit _ with
    | error _ => rw [h2] at h; cases h
    | ok _ =>
      rw [h2] at h
      cases h3 : forIn (m := Except Parse.Err) (((t.namedMd.get? "air.language_version").getD #[]).extract 0 1) PUnit.unit _ with
      | error _ => rw [h3] at h; cases h
      | ok _ =>
        rw [h3] at h
        cases h4 : forIn (m := Except Parse.Err) ((t.namedMd.get? "air.function_constants").getD #[]) (#[] : Array FunctionConstant) _ with
        | error _ => rw [h4] at h; cases h
        | ok _ =>
          rw [h4] at h
          cases h5 : forIn (m := Except Parse.Err) krefs ({} : Parse.OMap KernelInfo) _ with
          | error _ => rw [h5] at h; cases h
          | ok _ =>
            rw [h5] at h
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
                  dsimp only at h
                  cases h8 : forIn (m := Except Parse.Err) es _ _ with
                  | error _ => rw [h8] at h; cases h
                  | ok _ => rw [h8] at h; simp only [Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
                | _ => simp only [Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Module-level block terminator soundness of `Parse.parseModule`**:
for EVERY byte array `b` accepted by `Parse.parseModule`, EVERY block of EVERY function in
`mod.functions` is non-empty and ends in a terminator (`WF.isTerminator`). -/
theorem parseModule_blocks_terminated {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    ∀ f ∈ mod.functions, BlocksTerminated f.blocks := by
  unfold Parse.parseModule at h
  dsimp only [bind, Except.bind] at h
  cases hsc : Parse.scan b false with
  | error _ => rw [hsc] at h; cases h
  | ok res =>
    rcases res with ⟨t, fns, lines⟩
    rw [hsc] at h
    obtain ⟨_, _, _, _, hfnm⟩ := scan_invariants hsc
    obtain ⟨hfns, _, _, _⟩ := assemble_fields h
    rw [hfns]
    intro f hf
    unfold Parse.OMap.values at hf
    rw [List.mem_map] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    exact (hfnm p hp).2

/-- **Unique function names in `Parse.parseModule`**: every function in `mod.functions` has a
distinct name. -/
theorem parseModule_fn_names_nodup {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    (mod.functions.map (·.name)).Nodup := by
  unfold Parse.parseModule at h
  dsimp only [bind, Except.bind] at h
  cases hsc : Parse.scan b false with
  | error _ => rw [hsc] at h; cases h
  | ok res =>
    rcases res with ⟨t, fns, lines⟩
    rw [hsc] at h
    obtain ⟨_, _, _, hfwf, hfnm⟩ := scan_invariants hsc
    obtain ⟨hfns, _, _, _⟩ := assemble_fields h
    rw [hfns, Parse.OMap.values, List.map_map]
    have heq : fns.items.toList.map (Function.name ∘ Prod.snd) = fns.items.toList.map Prod.fst :=
      List.map_congr_left fun p hp => (hfnm p hp).1.symm
    rw [heq]
    exact hfwf.1

/-- **Unique global names in `Parse.parseModule`**: every global in `mod.globals` has a distinct
name. -/
theorem parseModule_globals_nodup {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    (mod.globals.map (·.name)).Nodup := by
  unfold Parse.parseModule at h
  dsimp only [bind, Except.bind] at h
  cases hsc : Parse.scan b false with
  | error _ => rw [hsc] at h; cases h
  | ok res =>
    rcases res with ⟨t, fns, lines⟩
    rw [hsc] at h
    obtain ⟨_, hgwf, hgnm, _, _⟩ := scan_invariants hsc
    obtain ⟨_, hglobs, _, _⟩ := assemble_fields h
    rw [hglobs, Parse.OMap.values, List.map_map]
    have heq : t.globals.items.toList.map (GlobalVar.name ∘ Prod.snd) = t.globals.items.toList.map Prod.fst :=
      List.map_congr_left fun p hp => (hgnm p hp).symm
    rw [heq]
    exact hgwf.1

/-- **Opaque vs defined named-type disjointness in `Parse.parseModule`**: no type name listed in
`mod.opaqueTypes` also appears in `mod.types`. -/
theorem parseModule_types_disjoint_opaque {b : ByteArray} {mod : Module}
    (h : Parse.parseModule b = .ok mod) :
    ∀ nm ∈ mod.opaqueTypes, nm ∉ mod.types.map Prod.fst := by
  have hdisj : ∀ (l : List (String × Option Ty)), (l.map Prod.fst).Nodup →
      ∀ nm ∈ l.filterMap (fun p => if p.2.isNone then some p.1 else none),
        nm ∉ (l.filterMap (fun p => p.2.map (p.1, ·))).map Prod.fst := by
    intro l
    induction l with
    | nil => intro _ _ hmem; cases hmem
    | cons x rest ih =>
      intro hnd nm hmem hmem2
      rcases x with ⟨k, opt⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hknot, hnd'⟩ := hnd
      cases opt with
      | none =>
        simp only [List.filterMap_cons, Option.isNone_none, ↓reduceIte, List.mem_cons,
          Option.map_none] at hmem hmem2
        rcases hmem with rfl | hrest
        · rw [List.mem_map] at hmem2
          obtain ⟨p, hp, hpk⟩ := hmem2
          rw [List.mem_filterMap] at hp
          obtain ⟨q, hq, hqp⟩ := hp
          cases hq2 : q.2 with
          | none => rw [hq2] at hqp; cases hqp
          | some ty =>
            rw [hq2] at hqp
            simp only [Option.map_some, Option.some.injEq] at hqp
            subst hqp
            exact hknot (hpk ▸ List.mem_map_of_mem hq)
        · exact ih hnd' nm hrest hmem2
      | some ty =>
        simp only [List.filterMap_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, List.map_cons, List.mem_cons] at hmem hmem2
        rcases hmem2 with rfl | hrest2
        · rw [List.mem_filterMap] at hmem
          obtain ⟨q, hq, hqp⟩ := hmem
          split at hqp
          · simp only [Option.some.injEq] at hqp
            subst hqp
            exact hknot (List.mem_map_of_mem hq)
          · cases hqp
        · exact ih hnd' nm hmem hrest2
  unfold Parse.parseModule at h
  dsimp only [bind, Except.bind] at h
  cases hsc : Parse.scan b false with
  | error _ => rw [hsc] at h; cases h
  | ok res =>
    rcases res with ⟨t, fns, lines⟩
    rw [hsc] at h
    obtain ⟨htys_wf, _, _, _, _⟩ := scan_invariants hsc
    obtain ⟨_, _, htys, hopaq⟩ := assemble_fields h
    rw [htys, hopaq]
    exact hdisj t.tys.items.toList htys_wf.1

end AIRLean.IR.ParseProof
