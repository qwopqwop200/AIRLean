import AIRLean.IR.CpuIrNormDefs

/-!
# Soundness & Idempotence Proofs for CPU LLVM-IR → AIRLean Normalizer (`IR/CpuIrNorm.lean`)
-/

namespace AIRLean.IR.CpuIrNorm

theorem normalizeWsChar_idem (c : Char) :
    normalizeWsChar (normalizeWsChar c) = normalizeWsChar c := by
  unfold normalizeWsChar; split <;> simp

theorem normalizeWsChar_no_tab_cr (c : Char) :
    normalizeWsChar c ≠ '\t' ∧ normalizeWsChar c ≠ '\r' := by
  unfold normalizeWsChar; split <;> simp_all

theorem normalizeWs_of_clean (cs : List Char)
    (h : ∀ c ∈ cs, c ≠ '\t' ∧ c ≠ '\r') : normalizeWs cs = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have ⟨ht, hr⟩ := h c List.mem_cons_self
    simpa [normalizeWs, normalizeWsChar, beq_false_of_ne ht, beq_false_of_ne hr] using
      ih fun x hx => h x (List.mem_cons_of_mem c hx)

theorem matchChars_len_le : ∀ (pat cs rest : List Char),
    matchChars pat cs = some rest → rest.length + pat.length = cs.length
  | [], _, _, h => by simp [matchChars] at h; subst h; simp
  | _ :: _, [], _, h => by simp [matchChars] at h
  | _ :: ps, _ :: cs, rest, h => by
    simp only [matchChars] at h; split at h
    · have := matchChars_len_le ps cs rest h; simp; omega
    · cases h

theorem dropParenSpan_len_lt : ∀ (cs rest : List Char) (d : Nat),
    dropParenSpan cs d = some rest → rest.length < cs.length
  | [], _, _, h => by simp [dropParenSpan] at h
  | _ :: cs, rest, d, h => by
    simp only [dropParenSpan] at h
    repeat (split at h <;> try (have := dropParenSpan_len_lt cs rest _ h; simp; omega))
    simp at h; subst h; simp

theorem dropDigits_len_le : ∀ (cs : List Char), (dropDigits cs).length ≤ cs.length
  | [] => by simp [dropDigits]
  | _ :: cs => by
    simp only [dropDigits]; split
    · have := dropDigits_len_le cs; simp; omega
    · simp

private theorem consumeDigitsAtBoundary_len_lt : ∀ (cs rest : List Char),
    consumeDigitsAtBoundary cs = some rest → rest.length < cs.length
  | [], _, h => by simp [consumeDigitsAtBoundary] at h
  | _ :: ds, rest, h => by
    simp only [consumeDigitsAtBoundary] at h
    repeat (split at h <;> try cases h)
    have := dropDigits_len_le ds; simp; omega

theorem matchParamAttr_len_lt : ∀ (nms : List String) (cs rest : List Char),
    matchParamAttr nms cs = some rest → rest.length < cs.length
  | [], _, _, h => by simp [matchParamAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchParamAttr at h
    cases hm : matchChars (nm.toList ++ ['(']) cs with
    | none => simp only [hm, Option.bind_none] at h; exact matchParamAttr_len_lt nms cs rest h
    | some afterOpen =>
      cases hd : dropParenSpan afterOpen 1 with
      | none => simp only [hm, hd, Option.bind_some] at h; exact matchParamAttr_len_lt nms cs rest h
      | some r =>
        simp only [hm, hd, Option.bind_some, Option.some.injEq] at h; subst h
        have h1 := matchChars_len_le (nm.toList ++ ['(']) cs afterOpen hm
        have h2 := dropParenSpan_len_lt afterOpen r 1 hd
        simp at h1; omega

theorem matchWordAttr_len_lt : ∀ (nms : List String) (cs rest : List Char),
    matchWordAttr nms cs = some rest → rest.length < cs.length
  | [], _, _, h => by simp [matchWordAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchWordAttr at h; split at h
    · exact matchWordAttr_len_lt nms cs rest h
    · rename_i hne
      cases hm : matchChars nm.toList cs with
      | none => simp only [hm] at h; exact matchWordAttr_len_lt nms cs rest h
      | some r =>
        simp only [hm] at h; split at h
        · cases h
          have h1 := matchChars_len_le nm.toList cs rest hm
          have hpos : 0 < nm.toList.length := by
            cases htl : nm.toList with
            | nil =>
              exfalso; apply hne
              have : nm = "" := by have h2 : String.ofList nm.toList = nm := String.ofList_toList; rw [htl] at h2; simpa using h2.symm
              subst this; rfl
            | cons _ _ => simp
          omega
        · exact matchWordAttr_len_lt nms cs rest h

private theorem bind_matchChars_consume_len_lt (pat cs rest : List Char)
    (h : (matchChars pat cs).bind consumeDigitsAtBoundary = some rest) : rest.length < cs.length := by
  cases hm : matchChars pat cs with
  | none => simp [hm] at h
  | some xs =>
    simp only [hm, Option.bind_some] at h
    have h1 := matchChars_len_le pat cs xs hm
    have h2 := consumeDigitsAtBoundary_len_lt xs rest h
    omega

theorem matchAlignAttr_len_lt (cs rest : List Char) (h : matchAlignAttr cs = some rest) :
    rest.length < cs.length := bind_matchChars_consume_len_lt _ cs rest h

theorem matchGroupAttr_len_lt (cs rest : List Char) (h : matchGroupAttr cs = some rest) :
    rest.length < cs.length := bind_matchChars_consume_len_lt _ cs rest h

theorem matchAlignOrGroupAttr_len_lt (cs rest : List Char) (h : matchAlignOrGroupAttr cs = some rest) :
    rest.length < cs.length := by
  unfold matchAlignOrGroupAttr at h
  cases h1 : matchAlignAttr cs with
  | some r => simp [h1] at h; exact h ▸ matchAlignAttr_len_lt cs r h1
  | none => simp [h1] at h; exact matchGroupAttr_len_lt cs rest h

theorem matchHostAttrAt_len_lt (cs rest : List Char) (h : matchHostAttrAt cs = some rest) :
    rest.length < cs.length := by
  unfold matchHostAttrAt at h
  cases h1 : matchParamAttr hostParamAttrNames cs with
  | some r => simp [h1] at h; exact h ▸ matchParamAttr_len_lt _ cs r h1
  | none =>
    simp [h1] at h
    cases h2 : matchAlignOrGroupAttr cs with
    | some r => simp [h2] at h; exact h ▸ matchAlignOrGroupAttr_len_lt cs r h2
    | none => simp [h2] at h; exact matchWordAttr_len_lt _ cs rest h

private theorem matchChars_sublist : ∀ (pat cs rest : List Char),
    matchChars pat cs = some rest → rest.Sublist cs
  | [], _, _, h => by simp [matchChars] at h; exact h ▸ List.Sublist.refl _
  | _ :: _, [], _, h => by simp [matchChars] at h
  | _ :: ps, c :: cs, rest, h => by
    simp only [matchChars] at h; split at h
    · exact (matchChars_sublist ps cs rest h).cons c
    · cases h

private theorem dropParenSpan_sublist : ∀ (cs rest : List Char) (d : Nat),
    dropParenSpan cs d = some rest → rest.Sublist cs
  | [], _, _, h => by simp [dropParenSpan] at h
  | c :: cs, rest, d, h => by
    simp only [dropParenSpan] at h
    repeat (split at h <;> try exact (dropParenSpan_sublist cs rest _ h).cons c)
    simp at h; subst h; exact (List.Sublist.refl cs).cons c

private theorem dropDigits_sublist : ∀ (cs : List Char), (dropDigits cs).Sublist cs
  | [] => .slnil
  | c :: cs => by
    simp only [dropDigits]; split
    · exact (dropDigits_sublist cs).cons c
    · exact List.Sublist.refl _

private theorem consumeDigitsAtBoundary_sublist : ∀ (cs rest : List Char),
    consumeDigitsAtBoundary cs = some rest → rest.Sublist cs
  | [], _, h => by simp [consumeDigitsAtBoundary] at h
  | d :: ds, rest, h => by
    simp only [consumeDigitsAtBoundary] at h
    repeat (split at h <;> try cases h)
    exact (dropDigits_sublist ds).cons d

private theorem bind_matchChars_consume_sublist (pat cs rest : List Char)
    (h : (matchChars pat cs).bind consumeDigitsAtBoundary = some rest) : rest.Sublist cs := by
  cases hm : matchChars pat cs with
  | none => simp [hm] at h
  | some xs =>
    simp only [hm, Option.bind_some] at h
    exact (consumeDigitsAtBoundary_sublist xs rest h).trans (matchChars_sublist pat cs xs hm)

private theorem matchParamAttr_sublist : ∀ (nms : List String) (cs rest : List Char),
    matchParamAttr nms cs = some rest → rest.Sublist cs
  | [], _, _, h => by simp [matchParamAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchParamAttr at h
    cases hm : matchChars (nm.toList ++ ['(']) cs with
    | none => simp only [hm, Option.bind_none] at h; exact matchParamAttr_sublist nms cs rest h
    | some afterOpen =>
      cases hd : dropParenSpan afterOpen 1 with
      | none => simp only [hm, hd, Option.bind_some] at h; exact matchParamAttr_sublist nms cs rest h
      | some r =>
        simp only [hm, hd, Option.bind_some, Option.some.injEq] at h; subst h
        exact (dropParenSpan_sublist afterOpen r 1 hd).trans (matchChars_sublist _ cs afterOpen hm)

private theorem matchWordAttr_sublist : ∀ (nms : List String) (cs rest : List Char),
    matchWordAttr nms cs = some rest → rest.Sublist cs
  | [], _, _, h => by simp [matchWordAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchWordAttr at h; split at h
    · exact matchWordAttr_sublist nms cs rest h
    · cases hm : matchChars nm.toList cs with
      | none => simp only [hm] at h; exact matchWordAttr_sublist nms cs rest h
      | some r =>
        simp only [hm] at h; split at h
        · cases h; exact matchChars_sublist nm.toList cs rest hm
        · exact matchWordAttr_sublist nms cs rest h

private theorem matchAlignAttr_sublist (cs rest : List Char) (h : matchAlignAttr cs = some rest) :
    rest.Sublist cs := bind_matchChars_consume_sublist _ cs rest h

private theorem matchGroupAttr_sublist (cs rest : List Char) (h : matchGroupAttr cs = some rest) :
    rest.Sublist cs := bind_matchChars_consume_sublist _ cs rest h

private theorem matchAlignOrGroupAttr_sublist (cs rest : List Char) (h : matchAlignOrGroupAttr cs = some rest) :
    rest.Sublist cs := by
  unfold matchAlignOrGroupAttr at h
  cases h1 : matchAlignAttr cs with
  | some r => simp [h1] at h; exact h ▸ matchAlignAttr_sublist cs r h1
  | none => simp [h1] at h; exact matchGroupAttr_sublist cs rest h

private theorem matchHostAttrAt_sublist (cs rest : List Char) (h : matchHostAttrAt cs = some rest) :
    rest.Sublist cs := by
  unfold matchHostAttrAt at h
  cases h1 : matchParamAttr hostParamAttrNames cs with
  | some r => simp [h1] at h; exact h ▸ matchParamAttr_sublist _ cs r h1
  | none =>
    simp [h1] at h
    cases h2 : matchAlignOrGroupAttr cs with
    | some r => simp [h2] at h; exact h ▸ matchAlignOrGroupAttr_sublist cs r h2
    | none => simp [h2] at h; exact matchWordAttr_sublist _ cs rest h

theorem matchChars_sub (pat cs rest : List Char) (h : matchChars pat cs = some rest) :
    ∀ x ∈ rest, x ∈ cs := fun _ hx => (matchChars_sublist pat cs rest h).subset hx

theorem dropParenSpan_sub (cs rest : List Char) (d : Nat) (h : dropParenSpan cs d = some rest) :
    ∀ x ∈ rest, x ∈ cs := fun _ hx => (dropParenSpan_sublist cs rest d h).subset hx

theorem dropDigits_sub (cs : List Char) : ∀ x ∈ dropDigits cs, x ∈ cs :=
  fun _ hx => (dropDigits_sublist cs).subset hx

theorem matchParamAttr_sub (nms : List String) (cs rest : List Char)
    (h : matchParamAttr nms cs = some rest) : ∀ x ∈ rest, x ∈ cs :=
  fun _ hx => (matchParamAttr_sublist nms cs rest h).subset hx

theorem matchWordAttr_sub (nms : List String) (cs rest : List Char)
    (h : matchWordAttr nms cs = some rest) : ∀ x ∈ rest, x ∈ cs :=
  fun _ hx => (matchWordAttr_sublist nms cs rest h).subset hx

theorem matchAlignAttr_sub (cs rest : List Char) (h : matchAlignAttr cs = some rest) :
    ∀ x ∈ rest, x ∈ cs := fun _ hx => (matchAlignAttr_sublist cs rest h).subset hx

theorem matchGroupAttr_sub (cs rest : List Char) (h : matchGroupAttr cs = some rest) :
    ∀ x ∈ rest, x ∈ cs := fun _ hx => (matchGroupAttr_sublist cs rest h).subset hx

theorem matchAlignOrGroupAttr_sub (cs rest : List Char) (h : matchAlignOrGroupAttr cs = some rest) :
    ∀ x ∈ rest, x ∈ cs := fun _ hx => (matchAlignOrGroupAttr_sublist cs rest h).subset hx

theorem matchHostAttrAt_sub (cs rest : List Char) (h : matchHostAttrAt cs = some rest) :
    ∀ x ∈ rest, x ∈ cs := fun _ hx => (matchHostAttrAt_sublist cs rest h).subset hx

private theorem stripHostPassAuxFuel_sublist : ∀ (fuel : Nat) (prevIdent : Bool) (cs : List Char),
    (stripHostPassAuxFuel fuel prevIdent cs).Sublist cs
  | 0, _, _ => List.Sublist.refl _
  | _ + 1, _, [] => .slnil
  | fuel + 1, prevIdent, c :: rest => by
    simp only [stripHostPassAuxFuel]
    split
    · rename_i hsp
      cases rest with
      | nil => exact List.nil_sublist _
      | cons c2 rest2 =>
        dsimp only; split
        · exact (stripHostPassAuxFuel_sublist fuel false (c2 :: rest2)).cons c
        · exact (eq_of_beq hsp) ▸ (stripHostPassAuxFuel_sublist fuel false (c2 :: rest2)).cons_cons ' '
    · split
      · cases hm : matchHostAttrAt (c :: rest) with
        | none => exact (stripHostPassAuxFuel_sublist fuel (isIdentChar c) rest).cons_cons c
        | some after => exact (stripHostPassAuxFuel_sublist fuel false after).trans (matchHostAttrAt_sublist _ _ hm)
      · exact (stripHostPassAuxFuel_sublist fuel (isIdentChar c) rest).cons_cons c

private theorem stripHostPassAux_sublist (prevIdent : Bool) (cs : List Char) :
    (stripHostPassAux prevIdent cs).Sublist cs :=
  stripHostPassAuxFuel_sublist cs.length prevIdent cs

theorem stripHostPassAux_len_le (prevIdent : Bool) (cs : List Char) :
    (stripHostPassAux prevIdent cs).length ≤ cs.length := (stripHostPassAux_sublist prevIdent cs).length_le

theorem stripHostPassAux_eq_of_len_eq (prevIdent : Bool) (cs : List Char)
    (hlen : (stripHostPassAux prevIdent cs).length = cs.length) :
    stripHostPassAux prevIdent cs = cs := (stripHostPassAux_sublist prevIdent cs).eq_of_length hlen

theorem stripHostPassAux_sub (prevIdent : Bool) (cs : List Char) :
    ∀ x ∈ stripHostPassAux prevIdent cs, x ∈ cs := fun _ hx => (stripHostPassAux_sublist prevIdent cs).subset hx

private theorem stripHostPass_sublist (cs : List Char) : (stripHostPass cs).Sublist cs := by
  unfold stripHostPass; split
  · exact (stripHostPassAux_sublist false _).cons ' '
  · exact stripHostPassAux_sublist false _

theorem stripHostPass_len_le (cs : List Char) : (stripHostPass cs).length ≤ cs.length :=
  (stripHostPass_sublist cs).length_le

theorem stripHostPass_len_lt_of_ne (cs : List Char) (hne : stripHostPass cs ≠ cs) :
    (stripHostPass cs).length < cs.length :=
  Nat.lt_of_le_of_ne (stripHostPass_len_le cs) fun heq => hne ((stripHostPass_sublist cs).eq_of_length heq)

theorem stripHostPass_sub (cs : List Char) : ∀ x ∈ stripHostPass cs, x ∈ cs :=
  fun _ hx => (stripHostPass_sublist cs).subset hx

theorem stripHostFix_fixed : ∀ (fuel : Nat) (cs : List Char),
    cs.length ≤ fuel → stripHostPass (stripHostFix fuel cs) = stripHostFix fuel cs
  | 0, [], _ => by simp [stripHostFix, stripHostPass, stripHostPassAux, stripHostPassAuxFuel]
  | 0, _ :: _, hle => by simp at hle
  | fuel + 1, cs, hle => by
    simp only [stripHostFix]
    by_cases heq : stripHostPass cs = cs
    · simp [heq]
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      have hlt := stripHostPass_len_lt_of_ne cs heq
      exact stripHostFix_fixed fuel (stripHostPass cs) (by omega)

theorem stripHostFix_of_fixed (cs : List Char) (hfix : stripHostPass cs = cs) :
    ∀ k, stripHostFix k cs = cs
  | 0 => rfl
  | k + 1 => by simp [stripHostFix, hfix]

theorem stripHostFix_sub : ∀ (k : Nat) (cs : List Char), ∀ x ∈ stripHostFix k cs, x ∈ cs
  | 0, _, _, hx => hx
  | k + 1, cs, x, hx => by
    simp only [stripHostFix] at hx; split at hx
    · exact hx
    · exact stripHostPass_sub cs x (stripHostFix_sub k (stripHostPass cs) x hx)

theorem stripHostAttrs_idempotent (s : String) :
    stripHostAttrs (stripHostAttrs s) = stripHostAttrs s := by
  unfold stripHostAttrs; simp only [String.toList_ofList]
  have hclean : ∀ c ∈ stripHostFix (normalizeWs s.toList).length (normalizeWs s.toList), c ≠ '\t' ∧ c ≠ '\r' :=
    fun c hc => by obtain ⟨orig, _, rfl⟩ := List.mem_map.mp (stripHostFix_sub _ _ c hc); exact normalizeWsChar_no_tab_cr orig
  rw [normalizeWs_of_clean _ hclean, stripHostFix_of_fixed _ (stripHostFix_fixed _ _ (Nat.le_refl _))]

theorem normalizeCpuIr_deterministic (ir1 ir2 : String) (p1 p2 e1 e2 : Bool)
    (hIr : ir1 = ir2) (hp : p1 = p2) (he : e1 = e2) :
    normalizeCpuIr ir1 p1 e1 = normalizeCpuIr ir2 p2 e2 := by
  subst hIr; subst hp; subst he; rfl

theorem typedPtr_zero (elemTy : String) :
    typedPtr elemTy 0 = s!"{elemTy.trimAscii.toString}*" := by
  simp [typedPtr]

end AIRLean.IR.CpuIrNorm
