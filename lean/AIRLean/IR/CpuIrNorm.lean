import AIRLean.IR.CpuIrNormDefs

/-!
# Pure Lean 4 CPU LLVM-IR (15–20 opaque-`ptr`) → AIRLean LLVM 14 Typed-Pointer Normalizer

Pure-Lean counterpart of `airlean/air/cpu_ir.py`:
- Strips host-only target triple, datalayout, metadata declarations, and function/parameter
  attributes (`dso_local`, `noundef`, `nocapture`, `nofree`, `nosync`, `willreturn`,
  `memory(...)`, `align N`, `#N`, etc.) via an idempotent fixed-point pass (`stripHostAttrs`).
- Infers typed pointer element types & address spaces from `alloca`, `getelementptr`,
  `load`, and `store` instructions across 4 fixed-point passes (`inferPtrTypes`).
- Rewrites opaque `ptr` function parameters and instruction operands into LLVM 14 typed
  pointers (`<elemTy>*` or `<elemTy> addrspace(1)*`), optionally emits `!air.kernel`
  metadata, and validates the resulting module via `AIRLean.IR.Parse.parseModule`.

All definitions are total (zero `sorry`, zero `partial def`).

## Headline Theorems
* `stripHostAttrs_idempotent`: applying `stripHostAttrs` twice equals applying it once.
* `normalizeCpuIr_deterministic`: `normalizeCpuIr` is a pure deterministic function of its inputs.
-/

namespace AIRLean.IR.CpuIrNorm

/-! ## Host Attribute Stripping Soundness & Idempotence -/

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
    have hih := ih fun x hx => h x (List.mem_cons_of_mem c hx)
    simp only [normalizeWs] at hih ⊢
    simp [normalizeWsChar, beq_false_of_ne ht, beq_false_of_ne hr, hih]

private theorem matchChars_sublist : ∀ (pat cs rest : List Char),
    matchChars pat cs = some rest → rest.Sublist cs
  | [], _, _, h => by simp [matchChars] at h; exact h ▸ List.Sublist.refl _
  | _ :: _, [], _, h => by simp [matchChars] at h
  | _ :: ps, c :: cs, rest, h => by
    simp only [matchChars] at h
    split at h
    · exact (matchChars_sublist ps cs rest h).cons c
    · cases h

private theorem dropParenSpan_sublist : ∀ (cs rest : List Char) (d : Nat),
    dropParenSpan cs d = some rest → rest.Sublist cs
  | [], _, _, h => by simp [dropParenSpan] at h
  | c :: cs, rest, d, h => by
    simp only [dropParenSpan] at h
    split at h
    · exact (dropParenSpan_sublist cs rest (d + 1) h).cons c
    · split at h
      · split at h
        · simp at h; subst h; exact (List.Sublist.refl cs).cons c
        · exact (dropParenSpan_sublist cs rest (d - 1) h).cons c
      · exact (dropParenSpan_sublist cs rest d h).cons c

private theorem dropDigits_sublist : ∀ (cs : List Char), (dropDigits cs).Sublist cs
  | [] => .slnil
  | c :: cs => by
    simp only [dropDigits]; split
    · exact (dropDigits_sublist cs).cons c
    · exact List.Sublist.refl _

private theorem matchParamAttr_sublist : ∀ (nms : List String) (cs rest : List Char),
    matchParamAttr nms cs = some rest → rest.Sublist cs
  | [], _, _, h => by simp [matchParamAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchParamAttr at h
    cases hm : matchChars (nm.toList ++ ['(']) cs with
    | none => simp only [hm] at h; exact matchParamAttr_sublist nms cs rest h
    | some afterOpen =>
      simp only [hm] at h
      cases hd : dropParenSpan afterOpen 1 with
      | none => simp only [hd] at h; exact matchParamAttr_sublist nms cs rest h
      | some r =>
        simp only [hd, Option.some.injEq] at h; subst h
        exact (dropParenSpan_sublist afterOpen r 1 hd).trans (matchChars_sublist _ cs afterOpen hm)

private theorem matchWordAttr_sublist : ∀ (nms : List String) (cs rest : List Char),
    matchWordAttr nms cs = some rest → rest.Sublist cs
  | [], _, _, h => by simp [matchWordAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchWordAttr at h
    split at h
    · exact matchWordAttr_sublist nms cs rest h
    · cases hm : matchChars nm.toList cs with
      | none => simp only [hm] at h; exact matchWordAttr_sublist nms cs rest h
      | some r =>
        simp only [hm] at h; split at h
        · cases h; exact matchChars_sublist nm.toList cs rest hm
        · exact matchWordAttr_sublist nms cs rest h

private theorem matchAlignAttr_sublist (cs rest : List Char)
    (h : matchAlignAttr cs = some rest) : rest.Sublist cs := by
  unfold matchAlignAttr at h
  cases hm : matchChars ['a', 'l', 'i', 'g', 'n', ' '] cs with
  | none => simp [hm] at h
  | some xs =>
    simp only [hm] at h
    cases xs with
    | nil => cases h
    | cons d ds =>
      dsimp at h; split at h
      · split at h
        · cases h; exact ((dropDigits_sublist ds).cons d).trans (matchChars_sublist _ cs _ hm)
        · cases h
      · cases h

private theorem matchGroupAttr_sublist (cs rest : List Char)
    (h : matchGroupAttr cs = some rest) : rest.Sublist cs := by
  cases cs with
  | nil => simp [matchGroupAttr] at h
  | cons c cs' =>
    cases cs' with
    | nil => simp [matchGroupAttr] at h
    | cons d ds =>
      unfold matchGroupAttr at h
      split at h
      · rename_i _ _ heq; cases heq
        split at h
        · dsimp only at h; split at h
          · cases h; exact ((dropDigits_sublist ds).cons d).cons '#'
          · cases h
        · cases h
      · cases h

private theorem matchAlignOrGroupAttr_sublist (cs rest : List Char)
    (h : matchAlignOrGroupAttr cs = some rest) : rest.Sublist cs := by
  unfold matchAlignOrGroupAttr at h
  cases h1 : matchAlignAttr cs with
  | some r => simp only [h1, Option.some.injEq] at h; exact h ▸ matchAlignAttr_sublist cs r h1
  | none => simp only [h1] at h; exact matchGroupAttr_sublist cs rest h

private theorem matchHostAttrAt_sublist (cs rest : List Char)
    (h : matchHostAttrAt cs = some rest) : rest.Sublist cs := by
  unfold matchHostAttrAt at h
  cases h1 : matchParamAttr hostParamAttrNames cs with
  | some r => simp only [h1, Option.some.injEq] at h; exact h ▸ matchParamAttr_sublist _ cs r h1
  | none =>
    simp only [h1] at h
    cases h2 : matchAlignOrGroupAttr cs with
    | some r => simp only [h2, Option.some.injEq] at h; exact h ▸ matchAlignOrGroupAttr_sublist cs r h2
    | none => simp only [h2] at h; exact matchWordAttr_sublist _ cs rest h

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

private theorem stripHostPassAux_sublist (prevIdent : Bool) (cs : List Char) :
    (stripHostPassAux prevIdent cs).Sublist cs := by
  fun_induction stripHostPassAux prevIdent cs with
  | case1 => exact .slnil
  | case2 => exact List.nil_sublist _
  | case3 => exact ‹List.Sublist _ _›.cons _
  | case4 => exact (eq_of_beq ‹_ == ' '›) ▸ ‹List.Sublist _ _›.cons_cons ' '
  | case5 => exact ‹List.Sublist _ _›.trans (matchHostAttrAt_sublist _ _ ‹_›)
  | case6 => exact ‹List.Sublist _ _›.cons_cons _
  | case7 => exact ‹List.Sublist _ _›.cons_cons _

theorem stripHostPassAux_len_le (prevIdent : Bool) (cs : List Char) :
    (stripHostPassAux prevIdent cs).length ≤ cs.length :=
  (stripHostPassAux_sublist prevIdent cs).length_le

theorem stripHostPassAux_eq_of_len_eq (prevIdent : Bool) (cs : List Char)
    (hlen : (stripHostPassAux prevIdent cs).length = cs.length) :
    stripHostPassAux prevIdent cs = cs :=
  (stripHostPassAux_sublist prevIdent cs).eq_of_length hlen

theorem stripHostPassAux_sub (prevIdent : Bool) (cs : List Char) :
    ∀ x ∈ stripHostPassAux prevIdent cs, x ∈ cs :=
  fun _ hx => (stripHostPassAux_sublist prevIdent cs).subset hx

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
  | 0, [], _ => by simp [stripHostFix, stripHostPass, stripHostPassAux]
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
    simp only [stripHostFix] at hx
    split at hx
    · exact hx
    · exact stripHostPass_sub cs x (stripHostFix_sub k (stripHostPass cs) x hx)

/-- Headline theorem: `stripHostAttrs` is strictly idempotent on all strings. -/
theorem stripHostAttrs_idempotent (s : String) :
    stripHostAttrs (stripHostAttrs s) = stripHostAttrs s := by
  unfold stripHostAttrs
  simp only [String.toList_ofList]
  have hclean : ∀ c ∈ stripHostFix (normalizeWs s.toList).length (normalizeWs s.toList),
      c ≠ '\t' ∧ c ≠ '\r' := fun c hc => by
    obtain ⟨orig, _, rfl⟩ := List.mem_map.mp (stripHostFix_sub _ _ c hc)
    exact normalizeWsChar_no_tab_cr orig
  rw [normalizeWs_of_clean _ hclean,
    stripHostFix_of_fixed _ (stripHostFix_fixed _ _ (Nat.le_refl _))]

/-! ## Headline Determinism & Sanity Theorems -/

/-- Headline theorem: `normalizeCpuIr` is deterministic (identical inputs always produce
identical normalized IR, function list, and parse validation result). -/
theorem normalizeCpuIr_deterministic (ir1 ir2 : String) (p1 p2 e1 e2 : Bool)
    (hIr : ir1 = ir2) (hp : p1 = p2) (he : e1 = e2) :
    normalizeCpuIr ir1 p1 e1 = normalizeCpuIr ir2 p2 e2 := by
  subst hIr; subst hp; subst he; rfl

/-- `typedPtr` formats address space 0 without an `addrspace(...)` qualifier. -/
theorem typedPtr_zero (elemTy : String) :
    typedPtr elemTy 0 = s!"{elemTy.trimAscii.toString}*" := by
  simp [typedPtr]

end AIRLean.IR.CpuIrNorm
