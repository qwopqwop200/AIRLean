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
  unfold normalizeWsChar
  split <;> simp

theorem normalizeWsChar_no_tab_cr (c : Char) :
    normalizeWsChar c ≠ '\t' ∧ normalizeWsChar c ≠ '\r' := by
  unfold normalizeWsChar
  split <;> simp_all

theorem normalizeWs_of_clean (cs : List Char)
    (h : ∀ c ∈ cs, c ≠ '\t' ∧ c ≠ '\r') : normalizeWs cs = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hc := h c (by simp)
    have hrest : ∀ x ∈ rest, x ≠ '\t' ∧ x ≠ '\r' := fun x hx => h x (by simp [hx])
    simp only [normalizeWs, List.map_cons, normalizeWsChar]
    have h1 : (c == '\t' || c == '\r') = false := by
      cases htc : (c == '\t') <;> cases hrc : (c == '\r') <;> simp_all
    rw [h1]
    simp [normalizeWs] at ih
    simp [ih hrest]

theorem matchChars_sub : ∀ (pat cs rest : List Char),
    matchChars pat cs = some rest → ∀ x ∈ rest, x ∈ cs
  | [], cs, rest, h => by
    simp [matchChars] at h; subst h; intro x hx; exact hx
  | _ :: _, [], _, h => by
    simp [matchChars] at h
  | p :: ps, c :: cs, rest, h => by
    simp only [matchChars] at h
    split at h
    · intro x hx
      exact List.mem_cons_of_mem c (matchChars_sub ps cs rest h x hx)
    · cases h

theorem dropParenSpan_sub : ∀ (cs rest : List Char) (d : Nat),
    dropParenSpan cs d = some rest → ∀ x ∈ rest, x ∈ cs
  | [], _, _, h => by simp [dropParenSpan] at h
  | c :: cs, rest, d, h => by
    simp only [dropParenSpan] at h
    split at h
    · intro x hx; exact List.mem_cons_of_mem c (dropParenSpan_sub cs rest (d + 1) h x hx)
    · split at h
      · split at h
        · simp at h; subst h; intro x hx; exact List.mem_cons_of_mem c hx
        · intro x hx; exact List.mem_cons_of_mem c (dropParenSpan_sub cs rest (d - 1) h x hx)
      · intro x hx; exact List.mem_cons_of_mem c (dropParenSpan_sub cs rest d h x hx)

theorem dropDigits_sub : ∀ (cs : List Char), ∀ x ∈ dropDigits cs, x ∈ cs
  | [] => by simp [dropDigits]
  | c :: cs => by
    simp only [dropDigits]
    split
    · intro x hx; exact List.mem_cons_of_mem c (dropDigits_sub cs x hx)
    · intro x hx; exact hx

theorem matchParamAttr_sub : ∀ (nms : List String) (cs rest : List Char),
    matchParamAttr nms cs = some rest → ∀ x ∈ rest, x ∈ cs
  | [], _, _, h => by simp [matchParamAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchParamAttr at h
    cases hm : matchChars (nm.toList ++ ['(']) cs with
    | none =>
      rw [hm] at h; dsimp only at h
      exact matchParamAttr_sub nms cs rest h
    | some afterOpen =>
      rw [hm] at h; dsimp only at h
      cases hd : dropParenSpan afterOpen 1 with
      | none =>
        rw [hd] at h; dsimp only at h
        exact matchParamAttr_sub nms cs rest h
      | some r =>
        rw [hd] at h; dsimp only at h
        cases h
        intro x hx
        exact matchChars_sub _ cs afterOpen hm x (dropParenSpan_sub afterOpen rest 1 hd x hx)

theorem matchWordAttr_sub : ∀ (nms : List String) (cs rest : List Char),
    matchWordAttr nms cs = some rest → ∀ x ∈ rest, x ∈ cs
  | [], _, _, h => by simp [matchWordAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchWordAttr at h
    split at h
    · exact matchWordAttr_sub nms cs rest h
    · cases hm : matchChars nm.toList cs with
      | none =>
        rw [hm] at h; dsimp only at h
        exact matchWordAttr_sub nms cs rest h
      | some r =>
        rw [hm] at h; dsimp only at h
        split at h
        · cases h
          exact matchChars_sub nm.toList cs rest hm
        · exact matchWordAttr_sub nms cs rest h

theorem matchAlignAttr_sub (cs rest : List Char)
    (h : matchAlignAttr cs = some rest) : ∀ x ∈ rest, x ∈ cs := by
  unfold matchAlignAttr at h
  cases hm : matchChars ['a', 'l', 'i', 'g', 'n', ' '] cs with
  | none => rw [hm] at h; cases h
  | some xs =>
    rw [hm] at h
    cases xs with
    | nil => cases h
    | cons d ds =>
      dsimp at h
      split at h
      · split at h
        · cases h
          intro x hx
          exact matchChars_sub _ cs (d :: ds) hm x (List.mem_cons_of_mem d (dropDigits_sub ds x hx))
        · cases h
      · cases h

theorem matchGroupAttr_sub (cs rest : List Char)
    (h : matchGroupAttr cs = some rest) : ∀ x ∈ rest, x ∈ cs := by
  cases cs with
  | nil => simp [matchGroupAttr] at h
  | cons c cs' =>
    cases cs' with
    | nil => simp [matchGroupAttr] at h
    | cons d ds =>
      by_cases hc : c = '#'
      · subst hc
        simp only [matchGroupAttr] at h
        split at h
        · split at h
          · cases h
            intro x hx
            exact List.mem_cons_of_mem '#' (List.mem_cons_of_mem d (dropDigits_sub ds x hx))
          · cases h
        · cases h
      · unfold matchGroupAttr at h
        split at h
        · rename_i _ _ heq; cases heq; exact absurd rfl hc
        · cases h

theorem matchAlignOrGroupAttr_sub (cs rest : List Char)
    (h : matchAlignOrGroupAttr cs = some rest) : ∀ x ∈ rest, x ∈ cs := by
  unfold matchAlignOrGroupAttr at h
  cases h1 : matchAlignAttr cs with
  | some r => rw [h1] at h; cases h; exact matchAlignAttr_sub cs rest h1
  | none => rw [h1] at h; exact matchGroupAttr_sub cs rest h

theorem matchHostAttrAt_sub (cs rest : List Char)
    (h : matchHostAttrAt cs = some rest) : ∀ x ∈ rest, x ∈ cs := by
  unfold matchHostAttrAt at h
  cases h1 : matchParamAttr hostParamAttrNames cs with
  | some r =>
    rw [h1] at h; simp at h; subst h
    exact matchParamAttr_sub hostParamAttrNames cs r h1
  | none =>
    rw [h1] at h
    cases h2 : matchAlignOrGroupAttr cs with
    | some r =>
      rw [h2] at h; simp at h; subst h
      exact matchAlignOrGroupAttr_sub cs r h2
    | none =>
      rw [h2] at h
      exact matchWordAttr_sub hostAttrWordNames cs rest h

theorem stripHostPassAux_len_le (prevIdent : Bool) (cs : List Char) :
    (stripHostPassAux prevIdent cs).length ≤ cs.length := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs prevIdent with
  | ind n ih =>
    cases cs with
    | nil => simp [stripHostPassAux]
    | cons c rest =>
      rw [stripHostPassAux.eq_def]
      dsimp only
      split
      · cases rest with
        | nil => simp
        | cons c2 rest2 =>
          dsimp only
          have hlt : (c2 :: rest2).length < n := by simp at hn ⊢; omega
          have hih := ih (c2 :: rest2).length hlt false (c2 :: rest2) rfl
          split
          · simp at hn hih ⊢; omega
          · simp at hn hih ⊢; omega
      · split
        · split
          · rename_i after h
            have hlt : after.length < n := by
              have := matchHostAttrAt_len_lt (c :: rest) after h; omega
            have hih := ih after.length hlt false after rfl
            omega
          · have hlt : rest.length < n := by simp at hn ⊢; omega
            have hih := ih rest.length hlt (isIdentChar c) rest rfl
            simp; omega
        · have hlt : rest.length < n := by simp at hn ⊢; omega
          have hih := ih rest.length hlt (isIdentChar c) rest rfl
          simp; omega

theorem stripHostPassAux_eq_of_len_eq (prevIdent : Bool) (cs : List Char)
    (hlen : (stripHostPassAux prevIdent cs).length = cs.length) :
    stripHostPassAux prevIdent cs = cs := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs prevIdent with
  | ind n ih =>
    cases cs with
    | nil => simp [stripHostPassAux]
    | cons c rest =>
      rw [stripHostPassAux.eq_def] at hlen ⊢
      dsimp only at hlen ⊢
      split at hlen
      · rename_i hc
        have hceq : c = ' ' := eq_of_beq hc
        simp only [hc, ↓reduceIte]
        cases rest with
        | nil => simp at hlen
        | cons c2 rest2 =>
          dsimp only at hlen ⊢
          split at hlen
          · have hle := stripHostPassAux_len_le false (c2 :: rest2)
            simp at hle hlen; omega
          · rename_i hc2
            simp only [hc2]
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hlt : (c2 :: rest2).length < n := by simp at hn ⊢; omega
            rw [hceq]
            exact congrArg (' ' :: ·) (ih (c2 :: rest2).length hlt false (c2 :: rest2) hlen rfl)
      · rename_i hc
        rw [ite_eq_right (fun h => absurd h hc)]
        split at hlen
        · rename_i hp
          simp only [hp, ↓reduceIte]
          split at hlen
          · rename_i after h
            have hle := stripHostPassAux_len_le false after
            have hlt := matchHostAttrAt_len_lt (c :: rest) after h
            omega
          · rename_i h
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hlt : rest.length < n := by simp at hn ⊢; omega
            exact congrArg (c :: ·) (ih rest.length hlt (isIdentChar c) rest hlen rfl)
        · rename_i hp
          rw [ite_eq_right (fun h => absurd h hp)]
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hlt : rest.length < n := by simp at hn ⊢; omega
          exact congrArg (c :: ·) (ih rest.length hlt (isIdentChar c) rest hlen rfl)

theorem stripHostPassAux_sub (prevIdent : Bool) (cs : List Char) :
    ∀ x ∈ stripHostPassAux prevIdent cs, x ∈ cs := by
  induction hn : cs.length using Nat.strongRecOn generalizing cs prevIdent with
  | ind n ih =>
    cases cs with
    | nil => simp [stripHostPassAux]
    | cons c rest =>
      rw [stripHostPassAux.eq_def]
      dsimp only
      split
      · rename_i hc
        have hceq : c = ' ' := eq_of_beq hc
        cases rest with
        | nil => simp
        | cons c2 rest2 =>
          dsimp only
          have hlt : (c2 :: rest2).length < n := by simp at hn ⊢; omega
          split
          · intro x hx
            exact List.mem_cons_of_mem c (ih (c2 :: rest2).length hlt false (c2 :: rest2) rfl x hx)
          · intro x hx
            cases List.mem_cons.mp hx with
            | inl heq => subst heq; rw [hceq]; exact List.mem_cons_self
            | inr hmem =>
              exact List.mem_cons_of_mem c (ih (c2 :: rest2).length hlt false (c2 :: rest2) rfl x hmem)
      · split
        · split
          · rename_i after h
            intro x hx
            have hlt : after.length < n := by
              have := matchHostAttrAt_len_lt (c :: rest) after h; omega
            exact matchHostAttrAt_sub (c :: rest) after h x (ih after.length hlt false after rfl x hx)
          · intro x hx
            cases List.mem_cons.mp hx with
            | inl heq => subst heq; exact List.mem_cons_self
            | inr hmem =>
              have hlt : rest.length < n := by simp at hn ⊢; omega
              exact List.mem_cons_of_mem c (ih rest.length hlt (isIdentChar c) rest rfl x hmem)
        · intro x hx
          cases List.mem_cons.mp hx with
          | inl heq => subst heq; exact List.mem_cons_self
          | inr hmem =>
            have hlt : rest.length < n := by simp at hn ⊢; omega
            exact List.mem_cons_of_mem c (ih rest.length hlt (isIdentChar c) rest rfl x hmem)

theorem stripHostPass_len_le (cs : List Char) : (stripHostPass cs).length ≤ cs.length := by
  cases cs with
  | nil => simp [stripHostPass, stripHostPassAux]
  | cons c rest =>
    by_cases hsp : c = ' '
    · subst hsp
      simp only [stripHostPass]
      have := stripHostPassAux_len_le false rest
      simp; omega
    · simp only [stripHostPass]
      split
      · rename_i r heq; cases heq; exact absurd rfl hsp
      · exact stripHostPassAux_len_le false (c :: rest)

theorem stripHostPass_len_lt_of_ne (cs : List Char) (hne : stripHostPass cs ≠ cs) :
    (stripHostPass cs).length < cs.length := by
  rcases Nat.lt_or_eq_of_le (stripHostPass_len_le cs) with hlt | heq
  · exact hlt
  · exfalso; apply hne
    cases cs with
    | nil => simp [stripHostPass, stripHostPassAux]
    | cons c rest =>
      by_cases hsp : c = ' '
      · subst hsp
        simp only [stripHostPass] at heq
        have := stripHostPassAux_len_le false rest
        simp at heq; omega
      · simp only [stripHostPass] at heq ⊢
        split at heq
        · rename_i r heq'; cases heq'; exact absurd rfl hsp
        · exact stripHostPassAux_eq_of_len_eq false (c :: rest) heq

theorem stripHostPass_sub (cs : List Char) : ∀ x ∈ stripHostPass cs, x ∈ cs := by
  cases cs with
  | nil => simp [stripHostPass, stripHostPassAux]
  | cons c rest =>
    by_cases hsp : c = ' '
    · subst hsp
      simp only [stripHostPass]
      intro x hx
      exact List.mem_cons_of_mem ' ' (stripHostPassAux_sub false rest x hx)
    · simp only [stripHostPass]
      split
      · rename_i r heq; cases heq; exact absurd rfl hsp
      · exact stripHostPassAux_sub false (c :: rest)

theorem stripHostFix_fixed : ∀ (fuel : Nat) (cs : List Char),
    cs.length ≤ fuel → stripHostPass (stripHostFix fuel cs) = stripHostFix fuel cs
  | 0, cs, hle => by
    cases cs with
    | nil => simp [stripHostFix, stripHostPass, stripHostPassAux]
    | cons _ _ => simp at hle
  | fuel + 1, cs, hle => by
    simp only [stripHostFix]
    by_cases heq : stripHostPass cs = cs
    · simp [heq]
    · have hbeq : (stripHostPass cs == cs) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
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
      c ≠ '\t' ∧ c ≠ '\r' := by
    intro c hc
    have hmem := stripHostFix_sub (normalizeWs s.toList).length (normalizeWs s.toList) c hc
    simp only [normalizeWs, List.mem_map] at hmem
    rcases hmem with ⟨orig, _, rfl⟩
    exact normalizeWsChar_no_tab_cr orig
  have hws : normalizeWs (stripHostFix (normalizeWs s.toList).length (normalizeWs s.toList)) =
      stripHostFix (normalizeWs s.toList).length (normalizeWs s.toList) :=
    normalizeWs_of_clean _ hclean
  rw [hws]
  have hfix : stripHostPass (stripHostFix (normalizeWs s.toList).length (normalizeWs s.toList)) =
      stripHostFix (normalizeWs s.toList).length (normalizeWs s.toList) :=
    stripHostFix_fixed (normalizeWs s.toList).length (normalizeWs s.toList) (Nat.le_refl _)
  rw [stripHostFix_of_fixed _ hfix]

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
