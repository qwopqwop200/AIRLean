import Lean.Data.Json
import AIRLean.IR.Parse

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

open Lean

/-! ## Host Attribute Stripping (Idempotent by Length-Decreasing Sublist Pass) -/

/-- Normalize tabs and carriage returns into ASCII spaces. -/
def normalizeWsChar (c : Char) : Char :=
  if c == '\t' || c == '\r' then ' ' else c

def normalizeWs (cs : List Char) : List Char :=
  cs.map normalizeWsChar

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

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.'

def isDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Match an exact character prefix, returning the suffix on success. -/
def matchChars : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then matchChars ps cs else none

theorem matchChars_len_le : ∀ (pat cs rest : List Char),
    matchChars pat cs = some rest → rest.length + pat.length = cs.length
  | [], cs, rest, h => by
    simp [matchChars] at h; subst h; simp
  | _ :: _, [], _, h => by
    simp [matchChars] at h
  | p :: ps, c :: cs, rest, h => by
    simp only [matchChars] at h
    split at h
    · have ih := matchChars_len_le ps cs rest h
      simp; omega
    · cases h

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

/-- Drop characters up to and including the matching `)` for paren `depth`. -/
def dropParenSpan : List Char → Nat → Option (List Char)
  | [], _ => none
  | c :: cs, depth =>
    if c == '(' then dropParenSpan cs (depth + 1)
    else if c == ')' then
      if depth ≤ 1 then some cs else dropParenSpan cs (depth - 1)
    else dropParenSpan cs depth

theorem dropParenSpan_len_lt : ∀ (cs rest : List Char) (d : Nat),
    dropParenSpan cs d = some rest → rest.length < cs.length
  | [], _, _, h => by simp [dropParenSpan] at h
  | c :: cs, rest, d, h => by
    simp only [dropParenSpan] at h
    split at h
    · have ih := dropParenSpan_len_lt cs rest (d + 1) h; simp; omega
    · split at h
      · split at h
        · simp at h; subst h; simp
        · have ih := dropParenSpan_len_lt cs rest (d - 1) h; simp; omega
      · have ih := dropParenSpan_len_lt cs rest d h; simp; omega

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

/-- Consume one or more ASCII digits. -/
def dropDigits : List Char → List Char
  | [] => []
  | c :: cs => if isDigitChar c then dropDigits cs else c :: cs

theorem dropDigits_len_le : ∀ (cs : List Char), (dropDigits cs).length ≤ cs.length
  | [] => by simp [dropDigits]
  | c :: cs => by
    simp only [dropDigits]
    split
    · have := dropDigits_len_le cs; simp; omega
    · simp

theorem dropDigits_sub : ∀ (cs : List Char), ∀ x ∈ dropDigits cs, x ∈ cs
  | [] => by simp [dropDigits]
  | c :: cs => by
    simp only [dropDigits]
    split
    · intro x hx; exact List.mem_cons_of_mem c (dropDigits_sub cs x hx)
    · intro x hx; exact hx

def nextIsBoundary : List Char → Bool
  | [] => true
  | c :: _ => !isIdentChar c

def hostParamAttrNames : List String :=
  ["dereferenceable_or_null", "dereferenceable", "alignstack", "align",
   "captures", "initializes", "range", "memory"]

def hostAttrWordNames : List String :=
  ["dso_local", "noundef", "nocapture", "nonnull", "readonly", "writeonly",
   "readnone", "noalias", "nofree", "nosync", "willreturn", "signext",
   "zeroext", "inreg", "returned", "immarg", "byval", "sret", "nest",
   "swiftself", "swifterror", "writable", "dead_on_unwind", "dead_on_return"]

/-- Try matching any parameterized host attribute `name(...)` from `names`. -/
def matchParamAttr : List String → List Char → Option (List Char)
  | [], _ => none
  | nm :: nms, cs =>
    match matchChars (nm.toList ++ ['(']) cs with
    | some afterOpen =>
      match dropParenSpan afterOpen 1 with
      | some rest => some rest
      | none => matchParamAttr nms cs
    | none => matchParamAttr nms cs

theorem matchParamAttr_len_lt : ∀ (nms : List String) (cs rest : List Char),
    matchParamAttr nms cs = some rest → rest.length < cs.length
  | [], _, _, h => by simp [matchParamAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchParamAttr at h
    cases hm : matchChars (nm.toList ++ ['(']) cs with
    | none =>
      rw [hm] at h; dsimp only at h
      exact matchParamAttr_len_lt nms cs rest h
    | some afterOpen =>
      rw [hm] at h; dsimp only at h
      cases hd : dropParenSpan afterOpen 1 with
      | none =>
        rw [hd] at h; dsimp only at h
        exact matchParamAttr_len_lt nms cs rest h
      | some r =>
        rw [hd] at h; dsimp only at h
        cases h
        have h1 := matchChars_len_le (nm.toList ++ ['(']) cs afterOpen hm
        have h2 := dropParenSpan_len_lt afterOpen rest 1 hd
        simp at h1; omega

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

/-- Try matching a standalone host attribute word at a word boundary. -/
def matchWordAttr : List String → List Char → Option (List Char)
  | [], _ => none
  | nm :: nms, cs =>
    if nm.isEmpty then matchWordAttr nms cs
    else
      match matchChars nm.toList cs with
      | some rest =>
        if nextIsBoundary rest then some rest else matchWordAttr nms cs
      | none => matchWordAttr nms cs

theorem matchWordAttr_len_lt : ∀ (nms : List String) (cs rest : List Char),
    matchWordAttr nms cs = some rest → rest.length < cs.length
  | [], _, _, h => by simp [matchWordAttr] at h
  | nm :: nms, cs, rest, h => by
    unfold matchWordAttr at h
    split at h
    · exact matchWordAttr_len_lt nms cs rest h
    · rename_i hne
      cases hm : matchChars nm.toList cs with
      | none =>
        rw [hm] at h; dsimp only at h
        exact matchWordAttr_len_lt nms cs rest h
      | some r =>
        rw [hm] at h; dsimp only at h
        split at h
        · cases h
          have h1 := matchChars_len_le nm.toList cs rest hm
          have hpos : 0 < nm.toList.length := by
            cases htl : nm.toList with
            | nil =>
              exfalso; apply hne
              have : nm = "" := by
                have h2 : String.ofList nm.toList = nm := String.ofList_toList
                rw [htl] at h2; simpa using h2.symm
              subst this; rfl
            | cons _ _ => simp
          omega
        · exact matchWordAttr_len_lt nms cs rest h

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

/-- Try matching `align <digits>` or `#<digits>`. -/
def matchAlignAttr (cs : List Char) : Option (List Char) :=
  match matchChars ['a', 'l', 'i', 'g', 'n', ' '] cs with
  | some (d :: ds) =>
    if isDigitChar d then
      let rest := dropDigits ds
      if nextIsBoundary rest then some rest else none
    else none
  | _ => none

def matchGroupAttr : List Char → Option (List Char)
  | '#' :: d :: ds =>
    if isDigitChar d then
      let rest := dropDigits ds
      if nextIsBoundary rest then some rest else none
    else none
  | _ => none

def matchAlignOrGroupAttr (cs : List Char) : Option (List Char) :=
  match matchAlignAttr cs with
  | some r => some r
  | none => matchGroupAttr cs

theorem matchAlignAttr_len_lt (cs rest : List Char)
    (h : matchAlignAttr cs = some rest) : rest.length < cs.length := by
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
          have h1 := matchChars_len_le ['a', 'l', 'i', 'g', 'n', ' '] cs (d :: ds) hm
          have h2 := dropDigits_len_le ds
          simp at h1; omega
        · cases h
      · cases h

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

theorem matchGroupAttr_len_lt (cs rest : List Char)
    (h : matchGroupAttr cs = some rest) : rest.length < cs.length := by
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
            have h2 := dropDigits_len_le ds
            simp; omega
          · cases h
        · cases h
      · unfold matchGroupAttr at h
        split at h
        · rename_i _ _ heq; cases heq; exact absurd rfl hc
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

theorem matchAlignOrGroupAttr_len_lt (cs rest : List Char)
    (h : matchAlignOrGroupAttr cs = some rest) : rest.length < cs.length := by
  unfold matchAlignOrGroupAttr at h
  cases h1 : matchAlignAttr cs with
  | some r => rw [h1] at h; cases h; exact matchAlignAttr_len_lt cs rest h1
  | none => rw [h1] at h; exact matchGroupAttr_len_lt cs rest h

theorem matchAlignOrGroupAttr_sub (cs rest : List Char)
    (h : matchAlignOrGroupAttr cs = some rest) : ∀ x ∈ rest, x ∈ cs := by
  unfold matchAlignOrGroupAttr at h
  cases h1 : matchAlignAttr cs with
  | some r => rw [h1] at h; cases h; exact matchAlignAttr_sub cs rest h1
  | none => rw [h1] at h; exact matchGroupAttr_sub cs rest h

/-- Match any host-only attribute at the head of `cs`. -/
def matchHostAttrAt (cs : List Char) : Option (List Char) :=
  match matchParamAttr hostParamAttrNames cs with
  | some r => some r
  | none =>
    match matchAlignOrGroupAttr cs with
    | some r => some r
    | none => matchWordAttr hostAttrWordNames cs

theorem matchHostAttrAt_len_lt (cs rest : List Char)
    (h : matchHostAttrAt cs = some rest) : rest.length < cs.length := by
  unfold matchHostAttrAt at h
  cases h1 : matchParamAttr hostParamAttrNames cs with
  | some r =>
    rw [h1] at h; simp at h; subst h
    exact matchParamAttr_len_lt hostParamAttrNames cs r h1
  | none =>
    rw [h1] at h
    cases h2 : matchAlignOrGroupAttr cs with
    | some r =>
      rw [h2] at h; simp at h; subst h
      exact matchAlignOrGroupAttr_len_lt cs r h2
    | none =>
      rw [h2] at h
      exact matchWordAttr_len_lt hostAttrWordNames cs rest h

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

/-- Single character-dropping pass that removes host attributes, collapses redundant spaces,
and trims spaces before `,` or `)` and at the end. Strictly decreases length whenever it edits. -/
def stripHostPassAux (prevIdent : Bool) (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | c :: rest =>
    if c == ' ' then
      match rest with
      | [] => []
      | c2 :: rest2 =>
        if c2 == ' ' || c2 == ',' || c2 == ')' then
          stripHostPassAux false (c2 :: rest2)
        else
          ' ' :: stripHostPassAux false (c2 :: rest2)
    else if !prevIdent then
      match h : matchHostAttrAt (c :: rest) with
      | some after =>
        have _ : after.length < (c :: rest).length := matchHostAttrAt_len_lt (c :: rest) after h
        stripHostPassAux false after
      | none => c :: stripHostPassAux (isIdentChar c) rest
    else
      c :: stripHostPassAux (isIdentChar c) rest
termination_by cs.length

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

/-- Drop leading space then run `stripHostPassAux`. -/
def stripHostPass (cs : List Char) : List Char :=
  match cs with
  | ' ' :: rest => stripHostPassAux false rest
  | _ => stripHostPassAux false cs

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

/-- Iterate `stripHostPass` until reaching a fixed point (guaranteed within `cs.length` steps). -/
def stripHostFix : Nat → List Char → List Char
  | 0, cs => cs
  | fuel + 1, cs =>
    let cs' := stripHostPass cs
    if cs' == cs then cs else stripHostFix fuel cs'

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

/-- Strip host-only LLVM attributes (`dso_local`, `noundef`, `nocapture`, `nofree`, `nosync`,
`willreturn`, `memory(...)`, `align N`, `#N`, etc.) and normalize spacing. -/
def stripHostAttrs (s : String) : String :=
  let ws := normalizeWs s.toList
  String.ofList (stripHostFix ws.length ws)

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

/-! ## LLVM 15–20 Opaque-`ptr` CPU IR Parsing, Pointer Inference & Rewriting -/

structure NormalizedFunction where
  name : String
  retType : String
  params : List (String × String)
  irText : String
  deriving Repr, BEq, DecidableEq

structure NormalizedModule where
  irText : String
  functions : List NormalizedFunction
  valid : Bool
  parseError : Option String := none
  deriving Repr, BEq, DecidableEq

def skipPrefixes : List String :=
  ["source_filename", "target datalayout", "target triple", "attributes #", "!", ";", "declare "]

def shouldSkipLine (line : String) : Bool :=
  let s := line.trimAscii.toString
  s.isEmpty || skipPrefixes.any (fun p => s.startsWith p)

def linkageQualifiers : List String :=
  ["dso_local", "internal", "private", "weak", "weak_odr", "linkonce", "linkonce_odr",
   "external", "hidden", "protected", "local_unnamed_addr", "unnamed_addr",
   "ccc", "fastcc", "swiftcc", "noundef", "zeroext", "signext", "inreg", "noalias", "nonnull"]

def instFlags : List String :=
  ["disjoint", "nneg", "samesign"]

/-- Split a string on top-level commas (outside `()[]{}<>`). -/
def splitTopCommas (text : String) : List String :=
  let rec go : List Char → Nat → List Char → List String → List String
    | [], _, cur, acc =>
      let piece := (String.ofList cur.reverse).trimAscii.toString
      let acc' := if piece.isEmpty then acc else piece :: acc
      acc'.reverse
    | c :: cs, depth, cur, acc =>
      if c == ',' && depth == 0 then
        let piece := (String.ofList cur.reverse).trimAscii.toString
        let acc' := if piece.isEmpty then acc else piece :: acc
        go cs 0 [] acc'
      else
        let depth' :=
          if c == '(' || c == '[' || c == '{' || c == '<' then depth + 1
          else if c == ')' || c == ']' || c == '}' || c == '>' then depth - 1
          else depth
        go cs depth' (c :: cur) acc
  go text.toList 0 [] []

/-- Strip `; ...` comments and trailing `, !tag !id` metadata from an IR line. -/
def stripMeta (line : String) : String :=
  let noComment := (line.splitOn ";").headD ""
  let parts := splitTopCommas noComment
  let kept := parts.filter fun p =>
    let t := p.trimAscii.toString
    !(t.startsWith "!")
  (", ".intercalate kept).trimAsciiEnd.toString

/-- Strip instruction-level LLVM 15–20 flags (`disjoint`, `nneg`, `samesign`) and `#N` refs. -/
def stripInstFlags (line : String) : String :=
  let toks := (line.splitOn " ").filter (!·.isEmpty)
  let kept := toks.filter fun t =>
    !(instFlags.contains t) && !(t.startsWith "#" && t.length > 1 && (t.drop 1).toString.all isDigitChar)
  " ".intercalate kept

def typedPtr (elemTy : String) (addrspace : Nat) : String :=
  let e := elemTy.trimAscii.toString
  if addrspace == 0 then s!"{e}*" else s!"{e} addrspace({addrspace})*"

/-- Clean a single parameter declaration into `(type, name)`. -/
def cleanParam (paramStr : String) : String × String :=
  let s := stripHostAttrs paramStr
  let toks := (s.splitOn " ").filter (!·.isEmpty)
  match toks.reverse with
  | nm :: revTy =>
    if nm.startsWith "%" then
      (" ".intercalate revTy.reverse, nm)
    else (s, "")
  | [] => ("", "")

/-- Parse `define ... <retTy> @<name>(<params>) ... {`. -/
def parseDefineHeader (line : String) : Option (String × String × List (String × String)) := do
  let s := line.trimAscii.toString
  guard (s.startsWith "define ")
  let afterDef := (s.drop 7).toString.trimAscii.toString
  let splitAt := afterDef.splitOn "@"
  match splitAt with
  | retPart :: rest =>
    let afterAt := "@".intercalate rest
    let parenSplit := afterAt.splitOn "("
    match parenSplit with
    | fnRaw :: afterOpenList =>
      let afterOpen := "(".intercalate afterOpenList
      -- find matching closing paren for param list
      let rec takeParams : List Char → Nat → List Char → Option String
        | [], _, _ => none
        | c :: cs, depth, acc =>
          if c == ')' && depth == 0 then some (String.ofList acc.reverse)
          else
            let d' := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
            takeParams cs d' (c :: acc)
      let paramsStr ← takeParams afterOpen.toList 0 []
      let retClean := stripHostAttrs retPart
      let retToks := (retClean.splitOn " ").filter fun t =>
        !t.isEmpty && !(linkageQualifiers.contains t)
      let retTy := " ".intercalate retToks
      let fnName := fnRaw.trimAscii.toString.replace "\"" ""
      guard (!retTy.isEmpty && !fnName.isEmpty)
      let params := (splitTopCommas paramsStr).map cleanParam
      pure (retTy, fnName, params)
    | _ => none
  | _ => none

/-- Split `%dst = rhs` into `(some "%dst", rhs)` or `(none, trimmed)`. -/
def splitAssign (line : String) : Option String × String :=
  let s := line.trimAscii.toString
  if s.startsWith "%" then
    match s.splitOn "=" with
    | lhs :: rhs :: rest =>
      let l := lhs.trimAscii.toString
      if !l.contains ' ' then
        (some l, ("=".intercalate (rhs :: rest)).trimAscii.toString)
      else (none, s)
    | _ => (none, s)
  else (none, s)

/-- Parse `<pty> <ptr>` from a comma-delimited operand like `ptr %a` or `float* %a`. -/
def parsePtrOperand (opStr : String) : Option (String × String) :=
  let toks := (opStr.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  match toks.reverse with
  | ptr :: revPty =>
    let pty := " ".intercalate revPty.reverse
    if !pty.isEmpty && (pty == "ptr" || pty.endsWith "*") then
      some (pty, ptr)
    else none
  | _ => none

structure GepParsed where
  dst : Option String
  inbounds : Bool
  ty : String
  pty : String
  base : String
  idxs : String
  deriving Repr, BEq

def parseGep (line : String) : Option GepParsed := do
  let (dst, rhs) := splitAssign line
  guard (rhs.startsWith "getelementptr ")
  let after := (rhs.drop 14).toString.trimAscii.toString
  let parts := splitTopCommas after
  match parts with
  | first :: second :: rest =>
    let fToks := (first.splitOn " ").filter (!·.isEmpty)
    let inb := fToks.contains "inbounds"
    let tyToks := fToks.filter fun t => t != "inbounds" && t != "nuw" && t != "nsw"
    let ty := " ".intercalate tyToks
    let (pty, base) ← parsePtrOperand second
    let idxs := if rest.isEmpty then "" else ", " ++ ", ".intercalate rest
    guard (!ty.isEmpty)
    pure { dst, inbounds := inb, ty, pty, base, idxs }
  | _ => none

structure LoadParsed where
  dst : String
  volatile : Bool
  ty : String
  pty : String
  ptr : String
  rest : String
  deriving Repr, BEq

def parseLoad (line : String) : Option LoadParsed := do
  let (some dst, rhs) := splitAssign line | none
  guard (rhs.startsWith "load ")
  let after := (rhs.drop 5).toString.trimAscii.toString
  let (vol, afterVol) :=
    if after.startsWith "volatile " then (true, (after.drop 9).toString.trimAscii.toString)
    else (false, after)
  let parts := splitTopCommas afterVol
  match parts with
  | tyPart :: ptrPart :: tail =>
    let ty := tyPart.trimAscii.toString
    let (pty, ptr) ← parsePtrOperand ptrPart
    let restStr := if tail.isEmpty then "" else ", " ++ ", ".intercalate tail
    guard (!ty.isEmpty)
    pure { dst, volatile := vol, ty, pty, ptr, rest := restStr }
  | _ => none

structure StoreParsed where
  volatile : Bool
  ty : String
  val : String
  pty : String
  ptr : String
  rest : String
  deriving Repr, BEq

def parseStore (line : String) : Option StoreParsed := do
  let s := line.trimAscii.toString
  guard (s.startsWith "store ")
  let after := (s.drop 6).toString.trimAscii.toString
  let (vol, afterVol) :=
    if after.startsWith "volatile " then (true, (after.drop 9).toString.trimAscii.toString)
    else (false, after)
  let parts := splitTopCommas afterVol
  match parts with
  | valPart :: ptrPart :: tail =>
    let vToks := (valPart.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    match vToks.reverse with
    | val :: revTy =>
      let ty := " ".intercalate revTy.reverse
      let (pty, ptr) ← parsePtrOperand ptrPart
      let restStr := if tail.isEmpty then "" else ", " ++ ", ".intercalate tail
      guard (!ty.isEmpty)
      pure { volatile := vol, ty, val, pty, ptr, rest := restStr }
    | _ => none
  | _ => none

def parseAlloca (line : String) : Option (String × String) := do
  let (some dst, rhs) := splitAssign line | none
  guard (rhs.startsWith "alloca ")
  let after := (rhs.drop 7).toString.trimAscii.toString
  let ty := ((splitTopCommas after).headD "").trimAscii.toString
  guard (!ty.isEmpty)
  pure (dst, ty)

abbrev PtrEnv := List (String × (String × Nat))

def ptrLookup (env : PtrEnv) (k : String) : Option (String × Nat) :=
  (env.find? (fun p => p.1 == k)).map (·.2)

def ptrInsert (env : PtrEnv) (k : String) (v : String × Nat) : PtrEnv :=
  (k, v) :: env.filter (fun p => p.1 != k)

def inferPtrPass (defaultAs : Nat) (bodyLines : List String) (env : PtrEnv) : PtrEnv :=
  bodyLines.foldl (fun acc raw =>
    let line := stripMeta raw
    match parseAlloca line with
    | some (dst, ty) => ptrInsert acc dst (ty, 0)
    | none =>
      match parseGep line with
      | some g =>
        let bas := match ptrLookup acc g.base with | some (_, asp) => asp | none => defaultAs
        let acc1 :=
          match ptrLookup acc g.base with
          | some (et, _) => if et == "i8" then ptrInsert acc g.base (g.ty, bas) else acc
          | none => if g.base.startsWith "%" then ptrInsert acc g.base (g.ty, bas) else acc
        match g.dst with
        | some dst => ptrInsert acc1 dst (g.ty, bas)
        | none => acc1
      | none =>
        match parseLoad line with
        | some l =>
          match ptrLookup acc l.ptr with
          | some (et, asp) => if et == "i8" then ptrInsert acc l.ptr (l.ty, asp) else acc
          | none => if l.ptr.startsWith "%" then ptrInsert acc l.ptr (l.ty, defaultAs) else acc
        | none =>
          match parseStore line with
          | some st =>
            match ptrLookup acc st.ptr with
            | some (et, asp) => if et == "i8" then ptrInsert acc st.ptr (st.ty, asp) else acc
            | none => if st.ptr.startsWith "%" then ptrInsert acc st.ptr (st.ty, defaultAs) else acc
          | none => acc
  ) env

/-- Infer typed pointer element types & address spaces across 4 fixed-point passes. -/
def inferPtrTypes (params : List (String × String)) (bodyLines : List String)
    (promoteDeviceAddrspace : Bool) : PtrEnv :=
  let defaultAs := if promoteDeviceAddrspace then 1 else 0
  let seed : PtrEnv := params.foldl (fun acc (ty, nm) =>
    if ty == "ptr" && !nm.isEmpty then ptrInsert acc nm ("i8", defaultAs) else acc) []
  let p1 := inferPtrPass defaultAs bodyLines seed
  let p2 := inferPtrPass defaultAs bodyLines p1
  let p3 := inferPtrPass defaultAs bodyLines p2
  inferPtrPass defaultAs bodyLines p3

/-- Rewrite a single function body IR line using inferred pointer types. -/
def rewriteLine (raw : String) (ptrTypes : PtrEnv) (defaultAs : Nat) : String :=
  let line0 := stripMeta raw
  let trimmed := line0.trimAscii.toString
  if trimmed.isEmpty then ""
  else if trimmed.endsWith ":" then trimmed
  else
    let line := stripInstFlags trimmed
    match parseGep line with
    | some g =>
      let (et, asp) := (ptrLookup ptrTypes g.base).getD (g.ty, defaultAs)
      let inb := if g.inbounds then "inbounds " else ""
      let lhs := match g.dst with | some d => s!"{d} = " | none => ""
      s!"  {lhs}getelementptr {inb}{g.ty}, {typedPtr et asp} {g.base}{g.idxs}"
    | none =>
      match parseLoad line with
      | some l =>
        let (et, asp) := (ptrLookup ptrTypes l.ptr).getD (l.ty, defaultAs)
        let vol := if l.volatile then "volatile " else ""
        s!"  {l.dst} = load {vol}{l.ty}, {typedPtr et asp} {l.ptr}{l.rest}"
      | none =>
        match parseStore line with
        | some st =>
          let (et, asp) := (ptrLookup ptrTypes st.ptr).getD (st.ty, defaultAs)
          let vol := if st.volatile then "volatile " else ""
          s!"  store {vol}{st.ty} {st.val}, {typedPtr et asp} {st.ptr}{st.rest}"
        | none =>
          if line.contains "call " then "  " ++ stripHostAttrs line
          else "  " ++ line

/-- Emit `!air.kernel` and per-argument buffer/scalar metadata matching `airlean/air/cpu_ir.py`. -/
def emitKernelMetadata (fns : List NormalizedFunction) : List String :=
  if fns.isEmpty then []
  else
    let refs := (List.range fns.length).map fun i => s!"!{i}"
    let header := ["", "!air.kernel = !{" ++ ", ".intercalate refs ++ "}"]
    let rec go (idx : Nat) (nextId : Nat) (fnNodes argNodes : List String) :
        List NormalizedFunction → List String
      | [] => header ++ fnNodes.reverse ++ argNodes.reverse
      | fn :: rest =>
        let (nextId1, argRefsRev, argNodes1, _) :=
          fn.params.foldl (fun (nid, refsAcc, nodesAcc, (pIdx, bufLoc)) (pty, pname) =>
            let cname :=
              let stripped := if pname.startsWith "%" then (pname.drop 1).toString else pname
              if stripped.isEmpty then s!"arg{pIdx}" else stripped
            if pty.endsWith "*" then
              let node :=
                s!"!{nid} = !\{i32 {pIdx}, !\"air.buffer\", !\"air.location_index\", i32 {bufLoc}, " ++
                s!"i32 1, !\"air.read_write\", !\"air.address_space\", i32 1, !\"air.arg_name\", !\"{cname}\"}"
              (nid + 1, s!"!{nid}" :: refsAcc, node :: nodesAcc, (pIdx + 1, bufLoc + 1))
            else
              let node := s!"!{nid} = !\{i32 {pIdx}, !\"air.arg_name\", !\"{cname}\"}"
              (nid + 1, s!"!{nid}" :: refsAcc, node :: nodesAcc, (pIdx + 1, bufLoc))
          ) (nextId, [], argNodes, (0, 0))
        let argsId := nextId1
        let argsNode := s!"!{argsId} = !\{" ++ ", ".intercalate argRefsRev.reverse ++ "}"
        let sig := ", ".intercalate (fn.params.map (·.1))
        let fnNode := s!"!{idx} = !\{{fn.retType} ({sig})* @{fn.name}, !{argsId}, !{argsId}}"
        go (idx + 1) (argsId + 1) (fnNode :: fnNodes) (argsNode :: argNodes1) rest
    go 0 fns.length [] [] fns

/-- Split input lines into `(headerInfo, bodyLines)` function blocks. -/
def extractFunctions (lines : List String) :
    List ((String × String × List (String × String)) × List String) :=
  let rec collectBody (bodyRev : List String) : List String → List String × List String
    | [] => (bodyRev.reverse, [])
    | l :: rest =>
      if l.trimAscii.toString == "}" then (bodyRev.reverse, rest)
      else collectBody (l :: bodyRev) rest
  let rec go (fuel : Nat) (ls : List String)
      (acc : List ((String × String × List (String × String)) × List String)) :
      List ((String × String × List (String × String)) × List String) :=
    match fuel, ls with
    | 0, _ | _, [] => acc.reverse
    | fuel + 1, l :: rest =>
      if shouldSkipLine l then go fuel rest acc
      else
        match parseDefineHeader l with
        | some hdr =>
          let (body, after) := collectBody [] rest
          go fuel after ((hdr, body) :: acc)
        | none => go fuel rest acc
  go (lines.length + 1) lines []

/-- Normalize LLVM 15–20 opaque-`ptr` CPU IR into LLVM 14 typed-pointer AIRLean IR and
validate the output with `AIRLean.IR.Parse.parseModule`. -/
def normalizeCpuIr (irText : String) (promoteDeviceAddrspace : Bool := true)
    (emitKernelMetadataFlag : Bool := true) : NormalizedModule :=
  let rawLines := irText.splitOn "\n"
  let defaultAs := if promoteDeviceAddrspace then 1 else 0
  let blocks := extractFunctions rawLines
  let normFns := blocks.map fun ((retTy, fnName, parsedParams), body) =>
    let ptys := inferPtrTypes parsedParams body promoteDeviceAddrspace
    let tparams := parsedParams.map fun (ty, nm) =>
      if ty == "ptr" then
        let (et, asp) := (ptrLookup ptys nm).getD ("i8", defaultAs)
        (typedPtr et asp, nm)
      else (ty, nm)
    let paramSig := ", ".intercalate (tparams.map fun (ty, nm) =>
      (if nm.isEmpty then ty else s!"{ty} {nm}").trimAscii.toString)
    let hdrLine := s!"define {retTy} @{fnName}({paramSig}) \{"
    let firstNonEmpty := (body.map (fun l => l.trimAscii.toString)).find? (!·.isEmpty)
    let needsEntry := match firstNonEmpty with
      | some f => !(f.endsWith ":")
      | none => false
    let bodyRewritten := (body.map fun bl => rewriteLine bl ptys defaultAs).filter (!·.isEmpty)
    let fnLines :=
      [hdrLine] ++ (if needsEntry then ["entry:"] else []) ++ bodyRewritten ++ ["}"]
    let fnText := "\n".intercalate fnLines
    { name := fnName, retType := retTy, params := tparams, irText := fnText : NormalizedFunction }
  let bodyBlock := if normFns.isEmpty then [] else ["\n\n".intercalate (normFns.map (·.irText))]
  let metaLines := if emitKernelMetadataFlag && !normFns.isEmpty then emitKernelMetadata normFns else []
  let fullLines := bodyBlock ++ metaLines
  let fullText := "\n".intercalate fullLines ++ "\n"
  let (valid, parseErr) :=
    match AIRLean.IR.Parse.parseModule fullText.toUTF8 with
    | .ok _ => (true, none)
    | .error e => (false, some s!"line {e.line}: {e.msg}")
  { irText := fullText, functions := normFns, valid, parseError := parseErr }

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

/-! ## JSON Serialization -/

def NormalizedFunction.toJson (fn : NormalizedFunction) : Json :=
  Json.mkObj [
    ("name", .str fn.name),
    ("ret_type", .str fn.retType),
    ("params", .arr (fn.params.map fun (ty, nm) => .arr #[.str ty, .str nm]).toArray),
    ("ir_text", .str fn.irText)
  ]

def NormalizedModule.toJson (m : NormalizedModule) : Json :=
  Json.mkObj [
    ("ir_text", .str m.irText),
    ("valid", .bool m.valid),
    ("parse_error", match m.parseError with | some e => .str e | none => .null),
    ("functions", .arr (m.functions.map NormalizedFunction.toJson).toArray)
  ]

end AIRLean.IR.CpuIrNorm
