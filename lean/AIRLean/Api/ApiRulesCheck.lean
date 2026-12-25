import AIRLean.Api.ApiRules

/-!
# The API rules over a whole table (`lake exe airlean-bin apicheck`)

`lean/Cmd/ApiCheck.lean` reads one table of events per input line (built natively by
`AIRLean.Rec.apiTable`) and prints the rows below. Each row names its release and command buffer by
index, and its tier is the rule's (`uafRows_sound`), so a DEFINITE row is a `UseAfterFree` by
`definite_sound`.
-/

namespace AIRLean.ApiRules

/-- `(release index, pending index, tier, flags)` of every command buffer of every release. -/
def uafRows (t : Trace) : List (Nat × Nat × Tier × Flags) :=
  let bads := badReads t
  t.releases.zipIdx.flatMap fun (r, i) =>
    r.pending.zipIdx.map fun (p, j) => let v := uafTier t bads r p; (i, j, v.1, v.2)

/-- **Each row is the rule's verdict on the release and command buffer it names.** -/
theorem uafRows_sound {t : Trace} {i j : Nat} {v : Tier} {f : Flags}
    (h : (i, j, v, f) ∈ uafRows t) :
    ∃ r p, t.releases[i]? = some r ∧ r.pending[j]? = some p ∧ (v, f) = uafTier t (badReads t) r p := by
  simp only [uafRows, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨r, i'⟩, hr, ⟨p, j'⟩, hp, rfl, rfl, hv, hf⟩ := h
  refine ⟨r, p, List.mem_zipIdx_iff_getElem?.mp hr, List.mem_zipIdx_iff_getElem?.mp hp, ?_⟩
  rw [← hv, ← hf]

/-- `apicheck`'s `re.sub(r"0x[0-9a-f]+", "0x", m)`: hexadecimal addresses reduced to `0x`
(`skip`: inside the digits after a `0x`). -/
def stripHex : Bool → List Char → List Char
  | _, [] => []
  | true, c :: cs =>
    if c.isDigit || ('a' ≤ c && c ≤ 'f') then stripHex true cs else c :: stripHex false cs
  | false, '0' :: 'x' :: cs => '0' :: 'x' :: stripHex true cs
  | false, c :: cs => c :: stripHex false cs

def validationGo : List (String × String) → List (String × Nat) → List (Nat × String)
  | _, [] => []
  | seen, (m, i) :: ms =>
    match kindOf m with
    | none => validationGo seen ms
    | some k =>
      let key := (k, String.ofList (stripHex false m.toList))
      if seen.contains key then validationGo seen ms else (i, k) :: validationGo (key :: seen) ms

/-- `(message index, kind)`: the first message of each curated kind and address-free text. -/
def validationRows (msgs : List String) : List (Nat × String) := validationGo [] msgs.zipIdx

theorem validationGo_sound : ∀ (seen : List (String × String)) (l : List (String × Nat)) (i : Nat)
    (k : String), (i, k) ∈ validationGo seen l → ∃ m, (m, i) ∈ l ∧ kindOf m = some k
  | _, [], _, _, h => by simp [validationGo] at h
  | seen, (m, i') :: ms, i, k, h => by
    simp only [validationGo] at h
    split at h
    · obtain ⟨m', hm, hk⟩ := validationGo_sound seen ms i k h
      exact ⟨m', List.mem_cons_of_mem _ hm, hk⟩
    · rename_i k' hk'
      split at h
      · obtain ⟨m', hm, hk⟩ := validationGo_sound seen ms i k h
        exact ⟨m', List.mem_cons_of_mem _ hm, hk⟩
      · rcases List.mem_cons.mp h with h | h
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨m, List.mem_cons_self, hk'⟩
        · obtain ⟨m', hm, hk⟩ := validationGo_sound _ ms i k h
          exact ⟨m', List.mem_cons_of_mem _ hm, hk⟩

/-- **A validation row is a curated message of its kind.** -/
theorem validationRows_sound {msgs : List String} {i : Nat} {k : String}
    (h : (i, k) ∈ validationRows msgs) :
    ∃ m, msgs[i]? = some m ∧ ∃ p, (p, k) ∈ validation ∧ isInfix p.toList m.toList = true := by
  obtain ⟨m, hm, hk⟩ := validationGo_sound [] _ i k h
  exact ⟨m, List.mem_zipIdx_iff_getElem?.mp hm, kindOf_sound hk⟩

end AIRLean.ApiRules
