import AIRLean.Api.ApiRules

/-!
# The API rules over a whole table (`lake exe airlean-bin apicheck`)

Runtime row builders for `lean/Cmd/ApiCheck.lean` and `AIRLean.Rec.DeciderCert`.
Soundness proofs (`uafRows_sound`, `validationGo_sound`, `validationRows_sound`) live in
`AIRLean.Api.ApiRulesProofs` under the same `AIRLean.ApiRules` namespace.
-/

namespace AIRLean.ApiRules

/-- `(release index, pending index, tier, flags)` of every command buffer of every release. -/
def uafRows (t : Trace) : List (Nat × Nat × Tier × Flags) :=
  let bads := badReads t
  t.releases.zipIdx.flatMap fun (r, i) =>
    r.pending.zipIdx.map fun (p, j) => let v := uafTier t bads r p; (i, j, v.1, v.2)

/-- Hexadecimal addresses reduced to `0x` (`skip`: inside digits after `0x`). -/
def stripHex : Bool → List Char → List Char
  | _, [] => []
  | true, c :: cs => if c.isDigit || ('a' ≤ c && c ≤ 'f') then stripHex true cs else c :: stripHex false cs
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

end AIRLean.ApiRules
