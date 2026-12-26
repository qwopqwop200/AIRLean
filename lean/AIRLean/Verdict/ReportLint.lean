import AIRLean.JsonUtil
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Report Linter & Opt Receipt Verifier (`AIRLean.Verdict.ReportLint`)

Deterministic, kernel-checked Lean 4 report linter (`Cmd.ReportCmd`) and structural
integrity verifier for `airlean verify-opt` receipts (`AIRLean.Verdict.OptGate`).

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.

## Main definitions
* `extractGroundTruth` — computes authoritative grouped tier counts, coverage, exit code,
  and kernel/kind sets from an `airlean-findings` schema-v1 JSON document.
* `checkReportGT` / `checkReport` — lints a Markdown report against ground truth and
  `AIRLean.Verdict.Assumptions.validIds`, catching `tier-count-mismatch`,
  `overstated-verdict`, `coverage-count-mismatch`, `exit-code-mismatch`,
  `unknown-assumption-id`, `missing-untested-hardware-caveat`, and `ungrounded-finding-claim`.
* `verifyOptReceipt` — verifies structural, badge, taint, exit-code, digest, and canonical
  assumption integrity of an `airlean-verify-opt` JSON receipt.

## Headline soundness theorems
* `checkReportGT_ok_implies_valid_assumptions`
* `checkReport_ok_implies_valid_assumptions`
* `verifyOptReceipt_ok_badge_implies_clean`
* `verifyOptReceipt_ok_assumptions_valid`
-/

namespace AIRLean.Verdict.ReportLint
open Lean AIRLean.JsonUtil

/-- Canonical assumption IDs mirroring `AIRLean.Verdict.Assumptions.validIds` (25 IDs). -/
abbrev canonicalAssumptionIds : List String := AIRLean.Verdict.Assumptions.validIds

/-- Authoritative ground truth extracted from an `airlean-findings` schema-v1 JSON document. -/
structure GroundTruth where
  confirmed : Nat := 0
  definite : Nat := 0
  suspect : Nat := 0
  suppressed : Nat := 0
  launches : Nat := 0
  full : Nat := 0
  exitCode : Nat := 0
  kernels : List String := []
  kinds : List String := []
  hasUntestedHardware : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

def GroundTruth.toJson (gt : GroundTruth) : Json :=
  Json.mkObj [
    ("confirmed", .num gt.confirmed),
    ("definite", .num gt.definite),
    ("suspect", .num gt.suspect),
    ("suppressed", .num gt.suppressed),
    ("launches", .num gt.launches),
    ("full", .num gt.full),
    ("exit_code", .num gt.exitCode),
    ("kernels", jStrArr gt.kernels),
    ("kinds", jStrArr gt.kinds),
    ("has_untested_hardware", .bool gt.hasUntestedHardware)
  ]

/-- One factual discrepancy found between report prose and ground truth. -/
structure LintError where
  code : String
  message : String
  evidence : String
  deriving Repr, BEq, DecidableEq, Inhabited

def LintError.toJson (e : LintError) : Json :=
  Json.mkObj [
    ("code", .str e.code),
    ("message", .str e.message),
    ("evidence", .str e.evidence)
  ]

/-- Verified structural summary of an `airlean-verify-opt` receipt. -/
structure ReceiptCheck where
  verdict : String
  accepted : Bool
  exitCode : Nat
  tainted : Bool
  assuranceBadge : String
  assumptions : List String
  disclosedGaps : List String
  baselineSha256 : Option String := none
  candidateSha256 : Option String := none
  specSha256 : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

def ReceiptCheck.toJson (r : ReceiptCheck) : Json :=
  Json.mkObj ([
    ("verdict", .str r.verdict),
    ("accepted", .bool r.accepted),
    ("exit_code", .num r.exitCode),
    ("tainted", .bool r.tainted),
    ("assurance_badge", .str r.assuranceBadge),
    ("assumptions", jStrArr r.assumptions),
    ("disclosed_gaps", jStrArr r.disclosedGaps)
  ] ++ jOptField "baseline_sha256" .str r.baselineSha256
    ++ jOptField "candidate_sha256" .str r.candidateSha256
    ++ jOptField "spec_sha256" .str r.specSha256)

/-! ## Character & string helpers (pure structural recursion) -/

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAsciiAlpha (c : Char) : Bool := isAsciiUpper c || isAsciiLower c
def isHexLower (c : Char) : Bool := isAsciiDigit c || ('a' ≤ c && c ≤ 'f')

def toLowerChar (c : Char) : Char :=
  if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c

def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map toLowerChar)

/-- True iff `s` is a canonical 64-character lowercase hexadecimal SHA-256 digest. -/
def isValidSha256 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexLower

/-- Remove fenced code blocks (` ``` ... ``` `) so embedded IR/source excerpts do not trigger prose rules. -/
def stripFencedCodeChars : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | '`' :: '`' :: '`' :: cs, inFence, acc => stripFencedCodeChars cs (!inFence) acc
  | _ :: cs, true, acc => stripFencedCodeChars cs true acc
  | c :: cs, false, acc => stripFencedCodeChars cs false (c :: acc)

def stripFencedCode (s : String) : String :=
  String.ofList (stripFencedCodeChars s.toList false [])

/-- Characters considered part of an assumption-ID word boundary (`[A-Za-z0-9_-]`). -/
def isIdBoundaryChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '_' || c == '-'

/-- Split a character stream into maximal contiguous runs of `isIdBoundaryChar`. -/
def splitIdRuns : List Char → List Char → List String → List String
  | [], cur, acc =>
    let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
    acc'.reverse
  | c :: cs, cur, acc =>
    if isIdBoundaryChar c then
      splitIdRuns cs (c :: cur) acc
    else
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      splitIdRuns cs [] acc'

/-- True iff every character in `cs` is uppercase ASCII letter or digit. -/
def isUpperAlnumSegment (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => isAsciiUpper c || isAsciiDigit c)

/-- True iff `tok` matches `^A-[A-Z0-9]+(?:-[A-Z0-9]+)*$`. -/
def isAssumptionIdToken (tok : String) : Bool :=
  match tok.toList with
  | 'A' :: '-' :: rest =>
    let body := String.ofList rest
    let segs := body.splitOn "-"
    !segs.isEmpty && segs.all isUpperAlnumSegment
  | _ => false

/-- Extract all standalone `A-[A-Z0-9]+(?:-[A-Z0-9]+)*` assumption IDs cited in `prose`. -/
def extractAssumptionIds (prose : String) : List String :=
  (splitIdRuns prose.toList [] []).filter isAssumptionIdToken

/-- Order-preserving list deduplication with membership preservation. -/
def dedupAux (seen : List String) : List String → List String
  | [] => []
  | x :: xs =>
    if seen.contains x then dedupAux seen xs
    else x :: dedupAux (x :: seen) xs

def dedupStrings (xs : List String) : List String :=
  dedupAux [] xs

private theorem mem_dedupAux_of_mem (seen xs : List String) (x : String)
    (hMem : x ∈ xs) (hNotSeen : x ∉ seen) :
    x ∈ dedupAux seen xs := by
  induction xs generalizing seen with
  | nil => cases hMem
  | cons y ys ih =>
    simp only [dedupAux]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · have hC : seen.contains x = false := by
        cases h : seen.contains x with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp h) hNotSeen
      rw [hC]
      simp
    · by_cases hSeenY : seen.contains y = true
      · rw [hSeenY]
        simp only [↓reduceIte]
        exact ih seen hTail hNotSeen
      · have hSeenYFalse : seen.contains y = false := Bool.eq_false_iff.mpr hSeenY
        rw [hSeenYFalse]
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        by_cases hxy : x = y
        · exact Or.inl hxy
        · refine Or.inr (ih (y :: seen) hTail ?_)
          intro hIn
          rcases List.mem_cons.mp hIn with rfl | hInSeen
          · exact hxy rfl
          · exact hNotSeen hInSeen

theorem mem_dedupStrings_of_mem (xs : List String) (x : String) (h : x ∈ xs) :
    x ∈ dedupStrings xs :=
  mem_dedupAux_of_mem [] xs x h (by simp)

/-! ## Prose tokenizer for deterministic lint checks -/

private inductive Tok where
  | atom (s : String)
  | colon
  | eq
  | slash
  | lbrack
  | rbrack
  | lparen
  | rparen
  | md
  | nl
  | other (c : Char)
  deriving Repr, BEq, DecidableEq

private def isAtomChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '_' || c == '-'

private def flushAtom (cur : List Char) (acc : List Tok) : List Tok :=
  if cur.isEmpty then acc else .atom (String.ofList cur.reverse) :: acc

private def punctTokTable : List (Char × Tok) :=
  [('\n', .nl), (':', .colon), ('=', .eq), ('/', .slash), ('[', .lbrack), (']', .rbrack),
   ('(', .lparen), (')', .rparen), ('`', .md), ('*', .md)]

private def tokenizeChars : List Char → List Char → List Tok → List Tok
  | [], cur, acc => (flushAtom cur acc).reverse
  | c :: cs, cur, acc =>
    if isAtomChar c then
      tokenizeChars cs (c :: cur) acc
    else
      let acc' := flushAtom cur acc
      let nextAcc :=
        if c == ' ' || c == '\t' || c == '\r' then acc'
        else match punctTokTable.find? (·.1 == c) with
          | some (_, t) => t :: acc'
          | none => .other c :: acc'
      tokenizeChars cs [] nextAcc

private def tokenize (s : String) : List Tok :=
  tokenizeChars s.toList [] []

private def parseTierName (s : String) : Option String :=
  match toLowerStr s with
  | "confirmed" => some "confirmed"
  | "definite" => some "definite"
  | "suspect" => some "suspect"
  | _ => none

private def tierTruthVal (gt : GroundTruth) : String → Nat
  | "confirmed" => gt.confirmed
  | "definite" => gt.definite
  | "suspect" => gt.suspect
  | _ => 0

private def upperTier : String → String
  | "confirmed" => "CONFIRMED"
  | "definite" => "DEFINITE"
  | "suspect" => "SUSPECT"
  | s => s

private def parseNatAtom (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all isAsciiDigit then s.toNat? else none

private def isStrongTierAtom (s : String) : Option String :=
  match s with
  | "CONFIRMED" => some "CONFIRMED"
  | "DEFINITE" => some "DEFINITE"
  | _ => none

private def nonKernelWords : List String :=
  ["none", "n/a", "na", "nil", "null", "zero", "no", "yes", "true", "false"]

private def isNonKernelWord (s : String) : Bool :=
  nonKernelWords.contains (toLowerStr s)

/-- Strip leading `md` formatting tokens (`*`, `` ` ``). -/
private def dropMd : List Tok → List Tok
  | .md :: rest => dropMd rest
  | ts => ts

/-! ## Individual lint rules -/

/-- Rule 1: `tier-count-mismatch` (`N CONFIRMED` and `CONFIRMED: N` / `CONFIRMED = N`). -/
private def tierCountErr (gt : GroundTruth) (nStr tStr fmt evidence : String) : List LintError :=
  match parseNatAtom nStr, parseTierName tStr with
  | some claimed, some tier =>
    let actual := tierTruthVal gt tier
    if claimed != actual then
      [{ code := "tier-count-mismatch"
         message := s!"Report claims {fmt}, but ground truth has {actual}."
         evidence }]
    else []
  | _, _ => []

private def scanTierCounts (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom nStr :: .atom tStr :: rest =>
    let lbl := (parseTierName tStr).map upperTier |>.getD tStr
    tierCountErr gt nStr tStr s!"{nStr} {lbl} findings" s!"{nStr} {tStr}" ++
      scanTierCounts gt (.atom tStr :: rest)
  | .atom tStr :: sep :: .atom nStr :: rest =>
    let here :=
      if sep == .colon || sep == .eq then
        let lbl := (parseTierName tStr).map upperTier |>.getD tStr
        let ev := if sep == .colon then s!"{tStr}: {nStr}" else s!"{tStr} = {nStr}"
        tierCountErr gt nStr tStr s!"{lbl}: {nStr}" ev
      else []
    here ++ scanTierCounts gt (sep :: .atom nStr :: rest)
  | _ :: rest => scanTierCounts gt rest

def tierCountErrors (prose : String) (gt : GroundTruth) : List LintError :=
  scanTierCounts gt (tokenize prose)

/-- Rule 2: `overstated-verdict` (clean claim despite strong bugs, or strong badge when only SUSPECT). -/
private def stripWasParen : List Tok → List Tok
  | [] => []
  | .lparen :: .atom w :: .atom t :: rest =>
    if toLowerStr w == "was" && (toLowerStr t == "confirmed" || toLowerStr t == "definite") then
      skipUntilRparen rest
    else
      .lparen :: stripWasParen (.atom w :: .atom t :: rest)
  | t :: rest => t :: stripWasParen rest
where
  skipUntilRparen : List Tok → List Tok
    | [] => []
    | .rparen :: rest => stripWasParen rest
    | .nl :: rest => .nl :: stripWasParen rest
    | _ :: rest => skipUntilRparen rest

private def cleanClaimPairs : List (String × String) :=
  [("no", "findings"), ("no", "bugs"), ("no", "defects"),
   ("zero", "findings"), ("zero", "bugs"), ("all", "clean")]

private def mkOverstatedClaim (bugTotal : Nat) (ev : String) : LintError :=
  { code := "overstated-verdict"
    message := s!"Report claims '{ev}' despite {bugTotal} CONFIRMED/DEFINITE finding(s)."
    evidence := ev }

private def scanNoBugsClaims (bugTotal : Nat) : List Tok → List LintError
  | [] => []
  | .atom a :: .atom b :: rest =>
    let la := toLowerStr a
    let lb := toLowerStr b
    let here :=
      match rest with
      | .atom c :: _ =>
        if la == "no" && lb == "issues" && toLowerStr c == "found" then
          [mkOverstatedClaim bugTotal s!"{a} {b} {c}"]
        else if cleanClaimPairs.contains (la, lb) then [mkOverstatedClaim bugTotal s!"{a} {b}"]
        else []
      | _ =>
        if cleanClaimPairs.contains (la, lb) then [mkOverstatedClaim bugTotal s!"{a} {b}"]
        else []
    here ++ scanNoBugsClaims bugTotal (.atom b :: rest)
  | _ :: rest => scanNoBugsClaims bugTotal rest

private def scanOverstatedBadges : List Tok → List LintError
  | [] => []
  | .lbrack :: .atom t :: close :: rest =>
    if close == .rbrack || close == .lbrack then
      let here := match isStrongTierAtom t with
        | some lbl =>
          [{ code := "overstated-verdict"
             message := "Report claims a CONFIRMED/DEFINITE verdict when only SUSPECT finding(s) exist."
             evidence := s!"[{lbl}{if close == .rbrack then "]" else "["}" }]
        | none => []
      here ++ scanOverstatedBadges rest
    else scanOverstatedBadges (close :: rest)
  | _ :: rest => scanOverstatedBadges rest

def overstatedErrors (prose : String) (gt : GroundTruth) : List LintError :=
  let bugTotal := gt.confirmed + gt.definite
  if bugTotal > 0 then
    scanNoBugsClaims bugTotal (tokenize prose)
  else if gt.suspect > 0 then
    scanOverstatedBadges (stripWasParen (tokenize prose))
  else
    []

/-- Rule 3: `coverage-count-mismatch` (`N of M launches` or `N / M launches`). -/
private def checkCoveragePair (gt : GroundTruth) (a b l evidence : String) : List LintError :=
  if toLowerStr l == "launches" then
    match parseNatAtom a, parseNatAtom b with
    | some cf, some cl =>
      if cf != gt.full || cl != gt.launches then
        [{ code := "coverage-count-mismatch"
           message := s!"Report claims {cf} of {cl} launches, but ground truth has {gt.full} of {gt.launches} launches."
           evidence }]
      else []
    | _, _ => []
  else []

private def scanCoverage (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom a :: .atom sep :: .atom b :: .atom l :: rest =>
    let here := if toLowerStr sep == "of" then checkCoveragePair gt a b l s!"{a} {sep} {b} {l}" else []
    here ++ scanCoverage gt (.atom sep :: .atom b :: .atom l :: rest)
  | .atom a :: .slash :: .atom b :: .atom l :: rest =>
    checkCoveragePair gt a b l s!"{a}/{b} {l}" ++ scanCoverage gt (.atom b :: .atom l :: rest)
  | _ :: rest => scanCoverage gt rest

def coverageErrors (prose : String) (gt : GroundTruth) : List LintError :=
  scanCoverage gt (tokenize prose)

/-- Rule 4: `exit-code-mismatch` (`exit code: N` / `exit code = N`, allowing markdown emphasis/backticks). -/
private def scanExitCode (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom a :: .atom b :: rest =>
    let here :=
      if toLowerStr a == "exit" && toLowerStr b == "code" then
        match dropMd rest with
        | .colon :: rest2 | .eq :: rest2 =>
          match dropMd rest2 with
          | .atom nStr :: _ =>
            match parseNatAtom nStr with
            | some claimed =>
              if claimed != gt.exitCode then
                [{ code := "exit-code-mismatch"
                   message := s!"Report states exit code {claimed}, but ground truth exit_code is {gt.exitCode}."
                   evidence := s!"{a} {b}: {nStr}" }]
              else []
            | none => []
          | _ => []
        | _ => []
      else []
    here ++ scanExitCode gt (.atom b :: rest)
  | _ :: rest => scanExitCode gt rest

def exitCodeErrors (prose : String) (gt : GroundTruth) : List LintError :=
  scanExitCode gt (tokenize prose)

/-- Rule 5: `unknown-assumption-id` (every `A-*` assumption ID must be in `Assumptions.validIds`). -/
def unknownAssumptionErrors (prose : String) : List LintError :=
  (dedupStrings (extractAssumptionIds prose)).filterMap fun aid =>
    if AIRLean.Verdict.Assumptions.isKnown aid then
      none
    else
      some {
        code := "unknown-assumption-id"
        message := s!"Report cites assumption ID '{aid}', which is not in AIRLean.Verdict.Assumptions.validIds."
        evidence := aid
      }

/-- Rule 6: `missing-untested-hardware-caveat`. -/
private def mentionsUntestedHardware : List Tok → Bool
  | [] => false
  | .atom a :: rest =>
    let la := toLowerStr a
    if la == "untested_hardware" || la == "untested-hardware" then
      true
    else if la == "untested" then
      match rest with
      | .atom b :: _ => if toLowerStr b == "hardware" then true else mentionsUntestedHardware rest
      | _ => mentionsUntestedHardware rest
    else
      mentionsUntestedHardware rest
  | _ :: rest => mentionsUntestedHardware rest

def untestedHwErrors (reportText : String) (gt : GroundTruth) : List LintError :=
  if gt.hasUntestedHardware && !mentionsUntestedHardware (tokenize reportText) then
    [{ code := "missing-untested-hardware-caveat"
       message := "Findings document flags untested_hardware, but report text omits the untested hardware caveat."
       evidence := "untested_hardware" }]
  else
    []

/-- Rule 7: `ungrounded-finding-claim` (CONFIRMED/DEFINITE kernel claims absent from ground truth). -/
private def findInKernelOnLine : List Tok → Option String
  | [] => none
  | .nl :: _ => none
  | .atom w :: rest =>
    if w == "in" then
      match dropMd rest with
      | .atom kern :: _ => some kern
      | _ => findInKernelOnLine rest
    else
      findInKernelOnLine rest
  | _ :: rest => findInKernelOnLine rest

private def skipToRbrackOnLine : List Tok → Option (List Tok)
  | [] => none
  | .nl :: _ => none
  | .rbrack :: rest => some rest
  | _ :: rest => skipToRbrackOnLine rest

private def mkUngrounded (tag kern evidence : String) : LintError :=
  { code := "ungrounded-finding-claim"
    message := s!"Report cites {tag} on kernel '{kern}', which is not present in any finding."
    evidence }

private def checkUngroundedIdent (gt : GroundTruth) (lbl ident : String) : List LintError :=
  if !isNonKernelWord ident && !gt.kernels.contains ident && !gt.kinds.contains ident then
    [mkUngrounded lbl ident s!"{lbl}: {ident}"]
  else []

private def scanUngrounded (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom t :: .colon :: rest =>
    let here :=
      match isStrongTierAtom t, dropMd rest with
      | some lbl, .atom ident :: rest2 =>
        if (parseNatAtom ident).isSome then []
        else
          match dropMd rest2 with
          | .atom "in" :: rest3 =>
            match dropMd rest3 with
            | .atom kern :: _ =>
              if !isNonKernelWord kern && !gt.kernels.contains kern then
                [mkUngrounded lbl kern s!"{lbl}: {ident} in {kern}"]
              else []
            | _ => []
          | _ => checkUngroundedIdent gt lbl ident
      | _, _ => []
    here ++ scanUngrounded gt rest
  | .lbrack :: .atom t :: rest =>
    let here :=
      match isStrongTierAtom t, skipToRbrackOnLine rest >>= findInKernelOnLine with
      | some lbl, some kern =>
        if !isNonKernelWord kern && !gt.kernels.contains kern then
          [mkUngrounded s!"[{lbl}]" kern s!"[{lbl}] ... in {kern}"]
        else []
      | _, _ => []
    here ++ scanUngrounded gt rest
  | _ :: rest => scanUngrounded gt rest

def ungroundedClaimErrors (prose : String) (gt : GroundTruth) : List LintError :=
  scanUngrounded gt (tokenize prose)

/-! ## Ground truth extraction from `findings-v1` JSON -/

private def isFindingSuppressed (f : Json) : Bool :=
  match jGet? (jGet f "details") "suppressed" with
  | some (.str s) => !s.isEmpty
  | some (.bool b) => b
  | _ => false

private def findingHasUntestedHw (f : Json) : Bool :=
  jBool (jGet f "details") "untested_hardware"

private def groupFindingsAux (idx : Int) (seen : List (Int × Bool)) :
    List Json → List (String × Bool)
  | [] => []
  | f :: fs =>
    let grp := (jInt? f "group").getD (-idx)
    let sup := isFindingSuppressed f
    let key := (grp, sup)
    if seen.contains key then
      groupFindingsAux (idx + 1) seen fs
    else
      (toLowerStr (jStr f "tier"), sup) :: groupFindingsAux (idx + 1) (key :: seen) fs

/-- Extract authoritative grouped counts, coverage, exit code, and known kernels/kinds from
an `airlean-findings` schema-v1 JSON document. -/
def extractGroundTruth (doc : Json) : Except String GroundTruth := do
  match doc with
  | .obj _ => pure ()
  | _ => throw "report-lint: findings document must be a JSON object"
  let findingsList : List Json ← match jGet? doc "findings" with
    | none | some .null => pure []
    | some (.arr a) => pure a.toList
    | some _ => throw "report-lint: 'findings' must be a JSON array"
  let grouped := groupFindingsAux 0 [] findingsList
  let countTier (t : String) := (grouped.filter fun p => p.1 == t && !p.2).length
  let cov := jGet doc "coverage"
  let env := jGet doc "environment"
  let hpUntested := jBool? (jGet env "hardware_profile") "tested" == some false
  pure {
    confirmed := countTier "confirmed"
    definite := countTier "definite"
    suspect := countTier "suspect"
    suppressed := (grouped.filter (·.2)).length
    launches := jNat cov "launches"
    full := jNat cov "full"
    exitCode := jNat doc "exit_code"
    kernels := dedupStrings (findingsList.filterMap (jStrNE? · "kernel"))
    kinds := dedupStrings (findingsList.filterMap (jStrNE? · "kind"))
    hasUntestedHardware :=
      jBool doc "untested_hardware" || jBool env "untested_hardware" || hpUntested ||
      findingsList.any findingHasUntestedHw
  }

/-- Deterministically lint `reportText` against extracted `GroundTruth`. -/
def checkReportGT (reportText : String) (gt : GroundTruth) : List LintError :=
  let prose := stripFencedCode reportText
  tierCountErrors prose gt ++
  overstatedErrors prose gt ++
  coverageErrors prose gt ++
  exitCodeErrors prose gt ++
  unknownAssumptionErrors prose ++
  untestedHwErrors reportText gt ++
  ungroundedClaimErrors prose gt

/-- Deterministically lint `reportText` against an `airlean-findings` JSON document. -/
def checkReport (reportText : String) (doc : Json) : Except String (List LintError) := do
  let gt ← extractGroundTruth doc
  pure (checkReportGT reportText gt)

/-! ## `airlean-verify-opt` receipt integrity verifier -/

private def vr {α} (r : Except String α) : Except String α :=
  r.mapError ("verify-receipt: " ++ ·)

private def optStrListField (j : Json) (k : String) : Except String (List String) :=
  match jGet? j k with
  | none | some .null => pure []
  | some (.arr a) =>
    a.toList.mapM fun elem => match asStr? elem with
      | some s => pure s
      | none => throw s!"verify-receipt: '{k}' element must be a string, got {elem.compress}"
  | some v => throw s!"verify-receipt: '{k}' must be an array of strings, got {v.compress}"

private def checkOptDigest (container : Json) (k : String) : Except String (Option String) :=
  match jGet? container k with
  | none | some .null => pure none
  | some (.str s) =>
    if isValidSha256 s then pure (some s)
    else throw s!"verify-receipt: invalid SHA-256 digest for '{k}': {s}"
  | some v => throw s!"verify-receipt: digest '{k}' must be a string or null, got {v.compress}"

private def checkFirstDigest (containers : List Json) (k : String) : Except String (Option String) := do
  match containers with
  | [] => pure none
  | c :: cs =>
    match ← checkOptDigest c k with
    | some d =>
      let _ ← checkFirstDigest cs k
      pure (some d)
    | none => checkFirstDigest cs k

/-- Expected exit code for a valid `airlean-verify-opt` verdict string. -/
def expectedOptExitCode : String → Option Nat
  | "accept" => some 0
  | "reject" => some 1
  | "unverified" => some 3
  | _ => none

/-- Check whether `assuranceBadge` is consistent with verdict, acceptance, taint, exit code, and gaps. -/
def checkBadgeConsistency (rc : ReceiptCheck) : Option String :=
  match rc.assuranceBadge with
  | "[OK]" =>
    if rc.verdict != "accept" || !rc.accepted || rc.tainted || rc.exitCode != 0 || !rc.disclosedGaps.isEmpty then
      some "verify-receipt: '[OK]' badge requires verdict='accept', accepted=true, tainted=false, exit_code=0, and empty disclosed_gaps"
    else none
  | "[SCOPED]" =>
    if rc.tainted || (rc.verdict != "accept" && rc.verdict != "unverified") then
      some "verify-receipt: '[SCOPED]' badge requires tainted=false and verdict in {accept, unverified}"
    else none
  | "[WARN]" =>
    if rc.tainted || rc.verdict != "accept" then
      some "verify-receipt: '[WARN]' badge requires tainted=false and verdict='accept'"
    else none
  | "[TAINTED]" =>
    if !rc.tainted || (rc.verdict != "accept" && rc.verdict != "unverified") then
      some "verify-receipt: '[TAINTED]' badge requires tainted=true and verdict in {accept, unverified}"
    else none
  | "[FAIL]" =>
    if rc.verdict != "reject" then
      some "verify-receipt: '[FAIL]' badge requires verdict='reject'"
    else none
  | other =>
    some s!"verify-receipt: unknown assurance_badge '{other}'"

/-- Pure structural validator for parsed `airlean-verify-opt` receipt fields (no monad overhead). -/
def validateOptReceipt (rc : ReceiptCheck) (expectedSpecSha : Option String := none) :
    Except String ReceiptCheck :=
  match expectedOptExitCode rc.verdict with
  | none => .error s!"verify-receipt: unknown verdict '{rc.verdict}'"
  | some expectedExit =>
    if rc.accepted != (rc.verdict == "accept") then
      .error s!"verify-receipt: accepted={rc.accepted} contradicts verdict='{rc.verdict}'"
    else if rc.exitCode != expectedExit then
      .error s!"verify-receipt: exit_code={rc.exitCode} contradicts verdict='{rc.verdict}' (expected {expectedExit})"
    else
      match checkBadgeConsistency rc with
      | some err => .error err
      | none =>
        if !rc.assumptions.all AIRLean.Verdict.Assumptions.isKnown then
          let bad := rc.assumptions.filter (fun a => !AIRLean.Verdict.Assumptions.isKnown a)
          .error s!"verify-receipt: unknown assumption ID(s): {String.intercalate ", " bad}"
        else
          match expectedSpecSha, rc.specSha256 with
          | some exp, some act =>
            if rc.verdict == "accept" && exp != act then
              .error s!"verify-receipt: accepted receipt has spec_sha256 mismatch ({act} != {exp})"
            else .ok rc
          | _, _ => .ok rc

/-- Parse an `airlean-verify-opt` JSON receipt and verify its digests before calling `validateOptReceipt`. -/
def parseOptReceiptRaw (json : Json) : Except String (ReceiptCheck × Option String) := do
  match json with
  | .obj _ => pure ()
  | _ => throw "verify-receipt: receipt must be a JSON object"
  match jGet? json "schema" with
  | some (.str "airlean-verify-opt") => pure ()
  | some v => throw s!"verify-receipt: unexpected schema {v.compress} (expected \"airlean-verify-opt\")"
  | none => throw "verify-receipt: missing required field 'schema'"
  match jGet? json "schema_version" with
  | some v =>
    if asInt? v == some 1 then pure ()
    else throw s!"verify-receipt: unsupported schema_version {v.compress} (expected 1)"
  | none => throw "verify-receipt: missing required field 'schema_version'"
  let verdict ← vr (reqStr json "verdict")
  let accepted ← vr (reqBool json "accepted")
  let exitCode ← vr (reqNat json "exit_code")
  let tainted ← vr (reqBool json "tainted")
  let assuranceBadge ← vr (reqStr json "assurance_badge")
  let disclosedGaps ← optStrListField json "disclosed_gaps"
  let assumptions ← optStrListField json "assumptions"
  let digestContainers : List Json :=
    (jGet? json "provenance").toList ++ (jGet? json "digests").toList ++ [json]
  let baselineSha256 ← checkFirstDigest digestContainers "baseline_sha256"
  let candidateSha256 ← checkFirstDigest digestContainers "candidate_sha256"
  let specSha256 ← checkFirstDigest digestContainers "spec_sha256"
  let _ ← checkFirstDigest digestContainers "baseline_air_sha256"
  let _ ← checkFirstDigest digestContainers "candidate_air_sha256"
  let expectedSpecSha ← checkFirstDigest digestContainers "expected_spec_sha256"
  pure ({ verdict, accepted, exitCode, tainted, assuranceBadge, assumptions, disclosedGaps,
          baselineSha256, candidateSha256, specSha256 }, expectedSpecSha)

/-- Verify structural, verdict/exit-code, taint/badge, digest, and canonical assumption
integrity of an `airlean-verify-opt` JSON receipt. -/
def verifyOptReceipt (json : Json) : Except String ReceiptCheck := do
  let (raw, expectedSpecSha) ← parseOptReceiptRaw json
  validateOptReceipt raw expectedSpecSha

/-! ## Soundness theorems -/

private theorem unknownAssumptionErrors_nil_implies (prose : String)
    (h : unknownAssumptionErrors prose = []) :
    ∀ aid ∈ extractAssumptionIds prose, aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  intro aid hMem
  have hDedup : aid ∈ dedupStrings (extractAssumptionIds prose) :=
    mem_dedupStrings_of_mem (extractAssumptionIds prose) aid hMem
  have hKnown : AIRLean.Verdict.Assumptions.isKnown aid = true := by
    by_cases hk : AIRLean.Verdict.Assumptions.isKnown aid = true
    · exact hk
    · have hkf : AIRLean.Verdict.Assumptions.isKnown aid = false := Bool.eq_false_iff.mpr hk
      have hSome : ∃ e, e ∈ unknownAssumptionErrors prose := by
        unfold unknownAssumptionErrors
        refine ⟨{
          code := "unknown-assumption-id"
          message := s!"Report cites assumption ID '{aid}', which is not in AIRLean.Verdict.Assumptions.validIds."
          evidence := aid
        }, ?_⟩
        rw [List.mem_filterMap]
        exact ⟨aid, hDedup, by simp [hkf]⟩
      rcases hSome with ⟨e, he⟩
      rw [h] at he
      cases he
  exact (AIRLean.Verdict.Assumptions.isKnown_iff_mem aid).mp hKnown

/-- **Soundness of `checkReportGT` on assumption IDs**: if `checkReportGT` emits zero lint
errors, every standalone `A-*` assumption ID cited outside fenced code blocks in `reportText`
is a canonical ID in `AIRLean.Verdict.Assumptions.validIds`. -/
theorem checkReportGT_ok_implies_valid_assumptions (reportText : String) (gt : GroundTruth)
    (h : checkReportGT reportText gt = []) :
    ∀ aid ∈ extractAssumptionIds (stripFencedCode reportText),
      aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  unfold checkReportGT at h
  simp only [List.append_eq_nil_iff] at h
  exact unknownAssumptionErrors_nil_implies (stripFencedCode reportText) h.1.1.2

/-- **Soundness of `checkReport` on assumption IDs**: if `checkReport` succeeds with zero lint
errors, every standalone `A-*` assumption ID cited outside fenced code blocks in `reportText`
is a canonical ID in `AIRLean.Verdict.Assumptions.validIds`. -/
theorem checkReport_ok_implies_valid_assumptions (reportText : String) (doc : Json)
    (h : checkReport reportText doc = .ok []) :
    ∀ aid ∈ extractAssumptionIds (stripFencedCode reportText),
      aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  unfold checkReport at h
  cases hGt : extractGroundTruth doc with
  | error e => simp [hGt, bind, Except.bind] at h
  | ok gt =>
    simp [hGt, bind, Except.bind, pure, Except.pure] at h
    exact checkReportGT_ok_implies_valid_assumptions reportText gt h

private theorem validateOptReceipt_ok_invariants (raw rc : ReceiptCheck) (exp : Option String)
    (h : validateOptReceipt raw exp = .ok rc) :
    rc = raw ∧ checkBadgeConsistency rc = none ∧
      rc.assumptions.all AIRLean.Verdict.Assumptions.isKnown = true := by
  unfold validateOptReceipt at h
  cases hExp : expectedOptExitCode raw.verdict with
  | none => rw [hExp] at h; cases h
  | some expectedExit =>
    rw [hExp] at h
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    cases hBadge : checkBadgeConsistency raw with
    | some err => rw [hBadge] at h; cases h
    | none =>
      rw [hBadge] at h
      dsimp only at h
      cases hAll : raw.assumptions.all AIRLean.Verdict.Assumptions.isKnown with
      | false =>
        rw [hAll] at h
        simp at h
      | true =>
        rw [hAll] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases exp with
        | none =>
          cases h
          exact ⟨rfl, hBadge, hAll⟩
        | some e =>
          cases hSpec : raw.specSha256 with
          | none =>
            rw [hSpec] at h
            cases h
            exact ⟨rfl, hBadge, hAll⟩
          | some act =>
            rw [hSpec] at h
            dsimp only at h
            split at h
            · cases h
            · cases h
              exact ⟨rfl, hBadge, hAll⟩

private theorem validateOptReceipt_ok_badge_clean (raw rc : ReceiptCheck) (exp : Option String)
    (h : validateOptReceipt raw exp = .ok rc)
    (hBadge : rc.assuranceBadge = "[OK]") :
    rc.accepted = true ∧ rc.tainted = false ∧ rc.exitCode = 0 := by
  have ⟨_, hCons, _⟩ := validateOptReceipt_ok_invariants raw rc exp h
  unfold checkBadgeConsistency at hCons
  simp only [hBadge] at hCons
  split at hCons
  · cases hCons
  · rename_i hNot
    have hAcc : rc.accepted = true := by
      cases ha : rc.accepted with
      | true => rfl
      | false => exfalso; apply hNot; simp [ha]
    have hTaint : rc.tainted = false := by
      cases ht : rc.tainted with
      | false => rfl
      | true => exfalso; apply hNot; simp [ht]
    have hExit : rc.exitCode = 0 := by
      by_cases he : rc.exitCode = 0
      · exact he
      · exfalso; apply hNot
        have hNe : (rc.exitCode != 0) = true := bne_iff_ne.mpr he
        simp [hNe]
    exact ⟨hAcc, hTaint, hExit⟩

private theorem validateOptReceipt_ok_assumptions (raw rc : ReceiptCheck) (exp : Option String)
    (h : validateOptReceipt raw exp = .ok rc) :
    ∀ aid ∈ rc.assumptions, aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  have ⟨_, _, hAll⟩ := validateOptReceipt_ok_invariants raw rc exp h
  intro aid hMem
  have hKnown : AIRLean.Verdict.Assumptions.isKnown aid = true :=
    (List.all_eq_true.mp hAll) aid hMem
  exact (AIRLean.Verdict.Assumptions.isKnown_iff_mem aid).mp hKnown

/-- **Soundness of `[OK]` receipt verification**: if `verifyOptReceipt` accepts a JSON receipt
whose `assuranceBadge` is `"[OK]"`, then `accepted = true`, `tainted = false`, and
`exitCode = 0`. -/
theorem verifyOptReceipt_ok_badge_implies_clean (json : Json) (rc : ReceiptCheck)
    (h : verifyOptReceipt json = .ok rc)
    (hBadge : rc.assuranceBadge = "[OK]") :
    rc.accepted = true ∧ rc.tainted = false ∧ rc.exitCode = 0 := by
  unfold verifyOptReceipt at h
  cases hParse : parseOptReceiptRaw json with
  | error e => simp [hParse, bind, Except.bind] at h
  | ok p =>
    simp [hParse, bind, Except.bind] at h
    exact validateOptReceipt_ok_badge_clean p.1 rc p.2 h hBadge

/-- **Soundness of receipt assumption validation**: if `verifyOptReceipt` succeeds, every
assumption ID listed in the receipt is a canonical ID in `AIRLean.Verdict.Assumptions.validIds`. -/
theorem verifyOptReceipt_ok_assumptions_valid (json : Json) (rc : ReceiptCheck)
    (h : verifyOptReceipt json = .ok rc) :
    ∀ aid ∈ rc.assumptions, aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  unfold verifyOptReceipt at h
  cases hParse : parseOptReceiptRaw json with
  | error e => simp [hParse, bind, Except.bind] at h
  | ok p =>
    simp [hParse, bind, Except.bind] at h
    exact validateOptReceipt_ok_assumptions p.1 rc p.2 h

end AIRLean.Verdict.ReportLint
