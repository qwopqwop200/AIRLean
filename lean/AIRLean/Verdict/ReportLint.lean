import AIRLean.JsonUtil
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.JsonLax

/-! # Pure Lean 4 Report Linter & Opt Receipt Verifier (`AIRLean.Verdict.ReportLint`) -/

namespace AIRLean.Verdict.ReportLint
open Lean AIRLean.JsonUtil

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
    ("confirmed", .num gt.confirmed), ("definite", .num gt.definite),
    ("suspect", .num gt.suspect), ("suppressed", .num gt.suppressed),
    ("launches", .num gt.launches), ("full", .num gt.full),
    ("exit_code", .num gt.exitCode), ("kernels", jStrArr gt.kernels),
    ("kinds", jStrArr gt.kinds), ("has_untested_hardware", .bool gt.hasUntestedHardware)]

/-- One factual discrepancy found between report prose and ground truth. -/
structure LintError where
  code : String
  message : String
  evidence : String
  deriving Repr, BEq, DecidableEq, Inhabited

def LintError.toJson (e : LintError) : Json :=
  Json.mkObj [("code", .str e.code), ("message", .str e.message), ("evidence", .str e.evidence)]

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
    ("verdict", .str r.verdict), ("accepted", .bool r.accepted),
    ("exit_code", .num r.exitCode), ("tainted", .bool r.tainted),
    ("assurance_badge", .str r.assuranceBadge),
    ("assumptions", jStrArr r.assumptions), ("disclosed_gaps", jStrArr r.disclosedGaps)
  ] ++ jOptField "baseline_sha256" .str r.baselineSha256
    ++ jOptField "candidate_sha256" .str r.candidateSha256
    ++ jOptField "spec_sha256" .str r.specSha256)

/-! ## Character, string & tokenizer helpers -/

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAsciiAlpha (c : Char) : Bool := isAsciiUpper c || isAsciiLower c
def isHexLower (c : Char) : Bool := isAsciiDigit c || ('a' ≤ c && c ≤ 'f')
def toLowerChar (c : Char) : Char := if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c
def toLowerStr (s : String) : String := String.ofList (s.toList.map toLowerChar)
def isValidSha256 (s : String) : Bool := s.length == 64 && s.toList.all isHexLower

def stripFencedCodeChars : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | '`' :: '`' :: '`' :: cs, inFence, acc => stripFencedCodeChars cs (!inFence) acc
  | _ :: cs, true, acc => stripFencedCodeChars cs true acc
  | c :: cs, false, acc => stripFencedCodeChars cs false (c :: acc)

def stripFencedCode (s : String) : String := String.ofList (stripFencedCodeChars s.toList false [])

def isIdBoundaryChar (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c || c == '_' || c == '-'

private inductive Tok where
  | atom (s : String) | colon | eq | slash | lbrack | rbrack | lparen | rparen | md | nl | other (c : Char)
  deriving Repr, BEq, DecidableEq

private def flushAtom (cur : List Char) (acc : List Tok) : List Tok :=
  if cur.isEmpty then acc else .atom (String.ofList cur.reverse) :: acc

private def punctTokTable : List (Char × Tok) :=
  [('\n', .nl), (':', .colon), ('=', .eq), ('/', .slash), ('[', .lbrack), (']', .rbrack),
   ('(', .lparen), (')', .rparen), ('`', .md), ('*', .md)]

private def tokenizeChars : List Char → List Char → List Tok → List Tok
  | [], cur, acc => (flushAtom cur acc).reverse
  | c :: cs, cur, acc =>
    if isIdBoundaryChar c then tokenizeChars cs (c :: cur) acc
    else
      let acc' := flushAtom cur acc
      let nextAcc :=
        if c == ' ' || c == '\t' || c == '\r' then acc'
        else ((punctTokTable.find? (·.1 == c)).map (·.2) |>.getD (.other c)) :: acc'
      tokenizeChars cs [] nextAcc

private def tokenize (s : String) : List Tok := tokenizeChars s.toList [] []

def isUpperAlnumSegment (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => isAsciiUpper c || isAsciiDigit c

def isAssumptionIdToken (tok : String) : Bool :=
  match tok.toList with
  | 'A' :: '-' :: rest =>
    let segs := (String.ofList rest).splitOn "-"
    !segs.isEmpty && segs.all isUpperAlnumSegment
  | _ => false

private def extractAssumptionIdsToks (toks : List Tok) : List String :=
  toks.filterMap fun | .atom s => if isAssumptionIdToken s then some s else none | _ => none

def extractAssumptionIds (prose : String) : List String :=
  extractAssumptionIdsToks (tokenize prose)

def dedupAux (seen : List String) : List String → List String
  | [] => []
  | x :: xs => if seen.contains x then dedupAux seen xs else x :: dedupAux (x :: seen) xs

def dedupStrings (xs : List String) : List String := dedupAux [] xs

private theorem mem_dedupAux_of_mem (seen xs : List String) (x : String)
    (hMem : x ∈ xs) (hNotSeen : x ∉ seen) : x ∈ dedupAux seen xs := by
  induction xs generalizing seen with
  | nil => cases hMem
  | cons y ys ih =>
    simp only [dedupAux]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · split <;> simp_all [List.contains_iff_mem]
    · split
      · exact ih seen hTail hNotSeen
      · by_cases hxy : x = y
        · simp [hxy]
        · exact List.mem_cons_of_mem y (ih (y :: seen) hTail (by simp [hxy, hNotSeen]))

theorem mem_dedupStrings_of_mem (xs : List String) (x : String) (h : x ∈ xs) :
    x ∈ dedupStrings xs := mem_dedupAux_of_mem [] xs x h (by simp)

/-! ## Tier table & lint rules -/

private def tierTable : List (String × String × Bool × (GroundTruth → Nat)) :=
  [("confirmed", "CONFIRMED", true, GroundTruth.confirmed),
   ("definite", "DEFINITE", true, GroundTruth.definite),
   ("suspect", "SUSPECT", false, GroundTruth.suspect)]

private def tierInfo? (s : String) := tierTable.find? (·.1 == toLowerStr s)

private def isStrongTierAtom (s : String) : Option String :=
  (tierTable.find? fun t => t.2.2.1 && t.2.1 == s).map (·.2.1)

private def parseNatAtom (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all isAsciiDigit then s.toNat? else none

private def nonKernelWords : List String :=
  ["none", "n/a", "na", "nil", "null", "zero", "no", "yes", "true", "false"]

private def isNonKernelWord (s : String) : Bool := nonKernelWords.contains (toLowerStr s)

private def dropMd : List Tok → List Tok
  | .md :: rest => dropMd rest
  | ts => ts

/-- Rule 1: `tier-count-mismatch`. -/
private def tierCountErr (gt : GroundTruth) (nStr tStr fmt evidence : String) : List LintError :=
  match parseNatAtom nStr, tierInfo? tStr with
  | some claimed, some (_, _, _, getVal) =>
    let actual := getVal gt
    if claimed != actual then
      [{ code := "tier-count-mismatch"
         message := s!"Report claims {fmt}, but ground truth has {actual}."
         evidence }]
    else []
  | _, _ => []

private def scanTierCounts (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom nStr :: .atom tStr :: rest =>
    let lbl := (tierInfo? tStr).map (·.2.1) |>.getD tStr
    tierCountErr gt nStr tStr s!"{nStr} {lbl} findings" s!"{nStr} {tStr}" ++
      scanTierCounts gt (.atom tStr :: rest)
  | .atom tStr :: sep :: .atom nStr :: rest =>
    let here :=
      if sep == .colon || sep == .eq then
        let lbl := (tierInfo? tStr).map (·.2.1) |>.getD tStr
        tierCountErr gt nStr tStr s!"{lbl}: {nStr}" (if sep == .colon then s!"{tStr}: {nStr}" else s!"{tStr} = {nStr}")
      else []
    here ++ scanTierCounts gt (sep :: .atom nStr :: rest)
  | _ :: rest => scanTierCounts gt rest

def tierCountErrors (prose : String) (gt : GroundTruth) : List LintError :=
  scanTierCounts gt (tokenize prose)

/-- Rule 2: `overstated-verdict`. -/
private def stripWasParen : List Tok → List Tok
  | [] => []
  | .lparen :: .atom w :: .atom t :: rest =>
    if toLowerStr w == "was" && (toLowerStr t == "confirmed" || toLowerStr t == "definite") then
      skipUntilRparen rest
    else .lparen :: stripWasParen (.atom w :: .atom t :: rest)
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
    let la := toLowerStr a; let lb := toLowerStr b
    let twoWord := if cleanClaimPairs.contains (la, lb) then [mkOverstatedClaim bugTotal s!"{a} {b}"] else []
    let here := match rest with
      | .atom c :: _ =>
        if la == "no" && lb == "issues" && toLowerStr c == "found" then
          [mkOverstatedClaim bugTotal s!"{a} {b} {c}"]
        else twoWord
      | _ => twoWord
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

private def overstatedToks (toks : List Tok) (gt : GroundTruth) : List LintError :=
  let bugTotal := gt.confirmed + gt.definite
  if bugTotal > 0 then scanNoBugsClaims bugTotal toks
  else if gt.suspect > 0 then scanOverstatedBadges (stripWasParen toks)
  else []

def overstatedErrors (prose : String) (gt : GroundTruth) : List LintError :=
  overstatedToks (tokenize prose) gt

/-- Rule 3: `coverage-count-mismatch`. -/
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
    (if toLowerStr sep == "of" then checkCoveragePair gt a b l s!"{a} {sep} {b} {l}" else []) ++
      scanCoverage gt (.atom sep :: .atom b :: .atom l :: rest)
  | .atom a :: .slash :: .atom b :: .atom l :: rest =>
    checkCoveragePair gt a b l s!"{a}/{b} {l}" ++ scanCoverage gt (.atom b :: .atom l :: rest)
  | _ :: rest => scanCoverage gt rest

def coverageErrors (prose : String) (gt : GroundTruth) : List LintError :=
  scanCoverage gt (tokenize prose)

/-- Rule 4: `exit-code-mismatch`. -/
private def scanExitCode (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom a :: .atom b :: rest =>
    let here :=
      if toLowerStr a == "exit" && toLowerStr b == "code" then
        match dropMd rest with
        | .colon :: r2 | .eq :: r2 =>
          match dropMd r2 with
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

/-- Rule 5: `unknown-assumption-id`. -/
private def unknownAssumptionToks (toks : List Tok) : List LintError :=
  (dedupStrings (extractAssumptionIdsToks toks)).filterMap fun aid =>
    if AIRLean.Verdict.Assumptions.isKnown aid then none
    else some { code := "unknown-assumption-id"
                message := s!"Report cites assumption ID '{aid}', which is not in AIRLean.Verdict.Assumptions.validIds."
                evidence := aid }

def unknownAssumptionErrors (prose : String) : List LintError :=
  unknownAssumptionToks (tokenize prose)

/-- Rule 6: `missing-untested-hardware-caveat`. -/
private def mentionsUntestedHardware : List Tok → Bool
  | [] => false
  | .atom a :: rest =>
    let la := toLowerStr a
    la == "untested_hardware" || la == "untested-hardware" ||
      (la == "untested" && match rest with | .atom b :: _ => toLowerStr b == "hardware" | _ => false) ||
      mentionsUntestedHardware rest
  | _ :: rest => mentionsUntestedHardware rest

def untestedHwErrors (reportText : String) (gt : GroundTruth) : List LintError :=
  if gt.hasUntestedHardware && !mentionsUntestedHardware (tokenize reportText) then
    [{ code := "missing-untested-hardware-caveat"
       message := "Findings document flags untested_hardware, but report text omits the untested hardware caveat."
       evidence := "untested_hardware" }]
  else []

/-- Rule 7: `ungrounded-finding-claim`. -/
private def findInKernelOnLine : List Tok → Option String
  | [] | .nl :: _ => none
  | .atom "in" :: rest => match dropMd rest with | .atom kern :: _ => some kern | _ => findInKernelOnLine rest
  | _ :: rest => findInKernelOnLine rest

private def skipToRbrackOnLine : List Tok → Option (List Tok)
  | [] | .nl :: _ => none
  | .rbrack :: rest => some rest
  | _ :: rest => skipToRbrackOnLine rest

private def mkUngrounded (tag kern evidence : String) : LintError :=
  { code := "ungrounded-finding-claim"
    message := s!"Report cites {tag} on kernel '{kern}', which is not present in any finding."
    evidence }

private def checkKernel (gt : GroundTruth) (tag kern evidence : String) : List LintError :=
  if !isNonKernelWord kern && !gt.kernels.contains kern then [mkUngrounded tag kern evidence] else []

private def checkUngroundedIdent (gt : GroundTruth) (lbl ident : String) : List LintError :=
  if !gt.kinds.contains ident then checkKernel gt lbl ident s!"{lbl}: {ident}" else []

private def scanUngrounded (gt : GroundTruth) : List Tok → List LintError
  | [] => []
  | .atom t :: .colon :: rest =>
    let here := match isStrongTierAtom t, dropMd rest with
      | some lbl, .atom ident :: rest2 =>
        if (parseNatAtom ident).isSome then []
        else match dropMd rest2 with
          | .atom "in" :: rest3 => match dropMd rest3 with
            | .atom kern :: _ => checkKernel gt lbl kern s!"{lbl}: {ident} in {kern}"
            | _ => []
          | _ => checkUngroundedIdent gt lbl ident
      | _, _ => []
    here ++ scanUngrounded gt rest
  | .lbrack :: .atom t :: rest =>
    let here := match isStrongTierAtom t, skipToRbrackOnLine rest >>= findInKernelOnLine with
      | some lbl, some kern => checkKernel gt s!"[{lbl}]" kern s!"[{lbl}] ... in {kern}"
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

private def groupFindingsAux (idx : Int) (seen : List (Int × Bool)) : List Json → List (String × Bool)
  | [] => []
  | f :: fs =>
    let key := ((jInt? f "group").getD (-idx), isFindingSuppressed f)
    if seen.contains key then groupFindingsAux (idx + 1) seen fs
    else (toLowerStr (jStr f "tier"), key.2) :: groupFindingsAux (idx + 1) (key :: seen) fs

def extractGroundTruth (doc : Json) : Except String GroundTruth := do
  match doc with | .obj _ => pure () | _ => throw "report-lint: findings document must be a JSON object"
  let findingsList ← match jGet? doc "findings" with
    | none | some .null => pure []
    | some (.arr a) => pure a.toList
    | some _ => throw "report-lint: 'findings' must be a JSON array"
  let grouped := groupFindingsAux 0 [] findingsList
  let countTier (t : String) := (grouped.filter fun p => p.1 == t && !p.2).length
  let cov := jGet doc "coverage"; let env := jGet doc "environment"
  pure {
    confirmed := countTier "confirmed", definite := countTier "definite",
    suspect := countTier "suspect", suppressed := (grouped.filter (·.2)).length,
    launches := jNat cov "launches", full := jNat cov "full", exitCode := jNat doc "exit_code",
    kernels := dedupStrings (findingsList.filterMap (jStrNE? · "kernel")),
    kinds := dedupStrings (findingsList.filterMap (jStrNE? · "kind")),
    hasUntestedHardware :=
      jBool doc "untested_hardware" || jBool env "untested_hardware" ||
      jBool? (jGet env "hardware_profile") "tested" == some false ||
      findingsList.any fun f => jBool (jGet f "details") "untested_hardware" }

def checkReportGT (reportText : String) (gt : GroundTruth) : List LintError :=
  let toks := tokenize (stripFencedCode reportText)
  scanTierCounts gt toks ++ overstatedToks toks gt ++ scanCoverage gt toks ++
    scanExitCode gt toks ++ unknownAssumptionToks toks ++
    untestedHwErrors reportText gt ++ scanUngrounded gt toks

def checkReport (reportText : String) (doc : Json) : Except String (List LintError) := do
  pure (checkReportGT reportText (← extractGroundTruth doc))

/-! ## `airlean-verify-opt` receipt integrity verifier -/

private def vr {α} (r : Except String α) : Except String α := r.mapError ("verify-receipt: " ++ ·)

private def optStrListField (j : Json) (k : String) : Except String (List String) :=
  match jGet? j k with
  | none | some .null => pure []
  | some (.arr a) => a.toList.mapM fun e =>
      (asStr? e).elim (throw s!"verify-receipt: '{k}' element must be a string, got {e.compress}") pure
  | some v => throw s!"verify-receipt: '{k}' must be an array of strings, got {v.compress}"

private def checkOptDigest (container : Json) (k : String) : Except String (Option String) :=
  match jGet? container k with
  | none | some .null => pure none
  | some (.str s) =>
    if isValidSha256 s then pure (some s) else throw s!"verify-receipt: invalid SHA-256 digest for '{k}': {s}"
  | some v => throw s!"verify-receipt: digest '{k}' must be a string or null, got {v.compress}"

private def checkFirstDigest (containers : List Json) (k : String) : Except String (Option String) := do
  match containers with
  | [] => pure none
  | c :: cs =>
    match ← checkOptDigest c k with
    | some d => let _ ← checkFirstDigest cs k; pure (some d)
    | none => checkFirstDigest cs k

def expectedOptExitCode : String → Option Nat
  | "accept" => some 0 | "reject" => some 1 | "unverified" => some 3 | _ => none

private def badgeRules : List (String × (ReceiptCheck → Bool) × String) := [
  ("[OK]", fun rc => rc.verdict != "accept" || !rc.accepted || rc.tainted || rc.exitCode != 0 || !rc.disclosedGaps.isEmpty,
    "verify-receipt: '[OK]' badge requires verdict='accept', accepted=true, tainted=false, exit_code=0, and empty disclosed_gaps"),
  ("[SCOPED]", fun rc => rc.tainted || (rc.verdict != "accept" && rc.verdict != "unverified"),
    "verify-receipt: '[SCOPED]' badge requires tainted=false and verdict in {accept, unverified}"),
  ("[WARN]", fun rc => rc.tainted || rc.verdict != "accept",
    "verify-receipt: '[WARN]' badge requires tainted=false and verdict='accept'"),
  ("[TAINTED]", fun rc => !rc.tainted || (rc.verdict != "accept" && rc.verdict != "unverified"),
    "verify-receipt: '[TAINTED]' badge requires tainted=true and verdict in {accept, unverified}"),
  ("[FAIL]", fun rc => rc.verdict != "reject",
    "verify-receipt: '[FAIL]' badge requires verdict='reject'")]

def checkBadgeConsistency (rc : ReceiptCheck) : Option String :=
  match badgeRules.find? (·.1 == rc.assuranceBadge) with
  | some (_, bad, msg) => if bad rc then some msg else none
  | none => some s!"verify-receipt: unknown assurance_badge '{rc.assuranceBadge}'"

def validateOptReceipt (rc : ReceiptCheck) (expectedSpecSha : Option String := none) :
    Except String ReceiptCheck :=
  match expectedOptExitCode rc.verdict with
  | none => .error s!"verify-receipt: unknown verdict '{rc.verdict}'"
  | some expectedExit =>
    if rc.accepted != (rc.verdict == "accept") then
      .error s!"verify-receipt: accepted={rc.accepted} contradicts verdict='{rc.verdict}'"
    else if rc.exitCode != expectedExit then
      .error s!"verify-receipt: exit_code={rc.exitCode} contradicts verdict='{rc.verdict}' (expected {expectedExit})"
    else match checkBadgeConsistency rc with
      | some err => .error err
      | none =>
        if !rc.assumptions.all AIRLean.Verdict.Assumptions.isKnown then
          let bad := rc.assumptions.filter (!AIRLean.Verdict.Assumptions.isKnown ·)
          .error s!"verify-receipt: unknown assumption ID(s): {String.intercalate ", " bad}"
        else match expectedSpecSha, rc.specSha256 with
          | some exp, some act =>
            if rc.verdict == "accept" && exp != act then
              .error s!"verify-receipt: accepted receipt has spec_sha256 mismatch ({act} != {exp})"
            else .ok rc
          | _, _ => .ok rc

def parseOptReceiptRaw (json : Json) : Except String (ReceiptCheck × Option String) := do
  match json with | .obj _ => pure () | _ => throw "verify-receipt: receipt must be a JSON object"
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
  let d := checkFirstDigest ((jGet? json "provenance").toList ++ (jGet? json "digests").toList ++ [json])
  let baselineSha256 ← d "baseline_sha256"
  let candidateSha256 ← d "candidate_sha256"
  let specSha256 ← d "spec_sha256"
  for k in ["baseline_air_sha256", "candidate_air_sha256"] do let _ ← d k
  let expectedSpecSha ← d "expected_spec_sha256"
  pure ({ verdict, accepted, exitCode, tainted, assuranceBadge, assumptions, disclosedGaps,
          baselineSha256, candidateSha256, specSha256 }, expectedSpecSha)

def verifyOptReceipt (json : Json) : Except String ReceiptCheck := do
  let (raw, expectedSpecSha) ← parseOptReceiptRaw json
  validateOptReceipt raw expectedSpecSha

/-! ## Soundness theorems -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp_all [bind, Except.bind]

private theorem unknownAssumptionToks_nil_implies (toks : List Tok)
    (h : unknownAssumptionToks toks = []) :
    ∀ aid ∈ extractAssumptionIdsToks toks, aid ∈ AIRLean.Verdict.Assumptions.validIds := fun aid hMem => by
  rw [unknownAssumptionToks, List.filterMap_eq_nil_iff] at h
  have := h aid (mem_dedupStrings_of_mem _ aid hMem)
  split at this <;> simp_all [AIRLean.Verdict.Assumptions.isKnown_iff_mem]

theorem checkReportGT_ok_implies_valid_assumptions (reportText : String) (gt : GroundTruth)
    (h : checkReportGT reportText gt = []) :
    ∀ aid ∈ extractAssumptionIds (stripFencedCode reportText),
      aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  unfold checkReportGT at h; simp only [List.append_eq_nil_iff] at h
  exact unknownAssumptionToks_nil_implies _ h.1.1.2

theorem checkReport_ok_implies_valid_assumptions (reportText : String) (doc : Json)
    (h : checkReport reportText doc = .ok []) :
    ∀ aid ∈ extractAssumptionIds (stripFencedCode reportText),
      aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  obtain ⟨gt, _, hgt⟩ := except_bind_ok h
  exact checkReportGT_ok_implies_valid_assumptions reportText gt (Except.ok.inj hgt)

private theorem validateOptReceipt_ok_invariants (raw rc : ReceiptCheck) (exp : Option String)
    (h : validateOptReceipt raw exp = .ok rc) :
    rc = raw ∧ checkBadgeConsistency rc = none ∧
      rc.assumptions.all AIRLean.Verdict.Assumptions.isKnown = true := by
  unfold validateOptReceipt at h
  repeat (split at h <;> first | cases h | skip)
  all_goals (try cases h)
  all_goals simp_all

private theorem validateOptReceipt_ok_badge_clean (raw rc : ReceiptCheck) (exp : Option String)
    (h : validateOptReceipt raw exp = .ok rc) (hBadge : rc.assuranceBadge = "[OK]") :
    rc.accepted = true ∧ rc.tainted = false ∧ rc.exitCode = 0 := by
  have ⟨_, hCons, _⟩ := validateOptReceipt_ok_invariants raw rc exp h
  simp only [checkBadgeConsistency, badgeRules, hBadge, List.find?, beq_self_eq_true, ↓reduceIte] at hCons
  split at hCons; · cases hCons
  rename_i hNot; simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hNot; grind

theorem verifyOptReceipt_ok_badge_implies_clean (json : Json) (rc : ReceiptCheck)
    (h : verifyOptReceipt json = .ok rc) (hBadge : rc.assuranceBadge = "[OK]") :
    rc.accepted = true ∧ rc.tainted = false ∧ rc.exitCode = 0 := by
  obtain ⟨⟨raw, exp⟩, _, hVal⟩ := except_bind_ok h
  exact validateOptReceipt_ok_badge_clean raw rc exp hVal hBadge

theorem verifyOptReceipt_ok_assumptions_valid (json : Json) (rc : ReceiptCheck)
    (h : verifyOptReceipt json = .ok rc) :
    ∀ aid ∈ rc.assumptions, aid ∈ AIRLean.Verdict.Assumptions.validIds := by
  obtain ⟨⟨raw, exp⟩, _, hVal⟩ := except_bind_ok h
  exact fun aid hMem => (AIRLean.Verdict.Assumptions.isKnown_iff_mem aid).mp
    ((List.all_eq_true.mp (validateOptReceipt_ok_invariants raw rc exp hVal).2.2) aid hMem)

end AIRLean.Verdict.ReportLint
