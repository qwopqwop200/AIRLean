import Lean.Data.Json
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Deterministic Redaction Engine (for `rec pack` & `report-fp`)

Deterministically redacts machine-local paths (`/Users/<name>/...`, `/home/<name>/...`,
`/private/var/...`, `/private/tmp/...`, `/var/folders/...`, `/Volumes/...`), usernames,
hostnames, sensitive environment variables (`API_KEY`, `TOKEN`, `SECRET`, `PASSWORD`, `AUTH`,
`COOKIE`, ...), and optional large payload previews / weight buffers while preserving
portable analysis metadata (`libs/...`, `/System/...`, `gpu_family`, `macos`, `metal`).

Headline theorems (standard 3 axioms only, zero `sorry`, zero `partial def`):
- `redactPath_removes_users_prefix`
- `isSensitiveEnvKey_catches_secret_token`
- `redactEnv_drops_all_sensitive`
- `redact_idempotent`
-/

namespace AIRLean.Rec.Redact
open Lean

/-! ## Character-Level Predicates & Helpers -/

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def toUpperChar (c : Char) : Char :=
  if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

def toUpperAscii (s : String) : String :=
  String.ofList (s.toList.map toUpperChar)

def isSafeNameChar (c : Char) : Bool :=
  isAsciiUpper c || isAsciiLower c || isAsciiDigit c || c == '.' || c == '_' || c == '-'

def isDelim (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  c == '"' || c == '\'' || c == ',' || c == ';' ||
  c == '(' || c == ')' || c == '[' || c == ']' ||
  c == '{' || c == '}' || c == ':' || c == '='

def hasPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, c :: cs => p == c && hasPrefixChars ps cs

def hasSuffixChars (suf cs : List Char) : Bool :=
  hasPrefixChars suf.reverse cs.reverse

def containsSubstrChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | needle, c :: cs => hasPrefixChars needle (c :: cs) || containsSubstrChars needle cs

def containsSubstr (haystack needle : String) : Bool :=
  containsSubstrChars needle.toList haystack.toList

/-! ## Safe Basename & Path Redaction -/

def lastSegmentGo (cur : List Char) : List Char → List Char
  | [] => cur.reverse
  | c :: rest => if c == '/' then lastSegmentGo [] rest else lastSegmentGo (c :: cur) rest

def lastSegmentChars (cs : List Char) : List Char :=
  lastSegmentGo [] cs

def sanitizeNameChars (cs : List Char) : List Char :=
  cs.map fun c => if isSafeNameChar c then c else '_'

def safeBasenameChars (cs : List Char) : List Char :=
  if (lastSegmentChars cs).isEmpty then ['f', 'i', 'l', 'e']
  else sanitizeNameChars (lastSegmentChars cs)

def safeBasename (path : String) : String :=
  String.ofList (safeBasenameChars path.toList)

-- Explicit char-list constants (avoids expanding `String.toList` UTF-8 decoding inside proofs).
def usersPrefixChars : List Char := ['/', 'U', 's', 'e', 'r', 's', '/']
def homePrefixChars : List Char := ['/', 'h', 'o', 'm', 'e', '/']
def privVarPrefixChars : List Char := ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 'v', 'a', 'r', '/']
def privTmpPrefixChars : List Char := ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 't', 'm', 'p', '/']
def varFldPrefixChars : List Char := ['/', 'v', 'a', 'r', '/', 'f', 'o', 'l', 'd', 'e', 'r', 's', '/']
def volumesPrefixChars : List Char := ['/', 'V', 'o', 'l', 'u', 'm', 'e', 's', '/']

def usersBareChars : List Char := ['/', 'U', 's', 'e', 'r', 's']
def homeBareChars : List Char := ['/', 'h', 'o', 'm', 'e']
def privVarBareChars : List Char := ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 'v', 'a', 'r']
def privTmpBareChars : List Char := ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 't', 'm', 'p']
def varFldBareChars : List Char := ['/', 'v', 'a', 'r', '/', 'f', 'o', 'l', 'd', 'e', 'r', 's']
def volumesBareChars : List Char := ['/', 'V', 'o', 'l', 'u', 'm', 'e', 's']

def redactedTagChars : List Char := ['<', 'r', 'e', 'd', 'a', 'c', 't', 'e', 'd', '>']
def redactedSlashChars : List Char := ['<', 'r', 'e', 'd', 'a', 'c', 't', 'e', 'd', '>', '/']
def libsPrefixChars : List Char := ['l', 'i', 'b', 's', '/']
def systemPrefixChars : List Char := ['/', 'S', 'y', 's', 't', 'e', 'm', '/']
def hostTagChars : List Char := ['<', 'h', 'o', 's', 't', '>']
def userTagChars : List Char := ['<', 'u', 's', 'e', 'r', '>']

def localHomePrefixes : List (List Char) :=
  [ usersPrefixChars, homePrefixChars, privVarPrefixChars,
    privTmpPrefixChars, varFldPrefixChars, volumesPrefixChars ]

def bareLocalPrefixes : List (List Char) :=
  [ usersBareChars, homeBareChars, privVarBareChars,
    privTmpBareChars, varFldBareChars, volumesBareChars ]

def countPathPartsGo (inPart : Bool) (acc : Nat) : List Char → Nat
  | [] => acc
  | '/' :: rest => countPathPartsGo false acc rest
  | _ :: rest =>
    if inPart then countPathPartsGo true acc rest
    else countPathPartsGo true (acc + 1) rest

def countPathParts (cs : List Char) : Nat :=
  countPathPartsGo false 0 cs

def isLocalHomePathChars (cs : List Char) : Bool :=
  bareLocalPrefixes.any (fun p => cs == p) ||
  localHomePrefixes.any (fun p => hasPrefixChars p cs)

/-- Deterministic character-level path redaction matching `airlean/record/pack.py`:
- Preserves empty strings, `libs/...`, `/System/...`, and `<redacted>`.
- Replaces `/Users/<name>` or `/home/<name>` (<= 2 components) with `<redacted>` so usernames
  are never leaked as basenames.
- Replaces deeper machine-local absolute paths and `~/...` paths with `<redacted>/<safeBasename>`.
- Provably idempotent and guaranteed to remove `/Users/` prefixes. -/
def redactPathChars (cs : List Char) : List Char :=
  if cs.isEmpty then []
  else if hasPrefixChars libsPrefixChars cs then cs
  else if hasPrefixChars systemPrefixChars cs then cs
  else if cs == redactedTagChars then redactedTagChars
  else if hasPrefixChars redactedSlashChars cs then
    redactedSlashChars ++ safeBasenameChars (cs.drop redactedSlashChars.length)
  else if bareLocalPrefixes.any (fun p => cs == p) then
    redactedTagChars
  else if localHomePrefixes.any (fun p => hasPrefixChars p cs) then
    if countPathParts cs ≤ 2 then redactedTagChars
    else redactedSlashChars ++ safeBasenameChars cs
  else if hasPrefixChars ['/'] cs || hasPrefixChars ['~', '/'] cs then
    redactedSlashChars ++ safeBasenameChars cs
  else
    cs

def redactPath (path : String) : String :=
  String.ofList (redactPathChars path.toList)

/-! ## Hostname, Username & Embedded-Path Token Redaction -/

def redactHostname (host : String) : String :=
  if host.isEmpty then "" else "<host>"

def redactUsername (user : String) : String :=
  if user.isEmpty then "" else "<user>"

def localHostSuffixes : List (List Char) :=
  [ ['.', 'l', 'o', 'c', 'a', 'l'],
    ['.', 'l', 'a', 'n'],
    ['.', 'i', 'n', 't', 'e', 'r', 'n', 'a', 'l'],
    ['.', 'c', 'o', 'r', 'p'] ]

def isLocalHostTokenChars (tok : List Char) : Bool :=
  localHostSuffixes.any (fun suf => decide (tok.length > suf.length) && hasSuffixChars suf tok)

def redactTokenChars (tok : List Char) : List Char :=
  if tok.isEmpty then []
  else if tok == redactedTagChars then redactedTagChars
  else if hasPrefixChars redactedSlashChars tok then
    redactedSlashChars ++ safeBasenameChars (tok.drop redactedSlashChars.length)
  else if tok == hostTagChars then hostTagChars
  else if isLocalHomePathChars tok || hasPrefixChars ['~', '/'] tok then
    redactPathChars tok
  else if isLocalHostTokenChars tok then
    hostTagChars
  else
    tok

def splitTokensGo (cur : List Char) : List Char → List (Sum Char (List Char))
  | [] => if cur.isEmpty then [] else [.inr cur.reverse]
  | c :: rest =>
    if isDelim c then
      if cur.isEmpty then .inl c :: splitTokensGo [] rest
      else .inr cur.reverse :: .inl c :: splitTokensGo [] rest
    else
      splitTokensGo (c :: cur) rest

def splitTokens (cs : List Char) : List (Sum Char (List Char)) :=
  splitTokensGo [] cs

def joinTokens : List (Sum Char (List Char)) → List Char
  | [] => []
  | .inl c :: rest => c :: joinTokens rest
  | .inr tok :: rest => tok ++ joinTokens rest

def redactEmbeddedPathsChars (cs : List Char) : List Char :=
  joinTokens ((splitTokens cs).map (Sum.map id redactTokenChars))

/-- Redact embedded machine-local paths and `.local`/`.lan`/`.internal`/`.corp` hostnames
inside free-form strings (`origin`, `source`, compiler notes, error messages). -/
def redactEmbeddedPaths (s : String) : String :=
  String.ofList (redactEmbeddedPathsChars s.toList)

/-! ## Sensitive Environment Variable Detection & Redaction -/

def sensitiveEnvPatterns : List String :=
  [ "API_KEY", "TOKEN", "SECRET", "PASSWORD", "PASSWD", "AUTH",
    "COOKIE", "CREDENTIAL", "PRIVATE_KEY", "SESSION_ID", "ACCESS_KEY", "BEARER" ]

/-- True iff environment variable key `k` matches any sensitive secret/credential pattern
(case-insensitive ASCII substring match). -/
def isSensitiveEnvKey (k : String) : Bool :=
  let ku := toUpperAscii k
  sensitiveEnvPatterns.any (fun pat => containsSubstr ku pat)

def isPathEnvKey (k : String) : Bool :=
  let ku := toUpperAscii k
  ku == "EXECUTABLE" || ku == "HOME" || ku == "TMPDIR" || ku == "PATH" || ku == "PWD" || ku == "OLDPWD"

def isCwdEnvKey (k : String) : Bool :=
  let ku := toUpperAscii k
  ku == "CWD" || ku == "WORKDIR"

def isHostEnvKey (k : String) : Bool :=
  let ku := toUpperAscii k
  ku == "HOST" || ku == "HOSTNAME" || ku == "COMPUTER_NAME" || ku == "MACHINE_HOST"

def isUserEnvKey (k : String) : Bool :=
  let ku := toUpperAscii k
  ku == "USER" || ku == "USERNAME" || ku == "LOGNAME"

def redactEnvValue (k v : String) : String :=
  if isCwdEnvKey k then (if v.isEmpty then "" else "<redacted>")
  else if isHostEnvKey k then redactHostname v
  else if isUserEnvKey k then redactUsername v
  else if isPathEnvKey k then redactPath v
  else redactEmbeddedPaths v

/-- Drop all sensitive env vars and deterministically redact remaining env values. -/
def redactEnv (env : List (String × String)) : List (String × String) :=
  (env.filter (fun (k, _) => !isSensitiveEnvKey k)).map (fun (k, v) => (k, redactEnvValue k v))

/-! ## Structured Record Redaction & Config -/

structure RedactConfig where
  redactPaths : Bool := true
  redactUsernames : Bool := true
  redactHostnames : Bool := true
  redactEnvVars : Bool := true
  redactPayloads : Bool := false
  payloadMinBytes : Nat := 65536
  deriving Repr, BEq, DecidableEq

structure RedactableRecord where
  path : String := ""
  origin : String := ""
  hostname : String := ""
  username : String := ""
  cwd : String := ""
  argv : List String := []
  env : List (String × String) := []
  payloadPreview : Option String := none
  payloadBytes : Nat := 0
  deriving Repr, BEq, DecidableEq

def redactRecord (cfg : RedactConfig) (r : RedactableRecord) : RedactableRecord :=
  { path := if cfg.redactPaths then redactPath r.path else r.path,
    origin := if cfg.redactPaths then redactEmbeddedPaths r.origin else r.origin,
    hostname := if cfg.redactHostnames then redactHostname r.hostname else r.hostname,
    username := if cfg.redactUsernames then redactUsername r.username else r.username,
    cwd := if cfg.redactPaths && !r.cwd.isEmpty then "<redacted>" else r.cwd,
    argv := if cfg.redactPaths && !r.argv.isEmpty then ["<redacted>"] else r.argv,
    env := if cfg.redactEnvVars then redactEnv r.env else r.env,
    payloadPreview :=
      if cfg.redactPayloads && r.payloadBytes ≥ cfg.payloadMinBytes then none
      else r.payloadPreview,
    payloadBytes := r.payloadBytes }

/-! ## Formal Proofs -/

private theorem hasPrefixChars_mem (p xs : List Char) (h : hasPrefixChars p xs = true) :
    ∀ c ∈ p, c ∈ xs := by
  induction p generalizing xs with
  | nil => intro c hc; cases hc
  | cons a ps ih =>
    cases xs with
    | nil => simp [hasPrefixChars] at h
    | cons b bs =>
      simp only [hasPrefixChars, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hab, hrest⟩
      subst hab
      intro c hc
      simp only [List.mem_cons] at hc ⊢
      rcases hc with rfl | hmem
      · left; rfl
      · right; exact ih bs hrest c hmem

private theorem lastSegmentGo_no_slash (cur cs : List Char) (h : ∀ c ∈ cs, c ≠ '/') :
    lastSegmentGo cur cs = cur.reverse ++ cs := by
  induction cs generalizing cur with
  | nil => simp [lastSegmentGo]
  | cons c rest ih =>
    have hc : c ≠ '/' := h c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ≠ '/' := fun x hx => h x (List.mem_cons_of_mem c hx)
    have hbeq : (c == '/') = false := beq_false_of_ne hc
    simp only [lastSegmentGo, hbeq, Bool.false_eq_true, ite_false]
    rw [ih (c :: cur) hrest]
    simp

private theorem isSafeNameChar_not_slash (c : Char) (h : isSafeNameChar c = true) : c ≠ '/' := by
  intro heq
  subst heq
  revert h
  decide

private theorem char_le_toNat (a b : Char) : (a ≤ b) ↔ a.toNat ≤ b.toNat := by
  show a.val ≤ b.val ↔ a.val.toNat ≤ b.val.toNat
  exact UInt32.le_iff_toNat_le

private theorem char_eq_toNat (a b : Char) : (a = b) ↔ a.toNat = b.toNat := by
  constructor
  · intro h; subst h; rfl
  · intro h
    apply Char.ext
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem isSafeNameChar_not_delim (c : Char) (h : isSafeNameChar c = true) : isDelim c = false := by
  unfold isSafeNameChar isAsciiUpper isAsciiLower isAsciiDigit at h
  unfold isDelim
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h ⊢
  simp only [ne_eq, char_le_toNat, char_eq_toNat] at h ⊢
  have hA : 'A'.toNat = 65 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hz : 'z'.toNat = 122 := rfl
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have hdot : '.'.toNat = 46 := rfl
  have hund : '_'.toNat = 95 := rfl
  have hdash : '-'.toNat = 45 := rfl
  have hsp : ' '.toNat = 32 := rfl
  have htab : '\t'.toNat = 9 := rfl
  have hnl : '\n'.toNat = 10 := rfl
  have hcr : '\r'.toNat = 13 := rfl
  have hdq : '"'.toNat = 34 := rfl
  have hsq : '\''.toNat = 39 := rfl
  have hcm : ','.toNat = 44 := rfl
  have hsc : ';'.toNat = 59 := rfl
  have hlp : '('.toNat = 40 := rfl
  have hrp : ')'.toNat = 41 := rfl
  have hlb : '['.toNat = 91 := rfl
  have hrb : ']'.toNat = 93 := rfl
  have hlc : '{'.toNat = 123 := rfl
  have hrc : '}'.toNat = 125 := rfl
  have hco : ':'.toNat = 58 := rfl
  have heq : '='.toNat = 61 := rfl
  rw [hA, hZ, ha, hz, h0, h9, hdot, hund, hdash] at h
  rw [hsp, htab, hnl, hcr, hdq, hsq, hcm, hsc, hlp, hrp, hlb, hrb, hlc, hrc, hco, heq]
  repeat' constructor
  all_goals omega

private theorem sanitizeNameChars_all_safe (cs : List Char) :
    ∀ c ∈ sanitizeNameChars cs, isSafeNameChar c = true := by
  intro c hc
  unfold sanitizeNameChars at hc
  rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
  by_cases hs : isSafeNameChar x = true
  · simp [hs]
  · simp [hs]; decide

private theorem sanitizeNameChars_id_of_safe (cs : List Char)
    (h : ∀ c ∈ cs, isSafeNameChar c = true) : sanitizeNameChars cs = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hc := h c List.mem_cons_self
    have hrest := fun x hx => h x (List.mem_cons_of_mem c hx)
    have hstep : sanitizeNameChars (c :: rest) = c :: sanitizeNameChars rest := by
      simp [sanitizeNameChars, hc]
    rw [hstep, ih hrest]

private theorem safeBasenameChars_all_safe (cs : List Char) :
    ∀ c ∈ safeBasenameChars cs, isSafeNameChar c = true := by
  unfold safeBasenameChars
  split
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · exact sanitizeNameChars_all_safe _

private theorem safeBasenameChars_nonempty (cs : List Char) :
    (safeBasenameChars cs).isEmpty = false := by
  unfold safeBasenameChars
  split
  · rfl
  · rename_i hne
    unfold sanitizeNameChars
    cases hb : lastSegmentChars cs with
    | nil => simp [hb] at hne
    | cons _ _ => rfl

private theorem safeBasenameChars_idempotent (cs : List Char) :
    safeBasenameChars (safeBasenameChars cs) = safeBasenameChars cs := by
  have hsafe := safeBasenameChars_all_safe cs
  have hnoslash : ∀ c ∈ safeBasenameChars cs, c ≠ '/' :=
    fun c hc => isSafeNameChar_not_slash c (hsafe c hc)
  have hlast : lastSegmentChars (safeBasenameChars cs) = safeBasenameChars cs := by
    unfold lastSegmentChars
    rw [lastSegmentGo_no_slash [] (safeBasenameChars cs) hnoslash]
    rfl
  have hne := safeBasenameChars_nonempty cs
  change (if (lastSegmentChars (safeBasenameChars cs)).isEmpty then ['f', 'i', 'l', 'e']
    else sanitizeNameChars (lastSegmentChars (safeBasenameChars cs))) = safeBasenameChars cs
  rw [hlast, hne]
  simp only [Bool.false_eq_true, ite_false]
  exact sanitizeNameChars_id_of_safe (safeBasenameChars cs) hsafe

private theorem hasPrefixChars_append_self (p rest : List Char) :
    hasPrefixChars p (p ++ rest) = true := by
  induction p with
  | nil => rfl
  | cons c ps ih => simp [hasPrefixChars, ih]

private theorem redactPathChars_redactedSlash_fixed (cs : List Char) :
    redactPathChars (redactedSlashChars ++ safeBasenameChars cs) =
      redactedSlashChars ++ safeBasenameChars cs := by
  have hne : (safeBasenameChars cs).isEmpty = false := safeBasenameChars_nonempty cs
  cases hb : safeBasenameChars cs with
  | nil => simp [hb] at hne
  | cons b bs =>
    have hidem : safeBasenameChars (b :: bs) = b :: bs := by
      rw [← hb]
      exact safeBasenameChars_idempotent cs
    have hdrop : (redactedSlashChars ++ (b :: bs)).drop redactedSlashChars.length = b :: bs :=
      List.drop_left
    unfold redactPathChars
    have h1 : (redactedSlashChars ++ (b :: bs)).isEmpty = false := rfl
    have h2 : hasPrefixChars libsPrefixChars (redactedSlashChars ++ (b :: bs)) = false := rfl
    have h3 : hasPrefixChars systemPrefixChars (redactedSlashChars ++ (b :: bs)) = false := rfl
    have h4 : (redactedSlashChars ++ (b :: bs) == redactedTagChars) = false := rfl
    have h5 : hasPrefixChars redactedSlashChars (redactedSlashChars ++ (b :: bs)) = true :=
      hasPrefixChars_append_self redactedSlashChars (b :: bs)
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ite_false, ite_true]
    rw [hdrop, hidem]

private theorem redactPathChars_redactedTag_fixed :
    redactPathChars redactedTagChars = redactedTagChars := by
  decide

private theorem redactPathChars_idempotent (cs : List Char) :
    redactPathChars (redactPathChars cs) = redactPathChars cs := by
  by_cases h1 : cs.isEmpty = true
  · have heq : redactPathChars cs = [] := by unfold redactPathChars; simp only [h1, ite_true]
    rw [heq]; rfl
  by_cases h2 : hasPrefixChars libsPrefixChars cs = true
  · have heq : redactPathChars cs = cs := by
      unfold redactPathChars; simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]
    rw [heq, heq]
  by_cases h3 : hasPrefixChars systemPrefixChars cs = true
  · have heq : redactPathChars cs = cs := by
      unfold redactPathChars; simp only [h1, h2, h3, Bool.false_eq_true, ite_false, ite_true]
    rw [heq, heq]
  by_cases h4 : (cs == redactedTagChars) = true
  · have heq : redactPathChars cs = redactedTagChars := by
      unfold redactPathChars; simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactPathChars_redactedTag_fixed
  by_cases h5 : hasPrefixChars redactedSlashChars cs = true
  · have heq : redactPathChars cs = redactedSlashChars ++ safeBasenameChars (cs.drop redactedSlashChars.length) := by
      unfold redactPathChars; simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactPathChars_redactedSlash_fixed _
  by_cases h6 : bareLocalPrefixes.any (fun p => cs == p) = true
  · have heq : redactPathChars cs = redactedTagChars := by
      unfold redactPathChars; simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactPathChars_redactedTag_fixed
  by_cases h7 : localHomePrefixes.any (fun p => hasPrefixChars p cs) = true
  · by_cases h7a : countPathParts cs ≤ 2
    · have heq : redactPathChars cs = redactedTagChars := by
        unfold redactPathChars; simp only [h1, h2, h3, h4, h5, h6, h7, h7a, Bool.false_eq_true, ite_false, ite_true]
      rw [heq]; exact redactPathChars_redactedTag_fixed
    · have heq : redactPathChars cs = redactedSlashChars ++ safeBasenameChars cs := by
        unfold redactPathChars; simp only [h1, h2, h3, h4, h5, h6, h7, h7a, Bool.false_eq_true, ite_false, ite_true]
      rw [heq]; exact redactPathChars_redactedSlash_fixed _
  by_cases h8 : (hasPrefixChars ['/'] cs || hasPrefixChars ['~', '/'] cs) = true
  · have heq : redactPathChars cs = redactedSlashChars ++ safeBasenameChars cs := by
      unfold redactPathChars; simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactPathChars_redactedSlash_fixed _
  · have heq : redactPathChars cs = cs := by
      unfold redactPathChars; simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.false_eq_true, ite_false]
    rw [heq, heq]

theorem redactPath_idempotent (p : String) :
    redactPath (redactPath p) = redactPath p := by
  unfold redactPath
  rw [String.toList_ofList, redactPathChars_idempotent]

private theorem redactPathChars_users_result (rest : List Char) :
    redactPathChars (usersPrefixChars ++ rest) = redactedTagChars ∨
    redactPathChars (usersPrefixChars ++ rest) =
      redactedSlashChars ++ safeBasenameChars (usersPrefixChars ++ rest) := by
  unfold redactPathChars
  have h1 : (usersPrefixChars ++ rest).isEmpty = false := rfl
  have h2 : hasPrefixChars libsPrefixChars (usersPrefixChars ++ rest) = false := rfl
  have h3 : hasPrefixChars systemPrefixChars (usersPrefixChars ++ rest) = false := rfl
  have h4 : ((usersPrefixChars ++ rest) == redactedTagChars) = false := rfl
  have h5 : hasPrefixChars redactedSlashChars (usersPrefixChars ++ rest) = false := rfl
  have h6 : bareLocalPrefixes.any (fun p => (usersPrefixChars ++ rest) == p) = false := by
    simp only [bareLocalPrefixes, List.any_cons, List.any_nil, Bool.or_false]
    have ha : ((usersPrefixChars ++ rest) == usersBareChars) = false := by
      cases rest <;> rfl
    have hb : ((usersPrefixChars ++ rest) == homeBareChars) = false := rfl
    have hc : ((usersPrefixChars ++ rest) == privVarBareChars) = false := rfl
    have hd : ((usersPrefixChars ++ rest) == privTmpBareChars) = false := rfl
    have he : ((usersPrefixChars ++ rest) == varFldBareChars) = false := rfl
    have hf : ((usersPrefixChars ++ rest) == volumesBareChars) = false := rfl
    simp [ha, hb, hc, hd, he, hf]
  have h7 : localHomePrefixes.any (fun p => hasPrefixChars p (usersPrefixChars ++ rest)) = true := by
    simp only [localHomePrefixes, List.any_cons, Bool.or_eq_true]
    left
    exact hasPrefixChars_append_self usersPrefixChars rest
  simp only [h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ite_false, ite_true]
  split
  · left; rfl
  · right; rfl

private theorem containsSubstr_users_no_slash (xs : List Char) (h : ∀ c ∈ xs, c ≠ '/') :
    containsSubstrChars usersPrefixChars xs = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x ≠ '/' := h x List.mem_cons_self
    have hrest : ∀ c ∈ rest, c ≠ '/' := fun c hc => h c (List.mem_cons_of_mem x hc)
    have hpre : hasPrefixChars usersPrefixChars (x :: rest) = false := by
      have hbeq : ('/' == x) = false := beq_false_of_ne (Ne.symm hx)
      simp [usersPrefixChars, hasPrefixChars, hbeq]
    change (hasPrefixChars usersPrefixChars (x :: rest) || containsSubstrChars usersPrefixChars rest) = false
    rw [hpre, ih hrest]
    rfl

private theorem not_contains_users_redactedSlash_safe (cs : List Char) :
    containsSubstrChars usersPrefixChars (redactedSlashChars ++ safeBasenameChars cs) = false := by
  have hsafe := safeBasenameChars_all_safe cs
  have hnoslash : ∀ c ∈ safeBasenameChars cs, c ≠ '/' :=
    fun c hc => isSafeNameChar_not_slash c (hsafe c hc)
  have htail := containsSubstr_users_no_slash (safeBasenameChars cs) hnoslash
  have hpreSlash : hasPrefixChars usersPrefixChars ('/' :: safeBasenameChars cs) = false := by
    cases hp : hasPrefixChars usersPrefixChars ('/' :: safeBasenameChars cs) with
    | false => rfl
    | true =>
      exfalso
      have hp' : hasPrefixChars ['U', 's', 'e', 'r', 's', '/'] (safeBasenameChars cs) = true := by
        simpa [usersPrefixChars, hasPrefixChars] using hp
      have hmem : '/' ∈ safeBasenameChars cs :=
        hasPrefixChars_mem ['U', 's', 'e', 'r', 's', '/'] (safeBasenameChars cs) hp' '/' (by decide)
      exact hnoslash '/' hmem rfl
  have hstep :
      containsSubstrChars usersPrefixChars ('/' :: safeBasenameChars cs) = false := by
    change (hasPrefixChars usersPrefixChars ('/' :: safeBasenameChars cs) ||
      containsSubstrChars usersPrefixChars (safeBasenameChars cs)) = false
    rw [hpreSlash, htail]
    rfl
  have hpeel : ∀ (c : Char) (xs : List Char), c ≠ '/' →
      containsSubstrChars usersPrefixChars xs = false →
      containsSubstrChars usersPrefixChars (c :: xs) = false := by
    intro c xs hne hxs
    have hbeq : ('/' == c) = false := beq_false_of_ne (Ne.symm hne)
    have hp : hasPrefixChars usersPrefixChars (c :: xs) = false := by
      simp [usersPrefixChars, hasPrefixChars, hbeq]
    change (hasPrefixChars usersPrefixChars (c :: xs) || containsSubstrChars usersPrefixChars xs) = false
    rw [hp, hxs]
    rfl
  unfold redactedSlashChars
  simp only [List.cons_append, List.nil_append]
  repeat (apply hpeel _ _ (by decide))
  exact hstep

private theorem usersString_toList : "/Users/".toList = usersPrefixChars := by decide

/-- Headline theorem 1: `redactPath` strips `/Users/` from any `/Users/...` path so `/Users/`
appears neither as a prefix nor anywhere inside the redacted result. -/
theorem redactPath_removes_users_prefix (rest : String) :
    hasPrefixChars usersPrefixChars (redactPath ("/Users/" ++ rest)).toList = false ∧
    containsSubstr (redactPath ("/Users/" ++ rest)) "/Users/" = false := by
  unfold redactPath containsSubstr
  rw [String.toList_ofList, String.toList_append, usersString_toList]
  rcases redactPathChars_users_result rest.toList with h | h
  · rw [h]; decide
  · rw [h]
    constructor
    · rfl
    · exact not_contains_users_redactedSlash_safe (usersPrefixChars ++ rest.toList)

/-- Headline theorem 2: `isSensitiveEnvKey` catches all core secret/token/credential key classes
(`SECRET`, `TOKEN`, `API_KEY`, `PASSWORD`, `AUTH`, `COOKIE`) case-insensitively. -/
theorem isSensitiveEnvKey_catches_secret_token :
    isSensitiveEnvKey "SECRET" = true ∧
    isSensitiveEnvKey "TOKEN" = true ∧
    isSensitiveEnvKey "API_KEY" = true ∧
    isSensitiveEnvKey "PASSWORD" = true ∧
    isSensitiveEnvKey "AUTH" = true ∧
    isSensitiveEnvKey "COOKIE" = true ∧
    isSensitiveEnvKey "OPENAI_API_KEY" = true ∧
    isSensitiveEnvKey "GITHUB_TOKEN" = true ∧
    isSensitiveEnvKey "my_secret_value" = true ∧
    isSensitiveEnvKey "session_cookie" = true := by
  decide

theorem isSensitiveEnvKey_of_pattern (k pat : String)
    (hpat : pat ∈ sensitiveEnvPatterns)
    (hsub : containsSubstr (toUpperAscii k) pat = true) :
    isSensitiveEnvKey k = true := by
  unfold isSensitiveEnvKey
  exact List.any_eq_true.mpr ⟨pat, hpat, hsub⟩

/-- Headline theorem 3: every `(k, v)` remaining after `redactEnv` is guaranteed non-sensitive. -/
theorem redactEnv_drops_all_sensitive (env : List (String × String)) (k v : String)
    (hmem : (k, v) ∈ redactEnv env) : isSensitiveEnvKey k = false := by
  unfold redactEnv at hmem
  rcases List.mem_map.mp hmem with ⟨⟨k', v'⟩, hfilt, heq⟩
  cases heq
  have hkeep := (List.mem_filter.mp hfilt).2
  simpa [Bool.not_eq_true'] using hkeep

/-! ### Idempotence Proofs for Token Redaction, Env Redaction, and `redactRecord` -/

private theorem redactPathChars_nonempty (tok : List Char) (hne : tok.isEmpty = false) :
    (redactPathChars tok).isEmpty = false := by
  unfold redactPathChars
  simp only [hne, Bool.false_eq_true, ite_false]
  by_cases h2 : hasPrefixChars libsPrefixChars tok = true
  · simp only [h2, ite_true]; exact hne
  simp only [h2]
  by_cases h3 : hasPrefixChars systemPrefixChars tok = true
  · simp only [h3, ite_true]; exact hne
  simp only [h3]
  by_cases h4 : (tok == redactedTagChars) = true
  · simp only [h4, ite_true]; rfl
  simp only [h4]
  by_cases h5 : hasPrefixChars redactedSlashChars tok = true
  · simp only [h5, ite_true]; rfl
  simp only [h5]
  by_cases h6 : bareLocalPrefixes.any (fun p => tok == p) = true
  · simp only [h6, ite_true]; rfl
  simp only [h6]
  by_cases h7 : localHomePrefixes.any (fun p => hasPrefixChars p tok) = true
  · simp only [h7, ite_true]
    by_cases h7a : countPathParts tok ≤ 2
    · simp only [h7a, ite_true]; rfl
    · simp only [h7a, ite_false]; rfl
  simp only [h7]
  by_cases h8 : (hasPrefixChars ['/'] tok || hasPrefixChars ['~', '/'] tok) = true
  · simp only [h8, ite_true]; rfl
  simp only [h8]
  exact hne

private theorem redactTokenChars_nonempty (tok : List Char) (hne : tok.isEmpty = false) :
    (redactTokenChars tok).isEmpty = false := by
  unfold redactTokenChars
  simp only [hne, Bool.false_eq_true, ite_false]
  by_cases h2 : (tok == redactedTagChars) = true
  · simp only [h2, ite_true]; rfl
  simp only [h2]
  by_cases h3 : hasPrefixChars redactedSlashChars tok = true
  · simp only [h3, ite_true]; rfl
  simp only [h3]
  by_cases h4 : (tok == hostTagChars) = true
  · simp only [h4, ite_true]; rfl
  simp only [h4]
  by_cases h5 : (isLocalHomePathChars tok || hasPrefixChars ['~', '/'] tok) = true
  · simp only [h5, ite_true]; exact redactPathChars_nonempty tok hne
  simp only [h5]
  by_cases h6 : isLocalHostTokenChars tok = true
  · simp only [h6, ite_true]; rfl
  simp only [h6]
  exact hne

private theorem redactedTagChars_no_delim : ∀ c ∈ redactedTagChars, isDelim c = false := by
  intro c hc
  simp only [redactedTagChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem redactedSlashChars_no_delim : ∀ c ∈ redactedSlashChars, isDelim c = false := by
  intro c hc
  simp only [redactedSlashChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hostTagChars_no_delim : ∀ c ∈ hostTagChars, isDelim c = false := by
  intro c hc
  simp only [hostTagChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem redactedSlash_safe_no_delim (cs : List Char) :
    ∀ c ∈ redactedSlashChars ++ safeBasenameChars cs, isDelim c = false := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact redactedSlashChars_no_delim c h1
  · exact isSafeNameChar_not_delim c (safeBasenameChars_all_safe cs c h2)

private theorem redactPathChars_no_delim (cs : List Char) (h : ∀ c ∈ cs, isDelim c = false) :
    ∀ c ∈ redactPathChars cs, isDelim c = false := by
  unfold redactPathChars
  split
  · intro c hc; cases hc
  · split
    · exact h
    · split
      · exact h
      · split
        · exact redactedTagChars_no_delim
        · split
          · exact redactedSlash_safe_no_delim _
          · split
            · exact redactedTagChars_no_delim
            · split
              · split
                · exact redactedTagChars_no_delim
                · exact redactedSlash_safe_no_delim _
              · split
                · exact redactedSlash_safe_no_delim _
                · exact h

private theorem redactTokenChars_no_delim (tok : List Char) (h : ∀ c ∈ tok, isDelim c = false) :
    ∀ c ∈ redactTokenChars tok, isDelim c = false := by
  unfold redactTokenChars
  split
  · intro c hc; cases hc
  · split
    · exact redactedTagChars_no_delim
    · split
      · exact redactedSlash_safe_no_delim _
      · split
        · exact hostTagChars_no_delim
        · split
          · exact redactPathChars_no_delim tok h
          · split
            · exact hostTagChars_no_delim
            · exact h

private theorem redactTokenChars_redactedSlash_fixed (cs : List Char) :
    redactTokenChars (redactedSlashChars ++ safeBasenameChars cs) =
      redactedSlashChars ++ safeBasenameChars cs := by
  have hne : (safeBasenameChars cs).isEmpty = false := safeBasenameChars_nonempty cs
  cases hb : safeBasenameChars cs with
  | nil => simp [hb] at hne
  | cons b bs =>
    have hidem : safeBasenameChars (b :: bs) = b :: bs := by
      rw [← hb]; exact safeBasenameChars_idempotent cs
    have hdrop : (redactedSlashChars ++ (b :: bs)).drop redactedSlashChars.length = b :: bs :=
      List.drop_left
    unfold redactTokenChars
    have h1 : (redactedSlashChars ++ (b :: bs)).isEmpty = false := rfl
    have h2 : (redactedSlashChars ++ (b :: bs) == redactedTagChars) = false := rfl
    have h3 : hasPrefixChars redactedSlashChars (redactedSlashChars ++ (b :: bs)) = true :=
      hasPrefixChars_append_self redactedSlashChars (b :: bs)
    simp only [h1, h2, h3, Bool.false_eq_true, ite_false, ite_true]
    rw [hdrop, hidem]

private theorem redactTokenChars_redactedTag_fixed :
    redactTokenChars redactedTagChars = redactedTagChars := by decide

private theorem redactTokenChars_hostTag_fixed :
    redactTokenChars hostTagChars = hostTagChars := by decide

private theorem redactTokenChars_idempotent (tok : List Char) :
    redactTokenChars (redactTokenChars tok) = redactTokenChars tok := by
  by_cases h1 : tok.isEmpty = true
  · have heq : redactTokenChars tok = [] := by unfold redactTokenChars; simp only [h1, ite_true]
    rw [heq]; rfl
  by_cases h2 : (tok == redactedTagChars) = true
  · have heq : redactTokenChars tok = redactedTagChars := by
      unfold redactTokenChars; simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactTokenChars_redactedTag_fixed
  by_cases h3 : hasPrefixChars redactedSlashChars tok = true
  · have heq : redactTokenChars tok = redactedSlashChars ++ safeBasenameChars (tok.drop redactedSlashChars.length) := by
      unfold redactTokenChars; simp only [h1, h2, h3, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactTokenChars_redactedSlash_fixed _
  by_cases h4 : (tok == hostTagChars) = true
  · have heq : redactTokenChars tok = hostTagChars := by
      unfold redactTokenChars; simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactTokenChars_hostTag_fixed
  by_cases h5 : (isLocalHomePathChars tok || hasPrefixChars ['~', '/'] tok) = true
  · have heq : redactTokenChars tok = redactPathChars tok := by
      unfold redactTokenChars; simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]
    have hnotLibs : hasPrefixChars libsPrefixChars tok = false := by
      rcases Bool.or_eq_true_iff.mp h5 with hhome | htilde
      · unfold isLocalHomePathChars at hhome
        rcases Bool.or_eq_true_iff.mp hhome with hbare | hpre
        · simp only [bareLocalPrefixes, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq] at hbare
          rcases hbare with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [localHomePrefixes, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true] at hpre
          cases tok with
          | nil => simp at h1
          | cons c cs =>
            rcases hpre with hp | hp | hp | hp | hp | hp <;>
            · simp [usersPrefixChars, homePrefixChars, privVarPrefixChars,
                    privTmpPrefixChars, varFldPrefixChars, volumesPrefixChars,
                    hasPrefixChars] at hp
              rw [← hp.1]; rfl
      · cases tok with
        | nil => simp [hasPrefixChars] at htilde
        | cons c cs => simp [hasPrefixChars] at htilde; rw [← htilde.1]; rfl
    have hnotSys : hasPrefixChars systemPrefixChars tok = false := by
      rcases Bool.or_eq_true_iff.mp h5 with hhome | htilde
      · unfold isLocalHomePathChars at hhome
        rcases Bool.or_eq_true_iff.mp hhome with hbare | hpre
        · simp only [bareLocalPrefixes, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq] at hbare
          rcases hbare with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [localHomePrefixes, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true] at hpre
          cases tok with
          | nil => simp at h1
          | cons c1 cs1 =>
            cases cs1 with
            | nil =>
              rcases hpre with hp | hp | hp | hp | hp | hp <;>
                simp [usersPrefixChars, homePrefixChars, privVarPrefixChars,
                      privTmpPrefixChars, varFldPrefixChars, volumesPrefixChars,
                      hasPrefixChars] at hp
            | cons c2 cs2 =>
              rcases hpre with hp | hp | hp | hp | hp | hp <;>
              · simp [usersPrefixChars, homePrefixChars, privVarPrefixChars,
                      privTmpPrefixChars, varFldPrefixChars, volumesPrefixChars,
                      hasPrefixChars] at hp
                rw [← hp.1, ← hp.2.1]; rfl
      · cases tok with
        | nil => simp [hasPrefixChars] at htilde
        | cons c cs => simp [hasPrefixChars] at htilde; rw [← htilde.1]; rfl
    have hres : redactPathChars tok = redactedTagChars ∨
        redactPathChars tok = redactedSlashChars ++ safeBasenameChars tok := by
      unfold redactPathChars
      simp only [h1, hnotLibs, hnotSys, h2, h3, Bool.false_eq_true, ite_false]
      by_cases hbare : bareLocalPrefixes.any (fun p => tok == p) = true
      · left; simp only [hbare, ite_true]
      simp only [hbare, Bool.false_eq_true, ite_false]
      by_cases hpre : localHomePrefixes.any (fun p => hasPrefixChars p tok) = true
      · simp only [hpre, ite_true]
        by_cases hle : countPathParts tok ≤ 2
        · left; simp only [hle, ite_true]
        · right; simp only [hle, ite_false]
      simp only [hpre, Bool.false_eq_true, ite_false]
      have htilde : (hasPrefixChars ['/'] tok || hasPrefixChars ['~', '/'] tok) = true := by
        rcases Bool.or_eq_true_iff.mp h5 with hhome | ht
        · unfold isLocalHomePathChars at hhome
          simp [hbare, hpre] at hhome
        · simp [ht]
      right; simp only [htilde, ite_true]
    rcases hres with hEq | hEq
    · rw [hEq]; exact redactTokenChars_redactedTag_fixed
    · rw [hEq]; exact redactTokenChars_redactedSlash_fixed tok
  by_cases h6 : isLocalHostTokenChars tok = true
  · have heq : redactTokenChars tok = hostTagChars := by
      unfold redactTokenChars; simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ite_false, ite_true]
    rw [heq]; exact redactTokenChars_hostTag_fixed
  · have heq : redactTokenChars tok = tok := by
      unfold redactTokenChars; simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ite_false]
    rw [heq, heq]

/-- Well-formed token streams produced by `splitTokens`. -/
private inductive WfTokens : Bool → List (Sum Char (List Char)) → Prop where
  | nil (prevWord : Bool) : WfTokens prevWord []
  | delim (prevWord : Bool) (c : Char) (rest : List (Sum Char (List Char))) :
      isDelim c = true → WfTokens false rest → WfTokens prevWord (.inl c :: rest)
  | word (tok : List Char) (rest : List (Sum Char (List Char))) :
      tok.isEmpty = false → (∀ c ∈ tok, isDelim c = false) →
      WfTokens true rest → WfTokens false (.inr tok :: rest)

private theorem splitTokensGo_wf (cur cs : List Char)
    (hcur : ∀ c ∈ cur, isDelim c = false) :
    WfTokens false (splitTokensGo cur cs) := by
  induction cs generalizing cur with
  | nil =>
    unfold splitTokensGo
    split
    · exact WfTokens.nil false
    · rename_i hne
      apply WfTokens.word cur.reverse []
      · cases cur with
        | nil => simp at hne
        | cons _ _ => simp
      · intro c hc
        exact hcur c (List.mem_reverse.mp hc)
      · exact WfTokens.nil true
  | cons c rest ih =>
    unfold splitTokensGo
    by_cases hd : isDelim c = true
    · simp only [hd, ite_true]
      split
      · exact WfTokens.delim false c _ hd (ih [] (by intro _ hx; cases hx))
      · rename_i hne
        apply WfTokens.word cur.reverse (.inl c :: splitTokensGo [] rest)
        · cases cur with
          | nil => simp at hne
          | cons _ _ => simp
        · intro x hx; exact hcur x (List.mem_reverse.mp hx)
        · exact WfTokens.delim true c _ hd (ih [] (by intro _ hx; cases hx))
    · simp only [hd, Bool.false_eq_true, ite_false]
      have hcd : isDelim c = false := by
        cases hc : isDelim c with
        | false => rfl
        | true => exact False.elim (hd hc)
      apply ih (c :: cur)
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hm
      · exact hcd
      · exact hcur x hm

private theorem splitTokensGo_append_nodelim (cur tok rest : List Char)
    (htok : ∀ c ∈ tok, isDelim c = false) :
    splitTokensGo cur (tok ++ rest) = splitTokensGo (tok.reverse ++ cur) rest := by
  induction tok generalizing cur with
  | nil => simp
  | cons c cs ih =>
    have hc : isDelim c = false := htok c List.mem_cons_self
    have hcs : ∀ x ∈ cs, isDelim x = false := fun x hx => htok x (List.mem_cons_of_mem c hx)
    simp only [List.cons_append, splitTokensGo, hc, Bool.false_eq_true, ite_false]
    rw [ih (c :: cur) hcs]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitTokens_joinTokens_of_wf :
    ∀ (prevWord : Bool) (ts : List (Sum Char (List Char))),
      WfTokens prevWord ts →
      (prevWord = false → splitTokensGo [] (joinTokens ts) = ts) ∧
      (∀ cur : List Char, cur.isEmpty = false → prevWord = true →
        splitTokensGo cur (joinTokens ts) = .inr cur.reverse :: ts) := by
  intro prevWord ts hwf
  induction hwf with
  | nil prevWord =>
    constructor
    · intro _; rfl
    · intro cur hne _; simp [joinTokens, splitTokensGo, hne]
  | delim prevWord c rest hd _ ih =>
    constructor
    · intro _
      simp [joinTokens, splitTokensGo, hd, ih.1 rfl]
    · intro cur hne _
      simp [joinTokens, splitTokensGo, hd, hne, ih.1 rfl]
  | word tok rest hne hnodelim _ ih =>
    constructor
    · intro _
      simp only [joinTokens]
      rw [splitTokensGo_append_nodelim [] tok (joinTokens rest) hnodelim]
      simp only [List.append_nil]
      have hrevne : tok.reverse.isEmpty = false := by
        cases tok with
        | nil => simp at hne
        | cons _ _ => simp
      rw [ih.2 tok.reverse hrevne rfl, List.reverse_reverse]
    · intro _ _ hfalse; cases hfalse

private theorem map_wfTokens_redactToken :
    ∀ (prevWord : Bool) (ts : List (Sum Char (List Char))),
      WfTokens prevWord ts →
      WfTokens prevWord (ts.map (Sum.map id redactTokenChars)) := by
  intro prevWord ts hwf
  induction hwf with
  | nil p => exact WfTokens.nil p
  | delim p c rest hd _ ih =>
    exact WfTokens.delim p c _ hd ih
  | word tok rest hne hnodelim _ ih =>
    exact WfTokens.word (redactTokenChars tok) _
      (redactTokenChars_nonempty tok hne)
      (redactTokenChars_no_delim tok hnodelim)
      ih

private theorem redactEmbeddedPathsChars_idempotent (cs : List Char) :
    redactEmbeddedPathsChars (redactEmbeddedPathsChars cs) = redactEmbeddedPathsChars cs := by
  unfold redactEmbeddedPathsChars
  have hwf1 : WfTokens false (splitTokens cs) :=
    splitTokensGo_wf [] cs (by intro _ h; cases h)
  have hwf2 : WfTokens false ((splitTokens cs).map (Sum.map id redactTokenChars)) :=
    map_wfTokens_redactToken false (splitTokens cs) hwf1
  have hround : splitTokens (joinTokens ((splitTokens cs).map (Sum.map id redactTokenChars))) =
      (splitTokens cs).map (Sum.map id redactTokenChars) :=
    (splitTokens_joinTokens_of_wf false _ hwf2).1 rfl
  rw [hround, List.map_map]
  congr 1
  apply List.map_congr_left
  intro elem _
  cases elem with
  | inl c => rfl
  | inr tok =>
    simp only [Function.comp_apply, Sum.map_inr, redactTokenChars_idempotent]

theorem redactEmbeddedPaths_idempotent (s : String) :
    redactEmbeddedPaths (redactEmbeddedPaths s) = redactEmbeddedPaths s := by
  unfold redactEmbeddedPaths
  rw [String.toList_ofList, redactEmbeddedPathsChars_idempotent]

theorem redactHostname_idempotent (h : String) :
    redactHostname (redactHostname h) = redactHostname h := by
  unfold redactHostname
  split
  · rfl
  · rfl

theorem redactUsername_idempotent (u : String) :
    redactUsername (redactUsername u) = redactUsername u := by
  unfold redactUsername
  split
  · rfl
  · rfl

theorem redactEnvValue_idempotent (k v : String) :
    redactEnvValue k (redactEnvValue k v) = redactEnvValue k v := by
  unfold redactEnvValue
  split
  · split
    · simp
    · simp
  · split
    · exact redactHostname_idempotent v
    · split
      · exact redactUsername_idempotent v
      · split
        · exact redactPath_idempotent v
        · exact redactEmbeddedPaths_idempotent v

theorem redactEnv_idempotent (env : List (String × String)) :
    redactEnv (redactEnv env) = redactEnv env := by
  unfold redactEnv
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    by_cases hs : isSensitiveEnvKey k = true
    · simp [hs, ih]
    · have hsf : isSensitiveEnvKey k = false := by
        cases hb : isSensitiveEnvKey k with
        | false => rfl
        | true => exact False.elim (hs hb)
      simp [hsf, redactEnvValue_idempotent, ih]

/-- Headline theorem 4: deterministic redaction is strictly idempotent (`redact ∘ redact = redact`). -/
theorem redact_idempotent (cfg : RedactConfig) (r : RedactableRecord) :
    redactRecord cfg (redactRecord cfg r) = redactRecord cfg r := by
  unfold redactRecord
  simp only [RedactableRecord.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases cfg.redactPaths <;> simp [redactPath_idempotent]
  · cases cfg.redactPaths <;> simp [redactEmbeddedPaths_idempotent]
  · cases cfg.redactHostnames <;> simp [redactHostname_idempotent]
  · cases cfg.redactUsernames <;> simp [redactUsername_idempotent]
  · cases cfg.redactPaths
    · simp
    · by_cases h : r.cwd.isEmpty = true <;> simp [h]
  · cases cfg.redactPaths
    · simp
    · by_cases h : r.argv.isEmpty = true <;> simp [h]
  · cases cfg.redactEnvVars <;> simp [redactEnv_idempotent]
  · cases cfg.redactPayloads
    · simp
    · by_cases h : r.payloadBytes ≥ cfg.payloadMinBytes <;> simp [h]

/-! ## JSON & JSONL Redaction (for `rec pack` and `report-fp`) -/

private def opaqueDataKeys : List String := ["data", "data_before", "data_b64"]
private def weightPayloadKeys : List String := ["data", "data_before", "data_b64", "blob", "blob_before"]

private def b64ApproxDecodedLen (s : String) : Nat :=
  if s.isEmpty then 0
  else
    let pad := if s.endsWith "==" then 2 else if s.endsWith "=" then 1 else 0
    (s.length * 3 / 4) - pad

private def jsonObjNat? (j : Json) (k : String) : Option Nat :=
  match (j.getObjVal? k).toOption with
  | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

private def jsonBindingPayloadBytes (j : Json) : Nat :=
  let s1 := (jsonObjNat? j "length").getD 0
  let s2 := (jsonObjNat? j "len").getD 0
  let s3 := match (j.getObjVal? "data").toOption with | some (.str s) => b64ApproxDecodedLen s | _ => 0
  let s4 := match (j.getObjVal? "data_before").toOption with | some (.str s) => b64ApproxDecodedLen s | _ => 0
  let s5 := match (j.getObjVal? "blob").toOption with | some bl => (jsonObjNat? bl "len").getD 0 | _ => 0
  max s1 (max s2 (max s3 (max s4 s5)))

private def hasWeightPayload (j : Json) : Bool :=
  weightPayloadKeys.any (fun k => ((j.getObjVal? k).toOption).isSome)

private def redactBindingJson (cfg : RedactConfig) (j : Json) : Json :=
  match j with
  | .obj kvs =>
    if cfg.redactPayloads && hasWeightPayload j && jsonBindingPayloadBytes j ≥ cfg.payloadMinBytes then
      let kept := kvs.toList.filter (fun (k, _) => !weightPayloadKeys.contains k && k != "data_valid")
      Json.mkObj (kept ++ [("data_valid", .bool false)])
    else j
  | other => other

private def redactEnvJsonObj (cfg : RedactConfig) (kvs : List (String × Json)) : Json :=
  let entries := kvs.filterMap fun (k, v) =>
    if cfg.redactEnvVars && isSensitiveEnvKey k then none
    else
      let v' := match v with
        | .str s => .str (redactEnvValue k s)
        | other => other
      some (k, v')
  Json.mkObj entries

/-- Fuel-bounded total JSON tree redactor (zero `partial def`). -/
def redactJsonFuel : Nat → RedactConfig → Json → Json
  | 0, _, j => j
  | fuel + 1, cfg, j =>
    match j with
    | .str s => if cfg.redactPaths then .str (redactEmbeddedPaths s) else .str s
    | .arr items => .arr (items.map (redactJsonFuel fuel cfg))
    | .obj kvs =>
      let pairs := kvs.toList.filterMap fun (k, v) =>
        if cfg.redactEnvVars && k == "env" then
          match v with
          | .obj envKvs => some (k, redactEnvJsonObj cfg envKvs.toList)
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if opaqueDataKeys.contains k then
          some (k, v)
        else if cfg.redactPaths && (k == "cwd" || k == "cmd") then
          match v with
          | .str s => some (k, .str (if s.isEmpty then "" else "<redacted>"))
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if cfg.redactPaths && (k == "argv" || k == "command") then
          match v with
          | .str s => some (k, .str (if s.isEmpty then "" else "<redacted>"))
          | .arr a => some (k, if a.isEmpty then .arr #[] else .arr #[.str "<redacted>"])
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if cfg.redactPaths && (k == "library_path" || k == "path" || k == "executable" ||
            k == "caller_image" || k == "loader_image") then
          match v with
          | .str s => some (k, .str (redactPath s))
          | .arr a => some (k, .arr (a.map fun x => match x with | .str s => .str (redactPath s) | _ => redactJsonFuel fuel cfg x))
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if cfg.redactHostnames && (k == "hostname" || k == "host" || k == "computer_name") then
          match v with
          | .str s => some (k, .str (redactHostname s))
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if cfg.redactUsernames && (k == "username" || k == "user") then
          match v with
          | .str s => some (k, .str (redactUsername s))
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if cfg.redactPayloads && (k == "buffers" || k == "resources" ||
            k == "vertex_buffers" || k == "fragment_buffers" ||
            k == "object_buffers" || k == "mesh_buffers") then
          match v with
          | .arr a => some (k, .arr (a.map fun item => redactJsonFuel fuel cfg (redactBindingJson cfg item)))
          | _ => some (k, redactJsonFuel fuel cfg v)
        else if cfg.redactPayloads && k == "payload_preview" then
          some (k, .str "<redacted>")
        else
          some (k, redactJsonFuel fuel cfg v)
      Json.mkObj pairs
    | other => other

/-- Recursively redact a JSON value according to `RedactConfig`, matching `airlean/record/pack.py`
and `report-fp` guarantees. -/
def redactJson (cfg : RedactConfig) (j : Json) : Json :=
  redactJsonFuel 128 cfg j

/-- Redact every JSON line in a JSONL string (passing malformed lines through embedded-path
redaction so no machine-local paths leak even on torn lines). -/
def redactJsonl (cfg : RedactConfig) (text : String) : String :=
  let lines := text.splitOn "\n"
  let out := lines.map fun raw =>
    let t := raw.trimAscii.toString
    if t.isEmpty then ""
    else
      match AIRLean.Verdict.JsonLax.parse t with
      | .ok j => (redactJson cfg j).compress
      | .error _ => if cfg.redactPaths then redactEmbeddedPaths t else t
  String.intercalate "\n" out

end AIRLean.Rec.Redact
