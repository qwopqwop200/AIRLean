import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Deterministic Redaction Engine (for `rec pack` & `report-fp`)

Deterministically redacts machine-local paths (`/Users/<name>/...`, `/home/<name>/...`,
private-var/tmp, var-folders, and mounted volume paths), usernames,
hostnames, sensitive environment variables (`API_KEY`, `TOKEN`, `SECRET`, `PASSWORD`, `AUTH`,
`COOKIE`, ...), and optional large payload previews / weight buffers while preserving
portable analysis metadata (`libs/...`, `/System/...`, `gpu_family`, `macos`, `metal`).

Headline theorems (proved in `AIRLean.Rec.RedactProofs`, standard 3 axioms only, zero `sorry`, zero `partial def`):
- `redactPath_removes_users_prefix`
- `isSensitiveEnvKey_catches_secret_token`
- `redactEnv_drops_all_sensitive`
- `redact_idempotent`
-/

namespace AIRLean.Rec.Redact
open Lean AIRLean.JsonUtil

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def toUpperChar (c : Char) : Char := if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c
def toUpperAscii (s : String) : String := String.ofList (s.toList.map toUpperChar)
def isSafeNameChar (c : Char) : Bool :=
  isAsciiUpper c || isAsciiLower c || isAsciiDigit c || c == '.' || c == '_' || c == '-'

def isDelim (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '"' || c == '\'' || c == '`' || c == ',' || c == ';' ||
  c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' || c == ':' || c == '='

def hasPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, c :: cs => p == c && hasPrefixChars ps cs

def hasSuffixChars (suf cs : List Char) : Bool := hasPrefixChars suf.reverse cs.reverse

def containsSubstrChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | needle, c :: cs => hasPrefixChars needle (c :: cs) || containsSubstrChars needle cs

def containsSubstr (haystack needle : String) : Bool := containsSubstrChars needle.toList haystack.toList

def lastSegmentGo (cur : List Char) : List Char → List Char
  | [] => cur.reverse
  | c :: rest => if c == '/' then lastSegmentGo [] rest else lastSegmentGo (c :: cur) rest

def lastSegmentChars (cs : List Char) : List Char := lastSegmentGo [] cs
def sanitizeNameChars (cs : List Char) : List Char := cs.map fun c => if isSafeNameChar c then c else '_'
def safeBasenameChars (cs : List Char) : List Char :=
  if (lastSegmentChars cs).isEmpty then ['f', 'i', 'l', 'e'] else sanitizeNameChars (lastSegmentChars cs)

def toLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def hasDotDotSegmentGo (cur : List Char) : List Char → Bool
  | [] => cur == ['.', '.']
  | '/' :: rest => cur == ['.', '.'] || hasDotDotSegmentGo [] rest
  | c :: rest => hasDotDotSegmentGo (c :: cur) rest

def hasDotDotSegment (cs : List Char) : Bool := hasDotDotSegmentGo [] cs

-- Explicit char-list constants (avoids expanding `String.toList` UTF-8 decoding inside proofs).
def usersBareChars : List Char := ['/', 'U', 's', 'e', 'r', 's']
def usersPrefixChars : List Char := usersBareChars ++ ['/']
def bareLocalPrefixes : List (List Char) := [
  usersBareChars,
  ['/', 'h', 'o', 'm', 'e'],
  ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 'v', 'a', 'r'],
  ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 't', 'm', 'p'],
  ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 'e', 't', 'c'],
  ['/', 'v', 'a', 'r', '/', 'f', 'o', 'l', 'd', 'e', 'r', 's'],
  ['/', 'v', 'a', 'r', '/', 't', 'm', 'p'],
  ['/', 't', 'm', 'p'],
  ['/', 'o', 'p', 't'],
  ['/', 'V', 'o', 'l', 'u', 'm', 'e', 's']
]
def bareLocalPrefixesLower : List (List Char) := bareLocalPrefixes.map (·.map toLowerChar)
def localHomePrefixes : List (List Char) := bareLocalPrefixes.map (· ++ ['/'])
def localHomePrefixesLower : List (List Char) := bareLocalPrefixesLower.map (· ++ ['/'])
def fileUriPrefixLower : List Char := ['f', 'i', 'l', 'e', ':', '/', '/']
def redactedTagChars : List Char := ['<', 'r', 'e', 'd', 'a', 'c', 't', 'e', 'd', '>']
def redactedSlashChars : List Char := redactedTagChars ++ ['/']
def libsPrefixChars : List Char := ['l', 'i', 'b', 's', '/']
def systemPrefixChars : List Char := ['/', 'S', 'y', 's', 't', 'e', 'm', '/']
def hostTagChars : List Char := ['<', 'h', 'o', 's', 't', '>']

def countPathPartsGo (inPart : Bool) (acc : Nat) : List Char → Nat
  | [] => acc
  | '/' :: rest => countPathPartsGo false acc rest
  | _ :: rest => countPathPartsGo true (if inPart then acc else acc + 1) rest

def countPathParts (cs : List Char) : Nat := countPathPartsGo false 0 cs

def isLocalHomePathChars (cs : List Char) : Bool :=
  let lo := cs.map toLowerChar
  bareLocalPrefixesLower.any (lo == ·) || localHomePrefixesLower.any (hasPrefixChars · lo)

def containsLocalHomeSubstrChars (cs : List Char) : Bool :=
  let lo := cs.map toLowerChar
  localHomePrefixesLower.any (containsSubstrChars · lo)

/-- Deterministic character-level path redaction (`Cmd.RecCmd`). -/
def redactPathChars (cs : List Char) : List Char :=
  let lo := cs.map toLowerChar
  if cs.isEmpty then []
  else if (hasPrefixChars libsPrefixChars cs || hasPrefixChars systemPrefixChars cs) && !hasDotDotSegment cs then cs
  else if cs == redactedTagChars then redactedTagChars
  else if hasPrefixChars redactedSlashChars cs then
    redactedSlashChars ++ safeBasenameChars (cs.drop redactedSlashChars.length)
  else if bareLocalPrefixesLower.any (lo == ·) then redactedTagChars
  else if localHomePrefixesLower.any (hasPrefixChars · lo) then
    if countPathParts cs ≤ 2 then redactedTagChars else redactedSlashChars ++ safeBasenameChars cs
  else if containsLocalHomeSubstrChars cs then
    redactedSlashChars ++ safeBasenameChars cs
  else if hasPrefixChars ['/'] cs || hasPrefixChars ['~', '/'] cs || hasDotDotSegment cs then
    redactedSlashChars ++ safeBasenameChars cs
  else cs

def redactPath (path : String) : String := String.ofList (redactPathChars path.toList)
def redactHostname (host : String) : String := if host.isEmpty then "" else "<host>"
def redactUsername (user : String) : String := if user.isEmpty then "" else "<user>"

def localHostSuffixes : List (List Char) :=
  [['.', 'l', 'o', 'c', 'a', 'l'], ['.', 'l', 'a', 'n'], ['.', 'i', 'n', 't', 'e', 'r', 'n', 'a', 'l'], ['.', 'c', 'o', 'r', 'p']]

def isLocalHostTokenChars (tok : List Char) : Bool :=
  let lo := tok.map toLowerChar
  let stripped := match lo.reverse with | '.' :: rest => rest.reverse | _ => lo
  localHostSuffixes.any fun suf => decide (stripped.length > suf.length) && hasSuffixChars suf stripped

def redactTokenChars (tok : List Char) : List Char :=
  if tok.isEmpty then []
  else if (hasPrefixChars libsPrefixChars tok || hasPrefixChars systemPrefixChars tok) && !hasDotDotSegment tok then tok
  else if tok == redactedTagChars then redactedTagChars
  else if hasPrefixChars redactedSlashChars tok then
    redactedSlashChars ++ safeBasenameChars (tok.drop redactedSlashChars.length)
  else if tok == hostTagChars then hostTagChars
  else if isLocalHomePathChars tok || hasPrefixChars ['~', '/'] tok || containsLocalHomeSubstrChars tok ||
      ((hasPrefixChars libsPrefixChars tok || hasPrefixChars systemPrefixChars tok) && hasDotDotSegment tok) then
    redactPathChars tok
  else if isLocalHostTokenChars tok then hostTagChars
  else tok

def splitTokensGo (cur : List Char) : List Char → List (Sum Char (List Char))
  | [] => if cur.isEmpty then [] else [.inr cur.reverse]
  | c :: rest =>
    if isDelim c then
      if cur.isEmpty then .inl c :: splitTokensGo [] rest
      else .inr cur.reverse :: .inl c :: splitTokensGo [] rest
    else splitTokensGo (c :: cur) rest

def splitTokens (cs : List Char) : List (Sum Char (List Char)) := splitTokensGo [] cs

def joinTokens : List (Sum Char (List Char)) → List Char
  | [] => []
  | .inl c :: rest => c :: joinTokens rest
  | .inr tok :: rest => tok ++ joinTokens rest

def redactEmbeddedPathsChars (cs : List Char) : List Char :=
  joinTokens ((splitTokens cs).map (Sum.map id redactTokenChars))

/-- Redact embedded machine-local paths and `.local`/`.lan`/`.internal`/`.corp` hostnames. -/
def redactEmbeddedPaths (s : String) : String := String.ofList (redactEmbeddedPathsChars s.toList)

def sensitiveEnvPatterns : List String :=
  [ "API_KEY", "APIKEY", "API-KEY", "TOKEN", "SECRET", "PASSWORD", "PASSWD", "AUTH",
    "COOKIE", "CREDENTIAL", "PRIVATE_KEY", "SESSION_ID", "ACCESS_KEY", "BEARER",
    "GH_PAT", "AWS_SESSION", "DATABASE_URL", "REDIS_URL", "SENTRY_DSN",
    "CLIENT_KEY", "SIGNING_KEY", "SSH_KEY", "JWT", "OPENAI_KEY", "ANTHROPIC_KEY" ]

/-- True iff environment variable key `k` matches any sensitive secret/credential pattern. -/
def isSensitiveEnvKey (k : String) : Bool :=
  let ku := toUpperAscii k
  sensitiveEnvPatterns.any (fun pat => containsSubstr ku pat)

def redactEnvValue (k v : String) : String :=
  let ku := toUpperAscii k
  if ["CWD", "WORKDIR"].contains ku then (if v.isEmpty then "" else "<redacted>")
  else if ["HOST", "HOSTNAME", "COMPUTER_NAME", "MACHINE_HOST"].contains ku then redactHostname v
  else if ["USER", "USERNAME", "LOGNAME"].contains ku then redactUsername v
  else if ["EXECUTABLE", "HOME", "TMPDIR", "PATH", "PWD", "OLDPWD"].contains ku then redactPath v
  else redactEmbeddedPaths v

/-- Drop all sensitive env vars and deterministically redact remaining env values. -/
def redactEnv (env : List (String × String)) : List (String × String) :=
  (env.filter fun (k, _) => !isSensitiveEnvKey k).map fun (k, v) => (k, redactEnvValue k v)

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
    payloadPreview := if cfg.redactPayloads && r.payloadBytes ≥ cfg.payloadMinBytes then none else r.payloadPreview,
    payloadBytes := r.payloadBytes }

private def opaqueDataKeys : List String := ["data", "data_before", "data_b64"]
private def weightPayloadKeys : List String := ["data", "data_before", "data_b64", "blob", "blob_before"]
private def pathFieldKeys : List String :=
  ["library_path", "path", "executable", "caller_image", "loader_image",
   "metallib", "recording", "dylib", "out_dir"]

private def isTokenStopCharNoBs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '"' || c == '\'' ||
  c == ',' || c == ';' || c == ')' || c == ']' || c == '}' || c == '<' || c == '>'

private def isUrlAuthorityStop (c : Char) : Bool :=
  isTokenStopCharNoBs c || c == '/' || c == '?' || c == '#' || c == '\\'

private def isSecretEscapeStop (c : Char) : Bool :=
  c == '"' || c == '\'' || c == 'n' || c == 'r' || c == 't'

/-- Consume a secret token, stopping at delimiters and escape sequences (`\"`, `\'`, `\n`, `\r`, `\t`)
    while keeping literal `\x` pairs inside the redacted span so trailing halves never leak. -/
private def takeSecretTokenGo (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '\\' :: [] => (acc.reverse, ['\\'])
  | '\\' :: c :: rest =>
    if isSecretEscapeStop c then (acc.reverse, '\\' :: c :: rest)
    else takeSecretTokenGo (c :: '\\' :: acc) rest
  | c :: rest =>
    if isTokenStopCharNoBs c then (acc.reverse, c :: rest)
    else takeSecretTokenGo (c :: acc) rest

private def takeSecretToken (cs : List Char) : List Char × List Char := takeSecretTokenGo [] cs

/-- Consume a secret token, handling both quoted (`"..."`, `'...'`, `\"...\"`) and unquoted values.
    Returns `(openingQuote, secretBody, remainder)` so callers preserve surrounding quotes. -/
private def takeQuotedOrRawSecret (cs : List Char) : List Char × List Char × List Char :=
  let rec takeUntilQ (q : Char) (escaped : Bool) (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | '\n' :: rest => (acc.reverse, '\n' :: rest)
    | '\r' :: rest => (acc.reverse, '\r' :: rest)
    | '\\' :: c :: rest =>
      if escaped && c == q then (acc.reverse, '\\' :: c :: rest)
      else if isSecretEscapeStop c && !escaped then (acc.reverse, '\\' :: c :: rest)
      else takeUntilQ q escaped (c :: '\\' :: acc) rest
    | c :: rest =>
      if !escaped && c == q then (acc.reverse, c :: rest)
      else takeUntilQ q escaped (c :: acc) rest
  match cs with
  | '"' :: rest =>
    let (tok, tail) := takeUntilQ '"' false [] rest
    (['"'], tok, tail)
  | '\'' :: rest =>
    let (tok, tail) := takeUntilQ '\'' false [] rest
    (['\''], tok, tail)
  | '\\' :: '"' :: rest =>
    let (tok, tail) := takeUntilQ '"' true [] rest
    (['\\', '"'], tok, tail)
  | _ =>
    let (tok, tail) := takeSecretToken cs
    ([], tok, tail)

/-- Consume a full `Cookie:` header value (including `;`-separated `k=v` pairs) up to newline/quote/bracket. -/
private def takeCookieValueGo (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '\\' :: [] => (acc.reverse, ['\\'])
  | '\\' :: c :: rest =>
    if isSecretEscapeStop c then (acc.reverse, '\\' :: c :: rest)
    else takeCookieValueGo (c :: '\\' :: acc) rest
  | c :: rest =>
    if c == '\n' || c == '\r' || c == '"' || c == '\'' || c == ')' || c == ']' || c == '}' then
      (acc.reverse, c :: rest)
    else takeCookieValueGo (c :: acc) rest

private def takeCookieValue (cs : List Char) : List Char × List Char :=
  let (tok, tail) := takeCookieValueGo [] cs
  (tok, tail)

private def isBearerBoundary (prev? : Option Char) : Bool :=
  match prev? with
  | none => true
  | some c => isDelim c || c == '<' || c == '>' || c == '/' || c == '\\' || c == '|'

private def isBearerWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b'

private def matchKeywordCi (kw : List Char) (cs : List Char) : Option (List Char × List Char) :=
  let rec go : List Char → List Char → List Char → Option (List Char × List Char)
    | [], rest, acc => some (acc.reverse, rest)
    | _ :: _, [], _ => none
    | k :: ks, c :: cs, acc =>
      if toLowerChar c == k then go ks cs (c :: acc) else none
  go kw cs []

private def matchOneAuthScheme : List Char → Option (List Char × List Char)
  | cs =>
    match matchKeywordCi ['b', 'e', 'a', 'r', 'e', 'r'] cs <|>
          matchKeywordCi ['b', 'a', 's', 'i', 'c'] cs <|>
          matchKeywordCi ['t', 'o', 'k', 'e', 'n'] cs with
    | none => none
    | some (kw, rest) =>
      let ws := rest.takeWhile isBearerWs
      if ws.isEmpty then none
      else some (kw ++ ws, rest.drop ws.length)

private def matchAuthChain : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match matchOneAuthScheme cs with
    | none => none
    | some (pfx, after) =>
      match matchAuthChain fuel after with
      | none => some (pfx, after)
      | some (pfx2, after2) => some (pfx ++ pfx2, after2)

private def redactBearerFuel : Nat → Option Char → List Char → List Char
  | 0, _, rest => rest
  | _ + 1, _, [] => []
  | fuel + 1, prev?, cs@(c :: rest) =>
    if isBearerBoundary prev? then
      match matchAuthChain (cs.length + 1) cs with
      | some (pfx, after) =>
        let (oq, tok, tail) := takeQuotedOrRawSecret after
        if !tok.isEmpty && tok != redactedTagChars then
          pfx ++ oq ++ redactedTagChars ++ redactBearerFuel fuel (some ' ') tail
        else
          pfx ++ oq ++ tok ++ redactBearerFuel fuel (some ' ') tail
      | none => c :: redactBearerFuel fuel (some c) rest
    else
      c :: redactBearerFuel fuel (some c) rest

private def lastAtSplit : List Char → Option (List Char × List Char)
  | cs =>
    let rec go (acc : List Char) : List Char → Option (List Char × List Char)
      | [] => none
      | c :: rest =>
        if c == '@' then
          match go (c :: acc) rest with
          | some res => some res
          | none => some (acc.reverse, rest)
        else go (c :: acc) rest
    go [] cs

private def takeUrlAuthGo (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '\\' :: '/' :: rest => (acc.reverse, '\\' :: '/' :: rest)
  | c :: rest =>
    if isUrlAuthorityStop c then (acc.reverse, c :: rest)
    else takeUrlAuthGo (c :: acc) rest

private def redactUrlCredsFuel : Nat → List Char → List Char
  | 0, rest => rest
  | _ + 1, [] => []
  | fuel + 1, ':' :: '/' :: '/' :: rest =>
    let (auth, tail) := takeUrlAuthGo [] rest
    match lastAtSplit auth with
    | some (userInfo, hostPart) =>
      if !userInfo.isEmpty && !hostPart.isEmpty && userInfo != redactedTagChars then
        ':' :: '/' :: '/' :: (redactedTagChars ++ ('@' :: hostPart) ++ redactUrlCredsFuel fuel tail)
      else
        ':' :: '/' :: '/' :: (auth ++ redactUrlCredsFuel fuel tail)
    | none =>
      ':' :: '/' :: '/' :: (auth ++ redactUrlCredsFuel fuel tail)
  | fuel + 1, ':' :: '\\' :: '/' :: '\\' :: '/' :: rest =>
    let (auth, tail) := takeUrlAuthGo [] rest
    match lastAtSplit auth with
    | some (userInfo, hostPart) =>
      if !userInfo.isEmpty && !hostPart.isEmpty && userInfo != redactedTagChars then
        ':' :: '\\' :: '/' :: '\\' :: '/' :: (redactedTagChars ++ ('@' :: hostPart) ++ redactUrlCredsFuel fuel tail)
      else
        ':' :: '\\' :: '/' :: '\\' :: '/' :: (auth ++ redactUrlCredsFuel fuel tail)
    | none =>
      ':' :: '\\' :: '/' :: '\\' :: '/' :: (auth ++ redactUrlCredsFuel fuel tail)
  | fuel + 1, c :: rest => c :: redactUrlCredsFuel fuel rest

private def isPemCharMatch (needle cs : List Char) : Bool := hasPrefixChars needle cs

private def findPemEnd : Nat → List Char → Option (List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, cs@(_ :: rest) =>
    if isPemCharMatch ['-', '-', '-', '-', '-', 'E', 'N', 'D', ' '] cs then
      match cs.dropWhile (· != '\n') with
      | [] =>
        let afterDashes := (cs.drop 9)
        let rec dropToEndDashes : Nat → List Char → Option (List Char)
          | 0, _ => none
          | _ + 1, [] => none
          | f + 1, '-' :: '-' :: '-' :: '-' :: '-' :: r => some r
          | f + 1, _ :: r => dropToEndDashes f r
        dropToEndDashes (afterDashes.length + 1) afterDashes
      | _ :: r => some r
    else
      findPemEnd fuel rest

private def redactPemFuel : Nat → List Char → List Char
  | 0, rest => rest
  | _ + 1, [] => []
  | fuel + 1, cs@(c :: rest) =>
    if isPemCharMatch ['-', '-', '-', '-', '-', 'B', 'E', 'G', 'I', 'N', ' '] cs &&
       containsSubstrChars ['P', 'R', 'I', 'V', 'A', 'T', 'E', ' ', 'K', 'E', 'Y'] (cs.take 80) then
      match findPemEnd (cs.length + 1) (cs.drop 11) with
      | some after => redactedTagChars ++ redactPemFuel fuel after
      | none => redactedTagChars
    else
      c :: redactPemFuel fuel rest

private def isJwtChar (c : Char) : Bool :=
  isAsciiUpper c || isAsciiLower c || isAsciiDigit c || c == '_' || c == '-'

private def isAwsKeyChar (c : Char) : Bool :=
  isAsciiUpper c || isAsciiDigit c

private def matchJwtPrefix (cs : List Char) : Option (List Char) :=
  if !hasPrefixChars ['e', 'y', 'J'] cs then none
  else
    let p1 := cs.takeWhile isJwtChar
    let r1 := cs.drop p1.length
    match r1 with
    | '.' :: r1' =>
      let p2 := r1'.takeWhile isJwtChar
      let r2 := r1'.drop p2.length
      match r2 with
      | '.' :: r2' =>
        let p3 := r2'.takeWhile isJwtChar
        if p1.length ≥ 4 && p2.length ≥ 1 && p3.length ≥ 1 then some (r2'.drop p3.length)
        else none
      | _ => none
    | _ => none

private def matchPrefixedSecret (cs : List Char) : Option (List Char) :=
  if hasPrefixChars ['A', 'K', 'I', 'A'] cs || hasPrefixChars ['A', 'S', 'I', 'A'] cs then
    let body := (cs.drop 4).takeWhile isAwsKeyChar
    if body.length == 16 then
      let rest := (cs.drop 4).drop 16
      match rest with
      | c :: _ => if isAsciiUpper c || isAsciiLower c || isAsciiDigit c then none else some rest
      | [] => some []
    else none
  else if hasPrefixChars ['A', 'I', 'z', 'a'] cs then
    let body := (cs.drop 4).takeWhile isJwtChar
    if body.length ≥ 10 then some ((cs.drop 4).drop body.length) else none
  else
    let pfxs : List (List Char × Nat) := [
      (['s', 'k', '-', 'a', 'n', 't', '-'], 6),
      (['s', 'k', '-'], 6),
      (['g', 'i', 't', 'h', 'u', 'b', '_', 'p', 'a', 't', '_'], 6),
      (['g', 'h', 'p', '_'], 6), (['g', 'h', 'o', '_'], 6),
      (['g', 'h', 'u', '_'], 6), (['g', 'h', 's', '_'], 6), (['g', 'h', 'r', '_'], 6),
      (['x', 'o', 'x', 'b', '-'], 6), (['x', 'o', 'x', 'p', '-'], 6), (['x', 'o', 'x', 'a', '-'], 6),
      (['h', 'f', '_'], 6)
    ]
    pfxs.findSome? fun (p, minLen) =>
      if hasPrefixChars p cs then
        let tail0 := cs.drop p.length
        let body := tail0.takeWhile isJwtChar
        if body.length ≥ minLen then some (tail0.drop body.length) else none
      else none

private def inlineSecretKeyNames : List (List Char) := [
  ['a', 'p', 'i', '_', 'k', 'e', 'y'],
  ['a', 'p', 'i', 'k', 'e', 'y'],
  ['a', 'p', 'i', '-', 'k', 'e', 'y'],
  ['t', 'o', 'k', 'e', 'n'],
  ['p', 'a', 's', 's', 'w', 'o', 'r', 'd'],
  ['p', 'a', 's', 's', 'w', 'd'],
  ['s', 'e', 'c', 'r', 'e', 't']
]

private def isIdentKeyChar (c : Char) : Bool :=
  isAsciiUpper c || isAsciiLower c || isAsciiDigit c || c == '_' || c == '-'

private def matchInlineSecret (cs : List Char) : Option (Bool × List Char × List Char) :=
  match matchKeywordCi ['c', 'o', 'o', 'k', 'i', 'e', ':'] cs with
  | some (kw, after) =>
    let ws := after.takeWhile isBearerWs
    some (true, kw ++ ws, after.drop ws.length)
  | none =>
    let keyChars := cs.takeWhile isIdentKeyChar
    if keyChars.isEmpty then none
    else
      let keyLower := keyChars.map toLowerChar
      if !inlineSecretKeyNames.any (hasSuffixChars · keyLower) then none
      else
        let afterKey := cs.drop keyChars.length
        let ws1 := afterKey.takeWhile (fun c => c == ' ' || c == '\t')
        match afterKey.drop ws1.length with
        | '=' :: rest =>
          let ws2 := rest.takeWhile (fun c => c == ' ' || c == '\t')
          some (false, keyChars ++ ws1 ++ ('=' :: ws2), rest.drop ws2.length)
        | ':' :: rest =>
          if hasPrefixChars ['/', '/'] rest then none
          else
            let ws2 := rest.takeWhile (fun c => c == ' ' || c == '\t')
            some (false, keyChars ++ ws1 ++ (':' :: ws2), rest.drop ws2.length)
        | _ => none

private def isTokenBoundary (prev? : Option Char) : Bool :=
  match prev? with
  | none => true
  | some c => isDelim c || c == '<' || c == '>' || c == '/' || c == '\\' || c == '|' || c == '&' || c == '?'

private def redactTokenSecretsFuel : Nat → Option Char → List Char → List Char
  | 0, _, rest => rest
  | _ + 1, _, [] => []
  | fuel + 1, prev?, cs@(c :: rest) =>
    if isTokenBoundary prev? then
      match matchInlineSecret cs with
      | some (true, kw, after) =>
        let (tok, tail) := takeCookieValue after
        let trimTok := tok.reverse.dropWhile isBearerWs |>.reverse
        let trailWs := tok.drop trimTok.length
        if !trimTok.isEmpty && trimTok != redactedTagChars then
          kw ++ redactedTagChars ++ trailWs ++ redactTokenSecretsFuel fuel (some ' ') tail
        else
          kw ++ tok ++ redactTokenSecretsFuel fuel (some ' ') tail
      | some (false, kw, after) =>
        let (oq, tok, tail) := takeQuotedOrRawSecret after
        if !tok.isEmpty && tok != redactedTagChars then
          kw ++ oq ++ redactedTagChars ++ redactTokenSecretsFuel fuel (some ' ') tail
        else
          kw ++ oq ++ tok ++ redactTokenSecretsFuel fuel (some ' ') tail
      | none =>
        match matchJwtPrefix cs <|> matchPrefixedSecret cs with
        | some tail => redactedTagChars ++ redactTokenSecretsFuel fuel (some '>') tail
        | none => c :: redactTokenSecretsFuel fuel (some c) rest
    else
      c :: redactTokenSecretsFuel fuel (some c) rest

/-- Redact PEM private keys, `Bearer`/`Basic <token>` headers, `://` and `:\/\//` URL credentials,
    JWTs, provider API keys (`sk-`, `ghp_`, `AKIA`, `AIza`, `xox*`, `hf_`), and inline
    `api_key=`/`token=`/`password=`/`secret=`/`Cookie:` values in arbitrary strings. -/
def redactSecrets (s : String) : String :=
  let cs0 := s.toList
  let cs1 := redactPemFuel (cs0.length + 1) cs0
  let cs2 := redactBearerFuel (cs1.length + 1) none cs1
  let cs3 := redactUrlCredsFuel (cs2.length + 1) cs2
  String.ofList (redactTokenSecretsFuel (cs3.length + 1) none cs3)
private def hostFieldKeys : List String := ["hostname", "host", "computer_name"]
private def userFieldKeys : List String := ["username", "user"]
private def bindingArrKeys : List String :=
  ["buffers", "resources", "bytes_args", "vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers"]

private def b64ApproxDecodedLen (s : String) : Nat :=
  if s.isEmpty then 0
  else (s.length * 3 / 4) - (if s.endsWith "==" then 2 else if s.endsWith "=" then 1 else 0)

private def jsonBindingPayloadBytes (j : Json) : Nat :=
  [ jNat j "length", jNat j "len",
    (jStr? j "data").map b64ApproxDecodedLen |>.getD 0,
    (jStr? j "data_before").map b64ApproxDecodedLen |>.getD 0,
    (jStr? j "data_b64").map b64ApproxDecodedLen |>.getD 0,
    (jGet? j "blob").map (jNat · "len") |>.getD 0,
    (jGet? j "blob_before").map (jNat · "len") |>.getD 0 ].foldl max 0

private def isOpaqueScalar : Json → Bool
  | .str _ | .num _ | .bool _ | .null => true
  | _ => false

private def isOpaqueDataValue : Json → Bool
  | .arr items => items.all isOpaqueScalar
  | other => isOpaqueScalar other

private def redactBindingJson (cfg : RedactConfig) (j : Json) : Json :=
  match j with
  | .obj kvs =>
    if cfg.redactPayloads && weightPayloadKeys.any (fun k => (jGet? j k).isSome) &&
        jsonBindingPayloadBytes j ≥ cfg.payloadMinBytes then
      Json.mkObj ((kvs.toList.filter fun (k, _) => !weightPayloadKeys.contains k && k != "data_valid") ++
        [("data_valid", .bool false)])
    else j
  | other => other

/-- Fuel-bounded total JSON tree redactor (zero `partial def`). -/
def redactJsonFuel : Nat → RedactConfig → Json → Json
  | 0, _, _ => .str "<redacted:depth>"
  | fuel + 1, cfg, j =>
    let rec' := redactJsonFuel fuel cfg
    let onStr (f : String → String) : Json → Json
      | .str s => .str (f s)
      | v => rec' v
    let redactStr (s : String) : String :=
      let s1 := if cfg.redactPaths then redactEmbeddedPaths s else s
      if cfg.redactEnvVars then redactSecrets s1 else s1
    let redactPathAndSec (s : String) : String :=
      let s1 := if cfg.redactEnvVars then redactSecrets s else s
      redactPath s1
    let redactEnvObj (kvs : List (String × Json)) : Json :=
      Json.mkObj <| kvs.filterMap fun (ek, ev) =>
        if cfg.redactEnvVars && isSensitiveEnvKey ek then none
        else some (redactStr ek, match ev with
          | .str s =>
            let s1 := redactEnvValue ek s
            .str (if cfg.redactEnvVars then redactSecrets s1 else s1)
          | other => rec' other)
    match j with
    | .str s => .str (redactStr s)
    | .arr items => .arr (items.map rec')
    | .obj kvs =>
      Json.mkObj <| kvs.toList.map fun (k, v) =>
        let kl := k.toLower
        (redactStr k,
          if cfg.redactEnvVars && ["env", "environment", "environ", "headers"].contains kl then
            match v with | .obj envKvs => redactEnvObj envKvs.toList | _ => rec' v
          else if opaqueDataKeys.contains kl && isOpaqueDataValue v then v
          else if cfg.redactPaths && (kl == "cwd" || kl == "cmd" || kl == "cmd_line") then
            onStr (fun s => if s.isEmpty then "" else "<redacted>") v
          else if cfg.redactPaths && (kl == "argv" || kl == "command") then
            match v with
            | .str s => .str (if s.isEmpty then "" else "<redacted>")
            | .arr a => if a.isEmpty then .arr #[] else .arr #[.str "<redacted>"]
            | _ => rec' v
          else if cfg.redactPaths && pathFieldKeys.contains kl then
            match v with
            | .str s => .str (redactPathAndSec s)
            | .arr a => .arr (a.map (onStr redactPathAndSec))
            | _ => rec' v
          else if cfg.redactHostnames && hostFieldKeys.contains kl then onStr redactHostname v
          else if cfg.redactUsernames && userFieldKeys.contains kl then onStr redactUsername v
          else if cfg.redactPayloads && bindingArrKeys.contains kl then
            match v with | .arr a => .arr (a.map fun item => rec' (redactBindingJson cfg item)) | _ => rec' v
          else if cfg.redactPayloads && kl == "payload_preview" then .str "<redacted>"
          else rec' v)
    | other => other

/-- Recursively redact a JSON value according to `RedactConfig`. -/
def redactJson (cfg : RedactConfig) (j : Json) : Json := redactJsonFuel 128 cfg j

/-- Redact every JSON line in a JSONL string (passing malformed lines through embedded-path redaction). -/
def redactJsonl (cfg : RedactConfig) (text : String) : String :=
  String.intercalate "\n" <| (text.splitOn "\n").map fun raw =>
    let t := raw.trimAscii.toString
    if t.isEmpty then ""
    else match AIRLean.Verdict.JsonLax.parse t with
      | .ok j => (redactJson cfg j).compress
      | .error _ =>
        let s1 := if cfg.redactPaths then redactEmbeddedPaths t else t
        if cfg.redactEnvVars then redactSecrets s1 else s1

end AIRLean.Rec.Redact
