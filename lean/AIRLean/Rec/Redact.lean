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

/-- Deterministic character-level path redaction (`Cmd.RecCmd`):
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

/-! ## JSON & JSONL Redaction (for `rec pack` and `report-fp`) -/

private def opaqueDataKeys : List String := ["data", "data_before", "data_b64"]
private def weightPayloadKeys : List String := ["data", "data_before", "data_b64", "blob", "blob_before"]

private def b64ApproxDecodedLen (s : String) : Nat :=
  if s.isEmpty then 0
  else
    let pad := if s.endsWith "==" then 2 else if s.endsWith "=" then 1 else 0
    (s.length * 3 / 4) - pad

private def jsonBindingPayloadBytes (j : Json) : Nat :=
  let s1 := jNat j "length"
  let s2 := jNat j "len"
  let s3 := (jStr? j "data").map b64ApproxDecodedLen |>.getD 0
  let s4 := (jStr? j "data_before").map b64ApproxDecodedLen |>.getD 0
  let s5 := (jGet? j "blob").map (jNat · "len") |>.getD 0
  max s1 (max s2 (max s3 (max s4 s5)))

private def hasWeightPayload (j : Json) : Bool :=
  weightPayloadKeys.any (fun k => (jGet? j k).isSome)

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

/-- Recursively redact a JSON value according to `RedactConfig`, preserving `report-fp`
redaction guarantees. -/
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
