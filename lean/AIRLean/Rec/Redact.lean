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
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '"' || c == '\'' || c == ',' || c == ';' ||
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

-- Explicit char-list constants (avoids expanding `String.toList` UTF-8 decoding inside proofs).
def usersBareChars : List Char := ['/', 'U', 's', 'e', 'r', 's']
def usersPrefixChars : List Char := usersBareChars ++ ['/']
def bareLocalPrefixes : List (List Char) := [
  usersBareChars,
  ['/', 'h', 'o', 'm', 'e'],
  ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 'v', 'a', 'r'],
  ['/', 'p', 'r', 'i', 'v', 'a', 't', 'e', '/', 't', 'm', 'p'],
  ['/', 'v', 'a', 'r', '/', 'f', 'o', 'l', 'd', 'e', 'r', 's'],
  ['/', 'V', 'o', 'l', 'u', 'm', 'e', 's']
]
def localHomePrefixes : List (List Char) := bareLocalPrefixes.map (· ++ ['/'])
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
  bareLocalPrefixes.any (cs == ·) || localHomePrefixes.any (hasPrefixChars · cs)

/-- Deterministic character-level path redaction (`Cmd.RecCmd`). -/
def redactPathChars (cs : List Char) : List Char :=
  if cs.isEmpty then []
  else if hasPrefixChars libsPrefixChars cs || hasPrefixChars systemPrefixChars cs then cs
  else if cs == redactedTagChars then redactedTagChars
  else if hasPrefixChars redactedSlashChars cs then
    redactedSlashChars ++ safeBasenameChars (cs.drop redactedSlashChars.length)
  else if bareLocalPrefixes.any (cs == ·) then redactedTagChars
  else if localHomePrefixes.any (hasPrefixChars · cs) then
    if countPathParts cs ≤ 2 then redactedTagChars else redactedSlashChars ++ safeBasenameChars cs
  else if hasPrefixChars ['/'] cs || hasPrefixChars ['~', '/'] cs then
    redactedSlashChars ++ safeBasenameChars cs
  else cs

def redactPath (path : String) : String := String.ofList (redactPathChars path.toList)
def redactHostname (host : String) : String := if host.isEmpty then "" else "<host>"
def redactUsername (user : String) : String := if user.isEmpty then "" else "<user>"

def localHostSuffixes : List (List Char) :=
  [['.', 'l', 'o', 'c', 'a', 'l'], ['.', 'l', 'a', 'n'], ['.', 'i', 'n', 't', 'e', 'r', 'n', 'a', 'l'], ['.', 'c', 'o', 'r', 'p']]

def isLocalHostTokenChars (tok : List Char) : Bool :=
  localHostSuffixes.any fun suf => decide (tok.length > suf.length) && hasSuffixChars suf tok

def redactTokenChars (tok : List Char) : List Char :=
  if tok.isEmpty then []
  else if tok == redactedTagChars then redactedTagChars
  else if hasPrefixChars redactedSlashChars tok then
    redactedSlashChars ++ safeBasenameChars (tok.drop redactedSlashChars.length)
  else if tok == hostTagChars then hostTagChars
  else if isLocalHomePathChars tok || hasPrefixChars ['~', '/'] tok then redactPathChars tok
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
  [ "API_KEY", "TOKEN", "SECRET", "PASSWORD", "PASSWD", "AUTH",
    "COOKIE", "CREDENTIAL", "PRIVATE_KEY", "SESSION_ID", "ACCESS_KEY", "BEARER" ]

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
private def pathFieldKeys : List String := ["library_path", "path", "executable", "caller_image", "loader_image"]
private def hostFieldKeys : List String := ["hostname", "host", "computer_name"]
private def userFieldKeys : List String := ["username", "user"]
private def bindingArrKeys : List String :=
  ["buffers", "resources", "vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers"]

private def b64ApproxDecodedLen (s : String) : Nat :=
  if s.isEmpty then 0
  else (s.length * 3 / 4) - (if s.endsWith "==" then 2 else if s.endsWith "=" then 1 else 0)

private def jsonBindingPayloadBytes (j : Json) : Nat :=
  [ jNat j "length", jNat j "len",
    (jStr? j "data").map b64ApproxDecodedLen |>.getD 0,
    (jStr? j "data_before").map b64ApproxDecodedLen |>.getD 0,
    (jGet? j "blob").map (jNat · "len") |>.getD 0 ].foldl max 0

private def redactBindingJson (cfg : RedactConfig) (j : Json) : Json :=
  match j with
  | .obj kvs =>
    if cfg.redactPayloads && weightPayloadKeys.any (fun k => (jGet? j k).isSome) &&
        jsonBindingPayloadBytes j ≥ cfg.payloadMinBytes then
      Json.mkObj ((kvs.toList.filter fun (k, _) => !weightPayloadKeys.contains k && k != "data_valid") ++
        [("data_valid", .bool false)])
    else j
  | other => other

private def redactEnvJsonObj (cfg : RedactConfig) (kvs : List (String × Json)) : Json :=
  Json.mkObj <| kvs.filterMap fun (k, v) =>
    if cfg.redactEnvVars && isSensitiveEnvKey k then none
    else some (k, match v with | .str s => .str (redactEnvValue k s) | other => other)

/-- Fuel-bounded total JSON tree redactor (zero `partial def`). -/
def redactJsonFuel : Nat → RedactConfig → Json → Json
  | 0, _, j => j
  | fuel + 1, cfg, j =>
    let rec' := redactJsonFuel fuel cfg
    let onStr (f : String → String) : Json → Json
      | .str s => .str (f s)
      | v => rec' v
    match j with
    | .str s => if cfg.redactPaths then .str (redactEmbeddedPaths s) else .str s
    | .arr items => .arr (items.map rec')
    | .obj kvs =>
      Json.mkObj <| kvs.toList.map fun (k, v) => (k,
        if cfg.redactEnvVars && k == "env" then
          match v with | .obj envKvs => redactEnvJsonObj cfg envKvs.toList | _ => rec' v
        else if opaqueDataKeys.contains k then v
        else if cfg.redactPaths && (k == "cwd" || k == "cmd") then
          onStr (fun s => if s.isEmpty then "" else "<redacted>") v
        else if cfg.redactPaths && (k == "argv" || k == "command") then
          match v with
          | .str s => .str (if s.isEmpty then "" else "<redacted>")
          | .arr a => if a.isEmpty then .arr #[] else .arr #[.str "<redacted>"]
          | _ => rec' v
        else if cfg.redactPaths && pathFieldKeys.contains k then
          match v with
          | .str s => .str (redactPath s)
          | .arr a => .arr (a.map (onStr redactPath))
          | _ => rec' v
        else if cfg.redactHostnames && hostFieldKeys.contains k then onStr redactHostname v
        else if cfg.redactUsernames && userFieldKeys.contains k then onStr redactUsername v
        else if cfg.redactPayloads && bindingArrKeys.contains k then
          match v with | .arr a => .arr (a.map fun item => rec' (redactBindingJson cfg item)) | _ => rec' v
        else if cfg.redactPayloads && k == "payload_preview" then .str "<redacted>"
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
      | .error _ => if cfg.redactPaths then redactEmbeddedPaths t else t

end AIRLean.Rec.Redact
