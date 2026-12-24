import Lean.Data.Json

/-!
# Pure Lean 4 Report Formatters (`AIRLean.Report.Formats`)

Pure, kernel-checked Lean 4 formatters for `airlean-findings` schema-v1 JSON documents:
* `renderSarif` — SARIF 2.1.0 JSON matching `airlean/report/output.py`
* `renderJunit` — JUnit XML with XML 1.0 character filtering and `&<>"'` escaping
* `renderGithub` — GitHub Actions workflow commands (`::error`, `::warning`, `::notice`)
* `renderMarkdown` — self-contained Markdown summary table & grouped findings
* `renderXcode` — Xcode Issue Navigator single-line diagnostics (`file:line:col: error|warning|note: ...`)
* `renderSuppressToml` — canonical `[[suppress]]` TOML stanzas deduped by fingerprint
* `renderHtml` — self-contained single-file HTML5 report (zero external assets)

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.

## Headline theorems
* `xmlEscape_no_raw_lt`
* `htmlEscape_no_raw_lt`
* `sarifLevel_definite_is_error`
* `sarifLevel_confirmed_is_error`
* `sarif_version_210`
* `githubEscape_no_newline`
-/

namespace AIRLean.Report.Formats
open Lean

/-! ## Constants & static metadata tables -/

def repoUrl : String := "https://github.com/qwopqwop200/AIRLean"
def sarifSchema : String := "https://json.schemastore.org/sarif-2.1.0.json"
def sarifVersion : String := "2.1.0"
def githubMaxAnnotations : Nat := 10

/-- Static per-kind `(CWE, security-severity)` table matching `airlean/report/output.py` (`KIND_CWE`). -/
def kindCweTable : List (String × String × String) := [
  ("oob-write",          ("CWE-787", "8.8")),
  ("oob-read",           ("CWE-125", "7.5")),
  ("oob-tensor",         ("CWE-125", "6.5")),
  ("oob-annotated",      ("CWE-125", "6.5")),
  ("use-after-free",     ("CWE-416", "8.8")),
  ("stack-overflow",     ("CWE-121", "7.8")),
  ("race",               ("CWE-362", "7.0")),
  ("dispatch-race",      ("CWE-362", "7.0")),
  ("host-race",          ("CWE-362", "7.0")),
  ("api-concurrent-use", ("CWE-362", "6.5")),
  ("uninit-read",        ("CWE-908", "5.5")),
  ("unwritten-read",     ("CWE-908", "5.5")),
  ("undef-use",          ("CWE-908", "5.5")),
  ("int-overflow",       ("CWE-190", "6.5")),
  ("div-by-zero",        ("CWE-369", "5.3")),
  ("misaligned",         ("CWE-704", "4.0")),
  ("infinite-loop",      ("CWE-835", "5.3")),
  ("nonterminating",     ("CWE-835", "5.3")),
  ("occupancy-hang",     ("CWE-833", "5.3")),
  ("barrier-divergence", ("CWE-833", "5.3"))
]

def lookupKindCwe (kind : String) : Option (String × String) :=
  match kindCweTable.find? (fun p => p.1 == kind) with
  | some (_, info) => some info
  | none => none

/-- Short remediation guidance per finding kind. -/
def kindAdviceTable : List (String × String) := [
  ("oob-read", "bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups"),
  ("oob-write", "bound the index by the buffer's length: check the grid against the data size and guard the threads of partial threadgroups"),
  ("race", "add a threadgroup_barrier(mem_flags::mem_threadgroup) or atomic synchronization between conflicting accesses"),
  ("dispatch-race", "serialize conflicting dispatches with a barrier, fence, or MTLEvent"),
  ("host-race", "wait for the command buffer to complete before reading or modifying shared buffers on the host"),
  ("use-after-free", "retain Metal buffers until all command buffers referencing them have completed"),
  ("uninit-read", "initialize threadgroup or device memory before reading it"),
  ("barrier-divergence", "ensure all threads in the threadgroup execute the barrier uniformly"),
  ("div-by-zero", "guard against a zero divisor before dividing"),
  ("int-overflow", "check index and offset arithmetic for signed/unsigned overflow"),
  ("misaligned", "ensure buffer offsets and pointer casts satisfy the target type alignment")
]

def lookupKindAdvice (kind : String) : Option String :=
  match kindAdviceTable.find? (fun p => p.1 == kind) with
  | some (_, msg) => some msg
  | none => none

/-! ## Pure ASCII & escaping helpers -/

def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def toLowerChar (c : Char) : Char :=
  if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c

def toUpperChar (c : Char) : Char :=
  if isAsciiLower c then Char.ofNat (c.toNat - 32) else c

def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map toLowerChar)

def toUpperStr (s : String) : String :=
  String.ofList (s.toList.map toUpperChar)

/-- XML 1.0 valid character predicate (`#x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`). -/
def isValidXmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD ||
  (0x20 ≤ n && n ≤ 0xD7FF) ||
  (0xE000 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0x10FFFF)

/-- Per-character XML escaper: handles `&`, `<`, `>`, `"`, `'`, `\n`, `\r`, `\t`, and invalid XML 1.0 chars. -/
def xmlEscapeChar (c : Char) : List Char :=
  if c == '&' then ['&', 'a', 'm', 'p', ';']
  else if c == '<' then ['&', 'l', 't', ';']
  else if c == '>' then ['&', 'g', 't', ';']
  else if c == '"' then ['&', 'q', 'u', 'o', 't', ';']
  else if c == '\'' then ['&', 'a', 'p', 'o', 's', ';']
  else if c == '\n' then ['&', '#', '1', '0', ';']
  else if c == '\r' then ['&', '#', '1', '3', ';']
  else if c == '\t' then ['&', '#', '9', ';']
  else if !isValidXmlChar c then [Char.ofNat 0xFFFD]
  else [c]

/-- Escape a string for XML text and attribute values. -/
def xmlEscape (s : String) : String :=
  String.ofList (s.toList.flatMap xmlEscapeChar)

/-- Per-character HTML escaper: handles `&`, `<`, `>`, `"`, `'`. -/
def htmlEscapeChar (c : Char) : List Char :=
  if c == '&' then ['&', 'a', 'm', 'p', ';']
  else if c == '<' then ['&', 'l', 't', ';']
  else if c == '>' then ['&', 'g', 't', ';']
  else if c == '"' then ['&', 'q', 'u', 'o', 't', ';']
  else if c == '\'' then ['&', '#', 'x', '2', '7', ';']
  else [c]

/-- Escape a string for safe inclusion in HTML5 text and attribute values. -/
def htmlEscape (s : String) : String :=
  String.ofList (s.toList.flatMap htmlEscapeChar)

/-- Per-character GitHub Actions workflow command escaper (`%`, `\r`, `\n`, and `:`/`,` for properties). -/
def githubEscapeChar (prop : Bool) (c : Char) : List Char :=
  if c == '%' then ['%', '2', '5']
  else if c == '\r' then ['%', '0', 'D']
  else if c == '\n' then ['%', '0', 'A']
  else if prop && c == ':' then ['%', '3', 'A']
  else if prop && c == ',' then ['%', '2', 'C']
  else [c]

/-- Escape a string for GitHub Actions workflow command messages or properties. -/
def githubEscape (s : String) (prop : Bool := false) : String :=
  String.ofList (s.toList.flatMap (githubEscapeChar prop))

/-- Escape text for a single-line Markdown table cell. -/
def mdCellEscapeChar (c : Char) : List Char :=
  if c == '|' then ['\\', '|']
  else if c == '\r' || c == '\n' then [' ']
  else [c]

def mdCellEscape (s : String) : String :=
  String.ofList (s.toList.flatMap mdCellEscapeChar)

/-- Collapse whitespace runs (including `\r`/`\n`/`\t`) into single spaces and trim ends. -/
def oneLineChars : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | c :: cs, prevSpace, acc =>
    let isWs := c == ' ' || c == '\t' || c == '\n' || c == '\r'
    if isWs then
      oneLineChars cs true acc
    else
      let acc' := if prevSpace && !acc.isEmpty then c :: ' ' :: acc else c :: acc
      oneLineChars cs false acc'

def oneLine (s : String) : String :=
  String.ofList (oneLineChars s.toList false [])

/-! ## Pure Lean 4 SHA-256 (for canonical 16-hex finding fingerprints) -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256Compress (h : Array UInt32) (block : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [0:16] do
    let b0 := (block.get! (off + i * 4)).toUInt32
    let b1 := (block.get! (off + i * 4 + 1)).toUInt32
    let b2 := (block.get! (off + i * 4 + 2)).toUInt32
    let b3 := (block.get! (off + i * 4 + 3)).toUInt32
    w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    hh := g
    g := f
    f := e
    e := d + temp1
    d := c
    c := b
    b := a
    a := temp1 + temp2
  return #[
    h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
    h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh
  ]

private def hexDigitLower (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u32ToHex (x : UInt32) : String :=
  String.ofList [
    hexDigitLower ((x >>> 28) &&& 0xF).toNat,
    hexDigitLower ((x >>> 24) &&& 0xF).toNat,
    hexDigitLower ((x >>> 20) &&& 0xF).toNat,
    hexDigitLower ((x >>> 16) &&& 0xF).toNat,
    hexDigitLower ((x >>> 12) &&& 0xF).toNat,
    hexDigitLower ((x >>> 8) &&& 0xF).toNat,
    hexDigitLower ((x >>> 4) &&& 0xF).toNat,
    hexDigitLower (x &&& 0xF).toNat
  ]

/-- Pure Lean 4 SHA-256 hex digest of a UTF-8 string (64 lowercase hex chars). -/
def sha256Hex (s : String) : String := Id.run do
  let raw := s.toUTF8
  let bitLen : UInt64 := (raw.size.toUInt64) * 8
  let mut buf := raw.push 0x80
  let rem := buf.size % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  for _ in [0:padZeros] do
    buf := buf.push 0
  for shift in [0:8] do
    let sh := ((7 - shift) * 8).toUInt64
    buf := buf.push ((bitLen >>> sh) &&& 0xFF).toUInt8
  let mut h : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let nBlocks := buf.size / 64
  for bIdx in [0:nBlocks] do
    h := sha256Compress h buf (bIdx * 64)
  let mut out := ""
  for i in [0:8] do
    out := out ++ u32ToHex h[i]!
  return out

/-! ## JSON extraction helpers -/

private def jGet (j : Json) (k : String) : Json :=
  match j.getObjVal? k with
  | .ok v => v
  | .error _ => .null

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jInt (j : Json) (k : String) (d : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok v =>
    match v.getInt? with
    | .ok i => i
    | .error _ => d
  | .error _ => d

private def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  let i := jInt j k (Int.ofNat d)
  if i ≥ 0 then i.toNat else d

private def jBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def jArr (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList
  | _ => []

private def jStrList (j : Json) (k : String) : List String :=
  (jArr j k).filterMap fun v => match v with | .str s => some s | _ => none

private def jObjEntries (j : Json) : List (String × Json) :=
  match j with
  | .obj kv => kv.toList
  | _ => []

private def sortStrings (xs : List String) : List String :=
  xs.mergeSort (fun a b => a ≤ b)

private def dedupSortedStrings : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSortedStrings (y :: rest)
    else x :: dedupSortedStrings (y :: rest)

private def uniqueSorted (xs : List String) : List String :=
  dedupSortedStrings (sortStrings xs)

private def indexOfAux (target : String) (idx : Nat) : List String → Nat
  | [] => 0
  | x :: xs => if x == target then idx else indexOfAux target (idx + 1) xs

private def indexOf (xs : List String) (target : String) : Nat :=
  indexOfAux target 0 xs

private def hasSubstrChars (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | _ =>
    match hay with
    | [] => false
    | _ :: rest =>
      if needle.isPrefixOf hay then true
      else hasSubstrChars rest needle

def containsSubstr (hay needle : String) : Bool :=
  hasSubstrChars hay.toList needle.toList

/-! ## Finding fields, tier levels, fingerprints, and grouping -/

/-- Canonical SARIF 2.1.0 severity level for a finding tier. -/
def sarifLevel (tier : String) : String :=
  match toLowerStr tier with
  | "definite"  => "error"
  | "confirmed" => "error"
  | "warning"   => "warning"
  | _           => "note"

def isBugTier (tier : String) : Bool :=
  let low := toLowerStr tier
  low == "confirmed" || low == "definite"

def findingSuppressed (f : Json) : Option String :=
  let det := jGet f "details"
  match det.getObjVal? "suppressed" with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

def findingOwner (f : Json) : Option String :=
  let det := jGet f "details"
  match det.getObjVal? "owner" with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

def findingTitle (f : Json) : String :=
  let tier := toUpperStr (jStr f "tier" "suspect")
  let kind := jStr f "kind" "finding"
  let kernel := jStr f "kernel" ""
  let base := s!"[{tier}] {kind} in {kernel}"
  match findingOwner f with
  | some owner => s!"{base} [{owner}]"
  | none => base

def findingWhere (f : Json) : String :=
  let src := jStr f "src" ""
  if !src.isEmpty then src
  else
    let line := jNat f "line" 0
    if line > 0 then s!"AIR line {line}" else ""

/-- Parse a `path:line` or `path:line:col` location string. -/
def parseFileLineCol (src : String) : Option (String × Nat × Option Nat) :=
  let s := src.trimAscii.toString
  if s.isEmpty || s.toList.any (fun c => c == '\r' || c == '\n') then none
  else
    let parts := s.splitOn ":"
    match parts.reverse with
    | lastStr :: prevStr :: revPrefix =>
      match lastStr.toNat? with
      | none => none
      | some lastNum =>
        match prevStr.toNat?, revPrefix with
        | some lineNum, _ :: _ =>
          let path := String.intercalate ":" revPrefix.reverse
          if path.isEmpty then none else some (path, lineNum, some lastNum)
        | _, _ =>
          let path := String.intercalate ":" (prevStr :: revPrefix).reverse
          if path.isEmpty then none else some (path, lastNum, none)
    | _ => none

/-- Extract the basename of a POSIX/Windows path. -/
def pathBasename (p : String) : String :=
  let norm := String.ofList (p.toList.map fun c => if c == '\\' then '/' else c)
  match (norm.splitOn "/").reverse with
  | last :: _ => last
  | [] => norm

/-- Compute canonical 16-hex finding fingerprint matching `airlean/report/output.py::fingerprint`. -/
def computeFingerprint (kind kernel src : String) (line : Nat) (anchor : String := "") : String :=
  let place :=
    match parseFileLineCol src with
    | some (p, ln, none) =>
      if !p.toList.any (fun c => c == ' ' || c == '\t') then s!"{pathBasename p}:{ln}"
      else src
    | _ =>
      if !src.isEmpty then src
      else if !anchor.isEmpty then s!"AIR {anchor}"
      else s!"AIR line {line}"
  let payload := kind ++ String.ofList ['\x00'] ++ kernel ++ String.ofList ['\x00'] ++ place
  String.ofList ((sha256Hex payload).toList.take 16)

def findingFingerprint (f : Json) : String :=
  let fp := jStr f "fingerprint" ""
  if !fp.isEmpty then fp
  else
    let det := jGet f "details"
    let anchor := jStr det "air_anchor" ""
    computeFingerprint (jStr f "kind" "") (jStr f "kernel" "") (jStr f "src" "") (jNat f "line" 0) anchor

/-- Group findings by `(group, isSuppressed)` in document order, matching `output.py::groups`. -/
private def appendToGroup (key : Int × Bool) (f : Json) :
    List ((Int × Bool) × List Json) → List ((Int × Bool) × List Json)
  | [] => [(key, [f])]
  | (k, fs) :: rest =>
    if k == key then (k, fs ++ [f]) :: rest
    else (k, fs) :: appendToGroup key f rest

private def groupFindingsAux (idx : Int) (acc : List ((Int × Bool) × List Json)) :
    List Json → List ((Int × Bool) × List Json)
  | [] => acc
  | f :: fs =>
    let grp :=
      match f.getObjVal? "group" with
      | .ok v => match v.getInt? with | .ok i => i | .error _ => -idx
      | .error _ => -idx
    let isSup := (findingSuppressed f).isSome
    groupFindingsAux (idx + 1) (appendToGroup (grp, isSup) f acc) fs

def groupFindings (doc : Json) : List (List Json) :=
  (groupFindingsAux 0 [] (jArr doc "findings")).map Prod.snd

/-! ## Path normalization for SARIF & Xcode -/

private def normPosixSegments (acc : List String) : List String → List String
  | [] => acc.reverse
  | seg :: rest =>
    if seg.isEmpty || seg == "." then normPosixSegments acc rest
    else if seg == ".." then
      match acc with
      | [] => normPosixSegments (".." :: acc) rest
      | ".." :: _ => normPosixSegments (".." :: acc) rest
      | _ :: tail => normPosixSegments tail rest
    else normPosixSegments (seg :: acc) rest

def normalizePosixPath (raw : String) : String :=
  let slash := String.ofList (raw.toList.map fun c => if c == '\\' then '/' else c)
  let isAbs := slash.startsWith "/"
  let segs := normPosixSegments [] (slash.splitOn "/")
  let body := String.intercalate "/" segs
  if isAbs then "/" ++ body else body

/-- Normalize a source path to a clean repo-relative POSIX URI for SARIF 2.1.0 (never leaking host paths). -/
def normalizeSarifUri (path cwd : String) : Option String :=
  if path.isEmpty || path.startsWith "~" then none
  else
    let p := String.ofList (path.toList.map fun c => if c == '\\' then '/' else c)
    let rel? :=
      if p.startsWith "/" then
        let np := normalizePosixPath p
        let ncwd := normalizePosixPath cwd
        if !ncwd.isEmpty && ncwd.startsWith "/" then
          let pref := if ncwd.endsWith "/" then ncwd else ncwd ++ "/"
          if np.startsWith pref then
            some (String.ofList (np.toList.drop pref.length))
          else none
        else none
      else some p
    match rel? with
    | none => none
    | some r =>
      let norm := normalizePosixPath r
      if norm.isEmpty || norm == "." || norm == ".." || norm.startsWith "../" || norm.startsWith "/" then
        none
      else some norm

private def sarifPhysLoc (src cwd : String) : Option Json :=
  match parseFileLineCol src with
  | some (path, line, none) =>
    if line < 1 || path.toList.any (fun c => c == ' ' || c == '\t') then none
    else
      match normalizeSarifUri path cwd with
      | some uri =>
        some (Json.mkObj [
          ("artifactLocation", Json.mkObj [("uri", .str uri)]),
          ("region", Json.mkObj [("startLine", .num line)])
        ])
      | none => none
  | _ => none

private def sarifLoc (kernel src msg cwd : String) : Json :=
  let physFields := match sarifPhysLoc src cwd with
    | some p => [("physicalLocation", p)]
    | none => []
  let logFields := if kernel.isEmpty then [] else
    [("logicalLocations", .arr #[Json.mkObj [("name", .str kernel), ("kind", .str "function")]])]
  let msgFields := if msg.isEmpty then [] else
    [("message", Json.mkObj [("text", .str msg)])]
  Json.mkObj (physFields ++ logFields ++ msgFields)

/-! ## 1. SARIF 2.1.0 Formatter (`renderSarif`) -/

private def sarifCoverageSummary (cov : Json) : String :=
  let launches := jNat cov "launches" 0
  let full := jNat cov "full" 0
  let base := [s!"Coverage: every threadgroup analysed with exact inputs in {full} of {launches} launches"]
  let gpuVal := jStr cov "gpu_validation" ""
  let p1 := if gpuVal.isEmpty then base else base ++ [s!"GPU validation: {gpuVal}"]
  let naEntries := (jObjEntries (jGet cov "not_analysed")).mergeSort (fun a b => a.1 ≤ b.1)
  let p2 := if naEntries.isEmpty then p1 else
    let naS := String.intercalate ", " (naEntries.map fun (k, v) => s!"{k}: {v.compress}")
    p1 ++ [s!"not analysed ({naS})"]
  let recGaps := jArr cov "recording"
  let p3 := if recGaps.isEmpty then p2 else p2 ++ [s!"recording gaps: {recGaps.length}"]
  let gen := jNat cov "generated_inputs" 0
  let p4 := if gen > 0 then p3 ++ [s!"generated inputs: {gen}"] else p3
  let rep := jNat cov "represented" 0
  let p5 := if rep > 0 then p4 ++ [s!"represented by dedup: {rep}"] else p4
  let p6 := if jBool cov "crashed" false then p5 ++ ["recorded process crashed"] else p5
  String.intercalate "; " p6

private def buildSarifResult (kinds : List String) (cwd : String) (f : Json) : Json :=
  let kind := jStr f "kind" "finding"
  let tier := jStr f "tier" "suspect"
  let kernel := jStr f "kernel" ""
  let src := jStr f "src" ""
  let msg := jStr f "message" ""
  let fp := findingFingerprint f
  let det := jGet f "details"
  let whereStr := findingWhere f
  let loc := sarifLoc kernel src "" cwd
  let baseProps : List (String × Json) := [
    ("tier", .str tier),
    ("kernel", .str kernel),
    ("group", jGet f "group"),
    ("owner", jGet det "owner"),
    ("air_line", jGet f "line")
  ]
  let cweProps := match lookupKindCwe kind with
    | some (cwe, sev) => [("cwe", .str cwe), ("security-severity", .str sev)]
    | none => []
  let primProps := match det.getObjVal? "primitive" with
    | .ok v => [("primitive", v)]
    | .error _ => []
  let ctrlProps := match det.getObjVal? "input_controllable" with
    | .ok (.bool true) => [("input-controllable", .bool true), ("tags", .arr #[.str "input-controllable"])]
    | .ok (.bool false) => [("input-controllable", .bool false)]
    | _ => []
  let prevProps := if jBool det "preview" false then [("preview", .bool true)] else []
  let untProps := if jBool det "untested_hardware" false then [("untested_hardware", .bool true)] else []
  let trustProps := match det.getObjVal? "trust" with
    | .ok (.obj kv) => if kv.isEmpty then [] else [("trust", .obj kv)]
    | _ => []
  let props := Json.mkObj (baseProps ++ cweProps ++ primProps ++ ctrlProps ++ prevProps ++ untProps ++ trustProps)
  let fullMsg :=
    let atPart := if whereStr.isEmpty then "" else s!" at {whereStr}"
    s!"{findingTitle f}{atPart}: {msg}"
  let supFields := match findingSuppressed f with
    | some reason =>
      [("suppressions", .arr #[Json.mkObj [
        ("kind", .str "external"),
        ("status", .str "accepted"),
        ("justification", .str reason)
      ]])]
    | none => []
  Json.mkObj ([
    ("ruleId", .str kind),
    ("ruleIndex", .num (indexOf kinds kind)),
    ("level", .str (sarifLevel tier)),
    ("message", Json.mkObj [("text", .str fullMsg)]),
    ("locations", .arr #[loc]),
    ("fingerprints", Json.mkObj [("airlean/v2", .str fp)]),
    ("partialFingerprints", Json.mkObj [("airlean/v2", .str fp)]),
    ("properties", props)
  ] ++ supFields)

private def buildSarifRule (kind : String) : Json :=
  let helpText := match lookupKindAdvice kind with
    | some h => h
    | none => s!"See {repoUrl}/blob/main/docs/findings.md for {kind}."
  let propFields := match lookupKindCwe kind with
    | some (cwe, sev) =>
      [("properties", Json.mkObj [
        ("cwe", .str cwe),
        ("security-severity", .str sev),
        ("tags", .arr #[.str "security", .str s!"external/cwe/{toLowerStr cwe}"])
      ])]
    | none => []
  Json.mkObj ([
    ("id", .str kind),
    ("name", .str kind),
    ("helpUri", .str s!"{repoUrl}/blob/main/docs/findings.md"),
    ("shortDescription", Json.mkObj [("text", .str s!"{kind} (docs/findings.md)")]),
    ("help", Json.mkObj [("text", .str helpText)])
  ] ++ propFields)

/-- Render a SARIF 2.1.0 JSON object from an `airlean-findings` schema-v1 JSON document. -/
def renderSarif (doc : Json) : Json :=
  let findings := jArr doc "findings"
  let kinds := uniqueSorted (findings.map fun f => jStr f "kind" "finding")
  let cwd := jStr doc "cwd" ""
  let results := findings.map (buildSarifResult kinds cwd)
  let rules := kinds.map buildSarifRule
  let code := jInt doc "exit_code" 0
  let noteNotifs := (jStrList doc "notes").map fun n =>
    Json.mkObj [("level", .str "error"), ("message", Json.mkObj [("text", .str n)])]
  let cov := jGet doc "coverage"
  let (covNotifs, runPropFields) := match cov with
    | .obj _ =>
      let cn := [Json.mkObj [
        ("descriptor", Json.mkObj [("id", .str "airlean/coverage")]),
        ("level", .str "note"),
        ("message", Json.mkObj [("text", .str (sarifCoverageSummary cov))])
      ]]
      (cn, [("properties", Json.mkObj [("coverage", cov)])])
    | _ => ([], [])
  let runObj := Json.mkObj ([
    ("tool", Json.mkObj [
      ("driver", Json.mkObj [
        ("name", .str "AIRLean"),
        ("version", .str (jStr doc "airlean_version" "?")),
        ("informationUri", .str repoUrl),
        ("rules", .arr rules.toArray)
      ])
    ]),
    ("invocations", .arr #[Json.mkObj [
      ("executionSuccessful", .bool (code == 0 || code == 1)),
      ("exitCode", .num code),
      ("toolExecutionNotifications", .arr (noteNotifs ++ covNotifs).toArray)
    ]]),
    ("results", .arr results.toArray)
  ] ++ runPropFields)
  Json.mkObj [
    ("$schema", .str sarifSchema),
    ("version", .str sarifVersion),
    ("runs", .arr #[runObj])
  ]

/-! ## 2. JUnit XML Formatter (`renderJunit`) -/

private def xmlAttr (s : String) : String :=
  "\"" ++ xmlEscape s ++ "\""

private structure JUnitCase where
  name : String
  classname : String
  state : Option String
  text : String

/-- Render JUnit XML from an `airlean-findings` document. -/
def renderJunit (doc : Json) : String :=
  let notes := jStrList doc "notes"
  let runCase : JUnitCase := {
    name := "run"
    classname := "airlean.run"
    state := if notes.isEmpty then none else some "error"
    text := String.intercalate "; " notes
  }
  let groupCases : List JUnitCase := (groupFindings doc).filterMap fun g =>
    match g with
    | [] => none
    | f :: _ =>
      let kind := jStr f "kind" "finding"
      let kernel := jStr f "kernel" ""
      let tier := jStr f "tier" "suspect"
      let msg := jStr f "message" ""
      let whereStr := findingWhere f
      let name := s!"{kind} in {kernel}" ++ (if whereStr.isEmpty then "" else s!" at {whereStr}")
      let countSuf := if g.length > 1 then s!" ({g.length} findings)" else ""
      let baseText := s!"{findingTitle f}: {msg}{countSuf}"
      let (st, txt) := match findingSuppressed f with
        | some sup => (some "skipped", s!"suppressed: {sup}; {baseText}")
        | none => (some (if isBugTier tier then "failure" else "skipped"), baseText)
      some { name, classname := s!"airlean.{tier}", state := st, text := txt }
  let cases := runCase :: groupCases
  let countState (target : String) : Nat :=
    (cases.filter fun c => c.state == some target).length
  let head :=
    s!"tests=\"{cases.length}\" failures=\"{countState "failure"}\" " ++
    s!"errors=\"{countState "error"}\" skipped=\"{countState "skipped"}\""
  let body := String.join (cases.map fun c =>
    let inner := match c.state with
      | some st => s!"  <{st} message={xmlAttr c.text}/>\n"
      | none => ""
    s!"<testcase name={xmlAttr c.name} classname={xmlAttr c.classname}>\n{inner}</testcase>\n")
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
  s!"<testsuites name=\"airlean\" {head}>\n" ++
  s!"<testsuite name=\"airlean\" {head}>\n" ++
  body ++
  "</testsuite>\n</testsuites>\n"

/-! ## 3. GitHub Actions Workflow Commands Formatter (`renderGithub`) -/

/-- Render GitHub Actions workflow commands (`::error`, `::warning`, `::notice`) from `doc`. -/
def renderGithub (doc : Json) : String :=
  let gs := groupFindings doc
  let bugs := gs.filter fun g =>
    match g with
    | f :: _ => isBugTier (jStr f "tier" "") && (findingSuppressed f).isNone
    | [] => false
  let emitted := (bugs.take githubMaxAnnotations).filterMap fun g =>
    match g with
    | [] => none
    | f :: _ =>
      let src := jStr f "src" ""
      let atPart := match parseFileLineCol src with
        | some (path, line, none) =>
          if !path.startsWith "/" && !path.startsWith "~" &&
             !path.toList.any (fun c => c == ' ' || c == '\t') then
            s!"file={githubEscape path true},line={line},"
          else ""
        | _ => ""
      let more := if g.length > 1 then s!" ({g.length} findings)" else ""
      let whereStr := findingWhere f
      let wherePref := if whereStr.isEmpty then "" else s!"{whereStr}: "
      let msg := jStr f "message" ""
      some s!"::error {atPart}title={githubEscape (findingTitle f) true}::{githubEscape wherePref}{githubEscape (msg ++ more)}"
  let overflow :=
    if bugs.length > githubMaxAnnotations then
      [s!"::warning title=AIRLean::{bugs.length - githubMaxAnnotations} more groups of findings: see the step summary or the SARIF/JSON output"]
    else []
  let noteLines := (jStrList doc "notes").map fun n =>
    s!"::warning title=AIRLean::{githubEscape n}"
  String.join ((emitted ++ overflow ++ noteLines).map (· ++ "\n"))

/-! ## 4. Markdown Summary & Grouped Findings Formatter (`renderMarkdown`) -/

private def countTierGroups (gs : List (List Json)) (targetTier : String) : Nat :=
  (gs.filter fun g =>
    match g with
    | f :: _ => toLowerStr (jStr f "tier" "") == targetTier && (findingSuppressed f).isNone
    | [] => false).length

private def countSuppressedGroups (gs : List (List Json)) : Nat :=
  (gs.filter fun g =>
    match g with
    | f :: _ => (findingSuppressed f).isSome
    | [] => false).length

/-- Render a concise standalone Markdown report (summary table, grouped findings, coverage) from `doc`. -/
def renderMarkdown (doc : Json) : String :=
  let gs := groupFindings doc
  let nConf := countTierGroups gs "confirmed"
  let nDef := countTierGroups gs "definite"
  let nSus := countTierGroups gs "suspect"
  let nSup := countSuppressedGroups gs
  let ver := jStr doc "airlean_version" "?"
  let code := jInt doc "exit_code" 0
  let cov := jGet doc "coverage"
  let full := jNat cov "full" 0
  let launches := jNat cov "launches" 0
  let gpuVal := jStr cov "gpu_validation" ""
  let notes := jStrList doc "notes"
  let header : List String := [
    s!"# AIRLean Report (v{ver})",
    "",
    s!"- **Exit code**: `{code}`",
    s!"- **Findings**: {nConf} CONFIRMED, {nDef} DEFINITE, {nSus} SUSPECT ({nSup} suppressed)",
    s!"- **Coverage**: every threadgroup analysed with exact inputs in {full} of {launches} launches" ++
      (if gpuVal.isEmpty then "" else s!"; GPU validation: {gpuVal}")
  ]
  let noteSec := if notes.isEmpty then [] else
    ["", "## Notes", ""] ++ notes.map (fun n => s!"- {n}")
  let summaryTable := if gs.isEmpty then [] else
    ["", "## Summary", "", "| Tier | Finding | Location | Fingerprint | Count |", "|---|---|---|---|---:|"] ++
    gs.filterMap fun g =>
      match g with
      | [] => none
      | f :: _ =>
        let tierRaw := toUpperStr (jStr f "tier" "suspect")
        let tierCell := match findingSuppressed f with
          | some _ => s!"{tierRaw} (suppressed)"
          | none => tierRaw
        let kind := jStr f "kind" "finding"
        let kernel := jStr f "kernel" ""
        let whereStr := findingWhere f
        let fp := findingFingerprint f
        some s!"| {mdCellEscape tierCell} | `{mdCellEscape kind}` in `{mdCellEscape kernel}` | {mdCellEscape whereStr} | `{mdCellEscape fp}` | {g.length} |"
  let findingSec := ["", "## Findings", ""] ++
    if gs.isEmpty then ["No findings."]
    else
      gs.flatMap fun g =>
        match g with
        | [] => []
        | f :: siblings =>
          let tier := toUpperStr (jStr f "tier" "suspect")
          let badge := match findingSuppressed f with
            | some r => s!"{tier} (suppressed: {r})"
            | none => tier
          let kind := jStr f "kind" "finding"
          let kernel := jStr f "kernel" ""
          let fp := findingFingerprint f
          let whereStr := findingWhere f
          let msg := jStr f "message" ""
          let metaBits :=
            [s!"fingerprint `{fp}`"] ++
            (if whereStr.isEmpty then [] else [s!"at `{whereStr}`"]) ++
            (if g.length > 1 then [s!"{g.length} grouped findings"] else [])
          let sibLines := if siblings.isEmpty then [] else
            ["", s!"- Additional grouped findings: {siblings.length}"]
          [
            s!"### [{badge}] `{kind}` in `{kernel}`",
            "",
            String.intercalate " | " metaBits,
            "",
            msg
          ] ++ sibLines ++ [""]
  let covSec := [
    "## Coverage",
    "",
    "| Metric | Value |",
    "|---|---|",
    s!"| Launches recorded | {launches} |",
    s!"| Every threadgroup analysed with exact inputs | {full} |"
  ]
  String.intercalate "\n" (header ++ noteSec ++ summaryTable ++ findingSec ++ covSec) ++ "\n"

/-! ## 5. Xcode Issue Navigator Diagnostics Formatter (`renderXcode`) -/

private def resolveXcodePath (path base : String) : String :=
  if path.startsWith "/" then normalizePosixPath path
  else if base.isEmpty then normalizePosixPath path
  else
    let joined := if base.endsWith "/" then base ++ path else base ++ "/" ++ path
    normalizePosixPath joined

private def xcodeLocation (f : Json) (base : String) : String × Nat × Nat × String :=
  let src := (jStr f "src" "").trimAscii.toString
  match parseFileLineCol src with
  | some (p, ln, col?) =>
    let pt := p.trimAscii.toString
    if !pt.isEmpty && !pt.startsWith "<" then
      (resolveXcodePath pt base, max 1 ln, max 1 (col?.getD 1), "")
    else
      let kern := String.ofList ((oneLine (jStr f "kernel" "")).toList.map fun c => if c == ':' then '_' else c)
      let fb := if kern.isEmpty then "<airlean>" else s!"<{kern}>"
      let extra := if !src.isEmpty then src else
        let line := jNat f "line" 0
        if line > 0 then s!"AIR line {line}" else ""
      (fb, 1, 1, extra)
  | none =>
    let kern := String.ofList ((oneLine (jStr f "kernel" "")).toList.map fun c => if c == ':' then '_' else c)
    let fb := if kern.isEmpty then "<airlean>" else s!"<{kern}>"
    let extra := if !src.isEmpty then src else
      let line := jNat f "line" 0
      if line > 0 then s!"AIR line {line}" else ""
    (fb, 1, 1, extra)

def xcodeSeverity (tier : String) : String :=
  match toLowerStr tier with
  | "confirmed" | "definite" => "error"
  | "note" | "info" => "note"
  | _ => "warning"

/-- Render Xcode Issue Navigator diagnostics (`file:line:col: error|warning|note: ...`) from `doc`. -/
def renderXcode (doc : Json) (cwd? : Option String := none) : String :=
  let rawBase := match cwd? with
    | some c => c
    | none => jStr doc "cwd" ""
  let base := oneLine rawBase
  let findingLines := (jArr doc "findings").filterMap fun f =>
    if (findingSuppressed f).isSome then none
    else
      let tierRaw := jStr f "tier" "suspect"
      let sev := xcodeSeverity tierRaw
      let tierTag := toUpperStr tierRaw
      let kind := oneLine (jStr f "kind" "finding")
      let kernel := oneLine (jStr f "kernel" "")
      let msg := oneLine (jStr f "message" "")
      let (loc, line, col, extraWhere) := xcodeLocation f base
      let addr := oneLine (jStr f "address" "")
      let ctxParts :=
        (if extraWhere.isEmpty then [] else [oneLine extraWhere]) ++
        (if !addr.isEmpty && !containsSubstr msg addr then [addr] else [])
      let headParts :=
        (if kernel.isEmpty then [] else [s!"in {kernel}"]) ++
        (if ctxParts.isEmpty then [] else [s!"({String.intercalate ", " ctxParts})"])
      let prefixStr := String.intercalate " " headParts
      let body :=
        if !prefixStr.isEmpty && !msg.isEmpty then s!"{prefixStr}: {msg}"
        else if !prefixStr.isEmpty then prefixStr
        else msg
      let full := s!"{loc}:{line}:{col}: {sev}: [AIRLean {tierTag} {kind}] {body}"
      some full.trimAsciiEnd.toString
  let noteLines := (jStrList doc "notes").filterMap fun n =>
    let clean := oneLine n
    if clean.isEmpty then none
    else some s!"<airlean>:1:1: warning: [AIRLean NOTE] {clean}"
  String.join ((findingLines ++ noteLines).map (· ++ "\n"))

/-! ## 6. Suppression TOML Formatter (`renderSuppressToml`) -/

private def tomlQuote (s : String) : String :=
  (Json.str s).compress

private def parseLibraryOwner (owner : String) : Option (String × String) :=
  match owner.splitOn " " with
  | ["library", lib, ver] =>
    let numPrefix := String.ofList (ver.toList.takeWhile fun c => isAsciiDigit c || c == '.')
    let trimmed := String.ofList (numPrefix.toList.reverse.dropWhile (· == '.')).reverse
    if !lib.isEmpty && !trimmed.isEmpty && trimmed.toList.any isAsciiDigit then
      some (lib, trimmed)
    else none
  | _ => none

private def formatSuppressStanza (f : Json) (reason : String) (expires? : Option String) : String :=
  let kind := jStr f "kind" "finding"
  let kernel := jStr f "kernel" ""
  let place := findingWhere f
  let fp := findingFingerprint f
  let header := s!"# {kind} in {kernel}" ++ (if place.isEmpty then "" else s!" ({place})")
  let libLines := match findingOwner f with
    | some owner =>
      match parseLibraryOwner owner with
      | some (lib, ver) => [s!"library = {tomlQuote lib}", s!"versions = {tomlQuote ("==" ++ ver)}"]
      | none => []
    | none => []
  let expLines := match expires? with
    | some exp => if exp.isEmpty then [] else [s!"expires = {tomlQuote exp}"]
    | none => []
  let lines := [
    "[[suppress]]",
    header,
    s!"fingerprint = {tomlQuote fp}"
  ] ++ libLines ++ expLines ++ [
    s!"reason = {tomlQuote reason}"
  ]
  String.intercalate "\n" lines ++ "\n"

private def renderSuppressAux (reason : String) (expires? : Option String) (seen : List String) :
    List Json → List String
  | [] => []
  | f :: fs =>
    if (findingSuppressed f).isSome then
      renderSuppressAux reason expires? seen fs
    else
      let fp := findingFingerprint f
      if seen.contains fp then
        renderSuppressAux reason expires? seen fs
      else
        formatSuppressStanza f reason expires? :: renderSuppressAux reason expires? (fp :: seen) fs

/-- Render canonical `[[suppress]]` TOML stanzas deduped by fingerprint for all unsuppressed findings. -/
def renderSuppressToml (doc : Json)
    (reason : String := "TODO: explain why this finding is accepted")
    (expires? : Option String := none) : String :=
  String.intercalate "\n" (renderSuppressAux reason expires? [] (jArr doc "findings"))

/-! ## 7. Self-Contained HTML5 Report Formatter (`renderHtml`) -/

private def htmlCss : String :=
  ":root{--bg:#fff;--fg:#1f2328;--muted:#59636e;--border:#d0d7de;--card:#f6f8fa;--confirmed:#cf222e;--definite:#bc4c00;--suspect:#6e7781;}" ++
  "body{font-family:system-ui,-apple-system,sans-serif;background:var(--bg);color:var(--fg);max-width:1080px;margin:0 auto;padding:24px;line-height:1.5;}" ++
  ".meta{color:var(--muted);margin-bottom:16px;}" ++
  ".cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px;margin:16px 0;}" ++
  ".card{background:var(--card);border:1px solid var(--border);border-radius:8px;padding:12px 16px;}" ++
  ".card .label{font-size:12px;text-transform:uppercase;color:var(--muted);}" ++
  ".card .value{font-size:24px;font-weight:700;}" ++
  "table{width:100%;border-collapse:collapse;margin:12px 0;}" ++
  "th,td{border:1px solid var(--border);padding:8px 10px;text-align:left;vertical-align:top;}" ++
  "th{background:var(--card);}" ++
  ".badge{display:inline-block;padding:2px 8px;border-radius:12px;font-size:12px;font-weight:600;color:#fff;}" ++
  ".badge-confirmed{background:var(--confirmed);}.badge-definite{background:var(--definite);}.badge-suspect{background:var(--suspect);}" ++
  ".note{background:#fff8c5;border:1px solid #d4a72c;border-radius:6px;padding:10px 14px;margin:8px 0;}" ++
  "code{font-family:ui-monospace,Menlo,monospace;font-size:90%;}"

/-- Render a self-contained single-file HTML5 report (zero external assets) from `doc`. -/
def renderHtml (doc : Json) : String :=
  let gs := groupFindings doc
  let nConf := countTierGroups gs "confirmed"
  let nDef := countTierGroups gs "definite"
  let nSus := countTierGroups gs "suspect"
  let nSup := countSuppressedGroups gs
  let ver := htmlEscape (jStr doc "airlean_version" "?")
  let code := jInt doc "exit_code" 0
  let cov := jGet doc "coverage"
  let full := jNat cov "full" 0
  let launches := jNat cov "launches" 0
  let env := jGet doc "environment"
  let gpu := jStr env "gpu" ""
  let macos := jStr env "macos" ""
  let notes := jStrList doc "notes"
  let metaHtml :=
    s!"<div class=\"meta\">AIRLean {ver} &middot; exit code <code>{code}</code>" ++
    (if gpu.isEmpty then "" else s!" &middot; {htmlEscape gpu}") ++
    (if macos.isEmpty then "" else s!" &middot; macOS {htmlEscape macos}") ++
    "</div>"
  let cardsHtml := [
    "<div class=\"cards\">",
    s!"<div class=\"card\"><div class=\"label\">Confirmed</div><div class=\"value\" style=\"color:var(--confirmed)\">{nConf}</div></div>",
    s!"<div class=\"card\"><div class=\"label\">Definite</div><div class=\"value\" style=\"color:var(--definite)\">{nDef}</div></div>",
    s!"<div class=\"card\"><div class=\"label\">Suspect</div><div class=\"value\" style=\"color:var(--suspect)\">{nSus}</div></div>",
    s!"<div class=\"card\"><div class=\"label\">Suppressed</div><div class=\"value\">{nSup}</div></div>",
    s!"<div class=\"card\"><div class=\"label\">Full Coverage</div><div class=\"value\">{full}/{launches}</div></div>",
    "</div>"
  ]
  let notesHtml := if notes.isEmpty then [] else
    ["<h2>Run Notes</h2>"] ++ notes.map fun n => s!"<div class=\"note\">{htmlEscape n}</div>"
  let findingsHtml := ["<h2>Findings</h2>"] ++
    if gs.isEmpty then ["<p>No findings reported.</p>"]
    else
      ["<table><thead><tr><th>Tier</th><th>Kind</th><th>Kernel</th><th>Location</th><th>Fingerprint</th><th>Message</th><th>Count</th></tr></thead><tbody>"] ++
      (gs.filterMap fun g =>
        match g with
        | [] => none
        | f :: _ =>
          let tierLow := toLowerStr (jStr f "tier" "suspect")
          let tierUp := toUpperStr tierLow
          let kind := htmlEscape (jStr f "kind" "finding")
          let kernel := htmlEscape (jStr f "kernel" "")
          let whereStr := htmlEscape (findingWhere f)
          let fp := htmlEscape (findingFingerprint f)
          let msg := htmlEscape (jStr f "message" "")
          let supTag := match findingSuppressed f with
            | some r => s!" <span class=\"meta\">(suppressed: {htmlEscape r})</span>"
            | none => ""
          some s!"<tr><td><span class=\"badge badge-{htmlEscape tierLow}\">{htmlEscape tierUp}</span>{supTag}</td><td><code>{kind}</code></td><td><code>{kernel}</code></td><td><code>{whereStr}</code></td><td><code>{fp}</code></td><td>{msg}</td><td>{g.length}</td></tr>") ++
      ["</tbody></table>"]
  let naEntries := (jObjEntries (jGet cov "not_analysed")).mergeSort (fun a b => a.1 ≤ b.1)
  let naRows := naEntries.map fun (reason, cnt) =>
    s!"<tr><th>Not analysed: <code>{htmlEscape reason}</code></th><td>{htmlEscape cnt.compress}</td></tr>"
  let covHtml := [
    "<h2>Coverage</h2>",
    "<table><thead><tr><th>Metric</th><th>Value</th></tr></thead><tbody>",
    s!"<tr><th>Launches recorded</th><td>{launches}</td></tr>",
    s!"<tr><th>Every threadgroup analysed with exact inputs</th><td>{full}</td></tr>"
  ] ++ naRows ++ ["</tbody></table>"]
  let parts := [
    "<!DOCTYPE html>",
    "<html lang=\"en\">",
    "<head>",
    "<meta charset=\"utf-8\">",
    "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">",
    s!"<title>AIRLean Report (v{ver}, exit {code})</title>",
    s!"<style>\n{htmlCss}\n</style>",
    "</head>",
    "<body>",
    "<h1>AIRLean Report</h1>",
    metaHtml
  ] ++ cardsHtml ++ notesHtml ++ findingsHtml ++ covHtml ++ ["</body>", "</html>", ""]
  String.intercalate "\n" parts

/-! ## Headline Theorems -/

private theorem xmlEscapeChar_no_lt (c : Char) : '<' ∉ xmlEscapeChar c := by
  unfold xmlEscapeChar
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · split
            · decide
            · split
              · decide
              · split
                · decide
                · split
                  · decide
                  · intro hMem
                    simp only [List.mem_singleton] at hMem
                    subst hMem
                    contradiction

/-- XML escaping never leaves a raw `<` character in its output. -/
theorem xmlEscape_no_raw_lt (s : String) : '<' ∉ (xmlEscape s).toList := by
  unfold xmlEscape
  rw [String.toList_ofList, List.mem_flatMap]
  rintro ⟨c, _, hc⟩
  exact xmlEscapeChar_no_lt c hc

private theorem htmlEscapeChar_no_lt (c : Char) : '<' ∉ htmlEscapeChar c := by
  unfold htmlEscapeChar
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · intro hMem
            simp only [List.mem_singleton] at hMem
            subst hMem
            contradiction

/-- HTML escaping never leaves a raw `<` character in its output. -/
theorem htmlEscape_no_raw_lt (s : String) : '<' ∉ (htmlEscape s).toList := by
  unfold htmlEscape
  rw [String.toList_ofList, List.mem_flatMap]
  rintro ⟨c, _, hc⟩
  exact htmlEscapeChar_no_lt c hc

/-- `DEFINITE` findings always map to SARIF level `"error"`. -/
theorem sarifLevel_definite_is_error :
    sarifLevel "definite" = "error" ∧ sarifLevel "DEFINITE" = "error" := by
  constructor <;> decide

/-- `CONFIRMED` findings always map to SARIF level `"error"`. -/
theorem sarifLevel_confirmed_is_error :
    sarifLevel "confirmed" = "error" ∧ sarifLevel "CONFIRMED" = "error" := by
  constructor <;> decide

/-- Every rendered SARIF document declares SARIF schema version `"2.1.0"`. -/
theorem sarif_version_210 (doc : Json) :
    (renderSarif doc).getObjVal? "version" = .ok (.str "2.1.0") := by
  unfold renderSarif
  rfl

private theorem githubEscapeChar_no_nl (prop : Bool) (c : Char) : '\n' ∉ githubEscapeChar prop c := by
  unfold githubEscapeChar
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · intro hMem
            simp only [List.mem_singleton] at hMem
            subst hMem
            contradiction

/-- GitHub Actions workflow escaping never leaves a raw newline `\n` in its output. -/
theorem githubEscape_no_newline (s : String) (prop : Bool) :
    '\n' ∉ (githubEscape s prop).toList := by
  unfold githubEscape
  rw [String.toList_ofList, List.mem_flatMap]
  rintro ⟨c, _, hc⟩
  exact githubEscapeChar_no_nl prop c hc

end AIRLean.Report.Formats
