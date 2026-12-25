import Lean.Data.Json

/-!
# Pure Lean 4 MSL/Itanium Symbol Demangler, CLI Formatter & `findings-v1` Assembler

Pure-computation core for `airlean/cli/formatting.py`:
- Terminal control-character / ANSI / Unicode bidi & tag sanitizer (`sanitizeInline`,
  `sanitizeBlock`) and Markdown escaping (`mdEscape`).
- Binary human-readable byte-size formatter (`sizeText`: `B`, `KiB`, `MiB`, `GiB`).
- Pure-Lean C++/Metal Itanium `_Z...` symbol demangler (`demangle`) and threadgroup
  local-static text demangler (`demangleText`).
- Human summary/finding/coverage formatters (`summaryLine`, `formatFinding`, `formatCoverage`)
  and `findings-v1` JSON document envelope assembler (`buildFindingsV1`).

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.CliFormat

open Lean

/-! ## Terminal Sanitization (`sanitizeInline`, `sanitizeBlock`, `mdEscape`) -/

def hexChar (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | _ => 'f'

def hex2Chars (n : Nat) : List Char :=
  [hexChar (n / 16), hexChar n]

def hex4Chars (n : Nat) : List Char :=
  [hexChar (n / 4096), hexChar (n / 256), hexChar (n / 16), hexChar n]

def hex8Chars (n : Nat) : List Char :=
  hex4Chars (n / 65536) ++ hex4Chars (n % 65536)

/-- Unicode bidirectional overrides and tag characters stripped/escaped by `sanitizeInline`. -/
def isBidiOrTag (cp : Nat) : Bool :=
  cp == 0x061C ||
    (0x200E ≤ cp && cp ≤ 0x200F) ||
    (0x202A ≤ cp && cp ≤ 0x202E) ||
    (0x2066 ≤ cp && cp ≤ 0x2069) ||
    (0xE0000 ≤ cp && cp ≤ 0xE007F)

/-- Character-level sanitizer matching `airlean.cli.formatting.sanitize_inline`. -/
def sanitizeCharList (c : Char) : List Char :=
  let cp := c.toNat
  if cp < 0x20 then
    if c == '\r' then ['\\', 'r']
    else if c == '\n' then ['\\', 'n']
    else if c == '\t' then ['\\', 't']
    else '\\' :: 'x' :: hex2Chars cp
  else if cp == 0x7F || (0x80 ≤ cp && cp ≤ 0x9F) then
    '\\' :: 'x' :: hex2Chars cp
  else if isBidiOrTag cp then
    if cp ≤ 0xFFFF then '\\' :: 'u' :: hex4Chars cp
    else '\\' :: 'U' :: hex8Chars cp
  else
    [c]

/-- Escape ANSI/C0/DEL/C1 control characters, Unicode bidi overrides, and tag characters. -/
def sanitizeInline (text : String) : String :=
  String.ofList (text.toList.flatMap sanitizeCharList)

private def normalizeCrLf (s : String) : String :=
  String.intercalate "\n" (s.splitOn "\r\n")

/-- Render untrusted multi-line text inside a gutter with every line sanitized. -/
def sanitizeBlock (text : String) (gutter : String := "  | ") : String :=
  if text.isEmpty then ""
  else
    let norm := normalizeCrLf text
    String.intercalate "\n" ((norm.splitOn "\n").map fun line => gutter ++ sanitizeInline line)

private def isMarkdownMeta (c : Char) : Bool :=
  c == '\\' || c == '`' || c == '*' || c == '_' || c == '[' || c == ']' ||
    c == '<' || c == '>' || c == '|' || c == '~'

/-- Collapse whitespace and escape Markdown metacharacters (`airlean.cli.formatting.md`). -/
def mdEscape (text : String) : String :=
  let words := (text.splitOn " ").foldr (fun chunk acc =>
    let sub := (chunk.splitOn "\n").foldr (fun a b =>
      ((a.splitOn "\t").filter (fun t => !t.isEmpty)) ++ b) []
    sub ++ acc) []
  let joined := String.intercalate " " words
  String.ofList (joined.toList.flatMap fun c => if isMarkdownMeta c then ['\\', c] else [c])

/-! ## Binary Byte-Size Formatter (`sizeText`: `B` / `KiB` / `MiB` / `GiB`) -/

private def formatScaled1 (n denom : Nat) (unit : String) : String :=
  let tenths := (n * 10 + denom / 2) / denom
  let whole := tenths / 10
  let frac := tenths % 10
  s!"{whole}.{frac} " ++ unit

/-- Human-readable binary byte size (`512 B`, `1.5 KiB`, `2.0 MiB`, `3.2 GiB`). -/
def sizeText (n : Nat) : String :=
  if n < 1024 then
    toString n ++ " B"
  else if n < 1024 * 1024 then
    formatScaled1 n 1024 "KiB"
  else if n < 1024 * 1024 * 1024 then
    formatScaled1 n (1024 * 1024) "MiB"
  else
    formatScaled1 n (1024 * 1024 * 1024) "GiB"

/-! ## Pure-Lean MSL / Itanium `_Z...` Symbol Demangler -/

private def parseNatPrefix : List Char → Nat → Bool → Option (Nat × List Char)
  | c :: rest, acc, seen =>
    if c.isDigit then
      parseNatPrefix rest (acc * 10 + (c.toNat - '0'.toNat)) true
    else if seen then
      some (acc, c :: rest)
    else
      none
  | [], acc, seen =>
    if seen then some (acc, []) else none

private def parseLenName (cs : List Char) : Option (String × List Char) :=
  match parseNatPrefix cs 0 false with
  | some (n, rest) =>
    if n > 0 && rest.length ≥ n then
      some (String.ofList (rest.take n), rest.drop n)
    else
      none
  | none => none

private def decodeBuiltinType : List Char → Option (String × List Char)
  | 'v' :: rest => some ("void", rest)
  | 'b' :: rest => some ("bool", rest)
  | 'c' :: rest => some ("char", rest)
  | 'a' :: rest => some ("signed char", rest)
  | 'h' :: rest => some ("uchar", rest)
  | 's' :: rest => some ("short", rest)
  | 't' :: rest => some ("ushort", rest)
  | 'i' :: rest => some ("int", rest)
  | 'j' :: rest => some ("uint", rest)
  | 'l' :: rest => some ("long", rest)
  | 'm' :: rest => some ("ulong", rest)
  | 'x' :: rest => some ("long long", rest)
  | 'y' :: rest => some ("ulong long", rest)
  | 'f' :: rest => some ("float", rest)
  | 'd' :: rest => some ("double", rest)
  | 'D' :: 'h' :: rest => some ("half", rest)
  | 'D' :: 'f' :: '1' :: '6' :: 'b' :: rest => some ("bfloat", rest)
  | 'u' :: rest => parseLenName rest
  | _ => none

/-- Fuel-bounded parser for Itanium template arguments `I...E`. -/
private def parseTemplateArgs (fuel : Nat) (cs : List Char) (acc : List String) :
    Option (List String × List Char) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cs with
    | 'E' :: rest => some (acc.reverse, rest)
    | 'L' :: rest =>
      -- Literal non-type template arg `L<type><digits>E`
      match decodeBuiltinType rest with
      | some (_, afterTy) =>
        let litChars := afterTy.takeWhile (· != 'E')
        match afterTy.drop litChars.length with
        | 'E' :: afterLit =>
          let lit := String.ofList litChars
          parseTemplateArgs fuel' afterLit (lit :: acc)
        | _ => none
      | none => none
    | _ =>
      match decodeBuiltinType cs with
      | some (ty, rest) => parseTemplateArgs fuel' rest (ty :: acc)
      | none =>
        match parseLenName cs with
        | some (nm, rest) => parseTemplateArgs fuel' rest (nm :: acc)
        | none => none

/-- Fuel-bounded parser for nested Itanium names `N...E`. -/
private def parseNestedName (fuel : Nat) (cs : List Char) (acc : List String) :
    Option (List String × List Char) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cs with
    | 'E' :: rest => if acc.isEmpty then none else some (acc.reverse, rest)
    | 'K' :: rest | 'V' :: rest | 'r' :: rest | 'L' :: rest =>
      parseNestedName fuel' rest acc
    | 'I' :: rest =>
      match parseTemplateArgs fuel' rest [], acc with
      | some (targs, afterT), last :: prev =>
        let templated := s!"{last}<{String.intercalate ", " targs}>"
        parseNestedName fuel' afterT (templated :: prev)
      | _, _ => none
    | _ =>
      match parseLenName cs with
      | some (seg, rest) => parseNestedName fuel' rest (seg :: acc)
      | none => none

/-- Decode an Itanium `_Z...` mangled symbol body (after stripping `_Z` or `@_Z`). -/
private def demangleItaniumBody (body : List Char) (fuel : Nat) : Option String :=
  match body with
  | 'Z' :: rest =>
    -- Function-local static `_ZZ<func>E<len><local>`
    match parseNestedName fuel rest [] with
    | some (fnParts, afterE) =>
      match parseLenName afterE with
      | some (localName, _) =>
        some (String.intercalate "::" (fnParts ++ [localName]))
      | none => some (String.intercalate "::" fnParts)
    | none =>
      match parseLenName rest with
      | some (fnName, afterFn) =>
        match afterFn.dropWhile (· != 'E') with
        | 'E' :: afterE =>
          match parseLenName afterE with
          | some (localName, _) => some s!"{fnName}::{localName}"
          | none => some fnName
        | _ => some fnName
      | none => none
  | 'N' :: rest =>
    match parseNestedName fuel rest [] with
    | some (parts, _) => some (String.intercalate "::" parts)
    | none => none
  | 'L' :: rest =>
    match parseLenName rest with
    | some (nm, 'I' :: afterI) =>
      match parseTemplateArgs fuel afterI [] with
      | some (targs, _) => some s!"{nm}<{String.intercalate ", " targs}>"
      | none => some nm
    | some (nm, _) => some nm
    | none => none
  | _ =>
    match parseLenName body with
    | some (nm, 'I' :: afterI) =>
      match parseTemplateArgs fuel afterI [] with
      | some (targs, _) => some s!"{nm}<{String.intercalate ", " targs}>"
      | none => some nm
    | some (nm, _) => some nm
    | none => none

/-- Pure-Lean C++/Metal Itanium `_Z...` symbol demangler.
Non-mangled identifiers (not starting with `_Z` or `@_Z`) pass through verbatim. -/
def demangle (sym : String) : String :=
  if sym.startsWith "_Z" then
    let body := (sym.drop 2).toString.toList
    (demangleItaniumBody body (body.length + 1)).getD sym
  else if sym.startsWith "@_Z" then
    let body := (sym.drop 3).toString.toList
    (demangleItaniumBody body (body.length + 1)).getD sym
  else
    sym

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isIdentStr (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_') && rest.all isIdentChar

/-- Extract `'NAME'` from a function-local static `_ZZ<func>E<len><NAME>` token,
matching `airlean.cli.formatting._local_name`. -/
def demangleLocalStaticToken (tok : String) : String :=
  let rec tryAfterE (cs : List Char) : Option String :=
    match cs with
    | [] => none
    | 'E' :: rest =>
      match parseNatPrefix rest 0 false with
      | some (n, tail) =>
        let name := String.ofList tail
        if tail.length == n && isIdentStr name then some s!"'{name}'"
        else tryAfterE rest
      | none => tryAfterE rest
    | _ :: rest => tryAfterE rest
  if tok.startsWith "_ZZ" || tok.startsWith "@_ZZ" then
    (tryAfterE tok.toList).getD tok
  else
    tok

/-- Demangle embedded `_ZZ...` local static names inside a free-form message string. -/
def demangleText (text : String) : String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List Char) : String :=
    match cs with
    | [] =>
      let tail := if cur.isEmpty then [] else (demangleLocalStaticToken (String.ofList cur.reverse)).toList
      String.ofList (acc.reverse ++ tail)
    | c :: rest =>
      if isIdentChar c || (cur.isEmpty && c == '@') then
        go rest (c :: cur) acc
      else if cur.isEmpty then
        go rest [] (c :: acc)
      else
        let tok := demangleLocalStaticToken (String.ofList cur.reverse)
        go rest [] (c :: (tok.toList.reverse ++ acc))
  go text.toList [] []

/-! ## Human Summary, Finding, Coverage & `findings-v1` Document Assembly -/

/-- Human summary line matching `airlean.cli.formatting.summary_line`. -/
def summaryLine (fullLaunches totalLaunches suspectCount suspectGroups : Nat)
    (suspectShown : Bool := false) : String :=
  if suspectCount > 0 then
    let groups :=
      if suspectGroups > 0 && suspectGroups < suspectCount then
        s!" in {suspectGroups} groups"
      else ""
    let hint := if suspectShown then "" else ", shown with --all"
    s!"no CONFIRMED/DEFINITE findings in {fullLaunches} of {totalLaunches} launches ({suspectCount} SUSPECT{groups}{hint})"
  else
    s!"no findings in {fullLaunches} of {totalLaunches} launches"

/-- Compact finding record for one-line human formatting. -/
structure FindingLineInput where
  tier : String
  kind : String
  kernel : String
  message : String
  fingerprint : String
  owner : Option String := none
  src : Option String := none
  line : Option Nat := none
  seq : Option Nat := none
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Format a single finding line cleanly and safely (`sanitizeInline`). -/
def formatFindingLine (f : FindingLineInput) : String :=
  let locParts :=
    (match f.src with | some s => if s.isEmpty then [] else [s] | none => []) ++
    (match f.line with | some n => if n > 0 then [s!"AIR line {n}"] else [] | none => [])
  let loc := if locParts.isEmpty then "" else s!" ({String.intercalate ", " locParts})"
  let owner := match f.owner with | some o => if o.isEmpty then "" else s!" [{o}]" | none => ""
  let tagParts :=
    (match f.seq with | some s => [s!"seq {s}"] | none => []) ++
    (if f.fingerprint.isEmpty then [] else [s!"id {f.fingerprint}"])
  let tag := String.intercalate ", " tagParts
  let raw := s!"[{f.tier.toUpper}] {f.kind} in {f.kernel}{owner}{loc}: {f.message} [{tag}]"
  sanitizeInline (demangleText raw)

/-- Coverage summary record matching `airlean.cli.formatting.coverage_lines`. -/
structure CoverageInput where
  launches : Nat := 0
  full : Nat := 0
  generated : Nat := 0
  represented : Nat := 0
  fromCache : Nat := 0
  appleReplayed : Nat := 0
  recordingNotes : List String := []
  recorderNotes : List String := []
  deriving Repr, DecidableEq, BEq, Inhabited

def formatCoverageLines (c : CoverageInput) : List String :=
  if c.launches == 0 then
    ["coverage: no launches recorded"] ++
      c.recordingNotes.map (fun x => s!"  recording: {sanitizeInline x}") ++
      c.recorderNotes.map (fun x => s!"  recorder: {sanitizeInline x}")
  else
    [ s!"coverage: {c.launches} launches recorded"
    , s!"  every threadgroup analysed with exact inputs: {c.full}"
    ] ++
    (if c.generated > 0 then
      [s!"  every threadgroup, generated inputs: {c.generated}; raise AIRLEAN_RECORD_MAX_BYTES or drop --no-snapshot for exact inputs"]
     else []) ++
    (if c.represented > 0 then
      [s!"  same kernel, shape and arguments as an analysed launch, its data not checked: {c.represented}; MTLREC_DEDUPE_N=0 snapshots every launch"]
     else []) ++
    (if c.fromCache > 0 then
      [s!"  results served by the result cache (--no-cache analyses again): {c.fromCache}"]
     else []) ++
    (if c.appleReplayed > 0 then
      [s!"  Apple code, GPU replay only (validation, sentinel guards): {c.appleReplayed}"]
     else []) ++
    c.recordingNotes.map (fun x => s!"  recording: {sanitizeInline x}") ++
    c.recorderNotes.map (fun x => s!"  recorder: {sanitizeInline x}")

/-- Input envelope for constructing a schema-version-1 `findings-v1` JSON document. -/
structure FindingsV1Envelope where
  airleanVersion : String
  cwd : String
  exitCode : Nat
  docs : String
  kernels : List Json := []
  skipped : List Json := []
  environment : Json := Json.mkObj []
  notes : List String := []
  stats : Json := Json.mkObj []
  coverage : Json := Json.mkObj []
  findings : List Json := []
  notAnalysed : List Json := []
  command : Option String := none
  repo : Option String := none
  deriving Inhabited

/-- Assemble a canonical `airlean-findings` schema v1 JSON document. -/
def buildFindingsV1 (env : FindingsV1Envelope) : Json :=
  let base : List (String × Json) :=
    [ ("schema", .str "airlean-findings")
    , ("schema_version", .num 1)
    , ("airlean_version", .str env.airleanVersion)
    ] ++
    (match env.command with | some c => [("command", .str c)] | none => []) ++
    (match env.repo with | some r => [("repo", .str r)] | none => []) ++
    [ ("kernels", .arr env.kernels.toArray)
    , ("skipped", .arr env.skipped.toArray)
    , ("environment", env.environment)
    , ("cwd", .str env.cwd)
    , ("exit_code", .num env.exitCode)
    , ("docs", .str env.docs)
    , ("notes", .arr (env.notes.map Json.str).toArray)
    , ("stats", env.stats)
    , ("coverage", env.coverage)
    , ("findings", .arr env.findings.toArray)
    , ("not_analysed", .arr env.notAnalysed.toArray)
    ]
  Json.mkObj base

/-! ## Headline Theorems -/

private theorem hexChar_safe (n : Nat) :
    hexChar n ≠ '\x1b' ∧ hexChar n ≠ '\n' ∧ hexChar n ≠ '\r' := by
  unfold hexChar
  split <;> decide

private theorem hex2Chars_safe (n : Nat) :
    ∀ ch ∈ hex2Chars n, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch
  simp only [hex2Chars, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact hexChar_safe (n / 16)
  · exact hexChar_safe n

private theorem hex4Chars_safe (n : Nat) :
    ∀ ch ∈ hex4Chars n, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch
  simp only [hex4Chars, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact hexChar_safe (n / 4096)
  · exact hexChar_safe (n / 256)
  · exact hexChar_safe (n / 16)
  · exact hexChar_safe n

private theorem hex8Chars_safe (n : Nat) :
    ∀ ch ∈ hex8Chars n, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch
  unfold hex8Chars at hch
  rw [List.mem_append] at hch
  rcases hch with h1 | h2
  · exact hex4Chars_safe _ ch h1
  · exact hex4Chars_safe _ ch h2

private theorem sanitizeCharList_safe (c : Char) :
    ∀ ch ∈ sanitizeCharList c, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch
  unfold sanitizeCharList at hch
  dsimp only at hch
  by_cases hlt : c.toNat < 0x20
  · simp only [hlt, ↓reduceIte] at hch
    by_cases hr : (c == '\r') = true
    · simp only [hr, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl <;> decide
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hch
      by_cases hn : (c == '\n') = true
      · simp only [hn, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl <;> decide
      · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hch
        by_cases ht : (c == '\t') = true
        · simp only [ht, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hch
          rcases hch with rfl | rfl <;> decide
        · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hch
          rcases hch with rfl | rfl | hhex
          · decide
          · decide
          · exact hex2Chars_safe _ ch hhex
  · simp only [hlt, ↓reduceIte] at hch
    by_cases hc1 : (c.toNat == 0x7F || (0x80 ≤ c.toNat && c.toNat ≤ 0x9F)) = true
    · simp only [hc1, ↓reduceIte, List.mem_cons] at hch
      rcases hch with rfl | rfl | hhex
      · decide
      · decide
      · exact hex2Chars_safe _ ch hhex
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hch
      by_cases hbidi : isBidiOrTag c.toNat = true
      · simp only [hbidi, ↓reduceIte] at hch
        by_cases hbmp : c.toNat ≤ 0xFFFF
        · simp only [hbmp, ↓reduceIte, List.mem_cons] at hch
          rcases hch with rfl | rfl | hhex
          · decide
          · decide
          · exact hex4Chars_safe _ ch hhex
        · simp only [hbmp, ↓reduceIte, List.mem_cons] at hch
          rcases hch with rfl | rfl | hhex
          · decide
          · decide
          · exact hex8Chars_safe _ ch hhex
      · simp only [hbidi, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hch
        subst hch
        refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> exact hlt (by decide)

/-- **Theorem `sanitizeInline_no_esc_or_newline`**: `sanitizeInline` guarantees that no ASCII ESC
(`0x1b`), LF (`'\n'`), or CR (`'\r'`) character ever appears in its output. -/
theorem sanitizeInline_no_esc_or_newline (s : String) :
    ∀ ch ∈ (sanitizeInline s).toList, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch
  unfold sanitizeInline at hch
  rw [String.toList_ofList, List.mem_flatMap] at hch
  rcases hch with ⟨c, _, hc⟩
  exact sanitizeCharList_safe c ch hc

private theorem append_ne_empty_of_right {a b : String} (hb : b.length > 0) : a ++ b ≠ "" := by
  intro h
  have hlen : (a ++ b).length = 0 := by rw [h]; rfl
  rw [String.length_append] at hlen
  omega

/-- **Theorem `sizeText_nonempty`**: `sizeText` always produces a non-empty string for any byte count. -/
theorem sizeText_nonempty (n : Nat) : sizeText n ≠ "" := by
  unfold sizeText formatScaled1
  split
  · exact append_ne_empty_of_right (by decide)
  · split
    · exact append_ne_empty_of_right (by decide)
    · split
      · exact append_ne_empty_of_right (by decide)
      · exact append_ne_empty_of_right (by decide)

/-- **Theorem `demangle_plain_id`**: plain identifiers not starting with `_Z` or `@_Z` pass
through `demangle` completely unchanged. -/
theorem demangle_plain_id (s : String)
    (h1 : s.startsWith "_Z" = false)
    (h2 : s.startsWith "@_Z" = false) :
    demangle s = s := by
  unfold demangle
  simp [h1, h2]

end AIRLean.Engine.CliFormat
