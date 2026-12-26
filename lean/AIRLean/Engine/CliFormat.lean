import AIRLean.JsonUtil

/-!
# Pure Lean 4 MSL/Itanium Symbol Demangler, CLI Formatter & `findings-v1` Assembler (`AIRLean.Engine.CliFormat`)
-/

namespace AIRLean.Engine.CliFormat

open Lean AIRLean.JsonUtil

/-! ## Terminal Sanitization (`sanitizeInline`, `sanitizeBlock`, `mdEscape`) -/

def hexChar (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + d - 10)

def hexChars : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => hexChars k (n / 16) ++ [hexChar n]

def hex2Chars (n : Nat) : List Char := hexChars 2 n
def hex4Chars (n : Nat) : List Char := hexChars 4 n
def hex8Chars (n : Nat) : List Char := hexChars 8 n

/-- Unicode bidirectional overrides and tag characters escaped by `sanitizeInline`. -/
def isBidiOrTag (cp : Nat) : Bool :=
  cp == 0x061C || (0x200E ≤ cp && cp ≤ 0x200F) || (0x202A ≤ cp && cp ≤ 0x202E) ||
    (0x2066 ≤ cp && cp ≤ 0x2069) || (0xE0000 ≤ cp && cp ≤ 0xE007F)

/-- Character-level sanitizer escaping control, ANSI, bidi, and tag characters. -/
def sanitizeCharList (c : Char) : List Char :=
  let cp := c.toNat
  if cp < 0x20 then
    if c == '\r' then ['\\', 'r']
    else if c == '\n' then ['\\', 'n']
    else if c == '\t' then ['\\', 't']
    else '\\' :: 'x' :: hex2Chars cp
  else if cp == 0x7F || (0x80 ≤ cp && cp ≤ 0x9F) then '\\' :: 'x' :: hex2Chars cp
  else if isBidiOrTag cp then
    if cp ≤ 0xFFFF then '\\' :: 'u' :: hex4Chars cp else '\\' :: 'U' :: hex8Chars cp
  else [c]

def sanitizeInline (text : String) : String :=
  String.ofList (text.toList.flatMap sanitizeCharList)

def sanitizeBlock (text : String) (gutter : String := "  | ") : String :=
  if text.isEmpty then ""
  else
    let norm := String.intercalate "\n" (text.splitOn "\r\n")
    String.intercalate "\n" ((norm.splitOn "\n").map fun line => gutter ++ sanitizeInline line)

private def isMarkdownMeta (c : Char) : Bool :=
  "\\`*_[]<>|~".contains c

/-- Collapse whitespace and escape Markdown metacharacters. -/
def mdEscape (text : String) : String :=
  let words := (text.splitOn " ").flatMap fun chunk =>
    (chunk.splitOn "\n").flatMap fun a => (a.splitOn "\t").filter (!·.isEmpty)
  let joined := String.intercalate " " words
  String.ofList (joined.toList.flatMap fun c => if isMarkdownMeta c then ['\\', c] else [c])

/-! ## Binary Byte-Size Formatter (`sizeText`: `B` / `KiB` / `MiB` / `GiB`) -/

private def formatScaled1 (n denom : Nat) (unit : String) : String :=
  let t := (n * 10 + denom / 2) / denom
  s!"{t / 10}.{t % 10} " ++ unit

def sizeText (n : Nat) : String :=
  if n < 1024 then toString n ++ " B"
  else if n < 1024 * 1024 then formatScaled1 n 1024 "KiB"
  else if n < 1024 * 1024 * 1024 then formatScaled1 n (1024 * 1024) "MiB"
  else formatScaled1 n (1024 * 1024 * 1024) "GiB"

/-! ## Pure-Lean MSL / Itanium `_Z...` Symbol Demangler -/

private def parseNatPrefix : List Char → Nat → Bool → Option (Nat × List Char)
  | c :: rest, acc, seen =>
    if c.isDigit then parseNatPrefix rest (acc * 10 + (c.toNat - '0'.toNat)) true
    else if seen then some (acc, c :: rest) else none
  | [], acc, seen => if seen then some (acc, []) else none

private def parseLenName (cs : List Char) : Option (String × List Char) :=
  match parseNatPrefix cs 0 false with
  | some (n, rest) => if n > 0 && rest.length ≥ n then some (String.ofList (rest.take n), rest.drop n) else none
  | none => none

private def builtinTypeTable : List (Char × String) :=
  [('v', "void"), ('b', "bool"), ('c', "char"), ('a', "signed char"), ('h', "uchar"),
   ('s', "short"), ('t', "ushort"), ('i', "int"), ('j', "uint"), ('l', "long"),
   ('m', "ulong"), ('x', "long long"), ('y', "ulong long"), ('f', "float"), ('d', "double")]

private def decodeBuiltinType : List Char → Option (String × List Char)
  | 'D' :: 'h' :: rest => some ("half", rest)
  | 'D' :: 'f' :: '1' :: '6' :: 'b' :: rest => some ("bfloat", rest)
  | 'u' :: rest => parseLenName rest
  | c :: rest => (builtinTypeTable.lookup c).map (·, rest)
  | [] => none

private def parseTemplateArgs : Nat → List Char → List String → Option (List String × List Char)
  | 0, _, _ => none
  | fuel' + 1, 'E' :: rest, acc => some (acc.reverse, rest)
  | fuel' + 1, 'L' :: rest, acc =>
    match decodeBuiltinType rest with
    | some (_, afterTy) =>
      let litChars := afterTy.takeWhile (· != 'E')
      match afterTy.drop litChars.length with
      | 'E' :: afterLit => parseTemplateArgs fuel' afterLit (String.ofList litChars :: acc)
      | _ => none
    | none => none
  | fuel' + 1, cs, acc =>
    match decodeBuiltinType cs <|> parseLenName cs with
    | some (s, rest) => parseTemplateArgs fuel' rest (s :: acc)
    | none => none

private def parseNestedName : Nat → List Char → List String → Option (List String × List Char)
  | 0, _, _ => none
  | _, 'E' :: rest, acc => if acc.isEmpty then none else some (acc.reverse, rest)
  | fuel' + 1, 'K' :: rest, acc | fuel' + 1, 'V' :: rest, acc
  | fuel' + 1, 'r' :: rest, acc | fuel' + 1, 'L' :: rest, acc => parseNestedName fuel' rest acc
  | fuel' + 1, 'I' :: rest, last :: prev =>
    match parseTemplateArgs fuel' rest [] with
    | some (targs, afterT) => parseNestedName fuel' afterT (s!"{last}<{String.intercalate ", " targs}>" :: prev)
    | none => none
  | fuel' + 1, cs, acc =>
    match parseLenName cs with
    | some (seg, rest) => parseNestedName fuel' rest (seg :: acc)
    | none => none

private def demangleItaniumBody (body : List Char) (fuel : Nat) : Option String :=
  match body with
  | 'Z' :: rest =>
    match parseNestedName fuel rest [] with
    | some (fnParts, afterE) =>
      some (String.intercalate "::" (match parseLenName afterE with
        | some (localName, _) => fnParts ++ [localName]
        | none => fnParts))
    | none =>
      match parseLenName rest with
      | some (fnName, afterFn) =>
        match afterFn.dropWhile (· != 'E') with
        | 'E' :: afterE => some (match parseLenName afterE with
            | some (localName, _) => s!"{fnName}::{localName}" | none => fnName)
        | _ => some fnName
      | none => none
  | 'N' :: rest => (parseNestedName fuel rest []).map fun (parts, _) => String.intercalate "::" parts
  | _ =>
    let cs := match body with | 'L' :: rest => rest | _ => body
    match parseLenName cs with
    | some (nm, 'I' :: afterI) =>
      some (match parseTemplateArgs fuel afterI [] with
        | some (targs, _) => s!"{nm}<{String.intercalate ", " targs}>" | none => nm)
    | some (nm, _) => some nm
    | none => none

/-- Pure-Lean C++/Metal Itanium `_Z...` symbol demangler. -/
def demangle (sym : String) : String :=
  let drop? := if sym.startsWith "_Z" then some 2 else if sym.startsWith "@_Z" then some 3 else none
  match drop? with
  | some k => let body := (sym.drop k).toString.toList; (demangleItaniumBody body (body.length + 1)).getD sym
  | none => sym

private def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def isIdentStr (s : String) : Bool :=
  match s.toList with | [] => false | c :: rest => (c.isAlpha || c == '_') && rest.all isIdentChar

def demangleLocalStaticToken (tok : String) : String :=
  let rec tryAfterE : List Char → Option String
    | [] => none
    | 'E' :: rest =>
      match parseNatPrefix rest 0 false with
      | some (n, tail) =>
        let name := String.ofList tail
        if tail.length == n && isIdentStr name then some s!"'{name}'" else tryAfterE rest
      | none => tryAfterE rest
    | _ :: rest => tryAfterE rest
  if tok.startsWith "_ZZ" || tok.startsWith "@_ZZ" then (tryAfterE tok.toList).getD tok else tok

def demangleText (text : String) : String :=
  let rec go : List Char → List Char → List Char → String
    | [], cur, acc =>
      let tail := if cur.isEmpty then [] else (demangleLocalStaticToken (String.ofList cur.reverse)).toList
      String.ofList (acc.reverse ++ tail)
    | c :: rest, cur, acc =>
      if isIdentChar c || (cur.isEmpty && c == '@') then go rest (c :: cur) acc
      else if cur.isEmpty then go rest [] (c :: acc)
      else go rest [] (c :: ((demangleLocalStaticToken (String.ofList cur.reverse)).toList.reverse ++ acc))
  go text.toList [] []

/-! ## Human Summary & `findings-v1` Document Assembly -/

def summaryLine (fullLaunches totalLaunches suspectCount suspectGroups : Nat)
    (suspectShown : Bool := false) : String :=
  if suspectCount > 0 then
    let groups := if suspectGroups > 0 && suspectGroups < suspectCount then s!" in {suspectGroups} groups" else ""
    let hint := if suspectShown then "" else ", shown with --all"
    s!"no CONFIRMED/DEFINITE findings in {fullLaunches} of {totalLaunches} launches ({suspectCount} SUSPECT{groups}{hint})"
  else s!"no findings in {fullLaunches} of {totalLaunches} launches"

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

def buildFindingsV1 (env : FindingsV1Envelope) : Json :=
  Json.mkObj <|
    [("schema", .str "airlean-findings"), ("schema_version", .num 1), ("airlean_version", .str env.airleanVersion)] ++
    jOptField "command" .str env.command ++ jOptField "repo" .str env.repo ++
    [("kernels", .arr env.kernels.toArray), ("skipped", .arr env.skipped.toArray),
     ("environment", env.environment), ("cwd", .str env.cwd), ("exit_code", .num env.exitCode),
     ("docs", .str env.docs), ("notes", jStrArr env.notes), ("stats", env.stats), ("coverage", env.coverage),
     ("findings", .arr env.findings.toArray), ("not_analysed", .arr env.notAnalysed.toArray)]

/-! ## Headline Theorems -/

private theorem hexChar_safe (n : Nat) :
    hexChar n ≠ '\x1b' ∧ hexChar n ≠ '\n' ∧ hexChar n ≠ '\r' := by
  have h : ∀ d : Fin 16, hexChar d.1 ≠ '\x1b' ∧ hexChar d.1 ≠ '\n' ∧ hexChar d.1 ≠ '\r' := by decide
  simpa [hexChar, Nat.mod_mod] using h ⟨n % 16, Nat.mod_lt n (by decide)⟩

private theorem hexChars_safe (k n : Nat) :
    ∀ ch ∈ hexChars k n, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  induction k generalizing n with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro ch h; simp only [hexChars, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih (n / 16) ch h
    · exact hexChar_safe n

private theorem sanitizeCharList_safe (c : Char) :
    ∀ ch ∈ sanitizeCharList c, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch; unfold sanitizeCharList at hch; dsimp only at hch
  repeat' split at hch
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  · rcases hch with rfl | rfl <;> decide
  · rcases hch with rfl | rfl <;> decide
  · rcases hch with rfl | rfl <;> decide
  · rcases hch with rfl | rfl | h <;> first | decide | exact hexChars_safe _ _ ch h
  · rcases hch with rfl | rfl | h <;> first | decide | exact hexChars_safe _ _ ch h
  · rcases hch with rfl | rfl | h <;> first | decide | exact hexChars_safe _ _ ch h
  · rcases hch with rfl | rfl | h <;> first | decide | exact hexChars_safe _ _ ch h
  · rename_i hlt _ _; subst hch; refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> exact hlt (by decide)

theorem sanitizeInline_no_esc_or_newline (s : String) :
    ∀ ch ∈ (sanitizeInline s).toList, ch ≠ '\x1b' ∧ ch ≠ '\n' ∧ ch ≠ '\r' := by
  intro ch hch; unfold sanitizeInline at hch
  rw [String.toList_ofList, List.mem_flatMap] at hch
  rcases hch with ⟨c, _, hc⟩; exact sanitizeCharList_safe c ch hc

private theorem append_ne_empty_of_right {a b : String} (hb : b.length > 0) : a ++ b ≠ "" := by
  intro h; have hlen : (a ++ b).length = 0 := by rw [h]; rfl
  rw [String.length_append] at hlen; omega

theorem sizeText_nonempty (n : Nat) : sizeText n ≠ "" := by
  unfold sizeText formatScaled1
  repeat (first | exact append_ne_empty_of_right (by decide) | split)

theorem demangle_plain_id (s : String) (h1 : s.startsWith "_Z" = false) (h2 : s.startsWith "@_Z" = false) :
    demangle s = s := by
  simp [demangle, h1, h2]

end AIRLean.Engine.CliFormat
