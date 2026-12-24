import Lean.Data.Json

/-!
# Pure Lean 4 `.airlean.toml` Subset Parser, Validator & Precedence Merger (`AIRLean.Engine.ConfigParse`)

Total fuel-bounded TOML subset parser, schema validator, and deterministic 3-tier
configuration merger (`CLI > file > defaults`) mirroring `airlean/engine/config.py`:
- Sections `[analyze]`, `[record]`, `[suppress]`, `[[suppress]]`, `[check]`, `[kernel]`,
  `[stream]`, `[tool.airlean]`, plus top-level keys.
- Values: basic/literal strings, signed integers, decimal floats, booleans, arrays, comments.
- Schema validation rejecting unknown sections, unknown keys, and per-run-only keys
  (`NOT_SET_HERE`).
- Deterministic precedence merge (`CLI > file > defaults`).

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.ConfigParse

open Lean

/-! ## TOML value AST and document representation -/

/-- Exact TOML value subset (floats stored as exact `mantissa * 10^(-exponent)` for decidable equality). -/
inductive TomlVal where
  | str (s : String)
  | int (n : Int)
  | float (mantissa : Int) (exponent : Nat)
  | bool (b : Bool)
  | arr (xs : List TomlVal)
  deriving Repr, Inhabited

/-- Structural decidable equality for nested `TomlVal` (total). -/
def TomlVal.decEq : (a b : TomlVal) → Decidable (a = b)
  | .str s1, .str s2 =>
    if h : s1 = s2 then isTrue (by rw [h]) else isFalse (by intro heq; injection heq; exact h ‹_›)
  | .int n1, .int n2 =>
    if h : n1 = n2 then isTrue (by rw [h]) else isFalse (by intro heq; injection heq; exact h ‹_›)
  | .float m1 e1, .float m2 e2 =>
    if hm : m1 = m2 then
      if he : e1 = e2 then isTrue (by rw [hm, he])
      else isFalse (by intro heq; injection heq; exact he ‹_›)
    else isFalse (by intro heq; injection heq; exact hm ‹_›)
  | .bool b1, .bool b2 =>
    if h : b1 = b2 then isTrue (by rw [h]) else isFalse (by intro heq; injection heq; exact h ‹_›)
  | .arr xs, .arr ys =>
    match decEqList xs ys with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; injection heq; exact h ‹_›)
  | .str _, .int _ | .str _, .float _ _ | .str _, .bool _ | .str _, .arr _
  | .int _, .str _ | .int _, .float _ _ | .int _, .bool _ | .int _, .arr _
  | .float _ _, .str _ | .float _ _, .int _ | .float _ _, .bool _ | .float _ _, .arr _
  | .bool _, .str _ | .bool _, .int _ | .bool _, .float _ _ | .bool _, .arr _
  | .arr _, .str _ | .arr _, .int _ | .arr _, .float _ _ | .arr _, .bool _ =>
    isFalse (by intro h; cases h)
where
  decEqList : (xs ys : List TomlVal) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match TomlVal.decEq x y with
      | isFalse hx => isFalse (by intro h; injection h; exact hx ‹_›)
      | isTrue hx =>
        match decEqList xs ys with
        | isFalse hxs => isFalse (by intro h; injection h; exact hxs ‹_›)
        | isTrue hxs => isTrue (by rw [hx, hxs])

instance : DecidableEq TomlVal := TomlVal.decEq

/-- One key-value binding in a TOML document. -/
structure TomlEntry where
  sec : String
  key : String
  value : TomlVal
  isArrayTable : Bool := false
  tableIdx : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A parsed TOML document with declared section headers and ordered entries. -/
structure TomlDoc where
  sections : List String := []
  entries : List TomlEntry := []
  deriving DecidableEq, Repr, Inhabited

/-- Convert a `TomlVal` to `Lean.Json` (total, structural). -/
def TomlVal.toJson : TomlVal → Json
  | .str s => .str s
  | .int n => .num ⟨n, 0⟩
  | .float m e => .num ⟨m, e⟩
  | .bool b => .bool b
  | .arr xs => .arr (xs.map TomlVal.toJson).toArray

/-- Parse a `Lean.Json` value into a `TomlVal`. -/
def TomlVal.fromJson : Json → Except String TomlVal
  | .str s => .ok (.str s)
  | .bool b => .ok (.bool b)
  | .num ⟨m, 0⟩ => .ok (.int m)
  | .num ⟨m, e⟩ => .ok (.float m e)
  | .arr a =>
    let rec go : List Json → Except String (List TomlVal)
      | [] => .ok []
      | x :: xs => do
        let v ← TomlVal.fromJson x
        let rest ← go xs
        pure (v :: rest)
    go a.toList |>.map TomlVal.arr
  | other => .error s!"unsupported config value: {other.compress}"

/-! ## Total fuel-bounded TOML subset parser -/

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r'

private def isKeyChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.'

private def isDigit (c : Char) : Bool :=
  c >= '0' && c <= '9'

/-- Strip a `# ...` comment outside single/double quotes (total over `List Char`). -/
private def stripCommentChars (inDbl inSgl esc : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if inDbl then
      if esc then c :: stripCommentChars true false false cs
      else if c == '\\' then c :: stripCommentChars true false true cs
      else if c == '"' then c :: stripCommentChars false false false cs
      else c :: stripCommentChars true false false cs
    else if inSgl then
      if c == '\'' then c :: stripCommentChars false false false cs
      else c :: stripCommentChars false true false cs
    else if c == '#' then []
    else if c == '"' then c :: stripCommentChars true false false cs
    else if c == '\'' then c :: stripCommentChars false true false cs
    else c :: stripCommentChars false false false cs

private def trimChars (cs : List Char) : List Char :=
  (cs.dropWhile isSpace).reverse.dropWhile isSpace |>.reverse

private def parseBasicStringAux : Bool → List Char → List Char → Except String (String × List Char)
  | _, _, [] => .error "unterminated double-quoted string"
  | true, acc, c :: cs =>
    let ch := match c with
      | 'n' => '\n'
      | 't' => '\t'
      | 'r' => '\r'
      | '"' => '"'
      | '\\' => '\\'
      | other => other
    parseBasicStringAux false (ch :: acc) cs
  | false, acc, c :: cs =>
    if c == '\\' then parseBasicStringAux true acc cs
    else if c == '"' then .ok (String.ofList acc.reverse, cs)
    else parseBasicStringAux false (c :: acc) cs

private def parseLiteralStringAux : List Char → List Char → Except String (String × List Char)
  | _, [] => .error "unterminated single-quoted string"
  | acc, c :: cs =>
    if c == '\'' then .ok (String.ofList acc.reverse, cs)
    else parseLiteralStringAux (c :: acc) cs

private def digitsToNatAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    if isDigit c then digitsToNatAux (acc * 10 + (c.toNat - '0'.toNat)) cs
    else none

/-- Parse a TOML integer or decimal float token (supporting optional leading `+` or `-` and `_` separators). -/
private def parseNumberVal (raw : String) : Except String TomlVal :=
  let cs := raw.toList.filter (· != '_')
  match cs with
  | [] => .error "empty number"
  | c :: rest =>
    let (neg, body) :=
      if c == '-' then (true, rest)
      else if c == '+' then (false, rest)
      else (false, c :: rest)
    if body.isEmpty then .error s!"invalid number '{raw}'"
    else
      let parts := (String.ofList body).splitOn "."
      match parts with
      | [intStr] =>
        match digitsToNatAux 0 intStr.toList with
        | some n =>
          let i : Int := if neg then -(n : Int) else (n : Int)
          .ok (.int i)
        | none => .error s!"invalid integer '{raw}'"
      | [intStr, fracStr] =>
        if intStr.isEmpty || fracStr.isEmpty then
          .error s!"invalid float '{raw}'"
        else
          match digitsToNatAux 0 (intStr.toList ++ fracStr.toList) with
          | some n =>
            let i : Int := if neg then -(n : Int) else (n : Int)
            .ok (.float i fracStr.length)
          | none => .error s!"invalid float '{raw}'"
      | _ => .error s!"invalid number '{raw}'"

/-- Split top-level comma-separated elements of an array body (respecting quotes and nested `[...]`). -/
private def splitArrayItemsAux (depth : Nat) (inDbl inSgl esc : Bool)
    (cur : List Char) : List Char → Except String (List (List Char))
  | [] =>
    if inDbl || inSgl then .error "unterminated string inside array"
    else if depth != 0 then .error "unbalanced '[' inside array"
    else
      let item := trimChars cur.reverse
      if item.isEmpty then .ok [] else .ok [item]
  | c :: cs =>
    if inDbl then
      if esc then splitArrayItemsAux depth true false false (c :: cur) cs
      else if c == '\\' then splitArrayItemsAux depth true false true (c :: cur) cs
      else if c == '"' then splitArrayItemsAux depth false false false (c :: cur) cs
      else splitArrayItemsAux depth true false false (c :: cur) cs
    else if inSgl then
      if c == '\'' then splitArrayItemsAux depth false false false (c :: cur) cs
      else splitArrayItemsAux depth false true false (c :: cur) cs
    else if c == '"' then
      splitArrayItemsAux depth true false false (c :: cur) cs
    else if c == '\'' then
      splitArrayItemsAux depth false true false (c :: cur) cs
    else if c == '[' then
      splitArrayItemsAux (depth + 1) false false false (c :: cur) cs
    else if c == ']' then
      if depth == 0 then .error "unexpected ']' inside array"
      else splitArrayItemsAux (depth - 1) false false false (c :: cur) cs
    else if c == ',' && depth == 0 then
      let item := trimChars cur.reverse
      if item.isEmpty then .error "empty array element before ','"
      else do
        let rest ← splitArrayItemsAux 0 false false false [] cs
        pure (item :: rest)
    else
      splitArrayItemsAux depth false false false (c :: cur) cs

/-- Parse a TOML value with explicit structural fuel `fuel`. -/
private def parseValFuel : Nat → List Char → Except String TomlVal
  | 0, _ => .error "TOML value nesting/fuel limit exceeded"
  | fuel + 1, cs =>
    let trimmed := trimChars cs
    match trimmed with
    | [] => .error "missing value"
    | '"' :: rest => do
      let (s, rem) ← parseBasicStringAux false [] rest
      if (trimChars rem).isEmpty then pure (.str s)
      else .error s!"unexpected trailing characters after string: '{String.ofList rem}'"
    | '\'' :: rest => do
      let (s, rem) ← parseLiteralStringAux [] rest
      if (trimChars rem).isEmpty then pure (.str s)
      else .error s!"unexpected trailing characters after literal string: '{String.ofList rem}'"
    | '[' :: rest =>
      match rest.reverse with
      | ']' :: innerRev => do
        let inner := trimChars innerRev.reverse
        if inner.isEmpty then pure (.arr [])
        else
          let items ← splitArrayItemsAux 0 false false false [] inner
          let rec parseItems : List (List Char) → Except String (List TomlVal)
            | [] => .ok []
            | it :: its => do
              let v ← parseValFuel fuel it
              let vs ← parseItems its
              pure (v :: vs)
          let vals ← parseItems items
          pure (.arr vals)
      | _ => .error "unterminated array '['"
    | _ =>
      let raw := String.ofList trimmed
      if raw == "true" then .ok (.bool true)
      else if raw == "false" then .ok (.bool false)
      else parseNumberVal raw

/-- Split a `key = value` line at the first `=` outside quotes. -/
private def splitKeyValue (cs : List Char) : Option (List Char × List Char) :=
  let rec go (acc : List Char) : List Char → Option (List Char × List Char)
    | [] => none
    | '=' :: rest => some (trimChars acc.reverse, trimChars rest)
    | c :: rest => go (c :: acc) rest
  go [] cs

/-- Count how many times an array-table header `[[sec]]` has appeared so far. -/
private def countArrayTable (sec : String) (entries : List TomlEntry) : Nat :=
  let idxs := (entries.filter (fun e => e.isArrayTable && e.sec == sec)).map (·.tableIdx)
  match idxs.mergeSort (· ≥ ·) with
  | [] => 0
  | m :: _ => m + 1

/-- Parse a single trimmed, comment-stripped non-empty TOML line. -/
private def parseLine (fuel : Nat) (curSec : String) (isArrTbl : Bool) (tblIdx : Nat)
    (doc : TomlDoc) (lineCs : List Char) :
    Except String (String × Bool × Nat × TomlDoc) :=
  match lineCs with
  | '[' :: '[' :: rest =>
    match rest.reverse with
    | ']' :: ']' :: innerRev =>
      let sec := String.ofList (trimChars innerRev.reverse)
      if sec.isEmpty || !sec.toList.all isKeyChar then
        .error s!"invalid array-table header '[[{sec}]]'"
      else
        let nextIdx :=
          if isArrTbl && curSec == sec then tblIdx + 1
          else countArrayTable sec doc.entries
        let secs := if doc.sections.contains sec then doc.sections else doc.sections ++ [sec]
        .ok (sec, true, nextIdx, { doc with sections := secs })
    | _ => .error "unterminated array-table header '[['"
  | '[' :: rest =>
    match rest.reverse with
    | ']' :: innerRev =>
      let sec := String.ofList (trimChars innerRev.reverse)
      if sec.isEmpty || !sec.toList.all isKeyChar then
        .error s!"invalid section header '[{sec}]'"
      else
        let secs := if doc.sections.contains sec then doc.sections else doc.sections ++ [sec]
        .ok (sec, false, 0, { doc with sections := secs })
    | _ => .error "unterminated section header '['"
  | _ =>
    match splitKeyValue lineCs with
    | none => .error s!"expected 'key = value', got '{String.ofList lineCs}'"
    | some (kCs, vCs) =>
      let key := String.ofList kCs
      if key.isEmpty || !kCs.all isKeyChar then
        .error s!"invalid key '{key}'"
      else do
        let val ← parseValFuel fuel vCs
        let entry : TomlEntry := {
          sec := curSec
          key := key
          value := val
          isArrayTable := isArrTbl
          tableIdx := tblIdx
        }
        .ok (curSec, isArrTbl, tblIdx, { doc with entries := doc.entries ++ [entry] })

/-- Step through parsed lines with explicit fuel. Each step consumes 1 line and 1 unit of fuel. -/
private def parseLinesFuel (valFuel : Nat) :
    Nat → String → Bool → Nat → TomlDoc → List String → Except String TomlDoc
  | _, _, _, _, doc, [] => .ok doc
  | 0, _, _, _, _, _ :: _ => .error "TOML line fuel exhausted"
  | fuel + 1, curSec, isArrTbl, tblIdx, doc, line :: rest =>
    let cleaned := trimChars (stripCommentChars false false false line.toList)
    if cleaned.isEmpty then
      parseLinesFuel valFuel fuel curSec isArrTbl tblIdx doc rest
    else do
      let (sec', arr', idx', doc') ← parseLine valFuel curSec isArrTbl tblIdx doc cleaned
      parseLinesFuel valFuel fuel sec' arr' idx' doc' rest

/-- Parse a `.airlean.toml` document with explicit line fuel (deterministic for all sufficient fuel). -/
def parseTomlWithFuel (lineFuel : Nat) (input : String) : Except String TomlDoc :=
  let lines := input.splitOn "\n"
  parseLinesFuel (input.length + 1) lineFuel "" false 0 {} lines

/-- Parse a `.airlean.toml` subset document (total, fuel-bounded by line count + 1). -/
def parseToml (input : String) : Except String TomlDoc :=
  let lines := input.splitOn "\n"
  parseTomlWithFuel (lines.length + 1) input

private theorem parseLinesFuel_eq_of_ge (valFuel : Nat)
    (curSec : String) (isArrTbl : Bool) (tblIdx : Nat) (doc : TomlDoc) (lines : List String)
    {f₁ f₂ : Nat} (h₁ : lines.length ≤ f₁) (h₂ : lines.length ≤ f₂) :
    parseLinesFuel valFuel f₁ curSec isArrTbl tblIdx doc lines =
    parseLinesFuel valFuel f₂ curSec isArrTbl tblIdx doc lines := by
  induction lines generalizing curSec isArrTbl tblIdx doc f₁ f₂ with
  | nil =>
    simp [parseLinesFuel]
  | cons line rest ih =>
    cases f₁ with
    | zero => simp at h₁
    | succ f₁' =>
      cases f₂ with
      | zero => simp at h₂
      | succ f₂' =>
        simp only [List.length_cons] at h₁ h₂
        have hf₁ : rest.length ≤ f₁' := by omega
        have hf₂ : rest.length ≤ f₂' := by omega
        simp only [parseLinesFuel]
        split
        · exact ih curSec isArrTbl tblIdx doc hf₁ hf₂
        · cases hline : parseLine valFuel curSec isArrTbl tblIdx doc
            (trimChars (stripCommentChars false false false line.toList)) with
          | error e => rfl
          | ok st =>
            rcases st with ⟨sec', arr', idx', doc'⟩
            exact ih sec' arr' idx' doc' hf₁ hf₂

/-- **Headline Theorem 1**: `parseToml` is strictly deterministic — any two fuel budgets at least
    as large as the line count produce the exact same parse result (and identical inputs always
    yield identical ASTs). -/
theorem parseToml_deterministic (input : String) {f₁ f₂ : Nat}
    (h₁ : (input.splitOn "\n").length ≤ f₁)
    (h₂ : (input.splitOn "\n").length ≤ f₂) :
    parseTomlWithFuel f₁ input = parseTomlWithFuel f₂ input := by
  unfold parseTomlWithFuel
  exact parseLinesFuel_eq_of_ge (input.length + 1) "" false 0 {} (input.splitOn "\n") h₁ h₂

/-! ## Schema validator (`configValidate`) -/

/-- Allowed section names in `.airlean.toml` and `.airlean-suppress.toml`. -/
def allowedSections : List String :=
  ["", "analyze", "record", "suppress", "check", "kernel", "stream", "tool.airlean"]

/-- Per-run keys explicitly forbidden in config files (`airlean.engine.config.NOT_SET_HERE`). -/
def forbiddenConfigKeys : List String :=
  ["code", "out", "json", "report", "help", "debug", "config", "no-config"]

/-- Allowed keys for `[analyze]`, `[check]`, `[tool.airlean]`, and top-level defaults. -/
def analyzeAllowedKeys : List String :=
  [ "fail-on", "tier", "preview", "kernel", "exclude-kernel"
  , "max-steps", "max-moves", "max-auto-threadgroups", "max-shape-threadgroups"
  , "random-threadgroups", "time-limit", "timeout", "budget"
  , "stage-a", "stage-b", "stage-c", "stage-d", "hazard", "triage"
  , "seed", "shard", "workers", "cache", "no-cache", "resume"
  , "suppress", "format", "strict", "profile", "gpu-validation", "diffexec" ]

/-- Allowed keys for `[record]`. -/
def recordAllowedKeys : List String :=
  [ "max-bytes", "max-dispatches", "snapshot-bytes"
  , "include-kernel", "exclude-kernel", "capture-after"
  , "compress", "stream", "timeout", "env" ]

/-- Allowed keys for `[suppress]` / `[[suppress]]` (`airlean.engine.config.RULE_KEYS`). -/
def suppressAllowedKeys : List String :=
  ["reason", "fingerprint", "kind", "kernel", "library", "versions", "expires"]

/-- Allowed keys for `[kernel]` and `[stream]`. -/
def kernelStreamAllowedKeys : List String :=
  ["fail-on", "tier", "preview", "max-steps", "max-moves", "time-limit", "timeout", "budget",
   "seed", "format", "strict"]

/-- True iff `(sec, key)` is permitted by the `.airlean.toml` schema. -/
def isAllowedKey (sec key : String) : Bool :=
  if sec == "suppress" then
    suppressAllowedKeys.contains key
  else if forbiddenConfigKeys.contains key then
    false
  else
    match sec with
    | "" | "analyze" | "check" | "tool.airlean" => analyzeAllowedKeys.contains key
    | "record" => recordAllowedKeys.contains key
    | "kernel" | "stream" => kernelStreamAllowedKeys.contains key
    | _ => false

/-- Collect all schema validation errors for a parsed `TomlDoc`. -/
def validateErrors (doc : TomlDoc) : List String :=
  let secErrs := doc.sections.filterMap fun s =>
    if allowedSections.contains s then none
    else some s!"unknown section [{s}]"
  let keyErrs := doc.entries.filterMap fun e =>
    if isAllowedKey e.sec e.key then none
    else
      let pfx := if e.sec.isEmpty then "" else s!"[{e.sec}] "
      some s!"{pfx}unknown or disallowed key '{e.key}'"
  secErrs ++ keyErrs

/-- Validate a `TomlDoc`, rejecting any unknown section or unknown/disallowed key. -/
def configValidate (doc : TomlDoc) : Except (List String) TomlDoc :=
  let errs := validateErrors doc
  if errs.isEmpty then .ok doc else .error errs

/-- **Headline Theorem 2**: Schema validation strictly rejects any document containing an
    unknown or disallowed `(sec, key)` entry. -/
theorem configValidate_rejects_unknown_key (doc : TomlDoc) (e : TomlEntry)
    (hmem : e ∈ doc.entries) (hunk : isAllowedKey e.sec e.key = false) :
    (configValidate doc).isOk = false ∧ ∃ errs, configValidate doc = .error errs ∧ errs ≠ [] := by
  have hne : (validateErrors doc).isEmpty = false := by
    unfold validateErrors
    have hmemKey :
        (let pfx := if e.sec.isEmpty then "" else s!"[{e.sec}] "
         s!"{pfx}unknown or disallowed key '{e.key}'") ∈
        doc.entries.filterMap (fun x =>
          if isAllowedKey x.sec x.key then none
          else
            let pfx := if x.sec.isEmpty then "" else s!"[{x.sec}] "
            some s!"{pfx}unknown or disallowed key '{x.key}'") := by
      refine List.mem_filterMap.mpr ⟨e, hmem, ?_⟩
      simp [hunk]
    have hmemApp :
        (let pfx := if e.sec.isEmpty then "" else s!"[{e.sec}] "
         s!"{pfx}unknown or disallowed key '{e.key}'") ∈
        (doc.sections.filterMap (fun s =>
          if allowedSections.contains s then none else some s!"unknown section [{s}]") ++
         doc.entries.filterMap (fun x =>
          if isAllowedKey x.sec x.key then none
          else
            let pfx := if x.sec.isEmpty then "" else s!"[{x.sec}] "
            some s!"{pfx}unknown or disallowed key '{x.key}'")) :=
      List.mem_append_right _ hmemKey
    cases hlist : (doc.sections.filterMap (fun s =>
          if allowedSections.contains s then none else some s!"unknown section [{s}]") ++
         doc.entries.filterMap (fun x =>
          if isAllowedKey x.sec x.key then none
          else
            let pfx := if x.sec.isEmpty then "" else s!"[{x.sec}] "
            some s!"{pfx}unknown or disallowed key '{x.key}'")) with
    | nil =>
      rw [hlist] at hmemApp
      cases hmemApp
    | cons _ _ => rfl
  unfold configValidate
  have hnotEmpty : ¬((validateErrors doc).isEmpty = true) := by simp [hne]
  simp only [hnotEmpty]
  refine ⟨rfl, validateErrors doc, rfl, ?_⟩
  intro hnil
  rw [hnil] at hne
  simp at hne

/-! ## Deterministic precedence merger (`CLI > file > defaults`) -/

/-- Flat configuration map keyed by canonical key name (e.g. `"max-steps"` or `"analyze.max-steps"`). -/
abbrev ConfigMap := List (String × TomlVal)

/-- Lookup the effective value of key `k` in a `ConfigMap` (first matching entry wins). -/
def configLookup (m : ConfigMap) (k : String) : Option TomlVal :=
  match m with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else configLookup rest k

/-- Overlay `high` over `low`: every key in `high` overrides `low`. -/
def overlayConfig (high low : ConfigMap) : ConfigMap :=
  high ++ low.filter (fun (k, _) => (configLookup high k).isNone)

/-- Deterministic 3-layer merge with strict precedence `CLI > file > defaults`. -/
def configMerge (defaults file cli : ConfigMap) : ConfigMap :=
  overlayConfig cli (overlayConfig file defaults)

/-- Convert a `TomlDoc` into a flat `ConfigMap` (qualified as `section.key` for non-empty sections,
    or bare `key` for top-level entries; later duplicate entries override earlier ones). -/
def docToConfigMap (doc : TomlDoc) : ConfigMap :=
  doc.entries.reverse.map fun e =>
    let k := if e.sec.isEmpty then e.key else s!"{e.sec}.{e.key}"
    (k, e.value)

private theorem configLookup_append_some {a b : ConfigMap} {k : String} {v : TomlVal}
    (ha : configLookup a k = some v) :
    configLookup (a ++ b) k = some v := by
  induction a with
  | nil => simp [configLookup] at ha
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.cons_append, configLookup] at ha ⊢
    split at ha
    · rename_i h
      simp only [h, ↓reduceIte]
      exact ha
    · rename_i h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih ha

private theorem configLookup_append_none {a b : ConfigMap} {k : String}
    (ha : configLookup a k = none) :
    configLookup (a ++ b) k = configLookup b k := by
  induction a with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.cons_append, configLookup] at ha ⊢
    split at ha
    · cases ha
    · rename_i h
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih ha

private theorem configLookup_filter_of_pred {m : ConfigMap} {p : String × TomlVal → Bool}
    {k : String} (hp : ∀ v, p (k, v) = true) :
    configLookup (m.filter p) k = configLookup m k := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    obtain ⟨k', v'⟩ := kv
    simp only [List.filter_cons]
    by_cases hk : (k' == k) = true
    · have hkeq : k' = k := eq_of_beq hk
      subst hkeq
      rw [hp v']
      simp [configLookup]
    · cases hpk : p (k', v')
      · simp [configLookup, hk, ih]
      · simp [configLookup, hk, ih]

theorem overlayConfig_high {high low : ConfigMap} {k : String} {v : TomlVal}
    (h : configLookup high k = some v) :
    configLookup (overlayConfig high low) k = some v := by
  unfold overlayConfig
  exact configLookup_append_some h

theorem overlayConfig_low {high low : ConfigMap} {k : String}
    (h : configLookup high k = none) :
    configLookup (overlayConfig high low) k = configLookup low k := by
  unfold overlayConfig
  rw [configLookup_append_none h]
  exact configLookup_filter_of_pred (fun _ => by simp [h])

/-- **Headline Theorem 3**: CLI arguments always override both config file values and defaults
    under `configMerge`. -/
theorem configMerge_cli_overrides_file (defaults file cli : ConfigMap) (k : String) (v : TomlVal)
    (hcli : configLookup cli k = some v) :
    configLookup (configMerge defaults file cli) k = some v := by
  unfold configMerge
  exact overlayConfig_high hcli

/-- File values override defaults whenever CLI does not specify the key. -/
theorem configMerge_file_overrides_default (defaults file cli : ConfigMap) (k : String) (v : TomlVal)
    (hcli : configLookup cli k = none) (hfile : configLookup file k = some v) :
    configLookup (configMerge defaults file cli) k = some v := by
  unfold configMerge
  rw [overlayConfig_low hcli]
  exact overlayConfig_high hfile

/-- Defaults apply when neither CLI nor file specifies the key. -/
theorem configMerge_falls_back_to_default (defaults file cli : ConfigMap) (k : String)
    (hcli : configLookup cli k = none) (hfile : configLookup file k = none) :
    configLookup (configMerge defaults file cli) k = configLookup defaults k := by
  unfold configMerge
  rw [overlayConfig_low hcli, overlayConfig_low hfile]

/-! ## JSON codecs for `EngineCmd` -/

def TomlEntry.toJson (e : TomlEntry) : Json :=
  Json.mkObj [
    ("section", .str e.sec),
    ("key", .str e.key),
    ("value", e.value.toJson),
    ("is_array_table", .bool e.isArrayTable),
    ("table_idx", .num e.tableIdx)
  ]

def TomlDoc.toJson (d : TomlDoc) : Json :=
  Json.mkObj [
    ("sections", .arr (d.sections.map Json.str).toArray),
    ("entries", .arr (d.entries.map TomlEntry.toJson).toArray)
  ]

def configMapToJson (m : ConfigMap) : Json :=
  Json.mkObj (m.map fun (k, v) => (k, v.toJson))

def configMapFromJson (j : Json) : Except String ConfigMap :=
  match j with
  | .null => .ok []
  | .obj m =>
    let rec go : List (String × Json) → Except String ConfigMap
      | [] => .ok []
      | (k, v) :: rest => do
        let tv ← TomlVal.fromJson v
        let rs ← go rest
        pure ((k, tv) :: rs)
    go m.toList
  | other => .error s!"expected JSON object for config map, got {other.compress}"

end AIRLean.Engine.ConfigParse
