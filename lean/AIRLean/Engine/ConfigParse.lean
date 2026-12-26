import AIRLean.JsonUtil

/-!
# Pure Lean 4 `.airlean.toml` Subset Parser, Validator & Precedence Merger (`AIRLean.Engine.ConfigParse`)
-/

namespace AIRLean.Engine.ConfigParse

open Lean AIRLean.JsonUtil

/-! ## TOML value AST and document representation -/

inductive TomlVal where
  | str (s : String) | int (n : Int) | float (mantissa : Int) (exponent : Nat)
  | bool (b : Bool) | arr (xs : List TomlVal)
  deriving Repr, Inhabited

def TomlVal.decEq : (a b : TomlVal) → Decidable (a = b)
  | .str s1, .str s2 => decidable_of_iff (s1 = s2) (by simp)
  | .int n1, .int n2 => decidable_of_iff (n1 = n2) (by simp)
  | .float m1 e1, .float m2 e2 => decidable_of_iff (m1 = m2 ∧ e1 = e2) (by simp)
  | .bool b1, .bool b2 => decidable_of_iff (b1 = b2) (by simp)
  | .arr xs, .arr ys => haveI : Decidable (xs = ys) := decEqList xs ys; decidable_of_iff (xs = ys) (by simp)
  | .str _, .int _ | .str _, .float _ _ | .str _, .bool _ | .str _, .arr _
  | .int _, .str _ | .int _, .float _ _ | .int _, .bool _ | .int _, .arr _
  | .float _ _, .str _ | .float _ _, .int _ | .float _ _, .bool _ | .float _ _, .arr _
  | .bool _, .str _ | .bool _, .int _ | .bool _, .float _ _ | .bool _, .arr _
  | .arr _, .str _ | .arr _, .int _ | .arr _, .float _ _ | .arr _, .bool _ => isFalse (by intro h; cases h)
where
  decEqList : (xs ys : List TomlVal) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      haveI := TomlVal.decEq x y; haveI := decEqList xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

instance : DecidableEq TomlVal := TomlVal.decEq

structure TomlEntry where
  sec : String
  key : String
  value : TomlVal
  isArrayTable : Bool := false
  tableIdx : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure TomlDoc where
  sections : List String := []
  entries : List TomlEntry := []
  deriving DecidableEq, Repr, Inhabited

def TomlVal.toJson : TomlVal → Json
  | .str s => .str s
  | .int n => .num ⟨n, 0⟩
  | .float m e => .num ⟨m, e⟩
  | .bool b => .bool b
  | .arr xs => .arr (xs.map TomlVal.toJson).toArray

def TomlVal.fromJson : Json → Except String TomlVal
  | .str s => .ok (.str s)
  | .bool b => .ok (.bool b)
  | .num ⟨m, 0⟩ => .ok (.int m)
  | .num ⟨m, e⟩ => .ok (.float m e)
  | .arr a =>
    let rec go : List Json → Except String (List TomlVal)
      | [] => .ok []
      | x :: xs => do pure ((← TomlVal.fromJson x) :: (← go xs))
    (go a.toList).map TomlVal.arr
  | other => .error s!"unsupported config value: {other.compress}"

/-! ## Total fuel-bounded TOML subset parser -/

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'
private def isKeyChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'

private def stepQuoteState (inDbl inSgl esc : Bool) (c : Char) : Bool × Bool × Bool :=
  if inDbl then
    if esc then (true, false, false)
    else if c == '\\' then (true, false, true)
    else if c == '"' then (false, false, false)
    else (true, false, false)
  else if inSgl then (false, c != '\'', false)
  else if c == '"' then (true, false, false)
  else if c == '\'' then (false, true, false)
  else (false, false, false)

private def stripCommentChars (inDbl inSgl esc : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if !inDbl && !inSgl && c == '#' then []
    else
      let (d, s, e) := stepQuoteState inDbl inSgl esc c
      c :: stripCommentChars d s e cs

private def trimChars (cs : List Char) : List Char :=
  (cs.dropWhile isSpace).reverse.dropWhile isSpace |>.reverse

private def parseBasicStringAux : Bool → List Char → List Char → Except String (String × List Char)
  | _, _, [] => .error "unterminated double-quoted string"
  | true, acc, c :: cs =>
    let ch := match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | '"' => '"' | '\\' => '\\' | o => o
    parseBasicStringAux false (ch :: acc) cs
  | false, acc, c :: cs =>
    if c == '\\' then parseBasicStringAux true acc cs
    else if c == '"' then .ok (String.ofList acc.reverse, cs)
    else parseBasicStringAux false (c :: acc) cs

private def parseLiteralStringAux : List Char → List Char → Except String (String × List Char)
  | _, [] => .error "unterminated single-quoted string"
  | acc, c :: cs => if c == '\'' then .ok (String.ofList acc.reverse, cs) else parseLiteralStringAux (c :: acc) cs

private def digitsToNatAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs => if c.isDigit then digitsToNatAux (acc * 10 + (c.toNat - '0'.toNat)) cs else none

private def parseNumberVal (raw : String) : Except String TomlVal :=
  match raw.toList.filter (· != '_') with
  | [] => .error "empty number"
  | c :: rest =>
    let (neg, body) := if c == '-' then (true, rest) else if c == '+' then (false, rest) else (false, c :: rest)
    let sign (n : Nat) : Int := if neg then -(n : Int) else (n : Int)
    if body.isEmpty then .error s!"invalid number '{raw}'"
    else match (String.ofList body).splitOn "." with
      | [intStr] => match digitsToNatAux 0 intStr.toList with
        | some n => .ok (.int (sign n)) | none => .error s!"invalid integer '{raw}'"
      | [intStr, fracStr] =>
        if intStr.isEmpty || fracStr.isEmpty then .error s!"invalid float '{raw}'"
        else match digitsToNatAux 0 (intStr.toList ++ fracStr.toList) with
          | some n => .ok (.float (sign n) fracStr.length) | none => .error s!"invalid float '{raw}'"
      | _ => .error s!"invalid number '{raw}'"

private def splitArrayItemsAux (depth : Nat) (inDbl inSgl esc : Bool)
    (cur : List Char) : List Char → Except String (List (List Char))
  | [] =>
    if inDbl || inSgl then .error "unterminated string inside array"
    else if depth != 0 then .error "unbalanced '[' inside array"
    else let item := trimChars cur.reverse; .ok (if item.isEmpty then [] else [item])
  | c :: cs =>
    if inDbl || inSgl || c == '"' || c == '\'' then
      let (d, s, e) := stepQuoteState inDbl inSgl esc c
      splitArrayItemsAux depth d s e (c :: cur) cs
    else if c == '[' then splitArrayItemsAux (depth + 1) false false false (c :: cur) cs
    else if c == ']' then
      if depth == 0 then .error "unexpected ']' inside array"
      else splitArrayItemsAux (depth - 1) false false false (c :: cur) cs
    else if c == ',' && depth == 0 then
      let item := trimChars cur.reverse
      if item.isEmpty then .error "empty array element before ','"
      else do pure (item :: (← splitArrayItemsAux 0 false false false [] cs))
    else splitArrayItemsAux depth false false false (c :: cur) cs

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
        else pure (.arr (← (← splitArrayItemsAux 0 false false false [] inner).mapM (parseValFuel fuel)))
      | _ => .error "unterminated array '['"
    | _ =>
      let raw := String.ofList trimmed
      if raw == "true" then .ok (.bool true)
      else if raw == "false" then .ok (.bool false)
      else parseNumberVal raw

private def splitKeyValue (cs : List Char) : Option (List Char × List Char) :=
  let rec go (acc : List Char) : List Char → Option (List Char × List Char)
    | [] => none
    | '=' :: rest => some (trimChars acc.reverse, trimChars rest)
    | c :: rest => go (c :: acc) rest
  go [] cs

private def countArrayTable (sec : String) (entries : List TomlEntry) : Nat :=
  let idxs := (entries.filter fun e => e.isArrayTable && e.sec == sec).map (·.tableIdx)
  match idxs.mergeSort (· ≥ ·) with | [] => 0 | m :: _ => m + 1

private def parseLine (fuel : Nat) (curSec : String) (isArrTbl : Bool) (tblIdx : Nat)
    (doc : TomlDoc) (lineCs : List Char) : Except String (String × Bool × Nat × TomlDoc) :=
  let parseHeader (isArr : Bool) (innerRev : List Char) : Except String (String × Bool × Nat × TomlDoc) :=
    let sec := String.ofList (trimChars innerRev.reverse)
    if sec.isEmpty || !sec.toList.all isKeyChar then
      .error (if isArr then s!"invalid array-table header '[[{sec}]]'" else s!"invalid section header '[{sec}]'")
    else
      let nextIdx := if isArr then (if isArrTbl && curSec == sec then tblIdx + 1 else countArrayTable sec doc.entries) else 0
      let secs := if doc.sections.contains sec then doc.sections else doc.sections ++ [sec]
      .ok (sec, isArr, nextIdx, { doc with sections := secs })
  match lineCs with
  | '[' :: '[' :: rest =>
    match rest.reverse with | ']' :: ']' :: innerRev => parseHeader true innerRev | _ => .error "unterminated array-table header '[['"
  | '[' :: rest =>
    match rest.reverse with | ']' :: innerRev => parseHeader false innerRev | _ => .error "unterminated section header '['"
  | _ =>
    match splitKeyValue lineCs with
    | none => .error s!"expected 'key = value', got '{String.ofList lineCs}'"
    | some (kCs, vCs) =>
      let key := String.ofList kCs
      if key.isEmpty || !kCs.all isKeyChar then .error s!"invalid key '{key}'"
      else do
        let entry : TomlEntry := { sec := curSec, key, value := ← parseValFuel fuel vCs, isArrayTable := isArrTbl, tableIdx := tblIdx }
        .ok (curSec, isArrTbl, tblIdx, { doc with entries := doc.entries ++ [entry] })

private def parseLinesFuel (valFuel : Nat) :
    Nat → String → Bool → Nat → TomlDoc → List String → Except String TomlDoc
  | _, _, _, _, doc, [] => .ok doc
  | 0, _, _, _, _, _ :: _ => .error "TOML line fuel exhausted"
  | fuel + 1, curSec, isArrTbl, tblIdx, doc, line :: rest =>
    let cleaned := trimChars (stripCommentChars false false false line.toList)
    if cleaned.isEmpty then parseLinesFuel valFuel fuel curSec isArrTbl tblIdx doc rest
    else do
      let (sec', arr', idx', doc') ← parseLine valFuel curSec isArrTbl tblIdx doc cleaned
      parseLinesFuel valFuel fuel sec' arr' idx' doc' rest

def parseTomlWithFuel (lineFuel : Nat) (input : String) : Except String TomlDoc :=
  parseLinesFuel (input.length + 1) lineFuel "" false 0 {} (input.splitOn "\n")

def parseToml (input : String) : Except String TomlDoc :=
  parseTomlWithFuel ((input.splitOn "\n").length + 1) input

private theorem parseLinesFuel_eq_of_ge (valFuel : Nat)
    (curSec : String) (isArrTbl : Bool) (tblIdx : Nat) (doc : TomlDoc) (lines : List String)
    {f₁ f₂ : Nat} (h₁ : lines.length ≤ f₁) (h₂ : lines.length ≤ f₂) :
    parseLinesFuel valFuel f₁ curSec isArrTbl tblIdx doc lines =
    parseLinesFuel valFuel f₂ curSec isArrTbl tblIdx doc lines := by
  induction lines generalizing curSec isArrTbl tblIdx doc f₁ f₂ with
  | nil => simp [parseLinesFuel]
  | cons line rest ih =>
    cases f₁ with | zero => simp at h₁ | succ f₁' =>
    cases f₂ with | zero => simp at h₂ | succ f₂' =>
    simp only [parseLinesFuel, List.length_cons] at h₁ h₂ ⊢
    split
    · exact ih curSec isArrTbl tblIdx doc (by omega) (by omega)
    · cases parseLine valFuel curSec isArrTbl tblIdx doc (trimChars (stripCommentChars false false false line.toList)) with
      | error _ => rfl
      | ok st => exact ih st.1 st.2.1 st.2.2.1 st.2.2.2 (by omega) (by omega)

theorem parseToml_deterministic (input : String) {f₁ f₂ : Nat}
    (h₁ : (input.splitOn "\n").length ≤ f₁) (h₂ : (input.splitOn "\n").length ≤ f₂) :
    parseTomlWithFuel f₁ input = parseTomlWithFuel f₂ input :=
  parseLinesFuel_eq_of_ge (input.length + 1) "" false 0 {} (input.splitOn "\n") h₁ h₂

/-! ## Schema validator (`configValidate`) -/

def allowedSections : List String :=
  ["", "analyze", "record", "suppress", "check", "kernel", "stream", "tool.airlean"]

def forbiddenConfigKeys : List String :=
  ["code", "out", "json", "report", "help", "debug", "config", "no-config"]

def analyzeAllowedKeys : List String :=
  ["fail-on", "tier", "preview", "kernel", "exclude-kernel", "max-steps", "max-moves",
   "max-auto-threadgroups", "max-shape-threadgroups", "random-threadgroups", "time-limit",
   "timeout", "budget", "stage-a", "stage-b", "stage-c", "stage-d", "hazard", "triage",
   "seed", "shard", "workers", "cache", "no-cache", "resume", "suppress", "format",
   "strict", "profile", "gpu-validation", "diffexec"]

def recordAllowedKeys : List String :=
  ["max-bytes", "max-dispatches", "snapshot-bytes", "include-kernel", "exclude-kernel",
   "capture-after", "compress", "stream", "timeout", "env"]

def suppressAllowedKeys : List String :=
  ["reason", "fingerprint", "kind", "kernel", "library", "versions", "expires"]

def kernelStreamAllowedKeys : List String :=
  ["fail-on", "tier", "preview", "max-steps", "max-moves", "time-limit", "timeout", "budget",
   "seed", "format", "strict"]

def isAllowedKey (sec key : String) : Bool :=
  if sec == "suppress" then suppressAllowedKeys.contains key
  else if forbiddenConfigKeys.contains key then false
  else match sec with
    | "" | "analyze" | "check" | "tool.airlean" => analyzeAllowedKeys.contains key
    | "record" => recordAllowedKeys.contains key
    | "kernel" | "stream" => kernelStreamAllowedKeys.contains key
    | _ => false

def validateErrors (doc : TomlDoc) : List String :=
  (doc.sections.filterMap fun s => if allowedSections.contains s then none else some s!"unknown section [{s}]") ++
  (doc.entries.filterMap fun e =>
    if isAllowedKey e.sec e.key then none
    else some s!"{if e.sec.isEmpty then "" else s!"[{e.sec}] "}unknown or disallowed key '{e.key}'")

def configValidate (doc : TomlDoc) : Except (List String) TomlDoc :=
  let errs := validateErrors doc
  if errs.isEmpty then .ok doc else .error errs

theorem configValidate_rejects_unknown_key (doc : TomlDoc) (e : TomlEntry)
    (hmem : e ∈ doc.entries) (hunk : isAllowedKey e.sec e.key = false) :
    (configValidate doc).isOk = false ∧ ∃ errs, configValidate doc = .error errs ∧ errs ≠ [] := by
  have hmemErr : s!"{if e.sec.isEmpty then "" else s!"[{e.sec}] "}unknown or disallowed key '{e.key}'" ∈ validateErrors doc :=
    List.mem_append_right _ (List.mem_filterMap.mpr ⟨e, hmem, by simp [hunk]⟩)
  cases hv : validateErrors doc with
  | nil => rw [hv] at hmemErr; cases hmemErr
  | cons _ _ => simp [configValidate, hv, Except.isOk, Except.toBool]

/-! ## Deterministic precedence merger (`CLI > file > defaults`) -/

abbrev ConfigMap := List (String × TomlVal)

def configLookup (m : ConfigMap) (k : String) : Option TomlVal :=
  match m with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else configLookup rest k

def overlayConfig (high low : ConfigMap) : ConfigMap :=
  high ++ low.filter fun (k, _) => (configLookup high k).isNone

/-- Deterministic 3-layer merge with strict precedence `CLI > file > defaults`. -/
def configMerge (defaults file cli : ConfigMap) : ConfigMap :=
  overlayConfig cli (overlayConfig file defaults)

def docToConfigMap (doc : TomlDoc) : ConfigMap :=
  doc.entries.reverse.map fun e => (if e.sec.isEmpty then e.key else s!"{e.sec}.{e.key}", e.value)

private theorem configLookup_append_some {a b : ConfigMap} {k : String} {v : TomlVal}
    (ha : configLookup a k = some v) : configLookup (a ++ b) k = some v := by
  induction a with
  | nil => simp [configLookup] at ha
  | cons p _ ih => simp only [List.cons_append, configLookup] at ha ⊢; split at ha <;> simp_all

private theorem configLookup_append_none {a b : ConfigMap} {k : String}
    (ha : configLookup a k = none) : configLookup (a ++ b) k = configLookup b k := by
  induction a with
  | nil => rfl
  | cons p _ ih => simp only [List.cons_append, configLookup] at ha ⊢; split at ha <;> simp_all

private theorem configLookup_filter_of_pred {m : ConfigMap} {p : String × TomlVal → Bool}
    {k : String} (hp : ∀ v, p (k, v) = true) : configLookup (m.filter p) k = configLookup m k := by
  induction m with
  | nil => rfl
  | cons kv _ ih =>
    obtain ⟨k', v'⟩ := kv; simp only [List.filter_cons]
    by_cases hk : (k' == k) = true
    · obtain rfl := eq_of_beq hk; simp [hp v', configLookup]
    · cases p (k', v') <;> simp [configLookup, hk, ih]

theorem overlayConfig_high {high low : ConfigMap} {k : String} {v : TomlVal}
    (h : configLookup high k = some v) : configLookup (overlayConfig high low) k = some v :=
  configLookup_append_some h

theorem overlayConfig_low {high low : ConfigMap} {k : String}
    (h : configLookup high k = none) : configLookup (overlayConfig high low) k = configLookup low k := by
  unfold overlayConfig; rw [configLookup_append_none h]; exact configLookup_filter_of_pred fun _ => by simp [h]

theorem configMerge_cli_overrides_file (defaults file cli : ConfigMap) (k : String) (v : TomlVal)
    (hcli : configLookup cli k = some v) : configLookup (configMerge defaults file cli) k = some v :=
  overlayConfig_high hcli

theorem configMerge_file_overrides_default (defaults file cli : ConfigMap) (k : String) (v : TomlVal)
    (hcli : configLookup cli k = none) (hfile : configLookup file k = some v) :
    configLookup (configMerge defaults file cli) k = some v := by
  unfold configMerge; rw [overlayConfig_low hcli]; exact overlayConfig_high hfile

theorem configMerge_falls_back_to_default (defaults file cli : ConfigMap) (k : String)
    (hcli : configLookup cli k = none) (hfile : configLookup file k = none) :
    configLookup (configMerge defaults file cli) k = configLookup defaults k := by
  unfold configMerge; rw [overlayConfig_low hcli, overlayConfig_low hfile]

/-! ## JSON codecs for `EngineCmd` -/

def TomlEntry.toJson (e : TomlEntry) : Json :=
  Json.mkObj [("section", .str e.sec), ("key", .str e.key), ("value", e.value.toJson),
    ("is_array_table", .bool e.isArrayTable), ("table_idx", .num e.tableIdx)]

def TomlDoc.toJson (d : TomlDoc) : Json :=
  Json.mkObj [("sections", jStrArr d.sections), ("entries", .arr (d.entries.map TomlEntry.toJson).toArray)]

def configMapToJson (m : ConfigMap) : Json :=
  Json.mkObj (m.map fun (k, v) => (k, v.toJson))

def configMapFromJson : Json → Except String ConfigMap
  | .null => .ok []
  | .obj m => m.toList.mapM fun (k, v) => do pure (k, ← TomlVal.fromJson v)
  | other => .error s!"expected JSON object for config map, got {other.compress}"

end AIRLean.Engine.ConfigParse
