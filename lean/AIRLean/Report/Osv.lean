import Lean.Data.Json

/-!
# Pure Lean 4 OSV 1.6.0 Exporter & Offline Version-Range Checker (`AIRLean.Report.Osv`)

Deterministic, kernel-checked Lean 4 port of `airlean/report/osv.py`:
* `parseSemver` — parses leading `(major, minor, patch)` numeric prefix matching `Guards.lean::vtuple`
* `semverLt` / `semverLe` — strict/weak lexicographic semantic version order
* `semverInRange` — half-open `[introduced, fixed)` / inclusive `[introduced, lastAffected]` check
* `exportOsvEntries` — converts public known-bug records into deterministic OSV 1.6.0 advisories
* `checkInstalledVersions` — offline version-range check against OSV advisories without GPU execution

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.

## Headline theorems
* `semverLt_irrefl`
* `semverLt_trans`
* `osv_schema_version_160`
* `checkInstalled_empty_clean`
-/

namespace AIRLean.Report.Osv
open Lean

/-! ## Constants & Ecosystem mapping -/

def osvSchemaVersion : String := "1.6.0"
def bugsMdUrl : String := "https://github.com/qwopqwop200/AIRLean/blob/main/BUGS.md"

structure EcosystemInfo where
  ecosystem : String
  packageName : String
  purl : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

def lookupEcosystem (lib : String) : EcosystemInfo :=
  match lib with
  | "mlx"      => { ecosystem := "PyPI",      packageName := "mlx",                  purl := some "pkg:pypi/mlx" }
  | "torch"    => { ecosystem := "PyPI",      packageName := "torch",                purl := some "pkg:pypi/torch" }
  | "tinygrad" => { ecosystem := "PyPI",      packageName := "tinygrad",             purl := some "pkg:pypi/tinygrad" }
  | "candle"   => { ecosystem := "crates.io", packageName := "candle-metal-kernels", purl := some "pkg:cargo/candle-metal-kernels" }
  | "apple"    => { ecosystem := "macOS",     packageName := "Metal",                purl := none }
  | _          => { ecosystem := "Custom",    packageName := lib,                    purl := none }

/-! ## Semantic Version Parsing & Ordering -/

structure Semver where
  major : Nat
  minor : Nat
  patch : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

private def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
private def isAsciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
private def isAsciiAlnum (c : Char) : Bool := isAsciiUpper c || isAsciiLower c || isAsciiDigit c

private def toUpperChar (c : Char) : Char :=
  if isAsciiLower c then Char.ofNat (c.toNat - 32) else c

private def parseLeadingNatAux (acc : Nat) (hadDigit : Bool) : List Char → Option (Nat × Bool)
  | [] => if hadDigit then some (acc, false) else none
  | c :: cs =>
    if isAsciiDigit c then
      parseLeadingNatAux (acc * 10 + (c.toNat - '0'.toNat)) true cs
    else
      if hadDigit then some (acc, true) else none

private def parseVtupleParts (limit : Nat) : List String → List Nat
  | [] => []
  | part :: rest =>
    match limit with
    | 0 => []
    | k + 1 =>
      match parseLeadingNatAux 0 false part.toList with
      | none => []
      | some (n, hasTrailing) =>
        if hasTrailing then [n]
        else n :: parseVtupleParts k rest

/-- Parse up to `(major, minor, patch)` numeric prefix (stripping `+build` metadata),
matching `airlean/report/osv.py::_vtuple` and `Guards.lean::vtuple`. Returns `none` if no leading digits. -/
def parseSemver (raw : String) : Option Semver :=
  let head := match raw.splitOn "+" with
    | h :: _ => h
    | [] => raw
  match parseVtupleParts 3 (head.splitOn ".") with
  | [] => none
  | [a] => some { major := a, minor := 0, patch := 0 }
  | [a, b] => some { major := a, minor := b, patch := 0 }
  | a :: b :: c :: _ => some { major := a, minor := b, patch := c }

def parseSemverD (raw : String) : Semver :=
  (parseSemver raw).getD { major := 0, minor := 0, patch := 0 }

/-- Strict lexicographic ordering on `(major, minor, patch)`. -/
def semverLt (a b : Semver) : Bool :=
  a.major < b.major ||
  (a.major == b.major && (a.minor < b.minor ||
    (a.minor == b.minor && a.patch < b.patch)))

/-- Weak lexicographic ordering on `(major, minor, patch)`. -/
def semverLe (a b : Semver) : Bool :=
  semverLt a b || a == b

/-- Check whether `v` falls within half-open `[lo, hi)` (where `none` means unbounded on that side). -/
def semverInRange (v : Semver) (lo : Option Semver) (hi : Option Semver) : Bool :=
  let geLo := match lo with
    | some l => semverLe l v
    | none => true
  let ltHi := match hi with
    | some h => semverLt v h
    | none => true
  geLo && ltHi

/-! ## Version Affectedness Classification -/

/-- Affectedness verdict for an installed library version. -/
inductive AffectedStatus where
  | affected
  | possiblyAffected
  deriving Repr, BEq, DecidableEq, Inhabited

def AffectedStatus.toString : AffectedStatus → String
  | .affected => "affected"
  | .possiblyAffected => "possibly_affected"

/-- Match `airlean/report/osv.py::_is_affected_version` for a version string against
`macos`, `fixed`, and `lastAffected` metadata. -/
def classifyAffectedVersion (version : String) (fixed : List String)
    (lastAffected : Option String) (macos : List (Option String) := []) : Option AffectedStatus :=
  match parseSemver version with
  | none => none
  | some vv =>
    match macos with
    | [some loStr, hiOpt] =>
      let lo := parseSemverD loStr
      let hi := hiOpt.map parseSemverD
      if semverInRange vv (some lo) hi then some .affected else none
    | _ =>
      if !fixed.isEmpty then
        let fvs := fixed.map parseSemverD
        let sameBranch := fvs.filter fun fv => fv.major == vv.major && fv.minor == vv.minor
        if !sameBranch.isEmpty then
          if sameBranch.any (fun fv => semverLe fv vv) then none
          else some .affected
        else
          let allOlderBranch := fvs.all fun fv =>
            fv.major < vv.major || (fv.major == vv.major && fv.minor < vv.minor)
          if allOlderBranch then none
          else some .affected
      else
        match lastAffected with
        | some laStr =>
          let lv := parseSemverD laStr
          if semverLe vv lv then some .affected
          else some .possiblyAffected
        | none => some .affected

/-! ## OSV Advisory Data Model & Export -/

/-- Input known-bug entry (public table / `bugdb/` row). -/
structure KnownBugRow where
  id : String
  lib : String
  title : String := ""
  upstream : String := ""
  kernels : List String := []
  kinds : List String := []
  fixed : List String := []
  lastAffected : Option String := none
  macos : List (Option String) := []
  documented : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One OSV `ranges[].events[]` element. -/
inductive OsvEvent where
  | introduced (v : String)
  | fixed (v : String)
  | lastAffected (v : String)
  deriving Repr, BEq, DecidableEq, Inhabited

def OsvEvent.toJson : OsvEvent → Json
  | .introduced v => Json.mkObj [("introduced", .str v)]
  | .fixed v => Json.mkObj [("fixed", .str v)]
  | .lastAffected v => Json.mkObj [("last_affected", .str v)]

structure OsvReference where
  refType : String
  url : String
  deriving Repr, BEq, DecidableEq, Inhabited

def OsvReference.toJson (r : OsvReference) : Json :=
  Json.mkObj [("type", .str r.refType), ("url", .str r.url)]

/-- Structured OSV 1.6.0 advisory record. -/
structure OsvEntry where
  schemaVersion : String := osvSchemaVersion
  id : String
  airleanId : String
  lib : String
  summary : String
  details : String
  ecosystem : EcosystemInfo
  events : List OsvEvent
  kernels : List String
  kinds : List String
  fixed : List String
  lastAffected : Option String
  macos : List (Option String)
  upstream : String
  references : List OsvReference
  deriving Repr, BEq, DecidableEq, Inhabited

private def optStrJson : Option String → Json
  | some s => .str s
  | none => .null

def OsvEntry.toJson (e : OsvEntry) : Json :=
  let pkgFields :=
    [("ecosystem", .str e.ecosystem.ecosystem), ("name", .str e.ecosystem.packageName)] ++
    match e.ecosystem.purl with
    | some p => [("purl", .str p)]
    | none => []
  Json.mkObj [
    ("schema_version", .str e.schemaVersion),
    ("id", .str e.id),
    ("summary", .str e.summary),
    ("details", .str e.details),
    ("affected", .arr #[Json.mkObj [
      ("package", Json.mkObj pkgFields),
      ("ranges", .arr #[Json.mkObj [
        ("type", .str "ECOSYSTEM"),
        ("events", .arr (e.events.map OsvEvent.toJson).toArray)
      ]]),
      ("database_specific", Json.mkObj [
        ("airlean_id", .str e.airleanId),
        ("lib", .str e.lib),
        ("kernels", .arr (e.kernels.map .str).toArray),
        ("kinds", .arr (e.kinds.map .str).toArray),
        ("fixed", .arr (e.fixed.map .str).toArray),
        ("last_affected", optStrJson e.lastAffected),
        ("macos", .arr (e.macos.map optStrJson).toArray),
        ("upstream", .str e.upstream)
      ])
    ]]),
    ("references", .arr (e.references.map OsvReference.toJson).toArray)
  ]

/-- Sanitize a raw AIRLean bug ID into `AIRLEAN-<UPPER-ALNUM-DASH>`. -/
private def sanitizeChars : List Char → Bool → List Char → List Char
  | [], _, acc =>
    match acc with
    | '-' :: rest => rest.reverse
    | _ => acc.reverse
  | c :: cs, prevDash, acc =>
    if isAsciiAlnum c then
      sanitizeChars cs false (toUpperChar c :: acc)
    else if !prevDash && !acc.isEmpty then
      sanitizeChars cs true ('-' :: acc)
    else
      sanitizeChars cs prevDash acc

def sanitizeOsvId (rawId : String) : String :=
  "AIRLEAN-" ++ String.ofList (sanitizeChars rawId.toList false [])

private def appendUnique (xs : List String) (ys : List String) : List String :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

private def mergeRowInto (g : KnownBugRow) (r : KnownBugRow) : KnownBugRow :=
  let la := match g.lastAffected, r.lastAffected with
    | none, some rla => some rla
    | some gla, some rla =>
      if semverLt (parseSemverD gla) (parseSemverD rla) then some rla else some gla
    | gla, none => gla
  {
    id := g.id
    lib := g.lib
    title := if g.title.isEmpty then r.title else g.title
    upstream := if g.upstream.isEmpty then r.upstream else g.upstream
    kernels := appendUnique g.kernels r.kernels
    kinds := appendUnique g.kinds r.kinds
    fixed := appendUnique g.fixed r.fixed
    lastAffected := la
    macos := if g.macos.isEmpty then r.macos else g.macos
    documented := false
  }

private def insertMergedRow (r : KnownBugRow) : List KnownBugRow → List KnownBugRow
  | [] => [{ r with documented := false }]
  | g :: gs =>
    if g.id == r.id && g.lib == r.lib then mergeRowInto g r :: gs
    else g :: insertMergedRow r gs

private def groupRows (rows : List KnownBugRow) : List KnownBugRow :=
  (rows.filter fun r => !r.documented).foldl (fun acc r => insertMergedRow r acc) []

private def upsertBranchMin (br : Nat × Nat) (v : Semver) (s : String) :
    List ((Nat × Nat) × Semver × String) → List ((Nat × Nat) × Semver × String)
  | [] => [(br, (v, s))]
  | (b', (v', s')) :: rest =>
    if b' == br then
      if semverLt v v' then (b', (v, s)) :: rest else (b', (v', s')) :: rest
    else
      (b', (v', s')) :: upsertBranchMin br v s rest

private def buildOsvEvents (g : KnownBugRow) : List OsvEvent :=
  match g.macos with
  | [some lo, hiOpt] =>
    [.introduced lo] ++ match hiOpt with | some hi => [.fixed hi] | none => []
  | _ =>
    if !g.fixed.isEmpty then
      let byBranch := g.fixed.foldl (fun acc fv =>
        let v := parseSemverD fv
        upsertBranchMin (v.major, v.minor) v fv acc) []
      let sorted := byBranch.mergeSort fun a b =>
        a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
      let rec go (idx : Nat) : List ((Nat × Nat) × Semver × String) → List OsvEvent
        | [] => []
        | ((maj, min), (_, fvS)) :: rest =>
          let intro := if idx == 0 then "0" else s!"{maj}.{min}.0"
          .introduced intro :: .fixed fvS :: go (idx + 1) rest
      go 0 sorted
    else
      .introduced "0" :: match g.lastAffected with
        | some la => [.lastAffected la]
        | none => []

/-- Extract GitHub issue/PR URLs from `upstream` text plus `bugsMdUrl`. -/
private def isRepoChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '_' || c == '.' || c == '-'

private def scanGithubRefs (fuel : Nat) (lRepo : Option String) (sUrls : List String)
    (out : List OsvReference) (cs : List Char) : List OsvReference :=
  match fuel, cs with
  | 0, _ | _, [] => out.reverse
  | k + 1, c :: rest =>
    if c == '#' then
      let digits := rest.takeWhile isAsciiDigit
      if !digits.isEmpty then
        match lRepo with
        | some repo =>
          let num := String.ofList digits
          let url := s!"https://github.com/{repo}/pull/{num}"
          if sUrls.contains url then scanGithubRefs k lRepo sUrls out (rest.drop digits.length)
          else scanGithubRefs k lRepo (url :: sUrls) ({ refType := "FIX", url } :: out) (rest.drop digits.length)
        | none => scanGithubRefs k lRepo sUrls out rest
      else scanGithubRefs k lRepo sUrls out rest
    else if isRepoChar c then
      let ownerCs := c :: rest.takeWhile isRepoChar
      let afterOwner := rest.drop (ownerCs.length - 1)
      match afterOwner with
      | '/' :: afterSlash =>
        let repoCs := afterSlash.takeWhile isRepoChar
        let afterRepo := afterSlash.drop repoCs.length
        if !repoCs.isEmpty then
          let fullRepo := String.ofList ownerCs ++ "/" ++ String.ofList repoCs
          match afterRepo with
          | '#' :: afterHash =>
            let digits := afterHash.takeWhile isAsciiDigit
            if !digits.isEmpty then
              let num := String.ofList digits
              let url := s!"https://github.com/{fullRepo}/issues/{num}"
              let (sUrls', out') :=
                if sUrls.contains url then (sUrls, out)
                else (url :: sUrls, { refType := "REPORT", url } :: out)
              scanGithubRefs k (some fullRepo) sUrls' out' (afterHash.drop digits.length)
            else scanGithubRefs k (some fullRepo) sUrls out afterRepo
          | ' ' :: 'P' :: 'R' :: ' ' :: '#' :: afterHash =>
            let digits := afterHash.takeWhile isAsciiDigit
            if !digits.isEmpty then
              let num := String.ofList digits
              let url := s!"https://github.com/{fullRepo}/pull/{num}"
              let (sUrls', out') :=
                if sUrls.contains url then (sUrls, out)
                else (url :: sUrls, { refType := "FIX", url } :: out)
              scanGithubRefs k (some fullRepo) sUrls' out' (afterHash.drop digits.length)
            else scanGithubRefs k (some fullRepo) sUrls out afterRepo
          | _ => scanGithubRefs k lRepo sUrls out rest
        else scanGithubRefs k lRepo sUrls out rest
      | _ => scanGithubRefs k lRepo sUrls out rest
    else scanGithubRefs k lRepo sUrls out rest

def buildReferences (upstream : String) : List OsvReference :=
  let base : OsvReference := { refType := "ADVISORY", url := bugsMdUrl }
  let cs := upstream.toList
  scanGithubRefs cs.length none [bugsMdUrl] [base] cs

private def rowToOsvEntry (g : KnownBugRow) : OsvEntry :=
  let osvId := sanitizeOsvId g.id
  let eco := lookupEcosystem g.lib
  let events := buildOsvEvents g
  let details :=
    s!"{g.title}. " ++
    s!"Finding kinds: {String.intercalate ", " g.kinds}. " ++
    s!"Affected kernel patterns: {String.intercalate ", " g.kernels}. " ++
    s!"Upstream reference: {g.upstream}."
  {
    schemaVersion := osvSchemaVersion
    id := osvId
    airleanId := g.id
    lib := g.lib
    summary := g.title
    details := details
    ecosystem := eco
    events := events
    kernels := g.kernels
    kinds := g.kinds
    fixed := g.fixed
    lastAffected := g.lastAffected
    macos := g.macos
    upstream := g.upstream
    references := buildReferences g.upstream
  }

/-- Convert public known-bug entries into deterministic OSV 1.6.0 advisory records. -/
def exportOsvEntries (bugs : List KnownBugRow) : List OsvEntry :=
  let merged := groupRows bugs
  let sorted := merged.mergeSort fun a b =>
    let ka := sanitizeOsvId a.id
    let kb := sanitizeOsvId b.id
    ka < kb || (ka == kb && a.lib ≤ b.lib)
  sorted.map rowToOsvEntry

/-- Bundle OSV 1.6.0 entries into the canonical bundle JSON object. -/
def exportOsvBundleJson (bugs : List KnownBugRow) : Json :=
  let entries := exportOsvEntries bugs
  Json.mkObj [
    ("schema_version", .str osvSchemaVersion),
    ("vulnerabilities", .arr (entries.map OsvEntry.toJson).toArray)
  ]

/-! ## Offline Installed-Version Checker (`checkInstalledVersions`) -/

structure OsvMatch where
  id : String
  airleanId : String
  lib : String
  installed : String
  status : AffectedStatus
  summary : String
  upstream : String
  fixed : List String
  lastAffected : Option String
  kernels : List String
  kinds : List String
  deriving Repr, BEq, DecidableEq, Inhabited

def OsvMatch.toJson (m : OsvMatch) : Json :=
  Json.mkObj [
    ("id", .str m.id),
    ("airlean_id", .str m.airleanId),
    ("lib", .str m.lib),
    ("installed", .str m.installed),
    ("status", .str m.status.toString),
    ("summary", .str m.summary),
    ("upstream", .str m.upstream),
    ("fixed", .arr (m.fixed.map .str).toArray),
    ("last_affected", optStrJson m.lastAffected),
    ("kernels", .arr (m.kernels.map .str).toArray),
    ("kinds", .arr (m.kinds.map .str).toArray)
  ]

structure OsvCheckReport where
  schemaVersion : String := osvSchemaVersion
  installed : List (String × String)
  checkedAdvisories : Nat
  matched : List OsvMatch
  unaffectedCount : Nat
  deriving Repr, DecidableEq, Inhabited

def OsvCheckReport.toJson (r : OsvCheckReport) : Json :=
  Json.mkObj [
    ("schema_version", .str r.schemaVersion),
    ("installed", Json.mkObj (r.installed.map fun (k, v) => (k, .str v))),
    ("checked_advisories", .num r.checkedAdvisories),
    ("matches", .arr (r.matched.map OsvMatch.toJson).toArray),
    ("unaffected_count", .num r.unaffectedCount)
  ]

private def lookupInstalled (installed : List (String × String)) (lib : String) : Option String :=
  match installed.find? (fun p => p.1 == lib) with
  | some (_, v) => some v
  | none => none

private def checkEntriesAux (installed : List (String × String)) (checked : Nat)
    (acc : List OsvMatch) : List OsvEntry → Nat × List OsvMatch
  | [] => (checked, acc.reverse)
  | e :: es =>
    match lookupInstalled installed e.lib with
    | none => checkEntriesAux installed checked acc es
    | some ver =>
      match classifyAffectedVersion ver e.fixed e.lastAffected e.macos with
      | none => checkEntriesAux installed (checked + 1) acc es
      | some st =>
        let m : OsvMatch := {
          id := e.id
          airleanId := e.airleanId
          lib := e.lib
          installed := ver
          status := st
          summary := e.summary
          upstream := e.upstream
          fixed := e.fixed
          lastAffected := e.lastAffected
          kernels := e.kernels
          kinds := e.kinds
        }
        checkEntriesAux installed (checked + 1) (m :: acc) es

/-- Check installed `(lib, version)` pairs against OSV advisory entries offline. -/
def checkInstalledVersions (installed : List (String × String)) (entries : List OsvEntry) :
    OsvCheckReport :=
  let (checked, ms) := checkEntriesAux installed 0 [] entries
  {
    schemaVersion := osvSchemaVersion
    installed := installed
    checkedAdvisories := checked
    matched := ms
    unaffectedCount := checked - ms.length
  }

/-! ## JSON Codecs for `ReportCmd` -/

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def jStrList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap fun v => match v with | .str s => some s | _ => none
  | _ => []

private def jOptStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => if s.isEmpty then none else some s
  | _ => none

private def jOptStrList (j : Json) (k : String) : List (Option String) :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.map fun v => match v with | .str s => some s | _ => none
  | _ => []

def KnownBugRow.ofJson (j : Json) : Except String KnownBugRow := do
  match j with
  | .obj _ => pure ()
  | _ => throw "osv: known_bug row must be a JSON object"
  let id := jStr j "id" ""
  let lib := jStr j "lib" ""
  if id.isEmpty || lib.isEmpty then
    throw "osv: known_bug row requires non-empty 'id' and 'lib'"
  pure {
    id
    lib
    title := jStr j "title" ""
    upstream := jStr j "upstream" ""
    kernels := jStrList j "kernels"
    kinds := jStrList j "kinds"
    fixed := jStrList j "fixed"
    lastAffected := jOptStr j "last_affected"
    macos := jOptStrList j "macos"
    documented := jBool j "documented" false
  }

def OsvEntry.ofJson (j : Json) : Except String OsvEntry := do
  match j with
  | .obj _ => pure ()
  | _ => throw "osv: entry must be a JSON object"
  let id := jStr j "id" ""
  let summary := jStr j "summary" ""
  let details := jStr j "details" ""
  let aff0 := match j.getObjVal? "affected" with
    | .ok (.arr a) => a.toList.headD (Json.mkObj [])
    | _ => Json.mkObj []
  let ds := match aff0.getObjVal? "database_specific" with
    | .ok v => v
    | .error _ => Json.mkObj []
  let pkg := match aff0.getObjVal? "package" with
    | .ok v => v
    | .error _ => Json.mkObj []
  let lib :=
    let dsLib := jStr ds "lib" ""
    if !dsLib.isEmpty then dsLib else jStr pkg "name" ""
  let airleanId :=
    let aid := jStr ds "airlean_id" ""
    if !aid.isEmpty then aid else id
  let eco := lookupEcosystem lib
  let fixed := jStrList ds "fixed"
  let lastAffected := jOptStr ds "last_affected"
  let macos := jOptStrList ds "macos"
  let kernels := jStrList ds "kernels"
  let kinds := jStrList ds "kinds"
  let upstream := jStr ds "upstream" ""
  pure {
    schemaVersion := jStr j "schema_version" osvSchemaVersion
    id
    airleanId
    lib
    summary
    details
    ecosystem := eco
    events := []
    kernels
    kinds
    fixed
    lastAffected
    macos
    upstream
    references := buildReferences upstream
  }

def parseInstalledJson (j : Json) : Except String (List (String × String)) :=
  match j with
  | .obj kv =>
    pure (kv.toList.filterMap fun (k, v) =>
      match v with
      | .str s => some (k, s)
      | _ => none)
  | .null => pure []
  | _ => .error "osv: 'installed' must be a JSON object"

/-! ## Headline Theorems -/

/-- `semverLt` is strictly irreflexive. -/
theorem semverLt_irrefl (v : Semver) : semverLt v v = false := by
  simp [semverLt]

/-- `semverLt` is transitive. -/
theorem semverLt_trans (a b c : Semver)
    (hab : semverLt a b = true) (hbc : semverLt b c = true) :
    semverLt a c = true := by
  simp only [semverLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  omega

/-- Every exported OSV entry declares `schemaVersion = "1.6.0"` and the bundle declares `"1.6.0"`. -/
theorem osv_schema_version_160 (bugs : List KnownBugRow) :
    (∀ e ∈ exportOsvEntries bugs, e.schemaVersion = "1.6.0") ∧
    (exportOsvBundleJson bugs).getObjVal? "schema_version" = .ok (.str "1.6.0") := by
  constructor
  · intro e he
    simp only [exportOsvEntries, List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩
    rfl
  · rfl

private theorem checkEntriesAux_nil_installed (checked : Nat) (acc : List OsvMatch)
    (entries : List OsvEntry) :
    checkEntriesAux [] checked acc entries = (checked, acc.reverse) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp [checkEntriesAux, lookupInstalled, ih]

/-- Checking an empty set of installed packages against any OSV feed always returns zero matches and zero checked advisories. -/
theorem checkInstalled_empty_clean (entries : List OsvEntry) :
    let rep := checkInstalledVersions [] entries
    rep.matched = [] ∧ rep.checkedAdvisories = 0 ∧ rep.unaffectedCount = 0 := by
  simp [checkInstalledVersions, checkEntriesAux_nil_installed]

end AIRLean.Report.Osv
