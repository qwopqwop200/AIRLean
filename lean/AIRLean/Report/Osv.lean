import AIRLean.JsonUtil
import AIRLean.Report.Formats

/-!
# Pure Lean 4 OSV 1.6.0 Exporter & Offline Version-Range Checker (`AIRLean.Report.Osv`)

Deterministic, kernel-checked Lean 4 OSV 1.6.0 exporter and version-range checker (`Cmd.ReportCmd`).
100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.
-/

namespace AIRLean.Report.Osv
open Lean AIRLean.JsonUtil
open AIRLean.Report.Formats (isAsciiDigit isAsciiUpper isAsciiLower toUpperChar)

/-! ## Constants & Ecosystem mapping -/

def osvSchemaVersion : String := "1.6.0"
def bugsMdUrl : String := "https://github.com/qwopqwop200/AIRLean/blob/main/docs/bugs.md"

structure EcosystemInfo where
  ecosystem : String
  packageName : String
  purl : Option String
  deriving Repr, BEq, DecidableEq, Inhabited

def lookupEcosystem : String → EcosystemInfo
  | "mlx"      => { ecosystem := "PyPI",      packageName := "mlx",                  purl := some "pkg:pypi/mlx" }
  | "torch"    => { ecosystem := "PyPI",      packageName := "torch",                purl := some "pkg:pypi/torch" }
  | "tinygrad" => { ecosystem := "PyPI",      packageName := "tinygrad",             purl := some "pkg:pypi/tinygrad" }
  | "candle"   => { ecosystem := "crates.io", packageName := "candle-metal-kernels", purl := some "pkg:cargo/candle-metal-kernels" }
  | "apple"    => { ecosystem := "macOS",     packageName := "Metal",                purl := none }
  | lib        => { ecosystem := "Custom",    packageName := lib,                    purl := none }

/-! ## Semantic Version Parsing & Ordering -/

structure Semver where
  major : Nat
  minor : Nat
  patch : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

private def isAsciiAlnum (c : Char) : Bool := isAsciiUpper c || isAsciiLower c || isAsciiDigit c

private def parseVtupleParts : Nat → List String → List Nat
  | 0, _ | _, [] => []
  | k + 1, part :: rest =>
    let cs := part.toList
    let ds := cs.takeWhile isAsciiDigit
    if ds.isEmpty then []
    else
      let n := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
      if ds.length < cs.length then [n] else n :: parseVtupleParts k rest

/-- Parse up to `(major, minor, patch)` numeric prefix (stripping `+build` metadata),
matching `Guards.lean::vtuple`. Returns `none` if no leading digits. -/
def parseSemver (raw : String) : Option Semver :=
  let head := (raw.splitOn "+").headD raw
  match parseVtupleParts 3 (head.splitOn ".") with
  | [] => none
  | [a] => some { major := a, minor := 0, patch := 0 }
  | [a, b] => some { major := a, minor := b, patch := 0 }
  | a :: b :: c :: _ => some { major := a, minor := b, patch := c }

def parseSemverD (raw : String) : Semver :=
  (parseSemver raw).getD { major := 0, minor := 0, patch := 0 }

/-- Strict lexicographic ordering on `(major, minor, patch)`. -/
def semverLt (a b : Semver) : Bool :=
  a.major < b.major || (a.major == b.major && (a.minor < b.minor || (a.minor == b.minor && a.patch < b.patch)))

/-- Weak lexicographic ordering on `(major, minor, patch)`. -/
def semverLe (a b : Semver) : Bool := semverLt a b || a == b

/-- Check whether `v` falls within half-open `[lo, hi)` (where `none` means unbounded on that side). -/
def semverInRange (v : Semver) (lo hi : Option Semver) : Bool :=
  lo.elim true (semverLe · v) && hi.elim true (semverLt v ·)

/-! ## Version Affectedness Classification -/

/-- Affectedness verdict for an installed library version. -/
inductive AffectedStatus where
  | affected | possiblyAffected
  deriving Repr, BEq, DecidableEq, Inhabited

def AffectedStatus.toString : AffectedStatus → String
  | .affected => "affected" | .possiblyAffected => "possibly_affected"

/-- Classify an installed version string against `macos`, `fixed`, and `lastAffected` metadata. -/
def classifyAffectedVersion (version : String) (fixed : List String)
    (lastAffected : Option String) (macos : List (Option String) := []) : Option AffectedStatus :=
  (parseSemver version).bind fun vv =>
    match macos with
    | [some loStr, hiOpt] =>
      if semverInRange vv (some (parseSemverD loStr)) (hiOpt.map parseSemverD) then some .affected else none
    | _ =>
      if !fixed.isEmpty then
        let fvs := fixed.map parseSemverD
        let sameBranch := fvs.filter fun fv => fv.major == vv.major && fv.minor == vv.minor
        if !sameBranch.isEmpty then
          if sameBranch.any (semverLe · vv) then none else some .affected
        else if fvs.all (fun fv => fv.major < vv.major || (fv.major == vv.major && fv.minor < vv.minor)) then
          none
        else some .affected
      else match lastAffected with
        | some laStr => some (if semverLe vv (parseSemverD laStr) then .affected else .possiblyAffected)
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
  | introduced (v : String) | fixed (v : String) | lastAffected (v : String)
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

def OsvEntry.toJson (e : OsvEntry) : Json :=
  let pkgFields := [("ecosystem", .str e.ecosystem.ecosystem), ("name", .str e.ecosystem.packageName)] ++
    jOptField "purl" .str e.ecosystem.purl
  Json.mkObj [
    ("schema_version", .str e.schemaVersion), ("id", .str e.id),
    ("summary", .str e.summary), ("details", .str e.details),
    ("affected", .arr #[Json.mkObj [
      ("package", Json.mkObj pkgFields),
      ("ranges", .arr #[Json.mkObj [("type", .str "ECOSYSTEM"), ("events", .arr (e.events.map OsvEvent.toJson).toArray)]]),
      ("database_specific", Json.mkObj [
        ("airlean_id", .str e.airleanId), ("lib", .str e.lib),
        ("kernels", jStrArr e.kernels), ("kinds", jStrArr e.kinds), ("fixed", jStrArr e.fixed),
        ("last_affected", jOptStr e.lastAffected), ("macos", .arr (e.macos.map jOptStr).toArray),
        ("upstream", .str e.upstream)
      ])
    ]]),
    ("references", .arr (e.references.map OsvReference.toJson).toArray)
  ]

/-- Sanitize a raw AIRLean bug ID into `AIRLEAN-<UPPER-ALNUM-DASH>`. -/
private def sanitizeChars : List Char → Bool → List Char → List Char
  | [], _, '-' :: rest => rest.reverse
  | [], _, acc => acc.reverse
  | c :: cs, prevDash, acc =>
    if isAsciiAlnum c then sanitizeChars cs false (toUpperChar c :: acc)
    else if !prevDash && !acc.isEmpty then sanitizeChars cs true ('-' :: acc)
    else sanitizeChars cs prevDash acc

def sanitizeOsvId (rawId : String) : String :=
  "AIRLEAN-" ++ String.ofList (sanitizeChars rawId.toList false [])

private def appendUnique (xs ys : List String) : List String :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) xs

private def mergeRowInto (g r : KnownBugRow) : KnownBugRow :=
  let la := match g.lastAffected, r.lastAffected with
    | none, some rla => some rla
    | some gla, some rla => some (if semverLt (parseSemverD gla) (parseSemverD rla) then rla else gla)
    | gla, none => gla
  { id := g.id, lib := g.lib,
    title := if g.title.isEmpty then r.title else g.title,
    upstream := if g.upstream.isEmpty then r.upstream else g.upstream,
    kernels := appendUnique g.kernels r.kernels,
    kinds := appendUnique g.kinds r.kinds,
    fixed := appendUnique g.fixed r.fixed,
    lastAffected := la,
    macos := if g.macos.isEmpty then r.macos else g.macos,
    documented := false }

private def insertMergedRow (r : KnownBugRow) : List KnownBugRow → List KnownBugRow
  | [] => [{ r with documented := false }]
  | g :: gs => if g.id == r.id && g.lib == r.lib then mergeRowInto g r :: gs else g :: insertMergedRow r gs

private def groupRows (rows : List KnownBugRow) : List KnownBugRow :=
  (rows.filter (!·.documented)).foldl (fun acc r => insertMergedRow r acc) []

private def upsertBranchMin (br : Nat × Nat) (v : Semver) (s : String) :
    List ((Nat × Nat) × Semver × String) → List ((Nat × Nat) × Semver × String)
  | [] => [(br, (v, s))]
  | (b', (v', s')) :: rest =>
    if b' == br then (b', if semverLt v v' then (v, s) else (v', s')) :: rest
    else (b', (v', s')) :: upsertBranchMin br v s rest

private def buildOsvEvents (g : KnownBugRow) : List OsvEvent :=
  match g.macos with
  | [some lo, hiOpt] => .introduced lo :: hiOpt.elim [] (fun hi => [.fixed hi])
  | _ =>
    if !g.fixed.isEmpty then
      let byBranch := g.fixed.foldl (fun acc fv =>
        let v := parseSemverD fv; upsertBranchMin (v.major, v.minor) v fv acc) []
      let sorted := byBranch.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
      (sorted.zipIdx).flatMap fun (((maj, min), (_, fvS)), idx) =>
        [.introduced (if idx == 0 then "0" else s!"{maj}.{min}.0"), .fixed fvS]
    else .introduced "0" :: g.lastAffected.elim [] (fun la => [.lastAffected la])

/-- Extract GitHub issue/PR URLs from `upstream` text plus `bugsMdUrl`. -/
private def isRepoChar (c : Char) : Bool := isAsciiAlnum c || c == '_' || c == '.' || c == '-'

private def emitGithubRef (repo pathKind refType : String) (sUrls : List String)
    (out : List OsvReference) (afterHash : List Char) :
    Option (List String × List OsvReference × List Char) :=
  let digits := afterHash.takeWhile isAsciiDigit
  if digits.isEmpty then none
  else
    let url := s!"https://github.com/{repo}/{pathKind}/{String.ofList digits}"
    let (sUrls', out') := if sUrls.contains url then (sUrls, out) else (url :: sUrls, { refType, url } :: out)
    some (sUrls', out', afterHash.drop digits.length)

private def matchRepoRef (c : Char) (rest : List Char) : Option (String × String × String × List Char × List Char) :=
  if !isRepoChar c then none
  else
    let ownerCs := c :: rest.takeWhile isRepoChar
    match rest.drop (ownerCs.length - 1) with
    | '/' :: afterSlash =>
      let repoCs := afterSlash.takeWhile isRepoChar
      if repoCs.isEmpty then none
      else
        let fullRepo := String.ofList ownerCs ++ "/" ++ String.ofList repoCs
        let afterRepo := afterSlash.drop repoCs.length
        match afterRepo with
        | '#' :: afterHash => some (fullRepo, "issues", "REPORT", afterHash, afterRepo)
        | ' ' :: 'P' :: 'R' :: ' ' :: '#' :: afterHash => some (fullRepo, "pull", "FIX", afterHash, afterRepo)
        | _ => none
    | _ => none

private def scanGithubRefs (fuel : Nat) (lRepo : Option String) (sUrls : List String)
    (out : List OsvReference) (cs : List Char) : List OsvReference :=
  match fuel, cs with
  | 0, _ | _, [] => out.reverse
  | k + 1, c :: rest =>
    if c == '#' then
      match lRepo.bind fun repo => emitGithubRef repo "pull" "FIX" sUrls out rest with
      | some (sUrls', out', rem) => scanGithubRefs k lRepo sUrls' out' rem
      | none => scanGithubRefs k lRepo sUrls out rest
    else match matchRepoRef c rest with
      | some (fullRepo, pk, rt, afterHash, afterRepo) =>
        match emitGithubRef fullRepo pk rt sUrls out afterHash with
        | some (sUrls', out', rem) => scanGithubRefs k (some fullRepo) sUrls' out' rem
        | none => scanGithubRefs k (some fullRepo) sUrls out afterRepo
      | none => scanGithubRefs k lRepo sUrls out rest

def buildReferences (upstream : String) : List OsvReference :=
  let cs := upstream.toList
  scanGithubRefs cs.length none [bugsMdUrl] [{ refType := "ADVISORY", url := bugsMdUrl }] cs

private def rowToOsvEntry (g : KnownBugRow) : OsvEntry :=
  { schemaVersion := osvSchemaVersion, id := sanitizeOsvId g.id, airleanId := g.id, lib := g.lib,
    summary := g.title,
    details := s!"{g.title}. Finding kinds: {String.intercalate ", " g.kinds}. " ++
      s!"Affected kernel patterns: {String.intercalate ", " g.kernels}. Upstream reference: {g.upstream}.",
    ecosystem := lookupEcosystem g.lib, events := buildOsvEvents g,
    kernels := g.kernels, kinds := g.kinds, fixed := g.fixed, lastAffected := g.lastAffected,
    macos := g.macos, upstream := g.upstream, references := buildReferences g.upstream }

/-- Convert public known-bug entries into deterministic OSV 1.6.0 advisory records. -/
def exportOsvEntries (bugs : List KnownBugRow) : List OsvEntry :=
  ((groupRows bugs).mergeSort fun a b =>
    let ka := sanitizeOsvId a.id; let kb := sanitizeOsvId b.id
    ka < kb || (ka == kb && a.lib ≤ b.lib)).map rowToOsvEntry

/-- Bundle OSV 1.6.0 entries into the canonical bundle JSON object. -/
def exportOsvBundleJson (bugs : List KnownBugRow) : Json :=
  Json.mkObj [
    ("schema_version", .str osvSchemaVersion),
    ("vulnerabilities", .arr ((exportOsvEntries bugs).map OsvEntry.toJson).toArray)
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
    ("id", .str m.id), ("airlean_id", .str m.airleanId), ("lib", .str m.lib),
    ("installed", .str m.installed), ("status", .str m.status.toString),
    ("summary", .str m.summary), ("upstream", .str m.upstream),
    ("fixed", jStrArr m.fixed), ("last_affected", jOptStr m.lastAffected),
    ("kernels", jStrArr m.kernels), ("kinds", jStrArr m.kinds)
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
  (installed.find? (·.1 == lib)).map Prod.snd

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
          id := e.id, airleanId := e.airleanId, lib := e.lib, installed := ver, status := st,
          summary := e.summary, upstream := e.upstream, fixed := e.fixed,
          lastAffected := e.lastAffected, kernels := e.kernels, kinds := e.kinds
        }
        checkEntriesAux installed (checked + 1) (m :: acc) es

/-- Check installed `(lib, version)` pairs against OSV advisory entries offline. -/
def checkInstalledVersions (installed : List (String × String)) (entries : List OsvEntry) :
    OsvCheckReport :=
  let (checked, ms) := checkEntriesAux installed 0 [] entries
  { schemaVersion := osvSchemaVersion, installed, checkedAdvisories := checked,
    matched := ms, unaffectedCount := checked - ms.length }

/-! ## JSON Codecs for `ReportCmd` -/

private def requireObj (msg : String) : Json → Except String Unit
  | .obj _ => pure ()
  | _ => .error msg

private def parseBugMeta (j : Json) :
    String × List String × List String × List String × Option String × List (Option String) :=
  (jStr j "upstream", jStrList j "kernels", jStrList j "kinds",
   jStrList j "fixed", jStrNE? j "last_affected", (jArr j "macos").map asStr?)

def KnownBugRow.ofJson (j : Json) : Except String KnownBugRow := do
  requireObj "osv: known_bug row must be a JSON object" j
  let id := jStr j "id"
  let lib := jStr j "lib"
  if id.isEmpty || lib.isEmpty then throw "osv: known_bug row requires non-empty 'id' and 'lib'"
  let (upstream, kernels, kinds, fixed, lastAffected, macos) := parseBugMeta j
  pure { id, lib, title := jStr j "title", upstream, kernels, kinds, fixed, lastAffected,
         macos, documented := jBool j "documented" }

def OsvEntry.ofJson (j : Json) : Except String OsvEntry := do
  requireObj "osv: entry must be a JSON object" j
  let id := jStr j "id"
  let aff0 := (jArr j "affected").headD (Json.mkObj [])
  let ds := jGet aff0 "database_specific"
  let lib := (jStrNE? ds "lib").getD (jStr (jGet aff0 "package") "name")
  let (upstream, kernels, kinds, fixed, lastAffected, macos) := parseBugMeta ds
  pure { schemaVersion := jStr j "schema_version" osvSchemaVersion, id,
         airleanId := (jStrNE? ds "airlean_id").getD id, lib,
         summary := jStr j "summary", details := jStr j "details",
         ecosystem := lookupEcosystem lib, events := [], kernels, kinds, fixed,
         lastAffected, macos, upstream, references := buildReferences upstream }

def parseInstalledJson : Json → Except String (List (String × String))
  | .obj kv => pure (kv.toList.filterMap fun (k, v) => (asStr? v).map (k, ·))
  | .null => pure []
  | _ => .error "osv: 'installed' must be a JSON object"

/-! ## Headline Theorems -/

/-- `semverLt` is strictly irreflexive. -/
theorem semverLt_irrefl (v : Semver) : semverLt v v = false := by simp [semverLt]

/-- `semverLt` is transitive. -/
theorem semverLt_trans (a b c : Semver)
    (hab : semverLt a b = true) (hbc : semverLt b c = true) : semverLt a c = true := by
  simp only [semverLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  omega

/-- Every exported OSV entry declares `schemaVersion = "1.6.0"` and the bundle declares `"1.6.0"`. -/
theorem osv_schema_version_160 (bugs : List KnownBugRow) :
    (∀ e ∈ exportOsvEntries bugs, e.schemaVersion = "1.6.0") ∧
    (exportOsvBundleJson bugs).getObjVal? "schema_version" = .ok (.str "1.6.0") := by
  refine ⟨fun e he => ?_, rfl⟩
  rcases List.mem_map.mp he with ⟨_, _, rfl⟩; rfl

private theorem checkEntriesAux_nil_installed (checked : Nat) (acc : List OsvMatch)
    (entries : List OsvEntry) :
    checkEntriesAux [] checked acc entries = (checked, acc.reverse) := by
  induction entries with
  | nil => rfl
  | cons _ _ ih => simp [checkEntriesAux, lookupInstalled, ih]

/-- Checking an empty set of installed packages against any OSV feed always returns zero matches and zero checked advisories. -/
theorem checkInstalled_empty_clean (entries : List OsvEntry) :
    let rep := checkInstalledVersions [] entries
    rep.matched = [] ∧ rep.checkedAdvisories = 0 ∧ rep.unaffectedCount = 0 := by
  simp [checkInstalledVersions, checkEntriesAux_nil_installed]

end AIRLean.Report.Osv
