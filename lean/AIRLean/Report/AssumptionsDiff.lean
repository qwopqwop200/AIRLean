import AIRLean.JsonUtil

/-!
# Pure Lean 4 Assumptions Ledger Diff (`AIRLean.Report.AssumptionsDiff`)

Deterministic, kernel-checked Lean 4 assumptions ledger diff (`Cmd.ReportCmd`):
extracts per-target `(target, assumption_id) ↦ TriggerState` footprints from `airlean-findings`
documents (or direct footprint objects), compares baseline vs current ledgers, partitions every
key into `added`, `removed`, `unchanged`, or `changed`, and detects trust weakenings / regressions.

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.
-/

namespace AIRLean.Report.AssumptionsDiff
open Lean AIRLean.JsonUtil

/-! ## Trigger State Lattice -/

/-- Canonical assumption trigger state ordered by trust severity (`0 < 1 < 2 < 3`). -/
inductive TriggerState where
  | notTriggered | unknown | triggered | violated
  deriving Repr, DecidableEq, Inhabited

def TriggerState.rank : TriggerState → Nat
  | .notTriggered => 0 | .unknown => 1 | .triggered => 2 | .violated => 3

def TriggerState.toString : TriggerState → String
  | .notTriggered => "not_triggered" | .unknown => "unknown"
  | .triggered => "triggered" | .violated => "violated"

def normalizeTriggerStateStr (raw : String) : TriggerState :=
  match String.ofList (raw.trimAscii.toString.toLower.toList.dropWhile (· == '.')) with
  | "triggered" | "true" => .triggered
  | "not_triggered" | "not-triggered" | "nottriggered" | "not_applicable" | "notapplicable" | "false" => .notTriggered
  | "violated" => .violated
  | _ => .unknown

def normalizeTriggerStateJson : Json → TriggerState
  | .bool true => .triggered
  | .bool false => .notTriggered
  | .str s => normalizeTriggerStateStr s
  | _ => .unknown

/-! ## Ledger Entries & Diff Result -/

abbrev AssumptionKey := String × String

structure AssumptionEntry where
  target : String
  id : String
  state : TriggerState
  deriving Repr, BEq, DecidableEq, Inhabited

def AssumptionEntry.key (e : AssumptionEntry) : AssumptionKey := (e.target, e.id)

def AssumptionEntry.toJson (e : AssumptionEntry) : Json :=
  Json.mkObj [("target", .str e.target), ("id", .str e.id), ("state", .str e.state.toString)]

def AssumptionEntry.toRemovedJson (e : AssumptionEntry) : Json :=
  Json.mkObj [("target", .str e.target), ("id", .str e.id), ("baseline_state", .str e.state.toString)]

structure AssumptionChange where
  target : String
  id : String
  fromState : Option TriggerState
  toState : TriggerState
  deriving Repr, BEq, DecidableEq, Inhabited

def AssumptionChange.key (c : AssumptionChange) : AssumptionKey := (c.target, c.id)

def AssumptionChange.toJson (c : AssumptionChange) : Json :=
  Json.mkObj [
    ("target", .str c.target), ("id", .str c.id),
    ("from", jOpt (fun st => .str st.toString) c.fromState),
    ("to", .str c.toState.toString)
  ]

structure AssumptionsDiffResult where
  added : List AssumptionEntry := []
  removed : List AssumptionEntry := []
  unchanged : List AssumptionEntry := []
  changed : List AssumptionChange := []
  weakened : List AssumptionChange := []
  addedTriggered : List AssumptionEntry := []
  upgradedToTriggered : List AssumptionChange := []
  violated : List AssumptionChange := []
  regressed : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Pure Association-List Normalization & Diffing -/

def lookupEntry (xs : List AssumptionEntry) (k : AssumptionKey) : Option TriggerState :=
  match xs with
  | [] => none
  | e :: rest => if e.key == k then some e.state else lookupEntry rest k

/-- Insert `(target, id, state)` keeping the highest-rank state on duplicate keys. -/
def upsertStrongest (e : AssumptionEntry) : List AssumptionEntry → List AssumptionEntry
  | [] => [e]
  | cur :: rest =>
    if cur.key == e.key then
      if e.state.rank > cur.state.rank then e :: rest else cur :: rest
    else cur :: upsertStrongest e rest

/-- Normalize a raw list of assumption entries into a deduplicated key-unique ledger. -/
def normalizeLedgerAux (acc : List AssumptionEntry) : List AssumptionEntry → List AssumptionEntry
  | [] => acc
  | e :: rest =>
    if e.id.isEmpty then normalizeLedgerAux acc rest
    else normalizeLedgerAux (upsertStrongest e acc) rest

def normalizeLedger (xs : List AssumptionEntry) : List AssumptionEntry :=
  normalizeLedgerAux [] xs

private def sortByKey {α : Type} (target id : α → String) (xs : List α) : List α :=
  xs.mergeSort fun a b => target a < target b || (target a == target b && id a ≤ id b)

/-- Compare `baseline` and `current` assumption ledgers.
Both ledgers are normalized first so keys are unique. -/
def diffLedgers (baseline current : List AssumptionEntry) : AssumptionsDiffResult :=
  let base := normalizeLedger baseline
  let cur := normalizeLedger current
  let added := cur.filter fun e => (lookupEntry base e.key).isNone
  let removed := base.filter fun e => (lookupEntry cur e.key).isNone
  let unchanged := cur.filter fun e =>
    match lookupEntry base e.key with | some bSt => bSt == e.state | none => false
  let changed := cur.filterMap fun e =>
    match lookupEntry base e.key with
    | some bSt => if bSt != e.state then some { target := e.target, id := e.id, fromState := some bSt, toState := e.state } else none
    | none => none
  let addedWeakened := added.filterMap fun e =>
    if e.state == .triggered || e.state == .violated then
      some { target := e.target, id := e.id, fromState := none, toState := e.state }
    else none
  let changedWeakened := changed.filter fun c =>
    match c.fromState with | some bSt => c.toState.rank > bSt.rank | none => true
  let addedTriggered := added.filter (·.state == .triggered)
  let addedViolated := added.filterMap fun e =>
    if e.state == .violated then some { target := e.target, id := e.id, fromState := none, toState := .violated } else none
  let upgradedToTriggered := changed.filter fun c =>
    c.toState == .triggered && match c.fromState with | some .triggered | some .violated => false | _ => true
  let newlyViolated := changed.filter fun c => c.toState == .violated && c.fromState != some .violated
  let violated := addedViolated ++ newlyViolated
  {
    added, removed, unchanged, changed,
    weakened := addedWeakened ++ changedWeakened,
    addedTriggered, upgradedToTriggered, violated,
    regressed := !addedTriggered.isEmpty || !upgradedToTriggered.isEmpty || !violated.isEmpty
  }

/-! ## JSON Extraction & Serialization (`Cmd.ReportCmd`) -/

private def mkEntry? (target rawId : String) (state : TriggerState) : Option AssumptionEntry :=
  let clean := rawId.trimAscii.toString
  if clean.isEmpty then none else some { target, id := clean, state }

private def ingestObj (target : String) (entries : List (String × Json)) : List AssumptionEntry :=
  entries.filterMap fun (aid, rawSt) => mkEntry? target aid (normalizeTriggerStateJson rawSt)

private def ingestItem (defaultTarget : String) : Json → List AssumptionEntry
  | .str s => (mkEntry? defaultTarget s .triggered).toList
  | item@(.obj _) =>
    let target := (jStrNE? item "target" <|> jStrNE? item "kernel").getD defaultTarget
    let st :=
      if jBool item "violated" then .violated
      else match jGet? item "state" <|> jGet? item "triggered" with
        | some v => normalizeTriggerStateJson v | none => .unknown
    (mkEntry? target (jStr item "id") st).toList
  | _ => []

/-- Extract per-target assumption ledger entries from either a `findings-v1` document or a
direct `{target: {assumption_id: state}}` footprint object. -/
def extractFootprintEntries (doc : Json) : List AssumptionEntry :=
  match doc with
  | .obj _ =>
    let topAssumptions := jGet? doc "assumptions"
    let hasTop := match topAssumptions with | some (.obj _) | some (.arr _) => true | _ => false
    if (jGet? doc "findings").isSome || hasTop then
      let fromFindings := (jArr doc "findings").flatMap fun f =>
        let target := (jStrNE? f "kernel").getD "<global>"
        let trust := jGet (jGet f "details") "trust"
        match jGet? trust "assumption_states" with
        | some (.arr stArr) => stArr.toList.flatMap (ingestItem target)
        | some (.obj stObj) => ingestObj target stObj.toList
        | _ => (jStrList trust "assumptions").filterMap (mkEntry? target · .triggered)
      let fromTop := match topAssumptions with
        | some (.obj topObj) =>
          topObj.toList.flatMap fun (key, val) => match val with
            | .obj inner => ingestObj key inner.toList
            | _ => (mkEntry? "<global>" key (normalizeTriggerStateJson val)).toList
        | some (.arr topArr) => topArr.toList.flatMap (ingestItem "<global>")
        | _ => []
      normalizeLedger (fromFindings ++ fromTop)
    else
      normalizeLedger <| (jObjEntries doc).flatMap fun (target, val) =>
        match val with | .obj inner => ingestObj target inner.toList | _ => []
  | _ => []

private def insertTargetEntry (e : AssumptionEntry) :
    List (String × List (String × Json)) → List (String × List (String × Json))
  | [] => [(e.target, [(e.id, .str e.state.toString)])]
  | (t, kvs) :: rest =>
    if t == e.target then (t, kvs ++ [(e.id, .str e.state.toString)]) :: rest
    else (t, kvs) :: insertTargetEntry e rest

def ledgerToFootprintJson (xs : List AssumptionEntry) : Json :=
  let grouped := (sortByKey (·.target) (·.id) xs).foldl (fun acc e => insertTargetEntry e acc) []
  Json.mkObj (grouped.map fun (t, kvs) => (t, Json.mkObj kvs))

def formatAssumptionDiff (res : AssumptionsDiffResult) : String :=
  if !res.regressed && res.removed.isEmpty then
    "assumptions diff: ok (no new triggered or violated assumptions)"
  else
    let status := if res.regressed then "REGRESSED" else "ok"
    let head :=
      s!"assumptions diff: {status} " ++
      s!"(violated={res.violated.length}, added_triggered={res.addedTriggered.length}, " ++
      s!"upgraded_to_triggered={res.upgradedToTriggered.length}, removed={res.removed.length})"
    let sortE := sortByKey AssumptionEntry.target AssumptionEntry.id
    let sortC := sortByKey AssumptionChange.target AssumptionChange.id
    let fmtChange (tag toLabel : String) (c : AssumptionChange) : String :=
      let src := c.fromState.elim "absent" TriggerState.toString
      s!"  [{tag}] {c.target}: {c.id} ({src} -> {toLabel})"
    let vLines := (sortC res.violated).map (fmtChange "violated" "violated")
    let aLines := (sortE res.addedTriggered).map fun e => s!"  [+triggered] {e.target}: {e.id}"
    let uLines := (sortC res.upgradedToTriggered).map fun c => fmtChange "upgraded" c.toState.toString c
    let rLines := (sortE res.removed).map fun e => s!"  [-removed] {e.target}: {e.id} (was {e.state.toString})"
    String.intercalate "\n" (head :: (vLines ++ aLines ++ uLines ++ rLines))

/-- Compare `currentDoc` against `baselineDoc` JSON and return the canonical diff JSON. -/
def compareAssumptionFootprintsJson (currentDoc baselineDoc : Json) : Json :=
  let cur := extractFootprintEntries currentDoc
  let base := extractFootprintEntries baselineDoc
  let res := diffLedgers base cur
  let entriesJ (f : AssumptionEntry → Json) (xs : List AssumptionEntry) : Json :=
    .arr ((sortByKey (·.target) (·.id) xs).map f).toArray
  let changesJ (xs : List AssumptionChange) : Json :=
    .arr ((sortByKey (·.target) (·.id) xs).map AssumptionChange.toJson).toArray
  Json.mkObj [
    ("added", entriesJ AssumptionEntry.toJson res.added),
    ("unchanged", entriesJ AssumptionEntry.toJson res.unchanged),
    ("changed", changesJ res.changed),
    ("weakened", changesJ res.weakened),
    ("added_triggered", entriesJ AssumptionEntry.toJson res.addedTriggered),
    ("upgraded_to_triggered", changesJ res.upgradedToTriggered),
    ("violated", changesJ res.violated),
    ("removed", entriesJ AssumptionEntry.toRemovedJson res.removed),
    ("regressed", .bool res.regressed),
    ("current", ledgerToFootprintJson cur),
    ("baseline", ledgerToFootprintJson base),
    ("summary_text", .str (formatAssumptionDiff res))
  ]

/-! ## Headline Theorems -/

private theorem lookupEntry_mem_of_nodup :
    ∀ (xs : List AssumptionEntry) (e : AssumptionEntry),
      (xs.map AssumptionEntry.key).Nodup → e ∈ xs → lookupEntry xs e.key = some e.state
  | [], _, _, hMem => by cases hMem
  | cur :: rest, e, hNodup, hMem => by
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with rfl | hTail
    · simp [lookupEntry]
    · have hNe : cur.key ≠ e.key := fun hEq => hNodup.1 (hEq ▸ List.mem_map.mpr ⟨e, hTail, rfl⟩)
      simp only [lookupEntry, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      exact lookupEntry_mem_of_nodup rest e hNodup.2 hTail

private theorem mem_map_key_upsertStrongest (e : AssumptionEntry) (xs : List AssumptionEntry)
    (k : AssumptionKey) :
    k ∈ (upsertStrongest e xs).map AssumptionEntry.key ↔
      k = e.key ∨ k ∈ xs.map AssumptionEntry.key := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons cur rest ih =>
    simp only [upsertStrongest]
    by_cases hEq : cur.key = e.key
    · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]
      split <;> simp [hEq]
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      exact or_left_comm

private theorem nodup_upsertStrongest (e : AssumptionEntry) (xs : List AssumptionEntry)
    (h : (xs.map AssumptionEntry.key).Nodup) :
    ((upsertStrongest e xs).map AssumptionEntry.key).Nodup := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons cur rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [upsertStrongest]
    by_cases hEq : cur.key = e.key
    · simp only [beq_iff_eq.mpr hEq, ↓reduceIte]
      split <;> exact List.nodup_cons.mpr ⟨by simpa [hEq] using h.1, h.2⟩
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hIn => ?_, ih h.2⟩
      rcases (mem_map_key_upsertStrongest e rest cur.key).mp hIn with h1 | h2
      · exact hEq h1
      · exact h.1 h2

private theorem nodup_normalizeLedgerAux (acc xs : List AssumptionEntry)
    (hAcc : (acc.map AssumptionEntry.key).Nodup) :
    ((normalizeLedgerAux acc xs).map AssumptionEntry.key).Nodup := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons e rest ih =>
    simp only [normalizeLedgerAux]
    split
    · exact ih acc hAcc
    · exact ih (upsertStrongest e acc) (nodup_upsertStrongest e acc hAcc)

private theorem nodup_normalizeLedger (xs : List AssumptionEntry) :
    ((normalizeLedger xs).map AssumptionEntry.key).Nodup :=
  nodup_normalizeLedgerAux [] xs (by simp)

private theorem lookupEntry_isSome_iff_mem_keys (xs : List AssumptionEntry) (k : AssumptionKey) :
    (lookupEntry xs k).isSome = true ↔ k ∈ xs.map AssumptionEntry.key := by
  induction xs with
  | nil => simp [lookupEntry]
  | cons cur rest ih =>
    simp only [lookupEntry, List.map_cons, List.mem_cons]
    by_cases hEq : cur.key = k
    · simp [hEq]
    · simp [beq_false_of_ne hEq, ih, Ne.symm hEq]

/-- Diffing any assumption ledger against itself yields zero additions, zero removals,
zero changes/weakenings/violations, and `regressed = false`. -/
theorem assumptionsDiff_refl_empty (xs : List AssumptionEntry) :
    let res := diffLedgers xs xs
    res.added = [] ∧ res.removed = [] ∧ res.changed = [] ∧ res.weakened = [] ∧
    res.addedTriggered = [] ∧ res.upgradedToTriggered = [] ∧ res.violated = [] ∧
    res.regressed = false := by
  have hNodup := nodup_normalizeLedger xs
  have hAdded : ((normalizeLedger xs).filter fun e => (lookupEntry (normalizeLedger xs) e.key).isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; simp [lookupEntry_mem_of_nodup _ _ hNodup he]
  have hChanged : ((normalizeLedger xs).filterMap fun e =>
      match lookupEntry (normalizeLedger xs) e.key with
      | some bSt => if bSt != e.state then some ({ target := e.target, id := e.id, fromState := some bSt, toState := e.state } : AssumptionChange) else none
      | none => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he; simp [lookupEntry_mem_of_nodup _ _ hNodup he]
  simp only [diffLedgers]; rw [hAdded, hChanged]; simp

/-- Every assumption key `(target, id)` present in either the normalized `baseline` or normalized `current`
ledger is classified into `added`, `removed`, `unchanged`, or `changed`. -/
theorem assumptionsDiff_partition_complete (baseline current : List AssumptionEntry) (k : AssumptionKey)
    (hMem : k ∈ (normalizeLedger baseline).map AssumptionEntry.key ∨
            k ∈ (normalizeLedger current).map AssumptionEntry.key) :
    let res := diffLedgers baseline current
    k ∈ res.added.map AssumptionEntry.key ∨
    k ∈ res.removed.map AssumptionEntry.key ∨
    k ∈ res.unchanged.map AssumptionEntry.key ∨
    k ∈ res.changed.map AssumptionChange.key := by
  dsimp only [diffLedgers]
  have ofCur : k ∈ (normalizeLedger current).map AssumptionEntry.key →
      k ∈ ((normalizeLedger current).filter fun e => (lookupEntry (normalizeLedger baseline) e.key).isNone).map AssumptionEntry.key ∨
      k ∈ ((normalizeLedger baseline).filter fun e => (lookupEntry (normalizeLedger current) e.key).isNone).map AssumptionEntry.key ∨
      k ∈ ((normalizeLedger current).filter fun e => match lookupEntry (normalizeLedger baseline) e.key with | some bSt => bSt == e.state | none => false).map AssumptionEntry.key ∨
      k ∈ ((normalizeLedger current).filterMap fun e => match lookupEntry (normalizeLedger baseline) e.key with | some bSt => if bSt != e.state then some ({ target := e.target, id := e.id, fromState := some bSt, toState := e.state } : AssumptionChange) else none | none => none).map AssumptionChange.key := by
    intro hCur
    rcases List.mem_map.mp hCur with ⟨e, heCur, rfl⟩
    cases hL : lookupEntry (normalizeLedger baseline) e.key with
    | none => exact Or.inl (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heCur, by simp [hL]⟩, rfl⟩)
    | some bSt =>
      by_cases hEq : bSt = e.state
      · exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heCur, by simp [hL, hEq]⟩, rfl⟩)))
      · refine Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨{ target := e.target, id := e.id, fromState := some bSt, toState := e.state }, ?_, rfl⟩)))
        exact List.mem_filterMap.mpr ⟨e, heCur, by simp [hL, bne_iff_ne.mpr hEq]⟩
  rcases hMem with hBase | hCur
  · by_cases hInCur : k ∈ (normalizeLedger current).map AssumptionEntry.key
    · exact ofCur hInCur
    · rcases List.mem_map.mp hBase with ⟨e, heBase, rfl⟩
      refine Or.inr (Or.inl (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨heBase, ?_⟩, rfl⟩))
      cases hL : lookupEntry (normalizeLedger current) e.key with
      | none => rfl
      | some _ => exact absurd ((lookupEntry_isSome_iff_mem_keys _ _).mp (by simp [hL])) hInCur
  · exact ofCur hCur

end AIRLean.Report.AssumptionsDiff
