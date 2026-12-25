import Lean.Data.Json

/-!
# Pure Lean 4 Assumptions Ledger Diff (`AIRLean.Report.AssumptionsDiff`)

Deterministic, kernel-checked Lean 4 port of `airlean/report/assumptions_diff.py`:
extracts per-target `(target, assumption_id) ↦ TriggerState` footprints from `airlean-findings`
documents (or direct footprint objects), compares baseline vs current ledgers, partitions every
key into `added`, `removed`, `unchanged`, or `changed`, and detects trust weakenings / regressions
(`added_triggered`, `upgraded_to_triggered`, `violated`, `weakened`, `regressed`).

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.

## Headline theorems
* `assumptionsDiff_refl_empty` — diffing any ledger against itself produces empty `added`,
  `removed`, `changed`, `weakened`, `addedTriggered`, `upgradedToTriggered`, `violated`,
  and `regressed = false`.
* `assumptionsDiff_partition_complete` — every key `(target, id)` present in either the
  normalized baseline or current ledger appears in at least one of `added`, `removed`,
  `unchanged`, or `changed`.
-/

namespace AIRLean.Report.AssumptionsDiff
open Lean

/-! ## Trigger State Lattice -/

/-- Canonical assumption trigger state ordered by trust severity (`0 < 1 < 2 < 3`). -/
inductive TriggerState where
  | notTriggered
  | unknown
  | triggered
  | violated
  deriving Repr, DecidableEq, Inhabited

def TriggerState.rank : TriggerState → Nat
  | .notTriggered => 0
  | .unknown      => 1
  | .triggered    => 2
  | .violated     => 3

def TriggerState.toString : TriggerState → String
  | .notTriggered => "not_triggered"
  | .unknown      => "unknown"
  | .triggered    => "triggered"
  | .violated     => "violated"

private def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

private def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map fun c => if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c)

def normalizeTriggerStateStr (raw : String) : TriggerState :=
  let t := toLowerStr (raw.trimAscii.toString)
  let s := String.ofList (t.toList.dropWhile (· == '.'))
  match s with
  | "triggered" | "true" => .triggered
  | "not_triggered" | "not-triggered" | "nottriggered" | "not_applicable" | "notapplicable" | "false" => .notTriggered
  | "violated" => .violated
  | _ => .unknown

def normalizeTriggerStateJson : Json → TriggerState
  | .bool true  => .triggered
  | .bool false => .notTriggered
  | .null       => .unknown
  | .str s      => normalizeTriggerStateStr s
  | _           => .unknown

/-! ## Ledger Entries & Diff Result -/

abbrev AssumptionKey := String × String

structure AssumptionEntry where
  target : String
  id : String
  state : TriggerState
  deriving Repr, BEq, DecidableEq, Inhabited

def AssumptionEntry.key (e : AssumptionEntry) : AssumptionKey := (e.target, e.id)

def AssumptionEntry.toJson (e : AssumptionEntry) : Json :=
  Json.mkObj [
    ("target", .str e.target),
    ("id", .str e.id),
    ("state", .str e.state.toString)
  ]

def AssumptionEntry.toRemovedJson (e : AssumptionEntry) : Json :=
  Json.mkObj [
    ("target", .str e.target),
    ("id", .str e.id),
    ("baseline_state", .str e.state.toString)
  ]

structure AssumptionChange where
  target : String
  id : String
  fromState : Option TriggerState
  toState : TriggerState
  deriving Repr, BEq, DecidableEq, Inhabited

def AssumptionChange.key (c : AssumptionChange) : AssumptionKey := (c.target, c.id)

def AssumptionChange.toJson (c : AssumptionChange) : Json :=
  Json.mkObj [
    ("target", .str c.target),
    ("id", .str c.id),
    ("from", match c.fromState with | some st => .str st.toString | none => .null),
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
      if e.state.rank > cur.state.rank then e :: rest
      else cur :: rest
    else
      cur :: upsertStrongest e rest

/-- Normalize a raw list of assumption entries into a deduplicated key-unique ledger. -/
def normalizeLedgerAux (acc : List AssumptionEntry) : List AssumptionEntry → List AssumptionEntry
  | [] => acc
  | e :: rest =>
    if e.id.isEmpty then normalizeLedgerAux acc rest
    else normalizeLedgerAux (upsertStrongest e acc) rest

def normalizeLedger (xs : List AssumptionEntry) : List AssumptionEntry :=
  normalizeLedgerAux [] xs

private def sortEntries (xs : List AssumptionEntry) : List AssumptionEntry :=
  xs.mergeSort fun a b => a.target < b.target || (a.target == b.target && a.id ≤ b.id)

private def sortChanges (xs : List AssumptionChange) : List AssumptionChange :=
  xs.mergeSort fun a b => a.target < b.target || (a.target == b.target && a.id ≤ b.id)

/-- Compare `baseline` and `current` assumption ledgers.
Both ledgers are normalized first so keys are unique. -/
def diffLedgers (baseline current : List AssumptionEntry) : AssumptionsDiffResult :=
  let base := normalizeLedger baseline
  let cur := normalizeLedger current
  let added := cur.filter fun e => (lookupEntry base e.key).isNone
  let removed := base.filter fun e => (lookupEntry cur e.key).isNone
  let unchanged := cur.filter fun e =>
    match lookupEntry base e.key with
    | some bSt => bSt == e.state
    | none => false
  let changed := cur.filterMap fun e =>
    match lookupEntry base e.key with
    | some bSt =>
      if bSt != e.state then
        some { target := e.target, id := e.id, fromState := some bSt, toState := e.state }
      else none
    | none => none
  let addedWeakened := added.filterMap fun e =>
    if e.state == .triggered || e.state == .violated then
      some { target := e.target, id := e.id, fromState := none, toState := e.state }
    else none
  let changedWeakened := changed.filter fun c =>
    match c.fromState with
    | some bSt => c.toState.rank > bSt.rank
    | none => true
  let weakened := addedWeakened ++ changedWeakened
  let addedTriggered := added.filter fun e => e.state == .triggered
  let addedViolated := added.filterMap fun e =>
    if e.state == .violated then
      some { target := e.target, id := e.id, fromState := none, toState := .violated }
    else none
  let upgradedToTriggered := changed.filter fun c =>
    c.toState == .triggered &&
    match c.fromState with
    | some .triggered | some .violated => false
    | _ => true
  let newlyViolated := changed.filter fun c =>
    c.toState == .violated && c.fromState != some .violated
  let violated := addedViolated ++ newlyViolated
  let regressed := !addedTriggered.isEmpty || !upgradedToTriggered.isEmpty || !violated.isEmpty
  {
    added
    removed
    unchanged
    changed
    weakened
    addedTriggered
    upgradedToTriggered
    violated
    regressed
  }

/-! ## JSON Extraction & Serialization (matching `airlean/report/assumptions_diff.py`) -/

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jObjEntries (j : Json) : List (String × Json) :=
  match j with
  | .obj kv => kv.toList
  | _ => []

private def ingestItem (defaultTarget : String) (item : Json) : List AssumptionEntry :=
  match item with
  | .str s =>
    let aid := s.trimAscii.toString
    if aid.isEmpty then [] else [{ target := defaultTarget, id := aid, state := .triggered }]
  | .obj _ =>
    let t0 := jStr item "target" ""
    let t1 := if t0.isEmpty then jStr item "kernel" "" else t0
    let target := if t1.isEmpty then defaultTarget else t1
    let aid := (jStr item "id" "").trimAscii.toString
    if aid.isEmpty then []
    else
      let st :=
        match item.getObjVal? "violated" with
        | .ok (.bool true) => TriggerState.violated
        | _ =>
          match item.getObjVal? "state" with
          | .ok v => normalizeTriggerStateJson v
          | .error _ =>
            match item.getObjVal? "triggered" with
            | .ok v => normalizeTriggerStateJson v
            | .error _ => .unknown
      [{ target, id := aid, state := st }]
  | _ => []

/-- Extract per-target assumption ledger entries from either a `findings-v1` document or a
direct `{target: {assumption_id: state}}` footprint object. -/
def extractFootprintEntries (doc : Json) : List AssumptionEntry :=
  match doc with
  | .obj _ =>
    let hasFindings := (doc.getObjVal? "findings").isOk
    let hasTopAssumptions := match doc.getObjVal? "assumptions" with
      | .ok (.obj _) | .ok (.arr _) => true
      | _ => false
    if hasFindings || hasTopAssumptions then
      let fromFindings := match doc.getObjVal? "findings" with
        | .ok (.arr arr) =>
          arr.toList.flatMap fun f =>
            let target :=
              let k := jStr f "kernel" ""
              if k.isEmpty then "<global>" else k
            match f.getObjVal? "details" with
            | .ok det =>
              match det.getObjVal? "trust" with
              | .ok trust =>
                match trust.getObjVal? "assumption_states" with
                | .ok (.arr stArr) => stArr.toList.flatMap (ingestItem target)
                | .ok (.obj stObj) =>
                  stObj.toList.filterMap fun (aid, rawSt) =>
                    let clean := aid.trimAscii.toString
                    if clean.isEmpty then none
                    else some { target, id := clean, state := normalizeTriggerStateJson rawSt }
                | _ =>
                  match trust.getObjVal? "assumptions" with
                  | .ok (.arr aArr) =>
                    aArr.toList.filterMap fun v =>
                      match v with
                      | .str s =>
                        let clean := s.trimAscii.toString
                        if clean.isEmpty then none
                        else some { target, id := clean, state := .triggered }
                      | _ => none
                  | _ => []
              | .error _ => []
            | .error _ => []
        | _ => []
      let fromTop := match doc.getObjVal? "assumptions" with
        | .ok (.obj topObj) =>
          topObj.toList.flatMap fun (key, val) =>
            match val with
            | .obj inner =>
              inner.toList.filterMap fun (aid, rawSt) =>
                let clean := aid.trimAscii.toString
                if clean.isEmpty then none
                else some { target := key, id := clean, state := normalizeTriggerStateJson rawSt }
            | _ =>
              let clean := key.trimAscii.toString
              if clean.isEmpty then []
              else [{ target := "<global>", id := clean, state := normalizeTriggerStateJson val }]
        | .ok (.arr topArr) => topArr.toList.flatMap (ingestItem "<global>")
        | _ => []
      normalizeLedger (fromFindings ++ fromTop)
    else
      let direct := (jObjEntries doc).flatMap fun (target, val) =>
        match val with
        | .obj inner =>
          inner.toList.filterMap fun (aid, rawSt) =>
            let clean := aid.trimAscii.toString
            if clean.isEmpty then none
            else some { target, id := clean, state := normalizeTriggerStateJson rawSt }
        | _ => []
      normalizeLedger direct
  | _ => []

private def insertTargetEntry (e : AssumptionEntry) :
    List (String × List (String × Json)) → List (String × List (String × Json))
  | [] => [(e.target, [(e.id, .str e.state.toString)])]
  | (t, kvs) :: rest =>
    if t == e.target then (t, kvs ++ [(e.id, .str e.state.toString)]) :: rest
    else (t, kvs) :: insertTargetEntry e rest

def ledgerToFootprintJson (xs : List AssumptionEntry) : Json :=
  let sorted := sortEntries xs
  let grouped := sorted.foldl (fun acc e => insertTargetEntry e acc) []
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
    let vLines := (sortChanges res.violated).map fun c =>
      let src := match c.fromState with | some st => st.toString | none => "absent"
      s!"  [violated] {c.target}: {c.id} ({src} -> violated)"
    let aLines := (sortEntries res.addedTriggered).map fun e =>
      s!"  [+triggered] {e.target}: {e.id}"
    let uLines := (sortChanges res.upgradedToTriggered).map fun c =>
      let src := match c.fromState with | some st => st.toString | none => "absent"
      s!"  [upgraded] {c.target}: {c.id} ({src} -> {c.toState.toString})"
    let rLines := (sortEntries res.removed).map fun e =>
      s!"  [-removed] {e.target}: {e.id} (was {e.state.toString})"
    String.intercalate "\n" (head :: (vLines ++ aLines ++ uLines ++ rLines))

/-- Compare `currentDoc` against `baselineDoc` JSON and return the canonical diff JSON. -/
def compareAssumptionFootprintsJson (currentDoc baselineDoc : Json) : Json :=
  let cur := extractFootprintEntries currentDoc
  let base := extractFootprintEntries baselineDoc
  let res := diffLedgers base cur
  Json.mkObj [
    ("added", .arr ((sortEntries res.added).map AssumptionEntry.toJson).toArray),
    ("unchanged", .arr ((sortEntries res.unchanged).map AssumptionEntry.toJson).toArray),
    ("changed", .arr ((sortChanges res.changed).map AssumptionChange.toJson).toArray),
    ("weakened", .arr ((sortChanges res.weakened).map AssumptionChange.toJson).toArray),
    ("added_triggered", .arr ((sortEntries res.addedTriggered).map AssumptionEntry.toJson).toArray),
    ("upgraded_to_triggered", .arr ((sortChanges res.upgradedToTriggered).map AssumptionChange.toJson).toArray),
    ("violated", .arr ((sortChanges res.violated).map AssumptionChange.toJson).toArray),
    ("removed", .arr ((sortEntries res.removed).map AssumptionEntry.toRemovedJson).toArray),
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
    obtain ⟨hNotIn, hRestNodup⟩ := hNodup
    rcases List.mem_cons.mp hMem with rfl | hTail
    · simp [lookupEntry]
    · have hNe : cur.key ≠ e.key := by
        intro hEq
        exact hNotIn (hEq ▸ List.mem_map.mpr ⟨e, hTail, rfl⟩)
      have hBeq : (cur.key == e.key) = false := beq_false_of_ne hNe
      simp only [lookupEntry, hBeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupEntry_mem_of_nodup rest e hRestNodup hTail

private theorem mem_map_key_upsertStrongest (e : AssumptionEntry) (xs : List AssumptionEntry)
    (k : AssumptionKey) :
    k ∈ (upsertStrongest e xs).map AssumptionEntry.key ↔
      k = e.key ∨ k ∈ xs.map AssumptionEntry.key := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons cur rest ih =>
    simp only [upsertStrongest]
    by_cases hEq : cur.key = e.key
    · have hBeq : (cur.key == e.key) = true := beq_iff_eq.mpr hEq
      simp only [hBeq, ↓reduceIte]
      by_cases hGt : e.state.rank > cur.state.rank
      · simp [hGt, hEq]
      · simp [hGt, hEq]
    · have hBeq : (cur.key == e.key) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      constructor
      · rintro (h1 | h2 | h3)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)
      · rintro (h1 | h2 | h3)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)

private theorem nodup_upsertStrongest (e : AssumptionEntry) (xs : List AssumptionEntry)
    (h : (xs.map AssumptionEntry.key).Nodup) :
    ((upsertStrongest e xs).map AssumptionEntry.key).Nodup := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons cur rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨hNotIn, hRest⟩ := h
    simp only [upsertStrongest]
    by_cases hEq : cur.key = e.key
    · have hBeq : (cur.key == e.key) = true := beq_iff_eq.mpr hEq
      simp only [hBeq, ↓reduceIte]
      by_cases hGt : e.state.rank > cur.state.rank
      · simp only [hGt, ↓reduceIte, List.map_cons, List.nodup_cons]
        exact ⟨hEq ▸ hNotIn, hRest⟩
      · simp [hGt, hNotIn, hRest]
    · have hBeq : (cur.key == e.key) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hRest⟩
      intro hIn
      rcases (mem_map_key_upsertStrongest e rest cur.key).mp hIn with h1 | h2
      · exact hEq h1
      · exact hNotIn h2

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
    · have hBeq : (cur.key == k) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact absurd rfl hEq
        · exact h

/-- Diffing any assumption ledger against itself yields zero additions, zero removals,
zero changes/weakenings/violations, and `regressed = false`. -/
theorem assumptionsDiff_refl_empty (xs : List AssumptionEntry) :
    let res := diffLedgers xs xs
    res.added = [] ∧
    res.removed = [] ∧
    res.changed = [] ∧
    res.weakened = [] ∧
    res.addedTriggered = [] ∧
    res.upgradedToTriggered = [] ∧
    res.violated = [] ∧
    res.regressed = false := by
  have hNodup := nodup_normalizeLedger xs
  have hAdded : ((normalizeLedger xs).filter fun e => (lookupEntry (normalizeLedger xs) e.key).isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    rw [lookupEntry_mem_of_nodup (normalizeLedger xs) e hNodup he]
    simp
  have hChanged : ((normalizeLedger xs).filterMap fun e =>
      match lookupEntry (normalizeLedger xs) e.key with
      | some bSt =>
        if bSt != e.state then
          some ({ target := e.target, id := e.id, fromState := some bSt, toState := e.state } : AssumptionChange)
        else none
      | none => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he
    rw [lookupEntry_mem_of_nodup (normalizeLedger xs) e hNodup he]
    simp
  simp only [diffLedgers]
  rw [hAdded, hChanged]
  simp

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
  rcases hMem with hBase | hCur
  · -- k is in normalized baseline
    by_cases hInCur : k ∈ (normalizeLedger current).map AssumptionEntry.key
    · -- k is in both baseline and current -> unchanged or changed
      rw [List.mem_map] at hInCur
      rcases hInCur with ⟨e, heCur, rfl⟩
      have hLookupSome : (lookupEntry (normalizeLedger baseline) e.key).isSome = true :=
        (lookupEntry_isSome_iff_mem_keys (normalizeLedger baseline) e.key).mpr hBase
      cases hL : lookupEntry (normalizeLedger baseline) e.key with
      | none => simp [hL] at hLookupSome
      | some bSt =>
        by_cases hEq : bSt = e.state
        · -- unchanged
          right; right; left
          rw [List.mem_map]
          refine ⟨e, List.mem_filter.mpr ⟨heCur, ?_⟩, rfl⟩
          simp [hL, hEq]
        · -- changed
          right; right; right
          rw [List.mem_map]
          refine ⟨{ target := e.target, id := e.id, fromState := some bSt, toState := e.state }, ?_, rfl⟩
          rw [List.mem_filterMap]
          refine ⟨e, heCur, ?_⟩
          have hNe : (bSt != e.state) = true := bne_iff_ne.mpr hEq
          simp [hL, hNe]
    · -- k is in baseline only -> removed
      right; left
      rw [List.mem_map] at hBase ⊢
      rcases hBase with ⟨e, heBase, rfl⟩
      refine ⟨e, List.mem_filter.mpr ⟨heBase, ?_⟩, rfl⟩
      cases hL : lookupEntry (normalizeLedger current) e.key with
      | none => rfl
      | some _ =>
        have hS : (lookupEntry (normalizeLedger current) e.key).isSome = true := by simp [hL]
        exact absurd ((lookupEntry_isSome_iff_mem_keys _ _).mp hS) hInCur
  · -- k is in normalized current
    rw [List.mem_map] at hCur
    rcases hCur with ⟨e, heCur, rfl⟩
    cases hL : lookupEntry (normalizeLedger baseline) e.key with
    | none =>
      -- added
      left
      rw [List.mem_map]
      refine ⟨e, List.mem_filter.mpr ⟨heCur, ?_⟩, rfl⟩
      simp [hL]
    | some bSt =>
      by_cases hEq : bSt = e.state
      · -- unchanged
        right; right; left
        rw [List.mem_map]
        refine ⟨e, List.mem_filter.mpr ⟨heCur, ?_⟩, rfl⟩
        simp [hL, hEq]
      · -- changed
        right; right; right
        rw [List.mem_map]
        refine ⟨{ target := e.target, id := e.id, fromState := some bSt, toState := e.state }, ?_, rfl⟩
        rw [List.mem_filterMap]
        refine ⟨e, heCur, ?_⟩
        have hNe : (bSt != e.state) = true := bne_iff_ne.mpr hEq
        simp [hL, hNe]

end AIRLean.Report.AssumptionsDiff
