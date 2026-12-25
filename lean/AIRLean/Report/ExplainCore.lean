import Lean.Data.Json

/-!
# Pure Lean 4 Witness-Thread Backward Causal Slice & `explain-v1` Formatter

Pure-Lean counterpart of `airlean/report/explain.py`'s causal slicing and `explain-v1`
JSON/plain-text formatting:
- Given a witness instruction trace (`pc`, `line`, `op`, `defReg`, `useRegs`, `syncKind`,
  `addr`, plus optional `instruction`, `value`, `src`), computes the minimal backward SSA +
  store-pointer + barrier/sync causal slice from the failing instruction.
- Clips traces to `--last N` (`clipLast`, `causalSliceClipped`).
- Renders `explain-v1` JSON (`renderExplainV1Json`) and human-readable plain text
  (`formatCausalSliceText`, `renderExplainPlainText`).

All definitions are total (zero `sorry`, zero `partial def`).

## Headline Theorems
* `causalSlice_includes_target`: the failing target step is always present in the causal slice.
* `causalSlice_subset_trace`: every non-fault step in the causal slice comes from the input trace.
* `causalSlice_monotone_len`: prepending earlier trace instructions never shrinks the causal slice
  (and increasing `--last N` never shrinks `causalSliceClipped`).
-/

namespace AIRLean.Report.ExplainCore

open Lean

/-! ## Core Trace & Slice Data Types -/

inductive SyncKind where
  | none
  | wgBarrier
  | simdBarrier
  | fence
  | atomicRmw
  | cmpxchg
  deriving Repr, BEq, DecidableEq

def SyncKind.toString : SyncKind → String
  | .none => "none"
  | .wgBarrier => "wg_barrier"
  | .simdBarrier => "simd_barrier"
  | .fence => "fence"
  | .atomicRmw => "atomicrmw"
  | .cmpxchg => "cmpxchg"

def SyncKind.ofString (s : String) : SyncKind :=
  match s.trimAscii.toString.toLower with
  | "wg_barrier" | "air.wg.barrier" | "threadgroup_barrier" | "barrier" => .wgBarrier
  | "simd_barrier" | "air.simdgroup.barrier" | "simdgroup_barrier" => .simdBarrier
  | "fence" => .fence
  | "atomicrmw" | "atomic" => .atomicRmw
  | "cmpxchg" => .cmpxchg
  | _ => .none

structure TraceStep where
  pc : Nat := 0
  line : Nat := 0
  op : String := ""
  instruction : String := ""
  defReg : Option String := none
  useRegs : List String := []
  syncKind : SyncKind := .none
  addr : Option String := none
  value : Option String := none
  src : Option String := none
  deriving Repr, BEq, DecidableEq

inductive SliceRole where
  | def_
  | store
  | sync
  | context
  | fault
  deriving Repr, BEq, DecidableEq

def SliceRole.toString : SliceRole → String
  | .def_ => "def"
  | .store => "store"
  | .sync => "sync"
  | .context => "context"
  | .fault => "fault"

structure SlicedStep where
  step : TraceStep
  role : SliceRole
  deriving Repr, BEq, DecidableEq

/-! ## SSA Register & Sync Extraction from IR Instruction Text -/

def isSsaNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$' || c == '.' || c == '-'

/-- Extract all `%reg` and `%"quoted"` SSA register names from a string. -/
def extractSsaRegs (text : String) : List String :=
  let rec takeQuoted (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | '"' :: rest => (('"' :: acc).reverse, rest)
    | c :: rest => takeQuoted (c :: acc) rest
  let rec takeIdent (acc : List Char) : List Char → List Char × List Char
    | [] => (acc.reverse, [])
    | c :: rest =>
      if isSsaNameChar c then takeIdent (c :: acc) rest
      else (acc.reverse, c :: rest)
  let rec go (fuel : Nat) (prevIdent : Bool) (cs : List Char) (acc : List String) : List String :=
    match fuel, cs with
    | 0, _ | _, [] => acc.reverse
    | fuel + 1, '%' :: '"' :: rest =>
      if prevIdent then go fuel false ('"' :: rest) acc
      else
        let (body, after) := takeQuoted ['"', '%'] rest
        go fuel false after (String.ofList body :: acc)
    | fuel + 1, '%' :: c :: rest =>
      if !prevIdent && isSsaNameChar c then
        let (body, after) := takeIdent [c, '%'] rest
        go fuel false after (String.ofList body :: acc)
      else
        go fuel false (c :: rest) acc
    | fuel + 1, c :: rest =>
      go fuel (c.isAlphanum || c == '_' || c == '.' || c == '$') rest acc
  go (text.length + 1) false text.toList []

/-- Return `(definedReg?, usedRegs)` parsed from an AIR/LLVM IR instruction string. -/
def ssaDefUses (instr : String) : Option String × List String :=
  let clean := ((instr.splitOn ";").headD "").trimAscii.toString
  if clean.isEmpty then (none, [])
  else if clean.startsWith "%" then
    match clean.splitOn "=" with
    | lhs :: rhs :: rest =>
      let l := lhs.trimAscii.toString
      if !l.contains ' ' then
        (some l, extractSsaRegs ("=".intercalate (rhs :: rest)))
      else (none, extractSsaRegs clean)
    | _ => (none, extractSsaRegs clean)
  else (none, extractSsaRegs clean)

/-- Extract SSA registers referenced in the destination pointer operand of a `store` instruction. -/
def storePtrUses (instr : String) : List String :=
  let clean := ((instr.splitOn ";").headD "").trimAscii.toString
  if !clean.startsWith "store " then []
  else
    let rec splitCommas : List Char → Nat → Bool → List Char → List String → List String
      | [], _, _, cur, acc =>
        (String.ofList cur.reverse :: acc).reverse
      | c :: cs, depth, inQ, cur, acc =>
        if c == '"' then splitCommas cs depth (!inQ) (c :: cur) acc
        else if !inQ && c == ',' && depth == 0 then
          splitCommas cs 0 false [] (String.ofList cur.reverse :: acc)
        else
          let d' :=
            if !inQ && (c == '(' || c == '{' || c == '[' || c == '<') then depth + 1
            else if !inQ && (c == ')' || c == '}' || c == ']' || c == '>') then depth - 1
            else depth
          splitCommas cs d' inQ (c :: cur) acc
    match splitCommas clean.toList 0 false [] [] with
    | _ :: ptrPart :: _ => extractSsaRegs ptrPart
    | _ => []

def detectSyncKind (instr : String) : SyncKind :=
  if instr.contains "air.wg.barrier" then .wgBarrier
  else if instr.contains "air.simdgroup.barrier" then .simdBarrier
  else if instr.contains "fence " then .fence
  else if instr.contains "atomicrmw " then .atomicRmw
  else if instr.contains "cmpxchg " then .cmpxchg
  else .none

def effectiveDefReg (st : TraceStep) : Option String :=
  match st.defReg with
  | some r => if r.isEmpty then none else some r
  | none => (ssaDefUses st.instruction).1

def effectiveUseRegs (st : TraceStep) : List String :=
  let base :=
    if !st.useRegs.isEmpty then st.useRegs
    else (ssaDefUses st.instruction).2
  match st.addr with
  | some a => if a.isEmpty || base.contains a then base else base ++ [a]
  | none => base

def effectiveSyncKind (st : TraceStep) : SyncKind :=
  match st.syncKind with
  | .none => detectSyncKind st.instruction
  | k => k

def isStoreStep (st : TraceStep) : Bool :=
  st.op == "store" || st.instruction.trimAsciiStart.toString.startsWith "store "

def effectiveStorePtrRegs (st : TraceStep) : List String :=
  let fromInstr := storePtrUses st.instruction
  match st.addr with
  | some a => if a.isEmpty || fromInstr.contains a then fromInstr else a :: fromInstr
  | none => fromInstr

/-! ## Backward Causal Slicing & `--last N` Clipping -/

def addNeeded (needed : List String) (regs : List String) : List String :=
  regs.foldl (fun acc r => if acc.contains r then acc else r :: acc) needed

def removeNeeded (needed : List String) (r : String) : List String :=
  needed.filter (· != r)

/-- Classify one trace step during the backward causal walk, returning its role and updated
`needed` register set if it belongs in the causal slice. -/
def stepUpdate (needed : List String) (st : TraceStep) : Option (SliceRole × List String) :=
  let uses := effectiveUseRegs st
  match effectiveDefReg st with
  | some lhs =>
    if needed.contains lhs then
      some (.def_, addNeeded (removeNeeded needed lhs) uses)
    else if isStoreStep st && (effectiveStorePtrRegs st).any (fun u => needed.contains u) then
      some (.store, addNeeded needed uses)
    else if effectiveSyncKind st != .none then
      some (.sync, addNeeded needed uses)
    else none
  | none =>
    if isStoreStep st && (effectiveStorePtrRegs st).any (fun u => needed.contains u) then
      some (.store, addNeeded needed uses)
    else if effectiveSyncKind st != .none then
      some (.sync, addNeeded needed uses)
    else none

theorem stepUpdate_ne_fault (needed : List String) (st : TraceStep) (role : SliceRole)
    (needed' : List String) (h : stepUpdate needed st = some (role, needed')) :
    role ≠ .fault := by
  unfold stepUpdate at h
  cases he : effectiveDefReg st with
  | none =>
    rw [he] at h; dsimp only at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · cases h
  | some lhs =>
    rw [he] at h; dsimp only at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h

/-- Walk a reversed trace, collecting causally relevant steps into `acc` (in chronological order). -/
def backwardSliceWalk :
    List TraceStep → List String → List SlicedStep → List String × List SlicedStep
  | [], needed, acc => (needed, acc)
  | st :: rest, needed, acc =>
    match stepUpdate needed st with
    | some (role, needed') => backwardSliceWalk rest needed' ({ step := st, role } :: acc)
    | none => backwardSliceWalk rest needed acc

/-- Clip a list to its last `n` elements (`--last N`). -/
def clipLast {α : Type} (n : Nat) (xs : List α) : List α :=
  xs.drop (xs.length - n)

/-- Compute the minimal backward SSA + barrier/sync causal slice from `trace` leading to
`target`, appending `{ step := target, role := .fault }` at the end. -/
def causalSlice (trace : List TraceStep) (target : TraceStep) : List SlicedStep :=
  let initNeeded := effectiveUseRegs target
  let picked := (backwardSliceWalk trace.reverse initNeeded []).2
  let pre :=
    match picked, trace.reverse with
    | [], lastStep :: _ => [{ step := lastStep, role := .context }]
    | _, _ => picked
  pre ++ [{ step := target, role := .fault }]

/-- Clip `trace` to its last `last` steps, then compute the backward causal slice. -/
def causalSliceClipped (trace : List TraceStep) (target : TraceStep) (last : Nat) :
    List SlicedStep :=
  causalSlice (clipLast last trace) target

/-! ## Headline Theorems -/

theorem backwardSliceWalk_append (xs ys : List TraceStep) (needed : List String)
    (acc : List SlicedStep) :
    backwardSliceWalk (xs ++ ys) needed acc =
      let r := backwardSliceWalk xs needed acc
      backwardSliceWalk ys r.1 r.2 := by
  induction xs generalizing needed acc with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.cons_append, backwardSliceWalk]
    cases stepUpdate needed st with
    | none => exact ih needed acc
    | some p => exact ih p.2 ({ step := st, role := p.1 } :: acc)

theorem backwardSliceWalk_len_ge (xs : List TraceStep) (needed : List String)
    (acc : List SlicedStep) :
    acc.length ≤ (backwardSliceWalk xs needed acc).2.length := by
  induction xs generalizing needed acc with
  | nil => simp [backwardSliceWalk]
  | cons st rest ih =>
    simp only [backwardSliceWalk]
    cases stepUpdate needed st with
    | none => exact ih needed acc
    | some p => exact Nat.le_trans (Nat.le_succ _) (ih p.2 ({ step := st, role := p.1 } :: acc))

theorem backwardSliceWalk_mem (xs : List TraceStep) (needed : List String)
    (acc : List SlicedStep) :
    ∀ s ∈ (backwardSliceWalk xs needed acc).2,
      s ∈ acc ∨ (s.step ∈ xs ∧ s.role ≠ .fault) := by
  induction xs generalizing needed acc with
  | nil =>
    intro s hs
    exact Or.inl hs
  | cons st rest ih =>
    intro s hs
    simp only [backwardSliceWalk] at hs
    cases hsu : stepUpdate needed st with
    | none =>
      rw [hsu] at hs
      rcases ih needed acc s hs with hacc | ⟨hstep, hrole⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨List.mem_cons_of_mem st hstep, hrole⟩
    | some p =>
      rw [hsu] at hs
      rcases ih p.2 ({ step := st, role := p.1 } :: acc) s hs with hacc | ⟨hstep, hrole⟩
      · cases List.mem_cons.mp hacc with
        | inl heq =>
          subst heq
          exact Or.inr ⟨List.mem_cons_self, stepUpdate_ne_fault needed st p.1 p.2 hsu⟩
        | inr hmem => exact Or.inl hmem
      · exact Or.inr ⟨List.mem_cons_of_mem st hstep, hrole⟩

/-- Headline theorem 1: `causalSlice` always includes the target failing instruction. -/
theorem causalSlice_includes_target (trace : List TraceStep) (target : TraceStep) :
    { step := target, role := .fault } ∈ causalSlice trace target := by
  unfold causalSlice
  simp

/-- Headline theorem 2: every non-fault step in `causalSlice` comes from the input `trace`. -/
theorem causalSlice_subset_trace (trace : List TraceStep) (target : TraceStep) :
    ∀ s ∈ causalSlice trace target, s.role ≠ .fault → s.step ∈ trace := by
  intro s hs hne
  unfold causalSlice at hs
  simp only [List.mem_append, List.mem_singleton] at hs
  rcases hs with hpre | rfl
  · cases hp : (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2 with
    | nil =>
      rw [hp] at hpre
      cases hr : trace.reverse with
      | nil =>
        rw [hr] at hpre; simp at hpre
      | cons lastStep rest =>
        rw [hr] at hpre
        simp at hpre
        subst hpre
        have hmem : lastStep ∈ trace.reverse := by rw [hr]; exact List.mem_cons_self
        exact List.mem_reverse.mp hmem
    | cons p ps =>
      rw [hp] at hpre
      have hmem : s ∈ (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2 := by
        rw [hp]; exact hpre
      rcases backwardSliceWalk_mem trace.reverse (effectiveUseRegs target) [] s hmem with
        hacc | ⟨hstep, _⟩
      · simp at hacc
      · exact List.mem_reverse.mp hstep
  · exact absurd rfl hne

/-- Headline theorem 3: extending a trace with earlier instructions (`pref ++ trace`)
never shrinks the causal slice length. -/
theorem causalSlice_monotone_len (pref trace : List TraceStep) (target : TraceStep) :
    (causalSlice trace target).length ≤ (causalSlice (pref ++ trace) target).length := by
  unfold causalSlice
  simp only [List.length_append, List.length_singleton, List.reverse_append,
    backwardSliceWalk_append]
  have hge :
      (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2.length ≤
      (backwardSliceWalk pref.reverse
        (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).1
        (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2).2.length :=
    backwardSliceWalk_len_ge pref.reverse _ _
  cases hp1 : (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2 with
  | nil =>
    cases hr1 : trace.reverse with
    | nil => simp
    | cons lastStep rest =>
      cases hp2 : (backwardSliceWalk pref.reverse
          (backwardSliceWalk (lastStep :: rest) (effectiveUseRegs target) []).1
          []).2 with
      | nil => simp
      | cons p2 ps2 => simp
  | cons p1 ps1 =>
    cases hp2 : (backwardSliceWalk pref.reverse
        (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).1
        (p1 :: ps1)).2 with
    | nil =>
      rw [hp1] at hge
      rw [hp2] at hge
      simp at hge
    | cons p2 ps2 =>
      rw [hp1] at hge
      rw [hp2] at hge
      simp at hge ⊢
      omega

/-- Corollary: increasing `--last N` never shrinks `causalSliceClipped`. -/
theorem causalSliceClipped_monotone_len (trace : List TraceStep) (target : TraceStep)
    (n m : Nat) (h : n ≤ m) :
    (causalSliceClipped trace target n).length ≤ (causalSliceClipped trace target m).length := by
  unfold causalSliceClipped clipLast
  have hk : trace.length - m ≤ trace.length - n := by omega
  have hsplit : trace.drop (trace.length - m) =
      (trace.drop (trace.length - m)).take ((trace.length - n) - (trace.length - m)) ++
      trace.drop (trace.length - n) := by
    have h1 := List.take_append_drop ((trace.length - n) - (trace.length - m))
      (trace.drop (trace.length - m))
    rw [List.drop_drop] at h1
    have hsum : (trace.length - m) + ((trace.length - n) - (trace.length - m)) =
        trace.length - n := by omega
    rw [hsum] at h1
    exact h1.symm
  rw [hsplit]
  exact causalSlice_monotone_len _ _ target

/-! ## `explain-v1` JSON & Plain-Text Formatting -/

structure FindingInfo where
  fingerprint : String := ""
  kind : String := ""
  tier : String := ""
  line : Nat := 0
  src : String := ""
  message : String := ""
  deriving Repr, BEq, DecidableEq

structure ExplainDoc where
  recording : String := ""
  seq : Int := 0
  kernel : String := ""
  airleanVersion : String := "1.2.1"
  finding : Option FindingInfo := none
  hit : Bool := true
  steps : List TraceStep := []
  target : Option TraceStep := none
  causalSliceSteps : List SlicedStep := []
  notes : List String := []
  airPath : String := ""
  deriving Repr, BEq, DecidableEq

private def optStrJson : Option String → Json
  | some s => .str s
  | none => .null

def TraceStep.toJson (s : TraceStep) : Json :=
  Json.mkObj [
    ("pc", .num s.pc),
    ("line", .num s.line),
    ("op", .str s.op),
    ("instruction", .str s.instruction),
    ("def_reg", optStrJson s.defReg),
    ("use_regs", .arr (s.useRegs.map .str).toArray),
    ("sync_kind", .str s.syncKind.toString),
    ("addr", optStrJson s.addr),
    ("value", optStrJson s.value),
    ("src", optStrJson s.src)
  ]

def SlicedStep.toJson (s : SlicedStep) : Json :=
  Json.mkObj [
    ("pc", .num s.step.pc),
    ("line", .num s.step.line),
    ("op", .str s.step.op),
    ("instruction", .str s.step.instruction),
    ("def_reg", optStrJson (effectiveDefReg s.step)),
    ("use_regs", .arr ((effectiveUseRegs s.step).map .str).toArray),
    ("sync_kind", .str (effectiveSyncKind s.step).toString),
    ("addr", optStrJson s.step.addr),
    ("value", optStrJson s.step.value),
    ("src", optStrJson s.step.src),
    ("role", .str s.role.toString)
  ]

def FindingInfo.toJson (f : FindingInfo) : Json :=
  Json.mkObj [
    ("fingerprint", .str f.fingerprint),
    ("kind", .str f.kind),
    ("tier", .str f.tier),
    ("line", .num f.line),
    ("src", .str f.src),
    ("message", .str f.message)
  ]

/-- Render `explain-v1` JSON document matching `docs/schema/explain-v1.json`. -/
def renderExplainV1Json (doc : ExplainDoc) : Json :=
  let faultJson : Json :=
    if doc.hit then
      match doc.target with
      | some t =>
        Json.mkObj [
          ("line", .num t.line),
          ("instruction", .str t.instruction),
          ("kind", .str (match doc.finding with | some f => f.kind | none => t.op)),
          ("src", optStrJson t.src)
        ]
      | none => .null
    else .null
  Json.mkObj [
    ("schema", .str "airlean-explain"),
    ("schema_version", .num 1),
    ("airlean_version", .str doc.airleanVersion),
    ("recording", .str doc.recording),
    ("seq", .num doc.seq),
    ("kernel", .str doc.kernel),
    ("finding", match doc.finding with | some f => f.toJson | none => .null),
    ("hit", .bool doc.hit),
    ("steps", .arr (doc.steps.map TraceStep.toJson).toArray),
    ("fault", faultJson),
    ("notes", .arr (doc.notes.map .str).toArray),
    ("air_path", .str doc.airPath),
    ("causal_slice", .arr (doc.causalSliceSteps.map SlicedStep.toJson).toArray)
  ]

private def padRight (width : Nat) (s : String) : String :=
  if s.length ≥ width then s
  else s ++ String.ofList (List.replicate (width - s.length) ' ')

/-- Render human-readable causal slice lines matching `explain.py::format_causal_slice`. -/
def formatCausalSliceText (sliced : List SlicedStep) (totalSteps : Nat) : List String :=
  let nonFault := (sliced.filter fun s => s.role != .fault).length
  let header :=
    s!"causal slice ({nonFault} of {totalSteps} trace instructions leading to the finding):"
  let rows := sliced.map fun s =>
    let tag := if s.role == .fault then "<- fault" else s!"[{s.role.toString}]"
    let val := match s.step.value with | some v => s!"  = {v}" | none => ""
    let src := match s.step.src with | some p => s!"  [{p}]" | none => ""
    let body := if s.step.instruction.isEmpty then s.step.op else s.step.instruction
    s!"  {padRight 8 tag} AIR line {s.step.line}: {body}{val}{src}"
  header :: rows

/-- Render complete plain-text witness explanation with causal slice. -/
def renderExplainPlainText (doc : ExplainDoc) : String :=
  let hdr := match doc.finding with
    | some f => [s!"{f.tier} {f.kind} in {doc.kernel} at AIR line {f.line}: {f.message}"]
    | none => [s!"explain {doc.kernel} (seq {doc.seq})"]
  let sliceLines :=
    if doc.causalSliceSteps.isEmpty then []
    else formatCausalSliceText doc.causalSliceSteps doc.steps.length
  let noteLines := doc.notes.map fun n => s!"note: {n}"
  let airLines := if doc.airPath.isEmpty then [] else [s!"AIR: {doc.airPath}"]
  "\n".intercalate (hdr ++ sliceLines ++ noteLines ++ airLines)

/-! ## JSON Parsing Helpers -/

private def jGet (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match jGet j k with | .str s => s | _ => d

private def jOptStr (j : Json) (k : String) : Option String :=
  match jGet j k with | .str s => some s | _ => none

private def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  match jGet j k with
  | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else d
  | _ => d

private def jStrList (j : Json) (k : String) : List String :=
  match jGet j k with
  | .arr xs => xs.toList.filterMap fun | .str s => some s | _ => none
  | _ => []

def TraceStep.fromJson (j : Json) : TraceStep :=
  let defReg := match jOptStr j "defReg" with | some s => some s | none => jOptStr j "def_reg"
  let useRegs :=
    let u1 := jStrList j "useRegs"
    if !u1.isEmpty then u1 else jStrList j "use_regs"
  let syncRaw :=
    let s1 := jStr j "syncKind"
    if !s1.isEmpty then s1 else jStr j "sync_kind"
  { pc := jNat j "pc"
    line := jNat j "line"
    op := jStr j "op"
    instruction := jStr j "instruction"
    defReg
    useRegs
    syncKind := SyncKind.ofString syncRaw
    addr := jOptStr j "addr"
    value := jOptStr j "value"
    src := jOptStr j "src" }

end AIRLean.Report.ExplainCore
