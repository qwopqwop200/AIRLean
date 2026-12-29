import AIRLean.JsonUtil

/-!
# Pure Lean 4 Witness-Thread Backward Causal Slice & `explain-v1` Formatter

Pure-Lean causal slicing and `explain-v1` JSON/plain-text formatting (`Cmd.ReportCmd` /
`Cmd.ExplainPerfCmd`). All definitions are total (zero `sorry`, zero `partial def`).
-/

namespace AIRLean.Report.ExplainCore

open Lean AIRLean.JsonUtil

/-! ## Core Trace & Slice Data Types -/

inductive SyncKind where
  | none | wgBarrier | simdBarrier | fence | atomicRmw | cmpxchg
  deriving Repr, BEq, DecidableEq

def SyncKind.toString : SyncKind → String
  | .none => "none" | .wgBarrier => "wg_barrier" | .simdBarrier => "simd_barrier"
  | .fence => "fence" | .atomicRmw => "atomicrmw" | .cmpxchg => "cmpxchg"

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
  | def_ | store | sync | context | fault
  deriving Repr, BEq, DecidableEq

def SliceRole.toString : SliceRole → String
  | .def_ => "def" | .store => "store" | .sync => "sync" | .context => "context" | .fault => "fault"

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
        let tail := rest.takeWhile isSsaNameChar
        go fuel false (rest.drop tail.length) (String.ofList ('%' :: c :: tail) :: acc)
      else go fuel false (c :: rest) acc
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
      if !l.contains ' ' then (some l, extractSsaRegs ("=".intercalate (rhs :: rest)))
      else (none, extractSsaRegs clean)
    | _ => (none, extractSsaRegs clean)
  else (none, extractSsaRegs clean)

/-- Extract SSA registers referenced in the destination pointer operand of a `store` instruction. -/
def storePtrUses (instr : String) : List String :=
  let clean := ((instr.splitOn ";").headD "").trimAscii.toString
  if !clean.startsWith "store " then []
  else
    let rec splitCommas : List Char → Nat → Bool → List Char → List String → List String
      | [], _, _, cur, acc => (String.ofList cur.reverse :: acc).reverse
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

private def syncInstrNeedles : List (String × SyncKind) := [
  ("air.wg.barrier", .wgBarrier), ("air.simdgroup.barrier", .simdBarrier),
  ("fence ", .fence), ("atomicrmw ", .atomicRmw), ("cmpxchg ", .cmpxchg)
]

def detectSyncKind (instr : String) : SyncKind :=
  (syncInstrNeedles.findSome? fun (pat, k) => if instr.contains pat then some k else none).getD .none

def effectiveDefReg (st : TraceStep) : Option String :=
  match st.defReg with
  | some r => if r.isEmpty then none else some r
  | none => (ssaDefUses st.instruction).1

def effectiveUseRegs (st : TraceStep) : List String :=
  let base := if !st.useRegs.isEmpty then st.useRegs else (ssaDefUses st.instruction).2
  match st.addr with
  | some a => if a.isEmpty || base.contains a then base else base ++ [a]
  | none => base

def effectiveSyncKind (st : TraceStep) : SyncKind :=
  match st.syncKind with | .none => detectSyncKind st.instruction | k => k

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
  let fallback : Option (SliceRole × List String) :=
    if isStoreStep st && (effectiveStorePtrRegs st).any (needed.contains ·) then
      some (.store, addNeeded needed uses)
    else if effectiveSyncKind st != .none then
      some (.sync, addNeeded needed uses)
    else none
  match effectiveDefReg st with
  | some lhs =>
    if needed.contains lhs then some (.def_, addNeeded (removeNeeded needed lhs) uses)
    else fallback
  | none => fallback

theorem stepUpdate_ne_fault (needed : List String) (st : TraceStep) (role : SliceRole)
    (needed' : List String) (h : stepUpdate needed st = some (role, needed')) :
    role ≠ .fault := by
  unfold stepUpdate at h
  dsimp only at h
  have hfb : ∀ {r n},
      (if isStoreStep st && (effectiveStorePtrRegs st).any (needed.contains ·) then
         some (SliceRole.store, addNeeded needed (effectiveUseRegs st))
       else if effectiveSyncKind st != .none then
         some (.sync, addNeeded needed (effectiveUseRegs st))
       else none) = some (r, n) → r ≠ .fault := by
    intro r n hf; split at hf
    · cases hf; decide
    · split at hf
      · cases hf; decide
      · cases hf
  cases he : effectiveDefReg st with
  | none => rw [he] at h; exact hfb h
  | some lhs =>
    rw [he] at h; dsimp only at h
    split at h
    · cases h; decide
    · exact hfb h

/-- Walk a reversed trace, collecting causally relevant steps into `acc` (in chronological order). -/
def backwardSliceWalk :
    List TraceStep → List String → List SlicedStep → List String × List SlicedStep
  | [], needed, acc => (needed, acc)
  | st :: rest, needed, acc =>
    match stepUpdate needed st with
    | some (role, needed') => backwardSliceWalk rest needed' ({ step := st, role } :: acc)
    | none => backwardSliceWalk rest needed acc

/-- Clip a list to its last `n` elements (`--last N`). -/
def clipLast {α : Type} (n : Nat) (xs : List α) : List α := xs.drop (xs.length - n)

/-- Compute the minimal backward SSA + barrier/sync causal slice from `trace` leading to
`target`, appending `{ step := target, role := .fault }` at the end. -/
def causalSlice (trace : List TraceStep) (target : TraceStep) : List SlicedStep :=
  let picked := (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2
  let pre := match picked, trace.reverse with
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
  | nil => exact fun _ => Or.inl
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
      · rcases List.mem_cons.mp hacc with rfl | hmem
        · exact Or.inr ⟨List.mem_cons_self, stepUpdate_ne_fault needed st p.1 p.2 hsu⟩
        · exact Or.inl hmem
      · exact Or.inr ⟨List.mem_cons_of_mem st hstep, hrole⟩

/-- Headline theorem 1: `causalSlice` always includes the target failing instruction. -/
theorem causalSlice_includes_target (trace : List TraceStep) (target : TraceStep) :
    { step := target, role := .fault } ∈ causalSlice trace target := by
  simp [causalSlice]

/-- Headline theorem 2: every non-fault step in `causalSlice` comes from the input `trace`. -/
theorem causalSlice_subset_trace (trace : List TraceStep) (target : TraceStep) :
    ∀ s ∈ causalSlice trace target, s.role ≠ .fault → s.step ∈ trace := by
  intro s hs hne
  simp only [causalSlice, List.mem_append, List.mem_singleton] at hs
  rcases hs with hpre | rfl
  · cases hp : (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2 with
    | nil =>
      rw [hp] at hpre
      cases hr : trace.reverse with
      | nil => rw [hr] at hpre; simp at hpre
      | cons lastStep rest =>
        rw [hr] at hpre; simp at hpre; subst hpre
        exact List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)
    | cons p ps =>
      rw [hp] at hpre
      have hmem : s ∈ (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2 := hp ▸ hpre
      rcases backwardSliceWalk_mem trace.reverse (effectiveUseRegs target) [] s hmem with hacc | ⟨hstep, _⟩
      · cases hacc
      · exact List.mem_reverse.mp hstep
  · exact absurd rfl hne

/-- Headline theorem 3: extending a trace with earlier instructions (`pref ++ trace`)
never shrinks the causal slice length. -/
theorem causalSlice_monotone_len (pref trace : List TraceStep) (target : TraceStep) :
    (causalSlice trace target).length ≤ (causalSlice (pref ++ trace) target).length := by
  unfold causalSlice
  simp only [List.length_append, List.length_singleton, List.reverse_append, backwardSliceWalk_append]
  have hge := backwardSliceWalk_len_ge pref.reverse
    (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).1
    (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2
  cases hp1 : (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).2 with
  | nil =>
    cases hr1 : trace.reverse with
    | nil => simp
    | cons lastStep rest =>
      cases (backwardSliceWalk pref.reverse
          (backwardSliceWalk (lastStep :: rest) (effectiveUseRegs target) []).1 []).2 <;> simp
  | cons p1 ps1 =>
    cases hp2 : (backwardSliceWalk pref.reverse
        (backwardSliceWalk trace.reverse (effectiveUseRegs target) []).1 (p1 :: ps1)).2 with
    | nil => simp [hp1, hp2] at hge
    | cons p2 ps2 => simp [hp1, hp2] at hge ⊢; omega

/-- Corollary: increasing `--last N` never shrinks `causalSliceClipped`. -/
theorem causalSliceClipped_monotone_len (trace : List TraceStep) (target : TraceStep)
    (n m : Nat) (h : n ≤ m) :
    (causalSliceClipped trace target n).length ≤ (causalSliceClipped trace target m).length := by
  unfold causalSliceClipped clipLast
  have h1 := List.take_append_drop ((trace.length - n) - (trace.length - m)) (trace.drop (trace.length - m))
  rw [List.drop_drop, show (trace.length - m) + ((trace.length - n) - (trace.length - m)) = trace.length - n by omega] at h1
  rw [← h1]
  exact causalSlice_monotone_len _ _ target

/-! ## `explain-v1` JSON & Plain-Text Formatting -/

structure FindingInfo where
  fingerprint : String := ""
  kind : String := ""
  tier : String := ""
  line : Nat := 0
  src : String := ""
  message : String := ""
  thread : Option Json := none
  otherThread : Option Json := none
  deriving Inhabited

instance : BEq FindingInfo where
  beq a b :=
    a.fingerprint == b.fingerprint && a.kind == b.kind && a.tier == b.tier &&
    a.line == b.line && a.src == b.src && a.message == b.message &&
    a.thread.map Json.compress == b.thread.map Json.compress &&
    a.otherThread.map Json.compress == b.otherThread.map Json.compress

structure ExplainDoc where
  recording : String := ""
  seq : Int := 0
  kernel : String := ""
  airleanVersion : String := "2.1.0"
  finding : Option FindingInfo := none
  hit : Bool := true
  steps : List TraceStep := []
  target : Option TraceStep := none
  causalSliceSteps : List SlicedStep := []
  notes : List String := []
  airPath : String := ""
  deriving Inhabited

instance : BEq ExplainDoc where
  beq a b :=
    a.recording == b.recording && a.seq == b.seq && a.kernel == b.kernel &&
    a.airleanVersion == b.airleanVersion && a.finding == b.finding && a.hit == b.hit &&
    a.steps == b.steps && a.target == b.target && a.causalSliceSteps == b.causalSliceSteps &&
    a.notes == b.notes && a.airPath == b.airPath

private def stepJsonFields (s : TraceStep) (eff : Bool := false) : List (String × Json) := [
  ("pc", .num s.pc), ("line", .num s.line), ("op", .str s.op), ("instruction", .str s.instruction),
  ("def_reg", jOptStr (if eff then effectiveDefReg s else s.defReg)),
  ("use_regs", jStrArr (if eff then effectiveUseRegs s else s.useRegs)),
  ("sync_kind", .str (if eff then effectiveSyncKind s else s.syncKind).toString),
  ("addr", jOptStr s.addr), ("value", jOptStr s.value), ("src", jOptStr s.src)
]

def TraceStep.toJson (s : TraceStep) : Json := Json.mkObj (stepJsonFields s)
def SlicedStep.toJson (s : SlicedStep) : Json :=
  Json.mkObj (stepJsonFields s.step true ++ [("role", .str s.role.toString)])

def FindingInfo.toJson (f : FindingInfo) : Json :=
  Json.mkObj [("fingerprint", .str f.fingerprint), ("kind", .str f.kind), ("tier", .str f.tier),
              ("line", .num f.line), ("src", .str f.src), ("message", .str f.message),
              ("thread", f.thread.getD .null), ("other_thread", f.otherThread.getD .null)]

/-- Render `explain-v1` JSON document matching `docs/schema/explain-v1.json`. -/
def renderExplainV1Json (doc : ExplainDoc) : Json :=
  let faultJson : Json :=
    if doc.hit then
      jOpt (fun t => Json.mkObj [
        ("line", .num t.line), ("instruction", .str t.instruction),
        ("kind", .str (doc.finding.elim t.op FindingInfo.kind)), ("src", jOptStr t.src)
      ]) doc.target
    else .null
  Json.mkObj [
    ("schema", .str "airlean-explain"), ("schema_version", .num 1),
    ("airlean_version", .str doc.airleanVersion), ("recording", .str doc.recording),
    ("seq", .num doc.seq), ("kernel", .str doc.kernel),
    ("finding", jOpt FindingInfo.toJson doc.finding), ("hit", .bool doc.hit),
    ("steps", .arr (doc.steps.map TraceStep.toJson).toArray), ("fault", faultJson),
    ("partner", .null), ("advisory_patch", .null),
    ("notes", jStrArr doc.notes), ("air_path", .str doc.airPath),
    ("causal_slice", .arr (doc.causalSliceSteps.map SlicedStep.toJson).toArray)
  ]

private def padRight (width : Nat) (s : String) : String :=
  if s.length ≥ width then s else s ++ String.ofList (List.replicate (width - s.length) ' ')

/-- Render human-readable causal slice lines (`Cmd.ExplainPerfCmd`). -/
def formatCausalSliceText (sliced : List SlicedStep) (totalSteps : Nat) : List String :=
  let nonFault := (sliced.filter (·.role != .fault)).length
  let header := s!"causal slice ({nonFault} of {totalSteps} trace instructions leading to the finding):"
  header :: sliced.map fun s =>
    let tag := if s.role == .fault then "<- fault" else s!"[{s.role.toString}]"
    let val := s.step.value.elim "" (s!"  = " ++ ·)
    let src := s.step.src.elim "" (fun p => s!"  [{p}]")
    let body := if s.step.instruction.isEmpty then s.step.op else s.step.instruction
    s!"  {padRight 8 tag} AIR line {s.step.line}: {body}{val}{src}"

/-- Render complete plain-text witness explanation with causal slice. -/
def renderExplainPlainText (doc : ExplainDoc) : String :=
  let hdr := [doc.finding.elim s!"explain {doc.kernel} (seq {doc.seq})"
    fun f => s!"{f.tier} {f.kind} in {doc.kernel} at AIR line {f.line}: {f.message}"]
  let sliceLines := if doc.causalSliceSteps.isEmpty then [] else formatCausalSliceText doc.causalSliceSteps doc.steps.length
  let airLines := if doc.airPath.isEmpty then [] else [s!"AIR: {doc.airPath}"]
  "\n".intercalate (hdr ++ sliceLines ++ doc.notes.map ("note: " ++ ·) ++ airLines)

/-! ## JSON Parsing -/

def TraceStep.fromJson (j : Json) : TraceStep :=
  let u1 := jStrList j "useRegs"
  { pc := jNat j "pc", line := jNat j "line", op := jStr j "op",
    instruction := jStr j "instruction",
    defReg := jStr? j "defReg" <|> jStr? j "def_reg",
    useRegs := if !u1.isEmpty then u1 else jStrList j "use_regs",
    syncKind := SyncKind.ofString ((jStrNE? j "syncKind").getD (jStr j "sync_kind")),
    addr := jStr? j "addr", value := jStr? j "value", src := jStr? j "src" }

end AIRLean.Report.ExplainCore
