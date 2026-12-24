import AIRLean.Rec.Recording
import AIRLean.Rec.Metallib
import AIRLean.Rec.DeciderCert

/-!
# Witness certificates, version 2

A certificate (`airlean/engine/verify.py`, `docs/findings.md`) names one DEFINITE finding: the launch
(the recording line by byte offset and SHA-256, process image and seq, kernel, kind, grid,
threadgroup size, source hash, library path), the AIR the interpreter ran (path and SHA-256),
every input byte range by hash with where the bytes came from, the witness threadgroups and
threads, how the interpreter filled the bytes the recording does not give (`witness.fill`), the
schedule choices (barrier-phase order and SIMD lane order: left null until the evaluator fills
them), and the claimed finding (kind, tier, AIR line, thread(s), fact).
Version 1 (no line, AIR path, byte counts, witness or schedule) stays readable.

`check` re-derives from the recording, read by `AIRLean.Rec` (not by Python), everything the
certificate states that needs no semantics: the line and its hash, the launch fields, that each
witness thread is a thread of the launch, the fact's arithmetic (an out-of-bounds access lies
outside a size the recording gives its binding; a launch-limit grid has an axis over 2^32-1
threads), the hash of every input byte range and its tensor extent, and of the AIR. A launch-limit finding of the
launch check is then verified. Every other finding goes to the `replay` hook: `airlean-check`
passes `Check/Replay.lean`'s, which re-runs the witness threadgroup of a fault finding; without
one, "cannot check: evaluator missing". Verdicts as `airlean verify`: verified (exit 0), refuted
(1: a stated fact is false), cannot check (3).
-/

namespace AIRLean.Rec.Cert
open Lean

inductive Verdict where
  | verified | refuted | cannotCheck
  deriving BEq

def Verdict.text : Verdict → String
  | .verified => "verified"
  | .refuted => "refuted"
  | .cannotCheck => "cannot check"

def Verdict.exit : Verdict → UInt32
  | .verified => 0
  | .refuted => 1
  | .cannotCheck => 3

abbrev Result := Verdict × String

def SCHEMA : String := "airlean-witness"
def DEFINITE : String := "definite"
def CONFIRMED : String := "confirmed"

/-- `Except` that stops the check with a verdict. -/
abbrev CheckM := ExceptT Result IO

def stop {α} (v : Verdict) (why : String) : CheckM α := throw (v, why)

def unchecked {α} (why : String) : CheckM α := stop .cannotCheck why

def need {α} (e : Except String α) : CheckM α :=
  match e with | .ok a => pure a | .error _ => unchecked "the certificate is malformed"

def intOf : Json → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | _ => none

def natOf (j : Json) : Option Nat := (intOf j).bind fun i => if i ≥ 0 then some i.toNat else none

def ints (j : Json) : Option (Array Int) := do
  let .arr a := j | none
  a.mapM intOf

def natsJson (a : Array Nat) : Json := .arr (a.map fun (n : Nat) => Json.num n)

/-- Pad to three axes with 1 (`verify_ref._thread_in_grid`, the former Python re-check). -/
def pad3 (a : Array Nat) : Array Nat := ((a ++ #[1, 1, 1]).extract 0 3)

/-- Why witness thread `t` = (threadgroup, thread) is not a thread of launch `d`. -/
def threadOutside (d : Dispatch) (t : Json) : Option String := Id.run do
  let some #[tgJ, tidJ] := (match t with | .arr a => some a | _ => none)
    | return some s!"witness {t.compress} is not (threadgroup, thread)"
  let (some tg, some tid) := (ints tgJ, ints tidJ)
    | return some s!"witness {t.compress} is not (threadgroup, thread)"
  if tg.size != 3 || tid.size != 3 then return some s!"witness {t.compress} is not (threadgroup, thread)"
  let tpg := pad3 d.threadgroupsPerGrid
  let tpt := pad3 d.tpt
  let grid := pad3 d.threadsPerGrid
  for k in [0:3] do
    if !(0 ≤ tg[k]! && tg[k]! < tpg[k]! && 0 ≤ tid[k]! && tid[k]! < tpt[k]!) then
      return some s!"witness thread {tidJ.compress} of threadgroup {tgJ.compress} lies outside the launch"
    if d.dispatchKind == "threads" && tg[k]! * tpt[k]! + tid[k]! ≥ grid[k]! then
      return some s!"witness thread {tidJ.compress} of threadgroup {tgJ.compress} lies past the grid"
  return none

/-- The `i` of `buffer(i)` at the start of an allocation name. -/
def bufferOf (alloc : String) : Option Nat :=
  if alloc.startsWith "buffer(" then
    let digits := ((alloc.drop 7).toString.toList.takeWhile Char.isDigit)
    if digits.isEmpty || (alloc.drop (7 + digits.length)).toString.take 1 != ")" then none
    else (String.ofList digits).toNat?
  else none

/-- Pure launch-limit arithmetic check (`factFalse` for `kind = "launch-limit"`,
`source = "launch"`): returns `none` iff the recorded launch has valid dispatch kind, positive
grid/tpt, at least one grid axis ≥ 2^32, and wrapped 32-bit threadgroup loss. -/
def launchLimitFalse (d : Dispatch) : Option String :=
  if d.dispatchKind != "threads" && d.dispatchKind != "threadgroups" then
    some s!"dispatch kind {d.dispatchKind} is not threads or threadgroups"
  else if d.grid.isEmpty || d.tpt.isEmpty || !d.grid.all (· > 0) || !d.tpt.all (· > 0) then
    some "grid and threads_per_threadgroup must be positive"
  else
    let wrap : Nat := 1 <<< 32
    let tpg := pad3 d.threadsPerGrid
    let tpt := pad3 d.tpt
    if !tpg.any (· ≥ wrap) then
      some "no axis of the grid has more than 2^32-1 threads"
    else
      let ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
      let loses := (tpg.zip tpt).any fun (n, t) =>
        n ≥ wrap && ceilDiv (n % wrap) t < ceilDiv n t
      if !loses then
        some "the recorded grid loses no threadgroups"
      else none

/-- Checks of the fact that need no semantics (`verify_ref._fact_ok`); why it is false, or none. -/
def factFalse (d : Dispatch) (f : Json) : Option String := Id.run do
  let kind := (get? f "kind").getD .null
  let fact := (get? f "fact").getD .null
  let num k := (get? fact k).bind intOf
  if (kind == .str "oob-read" || kind == .str "oob-write") &&
      get? fact "rule" != some (.str "dead-object") &&
      get? fact "rule" != some (.str "constant-write") then
    if let (some o, some n, some size) := (num "offset", num "bytes", num "size") then
      if 0 ≤ o && o + n ≤ size then
        return some s!"the access [{o}, {o + n}) lies inside size {size}"
      if let some (.str alloc) := get? fact "alloc" then
        if let some i := bufferOf alloc then
          let sizes : List (Option Int) := match d.buffer? (Int.ofNat i) with
            | some b => [some b.length, b.logicalLength, b.allocLength.map Int.ofNat,
                         b.allocLength.map (fun a => (a : Int) - b.offset)]
            | none => []
          if !sizes.contains (some size) then
            return some s!"size {size} is not a size the recording gives buffer({i})"
  if kind == .str "launch-limit" && get? f "source" == some (.str "launch") then
    if let some why := launchLimitFalse d then
      return some why
  if kind == .str "launch-limit" && get? fact "rule" == some (.str "tensor-op-scope") then
    if let (some s, some l) := (num "scope_simdgroups", num "launch_simdgroups") then
      if s == l then
        return some s!"scope_simdgroups ({s}) equals launch_simdgroups ({l})"
  return none

/-- The bindings an input list names, in `verify.input_hashes` order: buffers by index, then
pointer targets by buffer id. -/
def bindings (d : Dispatch) : Array Binding :=
  d.buffers.qsort (·.index < ·.index) ++ d.pointerTargets.qsort (·.bufferId < ·.bufferId)

def shaJson (r : Recording) (s : Option Src) (n : Option Nat) : IO (Option String) := do
  let some s := s | return none
  let b ← r.bytes s
  return some (Sha256.hex (Sha256.hash (b.extract 0 (n.getD b.size))))

/-- Pure binding-identity check for one certificate input entry against recorded binding `b`:
requires matching `index` and explicit `buffer_id`, and in v2 also requires matching `length`.
Missing fields fail closed (`false`). -/
def inputBindingOk (v2 : Bool) (x : Json) (b : Binding) : Bool :=
  match (get? x "index").bind intOf, get? x "buffer_id" with
  | some idx, some (.str bid) =>
    idx == b.index && bid == b.bufferId &&
    (!v2 || (get? x "length").bind natOf == some b.length)
  | _, _ => false

theorem inputBindingOk_sound {v2 : Bool} {x : Json} {b : Binding}
    (h : inputBindingOk v2 x b = true) :
    (get? x "index").bind intOf = some b.index ∧
    get? x "buffer_id" = some (.str b.bufferId) ∧
    (v2 = true → (get? x "length").bind natOf = some b.length) := by
  unfold inputBindingOk at h
  split at h
  · rename_i idx bid hidx hbid
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, hlen⟩ := h
    refine ⟨hidx, hbid, fun hv2 => ?_⟩
    cases hlen with
    | inl hfalse => rw [hv2] at hfalse; cases hfalse
    | inr hok => exact hok
  · cases h

/-- Pure tier-field check on `finding`: v2 requires explicit `"definite"` or `"confirmed"`;
v1 allows an absent `tier` field for backwards compatibility. -/
def tierFieldOk (v2 : Bool) (f : Json) : Bool :=
  match get? f "tier" with
  | some (.str t) => t == DEFINITE || t == CONFIRMED
  | none => !v2
  | some _ => false

theorem tierFieldOk_v2_sound {f : Json} (h : tierFieldOk true f = true) :
    get? f "tier" = some (.str DEFINITE) ∨ get? f "tier" = some (.str CONFIRMED) := by
  unfold tierFieldOk at h
  split at h
  · rename_i t ht
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact .inl ht
    · exact .inr ht
  · cases h
  · cases h

/-- Pure provenance check: every v2 certificate for a `metallib` launch must explicitly bind a
non-empty `bitcode_sha256` digest so AIR/bitcode substitution or stripped provenance fails closed. -/
def metallibBitcodeRequiredOk (v2 : Bool) (libKind : String) (cert : Json) : Bool :=
  if v2 && libKind == "metallib" then
    match get? cert "bitcode_sha256" with
    | some (.str s) => !s.isEmpty
    | _ => false
  else true

theorem metallibBitcodeRequiredOk_v2_sound {cert : Json}
    (h : metallibBitcodeRequiredOk true "metallib" cert = true) :
    ∃ s, get? cert "bitcode_sha256" = some (.str s) ∧ s.isEmpty = false := by
  unfold metallibBitcodeRequiredOk at h
  simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte] at h
  split at h
  · rename_i s hs
    exact ⟨s, hs, by simpa using h⟩
  · cases h

theorem metallibBitcodeRequiredOk_v2_missing {cert : Json}
    (h : get? cert "bitcode_sha256" = none) :
    metallibBitcodeRequiredOk true "metallib" cert = false := by
  simp [metallibBitcodeRequiredOk, h]

/-- Check one input entry against binding `b` of the recording. -/
def checkInput (r : Recording) (v2 : Bool) (x : Json) (b : Binding) : CheckM Unit := do
  let w := s!"input buffer({b.index}) {b.bufferId}"
  let _ ← need ((get? x "index").getD .null |>.getInt?)
  if !inputBindingOk v2 x b then
    unchecked "the inputs differ from the recorded bindings"
  let sha := match get? x "sha256" with | some (.str s) => some s | _ => none
  let beforeSha := match get? x "before_sha256" with | some (.str s) => some s | _ => none
  let nat? k := match get? x k with
    | some (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
    | _ => none
  match get? x "from" with
  | some (.str "chained") =>
    unchecked s!"{w}: its bytes come from stage A's chained replay, which is not in the recording"
  | some (.str "unknown") =>
    if sha.isSome then unchecked "the certificate is malformed"
    if b.data.isSome && b.valid then
      unchecked s!"{w}: the certificate marks recorded snapshot bytes as unknown"
    if v2 && b.before.isSome && b.valid then
      unchecked s!"{w}: the certificate marks recorded pre-offset bytes as unknown"
  | some (.str k@"snapshot") | some (.str k@"window") =>
    let some data := b.data | unchecked s!"{w}: the recording holds no bytes for it"
    -- inexact bytes are what the interpreter read as unknown data (the replay varies them);
    -- an unordered GPU copy too, unless the interpreter narrowed it to exact bytes (`valid`)
    if !b.valid && b.unordered.isSome && get? x "valid" != some (.bool false) then
      unchecked s!"{w}: the recording's bytes are an unordered GPU copy, which Lean does not narrow yet"
    let n := if v2 then nat? "bytes" else some data.size
    let some n := n | unchecked "the certificate is malformed"
    if n > data.size || (k == "snapshot" && n < b.length) then
      unchecked s!"{w}: the recording holds {data.size} of its bytes, not the {n} the certificate names"
    if (← shaJson r (some data) (some n)) != sha then
      unchecked s!"{w}: the bytes differ from the certificate's"
    match beforeSha, b.before with
    | some bs, some before =>
      if v2 && nat? "before_bytes" != some before.size then
        unchecked s!"{w}: the bytes before its offset differ from the certificate's"
      if (← shaJson r (some before) none) != some bs then
        unchecked s!"{w}: the bytes before its offset differ from the certificate's"
    | some _, none =>
      unchecked s!"{w}: the recording holds no bytes before its offset"
    | none, some _ =>
      if v2 then unchecked s!"{w}: the certificate omits before_sha256 for recorded pre-offset bytes"
    | none, none => pure ()
  | _ => unchecked "the certificate is malformed"

/-- Single-binding tensor extent check (`extentsDiffer`): in v2, omitting `"extent"` when the
recording records one fails closed. -/
def extentEntryDiffer (v2 : Bool) (x : Json) (b : Binding) : Option String :=
  match get? x "extent" with
  | none =>
    if v2 && b.extent.isSome then
      some s!"input buffer({b.index}): the certificate omits the recorded tensor extent"
    else none
  | some e =>
    let lean : Json := match b.extent with
      | some (lo, hi) => .arr #[.num lo, .num hi]
      | none => .null
    let src : Json := match b.extentSrc with | some s => .str s | none => .null
    if e != lean || (get? x "extent_src").getD .null != src then
      some s!"input buffer({b.index}): the tensor extent differs from the certificate's"
    else none

theorem extentEntryDiffer_v2_missing {x : Json} {b : Binding}
    (hb : b.extent.isSome = true) (hx : get? x "extent" = none) :
    (extentEntryDiffer true x b).isSome = true := by
  unfold extentEntryDiffer
  simp [hx, hb]

/-- Why the tensor extents the certificate gives its inputs (`extent`, `extent_src`) are not the
ones Lean reads from the recording, if they are not. -/
def extentsDiffer (v2 : Bool) (d : Dispatch) (inputs : Array Json) : Option String :=
  (inputs.zip (bindings d)).findSome? fun (x, b) => extentEntryDiffer v2 x b

/-- The last step for a certificate whose recording line, launch, witness, inputs and AIR all
match: (certificate, recording, launch, its raw line, AIR path). -/
abbrev Hook := Json → Recording → Dispatch → ByteArray → String → CheckM Unit

def evaluatorMissing : Hook := fun _ _ _ _ _ =>
  unchecked "evaluator missing: the recording, launch, inputs and AIR match the certificate, but Lean cannot re-run the witness threadgroups yet"

def check (cert : Json) (recArg : Option String) (replay : Hook) : CheckM Unit := do
  let version := (get? cert "schema_version").bind intOf
  if get? cert "schema" != some (.str SCHEMA) || !(version == some 1 || version == some 2) then
    unchecked s!"not a version-1 or -2 {SCHEMA} document"
  -- Decider certificates (`fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, `overflowcheck`):
  -- re-verified directly inside Lean without requiring stage-B witness replay.
  if let some (.str dec) := get? cert "decider" then
    if !dec.isEmpty then
      let (st, why) ← (DeciderCert.check cert recArg : IO _)
      let v : Verdict := match st with
        | .verified => .verified | .refuted => .refuted | .cannotCheck => .cannotCheck
      stop v why
  let v2 := version == some 2
  let c ← need ((get? cert "dispatch").getD .null |>.getObj? |>.map Json.obj)
  let f ← need ((get? cert "finding").getD .null |>.getObj? |>.map Json.obj)
  let inputs ← need ((get? cert "inputs").getD .null |>.getArr?)
  let key ← need (do
    let n k := (c.getObjValD k).getNat?
    return (← n "pid", ← n "epoch", ← n "seq"))
  if !tierFieldOk v2 f then
    unchecked "only DEFINITE and CONFIRMED findings are certified"
  let rec_ ← match recArg, get? cert "recording" with
    | some p, _ => pure p
    | none, some (.str p) => pure p
    | _, _ => unchecked "the certificate names no recording"
  unless ← System.FilePath.pathExists rec_ do unchecked s!"recording not found: {rec_}"
  let r ← (Recording.open rec_ : IO _)
  -- the launch: by line (v2) or by key (v1)
  let (raw, d) ← if v2 then do
      let line := (c.getObjValD "line")
      let ofs ← need ((line.getObjValD "offset").getNat?)
      let want ← need ((line.getObjValD "sha256").getStr?)
      let (raw, d) ← (r.dispatchAt ofs : IO _)
      if Sha256.hex (Sha256.hash raw) != want then
        unchecked "the recording's line differs from the certificate's"
      pure (raw, d)
    else do
      let found ← (r.forDispatches none fun acc _ raw d =>
        pure (if acc.isNone && d.key == key then some (raw, d) else acc) : IO _)
      match found with
      | some x => pure x
      | none => unchecked "the recording has no launch with the certificate's key"
  if d.key != key then unchecked "the recording has no launch with the certificate's key"
  let mut bad : Array String := #[]
  if c.getObjValD "kernel" != .str d.kernel then bad := bad.push "kernel"
  if c.getObjValD "kind" != .str d.dispatchKind then bad := bad.push "kind"
  if c.getObjValD "grid" != natsJson d.grid then bad := bad.push "grid"
  if c.getObjValD "tpt" != natsJson d.tpt then bad := bad.push "tpt"
  if v2 then
    let src : Json := match d.source with
      | some s => .str (Sha256.hex (Sha256.hash s.toUTF8)) | none => .null
    if c.getObjValD "source_sha256" != src then bad := bad.push "source"
    if c.getObjValD "library_path" != (match d.libraryPath with | some p => .str p | none => .null) then
      bad := bad.push "library_path"
  unless bad.isEmpty do unchecked s!"the recorded launch differs in {", ".intercalate bad.toList}"
  -- the witness
  let threads := #["thread", "other_thread"].filterMap fun k =>
    match get? f k with | none | some .null => none | some t => some t
  for t in threads do
    if let some why := threadOutside d t then stop .refuted why
  if v2 then
    let tgs ← need ((cert.getObjValD "witness").getObjValD "threadgroups" |>.getArr?)
    let named := threads.filterMap fun t => match t with | .arr a => a[0]? | _ => none
    for tg in tgs do
      if let some why := threadOutside d (.arr #[tg, .arr #[0, 0, 0]]) then stop .refuted why
    unless named.all tgs.contains do unchecked "the certificate is malformed"
  if let some why := factFalse d f then stop .refuted why
  if get? f "kind" == some (.str "launch-limit") && get? f "source" == some (.str "launch") then
    stop .verified "the grid exceeds 2^32-1 threads along an axis (no evaluator needed)"
  -- the inputs, by hash
  let bs := bindings d
  if inputs.size != bs.size then unchecked "the inputs differ from the recorded bindings"
  for (x, b) in inputs.zip bs do
    checkInput r v2 x b
  if let some why := extentsDiffer v2 d inputs then unchecked why
  -- the AIR
  let some (.str path) := get? cert "air_path" | unchecked "the certificate names no AIR file"
  let airBytes ← match ← (DeciderCert.readAirFile path : IO _) with
    | .error e => unchecked e
    | .ok bs => pure bs
  if some (.str (Sha256.hex (Sha256.hash airBytes))) != get? cert "air_sha256" then
    unchecked "the AIR differs from the certificate's"
  -- AIR provenance binding: for a metallib launch whose recording names a library path, enforce
  -- `metallibBitcodeRequiredOk` unconditionally BEFORE checking `libExists` so a v2 certificate
  -- missing `bitcode_sha256` never silently degrades to `air_sha256`-only when the metallib is
  -- absent on disk (Rec/Metallib.lean, docs/lean.md "Trust base"). When the metallib is present,
  -- bind both `bitcode_sha256` and the disassembled AIR directly to the recorded library's bitcode.
  if d.libraryKind == "metallib" then
    let wantBc := match get? cert "bitcode_sha256" with | some (.str s) => some s | _ => none
    match d.libraryPath with
    | some libPath =>
      if !metallibBitcodeRequiredOk v2 d.libraryKind cert then
        unchecked "metallib certificate omits bitcode_sha256"
      let libExists ← System.FilePath.pathExists libPath
      if libExists then
        match ← (Metallib.extractBitcode libPath d.kernel : IO _) with
        | .error e =>
          if v2 || wantBc.isSome then unchecked s!"metallib bitcode check failed: {e}"
        | .ok bc =>
          let gotBc := Sha256.hex (Sha256.hash bc)
          match wantBc with
          | some w =>
            if gotBc != w then
              unchecked "the recorded metallib's bitcode hash differs from the certificate's"
          | none =>
            if v2 then unchecked "metallib certificate omits bitcode_sha256"
          match ← (Metallib.disassembleBitcode bc : IO _) with
          | .error e =>
            unchecked s!"cannot disassemble recorded metallib bitcode: {e}"
          | .ok disasm =>
            let hDisasm := Sha256.hex (Sha256.hash (Metallib.stripModuleId disasm))
            let hAir := Sha256.hex (Sha256.hash (Metallib.stripModuleId airBytes))
            if hDisasm != hAir then
              unchecked "the AIR file does not match the recorded metallib's bitcode"
      else if wantBc.isSome then
        unchecked s!"the recorded metallib is gone: {libPath}"
    | none =>
      if wantBc.isSome then unchecked "the recording names no metallib for bitcode_sha256"
  replay cert r d raw path

/-- The verdict on a certificate; `recArg`: the recording, instead of the one it names;
`replay`: the last step (`Hook`). -/
def run (cert : Json) (recArg : Option String) (replay : Hook := evaluatorMissing) : IO Result := do
  try
    match ← (check cert recArg replay).run with
    | .ok () => return (.cannotCheck, "no verdict")
    | .error r => return r
  catch e => return (.cannotCheck, s!"the recording cannot be read: {e}")

end AIRLean.Rec.Cert
