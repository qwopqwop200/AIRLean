import AIRLean.Verdict.StageA

/-!
# CONFIRMED from GPU replays of an interpreter finding, and live validation

Three CONFIRMED verdicts compare what a GPU run showed with what a finding claims. The Metal host
(`lean/ffi/metal_host.m` via `AIRLean.Native.MetalHost`) runs the GPU and provides the run's output
(validation messages, output bytes) along with the launch's bindings from the recording; the match
is decided here:

* `triage` (`analyze._validation_verdict`, `--triage`): the GPU validation replay of an
  interpreter out-of-bounds SUSPECT with exact inputs. CONFIRMED when the replay rewrote no
  data as pointers (`sure`) and a parsed report (`parseValidation`) is an invalid access
  of the same kind, in the device or constant space, about this kernel, at the claimed offset
  (from the allocation or from the binding), at which no other buffer of the launch ends (the
  report names no buffer). `clean` (the finding is dismissed, or kept with a note for a read):
  the replay ran without a report and the claimed access lies outside the whole MTLBuffer.
* `fill` (`gpucheck.neighbour_fill`): a DEFINITE access past the end of a buffer, replayed with
  the claimed bytes set to sentinel A, B, A, B. A write is observed when the claimed bytes no
  longer hold the sentinel after the first or second run, a read when the outputs differ between
  A and B while the two runs of each fill agree. Only bytes past the end of the MTLBuffer.
* `liveTier` (`live.findings`): the first report of a live run is CONFIRMED when it is an invalid
  load or store of a kernel that is not Apple code and whose name stands for one code in both
  runs (a report names its kernel only).

Proved: `triage_confirmed`, `fill_observed`, `live_confirmed` (what each CONFIRMED rests on).
-/

namespace AIRLean.Verdict

/-- A buffer of a launch as the triage reads it (`BufferBinding`). -/
structure Buf where
  index : Int
  offset : Nat
  length : Nat
  allocLength : Nat
  bufferId : String
  exact : Bool

/-- The first byte past the MTLBuffer, from its start. -/
def Buf.whole (b : Buf) : Nat := max b.allocLength (b.offset + b.length)

/-- `analyze._inputs_exact`: every bound buffer and every buffer stored pointers reach has its
bytes, and every texture (type, buffer id) is a 2D texture made from a bound buffer. -/
def inputsExact (bufs targets : List Buf) (textures : List (Nat × Option String)) : Bool :=
  bufs.all (·.exact) && targets.all (·.exact) &&
    textures.all fun (t, b) => t == 2 && b.any fun id => bufs.any (·.bufferId == id)

/-- The binding a finding's `details.alloc` names (`buffer(N)`, `re.match`). -/
def allocIndex (alloc : String) : Option Nat :=
  match (lit "buffer(" alloc.toList) with
  | some cs => match plus Char.isDigit cs with
    | some (ds, rest) => if rest.head? == some ')' then some (digitsVal ds) else none
    | none => none
  | none => none

/-- The operation of an invalid access of finding kind `kind`. -/
def wantOp (kind : String) : String := if kind == "oob-write" then "store" else "load"

/-- A validation report that shows the claimed access: the same operation, in the device or
constant space, about `kernel`, at offset `off` from the allocation or the binding `b`, and no
other buffer of the launch ends at or before it. -/
def reportMatches (want kernel : String) (off : Int) (b : Buf) (others : List Buf) (r : Report) : Bool :=
  let spaces := r.space.splitOn "/"
  r.op == want && (!spaces.isEmpty && spaces.all (fun s => s == "device" || s == "constant")) && about r kernel &&
    match r.offset with
    | some v => ((v : Int) == off || (v : Int) == off + b.offset) && !others.any fun o => v + o.offset ≥ o.whole
    | none => false

/-- Whether the validation replay can triage an out-of-bounds finding of kind `kind` (before the
replay runs): the finding names a bound device buffer, and every input of the launch is exact
(`analyze._inputs_exact`), so the replay runs on the bytes the interpreter saw. -/
def triageApplies (kind alloc : String) (bufs targets : List Buf) (textures : List (Nat × Option String)) :
    Bool :=
  (kind == "oob-read" || kind == "oob-write") && inputsExact bufs targets textures &&
    match allocIndex alloc with
    | some idx => bufs.any (·.index == (idx : Int))
    | none => false

/-- `analyze._validation_verdict`: `confirmed`, `clean` or nothing, for an interpreter
out-of-bounds finding (`kind`, `alloc`, `offset`, `bytes`, `size` of its details) and a replay
of its launch with status `status` and messages `msgs`. -/
def triage (kind alloc : String) (offset bytes size : Option Int) (kernel : String)
    (bufs targets : List Buf) (textures : List (Nat × Option String)) (status : String)
    (msgs : List String) (sure : Bool) : Option String :=
  if !(kind == "oob-read" || kind == "oob-write") then none
  else match allocIndex alloc with
  | none => none
  | some idx =>
    match bufs.find? (·.index == (idx : Int)) with
    | none => none
    | some b =>
      if !inputsExact bufs targets textures then none
      else if status == "validation" && sure then
        match offset with
        | none => none
        | some off =>
          let others := bufs.eraseIdx (bufs.findIdx (·.index == (idx : Int))) ++ targets |>.filter
            fun o => !(!o.bufferId.isEmpty && o.bufferId == b.bufferId)
          if (parseValidation msgs).any (reportMatches (wantOp kind) kernel off b others) then
            some "confirmed"
          else none
      else if status == "ok" then
        match offset, size with
        | some off, some sz =>
          let n := match bytes with | some 0 | none => 1 | some n => n
          if sz ≥ b.whole && (off < 0 || off + n > sz) then some "clean" else none
        | _, _ => none
      else none

/-- Bytes a fill run left: the claimed bytes, and the outputs compared across runs (the
binding's own bytes before the end of its MTLBuffer and every other buffer, keyed). -/
structure FillRun where
  claimed : ByteArray
  outputs : List (Int × ByteArray)

/-- Whether the neighbour fill applies: the binding's bytes are known, its MTLBuffer has no bytes
past the binding, and the claimed bytes lie past the MTLBuffer's end. -/
def fillApplies (offset nbytes length bindingOffset allocLength : Nat) (exact : Bool) : Bool :=
  exact && allocLength ≤ bindingOffset + length && length ≤ offset && nbytes != 0

/-- What the neighbour fill observed (`neighbour_fill`), `none` when it does not apply: the
claimed bytes `[offset, offset + nbytes)` from the binding start lie past the end of its
MTLBuffer (`length`; no allocation bytes past the binding), the binding's bytes are known, and
four runs (fills A, B, A, B) ran. For a write: whether a claimed byte lost its sentinel in run 1
or 2; for a read: (stable, differs). -/
def fill (write : Bool) (offset nbytes length bindingOffset allocLength : Nat) (exact : Bool)
    (sentinels : Nat × Nat) (runs : List FillRun) : Option (Bool × Bool × Bool) :=
  let same (a b : List (Int × ByteArray)) : Bool :=
    a.length == b.length && (a.zip b).all fun ((i, x), (j, y)) => i == j && x.data == y.data
  let lost (r : FillRun) (s : Nat) := r.claimed.data.any (·.toNat != s)
  if !fillApplies offset nbytes length bindingOffset allocLength exact ||
      !(decide (sentinels.1 < 256) && decide (sentinels.2 < 256) && sentinels.1 != sentinels.2) ||
      !runs.all (·.claimed.size == nbytes) then none
  else match runs with
    | [r0, r1, r2, r3] =>
      if write then some (lost r0 sentinels.1 || lost r1 sentinels.2, false, false)
      else
        let stable := same r0.outputs r2.outputs && same r1.outputs r3.outputs
        let differs := !same r0.outputs r1.outputs
        some (stable && differs, stable, differs)
    | _ => none

/-- The lines of a live report that hold its message and frames (`live.findings`): the first
line that is not a frame, then every frame. -/
def liveLines (rep : List String) : List String :=
  ((rep.filter fun s => !startsWith s "* frame #").take 1) ++ rep.filter (startsWith · "* frame #")

/-- The tier of a report of a live run (`order`: its place in the run; `apple`: the kernel is
Apple code; `codes`: the code identities the kernel name stands for in both runs). -/
def liveTier (order : Nat) (r : Report) (apple : Bool) (codes : List String) : String :=
  if order == 0 && OOB.contains (findingKind r.op) && !apple && codes.eraseDups.length == 1 then CONFIRMED
  else SUSPECT

/-! ## Theorems -/

theorem triage_confirmed {kind alloc kernel status : String} {offset bytes size : Option Int}
    {bufs targets : List Buf} {tex : List (Nat × Option String)} {msgs : List String} {sure : Bool}
    (h : triage kind alloc offset bytes size kernel bufs targets tex status msgs sure = some "confirmed") :
    (kind = "oob-read" ∨ kind = "oob-write") ∧
    inputsExact bufs targets tex = true ∧ status = "validation" ∧ sure = true ∧
      ∃ idx b off, allocIndex alloc = some idx ∧ bufs.find? (·.index == (idx : Int)) = some b ∧
        offset = some off ∧ ∃ r ∈ parseValidation msgs, r.op = wantOp kind ∧
          about r kernel = true ∧ ∃ v : Nat, r.offset = some v ∧ ((v : Int) = off ∨ (v : Int) = off + b.offset) := by
  unfold triage at h
  by_cases hk : (kind == "oob-read" || kind == "oob-write") = true
  · simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false] at h
    have hk' : kind = "oob-read" ∨ kind = "oob-write" := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hk
    cases hi : allocIndex alloc with
    | none => simp [hi] at h
    | some idx =>
      cases hb : bufs.find? (·.index == (idx : Int)) with
      | none => simp [hi, hb] at h
      | some b =>
        simp only [hi, hb] at h
        by_cases he : inputsExact bufs targets tex = true
        · by_cases hv : (status == "validation" && sure) = true
          · cases ho : offset with
            | none => simp [he, hv, ho] at h
            | some off =>
              simp only [he, hv, ho, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
              split at h
              · rename_i hit
                simp only [List.any_eq_true] at hit
                obtain ⟨r, hr, hc⟩ := hit
                simp only [reportMatches, Bool.and_eq_true, beq_iff_eq] at hc hv
                refine ⟨hk', he, hv.1, hv.2, idx, b, off, rfl, hb, rfl, r, hr, hc.1.1.1, hc.1.2, ?_⟩
                have h2 := hc.2
                revert h2
                cases r.offset with
                | none => simp
                | some v =>
                  intro h2
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h2
                  exact ⟨v, rfl, h2.1⟩
              · cases h
          · simp only [he, hv, Bool.not_true, Bool.false_eq_true, ite_false] at h
            split at h
            · split at h
              · split at h <;> simp at h
              · cases h
            · cases h
        · simp [he] at h
  · have hkf : (kind == "oob-read" || kind == "oob-write") = false := Bool.eq_false_iff.mpr hk
    simp [hkf] at h

theorem fill_observed {write : Bool} {offset nbytes length bo al : Nat} {exact : Bool}
    {s : Nat × Nat} {runs : List FillRun} {st df : Bool}
    (h : fill write offset nbytes length bo al exact s runs = some (true, st, df)) :
    exact = true ∧ al ≤ bo + length ∧ length ≤ offset ∧ runs.length = 4 ∧
      s.1 < 256 ∧ s.2 < 256 ∧ s.1 ≠ s.2 := by
  unfold fill at h
  split at h
  · cases h
  · rename_i hc
    have hfa : fillApplies offset nbytes length bo al exact = true := by
      cases hf : fillApplies offset nbytes length bo al exact
      · simp [hf] at hc
      · rfl
    have hvs : (decide (s.1 < 256) && decide (s.2 < 256) && s.1 != s.2) = true := by
      cases hv : (decide (s.1 < 256) && decide (s.2 < 256) && s.1 != s.2)
      · simp [hv] at hc
      · rfl
    simp only [fillApplies, Bool.and_eq_true, decide_eq_true_eq] at hfa
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hvs
    split at h
    · exact ⟨hfa.1.1.1, hfa.1.1.2, hfa.1.2, rfl, hvs.1.1, hvs.1.2, hvs.2⟩
    · cases h

theorem live_confirmed {order : Nat} {r : Report} {apple : Bool} {codes : List String}
    (h : liveTier order r apple codes = CONFIRMED) :
    order = 0 ∧ findingKind r.op ∈ OOB ∧ apple = false ∧ codes.eraseDups.length = 1 := by
  unfold liveTier at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true'] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  · simp [SUSPECT, CONFIRMED] at h

end AIRLean.Verdict
