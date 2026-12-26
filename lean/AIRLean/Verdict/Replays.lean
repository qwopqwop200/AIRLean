import AIRLean.Verdict.StageA

/-! # CONFIRMED from GPU replays of an interpreter finding, and live validation (`AIRLean.Verdict`) -/

namespace AIRLean.Verdict

structure Buf where
  index : Int
  offset : Nat
  length : Nat
  allocLength : Nat
  bufferId : String
  exact : Bool

def Buf.whole (b : Buf) : Nat := max b.allocLength (b.offset + b.length)

def inputsExact (bufs targets : List Buf) (textures : List (Nat × Option String)) : Bool :=
  bufs.all (·.exact) && targets.all (·.exact) &&
    textures.all fun (t, b) => t == 2 && b.any fun id => bufs.any (·.bufferId == id)

def allocIndex (alloc : String) : Option Nat := do
  let (ds, rest) ← lit "buffer(" alloc.toList >>= plus Char.isDigit
  guard (rest.head? == some ')'); pure (digitsVal ds)

def wantOp (kind : String) : String := if kind == "oob-write" then "store" else "load"

def reportMatches (want kernel : String) (off : Int) (b : Buf) (others : List Buf) (r : Report) : Bool :=
  let spaces := r.space.splitOn "/"
  r.op == want && (!spaces.isEmpty && spaces.all fun s => s == "device" || s == "constant") && about r kernel &&
    match r.offset with
    | some v => ((v : Int) == off || (v : Int) == off + b.offset) && !others.any fun o => v + o.offset ≥ o.whole
    | none => false

def triageApplies (kind alloc : String) (bufs targets : List Buf) (textures : List (Nat × Option String)) : Bool :=
  (kind == "oob-read" || kind == "oob-write") && inputsExact bufs targets textures &&
    (allocIndex alloc).any fun idx => bufs.any (·.index == (idx : Int))

def triage (kind alloc : String) (offset bytes size : Option Int) (kernel : String)
    (bufs targets : List Buf) (textures : List (Nat × Option String)) (status : String)
    (msgs : List String) (sure : Bool) : Option String :=
  if !(kind == "oob-read" || kind == "oob-write") then none
  else (allocIndex alloc).bind fun idx =>
    (bufs.find? (·.index == (idx : Int))).bind fun b =>
      if !inputsExact bufs targets textures then none
      else if status == "validation" && sure then
        offset.bind fun off =>
          let others := (bufs.eraseIdx (bufs.findIdx (·.index == (idx : Int))) ++ targets).filter
            fun o => !(!o.bufferId.isEmpty && o.bufferId == b.bufferId)
          if (parseValidation msgs).any (reportMatches (wantOp kind) kernel off b others) then some "confirmed" else none
      else if status == "ok" then
        match offset, size with
        | some off, some sz =>
          let n := match bytes with | some 0 | none => 1 | some n => n
          if sz ≥ b.whole && (off < 0 || off + n > sz) then some "clean" else none
        | _, _ => none
      else none

structure FillRun where
  claimed : ByteArray
  outputs : List (Int × ByteArray)

def fillApplies (offset nbytes length bindingOffset allocLength : Nat) (exact : Bool) : Bool :=
  exact && allocLength ≤ bindingOffset + length && length ≤ offset && nbytes != 0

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

def liveLines (rep : List String) : List String :=
  ((rep.filter (!startsWith · "* frame #")).take 1) ++ rep.filter (startsWith · "* frame #")

def liveTier (order : Nat) (r : Report) (apple : Bool) (codes : List String) : String :=
  if order == 0 && OOB.contains (findingKind r.op) && !apple && codes.eraseDups.length == 1 then CONFIRMED else SUSPECT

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
  split at h; · cases h
  rename_i hk
  obtain ⟨idx, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h; · cases h
  rename_i he
  split at h
  · rename_i hv
    obtain ⟨off, ho, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp +zetaHave only at h
    split at h
    · obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp ‹_›
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_true, beq_iff_eq,
        reportMatches, not_and] at hk he hv hc
      have hk' : kind = "oob-read" ∨ kind = "oob-write" := by
        cases h1 : (kind == "oob-read") <;> cases h2 : (kind == "oob-write") <;> simp_all
      have he' : inputsExact bufs targets tex = true := by cases hx : inputsExact bufs targets tex <;> simp_all
      refine ⟨hk', he', hv.1, hv.2, idx, b, off, hi, hb, ho, r, hr, hc.1.1.1, hc.1.2, ?_⟩
      cases hro : r.offset with
      | none => simp [hro] at hc
      | some v => simp only [hro, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc; exact ⟨v, rfl, hc.2.1⟩
    · cases h
  · split at h
    · split at h
      · dsimp +zetaHave only at h; split at h <;> simp at h
      · cases h
    · cases h

theorem fill_observed {write : Bool} {offset nbytes length bo al : Nat} {exact : Bool}
    {s : Nat × Nat} {runs : List FillRun} {st df : Bool}
    (h : fill write offset nbytes length bo al exact s runs = some (true, st, df)) :
    exact = true ∧ al ≤ bo + length ∧ length ≤ offset ∧ runs.length = 4 ∧
      s.1 < 256 ∧ s.2 < 256 ∧ s.1 ≠ s.2 := by
  unfold fill at h; split at h; · cases h
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
    fillApplies, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  split at h; · exact ⟨hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, rfl, hc.1.2.1.1, hc.1.2.1.2, hc.1.2.2⟩
  · cases h

theorem live_confirmed {order : Nat} {r : Report} {apple : Bool} {codes : List String}
    (h : liveTier order r apple codes = CONFIRMED) :
    order = 0 ∧ findingKind r.op ∈ OOB ∧ apple = false ∧ codes.eraseDups.length = 1 := by
  unfold liveTier at h; split at h <;> simp_all [SUSPECT, CONFIRMED]

end AIRLean.Verdict
