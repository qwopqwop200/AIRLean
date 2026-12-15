import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound

/-!
# Soundness of the finder's tiers

`Sem.Finder` makes some findings itself, outside `Monitor.mstep`: the accesses of shared memory
the scheduler answers (`sharedAcc`, `accessFnd`), accesses through null (`nullFnd?`) and raw GPU
addresses (`rawAcc`), misaligned accesses (`misFnd`), texture accesses (`texFnd`), and the
monitor's findings converted to the interpreter's (`conv`). The run keeps one finding per kind
and line (`Run.add1`, `Run.add`, `Run.addAll`). This file proves that each of these gives
DEFINITE only on the monitor's basis (an untainted path and an exact deciding shadow,
`Monitor.Basis.Holds`, which `MonitorSound.finding_definite_bits` turns into "the same in every
run"), that the run's table never makes a finding DEFINITE that no rule made DEFINITE, and that
an access `sharedAcc` refuses is out of bounds under the memory the replay uses (`Mem.access`,
`Check/Machine.lean`'s `probe`) when the finder's table of shared allocations has the memory's
sizes.

The run loop that calls these rules (`fnext`, `runTg`) is `partial` and is not proved
(docs/lean.md, "Soundness of the finder").
-/

namespace AIRLean.Sem.FinderSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow AIRLean.Sem.Rules AIRLean.Sem.Monitor
open AIRLean.Sem.Finder

/-! ## Findings the finder makes -/

/-- An out-of-bounds access of shared memory is DEFINITE only on the monitor's basis, and names
the access. -/
theorem accessFnd_definite {ctx : ThreadCtx} {kind : String} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : accessFnd ctx kind line pa a q n = .ok f) :
    f.kind = kind ∧ f.alloc = some q.alloc ∧ f.offset = q.off ∧ f.bytes = n ∧
      (f.definite = true → (Basis.access pa a).Holds) := by
  unfold accessFnd at h
  cases h
  refine ⟨rfl, rfl, rfl, rfl, fun hd => ?_⟩
  exact (Finding.access kind line pa a).sound (by simpa using hd)

/-- An access through null (or the interpreter's `WILD` address) that is not a raw GPU address
faults `nullDeref` in the replay's memory, and its finding is DEFINITE only on the monitor's
basis. -/
theorem nullFnd_definite {ctx : ThreadCtx} {kind : String} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : nullFnd? ctx kind line pa a q n = some f)
    (hraw : isRaw q = false) (m : Mem) (w : Bool) :
    m.access q n w = .error (.nullDeref w) ∧ f.alloc = some 0 ∧ f.bytes = n ∧
      (f.definite = true → (Basis.access pa a).Holds) := by
  unfold nullFnd? at h
  dsimp only at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨h0, hc⟩, -⟩ := hc
    have hlt : q.off < 2 ^ 32 := by
      simp only [isRaw, h0, beq_self_eq_true, Bool.true_and, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Int.not_le, Int.not_lt] at hraw
      unfold wild at hc
      omega
    refine ⟨access_null m q n w h0 hlt, rfl, rfl, fun hd => ?_⟩
    exact (Finding.access kind line pa a).sound (by simpa using hd)
  · cases h

/-- An access through a raw GPU address the recording does not map is never DEFINITE
(`unresolved-pointer`, `non-resident`). -/
theorem rawAcc_suspect {c : Cfg} {ctx : ThreadCtx} {w : Bool} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : rawAcc c ctx w line pa a q n = some (.inl f)) :
    f.definite = false := by
  unfold rawAcc at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- A misaligned access is DEFINITE only on an untainted path through an exact address that
holds no poison-like value, and only when some element is not at its natural alignment. -/
theorem misFnd_definite {L : Layout} {ctx : ThreadCtx} {line : Nat} {pa : Path} {a : Sh}
    {ty : Ty} {id : Nat} {off : Int} {n abase al : Nat}
    (h : (misFnd L ctx line pa a ty id off n abase al).definite = true) :
    pa.high = false ∧ a.isExact = true ∧ a.bad = none ∧
      (misFnd L ctx line pa a ty id off n abase al).elemAligned = 0 := by
  unfold misFnd at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, by simp [h4]⟩

/-- A texture access out of range is never DEFINITE (a texture fault is defined behaviour). -/
theorem texFnd_oob_suspect {ann : Std.HashSet Nat} {ft : FT} {line : Nat} {w : Bool} {k : Nat}
    {coord : Array Nat} {lod sl : Nat} {f : Fnd}
    (h : texFnd ann ft line (.oob w k coord lod sl) = .ok f) : f.definite = false := by
  unfold texFnd at h
  cases h; rfl

/-- A monitor finding converted to the interpreter's is DEFINITE only when the monitor's is
(so on its basis), except the use of a racing read's value, which is DEFINITE on an untainted
path (the race's tier is the replay's: `Check/Race.lean`). -/
theorem conv_definite {ann : Std.HashSet Nat} {ft : FT} {useLine : Nat} {useAlloc : Option Nat}
    {gep : Option Nat} {acc : Option (Ptr × Nat)} {f : Monitor.Finding} {g : Fnd}
    (h : conv ann ft useLine useAlloc gep acc f = .ok g) (hd : g.definite = true) :
    f.basis.Holds ∨
      (g.kind = "race" ∧ ∃ p s u, f.basis = .use p s u ∧ p.high = false) := by
  have hb : (f.tier == .definite) = true → f.basis.Holds := fun e => f.sound (by simpa using e)
  unfold conv at h
  repeat' split at h
  all_goals first
    | (simp only [stop, reduceCtorEq] at h; done)
    | (cases h
       first
         | exact .inl (hb hd)
         | exact .inr ⟨rfl, _, _, _, by assumption, by simpa using hd⟩)


/-! ## The run's table of findings

`Run.add1` keeps one finding per kind and line, the first witness, a DEFINITE one replacing a
SUSPECT one. Whatever a property `P` of the findings the rules make DEFINITE (it must not depend
on the count and the may-write fallback the table stamps), the table's DEFINITE findings keep
it: the table never makes a finding DEFINITE. -/

/-- `P` does not read the fields the table stamps. -/
def Stable (P : Fnd → Prop) : Prop := ∀ f c m, P f → P { f with count := c, mw := m }

/-- Every DEFINITE finding of the run's table has `P`. -/
def DefOK (P : Fnd → Prop) (r : Run) : Prop :=
  ∀ k g, r.found.get? k = some g → g.definite = true → P g

theorem Stable.count {P : Fnd → Prop} (hP : Stable P) {f : Fnd} (c : Nat) (h : P f) :
    P { f with count := c } := by
  have := hP f c f.mw h; simpa using this

theorem Stable.mw {P : Fnd → Prop} (hP : Stable P) {f : Fnd} (m : Option UInt8) (h : P f) :
    P { f with mw := m } := by
  have := hP f f.count m h; simpa using this

theorem unbenign_defOK {P : Fnd → Prop} {r : Run} (hr : DefOK P r) (line : Nat) :
    DefOK P (r.unbenign line) := by
  intro k g hk hd
  unfold Run.unbenign at hk
  split at hk
  · split at hk
    · simp only [Std.HashMap.get?_erase] at hk
      split at hk
      · cases hk
      · exact hr k g hk hd
    · exact hr k g hk hd
  · exact hr k g hk hd

/-- `Run.add1` keeps `DefOK P` when the finding it adds has `P` if DEFINITE. -/
theorem add1_defOK {P : Fnd → Prop} (hP : Stable P) {r : Run} (hr : DefOK P r) {f : Fnd}
    (hf : f.definite = true → P f) : DefOK P (r.add1 f) := by
  have hr1 : DefOK P (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) := by
    split
    · exact unbenign_defOK hr _
    · exact hr
  have hf' : ∀ l : UInt8, (if f.mw.isNone then { f with mw := some l } else f).definite = true →
      P (if f.mw.isNone then { f with mw := some l } else f) := by
    intro l; split
    · intro hd; exact hP.mw _ (hf hd)
    · exact hf
  intro k g hk hd
  unfold Run.add1 at hk
  dsimp only at hk
  generalize (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) = r1 at hk hr1
  split at hk
  · exact hr1 k g hk hd
  · have hfound : (if f.kind == "oob-write" then { r1 with oobw := true } else r1).found = r1.found ∧
        (if f.kind == "oob-write" then { r1 with oobw := true } else r1).mwLvl = r1.mwLvl := by
      split <;> exact ⟨rfl, rfl⟩
    generalize (if f.kind == "oob-write" then { r1 with oobw := true } else r1) = r2 at hk hfound
    obtain ⟨hfo, hml⟩ := hfound
    have hf2 := hf' r2.mwLvl
    generalize (if f.mw.isNone then { f with mw := some r2.mwLvl } else f) = f2 at hk hf2
    split at hk
    · next g0 hg0 =>
      simp only [Std.HashMap.get?_insert] at hk
      split at hk
      · cases hk
        split at hd
        · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          have e : (if (!g0.definite && f2.definite) = true then f2 else g0) = f2 := by
            simp [hc.1, hc.2]
          rw [e]
          exact hP.count _ (hf2 hc.2)
        · next hc =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          rw [hfo] at hg0
          exact hP.count _ (hr1 _ _ hg0 hd)
      · rw [hfo] at hk; exact hr1 k g hk hd
    · simp only [Std.HashMap.get?_insert] at hk
      split at hk
      · cases hk; exact hf2 hd
      · rw [hfo] at hk; exact hr1 k g hk hd

theorem unbenign_racy (r : Run) (line : Nat) : (r.unbenign line).racy = r.racy := by
  unfold Run.unbenign
  repeat' split
  all_goals rfl

theorem add1_racy (r : Run) (f : Fnd) : (r.add1 f).racy = r.racy := by
  unfold Run.add1
  dsimp only
  have h1 : (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r).racy =
      r.racy := by
    split
    · exact unbenign_racy _ _
    · rfl
  generalize (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) = r1 at h1 ⊢
  have h2 : (if f.kind == "oob-write" then { r1 with oobw := true } else r1).racy = r.racy := by
    split <;> exact h1
  split
  · exact h1
  · generalize (if f.kind == "oob-write" then { r1 with oobw := true } else r1) = r2 at h2 ⊢
    split <;> exact h2

theorem add_racy (r : Run) (f : Fnd) : (r.add f).racy = r.racy := by
  unfold Run.add
  repeat' split
  all_goals first | rfl | exact add1_racy _ _

/-- What the finding `f` adds when DEFINITE has `P`: itself, or for the use of a racing read's
value (`Fnd.raceUse`) the race with that use (`Run.add`). -/
def AddOK (P : Fnd → Prop) (racy : Array RaceDet.Info) (f : Fnd) : Prop :=
  (f.raceUse = none → f.definite = true → P f) ∧
  ∀ i what ul info, f.raceUse = some (i, what, ul) → racy[i]? = some info →
    f.definite = true → f.note = "" →
    P (raceFnd { info with suffix := .use what f.useAlloc ul } true)

theorem add_defOK {P : Fnd → Prop} (hP : Stable P) {r : Run} (hr : DefOK P r) {f : Fnd}
    (hf : AddOK P r.racy f) : DefOK P (r.add f) := by
  unfold Run.add
  split
  · next i what ul hu =>
    split
    · exact hr
    · split
      · next info hi =>
        apply add1_defOK hP hr
        intro hd
        simp only [raceFnd, Bool.and_eq_true] at hd
        have := hf.2 i what ul info hu hi (by simpa using hd.1) (by simpa using hd.2)
        have e : (f.definite && f.note.isEmpty) = true := by simp [hd.1, hd.2]
        rw [e]
        exact hP.mw _ this
      · exact hr
  · next hu => exact add1_defOK hP hr (hf.1 hu)

/-- An element of `Array.partition`'s second part is an element of the array. -/
theorem mem_partition_snd {α : Type} {p : α → Bool} {as : Array α} {x : α}
    (h : x ∈ (as.partition p).2) : x ∈ as := by
  unfold Array.partition at h
  simp only [Id.run, bind_pure_comp] at h
  have e : (fun (a : α) (s : Array α × Array α) =>
      (if p a = true then pure (ForInStep.yield (s.fst.push a, s.snd))
       else pure (ForInStep.yield (s.fst, s.snd.push a)) : Id _)) =
      fun a s => pure (ForInStep.yield (if p a then (s.fst.push a, s.snd) else (s.fst, s.snd.push a))) := by
    funext a s; split <;> rfl
  rw [e, Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList] at h
  simp only [Functor.map] at h
  suffices ∀ (l : List α) (s : Array α × Array α), x ∈ (l.foldl (fun s a =>
      if p a then (s.fst.push a, s.snd) else (s.fst, s.snd.push a)) s).2 → x ∈ s.2 ∨ x ∈ l by
    rcases this _ _ h with h | h
    · simp at h
    · simpa using h
  intro l
  induction l with
  | nil => intro s h; exact .inl h
  | cons a l ih =>
    intro s h
    rcases ih _ h with h | h
    · dsimp only at h
      split at h
      · exact .inl h
      · rcases Array.mem_push.1 h with h | h
        · exact .inl h
        · subst h; exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h)

/-- `Run.addAll` keeps `DefOK P`: a finding it does not add (a use of a seeded byte, a use of
uninitialised threadgroup memory held to the end of the threadgroup) adds nothing yet. -/
theorem addAll_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run} (hr : DefOK P r)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, AddOK P r.racy f)
    (h : r.addAll fs defer drop = .ok r') : DefOK P r' := by
  unfold Run.addAll at h
  simp only [Except.ok.injEq] at h
  subst h
  -- the uses of seeded bytes are taken out (`Hz.uses`)
  have hsub : ∀ f ∈ (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)).2, f ∈ fs := by
    split
    · exact fun f hf => hf
    · intro f hf
      exact mem_partition_snd hf
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr at hsub ⊢
  obtain ⟨uses, fs'⟩ := pr
  have hr1 : DefOK P (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) := by
    split
    · exact hr
    · exact hr
  have hracy : (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).racy = r.racy := by
    split <;> rfl
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at hr1 hracy
  -- the fold keeps `DefOK P` and the racy reads
  suffices ∀ (l : List Fnd), (∀ f ∈ l, f ∈ fs) → ∀ r0 : Run, DefOK P r0 → r0.racy = r.racy →
      DefOK P (l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0) ∧
      (l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0).racy = r.racy by
    intro k g hk hd
    rw [← Array.foldl_toList] at hk
    exact (this fs'.toList (fun f hf => hsub f (by simpa using hf)) r1 hr1 hracy).1 k g hk hd
  intro l
  induction l with
  | nil => intro _ r0 h0 h1; exact ⟨h0, h1⟩
  | cons f l ih =>
    intro hl r0 h0 h1
    simp only [List.foldl_cons]
    apply ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · split
      · exact h0
      · have hadd := add_defOK hP h0 (f := f) (by rw [h1]; exact hf f (hl f List.mem_cons_self))
        intro k g hk hd
        unfold Run.traced at hk
        split at hk
        · split at hk <;> exact hadd k g hk hd
        · exact hadd k g hk hd
    · split
      · exact h1
      · have := add_racy r0 f
        unfold Run.traced
        split
        · split <;> simp [this, h1]
        · simp [this, h1]

/-! ## Bounds of shared memory against the replay's memory -/

/-- `sharedAcc` gives an allocation's info exactly when the access lies within it. -/
theorem sharedAcc_eq_some (c : Cfg) (q : Ptr) (n : Nat) (i : AInfo) :
    sharedAcc c q n = some i ↔
      c.shared.get? q.alloc = some i ∧ 0 ≤ q.off ∧ q.off + n ≤ i.size := by
  unfold sharedAcc
  split
  · next j hj =>
    split
    · next hin => simp only [Option.some.injEq]; constructor
                  · rintro rfl; exact ⟨hj, hin⟩
                  · rintro ⟨e, -⟩; rw [hj] at e; exact Option.some.inj e
    · next hout => simp only [reduceCtorEq, false_iff, not_and]
                   intro e; rw [hj] at e; cases e; exact fun h1 h2 => hout ⟨h1, h2⟩
  · next hj =>
    constructor
    · intro h; cases h
    · rintro ⟨e, -⟩; rw [hj] at e; cases e

/-- The finder's table of shared allocations has the memory's sizes (the setup's: `LeanEval`
builds both from the case). -/
def SizesAgree (c : Cfg) (m : Mem) : Prop :=
  ∀ id i, c.shared.get? id = some i → ∃ a, m.get? id = some a ∧ a.live = true ∧ a.size = i.size

/-- An access of a known shared allocation that `sharedAcc` refuses is out of bounds in the
replay's memory, and one it accepts does not fault there. -/
theorem sharedAcc_replay {c : Cfg} {m : Mem} (hc : SizesAgree c m) {q : Ptr} {n : Nat}
    {i : AInfo} (hq : c.shared.get? q.alloc = some i) (w : Bool) :
    (sharedAcc c q n = none ↔ m.access q n w = .error (.oob q.alloc q.off n i.size w)) ∧
      (sharedAcc c q n = some i → ∃ k o, m.access q n w = .ok (k, o)) := by
  obtain ⟨a, ha, hl, hs⟩ := hc _ _ hq
  have hacc := access_live m q n w a ha hl
  rw [hs] at hacc
  have hspec := sharedAcc_eq_some c q n i
  constructor
  · rw [hacc]
    constructor
    · intro hn
      have : ¬(0 ≤ q.off ∧ q.off + n ≤ i.size) := fun hin =>
        by rw [(hspec.2 ⟨hq, hin⟩)] at hn; cases hn
      simp [this]
    · intro he
      split at he
      · cases he
      · next hout =>
        cases e : sharedAcc c q n with
        | none => rfl
        | some j =>
          obtain ⟨hj, hin⟩ := (sharedAcc_eq_some c q n j).1 e
          rw [hq] at hj; cases hj; exact absurd hin hout
  · intro hsome
    obtain ⟨-, hin⟩ := hspec.1 hsome
    rw [hacc]
    simp only [hin, and_self, ↓reduceIte]
    exact ⟨_, _, rfl⟩

/-! ## Stops

A thread that faults where the finder does not answer the fault itself ends the run with an
error (the launch is not taken: no finding of it is used); an interpreter stop (`stopMark`: a
call of a function outside the kernel's AIR) ends it as stopped, which `leanstageb` reports as
`unsupported`, so `monitor_covers` sends its tiers to `monitorcheck`. -/

theorem act_fault {c : Cfg} {st : GSt} {r : Run} {j : Nat} {f : Fault} {line : Nat} {s : FT}
    (h : st.ths[j]! = .fault f line s) (hf : ∀ w, f = .unsupported w → w.startsWith stopMark = false) :
    ∃ e, act c st r j = .error e := by
  unfold act
  simp only [h]
  cases f with
  | unsupported w =>
    simp only [hf w rfl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem act_stop {c : Cfg} {st : GSt} {r : Run} {j : Nat} {w : String} {line : Nat} {s : FT}
    (h : st.ths[j]! = .fault (.unsupported w) line s) (hw : w.startsWith stopMark = true) :
    ∃ st' r', act c st r j = .ok (st', r') ∧ r'.stopped.isSome ∧ r'.done = true ∧
      r'.found = r.found := by
  unfold act
  simp only [h, hw, ↓reduceIte]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

end AIRLean.Sem.FinderSound
