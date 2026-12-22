import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.MemShadowSound
import AIRLean.Sem.FinderSoundFnext

/-!
# Soundness of the finder's tiers, access sets, and run loop

`Sem.Finder` makes some findings itself, outside `Monitor.mstep`: the accesses of shared memory
the scheduler answers (`sharedAcc`, `accessFnd`), accesses through null (`nullFnd?`) and raw GPU
addresses (`rawAcc`), misaligned accesses (`misFnd`), texture accesses (`texFnd`), and the
monitor's findings converted to the interpreter's (`conv`). The run keeps one finding per kind
and line (`Run.add1`, `Run.add`, `Run.addAll`), records access-set masks (`Run.hzRec`,
`Run.access`), flushes write/write races (`Run.flush`), finalizes deferred threadgroup
uninitialised-read findings (`Run.finalize`), checks barriers (`barrierCheck`), and steps the
threadgroup scheduler (`runTgStep`).

This file proves:
- Each finding rule gives DEFINITE only on the monitor's basis (`Monitor.Basis.Holds`).
- The run's table and deferred queue never make a finding DEFINITE that no rule made DEFINITE
  (`add1_defOK`, `add_defOK`, `addAll_defOK`, `flush_defOK`, `finalize_defOK`,
  `barrierCheck_defOK`, `simdBarCheck_defOK`).
- Every tensor port operation (`tport_defOK`, `tport_hz_mono`), single-thread tensor step
  (`tensorStep_defOK`, `tensorStep_hz_mono`), and collective tensor run (`tensorRun_defOK`,
  `tensorRun_hz_mono`) preserves both `DefOK` / `PendingFndOK` / `ThsOK` and `HzValid` / `HzMono`
  via the free-monad induction lemmas in `Sem.Tensor` (`anyCall_preserves`, `runConv_preserves`,
  `runMatmul_preserves`).
- An access `sharedAcc` refuses is out of bounds under the replay's memory (`sharedAcc_replay`).
- Access-set recording (`Run.hzRec`, `Run.access`) sets the exact/tainted bits on the accessed
  range, never clears bits or modifies outside the range/key, sets bit `1` only for exact
  accesses, and is monotone across every `runTgStep` (`hzRec_sets`, `hzRec_mono`,
  `hzRec_exact_bit`, `access_hzRec`, `runTgStep_hz_mono`).

The per-thread inner loop (`fnext` via `fnextFuel`, proved in `Sem.FinderSoundFnext.fnext_resOK`)
and threadgroup loop (`runTg` via `runTgFuel`) are total by structural recursion on fuel;
`runTg_defOK` and `runTg_hz_mono` lift the single-step invariants across the entire threadgroup run
by induction on fuel with zero external hypotheses on `fnext` or `Tensor` (`hfnext`, `htensStep`,
and `htensRun` are all discharged).
-/

namespace AIRLean.Sem.FinderSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow AIRLean.Sem.Rules AIRLean.Sem.Monitor
open AIRLean.Sem.Group (Loc SIMD sgLanes bestSite collLanes)
open AIRLean.Sem.Finder
open AIRLean.Sem.MemShadowSound (byteAt_fillBytes byteAt_setBytes size_fillBytes size_setBytes)
open AIRLean.Sem.FinderSoundFnext

attribute [local irreducible] AIRLean.Sem.Finder.fnext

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
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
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

/-- A texture race finding is DEFINITE only when emitted with `exact = true` (untainted
coordinates/paths, exact texel match, and differing bytes for write/write) and carries rule
`"race-texture"`. -/
theorem texFnd_race_definite {ann : Std.HashSet Nat} {ft : FT} {line : Nat} {w ow : Bool} {k : Nat}
    {coord : Array Nat} {lod sl : Nat} {otg olid : Dim3} {oline : Nat} {exact : Bool} {f : Fnd}
    (h : texFnd ann ft line (.race w ow k coord lod sl otg olid oline exact) = .ok f)
    (hd : f.definite = true) :
    exact = true ∧ f.rule = "race-texture" ∧ f.kind = "race" := by
  unfold texFnd at h
  cases h
  exact ⟨hd, rfl, rfl⟩

/-- A monitor finding converted to the interpreter's is DEFINITE only when the monitor's is
(so on its basis), except the use of an untainted racing read's value, which is DEFINITE on an
untainted path (the race's tier is the replay's: `Check/Race.lean`). -/
theorem conv_definite {ann : Std.HashSet Nat} {ft : FT} {useLine : Nat} {useAlloc : Option Nat}
    {gep : Option Nat} {acc : Option (Ptr × Nat)} {f : Monitor.Finding} {g : Fnd}
    (h : conv ann ft useLine useAlloc gep acc f = .ok g) (hd : g.definite = true) :
    f.basis.Holds ∨
      (g.kind = "race" ∧ ∃ p s u b, f.basis = .use p s u ∧ s.bad = some b ∧
        p.high = false ∧ b.taint = false) := by
  have hb : (f.tier == .definite) = true → f.basis.Holds := fun e => f.sound (by simpa using e)
  unfold conv at h
  repeat' split at h
  all_goals first
    | (simp only [stop, reduceCtorEq] at h; done)
    | (cases h
       first
         | exact .inl (hb hd)
         | (dsimp only at hd
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
            exact .inr ⟨rfl, _, _, _, _, by assumption, by assumption, hd.1, hd.2⟩))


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
call of a function outside the kernel's AIR) ends it as stopped, which `airlean.lean.stageb` reports as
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

/-! ## Access sets (`Run.hzRec`, `Run.access`) -/

/-- Byte `j` of access-set mask `k = (alloc, kind)` (0 if the mask has not been allocated yet). -/
def hzByte (hz : Hz) (k : Nat × Nat) (j : Nat) : UInt8 :=
  match hz.masks.get? k with
  | some m => byteAt m j
  | none => 0

/-- Access-set kind code: 2 for atomic, 1 for write, 0 for read. -/
def hzKind (write atomic : Bool) : Nat :=
  if atomic then 2 else if write then 1 else 0

/-- Access-set bit: 2 for tainted, 1 for exact. -/
def hzBit (taint : Bool) : UInt8 :=
  if taint then 2 else 1

/-- Direct mask mode (`hz.log = none`) with all tracked sizes and existing masks below `USize.size`,
and existing masks matching their tracked allocation sizes. -/
def HzValid (hz : Hz) : Prop :=
  hz.log = none ∧
  (∀ id sz, hz.track.get? id = some sz → sz < USize.size) ∧
  (∀ k m, hz.masks.get? k = some m → m.size < USize.size) ∧
  (∀ id kind sz m, hz.track.get? id = some sz → hz.masks.get? (id, kind) = some m → m.size = sz)

/-- Monotonicity of access-set masks in direct mask mode: every bit set in `h1.masks` stays set
in `h2.masks`, and `track` and `log = none` are preserved. -/
def HzMono (h1 h2 : Hz) : Prop :=
  h1.log = none ∧ h2.log = none ∧ h2.track = h1.track ∧
  ∀ k j, (hzByte h1 k j &&& hzByte h2 k j) = hzByte h1 k j

private theorem uint8_and_self (a : UInt8) : a &&& a = a := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> rfl

private theorem uint8_and_assoc (a b c : UInt8) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, Bool.and_assoc]

private theorem uint8_and_ff (a : UInt8) : a &&& 0xFF = a := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt8.toBitVec_and, BitVec.getLsbD_and]
  have hff : (0xFF : UInt8).toBitVec.getLsbD i = true := by
    have : (0xFF : UInt8).toBitVec = BitVec.allOnes 8 := rfl
    rw [this, BitVec.getLsbD_allOnes]
    exact decide_eq_true hi
  rw [hff, Bool.and_true]

private theorem uint8_and_or_self (a b : UInt8) : a &&& (a ||| b) = a := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem uint8_or_and_right (a b : UInt8) : (a ||| b) &&& b = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem uint8_or_two_and_one (a : UInt8) : (a ||| 2) &&& 1 = a &&& 1 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a.toBitVec.getLsbD _ <;> decide

theorem HzMono.refl {h : Hz} (hl : h.log = none) : HzMono h h :=
  ⟨hl, hl, rfl, fun k j => uint8_and_self _⟩

theorem HzMono.trans {h1 h2 h3 : Hz} (h12 : HzMono h1 h2) (h23 : HzMono h2 h3) : HzMono h1 h3 := by
  refine ⟨h12.1, h23.2.1, h23.2.2.1.trans h12.2.2.1, fun k j => ?_⟩
  have a := h12.2.2.2 k j
  have b := h23.2.2.2 k j
  calc hzByte h1 k j &&& hzByte h3 k j
      = (hzByte h1 k j &&& hzByte h2 k j) &&& hzByte h3 k j := by rw [a]
    _ = hzByte h1 k j &&& (hzByte h2 k j &&& hzByte h3 k j) := uint8_and_assoc _ _ _
    _ = hzByte h1 k j &&& hzByte h2 k j := by rw [b]
    _ = hzByte h1 k j := a

private theorem hzValid_of_fields {h1 h2 : Hz} (hv : HzValid h1)
    (hm : h2.masks = h1.masks) (ht : h2.track = h1.track) (hl : h2.log = h1.log) :
    HzValid h2 := by
  refine ⟨hl.trans hv.1, ?_, ?_, ?_⟩
  · rw [ht]; exact hv.2.1
  · rw [hm]; exact hv.2.2.1
  · rw [ht, hm]; exact hv.2.2.2

private theorem hzMono_of_fields {h1 h2 : Hz} (hl1 : h1.log = none)
    (hm : h2.masks = h1.masks) (ht : h2.track = h1.track) (hl : h2.log = h1.log) :
    HzMono h1 h2 := by
  refine ⟨hl1, hl.trans hl1, ht, fun k j => ?_⟩
  have hbyte : hzByte h2 k j = hzByte h1 k j := by simp only [hzByte, hm]
  rw [hbyte, uint8_and_self]

private theorem map_get?_insert_erase {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (ms : Std.HashMap α β) (key k : α) (v : β) :
    ((ms.erase key).insert key v).get? k = if key == k then some v else ms.get? k := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase]
  cases h : (key == k) <;> simp [h]

theorem hzRec_valid {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat) (write atomic taint : Bool) :
    HzValid (r.hzRec l n write atomic taint).hz := by
  unfold Run.hzRec
  cases htrk : r.hz.track.get? l.alloc with
  | none => exact hv
  | some size =>
    dsimp only
    split
    · exact hv
    · simp only [hv.1]
      let key := (l.alloc, if atomic then 2 else if write then 1 else 0)
      let bit : UInt8 := if taint then 2 else 1
      let m0 := (r.hz.masks.get? key).getD (Shadow.fillBytes 0 size)
      have hm0_sz : m0.size = size := by
        dsimp only [m0]
        cases hcur : r.hz.masks.get? key with
        | none => exact size_fillBytes 0 size
        | some cur => exact hv.2.2.2 l.alloc _ size cur htrk hcur
      have hm0_lt : m0.size < USize.size := by rw [hm0_sz]; exact hv.2.1 l.alloc size htrk
      have hm'_sz : (Shadow.setBytes m0 l.off (l.off + n) 0xFF bit).size = size := by
        rw [size_setBytes m0 l.off (l.off + n) 0xFF bit hm0_lt, hm0_sz]
      refine ⟨rfl, hv.2.1, ?_, ?_⟩
      · intro k m hm
        rw [map_get?_insert_erase] at hm
        cases heq : ((l.alloc, if atomic then 2 else if write then 1 else 0) == k) with
        | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          rw [hm'_sz]; exact hv.2.1 l.alloc size htrk
        | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hm
          exact hv.2.2.1 k m hm
      · intro id kind sz m htid hm
        rw [map_get?_insert_erase] at hm
        cases heq : ((l.alloc, if atomic then 2 else if write then 1 else 0) == (id, kind)) with
        | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          have hpair := eq_of_beq heq
          have hid : l.alloc = id := congrArg Prod.fst hpair
          subst hid
          rw [htrk] at htid
          injection htid with hsz
          rw [hm'_sz, hsz]
        | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hm
          exact hv.2.2.2 id kind sz m htid hm

/-- For a tracked allocation in direct mask mode (`r.hz.log = none`), `Run.hzRec` sets bit `1`
(`taint = false`) or bit `2` (`taint = true`) at every byte `j ∈ [l.off, min (l.off + n) size)`. -/
theorem hzRec_sets {r : Run} {l : Loc} {n size : Nat} {write atomic taint : Bool}
    (hv : HzValid r.hz) (htrk : r.hz.track.get? l.alloc = some size) (hn : 0 < n)
    (hview : !(l.space == 2 && r.viewHolders.contains l.alloc) = true) :
    ∀ j, l.off ≤ j → j < min (l.off + n) size →
      (hzByte (r.hzRec l n write atomic taint).hz (l.alloc, hzKind write atomic) j &&& hzBit taint) =
        hzBit taint := by
  intro j hlo hhi
  unfold Run.hzRec
  rw [htrk]
  dsimp only
  have hcond : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) = false := by
    have hn0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
    have hv0 : (l.space == 2 && r.viewHolders.contains l.alloc) = false := by
      cases hc : (l.space == 2 && r.viewHolders.contains l.alloc) <;> simp_all
    simp [hn0, hv0]
  rw [ite_eq_right (by simp [hcond]), hv.1]
  dsimp only
  let key := (l.alloc, hzKind write atomic)
  let bit := hzBit taint
  let m0 := (r.hz.masks.get? key).getD (Shadow.fillBytes 0 size)
  have hm0_sz : m0.size = size := by
    dsimp only [m0]
    cases hcur : r.hz.masks.get? key with
    | none => exact size_fillBytes 0 size
    | some cur => exact hv.2.2.2 l.alloc _ size cur htrk hcur
  have hm0_lt : m0.size < USize.size := by rw [hm0_sz]; exact hv.2.1 l.alloc size htrk
  have hget : (((r.hz.masks.erase key).insert key (Shadow.setBytes m0 l.off (l.off + n) 0xFF bit)).get? key) =
      some (Shadow.setBytes m0 l.off (l.off + n) 0xFF bit) := by
    rw [map_get?_insert_erase]; simp
  change (hzByte { r.hz with masks := (r.hz.masks.erase key).insert key (Shadow.setBytes m0 l.off (l.off + n) 0xFF bit) } key j &&& bit) = bit
  simp only [hzByte, hget]
  rw [byteAt_setBytes m0 l.off (l.off + n) 0xFF bit j hm0_lt, hm0_sz]
  rw [ite_eq_left ⟨hlo, hhi⟩, uint8_and_ff, uint8_or_and_right]

/-- `Run.hzRec` is monotone on `Hz.masks` (never clears any recorded bit) and leaves every other
key and every byte outside `[l.off, l.off + n)` unchanged. -/
theorem hzRec_mono {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat) (write atomic taint : Bool) :
    HzMono r.hz (r.hzRec l n write atomic taint).hz ∧
    (∀ k j, k ≠ (l.alloc, hzKind write atomic) →
      hzByte (r.hzRec l n write atomic taint).hz k j = hzByte r.hz k j) ∧
    (∀ j, ¬(l.off ≤ j ∧ j < l.off + n) →
      hzByte (r.hzRec l n write atomic taint).hz (l.alloc, hzKind write atomic) j =
        hzByte r.hz (l.alloc, hzKind write atomic) j) := by
  unfold Run.hzRec
  cases htrk : r.hz.track.get? l.alloc with
  | none => exact ⟨HzMono.refl hv.1, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | some size =>
    dsimp only
    split
    · exact ⟨HzMono.refl hv.1, fun _ _ _ => rfl, fun _ _ => rfl⟩
    · simp only [hv.1]
      let key := (l.alloc, hzKind write atomic)
      let bit := hzBit taint
      let m0 := (r.hz.masks.get? key).getD (Shadow.fillBytes 0 size)
      have hm0_sz : m0.size = size := by
        dsimp only [m0]
        cases hcur : r.hz.masks.get? key with
        | none => exact size_fillBytes 0 size
        | some cur => exact hv.2.2.2 l.alloc _ size cur htrk hcur
      have hm0_lt : m0.size < USize.size := by rw [hm0_sz]; exact hv.2.1 l.alloc size htrk
      have hm0_byte : ∀ j, byteAt m0 j = hzByte r.hz key j := by
        intro j; dsimp only [m0, hzByte]
        cases hcur : r.hz.masks.get? key with
        | none => simp [byteAt_fillBytes]
        | some cur => rfl
      let hz' : Hz := { track := r.hz.track, masks := (r.hz.masks.erase key).insert key (Shadow.setBytes m0 l.off (l.off + n) 0xFF bit), seeded := r.hz.seeded, uses := r.hz.uses, log := none }
      change HzMono r.hz hz' ∧
        (∀ k j, k ≠ key → hzByte hz' k j = hzByte r.hz k j) ∧
        (∀ j, ¬(l.off ≤ j ∧ j < l.off + n) → hzByte hz' key j = hzByte r.hz key j)
      have hbyte_ne : ∀ k j, k ≠ key → hzByte hz' k j = hzByte r.hz k j := by
        intro k j hne
        simp only [hzByte, hz', map_get?_insert_erase]
        have : (key == k) = false := beq_false_of_ne (Ne.symm hne)
        rw [this]; rfl
      have hbyte_eq : ∀ j, hzByte hz' key j =
          if l.off ≤ j ∧ j < min (l.off + n) size then hzByte r.hz key j ||| bit else hzByte r.hz key j := by
        intro j
        simp only [hzByte, hz', map_get?_insert_erase, beq_self_eq_true, ↓reduceIte]
        rw [byteAt_setBytes m0 l.off (l.off + n) 0xFF bit j hm0_lt, hm0_sz, hm0_byte j, uint8_and_ff]
        by_cases hc : l.off ≤ j ∧ j < min (l.off + n) size <;> simp [hc, hzByte]
      refine ⟨⟨hv.1, rfl, rfl, fun k j => ?_⟩, hbyte_ne, ?_⟩
      · by_cases hk : k = key
        · subst hk; rw [hbyte_eq j]
          split
          · exact uint8_and_or_self _ _
          · exact uint8_and_self _
        · rw [hbyte_ne k j hk, uint8_and_self]
      · intro j hout
        rw [hbyte_eq j]
        have hnot : ¬(l.off ≤ j ∧ j < min (l.off + n) size) := by
          intro ⟨h1, h2⟩; exact hout ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)⟩
        rw [ite_eq_right (fun hc => absurd hc hnot)]

/-- Bit `1` (exact access) is set at `(k, j)` after `Run.hzRec` only if it was already set before,
or the call itself was exact (`taint = false`) on key `k` covering byte `j`. -/
theorem hzRec_exact_bit {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat)
    (write atomic taint : Bool) (k : Nat × Nat) (j : Nat)
    (h1 : (hzByte (r.hzRec l n write atomic taint).hz k j &&& 1) ≠ 0) :
    (hzByte r.hz k j &&& 1) ≠ 0 ∨
      (taint = false ∧ k = (l.alloc, hzKind write atomic) ∧ l.off ≤ j ∧ j < l.off + n) := by
  by_cases hprev : (hzByte r.hz k j &&& 1) ≠ 0
  · exact .inl hprev
  · right
    have hmono := hzRec_mono hv l n write atomic taint
    by_cases hk : k = (l.alloc, hzKind write atomic)
    · subst hk
      by_cases hin : l.off ≤ j ∧ j < l.off + n
      · cases ht : taint with
        | false => exact ⟨rfl, rfl, hin.1, hin.2⟩
        | true =>
          exfalso
          -- With `taint = true`, `hzRec` only ORs bit `2`, which cannot change bit `1`.
          unfold Run.hzRec at h1
          cases htrk : r.hz.track.get? l.alloc with
          | none => simp only [htrk] at h1; exact hprev h1
          | some size =>
            simp only [htrk] at h1
            split at h1
            · exact hprev h1
            · simp only [hv.1, ht] at h1
              let key := (l.alloc, hzKind write atomic)
              let m0 := (r.hz.masks.get? key).getD (Shadow.fillBytes 0 size)
              have hm0_sz : m0.size = size := by
                dsimp only [m0]
                cases hcur : r.hz.masks.get? key with
                | none => exact size_fillBytes 0 size
                | some cur => exact hv.2.2.2 l.alloc _ size cur htrk hcur
              have hm0_lt : m0.size < USize.size := by rw [hm0_sz]; exact hv.2.1 l.alloc size htrk
              have hm0_byte : byteAt m0 j = hzByte r.hz key j := by
                dsimp only [m0, hzByte]
                cases hcur : r.hz.masks.get? key with
                | none => simp [byteAt_fillBytes]
                | some cur => rfl
              have hget : (((r.hz.masks.erase key).insert key (Shadow.setBytes m0 l.off (l.off + n) 0xFF 2)).get? key) =
                  some (Shadow.setBytes m0 l.off (l.off + n) 0xFF 2) := by
                rw [map_get?_insert_erase]; simp
              change (hzByte { r.hz with masks := (r.hz.masks.erase key).insert key (Shadow.setBytes m0 l.off (l.off + n) 0xFF 2) } key j &&& 1) ≠ 0 at h1
              simp only [hzByte, hget] at h1
              rw [byteAt_setBytes m0 l.off (l.off + n) 0xFF 2 j hm0_lt, hm0_byte, uint8_and_ff] at h1
              split at h1
              · rw [uint8_or_two_and_one] at h1; exact hprev h1
              · exact hprev h1
      · rw [hmono.2.2 j hin] at h1; exact absurd h1 hprev
    · rw [hmono.2.1 k j hk] at h1; exact absurd h1 hprev

private theorem addAll_hz_fields {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold Run.addAll at h
  simp only [Except.ok.injEq] at h
  subst h
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr
  obtain ⟨uses, fs'⟩ := pr
  have h1 : (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).hz.masks = r.hz.masks ∧
      (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).hz.track = r.hz.track ∧
      (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).hz.log = r.hz.log := by
    split <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at h1 ⊢
  suffices ∀ (l : List Fnd) (r0 : Run),
      (l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0).hz = r0.hz by
    have hf := this fs'.toList r1
    change (fs'.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r1).hz.masks = r.hz.masks ∧ _
    rw [← Array.foldl_toList, hf]
    exact h1
  intro l
  induction l with
  | nil => intro r0; rfl
  | cons f l ih =>
    intro r0
    simp only [List.foldl_cons]
    rw [ih]
    have htr : ∀ (rx : Run), (rx.traced f drop).hz = rx.hz := by
      intro rx; unfold Run.traced
      cases rx.tr with
      | none => rfl
      | some w => dsimp only; split <;> rfl
    have hunb : ∀ (rx : Run) (ln : Nat), (rx.unbenign ln).hz = rx.hz := by
      intro rx ln; unfold Run.unbenign
      cases rx.found.get? ("race", ln) with
      | none => rfl
      | some g => dsimp only; split <;> rfl
    have hadd1 : ∀ (rx : Run) (fx : Fnd), (rx.add1 fx).hz = rx.hz := by
      intro rx fx; unfold Run.add1; dsimp only
      have ha : (if fx.kind == "race" && !(fx.race.any (·.benign)) then rx.unbenign fx.line else rx).hz = rx.hz := by
        split
        · exact hunb _ _
        · rfl
      generalize (if fx.kind == "race" && !(fx.race.any (·.benign)) then rx.unbenign fx.line else rx) = r2 at ha ⊢
      split
      · exact ha
      · have hb : (if fx.kind == "oob-write" then { r2 with oobw := true } else r2).hz = rx.hz := by
          split <;> exact ha
        generalize (if fx.kind == "oob-write" then { r2 with oobw := true } else r2) = r3 at hb ⊢
        split <;> exact hb
    have hadd : ∀ (rx : Run) (fx : Fnd), (rx.add fx).hz = rx.hz := by
      intro rx fx; unfold Run.add
      cases fx.raceUse with
      | none => exact hadd1 _ _
      | some ru =>
        dsimp only
        split
        · rfl
        · cases rx.racy[ru.1]? with
          | none => rfl
          | some _ => exact hadd1 _ _
    split
    · rfl
    · rw [htr, hadd]

private theorem if_err_ok {α β : Type} {c : Bool} {e : α} {k : Except α β} {v : β}
    (h : (if c = true then Except.error e else k) = Except.ok v) : k = Except.ok v := by
  cases c with
  | true => simp only [↓reduceIte] at h; cases h
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h

private theorem pfRec_pres (r : Run) (s : FT) (l : Loc) (n : Nat) (write atomic trk : Bool) (line : Nat) :
    let r' := r.pfRec s l n write atomic trk line
    r'.hz = r.hz ∧ r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy := by
  unfold Run.pfRec
  cases r.pf with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some pf =>
    dsimp only
    cases (atomic || n == 0 || r.init || !trk || !(l.space == 1 || l.space == 3)) <;>
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- `Run.access` always records the access via `Run.hzRec` with `taint = s.rtaint` (including
quiet texture writes into a backing buffer), and preserves `HzValid` and `HzMono`. -/
theorem access_hzRec {r r' : Run} {j : Nat} {s s' : FT} {l : Loc} {n : Nat}
    {write atomic : Bool} {line : Nat} {m : Mem}
    (hv : HzValid r.hz) (h : r.access j s l n write atomic line m = .ok (r', s')) :
    r'.hz.masks = (r.hzRec l n write atomic s.rtaint).hz.masks ∧
    (r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log) ∧
    HzValid r'.hz ∧ HzMono r.hz r'.hz := by
  have hr_hz : (r.hzRec l n write atomic s.rtaint).hz.track = r.hz.track ∧
      (r.hzRec l n write atomic s.rtaint).hz.log = r.hz.log := by
    have hm := (hzRec_mono hv l n write atomic s.rtaint).1
    exact ⟨hm.2.2.1, hm.2.1.trans hv.1.symm⟩
  have hv1 : HzValid (r.hzRec l n write atomic s.rtaint).hz := hzRec_valid hv l n write atomic s.rtaint
  have hm1 : HzMono r.hz (r.hzRec l n write atomic s.rtaint).hz := (hzRec_mono hv l n write atomic s.rtaint).1
  unfold Run.access at h
  generalize hr1_eq : r.hzRec l n write atomic s.rtaint = r1 at hv1 hm1 hr_hz h
  cases hq : s.quiet with
  | true =>
    simp only [hq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨rfl, hr_hz, hv1, hm1⟩
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    have hr2_hz : (r1.pfRec { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line).hz = r1.hz :=
      (pfRec_pres r1 _ l n write atomic _ line).1
    generalize hr2_def : r1.pfRec { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line = r2 at hr2_hz h
    suffices hfields : r'.hz.masks = r1.hz.masks ∧ r'.hz.track = r1.hz.track ∧ r'.hz.log = r1.hz.log by
      have hv' := hzValid_of_fields hv1 hfields.1 hfields.2.1 hfields.2.2
      have hm1' := hzMono_of_fields hv1.1 hfields.1 hfields.2.1 hfields.2.2
      exact ⟨hfields.1, ⟨hfields.2.1.trans hr_hz.1, hfields.2.2.trans hr_hz.2⟩,
             hv', hm1.trans hm1'⟩
    cases hcond : (!r2.races || n == 0 || l.space > 3 ||
        !(if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
          else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) ||
        (l.space == 2 && r2.viewHolders.contains l.alloc)) with
    | true =>
      simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; rw [hr2_hz]; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases hacc : RaceDet.access r2.rc r2.rd _ l.space l.alloc l.off n _ with
      | error e => rw [hacc] at h; cases h
      | ok res =>
        rw [hacc] at h
        obtain ⟨rd, outs⟩ := res
        dsimp only at h
        simp only [throw, throwThe, MonadExceptOf.throw] at h
        replace h := if_err_ok (if_err_ok h)
        have hloop : ∀ (xs : List RaceDet.Out) (cur : Run) (rcy : Option Nat)
                (cur' : Run) (rcy' : Option Nat) (sh : Shd),
                cur.hz.masks = r1.hz.masks → cur.hz.track = r1.hz.track → cur.hz.log = r1.hz.log →
                forIn (m := Except String) xs (cur, rcy) (fun o st => do
                  if o.deferrable && o.definite && sh.summary.bad.isNone then
                    let f := if (st.1.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                      else raceFnd { o.info with suffix := .unused } false
                    let r ← st.1.addAll #[f]
                    if st.2.isNone then
                      pure (ForInStep.yield ({ r with racy := r.racy.push o.info }, some r.racy.size))
                    else pure (ForInStep.yield (r, st.2))
                  else
                    let r ← st.1.addAll #[raceFnd o.info o.definite]
                    pure (ForInStep.yield (r, st.2))) = .ok (cur', rcy') →
                cur'.hz.masks = r1.hz.masks ∧ cur'.hz.track = r1.hz.track ∧ cur'.hz.log = r1.hz.log := by
              intro xs
              induction xs with
              | nil =>
                intro cur rcy cur' rcy' _ hm ht hl hfl
                simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfl
                obtain ⟨rfl, _⟩ := hfl; exact ⟨hm, ht, hl⟩
              | cons o xs ih =>
                intro cur rcy cur' rcy' sh hm ht hl hfl
                rw [List.forIn_cons] at hfl
                simp only [bind, Except.bind] at hfl
                cases hd : (o.deferrable && o.definite && sh.summary.bad.isNone) with
                | true =>
                  simp only [hd, ↓reduceIte] at hfl
                  cases haa : cur.addAll #[if (cur.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                      else raceFnd { o.info with suffix := .unused } false] with
                  | error e => rw [haa] at hfl; cases hfl
                  | ok rnext =>
                    rw [haa] at hfl; dsimp only at hfl
                    have hf := addAll_hz_fields haa
                    cases hrc : rcy.isNone with
                    | true =>
                      simp only [hrc, ↓reduceIte, pure, Except.pure] at hfl
                      exact ih { rnext with racy := rnext.racy.push o.info } (some rnext.racy.size) cur' rcy' sh (hf.1.trans hm) (hf.2.1.trans ht) (hf.2.2.trans hl) hfl
                    | false =>
                      simp only [hrc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hfl
                      exact ih rnext rcy cur' rcy' sh (hf.1.trans hm) (hf.2.1.trans ht) (hf.2.2.trans hl) hfl
                | false =>
                  simp only [hd, Bool.false_eq_true, ↓reduceIte] at hfl
                  cases haa : cur.addAll #[raceFnd o.info o.definite] with
                  | error e => rw [haa] at hfl; cases hfl
                  | ok rnext =>
                    rw [haa] at hfl; dsimp only [pure, Except.pure] at hfl
                    have hf := addAll_hz_fields haa
                    exact ih rnext rcy cur' rcy' sh (hf.1.trans hm) (hf.2.1.trans ht) (hf.2.2.trans hl) hfl
        rw [← Array.forIn_toList] at h
        cases hfor : forIn (m := Except String) outs.toList ({ r2 with rd }, (none : Option Nat)) _ with
        | error e => rw [hfor] at h; cases h
        | ok pair =>
          rw [hfor] at h
          obtain ⟨r3, rcy⟩ := pair
          have hr3 : r3.hz.masks = r1.hz.masks ∧ r3.hz.track = r1.hz.track ∧ r3.hz.log = r1.hz.log :=
            hloop outs.toList { r2 with rd } none r3 rcy _
              (by simp [hr2_hz]) (by simp [hr2_hz]) (by simp [hr2_hz]) hfor
          dsimp only at h
          cases rcy with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h; exact hr3
          | some idx =>
            cases hstg : s.g.stage with
            | mload _ _ _ _ got =>
              simp only [hstg] at h
              cases hwa : (write || atomic) with
              | true =>
                simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, _⟩ := h; exact hr3
              | false =>
                simp only [hwa, Bool.false_eq_true, ↓reduceIte] at h
                cases hreg : s.sh.regs.getD s.g.t.pending .exact with
                | many xs =>
                  simp only [hreg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, _⟩ := h; exact hr3
                | one _ =>
                  simp only [hreg, throw, throwThe, MonadExceptOf.throw] at h; cases h
            | _ =>
              simp only [hstg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h; exact hr3

/-! ## Run loop invariants (`flush`, `finalize`, `barrierCheck`, `runTgStep`) -/

/-- Finding `f` satisfies `AddOK P racy` and any `raceUse` index it carries is in bounds of `racy`
(so pushing new entries to `racy` preserves `AddOK`). -/
def ValidAdd (P : Fnd → Prop) (racy : Array RaceDet.Info) (f : Fnd) : Prop :=
  AddOK P racy f ∧ ∀ i what ul, f.raceUse = some (i, what, ul) → i < racy.size

/-- Every deferred finding in `r.pending` satisfies `ValidAdd P r.racy`. -/
def PendingOK (P : Fnd → Prop) (r : Run) : Prop :=
  ∀ f ∈ r.pending, ValidAdd P r.racy f

theorem ValidAdd.of_no_raceUse {P : Fnd → Prop} {racy : Array RaceDet.Info} {f : Fnd}
    (hru : f.raceUse = none) (hd : f.definite = true → P f) : ValidAdd P racy f :=
  ⟨⟨fun _ => hd, fun _ _ _ _ h => by rw [hru] at h; cases h⟩,
   fun _ _ _ h => by rw [hru] at h; cases h⟩

theorem ValidAdd.push_racy {P : Fnd → Prop} {racy : Array RaceDet.Info} {f : Fnd}
    (hv : ValidAdd P racy f) (info : RaceDet.Info) : ValidAdd P (racy.push info) f := by
  refine ⟨⟨hv.1.1, fun i what ul inf hru hget hd hn => ?_⟩, fun i what ul hru => ?_⟩
  · have hlt := hv.2 i what ul hru
    rw [Array.getElem?_push_lt (x := info) hlt] at hget
    rw [← Array.getElem?_eq_getElem hlt] at hget
    exact hv.1.2 i what ul inf hru hget hd hn
  · rw [Array.size_push]
    exact Nat.lt_succ_of_lt (hv.2 i what ul hru)

theorem ValidAdd.mw {P : Fnd → Prop} (hP : Stable P) {racy : Array RaceDet.Info} {f : Fnd}
    (hv : ValidAdd P racy f) (m : Option UInt8) : ValidAdd P racy { f with mw := m } :=
  ⟨⟨fun hru hd => hP.mw m (hv.1.1 hru hd), fun i what ul inf hru hget hd hn => hv.1.2 i what ul inf hru hget hd hn⟩,
   hv.2⟩

private theorem addAll_inv {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, ValidAdd P r.racy f)
    (h : r.addAll fs defer drop = .ok r') :
    DefOK P r' ∧ PendingOK P r' ∧ r'.racy = r.racy ∧
      (defer = false → r'.pending = r.pending) := by
  have hdef : DefOK P r' := addAll_defOK hP hr (fun f hm => (hf f hm).1) h
  refine ⟨hdef, ?_⟩
  unfold Run.addAll at h
  simp only [Except.ok.injEq] at h
  subst h
  have hsub : ∀ f ∈ (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)).2, f ∈ fs := by
    split
    · exact fun f hf => hf
    · intro f hf; exact mem_partition_snd hf
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr at hsub ⊢
  obtain ⟨uses, fs'⟩ := pr
  have hr1_eq : (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).racy = r.racy ∧
      (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).pending = r.pending := by
    split <;> exact ⟨rfl, rfl⟩
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at hr1_eq ⊢
  have hp1 : PendingOK P r1 := by
    intro f hm; rw [hr1_eq.1]; exact hp f (hr1_eq.2 ▸ hm)
  suffices ∀ (l : List Fnd), (∀ f ∈ l, f ∈ fs) → ∀ r0 : Run, PendingOK P r0 → r0.racy = r.racy →
      let res := l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0
      PendingOK P res ∧ res.racy = r.racy ∧ (defer = false → res.pending = r0.pending) by
    have hfold := this fs'.toList (fun f hm => hsub f (by simpa using hm)) r1 hp1 hr1_eq.1
    refine ⟨?_, ?_, ?_⟩
    · change PendingOK P { (fs'.foldl _ r1) with done := _ }
      rw [← Array.foldl_toList]; exact hfold.1
    · change (fs'.foldl _ r1).racy = r.racy
      rw [← Array.foldl_toList]; exact hfold.2.1
    · intro hd
      change (fs'.foldl _ r1).pending = r.pending
      rw [← Array.foldl_toList]; exact (hfold.2.2 hd).trans hr1_eq.2
  intro l
  induction l with
  | nil => intro _ r0 h0 h1; exact ⟨h0, h1, fun _ => rfl⟩
  | cons f l ih =>
    intro hl r0 h0 h1
    simp only [List.foldl_cons]
    have htr_rp : ∀ (rx : Run), (rx.traced f drop).racy = rx.racy ∧ (rx.traced f drop).pending = rx.pending := by
      intro rx; unfold Run.traced
      cases rx.tr with
      | none => exact ⟨rfl, rfl⟩
      | some w => dsimp only; split <;> exact ⟨rfl, rfl⟩
    have hunb_p : ∀ (rx : Run) (ln : Nat), (rx.unbenign ln).pending = rx.pending := by
      intro rx ln; unfold Run.unbenign
      cases rx.found.get? ("race", ln) with
      | none => rfl
      | some g => dsimp only; split <;> rfl
    have hadd1_p : ∀ (rx : Run) (fx : Fnd), (rx.add1 fx).pending = rx.pending := by
      intro rx fx; unfold Run.add1; dsimp only
      have ha : (if fx.kind == "race" && !(fx.race.any (·.benign)) then rx.unbenign fx.line else rx).pending = rx.pending := by
        split
        · exact hunb_p _ _
        · rfl
      generalize (if fx.kind == "race" && !(fx.race.any (·.benign)) then rx.unbenign fx.line else rx) = r2 at ha ⊢
      split
      · exact ha
      · have hb : (if fx.kind == "oob-write" then { r2 with oobw := true } else r2).pending = rx.pending := by
          split <;> exact ha
        generalize (if fx.kind == "oob-write" then { r2 with oobw := true } else r2) = r3 at hb ⊢
        split <;> exact hb
    have hadd_p : ∀ (rx : Run) (fx : Fnd), (rx.add fx).pending = rx.pending := by
      intro rx fx; unfold Run.add
      cases fx.raceUse with
      | none => exact hadd1_p _ _
      | some ru =>
        dsimp only
        split
        · rfl
        · cases rx.racy[ru.1]? with
          | none => rfl
          | some _ => exact hadd1_p _ _
    have hstep_p : PendingOK P (if defer && r0.tgUninit f then { r0 with pending := r0.pending.push f }
        else (r0.add f).traced f drop) ∧
        (if defer && r0.tgUninit f then { r0 with pending := r0.pending.push f }
        else (r0.add f).traced f drop).racy = r.racy ∧
        (defer = false → (if defer && r0.tgUninit f then { r0 with pending := r0.pending.push f }
        else (r0.add f).traced f drop).pending = r0.pending) := by
      split
      · next hdef =>
        refine ⟨fun g hg => ?_, h1, fun hf0 => by simp [hf0] at hdef⟩
        rcases Array.mem_push.1 hg with hg | hgf
        · exact h0 g hg
        · subst hgf; rw [h1]; exact hf g (hl g List.mem_cons_self)
      · refine ⟨fun g hg => ?_, ?_, fun _ => ?_⟩
        · rw [(htr_rp _).1, add_racy]; rw [(htr_rp _).2, hadd_p] at hg; exact h0 g hg
        · rw [(htr_rp _).1, add_racy, h1]
        · rw [(htr_rp _).2, hadd_p]
    have hrest := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)) _ hstep_p.1 hstep_p.2.1
    exact ⟨hrest.1, hrest.2.1, fun hd => (hrest.2.2 hd).trans (hstep_p.2.2 hd)⟩

/-- `Run.flush` preserves `DefOK P` and `PendingOK P` whenever every DEFINITE write/write race
emitted by `RaceDet.St.flushWW` satisfies `P`. -/
theorem flush_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hrace : ∀ rd' outs, RaceDet.St.flushWW r.rc r.rd = .ok (rd', outs) →
      ∀ o ∈ outs, o.definite = true → P (raceFnd o.info true))
    (h : r.flush = .ok r') :
    DefOK P r' ∧ PendingOK P r' := by
  unfold Run.flush at h
  simp only [bind, Except.bind] at h
  cases hww : RaceDet.St.flushWW r.rc r.rd with
  | error e => rw [hww] at h; cases h
  | ok res =>
    rw [hww] at h
    obtain ⟨rd, outs⟩ := res
    have hinv := addAll_inv hP (r := { r with rd }) hr hp (fs := outs.map fun o => raceFnd o.info o.definite)
      (fun f hf => by
        rcases Array.mem_map.1 hf with ⟨o, ho, rfl⟩
        exact ValidAdd.of_no_raceUse rfl fun hd => by
          have ho' : o.definite = true := hd
          rw [ho']
          exact hrace rd outs hww o ho ho') h
    exact ⟨hinv.1, hinv.2.1⟩

/-- `Run.finalize` preserves `DefOK P` and drains `r.pending` (so `PendingOK P r'` holds). -/
theorem finalize_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (h : r.finalize = .ok r') :
    DefOK P r' ∧ PendingOK P r' := by
  unfold Run.finalize at h
  have hkeep : ∀ f ∈ (r.pending.filter fun f => match f.origin with
      | some o => !(0 ≤ o.off && r.rd.hit o.alloc o.off.toNat o.bytes)
      | none => true).map (fun (f : Fnd) => { f with mw := none }), ValidAdd P r.racy f := by
    intro f hf
    rcases Array.mem_map.1 hf with ⟨f0, hf0, rfl⟩
    have hm : f0 ∈ r.pending := (Array.mem_filter.1 hf0).1
    exact (hp f0 hm).mw hP none
  have hp0 : PendingOK P { r with pending := #[] } := fun _ hm => by simp at hm
  have hinv := addAll_inv hP (r := { r with pending := #[] }) hr hp0 hkeep h
  exact ⟨hinv.1, hinv.2.1⟩

/-- `barrierCheck` preserves `DefOK P` and `PendingOK P` whenever DEFINITE barrier-divergence
findings satisfy `P` (exit-before-barrier is always SUSPECT). -/
theorem barrierCheck_defOK {P : Fnd → Prop} (hP : Stable P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : barrierCheck st r = .ok r') :
    DefOK P r' ∧ PendingOK P r' := by
  have hstep2 : ∀ (r1 : Run) (gone waiting : List Nat) (site : Nat → Nat × Nat),
      DefOK P r1 → PendingOK P r1 →
      (match r1.exitBeforeBarrier, gone.head?, waiting.head? with
       | true, some g, some w =>
         let tw := st.ths[w]!.state.g.t.ctx
         let tg := st.ths[g]!.state.g.t.ctx
         let f : Fnd := { kind := "barrier-divergence", line := (site w).1, tg := tw.tg, lid := tw.lid,
                          other := some (tg.tg, tg.lid), rule := "", definite := false,
                          sizes := [gone.length, waiting.length] }
         r1.addAll #[f] (drop := false)
       | _, _, _ => .ok r1) = .ok r' → DefOK P r' ∧ PendingOK P r' := by
    intro r1 gone waiting site hd1 hp1 h2
    split at h2
    · have hinv := addAll_inv hP hd1 hp1 (fun f hf => by
        simp only [List.mem_toArray, List.mem_singleton] at hf
        subst hf
        exact ValidAdd.of_no_raceUse rfl fun hd => by cases hd) h2
      exact ⟨hinv.1, hinv.2.1⟩
    · cases h2; exact ⟨hd1, hp1⟩
  unfold barrierCheck at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h1 : r.addAll _ (drop := false) with
      | error e => rw [h1] at h; cases h
      | ok r1 =>
        rw [h1] at h
        have hinv := addAll_inv hP hr hp (fun f hf => by
          simp only [List.mem_toArray, List.mem_singleton] at hf
          subst hf
          exact ValidAdd.of_no_raceUse rfl fun hd => hbar _ rfl rfl rfl hd) h1
        exact hstep2 r1 _ _ _ hinv.1 hinv.2.1 h
    · exact hstep2 r _ _ _ hr hp h
  · exact hstep2 r _ _ _ hr hp h

private theorem sparseAccess_pres {r r' : Run} {l : Loc} {n : Nat} {bs : Option ByteArray} {out : ByteArray}
    (h : r.sparseAccess l n bs = .ok (r', out)) :
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.hz = r.hz := by
  unfold Run.sparseAccess at h
  dsimp only at h
  cases hget : (r.ms.modify l.alloc fun (c, a) => (c.setRange l.off (l.off + n) 0xFF 0, a)).get? l.alloc with
  | none =>
    simp only [hget, ↓reduceIte] at h; cases h
  | some p =>
    simp only [hget] at h
    cases hover : p.1.pg.any Paged.over with
    | true => simp only [hover, ↓reduceIte] at h; cases h
    | false =>
      simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · cases bs <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem memLoad_pres {r r' : Run} {m : Mem} {l : Loc} {n : Nat} {why : Fault → String} {bs : ByteArray}
    (h : r.memLoad m l n why = .ok (r', bs)) :
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.hz = r.hz := by
  unfold Run.memLoad at h
  split at h
  · exact sparseAccess_pres h
  · cases hov : r.devOv with
    | none =>
      rw [hov] at h; dsimp only at h
      split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some ov =>
      rw [hov] at h; dsimp only at h
      split at h
      · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
      · split at h
        · cases h
        · split at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem memStore_pres {r r' : Run} {m m' : Mem} {l : Loc} {bs : ByteArray} {why : Fault → String}
    (h : r.memStore m l bs why = .ok (r', m')) :
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.hz = r.hz := by
  unfold Run.memStore at h
  split at h
  · simp only [Functor.map, Except.map] at h
    cases hsa : r.sparseAccess l bs.size (some bs) with
    | error e => rw [hsa] at h; cases h
    | ok pair =>
      rw [hsa] at h; cases h
      exact sparseAccess_pres hsa
  · cases hov : r.devOv with
    | none =>
      rw [hov] at h; dsimp only at h
      split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some ov =>
      rw [hov] at h; dsimp only at h
      split at h
      · split at h <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩
      · split at h
        · cases h
        · split at h <;> (cases h; exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem hzRec_pres_def {r : Run} (l : Loc) (n : Nat) (write atomic taint : Bool) :
    (r.hzRec l n write atomic taint).found = r.found ∧
    (r.hzRec l n write atomic taint).pending = r.pending ∧
    (r.hzRec l n write atomic taint).racy = r.racy := by
  unfold Run.hzRec
  cases r.hz.track.get? l.alloc with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some _ =>
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl⟩
    · cases r.hz.log <;> exact ⟨rfl, rfl, rfl⟩

private theorem tensorUniform_hz {st : GSt} {r r' : Run} {js scope : List Nat} {site : Nat}
    (h : tensorUniform st r js scope site = .ok (some r')) :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold tensorUniform at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · split at h
      · cases h
      · cases haa : r.addAll _ with
        | error e => rw [haa] at h; cases h
        | ok r1 =>
          rw [haa] at h
          simp only [Except.ok.injEq, Option.some.injEq] at h
          subst h
          exact addAll_hz_fields (r' := r1) haa

private theorem flush_hz {r r' : Run} (h : r.flush = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold Run.flush at h
  simp only [bind, Except.bind] at h
  cases hww : RaceDet.St.flushWW r.rc r.rd with
  | error e => rw [hww] at h; cases h
  | ok res =>
    rw [hww] at h
    exact addAll_hz_fields (r := { r with rd := res.1 }) h

private theorem finalize_hz {r r' : Run} (h : r.finalize = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold Run.finalize at h
  exact addAll_hz_fields (r := { r with pending := #[] }) h

private theorem simdBarCheckOne_defOK {P : Fnd → Prop} (hP : Stable P) {ths : Array (Group.Yield FT Mem)}
    {r r' : Run} {g : Nat} (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "simdgroup-barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : simdBarCheckOne ths r g = .ok r') :
    DefOK P r' ∧ PendingOK P r' := by
  unfold simdBarCheckOne at h
  dsimp only at h
  split at h
  · cases h; exact ⟨hr, hp⟩
  · split at h
    · have hinv := addAll_inv hP hr hp (fun f hf => by
        simp only [List.mem_toArray, List.mem_singleton] at hf
        subst hf
        exact ValidAdd.of_no_raceUse rfl fun hd => hbar _ rfl rfl rfl hd) h
      exact ⟨hinv.1, hinv.2.1⟩
    · split at h
      · have hinv := addAll_inv hP hr hp (fun f hf => by
          simp only [List.mem_toArray, List.mem_singleton] at hf
          subst hf
          exact ValidAdd.of_no_raceUse rfl fun hd => hbar _ rfl rfl rfl hd) h
        exact ⟨hinv.1, hinv.2.1⟩
      · cases h; exact ⟨hr, hp⟩

/-- `simdBarCheck` preserves `DefOK P` and `PendingOK P` whenever DEFINITE
`simdgroup-barrier-divergence` findings satisfy `P`. -/
theorem simdBarCheck_defOK {P : Fnd → Prop} (hP : Stable P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "simdgroup-barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : simdBarCheck st r = .ok r') :
    DefOK P r' ∧ PendingOK P r' := by
  unfold simdBarCheck at h
  have hfold : ∀ (xs : List Nat) (acc : Run), DefOK P acc → PendingOK P acc →
      xs.foldlM (simdBarCheckOne st.ths) acc = .ok r' → DefOK P r' ∧ PendingOK P r' := by
    intro xs
    induction xs with
    | nil => intro acc ha hp' hf; cases hf; exact ⟨ha, hp'⟩
    | cons g gs ih =>
      intro acc ha hp' hf
      simp only [List.foldlM_cons, bind, Except.bind] at hf
      cases h1 : simdBarCheckOne st.ths acc g with
      | error e => rw [h1] at hf; cases hf
      | ok acc1 =>
        rw [h1] at hf
        obtain ⟨hd1, hp1⟩ := simdBarCheckOne_defOK hP ha hp' hbar h1
        exact ih acc1 hd1 hp1 hf
  exact hfold _ r hr hp h

private theorem simdBarCheckOne_hz {ths : Array (Group.Yield FT Mem)} {r r' : Run} {g : Nat}
    (h : simdBarCheckOne ths r g = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold simdBarCheckOne at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · exact addAll_hz_fields h
    · split at h
      · exact addAll_hz_fields h
      · cases h; exact ⟨rfl, rfl, rfl⟩

private theorem simdBarCheck_hz {st : GSt} {r r' : Run} (h : simdBarCheck st r = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold simdBarCheck at h
  have hfold : ∀ (xs : List Nat) (acc : Run),
      xs.foldlM (simdBarCheckOne st.ths) acc = .ok r' →
      r'.hz.masks = acc.hz.masks ∧ r'.hz.track = acc.hz.track ∧ r'.hz.log = acc.hz.log := by
    intro xs
    induction xs with
    | nil => intro acc hf; cases hf; exact ⟨rfl, rfl, rfl⟩
    | cons g gs ih =>
      intro acc hf
      simp only [List.foldlM_cons, bind, Except.bind] at hf
      cases h1 : simdBarCheckOne st.ths acc g with
      | error e => rw [h1] at hf; cases hf
      | ok acc1 =>
        rw [h1] at hf
        have ha := simdBarCheckOne_hz h1
        have hb := ih acc1 hf
        exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩
  exact hfold _ r h

private theorem barrierCheck_hz {st : GSt} {r r' : Run} (h : barrierCheck st r = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  have hstep2 : ∀ (r1 : Run) (gone waiting : List Nat) (site : Nat → Nat × Nat),
      r1.hz.masks = r.hz.masks ∧ r1.hz.track = r.hz.track ∧ r1.hz.log = r.hz.log →
      (match r1.exitBeforeBarrier, gone.head?, waiting.head? with
       | true, some g, some w =>
         let tw := st.ths[w]!.state.g.t.ctx
         let tg := st.ths[g]!.state.g.t.ctx
         let f : Fnd := { kind := "barrier-divergence", line := (site w).1, tg := tw.tg, lid := tw.lid,
                          other := some (tg.tg, tg.lid), rule := "", definite := false,
                          sizes := [gone.length, waiting.length] }
         r1.addAll #[f] (drop := false)
       | _, _, _ => .ok r1) = .ok r' →
      r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
    intro r1 gone waiting site hr1 h2
    split at h2
    · have hf := addAll_hz_fields h2
      exact ⟨hf.1.trans hr1.1, hf.2.1.trans hr1.2.1, hf.2.2.trans hr1.2.2⟩
    · cases h2; exact hr1
  unfold barrierCheck at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h1 : r.addAll _ (drop := false) with
      | error e => rw [h1] at h; cases h
      | ok r1 =>
        rw [h1] at h
        exact hstep2 r1 _ _ _ (addAll_hz_fields h1) (by exact h)
    · exact hstep2 r _ _ _ ⟨rfl, rfl, rfl⟩ (by exact h)
  · exact hstep2 r _ _ _ ⟨rfl, rfl, rfl⟩ (by exact h)

private theorem tdone_hz {ts : TS} {stop : Option String} {r' : Run} (h : tdone ts stop = .ok r') :
    r'.hz.masks = ts.r.hz.masks ∧ r'.hz.track = ts.r.hz.track ∧ r'.hz.log = ts.r.hz.log := by
  unfold tdone at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
  · cases haa : Run.addAll _ _ with
    | error e => rw [haa] at h; cases h
    | ok r1 =>
      rw [haa] at h
      have hf := addAll_hz_fields haa
      cases stop <;> (cases h; exact hf)

/-- Every memory operation of the finder's tensor port (`tport c`) preserves `HzValid` and `HzMono`. -/
theorem tport_hz_mono (c : Cfg) :
    (∀ j line p sp ty (s : TS), HzValid s.r.hz →
      match ((tport c).ld j line p sp ty).run s with
      | .ok _ s' | .error _ s' => HzValid s'.r.hz ∧ HzMono s.r.hz s'.r.hz) ∧
    (∀ j line p sp ty v sv (s : TS), HzValid s.r.hz →
      match ((tport c).st j line p sp ty v sv).run s with
      | .ok _ s' | .error _ s' => HzValid s'.r.hz ∧ HzMono s.r.hz s'.r.hz) ∧
    (∀ j line what (s : TS), HzValid s.r.hz →
      match ((tport c).edge j line what).run s with
      | .ok _ s' | .error _ s' => HzValid s'.r.hz ∧ HzMono s.r.hz s'.r.hz) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `tport.ld`
    intro j line p sp ty s hv
    simp only [tport, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, pure, EStateM.pure, set, MonadStateOf.set, EStateM.set,
      Tensor.fb, throw, throwThe, MonadExceptOf.throw, EStateM.throw, tlift]
    cases s.fts.get? j with
    | none => exact ⟨hv, HzMono.refl hv.1⟩
    | some ft =>
      cases p with
      | ptr _ q =>
        dsimp only
        cases privOf ft q with
        | true =>
          simp only [↓reduceIte]
          cases Tensor.isSet sp with
          | true => simp only [↓reduceIte]; exact ⟨hv, HzMono.refl hv.1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases nanLoad c.env.layout s.acc ty (.ptr _ q) with
            | true => simp only [↓reduceIte]; exact ⟨hv, HzMono.refl hv.1⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases c.ops.load ft.g.pm ty (.ptr 0 q) none with
              | error _ => exact ⟨hv, HzMono.refl hv.1⟩
              | ok v =>
                dsimp only
                cases ltree c.env.layout 64 ty 0 <;> cases s.r.ms.get? q.alloc <;> dsimp only
                · exact ⟨hv, HzMono.refl hv.1⟩
                · exact ⟨hv, HzMono.refl hv.1⟩
                · exact ⟨hv, HzMono.refl hv.1⟩
                · cases (loadSh _ q.alloc q.off.toNat line _).summary.bad.isSome with
                  | true => simp only [↓reduceIte]; exact ⟨hv, HzMono.refl hv.1⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases (!s.acc.rt) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨hv, HzMono.refl hv.1⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc with
          | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
          | ok res =>
            simp only [EStateM.bind, EStateM.pure]
            cases ((res.2.1.fs.extract s.acc.fs.size res.2.1.fs.size).any (fun x => x.rule == "misaligned")) with
            | true => simp only [↓reduceIte, EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
              cases res.2.2.1.summary.bad.isSome with
              | true => simp only [↓reduceIte, EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
                cases res.2.2.2 with
                | none =>
                  dsimp only
                  cases (c.zero ty).mapError faultText <;> simp only [EStateM.bind, EStateM.pure, EStateM.throw] <;> exact ⟨hv, HzMono.refl hv.1⟩
                | some loc =>
                  dsimp only
                  cases hml : s.r.memLoad s.mem loc (c.cd.size ty) faultText with
                  | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
                  | ok ml =>
                    simp only [EStateM.bind, EStateM.pure]
                    have hml_hz := (memLoad_pres hml).2.2.2
                    cases (c.cd.dec ty ml.2).mapError faultText with
                    | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
                    | ok v =>
                      simp only [EStateM.bind, EStateM.pure]
                      cases hacc : ml.1.access j res.1 loc (c.cd.size ty) false false line s.mem with
                      | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
                      | ok accRes =>
                        simp only [EStateM.bind, EStateM.pure]
                        have hvml : HzValid ml.1.hz := by rw [hml_hz]; exact hv
                        have ha := access_hzRec hvml hacc
                        rw [hml_hz] at ha
                        exact ⟨ha.2.2.1, ha.2.2.2⟩
      | _ => exact ⟨hv, HzMono.refl hv.1⟩
  · -- `tport.st`
    intro j line p sp ty v sv s hv
    simp only [tport, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, pure, EStateM.pure, set, MonadStateOf.set, EStateM.set,
      Tensor.fb, throw, throwThe, MonadExceptOf.throw, EStateM.throw, tlift]
    cases s.fts.get? j with
    | none => exact ⟨hv, HzMono.refl hv.1⟩
    | some ft =>
      cases p with
      | ptr _ q =>
        dsimp only
        cases Tensor.isSet sp with
        | true => simp only [↓reduceIte]; exact ⟨hv, HzMono.refl hv.1⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases privOf ft q with
          | true =>
            simp only [↓reduceIte]
            cases c.ops.store ft.g.pm ty v (.ptr 0 q) none with
            | error _ => exact ⟨hv, HzMono.refl hv.1⟩
            | ok pm =>
              dsimp only
              cases ltree c.env.layout 64 ty 0 <;> cases s.r.ms.get? q.alloc <;>
                exact ⟨hv, HzMono.refl hv.1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases elemStore c ft sp (.const Eval.unset) ty v (.one sv) (sharedAt c q) line s.r.ms s.acc with
            | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
            | ok res =>
              simp only [EStateM.bind, EStateM.pure]
              cases ((res.2.1.fs.extract s.acc.fs.size res.2.1.fs.size).any (fun x => x.rule == "misaligned")) with
              | true => simp only [↓reduceIte, EStateM.bind, EStateM.throw]; exact ⟨hv, HzMono.refl hv.1⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
                suffices ∀ (xs : List (Loc × ByteArray)) (cur : TS) (st0 : TS),
                    HzValid cur.r.hz → HzMono s.r.hz cur.r.hz →
                    HzValid st0.r.hz → HzMono s.r.hz st0.r.hz →
                    match (tportStores j line ft xs cur) st0 with
                    | .ok s' _ | .error _ s' => HzValid s'.r.hz ∧ HzMono s.r.hz s'.r.hz by
                  have hloop := this (res.2.2.getD []) { s with r := { s.r with ms := res.1 }, acc := res.2.1 } s hv (HzMono.refl hv.1) hv (HzMono.refl hv.1)
                  simp only [EStateM.set]
                  cases hts : tportStores j line ft (res.2.2.getD []) { s with r := { s.r with ms := res.1 }, acc := res.2.1 } s with
                  | ok a st'' => rw [hts] at hloop; exact hloop
                  | error e st'' => rw [hts] at hloop; exact hloop
                intro xs
                induction xs with
                | nil =>
                  intro cur st0 hvc hmc _ _
                  simp only [tportStores, pure, EStateM.pure]
                  exact ⟨hvc, hmc⟩
                | cons x xs ih =>
                  intro cur st0 hvc hmc hvs hms0
                  simp only [tportStores, tlift, bind, EStateM.bind, pure, EStateM.pure,
                    throw, throwThe, MonadExceptOf.throw, EStateM.throw]
                  cases hms : cur.r.memStore cur.mem x.1 x.2 faultText with
                  | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hvs, hms0⟩
                  | ok msRes =>
                    simp only [EStateM.bind, EStateM.pure]
                    have hms_hz := (memStore_pres hms).2.2.2
                    have hvms : HzValid msRes.1.hz := by rw [hms_hz]; exact hvc
                    cases hacc : msRes.1.access j (cur.fts.getD j ft) x.1 x.2.size true false line msRes.2 with
                    | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hvs, hms0⟩
                    | ok accRes =>
                      simp only [EStateM.bind, EStateM.pure]
                      have ha := access_hzRec hvms hacc
                      rw [hms_hz] at ha
                      exact ih { cur with mem := msRes.2, r := accRes.1, fts := cur.fts.insert j accRes.2 }
                        st0 ha.2.2.1 (hmc.trans ha.2.2.2) hvs hms0
      | _ => exact ⟨hv, HzMono.refl hv.1⟩
  · -- `tport.edge`
    intro j line what s hv
    simp only [tport, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, set, MonadStateOf.set, EStateM.set]
    exact ⟨hv, HzMono.refl hv.1⟩

/-- `tensorStep` preserves `HzValid` and `HzMono` unconditionally (discharging `htensStep` via
`Tensor.anyCall_preserves` + `tport_hz_mono` + `tdone_hz`). -/
theorem tensorStep_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {j : Nat} {s s' : FT}
    (hv : HzValid r0.hz) (h : tensorStep c st0 r0 j s = .ok (s', st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  unfold tensorStep at h
  dsimp only at h
  have hp := tport_hz_mono c
  have hld : ∀ j l p sp ty (ts : TS), HzValid ts.r.hz →
      Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) ts
        (((tport c).ld j l p sp ty).run ts) := by
    intro j l p sp ty ts hts; have := hp.1 j l p sp ty ts hts
    cases hr : ((tport c).ld j l p sp ty).run ts <;> (rw [hr] at this; exact this)
  have hst : ∀ j l p sp ty v sv (ts : TS), HzValid ts.r.hz →
      Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) ts
        (((tport c).st j l p sp ty v sv).run ts) := by
    intro j l p sp ty v sv ts hts; have := hp.2.1 j l p sp ty v sv ts hts
    cases hr : ((tport c).st j l p sp ty v sv).run ts <;> (rw [hr] at this; exact this)
  have hedge : ∀ j l w (ts : TS), HzValid ts.r.hz →
      Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) ts
        (((tport c).edge j l w).run ts) := by
    intro j l w ts hts; have := hp.2.2 j l w ts hts
    cases hr : ((tport c).edge j l w).run ts <;> (rw [hr] at this; exact this)
  have hcall := Tensor.anyCall_preserves (fun ts : TS => HzValid ts.r.hz)
    (fun a b : TS => HzMono a.r.hz b.r.hz)
    (fun _ h => HzMono.refl h.1) (fun _ _ _ h1 h2 => h1.trans h2)
    (tport c) hld hst hedge j
    { name := (targs c s).2.2.2, args := (targs c s).1, shs := (targs c s).2.1,
      rty := (targs c s).2.2.1, lane := s.g.t.ctx.tidx % Tensor.SIMD,
      tidx := s.g.t.ctx.tidx, line := (insAt c s.g.t).line }
    (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) hv
  cases hc : (Tensor.anyCall (tport c) j _).run (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) with
  | ok v ts =>
    rw [hc] at h hcall
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases htd : tdone ts none with
    | error e => rw [htd] at h; cases h
    | ok r1 =>
      rw [htd] at h; cases h
      have hf := tdone_hz htd
      exact ⟨hzValid_of_fields hcall.1 hf.1 hf.2.1 hf.2.2,
             hcall.2.trans (hzMono_of_fields hcall.1.1 hf.1 hf.2.1 hf.2.2)⟩
  | error e ts =>
    rw [hc] at h hcall
    cases e with
    | fallback w => simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
    | stop w =>
      simp only [bind, Except.bind, pure, Except.pure] at h
      cases htd : tdone ts (some w) with
      | error e => rw [htd] at h; cases h
      | ok r1 =>
        rw [htd] at h; cases h
        have hf := tdone_hz htd
        exact ⟨hzValid_of_fields hcall.1 hf.1 hf.2.1 hf.2.2,
               hcall.2.trans (hzMono_of_fields hcall.1.1 hf.1 hf.2.1 hf.2.2)⟩

private theorem forIn_except_list_pres {ε α β : Type} (I : β → Prop)
    (f : α → β → Except ε (ForInStep β))
    (hf : ∀ a b, I b → match f a b with
      | .ok (.yield b') | .ok (.done b') => I b'
      | .error _ => True) :
    ∀ (xs : List α) (b b' : β), I b → forIn (m := Except ε) xs b f = .ok b' → I b'
  | [], b, b', hb, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hb
  | a :: xs, b, b', hb, h => by
    rw [List.forIn_cons] at h
    simp only [bind, Except.bind] at h
    have hfa := hf a b hb
    cases hstep : f a b with
    | error _ => rw [hstep] at h; cases h
    | ok step =>
      rw [hstep] at h hfa
      cases step with
      | done b1 => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hfa
      | yield b1 => exact forIn_except_list_pres I f hf xs b1 b' hfa h

private theorem tensorRunPost_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {js : List Nat}
    {res : EStateM.Result Tensor.Err TS Unit}
    (hres : Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz)
      (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})) res)
    (h : tensorRunPost c st0 js res = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  cases res with
  | error e ts =>
    cases e with
    | fallback _ => simp [tensorRunPost, throw, throwThe, MonadExceptOf.throw] at h
    | stop w =>
      simp only [tensorRunPost, bind, Except.bind, pure, Except.pure] at h
      cases htd : tdone ts (some w) with
      | error _ => rw [htd] at h; cases h
      | ok r1 =>
        rw [htd] at h; cases h
        have hf := tdone_hz htd
        exact ⟨hzValid_of_fields hres.1 hf.1 hf.2.1 hf.2.2,
               hres.2.trans (hzMono_of_fields hres.1.1 hf.1 hf.2.1 hf.2.2)⟩
  | ok _ ts =>
    simp only [tensorRunPost, bind, Except.bind, pure, Except.pure] at h
    cases htd : tdone ts none with
    | error _ => rw [htd] at h; cases h
    | ok r1 =>
      rw [htd] at h; dsimp only at h
      split at h
      · cases h
      · next ths _ =>
        split at h
        · cases h
        · next r2 h2 =>
          cases h
          have hhz : r'.hz = r1.hz :=
            forIn_except_list_pres (fun cur : Run => cur.hz = r1.hz) _
              (fun _ _ hb => hb) _ r1 r' rfl h2
          have hf := tdone_hz htd
          rw [hhz]
          exact ⟨hzValid_of_fields hres.1 hf.1 hf.2.1 hf.2.2,
                 hres.2.trans (hzMono_of_fields hres.1.1 hf.1 hf.2.1 hf.2.2)⟩

/-- `tensorRun` preserves `HzValid` and `HzMono` unconditionally (discharging `htensRun` via
`Tensor.runConv_preserves` / `Tensor.runMatmul_preserves` + `tport_hz_mono` + `tdone_hz`). -/
theorem tensorRun_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {js : List Nat} {site : Nat}
    (hv : HzValid r0.hz) (h : tensorRun c st0 r0 js site = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  unfold tensorRun at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hp := tport_hz_mono c
  have hld : ∀ j l p sp ty (ts : TS), HzValid ts.r.hz →
      Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) ts
        (((tport c).ld j l p sp ty).run ts) := by
    intro j l p sp ty ts hts; have := hp.1 j l p sp ty ts hts
    cases hr : ((tport c).ld j l p sp ty).run ts <;> (rw [hr] at this; exact this)
  have hst : ∀ j l p sp ty v sv (ts : TS), HzValid ts.r.hz →
      Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) ts
        (((tport c).st j l p sp ty v sv).run ts) := by
    intro j l p sp ty v sv ts hts; have := hp.2.1 j l p sp ty v sv ts hts
    cases hr : ((tport c).st j l p sp ty v sv).run ts <;> (rw [hr] at this; exact this)
  have hedge : ∀ j l w (ts : TS), HzValid ts.r.hz →
      Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) ts
        (((tport c).edge j l w).run ts) := by
    intro j l w ts hts; have := hp.2.2 j l w ts hts
    cases hr : ((tport c).edge j l w).run ts <;> (rw [hr] at this; exact this)
  split at h
  · next ta tw td coop _ =>
    refine tensorRunPost_hz_mono (r0 := r0) ?_ h
    exact Tensor.runConv_preserves (fun ts : TS => HzValid ts.r.hz)
      (fun a b : TS => HzMono a.r.hz b.r.hz)
      (fun _ h => HzMono.refl h.1) (fun _ _ _ h1 h2 => h1.trans h2)
      (tport c) hld hst hedge ta tw td coop site _ _ hv
  · next ops slots v2 _ _ =>
    refine tensorRunPost_hz_mono (r0 := r0) ?_ h
    exact Tensor.runMatmul_preserves (fun ts : TS => HzValid ts.r.hz)
      (fun a b : TS => HzMono a.r.hz b.r.hz)
      (fun _ h => HzMono.refl h.1) (fun _ _ _ h1 h2 => h1.trans h2)
      (tport c) hld hst hedge ops slots v2 site _ _ hv
  · cases h

/-- The resulting `Run` of a `TgStep` (whether continuing or stopping). -/
def stepRun : TgStep → Run
  | .cont _ r => r
  | .stop _ r _ => r

/-- The resulting `GSt` of a `TgStep` (whether continuing or stopping). -/
def stepSt : TgStep → GSt
  | .cont st _ => st
  | .stop st _ _ => st

/-! ## Discharged `DefOK` / `PendingFndOK` / `ThsOK` closure (no `fnext` or `Tensor` hypotheses) -/

private theorem recordDevRead_pres (r : Run) (m : Mem) (alloc lo hi : Nat) :
    let r' := r.recordDevRead m alloc lo hi
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.rd = r.rd ∧ r'.hz = r.hz := by
  unfold Run.recordDevRead
  cases r.devOv with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some ov =>
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem pfRec_rd (r : Run) (s : FT) (l : Loc) (n : Nat) (write atomic trk : Bool) (line : Nat) :
    (r.pfRec s l n write atomic trk line).rd = r.rd := by
  unfold Run.pfRec
  cases r.pf with
  | none => rfl
  | some _ =>
    dsimp only
    cases (atomic || n == 0 || r.init || !trk || !(l.space == 1 || l.space == 3)) <;> rfl

private theorem sparseAccess_rd {r r' : Run} {l : Loc} {n : Nat} {bs : Option ByteArray} {out : ByteArray}
    (h : r.sparseAccess l n bs = .ok (r', out)) : r'.rd = r.rd := by
  unfold Run.sparseAccess at h
  dsimp only at h
  cases hget : (r.ms.modify l.alloc fun (c, a) => (c.setRange l.off (l.off + n) 0xFF 0, a)).get? l.alloc with
  | none => simp only [hget, ↓reduceIte] at h; cases h
  | some p =>
    simp only [hget] at h
    cases hover : p.1.pg.any Paged.over with
    | true => simp only [hover, ↓reduceIte] at h; cases h
    | false =>
      simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · cases bs <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; rfl)

private theorem memLoad_rd {r r' : Run} {m : Mem} {l : Loc} {n : Nat} {why : Fault → String} {bs : ByteArray}
    (h : r.memLoad m l n why = .ok (r', bs)) : r'.rd = r.rd := by
  unfold Run.memLoad at h
  split at h
  · exact sparseAccess_rd h
  · cases hov : r.devOv with
    | none =>
      rw [hov] at h; dsimp only at h
      split at h <;> cases h; rfl
    | some ov =>
      rw [hov] at h; dsimp only at h
      split at h
      · split at h <;> cases h; rfl
      · split at h
        · cases h
        · split at h <;> (cases h; rfl)

private theorem memStore_rd {r r' : Run} {m m' : Mem} {l : Loc} {bs : ByteArray} {why : Fault → String}
    (h : r.memStore m l bs why = .ok (r', m')) : r'.rd = r.rd := by
  unfold Run.memStore at h
  split at h
  · simp only [Functor.map, Except.map] at h
    cases hsa : r.sparseAccess l bs.size (some bs) with
    | error e => rw [hsa] at h; cases h
    | ok pair => rw [hsa] at h; cases h; exact sparseAccess_rd hsa
  · cases hov : r.devOv with
    | none =>
      rw [hov] at h; dsimp only at h
      split at h <;> cases h; rfl
    | some ov =>
      rw [hov] at h; dsimp only at h
      split at h
      · split at h <;> cases h; rfl
      · split at h
        · cases h
        · split at h <;> (cases h; rfl)

private theorem hzRec_rd {r : Run} (l : Loc) (n : Nat) (write atomic taint : Bool) :
    (r.hzRec l n write atomic taint).rd = r.rd := by
  unfold Run.hzRec
  cases r.hz.track.get? l.alloc with
  | none => rfl
  | some _ =>
    dsimp only
    split
    · rfl
    · cases r.hz.log <;> rfl

/-- Every deferred finding in `r.pending` satisfies `FndOK P`. -/
def PendingFndOK (P : Fnd → Prop) (r : Run) : Prop :=
  ∀ f ∈ r.pending, FndOK P f

/-- Every deferred write/write entry in `S.ww` has a non-`.wwBenign` suffix. -/
def StWwOK (S : RaceDet.St) : Prop :=
  ∀ p ∈ S.ww, ∀ e ∈ p.lines, (!(e.1.suffix matches .wwBenign)) = true

/-- Every deferred write/write entry in `r.rd.ww` has a non-`.wwBenign` suffix. -/
def WwOK (r : Run) : Prop := StWwOK r.rd

private theorem forIn_except_list_mem_pres {ε α β : Type} (I : β → Prop) :
    ∀ (xs : List α) (f : α → β → Except ε (ForInStep β))
      (hf : ∀ a ∈ xs, ∀ b, I b → match f a b with
        | .ok (.yield b') | .ok (.done b') => I b'
        | .error _ => True)
      (b b' : β), I b → forIn (m := Except ε) xs b f = .ok b' → I b'
  | [], _, _, b, b', hb, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hb
  | a :: xs, f, hf, b, b', hb, h => by
    rw [List.forIn_cons] at h
    simp only [bind, Except.bind] at h
    have hfa := hf a List.mem_cons_self b hb
    cases hstep : f a b with
    | error _ => rw [hstep] at h; cases h
    | ok step =>
      rw [hstep] at h hfa
      cases step with
      | done b1 => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hfa
      | yield b1 =>
        exact forIn_except_list_mem_pres I xs f
          (fun x hx => hf x (List.mem_cons_of_mem a hx)) b1 b' hfa h

private theorem forIn_id_list_pres {α β : Type} (I : β → Prop)
    (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, I b → match f a b with
      | .yield b' | .done b' => I b') :
    ∀ (xs : List α) (b : β), I b → I (forIn (m := Id) xs b f)
  | [], b, hb => by simpa [List.forIn_nil, pure] using hb
  | a :: xs, b, hb => by
    rw [List.forIn_cons]
    have hfa := hf a b hb
    cases hstep : f a b with
    | done b1 =>
      rw [hstep] at hfa
      simpa [bind, pure, hstep] using hfa
    | yield b1 =>
      rw [hstep] at hfa
      simpa [bind, pure, hstep] using forIn_id_list_pres I f hf xs b1 hfa

private theorem array_setBang_mem {α : Type} {a : Array α} {i : Nat} {v x : α}
    (hx : x ∈ a.set! i v) : x ∈ a ∨ x = v := by
  change x ∈ a.setIfInBounds i v at hx
  rw [Array.mem_iff_getElem] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hk0 : k < a.size := by simpa [Array.size_setIfInBounds] using hk
  rw [Array.getElem_setIfInBounds]
  · split
    · exact Or.inr rfl
    · exact Or.inl (Array.getElem_mem hk0)
  · exact hk0

private theorem deferWW_wwOK {S : RaceDet.St} {k : UInt64} {info : RaceDet.Info} {definite : Bool}
    (hS : StWwOK S) (hinfo : (!(info.suffix matches .wwBenign)) = true) :
    StWwOK (S.deferWW k info definite) := by
  unfold RaceDet.St.deferWW
  have hstep : ∀ (S1 : RaceDet.St) (i : Nat), StWwOK S1 →
      StWwOK (match S1.ww[i]!.lines.findIdx? (fun x => x.1.line == info.line) with
        | some j =>
          if S1.ww[i]!.lines[j]!.2 || !definite then S1
          else { S1 with ww := S1.ww.set! i { S1.ww[i]! with lines := S1.ww[i]!.lines.set! j (info, definite) } }
        | none => { S1 with ww := S1.ww.set! i { S1.ww[i]! with lines := S1.ww[i]!.lines.push (info, definite) } }) := by
    intro S1 i hS1
    have hp1 : ∀ e ∈ S1.ww[i]!.lines, (!(e.1.suffix matches .wwBenign)) = true := by
      by_cases hi : i < S1.ww.size
      · have heq : S1.ww[i]! = S1.ww[i] := by simp [hi]
        rw [heq]; exact hS1 _ (Array.getElem_mem hi)
      · have heq : S1.ww[i]! = default := by simp [hi]
        have hdl : (default : RaceDet.WW).lines = #[] := rfl
        rw [heq, hdl]; intro e he; simp at he
    split
    · split
      · exact hS1
      · intro q hq e he
        rcases array_setBang_mem hq with hq | rfl
        · exact hS1 q hq e he
        · rcases array_setBang_mem he with he | rfl
          · exact hp1 e he
          · exact hinfo
    · intro q hq e he
      rcases array_setBang_mem hq with hq | rfl
      · exact hS1 q hq e he
      · rcases Array.mem_push.1 he with he | rfl
        · exact hp1 e he
        · exact hinfo
  cases S.wwAt.get? k with
  | some i => exact hstep S i hS
  | none =>
    refine hstep _ S.ww.size (fun p hp e he => ?_)
    rcases Array.mem_push.1 hp with hp | rfl
    · exact hS p hp e he
    · simp at he

private theorem conflict_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {space alloc w : Nat}
    {r : RaceDet.Rec} {a : RaceDet.Access} {mask : UInt8} {snap : UInt32} {full : Bool}
    {o : Option RaceDet.Out}
    (hS : StWwOK S)
    (h : RaceDet.conflict C S space alloc w r a mask snap full = .ok (S', o)) :
    StWwOK S' ∧ ∀ x, o = some x → (!(x.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.conflict at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases htg : (r.tg == S.tg) with
  | true =>
    simp only [htg, ↓reduceIte] at h
    have hS1 : StWwOK (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (RaceDet.key alloc w) } else S) := by
      split <;> exact hS
    generalize (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (RaceDet.key alloc w) } else S) = S1 at hS1 h
    cases hep : (r.epoch != S1.epoch) with
    | true =>
      simp only [hep, ↓reduceIte] at h
      cases hstr : (C.strict && r.mep == (if space == 3 then S1.mep3 else if space == 1 then S1.mep1 else 0) &&
          (if C.usesAtomics then S.hbLevel space r a.th else none) != some 0) with
      | true =>
        simp only [hstr, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
      | false =>
        simp only [hstr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx⟩
    | false =>
      simp only [hep, Bool.false_eq_true, ↓reduceIte] at h
      cases hhb : (if C.usesAtomics then S.hbLevel space r a.th else none) with
      | some n =>
        cases n with
        | zero =>
          simp only [hhb, Nat.zero_eq, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx⟩
        | succ m =>
          simp only [hhb] at h
          cases hww : (a.write && r.write && !a.atomic && !r.atomic) with
          | true =>
            simp only [hww, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact ⟨deferWW_wwOK hS1 rfl, fun _ hx => by cases hx⟩
          | false =>
            simp only [hww, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
      | none =>
        simp only [hhb] at h
        cases hsv : RaceDet.sameValue r mask a snap with
        | true =>
          simp only [hsv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
        | false =>
          simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h
          cases hsg : (r.th / 32 == a.th / 32) with
          | true =>
            simp only [hsg, ↓reduceIte] at h
            cases hord : (r.phase != S1.phase.getD (a.th / 32) 0 &&
                RaceDet.sgOrdered (S1.fired.getD (a.th / 32) #[]) (S1.phase.getD (a.th / 32) 0) r.phase
                  (S1.phase.getD (a.th / 32) 0) (r.th % 32) (a.th % 32)) with
            | true =>
              simp only [hord, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx⟩
            | false =>
              simp only [hord, Bool.false_eq_true, ↓reduceIte] at h
              cases hww : (a.write && r.write && !a.atomic && !r.atomic) with
              | true =>
                simp only [hww, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨deferWW_wwOK hS1 rfl, fun _ hx => by cases hx⟩
              | false =>
                simp only [hww, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
          | false =>
            simp only [hsg, Bool.false_eq_true, ↓reduceIte] at h
            cases hfl : RaceDet.flagSet C r a with
            | none => simp only [hfl] at h; cases h
            | some b =>
              cases b with
              | true =>
                simp only [hfl, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
              | false =>
                simp only [hfl] at h
                cases hww : (a.write && r.write && !a.atomic && !r.atomic) with
                | true =>
                  simp only [hww, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h; exact ⟨deferWW_wwOK hS1 rfl, fun _ hx => by cases hx⟩
                | false =>
                  simp only [hww, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
  | false =>
    simp only [htg, Bool.false_eq_true, ↓reduceIte] at h
    cases hhb : (if C.usesAtomics then S.hbLevel space r a.th else none) with
    | some n =>
      cases n with
      | zero =>
        simp only [hhb, Nat.zero_eq, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx⟩
      | succ m =>
        simp only [hhb, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩
    | none =>
      simp only [hhb] at h
      cases hsv : RaceDet.sameValue r mask a snap with
      | true =>
        simp only [hsv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩
      | false =>
        simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h
        cases hfl : RaceDet.flagSet C r a with
        | none => simp only [hfl] at h; cases h
        | some b =>
          cases b with
          | true =>
            simp only [hfl, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩
          | false =>
            simp only [hfl, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩

private theorem recStep_wwOK {C : RaceDet.Cfg} {space alloc w : Nat} {mask : UInt8}
    {a : RaceDet.Access} {snap : UInt32} {full : Bool} {S S' : RaceDet.St}
    {outs outs' : Array RaceDet.Out} {m m' : Option Nat} {i : Nat} {r : RaceDet.Rec}
    (hS : StWwOK S) (houts : ∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true)
    (h : RaceDet.recStep C space alloc w mask a snap full S outs m i r = .ok (S', outs', m')) :
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.recStep at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases h1 : (r.tg == S.tg && r.th == a.th) with
  | true =>
    simp only [h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h; exact ⟨hS, houts⟩
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (r.mask &&& mask == 0 || !(a.write || r.write) || (a.atomic && r.atomic)) with
    | true =>
      simp only [h2, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h; exact ⟨hS, houts⟩
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : RaceDet.conflict C S space alloc w r a mask snap full with
      | error _ => rw [hc] at h; cases h
      | ok res =>
        rw [hc] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _⟩ := h
        obtain ⟨hS1, ho1⟩ := conflict_wwOK hS hc
        refine ⟨hS1, fun o ho => ?_⟩
        cases hres : res.2 with
        | none => rw [hres] at ho; exact houts o ho
        | some x =>
          rw [hres] at ho
          rcases Array.mem_push.1 ho with ho | rfl
          · exact houts o ho
          · exact ho1 o hres

private theorem recWordMany_wwOK {C : RaceDet.Cfg} {space alloc w : Nat} {mask : UInt8}
    {a : RaceDet.Access} {snap : UInt32} {full : Bool} {rs : Array RaceDet.Rec} :
    ∀ (k i : Nat) {S S' : RaceDet.St} {outs outs' : Array RaceDet.Out} {m m' : Option Nat},
    rs.size - i = k →
    StWwOK S → (∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true) →
    RaceDet.recWordMany C space alloc w mask a snap full rs i S outs m = .ok (S', outs', m') →
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true
  | 0, i, S, S', outs, outs', m, m', hk, hS, houts, h => by
    unfold RaceDet.recWordMany at h
    have hge : ¬ i < rs.size := by omega
    simp only [hge, ↓reduceDIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h; exact ⟨hS, houts⟩
  | k + 1, i, S, S', outs, outs', m, m', hk, hS, houts, h => by
    unfold RaceDet.recWordMany at h
    have hlt : i < rs.size := by omega
    simp only [hlt, ↓reduceDIte, bind, Except.bind] at h
    cases hs : RaceDet.recStep C space alloc w mask a snap full S outs m i rs[i] with
    | error _ => rw [hs] at h; cases h
    | ok res =>
      rw [hs] at h
      dsimp only [Except.bind] at h
      obtain ⟨hS1, houts1⟩ := recStep_wwOK hS houts hs
      exact recWordMany_wwOK k (i + 1) (by omega) hS1 houts1 h

private theorem recWord_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {space alloc w : Nat}
    {ent ent' : RaceDet.WordSlot} {mask : UInt8} {a : RaceDet.Access} {snap : UInt32}
    {outs outs' : Array RaceDet.Out}
    (hS : StWwOK S) (houts : ∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true)
    (h : RaceDet.recWord C S space alloc w ent mask a snap outs = .ok (S', ent', outs')) :
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.recWord at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ent with
  | empty =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, rfl⟩ := h; exact ⟨hS, houts⟩
  | one r0 =>
    dsimp only at h
    cases hs : RaceDet.recStep C space alloc w mask a snap _ S outs none 0 r0 with
    | error _ => rw [hs] at h; cases h
    | ok res =>
      rw [hs] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact recStep_wwOK hS houts hs
  | two r0 r1 =>
    dsimp only at h
    cases hs1 : RaceDet.recStep C space alloc w mask a snap _ S outs none 0 r0 with
    | error _ => rw [hs1] at h; cases h
    | ok res1 =>
      rw [hs1] at h
      dsimp only at h
      cases hs2 : RaceDet.recStep C space alloc w mask a snap _ res1.1 res1.2.1 res1.2.2 1 r1 with
      | error _ => rw [hs2] at h; cases h
      | ok res2 =>
        rw [hs2] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, rfl⟩ := h
        obtain ⟨hS1, houts1⟩ := recStep_wwOK hS houts hs1
        exact recStep_wwOK hS1 houts1 hs2
  | many rs =>
    dsimp only at h
    cases hm : RaceDet.recWordMany C space alloc w mask a snap _ rs 0 S outs none with
    | error _ => rw [hm] at h; cases h
    | ok res =>
      rw [hm] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact recWordMany_wwOK rs.size 0 (by omega) hS houts hm

private theorem accessLoop_wwOK {C : RaceDet.Cfg} {a : RaceDet.Access} {space alloc off n : Nat}
    {snapOf : Nat → UInt32} {hiW : Nat} :
    ∀ (k w : Nat) {tbl tbl' : Std.HashMap UInt64 RaceDet.WordSlot} {S S' : RaceDet.St}
      {outs outs' : Array RaceDet.Out},
    hiW - w = k →
    StWwOK S → (∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true) →
    RaceDet.accessLoop C a space alloc off n snapOf w hiW tbl S outs = .ok (tbl', S', outs') →
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true
  | 0, w, tbl, tbl', S, S', outs, outs', hk, hS, houts, h => by
    unfold RaceDet.accessLoop at h
    have hge : ¬ w < hiW := by omega
    simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h; exact ⟨hS, houts⟩
  | k + 1, w, tbl, tbl', S, S', outs, outs', hk, hS, houts, h => by
    unfold RaceDet.accessLoop at h
    have hlt : w < hiW := by omega
    simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    cases hrw : RaceDet.recWord C S space alloc w ((tbl.get? (RaceDet.key alloc w)).getD .empty) _ a _ outs with
    | error _ => rw [hrw] at h; cases h
    | ok res =>
      rw [hrw] at h
      dsimp only [Except.bind] at h
      obtain ⟨hS1, houts1⟩ := recWord_wwOK hS houts hrw
      exact accessLoop_wwOK k (w + 1) (by omega) hS1 houts1 h

private theorem access_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {a : RaceDet.Access}
    {space alloc off n : Nat} {snapOf : Nat → UInt32} {outs : Array RaceDet.Out}
    (hS : StWwOK S) (h : RaceDet.access C S a space alloc off n snapOf = .ok (S', outs)) :
    StWwOK S' ∧ ∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.access at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hS, fun _ ho => by simp at ho⟩
  · have hS0 : StWwOK (if space == 3 then { S with tgm := {} } else { S with dev := {} }) := by
      split <;> exact hS
    cases hloop : RaceDet.accessLoop C a space alloc off n snapOf (off / 4) ((off + n - 1) / 4 + 1)
        (if space == 3 then S.tgm else S.dev)
        (if space == 3 then { S with tgm := {} } else { S with dev := {} }) #[] with
    | error _ => rw [hloop] at h; cases h
    | ok res =>
      rw [hloop] at h
      simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hS1, houts1⟩ := accessLoop_wwOK _ _ rfl hS0 (fun _ ho => by simp at ho) hloop
      exact ⟨by split <;> exact hS1, houts1⟩

private theorem flushWW_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {outs : Array RaceDet.Out}
    (hS : StWwOK S) (h : RaceDet.St.flushWW C S = .ok (S', outs)) :
    StWwOK S' ∧ ∀ o ∈ outs, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.St.flushWW at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  rw [← Array.forIn_toList] at h
  cases hfor : forIn (m := Except String) S.ww.toList (#[] : Array RaceDet.Out) _ with
  | error e => rw [hfor] at h; cases h
  | ok os =>
    rw [hfor] at h
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ hp => by simp at hp, ?_⟩
    refine forIn_except_list_mem_pres
      (fun os : Array RaceDet.Out =>
        ∀ o ∈ os, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true)
      S.ww.toList _ (fun p hp os hos => ?_) #[] os (fun _ ho => by simp at ho) hfor
    have hp' : p ∈ S.ww := by simpa using hp
    rw [← Array.forIn_toList]
    cases hin : forIn (m := Except String) p.lines.toList os _ with
    | error _ => trivial
    | ok os' =>
      dsimp only
      refine forIn_except_list_mem_pres
        (fun os : Array RaceDet.Out =>
          ∀ o ∈ os, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true)
        p.lines.toList _ (fun e he os1 hos1 => ?_) os os' hos hin
      have he' : e ∈ p.lines := by simpa using he
      rcases e with ⟨info, definite⟩
      dsimp only
      split
      · rename_i b' heq
        split at heq
        · cases heq; intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; cases hd
        · split at heq
          · cases heq; intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; cases hd
          · split at heq
            · cases heq; intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; cases hd
            · cases heq; intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; exact hS p hp' (info, definite) he'
      · rename_i b' heq
        split at heq
        · cases heq
        · split at heq
          · cases heq
          · split at heq <;> cases heq
      · trivial

private theorem collective_ww (S : RaceDet.St) (sg : Nat) (lanes : UInt32) :
    (S.collective sg lanes).ww = S.ww := rfl

private theorem syncFence_ww (S : RaceDet.St) (th : Nat) (sem : RaceDet.Sem) :
    (S.syncFence th sem).ww = S.ww := rfl

private theorem syncAtomic_ww (S : RaceDet.St) (th : Nat) (key : Nat × Nat × Nat)
    (k : RaceDet.AKind) (sem : RaceDet.Sem) :
    (S.syncAtomic th key k sem).ww = S.ww := by
  unfold RaceDet.St.syncAtomic
  dsimp only
  cases k <;> rfl

private theorem barrier_ww (S : RaceDet.St) (flags : Nat) (hasSync : Bool) (ths : List Nat)
    (all : Nat) (strict : Bool) :
    (S.barrier flags hasSync ths all strict).ww = S.ww := by
  have hfold : ∀ (f : RaceDet.St → Nat → RaceDet.St),
      (∀ S0 lv, (f S0 lv).ww = S0.ww) →
      ∀ (lvs : List Nat) (S0 : RaceDet.St), (lvs.foldl f S0).ww = S0.ww := by
    intro f hf lvs
    induction lvs with
    | nil => intro S0; rfl
    | cons lv rest ih => intro S0; simp only [List.foldl_cons]; rw [ih, hf]
  unfold RaceDet.St.barrier
  dsimp only
  split
  · rfl
  · refine hfold _ (fun S0 lv => ?_) _ _
    cases (ths.foldl (fun J j =>
      let v := let h := S.hb.getD j {}; if lv == 0 then h.vc0 else h.vc1
      if v.isEmpty then J else RaceDet.vcJoin J v) ({} : RaceDet.VC)).isEmpty <;> rfl

private theorem fired_ww (before : Array UInt32) (st' : GSt) (rd : RaceDet.St) :
    (fired before st' rd).ww = rd.ww := by
  unfold fired
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_list_pres (fun s : RaceDet.St => s.ww = rd.ww) _ (fun g s hs => ?_) _ rd rfl
  cases hb0 : (before[g]! == 0) with
  | true => simp only [hb0, ↓reduceIte]; exact hs
  | false =>
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    cases hln : ((List.range SIMD).foldl (fun (m : UInt32) i =>
        let k := g * SIMD + i
        if (before[g]! >>> i.toUInt32) &&& 1 == 1 && !st'.ths[k]!.isColl then m ||| (1 <<< i.toUInt32)
        else m) 0 != 0) with
    | true => simp only [hln, ↓reduceIte]; rw [collective_ww]; exact hs
    | false => simp only [hln, Bool.false_eq_true, ↓reduceIte]; exact hs

private theorem addAll_rd {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') : r'.rd = r.rd := by
  unfold Run.addAll at h
  simp only [Except.ok.injEq] at h
  subst h
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr
  obtain ⟨uses, fs'⟩ := pr
  have hr1 : (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }).rd = r.rd := by
    split <;> rfl
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at hr1 ⊢
  suffices ∀ (l : List Fnd) (r0 : Run),
      (l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0).rd = r0.rd by
    change (fs'.foldl _ r1).rd = r.rd
    rw [← Array.foldl_toList, this, hr1]
  intro l
  induction l with
  | nil => intro r0; rfl
  | cons f l ih =>
    intro r0
    simp only [List.foldl_cons]
    rw [ih]
    have hadd_rd : ∀ (rx : Run) (fx : Fnd), ((rx.add fx).traced fx drop).rd = rx.rd := by
      intro rx fx
      have htr : ∀ (ry : Run), (ry.traced fx drop).rd = ry.rd := by
        intro ry; unfold Run.traced; cases ry.tr with | none => rfl | some _ => dsimp only; split <;> rfl
      have hunb : ∀ (ry : Run) (ln : Nat), (ry.unbenign ln).rd = ry.rd := by
        intro ry ln; unfold Run.unbenign; cases ry.found.get? ("race", ln) with | none => rfl | some _ => dsimp only; split <;> rfl
      have hadd1 : ∀ (ry : Run) (gx : Fnd), (ry.add1 gx).rd = ry.rd := by
        intro ry gx; unfold Run.add1; dsimp only
        have ha : (if gx.kind == "race" && !(gx.race.any (·.benign)) then ry.unbenign gx.line else ry).rd = ry.rd := by
          split
          · exact hunb _ _
          · rfl
        generalize (if gx.kind == "race" && !(gx.race.any (·.benign)) then ry.unbenign gx.line else ry) = r2 at ha ⊢
        split
        · exact ha
        · have hb : (if gx.kind == "oob-write" then { r2 with oobw := true } else r2).rd = ry.rd := by split <;> exact ha
          generalize (if gx.kind == "oob-write" then { r2 with oobw := true } else r2) = r3 at hb ⊢
          split <;> exact hb
      rw [htr]; unfold Run.add
      cases fx.raceUse with
      | none => exact hadd1 rx fx
      | some ru =>
        dsimp only
        split
        · rfl
        · cases rx.racy[ru.1]? with
          | none => rfl
          | some _ => exact hadd1 rx _
    split
    · rfl
    · exact hadd_rd r0 f

/-- Under `RuleOK P`, any `FndOK P` finding satisfies `AddOK P racy` regardless of `racy`. -/
theorem FndOK.toAddOK {P : Fnd → Prop} (hR : RuleOK P) {racy : Array RaceDet.Info} {f : Fnd}
    (hf : FndOK P f) : AddOK P racy f :=
  ⟨hf, fun _ _ _ _ _ _ _ _ => hR.race _ rfl⟩

theorem FndOK.mw {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd} (m : Option UInt8) (hf : FndOK P f) :
    FndOK P { f with mw := m } :=
  fun hru hd => (Stable.mw hR.stable m) (hf hru hd)

private theorem addAll_fnd_inv {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, FndOK P f)
    (h : r.addAll fs defer drop = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' := by
  refine ⟨addAll_defOK hR.stable hr (fun f hm => FndOK.toAddOK hR (hf f hm)) h, ?_⟩
  unfold Run.addAll at h
  simp only [Except.ok.injEq] at h
  subst h
  have hsub : ∀ f ∈ (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)).2, f ∈ fs := by
    split
    · exact fun f hf => hf
    · intro f hf; exact mem_partition_snd hf
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr at hsub ⊢
  obtain ⟨uses, fs'⟩ := pr
  have hp1 : PendingFndOK P (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) := by
    split <;> exact hp
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at hp1 ⊢
  suffices ∀ (l : List Fnd), (∀ f ∈ l, f ∈ fs) → ∀ r0 : Run, PendingFndOK P r0 →
      PendingFndOK P (l.foldl (fun r f => if defer && r.tgUninit f then { r with pending := r.pending.push f }
        else (r.add f).traced f drop) r0) by
    change PendingFndOK P { (fs'.foldl _ r1) with done := _ }
    rw [← Array.foldl_toList]
    exact this fs'.toList (fun f hm => hsub f (by simpa using hm)) r1 hp1
  intro l
  induction l with
  | nil => intro _ r0 h0; exact h0
  | cons f l ih =>
    intro hl r0 h0
    simp only [List.foldl_cons]
    apply ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    have hadd_p : ∀ (rx : Run) (fx : Fnd), ((rx.add fx).traced fx drop).pending = rx.pending := by
      intro rx fx
      have htr : ∀ (ry : Run), (ry.traced fx drop).pending = ry.pending := by
        intro ry; unfold Run.traced; cases ry.tr with | none => rfl | some _ => dsimp only; split <;> rfl
      have hunb : ∀ (ry : Run) (ln : Nat), (ry.unbenign ln).pending = ry.pending := by
        intro ry ln; unfold Run.unbenign; cases ry.found.get? ("race", ln) with | none => rfl | some _ => dsimp only; split <;> rfl
      have hadd1 : ∀ (ry : Run) (gx : Fnd), (ry.add1 gx).pending = ry.pending := by
        intro ry gx; unfold Run.add1; dsimp only
        have ha : (if gx.kind == "race" && !(gx.race.any (·.benign)) then ry.unbenign gx.line else ry).pending = ry.pending := by
          split
          · exact hunb _ _
          · rfl
        generalize (if gx.kind == "race" && !(gx.race.any (·.benign)) then ry.unbenign gx.line else ry) = r2 at ha ⊢
        split
        · exact ha
        · have hb : (if gx.kind == "oob-write" then { r2 with oobw := true } else r2).pending = ry.pending := by split <;> exact ha
          generalize (if gx.kind == "oob-write" then { r2 with oobw := true } else r2) = r3 at hb ⊢
          split <;> exact hb
      rw [htr]; unfold Run.add
      cases fx.raceUse with
      | none => exact hadd1 rx fx
      | some ru =>
        dsimp only
        split
        · rfl
        · cases rx.racy[ru.1]? with
          | none => rfl
          | some _ => exact hadd1 rx _
    split
    · intro g hg
      rcases Array.mem_push.1 hg with hg | rfl
      · exact h0 g hg
      · exact hf g (hl g List.mem_cons_self)
    · intro g hg; rw [hadd_p] at hg; exact h0 g hg

private theorem flush_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hww : WwOK r) (h : r.flush = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r' := by
  unfold Run.flush at h
  simp only [bind, Except.bind] at h
  cases hfl : RaceDet.St.flushWW r.rc r.rd with
  | error e => rw [hfl] at h; cases h
  | ok res =>
    rw [hfl] at h
    obtain ⟨hww', houts⟩ := flushWW_wwOK hww hfl
    obtain ⟨hd', hp'⟩ := addAll_fnd_inv hR (r := { r with rd := res.1 }) hr hp (fun f hf => by
      rcases Array.mem_map.1 hf with ⟨o, ho, rfl⟩
      intro _ hd; have hdef : o.definite = true := hd; rw [hdef]; exact hR.race o.info (houts o ho hdef)) h
    exact ⟨hd', hp', by unfold WwOK; rw [addAll_rd h]; exact hww'⟩

private theorem finalize_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hww : WwOK r) (h : r.finalize = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r' := by
  unfold Run.finalize at h
  obtain ⟨hd', hp'⟩ := addAll_fnd_inv hR (r := { r with pending := #[] }) hr (fun _ hm => by simp at hm) (fun f hf => by
    rcases Array.mem_map.1 hf with ⟨f0, hf0, rfl⟩
    exact (hp f0 (Array.mem_filter.1 hf0).1).mw hR none) h
  exact ⟨hd', hp', by unfold WwOK; rw [addAll_rd h]; exact hww⟩

private theorem barrierCheck_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (h : barrierCheck st r = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
  have hstep2 : ∀ (r1 : Run) (gone waiting : List Nat) (site : Nat → Nat × Nat),
      DefOK P r1 → PendingFndOK P r1 → r1.rd = r.rd →
      (match r1.exitBeforeBarrier, gone.head?, waiting.head? with
       | true, some g, some w =>
         let tw := st.ths[w]!.state.g.t.ctx
         let tg := st.ths[g]!.state.g.t.ctx
         let f : Fnd := { kind := "barrier-divergence", line := (site w).1, tg := tw.tg, lid := tw.lid,
                          other := some (tg.tg, tg.lid), rule := "", definite := false,
                          sizes := [gone.length, waiting.length] }
         r1.addAll #[f] (drop := false)
       | _, _, _ => .ok r1) = .ok r' → DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
    intro r1 gone waiting site hd1 hp1 hrd1 h2
    split at h2
    · obtain ⟨hd', hp'⟩ := addAll_fnd_inv hR hd1 hp1 (fun f hf => by
        simp only [List.mem_toArray, List.mem_singleton] at hf; subst hf; exact FndOK.of_suspect rfl) h2
      exact ⟨hd', hp', (addAll_rd h2).trans hrd1⟩
    · cases h2; exact ⟨hd1, hp1, hrd1⟩
  unfold barrierCheck at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h1 : r.addAll _ (drop := false) with
      | error e => rw [h1] at h; cases h
      | ok r1 =>
        rw [h1] at h
        obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR hr hp (fun f hf => by
          simp only [List.mem_toArray, List.mem_singleton] at hf; subst hf
          exact fun hru hd => hR.barrier _ rfl (.inl rfl) hru hd) h1
        exact hstep2 r1 _ _ _ hd1 hp1 (addAll_rd h1) h
    · exact hstep2 r _ _ _ hr hp rfl h
  · exact hstep2 r _ _ _ hr hp rfl h

private theorem simdBarCheck_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (h : simdBarCheck st r = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
  have hone : ∀ {acc acc' : Run} {g : Nat}, DefOK P acc → PendingFndOK P acc →
      simdBarCheckOne st.ths acc g = .ok acc' → DefOK P acc' ∧ PendingFndOK P acc' ∧ acc'.rd = acc.rd := by
    intro acc acc' g ha hp' h1
    unfold simdBarCheckOne at h1; dsimp only at h1
    split at h1
    · cases h1; exact ⟨ha, hp', rfl⟩
    · split at h1
      · obtain ⟨hd', hp''⟩ := addAll_fnd_inv hR ha hp' (fun f hf => by
          simp only [List.mem_toArray, List.mem_singleton] at hf; subst hf
          exact fun hru hd => hR.barrier _ rfl (.inr (.inl rfl)) hru hd) h1
        exact ⟨hd', hp'', addAll_rd h1⟩
      · split at h1
        · obtain ⟨hd', hp''⟩ := addAll_fnd_inv hR ha hp' (fun f hf => by
            simp only [List.mem_toArray, List.mem_singleton] at hf; subst hf
            exact fun hru hd => hR.barrier _ rfl (.inr (.inl rfl)) hru hd) h1
          exact ⟨hd', hp'', addAll_rd h1⟩
        · cases h1; exact ⟨ha, hp', rfl⟩
  unfold simdBarCheck at h
  suffices ∀ (xs : List Nat) (acc : Run), DefOK P acc → PendingFndOK P acc → acc.rd = r.rd →
      xs.foldlM (simdBarCheckOne st.ths) acc = .ok r' → DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd from
    this _ r hr hp rfl h
  intro xs
  induction xs with
  | nil => intro acc ha hp' hrd hf; cases hf; exact ⟨ha, hp', hrd⟩
  | cons g gs ih =>
    intro acc ha hp' hrd hf
    simp only [List.foldlM_cons, bind, Except.bind] at hf
    cases h1 : simdBarCheckOne st.ths acc g with
    | error _ => rw [h1] at hf; cases hf
    | ok acc1 =>
      rw [h1] at hf
      obtain ⟨hd1, hp1, hrd1⟩ := hone ha hp' h1
      exact ih acc1 hd1 hp1 (hrd1.trans hrd) hf

private theorem tensorUniform_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    {js scope : List Nat} {site : Nat}
    (hr : DefOK P r) (hp : PendingFndOK P r) (h : tensorUniform st r js scope site = .ok (some r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
  unfold tensorUniform at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨hr, hp, rfl⟩
    · split at h
      · cases h
      · split at h
        · cases h
        · next r1 haa =>
          cases h
          have ⟨hd1, hp1⟩ : DefOK P r1 ∧ PendingFndOK P r1 := by
            refine addAll_fnd_inv hR hr hp ?_ haa
            intro f hf
            simp at hf
            subst hf
            exact fun hru hd => hR.barrier _ rfl (.inr (.inr rfl)) hru hd
          have hrd := addAll_rd haa
          exact ⟨hd1, hp1, hrd⟩

private theorem access_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run} {j : Nat} {s s' : FT}
    {l : Loc} {n : Nat} {write atomic : Bool} {line : Nat} {m : Mem}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hww : WwOK r)
    (h : r.access j s l n write atomic line m = .ok (r', s')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ s'.pendAt = s.pendAt ∧ WwOK r' := by
  unfold Run.access at h
  have hr1_eq := hzRec_pres_def (r := r) l n write atomic s.rtaint
  have hr1_rd := hzRec_rd (r := r) l n write atomic s.rtaint
  generalize hr1_def : r.hzRec l n write atomic s.rtaint = r1 at hr1_eq hr1_rd h
  have hr1 : DefOK P r1 := by intro k g hk hd; rw [hr1_eq.1] at hk; exact hr k g hk hd
  have hp1 : PendingFndOK P r1 := by intro f hf; exact hp f (hr1_eq.2.1 ▸ hf)
  have hww1 : WwOK r1 := by unfold WwOK; rw [hr1_rd]; exact hww
  cases hq : s.quiet with
  | true =>
    simp only [hq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨hr1, hp1, rfl, hww1⟩
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    have hr2_eq := (pfRec_pres r1 { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line).2
    have hr2_rd := pfRec_rd r1 { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line
    generalize hr2_def : r1.pfRec { s with quiet := false, via := none } l n write atomic
        (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
         else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line = r2 at hr2_eq hr2_rd h
    have hr2 : DefOK P r2 := by intro k g hk hd; rw [hr2_eq.1] at hk; exact hr1 k g hk hd
    have hp2 : PendingFndOK P r2 := by intro f hf; exact hp1 f (hr2_eq.2.1 ▸ hf)
    have hww2 : WwOK r2 := by unfold WwOK; rw [hr2_rd]; exact hww1
    cases hcond : (!r2.races || n == 0 || l.space > 3 ||
        !(if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
          else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) ||
        (l.space == 2 && r2.viewHolders.contains l.alloc)) with
    | true =>
      simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hr2, hp2, rfl, hww2⟩
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases hacc : RaceDet.access r2.rc r2.rd _ l.space l.alloc l.off n _ with
      | error e => rw [hacc] at h; cases h
      | ok res =>
        rw [hacc] at h
        obtain ⟨rd, outs⟩ := res
        obtain ⟨hww_rd, houts_ok⟩ := access_wwOK hww2 hacc
        dsimp only at h
        simp only [throw, throwThe, MonadExceptOf.throw] at h
        replace h := if_err_ok (if_err_ok h)
        have hloop : ∀ (xs : List RaceDet.Out) (cur : Run) (rcy : Option Nat)
                (cur' : Run) (rcy' : Option Nat) (sh : Shd),
                (∀ o ∈ xs, (!(o.info.suffix matches .wwBenign)) = true) →
                DefOK P cur → PendingFndOK P cur → WwOK cur →
                forIn (m := Except String) xs (cur, rcy) (fun o st => do
                  if o.deferrable && o.definite && sh.summary.bad.isNone then
                    let f := if (st.1.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                      else raceFnd { o.info with suffix := .unused } false
                    let r ← st.1.addAll #[f]
                    if st.2.isNone then
                      pure (ForInStep.yield ({ r with racy := r.racy.push o.info }, some r.racy.size))
                    else pure (ForInStep.yield (r, st.2))
                  else
                    let r ← st.1.addAll #[raceFnd o.info o.definite]
                    pure (ForInStep.yield (r, st.2))) = .ok (cur', rcy') →
                DefOK P cur' ∧ PendingFndOK P cur' ∧ WwOK cur' := by
          intro xs
          induction xs with
          | nil =>
            intro cur rcy cur' rcy' _ _ hd0 hp0 hww0 hfl
            simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfl
            obtain ⟨rfl, _⟩ := hfl; exact ⟨hd0, hp0, hww0⟩
          | cons o xs ih =>
            intro cur rcy cur' rcy' sh hxs hd0 hp0 hww0 hfl
            have ho_ok := hxs o List.mem_cons_self
            have hxs' : ∀ x ∈ xs, (!(x.info.suffix matches .wwBenign)) = true :=
              fun x hx => hxs x (List.mem_cons_of_mem _ hx)
            rw [List.forIn_cons] at hfl
            simp only [bind, Except.bind] at hfl
            cases hd : (o.deferrable && o.definite && sh.summary.bad.isNone) with
            | true =>
              simp only [hd, ↓reduceIte] at hfl
              cases haa : cur.addAll #[if (cur.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                  else raceFnd { o.info with suffix := .unused } false] with
              | error e => rw [haa] at hfl; cases hfl
              | ok rnext =>
                rw [haa] at hfl; dsimp only at hfl
                obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR hd0 hp0 (fun f hf => by
                  simp only [List.mem_toArray, List.mem_singleton] at hf; subst hf
                  split
                  · exact fun _ _ => hR.race o.info ho_ok
                  · exact FndOK.of_suspect rfl) haa
                have hww1' : WwOK rnext := by unfold WwOK; rw [addAll_rd haa]; exact hww0
                cases hrc : rcy.isNone with
                | true =>
                  simp only [hrc, ↓reduceIte, pure, Except.pure] at hfl
                  exact ih { rnext with racy := rnext.racy.push o.info } (some rnext.racy.size) cur' rcy' sh hxs' hd1 hp1 hww1' hfl
                | false =>
                  simp only [hrc, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hfl
                  exact ih rnext rcy cur' rcy' sh hxs' hd1 hp1 hww1' hfl
            | false =>
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hfl
              cases haa : cur.addAll #[raceFnd o.info o.definite] with
              | error e => rw [haa] at hfl; cases hfl
              | ok rnext =>
                rw [haa] at hfl; dsimp only [pure, Except.pure] at hfl
                obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR hd0 hp0 (fun f hf => by
                  simp only [List.mem_toArray, List.mem_singleton] at hf; subst hf
                  intro _ hdef; have ho : o.definite = true := hdef; rw [ho]; exact hR.race o.info ho_ok) haa
                have hww1' : WwOK rnext := by unfold WwOK; rw [addAll_rd haa]; exact hww0
                exact ih rnext rcy cur' rcy' sh hxs' hd1 hp1 hww1' hfl
        rw [← Array.forIn_toList] at h
        cases hfor : forIn (m := Except String) outs.toList ({ r2 with rd }, (none : Option Nat)) _ with
        | error e => rw [hfor] at h; cases h
        | ok pair =>
          rw [hfor] at h
          obtain ⟨r3, rcy⟩ := pair
          obtain ⟨hd3, hp3, hww3⟩ := hloop outs.toList { r2 with rd } none r3 rcy _
            (fun o ho => houts_ok o (by simpa using ho)) hr2 hp2 hww_rd hfor
          dsimp only at h
          cases rcy with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, hs'⟩ := h
            exact ⟨hd3, hp3, by subst hs'; unfold taintSuspect; split <;> rfl, hww3⟩
          | some idx =>
            cases hstg : s.g.stage with
            | mload _ _ _ _ got =>
              simp only [hstg] at h
              cases hwa : (write || atomic) with
              | true =>
                simp only [hwa, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨hd3, hp3, rfl, hww3⟩
              | false =>
                simp only [hwa, Bool.false_eq_true, ↓reduceIte] at h
                cases hreg : s.sh.regs.getD s.g.t.pending .exact with
                | many xs =>
                  simp only [hreg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h; exact ⟨hd3, hp3, rfl, hww3⟩
                | one _ =>
                  simp only [hreg, throw, throwThe, MonadExceptOf.throw] at h; cases h
            | _ =>
              simp only [hstg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; exact ⟨hd3, hp3, rfl, hww3⟩

/-! ## Thread-array `ThsOK` and tensor `DefOK` invariants -/

private theorem ths_getBang_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) : YieldOK P ths[j]! := by
  by_cases hj : j < ths.size
  · have heq : ths[j]! = ths[j] := by simp [hj]
    rw [heq]; exact hth ths[j] (Array.getElem_mem hj)
  · have heq : ths[j]! = default := by simp [hj]
    rw [heq]; exact YieldOK.default_ok

private theorem ths_setBang_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) {y : Group.Yield FT Mem} (hy : YieldOK P y) :
    ∀ z ∈ ths.set! j y, YieldOK P z := by
  intro z hz
  change z ∈ ths.setIfInBounds j y at hz
  rw [Array.mem_iff_getElem] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  have hi0 : i < ths.size := by simpa [Array.size_setIfInBounds] using hi
  rw [Array.getElem_setIfInBounds]
  split
  · exact hy
  · exact hth ths[i] (Array.getElem_mem hi0)

private theorem ths_modify_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) {fn : Group.Yield FT Mem → Group.Yield FT Mem}
    (hfn : ∀ y, YieldOK P y → YieldOK P (fn y)) :
    ∀ z ∈ ths.modify j fn, YieldOK P z := by
  intro z hz
  rw [Array.mem_iff_getElem] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  have hi0 : i < ths.size := by simpa [Array.size_modify] using hi
  rw [Array.getElem_modify]
  split
  · exact hfn ths[i] (hth ths[i] (Array.getElem_mem hi0))
  · exact hth ths[i] (Array.getElem_mem hi0)

private theorem tpast_pendAt (c : Cfg) (ft : FT) (v : Option (Val × Sh)) (step : Bool := true) :
    (tpast c ft v step).pendAt = ft.pendAt := by
  unfold tpast; exact skip_pendAt ft (insAt c ft.g.t) (v.map (·.1)) (.one ((v.map (·.2)).getD {}))

private theorem unseg_pendAt (ft : FT) : (unseg ft).pendAt = ft.pendAt := rfl

private theorem wake_thsOK {P : Fnd → Prop} {st st' : GSt} (hth : ThsOK P st)
    (h : Group.wake lazyNext Concrete.bytes st = some st') : ThsOK P st' := by
  unfold Group.wake at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    change ∀ z ∈ (List.filter _ _).foldl (fun a j => a.modify j (Group.spinSlot lazyNext)) st.ths, YieldOK P z
    suffices ∀ (l : List Nat) (ths : Array (Group.Yield FT Mem)),
        (∀ y ∈ ths, YieldOK P y) →
        ∀ z ∈ l.foldl (fun a j => a.modify j (Group.spinSlot lazyNext)) ths, YieldOK P z from
      this _ st.ths hth
    intro l
    induction l with
    | nil => intro ths h0; exact h0
    | cons j l ih =>
      intro ths h0
      simp only [List.foldl_cons]
      apply ih
      apply ths_modify_ok h0 j
      intro y hy
      cases y with
      | spin _ _ _ s => exact YieldOK.lazyNext_ok hy
      | _ => exact hy

private theorem fireBarrier_thsOK {P : Fnd → Prop} {st st' : GSt} (hth : ThsOK P st)
    (h : Group.fireBarrier lazyNext st = .ok st') : ThsOK P st' := by
  unfold Group.fireBarrier at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    subst h
    change ∀ z ∈ (List.range st.ths.size).foldl (fun a j => a.modify j (Group.barSlot lazyNext)) st.ths, YieldOK P z
    suffices ∀ (l : List Nat) (ths : Array (Group.Yield FT Mem)),
        (∀ y ∈ ths, YieldOK P y) →
        ∀ z ∈ l.foldl (fun a j => a.modify j (Group.barSlot lazyNext)) ths, YieldOK P z from
      this _ st.ths hth
    intro l
    induction l with
    | nil => intro ths h0; exact h0
    | cons j l ih =>
      intro ths h0
      simp only [List.foldl_cons]
      apply ih
      apply ths_modify_ok h0 j
      intro y hy
      cases y with
      | barrier _ _ _ s => exact YieldOK.lazyNext_ok hy
      | _ => exact hy

private theorem fireSg_thsOK {P : Fnd → Prop} {st st' : GSt} {g : Nat} (hth : ThsOK P st)
    (h : Group.fireSg lazyNext st g = .ok st') : ThsOK P st' := by
  unfold Group.fireSg at h
  dsimp only at h
  cases hbs : bestSite st.ths (sgLanes st.ths.size g) with
  | none => rw [hbs] at h; cases h; exact hth
  | some site =>
    rw [hbs] at h; dsimp only at h
    cases hc : Group.combine (collLanes st.ths (sgLanes st.ths.size g) site) with
    | error _ => rw [hc] at h; cases h
    | ok outs =>
      rw [hc] at h; cases h
      change ∀ z ∈ (sgLanes st.ths.size g).foldl
          (fun a j => a.modify j (Group.fireSlot lazyNext site outs j)) st.ths, YieldOK P z
      suffices ∀ (l : List Nat) (ths : Array (Group.Yield FT Mem)),
          (∀ y ∈ ths, YieldOK P y) →
          ∀ z ∈ l.foldl (fun a j => a.modify j (Group.fireSlot lazyNext site outs j)) ths, YieldOK P z from
        this _ st.ths hth
      intro l
      induction l with
      | nil => intro ths h0; exact h0
      | cons j l ih =>
        intro ths h0
        simp only [List.foldl_cons]
        apply ih
        apply ths_modify_ok h0 j
        intro y hy
        cases y with
        | coll s' _ _ _ s k =>
          unfold Group.fireSlot; dsimp only
          split
          · exact YieldOK.lazyNext_ok (hy.2 s _ hy.1)
          · exact hy
        | _ => exact hy

private theorem fireColl_thsOK {P : Fnd → Prop} {c : Cfg} {st st' : GSt} (hth : ThsOK P st)
    (h : fireColl c st = .ok st') : ThsOK P st' := by
  unfold fireColl at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  cases hfor : forIn (m := Except (Group.Stopped FT Mem))
      (List.range' [0:(st.ths.size + SIMD - 1) / SIMD].start
        [0:(st.ths.size + SIMD - 1) / SIMD].size
        [0:(st.ths.size + SIMD - 1) / SIMD].step) st _ with
  | error _ => rw [hfor] at h; cases h
  | ok stMid =>
    rw [hfor] at h; cases h
    refine forIn_except_list_pres (ThsOK P) _ ?_ _ st st' hth hfor
    intro g st1 hst1
    cases hbs : bestSite st1.ths (sgLanes st1.ths.size g) with
    | none => exact hst1
    | some site =>
      dsimp only
      cases hfg : Group.fireSg lazyNext st1 g with
      | error _ => trivial
      | ok st2 =>
        dsimp only
        have hst2 : ThsOK P st2 := fireSg_thsOK hst1 hfg
        rw [← Array.forIn_toList]
        generalize (Array.toList _) = dstsL
        cases hinner : forIn (m := Except (Group.Stopped FT Mem)) dstsL st2.ths _ with
        | error _ => trivial
        | ok ths' =>
          refine forIn_except_list_pres (fun ths : Array (Group.Yield FT Mem) => ∀ y ∈ ths, YieldOK P y)
            _ ?_ dstsL st2.ths ths' hst2 hinner
          intro p ths h0
          rcases p with ⟨j, d, x⟩
          dsimp only
          cases hd : (d == 0) with
          | true => simp only [hd, ↓reduceIte]; exact h0
          | false =>
            simp only [hd, Bool.false_eq_true, ↓reduceIte]
            have hs0 : PendAtOK P ths[j]!.state := (ths_getBang_ok h0 j).state_ok
            have hs1 : PendAtOK P (match c.dx with
                | some dx =>
                  let t := ths[j]!.state.g.t
                  match DiffExec.coll dx site x (t.regs.getD d default) t.ctx t.steps with
                  | (x, some v) => (x, { ths[j]!.state with g := { ths[j]!.state.g with t := { t with regs := t.regs.setIfInBounds d v } } })
                  | (x, none) => (x, ths[j]!.state)
                | none => (x, ths[j]!.state)).2 := by
              cases c.dx with
              | none => exact hs0
              | some dx =>
                dsimp only
                cases DiffExec.coll dx site x _ _ _ with
                | mk _ vo => cases vo <;> exact hs0
            exact ths_setBang_ok (ths_setBang_ok h0 j YieldOK.default_ok) j (YieldOK.lazyNext_ok hs1)

/-- Invariant preserved by every tensor port operation (`tport c`): the run's found table,
deferred queue, and write/write queue, the tensor accumulator's findings, and every participating
thread's pending atomic findings all satisfy `DefOK` / `PendingFndOK` / `FndOK` / `PendAtOK` / `WwOK`. -/
def TSOK (P : Fnd → Prop) (ts : TS) : Prop :=
  DefOK P ts.r ∧ PendingFndOK P ts.r ∧ (∀ f ∈ ts.acc.fs, FndOK P f) ∧
  (∀ j ft, ts.fts.get? j = some ft → PendAtOK P ft) ∧ WwOK ts.r

/-- Every memory operation of `tport c` preserves `TSOK P` under `RuleOK P`. -/
theorem tport_defOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) :
    (∀ j line p sp ty (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).ld j line p sp ty).run s)) ∧
    (∀ j line p sp ty v sv (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).st j line p sp ty v sv).run s)) ∧
    (∀ j line what (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).edge j line what).run s)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `tport.ld`
    intro j line p sp ty s hts
    simp only [tport, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, pure, EStateM.pure, set, MonadStateOf.set, EStateM.set,
      Tensor.fb, throw, throwThe, MonadExceptOf.throw, EStateM.throw, tlift]
    cases hget : s.fts.get? j with
    | none => exact ⟨hts, trivial⟩
    | some ft =>
      have hft : PendAtOK P ft := hts.2.2.2.1 j ft hget
      cases p with
      | ptr _ q =>
        dsimp only
        cases privOf ft q with
        | true =>
          simp only [↓reduceIte]
          cases Tensor.isSet sp with
          | true => simp only [↓reduceIte]; exact ⟨hts, trivial⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases nanLoad c.env.layout s.acc ty (.ptr _ q) with
            | true => simp only [↓reduceIte]; exact ⟨hts, trivial⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases c.ops.load ft.g.pm ty (.ptr 0 q) none with
              | error _ => exact ⟨hts, trivial⟩
              | ok v =>
                dsimp only
                cases ltree c.env.layout 64 ty 0 <;> cases s.r.ms.get? q.alloc <;> dsimp only
                · exact ⟨hts, trivial⟩
                · exact ⟨hts, trivial⟩
                · exact ⟨hts, trivial⟩
                · cases (loadSh _ q.alloc q.off.toNat line _).summary.bad.isSome with
                  | true => simp only [↓reduceIte]; exact ⟨hts, trivial⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases (!s.acc.rt) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact ⟨hts, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hel : elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc with
          | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
          | ok res =>
            simp only [EStateM.bind, EStateM.pure]
            have ⟨hacc', hft_eq⟩ := elemLoad_fndOK hR hts.2.2.1 hel
            have hft' : PendAtOK P res.1 := PendAtOK.of_eq hft_eq hft
            cases ((res.2.1.fs.extract s.acc.fs.size res.2.1.fs.size).any (fun x => x.rule == "misaligned")) with
            | true => simp only [↓reduceIte, EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
              cases res.2.2.1.summary.bad.isSome with
              | true => simp only [↓reduceIte, EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
                cases res.2.2.2 with
                | none =>
                  dsimp only
                  have hfts' : ∀ j' ft', (s.fts.insert j res.1).get? j' = some ft' → PendAtOK P ft' := by
                    intro j' ft' hg; rw [Std.HashMap.get?_insert] at hg
                    split at hg
                    · cases hg; exact hft'
                    · exact hts.2.2.2.1 j' ft' hg
                  cases (c.zero ty).mapError faultText <;>
                    simp only [EStateM.bind, EStateM.pure, EStateM.throw] <;>
                    exact ⟨⟨hts.1, hts.2.1, hacc', hfts', hts.2.2.2.2⟩, trivial⟩
                | some loc =>
                  dsimp only
                  cases hml : s.r.memLoad s.mem loc (c.cd.size ty) faultText with
                  | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
                  | ok ml =>
                    simp only [EStateM.bind, EStateM.pure]
                    have hml_eq := memLoad_pres hml
                    have hml_rd := memLoad_rd hml
                    have hd1 : DefOK P ml.1 := by intro k g hk hd; rw [hml_eq.1] at hk; exact hts.1 k g hk hd
                    have hp1 : PendingFndOK P ml.1 := by intro f hf; exact hts.2.1 f (hml_eq.2.1 ▸ hf)
                    have hww1 : WwOK ml.1 := by unfold WwOK; rw [hml_rd]; exact hts.2.2.2.2
                    cases (c.cd.dec ty ml.2).mapError faultText with
                    | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
                    | ok v =>
                      simp only [EStateM.bind, EStateM.pure]
                      cases hacc : ml.1.access j res.1 loc (c.cd.size ty) false false line s.mem with
                      | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
                      | ok accRes =>
                        simp only [EStateM.bind, EStateM.pure]
                        obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR hd1 hp1 hww1 hacc
                        have hfts' : ∀ j' ft', (s.fts.insert j accRes.2).get? j' = some ft' → PendAtOK P ft' := by
                          intro j' ft' hg; rw [Std.HashMap.get?_insert] at hg
                          split at hg
                          · cases hg; exact PendAtOK.of_eq hpa2 hft'
                          · exact hts.2.2.2.1 j' ft' hg
                        exact ⟨⟨hd2, hp2, hacc', hfts', hww2⟩, trivial⟩
      | _ => exact ⟨hts, trivial⟩
  · -- `tport.st`
    intro j line p sp ty v sv s hts
    simp only [tport, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, pure, EStateM.pure, set, MonadStateOf.set, EStateM.set,
      Tensor.fb, throw, throwThe, MonadExceptOf.throw, EStateM.throw, tlift]
    cases hget : s.fts.get? j with
    | none => exact ⟨hts, trivial⟩
    | some ft =>
      have hft : PendAtOK P ft := hts.2.2.2.1 j ft hget
      cases p with
      | ptr _ q =>
        dsimp only
        cases Tensor.isSet sp with
        | true => simp only [↓reduceIte]; exact ⟨hts, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases privOf ft q with
          | true =>
            simp only [↓reduceIte]
            cases c.ops.store ft.g.pm ty v (.ptr 0 q) none with
            | error _ => exact ⟨hts, trivial⟩
            | ok pm =>
              dsimp only
              cases ltree c.env.layout 64 ty 0 <;> cases s.r.ms.get? q.alloc
              · exact ⟨hts, trivial⟩
              · exact ⟨hts, trivial⟩
              · exact ⟨hts, trivial⟩
              · refine ⟨⟨hts.1, hts.2.1, ?_, ?_, hts.2.2.2.2⟩, trivial⟩
                · rw [nanStore_fs]; exact hts.2.2.1
                · intro j' ft' hg; rw [Std.HashMap.get?_insert] at hg
                  split at hg
                  · cases hg; exact hft
                  · exact hts.2.2.2.1 j' ft' hg
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hes : elemStore c ft sp (.const Eval.unset) ty v (.one sv) (sharedAt c q) line s.r.ms s.acc with
            | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
            | ok res =>
              simp only [EStateM.bind, EStateM.pure]
              have hacc' := elemStore_fndOK hR hts.2.2.1 hes
              cases ((res.2.1.fs.extract s.acc.fs.size res.2.1.fs.size).any (fun x => x.rule == "misaligned")) with
              | true => simp only [↓reduceIte, EStateM.bind, EStateM.throw]; exact ⟨hts, trivial⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
                suffices ∀ (xs : List (Loc × ByteArray)) (cur : TS) (st0 : TS),
                    TSOK P cur → TSOK P st0 →
                    match (tportStores j line ft xs cur) st0 with
                    | .ok a _ => TSOK P a
                    | .error _ s' => TSOK P s' by
                  have hcur0 : TSOK P { s with r := { s.r with ms := res.1 }, acc := res.2.1 } :=
                    ⟨hts.1, hts.2.1, hacc', hts.2.2.2⟩
                  have hloop := this (res.2.2.getD []) { s with r := { s.r with ms := res.1 }, acc := res.2.1 } s hcur0 hts
                  simp only [EStateM.set]
                  cases hst : tportStores j line ft (res.2.2.getD []) { s with r := { s.r with ms := res.1 }, acc := res.2.1 } s with
                  | ok a st'' => rw [hst] at hloop; exact ⟨hloop, trivial⟩
                  | error e st'' => rw [hst] at hloop; exact ⟨hloop, trivial⟩
                intro xs
                induction xs with
                | nil =>
                  intro cur st0 hcur _
                  simp only [tportStores, pure, EStateM.pure]
                  exact hcur
                | cons x xs ih =>
                  intro cur st0 hcur hst0
                  simp only [tportStores, tlift, bind, EStateM.bind, pure, EStateM.pure,
                    throw, throwThe, MonadExceptOf.throw, EStateM.throw]
                  cases hms : cur.r.memStore cur.mem x.1 x.2 faultText with
                  | error _ => simp only [EStateM.bind, EStateM.throw]; exact hst0
                  | ok msRes =>
                    simp only [EStateM.bind, EStateM.pure]
                    have hms_eq := memStore_pres hms
                    have hms_rd := memStore_rd hms
                    have hd1 : DefOK P msRes.1 := by intro k g hk hd; rw [hms_eq.1] at hk; exact hcur.1 k g hk hd
                    have hp1 : PendingFndOK P msRes.1 := by intro f hf; exact hcur.2.1 f (hms_eq.2.1 ▸ hf)
                    have hww1 : WwOK msRes.1 := by unfold WwOK; rw [hms_rd]; exact hcur.2.2.2.2
                    have hft_cur : PendAtOK P (cur.fts.getD j ft) := by
                      rw [Std.HashMap.getD_eq_getD_getElem?]
                      cases hg : cur.fts[j]? with
                      | none => exact hft
                      | some ft0 => exact hcur.2.2.2.1 j ft0 hg
                    cases hacc : msRes.1.access j (cur.fts.getD j ft) x.1 x.2.size true false line msRes.2 with
                    | error _ => simp only [EStateM.bind, EStateM.throw]; exact hst0
                    | ok accRes =>
                      simp only [EStateM.bind, EStateM.pure]
                      obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR hd1 hp1 hww1 hacc
                      have hfts' : ∀ j' ft', (cur.fts.insert j accRes.2).get? j' = some ft' → PendAtOK P ft' := by
                        intro j' ft' hg; rw [Std.HashMap.get?_insert] at hg
                        split at hg
                        · cases hg; exact PendAtOK.of_eq hpa2 hft_cur
                        · exact hcur.2.2.2.1 j' ft' hg
                      exact ih { cur with mem := msRes.2, r := accRes.1, fts := cur.fts.insert j accRes.2 }
                        st0 ⟨hd2, hp2, hcur.2.2.1, hfts', hww2⟩ hst0
      | _ => exact ⟨hts, trivial⟩
  · -- `tport.edge`
    intro j line what s hts
    simp only [tport, EStateM.run, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, set, MonadStateOf.set, EStateM.set]
    refine ⟨⟨hts.1, hts.2.1, ?_, hts.2.2.2⟩, trivial⟩
    intro f hf
    rcases Array.mem_push.1 hf with hf | rfl
    · exact hts.2.2.1 f hf
    · exact FndOK.of_suspect rfl

private theorem tdone_defOK {P : Fnd → Prop} (hR : RuleOK P) {ts : TS} {stop : Option String} {r' : Run}
    (hts : TSOK P ts) (h : tdone ts stop = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r' := by
  unfold tdone at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
  · cases haa : Run.addAll _ _ with
    | error _ => rw [haa] at h; cases h
    | ok r1 =>
      rw [haa] at h
      have hst := stamp_fndOK (l := 0) hR hts.2.2.1
      obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR (r := { ts.r with
          nan := (ts.acc.stamp 0).nan, rt := ts.r.rt || (ts.acc.stamp 0).rt,
          mwLvl := (ts.acc.stamp 0).lvl, awr := (ts.acc.stamp 0).awr,
          ovf := (ts.acc.stamp 0).ovf, frees := (ts.acc.stamp 0).frees,
          emu64 := (ts.acc.stamp 0).emu64, oobw := (ts.acc.stamp 0).oobw,
          tex := (ts.acc.stamp 0).tex }) hts.1 hts.2.1 hst haa
      have hww1 : WwOK r1 := by unfold WwOK; rw [addAll_rd haa]; exact hts.2.2.2.2
      cases stop <;> (cases h; exact ⟨hd1, hp1, hww1⟩)

/-- `tensorStep` preserves `DefOK P`, `PendingFndOK P`, `PendAtOK P`, and `WwOK` under `RuleOK P`
and leaves `st.ths` unchanged (discharging `htensStep` via `Tensor.anyCall_preserves` + `tport_defOK` + `tdone_defOK`). -/
theorem tensorStep_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st0 st' : GSt} {r0 r' : Run}
    {j : Nat} {s s' : FT}
    (hd : DefOK P r0) (hp : PendingFndOK P r0) (hs : PendAtOK P s) (hww : WwOK r0)
    (h : tensorStep c st0 r0 j s = .ok (s', st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ PendAtOK P s' ∧ st'.ths = st0.ths ∧ WwOK r' := by
  unfold tensorStep at h
  dsimp only at h
  have htp := tport_defOK hR c
  have hts0 : TSOK P (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) := by
    refine ⟨hd, hp, fun _ hm => by simp [tstate] at hm, fun j' ft' hg => ?_, hww⟩
    dsimp only [tstate] at hg
    rw [Std.HashMap.get?_insert] at hg
    split at hg
    · cases hg; exact hs
    · simp at hg
  have hcall := Tensor.anyCall_preserves (TSOK P) (fun _ _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (tport c) htp.1 htp.2.1 htp.2.2 j
    { name := (targs c s).2.2.2, args := (targs c s).1, shs := (targs c s).2.1,
      rty := (targs c s).2.2.1, lane := s.g.t.ctx.tidx % Tensor.SIMD,
      tidx := s.g.t.ctx.tidx, line := (insAt c s.g.t).line }
    (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) hts0
  cases hc : (Tensor.anyCall (tport c) j _).run (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) with
  | ok v ts =>
    rw [hc] at h hcall
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases htd : tdone ts none with
    | error _ => rw [htd] at h; cases h
    | ok r1 =>
      rw [htd] at h; cases h
      obtain ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hcall.1 htd
      have hft_ts : PendAtOK P (ts.fts.getD j s) := by
        rw [Std.HashMap.getD_eq_getD_getElem?]
        cases hg : ts.fts[j]? with
        | none => exact hs
        | some ft0 => exact hcall.1.2.2.2.1 j ft0 hg
      exact ⟨hd1, hp1, PendAtOK.of_eq (tpast_pendAt c _ v) hft_ts, rfl, hww1⟩
  | error e ts =>
    rw [hc] at h hcall
    cases e with
    | fallback w => simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h
    | stop w =>
      simp only [bind, Except.bind, pure, Except.pure] at h
      cases htd : tdone ts (some w) with
      | error _ => rw [htd] at h; cases h
      | ok r1 =>
        rw [htd] at h; cases h
        obtain ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hcall.1 htd
        have hft_ts : PendAtOK P (ts.fts.getD j s) := by
          rw [Std.HashMap.getD_eq_getD_getElem?]
          cases hg : ts.fts[j]? with
          | none => exact hs
          | some ft0 => exact hcall.1.2.2.2.1 j ft0 hg
        exact ⟨hd1, hp1, PendAtOK.of_eq (unseg_pendAt _) hft_ts, rfl, hww1⟩

private theorem tensorRunPost_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st0 st' : GSt}
    {r0 r' : Run} {js : List Nat} {res : EStateM.Result Tensor.Err TS Unit}
    (hth : ThsOK P st0)
    (hres : Tensor.ResPres (TSOK P) (fun _ _ => True)
      (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})) res)
    (h : tensorRunPost c st0 js res = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  cases res with
  | error e ts =>
    cases e with
    | fallback _ => simp [tensorRunPost, throw, throwThe, MonadExceptOf.throw] at h
    | stop w =>
      simp only [tensorRunPost, bind, Except.bind, pure, Except.pure] at h
      cases htd : tdone ts (some w) with
      | error _ => rw [htd] at h; cases h
      | ok r1 =>
        rw [htd] at h; cases h
        obtain ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hres.1 htd
        exact ⟨hd1, hp1, hth, hww1⟩
  | ok _ ts =>
    simp only [tensorRunPost, bind, Except.bind, pure, Except.pure] at h
    cases htd : tdone ts none with
    | error _ => rw [htd] at h; cases h
    | ok r1 =>
      rw [htd] at h; dsimp only at h
      split at h
      · cases h
      · next ths h1 =>
        split at h
        · cases h
        · next r2 h2 =>
          cases h
          obtain ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hres.1 htd
          have hr2 : r'.found = r1.found ∧ r'.pending = r1.pending ∧ r'.rd.ww = r1.rd.ww :=
            forIn_except_list_pres (fun cur : Run => cur.found = r1.found ∧ cur.pending = r1.pending ∧ cur.rd.ww = r1.rd.ww) _
              (fun _ _ hb => hb) _ r1 r' ⟨rfl, rfl, rfl⟩ h2
          have hths : ∀ z ∈ ths, YieldOK P z :=
            forIn_except_list_pres (fun a : Array (Group.Yield FT Mem) => ∀ y ∈ a, YieldOK P y) _
              (fun k a h0 => by
                have hft_k : PendAtOK P (ts.fts.getD k default) := by
                  rw [Std.HashMap.getD_eq_getD_getElem?]
                  cases hg : ts.fts[k]? with
                  | none => exact PendAtOK.default_ok
                  | some ft0 => exact hres.1.2.2.2.1 k ft0 hg
                exact ths_setBang_ok h0 k (YieldOK.lazyNext_ok (PendAtOK.of_eq (tpast_pendAt c _ none false) hft_k)))
              js st0.ths ths hth h1
          exact ⟨fun k g hk hdef => hd1 k g (hr2.1 ▸ hk) hdef,
                 fun f hf => hp1 f (hr2.2.1 ▸ hf),
                 hths,
                 by unfold WwOK StWwOK; rw [hr2.2.2]; exact hww1⟩

/-- `tensorRun` preserves `DefOK P`, `PendingFndOK P`, `ThsOK P`, and `WwOK` under `RuleOK P`
(discharging `htensRun` via `Tensor.runConv_preserves` / `Tensor.runMatmul_preserves` +
`tport_defOK` + `tdone_defOK`). -/
theorem tensorRun_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st0 st' : GSt} {r0 r' : Run}
    {js : List Nat} {site : Nat}
    (hd : DefOK P r0) (hp : PendingFndOK P r0) (hth : ThsOK P st0) (hww : WwOK r0)
    (h : tensorRun c st0 r0 js site = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  unfold tensorRun at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have htp := tport_defOK hR c
  have hfts0 : ∀ j ft, (js.foldl (fun m j => m.insert j st0.ths[j]!.state) ({} : Std.HashMap Nat FT)).get? j = some ft → PendAtOK P ft := by
    suffices ∀ (l : List Nat) (m : Std.HashMap Nat FT),
        (∀ j ft, m.get? j = some ft → PendAtOK P ft) →
        ∀ j ft, (l.foldl (fun m j => m.insert j st0.ths[j]!.state) m).get? j = some ft → PendAtOK P ft from
      this js {} (fun _ _ hg => by simp at hg)
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons k l ih =>
      intro m hm
      simp only [List.foldl_cons]
      apply ih
      intro j ft hg
      rw [Std.HashMap.get?_insert] at hg
      split at hg
      · cases hg; exact (ths_getBang_ok hth k).state_ok
      · exact hm j ft hg
  have hts0 : TSOK P (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})) :=
    ⟨hd, hp, fun _ hm => by simp [tstate] at hm, hfts0, hww⟩
  split at h
  · next ta tw td coop _ =>
    refine tensorRunPost_defOK hR (r0 := r0) hth ?_ h
    exact Tensor.runConv_preserves (TSOK P) (fun _ _ => True)
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (tport c) htp.1 htp.2.1 htp.2.2 ta tw td coop site _ _ hts0
  · next ops slots v2 _ _ =>
    refine tensorRunPost_defOK hR (r0 := r0) hth ?_ h
    exact Tensor.runMatmul_preserves (TSOK P) (fun _ _ => True)
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (tport c) htp.1 htp.2.1 htp.2.2 ops slots v2 site _ _ hts0
  · cases h

private theorem actRunPost_defOK {P : Fnd → Prop} (hR : RuleOK P) {j : Nat} {st0 st' : GSt}
    {r0 r' : Run} {res : Res}
    (hd0 : DefOK P r0) (hp0 : PendingFndOK P r0) (hth0 : ThsOK P st0) (hww0 : WwOK r0) (hres0 : ResOK P res)
    (hpost : actRunPost j st0 r0 res = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  unfold actRunPost at hpost
  simp only [bind, Except.bind, pure, Except.pure] at hpost
  have hfs1 : ∀ f ∈ (res.acc.stamp 0).fs, FndOK P f := stamp_fndOK hR hres0.1
  let r2 : Run := { r0 with ms := res.ms, nan := (res.acc.stamp 0).nan, rt := r0.rt || (res.acc.stamp 0).rt,
                            mwLvl := (res.acc.stamp 0).lvl, awr := (res.acc.stamp 0).awr,
                            ovf := (res.acc.stamp 0).ovf, frees := (res.acc.stamp 0).frees,
                            emu64 := (res.acc.stamp 0).emu64, tex := (res.acc.stamp 0).tex,
                            dx := (res.acc.stamp 0).dx, tr := (res.acc.stamp 0).tr,
                            mw := r0.mw + res.acc.mw * (if res.acc.mw == 0 then 0 else
                              res.ms.fold (fun n _ (x : MemSh × AddrSpace) => if x.2 == 2 then n else n + x.1.size) 0) }
  have hr3_eq : (if (res.acc.stamp 0).syncTaint then
      { r2 with rd := { r2.rd with syncTaintTg := r2.rd.syncTaintTg || (res.acc.stamp 0).syncTaint,
                                   syncTaintDev := r2.rd.syncTaintDev || (r2.rc.usesAtomics && (res.acc.stamp 0).syncTaint) } }
    else r2).found = r0.found ∧
    (if (res.acc.stamp 0).syncTaint then
      { r2 with rd := { r2.rd with syncTaintTg := r2.rd.syncTaintTg || (res.acc.stamp 0).syncTaint,
                                   syncTaintDev := r2.rd.syncTaintDev || (r2.rc.usesAtomics && (res.acc.stamp 0).syncTaint) } }
    else r2).pending = r0.pending ∧
    (if (res.acc.stamp 0).syncTaint then
      { r2 with rd := { r2.rd with syncTaintTg := r2.rd.syncTaintTg || (res.acc.stamp 0).syncTaint,
                                   syncTaintDev := r2.rd.syncTaintDev || (r2.rc.usesAtomics && (res.acc.stamp 0).syncTaint) } }
    else r2).rd.ww = r0.rd.ww := by
    split <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if (res.acc.stamp 0).syncTaint then
      { r2 with rd := { r2.rd with syncTaintTg := r2.rd.syncTaintTg || (res.acc.stamp 0).syncTaint,
                                   syncTaintDev := r2.rd.syncTaintDev || (r2.rc.usesAtomics && (res.acc.stamp 0).syncTaint) } }
    else r2) = r3 at hr3_eq hpost
  cases haa : r3.addAll (res.acc.stamp 0).fs with
  | error e => rw [haa] at hpost; cases hpost
  | ok r4 =>
    rw [haa] at hpost
    simp only [Except.ok.injEq, Prod.mk.injEq] at hpost
    obtain ⟨rfl, rfl⟩ := hpost
    have hd3 : DefOK P r3 := by intro k g hk hd; rw [hr3_eq.1] at hk; exact hd0 k g hk hd
    have hp3 : PendingFndOK P r3 := by intro f hf; exact hp0 f (hr3_eq.2.1 ▸ hf)
    obtain ⟨hd4, hp4⟩ := addAll_fnd_inv hR hd3 hp3 hfs1 haa
    exact ⟨hd4, hp4, ths_setBang_ok hth0 j hres0.2,
           by unfold WwOK StWwOK; rw [addAll_rd haa, hr3_eq.2.2]; exact hww0⟩

private theorem actRun_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    (s : FT) (st0 : GSt) (r0 : Run) (j : Nat) {st' : GSt} {r' : Run}
    (hd0 : DefOK P r0) (hp0 : PendingFndOK P r0) (hth0 : ThsOK P st0) (hs : PendAtOK P s) (hww0 : WwOK r0)
    (hact : actRun c j s st0 r0 = Except.ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  unfold actRun at hact
  refine actRunPost_defOK hR (r0 := { r0 with ms := {} }) hd0 hp0 hth0 hww0 ?_ hact
  exact fnext_resOK hR c _ _ _ hs (fun _ hm => by simp at hm)

private theorem except_bind_ok {ε α β} (a : α) (f : α → Except ε β) :
    Except.bind (.ok a) f = f a := rfl

private theorem except_bind_err {ε α β} (e : ε) (f : α → Except ε β) :
    Except.bind (.error e) f = .error e := rfl

private theorem act_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run}
    {j : Nat} {st' : GSt} {r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (ha : act c st r j = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  have hyj : YieldOK P st.ths[j]! := ths_getBang_ok hth j
  have hth_clr : ThsOK P { st with ths := st.ths.set! j default } :=
    ths_setBang_ok hth j YieldOK.default_ok
  unfold act at ha
  dsimp only at ha
  simp only [bind, pure, Except.pure] at ha
  cases hthj : st.ths[j]! with
  | fence _ _ _ s =>
    rw [hthj] at ha hyj; dsimp only at ha
    split at ha
    · cases hts : tensorStep c { st with ths := st.ths.set! j default } r j s with
      | error e => rw [hts, except_bind_err] at ha; cases ha
      | ok tres =>
        rw [hts, except_bind_ok] at ha
        obtain ⟨s1, st1, r1⟩ := tres
        obtain ⟨hd1, hp1, hs1, hths1, hww1⟩ := tensorStep_defOK hR hr hp hyj hww hts
        have hth1 : ThsOK P st1 := fun y hy => hth_clr y (hths1 ▸ hy)
        dsimp only at ha
        split at ha
        · cases ha; exact ⟨hd1, hp1, ths_setBang_ok hth1 j hs1, hww1⟩
        · exact actRun_defOK hR s1 { st1 with cur := j } r1 j hd1 hp1 hth1 hs1 hww1 ha
    · cases hf : s.fence with
      | none =>
        rw [hf] at ha; dsimp only at ha
        exact actRun_defOK hR { s with fence := none }
          { st with ths := st.ths.set! j default, cur := j } r j hr hp hth_clr hyj hww ha
      | some sem =>
        rw [hf] at ha; dsimp only at ha
        exact actRun_defOK hR { s with fence := none }
          { st with ths := st.ths.set! j default, cur := j }
          { r with rd := r.rd.syncFence j sem } j hr hp hth_clr hyj
          (by unfold WwOK StWwOK; rw [syncFence_ww]; exact hww) ha
  | load l n line s k =>
    rw [hthj] at ha hyj; dsimp only at ha
    cases hml : r.memLoad st.mem l n (fun _ => "shared load fault") with
    | error e => rw [hml, except_bind_err] at ha; cases ha
    | ok ml =>
      rw [hml, except_bind_ok] at ha
      have hml_eq := memLoad_pres hml
      have hml_rd := memLoad_rd hml
      have hd1 : DefOK P ml.1 := by intro k g hk hd; rw [hml_eq.1] at hk; exact hr k g hk hd
      have hp1 : PendingFndOK P ml.1 := by intro f hf; exact hp f (hml_eq.2.1 ▸ hf)
      have hww1 : WwOK ml.1 := by unfold WwOK; rw [hml_rd]; exact hww
      have hpost : ∀ (r1 : Run) (s1 : FT),
          (Except.bind (r1.access j s1 l n false false line st.mem) fun ar =>
            actRun c j (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1)
          = Except.ok (st', r') → DefOK P r1 → PendingFndOK P r1 → WwOK r1 → PendAtOK P s1 →
          DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
        intro r1 s1 h1 hdr1 hpr1 hwwr1 hs1
        cases hacc : r1.access j s1 l n false false line st.mem with
        | error e => rw [hacc, except_bind_err] at h1; cases h1
        | ok ar =>
          rw [hacc, except_bind_ok] at h1
          obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR hdr1 hpr1 hwwr1 hacc
          exact actRun_defOK hR (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 j
            hd2 hp2 hth_clr (hyj.2 ar.2 ml.2 (PendAtOK.of_eq hpa2 hs1)) hww2 h1
      cases hnan : s.nanLd with
      | none => rw [hnan] at ha; dsimp only at ha; rw [except_bind_ok] at ha; exact hpost ml.1 s ha hd1 hp1 hww1 hyj.1
      | some ty =>
        rw [hnan] at ha; dsimp only at ha
        have hrec := recordDevRead_pres ml.1 st.mem l.alloc (l.off - 3) (l.off + n + 3)
        have hd1' : DefOK P (ml.1.recordDevRead st.mem l.alloc (l.off - 3) (l.off + n + 3)) := by
          intro k g hk hd; rw [hrec.1] at hk; exact hd1 k g hk hd
        have hp1' : PendingFndOK P (ml.1.recordDevRead st.mem l.alloc (l.off - 3) (l.off + n + 3)) := by
          intro f hf; exact hp1 f (hrec.2.1 ▸ hf)
        have hww1' : WwOK (ml.1.recordDevRead st.mem l.alloc (l.off - 3) (l.off + n + 3)) := by
          unfold WwOK; rw [hrec.2.2.1]; exact hww1
        split at ha
        · rw [except_bind_err] at ha; cases ha
        · rw [except_bind_ok] at ha; exact hpost _ _ ha hd1' hp1' hww1' hyj.1
        · rw [except_bind_ok] at ha; exact hpost _ _ ha hd1' hp1' hww1' hyj.1
  | store l bs line s =>
    rw [hthj] at ha hyj; dsimp only at ha
    cases hms : r.memStore st.mem l bs (fun _ => "shared store fault") with
    | error e => rw [hms, except_bind_err] at ha; cases ha
    | ok ms =>
      rw [hms, except_bind_ok] at ha
      have hms_eq := memStore_pres hms
      have hms_rd := memStore_rd hms
      have hd1 : DefOK P ms.1 := by intro k g hk hd; rw [hms_eq.1] at hk; exact hr k g hk hd
      have hp1 : PendingFndOK P ms.1 := by intro f hf; exact hp f (hms_eq.2.1 ▸ hf)
      have hww1 : WwOK ms.1 := by unfold WwOK; rw [hms_rd]; exact hww
      cases hacc : ms.1.access j s l bs.size true false line ms.2 with
      | error e => rw [hacc, except_bind_err] at ha; cases ha
      | ok ar =>
        rw [hacc, except_bind_ok] at ha
        obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR hd1 hp1 hww1 hacc
        exact actRun_defOK hR ar.2 { st with ths := st.ths.set! j default, mem := ms.2, cur := j } ar.1 j
          hd2 hp2 hth_clr (PendAtOK.of_eq hpa2 hyj) hww2 ha
  | atomic l n upd _ _ line s k =>
    rw [hthj] at ha hyj; dsimp only at ha
    cases hml : r.memLoad st.mem l n (fun _ => "atomic fault") with
    | error e => rw [hml, except_bind_err] at ha; cases ha
    | ok ml =>
      rw [hml, except_bind_ok] at ha
      have hml_eq := memLoad_pres hml
      have hml_rd := memLoad_rd hml
      have hd1 : DefOK P ml.1 := by intro k g hk hd; rw [hml_eq.1] at hk; exact hr k g hk hd
      have hp1 : PendingFndOK P ml.1 := by intro f hf; exact hp f (hml_eq.2.1 ▸ hf)
      have hww1 : WwOK ml.1 := by unfold WwOK; rw [hml_rd]; exact hww
      cases hpA : s.pendAt with
      | none => rw [hpA] at ha; cases ha
      | some p =>
        rw [hpA] at ha; dsimp only at ha
        have hsp_ok : ∀ rt, PendAtOK P { s with pendAt := some p, rtaint := rt } := by
          intro rt q hq; exact hyj.1 q (hpA.trans hq)
        cases hupd : upd ml.2 with
        | none =>
          rw [hupd] at ha
          have hne : (RaceDet.AKind.load == .rmw) = false := rfl
          rw [hne, Bool.false_and, Bool.or_false] at ha
          let r_rd := { ml.1 with rd := ml.1.rd.syncAtomic j (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off) .load p.sem }
          have hd1_rd : DefOK P r_rd := hd1
          have hp1_rd : PendingFndOK P r_rd := hp1
          have hww1_rd : WwOK r_rd := by unfold WwOK StWwOK; dsimp only [r_rd]; rw [syncAtomic_ww]; exact hww1
          cases hacc : r_rd.access j { s with pendAt := some p, rtaint := p.taint } l n false true line st.mem with
          | error e =>
            dsimp only [r_rd] at hacc
            rw [hacc, except_bind_err] at ha; cases ha
          | ok ar =>
            dsimp only [r_rd] at hacc
            rw [hacc, except_bind_ok] at ha
            obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR hd1_rd hp1_rd hww1_rd hacc
            exact actRun_defOK hR (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 j
              hd2 hp2 hth_clr (hyj.2 ar.2 ml.2 (PendAtOK.of_eq hpa2 (hsp_ok _))) hww2 ha
        | some nw =>
          rw [hupd] at ha; dsimp only at ha
          split at ha
          · cases ha
          · let r_rd := { ml.1 with rd := ml.1.rd.syncAtomic j (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off) (if p.storeOnly then .store else .rmw) p.sem }
            have hww1_rd : WwOK r_rd := by unfold WwOK StWwOK; dsimp only [r_rd]; rw [syncAtomic_ww]; exact hww1
            cases hms : r_rd.memStore st.mem l nw (fun _ => "atomic fault") with
            | error e =>
              dsimp only [r_rd] at hms
              rw [hms, except_bind_err] at ha; cases ha
            | ok ms =>
              dsimp only [r_rd] at hms
              rw [hms, except_bind_ok] at ha
              have hms_eq := memStore_pres hms
              have hms_rd := memStore_rd hms
              have hd1' : DefOK P ms.1 := by intro k g hk hd; rw [hms_eq.1] at hk; exact hd1 k g hk hd
              have hp1' : PendingFndOK P ms.1 := by intro f hf; exact hp1 f (hms_eq.2.1 ▸ hf)
              have hww1' : WwOK ms.1 := by unfold WwOK; rw [hms_rd]; exact hww1_rd
              cases hacc : ms.1.access j { s with pendAt := some p, rtaint := p.taint || ((if p.storeOnly then RaceDet.AKind.store else .rmw) == .rmw && p.cmpTaint) } l n true true line ms.2 with
              | error e =>
                rw [hacc, except_bind_err] at ha; cases ha
              | ok ar =>
                rw [hacc, except_bind_ok] at ha
                obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR hd1' hp1' hww1' hacc
                exact actRun_defOK hR (k ar.2 ml.2) { st with ths := st.ths.set! j default, mem := ms.2, cur := j } ar.1 j
                  hd2 hp2 hth_clr (hyj.2 ar.2 ml.2 (PendAtOK.of_eq hpa2 (hsp_ok _))) hww2 ha
  | fault f line s =>
    rw [hthj] at ha hyj
    cases f with
    | unsupported w =>
      dsimp only at ha
      split at ha
      · cases ha; exact ⟨hr, hp, ths_setBang_ok hth_clr j (PendAtOK.of_eq (unseg_pendAt s) hyj), hww⟩
      · cases ha
    | _ => cases ha
  | coll _ _ _ _ _ _ | barrier _ _ _ _ | spin _ _ _ _ | done _ => simp only [hthj] at ha; cases ha

private theorem tensorFire_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run}
    {st' : GSt} {r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (hfire : tensorFire c st r = .ok (some (st', r'))) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  unfold tensorFire at hfire
  dsimp only at hfire
  simp only [bind, Except.bind, pure, Except.pure] at hfire
  split at hfire
  · split at hfire
    · simp only [throw, throwThe, MonadExceptOf.throw] at hfire; cases hfire
    · cases htu : tensorUniform st r _ _ _ with
      | error e => rw [htu] at hfire; cases hfire
      | ok uo =>
        rw [htu] at hfire
        cases uo with
        | some r1 =>
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hfire
          obtain ⟨rfl, rfl⟩ := hfire
          obtain ⟨hd1, hp1, hrd1⟩ := tensorUniform_fnd_defOK hR hr hp htu
          exact ⟨hd1, hp1, hth, by unfold WwOK; rw [hrd1]; exact hww⟩
        | none =>
          cases htr : tensorRun c st r _ _ with
          | error e => rw [htr] at hfire; cases hfire
          | ok tr =>
            rw [htr] at hfire
            simp only [Except.ok.injEq, Option.some.injEq] at hfire
            subst hfire
            exact tensorRun_defOK hR hr hp hth hww htr
  · have hloop : ∀ (gs : List Nat) (curSt : GSt) (curR : Run) (a o : Bool)
        (res : Option (Option (GSt × Run)) × GSt × Run × Bool × Bool),
        DefOK P curR → PendingFndOK P curR → ThsOK P curSt → WwOK curR →
        forIn (m := Except String) gs ((none : Option (Option (GSt × Run))), curSt, curR, a, o) (fun g stp =>
          let lanes := sgLanes st.ths.size g
          match bestSite stp.2.1.ths lanes with
          | some site =>
            let js := (collLanes stp.2.1.ths lanes site).map (·.1)
            if !js.all (stp.2.1.ths[·]!.state.tens) then
              Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, true))
            else
              Except.bind (if stp.2.2.2.2 then Except.error "a tensor run and another collective fire in one round" else Except.ok Unit.unit) fun _ =>
                Except.bind (tensorUniform stp.2.1 stp.2.2.1 js lanes site) fun
                  | some r' => Except.ok (ForInStep.done (some (some (stp.2.1, r')), stp.2.1, stp.2.2.1, true, stp.2.2.2.2))
                  | none =>
                    Except.bind (tensorRun c stp.2.1 stp.2.2.1 js site) fun (curSt', curR') =>
                      if curR'.done then
                        Except.ok (ForInStep.done (some (some (curSt', curR')), curSt', curR', true, stp.2.2.2.2))
                      else Except.ok (ForInStep.yield (none, curSt', curR', true, stp.2.2.2.2))
          | none => Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, stp.2.2.2.2))) = .ok res →
        (∀ st1 r1, res.1 = some (some (st1, r1)) → DefOK P r1 ∧ PendingFndOK P r1 ∧ ThsOK P st1 ∧ WwOK r1) ∧
        (res.1 = none → DefOK P res.2.2.1 ∧ PendingFndOK P res.2.2.1 ∧ ThsOK P res.2.1 ∧ WwOK res.2.2.1) := by
      intro gs
      induction gs with
      | nil =>
        intro curSt curR a o res hd0 hp0 hth0 hww0 hfl
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfl
        subst hfl
        exact ⟨fun _ _ h => (by cases h), fun _ => ⟨hd0, hp0, hth0, hww0⟩⟩
      | cons g gs ih =>
        intro curSt curR a o res hd0 hp0 hth0 hww0 hfl
        rw [List.forIn_cons] at hfl
        simp only [bind, Except.bind, pure, Except.pure] at hfl
        cases hbs : bestSite curSt.ths (sgLanes st.ths.size g) with
        | none =>
          rw [hbs] at hfl; dsimp only at hfl
          exact ih curSt curR a o res hd0 hp0 hth0 hww0 hfl
        | some site =>
          rw [hbs] at hfl; dsimp only at hfl
          cases hall : !((collLanes curSt.ths (sgLanes st.ths.size g) site).map (·.1)).all (curSt.ths[·]!.state.tens) with
          | true =>
            simp only [hall, ↓reduceIte] at hfl
            exact ih curSt curR a true res hd0 hp0 hth0 hww0 hfl
          | false =>
            simp only [hall, Bool.false_eq_true, ↓reduceIte] at hfl
            cases ho : o with
            | true => simp only [ho, ↓reduceIte] at hfl; cases hfl
            | false =>
              simp only [ho, Bool.false_eq_true, ↓reduceIte] at hfl
              cases htu : tensorUniform curSt curR ((collLanes curSt.ths (sgLanes st.ths.size g) site).map (·.1)) (sgLanes st.ths.size g) site with
              | error e => rw [htu] at hfl; cases hfl
              | ok uo =>
                rw [htu] at hfl; dsimp only at hfl
                cases uo with
                | some r1 =>
                  simp only [Except.ok.injEq] at hfl
                  subst hfl
                  exact ⟨fun _ _ he => (by
                    cases he
                    obtain ⟨hd1, hp1, hrd1⟩ := tensorUniform_fnd_defOK hR hd0 hp0 htu
                    exact ⟨hd1, hp1, hth0, by unfold WwOK; rw [hrd1]; exact hww0⟩),
                    fun hn => (by cases hn)⟩
                | none =>
                  cases htr : tensorRun c curSt curR ((collLanes curSt.ths (sgLanes st.ths.size g) site).map (·.1)) site with
                  | error e => rw [htr] at hfl; cases hfl
                  | ok tr =>
                    rw [htr] at hfl; dsimp only at hfl
                    obtain ⟨hd1, hp1, hth1, hww1⟩ := tensorRun_defOK hR hd0 hp0 hth0 hww0 htr
                    cases hdn : tr.2.done with
                    | true =>
                      simp only [hdn, ↓reduceIte, Except.ok.injEq] at hfl
                      subst hfl
                      exact ⟨fun _ _ he => (by cases he; exact ⟨hd1, hp1, hth1, hww1⟩), fun hn => (by cases hn)⟩
                    | false =>
                      simp only [hdn, Bool.false_eq_true, ↓reduceIte] at hfl
                      exact ih tr.1 tr.2 true false res hd1 hp1 hth1 hww1 hfl
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfire
    cases hfor : forIn (m := Except String) (List.range' [0:(st.ths.size + SIMD - 1) / SIMD].start [0:(st.ths.size + SIMD - 1) / SIMD].size [0:(st.ths.size + SIMD - 1) / SIMD].step)
        ((none : Option (Option (GSt × Run))), st, r, false, false) _ with
    | error e => rw [hfor] at hfire; cases hfire
    | ok res =>
      rw [hfor] at hfire
      have hfor' : forIn (m := Except String) (List.range' [0:(st.ths.size + SIMD - 1) / SIMD].start [0:(st.ths.size + SIMD - 1) / SIMD].size [0:(st.ths.size + SIMD - 1) / SIMD].step)
          ((none : Option (Option (GSt × Run))), st, r, false, false) (fun g stp =>
            let lanes := sgLanes st.ths.size g
            match bestSite stp.2.1.ths lanes with
            | some site =>
              let js := (collLanes stp.2.1.ths lanes site).map (·.1)
              if !js.all (stp.2.1.ths[·]!.state.tens) then
                Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, true))
              else
                Except.bind (if stp.2.2.2.2 then Except.error "a tensor run and another collective fire in one round" else Except.ok Unit.unit) fun _ =>
                  Except.bind (tensorUniform stp.2.1 stp.2.2.1 js lanes site) fun
                    | some r' => Except.ok (ForInStep.done (some (some (stp.2.1, r')), stp.2.1, stp.2.2.1, true, stp.2.2.2.2))
                    | none =>
                      Except.bind (tensorRun c stp.2.1 stp.2.2.1 js site) fun (curSt', curR') =>
                        if curR'.done then
                          Except.ok (ForInStep.done (some (some (curSt', curR')), curSt', curR', true, stp.2.2.2.2))
                        else Except.ok (ForInStep.yield (none, curSt', curR', true, stp.2.2.2.2))
            | none => Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, stp.2.2.2.2))) = .ok res := by
        rw [← hfor]; congr 1; funext g stp
        dsimp only
        cases bestSite stp.2.1.ths (sgLanes st.ths.size g) with
        | none => rfl
        | some site =>
          dsimp only
          cases !((collLanes stp.2.1.ths (sgLanes st.ths.size g) site).map (·.1)).all (stp.2.1.ths[·]!.state.tens) with
          | true => rfl
          | false =>
            cases stp.2.2.2.2 with
            | true => rfl
            | false =>
              cases tensorUniform stp.2.1 stp.2.2.1 ((collLanes stp.2.1.ths (sgLanes st.ths.size g) site).map (·.1)) (sgLanes st.ths.size g) site with
              | error _ => rfl
              | ok uo =>
                cases uo with
                | some _ => rfl
                | none =>
                  cases tensorRun c stp.2.1 stp.2.2.1 ((collLanes stp.2.1.ths (sgLanes st.ths.size g) site).map (·.1)) site with
                  | error _ => rfl
                  | ok tr => cases tr.2.done <;> rfl
      have hl := hloop _ st r false false res hr hp hth hww hfor'
      cases hres1 : res.1 with
      | some ret =>
        simp only [hres1, Except.ok.injEq] at hfire
        exact hl.1 st' r' (by rw [hres1, hfire])
      | none =>
        simp only [hres1] at hfire
        split at hfire
        · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hfire
          obtain ⟨rfl, rfl⟩ := hfire
          exact hl.2 hres1
        · cases hfire

/-- Every move of `runTgStep` preserves `DefOK P`, `PendingFndOK P`, `ThsOK P`, and `WwOK` under `RuleOK P`
with zero external hypotheses on `fnext` or `Tensor` (`hfnext`, `htensStep`, and `htensRun` are all
discharged via `FinderSoundFnext.fnext_resOK`, `tensorStep_defOK`, and `tensorRun_defOK`). -/
theorem runTgStep_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTgStep c st r = .ok step) :
    DefOK P (stepRun step) ∧ PendingFndOK P (stepRun step) ∧ ThsOK P (stepSt step) ∧ WwOK (stepRun step) := by
  have hnone : runTgIdle c st r = Except.ok step →
      DefOK P (stepRun step) ∧ PendingFndOK P (stepRun step) ∧ ThsOK P (stepSt step) ∧ WwOK (stepRun step) := by
    intro hn
    unfold runTgIdle at hn
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hn
    split at hn
    · cases htfc : tensorFire c st r with
      | error e => rw [htfc] at hn; cases hn
      | ok tfo =>
        rw [htfc] at hn; dsimp only at hn
        cases tfo with
        | some pair =>
          dsimp only at hn
          have hpair := tensorFire_defOK hR hr hp hth hww htfc
          split at hn <;> (cases hn; exact hpair)
        | none =>
          dsimp only at hn
          cases hsbc : simdBarCheck st r with
          | error e => rw [hsbc] at hn; cases hn
          | ok r1 =>
            rw [hsbc] at hn; dsimp only at hn
            obtain ⟨hd1, hp1, hrd1⟩ := simdBarCheck_fnd_defOK hR hr hp hsbc
            have hww1 : WwOK r1 := by unfold WwOK; rw [hrd1]; exact hww
            split at hn
            · cases hn; exact ⟨hd1, hp1, hth, hww1⟩
            · cases hfc : fireColl c st with
              | ok st' =>
                rw [hfc] at hn; dsimp only at hn; cases hn
                exact ⟨hd1, hp1, fireColl_thsOK hth hfc,
                       by unfold WwOK StWwOK; dsimp only [stepRun]; rw [fired_ww, hrd1]; exact hww⟩
              | error e =>
                rw [hfc] at hn
                rcases e with ⟨e1, e2⟩
                cases e1 with
                | fault _ _ _ f => cases f <;> cases hn
                | _ => cases hn
    · split at hn
      · cases hn; exact ⟨hr, hp, hth, hww⟩
      · split at hn
        · cases hloop : forIn (m := Except String) st.ths PUnit.unit _ with
          | error e => rw [hloop] at hn; cases hn
          | ok _ =>
            rw [hloop] at hn; dsimp only at hn
            cases hfl : r.flush with
            | error e => rw [hfl] at hn; cases hn
            | ok r1 =>
              rw [hfl] at hn; dsimp only at hn
              obtain ⟨hd1, hp1, hww1⟩ := flush_fnd_defOK hR hr hp hww hfl
              cases hfin : r1.finalize with
              | error e => rw [hfin] at hn; cases hn
              | ok r2 =>
                rw [hfin] at hn; cases hn
                obtain ⟨hd2, hp2, hww2⟩ := finalize_fnd_defOK hR hd1 hp1 hww1 hfin
                exact ⟨hd2, hp2, hth, hww2⟩
        · cases hbc : barrierCheck st r with
          | error e => rw [hbc] at hn; cases hn
          | ok r1 =>
            rw [hbc] at hn; dsimp only at hn
            obtain ⟨hd1, hp1, hrd1⟩ := barrierCheck_fnd_defOK hR hr hp hbc
            have hww1 : WwOK r1 := by unfold WwOK; rw [hrd1]; exact hww
            split at hn
            · cases hn; exact ⟨hd1, hp1, hth, hww1⟩
            · cases hfl : r1.flush with
              | error e => rw [hfl] at hn; cases hn
              | ok r2 =>
                rw [hfl] at hn; dsimp only at hn
                obtain ⟨hd2, hp2, hww2⟩ := flush_fnd_defOK hR hd1 hp1 hww1 hfl
                cases hfb : Group.fireBarrier lazyNext st with
                | ok st' =>
                  rw [hfb] at hn; dsimp only at hn; cases hn
                  exact ⟨hd2, hp2, fireBarrier_thsOK hth hfb,
                         by unfold WwOK StWwOK; dsimp only [stepRun]; rw [barrier_ww]; exact hww2⟩
                | error e =>
                  rw [hfb] at hn
                  rcases e with ⟨e1, e2⟩
                  cases e1 with
                  | fault _ _ _ f => cases f <;> cases hn
                  | _ => cases hn
  unfold runTgStep at h
  dsimp only at h
  simp only [bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hff : Group.firstFrom st.ths st.cur with
  | some j =>
    rw [hff] at h; dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨hr, hp, hth, hww⟩
      · split at h
        · cases h; exact ⟨hr, hp, hth, hww⟩
        · cases ha : act c st r j with
          | error e => rw [ha] at h; cases h
          | ok ar =>
            rw [ha] at h; dsimp only [Except.bind] at h
            have har := act_defOK hR hr hp hth hww ha
            split at h <;> (cases h; exact har)
    · cases ha : act c st r j with
      | error e => rw [ha] at h; cases h
      | ok ar =>
        rw [ha] at h; dsimp only [Except.bind] at h
        have har := act_defOK hR hr hp hth hww ha
        split at h <;> (cases h; exact har)
  | none =>
    rw [hff] at h; dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨hr, hp, hth, hww⟩
      · cases hw : Group.wake lazyNext Concrete.bytes st with
        | some st1 => rw [hw] at h; cases h; exact ⟨hr, hp, wake_thsOK hth hw, hww⟩
        | none => rw [hw] at h; exact hnone (by simpa only [Except.bind] using h)
    · cases hw : Group.wake lazyNext Concrete.bytes st with
      | some st1 => rw [hw] at h; cases h; exact ⟨hr, hp, wake_thsOK hth hw, hww⟩
      | none => rw [hw] at h; exact hnone (by simpa only [Except.bind] using h)

private theorem actRunPost_hz_mono {j : Nat} {st0 st' : GSt} {r0 r' : Run} {res : Res}
    (hv0 : HzValid r0.hz) (hpost : actRunPost j st0 r0 res = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  unfold actRunPost at hpost
  simp only [bind, Except.bind, pure, Except.pure] at hpost
  let r2 : Run := { r0 with ms := res.ms, nan := (res.acc.stamp 0).nan, rt := r0.rt || (res.acc.stamp 0).rt,
                            mwLvl := (res.acc.stamp 0).lvl, awr := (res.acc.stamp 0).awr,
                            ovf := (res.acc.stamp 0).ovf, frees := (res.acc.stamp 0).frees,
                            emu64 := (res.acc.stamp 0).emu64, tex := (res.acc.stamp 0).tex,
                            dx := (res.acc.stamp 0).dx, tr := (res.acc.stamp 0).tr,
                            mw := r0.mw + res.acc.mw * (if res.acc.mw == 0 then 0 else
                              res.ms.fold (fun n _ (x : MemSh × AddrSpace) => if x.2 == 2 then n else n + x.1.size) 0) }
  have hr3_hz : (if (res.acc.stamp 0).syncTaint then
      { r2 with rd := { r2.rd with syncTaintTg := r2.rd.syncTaintTg || (res.acc.stamp 0).syncTaint,
                                   syncTaintDev := r2.rd.syncTaintDev || (r2.rc.usesAtomics && (res.acc.stamp 0).syncTaint) } }
    else r2).hz = r0.hz := by split <;> rfl
  generalize (if (res.acc.stamp 0).syncTaint then
      { r2 with rd := { r2.rd with syncTaintTg := r2.rd.syncTaintTg || (res.acc.stamp 0).syncTaint,
                                   syncTaintDev := r2.rd.syncTaintDev || (r2.rc.usesAtomics && (res.acc.stamp 0).syncTaint) } }
    else r2) = r3 at hr3_hz hpost
  cases haa : r3.addAll (res.acc.stamp 0).fs with
  | error e => rw [haa] at hpost; cases hpost
  | ok r4 =>
    rw [haa] at hpost
    simp only [Except.ok.injEq, Prod.mk.injEq] at hpost
    obtain ⟨_, rfl⟩ := hpost
    have hf := addAll_hz_fields haa
    rw [hr3_hz] at hf
    exact ⟨hzValid_of_fields hv0 hf.1 hf.2.1 hf.2.2, hzMono_of_fields hv0.1 hf.1 hf.2.1 hf.2.2⟩

private theorem actRun_hz_mono {c : Cfg} (s : FT) (st0 : GSt) (r0 : Run) (j : Nat) {st' : GSt} {r' : Run}
    (hv0 : HzValid r0.hz)
    (hact : actRun c j s st0 r0 = Except.ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  unfold actRun at hact
  exact actRunPost_hz_mono (r0 := { r0 with ms := {} }) hv0 hact

private theorem act_hz_mono {c : Cfg} {st : GSt} {r : Run} {j : Nat} {st' : GSt} {r' : Run}
    (hv : HzValid r.hz)
    (ha : act c st r j = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz := by
  unfold act at ha
  dsimp only at ha
  simp only [bind, pure, Except.pure] at ha
  cases hth : st.ths[j]! with
  | fence _ _ _ s =>
    rw [hth] at ha; dsimp only at ha
    split at ha
    · cases hts : tensorStep c { st with ths := st.ths.set! j default } r j s with
      | error e => rw [hts, except_bind_err] at ha; cases ha
      | ok tres =>
        rw [hts, except_bind_ok] at ha
        obtain ⟨s1, st1, r1⟩ := tres
        obtain ⟨hv1, hm1⟩ := tensorStep_hz_mono hv hts
        dsimp only at ha
        split at ha
        · cases ha; exact ⟨hv1, hm1⟩
        · obtain ⟨hv2, hm2⟩ := actRun_hz_mono s1 { st1 with cur := j } r1 j hv1 ha
          exact ⟨hv2, hm1.trans hm2⟩
    · cases hf : s.fence with
      | none =>
        rw [hf] at ha; dsimp only at ha
        exact actRun_hz_mono { s with fence := none }
          { st with ths := st.ths.set! j default, cur := j } r j hv ha
      | some sem =>
        rw [hf] at ha; dsimp only at ha
        exact actRun_hz_mono { s with fence := none }
          { st with ths := st.ths.set! j default, cur := j }
          { r with rd := r.rd.syncFence j sem } j hv ha
  | load l n line s k =>
    rw [hth] at ha; dsimp only at ha
    cases hml : r.memLoad st.mem l n (fun _ => "shared load fault") with
    | error e => rw [hml, except_bind_err] at ha; cases ha
    | ok ml =>
      rw [hml, except_bind_ok] at ha
      have hml_hz := (memLoad_pres hml).2.2.2
      have hpost : ∀ (r1 : Run) (s1 : FT), r1.hz = r.hz →
          (Except.bind (r1.access j s1 l n false false line st.mem) fun ar =>
            actRun c j (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1)
          = Except.ok (st', r') → HzValid r'.hz ∧ HzMono r.hz r'.hz := by
        intro r1 s1 hr1_hz h1
        have hv1 : HzValid r1.hz := by rw [hr1_hz]; exact hv
        cases hacc : r1.access j s1 l n false false line st.mem with
        | error e => rw [hacc, except_bind_err] at h1; cases h1
        | ok ar =>
          rw [hacc, except_bind_ok] at h1
          have ha1 := access_hzRec hv1 hacc
          rw [hr1_hz] at ha1
          obtain ⟨hv2, hm2⟩ := actRun_hz_mono (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 j ha1.2.2.1 h1
          exact ⟨hv2, ha1.2.2.2.trans hm2⟩
      cases hnan : s.nanLd with
      | none => rw [hnan] at ha; dsimp only at ha; rw [except_bind_ok] at ha; exact hpost ml.1 s hml_hz ha
      | some ty =>
        rw [hnan] at ha; dsimp only at ha
        have hrec_hz : (ml.1.recordDevRead st.mem l.alloc (l.off - 3) (l.off + n + 3)).hz = r.hz :=
          (recordDevRead_pres ml.1 st.mem l.alloc (l.off - 3) (l.off + n + 3)).2.2.2.trans hml_hz
        split at ha
        · rw [except_bind_err] at ha; cases ha
        · rw [except_bind_ok] at ha; exact hpost _ _ hrec_hz ha
        · rw [except_bind_ok] at ha; exact hpost _ _ hrec_hz ha
  | store l bs line s =>
    rw [hth] at ha; dsimp only at ha
    cases hms : r.memStore st.mem l bs (fun _ => "shared store fault") with
    | error e => rw [hms, except_bind_err] at ha; cases ha
    | ok ms =>
      rw [hms, except_bind_ok] at ha
      have hms_hz := (memStore_pres hms).2.2.2
      have hv1 : HzValid ms.1.hz := by rw [hms_hz]; exact hv
      cases hacc : ms.1.access j s l bs.size true false line ms.2 with
      | error e => rw [hacc, except_bind_err] at ha; cases ha
      | ok ar =>
        rw [hacc, except_bind_ok] at ha
        have ha1 := access_hzRec hv1 hacc
        rw [hms_hz] at ha1
        obtain ⟨hv2, hm2⟩ := actRun_hz_mono ar.2 { st with ths := st.ths.set! j default, mem := ms.2, cur := j } ar.1 j ha1.2.2.1 ha
        exact ⟨hv2, ha1.2.2.2.trans hm2⟩
  | atomic l n upd _ _ line s k =>
    rw [hth] at ha; dsimp only at ha
    cases hml : r.memLoad st.mem l n (fun _ => "atomic fault") with
    | error e => rw [hml, except_bind_err] at ha; cases ha
    | ok ml =>
      rw [hml, except_bind_ok] at ha
      have hml_hz := (memLoad_pres hml).2.2.2
      have hv1 : HzValid ml.1.hz := by rw [hml_hz]; exact hv
      cases hpA : s.pendAt with
      | none => rw [hpA] at ha; cases ha
      | some p =>
        rw [hpA] at ha; dsimp only at ha
        cases hupd : upd ml.2 with
        | none =>
          rw [hupd] at ha
          have hne : (RaceDet.AKind.load == .rmw) = false := rfl
          rw [hne, Bool.false_and, Bool.or_false] at ha
          let r_rd := { ml.1 with rd := ml.1.rd.syncAtomic j (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off) .load p.sem }
          have hv1_rd : HzValid r_rd.hz := hv1
          cases hacc : r_rd.access j { s with pendAt := some p, rtaint := p.taint } l n false true line st.mem with
          | error e =>
            dsimp only [r_rd] at hacc
            rw [hacc, except_bind_err] at ha; cases ha
          | ok ar =>
            dsimp only [r_rd] at hacc
            rw [hacc, except_bind_ok] at ha
            have ha1 := access_hzRec hv1_rd hacc
            have hrr : r_rd.hz = r.hz := hml_hz
            rw [hrr] at ha1
            obtain ⟨hv2, hm2⟩ := actRun_hz_mono (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 j ha1.2.2.1 ha
            exact ⟨hv2, ha1.2.2.2.trans hm2⟩
        | some nw =>
          rw [hupd] at ha; dsimp only at ha
          split at ha
          · cases ha
          · let r_rd := { ml.1 with rd := ml.1.rd.syncAtomic j (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off) (if p.storeOnly then .store else .rmw) p.sem }
            cases hms : r_rd.memStore st.mem l nw (fun _ => "atomic fault") with
            | error e =>
              dsimp only [r_rd] at hms
              rw [hms, except_bind_err] at ha; cases ha
            | ok ms =>
              dsimp only [r_rd] at hms
              rw [hms, except_bind_ok] at ha
              have hms_hz := (memStore_pres hms).2.2.2
              have hv1' : HzValid ms.1.hz := by rw [hms_hz]; exact hv1
              cases hacc : ms.1.access j { s with pendAt := some p, rtaint := p.taint || ((if p.storeOnly then RaceDet.AKind.store else .rmw) == .rmw && p.cmpTaint) } l n true true line ms.2 with
              | error e =>
                rw [hacc, except_bind_err] at ha; cases ha
              | ok ar =>
                rw [hacc, except_bind_ok] at ha
                have ha1 := access_hzRec hv1' hacc
                have hrr : r_rd.hz = r.hz := hml_hz
                rw [hms_hz, hrr] at ha1
                obtain ⟨hv2, hm2⟩ := actRun_hz_mono (k ar.2 ml.2) { st with ths := st.ths.set! j default, mem := ms.2, cur := j } ar.1 j ha1.2.2.1 ha
                exact ⟨hv2, ha1.2.2.2.trans hm2⟩
  | fault f line s =>
    rw [hth] at ha
    cases f with
    | unsupported w =>
      dsimp only at ha
      split at ha
      · cases ha; exact ⟨hv, HzMono.refl hv.1⟩
      · cases ha
    | _ => cases ha
  | coll _ _ _ _ _ _ | barrier _ _ _ _ | spin _ _ _ _ | done _ => simp only [hth] at ha; cases ha

private theorem tensorFire_hz_mono {c : Cfg} {st : GSt} {r : Run} {st' : GSt} {r' : Run}
    (hv : HzValid r.hz)
    (hfire : tensorFire c st r = .ok (some (st', r'))) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz := by
  unfold tensorFire at hfire
  dsimp only at hfire
  simp only [bind, Except.bind, pure, Except.pure] at hfire
  split at hfire
  · split at hfire
    · simp only [throw, throwThe, MonadExceptOf.throw] at hfire; cases hfire
    · cases htu : tensorUniform st r _ _ _ with
      | error e => rw [htu] at hfire; cases hfire
      | ok uo =>
        rw [htu] at hfire
        cases uo with
        | some r1 =>
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hfire
          obtain ⟨_, rfl⟩ := hfire
          have hf := tensorUniform_hz htu
          exact ⟨hzValid_of_fields hv hf.1 hf.2.1 hf.2.2, hzMono_of_fields hv.1 hf.1 hf.2.1 hf.2.2⟩
        | none =>
          cases htr : tensorRun c st r _ _ with
          | error e => rw [htr] at hfire; cases hfire
          | ok tr =>
            rw [htr] at hfire
            simp only [Except.ok.injEq, Option.some.injEq] at hfire
            subst hfire
            exact tensorRun_hz_mono hv htr
  · have hloop : ∀ (gs : List Nat) (curSt : GSt) (curR : Run) (a o : Bool)
        (res : Option (Option (GSt × Run)) × GSt × Run × Bool × Bool),
        HzValid curR.hz → HzMono r.hz curR.hz →
        forIn (m := Except String) gs ((none : Option (Option (GSt × Run))), curSt, curR, a, o) (fun g stp =>
          let lanes := sgLanes st.ths.size g
          match bestSite stp.2.1.ths lanes with
          | some site =>
            let js := (collLanes stp.2.1.ths lanes site).map (·.1)
            if !js.all (stp.2.1.ths[·]!.state.tens) then
              Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, true))
            else
              Except.bind (if stp.2.2.2.2 then Except.error "a tensor run and another collective fire in one round" else Except.ok Unit.unit) fun _ =>
                Except.bind (tensorUniform stp.2.1 stp.2.2.1 js lanes site) fun
                  | some r' => Except.ok (ForInStep.done (some (some (stp.2.1, r')), stp.2.1, stp.2.2.1, true, stp.2.2.2.2))
                  | none =>
                    Except.bind (tensorRun c stp.2.1 stp.2.2.1 js site) fun (curSt', curR') =>
                      if curR'.done then
                        Except.ok (ForInStep.done (some (some (curSt', curR')), curSt', curR', true, stp.2.2.2.2))
                      else Except.ok (ForInStep.yield (none, curSt', curR', true, stp.2.2.2.2))
          | none => Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, stp.2.2.2.2))) = .ok res →
        (∀ st1 r1, res.1 = some (some (st1, r1)) → HzValid r1.hz ∧ HzMono r.hz r1.hz) ∧
        (res.1 = none → HzValid res.2.2.1.hz ∧ HzMono r.hz res.2.2.1.hz) := by
      intro gs
      induction gs with
      | nil =>
        intro curSt curR a o res hvc hmc hfl
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfl
        subst hfl
        exact ⟨fun _ _ h => (by cases h), fun _ => ⟨hvc, hmc⟩⟩
      | cons g gs ih =>
        intro curSt curR a o res hvc hmc hfl
        rw [List.forIn_cons] at hfl
        simp only [bind, Except.bind, pure, Except.pure] at hfl
        cases hbs : bestSite curSt.ths (sgLanes st.ths.size g) with
        | none =>
          rw [hbs] at hfl; dsimp only at hfl
          exact ih curSt curR a o res hvc hmc hfl
        | some site =>
          rw [hbs] at hfl; dsimp only at hfl
          cases hall : !((collLanes curSt.ths (sgLanes st.ths.size g) site).map (·.1)).all (curSt.ths[·]!.state.tens) with
          | true =>
            simp only [hall, ↓reduceIte] at hfl
            exact ih curSt curR a true res hvc hmc hfl
          | false =>
            simp only [hall, Bool.false_eq_true, ↓reduceIte] at hfl
            cases ho : o with
            | true => simp only [ho, ↓reduceIte] at hfl; cases hfl
            | false =>
              simp only [ho, Bool.false_eq_true, ↓reduceIte] at hfl
              cases htu : tensorUniform curSt curR ((collLanes curSt.ths (sgLanes st.ths.size g) site).map (·.1)) (sgLanes st.ths.size g) site with
              | error e => rw [htu] at hfl; cases hfl
              | ok uo =>
                rw [htu] at hfl; dsimp only at hfl
                cases uo with
                | some r1 =>
                  simp only [Except.ok.injEq] at hfl
                  subst hfl
                  have hf := tensorUniform_hz htu
                  exact ⟨fun _ _ he => (by
                    cases he
                    exact ⟨hzValid_of_fields hvc hf.1 hf.2.1 hf.2.2,
                           hmc.trans (hzMono_of_fields hvc.1 hf.1 hf.2.1 hf.2.2)⟩),
                    fun hn => (by cases hn)⟩
                | none =>
                  cases htr : tensorRun c curSt curR ((collLanes curSt.ths (sgLanes st.ths.size g) site).map (·.1)) site with
                  | error e => rw [htr] at hfl; cases hfl
                  | ok tr =>
                    rw [htr] at hfl; dsimp only at hfl
                    obtain ⟨hv1, hm1⟩ := tensorRun_hz_mono hvc htr
                    cases hdn : tr.2.done with
                    | true =>
                      simp only [hdn, ↓reduceIte, Except.ok.injEq] at hfl
                      subst hfl
                      exact ⟨fun _ _ he => (by cases he; exact ⟨hv1, hmc.trans hm1⟩),
                             fun hn => (by cases hn)⟩
                    | false =>
                      simp only [hdn, Bool.false_eq_true, ↓reduceIte] at hfl
                      exact ih tr.1 tr.2 true false res hv1 (hmc.trans hm1) hfl
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfire
    cases hfor : forIn (m := Except String) (List.range' [0:(st.ths.size + SIMD - 1) / SIMD].start [0:(st.ths.size + SIMD - 1) / SIMD].size [0:(st.ths.size + SIMD - 1) / SIMD].step)
        ((none : Option (Option (GSt × Run))), st, r, false, false) _ with
    | error e => rw [hfor] at hfire; cases hfire
    | ok res =>
      rw [hfor] at hfire
      have hfor' : forIn (m := Except String) (List.range' [0:(st.ths.size + SIMD - 1) / SIMD].start [0:(st.ths.size + SIMD - 1) / SIMD].size [0:(st.ths.size + SIMD - 1) / SIMD].step)
          ((none : Option (Option (GSt × Run))), st, r, false, false) (fun g stp =>
            let lanes := sgLanes st.ths.size g
            match bestSite stp.2.1.ths lanes with
            | some site =>
              let js := (collLanes stp.2.1.ths lanes site).map (·.1)
              if !js.all (stp.2.1.ths[·]!.state.tens) then
                Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, true))
              else
                Except.bind (if stp.2.2.2.2 then Except.error "a tensor run and another collective fire in one round" else Except.ok Unit.unit) fun _ =>
                  Except.bind (tensorUniform stp.2.1 stp.2.2.1 js lanes site) fun
                    | some r' => Except.ok (ForInStep.done (some (some (stp.2.1, r')), stp.2.1, stp.2.2.1, true, stp.2.2.2.2))
                    | none =>
                      Except.bind (tensorRun c stp.2.1 stp.2.2.1 js site) fun (curSt', curR') =>
                        if curR'.done then
                          Except.ok (ForInStep.done (some (some (curSt', curR')), curSt', curR', true, stp.2.2.2.2))
                        else Except.ok (ForInStep.yield (none, curSt', curR', true, stp.2.2.2.2))
            | none => Except.ok (ForInStep.yield (none, stp.2.1, stp.2.2.1, stp.2.2.2.1, stp.2.2.2.2))) = .ok res := by
        rw [← hfor]; congr 1; funext g stp
        dsimp only
        cases bestSite stp.2.1.ths (sgLanes st.ths.size g) with
        | none => rfl
        | some site =>
          dsimp only
          cases !((collLanes stp.2.1.ths (sgLanes st.ths.size g) site).map (·.1)).all (stp.2.1.ths[·]!.state.tens) with
          | true => rfl
          | false =>
            cases stp.2.2.2.2 with
            | true => rfl
            | false =>
              cases tensorUniform stp.2.1 stp.2.2.1 ((collLanes stp.2.1.ths (sgLanes st.ths.size g) site).map (·.1)) (sgLanes st.ths.size g) site with
              | error _ => rfl
              | ok uo =>
                cases uo with
                | some _ => rfl
                | none =>
                  cases tensorRun c stp.2.1 stp.2.2.1 ((collLanes stp.2.1.ths (sgLanes st.ths.size g) site).map (·.1)) site with
                  | error _ => rfl
                  | ok tr => cases tr.2.done <;> rfl
      have hl := hloop _ st r false false res hv (HzMono.refl hv.1) hfor'
      cases hres1 : res.1 with
      | some ret =>
        simp only [hres1, Except.ok.injEq] at hfire
        exact hl.1 st' r' (by rw [hres1, hfire])
      | none =>
        simp only [hres1] at hfire
        split at hfire
        · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hfire
          obtain ⟨_, rfl⟩ := hfire
          exact hl.2 hres1
        · cases hfire

/-- Every move of `runTgStep` preserves `HzValid` and monotonicity (`HzMono`) of `r.hz.masks`
unconditionally (both non-tensor and tensor moves). -/
theorem runTgStep_hz_mono {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hv : HzValid r.hz)
    (h : runTgStep c st r = .ok step) :
    HzValid (stepRun step).hz ∧ HzMono r.hz (stepRun step).hz := by
  have hnone : runTgIdle c st r = Except.ok step →
      HzValid (stepRun step).hz ∧ HzMono r.hz (stepRun step).hz := by
    intro hn
    unfold runTgIdle at hn
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hn
    split at hn
    · cases htfc : tensorFire c st r with
      | error e => rw [htfc] at hn; cases hn
      | ok tfo =>
        rw [htfc] at hn; dsimp only at hn
        cases tfo with
        | some pair =>
          dsimp only at hn
          have hpair := tensorFire_hz_mono hv htfc
          split at hn <;> (cases hn; exact hpair)
        | none =>
          dsimp only at hn
          cases hsbc : simdBarCheck st r with
          | error e => rw [hsbc] at hn; cases hn
          | ok r1 =>
            rw [hsbc] at hn; dsimp only at hn
            have hf1 := simdBarCheck_hz hsbc
            split at hn
            · cases hn
              exact ⟨hzValid_of_fields hv hf1.1 hf1.2.1 hf1.2.2,
                     hzMono_of_fields hv.1 hf1.1 hf1.2.1 hf1.2.2⟩
            · cases hfc : fireColl c st with
              | ok st' =>
                rw [hfc] at hn; dsimp only at hn; cases hn
                exact ⟨hzValid_of_fields hv hf1.1 hf1.2.1 hf1.2.2,
                       hzMono_of_fields hv.1 hf1.1 hf1.2.1 hf1.2.2⟩
              | error e =>
                rw [hfc] at hn
                rcases e with ⟨e1, e2⟩
                cases e1 with
                | fault _ _ _ f => cases f <;> cases hn
                | _ => cases hn
    · split at hn
      · cases hn; exact ⟨hv, HzMono.refl hv.1⟩
      · split at hn
        · cases hloop : forIn (m := Except String) st.ths PUnit.unit _ with
          | error e => rw [hloop] at hn; cases hn
          | ok _ =>
            rw [hloop] at hn; dsimp only at hn
            cases hfl : r.flush with
            | error e => rw [hfl] at hn; cases hn
            | ok r1 =>
              rw [hfl] at hn; dsimp only at hn
              have hf1 := flush_hz hfl
              cases hfin : r1.finalize with
              | error e => rw [hfin] at hn; cases hn
              | ok r2 =>
                rw [hfin] at hn; cases hn
                have hf2 := finalize_hz hfin
                exact ⟨hzValid_of_fields hv (hf2.1.trans hf1.1) (hf2.2.1.trans hf1.2.1) (hf2.2.2.trans hf1.2.2),
                       hzMono_of_fields hv.1 (hf2.1.trans hf1.1) (hf2.2.1.trans hf1.2.1) (hf2.2.2.trans hf1.2.2)⟩
        · cases hbc : barrierCheck st r with
          | error e => rw [hbc] at hn; cases hn
          | ok r1 =>
            rw [hbc] at hn; dsimp only at hn
            have hf1 := barrierCheck_hz hbc
            split at hn
            · cases hn
              exact ⟨hzValid_of_fields hv hf1.1 hf1.2.1 hf1.2.2,
                     hzMono_of_fields hv.1 hf1.1 hf1.2.1 hf1.2.2⟩
            · cases hfl : r1.flush with
              | error e => rw [hfl] at hn; cases hn
              | ok r2 =>
                rw [hfl] at hn; dsimp only at hn
                have hf2 := flush_hz hfl
                cases hfb : Group.fireBarrier lazyNext st with
                | ok st' =>
                  rw [hfb] at hn; dsimp only at hn; cases hn
                  exact ⟨hzValid_of_fields hv (hf2.1.trans hf1.1) (hf2.2.1.trans hf1.2.1) (hf2.2.2.trans hf1.2.2),
                         hzMono_of_fields hv.1 (hf2.1.trans hf1.1) (hf2.2.1.trans hf1.2.1) (hf2.2.2.trans hf1.2.2)⟩
                | error e =>
                  rw [hfb] at hn
                  rcases e with ⟨e1, e2⟩
                  cases e1 with
                  | fault _ _ _ f => cases f <;> cases hn
                  | _ => cases hn
  unfold runTgStep at h
  dsimp only at h
  simp only [bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hff : Group.firstFrom st.ths st.cur with
  | some j =>
    rw [hff] at h; dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨hv, HzMono.refl hv.1⟩
      · split at h
        · cases h; exact ⟨hv, HzMono.refl hv.1⟩
        · cases ha : act c st r j with
          | error e => rw [ha] at h; cases h
          | ok ar =>
            rw [ha] at h; dsimp only [Except.bind] at h
            have har := act_hz_mono hv ha
            split at h <;> (cases h; exact har)
    · cases ha : act c st r j with
      | error e => rw [ha] at h; cases h
      | ok ar =>
        rw [ha] at h; dsimp only [Except.bind] at h
        have har := act_hz_mono hv ha
        split at h <;> (cases h; exact har)
  | none =>
    rw [hff] at h; dsimp only at h
    split at h
    · split at h
      · cases h; exact ⟨hv, HzMono.refl hv.1⟩
      · split at h
        · cases h; exact ⟨hv, HzMono.refl hv.1⟩
        · exact hnone (by simpa only [Except.bind] using h)
    · split at h
      · cases h; exact ⟨hv, HzMono.refl hv.1⟩
      · exact hnone (by simpa only [Except.bind] using h)

/-- Multi-step lift of `runTgStep_defOK` across `runTgFuel` by induction on `fuel`. -/
theorem runTgFuel_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    : ∀ (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd},
      DefOK P r → PendingFndOK P r → ThsOK P st → WwOK r →
      runTgFuel c fuel st r = .ok (st', r', e) →
      DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r'
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [runTgFuel] at h
  | fuel + 1, st, st', r, r', e, hr, hp, hth, hww, h => by
    unfold runTgFuel at h
    simp only [bind, Except.bind] at h
    cases hs : runTgStep c st r with
    | error err => rw [hs] at h; cases h
    | ok step =>
      rw [hs] at h
      have hstep := runTgStep_defOK hR hr hp hth hww hs
      cases step with
      | stop st1 r1 e1 =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _⟩ := h
        exact hstep
      | cont st1 r1 =>
        exact runTgFuel_defOK hR fuel hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2 h

/-- The full threadgroup loop `runTg` preserves `DefOK P r ∧ PendingFndOK P r ∧ ThsOK P st ∧ WwOK r`
under `RuleOK P`, with zero external hypotheses on `fnext` or `Tensor`. -/
theorem runTg_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st st' : GSt} {r r' : Run}
    {e : TgEnd} (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTg c st r = .ok (st', r', e)) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  runTgFuel_defOK hR _ hr hp hth hww h

/-- Multi-step lift of `runTgStep_hz_mono` across `runTgFuel` by induction on `fuel`. -/
theorem runTgFuel_hz_mono {c : Cfg}
    : ∀ (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd},
      HzValid r.hz →
      runTgFuel c fuel st r = .ok (st', r', e) →
      HzValid r'.hz ∧ HzMono r.hz r'.hz
  | 0, _, _, _, _, _, _, h => by simp [runTgFuel] at h
  | fuel + 1, st, st', r, r', e, hv, h => by
    unfold runTgFuel at h
    simp only [bind, Except.bind] at h
    cases hs : runTgStep c st r with
    | error err => rw [hs] at h; cases h
    | ok step =>
      rw [hs] at h
      have hstep := runTgStep_hz_mono hv hs
      cases step with
      | stop st1 r1 e1 =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h
        exact hstep
      | cont st1 r1 =>
        have hrest := runTgFuel_hz_mono fuel hstep.1 h
        exact ⟨hrest.1, HzMono.trans hstep.2 hrest.2⟩

/-- The full threadgroup loop `runTg` preserves `HzValid` and monotonicity (`HzMono`)
unconditionally. -/
theorem runTg_hz_mono {c : Cfg} {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hv : HzValid r.hz)
    (h : runTg c st r = .ok (st', r', e)) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  runTgFuel_hz_mono _ hv h

end AIRLean.Sem.FinderSound
