import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.MemShadowSound
import AIRLean.Sem.FinderSoundFnext
import AIRLean.Sem.Int
import AIRLean.Sem.Mem
import AIRLean.Sem.ProofUtil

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
open AIRLean.Sem.FinderSoundFnext AIRLean.Sem.ProofUtil

attribute [local irreducible] AIRLean.Sem.Finder.fnext

/-! ## Findings the finder makes -/

/-- An out-of-bounds access of shared memory is DEFINITE only on the monitor's basis, and names
the access. -/
theorem accessFnd_definite {ctx : ThreadCtx} {kind : String} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : accessFnd ctx kind line pa a q n = .ok f) :
    f.kind = kind ∧ f.alloc = some q.alloc ∧ f.offset = q.off ∧ f.bytes = n ∧
      (f.definite = true → (Basis.access pa a).Holds) := by
  unfold accessFnd at h; cases h
  exact ⟨rfl, rfl, rfl, rfl, fun hd => (Finding.access kind line pa a).sound (by simpa using hd)⟩

/-- An access through null (or the interpreter's `WILD` address) that is not a raw GPU address
faults `nullDeref` in the replay's memory, and its finding is DEFINITE only on the monitor's
basis. -/
theorem nullFnd_definite {ctx : ThreadCtx} {kind : String} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : nullFnd? ctx kind line pa a q n = some f)
    (hraw : isRaw q = false) (m : Mem) (w : Bool) :
    m.access q n w = .error (.nullDeref w) ∧ f.alloc = some 0 ∧ f.bytes = n ∧
      (f.definite = true → (Basis.access pa a).Holds) := by
  unfold nullFnd? at h; dsimp only at h; split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
    have hlt : q.off < 2 ^ 32 := by
      simp only [isRaw, hc.1.1, beq_self_eq_true, Bool.true_and, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Int.not_le, Int.not_lt] at hraw
      unfold wild at hc; omega
    exact ⟨access_null m q n w hc.1.1 hlt, rfl, rfl, fun hd => (Finding.access kind line pa a).sound (by simpa using hd)⟩
  · cases h

/-- An access through a raw GPU address the recording does not map is never DEFINITE
(`unresolved-pointer`, `non-resident`). -/
theorem rawAcc_suspect {c : Cfg} {ctx : ThreadCtx} {w : Bool} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : rawAcc c ctx w line pa a q n = some (.inl f)) :
    f.definite = false := by
  unfold rawAcc at h; split at h; · cases h
  split at h; · cases h
  cases h; rfl

/-- A misaligned access is DEFINITE only on an untainted path through an exact address that
holds no poison-like value, and only when some element is not at its natural alignment. -/
theorem misFnd_definite {L : Layout} {ctx : ThreadCtx} {line : Nat} {pa : Path} {a : Sh}
    {ty : Ty} {id : Nat} {off : Int} {n abase al : Nat}
    (h : (misFnd L ctx line pa a ty id off n abase al).definite = true) :
    pa.high = false ∧ a.isExact = true ∧ a.bad = none ∧
      (misFnd L ctx line pa a ty id off n abase al).elemAligned = 0 := by
  unfold misFnd at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, by simp [h.2]⟩

/-- A texture access out of range is never DEFINITE (a texture fault is defined behaviour). -/
theorem texFnd_oob_suspect {ann : Std.HashSet Nat} {ft : FT} {line : Nat} {w : Bool} {k : Nat}
    {coord : Array Nat} {lod sl : Nat} {f : Fnd}
    (h : texFnd ann ft line (.oob w k coord lod sl) = .ok f) : f.definite = false := by
  unfold texFnd at h; cases h; rfl

/-- A texture race finding is DEFINITE only when emitted with `exact = true` (untainted
coordinates/paths, exact texel match, and differing bytes for write/write) and carries rule
`"race-texture"`. -/
theorem texFnd_race_definite {ann : Std.HashSet Nat} {ft : FT} {line : Nat} {w ow : Bool} {k : Nat}
    {coord : Array Nat} {lod sl : Nat} {otg olid : Dim3} {oline : Nat} {exact : Bool} {f : Fnd}
    (h : texFnd ann ft line (.race w ow k coord lod sl otg olid oline exact) = .ok f)
    (hd : f.definite = true) :
    exact = true ∧ f.rule = "race-texture" ∧ f.kind = "race" := by
  unfold texFnd at h; cases h; exact ⟨hd, rfl, rfl⟩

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
  unfold conv at h; cases hbas : f.basis with
  | use p s u =>
    rw [hbas] at h hb; dsimp only at h
    cases hbad : s.bad with
    | none => simp only [hbad, stop, reduceCtorEq] at h
    | some b =>
      rw [hbad] at h; dsimp only at h
      split at h
      · split at h
        · cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
          exact .inr ⟨rfl, p, s, u, b, rfl, hbad, hd.1, hd.2⟩
        · simp only [stop, reduceCtorEq] at h
      · split at h
        · split at h; · simp only [stop, reduceCtorEq] at h
          split at h
          · cases h; exact .inl (hb hd)
          · simp only [stop, reduceCtorEq] at h
        · cases h; exact .inl (hb hd)
  | div _ _ | divOverflow _ _ _ | unreachable _ => rw [hbas] at h hb; cases h; exact .inl (hb hd)
  | access _ _ => rw [hbas] at h; simp only [stop, reduceCtorEq] at h
  | unknown =>
    rw [hbas] at h hb; dsimp only at h
    split at h
    · split at h
      · cases h; exact .inl (hb hd)
      · simp only [stop, reduceCtorEq] at h
    · simp only [stop, reduceCtorEq] at h

/-! ## The run's table of findings -/

/-- `P` does not read the fields the table stamps. -/
def Stable (P : Fnd → Prop) : Prop := ∀ f c m, P f → P { f with count := c, mw := m }

/-- Every DEFINITE finding of the run's table has `P`. -/
def DefOK (P : Fnd → Prop) (r : Run) : Prop :=
  ∀ k g, r.found.get? k = some g → g.definite = true → P g

theorem Stable.count {P : Fnd → Prop} (hP : Stable P) {f : Fnd} (c : Nat) (h : P f) :
    P { f with count := c } := by simpa using hP f c f.mw h

theorem Stable.mw {P : Fnd → Prop} (hP : Stable P) {f : Fnd} (m : Option UInt8) (h : P f) :
    P { f with mw := m } := by simpa using hP f f.count m h

theorem unbenign_defOK {P : Fnd → Prop} {r : Run} (hr : DefOK P r) (line : Nat) :
    DefOK P (r.unbenign line) := by
  intro k g hk hd; unfold Run.unbenign at hk
  split at hk
  · split at hk
    · dsimp only at hk; rw [Std.HashMap.get?_erase] at hk
      split at hk
      · cases hk
      · exact hr k g hk hd
    · exact hr k g hk hd
  · exact hr k g hk hd

/-- `Run.add1` keeps `DefOK P` when the finding it adds has `P` if DEFINITE. -/
theorem add1_defOK {P : Fnd → Prop} (hP : Stable P) {r : Run} (hr : DefOK P r) {f : Fnd}
    (hf : f.definite = true → P f) : DefOK P (r.add1 f) := by
  intro k g hk hd; unfold Run.add1 at hk; dsimp only at hk
  have hr1 : DefOK P (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) := by
    split
    · exact unbenign_defOK hr _
    · exact hr
  generalize (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) = r1 at hk hr1
  split at hk
  · exact hr1 k g hk hd
  have hfo : (if f.kind == "oob-write" then { r1 with oobw := true } else r1).found = r1.found := by split <;> rfl
  generalize (if f.kind == "oob-write" then { r1 with oobw := true } else r1) = r2 at hk hfo
  have hf2 : (if f.mw.isNone then { f with mw := some r2.mwLvl } else f).definite = true →
      P (if f.mw.isNone then { f with mw := some r2.mwLvl } else f) := by
    split
    · exact fun hd => hP.mw _ (hf hd)
    · exact hf
  generalize (if f.mw.isNone then { f with mw := some r2.mwLvl } else f) = f2 at hk hf2
  cases hg0 : r2.found.get? (f2.kind, f2.line) with
  | none =>
    simp only [hg0, Std.HashMap.get?_insert] at hk
    cases hkeq : ((f2.kind, f2.line) == k) <;> simp only [hkeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
    · rw [hfo] at hk; exact hr1 k g hk hd
    · subst hk; exact hf2 hd
  | some g0 =>
    simp only [hg0, Std.HashMap.get?_insert] at hk
    cases hkeq : ((f2.kind, f2.line) == k) <;> simp only [hkeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hk
    · rw [hfo] at hk; exact hr1 k g hk hd
    · subst hk; cases hc : (!g0.definite && f2.definite)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hd ⊢; rw [hfo] at hg0; exact hP.count _ (hr1 _ _ hg0 hd)
      · simp only [↓reduceIte]; simp only [Bool.and_eq_true] at hc; exact hP.count _ (hf2 hc.2)

private abbrev RunPres (r r' : Run) : Prop :=
  r'.racy = r.racy ∧ r'.hz = r.hz ∧ r'.pending = r.pending ∧ r'.rd = r.rd

private theorem RunPres.refl (r : Run) : RunPres r r := ⟨rfl, rfl, rfl, rfl⟩
private theorem RunPres.trans {a b c : Run} (h1 : RunPres a b) (h2 : RunPres b c) : RunPres a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem unbenign_pres (r : Run) (line : Nat) : RunPres r (r.unbenign line) := by
  unfold Run.unbenign; repeat' (first | exact RunPres.refl _ | dsimp only | split)

private theorem add1_pres (r : Run) (f : Fnd) : RunPres r (r.add1 f) := by
  unfold Run.add1; dsimp only
  have h1 : RunPres r (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) := by
    split; exact unbenign_pres r f.line; exact RunPres.refl r
  generalize (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) = r1 at h1 ⊢
  split; · exact h1
  have h2 : RunPres r (if f.kind == "oob-write" then { r1 with oobw := true } else r1) := by split <;> exact h1
  generalize (if f.kind == "oob-write" then { r1 with oobw := true } else r1) = r2 at h2 ⊢
  cases r2.found.get? _ <;> exact h2

private theorem add_pres (r : Run) (f : Fnd) : RunPres r (r.add f) := by
  unfold Run.add; repeat' (first | exact RunPres.refl _ | exact add1_pres r _ | dsimp only | split)

private theorem traced_pres (r : Run) (f : Fnd) (drop : Bool) : RunPres r (r.traced f drop) := by
  unfold Run.traced; repeat' (first | exact RunPres.refl _ | dsimp only | split)

/-- What the finding `f` adds when DEFINITE has `P`: itself, or for the use of a racing read's
value (`Fnd.raceUse`) the race with that use (`Run.add`). -/
def AddOK (P : Fnd → Prop) (racy : Array RaceDet.Info) (f : Fnd) : Prop :=
  (f.raceUse = none → f.definite = true → P f) ∧
  ∀ i what ul info, f.raceUse = some (i, what, ul) → racy[i]? = some info →
    f.definite = true → f.note = "" →
    P (raceFnd { info with suffix := .use what f.useAlloc ul } true)

theorem add_defOK {P : Fnd → Prop} (hP : Stable P) {r : Run} (hr : DefOK P r) {f : Fnd}
    (hf : AddOK P r.racy f) : DefOK P (r.add f) := by
  unfold Run.add; split
  · next i what ul hu =>
    split; · exact hr
    split
    · next info hi =>
      refine add1_defOK hP hr fun hd => ?_
      simp only [raceFnd, Bool.and_eq_true] at hd
      have e : (f.definite && f.note.isEmpty) = true := by simp [hd.1, hd.2]
      rw [e]; exact hP.mw _ (hf.2 i what ul info hu hi (by simpa using hd.1) (by simpa using hd.2))
    · exact hr
  · next hu => exact add1_defOK hP hr (hf.1 hu)

/-- An element of `Array.partition`'s second part is an element of the array. -/
theorem mem_partition_snd {α : Type} {p : α → Bool} {as : Array α} {x : α}
    (h : x ∈ (as.partition p).2) : x ∈ as := by
  unfold Array.partition at h; simp only [Id.run, bind_pure_comp] at h
  have e : (fun (a : α) (s : Array α × Array α) =>
      (if p a = true then pure (ForInStep.yield (s.fst.push a, s.snd))
       else pure (ForInStep.yield (s.fst, s.snd.push a)) : Id _)) =
      fun a s => pure (ForInStep.yield (if p a then (s.fst.push a, s.snd) else (s.fst, s.snd.push a))) :=
    funext fun a => funext fun s => by split <;> rfl
  rw [e, Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList] at h
  simp only [Functor.map] at h
  suffices ∀ (l : List α) (s : Array α × Array α), x ∈ (l.foldl (fun s a =>
      if p a then (s.fst.push a, s.snd) else (s.fst, s.snd.push a)) s).2 → x ∈ s.2 ∨ x ∈ l by
    rcases this _ _ h with h | h
    · simp at h
    · simpa using h
  intro l; induction l with
  | nil => intro s h; exact .inl h
  | cons a l ih =>
    intro s h; rcases ih _ h with h | h
    · dsimp only at h; split at h
      · exact .inl h
      · rcases Array.mem_push.1 h with h | rfl
        · exact .inl h
        · exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem a h)

private theorem addAll_fold_inv {I : Run → Prop} {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (hI : I r)
    (huses : ∀ uses : Array Fnd, I r → I { r with hz := { r.hz with uses := r.hz.uses ++ uses } })
    (hpend : ∀ r0 f, I r0 → f ∈ fs → defer = true → I { r0 with pending := r0.pending.push f })
    (hadd : ∀ r0 f, I r0 → f ∈ fs → I ((r0.add f).traced f drop))
    (hdone : ∀ r0 d, I r0 → I { r0 with done := d })
    (h : r.addAll fs defer drop = .ok r') : I r' := by
  unfold Run.addAll at h; simp only [Except.ok.injEq] at h; subst h
  have hsub : ∀ f ∈ (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)).2, f ∈ fs := by
    split
    · exact fun _ hf => hf
    · exact fun _ hf => mem_partition_snd hf
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr at hsub ⊢
  obtain ⟨uses, fs'⟩ := pr
  have hr1 : I (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) := by
    split
    · exact hI
    · exact huses uses hI
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at hr1 ⊢
  apply hdone; rw [← Array.foldl_toList]
  have hfold : ∀ (l : List Fnd) (acc : Run), I acc → (∀ f ∈ l, f ∈ fs) →
      I (l.foldl (fun r0 f => if defer && r0.tgUninit f then { r0 with pending := r0.pending.push f } else (r0.add f).traced f drop) acc) := by
    intro l; induction l with
    | nil => intro acc h0 _; exact h0
    | cons f rest ih =>
      intro acc h0 hmem
      have hfm : f ∈ fs := hmem f List.mem_cons_self
      refine ih _ ?_ (fun g hg => hmem g (List.mem_cons_of_mem f hg))
      cases hd : (defer && acc.tgUninit f) with
      | true => simp only [hd, ↓reduceIte]; simp only [Bool.and_eq_true] at hd; exact hpend acc f h0 hfm hd.1
      | false => simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hadd acc f h0 hfm
  exact hfold fs'.toList r1 hr1 (fun f hf => hsub f (Array.mem_toList_iff.1 hf))

/-- `Run.addAll` keeps `DefOK P`: a finding it does not add (a use of a seeded byte, a use of
uninitialised threadgroup memory held to the end of the threadgroup) adds nothing yet. -/
theorem addAll_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run} (hr : DefOK P r)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, AddOK P r.racy f)
    (h : r.addAll fs defer drop = .ok r') : DefOK P r' :=
  (addAll_fold_inv (I := fun x => DefOK P x ∧ x.racy = r.racy) ⟨hr, rfl⟩
    (fun _ h0 => h0) (fun _ _ h0 _ _ => h0)
    (fun r0 f ⟨h0, h1⟩ hfm => by
      have hadd := add_defOK hP h0 (h1 ▸ hf f hfm)
      refine ⟨fun k g hk hd => ?_, (traced_pres _ _ _).1.trans ((add_pres r0 f).1.trans h1)⟩
      unfold Run.traced at hk; repeat' (first | exact hadd k g hk hd | split at hk))
    (fun _ _ h0 => h0) h).1

/-! ## Bounds of shared memory against the replay's memory -/

/-- `sharedAcc` gives an allocation's info exactly when the access lies within it. -/
theorem sharedAcc_eq_some (c : Cfg) (q : Ptr) (n : Nat) (i : AInfo) :
    sharedAcc c q n = some i ↔
      c.shared.get? q.alloc = some i ∧ 0 ≤ q.off ∧ q.off + n ≤ i.size := by
  unfold sharedAcc; split
  · next j hj =>
    split
    · next hin => simp only [Option.some.injEq]; exact ⟨fun e => e ▸ ⟨hj, hin⟩, fun ⟨e, _⟩ => Option.some.inj (hj.symm.trans e)⟩
    · next hout => simp only [reduceCtorEq, false_iff, not_and]; intro e h1 h2; rw [hj] at e; cases e; exact hout ⟨h1, h2⟩
  · next hj => exact ⟨fun h => (by cases h), fun ⟨e, _⟩ => (by rw [hj] at e; cases e)⟩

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
  have hacc := access_live m q n w a ha hl; rw [hs] at hacc
  have hspec := sharedAcc_eq_some c q n i
  refine ⟨?_, fun hsome => ?_⟩
  · rw [hacc]; constructor
    · intro hn; have : ¬(0 ≤ q.off ∧ q.off + n ≤ i.size) := fun hin => by rw [hspec.2 ⟨hq, hin⟩] at hn; cases hn
      simp [this]
    · intro he; split at he; · cases he
      next hout =>
        cases e : sharedAcc c q n with
        | none => rfl
        | some j => obtain ⟨hj, hin⟩ := (sharedAcc_eq_some c q n j).1 e; rw [hq] at hj; cases hj; exact absurd hin hout
  · obtain ⟨-, hin⟩ := hspec.1 hsome; rw [hacc]; simp only [hin, and_self, ↓reduceIte]; exact ⟨_, _, rfl⟩

/-! ## Stops -/

theorem act_fault {c : Cfg} {st : GSt} {r : Run} {j : Nat} {f : Fault} {line : Nat} {s : FT}
    (h : st.ths[j]! = .fault f line s) (hf : ∀ w, f = .unsupported w → w.startsWith stopMark = false) :
    ∃ e, act c st r j = .error e := by
  unfold act; simp only [h]; cases f with
  | unsupported w => simp only [hf w rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

theorem act_stop {c : Cfg} {st : GSt} {r : Run} {j : Nat} {w : String} {line : Nat} {s : FT}
    (h : st.ths[j]! = .fault (.unsupported w) line s) (hw : w.startsWith stopMark = true) :
    ∃ st' r', act c st r j = .ok (st', r') ∧ r'.stopped.isSome ∧ r'.done = true ∧
      r'.found = r.found := by
  unfold act; simp only [h, hw, ↓reduceIte]; exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-! ## Access sets (`Run.hzRec`, `Run.access`) -/

/-- Byte `j` of access-set mask `k = (alloc, kind)` (0 if the mask has not been allocated yet). -/
def hzByte (hz : Hz) (k : Nat × Nat) (j : Nat) : UInt8 :=
  match hz.masks.get? k with | some m => byteAt m j | none => 0

/-- Access-set kind code: 2 for atomic, 1 for write, 0 for read. -/
def hzKind (write atomic : Bool) : Nat := if atomic then 2 else if write then 1 else 0

/-- Access-set bit: 2 for tainted, 1 for exact. -/
def hzBit (taint : Bool) : UInt8 := if taint then 2 else 1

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

private theorem u8_or_two_and_one (a : UInt8) : (a ||| 2) &&& 1 = a &&& 1 := by sem_u8_ext

theorem HzMono.refl {h : Hz} (hl : h.log = none) : HzMono h h := ⟨hl, hl, rfl, fun _ _ => u8_and_self _⟩

theorem HzMono.trans {h1 h2 h3 : Hz} (h12 : HzMono h1 h2) (h23 : HzMono h2 h3) : HzMono h1 h3 := by
  refine ⟨h12.1, h23.2.1, h23.2.2.1.trans h12.2.2.1, fun k j => ?_⟩
  have a := h12.2.2.2 k j; have b := h23.2.2.2 k j
  rw [← a, u8_and_assoc, b]

private theorem hzValid_of_fields {h1 h2 : Hz} (hv : HzValid h1)
    (hm : h2.masks = h1.masks) (ht : h2.track = h1.track) (hl : h2.log = h1.log) : HzValid h2 :=
  ⟨hl.trans hv.1, ht ▸ hv.2.1, hm ▸ hv.2.2.1, ht ▸ hm ▸ hv.2.2.2⟩

private theorem hzMono_of_fields {h1 h2 : Hz} (hl1 : h1.log = none)
    (hm : h2.masks = h1.masks) (ht : h2.track = h1.track) (hl : h2.log = h1.log) : HzMono h1 h2 :=
  ⟨hl1, hl.trans hl1, ht, fun k j => by simp only [hzByte, hm, u8_and_self]⟩

private theorem map_get?_insert_erase {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (ms : Std.HashMap α β) (key k : α) (v : β) :
    ((ms.erase key).insert key v).get? k = if key == k then some v else ms.get? k := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase]
  cases (key == k) <;> simp

private theorem hzRec_cases {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat) (write atomic taint : Bool) :
    (match r.hz.track.get? l.alloc with
     | none => (r.hzRec l n write atomic taint) = r
     | some size =>
       if n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc) then
         (r.hzRec l n write atomic taint) = r
       else
         let key := (l.alloc, hzKind write atomic)
         let m0 := (r.hz.masks.get? key).getD (Shadow.fillBytes 0 size)
         let m' := Shadow.setBytes m0 l.off (l.off + n) 0xFF (hzBit taint)
         r.hzRec l n write atomic taint = { r with hz := { r.hz with masks := (r.hz.masks.erase key).insert key m' } } ∧
         m0.size = size ∧ m0.size < USize.size ∧ m'.size = size ∧ ∀ j, byteAt m0 j = hzByte r.hz key j) := by
  unfold Run.hzRec
  cases htrk : r.hz.track.get? l.alloc with
  | none => rfl
  | some size =>
    dsimp only
    cases hcond : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hv.1]
      let key := (l.alloc, hzKind write atomic)
      let m0 := (r.hz.masks.get? key).getD (Shadow.fillBytes 0 size)
      have hm0_sz : m0.size = size := by
        dsimp only [m0]; cases hcur : r.hz.masks.get? key with
        | none => exact size_fillBytes 0 size
        | some cur => exact hv.2.2.2 l.alloc _ size cur htrk hcur
      have hm0_lt : m0.size < USize.size := hm0_sz ▸ hv.2.1 l.alloc size htrk
      refine ⟨rfl, hm0_sz, hm0_lt, by rw [size_setBytes m0 _ _ _ _ hm0_lt, hm0_sz], fun j => ?_⟩
      dsimp only [m0, hzByte]; cases r.hz.masks.get? key with | none => simp [byteAt_fillBytes] | some _ => rfl

private theorem hzRec_byte {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat)
    (write atomic taint : Bool) (k : Nat × Nat) (j : Nat) :
    hzByte (r.hzRec l n write atomic taint).hz k j =
      match r.hz.track.get? l.alloc with
      | none => hzByte r.hz k j
      | some size =>
        if n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc) then hzByte r.hz k j
        else if k = (l.alloc, hzKind write atomic) ∧ l.off ≤ j ∧ j < min (l.off + n) size then
          hzByte r.hz k j ||| hzBit taint
        else hzByte r.hz k j := by
  have hc := hzRec_cases hv l n write atomic taint
  cases htrk : r.hz.track.get? l.alloc with
  | none => rw [htrk] at hc; rw [hc]
  | some size =>
    rw [htrk] at hc; dsimp only at hc ⊢
    cases hcond : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) with
    | true => simp only [hcond, ↓reduceIte] at hc ⊢; rw [hc]
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      obtain ⟨heq, hm0_sz, hm0_lt, _, hm0_byte⟩ := hc
      rw [heq]; simp only [hzByte, map_get?_insert_erase]
      by_cases hk : k = (l.alloc, hzKind write atomic)
      · subst hk; simp only [beq_self_eq_true, ↓reduceIte]
        rw [byteAt_setBytes _ _ _ _ _ j hm0_lt, hm0_sz, hm0_byte, u8_and_ff]
        by_cases hrange : l.off ≤ j ∧ j < min (l.off + n) size <;> simp [hrange, hzByte]
      · simp only [beq_false_of_ne (Ne.symm hk), Bool.false_eq_true, ↓reduceIte, hk, false_and]

theorem hzRec_valid {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat) (write atomic taint : Bool) :
    HzValid (r.hzRec l n write atomic taint).hz := by
  have hc := hzRec_cases hv l n write atomic taint
  cases htrk : r.hz.track.get? l.alloc with
  | none => rw [htrk] at hc; rw [hc]; exact hv
  | some size =>
    rw [htrk] at hc; dsimp only at hc
    cases hcond : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) with
    | true => simp only [hcond, ↓reduceIte] at hc; rw [hc]; exact hv
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨heq, _, _, hm'_sz, _⟩ := hc; rw [heq]
      refine ⟨hv.1, hv.2.1, fun k m hm => ?_, fun id kind sz m htid hm => ?_⟩
      · rw [map_get?_insert_erase] at hm; split at hm
        · cases hm; exact hm'_sz.symm ▸ hv.2.1 l.alloc size htrk
        · exact hv.2.2.1 k m hm
      · rw [map_get?_insert_erase] at hm; split at hm
        · next heqb =>
          cases hm; have hid : l.alloc = id := congrArg Prod.fst (eq_of_beq heqb)
          subst hid; rw [htrk] at htid; cases htid; exact hm'_sz
        · exact hv.2.2.2 id kind sz m htid hm

/-- For a tracked allocation in direct mask mode (`r.hz.log = none`), `Run.hzRec` sets bit `1`
(`taint = false`) or bit `2` (`taint = true`) at every byte `j ∈ [l.off, min (l.off + n) size)`. -/
theorem hzRec_sets {r : Run} {l : Loc} {n size : Nat} {write atomic taint : Bool}
    (hv : HzValid r.hz) (htrk : r.hz.track.get? l.alloc = some size) (hn : 0 < n)
    (hview : !(l.space == 2 && r.viewHolders.contains l.alloc) = true) :
    ∀ j, l.off ≤ j → j < min (l.off + n) size →
      (hzByte (r.hzRec l n write atomic taint).hz (l.alloc, hzKind write atomic) j &&& hzBit taint) =
        hzBit taint := fun j hlo hhi => by
  have hcond : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) = false := by
    cases h1 : (l.space == 2 && r.viewHolders.contains l.alloc) <;> simp_all [Nat.ne_of_gt hn]
  rw [hzRec_byte hv l n write atomic taint (l.alloc, hzKind write atomic) j, htrk]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hlo, hhi, and_self]; exact u8_or_and_right _ _

/-- `Run.hzRec` is monotone on `Hz.masks` (never clears any recorded bit) and leaves every other
key and every byte outside `[l.off, l.off + n)` unchanged. -/
theorem hzRec_mono {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat) (write atomic taint : Bool) :
    HzMono r.hz (r.hzRec l n write atomic taint).hz ∧
    (∀ k j, k ≠ (l.alloc, hzKind write atomic) →
      hzByte (r.hzRec l n write atomic taint).hz k j = hzByte r.hz k j) ∧
    (∀ j, ¬(l.off ≤ j ∧ j < l.off + n) →
      hzByte (r.hzRec l n write atomic taint).hz (l.alloc, hzKind write atomic) j =
        hzByte r.hz (l.alloc, hzKind write atomic) j) := by
  have htrk_eq : (r.hzRec l n write atomic taint).hz.track = r.hz.track := by
    have hc := hzRec_cases hv l n write atomic taint
    cases htrk : r.hz.track.get? l.alloc <;> rw [htrk] at hc
    · rw [hc]
    · dsimp only at hc; split at hc
      · rw [hc]
      · rw [hc.1]
  refine ⟨⟨hv.1, (hzRec_valid hv l n write atomic taint).1, htrk_eq, fun k j => ?_⟩, fun k j hk => ?_, fun j hout => ?_⟩
  · rw [hzRec_byte hv]; repeat' (first | exact u8_and_self _ | exact u8_and_or_self _ _ | dsimp only | split)
  · rw [hzRec_byte hv]; cases r.hz.track.get? l.alloc <;> try rfl
    dsimp only; split
    · rfl
    · simp only [hk, false_and, ↓reduceIte]
  · rw [hzRec_byte hv]; cases r.hz.track.get? l.alloc <;> try rfl
    next size =>
      dsimp only; split; · rfl
      have hnot : ¬(l.off ≤ j ∧ j < min (l.off + n) size) := fun ⟨h1, h2⟩ => hout ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)⟩
      simp only [true_and, hnot, ↓reduceIte]

/-- Bit `1` (exact access) is set at `(k, j)` after `Run.hzRec` only if it was already set before,
or the call itself was exact (`taint = false`) on key `k` covering byte `j`. -/
theorem hzRec_exact_bit {r : Run} (hv : HzValid r.hz) (l : Loc) (n : Nat)
    (write atomic taint : Bool) (k : Nat × Nat) (j : Nat)
    (h1 : (hzByte (r.hzRec l n write atomic taint).hz k j &&& 1) ≠ 0) :
    (hzByte r.hz k j &&& 1) ≠ 0 ∨
      (taint = false ∧ k = (l.alloc, hzKind write atomic) ∧ l.off ≤ j ∧ j < l.off + n) := by
  by_cases hprev : (hzByte r.hz k j &&& 1) ≠ 0; · exact .inl hprev
  right; rw [hzRec_byte hv] at h1
  split at h1; · exact absurd h1 hprev
  split at h1; · exact absurd h1 hprev
  split at h1
  · next hhit =>
    cases ht : taint with
    | false => exact ⟨rfl, hhit.1, hhit.2.1, Nat.lt_of_lt_of_le hhit.2.2 (Nat.min_le_left _ _)⟩
    | true => rw [ht] at h1; change (hzByte r.hz k j ||| 2) &&& 1 ≠ 0 at h1; rw [u8_or_two_and_one] at h1; exact absurd h1 hprev
  · exact absurd h1 hprev

private theorem addAll_pres {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log ∧
    r'.racy = r.racy ∧ r'.rd = r.rd :=
  addAll_fold_inv (I := fun x => x.hz.masks = r.hz.masks ∧ x.hz.track = r.hz.track ∧ x.hz.log = r.hz.log ∧ x.racy = r.racy ∧ x.rd = r.rd)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ h0 => h0) (fun _ _ h0 _ _ => h0)
    (fun r0 f ⟨hm, ht, hl, hr, hrd⟩ _ =>
      let hp := (add_pres r0 f).trans (traced_pres (r0.add f) f drop)
      ⟨hp.2.1 ▸ hm, hp.2.1 ▸ ht, hp.2.1 ▸ hl, hp.1.trans hr, hp.2.2.2.trans hrd⟩)
    (fun _ _ h0 => h0) h

private theorem addAll_hz_fields {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log :=
  let hp := addAll_pres h; ⟨hp.1, hp.2.1, hp.2.2.1⟩

private theorem addAll_rd {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') : r'.rd = r.rd := (addAll_pres h).2.2.2.2

private theorem if_err_ok {α β : Type} {c : Bool} {e : α} {k : Except α β} {v : β}
    (h : (if c = true then Except.error e else k) = Except.ok v) : k = Except.ok v := by
  cases c <;> simp_all

private theorem pfRec_pres (r : Run) (s : FT) (l : Loc) (n : Nat) (write atomic trk : Bool) (line : Nat) :
    let r' := r.pfRec s l n write atomic trk line
    r'.hz = r.hz ∧ r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.rd = r.rd := by
  unfold Run.pfRec; repeat' (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | dsimp only | split)

private theorem hzRec_pres_def {r : Run} (l : Loc) (n : Nat) (write atomic taint : Bool) :
    (r.hzRec l n write atomic taint).found = r.found ∧
    (r.hzRec l n write atomic taint).pending = r.pending ∧
    (r.hzRec l n write atomic taint).racy = r.racy ∧
    (r.hzRec l n write atomic taint).rd = r.rd := by
  unfold Run.hzRec; repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | dsimp only | split)

private theorem recordDevRead_pres (r : Run) (m : Mem) (alloc lo hi : Nat) :
    let r' := r.recordDevRead m alloc lo hi
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.rd = r.rd ∧ r'.hz = r.hz := by
  unfold Run.recordDevRead; repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | dsimp only | split)

private theorem sparseAccess_pres {r r' : Run} {l : Loc} {n : Nat} {bs : Option ByteArray} {out : ByteArray}
    (h : r.sparseAccess l n bs = .ok (r', out)) :
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.hz = r.hz ∧ r'.rd = r.rd := by
  unfold Run.sparseAccess at h; dsimp only at h
  cases hget : (r.ms.modify l.alloc fun (c, a) => (c.setRange l.off (l.off + n) 0xFF 0, a)).get? l.alloc with
  | none => simp only [hget, ↓reduceIte] at h; cases h
  | some p =>
    simp only [hget] at h
    cases hover : p.1.pg.any Paged.over with
    | true => simp only [hover, ↓reduceIte] at h; cases h
    | false =>
      simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hgt : l.off + n > (r.sparse.getD l.alloc default).1.size
      · simp only [hgt, ↓reduceIte] at h; cases h
      · simp only [hgt, ↓reduceIte] at h
        cases bs <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem memLoad_pres {r r' : Run} {m : Mem} {l : Loc} {n : Nat} {why : Fault → String} {bs : ByteArray}
    (h : r.memLoad m l n why = .ok (r', bs)) :
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.hz = r.hz ∧ r'.rd = r.rd := by
  unfold Run.memLoad at h
  cases hsp : r.sparse.contains l.alloc with
  | true => simp only [hsp, ↓reduceIte] at h; exact sparseAccess_pres h
  | false =>
    simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
    cases hov : r.devOv with
    | none =>
      simp only [hov] at h
      cases hld : Concrete.bytes.load m l n with
      | error _ => rw [hld] at h; cases h
      | ok _ => rw [hld] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some ov =>
      simp only [hov] at h
      cases htg : ov.tgIds.contains l.alloc with
      | true =>
        simp only [htg, ↓reduceIte] at h
        cases hld : Concrete.bytes.load m l n with
        | error _ => rw [hld] at h; cases h
        | ok _ => rw [hld] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | false =>
        simp only [htg, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : m.access ⟨l.alloc, l.off⟩ n false with
        | error _ => rw [ha] at h; cases h
        | ok ko =>
          rw [ha] at h; dsimp only at h
          cases h0 : (n == 0 || ov.pages.isEmpty) <;>
            simp only [h0, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
            (obtain ⟨rfl, _⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem memStore_pres {r r' : Run} {m m' : Mem} {l : Loc} {bs : ByteArray} {why : Fault → String}
    (h : r.memStore m l bs why = .ok (r', m')) :
    r'.found = r.found ∧ r'.pending = r.pending ∧ r'.racy = r.racy ∧ r'.hz = r.hz ∧ r'.rd = r.rd := by
  unfold Run.memStore at h
  cases hsp : r.sparse.contains l.alloc with
  | true =>
    simp only [hsp, ↓reduceIte, Functor.map, Except.map] at h
    cases hsa : r.sparseAccess l bs.size (some bs) with
    | error _ => rw [hsa] at h; cases h
    | ok _ => rw [hsa] at h; cases h; exact sparseAccess_pres hsa
  | false =>
    simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
    cases hov : r.devOv with
    | none =>
      simp only [hov] at h
      cases hst : Concrete.bytes.store m l bs with
      | error _ => rw [hst] at h; cases h
      | ok _ => rw [hst] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some ov =>
      simp only [hov] at h
      cases htg : ov.tgIds.contains l.alloc with
      | true =>
        simp only [htg, ↓reduceIte] at h
        cases hst : Concrete.bytes.store m l bs with
        | error _ => rw [hst] at h; cases h
        | ok _ => rw [hst] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | false =>
        simp only [htg, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : m.access ⟨l.alloc, l.off⟩ bs.size true with
        | error _ => rw [ha] at h; cases h
        | ok ko =>
          rw [ha] at h; dsimp only at h
          cases h0 : (bs.size == 0) <;>
            simp only [h0, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
            (obtain ⟨rfl, _⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem ite_prop {α : Type} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ht : P a) (hf : P b) : P (if c then a else b) := by
  split <;> assumption

private abbrev ForInStepOK {ε α : Type} (I : α → Prop) : Except ε (ForInStep α) → Prop
  | .ok (.yield a) | .ok (.done a) => I a
  | .error _ => True

private abbrev ForInStepYD {ε α : Type} (I Q : α → Prop) : Except ε (ForInStep α) → Prop
  | .ok (.yield a) => I a
  | .ok (.done a) => Q a
  | .error _ => True

/-! ## Shared `Run.access` preservation combinator -/

private theorem access_run_pres {I : Run → Prop} {O : RaceDet.Out → Prop}
    {r r' : Run} {j : Nat} {s s' : FT} {l : Loc} {n : Nat} {write atomic : Bool} {line : Nat} {m : Mem}
    (hI1 : I (r.hzRec l n write atomic s.rtaint))
    (hpf : ∀ r1 s1 trk, I r1 → I (r1.pfRec s1 l n write atomic trk line))
    (hacc_rd : ∀ r2 a snapOf rd' outs,
      RaceDet.access r2.rc r2.rd a l.space l.alloc l.off n snapOf = .ok (rd', outs) →
      I r2 → I { r2 with rd := rd' } ∧ ∀ o ∈ outs, O o)
    (hadd_race : ∀ cur rnext f o, I cur → O o →
      (f.raceUse = none → f.definite = true → f = raceFnd o.info true) →
      cur.addAll #[f] = .ok rnext → I rnext)
    (hracy_push : ∀ rnext info, I rnext → I { rnext with racy := rnext.racy.push info })
    (h : r.access j s l n write atomic line m = .ok (r', s')) :
    I r' ∧ s'.pendAt = s.pendAt := by
  unfold Run.access at h
  generalize hr1_def : r.hzRec l n write atomic s.rtaint = r1 at hI1 h
  cases hq : s.quiet with
  | true =>
    simp only [hq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨hI1, rfl⟩
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    generalize hr2_def : r1.pfRec { s with quiet := false, via := none } l n write atomic
      (if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
       else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) line = r2 at h
    have hI2 : I r2 := hr2_def ▸ hpf r1 _ _ hI1
    cases hskip : (!r2.races || n == 0 || l.space > 3 ||
        !(if atomic then r1.rc.trkW.contains l.alloc || r1.rc.trkR.contains l.alloc
          else if write then r1.rc.trkW.contains l.alloc else r1.rc.trkR.contains l.alloc) ||
        (l.space == 2 && r2.viewHolders.contains l.alloc)) with
    | true =>
      simp only [hskip, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hI2, rfl⟩
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      cases hacc : RaceDet.access r2.rc r2.rd _ l.space l.alloc l.off n _ with
      | error _ => rw [hacc] at h; cases h
      | ok res =>
        rw [hacc] at h; obtain ⟨rd, outs⟩ := res
        obtain ⟨hI_rd, houts_ok⟩ := hacc_rd r2 _ _ rd outs hacc hI2
        dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        replace h := if_err_ok (if_err_ok h)
        rw [← Array.forIn_toList] at h
        cases hfor : (forIn (m := Except String) outs.toList ({ r2 with rd }, (none : Option Nat)) _) with
        | error _ => rw [hfor] at h; cases h
        | ok pair =>
          rw [hfor] at h; obtain ⟨r3, rcy⟩ := pair
          have hI3 : I r3 :=
            forIn_except_list_pres (fun st : Run × Option Nat => I st.1) _ (fun o ho ⟨cur, rc⟩ hcur => by
              have ho_ok := houts_ok o (Array.mem_toList_iff.1 ho)
              dsimp only
              refine ite_prop (ForInStepOK _) ?_ ?_
              · dsimp only [ForInStepOK]
                cases haa : cur.addAll #[if (cur.found.get? ("race", line)).any (·.definite) then raceFnd o.info true
                    else raceFnd { o.info with suffix := .unused } false] with
                | error _ => trivial
                | ok rnext =>
                  have hrn := hadd_race cur rnext _ o hcur ho_ok (fun _ hd => by
                    by_cases hdef : (cur.found.get? ("race", line)).any (·.definite) = true
                    · simp only [hdef, ↓reduceIte] at hd ⊢
                    · simp only [hdef] at hd; cases hd) haa
                  refine ite_prop (ForInStepOK _) (hracy_push rnext o.info hrn) hrn
              · dsimp only [ForInStepOK]
                cases haa : cur.addAll #[raceFnd o.info o.definite] with
                | error _ => trivial
                | ok rnext =>
                  have hrn := hadd_race cur rnext _ o hcur ho_ok (fun _ hd => by have hdef : o.definite = true := hd; rw [hdef]) haa
                  exact hrn) hI_rd hfor
          dsimp only at h
          cases rcy with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hI3, by unfold taintSuspect; split <;> rfl⟩
          | some _ =>
            dsimp only at h
            simp only [pure, Except.pure] at h
            split at h
            · cases h; exact ⟨hI3, rfl⟩
            · cases h
            · cases h; exact ⟨hI3, rfl⟩

/-- `Run.access` always records the access via `Run.hzRec` with `taint = s.rtaint` (including
quiet texture writes into a backing buffer), and preserves `HzValid` and `HzMono`. -/
theorem access_hzRec {r r' : Run} {j : Nat} {s s' : FT} {l : Loc} {n : Nat}
    {write atomic : Bool} {line : Nat} {m : Mem}
    (hv : HzValid r.hz) (h : r.access j s l n write atomic line m = .ok (r', s')) :
    r'.hz.masks = (r.hzRec l n write atomic s.rtaint).hz.masks ∧
    (r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log) ∧
    HzValid r'.hz ∧ HzMono r.hz r'.hz := by
  have hv1 := hzRec_valid hv l n write atomic s.rtaint
  have hm1 := (hzRec_mono hv l n write atomic s.rtaint).1
  have hr_hz : (r.hzRec l n write atomic s.rtaint).hz.track = r.hz.track ∧
      (r.hzRec l n write atomic s.rtaint).hz.log = r.hz.log := ⟨hm1.2.2.1, hm1.2.1.trans hv.1.symm⟩
  let r1 := r.hzRec l n write atomic s.rtaint
  have hfields := (access_run_pres (I := fun x => x.hz.masks = r1.hz.masks ∧ x.hz.track = r1.hz.track ∧ x.hz.log = r1.hz.log)
    (O := fun _ => True) ⟨rfl, rfl, rfl⟩
    (fun r0 s1 trk h0 => by have hp := (pfRec_pres r0 s1 l n write atomic trk line).1; exact ⟨hp ▸ h0.1, hp ▸ h0.2.1, hp ▸ h0.2.2⟩)
    (fun _ _ _ _ _ _ h0 => ⟨h0, fun _ _ => trivial⟩)
    (fun _ _ _ _ h0 _ _ haa => let hf := addAll_hz_fields haa; ⟨hf.1.trans h0.1, hf.2.1.trans h0.2.1, hf.2.2.trans h0.2.2⟩)
    (fun _ _ h0 => h0) h).1
  exact ⟨hfields.1, ⟨hfields.2.1.trans hr_hz.1, hfields.2.2.trans hr_hz.2⟩,
    hzValid_of_fields hv1 hfields.1 hfields.2.1 hfields.2.2,
    hm1.trans (hzMono_of_fields hv1.1 hfields.1 hfields.2.1 hfields.2.2)⟩

/-! ## Run loop invariants (`flush`, `finalize`, `barrierCheck`, `simdBarCheck`) -/

/-- Finding `f` satisfies `AddOK P racy` and any `raceUse` index it carries is in bounds of `racy`
(so pushing new entries to `racy` preserves `AddOK`). -/
def ValidAdd (P : Fnd → Prop) (racy : Array RaceDet.Info) (f : Fnd) : Prop :=
  AddOK P racy f ∧ ∀ i what ul, f.raceUse = some (i, what, ul) → i < racy.size

/-- Every deferred finding in `r.pending` satisfies `ValidAdd P r.racy`. -/
def PendingOK (P : Fnd → Prop) (r : Run) : Prop :=
  ∀ f ∈ r.pending, ValidAdd P r.racy f

theorem ValidAdd.of_no_raceUse {P : Fnd → Prop} {racy : Array RaceDet.Info} {f : Fnd}
    (hru : f.raceUse = none) (hd : f.definite = true → P f) : ValidAdd P racy f :=
  ⟨⟨fun _ => hd, fun _ _ _ _ h => by rw [hru] at h; cases h⟩, fun _ _ _ h => by rw [hru] at h; cases h⟩

theorem ValidAdd.mw {P : Fnd → Prop} (hP : Stable P) {racy : Array RaceDet.Info} {f : Fnd}
    (hv : ValidAdd P racy f) (m : Option UInt8) : ValidAdd P racy { f with mw := m } :=
  ⟨⟨fun hru hd => hP.mw m (hv.1.1 hru hd), fun i what ul inf hru hget hd hn => hv.1.2 i what ul inf hru hget hd hn⟩, hv.2⟩

/-- Parametric `Run.addAll` invariant for any pending-finding predicate `Q` implying `AddOK P`. -/
private theorem addAll_pending_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f) {r r' : Run}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, Q r.racy f)
    (h : r.addAll fs defer drop = .ok r') :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ r'.racy = r.racy ∧ r'.rd = r.rd ∧
      (defer = false → r'.pending = r.pending) :=
  addAll_fold_inv
    (I := fun x => DefOK P x ∧ (∀ f ∈ x.pending, Q x.racy f) ∧ x.racy = r.racy ∧ x.rd = r.rd ∧
      (defer = false → x.pending = r.pending))
    ⟨hr, hp, rfl, rfl, fun _ => rfl⟩
    (fun _ h0 => h0)
    (fun r0 f ⟨hd0, hp0, hr0, hrd0, _⟩ hfm hdt =>
      ⟨hd0, fun g hg => (Array.mem_push.1 hg).elim (hp0 g) (fun e => by subst e; exact hr0 ▸ hf g hfm), hr0, hrd0, fun hf0 => by rw [hf0] at hdt; cases hdt⟩)
    (fun r0 f ⟨hd0, hp0, hr0, hrd0, hpf0⟩ hfm => by
      have hadd := add_defOK hP hd0 (hr0 ▸ hQ r.racy f (hf f hfm))
      have hp' := (add_pres r0 f).trans (traced_pres (r0.add f) f drop)
      refine ⟨fun k g hk hd => ?_, fun g hg => ?_, hp'.1.trans hr0, hp'.2.2.2.trans hrd0, fun h => hp'.2.2.1.trans (hpf0 h)⟩
      · unfold Run.traced at hk; repeat' (first | exact hadd k g hk hd | split at hk)
      · rw [hp'.1]; exact hp0 g (hp'.2.2.1 ▸ hg))
    (fun _ _ h0 => h0) h

/-- `Run.flush` preserves `DefOK P` and `PendingOK P` whenever every DEFINITE write/write race
emitted by `RaceDet.St.flushWW` satisfies `P`. -/
theorem flush_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hrace : ∀ rd' outs, RaceDet.St.flushWW r.rc r.rd = .ok (rd', outs) →
      ∀ o ∈ outs, o.definite = true → P (raceFnd o.info true))
    (h : r.flush = .ok r') : DefOK P r' ∧ PendingOK P r' := by
  unfold Run.flush at h; sem_bind_cases h with res hww
  have hinv := addAll_pending_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) (r := { r with rd := res.1 }) hr hp
    (fun f hf => by
      rcases Array.mem_map.1 hf with ⟨o, ho, rfl⟩
      exact ValidAdd.of_no_raceUse rfl fun hd => by have ho' : o.definite = true := hd; rw [ho']; exact hrace res.1 res.2 hww o ho ho') h
  exact ⟨hinv.1, hinv.2.1⟩

/-- `Run.finalize` preserves `DefOK P` and drains `r.pending` (so `PendingOK P r'` holds). -/
theorem finalize_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r) (h : r.finalize = .ok r') : DefOK P r' ∧ PendingOK P r' := by
  unfold Run.finalize at h
  have hinv := addAll_pending_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) (r := { r with pending := #[] })
    hr (fun _ hm => by simp at hm)
    (fun f hf => let ⟨f0, hf0, he⟩ := Array.mem_map.1 hf; he ▸ (hp f0 (Array.mem_filter.1 hf0).1).mw hP none) h
  exact ⟨hinv.1, hinv.2.1⟩

private theorem barrierCheck_cases {st : GSt} {r r' : Run} (h : barrierCheck st r = .ok r') :
    ∃ r1,
      (r1 = r ∨ ∃ f : Fnd, f.kind = "barrier-divergence" ∧ f.rule = "barrier-divergence" ∧ f.raceUse = none ∧ r.addAll #[f] (drop := false) = .ok r1) ∧
      (r' = r1 ∨ ∃ f : Fnd, f.definite = false ∧ f.raceUse = none ∧ r1.addAll #[f] (drop := false) = .ok r') := by
  unfold barrierCheck at h; dsimp only at h
  simp only [pure, Except.pure] at h
  split at h
  · split at h
    · sem_bind_cases h with r1 h1
      split at h
      · exact ⟨r1, .inr ⟨_, rfl, rfl, rfl, h1⟩, .inr ⟨_, rfl, rfl, h⟩⟩
      · cases h; exact ⟨r', .inr ⟨_, rfl, rfl, rfl, h1⟩, .inl rfl⟩
    · split at h
      · exact ⟨r, .inl rfl, .inr ⟨_, rfl, rfl, h⟩⟩
      · cases h; exact ⟨r, .inl rfl, .inl rfl⟩
  · split at h
    · exact ⟨r, .inl rfl, .inr ⟨_, rfl, rfl, h⟩⟩
    · cases h; exact ⟨r, .inl rfl, .inl rfl⟩

private theorem simdBarCheckOne_cases {ths : Array (Group.Yield FT Mem)} {r r' : Run} {g : Nat}
    (h : simdBarCheckOne ths r g = .ok r') :
    r' = r ∨ ∃ f : Fnd, f.kind = "barrier-divergence" ∧ f.rule = "simdgroup-barrier-divergence" ∧
      f.raceUse = none ∧ r.addAll #[f] (drop := false) = .ok r' := by
  unfold simdBarCheckOne at h; dsimp only at h; simp only [pure, Except.pure] at h
  split at h; · cases h; exact .inl rfl
  split at h; · exact .inr ⟨_, rfl, rfl, rfl, h⟩
  split at h; · exact .inr ⟨_, rfl, rfl, rfl, h⟩
  cases h; exact .inl rfl

/-- `barrierCheck` preserves `DefOK P` and `PendingOK P` whenever DEFINITE barrier-divergence
findings satisfy `P` (exit-before-barrier is always SUSPECT). -/
theorem barrierCheck_defOK {P : Fnd → Prop} (hP : Stable P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : barrierCheck st r = .ok r') : DefOK P r' ∧ PendingOK P r' := by
  obtain ⟨r1, h1, h2⟩ := barrierCheck_cases h
  have hr1 : DefOK P r1 ∧ PendingOK P r1 := by
    rcases h1 with rfl | ⟨f, hk, hrl, hru, haa⟩
    · exact ⟨hr, hp⟩
    · have hi := addAll_pending_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) hr hp (fun g hg => by
        simp only [List.mem_toArray, List.mem_singleton] at hg; subst hg
        exact ValidAdd.of_no_raceUse hru (hbar g hk hrl hru)) haa
      exact ⟨hi.1, hi.2.1⟩
  rcases h2 with rfl | ⟨f, hdef, hru, haa⟩
  · exact hr1
  · have hi := addAll_pending_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) hr1.1 hr1.2 (fun g hg => by
      simp only [List.mem_toArray, List.mem_singleton] at hg; subst hg
      exact ValidAdd.of_no_raceUse hru (fun hd => by rw [hdef] at hd; cases hd)) haa
    exact ⟨hi.1, hi.2.1⟩

/-- `simdBarCheck` preserves `DefOK P` and `PendingOK P` whenever DEFINITE
`simdgroup-barrier-divergence` findings satisfy `P`. -/
theorem simdBarCheck_defOK {P : Fnd → Prop} (hP : Stable P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "simdgroup-barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : simdBarCheck st r = .ok r') : DefOK P r' ∧ PendingOK P r' := by
  unfold simdBarCheck at h
  exact foldlM_except_pres (fun a => DefOK P a ∧ PendingOK P a) (simdBarCheckOne st.ths) _ r r'
    (fun g _ acc acc' ⟨ha, hp'⟩ h1 => by
      rcases simdBarCheckOne_cases h1 with rfl | ⟨f, hk, hrl, hru, haa⟩
      · exact ⟨ha, hp'⟩
      · have hi := addAll_pending_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) ha hp' (fun x hx => by
          simp only [List.mem_toArray, List.mem_singleton] at hx; subst hx
          exact ValidAdd.of_no_raceUse hru (hbar x hk hrl hru)) haa
        exact ⟨hi.1, hi.2.1⟩) ⟨hr, hp⟩ h

private theorem tensorUniform_cases {st : GSt} {r r' : Run} {js scope : List Nat} {site : Nat}
    (h : tensorUniform st r js scope site = .ok (some r')) :
    (r'.found = r.found ∧ r'.pending = r.pending ∧ r'.rd = r.rd ∧ r'.hz = r.hz) ∨
    ∃ f : Fnd, f.kind = "barrier-divergence" ∧ f.rule = "tensor-op-uniform" ∧ f.raceUse = none ∧
      ∃ r1, r.addAll #[f] = .ok r1 ∧
        r'.found = r1.found ∧ r'.pending = r1.pending ∧ r'.rd = r1.rd ∧ r'.hz = r1.hz := by
  unfold tensorUniform at h; dsimp only at h
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  split at h; · cases h
  sem_bind_cases h with r1 haa; cases h; exact .inr ⟨_, rfl, rfl, rfl, r1, haa, rfl, rfl, rfl, rfl⟩

private theorem tensorUniform_hz {st : GSt} {r r' : Run} {js scope : List Nat} {site : Nat}
    (h : tensorUniform st r js scope site = .ok (some r')) :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  rcases tensorUniform_cases h with ⟨_, _, _, hhz⟩ | ⟨_, _, _, _, r1, haa, _, _, _, hhz⟩
  · rw [hhz]; exact ⟨rfl, rfl, rfl⟩
  · rw [hhz]; exact addAll_hz_fields haa

private theorem flush_hz {r r' : Run} (h : r.flush = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold Run.flush at h; sem_bind_cases h with res hfl; exact addAll_hz_fields (r := { r with rd := res.1 }) h

private theorem finalize_hz {r r' : Run} (h : r.finalize = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log :=
  addAll_hz_fields (r := { r with pending := #[] }) h

private theorem simdBarCheck_hz {st : GSt} {r r' : Run} (h : simdBarCheck st r = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  unfold simdBarCheck at h
  exact foldlM_except_pres (fun a => a.hz.masks = r.hz.masks ∧ a.hz.track = r.hz.track ∧ a.hz.log = r.hz.log)
    (simdBarCheckOne st.ths) _ r r' (fun _ _ acc acc' h0 h1 => by
      rcases simdBarCheckOne_cases h1 with rfl | ⟨_, _, _, _, haa⟩
      · exact h0
      · have hf := addAll_hz_fields haa; exact ⟨hf.1.trans h0.1, hf.2.1.trans h0.2.1, hf.2.2.trans h0.2.2⟩) ⟨rfl, rfl, rfl⟩ h

private theorem barrierCheck_hz {st : GSt} {r r' : Run} (h : barrierCheck st r = .ok r') :
    r'.hz.masks = r.hz.masks ∧ r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log := by
  obtain ⟨r1, h1, h2⟩ := barrierCheck_cases h
  have hf1 : r1.hz.masks = r.hz.masks ∧ r1.hz.track = r.hz.track ∧ r1.hz.log = r.hz.log := by
    rcases h1 with rfl | ⟨_, _, _, _, haa⟩; exact ⟨rfl, rfl, rfl⟩; exact addAll_hz_fields haa
  rcases h2 with rfl | ⟨_, _, _, haa⟩
  · exact hf1
  · have hf2 := addAll_hz_fields haa; exact ⟨hf2.1.trans hf1.1, hf2.2.1.trans hf1.2.1, hf2.2.2.trans hf1.2.2⟩

private theorem tdone_hz {ts : TS} {stop : Option String} {r' : Run} (h : tdone ts stop = .ok r') :
    r'.hz.masks = ts.r.hz.masks ∧ r'.hz.track = ts.r.hz.track ∧ r'.hz.log = ts.r.hz.log := by
  unfold tdone at h; dsimp only at h; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · sem_bind_cases h with r1 haa
    have hhz := addAll_hz_fields haa
    cases stop <;> (cases h; exact hhz)

/-- The resulting `Run` of a `TgStep` (whether continuing or stopping). -/
def stepRun : TgStep → Run | .cont _ r => r | .stop _ r _ => r

/-- The resulting `GSt` of a `TgStep` (whether continuing or stopping). -/
def stepSt : TgStep → GSt | .cont st _ => st | .stop st _ _ => st

/-! ## Discharged `DefOK` / `PendingFndOK` / `ThsOK` / `WwOK` closure -/

/-- Every deferred finding in `r.pending` satisfies `FndOK P`. -/
def PendingFndOK (P : Fnd → Prop) (r : Run) : Prop := ∀ f ∈ r.pending, FndOK P f

/-- Every deferred write/write entry in `S.ww` has a non-`.wwBenign` suffix. -/
def StWwOK (S : RaceDet.St) : Prop := ∀ p ∈ S.ww, ∀ e ∈ p.lines, (!(e.1.suffix matches .wwBenign)) = true

/-- Every deferred write/write entry in `r.rd.ww` has a non-`.wwBenign` suffix. -/
def WwOK (r : Run) : Prop := StWwOK r.rd

/-- Under `RuleOK P`, any `FndOK P` finding satisfies `AddOK P racy` regardless of `racy`. -/
theorem FndOK.toAddOK {P : Fnd → Prop} (hR : RuleOK P) {racy : Array RaceDet.Info} {f : Fnd}
    (hf : FndOK P f) : AddOK P racy f := ⟨hf, fun _ _ _ _ _ _ _ _ => hR.race _ rfl⟩

theorem FndOK.mw {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd} (m : Option UInt8) (hf : FndOK P f) :
    FndOK P { f with mw := m } := fun hru hd => (Stable.mw hR.stable m) (hf hru hd)

private theorem array_setBang_mem {α : Type} {a : Array α} {i : Nat} {v x : α}
    (hx : x ∈ a.set! i v) : x ∈ a ∨ x = v := by
  change x ∈ a.setIfInBounds i v at hx; obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
  have hk0 : k < a.size := by simpa [Array.size_setIfInBounds] using hk
  rw [Array.getElem_setIfInBounds]
  · split
    · exact .inr rfl
    · exact .inl (Array.getElem_mem hk0)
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
      · simp only [hi, getElem!_pos]; exact hS1 _ (Array.getElem_mem hi)
      · simp only [hi, not_false_eq_true, getElem!_neg]
        intro _ he; have hdef : (default : RaceDet.WW).lines = #[] := rfl; rw [hdef] at he; simp at he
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
    refine hstep _ S.ww.size fun p hp e he => ?_
    rcases Array.mem_push.1 hp with hp | rfl
    · exact hS p hp e he
    · simp at he

private theorem conflict_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {space alloc w : Nat}
    {r : RaceDet.Rec} {a : RaceDet.Access} {mask : UInt8} {snap : UInt32} {full : Bool}
    {o : Option RaceDet.Out} (hS : StWwOK S)
    (h : RaceDet.conflict C S space alloc w r a mask snap full = .ok (S', o)) :
    StWwOK S' ∧ ∀ x, o = some x → (!(x.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.conflict at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  generalize (if C.usesAtomics then S.hbLevel space r a.th else none) = hb at h
  cases htg : (r.tg == S.tg) with
  | true =>
    simp only [htg, ↓reduceIte] at h
    have hS1 : StWwOK (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (RaceDet.key alloc w) } else S) := by
      split <;> exact hS
    generalize (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (RaceDet.key alloc w) } else S) = S1 at hS1 h
    cases hep : (r.epoch != S1.epoch) with
    | true =>
      simp only [hep, ↓reduceIte] at h
      cases hstr : (C.strict && r.mep == (if space == 3 then S1.mep3 else if space == 1 then S1.mep1 else 0) && hb != some 0) with
      | true => simp only [hstr, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
      | false => simp only [hstr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx⟩
    | false =>
      simp only [hep, Bool.false_eq_true, ↓reduceIte] at h
      generalize (a.write && r.write && !a.atomic && !r.atomic) = ww at h
      cases hb with
      | some n =>
        cases n with
        | zero => cases h; exact ⟨hS1, fun _ hx => by cases hx⟩
        | succ _ =>
          cases ww <;> (simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h)
          · exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
          · exact ⟨deferWW_wwOK hS1 rfl, fun _ hx => by cases hx⟩
      | none =>
        cases hsv : RaceDet.sameValue r mask a snap with
        | true => simp only [hsv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
        | false =>
          simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h
          cases hsg : (r.th / 32 == a.th / 32) with
          | true =>
            simp only [hsg, ↓reduceIte] at h
            cases hord : (r.phase != S1.phase.getD (a.th / 32) 0 &&
                RaceDet.sgOrdered (S1.fired.getD (a.th / 32) #[]) (S1.phase.getD (a.th / 32) 0) r.phase
                  (S1.phase.getD (a.th / 32) 0) (r.th % 32) (a.th % 32)) with
            | true => simp only [hord, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx⟩
            | false =>
              simp only [hord, Bool.false_eq_true, ↓reduceIte] at h
              cases ww <;> (simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h)
              · exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
              · exact ⟨deferWW_wwOK hS1 rfl, fun _ hx => by cases hx⟩
          | false =>
            simp only [hsg, Bool.false_eq_true, ↓reduceIte] at h
            cases hfl : RaceDet.flagSet C r a with
            | none => rw [hfl] at h; cases h
            | some b =>
              rw [hfl] at h; cases b with
              | true => cases h; exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
              | false =>
                cases ww <;> (simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h)
                · exact ⟨hS1, fun _ hx => by cases hx; rfl⟩
                · exact ⟨deferWW_wwOK hS1 rfl, fun _ hx => by cases hx⟩
  | false =>
    simp only [htg, Bool.false_eq_true, ↓reduceIte] at h
    cases hb with
    | some n =>
      cases n with
      | zero => cases h; exact ⟨hS, fun _ hx => by cases hx⟩
      | succ _ => cases h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩
    | none =>
      cases hsv : RaceDet.sameValue r mask a snap with
      | true => simp only [hsv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩
      | false =>
        simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h
        cases hfl : RaceDet.flagSet C r a with
        | none => rw [hfl] at h; cases h
        | some b =>
          rw [hfl] at h; cases b <;> (cases h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩)

private theorem recStep_wwOK {C : RaceDet.Cfg} {space alloc w : Nat} {mask : UInt8}
    {a : RaceDet.Access} {snap : UInt32} {full : Bool} {S S' : RaceDet.St}
    {outs outs' : Array RaceDet.Out} {m m' : Option Nat} {i : Nat} {r : RaceDet.Rec}
    (hS : StWwOK S) (houts : ∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true)
    (h : RaceDet.recStep C space alloc w mask a snap full S outs m i r = .ok (S', outs', m')) :
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.recStep at h; simp only [pure, Except.pure] at h
  split at h; · cases h; exact ⟨hS, houts⟩
  split at h; · cases h; exact ⟨hS, houts⟩
  sem_bind_cases h with res hc; cases h
  obtain ⟨hS1, ho1⟩ := conflict_wwOK hS hc
  refine ⟨hS1, fun o ho => ?_⟩
  cases hres : res.2 <;> rw [hres] at ho
  · exact houts o ho
  · rcases Array.mem_push.1 ho with ho | rfl; exact houts o ho; exact ho1 o hres

private theorem recWordMany_wwOK {C : RaceDet.Cfg} {space alloc w : Nat} {mask : UInt8}
    {a : RaceDet.Access} {snap : UInt32} {full : Bool} {rs : Array RaceDet.Rec} :
    ∀ (k i : Nat) {S S' : RaceDet.St} {outs outs' : Array RaceDet.Out} {m m' : Option Nat},
    rs.size - i = k → StWwOK S → (∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true) →
    RaceDet.recWordMany C space alloc w mask a snap full rs i S outs m = .ok (S', outs', m') →
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true
  | 0, i, _, _, _, _, _, _, hk, hS, houts, h => by
    unfold RaceDet.recWordMany at h
    simp only [show ¬ i < rs.size by omega, ↓reduceDIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h; exact ⟨hS, houts⟩
  | k + 1, i, _, _, _, _, _, _, hk, hS, houts, h => by
    unfold RaceDet.recWordMany at h; simp only [show i < rs.size by omega, ↓reduceDIte] at h
    sem_bind_cases h with res hs; obtain ⟨hS1, houts1⟩ := recStep_wwOK hS houts hs
    exact recWordMany_wwOK k (i + 1) (by omega) hS1 houts1 h

private theorem recWord_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {space alloc w : Nat}
    {ent ent' : RaceDet.WordSlot} {mask : UInt8} {a : RaceDet.Access} {snap : UInt32}
    {outs outs' : Array RaceDet.Out}
    (hS : StWwOK S) (houts : ∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true)
    (h : RaceDet.recWord C S space alloc w ent mask a snap outs = .ok (S', ent', outs')) :
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.recWord at h; dsimp only at h
  cases ent with
  | empty => cases h; exact ⟨hS, houts⟩
  | one _ => sem_bind_cases h with res hs; cases h; exact recStep_wwOK hS houts hs
  | two _ _ =>
    sem_bind_cases h with res1 hs1
    obtain ⟨res2, hs2, h⟩ := h; cases h
    obtain ⟨hS1, houts1⟩ := recStep_wwOK hS houts hs1; exact recStep_wwOK hS1 houts1 hs2
  | many rs => sem_bind_cases h with res hm; cases h; exact recWordMany_wwOK rs.size 0 (by omega) hS houts hm

private theorem accessLoop_wwOK {C : RaceDet.Cfg} {a : RaceDet.Access} {space alloc off n : Nat}
    {snapOf : Nat → UInt32} {hiW : Nat} :
    ∀ (k w : Nat) {tbl tbl' : Std.HashMap UInt64 RaceDet.WordSlot} {S S' : RaceDet.St}
      {outs outs' : Array RaceDet.Out},
    hiW - w = k → StWwOK S → (∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true) →
    RaceDet.accessLoop C a space alloc off n snapOf w hiW tbl S outs = .ok (tbl', S', outs') →
    StWwOK S' ∧ ∀ o ∈ outs', (!(o.info.suffix matches .wwBenign)) = true
  | 0, w, _, _, _, _, _, _, hk, hS, houts, h => by
    unfold RaceDet.accessLoop at h; split at h
    · omega
    · cases h; exact ⟨hS, houts⟩
  | k + 1, w, _, _, _, _, _, _, hk, hS, houts, h => by
    unfold RaceDet.accessLoop at h; split at h
    · sem_bind_cases h with res hrw; obtain ⟨hS1, houts1⟩ := recWord_wwOK hS houts hrw
      exact accessLoop_wwOK k (w + 1) (by omega) hS1 houts1 h
    · omega

private theorem access_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {a : RaceDet.Access}
    {space alloc off n : Nat} {snapOf : Nat → UInt32} {outs : Array RaceDet.Out}
    (hS : StWwOK S) (h : RaceDet.access C S a space alloc off n snapOf = .ok (S', outs)) :
    StWwOK S' ∧ ∀ o ∈ outs, (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.access at h; dsimp only at h
  split at h
  · cases h; exact ⟨hS, fun _ ho => by simp at ho⟩
  · have hS0 : StWwOK (if space == 3 then { S with tgm := {} } else { S with dev := {} }) := by split <;> exact hS
    cases hloop : RaceDet.accessLoop C a space alloc off n snapOf (off / 4) ((off + n - 1) / 4 + 1)
        (if space == 3 then S.tgm else S.dev)
        (if space == 3 then { S with tgm := {} } else { S with dev := {} }) #[] with
    | error _ => rw [hloop] at h; cases h
    | ok res =>
      rw [hloop] at h; cases h
      obtain ⟨hS1, houts1⟩ := accessLoop_wwOK _ _ rfl hS0 (fun _ ho => by simp at ho) hloop
      exact ⟨by split <;> exact hS1, houts1⟩

private theorem flushWW_wwOK {C : RaceDet.Cfg} {S S' : RaceDet.St} {outs : Array RaceDet.Out}
    (hS : StWwOK S) (h : RaceDet.St.flushWW C S = .ok (S', outs)) :
    StWwOK S' ∧ ∀ o ∈ outs, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true := by
  unfold RaceDet.St.flushWW at h; dsimp only at h; simp only [bind, Except.bind, pure, Except.pure] at h
  rw [← Array.forIn_toList] at h
  cases hfor : forIn (m := Except String) S.ww.toList (#[] : Array RaceDet.Out) _ with
  | error _ => rw [hfor] at h; cases h
  | ok os =>
    rw [hfor] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ hp => by simp at hp, ?_⟩
    refine forIn_except_list_pres (fun os : Array RaceDet.Out => ∀ o ∈ os, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true)
      _ (fun p hp os hos => ?_) (fun _ ho => by simp at ho) hfor
    have hp' : p ∈ S.ww := Array.mem_toList_iff.1 hp
    rw [← Array.forIn_toList]
    cases hin : (forIn (m := Except String) p.lines.toList os _) with
    | error _ => trivial
    | ok os' =>
      dsimp only
      refine forIn_except_list_pres
        (fun os : Array RaceDet.Out => ∀ o ∈ os, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true)
        _ (fun e he os1 hos1 => ?_) hos hin
      have he' : e ∈ p.lines := Array.mem_toList_iff.1 he
      rcases e with ⟨info, definite⟩; dsimp only
      refine ite_prop (ForInStepOK _) ?_ (ite_prop (ForInStepOK _) ?_ (ite_prop (ForInStepOK _) ?_ ?_))
      · intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; cases hd
      · intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; cases hd
      · intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; cases hd
      · intro o ho hd; rcases Array.mem_push.1 ho with ho | rfl; exact hos1 o ho hd; exact hS p hp' (info, definite) he'

private theorem collective_ww (S : RaceDet.St) (sg : Nat) (lanes : UInt32) : (S.collective sg lanes).ww = S.ww := rfl
private theorem syncFence_ww (S : RaceDet.St) (th : Nat) (sem : RaceDet.Sem) : (S.syncFence th sem).ww = S.ww := rfl
private theorem syncAtomic_ww (S : RaceDet.St) (th : Nat) (key : Nat × Nat × Nat) (k : RaceDet.AKind) (sem : RaceDet.Sem) :
    (S.syncAtomic th key k sem).ww = S.ww := by unfold RaceDet.St.syncAtomic; cases k <;> rfl

private theorem barrier_ww (S : RaceDet.St) (flags : Nat) (hasSync : Bool) (ths : List Nat) (all : Nat) (strict : Bool) :
    (S.barrier flags hasSync ths all strict).ww = S.ww := by
  unfold RaceDet.St.barrier; dsimp only; cases hasSync with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfold : ∀ (f : RaceDet.St → Nat → RaceDet.St), (∀ S0 th, (f S0 th).ww = S0.ww) →
        ∀ (l : List Nat) (S0 : RaceDet.St), (l.foldl f S0).ww = S0.ww := by
      intro f hf l; induction l with
      | nil => intro _; rfl
      | cons _ rest ih => intro S0; rw [List.foldl_cons, ih, hf]
    refine hfold _ (fun S0 lv => ?_) _ _
    cases (ths.foldl (fun J j =>
      let v := let h := S.hb.getD j {}; if lv == 0 then h.vc0 else h.vc1
      if v.isEmpty then J else RaceDet.vcJoin J v) ({} : RaceDet.VC)).isEmpty <;> rfl

private theorem fired_ww (before : Array UInt32) (st' : GSt) (rd : RaceDet.St) :
    (fired before st' rd).ww = rd.ww := by
  unfold fired; dsimp only [Id.run, bind, pure]; rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (forIn_id_list_mem_yield_done (fun s : RaceDet.St => s.ww = rd.ww) (fun s : RaceDet.St => s.ww = rd.ww) _ _ rd
    (fun (g : Nat) _ _ hs => ?_) rfl).elim id id
  cases (before[g]! == 0)
  · cases ((List.range SIMD).foldl (fun (m : UInt32) i =>
        let k := g * SIMD + i
        if (before[g]! >>> i.toUInt32) &&& 1 == 1 && !st'.ths[k]!.isColl then m ||| (1 <<< i.toUInt32)
        else m) 0 != 0) <;> exact hs
  · exact hs

private theorem addAll_fnd_inv {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) {fs : Array Fnd} {defer drop : Bool}
    (hf : ∀ f ∈ fs, FndOK P f) (h : r.addAll fs defer drop = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' := by
  have hi := addAll_pending_inv (Q := fun _ => FndOK P) hR.stable (fun _ _ => FndOK.toAddOK hR) hr hp hf h
  exact ⟨hi.1, hi.2.1⟩

private theorem flush_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hww : WwOK r) (h : r.flush = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r' := by
  unfold Run.flush at h; sem_bind_cases h with res hfl
  obtain ⟨hww', houts⟩ := flushWW_wwOK hww hfl
  obtain ⟨hd', hp'⟩ := addAll_fnd_inv hR (r := { r with rd := res.1 }) hr hp (fun f hf => by
    rcases Array.mem_map.1 hf with ⟨o, ho, rfl⟩
    exact fun _ hd => by have hdef : o.definite = true := hd; rw [hdef]; exact hR.race o.info (houts o ho hdef)) h
  exact ⟨hd', hp', by unfold WwOK; rw [addAll_rd h]; exact hww'⟩

private theorem finalize_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hww : WwOK r) (h : r.finalize = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r' := by
  unfold Run.finalize at h
  obtain ⟨hd', hp'⟩ := addAll_fnd_inv hR (r := { r with pending := #[] }) hr (fun _ hm => by simp at hm)
    (fun f hf => let ⟨f0, hf0, he⟩ := Array.mem_map.1 hf; he ▸ (hp f0 (Array.mem_filter.1 hf0).1).mw hR none) h
  exact ⟨hd', hp', by unfold WwOK; rw [addAll_rd h]; exact hww⟩

private theorem barrierCheck_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (h : barrierCheck st r = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
  obtain ⟨r1, h1, h2⟩ := barrierCheck_cases h
  have hr1 : DefOK P r1 ∧ PendingFndOK P r1 ∧ r1.rd = r.rd := by
    rcases h1 with rfl | ⟨f, hk, hrl, hru, haa⟩; exact ⟨hr, hp, rfl⟩
    obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR hr hp (fun g hg => by
      simp only [List.mem_toArray, List.mem_singleton] at hg; rw [hg]; exact fun _ hd => hR.barrier f hk (.inl hrl) hru hd) haa
    exact ⟨hd1, hp1, addAll_rd haa⟩
  rcases h2 with rfl | ⟨f, hdef, _, haa⟩; exact hr1
  obtain ⟨hd', hp'⟩ := addAll_fnd_inv hR hr1.1 hr1.2.1 (fun g hg => by
    simp only [List.mem_toArray, List.mem_singleton] at hg; rw [hg]; exact FndOK.of_suspect hdef) haa
  exact ⟨hd', hp', (addAll_rd haa).trans hr1.2.2⟩

private theorem simdBarCheck_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (h : simdBarCheck st r = .ok r') :
    DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
  unfold simdBarCheck at h
  exact foldlM_except_pres (fun a => DefOK P a ∧ PendingFndOK P a ∧ a.rd = r.rd) (simdBarCheckOne st.ths) _ r r'
    (fun _ _ acc acc' ⟨ha, hp', hrd⟩ h1 => by
      rcases simdBarCheckOne_cases h1 with rfl | ⟨f, hk, hrl, hru, haa⟩; exact ⟨ha, hp', hrd⟩
      obtain ⟨hd', hp''⟩ := addAll_fnd_inv hR ha hp' (fun x hx => by
        simp only [List.mem_toArray, List.mem_singleton] at hx; rw [hx]; exact fun _ hd => hR.barrier f hk (.inr (.inl hrl)) hru hd) haa
      exact ⟨hd', hp'', (addAll_rd haa).trans hrd⟩) ⟨hr, hp, rfl⟩ h

private theorem tensorUniform_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    {js scope : List Nat} {site : Nat}
    (hr : DefOK P r) (hp : PendingFndOK P r) (h : tensorUniform st r js scope site = .ok (some r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ r'.rd = r.rd := by
  rcases tensorUniform_cases h with ⟨hf, hp', hrd, _⟩ | ⟨f, hk, hrl, hru, r1, haa, hf, hp', hrd, _⟩
  · exact ⟨fun k g hkg hd => hr k g (hf ▸ hkg) hd, fun x hx => hp x (hp' ▸ hx), hrd⟩
  · obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR hr hp (fun g hg => by
      simp only [List.mem_toArray, List.mem_singleton] at hg; rw [hg]; exact fun _ hd => hR.barrier f hk (.inr (.inr hrl)) hru hd) haa
    exact ⟨fun k g hkg hd => hd1 k g (hf ▸ hkg) hd, fun x hx => hp1 x (hp' ▸ hx), hrd.trans (addAll_rd haa)⟩

private theorem access_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run} {j : Nat} {s s' : FT}
    {l : Loc} {n : Nat} {write atomic : Bool} {line : Nat} {m : Mem}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hww : WwOK r)
    (h : r.access j s l n write atomic line m = .ok (r', s')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ s'.pendAt = s.pendAt ∧ WwOK r' := by
  have hr1 := hzRec_pres_def (r := r) l n write atomic s.rtaint
  have hres := access_run_pres (I := fun x => DefOK P x ∧ PendingFndOK P x ∧ WwOK x)
    (O := fun o => (!(o.info.suffix matches .wwBenign)) = true)
    ⟨fun k g hk hd => hr k g (hr1.1 ▸ hk) hd, fun f hf => hp f (hr1.2.1 ▸ hf), by unfold WwOK; rw [hr1.2.2.2]; exact hww⟩
    (fun r0 s1 trk ⟨hd0, hp0, hww0⟩ =>
      let hp' := pfRec_pres r0 s1 l n write atomic trk line
      ⟨fun k g hk hd => hd0 k g (hp'.2.1 ▸ hk) hd, fun f hf => hp0 f (hp'.2.2.1 ▸ hf), by unfold WwOK; rw [hp'.2.2.2.2]; exact hww0⟩)
    (fun _ _ _ _ _ hacc ⟨hd0, hp0, hww0⟩ =>
      let ⟨hww', houts⟩ := access_wwOK hww0 hacc; ⟨⟨hd0, hp0, hww'⟩, houts⟩)
    (fun cur rnext f o ⟨hd0, hp0, hww0⟩ ho_ok hf haa => by
      obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR hd0 hp0 (fun g hg => by
        simp only [List.mem_toArray, List.mem_singleton] at hg; subst hg
        exact fun hru hd => by rw [hf hru hd]; exact hR.race o.info ho_ok) haa
      exact ⟨hd1, hp1, by unfold WwOK; rw [addAll_rd haa]; exact hww0⟩)
    (fun _ _ h0 => h0) h
  exact ⟨hres.1.1, hres.1.2.1, hres.2, hres.1.2.2⟩

/-! ## Thread-array `ThsOK` and unified `tport` / `tensor` combinators -/

private theorem ths_getBang_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) : YieldOK P ths[j]! := by
  by_cases hj : j < ths.size
  · simp only [hj, getElem!_pos]; exact hth ths[j] (Array.getElem_mem hj)
  · simp only [hj, not_false_eq_true, getElem!_neg]; exact YieldOK.default_ok

private theorem ths_setBang_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) {y : Group.Yield FT Mem} (hy : YieldOK P y) :
    ∀ z ∈ ths.set! j y, YieldOK P z := fun z hz => by
  rcases array_setBang_mem hz with hz | rfl; exact hth z hz; exact hy

private theorem ths_modify_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) {fn : Group.Yield FT Mem → Group.Yield FT Mem}
    (hfn : ∀ y, YieldOK P y → YieldOK P (fn y)) : ∀ z ∈ ths.modify j fn, YieldOK P z := fun z hz => by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hz
  have hi0 : i < ths.size := by simpa [Array.size_modify] using hi
  rw [Array.getElem_modify]; split
  · exact hfn _ (hth _ (Array.getElem_mem hi0))
  · exact hth _ (Array.getElem_mem hi0)

private theorem tpast_pendAt (c : Cfg) (ft : FT) (v : Option (Val × Sh)) (step : Bool := true) :
    (tpast c ft v step).pendAt = ft.pendAt := by
  unfold tpast; exact skip_pendAt ft (insAt c ft.g.t) (v.map (·.1)) (.one ((v.map (·.2)).getD {}))
private theorem unseg_pendAt (ft : FT) : (unseg ft).pendAt = ft.pendAt := rfl

private theorem wake_thsOK {P : Fnd → Prop} {st st' : GSt} (hth : ThsOK P st)
    (h : Group.wake lazyNext Concrete.bytes st = some st') : ThsOK P st' := by
  unfold Group.wake at h; dsimp only at h; split at h; · cases h
  simp only [Option.some.injEq] at h; subst h
  exact foldl_modify_pres (fun ths => ∀ y ∈ ths, YieldOK P y) id (fun _ => Group.spinSlot lazyNext)
    (fun ths j h0 => ths_modify_ok h0 j fun y hy => by cases y with | spin _ _ _ _ => exact YieldOK.lazyNext_ok hy | _ => exact hy) _ st.ths hth

private theorem fireBarrier_thsOK {P : Fnd → Prop} {st st' : GSt} (hth : ThsOK P st)
    (h : Group.fireBarrier lazyNext st = .ok st') : ThsOK P st' := by
  unfold Group.fireBarrier at h; dsimp only at h; split at h; · cases h
  simp only [Except.ok.injEq] at h; subst h
  exact foldl_modify_pres (fun ths => ∀ y ∈ ths, YieldOK P y) id (fun _ => Group.barSlot lazyNext)
    (fun ths j h0 => ths_modify_ok h0 j fun y hy => by cases y with | barrier _ _ _ _ => exact YieldOK.lazyNext_ok hy | _ => exact hy) _ st.ths hth

private theorem fireSg_thsOK {P : Fnd → Prop} {st st' : GSt} {g : Nat} (hth : ThsOK P st)
    (h : Group.fireSg lazyNext st g = .ok st') : ThsOK P st' := by
  unfold Group.fireSg at h; dsimp only at h
  cases hbs : bestSite st.ths (sgLanes st.ths.size g) with
  | none => rw [hbs] at h; cases h; exact hth
  | some site =>
    rw [hbs] at h; dsimp only at h
    cases hc : Group.combine (collLanes st.ths (sgLanes st.ths.size g) site) with
    | error _ => rw [hc] at h; cases h
    | ok outs =>
      rw [hc] at h; cases h
      exact foldl_modify_pres (fun ths => ∀ y ∈ ths, YieldOK P y) id (fun j => Group.fireSlot lazyNext site outs j)
        (fun ths j h0 => ths_modify_ok h0 j fun y hy => by
          cases y with
          | coll _ _ _ _ s _ =>
            unfold Group.fireSlot; dsimp only; split
            · exact YieldOK.lazyNext_ok (hy.2 s _ hy.1)
            · exact hy
          | _ => exact hy) _ st.ths hth

private theorem fireColl_thsOK {P : Fnd → Prop} {c : Cfg} {st st' : GSt} (hth : ThsOK P st)
    (h : fireColl c st = .ok st') : ThsOK P st' := by
  unfold fireColl at h; dsimp only at h; simp only [pure, Except.pure] at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h; sem_bind_cases h with stMid hfor; cases h
  refine forIn_except_list_pres (ThsOK P) _ (fun g _ st1 hst1 => ?_) hth hfor
  cases hbs : bestSite st1.ths (sgLanes st1.ths.size g) with
  | none => exact hst1
  | some site =>
    dsimp only; cases hfg : Group.fireSg lazyNext st1 g with
    | error _ => trivial
    | ok st2 =>
      dsimp only [bind, Except.bind]
      rw [← Array.forIn_toList]; generalize (Array.toList _) = dstsL
      cases hinner : (forIn (m := Except (Group.Stopped FT Mem)) dstsL st2.ths _) with
      | error _ => trivial
      | ok ths' =>
        dsimp only
        exact forIn_except_list_pres (fun ths : Array (Group.Yield FT Mem) => ∀ y ∈ ths, YieldOK P y) _
          (fun ⟨j, d, x⟩ _ ths h0 => by
            dsimp only
            refine ite_prop (ForInStepOK _) h0 ?_
            have hs0 : PendAtOK P ths[j]!.state := (ths_getBang_ok h0 j).state_ok
            have hs1 : PendAtOK P (match c.dx with
                | some dx => match DiffExec.coll dx site x (ths[j]!.state.g.t.regs.getD d default) ths[j]!.state.g.t.ctx ths[j]!.state.g.t.steps with
                  | (x, some v) => (x, { ths[j]!.state with g := { ths[j]!.state.g with t := { ths[j]!.state.g.t with regs := ths[j]!.state.g.t.regs.setIfInBounds d v } } })
                  | (x, none) => (x, ths[j]!.state)
                | none => (x, ths[j]!.state)).2 := by
              cases c.dx with | none => exact hs0 | some dx => dsimp only; cases DiffExec.coll dx site x _ _ _ with | mk _ vo => cases vo <;> exact hs0
            exact ths_setBang_ok (ths_setBang_ok h0 j YieldOK.default_ok) j (YieldOK.lazyNext_ok hs1)) (fireSg_thsOK hst1 hfg) hinner

/-- Unified `tport c` preservation combinator covering both `HzValid`/`HzMono` and `TSOK P`. -/
private theorem tport_pres {I : TS → Prop} {R : TS → TS → Prop} (c : Cfg)
    (hrefl : ∀ s, I s → R s s) (htrans : ∀ a b d, R a b → R b d → R a d)
    (hpriv_ld : ∀ (s : TS) j ft rt', I s → s.fts.get? j = some ft →
      let s' : TS := { s with acc := { s.acc with rt := rt' } }
      I s' ∧ R s s')
    (hpriv_st : ∀ (s : TS) j ft pm v p ms', I s → s.fts.get? j = some ft →
      let s' : TS := { s with r := { s.r with ms := ms' }, acc := nanStore s.acc v p,
                              fts := s.fts.insert j { ft with g := { ft.g with pm } } }
      I s' ∧ R s s')
    (held_none : ∀ (s : TS) j ft sp ty q line res, I s → s.fts.get? j = some ft →
      elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc = .ok res →
      let s' : TS := { s with acc := res.2.1, fts := s.fts.insert j res.1 }
      I s' ∧ R s s')
    (held_some : ∀ (s : TS) j ft sp ty q line res loc ml accRes, I s → s.fts.get? j = some ft →
      elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc = .ok res →
      s.r.memLoad s.mem loc (c.cd.size ty) faultText = .ok ml →
      ml.1.access j res.1 loc (c.cd.size ty) false false line s.mem = .ok accRes →
      let s' : TS := { s with r := accRes.1, acc := res.2.1, fts := s.fts.insert j accRes.2 }
      I s' ∧ R s s')
    (hest_init : ∀ (s : TS) j ft sp ty v sv q line res, I s → s.fts.get? j = some ft →
      elemStore c ft sp (.const Eval.unset) ty v (.one sv) (sharedAt c q) line s.r.ms s.acc = .ok res →
      let s' : TS := { s with r := { s.r with ms := res.1 }, acc := res.2.1 }
      I s' ∧ R s s')
    (hest_step : ∀ (cur : TS) j ft loc bs line msRes accRes, I cur →
      (∀ ft0, cur.fts.get? j = some ft0 → ft0.pendAt = ft.pendAt) →
      (∃ s0, s0.fts.get? j = some ft ∧ I s0) →
      cur.r.memStore cur.mem loc bs faultText = .ok msRes →
      msRes.1.access j (cur.fts.getD j ft) loc bs.size true false line msRes.2 = .ok accRes →
      let cur' : TS := { cur with mem := msRes.2, r := accRes.1, fts := cur.fts.insert j accRes.2 }
      I cur' ∧ R cur cur' ∧ accRes.2.pendAt = (cur.fts.getD j ft).pendAt)
    (hedge : ∀ (s : TS) j line what, I s →
      let ctx := ((s.fts.get? j).map (·.g.t.ctx)).getD default
      let f : Fnd := { kind := "oob-write", line, tg := ctx.tg, lid := ctx.lid, rule := "", definite := false, note := what }
      let s' : TS := { s with acc := { s.acc with fs := s.acc.fs.push f } }
      I s' ∧ R s s') :
    (∀ j line p sp ty (s : TS), I s → Tensor.ResPres I R s (((tport c).ld j line p sp ty).run s)) ∧
    (∀ j line p sp ty v sv (s : TS), I s → Tensor.ResPres I R s (((tport c).st j line p sp ty v sv).run s)) ∧
    (∀ j line what (s : TS), I s → Tensor.ResPres I R s (((tport c).edge j line what).run s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j line p sp ty s hs
    dsimp only [tport]
    simp only [EStateM.run, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind,
      pure, set, MonadStateOf.set, Tensor.fb, throw, throwThe, MonadExceptOf.throw, tlift]
    cases hget : s.fts.get? j with
    | none => exact ⟨hs, hrefl s hs⟩
    | some ft =>
      cases p with
      | ptr _ q =>
        dsimp only; cases privOf ft q with
        | true =>
          simp only [↓reduceIte]
          cases Tensor.isSet sp with | true => exact ⟨hs, hrefl s hs⟩ | false =>
          cases nanLoad c.env.layout s.acc ty (.ptr _ q) with | true => exact ⟨hs, hrefl s hs⟩ | false =>
          cases c.ops.load ft.g.pm ty (.ptr 0 q) none with | error _ => exact ⟨hs, hrefl s hs⟩ | ok _ =>
          cases ltree c.env.layout 64 ty 0 <;> cases s.r.ms.get? q.alloc <;> dsimp only <;> try exact ⟨hs, hrefl s hs⟩
          cases (loadSh _ q.alloc q.off.toNat line _).summary.bad.isSome with
          | true => simp only [↓reduceIte]; exact ⟨hs, hrefl s hs⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
            cases (!s.acc.rt) with
            | true => simp only [↓reduceIte, EStateM.bind, EStateM.set, EStateM.pure]; exact hpriv_ld s j ft _ hs hget
            | false => simp only [Bool.false_eq_true, ↓reduceIte, EStateM.pure]; exact ⟨hs, hrefl s hs⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hel : elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc with
          | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hs, hrefl s hs⟩
          | ok res =>
            simp only [EStateM.bind, EStateM.pure]
            split; · simp only [EStateM.bind, EStateM.throw]; exact ⟨hs, hrefl s hs⟩
            split; · simp only [EStateM.bind, EStateM.throw]; exact ⟨hs, hrefl s hs⟩
            cases res.2.2.2 with
            | none =>
              dsimp only; cases (c.zero ty).mapError faultText <;> exact held_none s j ft sp ty q line res hs hget hel
            | some loc =>
              dsimp only; cases hml : s.r.memLoad s.mem loc (c.cd.size ty) faultText with
              | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hs, hrefl s hs⟩
              | ok ml =>
                simp only [EStateM.bind, EStateM.pure]
                cases (c.cd.dec ty ml.2).mapError faultText with
                | error _ => simp only [EStateM.throw]; exact ⟨hs, hrefl s hs⟩
                | ok _ =>
                  simp only [EStateM.pure]
                  cases hacc : ml.1.access j res.1 loc (c.cd.size ty) false false line s.mem with
                  | error _ => simp only [EStateM.throw]; exact ⟨hs, hrefl s hs⟩
                  | ok accRes => simp only [EStateM.pure]; exact held_some s j ft sp ty q line res loc ml accRes hs hget hel hml hacc
      | _ => exact ⟨hs, hrefl s hs⟩
  · intro j line p sp ty v sv s hs
    dsimp only [tport]
    simp only [EStateM.run, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind,
      pure, set, MonadStateOf.set, Tensor.fb, throw, throwThe, MonadExceptOf.throw, tlift]
    cases hget : s.fts.get? j with
    | none => exact ⟨hs, hrefl s hs⟩
    | some ft =>
      cases p with
      | ptr _ q =>
        dsimp only
        cases Tensor.isSet sp with | true => exact ⟨hs, hrefl s hs⟩ | false =>
        cases privOf ft q with
        | true =>
          simp only [↓reduceIte]
          cases c.ops.store ft.g.pm ty v (.ptr 0 q) none with | error _ => exact ⟨hs, hrefl s hs⟩ | ok pm =>
          cases ltree c.env.layout 64 ty 0 <;> cases s.r.ms.get? q.alloc <;> try exact ⟨hs, hrefl s hs⟩
          exact hpriv_st s j ft pm v _ _ hs hget
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hes : elemStore c ft sp (.const Eval.unset) ty v (.one sv) (sharedAt c q) line s.r.ms s.acc with
          | error _ => simp only [EStateM.bind, EStateM.throw]; exact ⟨hs, hrefl s hs⟩
          | ok res =>
            simp only [EStateM.bind, EStateM.pure]
            split; · simp only [EStateM.bind, EStateM.throw]; exact ⟨hs, hrefl s hs⟩
            simp only [EStateM.bind]
            have ⟨hcur0, hr0⟩ := hest_init s j ft sp ty v sv q line res hs hget hes
            suffices ∀ (xs : List (Loc × ByteArray)) (cur st0 : TS),
                I cur → R s cur → (∀ ft0, cur.fts.get? j = some ft0 → ft0.pendAt = ft.pendAt) →
                I st0 → R s st0 →
                match (tportStores j line ft xs cur) st0 with
                | .ok a _ => I a ∧ R s a
                | .error _ s' => I s' ∧ R s s' by
              have hloop := this (res.2.2.getD []) { s with r := { s.r with ms := res.1 }, acc := res.2.1 } s
                hcur0 hr0 (fun ft0 hg => by dsimp only at hg; rw [hget] at hg; cases hg; rfl) hs (hrefl s hs)
              simp only [EStateM.set]
              cases hts : tportStores j line ft (res.2.2.getD []) _ s <;> (rw [hts] at hloop; exact hloop)
            intro xs; induction xs with
            | nil => intro cur _ hvc hrc _ _ _; exact ⟨hvc, hrc⟩
            | cons x xs ih =>
              intro cur st0 hvc hrc hpa hvs hrs
              simp only [tportStores, tlift, bind, EStateM.bind, pure, throw, throwThe, MonadExceptOf.throw]
              cases hms : cur.r.memStore cur.mem x.1 x.2 faultText with
              | error _ => simp only [EStateM.throw]; exact ⟨hvs, hrs⟩
              | ok msRes =>
                simp only [EStateM.pure]
                cases hacc : msRes.1.access j (cur.fts.getD j ft) x.1 x.2.size true false line msRes.2 with
                | error _ => simp only [EStateM.throw]; exact ⟨hvs, hrs⟩
                | ok accRes =>
                  simp only [EStateM.pure]
                  obtain ⟨hvc', hrc', hpa'⟩ := hest_step cur j ft x.1 x.2 line msRes accRes hvc hpa ⟨s, hget, hs⟩ hms hacc
                  refine ih _ st0 hvc' (htrans s cur _ hrc hrc') (fun ft0 hg => ?_) hvs hrs
                  dsimp only at hg; rw [Std.HashMap.get?_insert] at hg; split at hg
                  · cases hg; rw [hpa']; rw [Std.HashMap.getD_eq_getD_getElem?]
                    cases hg0 : cur.fts[j]? with | none => rfl | some ft1 => exact hpa ft1 hg0
                  · exact hpa ft0 hg
      | _ => exact ⟨hs, hrefl s hs⟩
  · intro j line what s hs
    dsimp only [tport]
    simp only [EStateM.run, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind,
      set, MonadStateOf.set, EStateM.set]
    exact hedge s j line what hs

private theorem tport_hz_resPres (c : Cfg) :
    (∀ j line p sp ty (s : TS), HzValid s.r.hz → Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) s (((tport c).ld j line p sp ty).run s)) ∧
    (∀ j line p sp ty v sv (s : TS), HzValid s.r.hz → Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) s (((tport c).st j line p sp ty v sv).run s)) ∧
    (∀ j line what (s : TS), HzValid s.r.hz → Tensor.ResPres (fun a : TS => HzValid a.r.hz) (fun a b : TS => HzMono a.r.hz b.r.hz) s (((tport c).edge j line what).run s)) :=
  tport_pres c (fun _ hv => HzMono.refl hv.1) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ hv _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ hv _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ _ hv _ _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ hv _ _ hml hacc => by
      have hm := (memLoad_pres hml).2.2.2.1; have ha := access_hzRec (hm ▸ hv) hacc; rw [hm] at ha; exact ⟨ha.2.2.1, ha.2.2.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hv _ _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ _ hv _ _ hms hacc => by
      have hm := (memStore_pres hms).2.2.2.1; have ha := access_hzRec (hm ▸ hv) hacc; rw [hm] at ha
      have hpa := (access_run_pres (I := fun _ => True) (O := fun _ => True) trivial (fun _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hacc).2
      exact ⟨ha.2.2.1, ha.2.2.2, hpa⟩)
    (fun _ _ _ _ hv => ⟨hv, HzMono.refl hv.1⟩)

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
      | .ok _ s' | .error _ s' => HzValid s'.r.hz ∧ HzMono s.r.hz s'.r.hz) :=
  let hp := tport_hz_resPres c
  ⟨fun j l p sp ty s hv => by have := hp.1 j l p sp ty s hv; cases hr : ((tport c).ld j l p sp ty).run s <;> (rw [hr] at this; exact this),
   fun j l p sp ty v sv s hv => by have := hp.2.1 j l p sp ty v sv s hv; cases hr : ((tport c).st j l p sp ty v sv).run s <;> (rw [hr] at this; exact this),
   fun j l w s hv => by have := hp.2.2 j l w s hv; cases hr : ((tport c).edge j l w).run s <;> (rw [hr] at this; exact this)⟩

/-- Invariant preserved by every tensor port operation (`tport c`): the run's found table,
deferred queue, and write/write queue, the tensor accumulator's findings, and every participating
thread's pending atomic findings all satisfy `DefOK` / `PendingFndOK` / `FndOK` / `PendAtOK` / `WwOK`. -/
def TSOK (P : Fnd → Prop) (ts : TS) : Prop :=
  DefOK P ts.r ∧ PendingFndOK P ts.r ∧ (∀ f ∈ ts.acc.fs, FndOK P f) ∧
  (∀ j ft, ts.fts.get? j = some ft → PendAtOK P ft) ∧ WwOK ts.r

private theorem fts_insert_ok {P : Fnd → Prop} {fts : Std.HashMap Nat FT} {j : Nat} {ft : FT}
    (hfts : ∀ j' ft', fts.get? j' = some ft' → PendAtOK P ft') (hft : PendAtOK P ft) :
    ∀ j' ft', (fts.insert j ft).get? j' = some ft' → PendAtOK P ft' := fun j' ft' hg => by
  rw [Std.HashMap.get?_insert] at hg; split at hg
  · cases hg; exact hft
  · exact hfts j' ft' hg

/-- Every memory operation of `tport c` preserves `TSOK P` under `RuleOK P`. -/
theorem tport_defOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) :
    (∀ j line p sp ty (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).ld j line p sp ty).run s)) ∧
    (∀ j line p sp ty v sv (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).st j line p sp ty v sv).run s)) ∧
    (∀ j line what (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).edge j line what).run s)) :=
  tport_pres c (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun s _ _ _ hts _ => ⟨⟨hts.1, hts.2.1, hts.2.2.1, hts.2.2.2⟩, trivial⟩)
    (fun s j ft _ _ _ _ hts hget =>
      ⟨⟨hts.1, hts.2.1, by rw [nanStore_fs]; exact hts.2.2.1, fts_insert_ok hts.2.2.2.1 (hts.2.2.2.1 j ft hget), hts.2.2.2.2⟩, trivial⟩)
    (fun s j ft _ _ _ _ _ hts hget hel =>
      let ⟨hacc', hpa⟩ := elemLoad_fndOK hR hts.2.2.1 hel
      ⟨⟨hts.1, hts.2.1, hacc', fts_insert_ok hts.2.2.2.1 (PendAtOK.of_eq hpa (hts.2.2.2.1 j ft hget)), hts.2.2.2.2⟩, trivial⟩)
    (fun s j ft _ _ _ _ _ _ _ _ hts hget hel hml hacc => by
      obtain ⟨hacc', hpa⟩ := elemLoad_fndOK hR hts.2.2.1 hel
      have hm := memLoad_pres hml
      obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR (fun k g hk hd => hts.1 k g (hm.1 ▸ hk) hd)
        (fun f hf => hts.2.1 f (hm.2.1 ▸ hf)) (by unfold WwOK; rw [hm.2.2.2.2]; exact hts.2.2.2.2) hacc
      exact ⟨⟨hd2, hp2, hacc', fts_insert_ok hts.2.2.2.1 (PendAtOK.of_eq (hpa2.trans hpa) (hts.2.2.2.1 j ft hget)), hww2⟩, trivial⟩)
    (fun s _ _ _ _ _ _ _ _ _ hts _ hes => ⟨⟨hts.1, hts.2.1, elemStore_fndOK hR hts.2.2.1 hes, hts.2.2.2⟩, trivial⟩)
    (fun cur j ft _ _ _ _ _ hcur _ ⟨s0, hget0, hs0⟩ hms hacc => by
      have hm := memStore_pres hms
      obtain ⟨hd2, hp2, hpa2, hww2⟩ := access_fnd_defOK hR (fun k g hk hd => hcur.1 k g (hm.1 ▸ hk) hd)
        (fun f hf => hcur.2.1 f (hm.2.1 ▸ hf)) (by unfold WwOK; rw [hm.2.2.2.2]; exact hcur.2.2.2.2) hacc
      have hft_cur : PendAtOK P (cur.fts.getD j ft) := by
        rw [Std.HashMap.getD_eq_getD_getElem?]
        cases hg : cur.fts[j]? with | none => exact hs0.2.2.2.1 j ft hget0 | some ft0 => exact hcur.2.2.2.1 j ft0 hg
      exact ⟨⟨hd2, hp2, hcur.2.2.1, fts_insert_ok hcur.2.2.2.1 (PendAtOK.of_eq hpa2 hft_cur), hww2⟩, trivial, hpa2⟩)
    (fun s _ _ _ hts => ⟨⟨hts.1, hts.2.1, FndOK.of_array_push hts.2.2.1 (FndOK.of_suspect rfl), hts.2.2.2⟩, trivial⟩)

private theorem tdone_defOK {P : Fnd → Prop} (hR : RuleOK P) {ts : TS} {stop : Option String} {r' : Run}
    (hts : TSOK P ts) (h : tdone ts stop = .ok r') : DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r' := by
  unfold tdone at h; dsimp only at h; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  sem_bind_cases h with r1 haa
  obtain ⟨hd1, hp1⟩ := addAll_fnd_inv hR (r := { ts.r with
      nan := (ts.acc.stamp 0).nan, rt := ts.r.rt || (ts.acc.stamp 0).rt,
      mwLvl := (ts.acc.stamp 0).lvl, awr := (ts.acc.stamp 0).awr, ovf := (ts.acc.stamp 0).ovf,
      frees := (ts.acc.stamp 0).frees, emu64 := (ts.acc.stamp 0).emu64,
      oobw := (ts.acc.stamp 0).oobw, tex := (ts.acc.stamp 0).tex }) hts.1 hts.2.1 (stamp_fndOK (l := 0) hR hts.2.2.1) haa
  have hww1 : WwOK r1 := by unfold WwOK; rw [addAll_rd haa]; exact hts.2.2.2.2
  cases stop <;> (cases h; exact ⟨hd1, hp1, hww1⟩)

private theorem tensorStep_pres {I : TS → Prop} {R : TS → TS → Prop} {Q : FT → GSt → Run → Prop}
    {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {j : Nat} {s s' : FT}
    (hrefl : ∀ ts, I ts → R ts ts) (htrans : ∀ a b d, R a b → R b d → R a d)
    (hld : ∀ j l p sp ty ts, I ts → Tensor.ResPres I R ts (((tport c).ld j l p sp ty).run ts))
    (hst : ∀ j l p sp ty v sv ts, I ts → Tensor.ResPres I R ts (((tport c).st j l p sp ty v sv).run ts))
    (hedge : ∀ j l w ts, I ts → Tensor.ResPres I R ts (((tport c).edge j l w).run ts))
    (hinit : I (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)))
    (hdone_ok : ∀ ts r1 v, I ts → R (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) ts →
      tdone ts none = .ok r1 → Q (tpast c (ts.fts.getD j s) v) { st0 with mem := ts.mem } r1)
    (hdone_stop : ∀ ts r1 w, I ts → R (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) ts →
      tdone ts (some w) = .ok r1 → Q (unseg (ts.fts.getD j s)) { st0 with mem := ts.mem } r1)
    (h : tensorStep c st0 r0 j s = .ok (s', st', r')) : Q s' st' r' := by
  unfold tensorStep at h; dsimp only at h
  let call : Tensor.Call := { name := (targs c s).2.2.2, args := (targs c s).1, shs := (targs c s).2.1,
                              rty := (targs c s).2.2.1, lane := s.g.t.ctx.tidx % Tensor.SIMD,
                              tidx := s.g.t.ctx.tidx, line := (insAt c s.g.t).line }
  have hcall := Tensor.anyCall_preserves I R hrefl htrans (tport c) hld hst hedge j call
    (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) hinit
  cases hc : (Tensor.anyCall (tport c) j call).run (tstate st0 r0 (({} : Std.HashMap Nat FT).insert j s)) with
  | ok v ts =>
    rw [hc] at h hcall; simp only [pure, Except.pure] at h
    sem_bind_cases h with r1 htd; cases h; exact hdone_ok ts r' v hcall.1 hcall.2 htd
  | error e ts =>
    rw [hc] at h hcall; cases e with
    | fallback _ => simp [throw, throwThe, MonadExceptOf.throw] at h
    | stop w => simp only [pure, Except.pure] at h; sem_bind_cases h with r1 htd; cases h; exact hdone_stop ts r' w hcall.1 hcall.2 htd

/-- `tensorStep` preserves `HzValid` and `HzMono` unconditionally (discharging `htensStep` via
`Tensor.anyCall_preserves` + `tport_hz_mono` + `tdone_hz`). -/
theorem tensorStep_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {j : Nat} {s s' : FT}
    (hv : HzValid r0.hz) (h : tensorStep c st0 r0 j s = .ok (s', st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz :=
  let hp := tport_hz_resPres c
  tensorStep_pres (I := fun ts : TS => HzValid ts.r.hz) (R := fun a b : TS => HzMono a.r.hz b.r.hz)
    (Q := fun _ _ r' => HzValid r'.hz ∧ HzMono r0.hz r'.hz)
    (fun _ hv => HzMono.refl hv.1) (fun _ _ _ h1 h2 => h1.trans h2) hp.1 hp.2.1 hp.2.2 hv
    (fun _ _ _ hv1 hm1 htd => let hf := tdone_hz htd; ⟨hzValid_of_fields hv1 hf.1 hf.2.1 hf.2.2, hm1.trans (hzMono_of_fields hv1.1 hf.1 hf.2.1 hf.2.2)⟩)
    (fun _ _ _ hv1 hm1 htd => let hf := tdone_hz htd; ⟨hzValid_of_fields hv1 hf.1 hf.2.1 hf.2.2, hm1.trans (hzMono_of_fields hv1.1 hf.1 hf.2.1 hf.2.2)⟩) h

/-- `tensorStep` preserves `DefOK P`, `PendingFndOK P`, `PendAtOK P`, and `WwOK` under `RuleOK P`
and leaves `st.ths` unchanged (discharging `htensStep` via `Tensor.anyCall_preserves` + `tport_defOK` + `tdone_defOK`). -/
theorem tensorStep_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st0 st' : GSt} {r0 r' : Run}
    {j : Nat} {s s' : FT}
    (hd : DefOK P r0) (hp : PendingFndOK P r0) (hs : PendAtOK P s) (hww : WwOK r0)
    (h : tensorStep c st0 r0 j s = .ok (s', st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ PendAtOK P s' ∧ st'.ths = st0.ths ∧ WwOK r' := by
  have htp := tport_defOK hR c
  have hft_get : ∀ ts : TS, TSOK P ts → PendAtOK P (ts.fts.getD j s) := fun ts hts => by
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hg : ts.fts[j]? with | none => exact hs | some ft0 => exact hts.2.2.2.1 j ft0 hg
  refine tensorStep_pres (I := TSOK P) (R := fun _ _ => True)
    (Q := fun s' st' r' => DefOK P r' ∧ PendingFndOK P r' ∧ PendAtOK P s' ∧ st'.ths = st0.ths ∧ WwOK r')
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) htp.1 htp.2.1 htp.2.2
    ⟨hd, hp, fun _ hm => by simp [tstate] at hm, fts_insert_ok (fun _ _ hg => by simp at hg) hs, hww⟩
    (fun ts _ v hts _ htd => let ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hts htd; ⟨hd1, hp1, PendAtOK.of_eq (tpast_pendAt c ..) (hft_get ts hts), rfl, hww1⟩)
    (fun ts _ _ hts _ htd => let ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hts htd; ⟨hd1, hp1, PendAtOK.of_eq (unseg_pendAt _) (hft_get ts hts), rfl, hww1⟩) h

private theorem tensorRun_pres {I : TS → Prop} {R : TS → TS → Prop} {Q : GSt → Run → Prop}
    {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {js : List Nat} {site : Nat}
    (hrefl : ∀ ts, I ts → R ts ts) (htrans : ∀ a b d, R a b → R b d → R a d)
    (hld : ∀ j l p sp ty ts, I ts → Tensor.ResPres I R ts (((tport c).ld j l p sp ty).run ts))
    (hst : ∀ j l p sp ty v sv ts, I ts → Tensor.ResPres I R ts (((tport c).st j l p sp ty v sv).run ts))
    (hedge : ∀ j l w ts, I ts → Tensor.ResPres I R ts (((tport c).edge j l w).run ts))
    (hinit : I (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})))
    (hstop : ∀ ts r1 w, I ts → R (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})) ts →
      tdone ts (some w) = .ok r1 → Q { st0 with mem := ts.mem } r1)
    (hok : ∀ ts r1 ths r2, I ts → R (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})) ts →
      tdone ts none = .ok r1 →
      forIn (m := Except String) js st0.ths (fun k a => .ok (.yield (a.set! k (lazyNext { tpast c (ts.fts.getD k default) none false with lazy := true })))) = .ok ths →
      r2.hz = r1.hz ∧ r2.found = r1.found ∧ r2.pending = r1.pending ∧ r2.rd.ww = r1.rd.ww →
      Q { st0 with ths, mem := ts.mem, cur := 0 } r2)
    (h : tensorRun c st0 r0 js site = .ok (st', r')) : Q st' r' := by
  have hpost : ∀ (res : EStateM.Result Tensor.Err TS Unit),
      Tensor.ResPres I R (tstate st0 r0 (js.foldl (fun m j => m.insert j st0.ths[j]!.state) {})) res →
      tensorRunPost c st0 js res = .ok (st', r') → Q st' r' := fun res hres hp => by
    cases res with
    | error e ts =>
      cases e with
      | fallback _ => simp [tensorRunPost, throw, throwThe, MonadExceptOf.throw] at hp
      | stop w =>
        unfold tensorRunPost at hp; dsimp only [pure, Except.pure] at hp
        cases htd : tdone ts (some w) with
        | error _ => rw [htd] at hp; cases hp
        | ok r1 => rw [htd] at hp; dsimp only [bind, Except.bind] at hp; cases hp; exact hstop ts r' w hres.1 hres.2 htd
    | ok _ ts =>
      unfold tensorRunPost at hp; dsimp only [pure, Except.pure] at hp
      cases htd : tdone ts none with
      | error _ => rw [htd] at hp; cases hp
      | ok r1 =>
        rw [htd] at hp; dsimp only [bind, Except.bind] at hp
        cases h1 : forIn (m := Except String) js st0.ths _ with
        | error _ => rw [h1] at hp; cases hp
        | ok ths =>
          rw [h1] at hp; dsimp only [bind, Except.bind] at hp
          cases h2 : forIn (m := Except String) (js.map (· / SIMD)).eraseDups r1 _ with
          | error _ => rw [h2] at hp; cases hp
          | ok r2 =>
            rw [h2] at hp; dsimp only [bind, Except.bind] at hp; cases hp
            have hr2 : r'.hz = r1.hz ∧ r'.found = r1.found ∧ r'.pending = r1.pending ∧ r'.rd.ww = r1.rd.ww :=
              forIn_except_list_pres (fun cur : Run => cur.hz = r1.hz ∧ cur.found = r1.found ∧ cur.pending = r1.pending ∧ cur.rd.ww = r1.rd.ww)
                _ (fun _ _ _ hb => hb) ⟨rfl, rfl, rfl, rfl⟩ h2
            exact hok ts r1 ths r' hres.1 hres.2 htd h1 hr2
  unfold tensorRun at h; dsimp only at h
  split at h
  · exact hpost _ (Tensor.runConv_preserves I R hrefl htrans (tport c) hld hst hedge _ _ _ _ site _ _ hinit) h
  · exact hpost _ (Tensor.runMatmul_preserves I R hrefl htrans (tport c) hld hst hedge _ _ _ site _ _ hinit) h
  · cases h

/-- `tensorRun` preserves `HzValid` and `HzMono` unconditionally (discharging `htensRun` via
`Tensor.runConv_preserves` / `Tensor.runMatmul_preserves` + `tport_hz_mono` + `tdone_hz`). -/
theorem tensorRun_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {js : List Nat} {site : Nat}
    (hv : HzValid r0.hz) (h : tensorRun c st0 r0 js site = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz :=
  let hp := tport_hz_resPres c
  tensorRun_pres (I := fun ts : TS => HzValid ts.r.hz) (R := fun a b : TS => HzMono a.r.hz b.r.hz)
    (Q := fun _ r' => HzValid r'.hz ∧ HzMono r0.hz r'.hz)
    (fun _ hv => HzMono.refl hv.1) (fun _ _ _ h1 h2 => h1.trans h2) hp.1 hp.2.1 hp.2.2 hv
    (fun _ _ _ hv1 hm1 htd => let hf := tdone_hz htd; ⟨hzValid_of_fields hv1 hf.1 hf.2.1 hf.2.2, hm1.trans (hzMono_of_fields hv1.1 hf.1 hf.2.1 hf.2.2)⟩)
    (fun _ _ _ _ hv1 hm1 htd _ hr2 => by
      have hf := tdone_hz htd; rw [hr2.1]
      exact ⟨hzValid_of_fields hv1 hf.1 hf.2.1 hf.2.2, hm1.trans (hzMono_of_fields hv1.1 hf.1 hf.2.1 hf.2.2)⟩) h

/-- `tensorRun` preserves `DefOK P`, `PendingFndOK P`, `ThsOK P`, and `WwOK` under `RuleOK P`
(discharging `htensRun` via `Tensor.runConv_preserves` / `Tensor.runMatmul_preserves` +
`tport_defOK` + `tdone_defOK`). -/
theorem tensorRun_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st0 st' : GSt} {r0 r' : Run}
    {js : List Nat} {site : Nat}
    (hd : DefOK P r0) (hp : PendingFndOK P r0) (hth : ThsOK P st0) (hww : WwOK r0)
    (h : tensorRun c st0 r0 js site = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  have htp := tport_defOK hR c
  have hfts0 : ∀ j ft, (js.foldl (fun m j => m.insert j st0.ths[j]!.state) ({} : Std.HashMap Nat FT)).get? j = some ft → PendAtOK P ft := by
    have hfold : ∀ (l : List Nat) (m : Std.HashMap Nat FT),
        (∀ j ft, m.get? j = some ft → PendAtOK P ft) →
        ∀ j ft, (l.foldl (fun m k => m.insert k st0.ths[k]!.state) m).get? j = some ft → PendAtOK P ft := by
      intro l; induction l with
      | nil => intro _ hm; exact hm
      | cons k rest ih => intro m hm; exact ih _ (fts_insert_ok hm (ths_getBang_ok hth k).state_ok)
    exact hfold js {} (fun _ _ hg => by simp at hg)
  refine tensorRun_pres (I := TSOK P) (R := fun _ _ => True)
    (Q := fun st' r' => DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r')
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) htp.1 htp.2.1 htp.2.2
    ⟨hd, hp, fun _ hm => by simp [tstate] at hm, hfts0, hww⟩
    (fun _ _ _ hts _ htd => let ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hts htd; ⟨hd1, hp1, hth, hww1⟩)
    (fun ts _ ths _ hts _ htd h1 hr2 => by
      obtain ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hts htd
      have hths : ∀ z ∈ ths, YieldOK P z :=
        forIn_except_list_pres (fun a : Array (Group.Yield FT Mem) => ∀ y ∈ a, YieldOK P y) _
          (fun k _ a h0 => by
            have hft_k : PendAtOK P (ts.fts.getD k default) := by
              rw [Std.HashMap.getD_eq_getD_getElem?]
              cases hg : ts.fts[k]? with | none => exact PendAtOK.default_ok | some ft0 => exact hts.2.2.2.1 k ft0 hg
            exact ths_setBang_ok h0 k (YieldOK.lazyNext_ok (PendAtOK.of_eq (tpast_pendAt c (ts.fts.getD k default) none false) hft_k))) hth h1
      exact ⟨fun k g hk hdef => hd1 k g (hr2.2.1 ▸ hk) hdef, fun f hf => hp1 f (hr2.2.2.1 ▸ hf), hths,
             by unfold WwOK StWwOK; rw [hr2.2.2.2]; exact hww1⟩) h

/-! ## Unified `act`, `tensorFire`, `runTgIdle`, `runTgStep`, and `runTgFuel` combinators -/

private theorem actRunPost_pres {I : Run → Prop} {j : Nat} {st0 st' : GSt} {r0 r' : Run} {res : Res}
    (hstep : ∀ r3 r4 : Run, r3.found = r0.found ∧ r3.pending = r0.pending ∧ r3.rd.ww = r0.rd.ww ∧ r3.hz = r0.hz →
      r3.addAll (res.acc.stamp 0).fs = .ok r4 → I r4)
    (hpost : actRunPost j st0 r0 res = .ok (st', r')) :
    st' = { st0 with ths := st0.ths.set! j res.y } ∧ I r' := by
  unfold actRunPost at hpost; dsimp only at hpost; simp only [pure, Except.pure] at hpost
  sem_bind_cases hpost with r4 haa; cases hpost
  refine ⟨rfl, hstep _ r' ?_ haa⟩
  cases (res.acc.stamp 0).syncTaint <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem actRun_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} (s : FT) (st0 : GSt) (r0 : Run) (j : Nat)
    {st' : GSt} {r' : Run}
    (hr0 : DefOK P r0) (hp0 : PendingFndOK P r0) (hth0 : ThsOK P st0) (hs : PendAtOK P s) (hww0 : WwOK r0)
    (hact : actRun c j s st0 r0 = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  unfold actRun at hact; dsimp only at hact
  let acc0 : Acc :=
    { nan := r0.nan, rt := r0.rt, lvl := r0.mwLvl, awr := r0.awr, ovf := r0.ovf,
      frees := r0.frees, emu64 := r0.emu64, oobw := r0.oobw, tex := r0.tex, dx := r0.dx,
      lin := if r0.init then 0 else st0.tg + 1, epoch := r0.epoch, epDev := r0.epDev, epTg := r0.epTg,
      tr := r0.tr.map (·.segment) }
  have hres := FinderSoundFnext.fnext_resOK hR c { s with lazy := false } r0.ms acc0 hs (fun _ hm => by simp [acc0] at hm)
  obtain ⟨rfl, hd', hp', hww'⟩ := actRunPost_pres (r0 := { r0 with ms := {} })
    (I := fun r' => DefOK P r' ∧ PendingFndOK P r' ∧ WwOK r')
    (fun r3 r4 ⟨hf, hpe, hww, _⟩ haa => by
      have hd3 : DefOK P r3 := fun k g hk hd => hr0 k g (hf ▸ hk) hd
      have hp3 : PendingFndOK P r3 := fun f hfm => hp0 f (hpe ▸ hfm)
      obtain ⟨hd4, hp4⟩ := addAll_fnd_inv hR hd3 hp3 (stamp_fndOK (l := 0) hR hres.1) haa
      exact ⟨hd4, hp4, by unfold WwOK StWwOK; rw [addAll_rd haa, hww]; exact hww0⟩) hact
  exact ⟨hd', hp', ths_setBang_ok hth0 j hres.2, hww'⟩

private theorem actRun_hz_mono {c : Cfg} (s : FT) (st0 : GSt) (r0 : Run) (j : Nat) {st' : GSt} {r' : Run}
    (hv0 : HzValid r0.hz) (hact : actRun c j s st0 r0 = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  unfold actRun at hact; dsimp only at hact
  obtain ⟨_, h⟩ := actRunPost_pres (r0 := { r0 with ms := {} }) (res := _)
    (I := fun r' => HzValid r'.hz ∧ HzMono r0.hz r'.hz)
    (fun r3 r4 ⟨_, _, _, hhz⟩ haa => by
      have hf := addAll_hz_fields haa; rw [hhz] at hf
      exact ⟨hzValid_of_fields hv0 hf.1 hf.2.1 hf.2.2, hzMono_of_fields hv0.1 hf.1 hf.2.1 hf.2.2⟩) hact
  exact h

private theorem act_pres {I : GSt → Run → Prop} {J : FT → Prop} {Y : Group.Yield FT Mem → Prop}
    {c : Cfg} {st st' : GSt} {r r' : Run} {j : Nat}
    (hy : Y st.ths[j]!)
    (hclr : I { st with ths := st.ths.set! j default } r)
    (hcur : ∀ s1 r1, I s1 r1 → I { s1 with cur := j } r1)
    (htens : ∀ s s1 st1 r1, J s → I { st with ths := st.ths.set! j default } r →
      tensorStep c { st with ths := st.ths.set! j default } r j s = .ok (s1, st1, r1) → I st1 r1 ∧ J s1)
    (hfence_y : ∀ fl o sc s, Y (.fence fl o sc s) → J s)
    (hload_y : ∀ l n line s k, Y (.load l n line s k) → J s ∧ ∀ ft bs, J ft → J (k ft bs))
    (hstore_y : ∀ l bs line s, Y (.store l bs line s) → J s)
    (hatom_y : ∀ l n u o sc line s k, Y (.atomic l n u o sc line s k) → J s ∧ ∀ ft bs, J ft → J (k ft bs))
    (hfault_y : ∀ f line s, Y (.fault f line s) → J s)
    (hJ_pend : ∀ ft1 ft2, ft1.pendAt = ft2.pendAt → J ft2 → J ft1)
    (hset : ∀ st1 r1 ft1, I st1 r1 → J ft1 → I { st1 with ths := st1.ths.set! j (.done ft1) } r1)
    (hstop : ∀ st1 r1 ft1 msg, I st1 r1 → J ft1 →
      I { st1 with ths := st1.ths.set! j (.done (unseg ft1)) } { r1 with stopped := some msg, done := true })
    (hsyncF : ∀ st1 r1 sem, I st1 r1 → I st1 { r1 with rd := r1.rd.syncFence j sem })
    (hsyncA : ∀ st1 r1 key ak sem, I st1 r1 → I st1 { r1 with rd := r1.rd.syncAtomic j key ak sem })
    (hml : ∀ st1 r1 r2 l n why bs, I st1 r1 → r1.memLoad st1.mem l n why = .ok (r2, bs) → I st1 r2)
    (hms : ∀ st1 r1 r2 m2 l bs why, I st1 r1 → r1.memStore st1.mem l bs why = .ok (r2, m2) → I { st1 with mem := m2 } r2)
    (hdev : ∀ st1 r1 alloc lo hi, I st1 r1 → I st1 (r1.recordDevRead st1.mem alloc lo hi))
    (hacc : ∀ st1 r1 r2 s1 s2 l n w at_ line, I st1 r1 → J s1 →
      r1.access j s1 l n w at_ line st1.mem = .ok (r2, s2) → I st1 r2 ∧ J s2)
    (hrun : ∀ s1 st1 r1 st2 r2, I st1 r1 → J s1 → actRun c j s1 st1 r1 = .ok (st2, r2) → I st2 r2)
    (ha : act c st r j = .ok (st', r')) : I st' r' := by
  unfold act at ha; dsimp only at ha; simp only [pure, Except.pure] at ha
  cases hthj : st.ths[j]! with
  | fence fl o sc s =>
    rw [hthj] at ha hy; dsimp only at ha
    have hjs := hfence_y fl o sc s hy
    split at ha
    · sem_bind_cases ha with tres hts; rcases tres with ⟨s1, st1, r1⟩
      obtain ⟨hI1, hJ1⟩ := htens s s1 st1 r1 hjs hclr hts
      split at ha
      · cases ha; exact hset st1 r1 s1 hI1 hJ1
      · exact hrun s1 { st1 with cur := j } r1 st' r' (hcur st1 r1 hI1) hJ1 ha
    · cases hf : s.fence with
      | none => rw [hf] at ha; exact hrun { s with fence := none } _ _ _ _ (hcur _ _ hclr) (hJ_pend { s with fence := none } s rfl hjs) ha
      | some sem => rw [hf] at ha; exact hrun { s with fence := none } _ _ _ _ (hcur _ _ (hsyncF _ _ sem hclr)) (hJ_pend { s with fence := none } s rfl hjs) ha
  | load l n line s k =>
    rw [hthj] at ha hy; dsimp only at ha
    obtain ⟨hjs, hk⟩ := hload_y l n line s k hy
    sem_bind_cases ha with ml hml1
    have hI1 := hml { st with ths := st.ths.set! j default } r ml.1 l n _ ml.2 hclr hml1
    cases hnan : s.nanLd with
    | none =>
      rw [hnan] at ha; dsimp only at ha
      sem_bind_cases ha with rs hrs; cases hrs
      obtain ⟨ar, hacc1, ha⟩ := ha
      obtain ⟨hI2, hJ2⟩ := hacc { st with ths := st.ths.set! j default } ml.1 ar.1 s ar.2 l n false false line hI1 hjs hacc1
      exact hrun (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 st' r' (hcur _ ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
    | some ty =>
      rw [hnan] at ha; dsimp only at ha
      have hI1' := hdev { st with ths := st.ths.set! j default } ml.1 l.alloc (l.off - 3) (l.off + n + 3) hI1
      cases hnb : nanBits c.env.layout ty l.off _ with
      | none => rw [hnb] at ha; sem_bind_cases ha with u hu; cases hu
      | some b =>
        rw [hnb] at ha
        cases b with
        | false =>
          sem_bind_cases ha with rs hrs; cases hrs
          obtain ⟨ar, hacc1, ha⟩ := ha
          obtain ⟨hI2, hJ2⟩ := hacc { st with ths := st.ths.set! j default } _ ar.1 { s with nanLd := none } ar.2 l n false false line
            hI1' (hJ_pend { s with nanLd := none } s rfl hjs) hacc1
          exact hrun (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 st' r' (hcur _ ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
        | true =>
          sem_bind_cases ha with rs hrs; cases hrs
          obtain ⟨ar, hacc1, ha⟩ := ha
          let s1 : FT := { s with nanLd := none, sh := { s.sh with regs := s.sh.regs.modify s.g.t.pending Shd.approx } }
          obtain ⟨hI2, hJ2⟩ := hacc { st with ths := st.ths.set! j default } _ ar.1 s1 ar.2 l n false false line
            hI1' (hJ_pend s1 s rfl hjs) hacc1
          exact hrun (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 st' r' (hcur _ ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
  | store l bs line s =>
    rw [hthj] at ha hy; dsimp only at ha
    sem_bind_cases ha with ms hms1
    obtain ⟨ar, hacc1, ha⟩ := ha
    obtain ⟨hI2, hJ2⟩ := hacc { st with ths := st.ths.set! j default, mem := ms.2 } ms.1 ar.1 s ar.2 l bs.size true false line
      (hms _ r ms.1 ms.2 l bs _ hclr hms1) (hstore_y l bs line s hy) hacc1
    exact hrun ar.2 _ ar.1 st' r' (hcur _ ar.1 hI2) hJ2 ha
  | atomic l n upd o sc line s k =>
    rw [hthj] at ha hy; dsimp only at ha
    obtain ⟨hjs, hk⟩ := hatom_y l n upd o sc line s k hy
    sem_bind_cases ha with ml hml1
    have hI1 := hml _ r ml.1 l n _ ml.2 hclr hml1
    cases hpA : s.pendAt with
    | none => rw [hpA] at ha; cases ha
    | some p =>
      rw [hpA] at ha; dsimp only at ha
      cases hupd : upd ml.2 with
      | none =>
        rw [hupd] at ha; dsimp only at ha
        sem_bind_cases ha with ar hacc1
        let st1 : GSt := { st with ths := st.ths.set! j default }
        let key := (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off)
        let r1 : Run := { ml.1 with rd := ml.1.rd.syncAtomic j key .load p.sem }
        let s1 : FT := { s with pendAt := some p, rtaint := p.taint || (RaceDet.AKind.load == .rmw && p.cmpTaint) }
        obtain ⟨hI2, hJ2⟩ := hacc st1 r1 ar.1 s1 ar.2 l n false true line (hsyncA st1 ml.1 key .load p.sem hI1) (hJ_pend s1 s hpA.symm hjs) hacc1
        exact hrun (k ar.2 ml.2) { st1 with cur := j } ar.1 st' r' (hcur st1 ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
      | some nw =>
        rw [hupd] at ha; dsimp only at ha
        split at ha
        · cases ha
        · sem_bind_cases ha with ms hms1
          obtain ⟨ar, hacc1, ha⟩ := ha
          let st1 : GSt := { st with ths := st.ths.set! j default }
          let kind : RaceDet.AKind := if p.storeOnly then .store else .rmw
          let key := (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off)
          let r1 : Run := { ml.1 with rd := ml.1.rd.syncAtomic j key kind p.sem }
          let s1 : FT := { s with pendAt := some p, rtaint := p.taint || (kind == .rmw && p.cmpTaint) }
          have hmsI : I { st1 with mem := ms.2 } ms.1 := hms st1 r1 ms.1 ms.2 l nw _ (hsyncA st1 ml.1 key kind p.sem hI1) hms1
          obtain ⟨hI2, hJ2⟩ := hacc { st1 with mem := ms.2 } ms.1 ar.1 s1 ar.2 l n true true line hmsI (hJ_pend s1 s hpA.symm hjs) hacc1
          exact hrun (k ar.2 ml.2) { st1 with mem := ms.2, cur := j } ar.1 st' r' (hcur _ ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
  | fault f line s =>
    rw [hthj] at ha hy
    cases f with
    | unsupported w =>
      dsimp only at ha; split at ha
      · cases ha; exact hstop _ _ s _ hclr (hfault_y _ _ s hy)
      · cases ha
    | _ => cases ha
  | coll _ _ _ _ _ _ | barrier _ _ _ _ | spin _ _ _ _ | done _ => simp only [hthj] at ha; cases ha

private theorem act_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run} {j : Nat}
    {st' : GSt} {r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (ha : act c st r j = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  act_pres (I := fun s x => DefOK P x ∧ PendingFndOK P x ∧ ThsOK P s ∧ WwOK x) (J := PendAtOK P) (Y := YieldOK P)
    (ths_getBang_ok hth j) ⟨hr, hp, ths_setBang_ok hth j PendAtOK.default_ok, hww⟩
    (fun _ _ h => h)
    (fun s _ _ _ hjs ⟨hd0, hp0, hth0, hww0⟩ hts => by
      obtain ⟨hd1, hp1, hpa1, hths1, hww1⟩ := tensorStep_defOK hR hd0 hp0 hjs hww0 hts
      exact ⟨⟨hd1, hp1, fun y hy => hth0 y (hths1 ▸ hy), hww1⟩, hpa1⟩)
    (fun _ _ _ _ hy => hy) (fun _ _ _ _ _ hy => hy) (fun _ _ _ _ hy => hy)
    (fun _ _ _ _ _ _ _ _ hy => hy) (fun _ _ _ hy => hy) (fun _ _ h => PendAtOK.of_eq h)
    (fun _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hft => ⟨hd0, hp0, ths_setBang_ok hth0 j hft, hww0⟩)
    (fun _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hft => ⟨hd0, hp0, ths_setBang_ok hth0 j (PendAtOK.of_eq (unseg_pendAt _) hft), hww0⟩)
    (fun _ _ _ ⟨hd0, hp0, hth0, hww0⟩ => ⟨hd0, hp0, hth0, by unfold WwOK StWwOK; rw [syncFence_ww]; exact hww0⟩)
    (fun _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ => ⟨hd0, hp0, hth0, by unfold WwOK StWwOK; rw [syncAtomic_ww]; exact hww0⟩)
    (fun _ _ _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hml => by
      have hp' := memLoad_pres hml
      exact ⟨fun k g hk hdef => hd0 k g (hp'.1 ▸ hk) hdef, fun f hf => hp0 f (hp'.2.1 ▸ hf), hth0,
             by unfold WwOK; rw [hp'.2.2.2.2]; exact hww0⟩)
    (fun _ _ _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hms => by
      have hp' := memStore_pres hms
      exact ⟨fun k g hk hdef => hd0 k g (hp'.1 ▸ hk) hdef, fun f hf => hp0 f (hp'.2.1 ▸ hf), hth0,
             by unfold WwOK; rw [hp'.2.2.2.2]; exact hww0⟩)
    (fun st1 r1 alloc lo hi ⟨hd0, hp0, hth0, hww0⟩ => by
      have hp' := recordDevRead_pres r1 st1.mem alloc lo hi
      exact ⟨fun k g hk hdef => hd0 k g (hp'.1 ▸ hk) hdef, fun f hf => hp0 f (hp'.2.1 ▸ hf), hth0,
             by unfold WwOK; rw [hp'.2.2.1]; exact hww0⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hjs hacc => by
      obtain ⟨hd1, hp1, hpa1, hww1⟩ := access_fnd_defOK hR hd0 hp0 hww0 hacc
      exact ⟨⟨hd1, hp1, hth0, hww1⟩, PendAtOK.of_eq hpa1 hjs⟩)
    (fun _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hjs hrun => actRun_defOK hR _ _ _ j hd0 hp0 hth0 hjs hww0 hrun) ha

private theorem act_hz_mono {c : Cfg} {st : GSt} {r : Run} {j : Nat} {st' : GSt} {r' : Run}
    (hv : HzValid r.hz) (ha : act c st r j = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  act_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) (J := fun _ => True) (Y := fun _ => True)
    trivial ⟨hv, HzMono.refl hv.1⟩ (fun _ _ h => h)
    (fun _ _ _ _ _ ⟨hv0, hm0⟩ hts => let ⟨hv1, hm1⟩ := tensorStep_hz_mono hv0 hts; ⟨⟨hv1, hm0.trans hm1⟩, trivial⟩)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ h _ => h) (fun _ _ _ _ h _ => h) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨hv0, hm0⟩ hml => by have h := (memLoad_pres hml).2.2.2.1; rw [h]; exact ⟨hv0, hm0⟩)
    (fun _ _ _ _ _ _ _ ⟨hv0, hm0⟩ hms => by have h := (memStore_pres hms).2.2.2.1; rw [h]; exact ⟨hv0, hm0⟩)
    (fun st1 r1 alloc lo hi ⟨hv0, hm0⟩ => by have h := (recordDevRead_pres r1 st1.mem alloc lo hi).2.2.2; rw [h]; exact ⟨hv0, hm0⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hv0, hm0⟩ _ hacc =>
      let ⟨_, _, hv1, hm1⟩ := access_hzRec hv0 hacc; ⟨⟨hv1, hm0.trans hm1⟩, trivial⟩)
    (fun _ _ _ _ _ ⟨hv0, hm0⟩ _ hrun =>
      let ⟨hv1, hm1⟩ := actRun_hz_mono _ _ _ j hv0 hrun; ⟨hv1, hm0.trans hm1⟩) ha

private theorem tensorFire_pres {I : GSt → Run → Prop} {c : Cfg} {st : GSt} {r : Run}
    {st' : GSt} {r' : Run}
    (hI : I st r)
    (hunif : ∀ st0 r0 r1 js scope site, I st0 r0 →
      tensorUniform st0 r0 js scope site = .ok (some r1) → I st0 r1)
    (hrun : ∀ st0 r0 st1 r1 js site, I st0 r0 →
      tensorRun c st0 r0 js site = .ok (st1, r1) → I st1 r1)
    (hfire : tensorFire c st r = .ok (some (st', r'))) :
    I st' r' := by
  unfold tensorFire at hfire; dsimp only at hfire
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hfire
  generalize ((List.range st.ths.size).filter fun x => st.ths[x]!.isColl) = colls at hfire
  generalize (colls.filter fun j => st.ths[j]!.state.tens && wholeRun c st.ths[j]!.state) = whole at hfire
  cases hw : !whole.isEmpty with
  | true =>
    simp only [hw, ↓reduceIte] at hfire
    split at hfire
    · cases hfire
    · sem_bind_cases hfire with uo htu
      cases uo with
      | some r1 => cases hfire; exact hunif st r r' _ _ _ hI htu
      | none => sem_bind_cases hfire with tr htr; cases hfire; exact hrun st r _ _ _ _ hI htr
  | false =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hfire
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfire
    sem_bind_cases hfire with res hfor
    have hres := forIn_except_list_mem_yield_done
      (fun stp : Option (Option (GSt × Run)) × GSt × Run × Bool × Bool => stp.1 = none ∧ I stp.2.1 stp.2.2.1)
      (fun stp : Option (Option (GSt × Run)) × GSt × Run × Bool × Bool =>
        stp.1.isSome ∧ ∀ st1 r1, stp.1 = some (some (st1, r1)) → I st1 r1)
      _ _ ((none : Option (Option (GSt × Run))), st, r, false, false) res (fun g _ ⟨ret, curSt, curR, a, o⟩ ⟨hret, hcur⟩ => by
        subst hret; dsimp only
        cases bestSite curSt.ths (sgLanes st.ths.size g) with
        | none => exact ⟨rfl, hcur⟩
        | some site =>
          dsimp only
          refine ite_prop (ForInStepYD _ _) ⟨rfl, hcur⟩ (ite_prop (ForInStepYD _ _) (by simp only [ForInStepYD, except_bind_err]) ?_)
          dsimp only [ForInStepYD]; simp only [bind, Except.bind]
          cases htu : tensorUniform curSt curR _ _ _ with
          | error _ => trivial
          | ok uo =>
            cases uo with
            | some r1 => exact ⟨rfl, fun _ _ he => by cases he; exact hunif curSt curR r1 _ _ _ hcur htu⟩
            | none =>
              cases htr : tensorRun c curSt curR _ _ with
              | error _ => trivial
              | ok tr =>
                have htrI := hrun curSt curR tr.1 tr.2 _ _ hcur htr
                exact ite_prop (ForInStepYD _ _) ⟨rfl, fun _ _ he => by cases he; exact htrI⟩ ⟨rfl, htrI⟩)
      ⟨rfl, hI⟩ hfor
    rcases hres with ⟨hnone, hfin⟩ | ⟨_, hdone⟩
    · simp only [hnone] at hfire; split at hfire
      · cases hfire; exact hfin
      · cases hfire
    · cases hres1 : res.1 with
      | none => simp [hres1] at hfire; cases res.2.2.2.1 <;> simp_all
      | some ret => simp only [hres1, Except.ok.injEq] at hfire; exact hdone st' r' (by rw [hres1, hfire])

private theorem tensorFire_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run}
    {st' : GSt} {r' : Run}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (hfire : tensorFire c st r = .ok (some (st', r'))) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  tensorFire_pres (I := fun s x => DefOK P x ∧ PendingFndOK P x ∧ ThsOK P s ∧ WwOK x) ⟨hr, hp, hth, hww⟩
    (fun _ _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ htu => by
      obtain ⟨hd1, hp1, hrd1⟩ := tensorUniform_fnd_defOK hR hd0 hp0 htu
      exact ⟨hd1, hp1, hth0, by unfold WwOK; rw [hrd1]; exact hww0⟩)
    (fun _ _ _ _ _ _ ⟨hd0, hp0, hth0, hww0⟩ htr => tensorRun_defOK hR hd0 hp0 hth0 hww0 htr) hfire

private theorem tensorFire_hz_mono {c : Cfg} {st : GSt} {r : Run} {st' : GSt} {r' : Run}
    (hv : HzValid r.hz) (hfire : tensorFire c st r = .ok (some (st', r'))) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  tensorFire_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) ⟨hv, HzMono.refl hv.1⟩
    (fun _ _ _ _ _ _ ⟨hvc, hmc⟩ htu =>
      let hf := tensorUniform_hz htu
      ⟨hzValid_of_fields hvc hf.1 hf.2.1 hf.2.2, hmc.trans (hzMono_of_fields hvc.1 hf.1 hf.2.1 hf.2.2)⟩)
    (fun _ _ _ _ _ _ ⟨hvc, hmc⟩ htr => let ⟨hv1, hm1⟩ := tensorRun_hz_mono hvc htr; ⟨hv1, hmc.trans hm1⟩) hfire

private theorem runTgIdle_pres {I : GSt → Run → Prop} {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hI : I st r)
    (htf : ∀ st1 r1, tensorFire c st r = .ok (some (st1, r1)) → I st1 r1)
    (hsbc : ∀ r1, simdBarCheck st r = .ok r1 → I st r1)
    (hfc : ∀ r1 st', I st r1 → fireColl c st = .ok st' → I st' { r1 with rd := fired (collMasks st) st' r1.rd })
    (hfl : ∀ r1 r2, I st r1 → r1.flush = .ok r2 → I st r2)
    (hfin : ∀ r1 r2, I st r1 → r1.finalize = .ok r2 → I st r2)
    (hbc : ∀ r1, barrierCheck st r = .ok r1 → I st r1)
    (hfb : ∀ r1 st' flags all waiting, I st r1 → Group.fireBarrier lazyNext st = .ok st' →
      I st' { r1 with epoch := r1.epoch + 1, epDev := r1.epDev + (if all &&& 1 != 0 then 1 else 0),
                      epTg := r1.epTg + (if all &&& 2 != 0 then 1 else 0),
                      rd := r1.rd.barrier flags r1.rc.usesAtomics waiting all r1.rc.strict,
                      tex := if all &&& 4 != 0 then r1.tex.clearRaces else r1.tex })
    (hn : runTgIdle c st r = .ok step) : I (stepSt step) (stepRun step) := by
  unfold runTgIdle at hn; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hn
  split at hn
  · sem_bind_cases hn with tfo htfc
    cases tfo with
    | some pair =>
      cases hdone : pair.2.done <;> simp only [hdone, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hn <;> (subst hn; exact htf pair.1 pair.2 htfc)
    | none =>
      cases hsbc1 : simdBarCheck st r with
      | error _ => rw [hsbc1] at hn; cases hn
      | ok r1 =>
        rw [hsbc1] at hn; dsimp only [bind, Except.bind] at hn
        have hI1 := hsbc r1 hsbc1
        split at hn
        · cases hn; exact hI1
        · cases hfc1 : fireColl c st with
          | ok st' => rw [hfc1] at hn; cases hn; exact hfc r1 st' hI1 hfc1
          | error e => rw [hfc1] at hn; rcases e with ⟨e1, _⟩; cases e1 with | fault _ _ _ f => cases f <;> cases hn | _ => cases hn
  · split at hn
    · cases hn; exact hI
    · split at hn
      · cases hloop : (forIn (m := Except String) st.ths () _) with
        | error _ => rw [hloop] at hn; cases hn
        | ok _ =>
          rw [hloop] at hn; simp only [except_bind_ok] at hn
          sem_bind_cases hn with r1 hfl1
          obtain ⟨r2, hfin1, hn⟩ := hn
          cases hn; exact hfin r1 r2 (hfl r r1 hI hfl1) hfin1
      · sem_bind_cases hn with r1 hbc1
        have hI1 := hbc r1 hbc1
        split at hn
        · cases hn; exact hI1
        · sem_bind_cases hn with r2 hfl1
          have hI2 := hfl r1 r2 hI1 hfl1
          cases hfb1 : Group.fireBarrier lazyNext st with
          | ok st' => rw [hfb1] at hn; cases hn; exact hfb r2 st' _ _ _ hI2 hfb1
          | error e => rw [hfb1] at hn; rcases e with ⟨e1, _⟩; cases e1 with | fault _ _ _ f => cases f <;> cases hn | _ => cases hn

private theorem runTgIdle_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (hn : runTgIdle c st r = .ok step) :
    DefOK P (stepRun step) ∧ PendingFndOK P (stepRun step) ∧ ThsOK P (stepSt step) ∧ WwOK (stepRun step) :=
  runTgIdle_pres (I := fun s x => DefOK P x ∧ PendingFndOK P x ∧ ThsOK P s ∧ WwOK x) ⟨hr, hp, hth, hww⟩
    (fun _ _ h => tensorFire_defOK hR hr hp hth hww h)
    (fun _ h => let ⟨hd1, hp1, hrd1⟩ := simdBarCheck_fnd_defOK hR hr hp h; ⟨hd1, hp1, hth, by unfold WwOK; rw [hrd1]; exact hww⟩)
    (fun _ _ ⟨hd1, hp1, hth1, hww1⟩ h => ⟨hd1, hp1, fireColl_thsOK hth1 h, by unfold WwOK StWwOK; dsimp only; rw [fired_ww]; exact hww1⟩)
    (fun _ _ ⟨hd1, hp1, hth1, hww1⟩ h => let ⟨hd2, hp2, hww2⟩ := flush_fnd_defOK hR hd1 hp1 hww1 h; ⟨hd2, hp2, hth1, hww2⟩)
    (fun _ _ ⟨hd1, hp1, hth1, hww1⟩ h => let ⟨hd2, hp2, hww2⟩ := finalize_fnd_defOK hR hd1 hp1 hww1 h; ⟨hd2, hp2, hth1, hww2⟩)
    (fun _ h => let ⟨hd1, hp1, hrd1⟩ := barrierCheck_fnd_defOK hR hr hp h; ⟨hd1, hp1, hth, by unfold WwOK; rw [hrd1]; exact hww⟩)
    (fun _ _ _ _ _ ⟨hd1, hp1, hth1, hww1⟩ h => ⟨hd1, hp1, fireBarrier_thsOK hth1 h, by unfold WwOK StWwOK; dsimp only; rw [barrier_ww]; exact hww1⟩) hn

private theorem runTgIdle_hz_mono {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hv : HzValid r.hz) (hn : runTgIdle c st r = .ok step) :
    HzValid (stepRun step).hz ∧ HzMono r.hz (stepRun step).hz :=
  runTgIdle_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) ⟨hv, HzMono.refl hv.1⟩
    (fun _ _ h => tensorFire_hz_mono hv h)
    (fun _ h => let hf := simdBarCheck_hz h; ⟨hzValid_of_fields hv hf.1 hf.2.1 hf.2.2, hzMono_of_fields hv.1 hf.1 hf.2.1 hf.2.2⟩)
    (fun _ _ h _ => h)
    (fun _ _ ⟨hv1, hm1⟩ h => let hf := flush_hz h; ⟨hzValid_of_fields hv1 hf.1 hf.2.1 hf.2.2, hm1.trans (hzMono_of_fields hv1.1 hf.1 hf.2.1 hf.2.2)⟩)
    (fun _ _ ⟨hv1, hm1⟩ h => let hf := finalize_hz h; ⟨hzValid_of_fields hv1 hf.1 hf.2.1 hf.2.2, hm1.trans (hzMono_of_fields hv1.1 hf.1 hf.2.1 hf.2.2)⟩)
    (fun _ h => let hf := barrierCheck_hz h; ⟨hzValid_of_fields hv hf.1 hf.2.1 hf.2.2, hzMono_of_fields hv.1 hf.1 hf.2.1 hf.2.2⟩)
    (fun _ _ _ _ _ h _ => h) hn

private theorem runTgStep_pres {I : GSt → Run → Prop} {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hI : I st r)
    (hov : ∀ (ov : DevOv), I st { r with devOv := some { ov with spun := true } })
    (hact : ∀ j st1 r1, act c st r j = .ok (st1, r1) → I st1 r1)
    (hwake : ∀ st1, Group.wake lazyNext Concrete.bytes st = some st1 → I st1 r)
    (hidle : ∀ step, runTgIdle c st r = .ok step → I (stepSt step) (stepRun step))
    (h : runTgStep c st r = .ok step) : I (stepSt step) (stepRun step) := by
  have hdo_act : ∀ j, (do let ar ← act c st r j; if ar.2.done then pure (TgStep.stop ar.1 ar.2 .done) else pure (TgStep.cont ar.1 ar.2)) = .ok step →
      I (stepSt step) (stepRun step) := fun j h1 => by
    simp only [pure, Except.pure] at h1; sem_bind_cases h1 with ar ha
    split at h1 <;> (cases h1; exact hact j ar.1 ar.2 ha)
  unfold runTgStep at h; dsimp only at h; simp only [pure, Except.pure] at h
  cases hff : Group.firstFrom st.ths st.cur with
  | some j =>
    rw [hff] at h; dsimp only at h
    split at h
    · split at h
      · cases h; exact hI
      · split at h
        · cases h; exact hI
        · exact hdo_act j h
    · exact hdo_act j h
  | none =>
    rw [hff] at h; dsimp only at h
    split at h
    · split at h
      · cases h; exact hov _
      · cases hw : Group.wake lazyNext Concrete.bytes st with
        | some st1 => rw [hw] at h; cases h; exact hwake st1 hw
        | none => rw [hw] at h; exact hidle step h
    · cases hw : Group.wake lazyNext Concrete.bytes st with
      | some st1 => rw [hw] at h; cases h; exact hwake st1 hw
      | none => rw [hw] at h; exact hidle step h

/-- Every move of `runTgStep` preserves `DefOK P`, `PendingFndOK P`, `ThsOK P`, and `WwOK` under `RuleOK P`
with zero external hypotheses on `fnext` or `Tensor` (`hfnext`, `htensStep`, and `htensRun` are all
discharged via `FinderSoundFnext.fnext_resOK`, `tensorStep_defOK`, and `tensorRun_defOK`). -/
theorem runTgStep_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTgStep c st r = .ok step) :
    DefOK P (stepRun step) ∧ PendingFndOK P (stepRun step) ∧ ThsOK P (stepSt step) ∧ WwOK (stepRun step) :=
  runTgStep_pres (I := fun s x => DefOK P x ∧ PendingFndOK P x ∧ ThsOK P s ∧ WwOK x)
    ⟨hr, hp, hth, hww⟩ (fun _ => ⟨hr, hp, hth, hww⟩) (fun _ _ _ => act_defOK hR hr hp hth hww)
    (fun _ hw => ⟨hr, hp, wake_thsOK hth hw, hww⟩) (fun _ => runTgIdle_defOK hR hr hp hth hww) h

/-- Every move of `runTgStep` preserves `HzValid` and monotonicity (`HzMono`) of `r.hz.masks`
unconditionally (both non-tensor and tensor moves). -/
theorem runTgStep_hz_mono {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hv : HzValid r.hz) (h : runTgStep c st r = .ok step) :
    HzValid (stepRun step).hz ∧ HzMono r.hz (stepRun step).hz :=
  runTgStep_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz)
    ⟨hv, HzMono.refl hv.1⟩ (fun _ => ⟨hv, HzMono.refl hv.1⟩) (fun _ _ _ => act_hz_mono hv)
    (fun _ _ => ⟨hv, HzMono.refl hv.1⟩) (fun _ => runTgIdle_hz_mono hv) h

private theorem runTgFuel_pres {I : GSt → Run → Prop} {R : GSt → Run → GSt → Run → Prop} {c : Cfg}
    (htrans : ∀ s0 r0 s1 r1 s2 r2, R s0 r0 s1 r1 → R s1 r1 s2 r2 → R s0 r0 s2 r2)
    (hstep : ∀ st r step, I st r → runTgStep c st r = .ok step →
      I (stepSt step) (stepRun step) ∧ R st r (stepSt step) (stepRun step))
    : ∀ (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd},
      I st r → runTgFuel c fuel st r = .ok (st', r', e) → I st' r' ∧ R st r st' r'
  | 0, _, _, _, _, _, _, h => by simp [runTgFuel] at h
  | fuel + 1, st, st', r, r', e, hI, h => by
    unfold runTgFuel at h; sem_bind_cases h with step hs
    obtain ⟨hI1, hR1⟩ := hstep st r step hI hs
    cases step with
    | stop st1 r1 e1 => simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h; exact ⟨hI1, hR1⟩
    | cont st1 r1 =>
      obtain ⟨hI2, hR2⟩ := runTgFuel_pres htrans hstep fuel hI1 h
      exact ⟨hI2, htrans st r st1 r1 st' r' hR1 hR2⟩

/-- Multi-step lift of `runTgStep_defOK` across `runTgFuel` by induction on `fuel`. -/
theorem runTgFuel_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTgFuel c fuel st r = .ok (st', r', e)) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  (runTgFuel_pres (I := fun s x => DefOK P x ∧ PendingFndOK P x ∧ ThsOK P s ∧ WwOK x)
    (R := fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ ⟨hd0, hp0, hth0, hww0⟩ hs => ⟨runTgStep_defOK hR hd0 hp0 hth0 hww0 hs, trivial⟩)
    fuel ⟨hr, hp, hth, hww⟩ h).1

/-- The full threadgroup loop `runTg` preserves `DefOK P r ∧ PendingFndOK P r ∧ ThsOK P st ∧ WwOK r`
under `RuleOK P`, with zero external hypotheses on `fnext` or `Tensor`. -/
theorem runTg_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st st' : GSt} {r r' : Run}
    {e : TgEnd} (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTg c st r = .ok (st', r', e)) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  runTgFuel_defOK hR _ hr hp hth hww h

/-- Multi-step lift of `runTgStep_hz_mono` across `runTgFuel` by induction on `fuel`. -/
theorem runTgFuel_hz_mono {c : Cfg}
    (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hv : HzValid r.hz)
    (h : runTgFuel c fuel st r = .ok (st', r', e)) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  runTgFuel_pres (I := fun _ x => HzValid x.hz) (R := fun _ x0 _ x1 => HzMono x0.hz x1.hz)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ hv0 hs => runTgStep_hz_mono hv0 hs) fuel hv h

/-- The full threadgroup loop `runTg` preserves `HzValid` and monotonicity (`HzMono`)
unconditionally. -/
theorem runTg_hz_mono {c : Cfg} {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hv : HzValid r.hz)
    (h : runTg c st r = .ok (st', r', e)) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  runTgFuel_hz_mono _ hv h

end AIRLean.Sem.FinderSound

