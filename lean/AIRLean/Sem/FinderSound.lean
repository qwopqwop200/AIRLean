import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.MemShadowSound
import AIRLean.Sem.FinderSoundFnext
import AIRLean.Sem.Int
import AIRLean.Sem.Mem
import AIRLean.Sem.ProofUtil

/-!
# Soundness of the finder's tiers, access sets, and run loop

Proves that every finding rule of `Sem.Finder` gives DEFINITE only on `Monitor.Basis.Holds`,
that `Run.add1`/`add`/`addAll`/`flush`/`finalize`/`barrierCheck`/`simdBarCheck` preserve
`DefOK`, that `sharedAcc` matches replay bounds, that `Run.hzRec`/`Run.access` are sound and
monotone on access-set masks, and that `tport`, `tensorStep`, `tensorRun`, `runTgStep`, and
`runTg` preserve `DefOK`/`PendingFndOK`/`ThsOK`/`WwOK` and `HzValid`/`HzMono` with zero
external hypotheses.
-/

namespace AIRLean.Sem.FinderSound
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow AIRLean.Sem.Rules AIRLean.Sem.Monitor
open AIRLean.Sem.Group (Loc SIMD sgLanes bestSite collLanes)
open AIRLean.Sem.Finder
open AIRLean.Sem.MemShadowSound (byteAt_fillBytes byteAt_setBytes size_fillBytes size_setBytes)
open AIRLean.Sem.FinderSoundFnext AIRLean.Sem.ProofUtil

attribute [local irreducible] AIRLean.Sem.Finder.fnext

/-! ## Findings the finder makes -/

theorem accessFnd_definite {ctx : ThreadCtx} {kind : String} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : accessFnd ctx kind line pa a q n = .ok f) :
    f.kind = kind ∧ f.alloc = some q.alloc ∧ f.offset = q.off ∧ f.bytes = n ∧
      (f.definite = true → (Basis.access pa a).Holds) := by
  unfold accessFnd at h; cases h
  exact ⟨rfl, rfl, rfl, rfl, fun hd => (Finding.access kind line pa a).sound (by simpa using hd)⟩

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

theorem rawAcc_suspect {c : Cfg} {ctx : ThreadCtx} {w : Bool} {line : Nat} {pa : Path} {a : Sh}
    {q : Ptr} {n : Nat} {f : Fnd} (h : rawAcc c ctx w line pa a q n = some (.inl f)) :
    f.definite = false := by
  unfold rawAcc at h; split at h; · cases h
  split at h; · cases h
  cases h; rfl

theorem misFnd_definite {L : Layout} {ctx : ThreadCtx} {line : Nat} {pa : Path} {a : Sh}
    {ty : Ty} {id : Nat} {off : Int} {n abase al : Nat}
    (h : (misFnd L ctx line pa a ty id off n abase al).definite = true) :
    pa.high = false ∧ a.isExact = true ∧ a.bad = none ∧
      (misFnd L ctx line pa a ty id off n abase al).elemAligned = 0 := by
  unfold misFnd at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, by simp [h.2]⟩

theorem texFnd_oob_suspect {ann : Std.HashSet Nat} {ft : FT} {line : Nat} {w : Bool} {k : Nat}
    {coord : Array Nat} {lod sl : Nat} {f : Fnd}
    (h : texFnd ann ft line (.oob w k coord lod sl) = .ok f) : f.definite = false := by
  unfold texFnd at h; cases h; rfl

theorem texFnd_race_definite {ann : Std.HashSet Nat} {ft : FT} {line : Nat} {w ow : Bool} {k : Nat}
    {coord : Array Nat} {lod sl : Nat} {otg olid : Dim3} {oline : Nat} {exact : Bool} {f : Fnd}
    (h : texFnd ann ft line (.race w ow k coord lod sl otg olid oline exact) = .ok f)
    (hd : f.definite = true) :
    exact = true ∧ f.rule = "race-texture" ∧ f.kind = "race" := by
  unfold texFnd at h; cases h; exact ⟨hd, rfl, rfl⟩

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

def Stable (P : Fnd → Prop) : Prop := ∀ f c m, P f → P { f with count := c, mw := m }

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
      split at hk; · cases hk
      exact hr k g hk hd
    · exact hr k g hk hd
  · exact hr k g hk hd

theorem add1_defOK {P : Fnd → Prop} (hP : Stable P) {r : Run} (hr : DefOK P r) {f : Fnd}
    (hf : f.definite = true → P f) : DefOK P (r.add1 f) := by
  intro k g hk hd; unfold Run.add1 at hk; dsimp only at hk
  have hr1 : DefOK P (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) := by
    split; exact unbenign_defOK hr _; exact hr
  generalize (if f.kind == "race" && !(f.race.any (·.benign)) then r.unbenign f.line else r) = r1 at hk hr1
  split at hk; · exact hr1 k g hk hd
  have hfo : (if f.kind == "oob-write" then { r1 with oobw := true } else r1).found = r1.found := by split <;> rfl
  generalize (if f.kind == "oob-write" then { r1 with oobw := true } else r1) = r2 at hk hfo
  have hf2 : (if f.mw.isNone then { f with mw := some r2.mwLvl } else f).definite = true →
      P (if f.mw.isNone then { f with mw := some r2.mwLvl } else f) := by
    split; exact fun hd => hP.mw _ (hf hd); exact hf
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

private abbrev RunFullPres (r r' : Run) : Prop :=
  r'.found = r.found ∧ RunPres r r'

private abbrev HzEq (h1 h2 : Hz) : Prop :=
  h2.masks = h1.masks ∧ h2.track = h1.track ∧ h2.log = h1.log

private theorem HzEq.refl (h : Hz) : HzEq h h := ⟨rfl, rfl, rfl⟩
private theorem HzEq.trans {a b c : Hz} (h1 : HzEq a b) (h2 : HzEq b c) : HzEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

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
    rcases this _ _ h with h | h; · simp at h
    · simpa using h
  intro l; induction l with
  | nil => intro s h; exact .inl h
  | cons a l ih =>
    intro s h; rcases ih _ h with h | h
    · dsimp only at h; split at h; · exact .inl h
      rcases Array.mem_push.1 h with h | rfl; exact .inl h; exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem a h)

/-- Single unified invariant for `Run.addAll` carrying `DefOK`, pending `Q`, `HzEq`, `racy`, and `rd`. -/
private theorem addAll_all_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, AddOK P r.racy f ∧ Q r.racy f)
    (h : r.addAll fs defer drop = .ok r') :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ HzEq r.hz r'.hz ∧ r'.racy = r.racy ∧ r'.rd = r.rd := by
  let I : Run → Prop := fun x => DefOK P x ∧ (∀ f ∈ x.pending, Q x.racy f) ∧ HzEq r.hz x.hz ∧ x.racy = r.racy ∧ x.rd = r.rd
  unfold Run.addAll at h; simp only [Except.ok.injEq] at h; subst h
  have hsub : ∀ f ∈ (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)).2, f ∈ fs := by
    split; exact fun _ hf => hf; exact fun _ hf => mem_partition_snd hf
  generalize (if r.hz.seeded.isEmpty then ((#[] : Array Fnd), fs) else fs.partition fun f =>
      f.kind == "uninit-read" && f.origin.any (r.hz.seeded.contains ·.alloc)) = pr at hsub ⊢
  obtain ⟨uses, fs'⟩ := pr
  have hr1 : I (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) := by
    split <;> exact ⟨hr, hp, HzEq.refl r.hz, rfl, rfl⟩
  generalize (if uses.isEmpty then r else { r with hz := { r.hz with uses := r.hz.uses ++ uses } }) = r1 at hr1 ⊢
  suffices I (fs'.toList.foldl (fun r0 f =>
      if defer && r0.tgUninit f then { r0 with pending := r0.pending.push f } else (r0.add f).traced f drop) r1) by
    rw [← Array.foldl_toList]; exact this
  have hfold : ∀ (l : List Fnd) (acc : Run), I acc → (∀ f ∈ l, f ∈ fs) →
      I (l.foldl (fun r0 f => if defer && r0.tgUninit f then { r0 with pending := r0.pending.push f } else (r0.add f).traced f drop) acc) := by
    intro l; induction l with
    | nil => intro acc h0 _; exact h0
    | cons f rest ih =>
      intro acc ⟨hd0, hp0, hhz0, hr0, hrd0⟩ hmem
      have hfm : f ∈ fs := hmem f List.mem_cons_self
      refine ih _ ?_ (fun g hg => hmem g (List.mem_cons_of_mem f hg))
      cases hd : (defer && acc.tgUninit f) with
      | true =>
        simp only [hd, ↓reduceIte]
        exact ⟨hd0, fun g hg => (Array.mem_push.1 hg).elim (hp0 g) (fun e => by subst e; exact hr0 ▸ (hf g hfm).2), hhz0, hr0, hrd0⟩
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hadd := add_defOK hP hd0 (hr0 ▸ (hf f hfm).1)
        have hp' := (add_pres acc f).trans (traced_pres (acc.add f) f drop)
        refine ⟨fun k g hk hdef => ?_, fun g hg => hp'.1 ▸ hp0 g (hp'.2.2.1 ▸ hg),
          hp'.2.1 ▸ hhz0, hp'.1.trans hr0, hp'.2.2.2.trans hrd0⟩
        unfold Run.traced at hk; repeat' (first | exact hadd k g hk hdef | split at hk)
  exact hfold fs'.toList r1 hr1 (fun f hf => hsub f (Array.mem_toList_iff.1 hf))

private theorem addAll_hz_rd {r r' : Run} {fs : Array Fnd} {defer drop : Bool}
    (h : r.addAll fs defer drop = .ok r') : HzEq r.hz r'.hz ∧ r'.racy = r.racy ∧ r'.rd = r.rd :=
  (addAll_all_inv (P := fun _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => ⟨⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩, trivial⟩) h).2.2

theorem addAll_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run} (hr : DefOK P r)
    {fs : Array Fnd} {defer drop : Bool} (hf : ∀ f ∈ fs, AddOK P r.racy f)
    (h : r.addAll fs defer drop = .ok r') : DefOK P r' :=
  (addAll_all_inv (Q := fun _ _ => True) hP hr (fun _ _ => trivial) (fun f hm => ⟨hf f hm, trivial⟩) h).1

/-! ## Bounds of shared memory against the replay's memory -/

theorem sharedAcc_eq_some (c : Cfg) (q : Ptr) (n : Nat) (i : AInfo) :
    sharedAcc c q n = some i ↔
      c.shared.get? q.alloc = some i ∧ 0 ≤ q.off ∧ q.off + n ≤ i.size := by
  unfold sharedAcc; split
  · next j hj =>
    split
    · next hin => simp only [Option.some.injEq]; exact ⟨fun e => e ▸ ⟨hj, hin⟩, fun ⟨e, _⟩ => Option.some.inj (hj.symm.trans e)⟩
    · next hout => simp only [reduceCtorEq, false_iff, not_and]; intro e h1 h2; rw [hj] at e; cases e; exact hout ⟨h1, h2⟩
  · next hj => exact ⟨fun h => (by cases h), fun ⟨e, _⟩ => (by rw [hj] at e; cases e)⟩

def SizesAgree (c : Cfg) (m : Mem) : Prop :=
  ∀ id i, c.shared.get? id = some i → ∃ a, m.get? id = some a ∧ a.live = true ∧ a.size = i.size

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

def hzByte (hz : Hz) (k : Nat × Nat) (j : Nat) : UInt8 :=
  match hz.masks.get? k with | some m => byteAt m j | none => 0

def hzKind (write atomic : Bool) : Nat := if atomic then 2 else if write then 1 else 0

def hzBit (taint : Bool) : UInt8 := if taint then 2 else 1

def HzValid (hz : Hz) : Prop :=
  hz.log = none ∧
  (∀ id sz, hz.track.get? id = some sz → sz < USize.size) ∧
  (∀ k m, hz.masks.get? k = some m → m.size < USize.size) ∧
  (∀ id kind sz m, hz.track.get? id = some sz → hz.masks.get? (id, kind) = some m → m.size = sz)

def HzMono (h1 h2 : Hz) : Prop :=
  h1.log = none ∧ h2.log = none ∧ h2.track = h1.track ∧
  ∀ k j, (hzByte h1 k j &&& hzByte h2 k j) = hzByte h1 k j

private theorem u8_or_two_and_one (a : UInt8) : (a ||| 2) &&& 1 = a &&& 1 := by sem_u8_ext

theorem HzMono.refl {h : Hz} (hl : h.log = none) : HzMono h h := ⟨hl, hl, rfl, fun _ _ => u8_and_self _⟩

theorem HzMono.trans {h1 h2 h3 : Hz} (h12 : HzMono h1 h2) (h23 : HzMono h2 h3) : HzMono h1 h3 := by
  refine ⟨h12.1, h23.2.1, h23.2.2.1.trans h12.2.2.1, fun k j => ?_⟩
  rw [← h12.2.2.2 k j, u8_and_assoc, h23.2.2.2 k j]

private theorem HzEq.valid {h1 h2 : Hz} (hv : HzValid h1) (he : HzEq h1 h2) : HzValid h2 :=
  ⟨he.2.2.trans hv.1, he.2.1 ▸ hv.2.1, he.1 ▸ hv.2.2.1, he.2.1 ▸ he.1 ▸ hv.2.2.2⟩

private theorem HzEq.mono {h1 h2 : Hz} (hl1 : h1.log = none) (he : HzEq h1 h2) : HzMono h1 h2 :=
  ⟨hl1, he.2.2.trans hl1, he.2.1, fun k j => by simp only [hzByte, he.1, u8_and_self]⟩

private theorem HzEq.step {h0 h1 h2 : Hz} (h : HzValid h1 ∧ HzMono h0 h1) (he : HzEq h1 h2) :
    HzValid h2 ∧ HzMono h0 h2 := ⟨he.valid h.1, h.2.trans (he.mono h.1.1)⟩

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
    dsimp only; cases hcond : (n == 0 || (l.space == 2 && r.viewHolders.contains l.alloc)) with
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
    · dsimp only at hc; split at hc; rw [hc]; rw [hc.1]
  refine ⟨⟨hv.1, (hzRec_valid hv l n write atomic taint).1, htrk_eq, fun k j => ?_⟩, fun k j hk => ?_, fun j hout => ?_⟩
  · rw [hzRec_byte hv]; repeat' (first | exact u8_and_self _ | exact u8_and_or_self _ _ | dsimp only | split)
  · rw [hzRec_byte hv]; cases r.hz.track.get? l.alloc <;> try rfl
    dsimp only; split; · rfl
    · simp only [hk, false_and, ↓reduceIte]
  · rw [hzRec_byte hv]; cases r.hz.track.get? l.alloc <;> try rfl
    next size =>
      dsimp only; split; · rfl
      have hnot : ¬(l.off ≤ j ∧ j < min (l.off + n) size) := fun ⟨h1, h2⟩ => hout ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)⟩
      simp only [true_and, hnot, ↓reduceIte]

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

private theorem if_err_ok {α β : Type} {c : Bool} {e : α} {k : Except α β} {v : β}
    (h : (if c = true then Except.error e else k) = Except.ok v) : k = Except.ok v := by
  cases c <;> simp_all

private theorem pfRec_pres (r : Run) (s : FT) (l : Loc) (n : Nat) (write atomic trk : Bool) (line : Nat) :
    RunFullPres r (r.pfRec s l n write atomic trk line) := by
  unfold Run.pfRec; repeat' (first | exact ⟨rfl, RunPres.refl _⟩ | dsimp only | split)

private theorem hzRec_pres_def {r : Run} (l : Loc) (n : Nat) (write atomic taint : Bool) :
    (r.hzRec l n write atomic taint).found = r.found ∧
    (r.hzRec l n write atomic taint).pending = r.pending ∧
    (r.hzRec l n write atomic taint).racy = r.racy ∧
    (r.hzRec l n write atomic taint).rd = r.rd := by
  unfold Run.hzRec; repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | dsimp only | split)

private theorem recordDevRead_pres (r : Run) (m : Mem) (alloc lo hi : Nat) :
    RunFullPres r (r.recordDevRead m alloc lo hi) := by
  unfold Run.recordDevRead; repeat' (first | exact ⟨rfl, RunPres.refl _⟩ | dsimp only | split)

private theorem sparseAccess_pres {r r' : Run} {l : Loc} {n : Nat} {bs : Option ByteArray} {out : ByteArray}
    (h : r.sparseAccess l n bs = .ok (r', out)) : RunFullPres r r' := by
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
        cases bs <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact ⟨rfl, RunPres.refl _⟩)

private theorem memLoad_pres {r r' : Run} {m : Mem} {l : Loc} {n : Nat} {why : Fault → String} {bs : ByteArray}
    (h : r.memLoad m l n why = .ok (r', bs)) : RunFullPres r r' := by
  unfold Run.memLoad at h
  cases hsp : r.sparse.contains l.alloc with
  | true => simp only [hsp, ↓reduceIte] at h; exact sparseAccess_pres h
  | false =>
    simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
    cases hov : r.devOv with
    | none => simp only [hov] at h; cases hld : Concrete.bytes.load m l n with | error _ => rw [hld] at h; cases h | ok _ => rw [hld] at h; cases h; exact ⟨rfl, RunPres.refl _⟩
    | some ov =>
      simp only [hov] at h; cases htg : ov.tgIds.contains l.alloc with
      | true => simp only [htg, ↓reduceIte] at h; cases hld : Concrete.bytes.load m l n with | error _ => rw [hld] at h; cases h | ok _ => rw [hld] at h; cases h; exact ⟨rfl, RunPres.refl _⟩
      | false =>
        simp only [htg, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : m.access ⟨l.alloc, l.off⟩ n false with
        | error _ => rw [ha] at h; cases h
        | ok _ => rw [ha] at h; dsimp only at h; cases h0 : (n == 0 || ov.pages.isEmpty) <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;> (obtain ⟨rfl, _⟩ := h; exact ⟨rfl, RunPres.refl _⟩)

private theorem memStore_pres {r r' : Run} {m m' : Mem} {l : Loc} {bs : ByteArray} {why : Fault → String}
    (h : r.memStore m l bs why = .ok (r', m')) : RunFullPres r r' := by
  unfold Run.memStore at h
  cases hsp : r.sparse.contains l.alloc with
  | true =>
    simp only [hsp, ↓reduceIte, Functor.map, Except.map] at h
    cases hsa : r.sparseAccess l bs.size (some bs) with | error _ => rw [hsa] at h; cases h | ok _ => rw [hsa] at h; cases h; exact sparseAccess_pres hsa
  | false =>
    simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
    cases hov : r.devOv with
    | none => simp only [hov] at h; cases hst : Concrete.bytes.store m l bs with | error _ => rw [hst] at h; cases h | ok _ => rw [hst] at h; cases h; exact ⟨rfl, RunPres.refl _⟩
    | some ov =>
      simp only [hov] at h; cases htg : ov.tgIds.contains l.alloc with
      | true => simp only [htg, ↓reduceIte] at h; cases hst : Concrete.bytes.store m l bs with | error _ => rw [hst] at h; cases h | ok _ => rw [hst] at h; cases h; exact ⟨rfl, RunPres.refl _⟩
      | false =>
        simp only [htg, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : m.access ⟨l.alloc, l.off⟩ bs.size true with
        | error _ => rw [ha] at h; cases h
        | ok _ => rw [ha] at h; dsimp only at h; cases h0 : (bs.size == 0) <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;> (obtain ⟨rfl, _⟩ := h; exact ⟨rfl, RunPres.refl _⟩)

private theorem ite_prop {α : Type} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ht : P a) (hf : P b) : P (if c then a else b) := by split <;> assumption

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
  | true => simp only [hq, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hI1, rfl⟩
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
    | true => simp only [hskip, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hI2, rfl⟩
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      cases hacc : RaceDet.access r2.rc r2.rd _ l.space l.alloc l.off n _ with
      | error _ => rw [hacc] at h; cases h
      | ok res =>
        rw [hacc] at h; obtain ⟨rd, outs⟩ := res
        obtain ⟨hI_rd, houts_ok⟩ := hacc_rd r2 _ _ rd outs hacc hI2
        dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        replace h := if_err_ok (if_err_ok h); rw [← Array.forIn_toList] at h
        cases hfor : (forIn (m := Except String) outs.toList ({ r2 with rd }, (none : Option Nat)) _) with
        | error _ => rw [hfor] at h; cases h
        | ok pair =>
          rw [hfor] at h; obtain ⟨r3, rcy⟩ := pair
          have hI3 : I r3 :=
            forIn_except_list_pres (fun st : Run × Option Nat => I st.1) _ (fun o ho ⟨cur, rc⟩ hcur => by
              have ho_ok := houts_ok o (Array.mem_toList_iff.1 ho); dsimp only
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
                  exact ite_prop (ForInStepOK _) (hracy_push rnext o.info hrn) hrn
              · dsimp only [ForInStepOK]
                cases haa : cur.addAll #[raceFnd o.info o.definite] with
                | error _ => trivial
                | ok rnext => exact hadd_race cur rnext _ o hcur ho_ok (fun _ hd => by have hdef : o.definite = true := hd; rw [hdef]) haa) hI_rd hfor
          dsimp only at h; cases rcy with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact ⟨hI3, by unfold taintSuspect; split <;> rfl⟩
          | some _ =>
            dsimp only at h; simp only [pure, Except.pure] at h
            split at h; · cases h; exact ⟨hI3, rfl⟩
            · cases h
            · cases h; exact ⟨hI3, rfl⟩

theorem access_hzRec {r r' : Run} {j : Nat} {s s' : FT} {l : Loc} {n : Nat}
    {write atomic : Bool} {line : Nat} {m : Mem}
    (hv : HzValid r.hz) (h : r.access j s l n write atomic line m = .ok (r', s')) :
    r'.hz.masks = (r.hzRec l n write atomic s.rtaint).hz.masks ∧
    (r'.hz.track = r.hz.track ∧ r'.hz.log = r.hz.log) ∧
    HzValid r'.hz ∧ HzMono r.hz r'.hz := by
  have hv1 := hzRec_valid hv l n write atomic s.rtaint
  have hm1 := (hzRec_mono hv l n write atomic s.rtaint).1
  let r1 := r.hzRec l n write atomic s.rtaint
  have hfields := (access_run_pres (I := fun x => HzEq r1.hz x.hz) (O := fun _ => True) (HzEq.refl r1.hz)
    (fun r0 s1 trk h0 => (pfRec_pres r0 s1 l n write atomic trk line).2.2.1 ▸ h0)
    (fun _ _ _ _ _ _ h0 => ⟨h0, fun _ _ => trivial⟩)
    (fun _ _ _ _ h0 _ _ haa => h0.trans (addAll_hz_rd haa).1)
    (fun _ _ h0 => h0) h).1
  exact ⟨hfields.1, ⟨hfields.2.1.trans hm1.2.2.1, hfields.2.2.trans (hm1.2.1.trans hv.1.symm)⟩,
    hfields.valid hv1, hm1.trans (hfields.mono hv1.1)⟩

/-! ## Run loop invariants (`flush`, `finalize`, `barrierCheck`, `simdBarCheck`) -/

def ValidAdd (P : Fnd → Prop) (racy : Array RaceDet.Info) (f : Fnd) : Prop :=
  AddOK P racy f ∧ ∀ i what ul, f.raceUse = some (i, what, ul) → i < racy.size

def PendingOK (P : Fnd → Prop) (r : Run) : Prop :=
  ∀ f ∈ r.pending, ValidAdd P r.racy f

theorem ValidAdd.of_no_raceUse {P : Fnd → Prop} {racy : Array RaceDet.Info} {f : Fnd}
    (hru : f.raceUse = none) (hd : f.definite = true → P f) : ValidAdd P racy f :=
  ⟨⟨fun _ => hd, fun _ _ _ _ h => by rw [hru] at h; cases h⟩, fun _ _ _ h => by rw [hru] at h; cases h⟩

theorem ValidAdd.mw {P : Fnd → Prop} (hP : Stable P) {racy : Array RaceDet.Info} {f : Fnd}
    (hv : ValidAdd P racy f) (m : Option UInt8) : ValidAdd P racy { f with mw := m } :=
  ⟨⟨fun hru hd => hP.mw m (hv.1.1 hru hd), fun i what ul inf hru hget hd hn => hv.1.2 i what ul inf hru hget hd hn⟩, hv.2⟩

private theorem addAll_single_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f) {r r' : Run} {f : Fnd} {drop : Bool}
    (hr : DefOK P r) (hp : ∀ g ∈ r.pending, Q r.racy g) (hf : Q r.racy f)
    (h : r.addAll #[f] (drop := drop) = .ok r') :
    DefOK P r' ∧ (∀ g ∈ r'.pending, Q r'.racy g) ∧ HzEq r.hz r'.hz ∧ r'.rd = r.rd :=
  let hi := addAll_all_inv hP hr hp (fun g hg => by simp only [List.mem_toArray, List.mem_singleton] at hg; exact hg ▸ ⟨hQ r.racy f hf, hf⟩) h
  ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.2⟩

private theorem flush_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f) {r r' : Run}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f)
    (hrace : ∀ rd' outs, RaceDet.St.flushWW r.rc r.rd = .ok (rd', outs) →
      ∀ o ∈ outs, Q r.racy (raceFnd o.info o.definite))
    (h : r.flush = .ok r') :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ HzEq r.hz r'.hz ∧
    ∃ outs, RaceDet.St.flushWW r.rc r.rd = .ok (r'.rd, outs) := by
  unfold Run.flush at h; sem_bind_cases h with res hww
  have hi := addAll_all_inv hP (r := { r with rd := res.1 }) hr hp
    (fun f hf => let ⟨o, ho, he⟩ := Array.mem_map.1 hf; let hq := hrace res.1 res.2 hww o ho; he ▸ ⟨hQ r.racy _ hq, hq⟩) h
  exact ⟨hi.1, hi.2.1, hi.2.2.1, res.2, hi.2.2.2.2 ▸ hww⟩

private theorem finalize_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f)
    (hmw : ∀ racy f, Q racy f → Q racy { f with mw := none }) {r r' : Run}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f) (h : r.finalize = .ok r') :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ HzEq r.hz r'.hz ∧ r'.rd = r.rd := by
  unfold Run.finalize at h
  have hi := addAll_all_inv hP (r := { r with pending := #[] }) hr (fun _ hm => by simp at hm)
    (fun f hf => by
      obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.1 hf
      have hq := hmw r.racy f0 (hp f0 (Array.mem_filter.1 hf0).1)
      exact ⟨hQ r.racy _ hq, hq⟩) h
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.2⟩

private theorem barrierCheck_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f)
    (hbar : ∀ racy (f : Fnd), f.kind = "barrier-divergence" → f.rule = "barrier-divergence" → f.raceUse = none → Q racy f)
    (hsusp : ∀ racy (f : Fnd), f.definite = false → f.raceUse = none → Q racy f)
    (h : barrierCheck st r = .ok r') :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ HzEq r.hz r'.hz ∧ r'.rd = r.rd := by
  have hstep2 : ∀ (r1 : Run), DefOK P r1 ∧ (∀ f ∈ r1.pending, Q r1.racy f) ∧ HzEq r.hz r1.hz ∧ r1.rd = r.rd →
      (r' = r1 ∨ ∃ f : Fnd, f.definite = false ∧ f.raceUse = none ∧ r1.addAll #[f] (drop := false) = .ok r') →
      DefOK P r' ∧ (∀ g ∈ r'.pending, Q r'.racy g) ∧ HzEq r.hz r'.hz ∧ r'.rd = r.rd := fun r1 ⟨hd1, hp1, hhz1, hrd1⟩ h2 => by
    rcases h2 with rfl | ⟨f, hdef, hru, haa⟩
    · exact ⟨hd1, hp1, hhz1, hrd1⟩
    · have hi := addAll_single_inv hP hQ hd1 hp1 (hsusp r1.racy f hdef hru) haa
      exact ⟨hi.1, hi.2.1, hhz1.trans hi.2.2.1, hi.2.2.2.trans hrd1⟩
  unfold barrierCheck at h; dsimp only at h; simp only [pure, Except.pure] at h
  split at h
  · split at h
    · sem_bind_cases h with r1 h1
      have hr1 := addAll_single_inv hP hQ hr hp (hbar r.racy _ rfl rfl rfl) h1
      split at h; · exact hstep2 r1 hr1 (.inr ⟨_, rfl, rfl, h⟩)
      · cases h; exact hstep2 r' hr1 (.inl rfl)
    · split at h; · exact hstep2 r ⟨hr, hp, HzEq.refl r.hz, rfl⟩ (.inr ⟨_, rfl, rfl, h⟩)
      · cases h; exact hstep2 r ⟨hr, hp, HzEq.refl r.hz, rfl⟩ (.inl rfl)
  · split at h; · exact hstep2 r ⟨hr, hp, HzEq.refl r.hz, rfl⟩ (.inr ⟨_, rfl, rfl, h⟩)
    · cases h; exact hstep2 r ⟨hr, hp, HzEq.refl r.hz, rfl⟩ (.inl rfl)

private theorem simdBarCheck_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f)
    (hbar : ∀ racy (f : Fnd), f.kind = "barrier-divergence" → f.rule = "simdgroup-barrier-divergence" → f.raceUse = none → Q racy f)
    (h : simdBarCheck st r = .ok r') :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ HzEq r.hz r'.hz ∧ r'.rd = r.rd := by
  unfold simdBarCheck at h
  refine foldlM_except_pres (fun a => DefOK P a ∧ (∀ f ∈ a.pending, Q a.racy f) ∧ HzEq r.hz a.hz ∧ a.rd = r.rd)
    (simdBarCheckOne st.ths) _ r r' (fun _ _ acc acc' ⟨ha, hp', hhz, hrd⟩ h1 => by
      unfold simdBarCheckOne at h1; dsimp only at h1; simp only [pure, Except.pure] at h1
      split at h1; · cases h1; exact ⟨ha, hp', hhz, hrd⟩
      split at h1
      · have hi := addAll_single_inv hP hQ ha hp' (hbar acc.racy _ rfl rfl rfl) h1
        exact ⟨hi.1, hi.2.1, hhz.trans hi.2.2.1, hi.2.2.2.trans hrd⟩
      split at h1
      · have hi := addAll_single_inv hP hQ ha hp' (hbar acc.racy _ rfl rfl rfl) h1
        exact ⟨hi.1, hi.2.1, hhz.trans hi.2.2.1, hi.2.2.2.trans hrd⟩
      · cases h1; exact ⟨ha, hp', hhz, hrd⟩) ⟨hr, hp, HzEq.refl r.hz, rfl⟩ h

private theorem tensorUniform_inv {P : Fnd → Prop} {Q : Array RaceDet.Info → Fnd → Prop}
    (hP : Stable P) (hQ : ∀ racy f, Q racy f → AddOK P racy f) {st : GSt} {r r' : Run}
    {js scope : List Nat} {site : Nat}
    (hr : DefOK P r) (hp : ∀ f ∈ r.pending, Q r.racy f)
    (hbar : ∀ racy (f : Fnd), f.kind = "barrier-divergence" → f.rule = "tensor-op-uniform" → f.raceUse = none → Q racy f)
    (h : tensorUniform st r js scope site = .ok (some r')) :
    DefOK P r' ∧ (∀ f ∈ r'.pending, Q r'.racy f) ∧ HzEq r.hz r'.hz ∧ r'.rd = r.rd := by
  unfold tensorUniform at h; dsimp only at h; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  split at h; · cases h; exact ⟨hr, hp, HzEq.refl r.hz, rfl⟩
  split at h; · cases h
  sem_bind_cases h with r1 haa; cases h
  have hi := addAll_single_inv hP hQ hr hp (hbar r.racy _ rfl rfl rfl) haa
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩

theorem flush_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hrace : ∀ rd' outs, RaceDet.St.flushWW r.rc r.rd = .ok (rd', outs) →
      ∀ o ∈ outs, o.definite = true → P (raceFnd o.info true))
    (h : r.flush = .ok r') : DefOK P r' ∧ PendingOK P r' :=
  let hi := flush_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) hr hp
    (fun rd' outs hww o ho => ValidAdd.of_no_raceUse rfl fun hd => by have hdef : o.definite = true := hd; rw [hdef]; exact hrace rd' outs hww o ho hdef) h
  ⟨hi.1, hi.2.1⟩

theorem finalize_defOK {P : Fnd → Prop} (hP : Stable P) {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r) (h : r.finalize = .ok r') : DefOK P r' ∧ PendingOK P r' :=
  let hi := finalize_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) (fun _ _ hv => hv.mw hP none) hr hp h
  ⟨hi.1, hi.2.1⟩

theorem barrierCheck_defOK {P : Fnd → Prop} (hP : Stable P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : barrierCheck st r = .ok r') : DefOK P r' ∧ PendingOK P r' :=
  let hi := barrierCheck_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) hr hp
    (fun _ f hk hrl hru => ValidAdd.of_no_raceUse hru (hbar f hk hrl hru))
    (fun _ _ hdef hru => ValidAdd.of_no_raceUse hru (fun hd => by rw [hdef] at hd; cases hd)) h
  ⟨hi.1, hi.2.1⟩

theorem simdBarCheck_defOK {P : Fnd → Prop} (hP : Stable P) {st : GSt} {r r' : Run}
    (hr : DefOK P r) (hp : PendingOK P r)
    (hbar : ∀ f : Fnd, f.kind = "barrier-divergence" → f.rule = "simdgroup-barrier-divergence" →
      f.raceUse = none → f.definite = true → P f)
    (h : simdBarCheck st r = .ok r') : DefOK P r' ∧ PendingOK P r' :=
  let hi := simdBarCheck_inv (Q := ValidAdd P) hP (fun _ _ hv => hv.1) hr hp
    (fun _ f hk hrl hru => ValidAdd.of_no_raceUse hru (hbar f hk hrl hru)) h
  ⟨hi.1, hi.2.1⟩

private theorem triv_addOK : ∀ (racy : Array RaceDet.Info) (f : Fnd), True → AddOK (fun _ => True) racy f :=
  fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩

private theorem tensorUniform_hz {st : GSt} {r r' : Run} {js scope : List Nat} {site : Nat}
    (h : tensorUniform st r js scope site = .ok (some r')) : HzEq r.hz r'.hz :=
  (tensorUniform_inv (P := fun _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial) triv_addOK
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) h).2.2.1

private theorem flush_hz {r r' : Run} (h : r.flush = .ok r') : HzEq r.hz r'.hz :=
  (flush_inv (P := fun _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial) triv_addOK
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) h).2.2.1

private theorem finalize_hz {r r' : Run} (h : r.finalize = .ok r') : HzEq r.hz r'.hz :=
  (finalize_inv (P := fun _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial) triv_addOK
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) h).2.2.1

private theorem simdBarCheck_hz {st : GSt} {r r' : Run} (h : simdBarCheck st r = .ok r') : HzEq r.hz r'.hz :=
  (simdBarCheck_inv (P := fun _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial) triv_addOK
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) h).2.2.1

private theorem barrierCheck_hz {st : GSt} {r r' : Run} (h : barrierCheck st r = .ok r') : HzEq r.hz r'.hz :=
  (barrierCheck_inv (P := fun _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial) triv_addOK
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) h).2.2.1

private theorem tdone_hz {ts : TS} {stop : Option String} {r' : Run} (h : tdone ts stop = .ok r') :
    HzEq ts.r.hz r'.hz := by
  unfold tdone at h; dsimp only at h; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  sem_bind_cases h with r1 haa; cases stop <;> (cases h; exact (addAll_hz_rd haa).1)

def stepRun : TgStep → Run | .cont _ r => r | .stop _ r _ => r
def stepSt : TgStep → GSt | .cont st _ => st | .stop st _ _ => st

/-! ## Discharged `DefOK` / `PendingFndOK` / `ThsOK` / `WwOK` closure -/

def PendingFndOK (P : Fnd → Prop) (r : Run) : Prop := ∀ f ∈ r.pending, FndOK P f
def StWwOK (S : RaceDet.St) : Prop := ∀ p ∈ S.ww, ∀ e ∈ p.lines, (!(e.1.suffix matches .wwBenign)) = true
def WwOK (r : Run) : Prop := StWwOK r.rd

private abbrev RunInv (P : Fnd → Prop) (r : Run) : Prop := DefOK P r ∧ PendingFndOK P r ∧ WwOK r
private abbrev StInv (P : Fnd → Prop) (st : GSt) (r : Run) : Prop := DefOK P r ∧ PendingFndOK P r ∧ ThsOK P st ∧ WwOK r

private theorem RunInv.of_pres {P : Fnd → Prop} {r r' : Run} (h : RunInv P r) (hp : RunFullPres r r') : RunInv P r' :=
  ⟨fun k g hk hd => h.1 k g (hp.1 ▸ hk) hd, fun f hf => h.2.1 f (hp.2.2.2.1 ▸ hf), by unfold WwOK; rw [hp.2.2.2.2]; exact h.2.2⟩

theorem FndOK.toAddOK {P : Fnd → Prop} (hR : RuleOK P) {racy : Array RaceDet.Info} {f : Fnd}
    (hf : FndOK P f) : AddOK P racy f := ⟨hf, fun _ _ _ _ _ _ _ _ => hR.race _ rfl⟩

theorem FndOK.mw {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd} (m : Option UInt8) (hf : FndOK P f) :
    FndOK P { f with mw := m } := fun hru hd => (Stable.mw hR.stable m) (hf hru hd)

private theorem array_setBang_mem {α : Type} {a : Array α} {i : Nat} {v x : α}
    (hx : x ∈ a.set! i v) : x ∈ a ∨ x = v := by
  change x ∈ a.setIfInBounds i v at hx; obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
  have hk0 : k < a.size := by simpa [Array.size_setIfInBounds] using hk
  rw [Array.getElem_setIfInBounds]; · split; exact .inr rfl; exact .inl (Array.getElem_mem hk0)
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
    have hupd : ∀ ls : Array (RaceDet.Info × Bool), (∀ e ∈ ls, (!(e.1.suffix matches .wwBenign)) = true) →
        StWwOK { S1 with ww := S1.ww.set! i { S1.ww[i]! with lines := ls } } := fun ls hls q hq e he =>
      (array_setBang_mem hq).elim (fun hq => hS1 q hq e he) (fun hq => by subst hq; exact hls e he)
    split
    · split; · exact hS1
      · exact hupd _ fun e he => (array_setBang_mem he).elim (hp1 e) (fun h => by subst h; exact hinfo)
    · exact hupd _ fun e he => (Array.mem_push.1 he).elim (hp1 e) (fun h => by subst h; exact hinfo)
  cases S.wwAt.get? k with
  | some i => exact hstep S i hS
  | none =>
    refine hstep _ S.ww.size fun p hp e he =>
      (Array.mem_push.1 hp).elim (fun hp => hS p hp e he) (fun hp => by subst hp; simp at he)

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
    have hS1 : StWwOK (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (RaceDet.key alloc w) } else S) := by split <;> exact hS
    generalize (if space == 3 && r.epoch == S.epoch then { S with raced := S.raced.insert (RaceDet.key alloc w) } else S) = S1 at hS1 h
    cases hep : (r.epoch != S1.epoch) with
    | true =>
      simp only [hep, ↓reduceIte] at h
      cases hstr : (C.strict && r.mep == (if space == 3 then S1.mep3 else if space == 1 then S1.mep1 else 0) && hb != some 0) <;>
        (simp only [hstr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS1, fun _ hx => by cases hx; try rfl⟩)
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
    | some n => cases n <;> (cases h; exact ⟨hS, fun _ hx => by cases hx; try rfl⟩)
    | none =>
      cases hsv : RaceDet.sameValue r mask a snap with
      | true => simp only [hsv, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩
      | false =>
        simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h
        cases hfl : RaceDet.flagSet C r a with
        | none => rw [hfl] at h; cases h
        | some b => rw [hfl] at h; cases b <;> (cases h; exact ⟨hS, fun _ hx => by cases hx; rfl⟩)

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
  · exact (Array.mem_push.1 ho).elim (houts o) (fun he => he ▸ ho1 _ hres)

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
    sem_bind_cases h with res1 hs1; obtain ⟨res2, hs2, h⟩ := h; cases h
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
    unfold RaceDet.accessLoop at h; split at h; · omega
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
  split at h; · cases h; exact ⟨hS, fun _ ho => by simp at ho⟩
  have hS0 : StWwOK (if space == 3 then { S with tgm := {} } else { S with dev := {} }) := by split <;> exact hS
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
    let Q : Array RaceDet.Out → Prop := fun os => ∀ o ∈ os, o.definite = true → (!(o.info.suffix matches .wwBenign)) = true
    refine forIn_except_list_pres Q _ (fun p hp os hos => ?_) (fun _ ho => by simp at ho) hfor
    have hp' : p ∈ S.ww := Array.mem_toList_iff.1 hp
    rw [← Array.forIn_toList]
    cases hin : (forIn (m := Except String) p.lines.toList os _) with
    | error _ => trivial
    | ok os' =>
      dsimp only
      refine forIn_except_list_pres Q _ (fun e he os1 hos1 => ?_) hos hin
      have he' : e ∈ p.lines := Array.mem_toList_iff.1 he
      rcases e with ⟨info, definite⟩; dsimp only
      have hpush_f : ∀ inf, Q (os1.push { info := inf, definite := false }) := fun inf o ho hd =>
        (Array.mem_push.1 ho).elim (fun h => hos1 o h hd) (fun h => by subst h; cases hd)
      exact ite_prop (ForInStepOK _) (hpush_f _) (ite_prop (ForInStepOK _) (hpush_f _) (ite_prop (ForInStepOK _) (hpush_f _)
        fun o ho hd => (Array.mem_push.1 ho).elim (fun h => hos1 o h hd) (fun h => by subst h; exact hS p hp' (info, definite) he')))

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
        ∀ (l : List Nat) (S0 : RaceDet.St), (l.foldl f S0).ww = S0.ww := fun f hf l => by
      induction l with | nil => intro _; rfl | cons _ _ ih => intro S0; rw [List.foldl_cons, ih, hf]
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
    (hr : RunInv P r) {fs : Array Fnd} {defer drop : Bool}
    (hf : ∀ f ∈ fs, FndOK P f) (h : r.addAll fs defer drop = .ok r') : RunInv P r' :=
  let hi := addAll_all_inv (Q := fun _ => FndOK P) hR.stable hr.1 hr.2.1 (fun f hm => ⟨FndOK.toAddOK hR (hf f hm), hf f hm⟩) h
  ⟨hi.1, hi.2.1, by unfold WwOK; rw [hi.2.2.2.2]; exact hr.2.2⟩

private theorem flush_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : RunInv P r) (h : r.flush = .ok r') : RunInv P r' := by
  have hi := flush_inv (Q := fun _ => FndOK P) hR.stable (fun _ _ => FndOK.toAddOK hR) hr.1 hr.2.1
    (fun rd' outs hww o ho _ hd => by
      have hdef : o.definite = true := hd; rw [hdef]; exact hR.race o.info ((flushWW_wwOK hr.2.2 hww).2 o ho hdef)) h
  obtain ⟨hd', hp', _, outs, hww⟩ := hi
  exact ⟨hd', hp', (flushWW_wwOK hr.2.2 hww).1⟩

private theorem finalize_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run}
    (hr : RunInv P r) (h : r.finalize = .ok r') : RunInv P r' :=
  let hi := finalize_inv (Q := fun _ => FndOK P) hR.stable (fun _ _ => FndOK.toAddOK hR)
    (fun _ _ hf => hf.mw hR none) hr.1 hr.2.1 h
  ⟨hi.1, hi.2.1, by unfold WwOK; rw [hi.2.2.2]; exact hr.2.2⟩

private theorem barrierCheck_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    (hr : RunInv P r) (h : barrierCheck st r = .ok r') : RunInv P r' :=
  let hi := barrierCheck_inv (Q := fun _ => FndOK P) hR.stable (fun _ _ => FndOK.toAddOK hR) hr.1 hr.2.1
    (fun _ f hk hrl hru _ hd => hR.barrier f hk (.inl hrl) hru hd) (fun _ _ hdef _ => FndOK.of_suspect hdef) h
  ⟨hi.1, hi.2.1, by unfold WwOK; rw [hi.2.2.2]; exact hr.2.2⟩

private theorem simdBarCheck_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    (hr : RunInv P r) (h : simdBarCheck st r = .ok r') : RunInv P r' :=
  let hi := simdBarCheck_inv (Q := fun _ => FndOK P) hR.stable (fun _ _ => FndOK.toAddOK hR) hr.1 hr.2.1
    (fun _ f hk hrl hru _ hd => hR.barrier f hk (.inr (.inl hrl)) hru hd) h
  ⟨hi.1, hi.2.1, by unfold WwOK; rw [hi.2.2.2]; exact hr.2.2⟩

private theorem tensorUniform_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {st : GSt} {r r' : Run}
    {js scope : List Nat} {site : Nat} (hr : RunInv P r) (h : tensorUniform st r js scope site = .ok (some r')) :
    RunInv P r' :=
  let hi := tensorUniform_inv (Q := fun _ => FndOK P) hR.stable (fun _ _ => FndOK.toAddOK hR) hr.1 hr.2.1
    (fun _ f hk hrl hru _ hd => hR.barrier f hk (.inr (.inr hrl)) hru hd) h
  ⟨hi.1, hi.2.1, by unfold WwOK; rw [hi.2.2.2]; exact hr.2.2⟩

private theorem access_fnd_defOK {P : Fnd → Prop} (hR : RuleOK P) {r r' : Run} {j : Nat} {s s' : FT}
    {l : Loc} {n : Nat} {write atomic : Bool} {line : Nat} {m : Mem}
    (hr : RunInv P r) (h : r.access j s l n write atomic line m = .ok (r', s')) :
    RunInv P r' ∧ s'.pendAt = s.pendAt := by
  have hr1 := hzRec_pres_def (r := r) l n write atomic s.rtaint
  exact access_run_pres (I := RunInv P) (O := fun o => (!(o.info.suffix matches .wwBenign)) = true)
    ⟨fun k g hk hd => hr.1 k g (hr1.1 ▸ hk) hd, fun f hf => hr.2.1 f (hr1.2.1 ▸ hf), by unfold WwOK; rw [hr1.2.2.2]; exact hr.2.2⟩
    (fun r0 s1 trk h0 => h0.of_pres (pfRec_pres r0 s1 l n write atomic trk line))
    (fun _ _ _ _ _ hacc h0 => let ⟨hww', houts⟩ := access_wwOK h0.2.2 hacc; ⟨⟨h0.1, h0.2.1, hww'⟩, houts⟩)
    (fun cur rnext f o h0 ho_ok hf haa => addAll_fnd_inv hR h0 (fun g hg => by
      simp only [List.mem_toArray, List.mem_singleton] at hg; subst hg
      exact fun hru hd => by rw [hf hru hd]; exact hR.race o.info ho_ok) haa)
    (fun _ _ h0 => h0) h

/-! ## Thread-array `ThsOK` and unified `tport` / `tensor` combinators -/

private theorem ths_getBang_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) : YieldOK P ths[j]! := by
  by_cases hj : j < ths.size
  · simp only [hj, getElem!_pos]; exact hth ths[j] (Array.getElem_mem hj)
  · simp only [hj, not_false_eq_true, getElem!_neg]; exact YieldOK.default_ok

private theorem ths_setBang_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) {y : Group.Yield FT Mem} (hy : YieldOK P y) :
    ∀ z ∈ ths.set! j y, YieldOK P z := fun z hz => (array_setBang_mem hz).elim (hth z) (fun h => h ▸ hy)

private theorem ths_modify_ok {P : Fnd → Prop} {ths : Array (Group.Yield FT Mem)}
    (hth : ∀ y ∈ ths, YieldOK P y) (j : Nat) {fn : Group.Yield FT Mem → Group.Yield FT Mem}
    (hfn : ∀ y, YieldOK P y → YieldOK P (fn y)) : ∀ z ∈ ths.modify j fn, YieldOK P z := fun z hz => by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hz
  have hi0 : i < ths.size := by simpa [Array.size_modify] using hi
  rw [Array.getElem_modify]; split; exact hfn _ (hth _ (Array.getElem_mem hi0)); exact hth _ (Array.getElem_mem hi0)

private theorem tpast_pendAt (c : Cfg) (ft : FT) (v : Option (Val × Sh)) (step : Bool := true) :
    (tpast c ft v step).pendAt = ft.pendAt :=
  skip_pendAt ft (insAt c ft.g.t) (v.map (·.1)) (.one ((v.map (·.2)).getD {}))

private theorem wake_thsOK {P : Fnd → Prop} {st st' : GSt} (hth : ThsOK P st)
    (h : Group.wake lazyNext Concrete.bytes st = some st') : ThsOK P st' := by
  unfold Group.wake at h; dsimp only at h; split at h; · cases h
  cases h
  exact foldl_modify_pres (fun ths => ∀ y ∈ ths, YieldOK P y) id (fun _ => Group.spinSlot lazyNext)
    (fun ths j h0 => ths_modify_ok h0 j fun y hy => by cases y with | spin _ _ _ _ => exact YieldOK.lazyNext_ok hy | _ => exact hy) _ st.ths hth

private theorem fireBarrier_thsOK {P : Fnd → Prop} {st st' : GSt} (hth : ThsOK P st)
    (h : Group.fireBarrier lazyNext st = .ok st') : ThsOK P st' := by
  unfold Group.fireBarrier at h; dsimp only at h; split at h; · cases h
  cases h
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
          | coll _ _ _ _ s _ => unfold Group.fireSlot; dsimp only; split; exact YieldOK.lazyNext_ok (hy.2 s _ hy.1); exact hy
          | _ => exact hy) _ st.ths hth

private theorem fireColl_thsOK {P : Fnd → Prop} {c : Cfg} {st st' : GSt} (hth : ThsOK P st)
    (h : fireColl c st = .ok st') : ThsOK P st' := by
  unfold fireColl at h; dsimp only at h; simp only [pure, Except.pure] at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h; sem_bind_cases h with stMid hfor; cases h
  refine forIn_except_list_pres (ThsOK P) _ (fun g _ st1 hst1 => ?_) hth hfor
  cases bestSite st1.ths (sgLanes st1.ths.size g) with
  | none => exact hst1
  | some site =>
    dsimp only; cases hfg : Group.fireSg lazyNext st1 g with
    | error _ => trivial
    | ok st2 =>
      dsimp only [bind, Except.bind]; rw [← Array.forIn_toList]; generalize (Array.toList _) = dstsL
      cases hinner : (forIn (m := Except (Group.Stopped FT Mem)) dstsL st2.ths _) with
      | error _ => trivial
      | ok ths' =>
        dsimp only
        exact forIn_except_list_pres (fun ths : Array (Group.Yield FT Mem) => ∀ y ∈ ths, YieldOK P y) _
          (fun ⟨j, d, x⟩ _ ths h0 => by
            dsimp only; refine ite_prop (ForInStepOK _) h0 ?_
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
      let s' : TS := { s with acc := { s.acc with rt := rt' } }; I s' ∧ R s s')
    (hpriv_st : ∀ (s : TS) j ft pm v p ms', I s → s.fts.get? j = some ft →
      let s' : TS := { s with r := { s.r with ms := ms' }, acc := nanStore s.acc v p,
                              fts := s.fts.insert j { ft with g := { ft.g with pm } } }; I s' ∧ R s s')
    (held_none : ∀ (s : TS) j ft sp ty q line res, I s → s.fts.get? j = some ft →
      elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc = .ok res →
      let s' : TS := { s with acc := res.2.1, fts := s.fts.insert j res.1 }; I s' ∧ R s s')
    (held_some : ∀ (s : TS) j ft sp ty q line res loc ml accRes, I s → s.fts.get? j = some ft →
      elemLoad c ft sp ty (sharedAt c q) line s.r.ms s.acc = .ok res →
      s.r.memLoad s.mem loc (c.cd.size ty) faultText = .ok ml →
      ml.1.access j res.1 loc (c.cd.size ty) false false line s.mem = .ok accRes →
      let s' : TS := { s with r := accRes.1, acc := res.2.1, fts := s.fts.insert j accRes.2 }; I s' ∧ R s s')
    (hest_init : ∀ (s : TS) j ft sp ty v sv q line res, I s → s.fts.get? j = some ft →
      elemStore c ft sp (.const Eval.unset) ty v (.one sv) (sharedAt c q) line s.r.ms s.acc = .ok res →
      let s' : TS := { s with r := { s.r with ms := res.1 }, acc := res.2.1 }; I s' ∧ R s s')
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
      let s' : TS := { s with acc := { s.acc with fs := s.acc.fs.push f } }; I s' ∧ R s s') :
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
            | none => dsimp only; cases (c.zero ty).mapError faultText <;> exact held_none s j ft sp ty q line res hs hget hel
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
                | .ok a _ => I a ∧ R s a | .error _ s' => I s' ∧ R s s' by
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
                  · cases hg; rw [hpa', Std.HashMap.getD_eq_getD_getElem?]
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
    (fun _ _ _ _ hv _ => ⟨hv, HzMono.refl hv.1⟩) (fun _ _ _ _ _ _ _ hv _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ _ hv _ _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ hv _ _ hml hacc => by
      have hm := (memLoad_pres hml).2.2.1; have ha := access_hzRec (hm ▸ hv) hacc; rw [hm] at ha; exact ⟨ha.2.2.1, ha.2.2.2⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hv _ _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ _ _ _ _ _ _ _ hv _ _ hms hacc => by
      have hm := (memStore_pres hms).2.2.1; have ha := access_hzRec (hm ▸ hv) hacc; rw [hm] at ha
      have hpa := (access_run_pres (I := fun _ => True) (O := fun _ => True) trivial (fun _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hacc).2
      exact ⟨ha.2.2.1, ha.2.2.2, hpa⟩)
    (fun _ _ _ _ hv => ⟨hv, HzMono.refl hv.1⟩)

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

def TSOK (P : Fnd → Prop) (ts : TS) : Prop :=
  DefOK P ts.r ∧ PendingFndOK P ts.r ∧ (∀ f ∈ ts.acc.fs, FndOK P f) ∧
  (∀ j ft, ts.fts.get? j = some ft → PendAtOK P ft) ∧ WwOK ts.r

private theorem fts_insert_ok {P : Fnd → Prop} {fts : Std.HashMap Nat FT} {j : Nat} {ft : FT}
    (hfts : ∀ j' ft', fts.get? j' = some ft' → PendAtOK P ft') (hft : PendAtOK P ft) :
    ∀ j' ft', (fts.insert j ft).get? j' = some ft' → PendAtOK P ft' := fun j' ft' hg => by
  rw [Std.HashMap.get?_insert] at hg; split at hg; · cases hg; exact hft
  · exact hfts j' ft' hg

theorem tport_defOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) :
    (∀ j line p sp ty (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).ld j line p sp ty).run s)) ∧
    (∀ j line p sp ty v sv (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).st j line p sp ty v sv).run s)) ∧
    (∀ j line what (s : TS), TSOK P s →
      Tensor.ResPres (TSOK P) (fun _ _ => True) s (((tport c).edge j line what).run s)) :=
  tport_pres c (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ hts _ => ⟨hts, trivial⟩)
    (fun s j ft _ _ _ _ hts hget =>
      ⟨⟨hts.1, hts.2.1, by rw [nanStore_fs]; exact hts.2.2.1, fts_insert_ok hts.2.2.2.1 (hts.2.2.2.1 j ft hget), hts.2.2.2.2⟩, trivial⟩)
    (fun s j ft _ _ _ _ _ hts hget hel =>
      let ⟨hacc', hpa⟩ := elemLoad_fndOK hR hts.2.2.1 hel
      ⟨⟨hts.1, hts.2.1, hacc', fts_insert_ok hts.2.2.2.1 (PendAtOK.of_eq hpa (hts.2.2.2.1 j ft hget)), hts.2.2.2.2⟩, trivial⟩)
    (fun s j ft _ _ _ _ _ _ _ _ hts hget hel hml hacc => by
      obtain ⟨hacc', hpa⟩ := elemLoad_fndOK hR hts.2.2.1 hel
      obtain ⟨⟨hd2, hp2, hww2⟩, hpa2⟩ := access_fnd_defOK hR (RunInv.of_pres ⟨hts.1, hts.2.1, hts.2.2.2.2⟩ (memLoad_pres hml)) hacc
      exact ⟨⟨hd2, hp2, hacc', fts_insert_ok hts.2.2.2.1 (PendAtOK.of_eq (hpa2.trans hpa) (hts.2.2.2.1 j ft hget)), hww2⟩, trivial⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hts _ hes => ⟨⟨hts.1, hts.2.1, elemStore_fndOK hR hts.2.2.1 hes, hts.2.2.2⟩, trivial⟩)
    (fun cur j ft _ _ _ _ _ hcur _ ⟨s0, hget0, hs0⟩ hms hacc => by
      obtain ⟨⟨hd2, hp2, hww2⟩, hpa2⟩ := access_fnd_defOK hR (RunInv.of_pres ⟨hcur.1, hcur.2.1, hcur.2.2.2.2⟩ (memStore_pres hms)) hacc
      have hft_cur : PendAtOK P (cur.fts.getD j ft) := by
        rw [Std.HashMap.getD_eq_getD_getElem?]
        cases hg : cur.fts[j]? with | none => exact hs0.2.2.2.1 j ft hget0 | some ft0 => exact hcur.2.2.2.1 j ft0 hg
      exact ⟨⟨hd2, hp2, hcur.2.2.1, fts_insert_ok hcur.2.2.2.1 (PendAtOK.of_eq hpa2 hft_cur), hww2⟩, trivial, hpa2⟩)
    (fun _ _ _ _ hts => ⟨⟨hts.1, hts.2.1, FndOK.of_array_push hts.2.2.1 (FndOK.of_suspect rfl), hts.2.2.2⟩, trivial⟩)

private theorem tdone_defOK {P : Fnd → Prop} (hR : RuleOK P) {ts : TS} {stop : Option String} {r' : Run}
    (hts : TSOK P ts) (h : tdone ts stop = .ok r') : RunInv P r' := by
  unfold tdone at h; dsimp only at h; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  sem_bind_cases h with r1 haa
  have hinv := addAll_fnd_inv hR (r := { ts.r with
      nan := (ts.acc.stamp 0).nan, rt := ts.r.rt || (ts.acc.stamp 0).rt,
      mwLvl := (ts.acc.stamp 0).lvl, awr := (ts.acc.stamp 0).awr, ovf := (ts.acc.stamp 0).ovf,
      frees := (ts.acc.stamp 0).frees, emu64 := (ts.acc.stamp 0).emu64,
      oobw := (ts.acc.stamp 0).oobw, tex := (ts.acc.stamp 0).tex }) ⟨hts.1, hts.2.1, hts.2.2.2.2⟩ (stamp_fndOK (l := 0) hR hts.2.2.1) haa
  cases stop <;> (cases h; exact hinv)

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
  | ok v ts => rw [hc] at h hcall; simp only [pure, Except.pure] at h; sem_bind_cases h with r1 htd; cases h; exact hdone_ok ts r' v hcall.1 hcall.2 htd
  | error e ts =>
    rw [hc] at h hcall; cases e with
    | fallback _ => simp [throw, throwThe, MonadExceptOf.throw] at h
    | stop w => simp only [pure, Except.pure] at h; sem_bind_cases h with r1 htd; cases h; exact hdone_stop ts r' w hcall.1 hcall.2 htd

theorem tensorStep_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {j : Nat} {s s' : FT}
    (hv : HzValid r0.hz) (h : tensorStep c st0 r0 j s = .ok (s', st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz :=
  let hp := tport_hz_resPres c
  tensorStep_pres (I := fun ts : TS => HzValid ts.r.hz) (R := fun a b : TS => HzMono a.r.hz b.r.hz)
    (Q := fun _ _ r' => HzValid r'.hz ∧ HzMono r0.hz r'.hz)
    (fun _ hv => HzMono.refl hv.1) (fun _ _ _ h1 h2 => h1.trans h2) hp.1 hp.2.1 hp.2.2 hv
    (fun _ _ _ hv1 hm1 htd => (tdone_hz htd).step ⟨hv1, hm1⟩)
    (fun _ _ _ hv1 hm1 htd => (tdone_hz htd).step ⟨hv1, hm1⟩) h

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
    (fun ts _ _ hts _ htd => let ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hts htd; ⟨hd1, hp1, PendAtOK.of_eq (tpast_pendAt c ..) (hft_get ts hts), rfl, hww1⟩)
    (fun ts _ _ hts _ htd => let ⟨hd1, hp1, hww1⟩ := tdone_defOK hR hts htd; ⟨hd1, hp1, hft_get ts hts, rfl, hww1⟩) h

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
        sem_bind_cases hp with r1 htd; cases hp; exact hstop ts r' w hres.1 hres.2 htd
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
  unfold tensorRun at h; dsimp only at h; split at h
  · exact hpost _ (Tensor.runConv_preserves I R hrefl htrans (tport c) hld hst hedge _ _ _ _ site _ _ hinit) h
  · exact hpost _ (Tensor.runMatmul_preserves I R hrefl htrans (tport c) hld hst hedge _ _ _ site _ _ hinit) h
  · cases h

theorem tensorRun_hz_mono {c : Cfg} {st0 st' : GSt} {r0 r' : Run} {js : List Nat} {site : Nat}
    (hv : HzValid r0.hz) (h : tensorRun c st0 r0 js site = .ok (st', r')) :
    HzValid r'.hz ∧ HzMono r0.hz r'.hz :=
  let hp := tport_hz_resPres c
  tensorRun_pres (I := fun ts : TS => HzValid ts.r.hz) (R := fun a b : TS => HzMono a.r.hz b.r.hz)
    (Q := fun _ r' => HzValid r'.hz ∧ HzMono r0.hz r'.hz)
    (fun _ hv => HzMono.refl hv.1) (fun _ _ _ h1 h2 => h1.trans h2) hp.1 hp.2.1 hp.2.2 hv
    (fun _ _ _ hv1 hm1 htd => (tdone_hz htd).step ⟨hv1, hm1⟩)
    (fun _ _ _ _ hv1 hm1 htd _ hr2 => hr2.1 ▸ (tdone_hz htd).step ⟨hv1, hm1⟩) h

theorem tensorRun_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st0 st' : GSt} {r0 r' : Run}
    {js : List Nat} {site : Nat}
    (hd : DefOK P r0) (hp : PendingFndOK P r0) (hth : ThsOK P st0) (hww : WwOK r0)
    (h : tensorRun c st0 r0 js site = .ok (st', r')) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' := by
  have htp := tport_defOK hR c
  have hfts0 : ∀ j ft, (js.foldl (fun m j => m.insert j st0.ths[j]!.state) ({} : Std.HashMap Nat FT)).get? j = some ft → PendAtOK P ft := by
    have hfold : ∀ (l : List Nat) (m : Std.HashMap Nat FT),
        (∀ j ft, m.get? j = some ft → PendAtOK P ft) →
        ∀ j ft, (l.foldl (fun m k => m.insert k st0.ths[k]!.state) m).get? j = some ft → PendAtOK P ft := fun l => by
      induction l with | nil => intro _ hm; exact hm | cons k _ ih => intro m hm; exact ih _ (fts_insert_ok hm (ths_getBang_ok hth k).state_ok)
    exact hfold js {} (fun _ _ hg => by simp at hg)
  refine tensorRun_pres (I := TSOK P) (R := fun _ _ => True) (Q := StInv P)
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
  exact ⟨rfl, hstep _ r' (by cases (res.acc.stamp 0).syncTaint <;> exact ⟨rfl, rfl, rfl, rfl⟩) haa⟩

private theorem actRun_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} (s : FT) (st0 : GSt) (r0 : Run) (j : Nat)
    {st' : GSt} {r' : Run} (hinv : StInv P st0 r0) (hs : PendAtOK P s)
    (hact : actRun c j s st0 r0 = .ok (st', r')) : StInv P st' r' := by
  unfold actRun at hact; dsimp only at hact
  let acc0 : Acc :=
    { nan := r0.nan, rt := r0.rt, lvl := r0.mwLvl, awr := r0.awr, ovf := r0.ovf,
      frees := r0.frees, emu64 := r0.emu64, oobw := r0.oobw, tex := r0.tex, dx := r0.dx,
      lin := if r0.init then 0 else st0.tg + 1, epoch := r0.epoch, epDev := r0.epDev, epTg := r0.epTg,
      tr := r0.tr.map (·.segment) }
  have hres := FinderSoundFnext.fnext_resOK hR c { s with lazy := false } r0.ms acc0 hs (fun _ hm => by simp [acc0] at hm)
  obtain ⟨rfl, hd', hp', hww'⟩ := actRunPost_pres (r0 := { r0 with ms := {} }) (I := RunInv P)
    (fun r3 r4 ⟨hf, hpe, hww, _⟩ haa => addAll_fnd_inv hR
      ⟨fun k g hk hd => hinv.1 k g (hf ▸ hk) hd, fun f hfm => hinv.2.1 f (hpe ▸ hfm), by unfold WwOK StWwOK; rw [hww]; exact hinv.2.2.2⟩
      (stamp_fndOK (l := 0) hR hres.1) haa) hact
  exact ⟨hd', hp', ths_setBang_ok hinv.2.2.1 j hres.2, hww'⟩

private theorem actRun_hz_mono {c : Cfg} (s : FT) (st0 : GSt) (r0 : Run) (j : Nat) {st' : GSt} {r' : Run}
    (hv0 : HzValid r0.hz) (hact : actRun c j s st0 r0 = .ok (st', r')) : HzValid r'.hz ∧ HzMono r0.hz r'.hz := by
  unfold actRun at hact; dsimp only at hact
  exact (actRunPost_pres (r0 := { r0 with ms := {} }) (res := _) (I := fun r' => HzValid r'.hz ∧ HzMono r0.hz r'.hz)
    (fun _ _ ⟨_, _, _, hhz⟩ haa => (hhz ▸ (addAll_hz_rd haa).1).step ⟨hv0, HzMono.refl hv0.1⟩) hact).2

private theorem act_pres {I : GSt → Run → Prop} {J : FT → Prop} {Y : Group.Yield FT Mem → Prop}
    {c : Cfg} {st st' : GSt} {r r' : Run} {j : Nat}
    (hy : Y st.ths[j]!) (hclr : I { st with ths := st.ths.set! j default } r)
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
    (hpres : ∀ st1 r1 r2, I st1 r1 → RunFullPres r1 r2 → I st1 r2)
    (hmem : ∀ st1 r1 m2, I st1 r1 → I { st1 with mem := m2 } r1)
    (hacc : ∀ st1 r1 r2 s1 s2 l n w at_ line, I st1 r1 → J s1 →
      r1.access j s1 l n w at_ line st1.mem = .ok (r2, s2) → I st1 r2 ∧ J s2)
    (hrun : ∀ s1 st1 r1 st2 r2, I st1 r1 → J s1 → actRun c j s1 st1 r1 = .ok (st2, r2) → I st2 r2)
    (ha : act c st r j = .ok (st', r')) : I st' r' := by
  unfold act at ha; dsimp only at ha; simp only [pure, Except.pure] at ha
  cases hthj : st.ths[j]! with
  | fence fl o sc s =>
    rw [hthj] at ha hy; dsimp only at ha; have hjs := hfence_y fl o sc s hy
    split at ha
    · sem_bind_cases ha with tres hts; rcases tres with ⟨s1, st1, r1⟩
      obtain ⟨hI1, hJ1⟩ := htens s s1 st1 r1 hjs hclr hts
      split at ha; · cases ha; exact hset st1 r1 s1 hI1 hJ1
      · exact hrun s1 { st1 with cur := j } r1 st' r' (hcur st1 r1 hI1) hJ1 ha
    · cases hf : s.fence with
      | none => rw [hf] at ha; exact hrun { s with fence := none } _ _ _ _ (hcur _ _ hclr) (hJ_pend _ s rfl hjs) ha
      | some sem => rw [hf] at ha; exact hrun { s with fence := none } _ _ _ _ (hcur _ _ (hsyncF _ _ sem hclr)) (hJ_pend _ s rfl hjs) ha
  | load l n line s k =>
    rw [hthj] at ha hy; dsimp only at ha; obtain ⟨hjs, hk⟩ := hload_y l n line s k hy
    sem_bind_cases ha with ml hml1
    have hI1 := hpres { st with ths := st.ths.set! j default } r ml.1 hclr (memLoad_pres hml1)
    have hld_end : ∀ {r1 : Run} {s1 : FT}, I { st with ths := st.ths.set! j default } r1 →
        (∃ ar, r1.access j s1 l n false false line st.mem = .ok ar ∧
          actRun c j (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 = .ok (st', r')) →
        s1.pendAt = s.pendAt →
        I st' r' := fun hIr1 ⟨ar, hacc1, hrest⟩ hpa => by
      obtain ⟨hI2, hJ2⟩ := hacc { st with ths := st.ths.set! j default } _ ar.1 _ ar.2 l n false false line hIr1 (hJ_pend _ s hpa hjs) hacc1
      exact hrun (k ar.2 ml.2) { st with ths := st.ths.set! j default, cur := j } ar.1 st' r' (hcur _ ar.1 hI2) (hk ar.2 ml.2 hJ2) hrest
    cases hnan : s.nanLd with
    | none => rw [hnan] at ha; dsimp only at ha; sem_bind_cases ha with rs hrs; cases hrs; exact hld_end hI1 ha rfl
    | some ty =>
      rw [hnan] at ha; dsimp only at ha
      have hI1' := hpres _ ml.1 _ hI1 (recordDevRead_pres ml.1 st.mem l.alloc (l.off - 3) (l.off + n + 3))
      cases hnb : nanBits c.env.layout ty l.off _ with
      | none => rw [hnb] at ha; sem_bind_cases ha with u hu; cases hu
      | some b =>
        rw [hnb] at ha; cases b <;> (sem_bind_cases ha with rs hrs; cases hrs; exact hld_end hI1' ha rfl)
  | store l bs line s =>
    rw [hthj] at ha hy; dsimp only at ha
    sem_bind_cases ha with ms hms1; obtain ⟨ar, hacc1, ha⟩ := ha
    obtain ⟨hI2, hJ2⟩ := hacc { st with ths := st.ths.set! j default, mem := ms.2 } ms.1 ar.1 s ar.2 l bs.size true false line
      (hmem _ _ ms.2 (hpres _ r ms.1 hclr (memStore_pres hms1))) (hstore_y l bs line s hy) hacc1
    exact hrun ar.2 _ ar.1 st' r' (hcur _ ar.1 hI2) hJ2 ha
  | atomic l n upd o sc line s k =>
    rw [hthj] at ha hy; dsimp only at ha; obtain ⟨hjs, hk⟩ := hatom_y l n upd o sc line s k hy
    sem_bind_cases ha with ml hml1
    have hI1 := hpres _ r ml.1 hclr (memLoad_pres hml1)
    cases hpA : s.pendAt with
    | none => rw [hpA] at ha; cases ha
    | some p =>
      rw [hpA] at ha; dsimp only at ha
      let st1 : GSt := { st with ths := st.ths.set! j default }
      let key := (if l.space == 3 then ml.1.rd.tg + 1 else 0, l.alloc, l.off)
      cases hupd : upd ml.2 with
      | none =>
        rw [hupd] at ha; dsimp only at ha; sem_bind_cases ha with ar hacc1
        obtain ⟨hI2, hJ2⟩ := hacc st1 { ml.1 with rd := ml.1.rd.syncAtomic j key .load p.sem } ar.1
          { s with pendAt := some p, rtaint := p.taint || (RaceDet.AKind.load == .rmw && p.cmpTaint) } ar.2 l n false true line
          (hsyncA st1 ml.1 key .load p.sem hI1) (hJ_pend _ s hpA.symm hjs) hacc1
        exact hrun (k ar.2 ml.2) { st1 with cur := j } ar.1 st' r' (hcur st1 ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
      | some nw =>
        rw [hupd] at ha; dsimp only at ha; split at ha; · cases ha
        sem_bind_cases ha with ms hms1; obtain ⟨ar, hacc1, ha⟩ := ha
        let kind : RaceDet.AKind := if p.storeOnly then .store else .rmw
        have hmsI := hmem st1 ms.1 ms.2 (hpres st1 _ ms.1 (hsyncA st1 ml.1 key kind p.sem hI1) (memStore_pres hms1))
        obtain ⟨hI2, hJ2⟩ := hacc { st1 with mem := ms.2 } ms.1 ar.1
          { s with pendAt := some p, rtaint := p.taint || (kind == .rmw && p.cmpTaint) } ar.2 l n true true line
          hmsI (hJ_pend _ s hpA.symm hjs) hacc1
        exact hrun (k ar.2 ml.2) { st1 with mem := ms.2, cur := j } ar.1 st' r' (hcur _ ar.1 hI2) (hk ar.2 ml.2 hJ2) ha
  | fault f line s =>
    rw [hthj] at ha hy; cases f with
    | unsupported w =>
      dsimp only at ha; split at ha
      · cases ha; exact hstop _ _ s _ hclr (hfault_y _ _ s hy)
      · cases ha
    | _ => cases ha
  | coll _ _ _ _ _ _ | barrier _ _ _ _ | spin _ _ _ _ | done _ => simp only [hthj] at ha; cases ha

private theorem act_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run} {j : Nat}
    {st' : GSt} {r' : Run} (hinv : StInv P st r) (ha : act c st r j = .ok (st', r')) : StInv P st' r' :=
  act_pres (I := StInv P) (J := PendAtOK P) (Y := YieldOK P)
    (ths_getBang_ok hinv.2.2.1 j) ⟨hinv.1, hinv.2.1, ths_setBang_ok hinv.2.2.1 j PendAtOK.default_ok, hinv.2.2.2⟩
    (fun _ _ h => h)
    (fun _ _ _ _ hjs h0 hts =>
      let ⟨hd1, hp1, hpa1, hths1, hww1⟩ := tensorStep_defOK hR h0.1 h0.2.1 hjs h0.2.2.2 hts
      ⟨⟨hd1, hp1, fun y hy => h0.2.2.1 y (hths1 ▸ hy), hww1⟩, hpa1⟩)
    (fun _ _ _ _ hy => hy) (fun _ _ _ _ _ hy => hy) (fun _ _ _ _ hy => hy)
    (fun _ _ _ _ _ _ _ _ hy => hy) (fun _ _ _ hy => hy) (fun _ _ h => PendAtOK.of_eq h)
    (fun _ _ _ h0 hft => ⟨h0.1, h0.2.1, ths_setBang_ok h0.2.2.1 j hft, h0.2.2.2⟩)
    (fun _ _ _ _ h0 hft => ⟨h0.1, h0.2.1, ths_setBang_ok h0.2.2.1 j hft, h0.2.2.2⟩)
    (fun _ _ _ h0 => ⟨h0.1, h0.2.1, h0.2.2.1, by unfold WwOK StWwOK; rw [syncFence_ww]; exact h0.2.2.2⟩)
    (fun _ _ _ _ _ h0 => ⟨h0.1, h0.2.1, h0.2.2.1, by unfold WwOK StWwOK; rw [syncAtomic_ww]; exact h0.2.2.2⟩)
    (fun _ _ _ h0 hp' => let ⟨hd, hp, hww⟩ := RunInv.of_pres ⟨h0.1, h0.2.1, h0.2.2.2⟩ hp'; ⟨hd, hp, h0.2.2.1, hww⟩)
    (fun _ _ _ h0 => h0)
    (fun _ _ _ _ _ _ _ _ _ _ h0 hjs hacc =>
      let ⟨⟨hd1, hp1, hww1⟩, hpa1⟩ := access_fnd_defOK hR ⟨h0.1, h0.2.1, h0.2.2.2⟩ hacc
      ⟨⟨hd1, hp1, h0.2.2.1, hww1⟩, PendAtOK.of_eq hpa1 hjs⟩)
    (fun _ _ _ _ _ h0 hjs hrun => actRun_defOK hR _ _ _ j h0 hjs hrun) ha

private theorem act_hz_mono {c : Cfg} {st : GSt} {r : Run} {j : Nat} {st' : GSt} {r' : Run}
    (hv : HzValid r.hz) (ha : act c st r j = .ok (st', r')) : HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  act_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) (J := fun _ => True) (Y := fun _ => True)
    trivial ⟨hv, HzMono.refl hv.1⟩ (fun _ _ h => h)
    (fun _ _ _ _ _ ⟨hv0, hm0⟩ hts => let ⟨hv1, hm1⟩ := tensorStep_hz_mono hv0 hts; ⟨⟨hv1, hm0.trans hm1⟩, trivial⟩)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ h _ => h) (fun _ _ _ _ h _ => h) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ h0 hp' => hp'.2.2.1 ▸ h0) (fun _ _ _ h0 => h0)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨hv0, hm0⟩ _ hacc =>
      let ⟨_, _, hv1, hm1⟩ := access_hzRec hv0 hacc; ⟨⟨hv1, hm0.trans hm1⟩, trivial⟩)
    (fun _ _ _ _ _ ⟨hv0, hm0⟩ _ hrun =>
      let ⟨hv1, hm1⟩ := actRun_hz_mono _ _ _ j hv0 hrun; ⟨hv1, hm0.trans hm1⟩) ha

private theorem tensorFire_pres {I : GSt → Run → Prop} {c : Cfg} {st : GSt} {r : Run}
    {st' : GSt} {r' : Run} (hI : I st r)
    (hunif : ∀ st0 r0 r1 js scope site, I st0 r0 → tensorUniform st0 r0 js scope site = .ok (some r1) → I st0 r1)
    (hrun : ∀ st0 r0 st1 r1 js site, I st0 r0 → tensorRun c st0 r0 js site = .ok (st1, r1) → I st1 r1)
    (hfire : tensorFire c st r = .ok (some (st', r'))) : I st' r' := by
  unfold tensorFire at hfire; dsimp only at hfire; simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hfire
  generalize ((List.range st.ths.size).filter fun x => st.ths[x]!.isColl) = colls at hfire
  generalize (colls.filter fun j => st.ths[j]!.state.tens && wholeRun c st.ths[j]!.state) = whole at hfire
  cases hw : !whole.isEmpty with
  | true =>
    simp only [hw, ↓reduceIte] at hfire; split at hfire; · cases hfire
    sem_bind_cases hfire with uo htu
    cases uo with
    | some r1 => cases hfire; exact hunif st r r' _ _ _ hI htu
    | none => sem_bind_cases hfire with tr htr; cases hfire; exact hrun st r _ _ _ _ hI htr
  | false =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hfire
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hfire; sem_bind_cases hfire with res hfor
    have hres := forIn_except_list_mem_yield_done
      (fun stp : Option (Option (GSt × Run)) × GSt × Run × Bool × Bool => stp.1 = none ∧ I stp.2.1 stp.2.2.1)
      (fun stp : Option (Option (GSt × Run)) × GSt × Run × Bool × Bool => stp.1.isSome ∧ ∀ st1 r1, stp.1 = some (some (st1, r1)) → I st1 r1)
      _ _ ((none : Option (Option (GSt × Run))), st, r, false, false) res (fun g _ ⟨ret, curSt, curR, a, o⟩ ⟨hret, hcur⟩ => by
        subst hret; dsimp only; cases bestSite curSt.ths (sgLanes st.ths.size g) with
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
    · simp only [hnone] at hfire; split at hfire; · cases hfire; exact hfin
      · cases hfire
    · cases hres1 : res.1 with
      | none => simp [hres1] at hfire; cases res.2.2.2.1 <;> simp_all
      | some ret => simp only [hres1, Except.ok.injEq] at hfire; exact hdone st' r' (by rw [hres1, hfire])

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
    | some pair => cases hdone : pair.2.done <;> simp only [hdone, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hn <;> (subst hn; exact htf pair.1 pair.2 htfc)
    | none =>
      sem_bind_cases hn with r1 hsbc1; have hI1 := hsbc r1 hsbc1
      split at hn; · cases hn; exact hI1
      cases hfc1 : fireColl c st with
      | ok st' => rw [hfc1] at hn; cases hn; exact hfc r1 st' hI1 hfc1
      | error e => rw [hfc1] at hn; rcases e with ⟨e1, _⟩; cases e1 with | fault _ _ _ f => cases f <;> cases hn | _ => cases hn
  · split at hn; · cases hn; exact hI
    split at hn
    · cases hloop : (forIn (m := Except String) st.ths () _) with
      | error _ => rw [hloop] at hn; cases hn
      | ok _ =>
        rw [hloop] at hn; simp only [except_bind_ok] at hn
        sem_bind_cases hn with r1 hfl1; obtain ⟨r2, hfin1, hn⟩ := hn; cases hn; exact hfin r1 r2 (hfl r r1 hI hfl1) hfin1
    · sem_bind_cases hn with r1 hbc1; have hI1 := hbc r1 hbc1
      split at hn; · cases hn; exact hI1
      sem_bind_cases hn with r2 hfl1; have hI2 := hfl r1 r2 hI1 hfl1
      cases hfb1 : Group.fireBarrier lazyNext st with
      | ok st' => rw [hfb1] at hn; cases hn; exact hfb r2 st' _ _ _ hI2 hfb1
      | error e => rw [hfb1] at hn; rcases e with ⟨e1, _⟩; cases e1 with | fault _ _ _ f => cases f <;> cases hn | _ => cases hn

private theorem runTgStep_pres {I : GSt → Run → Prop} {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hI : I st r) (hov : ∀ (ov : DevOv), I st { r with devOv := some { ov with spun := true } })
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
    rw [hff] at h; dsimp only at h; split at h
    · split at h; · cases h; exact hI
      split at h; · cases h; exact hI
      exact hdo_act j h
    · exact hdo_act j h
  | none =>
    rw [hff] at h; dsimp only at h; split at h
    · split at h; · cases h; exact hov _
      cases hw : Group.wake lazyNext Concrete.bytes st <;> rw [hw] at h
      · exact hidle step h
      · cases h; exact hwake _ hw
    · cases hw : Group.wake lazyNext Concrete.bytes st <;> rw [hw] at h
      · exact hidle step h
      · cases h; exact hwake _ hw

theorem runTgStep_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTgStep c st r = .ok step) :
    DefOK P (stepRun step) ∧ PendingFndOK P (stepRun step) ∧ ThsOK P (stepSt step) ∧ WwOK (stepRun step) :=
  runTgStep_pres (I := StInv P) ⟨hr, hp, hth, hww⟩ (fun _ => ⟨hr, hp, hth, hww⟩)
    (fun _ _ _ => act_defOK hR ⟨hr, hp, hth, hww⟩)
    (fun _ hw => ⟨hr, hp, wake_thsOK hth hw, hww⟩)
    (fun _ hn => runTgIdle_pres (I := StInv P) ⟨hr, hp, hth, hww⟩
      (fun _ _ hf => tensorFire_pres (I := StInv P) ⟨hr, hp, hth, hww⟩
        (fun _ _ _ _ _ _ h0 htu => let ⟨hd1, hp1, hww1⟩ := tensorUniform_fnd_defOK hR ⟨h0.1, h0.2.1, h0.2.2.2⟩ htu; ⟨hd1, hp1, h0.2.2.1, hww1⟩)
        (fun _ _ _ _ _ _ h0 htr => tensorRun_defOK hR h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 htr) hf)
      (fun _ h1 => let ⟨hd1, hp1, hww1⟩ := simdBarCheck_fnd_defOK hR ⟨hr, hp, hww⟩ h1; ⟨hd1, hp1, hth, hww1⟩)
      (fun _ _ h0 h1 => ⟨h0.1, h0.2.1, fireColl_thsOK h0.2.2.1 h1, by unfold WwOK StWwOK; dsimp only; rw [fired_ww]; exact h0.2.2.2⟩)
      (fun _ _ h0 h1 => let ⟨hd2, hp2, hww2⟩ := flush_fnd_defOK hR ⟨h0.1, h0.2.1, h0.2.2.2⟩ h1; ⟨hd2, hp2, h0.2.2.1, hww2⟩)
      (fun _ _ h0 h1 => let ⟨hd2, hp2, hww2⟩ := finalize_fnd_defOK hR ⟨h0.1, h0.2.1, h0.2.2.2⟩ h1; ⟨hd2, hp2, h0.2.2.1, hww2⟩)
      (fun _ h1 => let ⟨hd1, hp1, hww1⟩ := barrierCheck_fnd_defOK hR ⟨hr, hp, hww⟩ h1; ⟨hd1, hp1, hth, hww1⟩)
      (fun _ _ _ _ _ h0 h1 => ⟨h0.1, h0.2.1, fireBarrier_thsOK h0.2.2.1 h1, by unfold WwOK StWwOK; dsimp only; rw [barrier_ww]; exact h0.2.2.2⟩) hn) h

theorem runTgStep_hz_mono {c : Cfg} {st : GSt} {r : Run} {step : TgStep}
    (hv : HzValid r.hz) (h : runTgStep c st r = .ok step) :
    HzValid (stepRun step).hz ∧ HzMono r.hz (stepRun step).hz :=
  runTgStep_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) ⟨hv, HzMono.refl hv.1⟩
    (fun _ => ⟨hv, HzMono.refl hv.1⟩) (fun _ _ _ => act_hz_mono hv) (fun _ _ => ⟨hv, HzMono.refl hv.1⟩)
    (fun _ hn => runTgIdle_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) ⟨hv, HzMono.refl hv.1⟩
      (fun _ _ hf => tensorFire_pres (I := fun _ x => HzValid x.hz ∧ HzMono r.hz x.hz) ⟨hv, HzMono.refl hv.1⟩
        (fun _ _ _ _ _ _ h0 htu => (tensorUniform_hz htu).step h0)
        (fun _ _ _ _ _ _ ⟨hvc, hmc⟩ htr => let ⟨hv1, hm1⟩ := tensorRun_hz_mono hvc htr; ⟨hv1, hmc.trans hm1⟩) hf)
      (fun _ h1 => (simdBarCheck_hz h1).step ⟨hv, HzMono.refl hv.1⟩)
      (fun _ _ h0 _ => h0)
      (fun _ _ h0 h1 => (flush_hz h1).step h0)
      (fun _ _ h0 h1 => (finalize_hz h1).step h0)
      (fun _ h1 => (barrierCheck_hz h1).step ⟨hv, HzMono.refl hv.1⟩)
      (fun _ _ _ _ _ h0 _ => h0) hn) h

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
    | cont st1 r1 => obtain ⟨hI2, hR2⟩ := runTgFuel_pres htrans hstep fuel hI1 h; exact ⟨hI2, htrans st r st1 r1 st' r' hR1 hR2⟩

theorem runTgFuel_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTgFuel c fuel st r = .ok (st', r', e)) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  (runTgFuel_pres (I := StInv P) (R := fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ h0 hs => ⟨runTgStep_defOK hR h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 hs, trivial⟩) fuel ⟨hr, hp, hth, hww⟩ h).1

theorem runTg_defOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {st st' : GSt} {r r' : Run}
    {e : TgEnd} (hr : DefOK P r) (hp : PendingFndOK P r) (hth : ThsOK P st) (hww : WwOK r)
    (h : runTg c st r = .ok (st', r', e)) :
    DefOK P r' ∧ PendingFndOK P r' ∧ ThsOK P st' ∧ WwOK r' :=
  runTgFuel_defOK hR _ hr hp hth hww h

theorem runTgFuel_hz_mono {c : Cfg} (fuel : Nat) {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hv : HzValid r.hz) (h : runTgFuel c fuel st r = .ok (st', r', e)) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  runTgFuel_pres (I := fun _ x => HzValid x.hz) (R := fun _ x0 _ x1 => HzMono x0.hz x1.hz)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ hv0 hs => runTgStep_hz_mono hv0 hs) fuel hv h

theorem runTg_hz_mono {c : Cfg} {st st' : GSt} {r r' : Run} {e : TgEnd}
    (hv : HzValid r.hz) (h : runTg c st r = .ok (st', r', e)) :
    HzValid r'.hz ∧ HzMono r.hz r'.hz :=
  runTgFuel_hz_mono _ hv h

end AIRLean.Sem.FinderSound
