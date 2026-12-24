import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Verdict.RuleIds

/-!
# Soundness of `fnext` and element-level finding helpers (`Sem.Finder`)

Proves that every DEFINITE finding emitted by `fnext` (via `fnextFuel`), `elemLoad`, `elemStore`,
`elemPrivLoad`, and `elemPrivStore` satisfies any predicate `P : Fnd → Prop` meeting the pure
rule-level obligations `RuleOK P` (and preserves `YieldOK P` on thread yields and `PendAtOK P` on
pending atomic findings).

`Sem/FinderSound.lean` imports this module to discharge `hfnext`, `htensStep`, and `htensRun`
from `runTgStep_defOK`, `runTgFuel_defOK`, and `runTg_defOK`.
-/

namespace AIRLean.Sem.FinderSoundFnext
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Shadow AIRLean.Sem.Rules AIRLean.Sem.Monitor
open AIRLean.Sem.Group (Loc SIMD Yield)
open AIRLean.Sem.Finder

/-- Rule IDs that a non-barrier, non-race DEFINITE finding from `Sem.Finder` can carry.
Notice that `"gep-roundtrip"` (SUSPECT-only by `Basis.unknown.Holds = False`) and `""` (empty)
are excluded. -/
def isFinderDefRule (r : String) : Prop :=
  r = "out-of-bounds" ∨ r = "constant-write" ∨ r = "null-access" ∨
  r = "dead-object" ∨ r = "misaligned" ∨ r = "race-texture" ∨
  r = "tensor-op-scope" ∨ r = "poison-use" ∨ r = "uninit-use" ∨
  r = "inactive-lane-use" ∨ r = "stale-tensor-use" ∨ r = "div-by-zero" ∨
  r = "sdiv-overflow" ∨ r = "unreachable"

theorem isFinderDefRule_in_ruleIdList {r : String} (h : isFinderDefRule r) :
    r ∈ Verdict.ruleIdList ∧ r ≠ "gep-roundtrip" ∧ r ≠ "" := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

/-- Rule-level soundness obligations for a predicate `P : Fnd → Prop` preserved across the entire
finder loop (`fnext`, `tensorStep`, `tensorRun`, `runTgStep`, `runTg`). Every DEFINITE finding
produced by the finder originates from one of these rule constructors (never from suspect-only
rules such as `rawAcc`, `texFnd .oob`, `atomic64-emulation`, `llvm.assume(false)`, `tport.edge`,
or `gep-roundtrip`). -/
structure RuleOK (P : Fnd → Prop) : Prop where
  /-- `P` ignores the table-stamped fields `count` and `mw`. -/
  stable : ∀ f c m, P f → P { f with count := c, mw := m }
  /-- Any DEFINITE non-benign `raceFnd` (from `RaceDet` or a `raceUse` upgrade in `Run.add`). -/
  race : ∀ info : RaceDet.Info, (!(info.suffix matches .wwBenign)) = true → P (raceFnd info true)
  /-- Any DEFINITE `barrier-divergence` finding (`barrierCheck`, `simdBarCheck`, `tensorUniform`). -/
  barrier : ∀ f : Fnd, f.kind = "barrier-divergence" →
    (f.rule = "barrier-divergence" ∨ f.rule = "simdgroup-barrier-divergence" ∨ f.rule = "tensor-op-uniform") →
    f.raceUse = none → f.definite = true → P f
  /-- Any DEFINITE non-barrier, non-race finding carrying one of the finder's valid rule IDs. -/
  rule : ∀ f : Fnd, f.raceUse = none → f.definite = true → isFinderDefRule f.rule → P f

/-- `RuleOK` is inhabited by `fun f => f.rule ∈ Verdict.ruleIdList`: every non-benign DEFINITE
finding emitted by `Sem.Finder` carries a registered rule ID. -/
theorem ruleOK_ruleIdList : RuleOK (fun f => f.rule ∈ Verdict.ruleIdList) where
  stable := fun _ _ _ h => h
  race := fun info h => by
    change info.rule ∈ Verdict.ruleIdList
    unfold RaceDet.Info.rule
    cases hsf : info.suffix <;> simp [hsf] at h ⊢
    all_goals
      cases info.relaxed
      · cases info.device <;> decide
      · simp only [↓reduceIte]; decide
  barrier := fun f _ hr _ _ => by
    rcases hr with h | h | h <;> rw [h] <;> decide
  rule := fun _ _ _ hr => (isFinderDefRule_in_ruleIdList hr).1

/-- A finding `f` is either a `raceUse` (upgraded to `raceFnd` by `Run.add`) or satisfies `P`
when DEFINITE. -/
def FndOK (P : Fnd → Prop) (f : Fnd) : Prop :=
  f.raceUse = none → f.definite = true → P f

/-- Every pending atomic finding carried by thread `ft` (`ft.pendAt`) satisfies `FndOK P`. -/
def PendAtOK (P : Fnd → Prop) (ft : FT) : Prop :=
  ∀ p, ft.pendAt = some p → ∀ f ∈ p.fnds, FndOK P f

/-- Every pending atomic finding carried by a thread yield (both its current state and the output
of its continuation) satisfies `PendAtOK P`. -/
def YieldOK (P : Fnd → Prop) : Yield FT Mem → Prop
  | .load _ _ _ s k => PendAtOK P s ∧ ∀ ft bs, PendAtOK P ft → PendAtOK P (k ft bs)
  | .atomic _ _ _ _ _ _ s k => PendAtOK P s ∧ ∀ ft bs, PendAtOK P ft → PendAtOK P (k ft bs)
  | .coll _ _ _ _ s k => PendAtOK P s ∧ ∀ ft o, PendAtOK P ft → PendAtOK P (k ft o)
  | y => PendAtOK P y.state

/-- Every thread yield in `st.ths` satisfies `YieldOK P`. -/
def ThsOK (P : Fnd → Prop) (st : GSt) : Prop :=
  ∀ y ∈ st.ths, YieldOK P y

theorem PendAtOK.of_eq {P : Fnd → Prop} {ft1 ft2 : FT} (heq : ft1.pendAt = ft2.pendAt)
    (h : PendAtOK P ft2) : PendAtOK P ft1 := by
  intro p hp; rw [heq] at hp; exact h p hp

theorem answer_pendAt (ft : FT) (v : Option Val) : (answer ft v).pendAt = ft.pendAt := rfl

theorem setDst_pendAt (ft : FT) (s : Shd) : (setDst ft s).pendAt = ft.pendAt := by
  unfold setDst; dsimp only; split <;> rfl

theorem skip_pendAt (ft : FT) (ins : PI) (v : Option Val) (s : Shd) :
    (skip ft ins v s).pendAt = ft.pendAt := rfl

theorem PendAtOK.answer_ok {P : Fnd → Prop} {ft : FT} {v : Option Val} (h : PendAtOK P ft) :
    PendAtOK P (answer ft v) := h

theorem PendAtOK.setDst_ok {P : Fnd → Prop} {ft : FT} {s : Shd} (h : PendAtOK P ft) :
    PendAtOK P (setDst ft s) :=
  PendAtOK.of_eq (setDst_pendAt ft s) h

theorem noteOrigin_pendAt (ft : FT) (line : Nat) (s : Shd) (load : Bool := true) :
    (noteOrigin ft line s load).pendAt = ft.pendAt := by
  unfold noteOrigin
  dsimp only
  have hone : ∀ (ft0 : FT) (x : Sh) (scalar : Bool),
      (match x.bad with
       | some b =>
         if b.line != line || !(b.kind == Kind.uninit || b.kind == Kind.stale) then ft0
         else { ft0 with seen := ft0.seen.insert line, partRead := ft0.partRead || (scalar && b.part.isSome) }
       | none => ft0).pendAt = ft0.pendAt := by
    intro ft0 x scalar
    cases x.bad with
    | none => rfl
    | some b => dsimp only; split <;> rfl
  cases s with
  | one x => exact hone ft x load
  | many xs =>
    dsimp only
    rw [← Array.foldl_toList]
    suffices ∀ (l : List Shd) (ft0 : FT),
        (l.foldl (fun ft0 x => match x.summary.bad with
          | some b =>
            if b.line != line || !(b.kind == Kind.uninit || b.kind == Kind.stale) then ft0
            else { ft0 with seen := ft0.seen.insert line, partRead := ft0.partRead || (false && b.part.isSome) }
          | none => ft0) ft0).pendAt = ft0.pendAt by
      exact this xs.toList ft
    intro l
    induction l with
    | nil => intro ft0; rfl
    | cons x l ih =>
      intro ft0
      simp only [List.foldl_cons]
      rw [ih]
      exact hone ft0 x.summary false

theorem PendAtOK.noteOrigin_ok {P : Fnd → Prop} {ft : FT} {line : Nat} {s : Shd} {load : Bool}
    (h : PendAtOK P ft) : PendAtOK P (noteOrigin ft line s load) :=
  PendAtOK.of_eq (noteOrigin_pendAt ft line s load) h

theorem PendAtOK.of_none {P : Fnd → Prop} {ft : FT} (h : ft.pendAt = none) : PendAtOK P ft := by
  intro p hp; rw [h] at hp; cases hp

theorem PendAtOK.default_ok {P : Fnd → Prop} : PendAtOK P (default : FT) :=
  PendAtOK.of_none rfl

theorem YieldOK.default_ok {P : Fnd → Prop} : YieldOK P (default : Yield FT Mem) := by
  change YieldOK P (.done default)
  exact PendAtOK.default_ok

theorem YieldOK.lazyNext_ok {P : Fnd → Prop} {ft : FT} (h : PendAtOK P ft) :
    YieldOK P (lazyNext ft) := by
  unfold lazyNext; split <;> exact h

theorem YieldOK.state_ok {P : Fnd → Prop} {y : Yield FT Mem} (h : YieldOK P y) :
    PendAtOK P y.state := by
  cases y with
  | load _ _ _ _ _ => exact h.1
  | atomic _ _ _ _ _ _ _ _ => exact h.1
  | coll _ _ _ _ _ _ => exact h.1
  | _ => exact h

theorem FndOK.of_suspect {P : Fnd → Prop} {f : Fnd} (h : f.definite = false) : FndOK P f := by
  intro _ hd; rw [h] at hd; cases hd

theorem FndOK.of_rule {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd}
    (hru : f.raceUse = none) (hr : isFinderDefRule f.rule) : FndOK P f :=
  fun _ hd => hR.rule f hru hd hr

theorem FndOK.mw {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd} (hf : FndOK P f) (m : Option UInt8) :
    FndOK P { f with mw := m } := by
  intro hru hd
  have h1 := hR.stable f f.count m (hf hru hd)
  simpa using h1

theorem FndOK.of_array_append {P : Fnd → Prop} {a b : Array Fnd}
    (ha : ∀ f ∈ a, FndOK P f) (hb : ∀ f ∈ b, FndOK P f) :
    ∀ f ∈ a ++ b, FndOK P f := by
  intro f hf
  rcases Array.mem_append.mp hf with h | h
  · exact ha f h
  · exact hb f h

theorem FndOK.of_array_push {P : Fnd → Prop} {a : Array Fnd} {x : Fnd}
    (ha : ∀ f ∈ a, FndOK P f) (hx : FndOK P x) :
    ∀ f ∈ a.push x, FndOK P f := by
  intro f hf
  rcases Array.mem_push.mp hf with h | rfl
  · exact ha f h
  · exact hx

/-! ## Pure helpers for `Acc.stamp`, `Array.mapM`, and finding constructors -/

theorem mem_stamp_fs_aux (a : Acc) (l : UInt8) :
    ∀ f' ∈ (a.stamp l).fs, ∃ f ∈ a.fs, f' = f ∨ f' = { f with mw := some a.lvl } := by
  unfold Acc.stamp
  dsimp only
  split
  · intro f' hf'; exact ⟨f', hf', .inl rfl⟩
  · suffices ∀ (idxs : List Nat) (fs : Array Fnd),
        (∀ g ∈ fs, ∃ f ∈ a.fs, g = f ∨ g = { f with mw := some a.lvl }) →
        ∀ g ∈ idxs.foldl (fun fs i => fs.modify i fun f => { f with mw := some a.lvl }) fs,
          ∃ f ∈ a.fs, g = f ∨ g = { f with mw := some a.lvl } by
      exact this _ a.fs (fun g hg => ⟨g, hg, .inl rfl⟩)
    intro idxs
    induction idxs with
    | nil => intro fs hfs; exact hfs
    | cons i idxs ih =>
      intro fs hfs
      simp only [List.foldl_cons]
      apply ih
      intro g hg
      rw [Array.mem_iff_getElem] at hg
      obtain ⟨k, hk, rfl⟩ := hg
      have hk0 : k < fs.size := by simpa [Array.size_modify] using hk
      rw [Array.getElem_modify]
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        obtain ⟨f, hf, hEq | hEq⟩ := hfs fs[k] (Array.getElem_mem hk0)
        · exact ⟨f, hf, .inr (by rw [hEq])⟩
        · exact ⟨f, hf, .inr (by rw [hEq])⟩
      · simp only [Ne.symm hki, ↓reduceIte]
        exact hfs fs[k] (Array.getElem_mem hk0)

theorem stamp_fndOK {P : Fnd → Prop} (hR : RuleOK P) {a : Acc} {l : UInt8}
    (ha : ∀ f ∈ a.fs, FndOK P f) :
    ∀ f ∈ (a.stamp l).fs, FndOK P f := by
  intro f' hf'
  obtain ⟨f, hf, hEq | hEq⟩ := mem_stamp_fs_aux a l f' hf'
  · rw [hEq]; exact ha f hf
  · rw [hEq]; exact (ha f hf).mw hR (some a.lvl)

theorem mem_array_mapM_except {α β ε : Type} {f : α → Except ε β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  have hl : xs.toList.mapM f = .ok ys.toList := by
    have := @Array.toList_mapM (Except ε) _ _ _ _ f xs
    rw [h] at this; simpa [Functor.map, Except.map] using this.symm
  suffices ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y by
    intro y hy
    obtain ⟨x, hx, hfx⟩ := this xs.toList ys.toList hl y (Array.mem_toList_iff.mpr hy)
    exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩
  intro l
  induction l with
  | nil =>
    intro r hr y hy
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hr
    subst hr; cases hy
  | cons a l ih =>
    intro r hr y hy
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hr
    cases hfa : f a with
    | error e => rw [hfa] at hr; cases hr
    | ok b =>
      rw [hfa] at hr
      cases hfl : l.mapM f with
      | error e => rw [hfl] at hr; cases hr
      | ok bs =>
        rw [hfl] at hr; cases hr
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨x, hx, hfx⟩ := ih bs hfl y hy'
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem badRule_isFinderDefRule (k : Kind) : isFinderDefRule (badRule k) := by
  cases k <;> simp [badRule, isFinderDefRule]

/-- Every finding returned by `conv` either has `raceUse ≠ none`, is SUSPECT, or has a valid
finder rule ID (`isFinderDefRule`). In particular, `Basis.unknown` (`"gep-roundtrip"`) can never
be DEFINITE because `Basis.unknown.Holds = False`. -/
theorem conv_rule_ok {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {m : Monitor.Finding} {f : Fnd}
    (h : conv ann ft line ua gep acc m = .ok f) :
    f.raceUse = none → f.definite = true → isFinderDefRule f.rule := by
  intro hru hd
  have hb : (m.tier == .definite) = true → m.basis.Holds := fun e => m.sound (by simpa using e)
  unfold conv at h
  cases hbas : m.basis with
  | use p s u =>
    rw [hbas] at h; dsimp only at h
    cases hsb : s.bad with
    | none => rw [hsb] at h; cases h
    | some b =>
      rw [hsb] at h; dsimp only at h
      split at h
      · split at h
        · cases h; simp at hru
        · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h; exact badRule_isFinderDefRule b.kind
            · cases h
        · cases h; exact badRule_isFinderDefRule b.kind
  | div _ _ =>
    rw [hbas] at h; cases h; exact by simp [isFinderDefRule]
  | divOverflow _ _ _ =>
    rw [hbas] at h; cases h; exact by simp [isFinderDefRule]
  | unreachable _ =>
    rw [hbas] at h; cases h; exact by simp [isFinderDefRule]
  | access _ _ =>
    rw [hbas] at h; cases h
  | unknown =>
    rw [hbas] at h; dsimp only at h
    split at h
    · split at h
      · cases h
        have hh := hb hd
        rw [hbas] at hh
        exact False.elim hh
      · cases h
    · cases h

theorem conv_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {m : Monitor.Finding} {f : Fnd}
    (h : conv ann ft line ua gep acc m = .ok f) : FndOK P f :=
  fun hru hd => hR.rule f hru hd (conv_rule_ok h hru hd)

theorem convAll_rule_ok {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {fs : Array Fnd}
    (h : convAll ann ft line ms ua gep acc = .ok fs) :
    ∀ f ∈ fs, f.raceUse = none → f.definite = true → isFinderDefRule f.rule := by
  intro f hf
  obtain ⟨m, _, hm⟩ := mem_array_mapM_except h f hf
  exact conv_rule_ok hm

theorem convAll_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {fs : Array Fnd}
    (h : convAll ann ft line ms ua gep acc = .ok fs) : ∀ f ∈ fs, FndOK P f :=
  fun f hf hru hd => hR.rule f hru hd (convAll_rule_ok h f hf hru hd)

theorem accessFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx} {kind : String}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : accessFnd ctx kind line pa a q n = .ok f) : FndOK P f := by
  unfold accessFnd at h; cases h
  exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

theorem constWriteFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : constWriteFnd ctx line pa a q n = .ok f) : FndOK P f := by
  unfold constWriteFnd accessFnd at h; cases h
  exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

theorem memcpyOverlapFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx}
    {line : Nat} {pa : Path} {sd ss sn : Sh} :
    FndOK P (memcpyOverlapFnd ctx line pa sd ss sn) :=
  FndOK.of_rule hR rfl (by simp [memcpyOverlapFnd, isFinderDefRule])

theorem nullFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx} {kind : String}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : nullFnd? ctx kind line pa a q n = some f) : FndOK P f := by
  unfold nullFnd? at h; dsimp only at h
  split at h
  · cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])
  · cases h

theorem unboundFnd_fndOK {P : Fnd → Prop} {c : Cfg} {fn : Nat} {o : Option Opnd} {x : Fnd}
    (hx : FndOK P x) : FndOK P (unboundFnd c fn o x) := by
  unfold unboundFnd
  dsimp only
  split
  · exact hx
  · split <;> exact FndOK.of_suspect rfl

theorem rawAcc_fndOK {P : Fnd → Prop} {c : Cfg} {ctx : ThreadCtx} {w : Bool}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : rawAcc c ctx w line pa a q n = some (.inl f)) : FndOK P f := by
  unfold rawAcc at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact FndOK.of_suspect rfl

theorem misFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {L : Layout} {ctx : ThreadCtx}
    {line : Nat} {pa : Path} {a : Sh} {ty : Ty} {id : Nat} {off : Int} {n abase al : Nat} :
    FndOK P (misFnd L ctx line pa a ty id off n abase al) :=
  FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule])

theorem texFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat} {ft : FT}
    {line : Nat} {tf : Texture.TF} {f : Fnd} (h : texFnd ann ft line tf = .ok f) :
    FndOK P f := by
  cases tf with
  | bad s use u note =>
    unfold texFnd at h
    dsimp only at h
    cases hf : Monitor.Finding.use? line ft.sh.path s u with
    | none => rw [hf] at h; cases h
    | some mf =>
      rw [hf] at h; dsimp only [bind, Except.bind] at h
      cases hc : conv ann ft line none none none mf with
      | error e => rw [hc] at h; cases h
      | ok x =>
        rw [hc] at h; dsimp only [pure, Except.pure] at h
        cases hx : x.raceUse with
        | some r =>
          rw [hx] at h; cases h
          intro hru; simp at hru
        | none =>
          rw [hx] at h; dsimp only at h; cases h
          intro hru hd
          have hhd : x.definite = true ∧ note.isEmpty = true := by
            simpa [Bool.and_eq_true] using hd
          have hrule : isFinderDefRule x.rule := conv_rule_ok hc hx hhd.1
          exact hR.rule _ rfl hd hrule
  | oob _ _ _ _ _ =>
    unfold texFnd at h; cases h; exact FndOK.of_suspect rfl
  | race _ _ _ _ _ _ _ _ _ _ =>
    unfold texFnd at h; cases h
    exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

/-! ## `elemLoad`, `elemStore`, `elemPrivLoad`, `elemPrivStore` -/

theorem elemLoad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft ft' : FT} {a : Sh}
    {ety : Ty} {p : Val} {line : Nat} {ms : MemShs} {fs fs' : Acc} {shd : Shd} {l? : Option Loc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemLoad c ft a ety p line ms fs = .ok (ft', fs', shd, l?)) :
    (∀ f ∈ fs'.fs, FndOK P f) ∧ ft'.pendAt = ft.pendAt := by
  unfold elemLoad at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases p with
  | ptr as q =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hsa : sharedAcc c q (c.cd.size ety) with
        | none =>
          rw [hsa] at h; dsimp only at h
          cases hc : convAll c.annotated ft line _ with
          | error e => rw [hc] at h; cases h
          | ok pre =>
            rw [hc] at h; dsimp only at h
            cases ha : accessFnd ft.g.t.ctx "oob-read" line ft.sh.path a q (c.cd.size ety) with
            | error e => rw [ha] at h; cases h
            | ok x =>
              rw [ha] at h; cases h
              exact ⟨FndOK.of_array_append hfs (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha)), rfl⟩
        | some i =>
          rw [hsa] at h; dsimp only at h
          cases hc : convAll c.annotated ft line _ _ _ _ with
          | error e => rw [hc] at h; cases h
          | ok new =>
            rw [hc] at h; dsimp only at h
            cases hl : GroupEval.locOf (Val.ptr as q) with
            | error e => rw [hl] at h; cases h
            | ok l =>
              rw [hl] at h; cases h
              have hnew : ∀ f ∈ (if c.cd.size ety > 1 && (q.off.toNat + i.abase) % c.cd.size ety != 0 then
                  new.push (misFnd c.env.layout ft.g.t.ctx line ft.sh.path a ety q.alloc q.off (c.cd.size ety) i.abase (c.cd.size ety))
                else new), FndOK P f := by
                split
                · exact FndOK.of_array_push (convAll_fndOK hR hc) (misFnd_fndOK hR)
                · exact convAll_fndOK hR hc
              have hrt : (if fs.rt then fs else { fs with rt := readsTainted ms q.alloc q.off (c.cd.size ety) }).fs = fs.fs := by
                split <;> rfl
              refine ⟨?_, ?_⟩
              · rw [hrt]; exact FndOK.of_array_append hfs hnew
              · exact noteOrigin_pendAt ft line _ true
  | _ => cases h

theorem nanStore_fs (fs : Acc) (v a : Val) : (nanStore fs v a).fs = fs.fs := by
  unfold nanStore
  cases a <;> try rfl
  dsimp only; split <;> rfl

theorem elemStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {a : Sh}
    {aop : Opnd} {ety : Ty} {v : Val} {sv : Shd} {p : Val} {line : Nat} {ms ms' : MemShs}
    {fs fs' : Acc} {ss? : Option (List (Loc × ByteArray))}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemStore c ft a aop ety v sv p line ms fs = .ok (ms', fs', ss?)) :
    ∀ f ∈ fs'.fs, FndOK P f := by
  unfold elemStore at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hfs2 : ∀ (mw : UInt8), ∀ f ∈ (if exactSh (.one a) then (nanStore fs v (c.home p)).stamp mw
      else { (nanStore fs v (c.home p)).stamp mw with mw := ((nanStore fs v (c.home p)).stamp mw).mw + 1 }).fs,
      FndOK P f := by
    intro mw
    cases exactSh (.one a) with
    | true => simp only [↓reduceIte]; apply stamp_fndOK hR; rw [nanStore_fs]; exact hfs
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; apply stamp_fndOK hR; rw [nanStore_fs]; exact hfs
  cases p with
  | ptr as q =>
    dsimp only at h
    split at h
    · cases h
    · cases hsa : sharedAcc c q (c.cd.size ety) with
      | none =>
        rw [hsa] at h; dsimp only at h
        cases hc : convAll c.annotated ft line _ with
        | error e => rw [hc] at h; cases h
        | ok pre =>
          rw [hc] at h; dsimp only at h
          cases ha : accessFnd ft.g.t.ctx "oob-write" line ft.sh.path a q (c.cd.size ety) with
          | error e => rw [ha] at h; cases h
          | ok x =>
            rw [ha] at h; cases h
            exact FndOK.of_array_append (hfs2 _) (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha))
      | some i =>
        rw [hsa] at h; dsimp only at h
        split at h
        · cases hc : convAll c.annotated ft line _ with
          | error e => rw [hc] at h; cases h
          | ok pre =>
            rw [hc] at h; dsimp only at h
            cases ha : constWriteFnd ft.g.t.ctx line ft.sh.path a q (c.cd.size ety) with
            | error e => rw [ha] at h; cases h
            | ok x =>
              rw [ha] at h; cases h
              exact FndOK.of_array_append (hfs2 _) (FndOK.of_array_push (convAll_fndOK hR hc) (constWriteFnd_fndOK hR ha))
        · cases hc : convAll c.annotated ft line _ _ _ _ with
          | error e => rw [hc] at h; cases h
          | ok new =>
            rw [hc] at h; dsimp only at h
            cases hlt : ltree c.env.layout 64 ety 0 with
            | none => rw [hlt] at h; cases h
            | some lt =>
              rw [hlt] at h; dsimp only at h
              cases hc' : convAll c.annotated ft line _ (some q.alloc) with
              | error e => rw [hc'] at h; cases h
              | ok new' =>
                rw [hc'] at h; dsimp only at h
                split at h
                · cases h
                  have hnew1 : ∀ f ∈ (if c.cd.size ety > 1 && (q.off.toNat + i.abase) % c.cd.size ety != 0 then
                      new.push (misFnd c.env.layout ft.g.t.ctx line ft.sh.path a ety q.alloc q.off (c.cd.size ety) i.abase (c.cd.size ety))
                    else new), FndOK P f := by
                    split
                    · exact FndOK.of_array_push (convAll_fndOK hR hc) (misFnd_fndOK hR)
                    · exact convAll_fndOK hR hc
                  have hnew2 : ∀ (note : String), ∀ f ∈ new'.map (fun (x : Fnd) => { x with note }), FndOK P f := by
                    intro note f hf
                    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
                    intro hru hd
                    have hrule := convAll_rule_ok hc' x hx hru hd
                    exact hR.rule _ hru hd hrule
                  exact FndOK.of_array_append (hfs2 _) (FndOK.of_array_append hnew1 (hnew2 _))
                · cases h
  | _ => cases h

theorem elemPrivLoad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft ft' : FT} {a : Sh}
    {ety : Ty} {p : Val} {line : Nat} {ms : MemShs} {fs fs' : Acc} {v : Val} {shd : Shd}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemPrivLoad c ft a ety p line ms fs = .ok (ft', fs', v, shd)) :
    (∀ f ∈ fs'.fs, FndOK P f) ∧ ft'.pendAt = ft.pendAt := by
  unfold elemPrivLoad at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases p with
  | ptr as q =>
    cases as with
    | succ _ => cases h
    | zero =>
      cases hnan : nanLoad c.env.layout fs ety (c.home (Val.ptr 0 q)) with
      | true => simp only [hnan, ↓reduceIte] at h; cases h
      | false =>
        simp only [hnan, Bool.false_eq_true, ↓reduceIte] at h
        cases hal : ft.allocas.get? q.alloc with
        | none => rw [hal] at h; cases h
        | some al =>
          rw [hal] at h; dsimp only at h
          split at h
          · cases h
          · cases hz : c.zero ety with
            | error _ => rw [hz] at h; cases h
            | ok z =>
              rw [hz] at h; dsimp only at h
              cases hld : c.ops.load ft.g.pm ety (.ptr 0 q) none with
              | ok val =>
                rw [hld] at h; dsimp only at h
                cases hc : convAll c.annotated ft line _ _ _ _ with
                | error _ => rw [hc] at h; cases h
                | ok new =>
                  rw [hc] at h; cases h
                  have hnew : ∀ f ∈ (if c.cd.size ety > 1 && q.off % ↑(c.cd.size ety) != 0 then
                      new.push { misFnd c.env.layout ft.g.t.ctx line ft.sh.path a ety q.alloc q.off (c.cd.size ety) 0 (c.cd.size ety) with
                                 allocaLine := some al,
                                 allocaSize := ((ft.g.pm.mem.get? (q.alloc - ft.g.pm.base + firstId)).map (·.size)).getD 0 }
                    else new), FndOK P f := by
                    split
                    · apply FndOK.of_array_push (convAll_fndOK hR hc)
                      exact FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule])
                    · exact convAll_fndOK hR hc
                  have hrt : (if fs.rt then fs else { fs with rt := readsTainted ms q.alloc q.off (c.cd.size ety) }).fs = fs.fs := by
                    split <;> rfl
                  refine ⟨?_, ?_⟩
                  · rw [hrt]; exact FndOK.of_array_append hfs hnew
                  · exact noteOrigin_pendAt ft line _ true
              | error flt =>
                rw [hld] at h
                cases flt with
                | oob id off msz size w =>
                  cases w with
                  | true => cases h
                  | false =>
                    dsimp only at h
                    cases hc : convAll c.annotated ft line _ with
                    | error _ => rw [hc] at h; cases h
                    | ok pre =>
                      rw [hc] at h; cases h
                      exact ⟨FndOK.of_array_append hfs (FndOK.of_array_push (convAll_fndOK hR hc)
                        (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))), rfl⟩
                | dead id w =>
                  cases w with
                  | true => cases h
                  | false =>
                    dsimp only at h
                    split at h
                    · cases h
                    · cases h
                      exact ⟨FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])), rfl⟩
                | _ => cases h
  | _ => cases h

theorem elemPrivStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {a : Sh}
    {aop : Opnd} {ety : Ty} {v : Val} {sv : Shd} {p : Val} {pm pm' : Concrete.Priv} {line : Nat}
    {ms ms' : MemShs} {fs fs' : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemPrivStore c ft a aop ety v sv p pm line ms fs = .ok (pm', ms', fs')) :
    ∀ f ∈ fs'.fs, FndOK P f := by
  unfold elemPrivStore at h
  dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hfs2 : ∀ (mw : UInt8), ∀ f ∈ (if exactSh (.one a) then (nanStore fs v (c.home p)).stamp mw
      else { (nanStore fs v (c.home p)).stamp mw with mw := ((nanStore fs v (c.home p)).stamp mw).mw + 1 }).fs,
      FndOK P f := by
    intro mw
    cases exactSh (.one a) with
    | true => simp only [↓reduceIte]; apply stamp_fndOK hR; rw [nanStore_fs]; exact hfs
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; apply stamp_fndOK hR; rw [nanStore_fs]; exact hfs
  cases p with
  | ptr as q =>
    cases as with
    | succ _ => cases h
    | zero =>
      simp only [Nat.zero_eq] at h
      cases hal : ft.allocas.get? q.alloc with
      | none => rw [hal] at h; cases h
      | some al =>
        rw [hal] at h; dsimp only at h
        split at h
        · cases h
        · cases hst : c.ops.store pm ety v (.ptr 0 q) none with
          | ok pm1 =>
            rw [hst] at h; dsimp only at h
            cases hc : convAll c.annotated ft line _ _ _ _ with
            | error _ => rw [hc] at h; cases h
            | ok new =>
              rw [hc] at h; dsimp only at h
              cases hlt : ltree c.env.layout 64 ety 0 with
              | none => rw [hlt] at h; cases h
              | some lt =>
                rw [hlt] at h; cases h
                have hnew : ∀ f ∈ (if c.cd.size ety > 1 && q.off % ↑(c.cd.size ety) != 0 then
                    new.push { misFnd c.env.layout ft.g.t.ctx line ft.sh.path a ety q.alloc q.off (c.cd.size ety) 0 (c.cd.size ety) with
                               allocaLine := some al,
                               allocaSize := ((pm'.mem.get? (q.alloc - pm'.base + firstId)).map (·.size)).getD 0 }
                  else new), FndOK P f := by
                  split
                  · apply FndOK.of_array_push (convAll_fndOK hR hc)
                    exact FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule])
                  · exact convAll_fndOK hR hc
                exact FndOK.of_array_append (hfs2 _) hnew
          | error flt =>
            rw [hst] at h
            cases flt with
            | oob id off msz size w =>
              cases w with
              | false => cases h
              | true =>
                dsimp only at h
                cases hc : convAll c.annotated ft line _ with
                | error _ => rw [hc] at h; cases h
                | ok pre =>
                  rw [hc] at h; cases h
                  exact FndOK.of_array_append (hfs2 _) (FndOK.of_array_push (convAll_fndOK hR hc)
                    (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
            | dead id w =>
              cases w with
              | false => cases h
              | true =>
                dsimp only at h
                have hdead : ∀ (b : Bool) (ms1 : MemShs) (fs1 : Acc) (x : Fnd),
                    (∀ f ∈ fs1.fs, FndOK P f) → FndOK P x →
                    (if b then Except.error s!"stopped at a fault (line {line}): {faultText (.dead id true)}"
                     else Except.ok (pm, ms1, { fs1 with fs := fs1.fs.push x })) = .ok (pm', ms', fs') →
                    ∀ f ∈ fs'.fs, FndOK P f := by
                  intro b ms1 fs1 x hfs1 hx heq
                  cases b with
                  | true => cases heq
                  | false => cases heq; exact FndOK.of_array_push hfs1 hx
                exact hdead _ _ _ _ (hfs2 _) (FndOK.of_rule hR rfl (by simp [isFinderDefRule])) h
            | _ => cases h
  | _ => cases h

/-! ## `fnext` helpers and `fnextFuel` soundness (discharging `hfnext`) -/

/-- Outcome invariant of a `Res` returned by `fnext` / `fnextFuel`. -/
def ResOK (P : Fnd → Prop) (res : Res) : Prop :=
  (∀ f ∈ res.acc.fs, FndOK P f) ∧ YieldOK P res.y

theorem fail_resOK {P : Fnd → Prop} {why : String} {ms : MemShs} {fs : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) : ResOK P (fail why ms fs) :=
  ⟨hfs, PendAtOK.default_ok⟩

theorem ite_resOK {P : Fnd → Prop} {c : Prop} [Decidable c] {x y : Res}
    (ht : c → ResOK P x) (hf : ¬ c → ResOK P y) : ResOK P (if c then x else y) := by
  by_cases h : c <;> simp [h, ht, hf]

theorem fault_resOK {P : Fnd → Prop} {f : Fault} {line : Nat} {ft ft0 : FT} {ms : MemShs} {fs : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (hft : PendAtOK P ft) :
    ResOK P ⟨.fault f line ft, ms, fs, ft0⟩ := ⟨hfs, hft⟩

theorem fence_resOK {P : Fnd → Prop} {fl : Nat} {o : IR.Ordering} {sc : Nat} {ft ft0 : FT}
    {ms : MemShs} {fs : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (hft : PendAtOK P ft) :
    ResOK P ⟨.fence fl o sc ft, ms, fs, ft0⟩ := ⟨hfs, hft⟩

theorem done_resOK {P : Fnd → Prop} {ft ft0 : FT} {ms : MemShs} {fs : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (hft : PendAtOK P ft) :
    ResOK P ⟨.done ft, ms, fs, ft0⟩ := ⟨hfs, hft⟩

theorem except_resOK {P : Fnd → Prop} {ε α : Type} {e : Except ε α}
    {ok : α → Res} {err : ε → Res} :
    (∀ a, e = .ok a → ResOK P (ok a)) →
    (∀ er, e = .error er → ResOK P (err er)) →
    ResOK P (match e with | .ok a => ok a | .error er => err er) := by
  intro hok herr; cases e with | ok a => exact hok a rfl | error er => exact herr er rfl

theorem except_resOK_err {P : Fnd → Prop} {ε α : Type} {e : Except ε α}
    {err : ε → Res} {ok : α → Res} :
    (∀ er, e = .error er → ResOK P (err er)) →
    (∀ a, e = .ok a → ResOK P (ok a)) →
    ResOK P (match e with | .error er => err er | .ok a => ok a) := by
  intro herr hok; cases e with | error er => exact herr er rfl | ok a => exact hok a rfl

theorem option_resOK {P : Fnd → Prop} {α : Type} {o : Option α}
    {s : α → Res} {n : Res} :
    (∀ a, o = some a → ResOK P (s a)) →
    (o = none → ResOK P n) →
    ResOK P (match o with | some a => s a | none => n) := by
  intro hs hn; cases o with | some a => exact hs a rfl | none => exact hn rfl

theorem lift_yieldOK {P : Fnd → Prop} {ft : FT} (hft : PendAtOK P ft)
    (y : Yield (GroupEval.Th Concrete.Priv) Mem) :
    YieldOK P (lift ft y) := by
  cases y with
  | load l n line s k =>
    exact ⟨hft, fun ft' bs hft' => hft'⟩
  | atomic l n u o sc line s k =>
    refine ⟨hft, fun ft' bs hft' => ?_⟩
    intro p hp
    unfold cont' cont at hp
    dsimp only at hp
    cases hpa : ft'.pendAt with
    | none => simp [hpa] at hp
    | some p0 =>
      simp only [hpa, Option.some.injEq] at hp
      subst hp
      exact hft' p0 hpa
  | coll site prio co args s k =>
    exact ⟨hft, fun ft' o hft' => hft'⟩
  | _ => exact hft

theorem fnextRequest_resOK {P : Fnd → Prop} {c : Cfg}
    {nextF : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    {ft : FT} {e : ThreadEvent} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextRequest c nextF ft e ms fs) := by
  unfold fnextRequest
  cases GroupEval.request (M := Mem) c.ops c.cd ft.g e with
  | inr th => exact hnext { ft with g := th } ms fs hft hfs
  | inl y =>
    cases y with
    | coll site prio co args s k =>
      refine ⟨hfs, hft, fun ft' out hft' => ?_⟩
      dsimp only
      split <;> exact hft'
    | load l n line s k => exact ⟨hfs, lift_yieldOK hft (.load l n line s k)⟩
    | store l b line s => exact ⟨hfs, lift_yieldOK hft (.store l b line s)⟩
    | atomic l n u o sc line s k => exact ⟨hfs, lift_yieldOK hft (.atomic l n u o sc line s k)⟩
    | fence fl o sc s => exact ⟨hfs, lift_yieldOK hft (.fence fl o sc s)⟩
    | barrier site prio fl s => exact ⟨hfs, lift_yieldOK hft (.barrier site prio fl s)⟩
    | spin l v line s => exact ⟨hfs, lift_yieldOK hft (.spin l v line s)⟩
    | done s => exact ⟨hfs, lift_yieldOK hft (.done s)⟩
    | fault f line s => exact ⟨hfs, lift_yieldOK hft (.fault f line s)⟩

theorem atomicDone_pres {P : Fnd → Prop} {ft : FT} {p : PendAt} {w : Option ByteArray}
    {ms : MemShs} {fs : Acc}
    (hp : ∀ f ∈ p.fnds, FndOK P f) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    PendAtOK P (atomicDone ft p w ms fs).1 ∧ ∀ f ∈ (atomicDone ft p w ms fs).2.2.fs, FndOK P f := by
  unfold atomicDone
  dsimp only
  refine ⟨PendAtOK.of_none rfl, ?_⟩
  cases w with
  | none => exact hfs
  | some nb =>
    dsimp only
    cases p.fk with
    | none => exact FndOK.of_array_append hfs hp
    | some _ => dsimp only; split <;> exact FndOK.of_array_append hfs hp

theorem tensorGo_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {ins : PI}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (tensorGo c ft ins ms fs) := by
  unfold tensorGo
  cases ins.op with
  | ext name rty opnds =>
    dsimp only
    apply ite_resOK (fun _ => fail_resOK hfs); intro _
    apply ite_resOK (fun _ => fail_resOK hfs); intro _
    apply ite_resOK (fun _ => fence_resOK (ft := { ft with tens := true }) hfs hft); intro _
    apply ite_resOK (fun _ => fault_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
    apply ite_resOK (fun _ => fault_resOK hfs hft); intro _
    apply ite_resOK (fun _ => fault_resOK hfs hft); intro _
    cases prioAt c ft.g.t ins.line with
    | none => exact fail_resOK hfs
    | some _ => exact ⟨hfs, hft, fun ft' _ hft' => hft'⟩
  | _ => exact fail_resOK hfs

theorem fnextFaulted_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {f : Fault} {line : Nat} {acc divs : Array Monitor.Finding}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextFaulted c go ft ins f line acc divs ms fs) := by
  unfold fnextFaulted
  have hskip : ∀ ft' v sh, PendAtOK P ft' → PendAtOK P (skip ft' ins v sh) :=
    fun ft' v sh h => PendAtOK.of_eq (skip_pendAt ft' ins v sh) h
  cases f with
  | oob id off n size w =>
    cases ins.op <;> dsimp only
    all_goals first
      | exact fail_resOK hfs
      | (cases ft.allocas.get? id with
         | none => exact fail_resOK hfs
         | some al =>
           cases acc[0]? with
           | none => exact fail_resOK hfs
           | some a =>
             dsimp only
             apply ite_resOK (fun _ => fail_resOK hfs); intro _
             apply ite_resOK (fun _ => fail_resOK hfs); intro _
             apply ite_resOK
             · intro _; exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
             · intro _
               cases c.zero _ with
               | ok _ => exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
               | error _ => exact fail_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))))
  | divByZero | divOverflow =>
    cases ins.op with
    | ibin _ _ ty a b =>
      cases ty with
      | int w =>
        dsimp only
        apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases hc : convAll c.annotated ft line divs with
        | error _ => exact fail_resOK hfs
        | ok xs =>
          apply hgo _ ms _ (hskip ft _ _ hft)
          apply FndOK.of_array_append hfs
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Array.mem_map.mp hx
          intro hru hd
          have hhd := (Bool.and_eq_true _ _).mp hd
          have hrule := convAll_rule_ok hc y hy hru hhd.1
          exact hR.rule _ hru hd hrule
      | _ => exact fail_resOK hfs
    | _ => exact fail_resOK hfs
  | dead id w =>
    cases ins.op <;> dsimp only
    all_goals first
      | exact fail_resOK hfs
      | (cases ft.allocas.get? id with
         | none => exact fail_resOK hfs
         | some al =>
           cases fetch ft.g.t.regs _ with
           | ptr as q =>
             cases as with
             | succ _ => exact fail_resOK hfs
             | zero =>
               apply ite_resOK (fun _ => fail_resOK hfs); intro _
               apply ite_resOK
               · intro _; exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
               · intro _
                 cases c.zero _ with
                 | ok _ => exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
                 | error _ => exact fail_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
           | _ => exact fail_resOK hfs)
  | unreachable =>
    cases ins.op <;> exact done_resOK hfs hft
  | nullDeref w =>
    cases w with
    | true => cases ins.op <;> exact fail_resOK hfs
    | false =>
      cases ins.op with
      | ext name _ args =>
        dsimp only
        apply ite_resOK (fun _ => done_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
        apply ite_resOK (fun _ => done_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
        exact fail_resOK hfs
      | _ => exact fail_resOK hfs
  | poisonUse w =>
    cases ins.op with
    | ext _ _ args =>
      dsimp only
      apply ite_resOK
      · intro _
        exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (memcpyOverlapFnd_fndOK hR))
      · intro _; exact fail_resOK hfs
    | _ => exact fail_resOK hfs
  | unsupported w =>
    cases ins.op with
    | load ty a _ =>
      dsimp only
      apply ite_resOK
      · intro _
        split
        · split
          · split
            · split
              · exact hgo _ ms _ (hskip ft _ _ hft) hfs
              · exact fail_resOK hfs
            · exact fail_resOK hfs
          · exact fail_resOK hfs
        · exact fail_resOK hfs
      · intro _; exact fail_resOK hfs
    | ext name _ _ =>
      dsimp only
      apply ite_resOK (fun _ => done_resOK hfs hft); intro _
      apply ite_resOK (fun _ => fault_resOK hfs hft) (fun _ => fail_resOK hfs)
    | _ => exact fail_resOK hfs
  | _ => cases ins.op <;> exact fail_resOK hfs

theorem fnextLoad_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {ptr : Val} {al : Option Nat} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextLoad c nextF go ft ins ty ptr al line ms fs) := by
  unfold fnextLoad
  cases ptr with
  | ptr as q =>
    dsimp only
    cases hraw : rawAcc c ft.g.t.ctx false line ft.sh.path
        (match ins.op with | .load _ x _ => (shOf ft.sh.regs x).summary | _ => { lvl := .both })
        q (c.cd.size ty)
    rotate_left
    rename_i r; cases r
    · rename_i x
      dsimp only
      cases c.zero ty with
      | ok z => exact hgo _ ms _ (hft.setDst_ok.answer_ok) (FndOK.of_array_push hfs (rawAcc_fndOK hraw))
      | error _ => exact fail_resOK hfs
    all_goals
      dsimp only
      cases hnull : nullFnd? ft.g.t.ctx "oob-read" line ft.sh.path _ _ (c.cd.size ty) with
      | some x =>
        dsimp only
        cases c.zero ty with
        | ok z => exact hgo _ ms _ (hft.setDst_ok.answer_ok) (FndOK.of_array_push hfs (unboundFnd_fndOK (nullFnd_fndOK hR hnull)))
        | error _ => exact fail_resOK hfs
      | none =>
        dsimp only
        apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases sharedAcc c _ (c.cd.size ty) with
        | none =>
          dsimp only
          cases hc : convAll c.annotated ft line _ with
          | error _ => exact fail_resOK hfs
          | ok pre =>
            cases ha : accessFnd ft.g.t.ctx "oob-read" line ft.sh.path _ _ (c.cd.size ty) with
            | error _ => exact fail_resOK hfs
            | ok x =>
              dsimp only
              cases c.zero ty with
              | ok z =>
                exact hgo _ ms _ (hft.setDst_ok.answer_ok)
                  (FndOK.of_array_append hfs (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha)))
              | error _ => exact fail_resOK hfs
        | some i =>
          dsimp only
          cases hc : convAll c.annotated ft line _ none _ (some (_, c.cd.size ty)) with
          | error _ => exact fail_resOK hfs
          | ok new =>
            dsimp only
            apply fnextRequest_resOK hnext
            · exact PendAtOK.of_eq (by rw [setDst_pendAt]; exact noteOrigin_pendAt _ _ _ true) hft
            · apply FndOK.of_array_append
              · have hrt_ok : ∀ (fsa : Acc) (alloc : Nat) (off : Int),
                    (∀ f ∈ fsa.fs, FndOK P f) →
                    ∀ f ∈ (if fsa.rt then fsa else { fsa with rt := readsTainted ms alloc off (c.cd.size ty) }).fs, FndOK P f := by
                  intro fsa alloc off hfa
                  cases fsa.rt <;> simpa using hfa
                apply hrt_ok
                cases c.dx <;> cases al <;> exact hfs
              · cases al with
                | none => exact convAll_fndOK hR hc
                | some al =>
                  dsimp only
                  have hmis : ∀ (b : Bool) (a : Sh) (q1 : Ptr),
                      ∀ f ∈ (if b then new.push (misFnd c.env.layout ft.g.t.ctx line ft.sh.path a ty q1.alloc q1.off (c.cd.size ty) i.abase al) else new), FndOK P f := by
                    intro b a q1
                    cases b with
                    | true => exact FndOK.of_array_push (convAll_fndOK hR hc) (misFnd_fndOK hR)
                    | false => exact convAll_fndOK hR hc
                  exact hmis _ _ _
  | _ => exact fail_resOK hfs

theorem fnextStore_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {v ptr : Val} {al : Option Nat} {line : Nat}
    {ms : MemShs} {fs : Acc} {mf? : Option MFn}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextStore c nextF go ft ins ty v ptr al line ms fs mf?) := by
  unfold fnextStore
  have hfs_init : ∀ (p : Val),
      let pa := ft.sh.path
      let (_, po) := match ins.op with | .store _ x po _ => (x, po) | _ => (Opnd.const unset, Opnd.const unset)
      let a := (shOf ft.sh.regs po).summary
      let pair := match mf? with
        | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs pa po a ms
        | none => (taintEverything ms, 2)
      let fs1 := (nanStore fs v (c.home p)).stamp pair.2
      let fs2 := if exactSh (.one a) || fs1.lvl == 0 then fs1 else { fs1 with mw := fs1.mw + 1 }
      ∀ f ∈ fs2.fs, FndOK P f := by
    intro p
    dsimp only
    have h1 : ∀ (l : UInt8), ∀ f ∈ ((nanStore fs v (c.home p)).stamp l).fs, FndOK P f := by
      intro l; apply stamp_fndOK hR; rw [nanStore_fs]; exact hfs
    cases exactSh (.one (shOf ft.sh.regs (match ins.op with | .store _ x po _ => (x, po) | _ => (Opnd.const unset, Opnd.const unset)).2).summary) ||
      ((nanStore fs v (c.home p)).stamp (match mf? with | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs ft.sh.path (match ins.op with | .store _ x po _ => (x, po) | _ => (Opnd.const unset, Opnd.const unset)).2 (shOf ft.sh.regs (match ins.op with | .store _ x po _ => (x, po) | _ => (Opnd.const unset, Opnd.const unset)).2).summary ms | none => (taintEverything ms, 2)).2).lvl == 0 <;>
      simpa using h1 _
  cases ptr with
  | ptr as q =>
    dsimp only
    have hfs2 := hfs_init (.ptr as q)
    dsimp only at hfs2
    cases hraw : rawAcc c ft.g.t.ctx true line ft.sh.path
        (shOf ft.sh.regs (match ins.op with | .store _ x p _ => (x, p) | _ => (Opnd.const unset, Opnd.const unset)).2).summary
        q (c.cd.size ty)
    rotate_left
    rename_i r; cases r
    · rename_i x
      dsimp only
      exact hgo _ _ _ hft.answer_ok (FndOK.of_array_push hfs2 (rawAcc_fndOK hraw))
    all_goals
      dsimp only
      cases hnull : nullFnd? ft.g.t.ctx "oob-write" line ft.sh.path _ _ (c.cd.size ty) with
      | some x =>
        dsimp only
        exact hgo _ _ _ hft.answer_ok (FndOK.of_array_push hfs2 (unboundFnd_fndOK (nullFnd_fndOK hR hnull)))
      | none =>
        dsimp only
        apply ite_resOK (fun _ => fail_resOK hfs2); intro _
        cases sharedAcc c _ (c.cd.size ty) with
        | none =>
          dsimp only
          cases hc : convAll c.annotated ft line _ with
          | error _ => exact fail_resOK hfs2
          | ok pre =>
            cases ha : accessFnd ft.g.t.ctx "oob-write" line ft.sh.path _ _ (c.cd.size ty) with
            | error _ => exact fail_resOK hfs2
            | ok x =>
              exact hgo _ _ _ hft.answer_ok (FndOK.of_array_append hfs2 (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha)))
        | some i =>
          dsimp only
          apply ite_resOK
          · intro _
            cases hc : convAll c.annotated ft line _ with
            | error _ => exact fail_resOK hfs2
            | ok pre =>
              cases ha : constWriteFnd ft.g.t.ctx line ft.sh.path _ _ (c.cd.size ty) with
              | error _ => exact fail_resOK hfs2
              | ok x =>
                exact hgo _ _ _ hft.answer_ok (FndOK.of_array_append hfs2 (FndOK.of_array_push (convAll_fndOK hR hc) (constWriteFnd_fndOK hR ha)))
          · intro _
            cases hc : convAll c.annotated ft line _ none _ (some (_, c.cd.size ty)) with
            | error _ => exact fail_resOK hfs2
            | ok new =>
              dsimp only
              cases hc' : convAll c.annotated ft line _ (some _) with
              | error _ => exact fail_resOK hfs2
              | ok new' =>
                dsimp only
                apply fnextRequest_resOK hnext (by exact hft)
                apply FndOK.of_array_append hfs2
                apply FndOK.of_array_append
                · cases al with
                  | none => exact convAll_fndOK hR hc
                  | some al =>
                    dsimp only
                    split
                    · exact FndOK.of_array_push (convAll_fndOK hR hc) (misFnd_fndOK hR)
                    · exact convAll_fndOK hR hc
                · intro f hf
                  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
                  intro hru hd
                  have hrule := convAll_rule_ok hc' x hx hru hd
                  exact hR.rule _ hru hd hrule
  | _ => exact fail_resOK (hfs_init _)

theorem nanCopy_fs (fs : Acc) (ins : PI) (args : Array Val) :
    (nanCopy fs ins args).fs = fs.fs := by
  unfold nanCopy
  cases ins.op <;> try rfl
  cases args[0]? <;> try rfl
  case some v0 =>
    cases v0 <;> try rfl
    cases args[1]? <;> try rfl
    case some v1 =>
      cases v1 <;> try rfl
      dsimp only; split <;> rfl

theorem texBranch_fs {c : Cfg} {ft : FT} {ins : PI} {mw : Nat} {ms ms' : MemShs} {fs fs' : Acc}
    (h : texBranch c ft ins mw ms fs = .ok (ms', fs')) : fs'.fs = fs.fs := by
  unfold texBranch at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases hfn : c.mp.fns[ft.g.t.fn]? with
    | none => rw [hfn] at h; cases h
    | some mfo =>
      rw [hfn] at h
      cases mfo with
      | none => cases h
      | some mf =>
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hat : Texture.atBranch c.env c.ops c.prog c.tex mf ft.g.t ft.g.pm ft.sh ins fs.tex ms with
        | error _ => rw [hat] at h; cases h
        | ok res => rw [hat] at h; cases h; rfl

theorem narrow_pendAt (code : Array PI) (ft : FT) (ins : PI) :
    (narrow code ft ins).pendAt = ft.pendAt := by
  unfold narrow
  repeat' (first | rfl | dsimp only | split)

theorem fnextAtomic_ptr_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {op : AtomicOp} {ty : Ty} {as : Nat} {q : Ptr} {vals : Array Val}
    {line : Nat} {ms : MemShs} {fs : Acc}
    {pa : Path} {a sv sc : Sh} {aout : Array Monitor.Finding} {taint writes isCoh : Bool}
    {airOp : String} {cO eO : Option Opnd} {cohTy ret : Option Ty} {fk : Option FKind}
    {w n cohScope : Nat} {leaf : LTree}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (
      if (c.view q.alloc).isSome then fail s!"atomic on a view of an MTLBuffer at line {line}" ms fs else
      match sharedAcc c q (max n 1), ms.get? q.alloc with
      | none, some _ =>
        let add32 := n == 4 && fk.isNone && match op with
          | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global"
          | _ => false
        let ft := if add32 then { ft with lastAdd := none } else ft
        match ret, eO, accessFnd ft.g.t.ctx (if writes then "oob-write" else "oob-read") line pa a q n with
        | some rt, none, .ok x =>
          let fs := { fs with fs := fs.fs.push x }
          if rt matches .void then go (answer ft none) ms fs
          else match c.zero rt with
            | .ok z => go (answer (setDst ft taintedSh) (some z)) ms fs
            | .error _ => fail "zero value" ms fs
        | some rt@(.int _), some _, .ok x | some rt@(.float _), some _, .ok x =>
          match vals[0]?, c.zero rt with
          | some (Val.ptr 0 e), .ok z =>
            match ms.get? e.alloc, c.ops.load ft.g.pm rt (.ptr 0 e) none with
            | some (ec, _), .ok ev =>
              let okExp := (ft.g.pm.base ≤ e.alloc && e.alloc < ft.g.pm.base + Concrete.privMax) &&
                !(e.off < 0) && !(e.off.toNat + n > ec.size) &&
                (loadSh ec e.alloc e.off.toNat line leaf).summary.bad.isNone
              if !okExp then
                fail s!"compare-exchange's expected value at line {line}" ms fs else
              let fs := { fs with fs := fs.fs.push x }
              let fs := if fs.rt then fs else { fs with rt := readsTainted ms e.alloc e.off n }
              if (match ev with | .int _ v => v == 0 | .flt _ v => v == 0 | _ => false) then go (answer (setDst ft taintedSh) (some z)) ms fs else
              match c.ops.store ft.g.pm rt z (.ptr 0 e) none with
              | .ok pm =>
                let ms := ms.modify e.alloc fun (ec, esp) =>
                  (storeSh (writeSh ft.sh.path taintedSh) e.off.toNat ec leaf, esp)
                go (answer (setDst { ft with g := { ft.g with pm } } taintedSh) (some z)) ms fs
              | .error _ => fail s!"compare-exchange's expected value at line {line}" ms fs
            | _, _ => fail s!"compare-exchange's expected value at line {line}" ms fs
          | _, _ => fail s!"atomic out of bounds at line {line}" ms fs
        | _, _, _ => fail s!"atomic out of bounds at line {line}" ms fs
      | none, _ | _, none => fail s!"atomic out of bounds at line {line}" ms fs
      | some i, some (cell, _) =>
        if !c.inInit && writes && i.space == 2 then
          match ret, constWriteFnd ft.g.t.ctx line pa a q n with
          | some rt, .ok x =>
            let fs := { fs with fs := fs.fs.push x }
            if rt matches .void then go (answer ft none) ms fs
            else match c.zero rt with
              | .ok z => go (answer (setDst ft taintedSh) (some z)) ms fs
              | .error _ => fail "zero value" ms fs
          | _, _ => fail s!"atomic write to constant memory at line {line}" ms fs
        else
        let l : Loc := ⟨i.space, q.alloc, q.off.toNat⟩
        let add32 := match op with
          | .air name => airOp == "add" && fk.isNone && w == 32 && (name.splitOn ".")[2]? == some "global"
          | _ => false
        let (ft, fs) := if !add32 then (ft, fs) else
          let last := ft.lastAdd
          let ft := { ft with lastAdd := some (l, line) }
          match last with
          | some (l0, line0) =>
            if !(l0.alloc == l.alloc && l0.off + 4 == l.off) || (l0.off + i.abase) % 8 != 0
                || i.space != 1 then (ft, fs) else
            let key := (l.alloc, l0.off)
            let me := (ft.g.t.ctx.tg, ft.g.t.ctx.lid)
            let seen := (fs.emu64.get? key).getD #[]
            if seen.contains me then (ft, fs) else
            let seen := seen.push me
            let fs := { fs with emu64 := fs.emu64.insert key seen }
            if seen.size != 2 then (ft, fs) else
            let f : Fnd := { kind := "atomic64-emulation", line, tg := me.1, lid := me.2,
                             rule := "", definite := false, other := some seen[0]!,
                             alloc := some l.alloc, offset := l0.off, bytes := 8, lowLine := line0 }
            (ft, { fs with fs := fs.fs.push f })
          | none => (ft, fs)
        let exp : Except String (Option (Nat × Nat × Sh)) := match eO, vals[0]? with
          | none, _ => .ok none
          | some _, some (Val.ptr _ e) => match ms.get? e.alloc with
            | some (ec, esp) =>
              if e.off < 0 || e.off.toNat + n > ec.size || esp == 1 || esp == 2 then
                .error s!"compare-exchange's expected value at line {line}"
              else
                let es := (loadSh ec e.alloc e.off.toNat line leaf).summary
                if es.bad.isSome then .error s!"compare-exchange of a poison-like value at line {line}"
                else .ok (some (e.alloc, e.off.toNat, es))
            | none => .error s!"compare-exchange's expected value at line {line}"
          | _, _ => .error s!"compare-exchange's expected value at line {line}"
        match exp with
        | .error why => fail why ms fs
        | .ok exp =>
        let rt (a : Nat) (o : Int) (fs : Acc) := if fs.rt then fs else { fs with rt := readsTainted ms a o n }
        let fs := match exp with
          | some (a, o, _) => rt a o fs
          | none => fs
        let fs := rt q.alloc q.off fs
        match convAll c.annotated ft line aout (gep := gepOf a) with
        | .error why => fail why ms fs
        | .ok gfs =>
        let fs := { fs with fs := fs.fs ++ gfs }
        let misTy := cohTy.getD (.int w)
        let fs := if n > 1 && (q.off.toNat + i.abase) % n != 0 then
            { fs with fs := fs.fs.push (misFnd c.env.layout ft.g.t.ctx line pa a misTy q.alloc q.off n i.abase n) }
          else fs
        let osh := (loadSh cell q.alloc q.off.toNat line leaf).summary
        let ft := noteOrigin ft line (.one osh) false
        let nv := match exp with
          | some (_, _, es) => CollSh.comb sv es
          | none => if cO.isSome then CollSh.comb sv sc else sv
        let storeOnly := airOp == "store"
        let ns := if storeOnly then nv else CollSh.comb nv osh
        let ns := if taint then ns.raise else ns
        let rep := if (i.space == 1 || i.space == 2) && ns.bad.isSome then
            reportable (c.env.extent? q.alloc) i.space q.off n (.one ns) leaf else none
        let (out, ns, note) := match rep with
          | some (s, unknown) =>
            let f := (Finding.use? line pa s .store).map fun (f : Monitor.Finding) =>
              if unknown then f.weaken else f
            ((match f with | some f => #[f] | none => #[]), ({ lvl := .both } : Sh),
             if unknown then "; SUSPECT: the destination tensor's extent is unknown, so the value may land in allocator slack only" else "")
          | none => (#[], ns, "")
        match convAll c.annotated ft line out (some q.alloc) with
        | .error why => fail why ms fs
        | .ok fnds =>
        let sem : RaceDet.Sem := match ins.op with
          | .atomicrmw _ o .. => (llvmOrd o, 3, 3, true)
          | .cmpxchg o .. => (llvmOrd o, 3, 3, true)
          | .sync _ _ as _ =>
            if isCoh then (0, cohScope, 0, false)
            else match airOp with
              | "load" => airSem as 1 2 3
              | "cmpxchg" => airSem as 3 5 6
              | _ => airSem as 2 3 4
          | _ => (4, 1, 0, true)
        let p : PendAt := { alloc := q.alloc, off := q.off.toNat, n, space := i.space, osh, ns,
                            fnds := fnds.map fun (f : Fnd) => { f with note }, storeOnly,
                            dst := ft.g.t.pending, fk, back := exp.map fun (a, o, _) => (a, o),
                            taint, sem,
                            cmpTaint := (cO.isSome || exp.isSome) && !(exactSh (.one osh) &&
                              exactSh (.one ((exp.map (·.2.2)).getD sc))) }
        fnextRequest c nextF { ft with pendAt := some p, rtaint := false, plain := false } (.atomic op ty (.ptr as q) vals line) ms fs) := by
  apply ite_resOK (fun _ => fail_resOK hfs); intro _
  cases sharedAcc c q (max n 1) with
  | none =>
    cases ms.get? q.alloc with
    | none => exact fail_resOK hfs
    | some _ =>
      dsimp only
      have hft1 : ∀ (b : Bool), PendAtOK P (if b then { ft with lastAdd := none } else ft) := by
        intro b; cases b <;> exact hft
      cases ret with
      | none => exact fail_resOK hfs
      | some rt =>
        cases eO with
        | none =>
          cases ha : accessFnd _ (if writes then "oob-write" else "oob-read") line pa a q n with
          | error _ => exact fail_resOK hfs
          | ok x =>
            have hfsx := FndOK.of_array_push hfs (accessFnd_fndOK hR ha)
            dsimp only
            apply ite_resOK (fun _ => hgo _ ms _ (hft1 _).answer_ok hfsx); intro _
            cases c.zero rt with
            | ok _ => exact hgo _ ms _ ((hft1 _).setDst_ok.answer_ok) hfsx
            | error _ => exact fail_resOK hfsx
        | some _ =>
          have hcmpx : ∀ (rt' : Ty),
              ResOK P (match accessFnd (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).g.t.ctx (if writes then "oob-write" else "oob-read") line pa a q n with
                | .ok x =>
                  match vals[0]?, c.zero rt' with
                  | some (Val.ptr 0 e), .ok z =>
                    match ms.get? e.alloc, c.ops.load (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).g.pm rt' (.ptr 0 e) none with
                    | some (ec, _), .ok ev =>
                      let okExp := ((if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).g.pm.base ≤ e.alloc && e.alloc < (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).g.pm.base + Concrete.privMax) &&
                        !(e.off < 0) && !(e.off.toNat + n > ec.size) &&
                        (loadSh ec e.alloc e.off.toNat line leaf).summary.bad.isNone
                      if !okExp then
                        fail s!"compare-exchange's expected value at line {line}" ms fs else
                      let fs1 := { fs with fs := fs.fs.push x }
                      let fs2 := if fs1.rt then fs1 else { fs1 with rt := readsTainted ms e.alloc e.off n }
                      if (match ev with | .int _ v => v == 0 | .flt _ v => v == 0 | _ => false) then go (answer (setDst (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft) taintedSh) (some z)) ms fs2 else
                      match c.ops.store (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).g.pm rt' z (.ptr 0 e) none with
                      | .ok pm =>
                        let ms' := ms.modify e.alloc fun (ec, esp) =>
                          (storeSh (writeSh (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).sh.path taintedSh) e.off.toNat ec leaf, esp)
                        go (answer (setDst { (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft) with g := { (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) then { ft with lastAdd := none } else ft).g with pm } } taintedSh) (some z)) ms' fs2
                      | .error _ => fail s!"compare-exchange's expected value at line {line}" ms fs2
                    | _, _ => fail s!"compare-exchange's expected value at line {line}" ms fs
                  | _, _ => fail s!"atomic out of bounds at line {line}" ms fs
                | .error _ => fail s!"atomic out of bounds at line {line}" ms fs) := by
            intro rt'
            cases ha : accessFnd _ (if writes then "oob-write" else "oob-read") line pa a q n with
            | error _ => exact fail_resOK hfs
            | ok x =>
              have hfsx0 := FndOK.of_array_push hfs (accessFnd_fndOK hR ha)
              cases vals[0]? with
              | none => exact fail_resOK hfs
              | some v0 =>
                cases v0 with
                | ptr as0 e =>
                  cases as0 with
                  | succ _ => exact fail_resOK hfs
                  | zero =>
                    simp only [Nat.zero_eq]
                    cases c.zero rt' with
                    | error _ => exact fail_resOK hfs
                    | ok z =>
                      simp only []
                      cases ms.get? e.alloc with
                      | none => exact fail_resOK hfs
                      | some pce =>
                        rcases pce with ⟨ec, esp⟩
                        cases c.ops.load _ rt' (.ptr 0 e) none with
                        | error _ => exact fail_resOK hfs
                        | ok ev =>
                          apply ite_resOK (fun _ => fail_resOK hfs); intro _
                          have hfsx : ∀ f ∈ (if fs.rt then { fs with fs := fs.fs.push x } else { fs with fs := fs.fs.push x, rt := readsTainted ms e.alloc e.off n }).fs, FndOK P f := by
                            cases fs.rt <;> exact hfsx0
                          apply ite_resOK (fun _ => hgo _ ms _ ((hft1 _).setDst_ok.answer_ok) hfsx); intro _
                          cases c.ops.store _ rt' z (.ptr 0 e) none with
                          | ok pm => exact hgo _ _ _ (PendAtOK.of_eq (by rw [answer_pendAt, setDst_pendAt]) (hft1 _)) hfsx
                          | error _ => exact fail_resOK hfsx
                | _ => exact fail_resOK hfs
          cases rt with
          | int w' => exact hcmpx (.int w')
          | float k' => exact hcmpx (.float k')
          | _ => exact fail_resOK hfs
  | some i =>
    cases ms.get? q.alloc with
    | none => exact fail_resOK hfs
    | some pcell =>
      rcases pcell with ⟨cell, sp⟩
      dsimp only
      apply ite_resOK
      · intro _
        cases ret with
        | none => exact fail_resOK hfs
        | some rt =>
          cases hc : constWriteFnd ft.g.t.ctx line pa a q n with
          | error _ => exact fail_resOK hfs
          | ok x =>
            have hfsx := FndOK.of_array_push hfs (constWriteFnd_fndOK hR hc)
            dsimp only
            apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfsx); intro _
            cases c.zero rt with
            | ok _ => exact hgo _ ms _ (hft.setDst_ok.answer_ok) hfsx
            | error _ => exact fail_resOK hfsx
      · intro _
        have hpair2 : ∀ (add32 : Bool),
            let l : Loc := ⟨i.space, q.alloc, q.off.toNat⟩
            let pair := if !add32 then (ft, fs) else
              let last := ft.lastAdd
              let ft := { ft with lastAdd := some (l, line) }
              match last with
              | some (l0, line0) =>
                if !(l0.alloc == l.alloc && l0.off + 4 == l.off) || (l0.off + i.abase) % 8 != 0
                    || i.space != 1 then (ft, fs) else
                let key := (l.alloc, l0.off)
                let me := (ft.g.t.ctx.tg, ft.g.t.ctx.lid)
                let seen := (fs.emu64.get? key).getD #[]
                if seen.contains me then (ft, fs) else
                let seen := seen.push me
                let fs := { fs with emu64 := fs.emu64.insert key seen }
                if seen.size != 2 then (ft, fs) else
                let f : Fnd := { kind := "atomic64-emulation", line, tg := me.1, lid := me.2,
                                 rule := "", definite := false, other := some seen[0]!,
                                 alloc := some l.alloc, offset := l0.off, bytes := 8, lowLine := line0 }
                (ft, { fs with fs := fs.fs.push f })
              | none => (ft, fs)
            PendAtOK P pair.1 ∧ ∀ f ∈ pair.2.fs, FndOK P f := by
          intro add32
          cases add32 with
          | false => exact ⟨hft, hfs⟩
          | true =>
            dsimp only
            cases ft.lastAdd with
            | none => exact ⟨hft, hfs⟩
            | some ll =>
              dsimp only
              have h3 : ∀ (b1 b2 b3 : Bool) (ft' : FT) (fs1 fs2 : Acc) (f : Fnd),
                  PendAtOK P ft' → (∀ x ∈ fs1.fs, FndOK P x) → fs2.fs = fs1.fs → f.definite = false →
                  let r := if b1 then (ft', fs1) else if b2 then (ft', fs1) else if b3 then (ft', fs2) else (ft', { fs2 with fs := fs2.fs.push f })
                  PendAtOK P r.1 ∧ ∀ x ∈ r.2.fs, FndOK P x := by
                intro b1 b2 b3 ft' fs1 fs2 f hft' hfs1 hfs2 hdef
                cases b1 with
                | true => exact ⟨hft', hfs1⟩
                | false =>
                  cases b2 with
                  | true => exact ⟨hft', hfs1⟩
                  | false =>
                    cases b3 with
                    | true => exact ⟨hft', fun x hx => by simp only [Bool.false_eq_true, ↓reduceIte] at hx; rw [hfs2] at hx; exact hfs1 x hx⟩
                    | false => exact ⟨hft', fun x hx => by simp only [Bool.false_eq_true, ↓reduceIte] at hx; rw [hfs2] at hx; exact FndOK.of_array_push hfs1 (FndOK.of_suspect hdef) x hx⟩
              exact h3 _ _ _ _ _ _ _ hft hfs rfl rfl
        have htail : ∀ (ft2 : FT) (fs2 : Acc) (expRes : Except String (Option (Nat × Nat × Sh))),
            PendAtOK P ft2 → (∀ f ∈ fs2.fs, FndOK P f) →
            ResOK P (
              match expRes with
              | .error why => fail why ms fs2
              | .ok exp =>
              let fs3 := match exp with
                | some (a, o, _) => if fs2.rt then fs2 else { fs2 with rt := readsTainted ms a o n }
                | none => fs2
              let fs4 := if fs3.rt then fs3 else { fs3 with rt := readsTainted ms q.alloc q.off n }
              match convAll c.annotated ft2 line aout (gep := gepOf a) with
              | .error why => fail why ms fs4
              | .ok gfs =>
              let fs5 := { fs4 with fs := fs4.fs ++ gfs }
              let misTy := cohTy.getD (.int w)
              let fs6 := if n > 1 && (q.off.toNat + i.abase) % n != 0 then
                  { fs5 with fs := fs5.fs.push (misFnd c.env.layout ft2.g.t.ctx line pa a misTy q.alloc q.off n i.abase n) }
                else fs5
              let osh := (loadSh cell q.alloc q.off.toNat line leaf).summary
              let ft3 := noteOrigin ft2 line (.one osh) false
              let nv := match exp with
                | some (_, _, es) => CollSh.comb sv es
                | none => if cO.isSome then CollSh.comb sv sc else sv
              let storeOnly := airOp == "store"
              let ns := if storeOnly then nv else CollSh.comb nv osh
              let ns := if taint then ns.raise else ns
              let rep := if (i.space == 1 || i.space == 2) && ns.bad.isSome then
                  reportable (c.env.extent? q.alloc) i.space q.off n (.one ns) leaf else none
              let (out, ns, note) := match rep with
                | some (s, unknown) =>
                  let f := (Finding.use? line pa s .store).map fun (f : Monitor.Finding) =>
                    if unknown then f.weaken else f
                  ((match f with | some f => #[f] | none => #[]), ({ lvl := .both } : Sh),
                   if unknown then "; SUSPECT: the destination tensor's extent is unknown, so the value may land in allocator slack only" else "")
                | none => (#[], ns, "")
              match convAll c.annotated ft3 line out (some q.alloc) with
              | .error why => fail why ms fs6
              | .ok fnds =>
              let sem : RaceDet.Sem := match ins.op with
                | .atomicrmw _ o .. => (llvmOrd o, 3, 3, true)
                | .cmpxchg o .. => (llvmOrd o, 3, 3, true)
                | .sync _ _ as _ =>
                  if isCoh then (0, cohScope, 0, false)
                  else match airOp with
                    | "load" => airSem as 1 2 3
                    | "cmpxchg" => airSem as 3 5 6
                    | _ => airSem as 2 3 4
                | _ => (4, 1, 0, true)
              let p : PendAt := { alloc := q.alloc, off := q.off.toNat, n, space := i.space, osh, ns,
                                  fnds := fnds.map fun (f : Fnd) => { f with note }, storeOnly,
                                  dst := ft3.g.t.pending, fk, back := exp.map fun (a, o, _) => (a, o),
                                  taint, sem,
                                  cmpTaint := (cO.isSome || exp.isSome) && !(exactSh (.one osh) &&
                                    exactSh (.one ((exp.map (·.2.2)).getD sc))) }
              fnextRequest c nextF { ft3 with pendAt := some p, rtaint := false, plain := false } (.atomic op ty (.ptr as q) vals line) ms fs6) := by
          intro ft2 fs2 expRes hft2 hfs2
          cases expRes with
          | error _ => exact fail_resOK hfs2
          | ok exp =>
            dsimp only
            have hrt_step : ∀ (fsa : Acc) (al : Nat) (of : Int), (∀ f ∈ fsa.fs, FndOK P f) →
                ∀ f ∈ (if fsa.rt then fsa else { fsa with rt := readsTainted ms al of n }).fs, FndOK P f := by
              intro fsa al of hfa; cases fsa.rt <;> exact hfa
            have hrt2 : ∀ f ∈ (let fs3 := match exp with
                | some (a, o, _) => if fs2.rt then fs2 else { fs2 with rt := readsTainted ms a o n }
                | none => fs2
                if fs3.rt then fs3 else { fs3 with rt := readsTainted ms q.alloc q.off n }).fs, FndOK P f := by
              apply hrt_step
              cases exp with
              | none => exact hfs2
              | some pao => exact hrt_step fs2 pao.1 pao.2.1 hfs2
            cases hc1 : convAll c.annotated ft2 line aout (gep := gepOf a) with
            | error _ => exact fail_resOK hrt2
            | ok gfs =>
              dsimp only
              have hfs3 : ∀ (fs4 : Acc), (∀ f ∈ fs4.fs, FndOK P f) →
                  ∀ f ∈ (if n > 1 && (q.off.toNat + i.abase) % n != 0 then
                    { fs4 with fs := (fs4.fs ++ gfs).push (misFnd c.env.layout ft2.g.t.ctx line pa a (cohTy.getD (.int w)) q.alloc q.off n i.abase n) }
                  else { fs4 with fs := fs4.fs ++ gfs }).fs, FndOK P f := by
                intro fs4 hfs4
                cases (n > 1 && (q.off.toNat + i.abase) % n != 0) with
                | true => exact FndOK.of_array_push (FndOK.of_array_append hfs4 (convAll_fndOK hR hc1)) (misFnd_fndOK hR)
                | false => exact FndOK.of_array_append hfs4 (convAll_fndOK hR hc1)
              have hfs3' := hfs3 _ hrt2
              cases hc2 : convAll c.annotated _ line _ (some q.alloc) with
              | error _ => exact fail_resOK hfs3'
              | ok fnds =>
                apply fnextRequest_resOK hnext _ hfs3'
                intro p hp
                simp only [Option.some.injEq] at hp
                subst hp
                intro f hf
                obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
                intro hru hd
                exact hR.rule _ hru hd (convAll_rule_ok hc2 x hx hru hd)
        exact htail _ _ _ (hpair2 _).1 (hpair2 _).2

theorem fnextAtomic_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {op : AtomicOp} {ty : Ty} {ptr : Val} {vals : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextAtomic c nextF go ft ins op ty ptr vals line ms fs) := by
  unfold fnextAtomic
  apply ite_resOK (fun _ => fail_resOK hfs); intro _
  have hpair : ∀ (b : Bool) (pO : Opnd) (a : Sh),
      ∀ f ∈ (if b then (ms, fs) else
        let (ms, mw) := match (c.mp.fns[ft.g.t.fn]?).getD none with
          | some mf => addrTaint c.env mf ft.g.t.regs ft.sh.regs ft.sh.path pO a ms
          | none => (taintEverything ms, 2)
        (ms, { fs with mw := fs.mw + 1 }.stamp mw)).2.fs, FndOK P f := by
    intro b pO a
    cases b with
    | true => exact hfs
    | false => exact stamp_fndOK hR hfs
  apply ite_resOK (fun _ => fail_resOK (hpair _ _ _)); intro _
  cases ptr with
  | ptr as q => exact fnextAtomic_ptr_resOK hR hnext hgo hft (hpair _ _ _)
  | _ => exact fail_resOK (hpair _ _ _)

theorem fnextTexCall_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {name : String} {ty : Ty} {args : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextTexCall c go ft ins name ty args line ms fs) := by
  unfold fnextTexCall
  dsimp only
  cases Texture.call c.tex fs.tex ms name (c.env.layout.resolve ty) args _ ft.sh.path.high _ ft.g.t.ctx.tidx ft.g.t.ctx.tg ft.g.t.ctx.lid line with
  | error _ => exact fail_resOK hfs
  | ok o =>
    dsimp only
    cases hm : o.fnds.mapM (texFnd c.annotated ft line) with
    | error _ => exact fail_resOK hfs
    | ok new =>
      have hnew : ∀ f ∈ new, FndOK P f := by
        intro f hf
        obtain ⟨tf, _, htf⟩ := mem_array_mapM_except hm f hf
        exact texFnd_fndOK hR htf
      have hfs' : ∀ f ∈ fs.fs ++ new, FndOK P f := FndOK.of_array_append hfs hnew
      cases o.ans with
      | now v s => exact hgo _ o.ms _ (hft.setDst_ok.answer_ok) hfs'
      | texel l n k =>
        refine ⟨hfs', hft, fun ft' bs hft' => ?_⟩
        dsimp only
        cases k bs with
        | ok vs => exact PendAtOK.of_eq (setDst_pendAt ft' vs.2) hft'
        | error _ => exact hft'
      | write l bs => exact ⟨hfs', hft⟩
      | rmw l n upd =>
        refine ⟨hfs', hft, fun ft' bs hft' => ?_⟩
        dsimp only
        cases upd bs with
        | ok res => exact PendAtOK.of_eq (setDst_pendAt { ft' with quiet := true } res.2.2) hft'
        | error _ => exact hft'

theorem fnextMatLoad_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {args : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextMatLoad c nextF ft ins ty args line ms fs) := by
  unfold fnextMatLoad
  dsimp only
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases ty with
  | vec n ety =>
    dsimp only
    cases matAddrs ft (c.cd.size ety) _ args 0 with
    | error _ => exact fail_resOK hfs
    | ok ma =>
      rcases ma with ⟨a, p0, p1⟩
      dsimp only
      cases hel0 : elemLoad c ft a ety p0 line ms fs with
      | error _ => exact fail_resOK hfs
      | ok r0 =>
        rcases r0 with ⟨ft0, fs0, s0, l0⟩
        obtain ⟨hfs0, hpa0⟩ := elemLoad_fndOK hR hfs hel0
        dsimp only
        cases hel1 : elemLoad c ft0 a ety p1 line ms fs0 with
        | error _ => exact fail_resOK hfs
        | ok r1 =>
          rcases r1 with ⟨ft1, fs1, s1, l1⟩
          obtain ⟨hfs1, hpa1⟩ := elemLoad_fndOK hR hfs0 hel1
          dsimp only
          cases c.zero ety with
          | error _ => exact fail_resOK hfs
          | ok z =>
            have hft1 : PendAtOK P ft1 := by intro p hp; rw [hpa1, hpa0] at hp; exact hft p hp
            exact hnext _ ms fs1 hft1.setDst_ok hfs1
  | _ => exact fail_resOK hfs

theorem fnextMatStore_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {args : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextMatStore c go ft ins args line ms fs) := by
  unfold fnextMatStore
  dsimp only
  split
  · next ft' ms' fs' ss hres =>
    have hpres : PendAtOK P ft' ∧ ∀ f ∈ fs'.fs, FndOK P f := by
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres
      cases h0 : args.getD 0 default with
      | vec es =>
        rw [h0] at hres; dsimp only at hres
        cases h1 : es[0]?.bind Group.leafTy with
        | none => rw [h1] at hres; cases hres
        | some ety =>
          rw [h1] at hres; dsimp only at hres
          cases hma : matAddrs ft (c.cd.size ety) _ args 1 with
          | error _ => rw [hma] at hres; cases hres
          | ok ma =>
            rw [hma] at hres; rcases ma with ⟨a, p0, p1⟩; dsimp only at hres
            cases hes0 : elemStore c _ a _ ety (es.getD 0 default) _ p0 line ms fs with
            | error _ => rw [hes0] at hres; cases hres
            | ok r0 =>
              rw [hes0] at hres; rcases r0 with ⟨ms0, fs0, w0⟩; dsimp only at hres
              have hfs0 := elemStore_fndOK hR hfs hes0
              cases hes1 : elemStore c _ a _ ety (es.getD 1 default) _ p1 line ms0 fs0 with
              | error _ => rw [hes1] at hres; cases hres
              | ok r1 =>
                rw [hes1] at hres; rcases r1 with ⟨ms1, fs1, w1⟩
                cases hres
                exact ⟨hft, elemStore_fndOK hR hfs0 hes1⟩
      | _ => rw [h0] at hres; cases hres
    cases GroupEval.storesY (M := Mem) ft'.g line ss with
    | inl y => exact ⟨hpres.2, lift_yieldOK hpres.1 y⟩
    | inr th => exact hgo _ ms' fs' hpres.1 hpres.2
  · next _ _ => exact fail_resOK hfs

theorem fnextCall_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {e : ThreadEvent} {args : Array Val} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextCall c nextF go ft ins e args ms fs) := by
  unfold fnextCall
  cases e with
  | call name ty _ line =>
    apply ite_resOK (fun _ => fault_resOK hfs hft); intro _
    apply ite_resOK (fun _ => fnextMatLoad_resOK hR hnext hft hfs); intro _
    apply ite_resOK (fun _ => fnextMatStore_resOK hR hgo hft hfs); intro _
    apply ite_resOK (fun _ => fnextTexCall_resOK hR hgo hft hfs); intro _
    apply ite_resOK (fun _ => by
      apply ite_resOK (fun _ => done_resOK hfs hft); intro _
      exact fail_resOK hfs); intro _
    apply ite_resOK (fun _ => by
      apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfs); intro _
      exact fail_resOK hfs); intro _
    apply ite_resOK (fun _ => by
      cases Raytracing.checkNoCustomIft c.rtHandles name args with
      | error _ => exact fail_resOK hfs
      | ok _ =>
        dsimp only
        apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfs); intro _
        cases c.zero ty with
        | ok _ => exact hgo _ ms _ (hft.setDst_ok.answer_ok) hfs
        | error _ => exact fail_resOK hfs); intro _
    apply ite_resOK (fun _ => by
      cases (args[0]? : Option Val) with
      | some v0 =>
        cases v0 with
        | ptr _ q =>
          dsimp only
          cases c.fcDefined.get? q.alloc with
          | some _ => exact hgo _ ms _ (hft.setDst_ok.answer_ok) hfs
          | none => exact fail_resOK hfs
        | _ => exact fail_resOK hfs
      | none => exact fail_resOK hfs); intro _
    apply ite_resOK
    · intro _
      cases args.getD 1 default with
      | ptr _ q =>
        apply ite_resOK
        · intro _
          cases hfnd : (if (!c.inInit && match sharedAcc c q (if isFrexp name then frexpStoreBytes (args.getD 0 default) else sincosStoreBytes (args.getD 0 default)) with | some i => i.space == 2 | none => false)
              then constWriteFnd ft.g.t.ctx line ft.sh.path (shOf ft.sh.regs ((match ins.op with | .ext _ _ as => as | _ => #[]).getD 1 (.const unset))).summary q (if isFrexp name then frexpStoreBytes (args.getD 0 default) else sincosStoreBytes (args.getD 0 default))
              else accessFnd ft.g.t.ctx "oob-write" line ft.sh.path (shOf ft.sh.regs ((match ins.op with | .ext _ _ as => as | _ => #[]).getD 1 (.const unset))).summary q (if isFrexp name then frexpStoreBytes (args.getD 0 default) else sincosStoreBytes (args.getD 0 default))) with
          | error _ => exact fail_resOK hfs
          | ok x =>
            have hx' : FndOK P x := by
              by_cases hc : ((!c.inInit && match sharedAcc c q (if isFrexp name then frexpStoreBytes (args.getD 0 default) else sincosStoreBytes (args.getD 0 default)) with | some i => i.space == 2 | none => false) = true)
              · simp only [hc, ↓reduceIte] at hfnd; exact constWriteFnd_fndOK hR hfnd
              · simp only [hc] at hfnd; exact accessFnd_fndOK hR hfnd
            have hret : ∀ (rsh : Shd) (rv : Except String Val),
                ResOK P (match rv with
                  | .error why => fail why ms fs
                  | .ok rv => go (answer (setDst ft rsh) (some rv)) ms { fs with fs := fs.fs.push x }) := by
              intro rsh rv; cases rv with
              | error _ => exact fail_resOK hfs
              | ok _ => exact hgo _ ms _ (hft.setDst_ok.answer_ok) (FndOK.of_array_push hfs hx')
            exact hret _ _
        · intro _
          cases memWrites c ft ins args ms true with
          | error _ => exact fail_resOK hfs
          | ok ms' => exact fnextRequest_resOK hnext hft.setDst_ok (by rw [nanCopy_fs]; exact hfs)
      | _ => exact fail_resOK hfs
    · intro _
      apply ite_resOK
      · intro _
        cases args[0]? with
        | some v0 =>
          cases v0 with
          | ptr _ q =>
            cases GroupEval.natArg args[2]? with
            | some n =>
              dsimp only
              cases hc : constWriteFnd ft.g.t.ctx line ft.sh.path _ q n with
              | error _ => exact fail_resOK hfs
              | ok x => exact hgo _ ms _ hft.answer_ok (FndOK.of_array_push hfs (constWriteFnd_fndOK hR hc))
            | none => exact fail_resOK hfs
          | _ => exact fail_resOK hfs
        | none => exact fail_resOK hfs
      · intro _
        apply ite_resOK
        · intro _
          exact hgo _ ms _ hft.answer_ok (FndOK.of_array_push hfs (memcpyOverlapFnd_fndOK hR))
        · intro _
          cases memWrites c ft ins args ms true with
          | error _ => exact fail_resOK hfs
          | ok ms' => exact fnextRequest_resOK hnext hft (by rw [nanCopy_fs]; exact hfs)
  | _ => exact fnextRequest_resOK hnext hft hfs

theorem fnextPrivMat_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {name : String} {ty : Ty} {opnds : Array Opnd}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextPrivMat c go ft ins name ty opnds ms fs) := by
  unfold fnextPrivMat
  have hskip : ∀ ft' v sh, PendAtOK P ft' → PendAtOK P (skip ft' ins v sh) :=
    fun ft' v sh h => PendAtOK.of_eq (skip_pendAt ft' ins v sh) h
  dsimp only
  split
  · next ft' ms' fs' hres =>
    have hpres : PendAtOK P ft' ∧ ∀ f ∈ fs'.fs, FndOK P f := by
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres
      cases hsub : hasSub name "_load" with
      | true =>
        simp only [hsub, ↓reduceIte] at hres
        cases hty : c.env.layout.resolve ty with
        | vec n ety =>
          rw [hty] at hres; dsimp only at hres
          cases hma : matAddrs ft _ opnds _ 0 with
          | error _ => rw [hma] at hres; cases hres
          | ok ma =>
            rw [hma] at hres; rcases ma with ⟨a, p0, p1⟩; dsimp only at hres
            cases hel0 : elemPrivLoad c ft a _ p0 ins.line ms fs with
            | error _ => rw [hel0] at hres; cases hres
            | ok r0 =>
              rw [hel0] at hres; rcases r0 with ⟨ft0, fs0, v0, s0⟩; dsimp only at hres
              obtain ⟨hfs0, hpa0⟩ := elemPrivLoad_fndOK hR hfs hel0
              cases hel1 : elemPrivLoad c ft0 a _ p1 ins.line ms fs0 with
              | error _ => rw [hel1] at hres; cases hres
              | ok r1 =>
                rw [hel1] at hres; rcases r1 with ⟨ft1, fs1, v1, s1⟩
                obtain ⟨hfs1, hpa1⟩ := elemPrivLoad_fndOK hR hfs0 hel1
                cases hres
                have hft1 : PendAtOK P ft1 := by intro p hp; rw [hpa1, hpa0] at hp; exact hft p hp
                exact ⟨by intro p hp; rw [skip_pendAt] at hp; exact hft1 p hp, hfs1⟩
        | _ => rw [hty] at hres; cases hres
      | false =>
        simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hres
        cases h0 : (opnds.map (fetch ft.g.t.regs)).getD 0 default with
        | vec es =>
          rw [h0] at hres; dsimp only at hres
          cases h1 : es[0]?.bind Group.leafTy with
          | none => rw [h1] at hres; cases hres
          | some ety =>
            rw [h1] at hres; dsimp only at hres
            cases hma : matAddrs ft (c.cd.size ety) opnds _ 1 with
            | error _ => rw [hma] at hres; cases hres
            | ok ma =>
              rw [hma] at hres; rcases ma with ⟨a, p0, p1⟩; dsimp only at hres
              cases hes0 : elemPrivStore c ft a _ ety (es.getD 0 default) _ p0 ft.g.pm ins.line ms fs with
              | error _ => rw [hes0] at hres; cases hres
              | ok r0 =>
                rw [hes0] at hres; rcases r0 with ⟨pm0, ms0, fs0⟩; dsimp only at hres
                have hfs0 := elemPrivStore_fndOK hR hfs hes0
                cases hes1 : elemPrivStore c ft a _ ety (es.getD 1 default) _ p1 pm0 ins.line ms0 fs0 with
                | error _ => rw [hes1] at hres; cases hres
                | ok r1 =>
                  rw [hes1] at hres; rcases r1 with ⟨pm1, ms1, fs1⟩
                  cases hres
                  exact ⟨by intro p hp; rw [skip_pendAt] at hp; exact hft p hp, elemPrivStore_fndOK hR hfs0 hes1⟩
        | _ => rw [h0] at hres; cases hres
    exact hgo ft' ms' fs' hpres.1 hpres.2
  · next _ _ => exact fail_resOK hfs

theorem fnextGoTail_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {o : Eval.Out Concrete.Priv Unit} {sh' : TSh} {acc divs : Array Monitor.Finding}
    {ms : MemShs} {fs : Acc} {tracked : Bool} {proof : Option Proof}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoTail c nextF go ft ins o sh' acc divs ms fs tracked proof) := by
  unfold fnextGoTail
  have hmain : ∀ (ft1 : FT), PendAtOK P ft1 →
      ResOK P (if spunOut ft1.g.stepCap ins.op o then
        let ft := match o with
          | .next t' pm _ | .stop _ t' pm _ => { ft1 with g := { ft1.g with t := t', pm }, sh := sh' }
        ⟨.fault .budget ins.line ft, ms, fs, ft⟩
      else match o with
      | .next t' pm _ =>
        let fs := match ins.op with
          | .load ty a (some al) | .store ty _ a (some al) => match fetch t'.regs a with
            | .ptr 0 q =>
              if al > 1 && q.off % al != 0 then
                let size := ((pm.mem.get? (q.alloc - pm.base + firstId)).map Alloc.size).getD 0
                let f := misFnd c.env.layout t'.ctx ins.line sh'.path (shOf sh'.regs a).summary ty
                  q.alloc q.off (c.cd.size ty) 0 al
                let f := { f with allocaLine := ft1.allocas.get? q.alloc, allocaSize := size }
                { fs with fs := fs.fs.push f }
              else fs
            | _ => fs
          | _ => fs
        match ins.op with
        | .store _ v a _ =>
          go { ft1 with g := { ft1.g with t := t', pm }, sh := sh' } ms (nanStore fs (fetch t'.regs v) (fetch t'.regs a))
        | .ext name _ as =>
          if name == "airlean.indirect_call" then
            go { ft1 with g := { ft1.g with t := t', pm }, sh := sh' } ms fs
          else
          let assumeFalse := name.startsWith "llvm.assume" &&
            (as[0]?.map (fetch t'.regs) matches some (.int _ 0)) &&
            (as[0]?.map fun x => (shOf sh'.regs x).summary.bad.isNone).getD false
          let fs := if !assumeFalse then fs else
            { fs with fs := fs.fs.push { kind := "undef-use", line := ins.line, tg := t'.ctx.tg,
                                         lid := t'.ctx.lid, rule := "", definite := false } }
          let ft := { ft1 with g := { ft1.g with t := t', pm }, sh := sh' }
          let args := as.map (fetch t'.regs)
          let fs := if !isOverlappingMemcpy c name args then fs else
            let sa (i : Nat) : Sh := (shOf sh'.regs (as.getD i (.const unset))).summary
            { fs with fs := fs.fs.push (memcpyOverlapFnd t'.ctx ins.line sh'.path (sa 0) (sa 1) (sa 2)) }
          match memWrites c ft ins args ms false with
          | .ok ms => go ft ms (nanCopy fs ins args)
          | .error why => fail why ms fs
        | .load ty a _ =>
          let fs := if fs.rt then fs else match fetch t'.regs a with
            | .ptr _ q => { fs with rt := readsTainted ms q.alloc q.off (c.cd.size ty) }
            | _ => { fs with rt := true }
          let ft := { ft1 with g := { ft1.g with t := t', pm }, sh := sh' }
          go (noteOrigin ft ins.line (sh'.regs.getD ins.dst .exact)) ms fs
        | .ibin .. | .cast .. =>
          let ft := { ft1 with g := { ft1.g with t := t', pm }, sh := sh' }
          go (if ft.partRead && !c.ptrLines.contains ins.line then narrow (insFn c t').code ft ins else ft) ms fs
        | .alloca .. =>
          let ft := match t'.regs[ins.dst]? with
            | some (.ptr _ q) => { ft1 with allocas := ft1.allocas.insert q.alloc ins.line }
            | _ => ft1
          go { ft with g := { ft.g with t := t', pm }, sh := sh' } ms fs
        | _ => go { ft1 with g := { ft1.g with t := t', pm }, sh := sh' } ms fs
      | .stop e t' pm _ =>
        let ft := { ft1 with g := { ft1.g with t := t', pm }, sh := sh' }
        match e with
        | .fault f line => fnextFaulted c go ft ins f line acc divs ms fs
        | .done _ => ⟨.done ft, ms, fs, ft⟩
        | .load ty ptr al line => fnextLoad c nextF go ft ins ty ptr al line ms fs
        | .store ty v ptr al line => fnextStore c nextF go ft ins ty v ptr al line ms fs ((c.mp.fns[t'.fn]?).getD none)
        | .barrier simd args prio l =>
          let e := match ins.op with
            | .sync _ _ as _ =>
              if as[0]? matches some (Opnd.reg _) then .barrier simd (args.set! 0 (.int 32 3)) prio l else e
            | _ => e
          fnextRequest c nextF { ft with barTaint := sh'.path.high } e ms fs
        | .simd .. =>
          let args := match ins.op with
            | .sync _ _ as _ => as
            | _ => #[]
          let shs := args.map (shOf ft.sh.regs)
          fnextRequest c nextF { ft with collIn := if shs.all exactSh then #[] else shs } e ms fs
        | .atomic op ty ptr vals line => fnextAtomic c nextF go ft ins op ty ptr vals line ms fs
        | .call _ _ args _ => fnextCall c nextF go ft ins e args ms fs
        | .fence .. => fnextRequest c nextF { ft with fence := some (fenceSem ins.op) } e ms fs) := by
    intro ft1 hft1'
    apply ite_resOK
    · intro _; cases o <;> exact fault_resOK hfs hft1'
    · intro _
      cases o with
      | next t' pm _ =>
        have hmis_some : ∀ (ty : Ty) (a : Opnd) (al : Nat),
            ∀ f ∈ (match fetch t'.regs a with
              | .ptr 0 q =>
                if al > 1 && q.off % al != 0 then
                  let size := ((pm.mem.get? (q.alloc - pm.base + firstId)).map Alloc.size).getD 0
                  let f := misFnd c.env.layout t'.ctx ins.line sh'.path (shOf sh'.regs a).summary ty
                    q.alloc q.off (c.cd.size ty) 0 al
                  let f := { f with allocaLine := ft1.allocas.get? q.alloc, allocaSize := size }
                  { fs with fs := fs.fs.push f }
                else fs
              | _ => fs).fs, FndOK P f := by
          intro ty a al
          cases fetch t'.regs a with
          | ptr as q =>
            cases as with
            | succ _ => dsimp only; exact hfs
            | zero =>
              simp only [Nat.zero_eq]
              cases (al > 1 && q.off % ↑al != 0) with
              | true => simp only [↓reduceIte]; exact FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule]))
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hfs
          | _ => dsimp only; exact hfs
        cases ins.op with
        | store ty v a al =>
          cases al with
          | none => exact hgo _ ms _ hft1' (by rw [nanStore_fs]; exact hfs)
          | some al => exact hgo _ ms _ hft1' (by rw [nanStore_fs]; exact hmis_some ty a al)
        | ext name _ as =>
          dsimp only
          split
          · exact hgo _ ms fs hft1' hfs
          · have hfs7 : ∀ (b : Bool), ∀ f ∈ (if !b then fs
              else { fs with fs := fs.fs.push { kind := "undef-use", line := ins.line, tg := t'.ctx.tg,
                                                lid := t'.ctx.lid, rule := "", definite := false } }).fs, FndOK P f := by
              intro b; cases b with
              | false => exact hfs
              | true => exact FndOK.of_array_push hfs (FndOK.of_suspect rfl)
            have hfs8 : ∀ (fsa : Acc) (b : Bool), (∀ f ∈ fsa.fs, FndOK P f) →
                ∀ f ∈ (if !b then fsa else
                  let sa (i : Nat) : Sh := (shOf sh'.regs (as.getD i (.const unset))).summary
                  { fsa with fs := fsa.fs.push (memcpyOverlapFnd t'.ctx ins.line sh'.path (sa 0) (sa 1) (sa 2)) }).fs,
                FndOK P f := by
              intro fsa b hfa; cases b with
              | false => exact hfa
              | true => exact FndOK.of_array_push hfa (memcpyOverlapFnd_fndOK hR)
            cases memWrites c _ ins _ ms false with
            | ok ms' => exact hgo _ ms' _ hft1' (by rw [nanCopy_fs]; exact hfs8 _ _ (hfs7 _))
            | error _ => exact fail_resOK (hfs8 _ _ (hfs7 _))
        | load ty a al =>
          have hfs7 : ∀ (fsa : Acc), (∀ f ∈ fsa.fs, FndOK P f) →
              ∀ f ∈ (if fsa.rt then fsa else match fetch t'.regs a with
                | .ptr _ q => { fsa with rt := readsTainted ms q.alloc q.off (c.cd.size ty) }
                | _ => { fsa with rt := true }).fs, FndOK P f := by
            intro fsa hfa
            split
            · exact hfa
            · cases fetch t'.regs a <;> exact hfa
          cases al with
          | none => exact hgo _ ms _ (by intro p hp; rw [noteOrigin_pendAt] at hp; exact hft1' p hp) (hfs7 _ hfs)
          | some al => exact hgo _ ms _ (by intro p hp; rw [noteOrigin_pendAt] at hp; exact hft1' p hp) (hfs7 _ (hmis_some ty a al))
        | ibin _ _ _ _ _ =>
          exact hgo _ ms _ (by split; (intro p hp; rw [narrow_pendAt] at hp; exact hft1' p hp); exact hft1') hfs
        | cast _ _ _ _ _ _ =>
          exact hgo _ ms _ (by split; (intro p hp; rw [narrow_pendAt] at hp; exact hft1' p hp); exact hft1') hfs
        | alloca _ _ _ =>
          exact hgo _ ms _ (by cases t'.regs[ins.dst]? with | none => exact hft1' | some v => cases v <;> exact hft1') hfs
        | _ => exact hgo _ ms _ hft1' hfs
      | stop e t' pm _ =>
        cases e with
        | fault f line => exact fnextFaulted_resOK hR hgo hft1' hfs
        | done _ => exact done_resOK hfs hft1'
        | load ty ptr al line => exact fnextLoad_resOK hR hnext hgo hft1' hfs
        | store ty v ptr al line => exact fnextStore_resOK hR hnext hgo hft1' hfs
        | barrier _ _ _ _ => exact fnextRequest_resOK hnext hft1' hfs
        | simd _ _ _ _ => exact fnextRequest_resOK hnext hft1' hfs
        | atomic op ty ptr vals line => exact fnextAtomic_resOK hR hnext hgo hft1' hfs
        | call _ _ args _ => exact fnextCall_resOK hR hnext hgo hft1' hfs
        | fence _ _ _ => exact fnextRequest_resOK hnext hft1' hfs
  cases tracked with
  | false => exact hmain ft hft
  | true =>
    cases proof with
    | none => exact hmain { ft with proof := none } hft
    | some p =>
      cases o with
      | next t' pm a =>
        dsimp only
        cases hres : p.result.isSome with
        | true => simp only [↓reduceIte]; exact fault_resOK hfs hft
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) with
          | true => exact hgo _ ms fs hft hfs
          | false => exact hmain { ft with proof := some p } hft
      | stop e t' pm a =>
        dsimp only
        cases hres : p.result.isSome with
        | true => simp only [↓reduceIte]; exact fault_resOK hfs hft
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hmain { ft with proof := some p } hft

theorem fnextGoPost_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {high : Bool} {o : Eval.Out Concrete.Priv Unit} {sh' : TSh}
    {ivs' : Std.HashMap Nat SpecUlp.Interval} {ms : MemShs} {fs : Acc}
    {out : Array Monitor.Finding}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoPost c nextF go ft ins high o sh' ivs' ms fs out) := by
  unfold fnextGoPost
  have hft1 : PendAtOK P (match o with
      | .next t' pm _ | .stop _ t' pm _ => { ft with g := { ft.g with t := t', pm }, sh := sh', ivs := ivs' }) := by
    cases o <;> exact hft
  dsimp only
  split
  · exact fail_resOK hfs
  · next new hc =>
    have hnew : ∀ f ∈ new, FndOK P f := by
      split at hc
      · cases hc; intro _ hm; simp at hm
      · split at hc
        · cases hc; intro _ hm; simp at hm
        · exact convAll_fndOK hR hc
    have hfs5 : ∀ f ∈ fs.fs ++ new, FndOK P f := FndOK.of_array_append hfs hnew
    split
    · exact fail_resOK (fs := { fs with fs := fs.fs ++ new }) hfs5
    · exact fnextGoTail_resOK hR hnext hgo hft1 (fs := { fs with fs := fs.fs ++ new }) hfs5

theorem fnextGoStep_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {nanPriv : Option Bool} {mw : Nat} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoStep c nextF go ft ins nanPriv mw ms fs) := by
  unfold fnextGoStep
  have hfs2 : ∀ (o : Eval.Out Concrete.Priv Unit), ∀ f ∈ (let fs := if ins.op matches .ret .. then { fs with frees := fs.frees + ft.g.t.allocs.length } else fs
      match fs.tr with
      | some w =>
        if w.hit || !w.cur then fs else
        let reg := match o with
          | .next .. =>
            if ins.op matches .ret .. ||
                (match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false)
            then 0 else ins.dst
          | .stop e .. => match e with | .load .. | .atomic .. => ins.dst | _ => 0
        { fs with tr := some { w with pend := some (ins.line, reg, w.n0) } }
      | none => fs).fs, FndOK P f := by
    intro o
    have hret : (if ins.op matches .ret .. then { fs with frees := fs.frees + ft.g.t.allocs.length } else fs).fs = fs.fs := by
      split <;> rfl
    dsimp only
    cases htr : (if ins.op matches .ret .. then { fs with frees := fs.frees + ft.g.t.allocs.length } else fs).tr with
    | none => rw [hret]; exact hfs
    | some w => dsimp only; split <;> (rw [hret]; exact hfs)
  dsimp only
  split
  · exact fail_resOK (hfs2 _)
  · next cp _ =>
    apply fnextGoPost_resOK hR hnext hgo hft
    have hfs3 : ∀ (fsa : Acc) (l : UInt8) (o : Eval.Out Concrete.Priv Unit), (∀ f ∈ fsa.fs, FndOK P f) →
        ∀ f ∈ (let fsa := if l > fsa.lvl || fsa.stamped != fsa.fs.size then fsa.stamp l else fsa
               if mw == 0 || fsa.lvl == 0 || o matches .stop (.store ..) _ _ _ then fsa
               else { fsa with mw := fsa.mw + mw }).fs, FndOK P f := by
      intro fsa l o hfa
      have hst : ∀ f ∈ (if l > fsa.lvl || fsa.stamped != fsa.fs.size then fsa.stamp l else fsa).fs, FndOK P f := by
        cases (decide (l > fsa.lvl) || fsa.stamped != fsa.fs.size) with
        | true => exact stamp_fndOK hR hfa
        | false => exact hfa
      have hmw : ∀ (fsa' : Acc), (∀ f ∈ fsa'.fs, FndOK P f) →
          ∀ f ∈ (if mw == 0 || fsa'.lvl == 0 || o matches .stop (.store ..) _ _ _ then fsa'
                 else { fsa' with mw := fsa'.mw + mw }).fs, FndOK P f := by
        intro fsa' hfa'
        cases (mw == 0 || fsa'.lvl == 0 || o matches .stop (.store ..) _ _ _) <;> exact hfa'
      exact hmw _ hst
    suffices hpoi : ∀ (fsa : Acc), (∀ f ∈ fsa.fs, FndOK P f) →
        ∀ (o : Eval.Out Concrete.Priv Unit) (sh' : TSh),
          ∀ f ∈ (match o, ins.op with
            | .next t' pm a, .ibin .. | .next t' pm a, .cast .fptosi .. | .next t' pm a, .cast .fptoui ..
            | .next t' pm a, .ext .. =>
              let v := t'.regs.getD ins.dst default
              if !Finder.hasPoison v then (o, sh', fsa) else
              match pyBits c.ops t'.regs ins.op v with
              | some (x, msgs) =>
                let (s, ovf) := tagOvf ins.line msgs fsa.ovf (sh'.regs.getD ins.dst .exact)
                (.next { t' with regs := t'.regs.setIfInBounds ins.dst x } pm a,
                 { sh' with regs := sh'.regs.setIfInBounds ins.dst s }, { fsa with ovf })
              | none => (o, sh', fsa)
            | .next .., .load .. =>
              if nanPriv != some true then (o, sh', fsa) else
              (o, { sh' with regs := sh'.regs.modify ins.dst Shd.approx }, fsa)
            | .next t' pm a, .gep _ _ b _ _ =>
              match fetch t'.regs b, t'.regs.getD ins.dst default with
              | .ptr _ pb, .ptr as q =>
                if !gepFar pb q then (o, sh', fsa) else
                (.next { t' with regs := t'.regs.setIfInBounds ins.dst (.ptr as ⟨0, wild⟩) } pm a,
                 { sh' with regs := sh'.regs.setIfInBounds ins.dst (taintSh (sh'.regs.getD ins.dst .exact)) },
                 fsa)
              | _, _ => (o, sh', fsa)
            | _, _ => (o, sh', fsa)).2.2.fs, FndOK P f by
      exact hpoi _ (hfs3 _ _ _ (hfs2 _)) _ _
    intro fsa hfa o sh'
    split
    all_goals first
      | exact hfa
      | (dsimp only; split; exact hfa; cases pyBits _ _ _ _ <;> exact hfa)
      | (split <;> exact hfa)
      | (split; split <;> exact hfa; exact hfa)

theorem fnextGoBody_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoBody c nextF go ft ms fs) := by
  unfold fnextGoBody
  apply ite_resOK
  · intro _
    dsimp only
    split
    · exact fail_resOK hfs
    · apply ite_resOK
      · intro _; exact fault_resOK hfs hft
      · intro _; exact hgo _ ms fs hft hfs
  · intro _
    apply ite_resOK
    · intro _
      apply ite_resOK (fun _ => fail_resOK hfs) (fun _ => tensorGo_resOK hR hft hfs)
    · intro _
      dsimp only
      split
      · exact fnextPrivMat_resOK hR hgo hft hfs
      · apply ite_resOK (fun _ => fail_resOK hfs); intro _
        have hfs_pre : ∀ (mw : Nat), ∀ f ∈ (let fs1 := if mw == 2 && !fs.syncTaint && ctlSyncAt c ft.g.t then { fs with syncTaint := true } else fs
            if c.dx.isNone then fs1 else
              let dev := match c.mp.fns[ft.g.t.fn]? with
                | some (some mf) => mf.devStores.getD (mf.blockOf.getD ft.g.t.pc 0) true
                | _ => true
              { fs1 with dx := DiffExec.probe fs1.dx (insAt c ft.g.t) (shOf ft.sh.regs) dev (ft.g.t.depth == 0) }).fs, FndOK P f := by
          intro mw
          have h1 : ∀ f ∈ (if mw == 2 && !fs.syncTaint && ctlSyncAt c ft.g.t then { fs with syncTaint := true } else fs).fs, FndOK P f := by
            cases (mw == 2 && !fs.syncTaint && ctlSyncAt c ft.g.t) <;> exact hfs
          have h2 : ∀ (fsa : Acc), (∀ f ∈ fsa.fs, FndOK P f) →
              ∀ f ∈ (if c.dx.isNone then fsa else
                let dev := match c.mp.fns[ft.g.t.fn]? with
                  | some (some mf) => mf.devStores.getD (mf.blockOf.getD ft.g.t.pc 0) true
                  | _ => true
                { fsa with dx := DiffExec.probe fsa.dx (insAt c ft.g.t) (shOf ft.sh.regs) dev (ft.g.t.depth == 0) }).fs, FndOK P f := by
            intro fsa hfa
            cases c.dx.isNone <;> exact hfa
          exact h2 _ h1
        split
        · exact fail_resOK (hfs_pre _)
        · next ms1 fs1 htb =>
          exact fnextGoStep_resOK hR hnext hgo hft (by rw [texBranch_fs htb]; exact hfs_pre _)

theorem fnextGo_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGo c nextF go ft ms fs) := by
  unfold fnextGo
  exact fnextGoBody_resOK hR hnext hgo hft (by cases fs.tr <;> exact hfs)

theorem fnextEntry_resOK {P : Fnd → Prop} {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextEntry c go ft ms fs) := by
  unfold fnextEntry
  let tri := match ft.pendAt with
    | some p => match p.got with | some w => atomicDone ft p w ms fs | none => (ft, ms, fs)
    | none => (ft, ms, fs)
  have h1 : PendAtOK P tri.1 ∧ ∀ f ∈ tri.2.2.fs, FndOK P f := by
    dsimp only [tri]
    cases hpa : ft.pendAt with
    | none => exact ⟨hft, hfs⟩
    | some p =>
      dsimp only
      cases hgot : p.got with
      | none => exact ⟨hft, hfs⟩
      | some w => exact atomicDone_pres (hft p hpa) hfs
  change ResOK P (if tri.1.g.spinning then ⟨lift tri.1 (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap tri.1.g), tri.2.1, tri.2.2, tri.1⟩
    else match tri.1.g.stage with
    | .run => go tri.1 tri.2.1 tri.2.2
    | .mload ety n line [] got =>
      match c.zero ety with
      | .ok z =>
        let got := got ++ Array.replicate (2 - got.size) z
        let v : Val := .vec (got ++ Array.replicate (n - got.size) (.undef ety))
        go { tri.1 with g := GroupEval.resumed tri.1.g (some v) } tri.2.1 tri.2.2
      | .error _ => fail "zero value" tri.2.1 tri.2.2
    | _ => ⟨lift tri.1 (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap tri.1.g), tri.2.1, tri.2.2, tri.1⟩)
  obtain ⟨hft1, hfs1⟩ := h1
  apply ite_resOK (fun _ => ⟨hfs1, lift_yieldOK hft1 _⟩); intro _
  cases tri.1.g.stage with
  | run => exact hgo tri.1 tri.2.1 tri.2.2 hft1 hfs1
  | mload ety n line rest got =>
    cases rest with
    | nil =>
      dsimp only
      cases c.zero ety with
      | ok z => exact hgo _ tri.2.1 tri.2.2 hft1 hfs1
      | error _ => exact fail_resOK hfs1
    | cons _ _ => exact ⟨hfs1, lift_yieldOK hft1 _⟩
  | _ => exact ⟨hfs1, lift_yieldOK hft1 _⟩

/-- Structural induction on `fuel` over `fnextFuel`: every finding emitted into `res.acc.fs`
satisfies `FndOK P` and the returned yield `res.y` satisfies `YieldOK P`. -/
theorem fnextFuel_resOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) :
    ∀ (fuel : Nat) (entry : Bool) (ft : FT) (ms : MemShs) (fs : Acc),
      PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) →
      ResOK P (fnextFuel c fuel entry ft ms fs)
  | 0, _, _, _, _, _, hfs => fail_resOK hfs
  | fuel + 1, true, _ft, _ms, _fs, hft, hfs =>
    fnextEntry_resOK (fun ft' ms' fs' => fnextFuel_resOK hR c fuel false ft' ms' fs') hft hfs
  | fuel + 1, false, _ft, _ms, _fs, hft, hfs =>
    fnextGo_resOK hR
      (fun ft' ms' fs' => fnextFuel_resOK hR c fuel true ft' ms' fs')
      (fun ft' ms' fs' => fnextFuel_resOK hR c fuel false ft' ms' fs')
      hft hfs

/-- `fnext` preserves `FndOK P` on `acc.fs` and produces a `YieldOK P` yield (discharging `hfnext`). -/
theorem fnext_resOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) (ft : FT) (ms : MemShs) (fs : Acc)
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnext c ft ms fs) :=
  fnextFuel_resOK hR c _ true ft ms fs hft hfs

end AIRLean.Sem.FinderSoundFnext
