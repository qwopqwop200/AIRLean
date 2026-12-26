import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.ProofUtil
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
open AIRLean.Sem.Finder AIRLean.Sem.ProofUtil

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
    (h : PendAtOK P ft2) : PendAtOK P ft1 := fun p hp => h p (heq ▸ hp)

theorem answer_pendAt (ft : FT) (v : Option Val) : (answer ft v).pendAt = ft.pendAt := rfl
theorem setDst_pendAt (ft : FT) (s : Shd) : (setDst ft s).pendAt = ft.pendAt := by unfold setDst; dsimp only; split <;> rfl
theorem skip_pendAt (ft : FT) (ins : PI) (v : Option Val) (s : Shd) : (skip ft ins v s).pendAt = ft.pendAt := rfl
theorem PendAtOK.answer_ok {P : Fnd → Prop} {ft : FT} {v : Option Val} (h : PendAtOK P ft) : PendAtOK P (answer ft v) := h
theorem PendAtOK.setDst_ok {P : Fnd → Prop} {ft : FT} {s : Shd} (h : PendAtOK P ft) : PendAtOK P (setDst ft s) :=
  PendAtOK.of_eq (setDst_pendAt ft s) h

theorem noteOrigin_pendAt (ft : FT) (line : Nat) (s : Shd) (load : Bool := true) :
    (noteOrigin ft line s load).pendAt = ft.pendAt := by
  unfold noteOrigin; dsimp only
  have hone : ∀ (ft0 : FT) (x : Sh) (sc : Bool),
      (match x.bad with
       | some b => if b.line != line || !(b.kind == Kind.uninit || b.kind == Kind.stale) then ft0
         else { ft0 with seen := ft0.seen.insert line, partRead := ft0.partRead || (sc && b.part.isSome) }
       | none => ft0).pendAt = ft0.pendAt := fun _ x _ => by cases x.bad with | none => rfl | some _ => dsimp only; split <;> rfl
  cases s with
  | one x => exact hone ft x load
  | many xs =>
    dsimp only; rw [← Array.foldl_toList]
    suffices ∀ (l : List Shd) (ft0 : FT), (l.foldl (fun acc x =>
        match x.summary.bad with
        | some b => if b.line != line || !(b.kind == Kind.uninit || b.kind == Kind.stale) then acc
          else { acc with seen := acc.seen.insert line, partRead := acc.partRead || (false && b.part.isSome) }
        | none => acc) ft0).pendAt = ft0.pendAt from this xs.toList ft
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l ih => intro ft0; exact (ih _).trans (hone ft0 x.summary false)

theorem PendAtOK.of_none {P : Fnd → Prop} {ft : FT} (h : ft.pendAt = none) : PendAtOK P ft := fun _ hp => by rw [h] at hp; cases hp
theorem PendAtOK.default_ok {P : Fnd → Prop} : PendAtOK P (default : FT) := PendAtOK.of_none rfl
theorem YieldOK.default_ok {P : Fnd → Prop} : YieldOK P (default : Yield FT Mem) := PendAtOK.default_ok
theorem YieldOK.lazyNext_ok {P : Fnd → Prop} {ft : FT} (h : PendAtOK P ft) : YieldOK P (lazyNext ft) := by unfold lazyNext; split <;> exact h
theorem YieldOK.state_ok {P : Fnd → Prop} {y : Yield FT Mem} (h : YieldOK P y) : PendAtOK P y.state := by
  cases y with | load _ _ _ _ _ | atomic _ _ _ _ _ _ _ _ | coll _ _ _ _ _ _ => exact h.1 | _ => exact h

theorem FndOK.of_suspect {P : Fnd → Prop} {f : Fnd} (h : f.definite = false) : FndOK P f := fun _ hd => by rw [h] at hd; cases hd
theorem FndOK.of_rule {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd} (hru : f.raceUse = none) (hr : isFinderDefRule f.rule) : FndOK P f :=
  fun _ hd => hR.rule f hru hd hr
theorem FndOK.mw {P : Fnd → Prop} (hR : RuleOK P) {f : Fnd} (hf : FndOK P f) (m : Option UInt8) : FndOK P { f with mw := m } :=
  fun hru hd => by simpa using hR.stable f f.count m (hf hru hd)
theorem FndOK.of_array_append {P : Fnd → Prop} {a b : Array Fnd} (ha : ∀ f ∈ a, FndOK P f) (hb : ∀ f ∈ b, FndOK P f) :
    ∀ f ∈ a ++ b, FndOK P f := fun f hf => (Array.mem_append.mp hf).elim (ha f) (hb f)
theorem FndOK.of_array_push {P : Fnd → Prop} {a : Array Fnd} {x : Fnd} (ha : ∀ f ∈ a, FndOK P f) (hx : FndOK P x) :
    ∀ f ∈ a.push x, FndOK P f := fun f hf => by rcases Array.mem_push.mp hf with h | rfl; exact ha f h; exact hx

/-! ## Pure helpers for `Acc.stamp`, `Array.mapM`, and finding constructors -/

theorem mem_stamp_fs_aux (a : Acc) (l : UInt8) :
    ∀ f' ∈ (a.stamp l).fs, ∃ f ∈ a.fs, f' = f ∨ f' = { f with mw := some a.lvl } := by
  unfold Acc.stamp; dsimp only; split
  · exact fun f' hf' => ⟨f', hf', .inl rfl⟩
  · refine ProofUtil.foldl_modify_pres
      (I := fun fs => ∀ g ∈ fs, ∃ f ∈ a.fs, g = f ∨ g = { f with mw := some a.lvl })
      id (fun _ f => { f with mw := some a.lvl }) (fun fs i hfs g hg => ?_) _ a.fs
      (fun g hg => ⟨g, hg, .inl rfl⟩)
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hg
    have hk0 : k < fs.size := by simpa [Array.size_modify] using hk
    rw [Array.getElem_modify]; split
    · rcases hfs fs[k] (Array.getElem_mem hk0) with ⟨f, hf, h1 | h1⟩ <;> exact ⟨f, hf, .inr (by rw [h1])⟩
    · exact hfs fs[k] (Array.getElem_mem hk0)

theorem stamp_fndOK {P : Fnd → Prop} (hR : RuleOK P) {a : Acc} {l : UInt8}
    (ha : ∀ f ∈ a.fs, FndOK P f) : ∀ f ∈ (a.stamp l).fs, FndOK P f := fun f' hf' => by
  rcases mem_stamp_fs_aux a l f' hf' with ⟨g, hg, h | h⟩ <;> subst h
  · exact ha _ hg
  · exact (ha _ hg).mw hR (some a.lvl)

theorem mem_array_mapM_except {α β ε : Type} {f : α → Except ε β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  have hl : xs.toList.mapM f = .ok ys.toList := by
    have := @Array.toList_mapM (Except ε) _ _ _ _ f xs
    rw [h] at this; simpa [Functor.map, Except.map] using this.symm
  suffices ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y by
    intro y hy; obtain ⟨x, hx, hfx⟩ := this xs.toList ys.toList hl y (Array.mem_toList_iff.mpr hy)
    exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩
  intro l; induction l with
  | nil => intro r hr y hy; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hr; subst hr; cases hy
  | cons a l ih =>
    intro r hr y hy
    simp only [List.mapM_cons] at hr
    obtain ⟨b, hfa, hr⟩ := except_bind_eq_ok.1 hr
    obtain ⟨bs, hfl, hr⟩ := except_bind_eq_ok.1 hr
    simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨a, List.mem_cons_self, hfa⟩
    · obtain ⟨x, hx, hfx⟩ := ih bs hfl y hy'; exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem badRule_isFinderDefRule (k : Kind) : isFinderDefRule (badRule k) := by cases k <;> simp [badRule, isFinderDefRule]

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
  unfold conv at h; simp only [stop] at h; cases hbas : m.basis with
  | use p s u =>
    rw [hbas] at h; dsimp only at h
    cases hsb : s.bad with
    | none => rw [hsb] at h; cases h
    | some b =>
      rw [hsb] at h; dsimp only at h
      repeat' (first | (cases h; first | (dsimp only at hru; cases hru; done) | (dsimp only; exact badRule_isFinderDefRule b.kind)) | split at h)
      all_goals try cases h
  | div _ _ | divOverflow _ _ _ | unreachable _ => rw [hbas] at h; cases h; simp [isFinderDefRule]
  | access _ _ => rw [hbas] at h; cases h
  | unknown =>
    rw [hbas] at h; dsimp only at h
    repeat' (first | cases h | split at h)
    have hh := hb hd; rw [hbas] at hh; exact hh.elim

theorem convAll_rule_ok {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {fs : Array Fnd}
    (h : convAll ann ft line ms ua gep acc = .ok fs) :
    ∀ f ∈ fs, f.raceUse = none → f.definite = true → isFinderDefRule f.rule := fun f hf =>
  let ⟨_, _, hm⟩ := mem_array_mapM_except h f hf; conv_rule_ok hm

theorem convAll_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {fs : Array Fnd}
    (h : convAll ann ft line ms ua gep acc = .ok fs) : ∀ f ∈ fs, FndOK P f :=
  fun f hf hru hd => hR.rule f hru hd (convAll_rule_ok h f hf hru hd)

theorem accessFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx} {kind : String}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : accessFnd ctx kind line pa a q n = .ok f) : FndOK P f := by
  unfold accessFnd at h; cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

theorem constWriteFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : constWriteFnd ctx line pa a q n = .ok f) : FndOK P f := by
  unfold constWriteFnd accessFnd at h; cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

theorem memcpyOverlapFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx}
    {line : Nat} {pa : Path} {sd ss sn : Sh} : FndOK P (memcpyOverlapFnd ctx line pa sd ss sn) :=
  FndOK.of_rule hR rfl (by simp [memcpyOverlapFnd, isFinderDefRule])

theorem nullFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx} {kind : String}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : nullFnd? ctx kind line pa a q n = some f) : FndOK P f := by
  unfold nullFnd? at h; dsimp only at h; split at h
  · cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])
  · cases h

theorem unboundFnd_fndOK {P : Fnd → Prop} {c : Cfg} {fn : Nat} {o : Option Opnd} {x : Fnd}
    (hx : FndOK P x) : FndOK P (unboundFnd c fn o x) := by
  unfold unboundFnd; dsimp only; split; exact hx; split <;> exact FndOK.of_suspect rfl

theorem rawAcc_fndOK {P : Fnd → Prop} {c : Cfg} {ctx : ThreadCtx} {w : Bool}
    {line : Nat} {pa : Path} {a : Sh} {q : Ptr} {n : Nat} {f : Fnd}
    (h : rawAcc c ctx w line pa a q n = some (.inl f)) : FndOK P f := by
  unfold rawAcc at h; split at h; cases h; split at h; cases h; cases h; exact FndOK.of_suspect rfl

theorem misFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {L : Layout} {ctx : ThreadCtx}
    {line : Nat} {pa : Path} {a : Sh} {ty : Ty} {id : Nat} {off : Int} {n abase al : Nat} :
    FndOK P (misFnd L ctx line pa a ty id off n abase al) :=
  FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule])

theorem texFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat} {ft : FT}
    {line : Nat} {tf : Texture.TF} {f : Fnd} (h : texFnd ann ft line tf = .ok f) : FndOK P f := by
  cases tf with
  | bad s use u note =>
    unfold texFnd at h; dsimp only at h
    cases hf : Monitor.Finding.use? line ft.sh.path s u with
    | none => rw [hf] at h; cases h
    | some mf =>
      rw [hf] at h; obtain ⟨x, hc, h⟩ := except_bind_eq_ok.1 h
      cases hx : x.raceUse <;> rw [hx] at h <;> dsimp only at h <;> cases h
      · intro _ hd; have hdef : x.definite = true := by simp only [Bool.and_eq_true] at hd; exact hd.1
        have hrule : isFinderDefRule x.rule := conv_rule_ok hc hx hdef
        exact hR.rule _ rfl hd hrule
      · intro hru; simp at hru
  | oob _ _ _ _ _ => unfold texFnd at h; cases h; exact FndOK.of_suspect rfl
  | race _ _ _ _ _ _ _ _ _ _ => unfold texFnd at h; cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

/-! ## Shared `Acc` / `FndOK` combinators -/

theorem nanStore_fs (fs : Acc) (v a : Val) : (nanStore fs v a).fs = fs.fs := by
  unfold nanStore; cases a <;> try rfl
  dsimp only; split <;> rfl

private theorem stamp_nanStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {fs : Acc} {v p : Val}
    {l : UInt8} {b : Bool} (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ∀ f ∈ (if b then (nanStore fs v p).stamp l
           else { (nanStore fs v p).stamp l with mw := ((nanStore fs v p).stamp l).mw + 1 }).fs,
      FndOK P f := by
  cases b <;> exact stamp_fndOK hR (l := l) (by rw [nanStore_fs]; exact hfs)

private theorem push_ite_fndOK {P : Fnd → Prop} {b : Bool} {xs : Array Fnd} {x : Fnd}
    (hxs : ∀ f ∈ xs, FndOK P f) (hx : FndOK P x) :
    ∀ f ∈ (if b then xs.push x else xs), FndOK P f := by
  cases b
  · exact hxs
  · exact FndOK.of_array_push hxs hx

private theorem acc_rt_fs (fs : Acc) (b : Bool) :
    (if fs.rt then fs else { fs with rt := b }).fs = fs.fs := by cases fs.rt <;> rfl

private theorem convAll_map_note_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat}
    {ft : FT} {line : Nat} {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {xs : Array Fnd} (hc : convAll ann ft line ms ua gep acc = .ok xs)
    (note : String) : ∀ f ∈ xs.map (fun (x : Fnd) => { x with note }), FndOK P f := fun f hf => by
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
  exact fun hru hd => hR.rule _ hru hd (convAll_rule_ok hc x hx hru hd)

private theorem convAll_map_def_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat}
    {ft : FT} {line : Nat} {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {xs : Array Fnd} (hc : convAll ann ft line ms ua gep acc = .ok xs)
    (b : Bool) : ∀ f ∈ xs.map (fun (x : Fnd) => { x with definite := x.definite && b }), FndOK P f := fun f hf => by
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
  exact fun hru hd => hR.rule _ hru hd (convAll_rule_ok hc x hx hru (by simp only [Bool.and_eq_true] at hd; exact hd.1))

/-! ## `elemLoad`, `elemStore`, `elemPrivLoad`, `elemPrivStore` -/

theorem elemLoad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft ft' : FT} {a : Sh}
    {ety : Ty} {p : Val} {line : Nat} {ms : MemShs} {fs fs' : Acc} {shd : Shd} {l? : Option Loc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemLoad c ft a ety p line ms fs = .ok (ft', fs', shd, l?)) :
    (∀ f ∈ fs'.fs, FndOK P f) ∧ ft'.pendAt = ft.pendAt := by
  unfold elemLoad at h; dsimp only at h
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases p with
  | ptr as q =>
    dsimp only at h
    split at h; · simp only [bind, Except.bind] at h; cases h
    simp only [bind, Except.bind] at h
    split at h; · cases h
    cases hsa : sharedAcc c q (c.cd.size ety) with
    | none =>
      rw [hsa] at h; dsimp only at h
      cases hc : convAll c.annotated ft line _ with
      | error _ => rw [hc] at h; cases h
      | ok pre =>
        rw [hc] at h; dsimp only at h
        cases ha : accessFnd ft.g.t.ctx "oob-read" line ft.sh.path a q (c.cd.size ety) with
        | error _ => rw [ha] at h; cases h
        | ok x =>
          rw [ha] at h; cases h
          exact ⟨FndOK.of_array_append hfs (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha)), rfl⟩
    | some i =>
      rw [hsa] at h; dsimp only at h
      cases hc : convAll c.annotated ft line _ none (gepOf a) (some (q, c.cd.size ety)) with
      | error _ => rw [hc] at h; cases h
      | ok new =>
        rw [hc] at h; dsimp only at h
        cases hl : GroupEval.locOf (.ptr as q) with
        | error _ => rw [hl] at h; cases h
        | ok l =>
          rw [hl] at h; cases h
          exact ⟨by rw [acc_rt_fs]; exact FndOK.of_array_append hfs (push_ite_fndOK (convAll_fndOK hR hc) (misFnd_fndOK hR)),
            noteOrigin_pendAt ft line _ true⟩
  | _ => cases h

theorem elemStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {a : Sh}
    {aop : Opnd} {ety : Ty} {v : Val} {sv : Shd} {p : Val} {line : Nat} {ms ms' : MemShs}
    {fs fs' : Acc} {ss? : Option (List (Loc × ByteArray))}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemStore c ft a aop ety v sv p line ms fs = .ok (ms', fs', ss?)) :
    ∀ f ∈ fs'.fs, FndOK P f := by
  unfold elemStore at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hfs2 := fun mw => stamp_nanStore_fndOK hR (v := v) (p := c.home p) (l := mw) (b := exactSh (.one a)) hfs
  cases p with
  | ptr as q =>
    dsimp only at h; split at h; · cases h
    cases hsa : sharedAcc c q (c.cd.size ety) with
    | none =>
      rw [hsa] at h; dsimp only at h
      cases hc : convAll c.annotated ft line _ with
      | error _ => rw [hc] at h; cases h
      | ok pre =>
        rw [hc] at h; dsimp only at h
        cases ha : accessFnd ft.g.t.ctx "oob-write" line ft.sh.path a q (c.cd.size ety) with
        | error _ => rw [ha] at h; cases h
        | ok x =>
          rw [ha] at h; cases h
          exact FndOK.of_array_append (hfs2 _) (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha))
    | some i =>
      rw [hsa] at h; dsimp only at h; split at h
      · cases hc : convAll c.annotated ft line _ with
        | error _ => rw [hc] at h; cases h
        | ok pre =>
          rw [hc] at h; dsimp only at h
          cases ha : constWriteFnd ft.g.t.ctx line ft.sh.path a q (c.cd.size ety) with
          | error _ => rw [ha] at h; cases h
          | ok x =>
            rw [ha] at h; cases h
            exact FndOK.of_array_append (hfs2 _) (FndOK.of_array_push (convAll_fndOK hR hc) (constWriteFnd_fndOK hR ha))
      · cases hc : convAll c.annotated ft line _ none (gepOf a) (some (q, c.cd.size ety)) with
        | error _ => rw [hc] at h; cases h
        | ok new =>
          rw [hc] at h; dsimp only at h
          cases hlt : ltree c.env.layout 64 ety 0 with
          | none => rw [hlt] at h; cases h
          | some lt =>
            rw [hlt] at h; dsimp only at h
            cases hc' : convAll c.annotated ft line _ (some q.alloc) with
            | error _ => rw [hc'] at h; cases h
            | ok new' =>
              rw [hc'] at h; dsimp only at h; split at h
              · cases h
                exact FndOK.of_array_append (hfs2 _)
                  (FndOK.of_array_append (push_ite_fndOK (convAll_fndOK hR hc) (misFnd_fndOK hR))
                    (convAll_map_note_fndOK hR hc' _))
              · cases h
  | _ => cases h

theorem elemPrivLoad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft ft' : FT} {a : Sh}
    {ety : Ty} {p : Val} {line : Nat} {ms : MemShs} {fs fs' : Acc} {v : Val} {shd : Shd}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemPrivLoad c ft a ety p line ms fs = .ok (ft', fs', v, shd)) :
    (∀ f ∈ fs'.fs, FndOK P f) ∧ ft'.pendAt = ft.pendAt := by
  unfold elemPrivLoad at h; dsimp only at h
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases p with
  | ptr as q =>
    cases as with
    | succ _ => cases h
    | zero =>
      cases hnan : nanLoad c.env.layout fs ety (c.home (Val.ptr 0 q)) with
      | true => simp only [hnan, ↓reduceIte, except_bind_err] at h; cases h
      | false =>
        simp only [hnan, Bool.false_eq_true, ↓reduceIte, except_bind_ok] at h
        cases hal : ft.allocas.get? q.alloc with
        | none => rw [hal] at h; cases h
        | some al =>
          rw [hal] at h; dsimp only at h
          split at h; · simp only [bind, Except.bind] at h; cases h
          simp only [bind, Except.bind] at h
          cases hz : c.zero ety with
          | error _ => rw [hz] at h; cases h
          | ok z =>
            rw [hz] at h; dsimp only at h
            cases hld : c.ops.load ft.g.pm ety (.ptr 0 q) none with
            | ok val =>
              rw [hld] at h; dsimp only at h
              cases hc : convAll c.annotated ft line _ none (gepOf a) (some (q, c.cd.size ety)) with
              | error _ => rw [hc] at h; cases h
              | ok new =>
                rw [hc] at h; cases h
                refine ⟨?_, noteOrigin_pendAt ft line _ true⟩
                rw [acc_rt_fs]
                exact FndOK.of_array_append hfs
                  (push_ite_fndOK (convAll_fndOK hR hc) (FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule])))
            | error flt =>
              rw [hld] at h; cases flt with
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
                  dsimp only at h; split at h
                  · cases h
                  · cases h; exact ⟨FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule])), rfl⟩
              | _ => cases h
  | _ => cases h

theorem elemPrivStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {a : Sh}
    {aop : Opnd} {ety : Ty} {v : Val} {sv : Shd} {p : Val} {pm pm' : Concrete.Priv} {line : Nat}
    {ms ms' : MemShs} {fs fs' : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f)
    (h : elemPrivStore c ft a aop ety v sv p pm line ms fs = .ok (pm', ms', fs')) :
    ∀ f ∈ fs'.fs, FndOK P f := by
  unfold elemPrivStore at h; dsimp only at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hfs2 := fun mw => stamp_nanStore_fndOK hR (v := v) (p := c.home p) (l := mw) (b := exactSh (.one a)) hfs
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
        split at h; · cases h
        cases hst : c.ops.store pm ety v (.ptr 0 q) none with
        | ok pm1 =>
          rw [hst] at h; dsimp only at h
          cases hc : convAll c.annotated ft line _ none (gepOf a) (some (q, c.cd.size ety)) with
          | error _ => rw [hc] at h; cases h
          | ok new =>
            rw [hc] at h; dsimp only at h
            cases hlt : ltree c.env.layout 64 ety 0 with
            | none => rw [hlt] at h; cases h
            | some lt =>
              rw [hlt] at h; cases h
              exact FndOK.of_array_append (hfs2 _)
                (push_ite_fndOK (convAll_fndOK hR hc) (FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule])))
        | error flt =>
          rw [hst] at h; cases flt with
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
              generalize hfs_dead : (if exactSh (.one a) then (nanStore fs v (c.home (Val.ptr 0 q))).stamp _
                else { (nanStore fs v (c.home (Val.ptr 0 q))).stamp _ with mw := ((nanStore fs v (c.home (Val.ptr 0 q))).stamp _).mw + 1 }) = fs2' at h
              split at h
              · cases h
              · cases h; subst hfs_dead
                exact FndOK.of_array_push (hfs2 _) (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))
          | _ => cases h
  | _ => cases h

/-! ## `fnext` helpers and `fnextFuel` soundness (discharging `hfnext`) -/

/-- Outcome invariant of a `Res` returned by `fnext` / `fnextFuel`. -/
def ResOK (P : Fnd → Prop) (res : Res) : Prop :=
  (∀ f ∈ res.acc.fs, FndOK P f) ∧ YieldOK P res.y

theorem fail_resOK {P : Fnd → Prop} {why : String} {ms : MemShs} {fs : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) : ResOK P (fail why ms fs) := ⟨hfs, PendAtOK.default_ok⟩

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

theorem lift_yieldOK {P : Fnd → Prop} {ft : FT} (hft : PendAtOK P ft)
    (y : Yield (GroupEval.Th Concrete.Priv) Mem) : YieldOK P (lift ft y) := by
  cases y with
  | load _ _ _ _ _ | coll _ _ _ _ _ _ => exact ⟨hft, fun _ _ hft' => hft'⟩
  | atomic _ _ _ _ _ _ _ _ =>
    refine ⟨hft, fun ft' bs hft' p hp => ?_⟩
    unfold cont' cont at hp; dsimp only at hp
    cases hpa : ft'.pendAt with
    | none => simp [hpa] at hp
    | some p0 => simp only [hpa, Option.some.injEq] at hp; exact hp ▸ hft' p0 hpa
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
    | coll _ _ _ _ _ _ => dsimp only; exact ⟨hfs, hft, fun _ _ hft' => by dsimp only; split <;> exact hft'⟩
    | _ => unfold ResOK; dsimp only; exact ⟨hfs, lift_yieldOK hft _⟩

theorem atomicDone_pres {P : Fnd → Prop} {ft : FT} {p : PendAt} {w : Option ByteArray}
    {ms : MemShs} {fs : Acc}
    (hp : ∀ f ∈ p.fnds, FndOK P f) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    PendAtOK P (atomicDone ft p w ms fs).1 ∧ ∀ f ∈ (atomicDone ft p w ms fs).2.2.fs, FndOK P f := by
  unfold atomicDone; dsimp only; refine ⟨PendAtOK.of_none rfl, ?_⟩
  cases w with
  | none => exact hfs
  | some _ => cases p.fk with | none => exact FndOK.of_array_append hfs hp | some _ => dsimp only; split <;> exact FndOK.of_array_append hfs hp

theorem tensorGo_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {ins : PI}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) : ResOK P (tensorGo c ft ins ms fs) := by
  unfold tensorGo; cases ins.op with
  | ext _ _ _ =>
    dsimp only
    repeat' (first
      | apply ite_resOK (fun _ => fail_resOK hfs); intro _
      | apply ite_resOK (fun _ => fence_resOK (ft := { ft with tens := true }) hfs hft); intro _
      | apply ite_resOK (fun _ => fault_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
      | apply ite_resOK (fun _ => fault_resOK hfs hft); intro _)
    cases prioAt c ft.g.t ins.line with
    | none => exact fail_resOK hfs
    | some _ => exact ⟨hfs, hft, fun _ _ hft' => hft'⟩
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
  have hpush_zero : ∀ (w : Bool) (ty : Ty) (x : Fnd), FndOK P x →
      ResOK P (if w then go (skip ft ins none .exact) ms { fs with fs := fs.fs.push x }
        else match c.zero ty with
          | .ok z => go (skip ft ins (some z) taintedSh) ms { fs with fs := fs.fs.push x }
          | .error _ => fail "zero value" ms { fs with fs := fs.fs.push x }) := fun w ty x hx => by
    have hfs' := FndOK.of_array_push hfs hx
    apply ite_resOK (fun _ => hgo _ ms _ (hskip ft _ _ hft) hfs'); intro _
    cases c.zero ty with
    | ok _ => exact hgo _ ms _ (hskip ft _ _ hft) hfs'
    | error _ => exact fail_resOK hfs'
  cases f with
  | oob id off n size w =>
    cases ins.op <;> dsimp only
    all_goals first
      | exact fail_resOK hfs
      | (cases ft.allocas.get? id with | none => exact fail_resOK hfs | some al =>
         cases acc[0]? with | none => exact fail_resOK hfs | some a =>
           dsimp only
           apply ite_resOK (fun _ => fail_resOK hfs); intro _
           apply ite_resOK (fun _ => fail_resOK hfs); intro _
           exact hpush_zero w _ _ (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
  | divByZero | divOverflow =>
    cases ins.op with
    | ibin _ _ ty _ _ =>
      cases ty with
      | int _ =>
        dsimp only; apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases hc : convAll c.annotated ft line divs with
        | error _ => exact fail_resOK hfs
        | ok xs => exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_append hfs (convAll_map_def_fndOK hR hc _))
      | _ => exact fail_resOK hfs
    | _ => exact fail_resOK hfs
  | dead id w =>
    cases ins.op <;> dsimp only
    all_goals first
      | exact fail_resOK hfs
      | (cases ft.allocas.get? id with | none => exact fail_resOK hfs | some al =>
         cases fetch ft.g.t.regs _ with
         | ptr as q =>
           cases as with | succ _ => exact fail_resOK hfs | zero =>
             apply ite_resOK (fun _ => fail_resOK hfs); intro _
             exact hpush_zero w _ _ (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))
         | _ => exact fail_resOK hfs)
  | unreachable => cases ins.op <;> exact done_resOK hfs hft
  | nullDeref w =>
    cases w with
    | true => cases ins.op <;> exact fail_resOK hfs
    | false =>
      cases ins.op with
      | ext _ _ _ =>
        dsimp only
        apply ite_resOK (fun _ => done_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
        apply ite_resOK (fun _ => done_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
        exact fail_resOK hfs
      | _ => exact fail_resOK hfs
  | poisonUse _ =>
    cases ins.op with
    | ext _ _ _ =>
      dsimp only; apply ite_resOK (fun _ => hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (memcpyOverlapFnd_fndOK hR)))
        (fun _ => fail_resOK hfs)
    | _ => exact fail_resOK hfs
  | unsupported _ =>
    cases ins.op with
    | load _ _ _ =>
      dsimp only
      apply ite_resOK (fun _ => by repeat' (first | exact fail_resOK hfs | exact hgo _ ms _ (hskip ft _ _ hft) hfs | split))
        (fun _ => fail_resOK hfs)
    | ext _ _ _ =>
      dsimp only
      apply ite_resOK (fun _ => done_resOK hfs hft); intro _
      exact ite_resOK (fun _ => fault_resOK hfs hft) (fun _ => fail_resOK hfs)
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
    · rename_i x; dsimp only
      cases c.zero ty with
      | ok _ => exact hgo _ ms _ hft.setDst_ok.answer_ok (FndOK.of_array_push hfs (rawAcc_fndOK hraw))
      | error _ => exact fail_resOK hfs
    all_goals
      dsimp only
      cases hnull : nullFnd? ft.g.t.ctx "oob-read" line ft.sh.path _ _ (c.cd.size ty) with
      | some x =>
        dsimp only; cases c.zero ty with
        | ok _ => exact hgo _ ms _ hft.setDst_ok.answer_ok (FndOK.of_array_push hfs (unboundFnd_fndOK (nullFnd_fndOK hR hnull)))
        | error _ => exact fail_resOK hfs
      | none =>
        dsimp only; apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases sharedAcc c _ (c.cd.size ty) with
        | none =>
          dsimp only
          cases hc : convAll c.annotated ft line _ with
          | error _ => exact fail_resOK hfs
          | ok pre =>
            cases ha : accessFnd ft.g.t.ctx "oob-read" line ft.sh.path _ _ (c.cd.size ty) with
            | error _ => exact fail_resOK hfs
            | ok x =>
              dsimp only; cases c.zero ty with
              | ok _ =>
                exact hgo _ ms _ hft.setDst_ok.answer_ok
                  (FndOK.of_array_append hfs (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha)))
              | error _ => exact fail_resOK hfs
        | some i =>
          dsimp only
          cases hc : convAll c.annotated ft line _ none _ (some (_, c.cd.size ty)) with
          | error _ => exact fail_resOK hfs
          | ok new =>
            dsimp only
            apply fnextRequest_resOK hnext (PendAtOK.of_eq (by rw [setDst_pendAt]; exact noteOrigin_pendAt _ _ _ true) hft)
            apply FndOK.of_array_append
            · rw [acc_rt_fs]; cases c.dx <;> cases al <;> exact hfs
            · cases al with
              | none => exact convAll_fndOK hR hc
              | some _ => dsimp only; exact push_ite_fndOK (convAll_fndOK hR hc) (misFnd_fndOK hR)
  | _ => exact fail_resOK hfs

theorem fnextStore_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {v ptr : Val} {al : Option Nat} {line : Nat}
    {ms : MemShs} {fs : Acc} {mf? : Option MFn}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextStore c nextF go ft ins ty v ptr al line ms fs mf?) := by
  unfold fnextStore; dsimp only
  have hfs2 : ∀ (b : Bool) (l : UInt8),
      ∀ f ∈ (if b then (nanStore fs v (c.home ptr)).stamp l
             else { (nanStore fs v (c.home ptr)).stamp l with mw := ((nanStore fs v (c.home ptr)).stamp l).mw + 1 }).fs,
        FndOK P f := fun b l => stamp_nanStore_fndOK hR (b := b) hfs
  cases ptr with
  | ptr as q =>
    dsimp only
    cases hraw : rawAcc c ft.g.t.ctx true line ft.sh.path
        (shOf ft.sh.regs (match ins.op with | .store _ x p _ => (x, p) | _ => (Opnd.const unset, Opnd.const unset)).2).summary
        q (c.cd.size ty)
    rotate_left
    rename_i r; cases r
    · rename_i x; dsimp only
      exact hgo _ _ _ hft.answer_ok (FndOK.of_array_push (hfs2 _ _) (rawAcc_fndOK hraw))
    all_goals
      dsimp only
      cases hnull : nullFnd? ft.g.t.ctx "oob-write" line ft.sh.path _ _ (c.cd.size ty) with
      | some x =>
        dsimp only; exact hgo _ _ _ hft.answer_ok (FndOK.of_array_push (hfs2 _ _) (unboundFnd_fndOK (nullFnd_fndOK hR hnull)))
      | none =>
        dsimp only; apply ite_resOK (fun _ => fail_resOK (hfs2 _ _)); intro _
        cases sharedAcc c _ (c.cd.size ty) with
        | none =>
          dsimp only
          cases hc : convAll c.annotated ft line _ with
          | error _ => exact fail_resOK (hfs2 _ _)
          | ok pre =>
            cases ha : accessFnd ft.g.t.ctx "oob-write" line ft.sh.path _ _ (c.cd.size ty) with
            | error _ => exact fail_resOK (hfs2 _ _)
            | ok x =>
              exact hgo _ _ _ hft.answer_ok (FndOK.of_array_append (hfs2 _ _) (FndOK.of_array_push (convAll_fndOK hR hc) (accessFnd_fndOK hR ha)))
        | some i =>
          dsimp only; apply ite_resOK
          · intro _
            cases hc : convAll c.annotated ft line _ with
            | error _ => exact fail_resOK (hfs2 _ _)
            | ok pre =>
              cases ha : constWriteFnd ft.g.t.ctx line ft.sh.path _ _ (c.cd.size ty) with
              | error _ => exact fail_resOK (hfs2 _ _)
              | ok x =>
                exact hgo _ _ _ hft.answer_ok (FndOK.of_array_append (hfs2 _ _) (FndOK.of_array_push (convAll_fndOK hR hc) (constWriteFnd_fndOK hR ha)))
          · intro _
            cases hc : convAll c.annotated ft line _ none _ (some (_, c.cd.size ty)) with
            | error _ => exact fail_resOK (hfs2 _ _)
            | ok new =>
              dsimp only
              cases hc' : convAll c.annotated ft line _ (some _) with
              | error _ => exact fail_resOK (hfs2 _ _)
              | ok new' =>
                dsimp only
                refine fnextRequest_resOK hnext hft (FndOK.of_array_append (hfs2 _ _)
                  (FndOK.of_array_append ?_ (convAll_map_note_fndOK hR hc' _)))
                cases al with
                | none => exact convAll_fndOK hR hc
                | some _ => dsimp only; exact push_ite_fndOK (convAll_fndOK hR hc) (misFnd_fndOK hR)
  | _ => exact fail_resOK (hfs2 _ _)

theorem nanCopy_fs (fs : Acc) (ins : PI) (args : Array Val) : (nanCopy fs ins args).fs = fs.fs := by
  unfold nanCopy; repeat' (first | rfl | dsimp only | split)

theorem texBranch_fs {c : Cfg} {ft : FT} {ins : PI} {mw : Nat} {ms ms' : MemShs} {fs fs' : Acc}
    (h : texBranch c ft ins mw ms fs = .ok (ms', fs')) : fs'.fs = fs.fs := by
  unfold texBranch at h; dsimp only at h; split at h
  · cases h; rfl
  · cases hfn : c.mp.fns[ft.g.t.fn]? with
    | none => rw [hfn] at h; cases h
    | some mfo =>
      rw [hfn] at h; cases mfo with
      | none => cases h
      | some mf => sem_bind_cases h with res hres; cases h; rfl

theorem narrow_pendAt (code : Array PI) (ft : FT) (ins : PI) : (narrow code ft ins).pendAt = ft.pendAt := by
  unfold narrow; repeat' (first | rfl | dsimp only | split)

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
      extract_lets add32 ft1
      have hft1 : PendAtOK P ft1 := by dsimp only [ft1]; cases add32 <;> exact hft
      clear_value add32 ft1
      cases ret with
      | none => exact fail_resOK hfs
      | some rt =>
        cases eO with
        | none =>
          cases ha : accessFnd ft1.g.t.ctx (if writes then "oob-write" else "oob-read") line pa a q n with
          | error _ => exact fail_resOK hfs
          | ok x =>
            have hfsx := FndOK.of_array_push hfs (accessFnd_fndOK hR ha)
            dsimp only; apply ite_resOK (fun _ => hgo _ ms _ hft1.answer_ok hfsx); intro _
            cases c.zero rt with
            | ok _ => exact hgo _ ms _ hft1.setDst_ok.answer_ok hfsx
            | error _ => exact fail_resOK hfsx
        | some _ =>
          cases rt with
          | int _ | float _ =>
            cases ha : accessFnd ft1.g.t.ctx (if writes then "oob-write" else "oob-read") line pa a q n with
            | error _ => exact fail_resOK hfs
            | ok x =>
              have hfsx0 := FndOK.of_array_push hfs (accessFnd_fndOK hR ha)
              dsimp only
              cases vals[0]? with
              | none => exact fail_resOK hfs
              | some v0 =>
                cases v0 with
                | ptr as0 e =>
                  cases as0 with
                  | succ _ => exact fail_resOK hfs
                  | zero =>
                    simp only [Nat.zero_eq]
                    cases c.zero _ with
                    | error _ => exact fail_resOK hfs
                    | ok z =>
                      simp only []
                      cases ms.get? e.alloc with
                      | none => exact fail_resOK hfs
                      | some pce =>
                        rcases pce with ⟨ec, esp⟩
                        cases c.ops.load ft1.g.pm _ (.ptr 0 e) none with
                        | error _ => exact fail_resOK hfs
                        | ok ev =>
                          apply ite_resOK (fun _ => fail_resOK hfs); intro _
                          have hfsx : ∀ f ∈ (if fs.rt then { fs with fs := fs.fs.push x }
                              else { fs with fs := fs.fs.push x, rt := readsTainted ms e.alloc e.off n }).fs, FndOK P f := by
                            cases fs.rt <;> exact hfsx0
                          apply ite_resOK (fun _ => hgo _ ms _ hft1.setDst_ok.answer_ok hfsx); intro _
                          cases c.ops.store ft1.g.pm _ z (.ptr 0 e) none with
                          | ok _ => exact hgo _ _ _ (PendAtOK.of_eq (by rw [answer_pendAt, setDst_pendAt]) hft1) hfsx
                          | error _ => exact fail_resOK hfsx
                | _ => exact fail_resOK hfs
          | _ => exact fail_resOK hfs
  | some i =>
    cases ms.get? q.alloc with
    | none => exact fail_resOK hfs
    | some pcell =>
      rcases pcell with ⟨cell, sp⟩
      apply ite_resOK
      · intro _
        cases ret with
        | none => exact fail_resOK hfs
        | some rt =>
          cases hc : constWriteFnd ft.g.t.ctx line pa a q n with
          | error _ => exact fail_resOK hfs
          | ok x =>
            have hfsx := FndOK.of_array_push hfs (constWriteFnd_fndOK hR hc)
            dsimp only; apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfsx); intro _
            cases c.zero rt with
            | ok _ => exact hgo _ ms _ hft.setDst_ok.answer_ok hfsx
            | error _ => exact fail_resOK hfsx
      · intro _
        let add32 : Bool := match op with
          | .air name => airOp == "add" && fk.isNone && w == 32 && (name.splitOn ".")[2]? == some "global"
          | _ => false
        have hpair : ∀ (p0 : FT × Acc),
            p0 = (let l : Loc := ⟨i.space, q.alloc, q.off.toNat⟩
              if !add32 then (ft, fs) else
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
              | none => (ft, fs)) →
            PendAtOK P p0.1 ∧ ∀ f ∈ p0.2.fs, FndOK P f := by
          intro p0 hp0; dsimp only at hp0
          cases hadd : !add32 with
          | true => rw [hadd] at hp0; simp only [↓reduceIte] at hp0; subst hp0; exact ⟨hft, hfs⟩
          | false =>
            rw [hadd] at hp0; simp only [Bool.false_eq_true, ↓reduceIte] at hp0
            cases hlast : ft.lastAdd with
            | none => rw [hlast] at hp0; subst hp0; exact ⟨hft, hfs⟩
            | some q0 =>
              rcases q0 with ⟨l0, line0⟩; rw [hlast] at hp0; dsimp only at hp0
              split at hp0; · subst hp0; exact ⟨hft, hfs⟩
              split at hp0; · subst hp0; exact ⟨hft, hfs⟩
              split at hp0; · subst hp0; exact ⟨hft, hfs⟩
              subst hp0; exact ⟨hft, FndOK.of_array_push hfs (FndOK.of_suspect rfl)⟩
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
            have hfs4 : ∀ f ∈ (let fs3 := match exp with
                | some (a, o, _) => if fs2.rt then fs2 else { fs2 with rt := readsTainted ms a o n }
                | none => fs2
                if fs3.rt then fs3 else { fs3 with rt := readsTainted ms q.alloc q.off n }).fs, FndOK P f := by
              rw [acc_rt_fs]; cases exp with | none => exact hfs2 | some pao => rw [acc_rt_fs]; exact hfs2
            cases hc1 : convAll c.annotated ft2 line aout (gep := gepOf a) with
            | error _ => exact fail_resOK hfs4
            | ok gfs =>
              dsimp only
              have hfs6 : ∀ (fs4 : Acc), (∀ f ∈ fs4.fs, FndOK P f) →
                  ∀ f ∈ (if n > 1 && (q.off.toNat + i.abase) % n != 0 then
                    { fs4 with fs := (fs4.fs ++ gfs).push (misFnd c.env.layout ft2.g.t.ctx line pa a (cohTy.getD (.int w)) q.alloc q.off n i.abase n) }
                  else { fs4 with fs := fs4.fs ++ gfs }).fs, FndOK P f := fun fs4 h4 => by
                cases (n > 1 && (q.off.toNat + i.abase) % n != 0) with
                | true => exact FndOK.of_array_push (FndOK.of_array_append h4 (convAll_fndOK hR hc1)) (misFnd_fndOK hR)
                | false => exact FndOK.of_array_append h4 (convAll_fndOK hR hc1)
              have hfs6' := hfs6 _ hfs4
              cases hc2 : convAll c.annotated _ line _ (some q.alloc) with
              | error _ => exact fail_resOK hfs6'
              | ok fnds =>
                apply fnextRequest_resOK hnext _ hfs6'
                intro p hp; simp only [Option.some.injEq] at hp; subst hp
                exact convAll_map_note_fndOK hR hc2 _
        have hpr := hpair _ rfl
        exact htail _ _ _ hpr.1 hpr.2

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
        (ms, { fs with mw := fs.mw + 1 }.stamp mw)).2.fs, FndOK P f := fun b _ _ => by
    cases b with | true => exact hfs | false => exact stamp_fndOK hR hfs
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
  unfold fnextTexCall; dsimp only
  cases Texture.call c.tex fs.tex ms name (c.env.layout.resolve ty) args _ ft.sh.path.high _ ft.g.t.ctx.tidx ft.g.t.ctx.tg ft.g.t.ctx.lid line with
  | error _ => exact fail_resOK hfs
  | ok o =>
    dsimp only
    cases hm : o.fnds.mapM (texFnd c.annotated ft line) with
    | error _ => exact fail_resOK hfs
    | ok new =>
      have hfs' : ∀ f ∈ fs.fs ++ new, FndOK P f :=
        FndOK.of_array_append hfs fun f hf => let ⟨_, _, htf⟩ := mem_array_mapM_except hm f hf; texFnd_fndOK hR htf
      cases o.ans with
      | now _ _ => exact hgo _ o.ms _ hft.setDst_ok.answer_ok hfs'
      | texel _ _ k =>
        refine ⟨hfs', hft, fun ft' bs hft' => ?_⟩
        dsimp only; cases k bs with | ok vs => exact PendAtOK.of_eq (setDst_pendAt ft' vs.2) hft' | error _ => exact hft'
      | write _ _ => exact ⟨hfs', hft⟩
      | rmw _ _ upd =>
        refine ⟨hfs', hft, fun ft' bs hft' => ?_⟩
        dsimp only; cases upd bs with | ok res => exact PendAtOK.of_eq (setDst_pendAt { ft' with quiet := true } res.2.2) hft' | error _ => exact hft'

theorem fnextMatLoad_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {args : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextMatLoad c nextF ft ins ty args line ms fs) := by
  unfold fnextMatLoad; dsimp only
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases ty with
  | vec n ety =>
    dsimp only
    cases matAddrs ft (c.cd.size ety) _ args 0 with | error _ => exact fail_resOK hfs | ok ma =>
    rcases ma with ⟨a, p0, p1⟩; dsimp only
    cases hel0 : elemLoad c ft a ety p0 line ms fs with | error _ => exact fail_resOK hfs | ok r0 =>
    rcases r0 with ⟨ft0, fs0, _, _⟩; obtain ⟨hfs0, hpa0⟩ := elemLoad_fndOK hR hfs hel0; dsimp only
    cases hel1 : elemLoad c ft0 a ety p1 line ms fs0 with | error _ => exact fail_resOK hfs | ok r1 =>
    rcases r1 with ⟨ft1, fs1, _, _⟩; obtain ⟨hfs1, hpa1⟩ := elemLoad_fndOK hR hfs0 hel1; dsimp only
    cases c.zero ety with
    | error _ => exact fail_resOK hfs
    | ok _ => exact hnext _ ms fs1 (PendAtOK.of_eq (hpa1.trans hpa0) hft).setDst_ok hfs1
  | _ => exact fail_resOK hfs

theorem fnextMatStore_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {args : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextMatStore c go ft ins args line ms fs) := by
  unfold fnextMatStore; dsimp only; split
  · next ft' ms' fs' ss hres =>
    have hpres : PendAtOK P ft' ∧ ∀ f ∈ fs'.fs, FndOK P f := by
      simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres
      cases h0 : args.getD 0 default with
      | vec es =>
        rw [h0] at hres; dsimp only at hres
        cases h1 : (es[0]? >>= Group.leafTy) with
        | none => rw [h1] at hres; cases hres
        | some ety =>
          rw [h1] at hres; dsimp only at hres
          sem_bind_cases hres with ma hma; rcases ma with ⟨a, p0, p1⟩
          sem_bind_cases hres with r0 hes0; rcases r0 with ⟨ms0, fs0, _⟩
          sem_bind_cases hres with r1 hes1; rcases r1 with ⟨ms1, fs1, _⟩; cases hres
          exact ⟨hft, elemStore_fndOK hR (elemStore_fndOK hR hfs hes0) hes1⟩
      | _ => rw [h0] at hres; cases hres
    cases GroupEval.storesY (M := Mem) ft'.g line ss with
    | inl y => exact ⟨hpres.2, lift_yieldOK hpres.1 y⟩
    | inr _ => exact hgo _ ms' fs' hpres.1 hpres.2
  · exact fail_resOK hfs

theorem fnextCall_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {e : ThreadEvent} {args : Array Val} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextCall c nextF go ft ins e args ms fs) := by
  unfold fnextCall; cases e with
  | call name ty _ line =>
    apply ite_resOK (fun _ => fault_resOK hfs hft); intro _
    apply ite_resOK (fun _ => fnextMatLoad_resOK hR hnext hft hfs); intro _
    apply ite_resOK (fun _ => fnextMatStore_resOK hR hgo hft hfs); intro _
    apply ite_resOK (fun _ => fnextTexCall_resOK hR hgo hft hfs); intro _
    apply ite_resOK (fun _ => ite_resOK (fun _ => done_resOK hfs hft) (fun _ => fail_resOK hfs)); intro _
    apply ite_resOK (fun _ => ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfs) (fun _ => fail_resOK hfs)); intro _
    apply ite_resOK (fun _ => by
      cases Raytracing.checkNoCustomIft c.rtHandles name args with
      | error _ => exact fail_resOK hfs
      | ok _ =>
        dsimp only; apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfs); intro _
        cases c.zero ty with | ok _ => exact hgo _ ms _ hft.setDst_ok.answer_ok hfs | error _ => exact fail_resOK hfs); intro _
    apply ite_resOK (fun _ => by
      cases (args[0]? : Option Val) with
      | some v0 =>
        cases v0 with
        | ptr _ q =>
          dsimp only; cases c.fcDefined.get? q.alloc with
          | some _ => exact hgo _ ms _ hft.setDst_ok.answer_ok hfs
          | none => exact fail_resOK hfs
        | _ => exact fail_resOK hfs
      | none => exact fail_resOK hfs); intro _
    apply ite_resOK
    · intro _
      cases args.getD 1 default with
      | ptr _ q =>
        apply ite_resOK
        · intro _
          dsimp only
          split
          · exact fail_resOK hfs
          · next x hfnd =>
            have hx' : FndOK P x := by
              split at hfnd
              · split at hfnd
                · exact constWriteFnd_fndOK hR hfnd
                · exact accessFnd_fndOK hR hfnd
              · split at hfnd
                · exact constWriteFnd_fndOK hR hfnd
                · exact accessFnd_fndOK hR hfnd
            split
            · exact fail_resOK hfs
            · exact hgo _ ms { fs with fs := fs.fs.push x } hft.setDst_ok.answer_ok (FndOK.of_array_push hfs hx')
        · intro _
          cases memWrites c ft ins args ms true with
          | error _ => exact fail_resOK hfs
          | ok _ => exact fnextRequest_resOK hnext hft.setDst_ok (by rw [nanCopy_fs]; exact hfs)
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
              dsimp only; cases hc : constWriteFnd ft.g.t.ctx line ft.sh.path _ q n with
              | error _ => exact fail_resOK hfs
              | ok _ => exact hgo _ ms _ hft.answer_ok (FndOK.of_array_push hfs (constWriteFnd_fndOK hR hc))
            | none => exact fail_resOK hfs
          | _ => exact fail_resOK hfs
        | none => exact fail_resOK hfs
      · intro _
        apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok (FndOK.of_array_push hfs (memcpyOverlapFnd_fndOK hR))); intro _
        cases memWrites c ft ins args ms true with
        | error _ => exact fail_resOK hfs
        | ok _ => exact fnextRequest_resOK hnext hft (by rw [nanCopy_fs]; exact hfs)
  | _ => exact fnextRequest_resOK hnext hft hfs

theorem fnextPrivMat_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {name : String} {ty : Ty} {opnds : Array Opnd}
    {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextPrivMat c go ft ins name ty opnds ms fs) := by
  unfold fnextPrivMat; dsimp only; split
  · next ft' ms' fs' hres =>
    have hpres : PendAtOK P ft' ∧ ∀ f ∈ fs'.fs, FndOK P f := by
      simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres
      cases hsub : hasSub name "_load" with
      | true =>
        simp only [hsub, ↓reduceIte] at hres
        cases hty : c.env.layout.resolve ty with
        | vec n ety =>
          rw [hty] at hres; dsimp only at hres
          sem_bind_cases hres with ma hma; rcases ma with ⟨a, p0, p1⟩
          sem_bind_cases hres with r0 hel0; rcases r0 with ⟨ft0, fs0, _, _⟩
          obtain ⟨hfs0, hpa0⟩ := elemPrivLoad_fndOK hR hfs hel0
          sem_bind_cases hres with r1 hel1; rcases r1 with ⟨ft1, fs1, _, _⟩
          obtain ⟨hfs1, hpa1⟩ := elemPrivLoad_fndOK hR hfs0 hel1; cases hres
          exact ⟨PendAtOK.of_eq (by rw [skip_pendAt, hpa1, hpa0]) hft, hfs1⟩
        | _ => rw [hty] at hres; cases hres
      | false =>
        simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hres
        cases h0 : (opnds.map (fetch ft.g.t.regs)).getD 0 default with
        | vec es =>
          rw [h0] at hres; dsimp only at hres
          cases h1 : (es[0]? >>= Group.leafTy) with
          | none => rw [h1] at hres; cases hres
          | some ety =>
            rw [h1] at hres; dsimp only at hres
            sem_bind_cases hres with ma hma; rcases ma with ⟨a, p0, p1⟩
            sem_bind_cases hres with r0 hes0; rcases r0 with ⟨pm0, ms0, fs0⟩
            sem_bind_cases hres with r1 hes1; rcases r1 with ⟨pm1, ms1, fs1⟩; cases hres
            exact ⟨PendAtOK.of_eq (by rw [skip_pendAt]) hft, elemPrivStore_fndOK hR (elemPrivStore_fndOK hR hfs hes0) hes1⟩
        | _ => rw [h0] at hres; cases hres
    exact hgo ft' ms' fs' hpres.1 hpres.2
  · exact fail_resOK hfs

theorem fnextGoTail_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {o : Eval.Out Concrete.Priv Unit} {sh' : TSh} {acc divs : Array Monitor.Finding}
    {ms : MemShs} {fs : Acc} {tracked : Bool} {proof : Option Proof}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoTail c nextF go ft ins o sh' acc divs ms fs tracked proof) := by
  unfold fnextGoTail
  have hft1 : PendAtOK P (if tracked then { ft with proof } else ft) := by cases tracked <;> exact hft
  have hmain : ∀ (ft1 : FT) (o : Eval.Out Concrete.Priv Unit), PendAtOK P ft1 →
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
                let size := ((pm.mem.get? (q.alloc - pm.base + firstId)).map (·.size)).getD 0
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
          let args := match ins.op with | .sync _ _ as _ => as | _ => #[]
          let shs := args.map (shOf ft.sh.regs)
          fnextRequest c nextF { ft with collIn := if shs.all exactSh then #[] else shs } e ms fs
        | .atomic op ty ptr vals line => fnextAtomic c nextF go ft ins op ty ptr vals line ms fs
        | .call _ _ args _ => fnextCall c nextF go ft ins e args ms fs
        | .fence .. => fnextRequest c nextF { ft with fence := some (fenceSem ins.op) } e ms fs) := by
    intro ft1 o hft1
    apply ite_resOK (fun _ => by cases o <;> exact fault_resOK hfs hft1); intro _
    cases o with
    | next t' pm _ =>
      have hmis : ∀ (ty : Ty) (a : Opnd) (al? : Option Nat),
          ∀ f ∈ (match al? with
            | some al => match fetch t'.regs a with
              | .ptr 0 q =>
                if al > 1 && q.off % al != 0 then
                  let size := ((pm.mem.get? (q.alloc - pm.base + firstId)).map (fun (a : Alloc) => a.size)).getD 0
                  let f := misFnd c.env.layout t'.ctx ins.line sh'.path (shOf sh'.regs a).summary ty
                    q.alloc q.off (c.cd.size ty) 0 al
                  let f := { f with allocaLine := ft1.allocas.get? q.alloc, allocaSize := size }
                  { fs with fs := fs.fs.push f }
                else fs
              | _ => fs
            | none => fs).fs, FndOK P f := fun ty a al? => by
        cases al? with
        | none => exact hfs
        | some al =>
          dsimp only; split
          · split
            · exact FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule]))
            · exact hfs
          · exact hfs
      cases ins.op with
      | store ty _ a al? =>
        cases al? with
        | none => exact hgo _ ms _ hft1 (by rw [nanStore_fs]; exact hfs)
        | some al => exact hgo _ ms _ hft1 (by rw [nanStore_fs]; exact hmis ty a (some al))
      | ext name _ as =>
        dsimp only; split
        · exact hgo _ ms fs hft1 hfs
        · have hfs2 : ∀ (b1 b2 : Bool) (f1 f2 : Fnd), FndOK P f1 → FndOK P f2 →
              ∀ f ∈ (let fs := if !b1 then fs else { fs with fs := fs.fs.push f1 }
                     if !b2 then fs else { fs with fs := fs.fs.push f2 }).fs, FndOK P f := fun b1 b2 f1 f2 hf1 hf2 => by
            cases b1 <;> cases b2 <;> dsimp only
            · exact hfs
            · exact FndOK.of_array_push hfs hf2
            · exact FndOK.of_array_push hfs hf1
            · exact FndOK.of_array_push (FndOK.of_array_push hfs hf1) hf2
          cases memWrites c { ft1 with g := { ft1.g with t := t', pm }, sh := sh' } ins (as.map (fetch t'.regs)) ms false with
          | ok ms' => exact hgo _ ms' _ hft1 (by rw [nanCopy_fs]; exact hfs2 _ _ _ _ (FndOK.of_suspect rfl) (memcpyOverlapFnd_fndOK hR))
          | error _ => exact fail_resOK (hfs2 _ _ _ _ (FndOK.of_suspect rfl) (memcpyOverlapFnd_fndOK hR))
      | load ty a al? =>
        cases al? with
        | none =>
          refine hgo _ ms _ (PendAtOK.of_eq (noteOrigin_pendAt ..) hft1) ?_
          dsimp only; split; exact hfs; cases fetch t'.regs a <;> exact hfs
        | some al =>
          refine hgo _ ms _ (PendAtOK.of_eq (noteOrigin_pendAt ..) hft1) ?_
          dsimp only; split; exact hmis ty a (some al)
          have hm := hmis ty a (some al)
          cases hfa : fetch t'.regs a with
          | ptr as q => cases as <;> simpa only [hfa] using hm
          | _ => simpa only [hfa] using hm
      | ibin _ _ _ _ _ | cast _ _ _ _ _ _ =>
        refine hgo _ ms _ ?_ hfs
        split; exact PendAtOK.of_eq (narrow_pendAt ..) hft1; exact hft1
      | alloca _ _ _ =>
        refine hgo _ ms _ ?_ hfs
        cases t'.regs[ins.dst]? with | none => exact hft1 | some v => cases v <;> exact hft1
      | _ => exact hgo _ ms _ hft1 hfs
    | stop e t' pm _ =>
      cases e with
      | fault _ _ => exact fnextFaulted_resOK hR hgo hft1 hfs
      | done _ => exact done_resOK hfs hft1
      | load _ _ _ _ => exact fnextLoad_resOK hR hnext hgo hft1 hfs
      | store _ _ _ _ _ => exact fnextStore_resOK hR hnext hgo hft1 hfs
      | barrier _ _ _ _ | simd _ _ _ _ | fence _ _ _ => exact fnextRequest_resOK hnext hft1 hfs
      | atomic _ _ _ _ _ => exact fnextAtomic_resOK hR hnext hgo hft1 hfs
      | call _ _ _ _ => exact fnextCall_resOK hR hnext hgo hft1 hfs
  cases tracked with
  | false => dsimp only; exact hmain ft o hft
  | true =>
    cases proof with
    | none => dsimp only; exact hmain { ft with proof := none } o hft
    | some p =>
      cases o with
      | next t' pm _ =>
        dsimp only
        cases p.result.isSome with
        | true => simp only [↓reduceIte]; exact fault_resOK hfs hft
        | false =>
          cases hbr : (ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) with
          | true => simp only [Bool.and_true, ↓reduceIte]; exact hgo _ ms fs hft hfs
          | false => simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hmain { ft with proof := some p } (.next t' pm _) hft
      | stop e t' pm _ =>
        dsimp only
        cases p.result.isSome with
        | true => simp only [↓reduceIte]; exact fault_resOK hfs hft
        | false => exact hmain { ft with proof := some p } (.stop e t' pm _) hft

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
  dsimp only; split
  · exact fail_resOK hfs
  · next new hc =>
    have hnew : ∀ f ∈ new, FndOK P f := by
      split at hc
      · cases hc; intro _ hm; simp at hm
      · split at hc
        · cases hc; intro _ hm; simp at hm
        · exact convAll_fndOK hR hc
    have hfs5 := FndOK.of_array_append hfs hnew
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
  have hfs_tr : ∀ (fsa : Acc) (o : Eval.Out Concrete.Priv Unit), (∀ f ∈ fsa.fs, FndOK P f) →
      ∀ f ∈ (match fsa.tr with
       | some w =>
         if w.hit || !w.cur then fsa else
         let reg := match o with
           | .next .. =>
             if ins.op matches .ret .. ||
                 (match ins.op with | .ext name _ _ => name == "airlean.indirect_call" | _ => false)
             then 0 else ins.dst
           | .stop e .. => match e with | .load .. | .atomic .. => ins.dst | _ => 0
         { fsa with tr := some { w with pend := some (ins.line, reg, w.n0) } }
       | none => fsa).fs, FndOK P f := fun fsa _ hfa => by
    cases fsa.tr with | none => exact hfa | some _ => dsimp only; split <;> exact hfa
  have hfs_ret : ∀ f ∈ (if ins.op matches .ret .. then { fs with frees := fs.frees + ft.g.t.allocs.length } else fs).fs, FndOK P f := by
    split <;> exact hfs
  have hfs_ovf : ∀ (fsa : Acc), (∀ f ∈ fsa.fs, FndOK P f) → ∀ (o : Eval.Out Concrete.Priv Unit) (sh' : TSh),
      ∀ f ∈ (match o, ins.op with
       | .next t' pm a, .ibin .. | .next t' pm a, .cast .fptosi .. | .next t' pm a, .cast .fptoui .. | .next t' pm a, .ext .. =>
         let v := t'.regs.getD ins.dst default
         if !Finder.hasPoison v then (o, sh', fsa) else
         match pyBits c.ops t'.regs ins.op v with
         | some (x, msgs) =>
           let (s, ovf) := tagOvf ins.line msgs fsa.ovf (sh'.regs.getD ins.dst .exact)
           (.next { t' with regs := t'.regs.setIfInBounds ins.dst x } pm a, { sh' with regs := sh'.regs.setIfInBounds ins.dst s }, { fsa with ovf })
         | none => (o, sh', fsa)
       | .next .., .load .. =>
         if nanPriv != some true then (o, sh', fsa) else (o, { sh' with regs := sh'.regs.modify ins.dst Shd.approx }, fsa)
       | .next t' pm a, .gep _ _ b _ _ =>
         match fetch t'.regs b, t'.regs.getD ins.dst default with
         | .ptr _ pb, .ptr as q =>
           if !gepFar pb q then (o, sh', fsa) else
           (.next { t' with regs := t'.regs.setIfInBounds ins.dst (.ptr as ⟨0, wild⟩) } pm a,
            { sh' with regs := sh'.regs.setIfInBounds ins.dst (taintSh (sh'.regs.getD ins.dst .exact)) }, fsa)
         | _, _ => (o, sh', fsa)
       | _, _ => (o, sh', fsa)).2.2.fs, FndOK P f := fun fsa hfa o sh' => by
    split
    all_goals first
      | exact hfa
      | (dsimp only; split; exact hfa; cases pyBits _ _ _ _ <;> exact hfa)
      | (split <;> exact hfa)
      | (split; split <;> exact hfa; exact hfa)
  dsimp only; split
  · exact fail_resOK (hfs_tr _ _ hfs_ret)
  · apply fnextGoPost_resOK hR hnext hgo hft
    apply hfs_ovf
    have hst : ∀ (fs2 : Acc) (mw' : UInt8) (o : Eval.Out Concrete.Priv Unit), (∀ f ∈ fs2.fs, FndOK P f) →
        let fs3 := if mw' > fs2.lvl || fs2.stamped != fs2.fs.size then fs2.stamp mw' else fs2
        ∀ f ∈ (if mw == 0 || fs3.lvl == 0 || o matches .stop (.store ..) _ _ _ then fs3 else { fs3 with mw := fs3.mw + mw }).fs, FndOK P f := by
      intro fs2 mw' o h2
      have h3 : ∀ f ∈ (if mw' > fs2.lvl || fs2.stamped != fs2.fs.size then fs2.stamp mw' else fs2).fs, FndOK P f := by
        cases (mw' > fs2.lvl || fs2.stamped != fs2.fs.size) with
        | true => exact stamp_fndOK hR h2
        | false => exact h2
      dsimp only
      cases (mw == 0 || (if mw' > fs2.lvl || fs2.stamped != fs2.fs.size then fs2.stamp mw' else fs2).lvl == 0 || o matches .stop (.store ..) _ _ _) <;> exact h3
    exact hst _ _ _ (hfs_tr _ _ hfs_ret)

theorem fnextGoBody_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoBody c nextF go ft ms fs) := by
  unfold fnextGoBody
  apply ite_resOK
  · intro _; dsimp only; split
    · exact fail_resOK hfs
    · exact ite_resOK (fun _ => fault_resOK hfs hft) (fun _ => hgo _ ms fs hft hfs)
  · intro _
    apply ite_resOK (fun _ => ite_resOK (fun _ => fail_resOK hfs) (fun _ => tensorGo_resOK hR hft hfs)); intro _
    dsimp only; split
    · exact fnextPrivMat_resOK hR hgo hft hfs
    · apply ite_resOK (fun _ => fail_resOK hfs); intro _
      split
      · apply fail_resOK; repeat' (first | exact hfs | dsimp only | split)
      · next ms1 fs1 htb =>
        apply fnextGoStep_resOK hR hnext hgo hft
        rw [texBranch_fs htb]; repeat' (first | exact hfs | dsimp only | split)

theorem fnextGo_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg}
    {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGo c nextF go ft ms fs) := by
  unfold fnextGo; exact fnextGoBody_resOK hR hnext hgo hft (by cases fs.tr <;> exact hfs)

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
    dsimp only [tri]; cases hpa : ft.pendAt with
    | none => exact ⟨hft, hfs⟩
    | some p => dsimp only; cases p.got with | none => exact ⟨hft, hfs⟩ | some _ => exact atomicDone_pres (hft p hpa) hfs
  change ResOK P (if tri.1.g.spinning then ⟨lift tri.1 (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap tri.1.g), tri.2.1, tri.2.2, tri.1⟩
    else match tri.1.g.stage with
    | .run => go tri.1 tri.2.1 tri.2.2
    | .mload ety n _ [] got =>
      match c.zero ety with
      | .ok z =>
        let got := got ++ Array.replicate (2 - got.size) z
        go { tri.1 with g := GroupEval.resumed tri.1.g (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety)))) } tri.2.1 tri.2.2
      | .error _ => fail "zero value" tri.2.1 tri.2.2
    | _ => ⟨lift tri.1 (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap tri.1.g), tri.2.1, tri.2.2, tri.1⟩)
  obtain ⟨hft1, hfs1⟩ := h1
  apply ite_resOK (fun _ => ⟨hfs1, lift_yieldOK hft1 _⟩); intro _
  cases tri.1.g.stage with
  | run => exact hgo tri.1 tri.2.1 tri.2.2 hft1 hfs1
  | mload ety _ _ rest _ =>
    cases rest with
    | nil => dsimp only; cases c.zero ety with | ok _ => exact hgo _ tri.2.1 tri.2.2 hft1 hfs1 | error _ => exact fail_resOK hfs1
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
