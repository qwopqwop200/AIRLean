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
  stable : ∀ f c m, P f → P { f with count := c, mw := m }
  race : ∀ info : RaceDet.Info, (!(info.suffix matches .wwBenign)) = true → P (raceFnd info true)
  barrier : ∀ f : Fnd, f.kind = "barrier-divergence" →
    (f.rule = "barrier-divergence" ∨ f.rule = "simdgroup-barrier-divergence" ∨ f.rule = "tensor-op-uniform") →
    f.raceUse = none → f.definite = true → P f
  rule : ∀ f : Fnd, f.raceUse = none → f.definite = true → isFinderDefRule f.rule → P f

/-- A finding `f` is either a `raceUse` (upgraded to `raceFnd` by `Run.add`) or satisfies `P` when DEFINITE. -/
def FndOK (P : Fnd → Prop) (f : Fnd) : Prop :=
  f.raceUse = none → f.definite = true → P f

/-- Every pending atomic finding carried by thread `ft` (`ft.pendAt`) satisfies `FndOK P`. -/
def PendAtOK (P : Fnd → Prop) (ft : FT) : Prop :=
  ∀ p, ft.pendAt = some p → ∀ f ∈ p.fnds, FndOK P f

/-- Every pending atomic finding carried by a thread yield (state + continuation) satisfies `PendAtOK P`. -/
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
    intro l; induction l with | nil => exact fun _ => rfl | cons x _ ih => exact fun ft0 => (ih _).trans (hone ft0 x.summary false)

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
    ∀ f ∈ a.push x, FndOK P f := fun f hf => (Array.mem_push.mp hf).elim (ha f) (· ▸ hx)

/-! ## Pure helpers for `Acc.stamp`, `Array.mapM`, and finding constructors -/

theorem mem_stamp_fs_aux (a : Acc) (l : UInt8) :
    ∀ f' ∈ (a.stamp l).fs, ∃ f ∈ a.fs, f' = f ∨ f' = { f with mw := some a.lvl } := by
  unfold Acc.stamp; dsimp only; split
  · exact fun f' hf' => ⟨f', hf', .inl rfl⟩
  · refine ProofUtil.foldl_modify_pres
      (I := fun fs => ∀ g ∈ fs, ∃ f ∈ a.fs, g = f ∨ g = { f with mw := some a.lvl })
      id (fun _ f => { f with mw := some a.lvl }) (fun fs i hfs g hg => ?_) _ a.fs (fun g hg => ⟨g, hg, .inl rfl⟩)
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hg
    have hk0 : k < fs.size := by simpa [Array.size_modify] using hk
    rw [Array.getElem_modify]; split
    · rcases hfs fs[k] (Array.getElem_mem hk0) with ⟨f, hf, h1 | h1⟩ <;> exact ⟨f, hf, .inr (by rw [h1])⟩
    · exact hfs fs[k] (Array.getElem_mem hk0)

theorem stamp_fndOK {P : Fnd → Prop} (hR : RuleOK P) {a : Acc} {l : UInt8}
    (ha : ∀ f ∈ a.fs, FndOK P f) : ∀ f ∈ (a.stamp l).fs, FndOK P f := fun f' hf' => by
  rcases mem_stamp_fs_aux a l f' hf' with ⟨g, hg, rfl | rfl⟩; exact ha _ hg; exact (ha _ hg).mw hR (some a.lvl)

theorem mem_array_mapM_except {α β ε : Type} {f : α → Except ε β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  have hl : xs.toList.mapM f = .ok ys.toList := by
    have := @Array.toList_mapM (Except ε) _ _ _ _ f xs; rw [h] at this; simpa [Functor.map, Except.map] using this.symm
  suffices ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y by
    intro y hy; obtain ⟨x, hx, hfx⟩ := this xs.toList ys.toList hl y (Array.mem_toList_iff.mpr hy)
    exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩
  intro l; induction l with
  | nil => intro r hr y hy; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hr; subst hr; cases hy
  | cons a l ih =>
    intro r hr y hy; simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hr
    cases hfa : f a with
    | error _ => rw [hfa] at hr; cases hr
    | ok b =>
      rw [hfa] at hr; cases hfl : l.mapM f with
      | error _ => rw [hfl] at hr; cases hr
      | ok bs =>
        rw [hfl] at hr; cases hr
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨a, List.mem_cons_self, hfa⟩
        · obtain ⟨x, hx, hfx⟩ := ih bs hfl y hy'; exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem badRule_isFinderDefRule (k : Kind) : isFinderDefRule (badRule k) := by cases k <;> simp [badRule, isFinderDefRule]

/-- Every finding returned by `conv` either has `raceUse ≠ none`, is SUSPECT, or has a valid
finder rule ID (`isFinderDefRule`). In particular, `Basis.unknown` (`"gep-roundtrip"`) can never
be DEFINITE because `Basis.unknown.Holds = False`. -/
theorem conv_rule_ok {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {m : Monitor.Finding} {f : Fnd} (h : conv ann ft line ua gep acc m = .ok f) :
    f.raceUse = none → f.definite = true → isFinderDefRule f.rule := by
  intro hru hd
  have hb : (m.tier == .definite) = true → m.basis.Holds := fun e => m.sound (by simpa using e)
  unfold conv at h; simp only [stop] at h; cases hbas : m.basis with
  | use p s u =>
    rw [hbas] at h; dsimp only at h; cases hsb : s.bad with
    | none => rw [hsb] at h; cases h
    | some b =>
      rw [hsb] at h; dsimp only at h
      repeat' (first | (cases h; first | (dsimp only at hru; cases hru; done) | (dsimp only; exact badRule_isFinderDefRule b.kind)) | split at h)
      all_goals try cases h
  | div _ _ | divOverflow _ _ _ | unreachable _ => rw [hbas] at h; cases h; simp [isFinderDefRule]
  | access _ _ => rw [hbas] at h; cases h
  | unknown =>
    rw [hbas] at h; dsimp only at h; repeat' (first | cases h | split at h)
    have hh := hb hd; rw [hbas] at hh; exact hh.elim

theorem convAll_rule_ok {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {fs : Array Fnd} (h : convAll ann ft line ms ua gep acc = .ok fs) :
    ∀ f ∈ fs, f.raceUse = none → f.definite = true → isFinderDefRule f.rule := fun f hf =>
  let ⟨_, _, hm⟩ := mem_array_mapM_except h f hf; conv_rule_ok hm

theorem convAll_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat} {ft : FT} {line : Nat}
    {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {fs : Array Fnd} (h : convAll ann ft line ms ua gep acc = .ok fs) :
    ∀ f ∈ fs, FndOK P f := fun f hf hru hd => hR.rule f hru hd (convAll_rule_ok h f hf hru hd)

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
  unfold nullFnd? at h; dsimp only at h; split at h; cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule]); cases h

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
    | some _ =>
      rw [hf] at h; sem_bind_cases h with x hc
      cases hx : x.raceUse <;> rw [hx] at h <;> dsimp only at h <;> cases h
      · intro hru hd; have hd' := hd; simp only [Bool.and_eq_true] at hd'
        have hr := conv_rule_ok hc hx hd'.1; exact hR.rule _ hru hd hr
      · intro hru; simp at hru
  | oob _ _ _ _ _ => unfold texFnd at h; cases h; exact FndOK.of_suspect rfl
  | race _ _ _ _ _ _ _ _ _ _ => unfold texFnd at h; cases h; exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

/-! ## Shared `Acc` / `FndOK` / helper combinators -/

theorem nanStore_fs (fs : Acc) (v a : Val) : (nanStore fs v a).fs = fs.fs := by
  unfold nanStore; cases a <;> try rfl
  dsimp only; split <;> rfl

theorem nanCopy_fs (fs : Acc) (ins : PI) (args : Array Val) : (nanCopy fs ins args).fs = fs.fs := by
  unfold nanCopy; split <;> try rfl
  split <;> rfl

theorem texBranch_fs {c : Cfg} {ft : FT} {ins : PI} {mw : Nat} {ms ms' : MemShs} {fs fs' : Acc}
    (h : texBranch c ft ins mw ms fs = .ok (ms', fs')) : fs'.fs = fs.fs := by
  unfold texBranch at h; dsimp only at h; split at h; cases h; rfl
  cases hfn : c.mp.fns[ft.g.t.fn]? with
  | none => rw [hfn] at h; cases h
  | some mfo => rw [hfn] at h; cases mfo with | none => cases h | some _ => sem_bind_cases h with a ha; cases h; rfl

theorem narrow_pendAt (code : Array PI) (ft : FT) (ins : PI) : (narrow code ft ins).pendAt = ft.pendAt := by
  unfold narrow; repeat' (first | rfl | dsimp only | split)

private theorem convPreFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {line : Nat}
    {pa : Path} {a : Sh} {mk : Except String Fnd} {fs : Array Fnd}
    (hmk : ∀ x, mk = .ok x → FndOK P x) (h : convPreFnd c ft line pa a mk = .ok fs) :
    ∀ f ∈ fs, FndOK P f := by
  unfold convPreFnd at h; simp only [bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  next pre hc =>
    cases hx : mk with
    | error _ => rw [hx] at h; cases h
    | ok x => rw [hx] at h; cases h; exact FndOK.of_array_push (convAll_fndOK hR hc) (hmk x hx)

private theorem pushMis_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {line : Nat}
    {pa : Path} {a : Sh} {ty : Ty} {q : Ptr} {n abase al : Nat} {fs : Array Fnd}
    (hfs : ∀ f ∈ fs, FndOK P f) : ∀ f ∈ pushMis c ft line pa a ty q n abase al fs, FndOK P f := by
  unfold pushMis; split; exact FndOK.of_array_push hfs (misFnd_fndOK hR); exact hfs

private theorem privMisPush_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {pm : Concrete.Priv}
    {line : Nat} {pa : Path} {a : Sh} {ty : Ty} {q : Ptr} {al : Nat} {alLine : Option Nat} {fs : Array Fnd}
    (hfs : ∀ f ∈ fs, FndOK P f) : ∀ f ∈ privMisPush c ft pm line pa a ty q al alLine fs, FndOK P f := by
  unfold privMisPush; split
  · exact FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [misFnd, isFinderDefRule]))
  · exact hfs

private theorem loadMemSh_pres (c : Cfg) (ft : FT) (ety : Ty) (q : Ptr) (n line : Nat) (ms : MemShs) (fs : Acc) :
    (loadMemSh c ft ety q n line ms fs).1.pendAt = ft.pendAt ∧
    (loadMemSh c ft ety q n line ms fs).2.1.fs = fs.fs := by
  unfold loadMemSh; exact ⟨noteOrigin_pendAt ft line _ true, by cases fs.rt <;> rfl⟩

private theorem addrTaintStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {mf? : Option MFn}
    {aop : Opnd} {a : Sh} {v p : Val} {ms : MemShs} {fs : Acc} {checkLvl : Bool}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ∀ f ∈ (addrTaintStore c ft mf? aop a v p ms fs checkLvl).2.fs, FndOK P f := by
  unfold addrTaintStore; cases mf? with
  | none => dsimp only; split <;> exact stamp_fndOK (l := 2) hR (by rw [nanStore_fs]; exact hfs)
  | some mf => dsimp only; split <;> exact stamp_fndOK (l := (addrTaint c.env mf ft.g.t.regs ft.sh.regs ft.sh.path aop a ms).2) hR (by rw [nanStore_fs]; exact hfs)

private theorem reportStoreBad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {line : Nat}
    {pa : Path} {alloc space : Nat} {off : Int} {n : Nat} {sv : Shd} {lt? : Option LTree}
    {fnds : Array Fnd} {sv' : Shd} (h : reportStoreBad c ft line pa alloc space off n sv lt? = .ok (fnds, sv')) :
    ∀ f ∈ fnds, FndOK P f := by
  unfold reportStoreBad at h; dsimp only at h; simp only [pure, Except.pure] at h
  sem_bind_cases h with xs hc; cases h
  intro f hf; obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
  exact fun hru hd => hR.rule _ hru hd (convAll_rule_ok hc x hx hru hd)

private theorem privOobFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ctx : ThreadCtx} {w : Bool}
    {line : Nat} {pa : Path} {a : Sh} {id : Nat} {off : Int} {msz al size : Nat} :
    FndOK P (privOobFnd ctx w line pa a id off msz al size) :=
  FndOK.of_rule hR rfl (by simp [privOobFnd, isFinderDefRule])

private theorem privDeadFnd_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ft : FT} {pm : Concrete.Priv}
    {w : Bool} {line : Nat} {pa : Path} {a : Sh} {id al n : Nat} {off : Int} {frees : Nat}
    {defFlag : Bool} {x : Fnd} (h : privDeadFnd ft pm w line pa a id al n off frees defFlag = some x) :
    FndOK P x := by
  unfold privDeadFnd at h; dsimp only at h; split at h; cases h; cases h
  exact FndOK.of_rule hR rfl (by simp [isFinderDefRule])

private theorem convAll_map_def_fndOK {P : Fnd → Prop} (hR : RuleOK P) {ann : Std.HashSet Nat}
    {ft : FT} {line : Nat} {ua : Option Nat} {gep : Option Nat} {acc : Option (Ptr × Nat)}
    {ms : Array Monitor.Finding} {xs : Array Fnd} (hc : convAll ann ft line ms ua gep acc = .ok xs)
    (b : Bool) : ∀ f ∈ xs.map (fun (x : Fnd) => { x with definite := x.definite && b }), FndOK P f := fun f hf => by
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hf
  exact fun hru hd => by simp only [Bool.and_eq_true] at hd; exact hR.rule _ hru (by simp [hd.1, hd.2]) (convAll_rule_ok hc x hx hru hd.1)

/-! ## `elemLoad`, `elemStore`, `elemPrivLoad`, `elemPrivStore` -/

theorem elemLoad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft ft' : FT} {a : Sh}
    {ety : Ty} {p : Val} {line : Nat} {ms : MemShs} {fs fs' : Acc} {shd : Shd} {l? : Option Loc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (h : elemLoad c ft a ety p line ms fs = .ok (ft', fs', shd, l?)) :
    (∀ f ∈ fs'.fs, FndOK P f) ∧ ft'.pendAt = ft.pendAt := by
  unfold elemLoad at h; simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases p with
  | ptr _ q =>
    dsimp only at h; split at h; · cases h
    split at h; · cases h
    cases hsa : sharedAcc c q (c.cd.size ety) with
    | none =>
      rw [hsa] at h; cases hn : convPreFnd c ft line ft.sh.path a (accessFnd ft.g.t.ctx "oob-read" line ft.sh.path a q (c.cd.size ety)) with
      | error _ => rw [hn] at h; cases h
      | ok new => rw [hn] at h; cases h; exact ⟨FndOK.of_array_append hfs (convPreFnd_fndOK hR (fun _ => accessFnd_fndOK hR) hn), rfl⟩
    | some i =>
      rw [hsa] at h; cases hc : convAll c.annotated ft line (addrUse false line ft.sh.path a #[]).1 (gep := gepOf a) (acc := some (q, c.cd.size ety)) with
      | error _ => rw [hc] at h; cases h
      | ok raw =>
        rw [hc] at h; cases hl : GroupEval.locOf (Val.ptr _ q) with
        | error _ => rw [hl] at h; cases h
        | ok l =>
          rw [hl] at h; cases h
          have hlm := loadMemSh_pres c ft ety q (c.cd.size ety) line ms fs
          exact ⟨by rw [hlm.2]; exact FndOK.of_array_append hfs (pushMis_fndOK hR (convAll_fndOK hR hc)), hlm.1⟩
  | _ => cases h

theorem elemStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {a : Sh}
    {aop : Opnd} {ety : Ty} {v : Val} {sv : Shd} {p : Val} {line : Nat} {ms ms' : MemShs}
    {fs fs' : Acc} {ss? : Option (List (Loc × ByteArray))}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (h : elemStore c ft a aop ety v sv p line ms fs = .ok (ms', fs', ss?)) :
    ∀ f ∈ fs'.fs, FndOK P f := by
  unfold elemStore at h; simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hfs2 := addrTaintStore_fndOK hR (c := c) (ft := ft) (mf? := (c.mp.fns[ft.g.t.fn]?).getD none)
    (aop := aop) (a := a) (v := v) (p := p) (ms := ms) (checkLvl := false) hfs
  cases p with
  | ptr _ q =>
    dsimp only at h; split at h; · cases h
    cases hsa : sharedAcc c q (c.cd.size ety) with
    | none =>
      rw [hsa] at h; cases hn : convPreFnd c ft line ft.sh.path a (accessFnd ft.g.t.ctx "oob-write" line ft.sh.path a q (c.cd.size ety)) with
      | error _ => rw [hn] at h; cases h
      | ok new => rw [hn] at h; cases h; exact FndOK.of_array_append hfs2 (convPreFnd_fndOK hR (fun _ => accessFnd_fndOK hR) hn)
    | some i =>
      rw [hsa] at h; dsimp only at h; split at h
      · cases hn : convPreFnd c ft line ft.sh.path a (constWriteFnd ft.g.t.ctx line ft.sh.path a q (c.cd.size ety)) with
        | error _ => rw [hn] at h; cases h
        | ok new => rw [hn] at h; cases h; exact FndOK.of_array_append hfs2 (convPreFnd_fndOK hR (fun _ => constWriteFnd_fndOK hR) hn)
      · cases hc : convAll c.annotated ft line (addrUse true line ft.sh.path a #[]).1 (gep := gepOf a) (acc := some (q, c.cd.size ety)) with
        | error _ => rw [hc] at h; cases h
        | ok raw =>
          rw [hc] at h; cases hlt : ltree c.env.layout 64 ety 0 with
          | none => rw [hlt] at h; cases h
          | some lt =>
            rw [hlt] at h; dsimp only at h
            cases hrsb : reportStoreBad c ft line ft.sh.path q.alloc i.space q.off (c.cd.size ety) (if (addrUse true line ft.sh.path a #[]).2 || ft.sh.path.high then sv.raise else sv) (some lt) with
            | error _ => rw [hrsb] at h; cases h
            | ok rsb =>
              rw [hrsb] at h; dsimp only at h; split at h
              · cases h
                exact FndOK.of_array_append hfs2 (FndOK.of_array_append (pushMis_fndOK hR (convAll_fndOK hR hc))
                  (reportStoreBad_fndOK hR hrsb))
              · cases h
  | _ => cases h

theorem elemPrivLoad_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft ft' : FT} {a : Sh}
    {ety : Ty} {p : Val} {line : Nat} {ms : MemShs} {fs fs' : Acc} {v : Val} {shd : Shd}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (h : elemPrivLoad c ft a ety p line ms fs = .ok (ft', fs', v, shd)) :
    (∀ f ∈ fs'.fs, FndOK P f) ∧ ft'.pendAt = ft.pendAt := by
  unfold elemPrivLoad at h; simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases p with
  | ptr as q =>
    cases as with
    | succ _ => cases h
    | zero =>
      simp only [Nat.zero_eq] at h; split at h; · cases h
      cases hal : ft.allocas.get? q.alloc with
      | none => rw [hal] at h; cases h
      | some al =>
        rw [hal] at h; dsimp only at h; split at h; · cases h
        cases hz : c.zero ety with
        | error _ => rw [hz] at h; cases h
        | ok z =>
          rw [hz] at h; dsimp only at h
          cases hld : c.ops.load ft.g.pm ety (.ptr 0 q) none with
          | ok val =>
            rw [hld] at h; cases hc : convAll c.annotated ft line (addrUse false line ft.sh.path a #[]).1 (gep := gepOf a) (acc := some (q, c.cd.size ety)) with
            | error _ => rw [hc] at h; cases h
            | ok raw =>
              rw [hc] at h; cases h
              have hlm := loadMemSh_pres c ft ety q (c.cd.size ety) line ms fs
              exact ⟨by rw [hlm.2]; exact FndOK.of_array_append hfs (privMisPush_fndOK hR (convAll_fndOK hR hc)), hlm.1⟩
          | error flt =>
            rw [hld] at h; cases flt with
            | oob id off msz size w =>
              cases w with | true => cases h | false =>
                dsimp only at h
                cases hn : convPreFnd c ft line ft.sh.path a (.ok (privOobFnd ft.g.t.ctx false line ft.sh.path a id off msz al size)) with
                | error _ => rw [hn] at h; cases h
                | ok new =>
                  rw [hn] at h; cases h
                  exact ⟨FndOK.of_array_append hfs (convPreFnd_fndOK hR (fun _ hx => by cases hx; exact privOobFnd_fndOK hR) hn), rfl⟩
            | dead id w =>
              cases w with | true => cases h | false =>
                dsimp only at h
                cases hd : privDeadFnd ft ft.g.pm false line ft.sh.path a id al (c.cd.size ety) q.off fs.frees (!ft.sh.path.high) with
                | none => rw [hd] at h; cases h
                | some x => rw [hd] at h; cases h; exact ⟨FndOK.of_array_push hfs (privDeadFnd_fndOK hR hd), rfl⟩
            | _ => cases h
  | _ => cases h

theorem elemPrivStore_fndOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {a : Sh}
    {aop : Opnd} {ety : Ty} {v : Val} {sv : Shd} {p : Val} {pm pm' : Concrete.Priv} {line : Nat}
    {ms ms' : MemShs} {fs fs' : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (h : elemPrivStore c ft a aop ety v sv p pm line ms fs = .ok (pm', ms', fs')) :
    ∀ f ∈ fs'.fs, FndOK P f := by
  unfold elemPrivStore at h; simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hfs2 := addrTaintStore_fndOK hR (c := c) (ft := ft) (mf? := (c.mp.fns[ft.g.t.fn]?).getD none)
    (aop := aop) (a := a) (v := v) (p := p) (ms := ms) (checkLvl := false) hfs
  cases p with
  | ptr as q =>
    cases as with
    | succ _ => cases h
    | zero =>
      simp only [Nat.zero_eq] at h
      cases hal : ft.allocas.get? q.alloc with
      | none => rw [hal] at h; cases h
      | some al =>
        rw [hal] at h; dsimp only at h; split at h; · cases h
        cases hst : c.ops.store pm ety v (.ptr 0 q) none with
        | ok pm1 =>
          rw [hst] at h; cases hc : convAll c.annotated ft line (addrUse true line ft.sh.path a #[]).1 (gep := gepOf a) (acc := some (q, c.cd.size ety)) with
          | error _ => rw [hc] at h; cases h
          | ok raw =>
            rw [hc] at h; cases hlt : ltree c.env.layout 64 ety 0 with
            | none => rw [hlt] at h; cases h
            | some _ => rw [hlt] at h; cases h; exact FndOK.of_array_append hfs2 (privMisPush_fndOK hR (convAll_fndOK hR hc))
        | error flt =>
          rw [hst] at h; cases flt with
          | oob id off msz size w =>
            cases w with | false => cases h | true =>
              dsimp only at h
              cases hn : convPreFnd c ft line ft.sh.path a (.ok (privOobFnd ft.g.t.ctx true line ft.sh.path a id off msz al size)) with
              | error _ => rw [hn] at h; cases h
              | ok new =>
                rw [hn] at h; cases h
                exact FndOK.of_array_append hfs2 (convPreFnd_fndOK hR (fun _ hx => by cases hx; exact privOobFnd_fndOK hR) hn)
          | dead id w =>
            cases w with | false => cases h | true =>
              dsimp only at h
              cases hd : privDeadFnd ft pm true line ft.sh.path a id al (c.cd.size ety) q.off _ (!ft.sh.path.high) with
              | none => rw [hd] at h; cases h
              | some x => rw [hd] at h; cases h; exact FndOK.of_array_push hfs2 (privDeadFnd_fndOK hR hd)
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
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (hft : PendAtOK P ft) : ResOK P ⟨.fault f line ft, ms, fs, ft0⟩ := ⟨hfs, hft⟩

theorem fence_resOK {P : Fnd → Prop} {fl : Nat} {o : IR.Ordering} {sc : Nat} {ft ft0 : FT}
    {ms : MemShs} {fs : Acc} (hfs : ∀ f ∈ fs.fs, FndOK P f) (hft : PendAtOK P ft) :
    ResOK P ⟨.fence fl o sc ft, ms, fs, ft0⟩ := ⟨hfs, hft⟩

theorem done_resOK {P : Fnd → Prop} {ft ft0 : FT} {ms : MemShs} {fs : Acc}
    (hfs : ∀ f ∈ fs.fs, FndOK P f) (hft : PendAtOK P ft) : ResOK P ⟨.done ft, ms, fs, ft0⟩ := ⟨hfs, hft⟩

private theorem zeroGo_resOK {P : Fnd → Prop} {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ty : Ty} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) : ResOK P (zeroGo c go ft ty ms fs) := by
  unfold zeroGo; apply ite_resOK (fun _ => hgo _ ms fs hft.answer_ok hfs); intro _
  cases c.zero ty with | ok _ => exact hgo _ ms fs hft.setDst_ok.answer_ok hfs | error _ => exact fail_resOK hfs

theorem lift_yieldOK {P : Fnd → Prop} {ft : FT} (hft : PendAtOK P ft)
    (y : Yield (GroupEval.Th Concrete.Priv) Mem) : YieldOK P (lift ft y) := by
  cases y with
  | load _ _ _ _ _ | coll _ _ _ _ _ _ => exact ⟨hft, fun _ _ hft' => hft'⟩
  | atomic _ _ _ _ _ _ _ _ =>
    refine ⟨hft, fun ft' bs hft' p hp => ?_⟩
    unfold cont' cont at hp; dsimp only at hp
    cases hpa : ft'.pendAt with | none => simp [hpa] at hp | some p0 => simp only [hpa, Option.some.injEq] at hp; exact hp ▸ hft' p0 hpa
  | _ => exact hft

theorem fnextRequest_resOK {P : Fnd → Prop} {c : Cfg} {nextF : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    {ft : FT} {e : ThreadEvent} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) : ResOK P (fnextRequest c nextF ft e ms fs) := by
  unfold fnextRequest; cases hy : GroupEval.request (M := Mem) c.ops c.cd ft.g e with
  | inr _ => exact hnext _ ms fs hft hfs
  | inl y =>
    have hl := lift_yieldOK hft y
    cases y with
    | coll _ _ _ _ _ _ => exact ⟨hfs, hft, fun _ _ hft' => by dsimp only; split <;> exact hft'⟩
    | _ => exact ⟨hfs, hl⟩

theorem atomicDone_pres {P : Fnd → Prop} {ft : FT} {p : PendAt} {w : Option ByteArray}
    {ms : MemShs} {fs : Acc} (hp : ∀ f ∈ p.fnds, FndOK P f) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    PendAtOK P (atomicDone ft p w ms fs).1 ∧ ∀ f ∈ (atomicDone ft p w ms fs).2.2.fs, FndOK P f := by
  unfold atomicDone; dsimp only; refine ⟨PendAtOK.of_none rfl, ?_⟩
  cases w with | none => exact hfs | some _ => cases p.fk with | none => exact FndOK.of_array_append hfs hp | some _ => dsimp only; split <;> exact FndOK.of_array_append hfs hp

theorem tensorGo_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {ft : FT} {ins : PI}
    {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (tensorGo c ft ins ms fs) := by
  unfold tensorGo; cases ins.op with
  | ext _ _ _ =>
    dsimp only
    repeat' (first
      | apply ite_resOK (fun _ => fail_resOK hfs); intro _
      | apply ite_resOK (fun _ => fence_resOK (ft := { ft with tens := true }) hfs hft); intro _
      | apply ite_resOK (fun _ => fault_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
      | apply ite_resOK (fun _ => fault_resOK hfs hft); intro _)
    cases prioAt c ft.g.t ins.line with | none => exact fail_resOK hfs | some _ => exact ⟨hfs, hft, fun _ _ hft' => hft'⟩
  | _ => exact fail_resOK hfs

theorem fnextFaulted_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {f : Fault} {line : Nat} {acc divs : Array Monitor.Finding}
    {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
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
    cases c.zero ty with | ok _ => exact hgo _ ms _ (hskip ft _ _ hft) hfs' | error _ => exact fail_resOK hfs'
  cases f with
  | oob id _ _ _ w =>
    cases ins.op <;> dsimp only
    all_goals first | exact fail_resOK hfs | (
      cases ft.allocas.get? id with | none => exact fail_resOK hfs | some _ =>
      cases acc[0]? with | none => exact fail_resOK hfs | some _ =>
      apply ite_resOK (fun _ => fail_resOK hfs); intro _; apply ite_resOK (fun _ => fail_resOK hfs); intro _
      exact hpush_zero w _ _ (FndOK.of_rule hR rfl (by simp [isFinderDefRule])))
  | divByZero | divOverflow =>
    cases ins.op with
    | ibin _ _ ty _ _ => cases ty with
      | int _ =>
        dsimp only; apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases hc : convAll c.annotated ft line divs with
        | error _ => exact fail_resOK hfs
        | ok _ => exact hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_append hfs (convAll_map_def_fndOK hR hc _))
      | _ => exact fail_resOK hfs
    | _ => exact fail_resOK hfs
  | dead id w =>
    cases ins.op <;> dsimp only
    all_goals first | exact fail_resOK hfs | (
      cases ft.allocas.get? id with | none => exact fail_resOK hfs | some al =>
      cases fetch ft.g.t.regs _ with
      | ptr as q => cases as with | succ _ => exact fail_resOK hfs | zero =>
        apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases hd : privDeadFnd ft ft.g.pm w line ft.sh.path _ id al _ q.off fs.frees _ with
        | none => exact fail_resOK hfs
        | some x => exact hpush_zero w _ x (privDeadFnd_fndOK hR hd)
      | _ => exact fail_resOK hfs)
  | unreachable => cases ins.op <;> exact done_resOK hfs hft
  | nullDeref w =>
    cases w with | true => cases ins.op <;> exact fail_resOK hfs | false =>
    cases ins.op with
    | ext _ _ _ =>
      dsimp only
      apply ite_resOK (fun _ => done_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
      apply ite_resOK (fun _ => done_resOK (FndOK.of_array_push hfs (FndOK.of_rule hR rfl (by simp [isFinderDefRule]))) hft); intro _
      exact fail_resOK hfs
    | _ => exact fail_resOK hfs
  | poisonUse _ =>
    cases ins.op with
    | ext _ _ _ => exact ite_resOK (fun _ => hgo _ ms _ (hskip ft _ _ hft) (FndOK.of_array_push hfs (memcpyOverlapFnd_fndOK hR))) (fun _ => fail_resOK hfs)
    | _ => exact fail_resOK hfs
  | unsupported _ =>
    cases ins.op with
    | load _ _ _ =>
      exact ite_resOK (fun _ => by
        dsimp only; repeat' (first | exact fail_resOK hfs | exact hgo _ ms _ (hskip ft _ _ hft) hfs | dsimp only | split))
        (fun _ => fail_resOK hfs)
    | ext _ _ _ =>
      apply ite_resOK (fun _ => done_resOK hfs hft); intro _
      exact ite_resOK (fun _ => fault_resOK hfs hft) (fun _ => fail_resOK hfs)
    | _ => exact fail_resOK hfs
  | _ => cases ins.op <;> exact fail_resOK hfs

theorem fnextLoad_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {ptr : Val} {al : Option Nat} {line : Nat} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextLoad c nextF go ft ins ty ptr al line ms fs) := by
  unfold fnextLoad
  cases ptr with
  | ptr as q =>
    dsimp only
    cases hraw : rawAcc c ft.g.t.ctx false line ft.sh.path _ q (c.cd.size ty)
    rotate_left
    rename_i r; cases r
    · exact zeroGo_resOK hgo hft (FndOK.of_array_push hfs (rawAcc_fndOK hraw))
    all_goals
      dsimp only
      cases hnull : nullFnd? ft.g.t.ctx "oob-read" line ft.sh.path _ _ (c.cd.size ty) with
      | some _ => exact zeroGo_resOK hgo hft (FndOK.of_array_push hfs (unboundFnd_fndOK (nullFnd_fndOK hR hnull)))
      | none =>
        dsimp only; apply ite_resOK (fun _ => fail_resOK hfs); intro _
        cases sharedAcc c _ (c.cd.size ty) with
        | none =>
          cases hn : convPreFnd c ft line ft.sh.path _ _ with
          | error _ => exact fail_resOK hfs
          | ok _ => exact zeroGo_resOK hgo hft (FndOK.of_array_append hfs (convPreFnd_fndOK hR (fun _ => accessFnd_fndOK hR) hn))
        | some i =>
          cases hc : convAll c.annotated ft line _ none _ (some (_, c.cd.size ty)) with
          | error _ => exact fail_resOK hfs
          | ok new =>
            dsimp only
            apply fnextRequest_resOK hnext (PendAtOK.of_eq (by rw [setDst_pendAt, (loadMemSh_pres ..).1]) hft)
            rw [(loadMemSh_pres ..).2]; apply FndOK.of_array_append
            · cases c.dx <;> cases al <;> exact hfs
            · cases al with | none => exact convAll_fndOK hR hc | some _ => exact pushMis_fndOK hR (convAll_fndOK hR hc)
  | _ => exact fail_resOK hfs

theorem fnextStore_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {v ptr : Val} {al : Option Nat} {line : Nat} {ms : MemShs} {fs : Acc}
    {mf? : Option MFn} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextStore c nextF go ft ins ty v ptr al line ms fs mf?) := by
  unfold fnextStore; dsimp only
  have hfs2 : ∀ f ∈ (addrTaintStore c ft mf? (match ins.op with | .store _ x p _ => (x, p) | _ => (Opnd.const unset, Opnd.const unset)).2
      (shOf ft.sh.regs (match ins.op with | .store _ x p _ => (x, p) | _ => (Opnd.const unset, Opnd.const unset)).2).summary
      v ptr ms fs true).2.fs, FndOK P f := addrTaintStore_fndOK hR hfs
  cases ptr with
  | ptr as q =>
    dsimp only
    cases hraw : rawAcc c ft.g.t.ctx true line ft.sh.path _ q (c.cd.size ty)
    rotate_left
    rename_i r; cases r
    · exact hgo _ _ _ hft.answer_ok (FndOK.of_array_push hfs2 (rawAcc_fndOK hraw))
    all_goals
      dsimp only
      cases hnull : nullFnd? ft.g.t.ctx "oob-write" line ft.sh.path _ _ (c.cd.size ty) with
      | some _ => exact hgo _ _ _ hft.answer_ok (FndOK.of_array_push hfs2 (unboundFnd_fndOK (nullFnd_fndOK hR hnull)))
      | none =>
        dsimp only; apply ite_resOK (fun _ => fail_resOK hfs2); intro _
        cases sharedAcc c _ (c.cd.size ty) with
        | none =>
          cases hn : convPreFnd c ft line ft.sh.path _ _ with
          | error _ => exact fail_resOK hfs2
          | ok _ => exact hgo _ _ _ hft.answer_ok (FndOK.of_array_append hfs2 (convPreFnd_fndOK hR (fun _ => accessFnd_fndOK hR) hn))
        | some i =>
          apply ite_resOK
          · intro _
            cases hn : convPreFnd c ft line ft.sh.path _ _ with
            | error _ => exact fail_resOK hfs2
            | ok _ => exact hgo _ _ _ hft.answer_ok (FndOK.of_array_append hfs2 (convPreFnd_fndOK hR (fun _ => constWriteFnd_fndOK hR) hn))
          · intro _
            cases hc : convAll c.annotated ft line _ none _ (some (_, c.cd.size ty)) with
            | error _ => exact fail_resOK hfs2
            | ok _ =>
              cases hrsb : reportStoreBad c ft line ft.sh.path _ i.space _ (c.cd.size ty) _ _ with
              | error _ => exact fail_resOK hfs2
              | ok _ =>
                refine fnextRequest_resOK hnext hft (FndOK.of_array_append hfs2 (FndOK.of_array_append ?_ (reportStoreBad_fndOK hR hrsb)))
                cases al with | none => exact convAll_fndOK hR hc | some _ => exact pushMis_fndOK hR (convAll_fndOK hR hc)
  | _ => exact fail_resOK hfs2

private theorem fnextAtomicNoteAdd32_pres {P : Fnd → Prop} {ft : FT} {fs : Acc} {op : AtomicOp}
    {airOp : String} {fk : Option FKind} {w line : Nat} {i : AInfo} {q : Ptr}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    PendAtOK P (fnextAtomicNoteAdd32 ft fs op airOp fk w line i q).1 ∧
    ∀ f ∈ (fnextAtomicNoteAdd32 ft fs op airOp fk w line i q).2.fs, FndOK P f := by
  unfold fnextAtomicNoteAdd32
  repeat' (first | exact ⟨hft, hfs⟩ | exact ⟨hft, FndOK.of_array_push hfs (FndOK.of_suspect rfl)⟩ | dsimp only | split)

private theorem fnextAtomicOob_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {op : AtomicOp} {vals : Array Val} {line : Nat} {ms : MemShs} {fs : Acc}
    {pa : Path} {a : Sh} {q : Ptr} {writes : Bool} {airOp : String} {eO : Option Opnd}
    {ret : Option Ty} {fk : Option FKind} {n : Nat} {leaf : LTree}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextAtomicOob c go ft op vals line ms fs pa a q writes airOp eO ret fk n leaf) := by
  unfold fnextAtomicOob; dsimp only
  have hft1 : PendAtOK P (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) = true
      then { ft with lastAdd := none } else ft) := by
    cases (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) <;> exact hft
  generalize (if (n == 4 && fk.isNone && match op with | .air name => airOp == "add" && (name.splitOn ".")[2]? == some "global" | _ => false) = true
      then { ft with lastAdd := none } else ft) = ft1 at hft1 ⊢
  split
  · next rt x ha => exact zeroGo_resOK hgo hft1 (FndOK.of_array_push hfs (accessFnd_fndOK hR ha))
  · next _ _ x ha =>
    have hfsx0 := FndOK.of_array_push hfs (accessFnd_fndOK hR ha)
    split
    · split
      · apply ite_resOK (fun _ => fail_resOK hfs); intro _
        apply ite_resOK (fun _ => hgo _ ms _ hft1.setDst_ok.answer_ok (by cases fs.rt <;> exact hfsx0)); intro _
        split
        · exact hgo _ _ _ (PendAtOK.of_eq (by rw [answer_pendAt, setDst_pendAt]; rfl) hft1) (by cases fs.rt <;> exact hfsx0)
        · exact fail_resOK (by cases fs.rt <;> exact hfsx0)
      · exact fail_resOK hfs
    · exact fail_resOK hfs
  · next _ _ x ha =>
    have hfsx0 := FndOK.of_array_push hfs (accessFnd_fndOK hR ha)
    split
    · split
      · apply ite_resOK (fun _ => fail_resOK hfs); intro _
        apply ite_resOK (fun _ => hgo _ ms _ hft1.setDst_ok.answer_ok (by cases fs.rt <;> exact hfsx0)); intro _
        split
        · exact hgo _ _ _ (PendAtOK.of_eq (by rw [answer_pendAt, setDst_pendAt]; rfl) hft1) (by cases fs.rt <;> exact hfsx0)
        · exact fail_resOK (by cases fs.rt <;> exact hfsx0)
      · exact fail_resOK hfs
    · exact fail_resOK hfs
  · exact fail_resOK hfs

private theorem fnextAtomicTail_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    {ft : FT} {ins : PI} {op : AtomicOp} {ty : Ty} {as : Nat} {q : Ptr} {vals : Array Val}
    {line : Nat} {ms : MemShs} {fs : Acc} {pa : Path} {a sv sc : Sh} {aout : Array Monitor.Finding}
    {taint isCoh : Bool} {airOp : String} {cO eO : Option Opnd} {cohTy : Option Ty}
    {fk : Option FKind} {w n cohScope : Nat} {leaf : LTree} {i : AInfo} {cell : MemSh}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextAtomicTail c nextF ft ins op ty as q vals line ms fs pa a sv sc aout taint isCoh airOp cO eO cohTy fk w n cohScope leaf i cell) := by
  unfold fnextAtomicTail; dsimp only
  obtain ⟨hft1, hfs1⟩ := fnextAtomicNoteAdd32_pres hft hfs (op := op) (airOp := airOp) (fk := fk) (w := w) (line := line) (i := i) (q := q)
  cases fnextAtomicExp eO vals ms n line leaf with
  | error _ => exact fail_resOK hfs1
  | ok exp =>
    dsimp only
    let fs1 := (fnextAtomicNoteAdd32 ft fs op airOp fk w line i q).2
    have hfs2 : ∀ f ∈ ((let rt : Nat → Int → Acc → Acc := fun a o fs => if fs.rt then fs else { fs with rt := readsTainted ms a o n };
        rt q.alloc q.off (match exp with | some (a, o, _) => rt a o fs1 | none => fs1)).fs), FndOK P f := by
      cases exp with
      | none => dsimp only; split <;> exact hfs1
      | some _ => dsimp only; split <;> (try split) <;> exact hfs1
    cases hc : convAll c.annotated _ line aout (gep := gepOf a) with
    | error _ => exact fail_resOK hfs2
    | ok _ =>
      cases hrsb : reportStoreBad c _ line pa q.alloc i.space q.off n _ (some leaf) with
      | error _ => exact fail_resOK (pushMis_fndOK hR (FndOK.of_array_append hfs2 (convAll_fndOK hR hc)))
      | ok _ =>
        refine fnextRequest_resOK hnext (fun p hp => ?_) (pushMis_fndOK hR (FndOK.of_array_append hfs2 (convAll_fndOK hR hc)))
        simp only [Option.some.injEq] at hp; subst hp; exact reportStoreBad_fndOK hR hrsb

theorem fnextAtomic_ptr_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {op : AtomicOp} {ty : Ty} {as : Nat} {q : Ptr} {vals : Array Val}
    {line : Nat} {ms : MemShs} {fs : Acc} {pa : Path} {a sv sc : Sh} {aout : Array Monitor.Finding}
    {taint writes isCoh : Bool} {airOp : String} {cO eO : Option Opnd} {cohTy ret : Option Ty}
    {fk : Option FKind} {w n cohScope : Nat} {leaf : LTree}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextAtomicPtr c nextF go ft ins op ty as q vals line ms fs pa a sv sc aout taint writes isCoh airOp cO eO cohTy ret fk w n cohScope leaf) := by
  unfold fnextAtomicPtr
  apply ite_resOK (fun _ => fail_resOK hfs); intro _
  cases sharedAcc c q (max n 1) with
  | none => cases ms.get? q.alloc with | none => exact fail_resOK hfs | some _ => exact fnextAtomicOob_resOK hR hgo hft hfs
  | some i => cases ms.get? q.alloc with
    | none => exact fail_resOK hfs
    | some pcell =>
      apply ite_resOK
      · intro _; cases ret with | none => exact fail_resOK hfs | some _ =>
          cases hc : constWriteFnd ft.g.t.ctx line pa a q n with
          | error _ => exact fail_resOK hfs
          | ok _ => exact zeroGo_resOK hgo hft (FndOK.of_array_push hfs (constWriteFnd_fndOK hR hc))
      · intro _; exact fnextAtomicTail_resOK hR hnext hft hfs

theorem fnextAtomic_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {op : AtomicOp} {ty : Ty} {ptr : Val} {vals : Array Val} {line : Nat}
    {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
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
  | ptr _ _ => exact fnextAtomic_ptr_resOK hR hnext hgo hft (hpair _ _ _)
  | _ => exact fail_resOK (hpair _ _ _)

theorem fnextTexCall_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {name : String} {ty : Ty} {args : Array Val} {line : Nat} {ms : MemShs} {fs : Acc}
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
      dsimp only
      have hfs' := FndOK.of_array_append hfs fun f hf => let ⟨_, _, htf⟩ := mem_array_mapM_except hm f hf; texFnd_fndOK hR htf
      cases o.ans with
      | now _ _ => exact hgo _ o.ms _ hft.setDst_ok.answer_ok hfs'
      | texel _ _ k => exact ⟨hfs', hft, fun ft' bs hft' => by dsimp only; cases k bs with | ok vs => exact PendAtOK.of_eq (setDst_pendAt ft' vs.2) hft' | error _ => exact hft'⟩
      | write _ _ => exact ⟨hfs', hft⟩
      | rmw _ _ upd => exact ⟨hfs', hft, fun ft' bs hft' => by dsimp only; cases upd bs with | ok res => exact PendAtOK.of_eq (setDst_pendAt { ft' with quiet := true } res.2.2) hft' | error _ => exact hft'⟩

theorem fnextMatLoad_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    {ft : FT} {ins : PI} {ty : Ty} {args : Array Val} {line : Nat} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextMatLoad c nextF ft ins ty args line ms fs) := by
  unfold fnextMatLoad; simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases ty with
  | vec _ ety =>
    dsimp only
    cases matAddrs ft (c.cd.size ety) _ args 0 with | error _ => exact fail_resOK hfs | ok ma =>
    dsimp only
    cases hel0 : elemLoad c ft ma.1 ety ma.2.1 line ms fs with | error _ => exact fail_resOK hfs | ok r0 =>
    dsimp only
    obtain ⟨hfs0, hpa0⟩ := elemLoad_fndOK hR hfs hel0
    cases hel1 : elemLoad c r0.1 ma.1 ety ma.2.2 line ms r0.2.1 with | error _ => exact fail_resOK hfs | ok r1 =>
    dsimp only
    obtain ⟨hfs1, hpa1⟩ := elemLoad_fndOK hR hfs0 hel1
    cases c.zero ety with | error _ => exact fail_resOK hfs | ok _ => dsimp only; exact hnext _ ms r1.2.1 (PendAtOK.of_eq (hpa1.trans hpa0) hft).setDst_ok hfs1
  | _ => exact fail_resOK hfs

theorem fnextMatStore_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {args : Array Val} {line : Nat} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextMatStore c go ft ins args line ms fs) := by
  unfold fnextMatStore; dsimp only; split
  · next ft' ms' fs' ss hres =>
    have hpres : PendAtOK P ft' ∧ ∀ f ∈ fs'.fs, FndOK P f := by
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres
      cases h0 : args.getD 0 default with
      | vec es =>
        rw [h0] at hres; dsimp only at hres
        cases h1 : (es[0]?.bind Group.leafTy) with
        | none => rw [h1] at hres; cases hres
        | some ety =>
          rw [h1] at hres; dsimp only at hres
          split at hres; · cases hres
          split at hres; · cases hres
          next r0 hes0 =>
            split at hres; · cases hres
            next r1 hes1 => cases hres; exact ⟨hft, elemStore_fndOK hR (elemStore_fndOK hR hfs hes0) hes1⟩
      | _ => rw [h0] at hres; cases hres
    cases GroupEval.storesY (M := Mem) ft'.g line ss with
    | inl y => exact ⟨hpres.2, lift_yieldOK hpres.1 y⟩
    | inr _ => exact hgo _ ms' fs' hpres.1 hpres.2
  · exact fail_resOK hfs

theorem fnextCall_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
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
      cases Raytracing.checkNoCustomIft c.rtHandles name args with | error _ => exact fail_resOK hfs | ok _ =>
      apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok hfs); intro _
      cases c.zero ty with | ok _ => exact hgo _ ms _ hft.setDst_ok.answer_ok hfs | error _ => exact fail_resOK hfs); intro _
    apply ite_resOK (fun _ => by
      cases (args[0]? : Option Val) with
      | none => exact fail_resOK hfs
      | some v0 => cases v0 with
        | ptr _ q => dsimp only; cases c.fcDefined.get? q.alloc with
          | some _ => exact hgo _ ms _ hft.setDst_ok.answer_ok hfs
          | none => exact fail_resOK hfs
        | _ => exact fail_resOK hfs); intro _
    apply ite_resOK
    · intro _; cases args.getD 1 default with
      | ptr _ q =>
        apply ite_resOK
        · intro _; dsimp only; split; · exact fail_resOK hfs
          next x hfnd =>
            have hx' : FndOK P x := by
              repeat' (first | exact constWriteFnd_fndOK hR hfnd | exact accessFnd_fndOK hR hfnd | split at hfnd)
            split; exact fail_resOK hfs; exact hgo _ ms _ hft.setDst_ok.answer_ok (FndOK.of_array_push hfs hx')
        · intro _; cases memWrites c ft ins args ms true with | error _ => exact fail_resOK hfs | ok _ => exact fnextRequest_resOK hnext hft.setDst_ok (by rw [nanCopy_fs]; exact hfs)
      | _ => exact fail_resOK hfs
    · intro _
      apply ite_resOK
      · intro _; cases args[0]? with
        | none => exact fail_resOK hfs
        | some v0 => cases v0 with
          | ptr _ q =>
            dsimp only; cases GroupEval.natArg args[2]? with
            | none => exact fail_resOK hfs
            | some n =>
              dsimp only; cases hc : constWriteFnd ft.g.t.ctx line ft.sh.path _ q n with
              | error _ => exact fail_resOK hfs
              | ok _ => exact hgo _ ms _ hft.answer_ok (FndOK.of_array_push hfs (constWriteFnd_fndOK hR hc))
          | _ => exact fail_resOK hfs
      · intro _
        apply ite_resOK (fun _ => hgo _ ms _ hft.answer_ok (FndOK.of_array_push hfs (memcpyOverlapFnd_fndOK hR))); intro _
        cases memWrites c ft ins args ms true with | error _ => exact fail_resOK hfs | ok _ => exact fnextRequest_resOK hnext hft (by rw [nanCopy_fs]; exact hfs)
  | _ => exact fnextRequest_resOK hnext hft hfs

theorem fnextPrivMat_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {name : String} {ty : Ty} {opnds : Array Opnd} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextPrivMat c go ft ins name ty opnds ms fs) := by
  unfold fnextPrivMat; dsimp only; split
  · next ft' ms' fs' hres =>
    have hpres : PendAtOK P ft' ∧ ∀ f ∈ fs'.fs, FndOK P f := by
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hres
      cases hsub : hasSub name "_load" with
      | true =>
        simp only [hsub, ↓reduceIte] at hres
        cases hty : c.env.layout.resolve ty with
        | vec _ ety =>
          rw [hty] at hres; dsimp only at hres
          split at hres; · cases hres
          split at hres; · cases hres
          next r0 hel0 =>
            obtain ⟨hfs0, hpa0⟩ := elemPrivLoad_fndOK hR hfs hel0
            split at hres; · cases hres
            next r1 hel1 =>
              obtain ⟨hfs1, hpa1⟩ := elemPrivLoad_fndOK hR hfs0 hel1; cases hres
              exact ⟨PendAtOK.of_eq (by rw [skip_pendAt, hpa1, hpa0]) hft, hfs1⟩
        | _ => rw [hty] at hres; cases hres
      | false =>
        simp only [hsub, Bool.false_eq_true, ↓reduceIte] at hres
        cases h0 : (opnds.map (fetch ft.g.t.regs)).getD 0 default with
        | vec es =>
          rw [h0] at hres; dsimp only at hres
          cases h1 : (es[0]?.bind Group.leafTy) with
          | none => rw [h1] at hres; cases hres
          | some ety =>
            rw [h1] at hres; dsimp only at hres
            split at hres; · cases hres
            split at hres; · cases hres
            next r0 hes0 =>
              split at hres; · cases hres
              next r1 hes1 =>
                cases hres
                exact ⟨PendAtOK.of_eq (by rw [skip_pendAt]) hft, elemPrivStore_fndOK hR (elemPrivStore_fndOK hR hfs hes0) hes1⟩
        | _ => rw [h0] at hres; cases hres
    exact hgo ft' ms' fs' hpres.1 hpres.2
  · exact fail_resOK hfs

private theorem fnextGoTailMain_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {o : Eval.Out Concrete.Priv Unit} {sh' : TSh} {acc divs : Array Monitor.Finding}
    {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoTailMain c nextF go ft ins o sh' acc divs ms fs) := by
  unfold fnextGoTailMain
  apply ite_resOK (fun _ => by cases o <;> exact fault_resOK hfs hft); intro _
  cases o with
  | next t' pm _ =>
    have hmis : ∀ (ty : Ty) (a : Opnd) (al? : Option Nat),
        ∀ f ∈ (match al? with
          | some al => match fetch t'.regs a with
            | .ptr 0 q => { fs with fs := privMisPush c { ft with g := { ft.g with t := t', pm }, sh := sh' } pm ins.line sh'.path (shOf sh'.regs a).summary ty q al (ft.allocas.get? q.alloc) fs.fs }
            | _ => fs
          | none => fs).fs, FndOK P f := fun ty a al? => by
      cases al? with | none => exact hfs | some _ => dsimp only; split; exact privMisPush_fndOK hR hfs; exact hfs
    cases ins.op with
    | store ty _ a al? =>
      have hm := hmis ty a al?
      cases al? <;> exact hgo _ ms _ hft (by rw [nanStore_fs]; exact hm)
    | ext name _ as =>
      dsimp only; split; · exact hgo _ ms fs hft hfs
      have hfs2 : ∀ (b1 b2 : Bool) (f1 f2 : Fnd), FndOK P f1 → FndOK P f2 →
          ∀ f ∈ (let fs := if !b1 then fs else { fs with fs := fs.fs.push f1 }
                 if !b2 then fs else { fs with fs := fs.fs.push f2 }).fs, FndOK P f := fun b1 b2 f1 f2 hf1 hf2 => by
        cases b1 <;> cases b2 <;> dsimp only
        · exact hfs
        · exact FndOK.of_array_push hfs hf2
        · exact FndOK.of_array_push hfs hf1
        · exact FndOK.of_array_push (FndOK.of_array_push hfs hf1) hf2
      cases memWrites c _ ins (as.map (fetch t'.regs)) ms false with
      | ok ms' => exact hgo _ ms' _ hft (by rw [nanCopy_fs]; exact hfs2 _ _ _ _ (FndOK.of_suspect rfl) (memcpyOverlapFnd_fndOK hR))
      | error _ => exact fail_resOK (hfs2 _ _ _ _ (FndOK.of_suspect rfl) (memcpyOverlapFnd_fndOK hR))
    | load ty a al? =>
      refine hgo _ ms _ (PendAtOK.of_eq (noteOrigin_pendAt ..) hft) ?_
      have hm := hmis ty a al?; cases al? with
      | none => dsimp only; split; exact hfs; cases fetch t'.regs a <;> exact hfs
      | some _ => dsimp only; split; exact hm; cases hfa : fetch t'.regs a with | ptr as _ => cases as <;> simpa only [hfa] using hm | _ => simpa only [hfa] using hm
    | ibin _ _ _ _ _ | cast _ _ _ _ _ _ => refine hgo _ ms _ (by split; exact PendAtOK.of_eq (narrow_pendAt ..) hft; exact hft) hfs
    | alloca _ _ _ => refine hgo _ ms _ (by cases t'.regs[ins.dst]? with | none => exact hft | some v => cases v <;> exact hft) hfs
    | _ => exact hgo _ ms _ hft hfs
  | stop e _ _ _ => cases e with
    | fault _ _ => exact fnextFaulted_resOK hR hgo hft hfs
    | done _ => exact done_resOK hfs hft
    | load _ _ _ _ => exact fnextLoad_resOK hR hnext hgo hft hfs
    | store _ _ _ _ _ => exact fnextStore_resOK hR hnext hgo hft hfs
    | barrier _ _ _ _ | simd _ _ _ _ | fence _ _ _ => exact fnextRequest_resOK hnext hft hfs
    | atomic _ _ _ _ _ => exact fnextAtomic_resOK hR hnext hgo hft hfs
    | call _ _ _ _ => exact fnextCall_resOK hR hnext hgo hft hfs

theorem fnextGoTail_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {o : Eval.Out Concrete.Priv Unit} {sh' : TSh} {acc divs : Array Monitor.Finding}
    {ms : MemShs} {fs : Acc} {tracked : Bool} {proof : Option Proof}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoTail c nextF go ft ins o sh' acc divs ms fs tracked proof) := by
  unfold fnextGoTail
  cases tracked with
  | false => exact fnextGoTailMain_resOK hR hnext hgo hft hfs
  | true =>
    cases proof with
    | none => exact fnextGoTailMain_resOK hR hnext hgo hft hfs
    | some p =>
      cases o with
      | next _ _ _ =>
        dsimp only; cases p.result.isSome with
        | true => simp only [↓reduceIte]; exact fault_resOK hfs hft
        | false => cases (ins.op matches .br .. || ins.op matches .condbr .. || ins.op matches .switch ..) with
          | true => simp only [Bool.and_true, ↓reduceIte]; exact hgo _ ms fs hft hfs
          | false => simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact fnextGoTailMain_resOK hR hnext hgo hft hfs
      | stop _ _ _ _ =>
        dsimp only; cases p.result.isSome with
        | true => simp only [↓reduceIte]; exact fault_resOK hfs hft
        | false => exact fnextGoTailMain_resOK hR hnext hgo hft hfs

theorem fnextGoPost_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {high : Bool} {o : Eval.Out Concrete.Priv Unit} {sh' : TSh}
    {ivs' : Std.HashMap Nat SpecUlp.Interval} {ms : MemShs} {fs : Acc} {out : Array Monitor.Finding}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoPost c nextF go ft ins high o sh' ivs' ms fs out) := by
  unfold fnextGoPost
  have hft1 : PendAtOK P (match o with | .next t' pm _ | .stop _ t' pm _ => { ft with g := { ft.g with t := t', pm }, sh := sh', ivs := ivs' }) := by
    cases o <;> exact hft
  dsimp only; split; · exact fail_resOK hfs
  next new hc =>
    have hnew : ∀ f ∈ new, FndOK P f := by
      split at hc; cases hc; intro _ hm; simp at hm
      split at hc; cases hc; intro _ hm; simp at hm; exact convAll_fndOK hR hc
    have hfs5 := FndOK.of_array_append hfs hnew
    split; exact fail_resOK hfs5; exact fnextGoTail_resOK hR hnext hgo hft1 hfs5

private theorem fnextGoStepTrace_fs (ins : PI) (o : Eval.Out Concrete.Priv Unit) (fs : Acc) :
    (fnextGoStepTrace ins o fs).fs = fs.fs := by
  unfold fnextGoStepTrace; cases fs.tr with | none => rfl | some _ => dsimp only; split <;> rfl

private theorem fnextGoStepStamp_fndOK {P : Fnd → Prop} (hR : RuleOK P) (o : Eval.Out Concrete.Priv Unit)
    (mw : Nat) (mw' : UInt8) {fs : Acc} (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ∀ f ∈ (fnextGoStepStamp o mw mw' fs).fs, FndOK P f := by
  have hmw : ∀ (x : Acc) (b : Bool), (∀ f ∈ x.fs, FndOK P f) →
      ∀ f ∈ (if b then x else { x with mw := x.mw + mw }).fs, FndOK P f := fun x b hx => by cases b <;> exact hx
  unfold fnextGoStepStamp; dsimp only
  apply hmw; split; exact stamp_fndOK hR hfs; exact hfs

private theorem fnextGoStepOvf_fs (c : Cfg) (ins : PI) (nanPriv : Option Bool)
    (o : Eval.Out Concrete.Priv Unit) (sh' : TSh) (fs : Acc) :
    (fnextGoStepOvf c ins nanPriv o sh' fs).2.2.fs = fs.fs := by
  unfold fnextGoStepOvf; split
  all_goals first | rfl | (dsimp only; split; rfl; cases pyBits _ _ _ _ <;> rfl) | (split <;> rfl) | (split; split <;> rfl; rfl)

theorem fnextGoStep_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ins : PI} {nanPriv : Option Bool} {mw : Nat} {ms : MemShs} {fs : Acc}
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoStep c nextF go ft ins nanPriv mw ms fs) := by
  unfold fnextGoStep
  have hfs_tr : ∀ (o : Eval.Out Concrete.Priv Unit),
      ∀ f ∈ (fnextGoStepTrace ins o (if ins.op matches .ret .. then { fs with frees := fs.frees + ft.g.t.allocs.length } else fs)).fs, FndOK P f := fun o => by
    rw [fnextGoStepTrace_fs]; split <;> exact hfs
  dsimp only; split
  · exact fail_resOK (hfs_tr _)
  · apply fnextGoPost_resOK hR hnext hgo hft
    rw [fnextGoStepOvf_fs]; exact fnextGoStepStamp_fndOK hR _ mw _ (hfs_tr _)

theorem fnextGoBody_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGoBody c nextF go ft ms fs) := by
  unfold fnextGoBody
  apply ite_resOK
  · intro _; dsimp only; split; exact fail_resOK hfs; exact ite_resOK (fun _ => fault_resOK hfs hft) (fun _ => hgo _ ms fs hft hfs)
  · intro _
    apply ite_resOK (fun _ => ite_resOK (fun _ => fail_resOK hfs) (fun _ => tensorGo_resOK hR hft hfs)); intro _
    dsimp only; split; exact fnextPrivMat_resOK hR hgo hft hfs
    apply ite_resOK (fun _ => fail_resOK hfs); intro _
    split
    · apply fail_resOK; repeat' (first | exact hfs | dsimp only | split)
    · next _ _ htb => apply fnextGoStep_resOK hR hnext hgo hft; rw [texBranch_fs htb]; repeat' (first | exact hfs | dsimp only | split)

theorem fnextGo_resOK {P : Fnd → Prop} (hR : RuleOK P) {c : Cfg} {nextF go : FT → MemShs → Acc → Res}
    (hnext : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (nextF ft ms fs))
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextGo c nextF go ft ms fs) := by
  unfold fnextGo; exact fnextGoBody_resOK hR hnext hgo hft (by cases fs.tr <;> exact hfs)

theorem fnextEntry_resOK {P : Fnd → Prop} {c : Cfg} {go : FT → MemShs → Acc → Res}
    (hgo : ∀ ft ms fs, PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (go ft ms fs))
    {ft : FT} {ms : MemShs} {fs : Acc} (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnextEntry c go ft ms fs) := by
  unfold fnextEntry
  let tri := match ft.pendAt with | some p => (match p.got with | some w => atomicDone ft p w ms fs | none => (ft, ms, fs)) | none => (ft, ms, fs)
  have ⟨hft1, hfs1⟩ : PendAtOK P tri.1 ∧ ∀ f ∈ tri.2.2.fs, FndOK P f := by
    dsimp only [tri]; cases hpa : ft.pendAt with
    | none => exact ⟨hft, hfs⟩
    | some p => dsimp only; cases p.got with | none => exact ⟨hft, hfs⟩ | some _ => exact atomicDone_pres (hft p hpa) hfs
  change ResOK P (if tri.1.g.spinning then ⟨lift tri.1 (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap tri.1.g), tri.2.1, tri.2.2, tri.1⟩
    else match tri.1.g.stage with
    | .run => go tri.1 tri.2.1 tri.2.2
    | .mload ety n _ [] got => match c.zero ety with
      | .ok z => go { tri.1 with g := GroupEval.resumed tri.1.g (some (.vec ((got ++ Array.replicate (2 - got.size) z) ++ Array.replicate (n - (got ++ Array.replicate (2 - got.size) z).size) (.undef ety)))) } tri.2.1 tri.2.2
      | .error _ => fail "zero value" tri.2.1 tri.2.2
    | _ => ⟨lift tri.1 (GroupEval.next (M := Mem) c.ops c.prog c.cd c.cap tri.1.g), tri.2.1, tri.2.2, tri.1⟩)
  apply ite_resOK (fun _ => ⟨hfs1, lift_yieldOK hft1 _⟩); intro _
  cases tri.1.g.stage with
  | run => exact hgo tri.1 tri.2.1 tri.2.2 hft1 hfs1
  | mload ety _ _ rest _ => cases rest with
    | nil => dsimp only; cases c.zero ety with | ok _ => exact hgo _ tri.2.1 tri.2.2 hft1 hfs1 | error _ => exact fail_resOK hfs1
    | cons _ _ => exact ⟨hfs1, lift_yieldOK hft1 _⟩
  | _ => exact ⟨hfs1, lift_yieldOK hft1 _⟩

/-- Structural induction on `fuel` over `fnextFuel`: every finding emitted into `res.acc.fs`
satisfies `FndOK P` and the returned yield `res.y` satisfies `YieldOK P`. -/
theorem fnextFuel_resOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) :
    ∀ (fuel : Nat) (entry : Bool) (ft : FT) (ms : MemShs) (fs : Acc),
      PendAtOK P ft → (∀ f ∈ fs.fs, FndOK P f) → ResOK P (fnextFuel c fuel entry ft ms fs)
  | 0, _, _, _, _, _, hfs => fail_resOK hfs
  | fuel + 1, true, _, _, _, hft, hfs => fnextEntry_resOK (fun ft' ms' fs' => fnextFuel_resOK hR c fuel false ft' ms' fs') hft hfs
  | fuel + 1, false, _, _, _, hft, hfs => fnextGo_resOK hR (fun ft' ms' fs' => fnextFuel_resOK hR c fuel true ft' ms' fs')
      (fun ft' ms' fs' => fnextFuel_resOK hR c fuel false ft' ms' fs') hft hfs

/-- `fnext` preserves `FndOK P` on `acc.fs` and produces a `YieldOK P` yield (discharging `hfnext`). -/
theorem fnext_resOK {P : Fnd → Prop} (hR : RuleOK P) (c : Cfg) (ft : FT) (ms : MemShs) (fs : Acc)
    (hft : PendAtOK P ft) (hfs : ∀ f ∈ fs.fs, FndOK P f) :
    ResOK P (fnext c ft ms fs) := fnextFuel_resOK hR c _ true ft ms fs hft hfs

end AIRLean.Sem.FinderSoundFnext
