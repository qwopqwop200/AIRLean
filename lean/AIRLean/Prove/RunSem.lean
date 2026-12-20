import AIRLean.Prove.ExecSem
import AIRLean.Prove.Run
import AIRLean.Prove.GroupLink
import AIRLean.Prove.RunSemVal
import AIRLean.Prove.CodecSem

/-!
# One thread's barrier interval in prove mode

`thread_sim`: when `explore` and `merge` succeed for a symbolic thread `s` and every obligation
of the merged result holds under consistent node values `V`, the model thread of a concrete
thread that `s` stands for (`GThOK`), started on memory `M` that the symbolic bytes describe
(`MemOK`), runs alone (`GroupLink.Steps` on the projected step of `Group.kernel`) to the place
the merged result says (a return, or the barrier with the merged thread after it), reading and
writing only bytes of the merged footprints, all in bounds, and leaves the memory the merged
writes describe.

The proof follows the one path whose condition holds under `V` (the paths of `explore` are
exclusive and cover every `V`): its steps are `Eval.step`'s (`step_sim`), its loads and stores the
scheduler's requests (`GroupLink.next_load`, `load_run`, the codec lemmas), and the merged
registers and bytes (`ite` chains over the path conditions) are that path's.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Group (Loc MTh kstep writeN)

abbrev CTh := GroupEval.Th Concrete.Priv

/-- The model's evaluator threads for code `c` of program `p`, budget `cap`. -/
def nxOf (M : Type) [Inhabited M] (c : Code) (p : Eval.Prog) (cap : Nat) :
    CTh → Group.Yield CTh M :=
  GroupEval.next (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) cap

/-- `Code` matches `Eval.Prog` on functions, call depth limit, and shared allocation ids. -/
abbrev ProgOK (c : Code) (p : Eval.Prog) : Prop :=
  c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc

/-- A symbolic thread and a scheduler thread that runs (`GroupEval.next` steps it). -/
structure GThOK (V : Nat → PBV) (s : STh) (th : CTh) : Prop where
  t : ThOK V s th.t th.pm
  stage : th.stage = .run
  spin : th.spinning = false
  cap : th.stepCap = none
  lane : th.t.ctx.tidx % Group.SIMD = s.lane ∧ th.t.ctx.simdWidth = Group.SIMD

/-- Memory `M` as the symbolic bytes `look` describe it: a byte with a node has its value, a
byte without is the byte before the launch, except threadgroup memory (`tg`). -/
def MemOK (V : Nat → PBV) (m0 : Loc → UInt8) (tg : Loc → Bool) (look : Loc → Option Arg)
    (M : Loc → UInt8) : Prop :=
  ∀ l, match look l with
    | some a => (M l).toNat = (a.val V 8).toNat
    | none => tg l = false → M l = m0 l

/-- The bytes before the launch, as `init` gives them (`Ctx.initByte`). -/
def InitOK (init : Loc → DM Arg) (tg : Loc → Bool) (m0 : Loc → UInt8) : Prop :=
  ∀ l d r d', (init l).run d = .ok (r, d') → d.Sub d' ∧ tg l = false ∧
    ∀ V mf, d'.Cons V m0 mf → (r.val V 8).toNat = (m0 l).toNat

/-- A byte in bounds of its allocation. -/
def InB (L : Launch) (a : Loc) : Prop :=
  ∃ S, L.sizes.get? (a.space, a.alloc) = some S ∧ a.off < S

/-- Shared memory after an interval's writes. -/
def applyWrites (shared : Std.HashMap Loc Arg) (ws : Array (Loc × Arg)) : Std.HashMap Loc Arg :=
  ws.foldl (fun sh (l, a) => sh.insert l a) shared

/-! ## Paths -/

/-- The bytes path `p` sees: its own writes, then those of the earlier threads. -/
def PView (p : Path) (shared : Std.HashMap Loc Arg) (l : Loc) : Option Arg :=
  p.writes.get? l <|> shared.get? l

/-- The condition of path `p` holds. -/
def PC (V : Nat → PBV) (p : Path) : Prop := ∀ x ∈ p.conds, holds V x

/-- The locations a path wrote, in order, are the keys of its writes. -/
def WInv (p : Path) : Prop := ∀ l, l ∈ p.worder ↔ p.writes.contains l

/-- Path `q` continues path `p`. -/
structure Ext (p q : Path) : Prop where
  conds : ∃ cs, q.conds = p.conds ++ cs
  obls : ∀ o ∈ p.obls, o ∈ q.obls
  worder : ∀ l ∈ p.worder, l ∈ q.worder
  reads : ∀ l ∈ p.reads, l ∈ q.reads
  regions : ∀ r ∈ p.regions, r ∈ q.regions
  winv : WInv p → WInv q

/-- Where the model thread stops when the path ends at `e`. -/
def EndOK {M : Type} (nx : CTh → Group.Yield CTh M) (V : Nat → PBV) (q : Path) (e : PEnd)
    (x' : MTh CTh M) : Prop :=
  match e with
  | .done => ∃ th', x' = ⟨.done th', 0, #[]⟩
  | .barrier prio line _ => ∃ th' f, x' = ⟨.barrier line prio f th', 0, #[]⟩ ∧ GThOK V q.th th'
  | .coll site prio coll args dst _ =>
    ∃ th' argsC k, x' = ⟨.coll site prio coll argsC th' k, 0, #[]⟩ ∧
      SVsOK V args.toList argsC.toList ∧ GThOK V q.th th' ∧
      ∀ (s : STh), GThOK V s th' →
        ∀ o : Sem.Group.Out,
          match dst with
          | some r => ∀ sv', SVOK V sv' o.val →
              GThOK V { s with regs := s.regs.setIfInBounds r sv' } (k th' o)
          | none => GThOK V s (k th' o)
  | .join _ _ _ => ∃ th', x' = ⟨nx th', 0, #[]⟩ ∧ GThOK V q.th th'
  | .fault _ => False

/-- The model thread of a concrete thread that path `p` stands for runs to the end of path `q`. -/
def Follow (M : Type) [Inhabited M] (c : Code) (p : Eval.Prog) (L : Launch)
    (shared : Std.HashMap Loc Arg) (tg : Loc → Bool) (m0 : Loc → UInt8) (V : Nat → PBV)
    (pa : Path) (q : Path × PEnd) : Prop :=
  ∀ (th : CTh) (Mm : Loc → UInt8), GThOK V pa.th th → MemOK V m0 tg (PView pa shared) Mm →
    WInv pa →
    (∀ fn pc dp th_end, q.2 = .join fn pc dp → GThOK V q.1.th th_end →
      ∀ f, L.cap - th_end.t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f th_end = nxOf M c p L.cap th_end) →
    (∀ f, L.cap - th.t.steps < f →
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
        L.cap (yprog p) f th = nxOf M c p L.cap th) ∧
    ∃ k x' M' W R,
      GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
        (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) k (x', M') W R ∧
      (∀ a, W a → a ∈ q.1.worder ∧ holds V (q.1.wcond.getD a (.imm 0))) ∧
      (∀ a, R a → (a ∈ q.1.reads ∧ holds V (q.1.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ q.1.regions) ∧
      (∀ a, W a ∨ R a → InB L a) ∧ MemOK V m0 tg (PView q.1 shared) M' ∧
      (∀ a, a ∉ q.1.worder → M' a = Mm a) ∧ EndOK (nxOf M c p L.cap) V q.1 q.2 x'

/-- What `exploreUntil` from `pa` gives: the paths continue the start, are exclusive and cover it,
and the model thread follows the path whose condition holds. -/
def ExOK (M : Type) [Inhabited M] (c : Code) (p : Eval.Prog) (L : Launch)
    (shared : Std.HashMap Loc Arg) (tg : Loc → Bool) (m0 : Loc → UInt8)
    (stop : Option (Nat × Nat × Nat))
    (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd)) : Prop :=
  d.Sub d1 ∧ (∀ q ∈ ps, Ext pa q.1 ∧
    ((∀ prio line pc, q.2 = .barrier prio line pc → pc = q.1.th.pc) ∧
     (stop = none → ∀ fn pc dp, q.2 ≠ .join fn pc dp))) ∧
  ∀ V mf, d1.Cons V m0 mf →
    (PC V pa → ∃ q ∈ ps, PC V q.1) ∧
    ps.toList.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) ∧
    (∀ q ∈ ps, ∀ l,
      (holds V (pa.wcond.getD l (.imm 0)) → holds V (q.1.wcond.getD l (.imm 0))) ∧
      (holds V (pa.rcond.getD l (.imm 0)) → holds V (q.1.rcond.getD l (.imm 0)))) ∧
    ∀ q ∈ ps, PC V q.1 → (∀ o ∈ q.1.obls, holds V o.1) → (∀ why, q.2 ≠ .fault why) →
      Follow M c p L shared tg m0 V pa q

theorem Ext.refl (p : Path) : Ext p p :=
  ⟨⟨#[], by simp⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩

theorem Ext.trans {p q r : Path} (h1 : Ext p q) (h2 : Ext q r) : Ext p r where
  conds := let ⟨c1, e1⟩ := h1.conds; let ⟨c2, e2⟩ := h2.conds; ⟨c1 ++ c2, by rw [e2, e1]; simp⟩
  obls o h := h2.obls o (h1.obls o h)
  worder l h := h2.worder l (h1.worder l h)
  reads l h := h2.reads l (h1.reads l h)
  regions l h := h2.regions l (h1.regions l h)
  winv h := h2.winv (h1.winv h)

theorem PC.of_ext {V : Nat → PBV} {p q : Path} (h : Ext p q) (hq : PC V q) : PC V p := by
  obtain ⟨cs, e⟩ := h.conds
  intro x hx; exact hq x (by rw [e]; exact Array.mem_append_left _ hx)

section Explore
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}
variable {stop : Option (Nat × Nat × Nat)}

/-- A symbolic step under consistent values whose obligations hold is the evaluator's step of
the thread it stands for, within the budget. -/
theorem step_follow (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' : Dag} {o : SOut} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (o, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap) {V : Nat → PBV} {mf : Loc → UInt8} {dz : Dag}
    (hsub : d'.Sub dz) (hV : dz.Cons V m0 mf) (hob : ∀ x ∈ obls', holds V x.1) {th : CTh}
    (hth : GThOK V pa.th th) :
    StepSim V c th.pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm ())
      ∧ th.t.steps < L.cap := by
  have := step_sim hc hstep (hV.mono hsub) hob hth.t hth.lane
  refine ⟨this.2.2, ?_⟩
  have := hth.t.steps
  omega

/-- The unconditional facts of a step. -/
theorem step_ext {pa : Path} {d d' : Dag} {o : SOut} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (o, { dag := d', obls := obls' })) :
    d.Sub d' ∧ (∀ x ∈ pa.obls, x ∈ obls') :=
  let r := step_grows _ _ _ hstep; ⟨r.1, r.2.1⟩

/-- Every successor thread of `step` keeps `pa.th.lane`. -/
theorem step_lane {pa : Path} {d d' : Dag} {o : SOut} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (o, { dag := d', obls := obls' })) :
    SOut.LaneEq pa.th.lane o :=
  (step_grows _ _ _ hstep).2.2

theorem lane_of_next {V : Nat → PBV} {s th1 : STh} {th : CTh} {t' : Thread} {pm' : Concrete.Priv}
    (hth : GThOK V s th)
    (he : Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () = .next t' pm' ())
    (hl : th1.lane = s.lane) :
    t'.ctx.tidx % Group.SIMD = th1.lane ∧ t'.ctx.simdWidth = Group.SIMD := by
  rw [GroupLink.ctx_of_next he, hl]; exact hth.lane

theorem lane_of_stop {V : Nat → PBV} {s th1 : STh} {th : CTh} {t' : Thread} {pm' : Concrete.Priv}
    {e : ThreadEvent} (hth : GThOK V s th)
    (he : Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () = .stop e t' pm' ())
    (hl : th1.lane = s.lane) :
    t'.ctx.tidx % Group.SIMD = th1.lane ∧ t'.ctx.simdWidth = Group.SIMD := by
  rw [GroupLink.ctx_of_stop he, hl]; exact hth.lane

theorem resume_none (t : Thread) : resume t none = { t with pending := 0 } := by cases t; rfl

theorem gth_resumed_none {V : Nat → PBV} {s th1 : STh} {th : CTh} {t' : Thread} {pm' : Concrete.Priv}
    (hth : GThOK V s th) (hok : ThOK V th1 t' pm')
    (hlane : t'.ctx.tidx % Group.SIMD = th1.lane ∧ t'.ctx.simdWidth = Group.SIMD) :
    GThOK V th1 (GroupEval.resumed { th with t := t', pm := pm' } none) :=
  ⟨by simp only [GroupEval.resumed, resume_none]
      exact ⟨hok.fn, hok.pc, hok.regs, hok.allocs, hok.rdst, hok.stack, hok.depth, hok.steps, hok.priv⟩,
    rfl, hth.spin, hth.cap, by simp only [GroupEval.resumed, resume_none]; exact hlane⟩

/-- `explore` after a step to the next instruction. -/
theorem ex_next (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.next th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (IH : ExOK M c p L shared tg m0 stop { pa with th := th1, obls := obls' } d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  have e0 : Ext pa { pa with th := th1, obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, hwm, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨hs, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun x hx => hob x ((hext q hq).1.obls x hx)) hth
  rcases hs with ⟨t', pm', he, hok⟩ | ⟨t', name, rty, vs, line, he, hcall, hok⟩
  · have hst := GroupLink.steps_of_next he
    have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
      hth.stage hth.spin hth.cap hlt he
    obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := pm' } Mm
      ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep)⟩ hmem hw hcont
    refine ⟨fun f hf => ?_, ?_⟩
    · cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog] at hgo' ⊢
        rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
          hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
        unfold nxOf; rw [← hn]
    · unfold nxOf at hres ⊢
      rw [hn]
      exact hres
  · have hst := GroupLink.steps_of_stop he
    let th' := GroupEval.resumed { th with t := t', pm := th.pm } none
    have hg' : GThOK V th1 th' := gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
    have hts' : th'.t.steps = th.t.steps + 1 := by
      simp only [th', GroupEval.resumed, resume_none]; exact hst
    have hgo_step : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
        L.cap { p with yieldShared := true } (k + 1) th =
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
        L.cap { p with yieldShared := true } k th' := fun k => by
      rcases hcall with hl | ⟨hmem', hno, w, h0⟩
      · exact GroupLink.go_lifetime (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
          hth.stage hth.spin hth.cap hlt he hl k
      · exact GroupLink.go_mem_zero (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
          hth.stage hth.spin hth.cap hlt he hmem' hno h0 k
    obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf th' Mm hg' hmem hw hcont
    have hn : nxOf M c p L.cap th = nxOf M c p L.cap th' := by
      unfold nxOf GroupEval.next
      rw [hgo_step L.cap]
      exact hgo' L.cap (by omega)
    refine ⟨fun f hf => ?_, ?_⟩
    · cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog] at hgo' ⊢
        rw [hgo_step f', hgo' f' (by omega), ← hn]
    · rw [hn]
      exact hres

/-- `explore` after a step that forks, with path-feasibility pruning when `x` or `nx` is already
in `pa.conds`. -/
theorem ex_branch_pruned (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d2 d1 : Dag} {a : Array (Path × PEnd)} {x nx : Arg} {t f : STh}
    {obls' : Array (Arg × String)} (takeT : Bool)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.branch x t f, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hnx : d'.not1 x = (d2, nx))
    (hmem : if takeT then x ∈ pa.conds else nx ∈ pa.conds)
    (IHa : ExOK M c p L shared tg m0 stop { pa with th := if takeT then t else f, obls := obls' }
      d2 d1 a) :
    ExOK M c p L shared tg m0 stop pa d d1 a := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨sn, vn⟩ := not1_val hnx
  obtain ⟨sa, hexta, halla⟩ := IHa
  have et : Ext pa { pa with th := if takeT then t else f, obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  refine ⟨hsub.trans (sn.trans sa), fun q hq => ⟨et.trans (hexta q hq).1, (hexta q hq).2⟩,
    fun V mf hV => ?_⟩
  have hnot := vn V m0 mf (hV.mono sa)
  obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hV
  refine ⟨cova, pwa, hwma, fun q hq hpc hob hnf th Mm hth hmemM hw hcont => ?_⟩
  have hobq : ∀ y ∈ obls', holds V y.1 := fun y hy => hob y ((hexta q hq).1.obls y hy)
  obtain ⟨⟨t', he, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps (sn.trans sa) hV hobq hth
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he
  have hfol_step : (∀ f, L.cap - ({ th with t := t' } : CTh).t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f { th with t := t' } = nxOf M c p L.cap { th with t := t' }) →
      ∀ f, L.cap - th.t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f th = nxOf M c p L.cap th := fun hgo' f hf => by
    cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  cases takeT with
  | true =>
    simp only [↓reduceIte] at hmem fola
    have hx : (x.val V 1).getLsbD 0 = true := PC.of_ext (et.trans (hexta q hq).1) hpc x hmem
    simp only [hx, Bool.cond_true] at hok
    obtain ⟨hgo', hres⟩ := fola q hq hpc hob hnf { th with t := t' } Mm ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).1⟩ hmemM hw hcont
    exact ⟨hfol_step hgo', by unfold nxOf at hres ⊢; rw [hn]; exact hres⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem fola
    have hx : (x.val V 1).getLsbD 0 = false := by
      have := hnot.mp (PC.of_ext (et.trans (hexta q hq).1) hpc nx hmem); simpa [holds] using this
    simp only [hx, Bool.cond_false] at hok
    obtain ⟨hgo', hres⟩ := fola q hq hpc hob hnf { th with t := t' } Mm ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).2⟩ hmemM hw hcont
    exact ⟨hfol_step hgo', by unfold nxOf at hres ⊢; rw [hn]; exact hres⟩

/-- `explore` after a step that forks. -/
theorem ex_branch (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d2 dM d3 d1 : Dag} {a b : Array (Path × PEnd)} {x nx : Arg} {t f : STh}
    {obls' : Array (Arg × String)} {visits' : Std.HashMap (Nat × Nat) Nat}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.branch x t f, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hnx : d'.not1 x = (d2, nx))
    (hsM : d2.Sub dM)
    (IHa : ExOK M c p L shared tg m0 stop { pa with th := t, conds := pa.conds.push x, obls := obls', visits := visits' }
      dM d3 a)
    (IHb : ExOK M c p L shared tg m0 stop { pa with th := f, conds := pa.conds.push nx, obls := obls', visits := visits' }
      d3 d1 b) :
    ExOK M c p L shared tg m0 stop pa d d1 (a ++ b) := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  have et : Ext pa { pa with th := t, conds := pa.conds.push x, obls := obls', visits := visits' } :=
    ⟨⟨#[x], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  have ef : Ext pa { pa with th := f, conds := pa.conds.push nx, obls := obls', visits := visits' } :=
    ⟨⟨#[nx], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨sn, vn⟩ := not1_val hnx
  obtain ⟨sa, hexta, halla⟩ := IHa
  obtain ⟨sb, hextb, hallb⟩ := IHb
  refine ⟨hsub.trans (sn.trans (hsM.trans (sa.trans sb))), fun q hq => ?_, fun V mf hV => ?_⟩
  · rcases Array.mem_append.mp hq with hq | hq
    · exact ⟨et.trans (hexta q hq).1, (hexta q hq).2⟩
    · exact ⟨ef.trans (hextb q hq).1, (hextb q hq).2⟩
  have hV3 := hV.mono sb
  have hV2 := hV3.mono (hsM.trans sa)
  have hnot := vn V m0 mf hV2
  obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hV3
  obtain ⟨covb, pwb, hwmb, folb⟩ := hallb V mf hV
  have pct : ∀ q ∈ a, PC V q.1 → holds V x := fun q hq h =>
    PC.of_ext (hexta q hq).1 h x (by simp)
  have pcf : ∀ q ∈ b, PC V q.1 → ¬ holds V x := fun q hq h =>
    hnot.mp (PC.of_ext (hextb q hq).1 h nx (by simp))
  refine ⟨fun hpc => ?_, ?_, fun q hq l => ?_, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  · by_cases hx : holds V x
    · obtain ⟨q, hq, h⟩ := cova fun y hy => by
        simp only [Array.mem_push] at hy
        rcases hy with hy | rfl
        · exact hpc y hy
        · exact hx
      exact ⟨q, Array.mem_append_left _ hq, h⟩
    · obtain ⟨q, hq, h⟩ := covb fun y hy => by
        simp only [Array.mem_push] at hy
        rcases hy with hy | rfl
        · exact hpc y hy
        · exact hnot.mpr hx
      exact ⟨q, Array.mem_append_right _ hq, h⟩
  · rw [Array.toList_append, List.pairwise_append]
    exact ⟨pwa, pwb, fun q hq q' hq' ⟨h1, h2⟩ =>
      pcf q' (Array.mem_toList_iff.mp hq') h2 (pct q (Array.mem_toList_iff.mp hq) h1)⟩
  · rcases Array.mem_append.mp hq with hq' | hq'
    · exact hwma q hq' l
    · exact hwmb q hq' l
  · have hobq : ∀ y ∈ obls', holds V y.1 := fun y hy => by
      rcases Array.mem_append.mp hq with hq' | hq'
      · exact hob y ((hexta q hq').1.obls y hy)
      · exact hob y ((hextb q hq').1.obls y hy)
    obtain ⟨⟨t', he, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
      (sn.trans (hsM.trans (sa.trans sb))) hV hobq hth
    have hst := GroupLink.steps_of_next he
    have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he
    have hfol_step : (∀ f, L.cap - ({ th with t := t' } : CTh).t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f { th with t := t' } = nxOf M c p L.cap { th with t := t' }) →
        ∀ f, L.cap - th.t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f th = nxOf M c p L.cap th := fun hgo' f hf => by
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog] at hgo' ⊢
        rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
          hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
        unfold nxOf; rw [← hn]
    rcases Array.mem_append.mp hq with hq' | hq'
    · have hx : (x.val V 1).getLsbD 0 = true := pct q hq' hpc
      simp only [hx, Bool.cond_true] at hok
      obtain ⟨hgo', hres⟩ := fola q hq' hpc hob hnf { th with t := t' } Mm ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).1⟩ hmem hw hcont
      exact ⟨hfol_step hgo', by unfold nxOf at hres ⊢; rw [hn]; exact hres⟩
    · have hx : (x.val V 1).getLsbD 0 = false := by
        have := pcf q hq' hpc; simpa [holds] using this
      simp only [hx, Bool.cond_false] at hok
      obtain ⟨hgo', hres⟩ := folb q hq' hpc hob hnf { th with t := t' } Mm ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).2⟩ hmem hw hcont
      exact ⟨hfol_step hgo', by unfold nxOf at hres ⊢; rw [hn]; exact hres⟩

/-- `exploreSwitch` splits into exclusive, covering arms matching `switchTarget`. -/
theorem exploreSwitch_sim {run : Path → DM (Array (Path × PEnd))}
    (hrun : ∀ pa d d1 ps, (run pa).run d = .ok (ps, d1) → ExOK M c p L shared tg m0 stop pa d d1 ps)
    {maxP : Nat} {dflt : STh} :
    ∀ (cs : List (Arg × STh)) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd)),
    (exploreSwitch maxP run dflt cs pa).run d = .ok (ps, d1) →
    d.Sub d1 ∧ (∀ q ∈ ps, Ext pa q.1 ∧
      ((∀ prio line pc, q.2 = .barrier prio line pc → pc = q.1.th.pc) ∧
       (stop = none → ∀ fn pc dp, q.2 ≠ .join fn pc dp))) ∧
    ∀ V mf, d1.Cons V m0 mf →
      (PC V pa → ∃ q ∈ ps, PC V q.1) ∧
      ps.toList.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) ∧
      (∀ q ∈ ps, ∀ l,
        (holds V (pa.wcond.getD l (.imm 0)) → holds V (q.1.wcond.getD l (.imm 0))) ∧
        (holds V (pa.rcond.getD l (.imm 0)) → holds V (q.1.rcond.getD l (.imm 0)))) ∧
      ∀ q ∈ ps, PC V q.1 → (∀ o ∈ q.1.obls, holds V o.1) → (∀ why, q.2 ≠ .fault why) →
        Follow M c p L shared tg m0 V { pa with th := switchTarget V cs dflt } q
  | [], pa, d, d1, ps, hx => by
    unfold exploreSwitch at hx
    obtain ⟨s1, hext, hall⟩ := hrun { pa with th := dflt } d d1 ps hx
    have e0 : Ext pa { pa with th := dflt } :=
      ⟨⟨#[], by simp⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
    refine ⟨s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, hall⟩
  | (x, th) :: rest, pa, d, d1, ps, hx => by
    unfold exploreSwitch at hx
    obtain ⟨nx, d2, hnx, hx⟩ := DM.bind_ok hx
    obtain ⟨sn, vn⟩ := not1_val (DM.dm_ok hnx)
    split at hx
    · rename_i hcx
      have hxin : x ∈ pa.conds := Array.contains_iff_mem.mp hcx
      obtain ⟨sa, hexta, halla⟩ := hrun { pa with th } d2 d1 ps hx
      have e0 : Ext pa { pa with th } :=
        ⟨⟨#[], by simp⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
      refine ⟨sn.trans sa, fun q hq => ⟨e0.trans (hexta q hq).1, (hexta q hq).2⟩,
        fun V mf hV => ?_⟩
      obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hV
      refine ⟨cova, pwa, hwma, fun q hq hpc hob hnf => ?_⟩
      have hxT : (x.val V 1).getLsbD 0 = true := PC.of_ext (e0.trans (hexta q hq).1) hpc x hxin
      simpa [switchTarget, hxT] using fola q hq hpc hob hnf
    split at hx
    · rename_i hcnx
      have hnxin : nx ∈ pa.conds := Array.contains_iff_mem.mp hcnx
      obtain ⟨sb, hextb, hallb⟩ := exploreSwitch_sim hrun rest pa d2 d1 ps hx
      refine ⟨sn.trans sb, hextb, fun V mf hV => ?_⟩
      have hnot := vn V m0 mf (hV.mono sb)
      obtain ⟨covb, pwb, hwmb, folb⟩ := hallb V mf hV
      refine ⟨covb, pwb, hwmb, fun q hq hpc hob hnf => ?_⟩
      have hxF : (x.val V 1).getLsbD 0 = false := by
        have := hnot.mp (PC.of_ext (hextb q hq).1 hpc nx hnxin); simpa [holds] using this
      simp only [switchTarget, hxF, Bool.false_eq_true, ↓reduceIte]
      exact folb q hq hpc hob hnf
    obtain ⟨a, d3, ha, hx⟩ := DM.bind_ok hx
    obtain ⟨b, d4, hb, hx⟩ := DM.bind_ok hx
    split at hx
    · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
    obtain ⟨sa, hexta, halla⟩ := hrun { pa with th, conds := pa.conds.push x } d2 d3 a ha
    obtain ⟨sb, hextb, hallb⟩ := exploreSwitch_sim hrun rest { pa with conds := pa.conds.push nx } d3 d1 b hb
    have ea : Ext pa { pa with th, conds := pa.conds.push x } :=
      ⟨⟨#[x], by simp⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
    have eb : Ext pa { pa with conds := pa.conds.push nx } :=
      ⟨⟨#[nx], by simp⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
    refine ⟨sn.trans (sa.trans sb), fun q hq => ?_, fun V mf hV => ?_⟩
    · rcases Array.mem_append.mp hq with hq | hq
      · exact ⟨ea.trans (hexta q hq).1, (hexta q hq).2⟩
      · exact ⟨eb.trans (hextb q hq).1, (hextb q hq).2⟩
    have hV3 := hV.mono sb
    have hV2 := hV3.mono sa
    have hnot := vn V m0 mf hV2
    obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hV3
    obtain ⟨covb, pwb, hwmb, folb⟩ := hallb V mf hV
    have pct : ∀ q ∈ a, PC V q.1 → holds V x := fun q hq h =>
      PC.of_ext (hexta q hq).1 h x (by simp)
    have pcf : ∀ q ∈ b, PC V q.1 → ¬ holds V x := fun q hq h =>
      hnot.mp (PC.of_ext (hextb q hq).1 h nx (by simp))
    refine ⟨fun hpc => ?_, ?_, fun q hq l => ?_, fun q hq hpc hob hnf => ?_⟩
    · by_cases hxV : holds V x
      · obtain ⟨q, hq, h⟩ := cova fun y hy => by
          simp only [Array.mem_push] at hy
          rcases hy with hy | rfl
          · exact hpc y hy
          · exact hxV
        exact ⟨q, Array.mem_append_left _ hq, h⟩
      · obtain ⟨q, hq, h⟩ := covb fun y hy => by
          simp only [Array.mem_push] at hy
          rcases hy with hy | rfl
          · exact hpc y hy
          · exact hnot.mpr hxV
        exact ⟨q, Array.mem_append_right _ hq, h⟩
    · rw [Array.toList_append, List.pairwise_append]
      exact ⟨pwa, pwb, fun q hq q' hq' ⟨h1, h2⟩ =>
        pcf q' (Array.mem_toList_iff.mp hq') h2 (pct q (Array.mem_toList_iff.mp hq) h1)⟩
    · rcases Array.mem_append.mp hq with hq' | hq'
      · exact hwma q hq' l
      · exact hwmb q hq' l
    · rcases Array.mem_append.mp hq with hq' | hq'
      · have hxT : (x.val V 1).getLsbD 0 = true := pct q hq' hpc
        simp only [switchTarget, hxT, ↓reduceIte]
        exact fola q hq' hpc hob hnf
      · have hxF : (x.val V 1).getLsbD 0 = false := by
          have := pcf q hq' hpc; simpa [holds] using this
        simp only [switchTarget, hxF, Bool.false_eq_true, ↓reduceIte]
        exact folb q hq' hpc hob hnf

theorem switchTarget_lane (V : Nat → PBV) {l : Nat} :
    ∀ (cs : List (Arg × STh)) (dflt : STh), (∀ x ∈ cs, x.2.lane = l) → dflt.lane = l →
      (switchTarget V cs dflt).lane = l
  | [], _, _, hd => hd
  | (c, t) :: rest, dflt, hcs, hd => by
    simp only [switchTarget]
    split
    · exact hcs (c, t) (.head _)
    · exact switchTarget_lane V rest dflt (fun x hx => hcs x (.tail _ hx)) hd

/-- `explore` after a symbolic `switch`. -/
theorem ex_switch (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {cs : Array (Arg × STh)} {dflt : STh}
    {obls' : Array (Arg × String)} {run : Path → DM (Array (Path × PEnd))}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.switch cs dflt, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hrun : ∀ pb d_i d_o ps_i, (run pb).run d_i = .ok (ps_i, d_o) → ExOK M c p L shared tg m0 stop pb d_i d_o ps_i)
    (hsw : (exploreSwitch L.maxPaths run dflt cs.toList { pa with obls := obls' }).run d' = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  have hlaneSw := step_lane hstep
  have e0 : Ext pa { pa with obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := exploreSwitch_sim hrun cs.toList { pa with obls := obls' } d' d1 ps hsw
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, hwm, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨t', he, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth.stage hth.spin hth.cap hlt he
  have hltg : (switchTarget V cs.toList dflt).lane = pa.th.lane :=
    switchTarget_lane V cs.toList dflt (fun x hx => hlaneSw.1 x (Array.mem_toList_iff.mp hx)) hlaneSw.2
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t' } Mm ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he hltg⟩ hmem hw hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]
    exact hres

/-- A path that ends at the step (`done`, a fault or a barrier). -/
theorem ex_end (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' : Dag} {o : SOut} {obls' : Array (Arg × String)} {th1 : STh} {e : PEnd}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (o, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hpc : (∀ prio line pc, e = .barrier prio line pc → pc = th1.pc) ∧ (∀ fn pc dp, e ≠ .join fn pc dp))
    (hend : ∀ V mf, d'.Cons V m0 mf → (∀ x ∈ obls', holds V x.1) → (∀ why, e ≠ .fault why) →
      ∀ th : CTh, GThOK V pa.th th → th.t.steps < L.cap →
      StepSim V c th.pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm ()) →
      (∀ f, L.cap - th.t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f th = nxOf M c p L.cap th) ∧
      EndOK (nxOf M c p L.cap) V { pa with th := th1, obls := obls' } e (⟨nxOf M c p L.cap th, 0, #[]⟩ : MTh CTh M)) :
    ExOK M c p L shared tg m0 stop pa d d' #[({ pa with th := th1, obls := obls' }, e)] := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  have e0 : Ext pa { pa with th := th1, obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  refine ⟨hsub, fun q hq => ?_, fun V mf hV => ⟨fun h => ⟨_, Array.mem_singleton.mpr rfl, h⟩,
    by simp, fun q hq l => by rw [Array.mem_singleton.mp hq]; exact ⟨id, id⟩,
    fun q hq hpcq hob hnf th Mm hth hmem hw _ => ?_⟩⟩
  · rw [Array.mem_singleton.mp hq]; exact ⟨e0, ⟨hpc.1, fun _ => hpc.2⟩⟩
  · rw [Array.mem_singleton.mp hq] at hob hnf ⊢
    obtain ⟨hs, hlt⟩ := step_follow hc hcap hstep hsteps (Dag.Sub.refl _) hV hob hth
    obtain ⟨hgo, heok⟩ := hend V mf hV hob hnf th hth hlt hs
    exact ⟨hgo, 0, _, Mm, fun _ => False, fun _ => False, GroupLink.Steps.refl _ _ _ _,
      fun _ h => h.elim, fun _ h => h.elim, fun _ h => by simp at h, hmem, fun _ _ => rfl, heok⟩

/-- The path after a store of bytes `bs` at offset `o` of allocation `(as, al)`. -/
def Path.stored (pa : Path) (th : STh) (obls : Array (Arg × String)) (bs : Array Arg)
    (as al o n : Nat) : Path :=
  let F := (List.range n).foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond)
  { pa with th, obls, writes := F.1, worder := F.2.1, wcond := F.2.2 }

theorem imm_toInt {V : Nat → PBV} {o : Nat} (ho : o < 2 ^ 63) :
    ((Arg.imm o).val V 64).toInt = (o : Int) := by
  simp only [Arg.val]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem loc_add_sloc (as al o i : Nat) :
    (⟨as, al, ((o : Int)).toNat⟩ : Loc).add i = sloc as al o i := by
  simp [Loc.add, sloc]

theorem getD_of_get? {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    {m : Std.HashMap α β} {k : α} {v d : β} (h : m.get? k = some v) : m.getD k d = v := by
  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, h]; rfl

theorem holds_one (V : Nat → PBV) : holds V (.imm 1) := by
  simp [holds, Arg.val]

theorem not_holds_imm0 (V : Nat → PBV) : ¬ holds V (.imm 0) := by
  simp [holds, Arg.val]

/-- `explore` after a store at a constant offset. -/
theorem ex_store (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d2 d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {th1 : STh}
    {obls' : Array (Arg × String)} {as al o n S aw : Nat} {x : Arg} {bs : Array Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v (.ptr as al (.imm o)) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S)
    (ho : o < 2 ^ 63) (hon : o + n ≤ S)
    (hbs : (bytesOf aw n x).run d' = .ok (bs, d2))
    (IH : ExOK M c p L shared tg m0 stop (pa.stored th1 obls' bs as al o n) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hbs
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs as al o pa.writes pa.worder pa.wcond n
  have e0 : Ext pa (pa.stored th1 obls' bs as al o n) :=
    ⟨⟨#[], by simp [Path.stored]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V ((pa.stored th1 obls' bs as al o n).wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨t', xv, ptrv, alg, line, he, hxv, hpv, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (s2.trans s1) hV (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hoff : ((Arg.imm o).val V 64).toInt = (o : Int) := by
    simp only [Arg.val]
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  simp only [SVOK, hoff] at hpv
  subst hpv
  obtain ⟨hn0, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
    (fun i hi => vbs V m0 mf (hV.mono s1) i hi) hxv
  have hns := GroupLink.next_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, ((o : Int)).toNat⟩ line
    (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 := (F5 hw).2
  have hmem2 : MemOK V m0 tg (PView (pa.stored th1 obls' bs as al o n) shared)
      (writeN Mm ⟨as, al, ((o : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView (pa.stored th1 obls' bs as al o n) shared (sloc as al o i) = some bs[i]! := by
        simp only [PView, Path.stored]; rw [F1 i hi]; rfl
      rw [this]
      simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi]
    · have hne : ∀ i < n, a ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView (pa.stored th1 obls' bs as al o n) shared a = PView pa shared a := by
        simp only [PView, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al o i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, ((o : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after a composite store at a constant offset (`encodeBytes`). -/
theorem ex_store_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d2 d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {th1 : STh}
    {obls' : Array (Arg × String)} {as al o n S : Nat} {bs : Array Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v (.ptr as al (.imm o)) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S)
    (ho : o < 2 ^ 63) (hon : o + n ≤ S)
    (hbs : (encodeBytes c.L ty v n).run d' = .ok (bs, d2))
    (IH : ExOK M c p L shared tg m0 stop (pa.stored th1 obls' bs as al o n) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨hn0, -, hnsz⟩ := codecSize_ok c.L c.ftz hcsz
  obtain ⟨hbsz, s2, venc⟩ := encodeBytes_ok_codec c.L c.ftz hnsz.symm hbs
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs as al o pa.writes pa.worder pa.wcond n
  have e0 : Ext pa (pa.stored th1 obls' bs as al o n) :=
    ⟨⟨#[], by simp [Path.stored]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V ((pa.stored th1 obls' bs as al o n).wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨t', xv, ptrv, alg, line, he, hxv, hpv, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (s2.trans s1) hV (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hoff : ((Arg.imm o).val V 64).toInt = (o : Int) := imm_toInt ho
  simp only [SVOK, hoff] at hpv
  subst hpv
  obtain ⟨bsC, henc, hsize, hsz, hbyte⟩ := venc V m0 mf (hV.mono s1) xv hxv
  have hns := GroupLink.next_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, ((o : Int)).toNat⟩ line
    (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 := (F5 hw).2
  have hmem2 : MemOK V m0 tg (PView (pa.stored th1 obls' bs as al o n) shared)
      (writeN Mm ⟨as, al, ((o : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView (pa.stored th1 obls' bs as al o n) shared (sloc as al o i) = some bs[i]! := by
        simp only [PView, Path.stored]; rw [F1 i hi]; rfl
      rw [this]
      simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi]
    · have hne : ∀ i < n, a ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView (pa.stored th1 obls' bs as al o n) shared a = PView pa shared a := by
        simp only [PView, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al o i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, ((o : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- A byte as path `pa` sees it is the byte of the memory the path describes. -/
theorem byte_val (hinit : InitOK init tg m0) {pa : Path} {l : Loc} {d d' : Dag} {a : Arg}
    (h : (pa.byte shared init l).run d = .ok (a, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
      (Mm l).toNat = (a.val V 8).toNat := by
  unfold Path.byte at h
  split at h
  · rename_i a' ha
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun V mf _ Mm hm => ?_⟩
    have := hm l
    simp only [PView, ha] at this
    exact this
  · rename_i ha
    obtain ⟨s, htg, v⟩ := hinit l d a d' h
    refine ⟨s, fun V mf hc Mm hm => ?_⟩
    have := hm l
    simp only [PView, ha] at this
    rw [this htg, v V mf hc]

/-- The value of bytes `ls` as path `pa` sees them, as one node. -/
theorem word_val (hinit : InitOK init tg m0) {pa : Path} {ls : List Loc} {d d2 d3 : Dag}
    {bl : List Arg} {v : Arg} (hn : 0 < ls.length)
    (h1 : (ls.mapM (pa.byte shared init)).run d = .ok (bl, d2))
    (h2 : (concatBytes bl.toArray).run d2 = .ok (v, d3)) :
    d.Sub d3 ∧ ∀ V mf, d3.Cons V m0 mf → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
      (v.val V (8 * ls.length)).toNat = leL (ls.map fun l => (Mm l).toNat) := by
  obtain ⟨s1, hl, v1⟩ := DM.mapM_ok
    (fun (l : Loc) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
    (fun l d a d' e => byte_val hinit e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (Dag.Cons.mono hs hc)) _ _ _ _ h1
  obtain ⟨s2, v2⟩ := concatBytes_val (by simp; omega) h2
  refine ⟨s1.trans s2, fun V mf hc Mm hm => ?_⟩
  have := v2 V m0 mf hc
  have hsz : bl.toArray.size = ls.length := by simp [hl]
  rw [hsz] at this
  rw [this]
  congr 1
  simp only [vals8]
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map]
  exact (v1 i (by simpa [hl] using h2) (by simpa using h2) V mf (hc.mono s2) Mm hm).symm

/-- A byte as a view and the bytes before the launch give it. -/
def cb (V : Nat → PBV) (m0 : Loc → UInt8) (look : Loc → Option Arg) (l : Loc) : Nat :=
  match look l with
  | some a => (a.val V 8).toNat
  | none => (m0 l).toNat

theorem cb_lt (V : Nat → PBV) (m0 : Loc → UInt8) (look : Loc → Option Arg) (l : Loc) :
    cb V m0 look l < 256 := by
  unfold cb; split
  · exact (Arg.val V 8 _).isLt
  · exact (m0 l).toNat_lt

theorem memOK_cb {V : Nat → PBV} {look : Loc → Option Arg} {Mm : Loc → UInt8} {l : Loc}
    (hm : MemOK V m0 tg look Mm) (htg : look l = none → tg l = false) :
    (Mm l).toNat = cb V m0 look l := by
  have := hm l
  unfold cb
  split
  · rename_i a ha; rw [ha] at this; exact this
  · rename_i ha; rw [ha] at this; rw [this (htg ha)]

theorem leL_lt : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → leL l < 2 ^ (8 * l.length)
  | [], _ => by simp [leL]
  | x :: l, h => by
    have h1 := leL_lt l fun y hy => h y (.tail _ hy)
    have h2 := h x (.head _)
    have e : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_succ, Nat.pow_add]
    simp only [leL, List.length_cons]
    rw [e]
    omega

theorem byte_val' (hinit : InitOK init tg m0) {pa : Path} {l : Loc} {d d' : Dag} {a : Arg}
    (h : (pa.byte shared init l).run d = .ok (a, d')) :
    d.Sub d' ∧ (PView pa shared l = none → tg l = false) ∧ ∀ V mf, d'.Cons V m0 mf →
      (a.val V 8).toNat = cb V m0 (PView pa shared) l := by
  unfold Path.byte at h
  split at h
  · rename_i a' ha
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun h' => (by unfold PView at h'; rw [ha] at h'; cases h'),
      fun V mf _ => ?_⟩
    simp only [cb, PView, ha]
  · rename_i ha
    obtain ⟨s, htg, v⟩ := hinit l d a d' h
    exact ⟨s, fun _ => htg, fun V mf hc => by simp only [cb, PView, ha]; exact v V mf hc⟩

/-- An element of a gather: `n` bytes at `loc i`. -/
theorem wordJ_val (hinit : InitOK init tg m0) {pa : Path} {n : Nat} {loc : Nat → Loc}
    {d d' : Dag} {v : Arg} (hn : 0 < n)
    (h : (do concatBytes (← (List.range n).mapM fun i => pa.byte shared init (loc i)).toArray :
      DM Arg).run d = .ok (v, d')) :
    d.Sub d' ∧ (∀ i < n, PView pa shared (loc i) = none → tg (loc i) = false) ∧
      ∀ V mf, d'.Cons V m0 mf →
        v.val V (8 * n) = BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
          cb V m0 (PView pa shared) (loc i))) := by
  obtain ⟨bl, d2, h1, h2⟩ := DM.bind_ok h
  obtain ⟨s1, hl, v1⟩ := DM.mapM_ok
    (fun (i : Nat) (a : Arg) (d : Dag) => (PView pa shared (loc i) = none → tg (loc i) = false) ∧
      ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      (a.val V 8).toNat = cb V m0 (PView pa shared) (loc i))
    (fun i d a d' e => let r := byte_val' hinit e; ⟨r.1, r.2.1, r.2.2⟩)
    (fun _ _ _ _ hp hs => ⟨hp.1, fun V mf hc => hp.2 V mf (Dag.Cons.mono hs hc)⟩) _ _ _ _ h1
  simp only [List.length_range] at hl
  obtain ⟨s2, v2⟩ := concatBytes_val (by simp; omega) h2
  refine ⟨s1.trans s2, fun i hi => ?_, fun V mf hc => ?_⟩
  · have := (v1 i (by omega) (by simpa using hi)).1
    simpa using this
  have := v2 V m0 mf hc
  have hsz : bl.toArray.size = n := by simp [hl]
  rw [hsz] at this
  apply BitVec.eq_of_toNat_eq
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · congr 1
    simp only [vals8]
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map]
    have := (v1 i (by simpa [hl] using h2) (by simpa using h2)).2 V mf (hc.mono s2)
    simpa using this
  · have := leL_lt ((List.range n).map fun i => cb V m0 (PView pa shared) (loc i))
      (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact cb_lt _ _ _ _)
    simpa using this

theorem resume_some (t : Thread) (x : Val) :
    resume t (some x) = { t with regs := t.regs.setIfInBounds t.pending x, pending := 0 } := by
  cases t; rfl

theorem regsOK_set {V : Nat → PBV} {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) (i : Nat)
    {s : SV} {v : Val} (hv : SVOK V s v) : RegsOK V (ss.setIfInBounds i s) (vs.setIfInBounds i v) := by
  refine ⟨by simp [h.1], fun j h1 h2 => ?_⟩
  have h1' : j < ss.size := by simpa using h1
  have h2' : j < vs.size := by simpa using h2
  rw [Array.getElem_setIfInBounds h1', Array.getElem_setIfInBounds h2']
  by_cases hij : i = j
  · simp [hij, hv]
  · simp only [hij, ite_false]; exact h.2 j h1' h2'

theorem gth_resumed_some {V : Nat → PBV} {s th1 : STh} {th : CTh} {t' : Thread} {pm' : Concrete.Priv}
    {dst : Nat} {sv : SV} {val : Val}
    (hth : GThOK V s th) (hok : ThOK V th1 t' pm') (hpend : t'.pending = dst) (hsv : SVOK V sv val)
    (hlane : t'.ctx.tidx % Group.SIMD = th1.lane ∧ t'.ctx.simdWidth = Group.SIMD) :
    GThOK V { th1 with regs := th1.regs.setIfInBounds dst sv }
      (GroupEval.resumed { th with t := t', pm := pm' } (some val)) :=
  ⟨by simp only [GroupEval.resumed, resume_some]
      exact ⟨hok.fn, hok.pc, by rw [hpend]; exact regsOK_set hok.regs dst hsv,
        hok.allocs, hok.rdst, hok.stack, hok.depth, hok.steps, hok.priv⟩,
    rfl, hth.spin, hth.cap, by simp only [GroupEval.resumed, resume_some]; exact hlane⟩

/-- Specification of `addConstReads`. -/
theorem addConstReads_spec (ls : Array Loc) (r : Std.HashSet Loc) (rc : Std.HashMap Loc Arg) :
    let res := addConstReads ls r rc
    (∀ l ∈ r, l ∈ res.1) ∧ (∀ l ∈ ls, l ∈ res.1) ∧
    (∀ V l, holds V (rc.getD l (.imm 0)) → holds V (res.2.getD l (.imm 0))) ∧
    (∀ V l, l ∈ ls → holds V (res.2.getD l (.imm 0))) := by
  unfold addConstReads
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List Loc) (r0 : Std.HashSet Loc) (rc0 : Std.HashMap Loc Arg),
      let res := xs.foldl (fun (r, rc) l => (r.insert l, rc.insert l (.imm 1))) (r0, rc0)
      (∀ l ∈ r0, l ∈ res.1) ∧ (∀ l ∈ xs, l ∈ res.1) ∧
      (∀ V l, holds V (rc0.getD l (.imm 0)) → holds V (res.2.getD l (.imm 0))) ∧
      (∀ V l, l ∈ xs → holds V (res.2.getD l (.imm 0))) by
    obtain ⟨h1, h2, h3, h4⟩ := this ls.toList r rc
    exact ⟨h1, fun l hl => h2 l (Array.mem_toList_iff.mpr hl), h3,
      fun V l hl => h4 V l (Array.mem_toList_iff.mpr hl)⟩
  intro xs
  induction xs with
  | nil =>
    intro r0 rc0
    exact ⟨fun _ h => h, fun _ h => by simp at h, fun _ _ h => h, fun _ _ h => by simp at h⟩
  | cons x rest ih =>
    intro r0 rc0
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (r0.insert x) (rc0.insert x (.imm 1))
    refine ⟨fun l hl => h1 l (Std.HashSet.mem_insert.mpr (.inr hl)),
      fun l hl => ?_, fun V l hl => h3 V l ?_, fun V l hl => ?_⟩
    · rcases List.mem_cons.mp hl with rfl | hl'
      · exact h1 l (Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true l)))
      · exact h2 l hl'
    · by_cases hxl : x = l
      · subst hxl; rw [getD_of_get? (v := .imm 1) (by simp)]; exact holds_one V
      · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
          Std.HashMap.get?_insert, show (x == l) = false by simp [hxl]]
        simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hl
    · rcases List.mem_cons.mp hl with rfl | hl'
      · exact h3 V l (by rw [getD_of_get? (v := .imm 1) (by simp)]; exact holds_one V)
      · exact h4 V l hl'

/-- `gatherReadByte` extends `reads` and disjunctively updates `rcond`. -/
theorem gatherReadByte_ok {as al j n : Nat} {hj : Arg}
    {st st' : Std.HashSet Loc × Std.HashMap Loc Arg} {i : Nat} {d d' : Dag}
    (h : (gatherReadByte as al j n hj st i).run d = .ok (st', d')) :
    d.Sub d' ∧ (∀ l ∈ st.1, l ∈ st'.1) ∧ (⟨as, al, j * n + i⟩ : Loc) ∈ st'.1 ∧
    ∀ V mf, d'.Cons V m0 mf →
      (∀ l, holds V (st.2.getD l (.imm 0)) → holds V (st'.2.getD l (.imm 0))) ∧
      (holds V hj → holds V (st'.2.getD ⟨as, al, j * n + i⟩ (.imm 0))) := by
  unfold gatherReadByte at h
  dsimp only at h
  let l0 : Loc := ⟨as, al, j * n + i⟩
  have hnc_ok : ∃ nc, st' = (st.1.insert l0, st.2.insert l0 nc) ∧ d.Sub d' ∧
      ∀ V mf, d'.Cons V m0 mf →
        (holds V (st.2.getD l0 (.imm 0)) → holds V nc) ∧ (holds V hj → holds V nc) := by
    cases hget : st.2.get? l0 with
    | none =>
      rw [show st.2.get? ⟨as, al, j * n + i⟩ = none from hget] at h
      obtain ⟨nc, d1, hnc, hp⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hnc
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      refine ⟨nc, rfl, Dag.Sub.refl _, fun V mf _ => ⟨fun hl0 => ?_, id⟩⟩
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget] at hl0
      exact (not_holds_imm0 V hl0).elim
    | some prev =>
      rw [show st.2.get? ⟨as, al, j * n + i⟩ = some prev from hget] at h
      dsimp only at h
      split at h
      · obtain ⟨nc, d1, hnc, hp⟩ := DM.bind_ok h
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hnc
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
        exact ⟨.imm 1, rfl, Dag.Sub.refl _, fun V _ _ => ⟨fun _ => holds_one V, fun _ => holds_one V⟩⟩
      · obtain ⟨nc, d1, hnc, hp⟩ := DM.bind_ok h
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
        obtain ⟨s1, v1⟩ := or1_val (DM.dm_ok hnc)
        refine ⟨nc, rfl, s1, fun V mf hc => ⟨fun hl0 => ?_, fun hhj => (v1 V m0 mf hc).mpr (.inr hhj)⟩⟩
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget] at hl0
        exact (v1 V m0 mf hc).mpr (.inl hl0)
  obtain ⟨nc, rfl, s1, v1⟩ := hnc_ok
  refine ⟨s1, fun l hl => Std.HashSet.mem_insert.mpr (.inr hl),
    Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true l0)), fun V mf hc => ⟨fun l hl => ?_, fun hhj => ?_⟩⟩
  · by_cases hll : l0 = l
    · subst hll
      rw [getD_of_get? (v := nc) (by simp)]
      exact (v1 V mf hc).1 hl
    · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        Std.HashMap.get?_insert, show (l0 == l) = false by simp [hll]]
      simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hl
  · rw [getD_of_get? (v := nc) (by simp [l0])]
    exact (v1 V mf hc).2 hhj

/-- Specification of `gatherReads`. -/
theorem gatherReads_ok {pa : Path} {as al n cnt : Nat} {hitOf : Nat → DM Arg}
    (Hit : (Nat → PBV) → Nat → Prop)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    {r' : Std.HashSet Loc} {rc' : Std.HashMap Loc Arg} {d d1 : Dag}
    (h : (gatherReads pa as al n cnt hitOf).run d = .ok ((r', rc'), d1)) :
    d.Sub d1 ∧ (∀ l ∈ pa.reads, l ∈ r') ∧
    (∀ j < cnt, ∀ i < n, ({ space := as, alloc := al, off := j * n + i } : Loc) ∈ r') ∧
    ∀ V mf, d1.Cons V m0 mf →
      (∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (rc'.getD l (.imm 0))) ∧
      (∀ j < cnt, Hit V j → ∀ i < n, holds V (rc'.getD ⟨as, al, j * n + i⟩ (.imm 0))) := by
  have hinner : ∀ (j : Nat) (hj : Arg) (is : List Nat) (st0 st1 : Std.HashSet Loc × Std.HashMap Loc Arg)
      (da db : Dag),
      (is.foldlM (gatherReadByte as al j n hj) st0).run da = .ok (st1, db) →
      da.Sub db ∧ (∀ l ∈ st0.1, l ∈ st1.1) ∧
      (∀ i ∈ is, ({ space := as, alloc := al, off := j * n + i } : Loc) ∈ st1.1) ∧
      ∀ V mf, db.Cons V m0 mf →
        (∀ l, holds V (st0.2.getD l (.imm 0)) → holds V (st1.2.getD l (.imm 0))) ∧
        (holds V hj → ∀ i ∈ is, holds V (st1.2.getD ⟨as, al, j * n + i⟩ (.imm 0))) := by
    intro j hj is
    induction is with
    | nil =>
      intro st0 st1 da db h0
      simp only [List.foldlM_nil] at h0; obtain ⟨rfl, rfl⟩ := DM.pure_ok h0
      exact ⟨Dag.Sub.refl _, fun _ h => h, fun _ h => by simp at h,
        fun _ _ _ => ⟨fun _ h => h, fun _ _ h => by simp at h⟩⟩
    | cons i rest ih =>
      intro st0 st1 da db h0
      simp only [List.foldlM_cons] at h0
      obtain ⟨stm, dm, h1, h2⟩ := DM.bind_ok h0
      obtain ⟨s1, hr1, hm1, v1⟩ := gatherReadByte_ok (m0 := m0) h1
      obtain ⟨s2, hr2, hm2, v2⟩ := ih stm st1 dm db h2
      refine ⟨s1.trans s2, fun l hl => hr2 l (hr1 l hl), fun i' hi' => ?_, fun V mf hc => ⟨fun l hl => ?_, fun hhj i' hi' => ?_⟩⟩
      · rcases List.mem_cons.mp hi' with rfl | hi''
        · exact hr2 _ hm1
        · exact hm2 i' hi''
      · exact (v2 V mf hc).1 l ((v1 V mf (hc.mono s2)).1 l hl)
      · rcases List.mem_cons.mp hi' with rfl | hi''
        · exact (v2 V mf hc).1 _ ((v1 V mf (hc.mono s2)).2 hhj)
        · exact (v2 V mf hc).2 hhj i' hi''
  have houter : ∀ (js : List Nat) (st0 st1 : Std.HashSet Loc × Std.HashMap Loc Arg) (da db : Dag),
      (js.foldlM (fun st j => do let hj ← hitOf j; (List.range n).foldlM (gatherReadByte as al j n hj) st) st0).run da =
        .ok (st1, db) →
      da.Sub db ∧ (∀ l ∈ st0.1, l ∈ st1.1) ∧
      (∀ j ∈ js, ∀ i < n, ({ space := as, alloc := al, off := j * n + i } : Loc) ∈ st1.1) ∧
      ∀ V mf, db.Cons V m0 mf →
        (∀ l, holds V (st0.2.getD l (.imm 0)) → holds V (st1.2.getD l (.imm 0))) ∧
        (∀ j ∈ js, Hit V j → ∀ i < n, holds V (st1.2.getD ⟨as, al, j * n + i⟩ (.imm 0))) := by
    intro js
    induction js with
    | nil =>
      intro st0 st1 da db h0
      simp only [List.foldlM_nil] at h0; obtain ⟨rfl, rfl⟩ := DM.pure_ok h0
      exact ⟨Dag.Sub.refl _, fun _ h => h, fun _ h => by simp at h,
        fun _ _ _ => ⟨fun _ h => h, fun _ h => by simp at h⟩⟩
    | cons j rest ih =>
      intro st0 st1 da db h0
      simp only [List.foldlM_cons] at h0
      obtain ⟨stm, dm, h1, h2⟩ := DM.bind_ok h0
      obtain ⟨hj, dh, hhj, h1'⟩ := DM.bind_ok h1
      obtain ⟨sh, vh⟩ := hh j da hj dh hhj
      obtain ⟨si, hri, hmi, vi⟩ := hinner j hj (List.range n) st0 stm dh dm h1'
      obtain ⟨s2, hr2, hm2, v2⟩ := ih stm st1 dm db h2
      refine ⟨sh.trans (si.trans s2), fun l hl => hr2 l (hri l hl), fun j' hj' i hi => ?_,
        fun V mf hc => ⟨fun l hl => ?_, fun j' hj' hhit i hi => ?_⟩⟩
      · rcases List.mem_cons.mp hj' with rfl | hj''
        · exact hr2 _ (hmi i (List.mem_range.mpr hi))
        · exact hm2 j' hj'' i hi
      · exact (v2 V mf hc).1 l ((vi V mf (hc.mono s2)).1 l hl)
      · rcases List.mem_cons.mp hj' with rfl | hj''
        · have hhV : holds V hj := (vh V m0 mf (hc.mono (si.trans s2))).mpr hhit
          exact (v2 V mf hc).1 _ ((vi V mf (hc.mono s2)).2 hhV i (List.mem_range.mpr hi))
        · exact (v2 V mf hc).2 j' hj'' hhit i hi
  unfold gatherReads at h
  obtain ⟨s1, hr1, hm1, v1⟩ := houter (List.range cnt) (pa.reads, pa.rcond) (r', rc') d d1 h
  exact ⟨s1, hr1, fun j hj i hi => hm1 j (List.mem_range.mpr hj) i hi,
    fun V mf hc => ⟨(v1 V mf hc).1, fun j hj hhit i hi => (v1 V mf hc).2 j (List.mem_range.mpr hj) hhit i hi⟩⟩

/-- `explore` after a load whose bytes are `n` bytes from offset `o0` (under the node values),
the value `acc` being their little-endian number. -/
theorem ex_load (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB dC d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {offA : Arg}
    {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {as al n S : Nat}
    {mk : Arg → DM SV} {acc : Arg} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.load ty (.ptr as al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hsc : scalarOf ty = some (n, mk)) (has : 0 < as) (has3 : as ≤ 3)
    (hSz : L.sizes.get? (as, al) = some S)
    (hdA : d'.Sub dA) (hmk : (mk acc).run dA = .ok (sv, dB))
    (hdR : dB.Sub dC)
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hrc : ∀ V mf, dC.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0)))
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ S ∧
        (∀ i < n, ((⟨as, al, o0 + i⟩ : Loc) ∈ pl.reads ∧ holds V (pl.rcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∨
          (as, al) ∈ pl.regions) ∧
        (acc.val V (8 * n)).toNat = leL ((List.range n).map fun i => (Mm ⟨as, al, o0 + i⟩).toNat))
    (IH : ExOK M c p L shared tg m0 stop pl dC d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨hn0, hnsz, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdA.trans (smk.trans (hdR.trans s1))), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc V mf (hV.mono s1) l hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨t', ptr, alg, line, he, hp, hok, hpend⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdA.trans (smk.trans (hdR.trans s1))) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hrd0, hval⟩ := hsem V mf hV hobq Mm hmem
  simp only [SVOK, hoff] at hp
  subst hp
  have hnl := GroupLink.next_load (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth'.stage hth'.spin hth'.cap hlt he has has3 (by omega)
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ty)
    (by omega) ⟨as, al, ((o0 : Int)).toNat⟩ line { th with t := t', pm := th.pm }
    (fun th bs => GroupEval.answer (Concrete.codec c.L c.ftz) th ty line bs) Mm
  rw [← hnsz] at hlr
  have hadd : ∀ i, (⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i = ⟨as, al, o0 + i⟩ := fun i => by
    simp [Loc.add]
  obtain ⟨val, hdec, hsv⟩ := vmk V m0 mf (hV.mono (hdR.trans s1))
    ⟨((List.range n).map fun i => Mm ((⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i)).toArray⟩
    (by simp [ByteArray.size]) (by rw [leNat_read, hval]; simp only [hadd])
  have hu := GroupLink.uninit_eq c.L c.ftz (n := (Concrete.codec c.L c.ftz).size ty)
    (bs := ⟨((List.range n).map fun i => Mm ((⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i)).toArray⟩)
    (by simp [ByteArray.size]; exact hnsz)
  rw [GroupLink.answer_ok (Concrete.codec c.L c.ftz) hu hdec] at hlr
  rw [← hnsz] at hnl
  have hg2 : GThOK V pl.th (GroupEval.resumed { th with t := t', pm := th.pm } (some val)) := by
    rw [hth]; exact gth_resumed_some hth' hok hpend hsv (lane_of_stop hth' he (step_lane hstep))
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, n + k, x', M', fun a => False ∨ W a,
    fun a => (∃ i < n, a = (⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i) ∨ R a,
    ?_, ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_load (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth'.stage hth'.spin hth'.cap hlt he has has3 (by omega) f'
  · unfold nxOf at hst hlr ⊢; rw [hnl]; exact GroupLink.Steps.trans _ hlr hst
  · rintro a (h | h)
    · exact h.elim
    · exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [hadd]
      rcases hrd0 i hi with ⟨hr1, hrc1⟩ | h
      · exact .inl ⟨(hext q hq).1.reads _ hr1, (hwm q hq _).2 hrc1⟩
      · exact .inr ((hext q hq).1.regions _ h)
    · exact hR a h
  · rintro a ((h | h) | (⟨i, hi, rfl⟩ | h))
    · exact h.elim
    · exact hB a (.inl h)
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inr h)

/-- `explore` after a composite load decoded via `decodeBytes`. -/
theorem ex_load_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB dC d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {offA : Arg}
    {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {as al n S : Nat}
    {bs : Array Arg} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.load ty (.ptr as al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n) (hbsz : bs.size = n)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S)
    (hdA : d'.Sub dA) (hdec : (decodeBytes c.L ty bs).run dA = .ok (sv, dB))
    (hdR : dB.Sub dC)
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hrc : ∀ V mf, dC.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0)))
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ S ∧
        (∀ i < n, ((⟨as, al, o0 + i⟩ : Loc) ∈ pl.reads ∧ holds V (pl.rcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∨
          (as, al) ∈ pl.regions) ∧
        ∀ i < n, (Mm ⟨as, al, o0 + i⟩).toNat = (bs[i]!.val V 8).toNat)
    (IH : ExOK M c p L shared tg m0 stop pl dC d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨hn0, -, hnsz⟩ := codecSize_ok c.L c.ftz hcsz
  obtain ⟨sdec, vdec⟩ := decodeBytes_ok_codec c.L c.ftz (by rw [hbsz, ← hnsz]) hdec
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdA.trans (sdec.trans (hdR.trans s1))), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc V mf (hV.mono s1) l hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨t', ptr, alg, line, he, hp, hok, hpend⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdA.trans (sdec.trans (hdR.trans s1))) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hrd0, hbytes⟩ := hsem V mf hV hobq Mm hmem
  simp only [SVOK, hoff] at hp
  subst hp
  have hnl := GroupLink.next_load (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth'.stage hth'.spin hth'.cap hlt he has has3 (by omega)
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ty)
    (by omega) ⟨as, al, ((o0 : Int)).toNat⟩ line { th with t := t', pm := th.pm }
    (fun th bs => GroupEval.answer (Concrete.codec c.L c.ftz) th ty line bs) Mm
  rw [hnsz] at hlr
  have hadd : ∀ i, (⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i = ⟨as, al, o0 + i⟩ := fun i => by
    simp [Loc.add]
  obtain ⟨val, hdecv, hsv⟩ := vdec V m0 mf (hV.mono (hdR.trans s1))
    ⟨((List.range n).map fun i => Mm ((⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i)).toArray⟩
    (by simp [ByteArray.size, hbsz]) (fun i hi => by
      have hi' : i < n := by omega
      rw [ByteArray.get!, getElem!_pos _ i (by simp; exact hi'), List.getElem_toArray,
        List.getElem_map, List.getElem_range, hadd]
      exact hbytes i hi')
  have hu := GroupLink.uninit_eq c.L c.ftz (n := (Concrete.codec c.L c.ftz).size ty)
    (bs := ⟨((List.range n).map fun i => Mm ((⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i)).toArray⟩)
    (by simp [ByteArray.size]; exact hnsz.symm)
  rw [GroupLink.answer_ok (Concrete.codec c.L c.ftz) hu hdecv] at hlr
  rw [hnsz] at hnl
  have hg2 : GThOK V pl.th (GroupEval.resumed { th with t := t', pm := th.pm } (some val)) := by
    rw [hth]; exact gth_resumed_some hth' hok hpend hsv (lane_of_stop hth' he (step_lane hstep))
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, n + k, x', M', fun a => False ∨ W a,
    fun a => (∃ i < n, a = (⟨as, al, ((o0 : Int)).toNat⟩ : Loc).add i) ∨ R a,
    ?_, ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_load (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth'.stage hth'.spin hth'.cap hlt he has has3 (by omega) f'
  · unfold nxOf at hst hlr ⊢; rw [hnl]; exact GroupLink.Steps.trans _ hlr hst
  · rintro a (h | h)
    · exact h.elim
    · exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [hadd]
      rcases hrd0 i hi with ⟨hr1, hrc1⟩ | h
      · exact .inl ⟨(hext q hq).1.reads _ hr1, (hwm q hq _).2 hrc1⟩
      · exact .inr ((hext q hq).1.regions _ h)
    · exact hR a h
  · rintro a ((h | h) | (⟨i, hi, rfl⟩ | h))
    · exact h.elim
    · exact hB a (.inl h)
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inr h)

theorem ult_holds {d d' : Dag} {aw : Nat} {a b r : Arg} (h : d.cmp .ult aw a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V r ↔ (a.val V aw).toNat < (b.val V aw).toNat) := by
  obtain ⟨s, v⟩ := cmp_val (by nofun) h
  refine ⟨s, fun V m0 mf hc => ?_⟩
  simp only [holds, v V m0 mf hc, Node.sem, BitVec.ult_eq_decide]
  by_cases hlt : (a.val V aw).toNat < (b.val V aw).toNat <;> simp [hlt]

theorem imm_toNat {V : Nat → PBV} {w k : Nat} : ((Arg.imm k).val V w).toNat = k % 2 ^ w := by
  simp [Arg.val]

theorem toInt_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x.toInt = (x.toNat : Int) :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

/-- The generic selector: an offset `< cnt * n`, a multiple of `n`, uniquely selects element
`offset / n`. -/
theorem genericOf_ok {kind : String} {n cnt : Nat} {x : Arg} {d d' : Dag} {hitOf : Nat → DM Arg}
    {more : Array (Arg × String)} (hcn : cnt * n ≤ 2 ^ 63) (hn : 0 < n) (hn63 : n ≤ 2 ^ 63)
    (h : (genericOf kind n x cnt).run d = .ok ((hitOf, more), d')) :
    d.Sub d' ∧ (∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ x.val V 64 = BitVec.ofNat 64 (j * n))) ∧
    ∀ V m0 mf, d'.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < cnt, x.val V 64 = BitVec.ofNat 64 (j0 * n) ∧
        (∀ j < cnt, j ≠ j0 → ¬ x.val V 64 = BitVec.ofNat 64 (j * n)) ∧
        (x.val V 64).toInt = ((j0 * n : Nat) : Int) := by
  unfold genericOf at h
  split at h
  rotate_left
  · exact (DM.throw_ok h).elim
  rename_i hp
  have hp' : n = 2 ^ Nat.log2 n := by simpa using hp
  obtain ⟨inb, d2, h1, h⟩ := DM.bind_ok h
  obtain ⟨al0, d3, h2, h⟩ := DM.bind_ok h
  obtain ⟨alg, d4, h3, h⟩ := DM.bind_ok h
  obtain ⟨he, rfl⟩ := DM.pure_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨s1, v1⟩ := ult_holds (DM.dm_ok h1)
  obtain ⟨s2, v2⟩ := bin_val (by nofun) (DM.dm_ok h2)
  obtain ⟨s3, v3⟩ := eq_val (DM.dm_ok h3)
  refine ⟨s1.trans (s2.trans s3), fun j d a d' e => ?_, fun V m0 mf hc hob => ?_⟩
  · obtain ⟨s, v⟩ := eq_val (DM.dm_ok e)
    exact ⟨s, fun V m0 mf hc => (v V m0 mf hc).trans (by simp [Arg.val])⟩
  have hc3 := hc
  have hc2 := hc.mono s3
  have hc1 := hc2.mono s2
  have hi := (v1 V m0 mf hc1).mp (hob (inb, s!"{kind} out of bounds") (by simp))
  have ha := (v3 V m0 mf hc3).mp (hob (alg, s!"misaligned {kind}") (by simp))
  rw [v2 V m0 mf hc2] at ha
  have hcn' : cnt * n < 2 ^ 64 := Nat.lt_of_le_of_lt hcn (by decide)
  have immv : ∀ k, k < 2 ^ 64 → ((Arg.imm k).val V 64).toNat = k := fun k hk => by
    simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk
  rw [immv _ hcn'] at hi
  -- the alignment
  have hmod : (x.val V 64).toNat % n = 0 := by
    have := congrArg BitVec.toNat ha
    simp only [Node.sem, BitVec.toNat_and] at this
    rw [immv (n - 1) (by omega), immv 0 (by omega), hp', Nat.and_two_pow_sub_one_eq_mod,
      ← hp'] at this
    exact this
  have hxn := Nat.div_add_mod (x.val V 64).toNat n
  rw [hmod, Nat.add_zero] at hxn
  have hj0 : (x.val V 64).toNat / n < cnt := by
    rcases Nat.lt_or_ge ((x.val V 64).toNat / n) cnt with h | h
    · exact h
    · have := Nat.mul_le_mul_left n h
      rw [Nat.mul_comm n cnt] at this; omega
  refine ⟨(x.val V 64).toNat / n, hj0, ?_, fun j hj hne he => ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; omega), Nat.mul_comm]
    exact hxn.symm
  · have := congrArg BitVec.toNat he
    have hjn : j * n < 2 ^ 64 := by
      have := Nat.mul_lt_mul_of_pos_right hj hn; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjn] at this
    have hmul : j * n = (x.val V 64).toNat / n * n := by rw [← this, Nat.mul_comm, hxn]
    exact hne (Nat.eq_of_mul_eq_mul_right hn hmul)
  · rw [toInt_of_lt (by omega)]
    rw [Nat.mul_comm, hxn]

/-- The element tests `selOf` builds: uniquely selects element `j0` across `0 ..< cnt`, and the
obligations make the offset `j0 * n`. -/
theorem selOf_ok {kind : String} {n cnt : Nat} {x : Arg} {d d' : Dag} {hitOf : Nat → DM Arg}
    {more : Array (Arg × String)} (hcn : cnt * n ≤ 2 ^ 63) (hn : 0 < n) (hn63 : n ≤ 2 ^ 63)
    (h : (selOf kind n cnt x).run d = .ok ((hitOf, more), d')) :
    ∃ Hit : (Nat → PBV) → Nat → Prop, d.Sub d' ∧
      (∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
        ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j)) ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
        ∃ j0 < cnt, Hit V j0 ∧ (∀ j < cnt, j ≠ j0 → ¬ Hit V j) ∧
          (x.val V 64).toInt = ((j0 * n : Nat) : Int) := by
  unfold selOf at h
  obtain ⟨dd, d1, hget, h1⟩ := DM.bind_ok h
  clear h
  obtain ⟨ha, hb⟩ := DM.get_ok hget
  subst ha hb
  have gen : (genericOf kind n x cnt).run d1 = .ok ((hitOf, more), d') →
      ∃ Hit : (Nat → PBV) → Nat → Prop,
        d1.Sub d' ∧ (∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
          ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j)) ∧
        ∀ V m0 mf, d'.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
          ∃ j0 < cnt, Hit V j0 ∧ (∀ j < cnt, j ≠ j0 → ¬ Hit V j) ∧
            (x.val V 64).toInt = ((j0 * n : Nat) : Int) := fun hg => by
    obtain ⟨sg, hh, hsel⟩ := genericOf_ok hcn hn hn63 hg
    exact ⟨_, sg, hh, hsel⟩
  split at h1
  · rename_i k aw sx y hidx
    split at h1
    rotate_left; · exact gen h1
    rename_i hcnd
    obtain ⟨hawn, hk, hsx⟩ := hcnd
    obtain ⟨inb, d3, hinb, h2⟩ := DM.bind_ok h1
    obtain ⟨he, rfl⟩ := DM.pure_ok h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hin : d1.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → holds V inb →
        (y.val V aw).toNat < cnt - k := by
      unfold belowN at hinb
      split at hinb
      · rename_i hlt
        obtain ⟨si, vi⟩ := ult_holds (DM.dm_ok hinb)
        refine ⟨si, fun V m0 mf hV hh => ?_⟩
        have := (vi V m0 mf hV).mp hh
        rw [imm_toNat, Nat.mod_eq_of_lt hlt] at this
        exact this
      · rename_i hlt
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hinb
        refine ⟨Dag.Sub.refl _, fun V m0 mf hV _ => ?_⟩
        have := (y.val V aw).isLt
        omega
    refine ⟨fun V j => k ≤ j ∧ j - k < 2 ^ aw ∧ y.val V aw = BitVec.ofNat aw (j - k),
      hin.1, ?_, ?_⟩
    · intro j d a d' e
      dsimp only at e
      split at e
      · rename_i hbad
        obtain ⟨rfl, rfl⟩ := DM.pure_ok e
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        exact ⟨Dag.Sub.refl _, fun V m0 mf _ =>
          ⟨fun hh => by simp [holds, Arg.val] at hh, fun hh => by omega⟩⟩
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgood
        obtain ⟨s, v⟩ := eq_val (DM.dm_ok e)
        refine ⟨s, fun V m0 mf hc => (v V m0 mf hc).trans
          ⟨fun hh => ⟨by omega, by omega, ?_⟩, fun hh => ?_⟩⟩
        · simpa [Arg.val] using hh
        · simpa [Arg.val] using hh.2.2
    · intro V m0 mf hV hob
      have hy := hin.2 V m0 mf hV (hob (inb, s!"{kind} out of bounds") (by simp))
      have hyl := (y.val V aw).isLt
      have hpos : sx = true → 2 * (y.val V aw).toNat < 2 ^ aw := by
        intro hs
        have := hsx hs
        rcases Nat.eq_zero_or_pos aw with h0 | h0
        · subst h0; simp at hyl; omega
        · have : 2 ^ aw = 2 * 2 ^ (aw - 1) := by
            rw [← Nat.pow_succ']; congr 1; omega
          omega
      have hlt : (k + (y.val V aw).toNat) * n < 2 ^ 63 := by
        have : (k + (y.val V aw).toNat + 1) * n ≤ cnt * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.succ_mul] at this
        omega
      have hv := indexOf_val hidx hawn hn hin.1 hV hpos (by omega)
      refine ⟨k + (y.val V aw).toNat, by omega, ⟨by omega, by omega, ?_⟩,
        fun j hj hne hh => ?_, ?_⟩
      · rw [Nat.add_sub_cancel_left]; simp
      · obtain ⟨hkj, hlt2, he⟩ := hh
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at this
        omega
      · rw [toInt_of_lt (by omega), hv]
  · exact gen h1

/-- The element tests `gatherSel` builds: the load reads the unique element whose test holds,
and the obligations make the offset `j0 * n`. -/
theorem gatherSel_ok {n cnt : Nat} {x : Arg} {d d' : Dag} {hitOf : Nat → DM Arg}
    {more : Array (Arg × String)} (hcn : cnt * n ≤ 2 ^ 63) (hn : 0 < n) (hn63 : n ≤ 2 ^ 63)
    (h : (gatherSel n cnt x).run d = .ok ((hitOf, more), d')) :
    ∃ Hit : (Nat → PBV) → Nat → Prop, d.Sub d' ∧
      (∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
        ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j)) ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
        ∃ j0 < cnt, Hit V j0 ∧ (∀ j < j0, ¬ Hit V j) ∧
          (x.val V 64).toInt = ((j0 * n : Nat) : Int) := by
  obtain ⟨Hit, s, hh, hsel⟩ := selOf_ok hcn hn hn63 h
  exact ⟨Hit, s, hh, fun V m0 mf hc hob =>
    let ⟨j0, hj0, h1, h2, h3⟩ := hsel V m0 mf hc hob
    ⟨j0, hj0, h1, fun j hj => h2 j (by omega) (by omega), h3⟩⟩

/-- `explore` after a gather: the element is the first `j0` whose hit holds, and the
obligations make the offset `j0 * n`. -/
theorem ex_gather (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB dC d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {offA : Arg}
    {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {as al n S : Nat}
    {mk : Arg → DM SV} {acc : Arg} {sv : SV} {more : Array (Arg × String)}
    (Hit : (Nat → PBV) → Nat → Prop)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.load ty (.ptr as al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hsc : scalarOf ty = some (n, mk)) (has : 0 < as) (has3 : as ≤ 3)
    (hSz : L.sizes.get? (as, al) = some S)
    (hdA : d'.Sub dA) (hmk : (mk acc).run dA = .ok (sv, dB))
    (hdR : dB.Sub dC)
    (hval : ∀ V mf, dA.Cons V m0 mf → ∀ j0 < S / n, Hit V j0 → (∀ j < j0, ¬ Hit V j) →
      acc.val V (8 * n) = BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
          cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩)))
    (htg : ∀ j < S / n, ∀ i < n, PView pa shared ⟨as, al, j * n + i⟩ = none →
      tg ⟨as, al, j * n + i⟩ = false)
    (hsel : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < j0, ¬ Hit V j) ∧ (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls) (hmore : ∀ o ∈ more, o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hrc : ∀ V mf, dC.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0)))
    (hrmem : ∀ j < S / n, ∀ i < n, ({ space := as, alloc := al, off := j * n + i } : Loc) ∈ pl.reads)
    (hrhit : ∀ V mf, dC.Cons V m0 mf → ∀ j < S / n, Hit V j → ∀ i < n,
      holds V (pl.rcond.getD ⟨as, al, j * n + i⟩ (.imm 0)))
    (IH : ExOK M c p L shared tg m0 stop pl dC d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  have hn0 := (load_dec c.L c.ftz hsc hmk).1
  have hsB := (load_dec c.L c.ftz hsc hmk).2.2.1
  refine ex_load hc hcap hstep hsteps hsc has has3 hSz hdA hmk hdR hth hcond hobl hwr hwo hwc hrd hrg hrc
    (fun V mf hV hob Mm hm => ?_) IH
  obtain ⟨j0, hj0, hh0, hlt, hoff⟩ := hsel V mf hV fun o h => hob o (hmore o h)
  have hjn : j0 * n + n ≤ S := by
    have := Nat.div_mul_le_self S n
    have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
    rw [Nat.succ_mul] at this; omega
  refine ⟨j0 * n, hoff, hjn, fun i hi => .inl ⟨hrmem j0 hj0 i hi, hrhit V mf (hV.mono IH.1) j0 hj0 hh0 i hi⟩, ?_⟩
  rw [hval V mf (hV.mono (hsB.trans (hdR.trans IH.1))) j0 hj0 hh0 hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact (memOK_cb hm (htg j0 hj0 i (by simpa using h1))).symm
  · have := leL_lt ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩)
      (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact cb_lt _ _ _ _)
    simpa using this

/-- `explore` after a gather, from the run of its `ite` chain. -/
theorem ex_gather2 (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0)
    {pa pb pl : Path} {d d' d3 dA dB dC d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {offA : Arg}
    {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {as al n S : Nat}
    {mk : Arg → DM SV} {acc : Arg} {sv : SV} {more : Array (Arg × String)}
    {hitOf : Nat → DM Arg} (Hit : (Nat → PBV) → Nat → Prop)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.load ty (.ptr as al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hsc : scalarOf ty = some (n, mk)) (has : 0 < as) (has3 : as ≤ 3)
    (hSz : L.sizes.get? (as, al) = some S)
    (hd3 : d'.Sub d3)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hacc : ((List.range (S / n)).foldlM (fun acc jj => do
          let j := S / n - 1 - jj
          dm (·.ite (8 * n) (← hitOf j) (← (do concatBytes (← (List.range n).mapM fun i =>
            pb.byte shared init ⟨as, al, j * n + i⟩).toArray : DM Arg)) acc)) (Arg.imm 0)).run d3 =
        .ok (acc, dA))
    (hmk : (mk acc).run dA = .ok (sv, dB)) (hpb : pb.writes = pa.writes)
    (hdR : dB.Sub dC)
    (IH : ExOK M c p L shared tg m0 stop pl dC d1 ps)
    (hsel : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < j0, ¬ Hit V j) ∧ (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls) (hmore : ∀ o ∈ more, o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hrc : ∀ V mf, dC.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0)))
    (hrmem : ∀ j < S / n, ∀ i < n, ({ space := as, alloc := al, off := j * n + i } : Loc) ∈ pl.reads)
    (hrhit : ∀ V mf, dC.Cons V m0 mf → ∀ j < S / n, Hit V j → ∀ i < n,
      holds V (pl.rcond.getD ⟨as, al, j * n + i⟩ (.imm 0))) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  have hn0 := (load_dec c.L c.ftz hsc hmk).1
  have hview : PView pb shared = PView pa shared := by funext l; simp [PView, hpb]
  have hh' : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j) :=
    fun j d a d' e => let r := hh j d a d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
  obtain ⟨sg, hq, hv⟩ := gather_val (w := 8 * n) (m0 := m0) Hit
    (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
      cb V m0 (PView pb shared) ⟨as, al, j * n + i⟩)))
    (fun j => ∀ i < n, PView pb shared ⟨as, al, j * n + i⟩ = none → tg ⟨as, al, j * n + i⟩ = false)
    hh' (fun j d a d' _ e => wordJ_val (loc := fun i => ⟨as, al, j * n + i⟩) hinit hn0 e) hacc
  rw [hview] at hq hv
  have hsB := (load_dec c.L c.ftz hsc hmk).2.2.1
  exact ex_gather hc hcap Hit hstep hsteps hsc has has3 hSz (hd3.trans sg) hmk hdR hv hq
    (fun V mf hV hob => hsel V mf (hV.mono (sg.trans (hsB.trans (hdR.trans IH.1)))) hob)
    hth hcond hobl hmore hwr hwo hwc hrd hrg hrc hrmem hrhit IH

/-- `storeBytes` matches `bytesOf` for a scalar int or float. -/
theorem storeBytes_ok {ty : Ty} {v : SV} {n : Nat} {mk : Arg → DM SV} {d d' : Dag} {bs : Array Arg}
    (hsc : scalarOf ty = some (n, mk)) (h : (storeBytes ty v n).run d = .ok (bs, d')) :
    ∃ aw x, ((∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8)) ∧
      (bytesOf aw n x).run d = .ok (bs, d') := by
  unfold storeBytes at h
  split at h
  · rename_i w w' x
    split at h
    rotate_left; · exact (DM.throw_ok h).elim
    rename_i hww
    have hw' : w = w' := by simpa using hww
    subst hw'
    simp only [scalarOf] at hsc
    split at hsc
    rotate_left; · cases hsc
    rename_i hokw
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    exact ⟨w, x, .inl ⟨w, rfl, rfl, rfl, hokw.1, hokw.2, hsc.1.symm⟩, h⟩
  · rename_i k k' x
    split at h
    rotate_left; · exact (DM.throw_ok h).elim
    rename_i hkk
    have hk' : k = k' := by
      cases k <;> cases k' <;> first | rfl | exact absurd hkk (by decide)
    subst hk'
    simp only [scalarOf] at hsc
    split at hsc
    · cases hsc
    rename_i hkd
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    exact ⟨k.bits, x, .inr ⟨k, rfl, rfl, rfl,
      fun hk => by subst hk; exact absurd hkd (by decide), hsc.1.symm⟩, h⟩
  · exact (DM.throw_ok h).elim

theorem sloc_mul_inj {as al j1 j2 n i1 i2 : Nat} (hi1 : i1 < n) (hi2 : i2 < n)
    (h : sloc as al (j1 * n) i1 = sloc as al (j2 * n) i2) : j1 = j2 ∧ i1 = i2 := by
  simp only [sloc, Loc.mk.injEq, true_and] at h
  have hdiv : (n * j1 + i1) / n = (n * j2 + i2) / n := by
    rw [Nat.mul_comm n j1, Nat.mul_comm n j2, h]
  have hmod : (n * j1 + i1) % n = (n * j2 + i2) % n := by
    rw [Nat.mul_comm n j1, Nat.mul_comm n j2, h]
  have hn : 0 < n := by omega
  rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hmod
  omega

/-- State invariant during `scatterStore` for elements `0 ..< jDone` and bytes `0 ..< iDone` of
element `jDone`. -/
def ScInv (m0 : Loc → UInt8) (tg : Loc → Bool) (shared : Std.HashMap Loc Arg) (pa : Path)
    (bs : Array Arg) (as al n cnt : Nat) (Hit : (Nat → PBV) → Nat → Prop)
    (done : Nat → Nat → Prop) (st : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg)
    (d : Dag) : Prop :=
  (∀ l ∈ pa.worder, l ∈ st.2.1) ∧
  (WInv pa → (∀ j i, done j i → sloc as al (j * n) i ∈ st.2.1) ∧
    ∀ l, l ∈ st.2.1 ↔ st.1.contains l) ∧
  ∀ V mf, d.Cons V m0 mf →
    (∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (st.2.2.getD l (.imm 0))) ∧
    ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
      (∀ i < n, done j0 i → holds V (st.2.2.getD (sloc as al (j0 * n) i) (.imm 0))) ∧
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        (∀ i < n, done j0 i → ∃ a, st.1.get? (sloc as al (j0 * n) i) = some a ∧
          (a.val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ l, (∀ i < n, done j0 i → l ≠ sloc as al (j0 * n) i) →
          match st.1.get? l <|> shared.get? l with
          | some a => (Mm l).toNat = (a.val V 8).toNat
          | none => tg l = false → Mm l = m0 l)

theorem scInv_mono {pa : Path} {bs : Array Arg} {as al n cnt : Nat}
    {Hit : (Nat → PBV) → Nat → Prop} {done : Nat → Nat → Prop}
    {st : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg} {d d' : Dag}
    (hp : ScInv m0 tg shared pa bs as al n cnt Hit done st d) (hs : d.Sub d') :
    ScInv m0 tg shared pa bs as al n cnt Hit done st d' :=
  ⟨hp.1, hp.2.1, fun V mf hc => hp.2.2 V mf (hc.mono hs)⟩

theorem scatterByte_ok (hinit : InitOK init tg m0) {pa : Path} {bs : Array Arg}
    {as al j n cnt : Nat} {hj : Arg} {Hit : (Nat → PBV) → Nat → Prop}
    {done : Nat → Nat → Prop} {st st' : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg}
    {d d' : Dag} {i : Nat} (hjlt : j < cnt) (hilt : i < n)
    (hhj : ∀ V mf, d.Cons V m0 mf → (holds V hj ↔ Hit V j))
    (hfresh : ∀ j' i', done j' i' → j' < cnt → i' < n → ¬ (j' = j ∧ i' = i))
    (hp : ScInv m0 tg shared pa bs as al n cnt Hit done st d)
    (h : (scatterByte shared init pa bs as al j n hj st i).run d = .ok (st', d')) :
    d.Sub d' ∧ ScInv m0 tg shared pa bs as al n cnt Hit
      (fun j' i' => done j' i' ∨ (j' = j ∧ i' = i)) st' d' := by
  obtain ⟨w, wo, wc⟩ := st
  unfold scatterByte at h
  obtain ⟨old, d1, h1, h⟩ := DM.bind_ok h
  obtain ⟨nv, d2, h2, h⟩ := DM.bind_ok h
  obtain ⟨s1, v1⟩ := byte_val hinit h1
  obtain ⟨s2, v2⟩ := ite_val (DM.dm_ok h2)
  have hnc : ∃ nc, st' = (w.insert (sloc as al (j * n) i) nv,
        if w.contains (sloc as al (j * n) i) then wo
        else wo.push (sloc as al (j * n) i),
        wc.insert (sloc as al (j * n) i) nc) ∧
      d2.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf →
        (holds V nc ↔ holds V (wc.getD (sloc as al (j * n) i) (.imm 0)) ∨ holds V hj) := by
    dsimp only at h
    split at h
    · rename_i prev hprev
      obtain ⟨nc, d3, h3, hp⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      obtain ⟨s3, v3⟩ := or1_val (DM.dm_ok h3)
      change wc.get? (sloc as al (j * n) i) = some prev at hprev
      refine ⟨nc, rfl, s3, fun V mf hc => ?_⟩
      rw [v3 V m0 mf hc, getD_of_get? hprev]
    · rename_i hnone
      obtain ⟨nc, d3, h3, hp⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h3
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hp
      change wc.get? (sloc as al (j * n) i) = none at hnone
      refine ⟨nc, rfl, Dag.Sub.refl _, fun V mf _ => ?_⟩
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hnone]
      simp [not_holds_imm0 V]
  obtain ⟨nc, rfl, s3, v3⟩ := hnc
  have s13 : d.Sub d' := s1.trans (s2.trans s3)
  have hl_eq : ({ space := as, alloc := al, off := j * n + i } : Loc) = sloc as al (j * n) i := rfl
  rw [hl_eq] at v1
  obtain ⟨hp1, hp2, hp3⟩ := hp
  refine ⟨s13, fun l hl => ?_, fun hwinv => ?_, fun V mf hc => ?_⟩
  · have := hp1 l hl
    split
    · exact this
    · exact Array.mem_push_of_mem _ this
  · obtain ⟨ha, hb⟩ := hp2 hwinv
    refine ⟨fun j' i' hd => ?_, fun l => ?_⟩
    · rcases hd with hd | ⟨rfl, rfl⟩
      · have := ha j' i' hd
        split
        · exact this
        · exact Array.mem_push_of_mem _ this
      · split
        · rename_i hc'; exact (hb _).mpr hc'
        · exact Array.mem_push_self
    · rw [Std.HashMap.contains_insert]
      split
      · rename_i hc'; rw [hb l]
        by_cases e : sloc as al (j * n) i = l
        · subst e; simp [hc']
        · simp [e]
      · rename_i hc'; rw [Array.mem_push, hb l]
        by_cases e : sloc as al (j * n) i = l
        · subst e; simp
        · have e' : ¬ l = sloc as al (j * n) i := fun h => e h.symm
          simp [e, e']
  · have hc0 := hc.mono s13
    have hc1 := hc.mono (s2.trans s3)
    have hc2 := hc.mono s3
    obtain ⟨hwm, hsel⟩ := hp3 V mf hc0
    have hhjV : holds V hj ↔ Hit V j := hhj V mf hc0
    refine ⟨fun l hl => ?_, fun j0 hj0 hhit0 huniq => ?_⟩
    · by_cases el : l = sloc as al (j * n) i
      · subst el
        rw [getD_of_get? (v := nc) (by simp)]
        exact (v3 V mf hc).mpr (.inl (hwm _ hl))
      · have hne : (sloc as al (j * n) i == l) = false := by
          simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
          Std.HashMap.get?_insert, hne]
        simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hwm l hl
    · obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
      refine ⟨fun i' hi' hd => ?_, fun Mm hm => ?_⟩
      · rcases hd with hd | ⟨rfl, rfl⟩
        · by_cases el : sloc as al (j0 * n) i' = sloc as al (j * n) i
          · rw [el, getD_of_get? (v := nc) (by simp)]
            exact (v3 V mf hc).mpr (.inl (el ▸ hwc0 i' hi' hd))
          · have hne : (sloc as al (j * n) i == sloc as al (j0 * n) i') = false := by
              simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
              Std.HashMap.get?_insert, hne]
            simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hwc0 i' hi' hd
        · rw [getD_of_get? (v := nc) (by simp)]
          exact (v3 V mf hc).mpr (.inr (hhjV.mpr hhit0))
      · obtain ⟨hmHit, hmOff⟩ := hmem0 Mm hm
        refine ⟨fun i' hi' hd => ?_, fun l hl => ?_⟩
        · rcases hd with hd | ⟨rfl, rfl⟩
          · obtain ⟨a, ha, hv⟩ := hmHit i' hi' hd
            have hne : sloc as al (j * n) i ≠ sloc as al (j0 * n) i' := fun e => by
              obtain ⟨rfl, rfl⟩ := sloc_mul_inj hilt hi' e
              exact hfresh j i hd hj0 hi' ⟨rfl, rfl⟩
            refine ⟨a, ?_, hv⟩
            rw [Std.HashMap.get?_insert, show (sloc as al (j * n) i == sloc as al (j0 * n) i') = false by
              simp only [beq_eq_false_iff_ne]; exact hne]
            exact ha
          · refine ⟨nv, by simp, ?_⟩
            have htrue : (hj.val V 1).getLsbD 0 = true := hhjV.mpr hhit0
            rw [v2 V m0 mf hc2, htrue]; simp
        · by_cases el : l = sloc as al (j * n) i
          · subst el
            have hneJ : j ≠ j0 := by
              rintro rfl
              exact hl i hilt (.inr ⟨rfl, rfl⟩) rfl
            have hfalse : (hj.val V 1).getLsbD 0 = false := by
              have : ¬ holds V hj := fun h => huniq j hjlt hneJ (hhjV.mp h)
              simpa [holds] using this
            have hget : (w.insert (sloc as al (j * n) i) nv).get? (sloc as al (j * n) i) = some nv := by
              simp
            simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, hget]
            rw [v2 V m0 mf hc2, hfalse]; simp only [Bool.cond_false]
            exact v1 V mf hc1 Mm hm
          · have hne : (sloc as al (j * n) i == l) = false := by
              simp only [beq_eq_false_iff_ne]; exact fun e => el e.symm
            rw [Std.HashMap.get?_insert, hne]
            exact hmOff l fun i' hi' hd => hl i' hi' (.inl hd)

theorem scatterStore_ok (hinit : InitOK init tg m0) {pa : Path} {bs : Array Arg}
    {as al n cnt : Nat} {hitOf : Nat → DM Arg} (Hit : (Nat → PBV) → Nat → Prop)
    {d d' : Dag} {w : Std.HashMap Loc Arg} {wo : Array Loc} {wc : Std.HashMap Loc Arg}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hs : (scatterStore shared init pa bs as al n cnt hitOf).run d = .ok ((w, wo, wc), d')) :
    d.Sub d' ∧
    ScInv m0 tg shared pa bs as al n cnt Hit (fun j i => j < cnt ∧ i < n) (w, wo, wc) d' := by
  unfold scatterStore at hs
  suffices h : ∀ k (hk : k ≤ cnt) st d1,
      ((List.range k).foldlM (fun st j => do
        let hj ← hitOf j
        (List.range n).foldlM (scatterByte shared init pa bs as al j n hj) st)
        (pa.writes, pa.worder, pa.wcond)).run d = .ok (st, d1) →
      d.Sub d1 ∧ ScInv m0 tg shared pa bs as al n cnt Hit (fun j i => j < k ∧ i < n) st d1 from
    h cnt (Nat.le_refl _) (w, wo, wc) d' hs
  intro k hk
  induction k with
  | zero =>
    intro st d1 h
    simp only [List.range_zero, List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun _ h => h, fun hw => ⟨fun _ _ hd => by omega, hw⟩,
      fun V mf _ => ⟨fun _ h => h, fun j0 hj0 _ _ => ⟨fun _ _ hd => by omega, fun Mm hm =>
        ⟨fun _ _ hd => by omega, fun l _ => hm l⟩⟩⟩⟩
  | succ k ih =>
    intro st d1 h
    rw [List.range_succ, List.foldlM_append] at h
    obtain ⟨st0, d0, h0, hrest⟩ := DM.bind_ok h
    simp only [List.foldlM_cons, List.foldlM_nil] at hrest
    obtain ⟨s0, hinv0⟩ := ih (by omega) st0 d0 h0
    obtain ⟨st1, d2, hstep, hlast⟩ := DM.bind_ok hrest
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hlast
    obtain ⟨hj, dJ, hhit, hbytes⟩ := DM.bind_ok hstep
    obtain ⟨sJ, vJ⟩ := hh k d0 hj dJ hhit
    have hinvJ := scInv_mono hinv0 sJ
    -- inner induction over `m ≤ n` bytes of element `k`
    have hinner : ∀ m (hm : m ≤ n) stB dB,
        ((List.range m).foldlM (scatterByte shared init pa bs as al k n hj) st0).run dJ =
          .ok (stB, dB) →
        dJ.Sub dB ∧ ScInv m0 tg shared pa bs as al n cnt Hit
          (fun j i => (j < k ∧ i < n) ∨ (j = k ∧ i < m)) stB dB := by
      intro m hm
      induction m with
      | zero =>
        intro stB dB hb
        simp only [List.range_zero, List.foldlM_nil] at hb
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hb
        refine ⟨Dag.Sub.refl _, hinvJ.1, fun hw => ?_, fun V mf hc => ?_⟩
        · obtain ⟨ha, hb⟩ := hinvJ.2.1 hw
          refine ⟨fun j i hd => ?_, hb⟩
          rcases hd with hd | ⟨-, hlt⟩
          · exact ha j i hd
          · omega
        · obtain ⟨hwm, hsel⟩ := hinvJ.2.2 V mf hc
          refine ⟨hwm, fun j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
          refine ⟨fun i hi hd => ?_, fun Mm hm => ?_⟩
          · rcases hd with hd | ⟨-, hlt⟩
            · exact hwc0 i hi hd
            · omega
          · obtain ⟨h1, h2⟩ := hmem0 Mm hm
            refine ⟨fun i hi hd => ?_, fun l hl => h2 l fun i hi hd => hl i hi (.inl hd)⟩
            rcases hd with hd | ⟨-, hlt⟩
            · exact h1 i hi hd
            · omega
      | succ m ihm =>
        intro stB dB hb
        rw [List.range_succ, List.foldlM_append] at hb
        obtain ⟨stM, dM, hM, hb1⟩ := DM.bind_ok hb
        simp only [List.foldlM_cons, List.foldlM_nil] at hb1
        obtain ⟨sM, hinvM⟩ := ihm (by omega) stM dM hM
        obtain ⟨stB', dB', hstepB, hlastB⟩ := DM.bind_ok hb1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hlastB
        obtain ⟨sB, hinvB⟩ := scatterByte_ok hinit (by omega) (by omega)
          (fun V mf hc => vJ V m0 mf (hc.mono sM))
          (fun j' i' hd _ _ => by rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega)
          hinvM hstepB
        have hiff : ∀ j i, ((j < k ∧ i < n) ∨ (j = k ∧ i < m)) ∨ (j = k ∧ i = m) ↔
            (j < k ∧ i < n) ∨ (j = k ∧ i < m + 1) := fun j i => by omega
        refine ⟨sM.trans sB, hinvB.1, fun hw => ?_, fun V mf hc => ?_⟩
        · obtain ⟨ha, hb⟩ := hinvB.2.1 hw
          exact ⟨fun j i hd => ha j i ((hiff j i).mpr hd), hb⟩
        · obtain ⟨hwm, hsel⟩ := hinvB.2.2 V mf hc
          refine ⟨hwm, fun j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
          refine ⟨fun i hi hd => hwc0 i hi ((hiff j0 i).mpr hd), fun Mm hm => ?_⟩
          obtain ⟨h1, h2⟩ := hmem0 Mm hm
          exact ⟨fun i hi hd => h1 i hi ((hiff j0 i).mpr hd),
            fun l hl => h2 l fun i hi hd => hl i hi ((hiff j0 i).mp hd)⟩
    obtain ⟨sB, hinvB⟩ := hinner n (Nat.le_refl _) st d1 hbytes
    refine ⟨s0.trans (sJ.trans sB), hinvB.1, fun hw => ?_, fun V mf hc => ?_⟩
    · obtain ⟨ha, hb⟩ := hinvB.2.1 hw
      exact ⟨fun j i hd => ha j i (by omega), hb⟩
    · obtain ⟨hwm, hsel⟩ := hinvB.2.2 V mf hc
      refine ⟨hwm, fun j0 hj0 hhit0 huniq => ?_⟩
      obtain ⟨hwc0, hmem0⟩ := hsel j0 hj0 hhit0 huniq
      refine ⟨fun i hi hd => hwc0 i hi (by omega), fun Mm hm => ?_⟩
      obtain ⟨h1, h2⟩ := hmem0 Mm hm
      exact ⟨fun i hi hd => h1 i hi (by omega),
        fun l hl => h2 l fun i hi hd => hl i hi (by omega)⟩

/-- `explore` after a symbolic-offset store (scatter). -/
theorem ex_scatter (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d3 d4 d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {offA : Arg}
    {th1 : STh} {obls' more : Array (Arg × String)} {as al n S aw : Nat} {x : Arg}
    {bs : Array Arg} {hitOf : Nat → DM Arg} {w : Std.HashMap Loc Arg} {wo : Array Loc}
    {wc : Std.HashMap Loc Arg} (Hit : (Nat → PBV) → Nat → Prop)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v (.ptr as al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S) (hSn : ¬ S < n)
    (hbs : (bytesOf aw n x).run d' = .ok (bs, d2))
    (hs3 : d2.Sub d3)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hsel : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < S / n, j ≠ j0 → ¬ Hit V j) ∧
        (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hscat : (scatterStore shared init { pa with obls := obls' } bs as al n (S / n) hitOf).run d3 =
      .ok ((w, wo, wc), d4))
    (IH : ExOK M c p L shared tg m0 stop
      { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } d4 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hbs
  obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
  have e0 : Ext pa { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl (hobl o h)), hsc1, fun _ h => h,
      fun _ h => h, fun hw => (hsc2 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans (hs3.trans (s4.trans s1))),
    fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  obtain ⟨hwm0, hscV⟩ := hsc3 V mf (hV.mono s1)
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwm0 l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_all : ∀ o ∈ obls' ++ more, holds V o.1 := fun o ho => hob o ((hext q hq).1.obls o ho)
  obtain ⟨⟨t', xv, ptrv, alg, line, he, hxv, hpv, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (s2.trans (hs3.trans (s4.trans s1))) hV
    (fun y hy => hob_all y (Array.mem_append.mpr (.inl hy))) hth
  obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V mf (hV.mono (s4.trans s1))
    (fun o ho => hob_all o (Array.mem_append.mpr (.inr ho)))
  simp only [SVOK, hoff] at hpv
  subst hpv
  obtain ⟨hn0, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
    (fun i hi => vbs V m0 mf (hV.mono (hs3.trans (s4.trans s1))) i hi) hxv
  have hj0n : j0 * n + n ≤ S := by
    have := Nat.div_mul_le_self S n
    have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
    rw [Nat.succ_mul] at this; omega
  have hns := GroupLink.next_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ line
    (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    (hsc2 hw).2
  obtain ⟨hwc_j0, hmem_j0⟩ := hscV j0 hj0 hhit0 huniq
  obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
  have hmem2 : MemOK V m0 tg
      (PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } shared)
      (writeN Mm ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
    · obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
      have : PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc }
          shared (sloc as al (j0 * n) i) = some b := by
        simp only [PView]; rw [hb]; rfl
      rw [this]
      simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
    · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
      rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmOff a fun i hi _ => hne i hi
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al (j0 * n) i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((hsc2 hw).1 j0 i ⟨hj0, hi⟩)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      exact ⟨hwo i (by omega), (hwm q hq _).1 (hwc_j0 i (by omega) ⟨hj0, by omega⟩)⟩
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after a composite symbolic-offset store (scatter via `encodeBytes`). -/
theorem ex_scatter_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d3 d4 d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {offA : Arg}
    {th1 : STh} {obls' more : Array (Arg × String)} {as al n S : Nat}
    {bs : Array Arg} {hitOf : Nat → DM Arg} {w : Std.HashMap Loc Arg} {wo : Array Loc}
    {wc : Std.HashMap Loc Arg} (Hit : (Nat → PBV) → Nat → Prop)
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.store ty v (.ptr as al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S) (hSn : ¬ S < n)
    (hbs : (encodeBytes c.L ty v n).run d' = .ok (bs, d2))
    (hs3 : d2.Sub d3)
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hsel : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ more, holds V o.1) →
      ∃ j0 < S / n, Hit V j0 ∧ (∀ j < S / n, j ≠ j0 → ¬ Hit V j) ∧
        (offA.val V 64).toInt = ((j0 * n : Nat) : Int))
    (hscat : (scatterStore shared init { pa with obls := obls' } bs as al n (S / n) hitOf).run d3 =
      .ok ((w, wo, wc), d4))
    (IH : ExOK M c p L shared tg m0 stop
      { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } d4 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨hn0, -, hnsz⟩ := codecSize_ok c.L c.ftz hcsz
  obtain ⟨hbsz, s2, venc⟩ := encodeBytes_ok_codec c.L c.ftz hnsz.symm hbs
  obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
  have e0 : Ext pa { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl (hobl o h)), hsc1, fun _ h => h,
      fun _ h => h, fun hw => (hsc2 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans (hs3.trans (s4.trans s1))),
    fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  obtain ⟨hwm0, hscV⟩ := hsc3 V mf (hV.mono s1)
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwm0 l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_all : ∀ o ∈ obls' ++ more, holds V o.1 := fun o ho => hob o ((hext q hq).1.obls o ho)
  obtain ⟨⟨t', xv, ptrv, alg, line, he, hxv, hpv, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (s2.trans (hs3.trans (s4.trans s1))) hV
    (fun y hy => hob_all y (Array.mem_append.mpr (.inl hy))) hth
  obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V mf (hV.mono (s4.trans s1))
    (fun o ho => hob_all o (Array.mem_append.mpr (.inr ho)))
  simp only [SVOK, hoff] at hpv
  subst hpv
  obtain ⟨bsC, henc, hsize, hsz, hbyte⟩ := venc V m0 mf (hV.mono (hs3.trans (s4.trans s1))) xv hxv
  have hj0n : j0 * n + n ≤ S := by
    have := Nat.div_mul_le_self S n
    have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
    rw [Nat.succ_mul] at this; omega
  have hns := GroupLink.next_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ line
    (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } :=
    (hsc2 hw).2
  obtain ⟨hwc_j0, hmem_j0⟩ := hscV j0 hj0 hhit0 huniq
  obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
  have hmem2 : MemOK V m0 tg
      (PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc } shared)
      (writeN Mm ⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
    · obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
      have : PView { pa with th := th1, obls := obls' ++ more, writes := w, worder := wo, wcond := wc }
          shared (sloc as al (j0 * n) i) = some b := by
        simp only [PView]; rw [hb]; rfl
      rw [this]
      simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
    · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
      rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmOff a fun i hi _ => hne i hi
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al (j0 * n) i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((hsc2 hw).1 j0 i ⟨hj0, hi⟩)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, (((j0 * n : Nat) : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_store (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he has has3 (by omega) henc hsz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      exact ⟨hwo i (by omega), (hwm q hq _).1 (hwc_j0 i (by omega) ⟨hj0, by omega⟩)⟩
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

theorem setBytes_eq_set! (sp : SPriv) (al : Nat) (bytes' : Std.HashMap Nat Arg)
    (_hlo : sp.base ≤ al) (_hhi : al < sp.base + sp.allocs.size) :
    { sp with allocs := sp.allocs.set! (al - sp.base) { sp.allocs[al - sp.base]! with bytes := bytes' } } =
      sp.setBytes al bytes' := rfl

private theorem leNat_of_fn (f : Nat → UInt8) (n : Nat) :
    GroupLink.leNat ⟨((List.range n).map f).toArray⟩ = leL ((List.range n).map fun i => (f i).toNat) := by
  rw [GroupLink.leNat, leAt_eq]
  congr 1
  apply List.ext_getElem (by simp [ByteArray.size])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Nat.zero_add, get!_eq_data]
  simp at h2
  simp [h2]

theorem priv_foldl_insert (m : Std.HashMap Nat Arg) (o : Nat) (f : Nat → Arg) :
    ∀ n,
      (∀ i < n, ((List.range n).foldl (fun m i => m.insert (o + i) (f i)) m).getD (o + i) (.imm 0) = f i) ∧
      (∀ j, (j < o ∨ o + n ≤ j) →
        ((List.range n).foldl (fun m i => m.insert (o + i) (f i)) m).getD j (.imm 0) = m.getD j (.imm 0))
  | 0 => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨hin, hout⟩ := priv_foldl_insert m o f n
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · by_cases hin' : i = n
      · subst hin'
        exact getD_of_get? (v := f i) (by simp)
      · have hne : (o + n == o + i) = false := beq_false_of_ne (by omega)
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
            Std.HashMap.get?_insert, hne]
        simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hin i (by omega)
    · have hne : (o + n == j) = false := beq_false_of_ne (by omega)
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
          Std.HashMap.get?_insert, hne]
      simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hout j (by omega)

theorem priv_load_scalar (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat} {mk : Arg → DM SV}
    (hsc : scalarOf ty = some (n, mk)) {acc : Arg} {d d' : Dag} {sv : SV}
    (hmk : (mk acc).run d = .ok (sv, d')) :
    0 < n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm) {al o : Nat}
        (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
        (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
        (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size),
        (acc.val V (8 * n)).toNat = leL ((List.range n).map fun i =>
          (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat) →
        ∃ v, (Concrete.ops L ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧ SVOK V sv v := by
  unfold scalarOf at hsc
  split at hsc
  · rename_i w
    split at hsc
    rotate_left; · cases hsc
    rename_i hokw
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨r, d1, h1, h2⟩ := DM.bind_ok hmk
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
    obtain ⟨s, v⟩ := extract_val (DM.dm_ok h1)
    refine ⟨by omega, s, fun V m0 mf hc sp pm hp al o hlo hhi hlv hb hacc => ?_⟩
    let bs : Array UInt8 := ((List.range ((w + 7) / 8)).map fun i =>
      UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray
    have hbs_sz : bs.size = (w + 7) / 8 := by simp [bs]
    have hbs_at : ∀ i < (w + 7) / 8, (bs[i]!).toNat =
        (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat := by
      intro i hi
      rw [getElem!_pos bs i (by omega)]
      simp only [bs, List.getElem_toArray, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    have hle : GroupLink.leNat ⟨bs⟩ = (acc.val V (8 * ((w + 7) / 8))).toNat := by
      rw [hacc]
      change GroupLink.leNat ⟨((List.range ((w + 7) / 8)).map fun i =>
        UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray⟩ = _
      rw [leNat_of_fn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1' h2'
      simp only [List.getElem_map, List.getElem_range, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    refine ⟨_, priv_load_int hp L ftz hokw.2 hlo hhi hlv hb hbs_sz hbs_at, ?_⟩
    show Val.int w _ = Val.int w (Int.u64 (r.val V w))
    congr 1
    rw [hle, Int.u64, v V m0 mf hc]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · rename_i k
    split at hsc
    · cases hsc
    rename_i hkd
    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
    obtain ⟨rfl, rfl⟩ := hsc
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hmk
    have hk8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
    have hn0 : 0 < k.bits / 8 := by cases k <;> decide
    refine ⟨hn0, Dag.Sub.refl _, fun V m0 mf _ sp pm hp al o hlo hhi hlv hb hacc => ?_⟩
    let bs : Array UInt8 := ((List.range (k.bits / 8)).map fun i =>
      UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray
    have hbs_sz : bs.size = k.bits / 8 := by simp [bs]
    have hbs_at : ∀ i < k.bits / 8, (bs[i]!).toNat =
        (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat := by
      intro i hi
      rw [getElem!_pos bs i (by omega)]
      simp only [bs, List.getElem_toArray, List.getElem_map, List.getElem_range]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    have hle : GroupLink.leNat ⟨bs⟩ = (acc.val V k.bits).toNat := by
      rw [← hk8, hacc]
      change GroupLink.leNat ⟨((List.range (k.bits / 8)).map fun i =>
        UInt8.ofNat (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat).toArray⟩ = _
      rw [leNat_of_fn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1' h2'
      simp only [List.getElem_map, List.getElem_range, UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    refine ⟨_, priv_load_flt hp L ftz hlo hhi hlv hb hbs_sz hbs_at, ?_⟩
    show Val.flt k _ = Val.flt k (Int.u64 (acc.val V k.bits))
    rw [hle]; rfl
  · cases hsc

theorem priv_store_scalar (L : Layout) (ftz : Bool) {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv}
    (hp : PrivOK V sp pm) {ty : Ty} {v : SV} {xv : Val} {al o n aw : Nat} {x : Arg}
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (hxv : SVOK V v xv)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat) :
    ∃ pm', (Concrete.ops L ftz).store pm ty xv (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes') pm' := by
  have hsh : ∀ (a i : Nat), a >>> (8 * i) % 2 ^ 8 = (a / 256 ^ i) % 256 := fun a i => by
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  rcases hty with ⟨w, rfl, rfl, haw, hw0, hw64, rfl⟩ | ⟨k, rfl, rfl, haw, _, rfl⟩
  · subst haw
    have hxv' : xv = .int aw (Int.u64 (x.val V aw)) := hxv
    subst hxv'
    have hpow : 2 ^ aw ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw64
    have hu : (Int.u64 (x.val V aw)).toNat = (x.val V aw).toNat := by
      simp only [Int.u64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow)
    exact priv_store_int hp L ftz hw64 (hu ▸ BitVec.isLt _) hlo hhi hlv hb
      (fun i hi => by rw [hin i hi, hu, hsh]) hout
  · subst haw
    have hxv' : xv = .flt k (Int.u64 (x.val V k.bits)) := hxv
    subst hxv'
    have hk64 : k.bits ≤ 64 := by cases k <;> decide
    have hpow : 2 ^ k.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
    have hu : (Int.u64 (x.val V k.bits)).toNat = (x.val V k.bits).toNat := by
      simp only [Int.u64, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow)
    exact priv_store_flt hp L ftz hlo hhi hlv hb
      (fun i hi => by rw [hin i hi, hu, hsh]) hout

/-- `privScatterStore` updates the unique matching element `j0` to `bs` and leaves all other bytes unchanged. -/
theorem privScatterStore_ok {bytes : Std.HashMap Nat Arg} {bs : Array Arg} {n cnt : Nat}
    {hitOf : Nat → DM Arg} (Hit : (Nat → PBV) → Nat → Prop)
    {d d' : Dag} {bytes' : Std.HashMap Nat Arg}
    (hh : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
      ∀ V m0 mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j))
    (hs : (privScatterStore bytes bs n cnt hitOf).run d = .ok (bytes', d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf →
      ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
        (∀ i < n, ((bytes'.getD (j0 * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ o, (o < j0 * n ∨ j0 * n + n ≤ o) →
          ((bytes'.getD o (.imm 0)).val V 8).toNat = ((bytes.getD o (.imm 0)).val V 8).toNat) := by
  have hstep : ∀ (k : Nat) (hk : k ≤ cnt) (m : Std.HashMap Nat Arg) (d1 : Dag),
      ((List.range k).foldlM (fun (m : Std.HashMap Nat Arg) j => do
        let hj ← hitOf j
        (List.range n).foldlM (fun (m : Std.HashMap Nat Arg) i => do
          let old := m.getD (j * n + i) (.imm 0)
          let nv ← dm (·.ite 8 hj bs[i]! old)
          pure (m.insert (j * n + i) nv)) m) bytes).run d = .ok (m, d1) →
      d.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf →
        ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
          (j0 < k → ∀ i < n, ((m.getD (j0 * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
          (∀ o, (j0 < k → o < j0 * n ∨ j0 * n + n ≤ o) →
            ((m.getD o (.imm 0)).val V 8).toNat = ((bytes.getD o (.imm 0)).val V 8).toNat) := by
    intro k hk
    induction k with
    | zero =>
      intro m d1 h
      simp only [List.range_zero, List.foldlM_nil] at h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩⟩
    | succ k ih =>
      intro m d1 h
      rw [List.range_succ, List.foldlM_append] at h
      obtain ⟨m0', d0, h0, hrest⟩ := DM.bind_ok h
      simp only [List.foldlM_cons, List.foldlM_nil] at hrest
      obtain ⟨s0, v0⟩ := ih (by omega) m0' d0 h0
      obtain ⟨m1, d2, h1, hlast⟩ := DM.bind_ok hrest
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hlast
      obtain ⟨hj, dJ, hhit, hbytes⟩ := DM.bind_ok h1
      obtain ⟨sJ, vJ⟩ := hh k d0 hj dJ hhit
      have hinner : ∀ (r : Nat) (hr : r ≤ n) (mB : Std.HashMap Nat Arg) (dB : Dag),
          ((List.range r).foldlM (fun (m : Std.HashMap Nat Arg) i => do
            let old := m.getD (k * n + i) (.imm 0)
            let nv ← dm (·.ite 8 hj bs[i]! old)
            pure (m.insert (k * n + i) nv)) m0').run dJ = .ok (mB, dB) →
          dJ.Sub dB ∧ ∀ V mf, dB.Cons V m0 mf →
            ∀ j0 < cnt, Hit V j0 → (∀ j < cnt, j ≠ j0 → ¬ Hit V j) →
              (∀ i < r, j0 = k → ((mB.getD (k * n + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
              (∀ o, (j0 = k → o < k * n ∨ k * n + r ≤ o) →
                ((mB.getD o (.imm 0)).val V 8).toNat = ((m0'.getD o (.imm 0)).val V 8).toNat) := by
        intro r hr
        induction r with
        | zero =>
          intro mB dB hb
          simp only [List.range_zero, List.foldlM_nil] at hb
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hb
          exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩⟩
        | succ r ihr =>
          intro mB dB hb
          rw [List.range_succ, List.foldlM_append] at hb
          obtain ⟨mR, dR, hR, hb1⟩ := DM.bind_ok hb
          simp only [List.foldlM_cons, List.foldlM_nil] at hb1
          obtain ⟨sR, vR⟩ := ihr (by omega) mR dR hR
          obtain ⟨mB', dB', hstepB, hlastB⟩ := DM.bind_ok hb1
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hlastB
          obtain ⟨nv, dN, hite, hpure⟩ := DM.bind_ok hstepB
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
          obtain ⟨sN, vN⟩ := ite_val (DM.dm_ok hite)
          refine ⟨sR.trans sN, fun V mf hc j0 hj0 hhit0 huniq => ?_⟩
          obtain ⟨hinR, houtR⟩ := vR V mf (hc.mono sN) j0 hj0 hhit0 huniq
          have hhjV : holds V hj ↔ Hit V k := vJ V m0 mf (hc.mono (sR.trans sN))
          refine ⟨fun i hi heq => ?_, fun o ho => ?_⟩
          · subst heq
            by_cases hir : i = r
            · subst hir
              rw [getD_of_get? (v := nv) (by simp [Std.HashMap.get?_insert]), vN V m0 mf hc]
              have ht : (hj.val V 1).getLsbD 0 = true := hhjV.mpr hhit0
              simp [ht]
            · have hne : (j0 * n + r == j0 * n + i) = false := beq_false_of_ne (by omega)
              rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                  Std.HashMap.get?_insert, hne]
              simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using hinR i (by omega) rfl
          · by_cases hoeq : o = k * n + r
            · subst hoeq
              have hne : k ≠ j0 := fun e => by have := ho e.symm; omega
              have hf : (hj.val V 1).getLsbD 0 = false := by
                have : ¬ holds V hj := fun h => huniq k (by omega) hne (hhjV.mp h)
                simpa [holds] using this
              rw [getD_of_get? (v := nv) (by simp [Std.HashMap.get?_insert]), vN V m0 mf hc, hf]
              simp only [Bool.cond_false]
              exact houtR (k * n + r) (fun e => absurd e.symm hne)
            · have hne : (k * n + r == o) = false := beq_false_of_ne (fun e => hoeq e.symm)
              rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
                  Std.HashMap.get?_insert, hne]
              simpa [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?] using
                houtR o (fun e => by have := ho e; omega)
      obtain ⟨sB, vB⟩ := hinner n (Nat.le_refl _) m d1 hbytes
      refine ⟨s0.trans (sJ.trans sB), fun V mf hc j0 hj0 hhit0 huniq => ?_⟩
      obtain ⟨hin0, hout0⟩ := v0 V mf (hc.mono (sJ.trans sB)) j0 hj0 hhit0 huniq
      obtain ⟨hinB, houtB⟩ := vB V mf hc j0 hj0 hhit0 huniq
      refine ⟨fun hj0k i hi => ?_, fun o ho => ?_⟩
      · by_cases heq : j0 = k
        · subst heq; exact hinB i hi rfl
        · rw [houtB (j0 * n + i) (fun e => absurd e heq)]
          exact hin0 (by omega) i hi
      · by_cases heq : j0 = k
        · subst heq
          rw [houtB o (fun _ => ho (by omega))]
          exact hout0 o (fun h => by omega)
        · rw [houtB o (fun e => absurd e heq)]
          exact hout0 o (fun h => ho (by omega))
  obtain ⟨s, v⟩ := hstep cnt (Nat.le_refl _) bytes' d' hs
  exact ⟨s, fun V mf hc j0 hj0 hhit0 huniq =>
    let r := v V mf hc j0 hj0 hhit0 huniq
    ⟨r.1 hj0, fun o ho => r.2 o (fun _ => ho)⟩⟩

/-- `explore` after a private load (constant or symbolic offset). -/
theorem ex_pload (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {al : Nat}
    {offA : Arg} {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {n : Nat}
    {mk : Arg → DM SV} {acc : Arg} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pload ty (.ptr 0 al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hsc : scalarOf ty = some (n, mk))
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hdA : d'.Sub dA) (hmk : (mk acc).run dA = .ok (sv, dB))
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (acc.val V (8 * n)).toNat = leL ((List.range n).map fun i =>
          (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD (o0 + i) (.imm 0)).val V 8).toNat))
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨hn0, smk, vmk⟩ := priv_load_scalar c.L c.ftz hsc hmk
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdA.trans (smk.trans s1)), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨ptr, hp, hpriv, hload⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdA.trans (smk.trans s1)) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hval⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨v, hld, hsv⟩ := vmk V m0 mf (hV.mono s1) hpriv hlo hhi hlv hoS hval
  obtain ⟨t', he, hok⟩ := hload v sv hld hsv
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := th.pm } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := th.pm } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- `explore` after a private store (constant or symbolic offset). -/
theorem ex_pstore (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {al : Nat}
    {offA : Arg} {th1 : STh} {obls' : Array (Arg × String)} {n aw : Nat} {x : Arg}
    {bytes' : Std.HashMap Nat Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pstore ty v (.ptr 0 al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hty : (∃ w, ty = .int w ∧ v = .int w x ∧ aw = w ∧ 0 < w ∧ w ≤ 64 ∧ n = (w + 7) / 8) ∨
      (∃ k, ty = .float k ∧ v = .flt k x ∧ aw = k.bits ∧ k ≠ .double ∧ n = k.bits / 8))
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hdB : d'.Sub dB)
    (hth : pl.th = { th1 with priv := th1.priv.setBytes al bytes' })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (∀ i < n, ((bytes'.getD (o0 + i) (.imm 0)).val V 8).toNat = (x.val V aw).toNat >>> (8 * i) % 2 ^ 8) ∧
        (∀ j < (th1.priv.allocs[al - th1.priv.base]'(by omega)).size, (j < o0 ∨ o0 + n ≤ j) →
          ((bytes'.getD j (.imm 0)).val V 8).toNat =
          (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat))
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdB.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨xv, ptr, hxv, hp, hpriv, hstore⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdB.trans s1) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hin, hout⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨pm', hst', hpr'⟩ := priv_store_scalar c.L c.ftz hpriv hty hxv hlo hhi hlv hoS hin hout
  obtain ⟨t', he, hok⟩ := hstore pm' (th1.priv.setBytes al bytes') hst' hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := pm' } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := pm' } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- Private load of a composite type (`decodeBytes` simulates `Concrete.ops.load`). -/
theorem priv_load_comp (L : Layout) (ftz : Bool) {ty : Ty} {n : Nat}
    (hcsz : codecSize L ty = some n) {bs : Array Arg} (hbsz : bs.size = n)
    {d d' : Dag} {sv : SV} (hdec : (decodeBytes L ty bs).run d = .ok (sv, d')) :
    0 < n ∧ d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      ∀ {sp : SPriv} {pm : Concrete.Priv} (hp : PrivOK V sp pm) {al o : Nat}
        (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
        (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
        (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size),
        (∀ i < n, (((sp.allocs[al - sp.base]'(by omega)).bytes.getD (o + i) (.imm 0)).val V 8).toNat =
          (bs[i]!.val V 8).toNat) →
        ∃ v, (Concrete.ops L ftz).load pm ty (.ptr 0 ⟨al, (o : Int)⟩) none = .ok v ∧ SVOK V sv v := by
  obtain ⟨hn0, ⟨ti, hti, hts⟩, -⟩ := codecSize_ok L ftz hcsz
  obtain ⟨sdec, vdec⟩ := decodeBytes_ok_mem_at L hdec
  refine ⟨hn0, sdec, fun V m0 mf hc sp pm hp al o hlo hhi hlv hb hbytes => ?_⟩
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  have hloc := priv_loc_ok hp (off := (o : Int)) hlo hhi
  have hacc := mem_access_priv hp (n := n) (w := false) hlo hhi hlv hb
  obtain ⟨v, hdv, hsv⟩ := vdec V m0 mf hc o
    pm.mem.allocs[al - sp.base]!.data pm.mem.allocs[al - sp.base]!.state
    (fun i hi => by
      have hi' : i < n := by omega
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, (ha.2.2.2.2 (o + i) (by omega)).1]
      exact hbytes i hi')
    (fun i hi => by
      have hi' : i < n := by omega
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2]
      exact (ha.2.2.2.2 (o + i) (by omega)).2)
  refine ⟨v, ?_, hsv⟩
  simp only [Concrete.ops, hloc, Mem.load, hti, hts, hacc, hdv, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- Private store of a dense composite type (`encodeBytes` simulates `Concrete.ops.store`). -/
theorem priv_store_comp (L : Layout) (ftz : Bool) {V : Nat → PBV} {sp : SPriv} {pm : Concrete.Priv}
    (hp : PrivOK V sp pm) {ty : Ty} {v : SV} {xv : Val} {al o n : Nat} {bs : Array Arg}
    {d d' : Dag} (hcsz : codecSize L ty = some n) (hdense : isDense L ty = true)
    (henc : (encodeBytes L ty v n).run d = .ok (bs, d'))
    {m0 mf : Loc → UInt8} (hc : d'.Cons V m0 mf) (hxv : SVOK V v xv)
    (hlo : sp.base ≤ al) (hhi : al < sp.base + sp.allocs.size)
    (hlv : (sp.allocs[al - sp.base]'(by omega)).live = true)
    (hb : o + n ≤ (sp.allocs[al - sp.base]'(by omega)).size)
    {bytes' : Std.HashMap Nat Arg}
    (hin : ∀ i < n, ((bytes'.getD (o + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat)
    (hout : ∀ j < (sp.allocs[al - sp.base]'(by omega)).size, (j < o ∨ o + n ≤ j) →
      ((bytes'.getD j (.imm 0)).val V 8).toNat = (((sp.allocs[al - sp.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat) :
    ∃ pm', (Concrete.ops L ftz).store pm ty xv (.ptr 0 ⟨al, (o : Int)⟩) none = .ok pm' ∧
      PrivOK V (sp.setBytes al bytes') pm' := by
  obtain ⟨hn0, ⟨ti, hti, hts⟩, -⟩ := codecSize_ok L ftz hcsz
  obtain ⟨hbsz, -, venc⟩ := encodeBytes_ok_mem L henc
  obtain ⟨dB, sB, hencC, hdSz, hsSz, hbytes, -, hinitS⟩ := venc V m0 mf hc xv hxv
  have hk1 : al - sp.base < sp.allocs.size := by omega
  have hk2 : al - sp.base < pm.mem.allocs.size := by rw [hp.2.2.1]; exact hk1
  have ha := hp.2.2.2 (al - sp.base) hk1 hk2
  have hloc := priv_loc_ok hp (off := (o : Int)) hlo hhi
  have hacc := mem_access_priv hp (n := n) (w := true) hlo hhi hlv hb
  have hsz_d : (copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n).size =
      (sp.allocs[al - sp.base]'(by omega)).size := by
    rw [size_copyIn, getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact ha.2.2.1
  have hsz_s : (copyIn pm.mem.allocs[al - sp.base]!.state o sB 0 n).size =
      (copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n).size := by
    rw [size_copyIn, size_copyIn]; exact pm.mem.allocs[al - sp.base]!.wf
  let a' : Sem.Alloc :=
    ⟨pm.mem.allocs[al - sp.base]!.kind, pm.mem.allocs[al - sp.base]!.as,
     copyIn pm.mem.allocs[al - sp.base]!.data o dB 0 n,
     copyIn pm.mem.allocs[al - sp.base]!.state o sB 0 n,
     pm.mem.allocs[al - sp.base]!.live, pm.mem.allocs[al - sp.base]!.name, hsz_s⟩
  have hst_eq : Mem.store L pm.mem ty xv ⟨al - sp.base + firstId, (o : Int)⟩ =
      .ok { allocs := pm.mem.allocs.set! (al - sp.base) a' } := by
    unfold Mem.store
    simp only [hti, hts, hacc, hencC, bind, Except.bind, pure, Except.pure]
    congr 1; congr 1
    apply Array.ext
    · simp [Array.set!_eq_setIfInBounds]
    · intro i h1 h2
      simp [Array.set!_eq_setIfInBounds, a']
  refine ⟨{ pm with mem := { allocs := pm.mem.allocs.set! (al - sp.base) a' } }, ?_, ?_⟩
  · simp only [Concrete.ops, hloc, hst_eq, bind, Except.bind, pure, Except.pure, Except.mapError]
  · refine priv_update_alloc_ok hp hlo hhi hsz_d hsz_s fun j hj => ?_
    have hj_d : j < pm.mem.allocs[al - sp.base]!.data.size := by
      rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2, ha.2.2.1]; exact hj
    have hj_s : j < pm.mem.allocs[al - sp.base]!.state.size := by
      rw [pm.mem.allocs[al - sp.base]!.wf]; exact hj_d
    refine ⟨?_, ?_, ?_⟩
    · rw [get!_copyIn]; split
      · rename_i hcond
        have hji : j - o < n := by omega
        have h1 := hbytes (j - o) hji
        have h2 := hin (j - o) hji
        rw [show o + (j - o) = j by omega] at h2
        simpa [Nat.zero_add, h2] using h1
      · rename_i hcond
        have hout' : j < o ∨ o + n ≤ j := by omega
        rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2,
            (ha.2.2.2.2 j hj).1, ← hout j hj hout']
    · rw [get!_copyIn]; split
      · rename_i hcond
        have hji : j - o < n := by omega
        have hst := hinitS ti hdense hti hts (j - o) hji
        simpa [Nat.zero_add, hst] using (by decide : stInit ≠ stPoison)
      · rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact (ha.2.2.2.2 j hj).2.1
    · rw [get!_copyIn]; split
      · rename_i hcond
        have hji : j - o < n := by omega
        have hst := hinitS ti hdense hti hts (j - o) hji
        simpa [Nat.zero_add, hst] using (by decide : stInit ≠ stUndef)
      · rw [getElem!_pos pm.mem.allocs (al - sp.base) hk2]; exact (ha.2.2.2.2 j hj).2.2

/-- `explore` after a composite private load (constant or symbolic offset). -/
theorem ex_pload_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dA dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {al : Nat}
    {offA : Arg} {dst : Nat} {th1 : STh} {obls' : Array (Arg × String)} {n : Nat}
    {bs : Array Arg} {sv : SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pload ty (.ptr 0 al offA) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n) (hbsz : bs.size = n)
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hdA : d'.Sub dA) (hdec : (decodeBytes c.L ty bs).run dA = .ok (sv, dB))
    (hth : pl.th = { th1 with regs := th1.regs.setIfInBounds dst sv })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        ∀ i < n, (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD (o0 + i) (.imm 0)).val V 8).toNat =
          (bs[i]!.val V 8).toNat)
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨hn0, sdec, vdec⟩ := priv_load_comp c.L c.ftz hcsz hbsz hdec
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (hdA.trans (sdec.trans s1)), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨ptr, hp, hpriv, hload⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (hdA.trans (sdec.trans s1)) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hval⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨v, hld, hsv⟩ := vdec V m0 mf (hV.mono s1) hpriv hlo hhi hlv hoS hval
  obtain ⟨t', he, hok⟩ := hload v sv hld hsv
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := th.pm } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := th.pm } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- `explore` after a dense composite private store (constant or symbolic offset). -/
theorem ex_pstore_comp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa pl : Path} {d d' dE dB d1 : Dag} {ps : Array (Path × PEnd)} {ty : Ty} {v : SV} {al : Nat}
    {offA : Arg} {th1 : STh} {obls' : Array (Arg × String)} {n : Nat} {bs : Array Arg}
    {bytes' : Std.HashMap Nat Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.pstore ty v (.ptr 0 al offA) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hcsz : codecSize c.L ty = some n) (hdense : isDense c.L ty = true)
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (henc : (encodeBytes c.L ty v n).run d' = .ok (bs, dE))
    (hdB : dE.Sub dB)
    (hth : pl.th = { th1 with priv := th1.priv.setBytes al bytes' })
    (hcond : pl.conds = pa.conds) (hobl : ∀ o ∈ obls', o ∈ pl.obls)
    (hwr : pl.writes = pa.writes) (hwo : pl.worder = pa.worder) (hwc : pl.wcond = pa.wcond)
    (hrc : pl.rcond = pa.rcond)
    (hrd : ∀ l ∈ pa.reads, l ∈ pl.reads) (hrg : ∀ r ∈ pa.regions, r ∈ pl.regions)
    (hsem : ∀ V mf, d1.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∃ o0 : Nat, (offA.val V 64).toInt = o0 ∧
        o0 + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size ∧
        (∀ i < n, ((bytes'.getD (o0 + i) (.imm 0)).val V 8).toNat = (bs[i]!.val V 8).toNat) ∧
        (∀ j < (th1.priv.allocs[al - th1.priv.base]'(by omega)).size, (j < o0 ∨ o0 + n ≤ j) →
          ((bytes'.getD j (.imm 0)).val V 8).toNat =
          (((th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes.getD j (.imm 0)).val V 8).toNat))
    (IH : ExOK M c p L shared tg m0 stop pl dB d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  obtain ⟨-, senc, -⟩ := encodeBytes_ok_mem c.L henc
  have hview : PView pl shared = PView pa shared := by funext l; simp [PView, hwr]
  have e0 : Ext pa pl := by
    refine ⟨⟨#[], by simp [hcond]⟩, fun o h => hobl o (hobl0 o h), by simp [hwo], hrd, hrg,
      fun hw l => ?_⟩
    rw [hwo, hwr]; exact hw l
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (senc.trans (hdB.trans s1)), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (hcond ▸ hx)), pw,
    fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc.symm ▸ hl), fun hl => (hwm q hq l).2 (hrc.symm ▸ hl)⟩,
    fun q hq hpc hob hnf th Mm hth' hmem hw hcont => ?_⟩
  have hobq : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  obtain ⟨⟨xv, ptr, hxv, hp, hpriv, hstore⟩, hlt⟩ := step_follow hc hcap hstep hsteps
    (senc.trans (hdB.trans s1)) hV (fun y hy => hobq y (hobl y hy)) hth'
  obtain ⟨o0, hoff, hoS, hin, hout⟩ := hsem V mf hV hobq
  simp only [SVOK, hoff] at hp
  subst hp
  obtain ⟨pm', hst', hpr'⟩ := priv_store_comp c.L c.ftz hpriv hcsz hdense henc
    (hV.mono (hdB.trans s1)) hxv hlo hhi hlv hoS hin hout
  obtain ⟨t', he, hok⟩ := hstore pm' (th1.priv.setBytes al bytes') hst' hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth'.stage hth'.spin hth'.cap hlt he
  have hg2 : GThOK V pl.th { th with t := t', pm := pm' } :=
    ⟨hth ▸ hok, hth'.stage, hth'.spin, hth'.cap, by rw [hth]; exact lane_of_next hth' he (step_lane hstep)⟩
  have hw2 : WInv pl := by unfold WInv; rw [hwo, hwr]; exact hw
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := pm' } Mm hg2 (hview ▸ hmem) hw2 hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth'.stage hth'.spin hth'.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢
    rw [hn]; exact hres

/-- `explore` after a private `llvm.memset`. -/
theorem ex_memset_priv (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {v : Arg} {al o n : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memset v (.ptr 0 al (.imm o)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (ho : o < 2 ^ 63)
    (hlo : th1.priv.base ≤ al) (hhi : al < th1.priv.base + th1.priv.allocs.size)
    (hlv : (th1.priv.allocs[al - th1.priv.base]'(by omega)).live = true)
    (hb : o + n ≤ (th1.priv.allocs[al - th1.priv.base]'(by omega)).size)
    (IH : ExOK M c p L shared tg m0 stop
      ({ pa with obls := obls', th := { th1 with priv := (th1.priv.setBytes al
          ((List.range n).foldl (fun m i => m.insert (o + i) v)
            (th1.priv.allocs[al - th1.priv.base]'(by omega)).bytes)) } } : Path) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let a := th1.priv.allocs[al - th1.priv.base]'(by omega)
  let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) v) a.bytes
  have e0 : Ext pa { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, hwm, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hpriv, hms⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hbyte : (Int.u64 (v.val V 8)).toUInt8.toNat = (v.val V 8).toNat := by
    have hv8 : (v.val V 8).toNat < 256 := BitVec.isLt _
    simp only [Int.u64, UInt64.toUInt8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (v.val V 8).toNat < 2 ^ 64)]
    change (UInt8.ofNat (v.val V 8).toNat).toNat = (v.val V 8).toNat
    simp [UInt8.ofNat, Nat.mod_eq_of_lt hv8]
  obtain ⟨hin, hout⟩ := priv_foldl_insert a.bytes o (fun _ => v) n
  obtain ⟨m', hm', hpr'⟩ := priv_memset_ok hpriv (al := al) (o := o) (n := n) (v := v)
    (c := (Int.u64 (v.val V 8)).toUInt8) hbyte hlo hhi hlv hb
    (fun i hi => by rw [hin i hi]) (fun j _ hj => by rw [hout j hj])
  have hloc := priv_loc_ok hpriv (off := (o : Int)) hlo hhi
  rw [← imm_toInt ho] at hloc hm'
  obtain ⟨t', he, hok⟩ := hms { th.pm with mem := m' } (th1.priv.setBytes al bytes')
    ⟨_, hloc, m', hm', rfl⟩ hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth.stage hth.spin hth.cap hlt he
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := { th.pm with mem := m' } } Mm
    ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep)⟩ hmem hw hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢; rw [hn]; exact hres

/-- `explore` after a shared `llvm.memset`. -/
theorem ex_memset_shared (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {v : Arg} {as al o n S : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memset v (.ptr as al (.imm o)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3) (hSz : L.sizes.get? (as, al) = some S)
    (ho : o < 2 ^ 63) (hon : o + n ≤ S)
    (IH : ExOK M c p L shared tg m0 stop (pa.stored th1 obls' (Array.replicate n v) as al o n) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let bs := Array.replicate n v
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs as al o pa.writes pa.worder pa.wcond n
  have e0 : Ext pa (pa.stored th1 obls' bs as al o n) :=
    ⟨⟨#[], by simp [Path.stored]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V ((pa.stored th1 obls' bs as al o n).wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : ∃ t' name rty vs line w,
      Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
        .stop (.call name rty vs line) t' th.pm () ∧
      name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
      vs[0]? = some (.ptr as ⟨al, ((Arg.imm o).val V 64).toInt⟩) ∧
      vs[1]? = some (.int 8 (Int.u64 (v.val V 8))) ∧
      vs[2]? = some (.int w (UInt64.ofNat n)) ∧
      ThOK V th1 t' th.pm := by
    cases as with
    | zero => omega
    | succ as' => exact hrest.2.2
  obtain ⟨t', name, rty, vs, line, w, he, hms_sw, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt ho] at h0
  let bsC : ByteArray := ⟨Array.replicate n (Int.u64 (v.val V 8)).toUInt8⟩
  have hns := GroupLink.next_memset (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hms_sw hno h0 h1 h2 hn0 hn64 has has3 (by omega)
  have hbsC_sz : bsC.size = n := by simp [bsC, ByteArray.size]
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨as, al, ((o : Int)).toNat⟩ line (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 := (F5 hw).2
  have hbyte : ∀ i < n, (bsC.data[i]!).toNat = (bs[i]!.val V 8).toNat := fun i hi => by
    have h1' : bsC.data[i]! = (Int.u64 (v.val V 8)).toUInt8 := by
      rw [getElem!_pos _ i (by simp [bsC, hi])]; simp [bsC]
    have h2' : bs[i]! = v := by
      rw [getElem!_pos _ i (by simp [bs, hi])]; simp [bs]
    rw [h1', h2']
    have hv8 : (v.val V 8).toNat < 256 := BitVec.isLt _
    simp only [Int.u64, UInt64.toUInt8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (v.val V 8).toNat < 2 ^ 64)]
    change (UInt8.ofNat (v.val V 8).toNat).toNat = (v.val V 8).toNat
    simp [UInt8.ofNat, Nat.mod_eq_of_lt hv8]
  have hmem2 : MemOK V m0 tg (PView (pa.stored th1 obls' bs as al o n) shared)
      (writeN Mm ⟨as, al, ((o : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc as al o i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView (pa.stored th1 obls' bs as al o n) shared (sloc as al o i) = some bs[i]! := by
        simp only [PView, Path.stored]; rw [F1 i hi]; rfl
      rw [this]; simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi]
    · have hne : ∀ i < n, a ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView (pa.stored th1 obls' bs as al o n) shared a = PView pa shared a := by
        simp only [PView, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc as al o i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨as, al, ((o : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memset (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hms_sw hno h0 h1 h2 hn0 hn64 has has3 (by omega) f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show (pa.stored th1 obls' bs as al o n).wcond.getD (sloc as al o i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨S, hSz, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after private-to-private `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_pp (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {alD oD alS oS n : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr 0 alD (.imm oD)) (.ptr 0 alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63)
    (hloS : th1.priv.base ≤ alS) (hhiS : alS < th1.priv.base + th1.priv.allocs.size)
    (hlvS : (th1.priv.allocs[alS - th1.priv.base]'(by omega)).live = true)
    (hbS : oS + n ≤ (th1.priv.allocs[alS - th1.priv.base]'(by omega)).size)
    (hloD : th1.priv.base ≤ alD) (hhiD : alD < th1.priv.base + th1.priv.allocs.size)
    (hlvD : (th1.priv.allocs[alD - th1.priv.base]'(by omega)).live = true)
    (hbD : oD + n ≤ (th1.priv.allocs[alD - th1.priv.base]'(by omega)).size)
    (IH : ExOK M c p L shared tg m0 stop
      ({ pa with obls := obls', th := { th1 with priv := (th1.priv.setBytes alD
          ((List.range n).foldl (fun m i => m.insert (oD + i)
            (((Array.range n).map fun j => (th1.priv.allocs[alS - th1.priv.base]'(by omega)).bytes.getD (oS + j) (.imm 0))[i]!))
            (th1.priv.allocs[alD - th1.priv.base]'(by omega)).bytes)) } } : Path) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let aS := th1.priv.allocs[alS - th1.priv.base]'(by omega)
  let aD := th1.priv.allocs[alD - th1.priv.base]'(by omega)
  let bs := (Array.range n).map fun j => aS.bytes.getD (oS + j) (.imm 0)
  let bytes' := (List.range n).foldl (fun m i => m.insert (oD + i) bs[i]!) aD.bytes
  have e0 : Ext pa { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes alD bytes' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, hwm, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hpriv, hmc⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  obtain ⟨hin, hout⟩ := priv_foldl_insert aD.bytes oD (fun i => bs[i]!) n
  have hin' : ∀ i < n, ((bytes'.getD (oD + i) (.imm 0)).val V 8).toNat =
      ((aS.bytes.getD (oS + i) (.imm 0)).val V 8).toNat := fun i hi => by
    rw [hin i hi, getElem!_pos bs i (by simp [bs, hi])]; simp [bs]
  obtain ⟨m', hm', hpr'⟩ := priv_memcpy_ok hpriv hloD hhiD hlvD hbD hloS hhiS hlvS hbS
    hin' (fun j _ hj => by rw [hout j hj])
  have hlocD := priv_loc_ok hpriv (off := (oD : Int)) hloD hhiD
  have hlocS := priv_loc_ok hpriv (off := (oS : Int)) hloS hhiS
  rw [← imm_toInt hoD] at hlocD hm'
  rw [← imm_toInt hoS] at hlocS hm'
  obtain ⟨t', he, hok⟩ := hmc { th.pm with mem := m' } (th1.priv.setBytes alD bytes')
    ⟨_, _, hlocD, hlocS, m', hm', rfl⟩ hpr'
  have hst := GroupLink.steps_of_next he
  have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    hth.stage hth.spin hth.cap hlt he
  obtain ⟨hgo', hres⟩ := fol q hq hpc hob hnf { th with t := t', pm := { th.pm with mem := m' } } Mm
    ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep)⟩ hmem hw hcont
  refine ⟨fun f hf => ?_, ?_⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog] at hgo' ⊢
      rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
        hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
      unfold nxOf; rw [← hn]
  · unfold nxOf at hres ⊢; rw [hn]; exact hres

/-- `explore` after private-to-shared `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_ps (hc : ProgOK c p) (hcap : 0 < L.cap)
    {pa : Path} {d d' d1 : Dag} {ps : Array (Path × PEnd)} {asD alD oD alS oS n SD : Nat}
    {th1 : STh} {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr asD alD (.imm oD)) (.ptr 0 alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hSD : L.sizes.get? (asD, alD) = some SD)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63) (hoDS : oD + n ≤ SD)
    (hloS : th1.priv.base ≤ alS) (hhiS : alS < th1.priv.base + th1.priv.allocs.size)
    (hlvS : (th1.priv.allocs[alS - th1.priv.base]'(by omega)).live = true)
    (hbS : oS + n ≤ (th1.priv.allocs[alS - th1.priv.base]'(by omega)).size)
    (IH : ExOK M c p L shared tg m0 stop
      (pa.stored th1 obls' ((Array.range n).map fun i =>
        (th1.priv.allocs[alS - th1.priv.base]'(by omega)).bytes.getD (oS + i) (.imm 0))
        asD alD oD n) d' d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let aS := th1.priv.allocs[alS - th1.priv.base]'(by omega)
  let bs := (Array.range n).map fun i => aS.bytes.getD (oS + i) (.imm 0)
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs asD alD oD pa.writes pa.worder pa.wcond n
  have e0 : Ext pa (pa.stored th1 obls' bs asD alD oD n) :=
    ⟨⟨#[], by simp [Path.stored]⟩, hobl, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans s1, fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V ((pa.stored th1 obls' bs asD alD oD n).wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show (pa.stored th1 obls' bs asD alD oD n).wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), (hwm q hq l).2⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps s1 hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : (c.L.info (.int 8)).toOption.map (·.alloc) = some 1 ∧
      ∃ t' name rty vs line w,
        Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
          .stop (.call name rty vs line) t' th.pm () ∧
        (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
        name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
        vs[0]? = some (.ptr asD ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
        vs[1]? = some (.ptr 0 ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
        vs[2]? = some (.int w (UInt64.ofNat n)) ∧
        ThOK V th1 t' th.pm := by
    cases asD with
    | zero => omega
    | succ asD' => exact ⟨hrest.2.2.2.1 (by simp), hrest.2.2.2.2⟩
  obtain ⟨hi8, t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0
  rw [imm_toInt hoS] at h1
  obtain ⟨vC, bsC, hld, henc, hbsC_sz, hbyteC⟩ := priv_loadBytes_ok hok.priv c.L hi8 c.ftz hloS hhiS hlvS hbS
  have hns := GroupLink.next_memcpy_ps (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hld henc hbsC_sz
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsC) (by omega)
    ⟨asD, alD, ((oD : Int)).toNat⟩ line (GroupEval.resumed { th with t := t', pm := th.pm } none) Mm
  have hg2 : GThOK V th1 (GroupEval.resumed { th with t := t', pm := th.pm } none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 := (F5 hw).2
  have hmem2 : MemOK V m0 tg (PView (pa.stored th1 obls' bs asD alD oD n) shared)
      (writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsC bsC.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView (pa.stored th1 obls' bs asD alD oD n) shared (sloc asD alD oD i) = some bs[i]! := by
        simp only [PView, Path.stored]; rw [F1 i hi]; rfl
      rw [this]; simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega), hbyteC i hi,
          getElem!_pos bs i (by simp [bs, hi])]
      simp [bs, aS]
    · have hne : ∀ i < n, a ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView (pa.stored th1 obls' bs asD alD oD n) shared a = PView pa shared a := by
        simp only [PView, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc asD alD oD i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, bsC.size + k, x', M',
    fun a => (∃ i < bsC.size, a = (⟨asD, alD, ((oD : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => False ∨ R a, ?_, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memcpy_ps (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hld henc hbsC_sz f'
  · unfold nxOf at hst ⊢; rw [hns]; exact GroupLink.Steps.trans _ hsr hst
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show (pa.stored th1 obls' bs asD alD oD n).wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from
        getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a (h | h)
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | (h | h))
    · exact ⟨SD, hSD, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` after shared-to-private `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_sp (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d1 : Dag} {ps : Array (Path × PEnd)} {alD oD asS alS oS n SS : Nat}
    {th1 : STh} {obls' : Array (Arg × String)} {bl : List Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr 0 alD (.imm oD)) (.ptr asS alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hSS : L.sizes.get? (asS, alS) = some SS)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63) (hoSS : oS + n ≤ SS)
    (hloD : th1.priv.base ≤ alD) (hhiD : alD < th1.priv.base + th1.priv.allocs.size)
    (hlvD : (th1.priv.allocs[alD - th1.priv.base]'(by omega)).live = true)
    (hbD : oD + n ≤ (th1.priv.allocs[alD - th1.priv.base]'(by omega)).size)
    (hbl : (((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)).toList.mapM
      ({ pa with obls := obls' }.byte shared init)).run d' = .ok (bl, d2))
    (IH : ExOK M c p L shared tg m0 stop
      (let (r, rc) := addConstReads ((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)) pa.reads pa.rcond
       ({ pa with obls := obls', reads := r, rcond := rc, th := { th1 with priv := (th1.priv.setBytes alD ((List.range n).foldl (fun m i => m.insert (oD + i) bl.toArray[i]!) (th1.priv.allocs[alD - th1.priv.base]'(by omega)).bytes)) } } : Path)) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
  let aD := th1.priv.allocs[alD - th1.priv.base]'(by omega)
  let bytes' := (List.range n).foldl (fun m i => m.insert (oD + i) bl.toArray[i]!) aD.bytes
  obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec ls pa.reads pa.rcond
  obtain ⟨s2, hbl_len, vbl⟩ := DM.mapM_ok
    (fun (l : Loc) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
    (fun l d a d' e => byte_val hinit e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (Dag.Cons.mono hs hc)) _ _ _ _ hbl
  have hbl_n : bl.length = n := by simpa [ls] using hbl_len
  have e0 : Ext pa { pa with obls := obls', reads := (addConstReads ls pa.reads pa.rcond).1, rcond := (addConstReads ls pa.reads pa.rcond).2, th := { th1 with priv := th1.priv.setBytes alD bytes' } } :=
    ⟨⟨#[], by simp⟩, hobl, fun _ h => h, hcr1,
      fun _ h => h, id⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨cov, pw, fun q hq l => ⟨(hwm q hq l).1, fun hl => (hwm q hq l).2 (hcr3 V l hl)⟩, fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps (s2.trans s1) hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : (c.L.info (.int 8)).toOption.map (·.alloc) = some 1 ∧
      ∃ t' name rty vs line w,
        Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
          .stop (.call name rty vs line) t' th.pm () ∧
        (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
        name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
        vs[0]? = some (.ptr 0 ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
        vs[1]? = some (.ptr asS ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
        vs[2]? = some (.int w (UInt64.ofNat n)) ∧
        ThOK V th1 t' th.pm := by
    cases asS with
    | zero => omega
    | succ asS' => exact ⟨hrest.2.2.2.1 (by simp), hrest.2.2.2.2⟩
  obtain ⟨hi8, t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0
  rw [imm_toInt hoS] at h1
  have hnl := GroupLink.next_memcpy_sp (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasS hasS3 (by omega)
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := n) hn0 ⟨asS, alS, ((oS : Int)).toNat⟩ line
    { th with t := t', pm := th.pm }
    (fun (th : CTh) (bs : ByteArray) =>
      match (Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bs >>=
          fun v => (Concrete.ops c.L c.ftz).store th.pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none with
      | .ok pm => GroupEval.resumed { th with pm } none
      | .error f => GroupEval.failed th f line) Mm
  let bsRead : ByteArray := ⟨((List.range n).map fun i => Mm ((⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)).toArray⟩
  have hadd : ∀ i, (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i = ⟨asS, alS, oS + i⟩ := fun i => by simp [Loc.add]
  obtain ⟨hin, hout⟩ := priv_foldl_insert aD.bytes oD (fun i => bl.toArray[i]!) n
  have hin' : ∀ i < n, ((bytes'.getD (oD + i) (.imm 0)).val V 8).toNat = (bsRead.data[i]!).toNat := fun i hi => by
    rw [hin i hi, getElem!_pos bl.toArray i (by simpa [hbl_n] using hi),
        getElem!_pos bsRead.data i (by simp [bsRead, hi])]
    have hvi := vbl i (by omega) (by simp [hi]) V mf (hV.mono s1) Mm hmem
    have hlsi : ls.toList[i]'(by simp [ls, hi]) = ⟨asS, alS, oS + i⟩ := by simp [ls]
    rw [hlsi] at hvi
    simp only [bsRead, List.getElem_toArray, List.getElem_map, List.getElem_range]
    rw [hadd]
    exact hvi.symm
  obtain ⟨vC, pm', hdec, hst', hpr'⟩ := priv_storeBytes_ok hok.priv c.L hi8 c.ftz
    (bs := bsRead) (by simp [bsRead, ByteArray.size]) hloD hhiD hlvD hbD hin'
    (fun j _ hj => by rw [hout j hj])
  have hcont_eq : (match (Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bsRead >>=
        fun v => (Concrete.ops c.L c.ftz).store ({ th with t := t', pm := th.pm } : CTh).pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none with
      | .ok pm => GroupEval.resumed { ({ th with t := t', pm := th.pm } : CTh) with pm } none
      | .error f => GroupEval.failed { th with t := t', pm := th.pm } f line) =
      GroupEval.resumed { th with t := t', pm := pm' } none := by
    simp only [bind, Except.bind, hdec, hst']
  dsimp only at hlr
  rw [hcont_eq] at hlr
  have hg2 : GThOK V { th1 with priv := th1.priv.setBytes alD bytes' }
      (GroupEval.resumed { th with t := t', pm := pm' } none) :=
    gth_resumed_none hth ⟨hok.fn, hok.pc, hok.regs, hok.allocs, hok.rdst, hok.stack, hok.depth, hok.steps, hpr'⟩
      (lane_of_stop hth he (step_lane hstep))
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ Mm hg2 hmem hw hcont
  refine ⟨fun f hf => ?_, n + k, x', M', fun a => False ∨ W a,
    fun a => (∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i) ∨ R a,
    ?_, ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memcpy_sp (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasS hasS3 (by omega) f'
  · unfold nxOf at hst hlr ⊢
    rw [hnl]
    refine GroupLink.Steps.trans _ ?_ hst
    refine Eq.mp (congrArg (fun k => GroupLink.Steps (Phases.proj (kstep (GroupEval.next (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap)))
      ({ y := Group.Yield.load ⟨asS, alS, ((oS : Int)).toNat⟩ n line { th with t := t', pm := th.pm } k, i := 0, acc := #[] }, Mm)
      n ({ y := GroupEval.next (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap (GroupEval.resumed { th with t := t', pm := pm' } none), i := 0, acc := #[] }, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)) ?_) hlr
    funext th' bs'
    cases ((Concrete.codec c.L c.ftz).dec (GroupEval.bytesTy n) bs' >>=
      fun v => (Concrete.ops c.L c.ftz).store th'.pm (GroupEval.bytesTy n) v (.ptr 0 ⟨alD, (oD : Int)⟩) none) <;> rfl
  · rintro a (h | h)
    · exact h.elim
    · exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | h)
    · rw [hadd]
      have hmem_ls : ({ space := asS, alloc := alS, off := oS + i } : Loc) ∈ ls := by simp [ls]; omega
      exact .inl ⟨(hext q hq).1.reads _ (hcr2 _ hmem_ls), (hwm q hq _).2 (hcr4 V _ hmem_ls)⟩
    · exact hR a h
  · rintro a ((h | h) | (⟨i, hi, rfl⟩ | h))
    · exact h.elim
    · exact hB a (.inl h)
    · exact ⟨SS, hSS, by simp [Loc.add]; omega⟩
    · exact hB a (.inr h)

/-- `explore` after shared-to-shared `llvm.memcpy`/`memmove`. -/
theorem ex_memcpy_ss (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {pa : Path} {d d' d2 d1 : Dag} {ps : Array (Path × PEnd)} {asD alD oD asS alS oS n SD SS : Nat}
    {th1 : STh} {obls' : Array (Arg × String)} {bl : List Arg}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.memcpy (.ptr asD alD (.imm oD)) (.ptr asS alS (.imm oS)) n th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hSS : L.sizes.get? (asS, alS) = some SS)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hSD : L.sizes.get? (asD, alD) = some SD)
    (hoD : oD < 2 ^ 63) (hoS : oS < 2 ^ 63) (hoSS : oS + n ≤ SS) (hoDS : oD + n ≤ SD)
    (hbl : (((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)).toList.mapM
      ({ pa with obls := obls' }.byte shared init)).run d' = .ok (bl, d2))
    (IH : ExOK M c p L shared tg m0 stop
      (let (r, rc) := addConstReads ((Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)) pa.reads pa.rcond
       Path.stored ({ pa with obls := obls', reads := r, rcond := rc } : Path)
        th1 obls' bl.toArray asD alD oD n) d2 d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
  obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec ls pa.reads pa.rcond
  let p1 : Path := { pa with obls := obls', reads := (addConstReads ls pa.reads pa.rcond).1, rcond := (addConstReads ls pa.reads pa.rcond).2 }
  let p2 : Path := p1.stored th1 obls' bl.toArray asD alD oD n
  obtain ⟨s2, hbl_len, vbl⟩ := DM.mapM_ok
    (fun (l : Loc) (a : Arg) (d : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
    (fun l d a d' e => byte_val hinit e)
    (fun _ _ _ _ hp hs V mf hc => hp V mf (Dag.Cons.mono hs hc)) _ _ _ _ hbl
  have hbl_n : bl.length = n := by simpa [ls] using hbl_len
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bl.toArray asD alD oD pa.writes pa.worder pa.wcond n
  have e0 : Ext pa p2 :=
    ⟨⟨#[], by simp [p2, p1, Path.stored]⟩, hobl, F3, hcr1,
      fun _ h => h, fun hw => (F5 hw).2⟩
  obtain ⟨s1, hext, hall⟩ := IH
  refine ⟨hsub.trans (s2.trans s1), fun q hq => ⟨e0.trans (hext q hq).1, (hext q hq).2⟩, fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  have hwc_step : ∀ l, holds V (pa.wcond.getD l (.imm 0)) →
      holds V (p2.wcond.getD l (.imm 0)) := by
    intro l hl
    by_cases ha : ∃ i < n, l = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [show p2.wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from getD_of_get? (F6 i hi)]
      exact holds_one V
    · have hne : ∀ i < n, l ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      simp only [p2, p1, Path.stored, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?,
        F7 l hne] at hl ⊢
      exact hl
  refine ⟨cov, pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc_step l hl), fun hl => (hwm q hq l).2 (hcr3 V l hl)⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  obtain ⟨⟨hn0, hn64, hrest⟩, hlt⟩ := step_follow hc hcap hstep hsteps (s2.trans s1) hV
    (fun y hy => hob y ((hext q hq).1.obls y hy)) hth
  have hsh_ex : ∃ t' name rty vs line w,
      Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm () =
        .stop (.call name rty vs line) t' th.pm () ∧
      (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
      name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
      vs[0]? = some (.ptr asD ⟨alD, ((Arg.imm oD).val V 64).toInt⟩) ∧
      vs[1]? = some (.ptr asS ⟨alS, ((Arg.imm oS).val V 64).toInt⟩) ∧
      vs[2]? = some (.int w (UInt64.ofNat n)) ∧
      ThOK V th1 t' th.pm := by
    cases asD with
    | zero => omega
    | succ asD' => exact hrest.2.2.2.2
  obtain ⟨t', name, rty, vs, line, w, he, hmc_sw, hnms, hno, h0, h1, h2, hok⟩ := hsh_ex
  rw [imm_toInt hoD] at h0
  rw [imm_toInt hoS] at h1
  have hnl := GroupLink.next_memcpy_ss (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
    L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
    h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hasS hasS3 (by omega)
  let cont := fun (th : CTh) (bs : ByteArray) =>
    { th with stage := .stores (GroupEval.storesOf ⟨asD, alD, ((oD : Int)).toNat⟩ n bs) line }
  have hlr := GroupLink.load_run (nxOf M c p L.cap) (n := n) hn0 ⟨asS, alS, ((oS : Int)).toNat⟩ line
    { th with t := t', pm := th.pm } cont Mm
  let bsRead : ByteArray := ⟨((List.range n).map fun i => Mm ((⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i)).toArray⟩
  have haddS : ∀ i, (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i = ⟨asS, alS, oS + i⟩ := fun i => by simp [Loc.add]
  have hbsRead_sz : bsRead.size = n := by simp [bsRead, ByteArray.size]
  have hstoresOf : GroupEval.storesOf ⟨asD, alD, ((oD : Int)).toNat⟩ n bsRead =
      [(⟨asD, alD, ((oD : Int)).toNat⟩, bsRead)] := by
    simp [GroupEval.storesOf, hbsRead_sz]
  let thMid : CTh := { th with t := t', pm := th.pm, stage := .stores [(⟨asD, alD, ((oD : Int)).toNat⟩, bsRead)] line }
  have hcont_eq : cont { th with t := t', pm := th.pm } bsRead = thMid := by
    simp only [cont, hstoresOf, thMid]
  rw [hcont_eq] at hlr
  have hns := GroupLink.next_stores_one (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
    (th := thMid) rfl hth.spin
  have hsr := GroupLink.store_run (nxOf M c p L.cap) (bs := bsRead) (by omega)
    ⟨asD, alD, ((oD : Int)).toNat⟩ line (GroupEval.resumed thMid none) Mm
  have hstepLS : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) (n + bsRead.size)
      (⟨nxOf M c p L.cap (GroupEval.resumed thMid none), 0, #[]⟩,
        writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsRead bsRead.size)
      (fun a => False ∨ ∃ i < bsRead.size, a = (⟨asD, alD, ((oD : Int)).toNat⟩ : Loc).add i)
      (fun a => (∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i) ∨ False) := by
    unfold nxOf
    rw [hnl]
    refine GroupLink.Steps.trans _ hlr ?_
    change GroupLink.Steps _ (({ y := nxOf M c p L.cap thMid, i := 0, acc := #[] } : MTh CTh M), Mm) _ _ _ _
    unfold nxOf; rw [hns]
    exact hsr
  have hg2 : GThOK V th1 (GroupEval.resumed thMid none) :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv p2 := (F5 hw).2
  have hmem2 : MemOK V m0 tg (PView p2 shared) (writeN Mm ⟨asD, alD, ((oD : Int)).toNat⟩ bsRead bsRead.size) := by
    intro a
    by_cases ha : ∃ i < n, a = sloc asD alD oD i
    · obtain ⟨i, hi, rfl⟩ := ha
      have : PView p2 shared (sloc asD alD oD i) = some bl.toArray[i]! := by
        simp only [PView, p2, p1, Path.stored]; rw [F1 i hi]; rfl
      rw [this]; simp only
      rw [← loc_add_sloc, GroupLink.writeN_at _ _ _ (by omega),
          getElem!_pos bsRead.data i (by simp [bsRead, hi]),
          getElem!_pos bl.toArray i (by simpa [hbl_n] using hi)]
      have hvi := vbl i (by omega) (by simp [hi]) V mf (hV.mono s1) Mm hmem
      have hlsi : ls.toList[i]'(by simp [ls, hi]) = ⟨asS, alS, oS + i⟩ := by simp [ls]
      rw [hlsi] at hvi
      simp only [bsRead, List.getElem_toArray, List.getElem_map, List.getElem_range]
      rw [haddS]
      exact hvi
    · have hne : ∀ i < n, a ≠ sloc asD alD oD i := fun i hi e => ha ⟨i, hi, e⟩
      have : PView p2 shared a = PView pa shared a := by
        simp only [PView, p2, p1, Path.stored]; rw [F2 a hne]
      rw [this, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (loc_add_sloc ..))]
      exact hmem a
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ := fol q hq hpc hob hnf _ _ hg2 hmem2 hw2 hcont
  have hwo : ∀ i < n, sloc asD alD oD i ∈ q.1.worder := fun i hi =>
    (hext q hq).1.worder _ ((F5 hw).1 i hi)
  refine ⟨fun f hf => ?_, (n + bsRead.size) + k, x', M',
    fun a => (False ∨ ∃ i < bsRead.size, a = (⟨asD, alD, ((oD : Int)).toNat⟩ : Loc).add i) ∨ W a,
    fun a => ((∃ i < n, a = (⟨asS, alS, ((oS : Int)).toNat⟩ : Loc).add i) ∨ False) ∨ R a,
    GroupLink.Steps.trans _ hstepLS hst, ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      exact GroupLink.go_memcpy_ss (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he hmc_sw hnms hno (fun _ => rfl) (fun _ => rfl)
        h0 h1 h2 hn0 hn64 hasD hasD3 (by omega) hasS hasS3 (by omega) f'
  · rintro a ((h | ⟨i, hi, rfl⟩) | h)
    · exact h.elim
    · rw [loc_add_sloc]
      refine ⟨hwo i (by omega), (hwm q hq _).1 ?_⟩
      rw [show p2.wcond.getD (sloc asD alD oD i) (.imm 0) = .imm 1 from getD_of_get? (F6 i (by omega))]
      exact holds_one V
    · exact hW a h
  · rintro a ((⟨i, hi, rfl⟩ | h) | h)
    · rw [haddS]
      have hmem_ls : ({ space := asS, alloc := alS, off := oS + i } : Loc) ∈ ls := by simp [ls]; omega
      exact .inl ⟨(hext q hq).1.reads _ (hcr2 _ hmem_ls), (hwm q hq _).2 (hcr4 V _ hmem_ls)⟩
    · exact h.elim
    · exact hR a h
  · rintro a (((h | ⟨i, hi, rfl⟩) | h) | ((⟨i, hi, rfl⟩ | h) | h))
    · exact h.elim
    · exact ⟨SD, hSD, by simp [Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact ⟨SS, hSS, by simp [Loc.add]; omega⟩
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    rw [hun a ha, GroupLink.writeN_off]
    intro i hi e
    exact ha (e ▸ (loc_add_sloc .. ▸ hwo i (by omega)))

/-- `explore` ending in a fault after extending the path (e.g., reads during `memcpy`). -/
theorem ex_fault {pa p1 : Path} {d d2 : Dag} {why : String}
    (hs : d.Sub d2) (he : Ext pa p1) (hcond : p1.conds = pa.conds) (hwc : p1.wcond = pa.wcond)
    (hrc : ∀ V l, holds V (pa.rcond.getD l (.imm 0)) → holds V (p1.rcond.getD l (.imm 0))) :
    ExOK M c p L shared tg m0 stop pa d d2 #[pathFault p1 why] :=
  ⟨hs, fun q hq => by
      simp only [Array.mem_singleton] at hq; subst hq
      exact ⟨he, ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩⟩,
   fun V mf _ => ⟨fun hpc => ⟨pathFault p1 why, by simp, fun x hx => hpc x (hcond ▸ hx)⟩,
     by simp,
     fun q hq l => by
       simp only [Array.mem_singleton] at hq; subst hq
       exact ⟨fun hl => hwc.symm ▸ hl, hrc V l⟩,
     fun q hq _ _ hnf => by simp only [Array.mem_singleton] at hq; subst hq; exact (hnf why rfl).elim⟩⟩

end Explore

section Merge
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}

/-! ## `merge` -/

theorem hs_fold_insert {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : Std.HashSet α)
    (s : Std.HashSet α) (a : α) : a ∈ xs.fold (·.insert ·) s ↔ a ∈ xs ∨ a ∈ s := by
  rw [Std.HashSet.fold_eq_foldl_toList]
  have := hs_foldl_insert xs.toList.toArray s a
  simp only [List.foldl_toArray] at this
  rw [this, List.mem_toArray, Std.HashSet.mem_toList]

private theorem sameStop_cases {e1 e2 : PEnd} (h : e1.sameStop e2 = true) :
    (e1 = .done → e2 = .done) ∧
    (∀ p l pc, e1 = .barrier p l pc → e2 = .barrier p l pc) ∧
    (∀ s p c a d pc, e1 = .coll s p c a d pc → ∃ a', e2 = .coll s p c a' d pc ∧ a'.size = a.size) ∧
    (∀ why, e1 ≠ .fault why) ∧
    (∀ fn pc dp, e1 ≠ .join fn pc dp) := by
  cases e1 <;> cases e2 <;> simp [PEnd.sameStop] at h
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  · rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, hc⟩, hsz⟩, hd⟩, rfl⟩
    exact ⟨by simp, by simp, fun _ _ _ _ _ _ he => by cases he; exact ⟨_, by simp [hc, hd], hsz.symm⟩, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem PEnd.sameStop_refl {e : PEnd} (hnf : ∀ why, e ≠ .fault why)
    (hnj : ∀ fn pc dp, e ≠ .join fn pc dp) : e.sameStop e = true := by
  cases e with
  | barrier _ _ _ => simp [PEnd.sameStop]
  | coll _ _ _ _ _ _ => simp [PEnd.sameStop]
  | done => rfl
  | fault why => exact (hnf why rfl).elim
  | join fn pc dp => exact (hnj fn pc dp rfl).elim

/-- One path folded into `merge`'s accumulator. -/
theorem mergeOne_ok {acc acc' : MAcc} {pe : Path × PEnd} {d d' : Dag}
    (hnj : ∀ fn pc dp, pe.2 ≠ .join fn pc dp)
    (h : (mergeOne acc pe).run d = .ok (acc', d')) :
    d.Sub d' ∧
    (∀ l, l ∈ acc'.reads ↔ l ∈ pe.1.reads ∨ l ∈ acc.reads) ∧
    (∀ l ∈ acc.wset, l ∈ acc'.wset) ∧ (∀ l ∈ pe.1.worder, l ∈ acc'.wset) ∧
    (∀ r ∈ acc.regions, r ∈ acc'.regions) ∧ (∀ r ∈ pe.1.regions, r ∈ acc'.regions) ∧
    (∀ V mf, d'.Cons V m0 mf → (∀ o ∈ acc'.obls, holds V o.1) → (∀ o ∈ acc.obls, holds V o.1) ∧
      (PC V pe.1 → (∀ o ∈ pe.1.obls, holds V o.1) ∧ ∀ why, pe.2 ≠ .fault why)) ∧
    ((∃ why, pe.2 = .fault why) → acc'.live = acc.live ∧ acc'.collArgs = acc.collArgs ∧ acc'.stop = acc.stop) ∧
    ((∀ why, pe.2 ≠ .fault why) → ∃ pc, acc'.live = acc.live.push (pe.1, pc) ∧
      acc'.collArgs = acc.collArgs.push (match pe.2 with | .coll _ _ _ args _ _ => args | _ => #[]) ∧
      (∀ V m0 mf, d'.Cons V m0 mf → (holds V pc ↔ PC V pe.1)) ∧
      ∃ e0, acc'.stop = some e0 ∧ e0.sameStop pe.2 = true ∧
        (∀ e1, acc.stop = some e1 → e0 = e1)) := by
  obtain ⟨q, e⟩ := pe
  unfold mergeOne at h
  obtain ⟨pc, d2, h1, hA⟩ := DM.bind_ok h
  clear h
  obtain ⟨s1, v1⟩ := all_val (DM.dm_ok h1)
  obtain ⟨obls, d3, h2, hB⟩ := DM.bind_ok hA
  clear hA
  -- the obligations under the path condition
  obtain ⟨s2, v2⟩ := DM.foldlM_ok (q.obls.toList) (fun xs (obls : Array (Arg × String)) d =>
      ∀ V mf, d.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
        (∀ o ∈ acc.obls, holds V o.1) ∧ (holds V pc → ∀ o ∈ xs, holds V o.1))
    (fun xs x rest b d b' d' _ hp e => by
      obtain ⟨a, d4, e1, e2⟩ := DM.bind_ok e
      obtain ⟨he, rfl⟩ := DM.pure_ok e2
      obtain ⟨s, v⟩ := imp_val (DM.dm_ok e1)
      subst he
      refine ⟨s, fun V mf hc ho => ?_⟩
      have := hp V mf (hc.mono s) fun o h => ho o (Array.mem_push.mpr (.inl h))
      refine ⟨this.1, fun hpc o ho' => ?_⟩
      rcases List.mem_append.mp ho' with h' | h'
      · exact this.2 hpc o h'
      · simp only [List.mem_singleton] at h'
        subst h'
        exact (v V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl))) hpc)
    q.obls.toList [] acc.obls d2 obls d3 rfl
    (fun V mf _ ho => ⟨ho, fun _ o h => by simp at h⟩) h2
  have hobl : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
      (∀ o ∈ acc.obls, holds V o.1) ∧ (PC V q → ∀ o ∈ q.obls, holds V o.1) := by
    intro V mf hc ho
    have := v2 V mf hc ho
    refine ⟨this.1, fun hpc o h => this.2 ((v1 V m0 mf (hc.mono s2)).mpr ?_) o (by simpa using h)⟩
    intro x hx; exact hpc x (by simpa using hx)
  have hrd : ∀ l, l ∈ q.reads.fold (·.insert ·) acc.reads ↔ l ∈ q.reads ∨ l ∈ acc.reads :=
    hs_fold_insert _ _
  have hpcv : ∀ V m0 mf, d3.Cons V m0 mf → (holds V pc ↔ PC V q) := fun V m0 mf hc => by
    rw [v1 V m0 mf (hc.mono s2)]; simp [PC]
  by_cases hf : ∃ why, e = .fault why
  · obtain ⟨why, rfl⟩ := hf
    dsimp only at hB
    obtain ⟨n1, d4, h3, hC⟩ := DM.bind_ok hB
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hC
    obtain ⟨s3, v3⟩ := not1_val (DM.dm_ok h3)
    refine ⟨s1.trans (s2.trans s3), hrd, fun l h => (hs_foldl_insert _ _ l).mpr (.inr h),
      fun l h => (hs_foldl_insert _ _ l).mpr (.inl h),
      fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun hn => (hn why rfl).elim⟩
    have := hobl V mf (hc.mono s3) fun o h => ho o (Array.mem_push.mpr (.inl h))
    have hn := (v3 V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl)))
    exact ⟨this.1, fun hpc => (hn ((hpcv V m0 mf (hc.mono s3)).mpr hpc)).elim⟩
  · have hnf : ∀ why, e ≠ .fault why := fun why h => hf ⟨why, h⟩
    split at hB
    · exact (hnf _ rfl).elim
    have key : ∃ e0, d3 = d' ∧ acc' = MAcc.mk obls (q.reads.fold (fun x y => x.insert y) acc.reads)
        (q.worder.foldl (fun x y => x.insert y) acc.wset) (acc.regions ++ q.regions)
        (acc.live.push (q, pc))
        (acc.collArgs.push (match e with | .coll _ _ _ args _ _ => args | _ => #[]))
        (some e0) ∧ e0.sameStop e = true ∧ ∀ e1, acc.stop = some e1 → e0 = e1 := by
      cases hs : acc.stop with
      | none =>
        simp only [hs, bind, pure_bind] at hB
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hB
        exact ⟨e, rfl, rfl, PEnd.sameStop_refl hnf hnj, fun e1 h => by simp [hs] at h⟩
      | some e0 =>
        simp only [hs] at hB
        cases hb : e0.sameStop e with
        | true =>
          simp only [hb, ↓reduceIte, bind, pure_bind] at hB
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hB
          exact ⟨e0, rfl, rfl, hb, fun e1 h => by simp [hs] at h; exact h⟩
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hB
          obtain ⟨_, _, h3, _⟩ := DM.bind_ok hB
          exact (DM.throw_ok h3).elim
    obtain ⟨e0, rfl, rfl, hss, hst⟩ := key
    refine ⟨s1.trans s2, hrd, fun l h => (hs_foldl_insert _ _ l).mpr (.inr h),
      fun l h => (hs_foldl_insert _ _ l).mpr (.inl h),
      fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun ⟨why, hw⟩ => (hnf why hw).elim,
      fun _ => ⟨pc, rfl, rfl, hpcv, e0, rfl, hss, hst⟩⟩
    have := hobl V mf hc ho
    exact ⟨this.1, fun hpc => ⟨this.2 hpc, hnf⟩⟩

/-- What `merge`'s fold over the paths gathers. -/
def MInv (m0 : Loc → UInt8) (xs : List (Path × PEnd)) (acc : MAcc) (d : Dag) : Prop :=
  (∀ q ∈ xs, ∀ l ∈ q.1.reads, l ∈ acc.reads) ∧ (∀ q ∈ xs, ∀ l ∈ q.1.worder, l ∈ acc.wset) ∧
  (∀ q ∈ xs, ∀ r ∈ q.1.regions, r ∈ acc.regions) ∧
  (∀ V mf, d.Cons V m0 mf → (∀ o ∈ acc.obls, holds V o.1) → ∀ q ∈ xs, PC V q.1 →
    (∀ o ∈ q.1.obls, holds V o.1) ∧ ∀ why, q.2 ≠ .fault why) ∧
  (∃ ys : List (Path × PEnd), ys.Sublist xs ∧ acc.live.toList.map (·.1) = ys.map (·.1) ∧
    acc.collArgs.size = acc.live.size ∧
    (∀ q ∈ xs, (∀ why, q.2 ≠ .fault why) → q ∈ ys) ∧
    (∀ y ∈ ys, ∃ e0, acc.stop = some e0 ∧ e0.sameStop y.2 = true) ∧
    (∀ i (h1 : i < acc.collArgs.size) (h2 : i < ys.length),
      match ys[i].2 with | .coll _ _ _ args _ _ => acc.collArgs[i] = args | _ => True)) ∧
  (∀ i (h : i < acc.live.size), ∀ V mf, d.Cons V m0 mf →
    (holds V acc.live[i].2 ↔ PC V acc.live[i].1))

theorem merge_fold {ps : List (Path × PEnd)} {d d' : Dag} {a : MAcc}
    (hnj : ∀ q ∈ ps, ∀ fn pc dp, q.2 ≠ .join fn pc dp)
    (h : (ps.foldlM mergeOne ({} : MAcc)).run d = .ok (a, d')) : d.Sub d' ∧ MInv m0 ps a d' := by
  refine DM.foldlM_ok ps (MInv m0) ?_ ps [] {} d a d' rfl ?_ h
  · intro xs x rest acc d acc' d' heq hp e
    obtain ⟨hr1, hw1, hg1, hob1, hl1⟩ := hp
    have hnjx : ∀ fn pc dp, x.2 ≠ .join fn pc dp := hnj x (by rw [← heq]; simp)
    obtain ⟨hs, hrd, hw0, hw, hg0, hg, hob, hf, hnf⟩ := mergeOne_ok (m0 := m0) hnjx e
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq l hl
      rcases List.mem_append.mp hq with hq | hq
      · exact (hrd l).mpr (.inr (hr1 q hq l hl))
      · simp only [List.mem_singleton] at hq; subst hq; exact (hrd l).mpr (.inl hl)
    · intro q hq l hl
      rcases List.mem_append.mp hq with hq | hq
      · exact hw0 l (hw1 q hq l hl)
      · simp only [List.mem_singleton] at hq; subst hq; exact hw l hl
    · intro q hq r hr
      rcases List.mem_append.mp hq with hq | hq
      · exact hg0 r (hg1 q hq r hr)
      · simp only [List.mem_singleton] at hq; subst hq; exact hg r hr
    · intro V mf hc ho q hq hpc
      have := hob V mf hc ho
      rcases List.mem_append.mp hq with hq | hq
      · exact hob1 V mf (hc.mono hs) this.1 q hq hpc
      · simp only [List.mem_singleton] at hq; subst hq; exact this.2 hpc
    · obtain ⟨ys, hsub, hmap, hcasz, hin, hstop, hca⟩ := hl1.1
      by_cases hfx : ∃ why, x.2 = .fault why
      · obtain ⟨hlv, hca', hst⟩ := hf hfx
        refine ⟨ys, hsub.trans (List.sublist_append_left _ _), by rw [hlv]; exact hmap,
          by rw [hca', hlv]; exact hcasz,
          fun q hq hq' => ?_, fun y hy => by rw [hst]; exact hstop y hy,
          fun i h1 h2 => by simp only [hca'] at h1 ⊢; exact hca i h1 h2⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hin q hq hq'
        · simp only [List.mem_singleton] at hq; subst hq
          obtain ⟨why, hw⟩ := hfx; exact (hq' why hw).elim
      · have hn : ∀ why, x.2 ≠ .fault why := fun why h => hfx ⟨why, h⟩
        obtain ⟨pc, hlv, hca', _, e0, hst, hss, hst0⟩ := hnf hn
        have hlen_y : acc.live.size = ys.length := by
          have := congrArg List.length hmap; simpa using this
        refine ⟨ys ++ [x], hsub.append (List.Sublist.refl _), ?_,
          by rw [hca', hlv]; simp [hcasz], fun q hq hq' => ?_, fun y hy => ?_, fun i h1 h2 => ?_⟩
        · rw [hlv]; simp [hmap]
        · rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (hin q hq hq')
          · exact List.mem_append_right _ hq
        · rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨e1, he1, hss1⟩ := hstop y hy
            exact ⟨e0, hst, by rw [hst0 e1 he1]; exact hss1⟩
          · simp only [List.mem_singleton] at hy; subst hy; exact ⟨e0, hst, hss⟩
        · simp only [hca', Array.size_push] at h1 ⊢
          by_cases hilt : i < acc.collArgs.size
          · rw [Array.getElem_push_lt hilt, List.getElem_append_left (by omega)]
            exact hca i hilt (by omega)
          · have hi_eq : i = acc.collArgs.size := by omega
            subst hi_eq
            rw [Array.getElem_push_eq, List.getElem_append_right (by omega)]
            have hidx0 : acc.collArgs.size - ys.length = 0 := by omega
            simp only [hidx0, List.getElem_cons_zero]
            cases x.2 <;> simp
    · intro i hi V mf hc
      by_cases hfx : ∃ why, x.2 = .fault why
      · obtain ⟨hlv, -, -⟩ := hf hfx
        have hi' : i < acc.live.size := by rw [← hlv]; exact hi
        have := hl1.2 i hi' V mf (hc.mono hs)
        simp only [hlv]
        exact this
      · obtain ⟨pc, hlv, -, hpc, -, -, -, -⟩ := hnf fun why h => hfx ⟨why, h⟩
        simp only [hlv, Array.size_push] at hi ⊢
        rw [Array.getElem_push]
        split
        · exact hl1.2 i (by assumption) V mf (hc.mono hs)
        · exact hpc V m0 mf hc
  · refine ⟨fun q hq => by simp at hq, fun q hq => by simp at hq, fun q hq => by simp at hq,
      fun _ _ _ _ q hq => by simp at hq, ⟨[], List.Sublist.slnil, by simp, by simp, fun q hq => by simp at hq,
      fun y hy => by simp at hy, fun i h1 => by simp at h1⟩, fun i hi => by simp at hi⟩

theorem filterMap_full {α β : Type} {f : α → Option β} : ∀ (l : List α)
    (hl : (l.filterMap f).length = l.length) i (h : i < l.length),
      f l[i] = some ((l.filterMap f)[i]'(by rw [hl]; exact h))
  | [], _, i, h => by simp at h
  | x :: l, hl, i, h => by
    have hlen := List.length_filterMap_le f l
    cases hx : f x with
    | none =>
      rw [List.filterMap_cons_none hx] at hl; simp at hl; omega
    | some b =>
      have hl' : (l.filterMap f).length = l.length := by
        rw [List.filterMap_cons_some hx] at hl; simpa using hl
      cases i with
      | zero => simp [hx]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [filterMap_full l hl' i (by simp at h; omega)]
        simp [List.filterMap_cons_some hx]

theorem afilterMap_full {α β : Type} [Inhabited α] [Inhabited β] {f : α → Option β}
    {vs : Array α} (hs : (vs.filterMap f).size = vs.size) {i : Nat} (hi : i < vs.size) :
    f vs[i]! = some (vs.filterMap f)[i]! := by
  have hs' : (vs.toList.filterMap f).length = vs.toList.length := by
    rw [← Array.toList_filterMap, Array.length_toList, Array.length_toList]; exact hs
  have := filterMap_full vs.toList hs' i (by simpa using hi)
  rw [getElem!_pos vs i hi, getElem!_pos (vs.filterMap f) i (by omega)]
  rw [← Array.getElem_toList (h := hi), this]
  congr 1
  rw [← Array.getElem_toList]
  congr 1
  exact (Array.toList_filterMap).symm

/-- The conditions under which `chain` picks entry `i0`. -/
def Pick (V : Nat → PBV) (cs : Array Arg) (n i0 : Nat) : Prop :=
  i0 < n ∧ (i0 + 1 < n → holds V cs[i0]!) ∧ ∀ i < i0, ¬ holds V cs[i]!

theorem chain_case {cs : Array Arg} {vs : Array SV} {g : SV → Option Arg} {mk : Arg → SV}
    {w : Nat} {d d' : Dag} {c : Arg} (hg : ∀ v x, g v = some x → v = mk x)
    (hmk : ∀ V x y v, x.val V w = y.val V w → SVOK V (mk x) v → SVOK V (mk y) v)
    (hs : (vs.filterMap g).size = vs.size) (h : (chain w cs (vs.filterMap g)).run d = .ok (c, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs vs.size i0 →
      ∀ v, SVOK V vs[i0]! v → SVOK V (mk c) v := by
  by_cases h0 : vs.size = 0
  · have h0' : (vs.filterMap g).size - 1 = 0 := by omega
    unfold chain at h
    dsimp only at h
    rw [h0'] at h
    simp only [List.range_zero, List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ i0 hp => by have := hp.1; omega⟩
  obtain ⟨s1, v1⟩ := chain_val (by omega) h
  refine ⟨s1, fun V m0 mf hc i0 hp v hv => ?_⟩
  have hf := hg _ _ (afilterMap_full hs hp.1)
  rw [hf] at hv
  exact hmk V _ _ v (v1 V m0 mf hc i0 (by rw [hs]; exact hp.1)
    (fun h => hp.2.1 (by rw [← hs]; exact h)) hp.2.2).symm hv

mutual
theorem mergeSVAux_ok {cs : Array Arg} : ∀ (v0 : SV) {vs : Array SV} {d d' : Dag} {r : SV},
    (mergeSVAux cs v0 vs).run d = .ok (r, d') →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs vs.size i0 →
      ∀ v, SVOK V vs[i0]! v → SVOK V r v
  | .int w _, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨c, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine chain_case (mk := SV.int w) (fun v x e => ?_) (fun V x y v e hv => ?_)
        (by simpa using hs) h1
      · cases v <;> simp [intOf] at e
        obtain ⟨rfl, rfl⟩ := e; rfl
      · simp only [SVOK] at hv ⊢; rw [hv, e]
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .flt k _, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨c, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine chain_case (mk := SV.flt k) (fun v x e => ?_) (fun V x y v e hv => ?_)
        (by simpa using hs) h1
      · cases v <;> simp [fltOf] at e
        obtain ⟨h1, rfl⟩ := e
        rename_i k' _
        have : k' = k := by
          cases k' <;> cases k <;> first | rfl | exact absurd h1 (by decide)
        rw [this]
      · simp only [SVOK] at hv ⊢; rw [hv, e]
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .ptr as al _, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨c, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      refine chain_case (mk := SV.ptr as al) (fun v x e => ?_) (fun V x y v e hv => ?_)
        (by simpa using hs) h1
      · cases v <;> simp [ptrOf] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e; rfl
      · simp only [SVOK] at hv ⊢; rw [hv, e]
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .vec es0, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨res, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      have hs' : (vs.filterMap (vecOf es0.length)).size = vs.size := by simpa using hs
      obtain ⟨s1, v1⟩ := mergeSVList_ok es0 h1
      refine ⟨s1, fun V m0 mf hc i0 hp v hv => ?_⟩
      have hf := afilterMap_full hs' hp.1
      cases hvi : vs[i0]! with
      | vec es =>
        rw [hvi] at hf hv
        simp only [vecOf] at hf
        split at hf
        · rename_i hlen
          simp only [Option.some.injEq] at hf
          have hlen' : es.length = es0.length := by simpa using hlen
          cases v with
          | vec vsC =>
            simp only [SVOK] at hv ⊢
            have hvlen : vsC.toList.length = es0.length := by rw [← SVsOK.length hv, hlen']
            refine v1 V m0 mf hc i0 ⟨by rw [hs']; exact hp.1,
              fun hlt => hp.2.1 (by rw [← hs']; exact hlt), hp.2.2⟩ vsC.toList hvlen ?_
            intro k h1' h2'
            rw [← hf, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact SVsOK.getElem hv k (by omega) h2'
          | _ => simp [SVOK] at hv
        · cases hf
      | _ => rw [hvi] at hf; simp [vecOf] at hf
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .agg fs0, vs, d, d', r, h => by
    unfold mergeSVAux at h; dsimp only at h
    split at h
    · rename_i hs
      obtain ⟨res, d2, h1, h2⟩ := DM.bind_ok h
      obtain ⟨rfl, rfl⟩ := DM.pure_ok h2
      have hs' : (vs.filterMap (aggOf fs0.length)).size = vs.size := by simpa using hs
      obtain ⟨s1, v1⟩ := mergeSVList_ok fs0 h1
      refine ⟨s1, fun V m0 mf hc i0 hp v hv => ?_⟩
      have hf := afilterMap_full hs' hp.1
      cases hvi : vs[i0]! with
      | agg fs =>
        rw [hvi] at hf hv
        simp only [aggOf] at hf
        split at hf
        · rename_i hlen
          simp only [Option.some.injEq] at hf
          have hlen' : fs.length = fs0.length := by simpa using hlen
          cases v with
          | agg vsC =>
            simp only [SVOK] at hv ⊢
            have hvlen : vsC.toList.length = fs0.length := by rw [← SVsOK.length hv, hlen']
            refine v1 V m0 mf hc i0 ⟨by rw [hs']; exact hp.1,
              fun hlt => hp.2.1 (by rw [← hs']; exact hlt), hp.2.2⟩ vsC.toList hvlen ?_
            intro k h1' h2'
            rw [← hf, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact SVsOK.getElem hv k (by omega) h2'
          | _ => simp [SVOK] at hv
        · cases hf
      | _ => rw [hvi] at hf; simp [aggOf] at hf
    · obtain ⟨rfl, rfl⟩ := DM.pure_ok h
      exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩
  | .unset, _, _, _, _, h => by
    unfold mergeSVAux at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ _ _ => trivial⟩

theorem mergeSVList_ok {cs : Array Arg} : ∀ (es0 : List SV) {idx : Nat} {ess : Array (List SV)}
    {d d' : Dag} {res : List SV},
    (mergeSVList cs es0 idx ess).run d = .ok (res, d') →
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs ess.size i0 →
      ∀ vsC : List Val, vsC.length = es0.length →
        (∀ k (h1 : k < es0.length) (h2 : k < vsC.length), SVOK V (ess[i0]!.getD (idx + k) .unset) vsC[k]) →
        SVsOK V res vsC
  | [], _, _, d, d', res, h => by
    unfold mergeSVList at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun _ _ _ _ _ _ vsC hlen _ => ?_⟩
    cases vsC with
    | nil => trivial
    | cons _ _ => simp at hlen
  | e :: rest, idx, ess, d, d', res, h => by
    unfold mergeSVList at h
    dsimp only at h
    have hsplit : ∃ v d1,
        (d.Sub d1 ∧ ∀ V m0 mf, d1.Cons V m0 mf → ∀ i0, Pick V cs ess.size i0 →
          ∀ vC, SVOK V (ess[i0]!.getD idx .unset) vC → SVOK V v vC) ∧
        (do let vs ← mergeSVList cs rest (idx + 1) ess; pure (v :: vs) : DM (List SV)).run d1 = .ok (res, d') := by
      cases hall : ((ess.map fun es => es.getD idx .unset).all (· == e)) with
      | true =>
        simp only [hall, ↓reduceIte, bind, pure_bind] at h
        refine ⟨e, d, ⟨Dag.Sub.refl _, fun V m0 mf _ i0 hp vC hvC => ?_⟩, h⟩
        rw [Array.all_eq_true] at hall
        have hi0 : i0 < (ess.map fun es => es.getD idx .unset).size := by simpa using hp.1
        have heq := SV.eq_of_beq (hall i0 hi0)
        simp only [Array.getElem_map] at heq
        rw [getElem!_pos ess i0 hp.1] at hvC
        rwa [heq] at hvC
      | false =>
        simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v, d1, h1, h2⟩ := DM.bind_ok h
        obtain ⟨s0, v0⟩ := mergeSVAux_ok e h1
        refine ⟨v, d1, ⟨s0, fun V m0 mf hc i0 hp vC hvC => ?_⟩, h2⟩
        refine v0 V m0 mf hc i0 ⟨by simpa using hp.1, fun h => hp.2.1 (by simpa using h), hp.2.2⟩ vC ?_
        rw [getElem!_pos _ i0 (by simpa using hp.1), Array.getElem_map, ← getElem!_pos ess i0 hp.1]
        exact hvC
    obtain ⟨v, d1, hv, h2⟩ := hsplit
    obtain ⟨vs, d2, h3, h4⟩ := DM.bind_ok h2
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
    obtain ⟨s2, v2⟩ := mergeSVList_ok rest h3
    refine ⟨hv.1.trans s2, fun V m0 mf hc i0 hp vsC hlen hall => ?_⟩
    cases vsC with
    | nil => simp at hlen
    | cons vC restC =>
      refine ⟨hv.2 V m0 mf (hc.mono s2) i0 hp vC ?_,
        v2 V m0 mf hc i0 hp restC (by simpa using hlen) fun k h1' h2' => ?_⟩
      · have := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simpa using this
      · have := hall (k + 1) (Nat.succ_lt_succ h1') (Nat.succ_lt_succ h2')
        rwa [show idx + (k + 1) = idx + 1 + k by omega] at this
end

/-- A merged register stands for what the picked path's does. -/
theorem mergeSV_ok {cs : Array Arg} {vs : Array SV} {d d' : Dag} {r : SV}
    (h : (mergeSV cs vs).run d = .ok (r, d')) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → ∀ i0, Pick V cs vs.size i0 →
      ∀ v, SVOK V vs[i0]! v → SVOK V r v := by
  unfold mergeSV at h
  dsimp only at h
  split at h
  · rename_i hall
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    refine ⟨Dag.Sub.refl _, fun V m0 mf _ i0 hp v hv => ?_⟩
    rw [Array.all_eq_true] at hall
    have := SV.eq_of_beq (hall i0 hp.1)
    rw [← this, ← getElem!_pos vs i0 hp.1]; exact hv
  · exact mergeSVAux_ok vs[0]! h

theorem wo_inner : ∀ (ls : List Loc) (order : Array Loc) (seen : Std.HashSet Loc),
    (∀ l ∈ seen, l ∈ order) →
    let r := ls.foldl (fun (os : Array Loc × Std.HashSet Loc) l =>
      if os.2.contains l then os else (os.1.push l, os.2.insert l)) (order, seen)
    (∀ l ∈ r.2, l ∈ r.1) ∧ (∀ l ∈ ls, l ∈ r.2) ∧ (∀ l ∈ order, l ∈ r.1) ∧ (∀ l ∈ seen, l ∈ r.2)
  | [], order, seen, h => ⟨h, by simp, fun _ h => h, fun _ h => h⟩
  | x :: ls, order, seen, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hx
      obtain ⟨a1, a2, a3, a4⟩ := wo_inner ls order seen h
      refine ⟨a1, fun l hl => ?_, a3, a4⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact a4 _ (Std.HashSet.mem_iff_contains.mpr hx)
      · exact a2 l hl
    · obtain ⟨a1, a2, a3, a4⟩ := wo_inner ls (order.push x) (seen.insert x) (fun l hl => by
        rcases Std.HashSet.mem_insert.mp hl with h' | h'
        · simp only [beq_iff_eq] at h'; subst h'; exact Array.mem_push_self
        · exact Array.mem_push.mpr (.inl (h l h')))
      refine ⟨a1, fun l hl => ?_, fun l hl => a3 l (Array.mem_push.mpr (.inl hl)),
        fun l hl => a4 l (Std.HashSet.mem_insert.mpr (.inr hl))⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact a4 _ (Std.HashSet.mem_insert.mpr (.inl (by simp)))
      · exact a2 l hl

theorem wo_outer : ∀ (ps : List (Path × Arg)) (order : Array Loc) (seen : Std.HashSet Loc),
    (∀ l ∈ seen, l ∈ order) →
    let r := ps.foldl (fun (os : Array Loc × Std.HashSet Loc) (pe : Path × Arg) =>
      pe.1.worder.toList.foldl (fun (os : Array Loc × Std.HashSet Loc) l =>
        if os.2.contains l then os else (os.1.push l, os.2.insert l)) os) (order, seen)
    (∀ l ∈ r.2, l ∈ r.1) ∧ (∀ pe ∈ ps, ∀ l ∈ pe.1.worder, l ∈ r.2) ∧ (∀ l ∈ seen, l ∈ r.2)
  | [], order, seen, h => ⟨h, by simp, fun _ h => h⟩
  | x :: ps, order, seen, h => by
    simp only [List.foldl_cons]
    obtain ⟨b1, b2, -, b4⟩ := wo_inner x.1.worder.toList order seen h
    obtain ⟨a1, a2, a3⟩ := wo_outer ps _ _ b1
    refine ⟨a1, fun pe hpe l hl => ?_, fun l hl => a3 l (b4 l hl)⟩
    rcases List.mem_cons.mp hpe with rfl | hpe
    · exact a3 l (b2 l (by simpa using hl))
    · exact a2 pe hpe l hl

theorem writeOrder_mem {live : Array (Path × Arg)} {pe : Path × Arg} (hpe : pe ∈ live) {l : Loc}
    (hl : l ∈ pe.1.worder) : l ∈ writeOrder live := by
  obtain ⟨a1, a2, -⟩ := wo_outer live.toList #[] {} (fun l h => by simp at h)
  exact a1 l (a2 pe (by simpa using hpe) l hl)

theorem aw_list {l : Loc} {Q : Arg → Prop} : ∀ (ws : List (Loc × Arg)) (sh : Std.HashMap Loc Arg),
    (∀ e ∈ ws, e.1 = l → Q e.2) →
    ((∃ e ∈ ws, e.1 = l) → ∃ a, (ws.foldl (fun sh (e : Loc × Arg) => sh.insert e.1 e.2) sh).get? l =
      some a ∧ Q a) ∧
    ((∀ e ∈ ws, e.1 ≠ l) → (ws.foldl (fun sh (e : Loc × Arg) => sh.insert e.1 e.2) sh).get? l =
      sh.get? l)
  | [], sh, _ => ⟨fun ⟨e, he, _⟩ => by simp at he, fun _ => rfl⟩
  | x :: ws, sh, hq => by
    simp only [List.foldl_cons]
    have ih := aw_list ws (sh.insert x.1 x.2) fun e he => hq e (.tail _ he)
    refine ⟨fun ⟨e, he, hel⟩ => ?_, fun hn => ?_⟩
    · by_cases hw : ∃ e ∈ ws, e.1 = l
      · exact ih.1 hw
      · have hx : x.1 = l := by
          rcases List.mem_cons.mp he with rfl | he
          · exact hel
          · exact (hw ⟨e, he, hel⟩).elim
        refine ⟨x.2, ?_, hq x (.head _) hx⟩
        rw [ih.2 fun e he h => hw ⟨e, he, h⟩, Std.HashMap.get?_insert]
        simp [hx]
    · rw [ih.2 fun e he => hn e (.tail _ he), Std.HashMap.get?_insert]
      have : ¬ x.1 = l := hn x (.head _)
      simp [this]

theorem applyWrites_get (shared : Std.HashMap Loc Arg) (ws : Array (Loc × Arg)) (l : Loc)
    (Q : Arg → Prop) (hQ : ∀ e ∈ ws, e.1 = l → Q e.2) :
    (ws.any (·.1 == l) = true → ∃ a, (applyWrites shared ws).get? l = some a ∧ Q a) ∧
    (ws.any (·.1 == l) = false → (applyWrites shared ws).get? l = shared.get? l) := by
  have := aw_list ws.toList shared fun e he => hQ e (by simpa using he)
  unfold applyWrites
  rw [← Array.foldl_toList]
  refine ⟨fun h => this.1 ?_, fun h => this.2 ?_⟩
  · obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp h
    exact ⟨ws[i], by simp, by simpa using he⟩
  · intro e he hel
    have : ws.any (·.1 == l) = true := Array.any_eq_true.mpr (by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨i, by simpa using hi, by simpa using hel⟩)
    rw [h] at this; cases this

/-- One merged write: the picked path's byte. -/
theorem write_entry (hinit : InitOK init tg m0) {live : Array (Path × Arg)} {l : Loc}
    {e : Loc × Arg} {d d' : Dag}
    (h : (do
      let vs ← live.toList.mapM fun (p, _) => p.byte shared init l
      pure (l, ← chain 8 (live.map (·.2)) vs.toArray) : DM (Loc × Arg)).run d = .ok (e, d')) :
    d.Sub d' ∧ e.1 = l ∧ (∀ i (hi : i < live.size), PView live[i].1 shared l = none → tg l = false) ∧
    ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      (e.2.val V 8).toNat = cb V m0 (PView live[i0]!.1 shared) l := by
  obtain ⟨vs, d2, h1, h2⟩ := DM.bind_ok h
  obtain ⟨c, d3, h3, h4⟩ := DM.bind_ok h2
  obtain ⟨rfl, rfl⟩ := DM.pure_ok h4
  obtain ⟨s1, hl, v1⟩ := DM.mapM_ok
    (fun (pe : Path × Arg) (a : Arg) (d : Dag) => (PView pe.1 shared l = none → tg l = false) ∧
      ∀ (V : Nat → PBV) (mf : Loc → UInt8), d.Cons V m0 mf →
      (a.val V 8).toNat = cb V m0 (PView pe.1 shared) l)
    (fun pe d a d' e => let r := byte_val' hinit e; ⟨r.1, r.2.1, r.2.2⟩)
    (fun _ _ _ _ hp hs => ⟨hp.1, fun V mf hc => hp.2 V mf (Dag.Cons.mono hs hc)⟩) _ _ _ _ h1
  simp only [Array.length_toList] at hl
  refine ⟨s1.trans (Dag.Sub.trans (by
      by_cases h0 : vs.toArray.size = 0
      · unfold chain at h3; dsimp only at h3
        rw [show vs.toArray.size - 1 = 0 by omega] at h3
        simp only [List.range_zero, List.foldlM_nil] at h3
        obtain ⟨rfl, rfl⟩ := DM.pure_ok h3; exact Dag.Sub.refl _
      · exact (chain_val (by omega) h3).1) (Dag.Sub.refl _)), rfl,
    fun i hi => by
      have := (v1 i (by omega) (by simpa using hi)).1
      rwa [Array.getElem_toList] at this, fun V mf hc i0 hp => ?_⟩
  have hsz : vs.toArray.size = live.size := by simp [hl]
  obtain ⟨s2, v2⟩ := chain_val (by rw [hsz]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hp.1) h3
  rw [v2 V m0 mf hc i0 (by rw [hsz]; exact hp.1) (fun h => hp.2.1 (by rw [← hsz]; exact h))
    (by simpa using hp.2.2)]
  have := (v1 i0 (by rw [hl]; exact hp.1) (by simpa using hp.1)).2 V mf (hc.mono s2)
  rw [getElem!_pos vs.toArray i0 (by rw [hsz]; exact hp.1), getElem!_pos live i0 hp.1]
  rw [Array.getElem_toList] at this
  simpa using this

theorem amap_get! {α β : Type} [Inhabited α] [Inhabited β] {f : α → β} {xs : Array α} {i : Nat}
    (hi : i < xs.size) : (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos (xs.map f) i (by simpa using hi), getElem!_pos xs i hi, Array.getElem_map]

theorem foldl_max_ge {live : List (Path × Arg)} : ∀ (m : Nat),
    (m ≤ live.foldl (fun m (pe : Path × Arg) => max m pe.1.th.steps) m) ∧
    ∀ e ∈ live, e.1.th.steps ≤ live.foldl (fun m (pe : Path × Arg) => max m pe.1.th.steps) m := by
  induction live with
  | nil => intro m; simp
  | cons x l ih =>
    intro m
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max m x.1.th.steps)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e he

theorem pempty_view (shared : Std.HashMap Loc Arg) (s : STh) :
    PView ({ th := s } : Path) shared = shared.get? := by
  funext l; simp [PView]

theorem view_notin {q : Path} {shared : Std.HashMap Loc Arg} {l : Loc} (hw : WInv q)
    (hl : l ∉ q.worder) : PView q shared l = shared.get? l := by
  have : q.writes.contains l = false := by
    cases h : q.writes.contains l
    · rfl
    · exact (hl ((hw l).mpr h)).elim
  simp only [PView, Std.HashMap.get?_eq_getElem?,
    Std.HashMap.getElem?_eq_none_of_contains_eq_false this]
  rfl

theorem pempty_winv (s : STh) : WInv ({ th := s } : Path) := by
  intro l; simp

/-- What a merged register is (`mapM` in `merge`). -/
def RegP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (r : Nat) (sv : SV) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ v, SVOK V (live[i0]!.1.th.regs.getD r .unset) v → SVOK V sv v

theorem regP_mono {live : Array (Path × Arg)} {r : Nat} {sv : SV} {d d' : Dag}
    (hp : RegP m0 live r sv d) (hs : d.Sub d') : RegP m0 live r sv d' :=
  fun V mf hc => hp V mf (hc.mono hs)

theorem regP_step {live : Array (Path × Arg)} {r : Nat} {sv : SV} {d d' : Dag}
    (e : (mergeSV (live.map fun x => x.snd) (live.map fun x => x.fst.th.regs.getD r SV.unset)).run d
      = .ok (sv, d')) : d.Sub d' ∧ RegP m0 live r sv d' := by
  obtain ⟨s, v⟩ := mergeSV_ok e
  refine ⟨s, fun V mf hc i0 hp w hw => v V m0 mf hc i0 (by simpa using hp) w ?_⟩
  rw [amap_get! hp.1]; exact hw

/-- What a merged write is (`mapM` in `merge`). -/
def WrP (m0 : Loc → UInt8) (tg : Loc → Bool) (shared : Std.HashMap Loc Arg)
    (live : Array (Path × Arg)) (l : Loc) (e : Loc × Arg) (d : Dag) : Prop :=
  e.1 = l ∧ (∀ i (hi : i < live.size), PView live[i].1 shared l = none → tg l = false) ∧
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    (e.2.val V 8).toNat = cb V m0 (PView live[i0]!.1 shared) l

theorem wrP_mono {live : Array (Path × Arg)} {l : Loc} {e : Loc × Arg} {d d' : Dag}
    (hp : WrP m0 tg shared live l e d) (hs : d.Sub d') : WrP m0 tg shared live l e d' :=
  ⟨hp.1, hp.2.1, fun V mf hc => hp.2.2 V mf (hc.mono hs)⟩

/-- The merged per-byte guards (`wcond` or `rcond`) match the picked path's guards on every byte in `ls`. -/
theorem cond_fold_ok {live : Array (Path × Arg)} (getC : Path → Std.HashMap Loc Arg) :
    ∀ (ls : List Loc) (wc0 wc : Std.HashMap Loc Arg) (d d' : Dag),
    (ls.foldlM (fun (wc : Std.HashMap Loc Arg) l => do
        let wcs := live.map fun (pe : Path × Arg) => (getC pe.1).getD l (Arg.imm 0)
        let g ← if wcs.all (· == Arg.imm 1) then pure (Arg.imm 1)
                else chain 1 (live.map fun (pe : Path × Arg) => pe.2) wcs
        pure (wc.insert l g)) wc0).run d = .ok (wc, d') →
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      (∀ l ∈ ls, holds V (wc.getD l (.imm 0)) ↔ holds V ((getC live[i0]!.1).getD l (.imm 0))) ∧
      (∀ l, l ∉ ls → wc.get? l = wc0.get? l)
  | [], wc0, wc, d, d', h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => ⟨fun _ hl => by simp at hl, fun _ _ => rfl⟩⟩
  | l :: ls, wc0, wc, d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨wc1, d1, h1, h2⟩ := DM.bind_ok h
    have hgv : ∃ g, wc1 = wc0.insert l g ∧ d.Sub d1 ∧
        ∀ V mf, d1.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
          (holds V g ↔ holds V ((getC live[i0]!.1).getD l (.imm 0))) := by
      split at h1
      · rename_i hall
        obtain ⟨g, d2, hg, hpure⟩ := DM.bind_ok h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hg
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
        refine ⟨Arg.imm 1, rfl, Dag.Sub.refl _, fun V mf _ i0 hpick => ?_⟩
        rw [Array.all_eq_true] at hall
        have h1' := hall i0 (by simpa using hpick.1)
        simp only [Array.getElem_map, beq_iff_eq] at h1'
        rw [getElem!_pos live i0 hpick.1, h1']
      · obtain ⟨g, d2, hg, hpure⟩ := DM.bind_ok h1
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
        by_cases h0 : live.size = 0
        · have h0' : (live.map fun (pe : Path × Arg) => (getC pe.1).getD l (Arg.imm 0)).size - 1 = 0 := by
            simp [h0]
          unfold chain at hg; dsimp only at hg; rw [h0'] at hg
          simp only [List.range_zero, List.foldlM_nil] at hg
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hg
          exact ⟨_, rfl, Dag.Sub.refl _, fun _ _ _ i0 hp => by have := hp.1; omega⟩
        · obtain ⟨sc, vc⟩ := chain_val (by simp; omega) hg
          refine ⟨g, rfl, sc, fun V mf hc i0 hpick => ?_⟩
          have := vc V m0 mf hc i0 (by simp; exact hpick.1) (by simpa using hpick.2.1)
            (by simpa using hpick.2.2)
          rw [amap_get! hpick.1] at this
          simp only [holds, this]
    obtain ⟨g, rfl, s1, v1⟩ := hgv
    obtain ⟨s2, v2⟩ := cond_fold_ok getC ls (wc0.insert l g) wc d1 d' h2
    refine ⟨s1.trans s2, fun V mf hc i0 hpick => ?_⟩
    obtain ⟨hin, hout⟩ := v2 V mf hc i0 hpick
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩
    · by_cases hmem : l' ∈ ls
      · exact hin l' hmem
      · have el : l' = l := by
          rcases List.mem_cons.mp hl' with rfl | h'
          · rfl
          · exact (hmem h').elim
        subst el
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hout l' hmem]
        simp only [Std.HashMap.get?_insert, beq_self_eq_true, ite_true, Option.getD_some]
        exact v1 V mf (hc.mono s2) i0 hpick
    · have hne : l' ≠ l := fun e => hl' (e ▸ List.mem_cons_self)
      have hnin : l' ∉ ls := fun h' => hl' (List.mem_cons_of_mem _ h')
      rw [hout l' hnin, Std.HashMap.get?_insert, show (l == l') = false by
        simp only [beq_eq_false_iff_ne]; exact fun e => hne e.symm]
      rfl

private theorem pk_inner : ∀ (ls : List (Nat × Arg)) (ks : Array Nat) (seen : Std.HashSet Nat),
    (∀ k ∈ seen, k ∈ ks) →
    let r := ls.foldl (fun (os : Array Nat × Std.HashSet Nat) (kv : Nat × Arg) =>
      if os.2.contains kv.1 then os else (os.1.push kv.1, os.2.insert kv.1)) (ks, seen)
    (∀ k ∈ r.2, k ∈ r.1) ∧ (∀ kv ∈ ls, kv.1 ∈ r.2) ∧ (∀ k ∈ ks, k ∈ r.1) ∧ (∀ k ∈ seen, k ∈ r.2)
  | [], ks, seen, h => ⟨h, by simp, fun _ h => h, fun _ h => h⟩
  | kv :: ls, ks, seen, h => by
    simp only [List.foldl_cons]
    split
    · rename_i hx
      obtain ⟨a1, a2, a3, a4⟩ := pk_inner ls ks seen h
      refine ⟨a1, fun kv' hkv => ?_, a3, a4⟩
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact a4 _ (Std.HashSet.mem_iff_contains.mpr hx)
      · exact a2 kv' hkv
    · obtain ⟨a1, a2, a3, a4⟩ := pk_inner ls (ks.push kv.1) (seen.insert kv.1) (fun k hk => by
        rcases Std.HashSet.mem_insert.mp hk with h' | h'
        · simp only [beq_iff_eq] at h'; subst h'; exact Array.mem_push_self
        · exact Array.mem_push.mpr (.inl (h k h')))
      refine ⟨a1, fun kv' hkv => ?_, fun k hk => a3 k (Array.mem_push.mpr (.inl hk)),
        fun k hk => a4 k (Std.HashSet.mem_insert.mpr (.inr hk))⟩
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact a4 _ (Std.HashSet.mem_insert.mpr (.inl (by simp)))
      · exact a2 kv' hkv

private theorem pk_outer (i : Nat) : ∀ (ps : List (Path × Arg)) (ks : Array Nat) (seen : Std.HashSet Nat),
    (∀ k ∈ seen, k ∈ ks) →
    let r := ps.foldl (fun (os : Array Nat × Std.HashSet Nat) (pe : Path × Arg) =>
      pe.1.th.priv.allocs[i]!.bytes.toList.foldl (fun (os : Array Nat × Std.HashSet Nat) (kv : Nat × Arg) =>
        if os.2.contains kv.1 then os else (os.1.push kv.1, os.2.insert kv.1)) os) (ks, seen)
    (∀ k ∈ r.2, k ∈ r.1) ∧ (∀ pe ∈ ps, ∀ kv ∈ pe.1.th.priv.allocs[i]!.bytes.toList, kv.1 ∈ r.2) ∧
    (∀ k ∈ seen, k ∈ r.2)
  | [], ks, seen, h => ⟨h, by simp, fun _ h => h⟩
  | x :: ps, ks, seen, h => by
    simp only [List.foldl_cons]
    obtain ⟨b1, b2, -, b4⟩ := pk_inner x.1.th.priv.allocs[i]!.bytes.toList ks seen h
    obtain ⟨a1, a2, a3⟩ := pk_outer i ps _ _ b1
    refine ⟨a1, fun pe hpe kv hkv => ?_, fun k hk => a3 k (b4 k hk)⟩
    rcases List.mem_cons.mp hpe with rfl | hpe
    · exact a3 _ (b2 kv hkv)
    · exact a2 pe hpe kv hkv

private theorem privBytes_fold_ok {live : Array (Path × Arg)} {i : Nat} :
    ∀ (ks : List Nat) (m0m m : Std.HashMap Nat Arg) (d d' : Dag),
    (ks.foldlM (fun (m : Std.HashMap Nat Arg) k => do
        let vs := live.map fun (pe : Path × Arg) => pe.1.th.priv.allocs[i]!.bytes.getD k (.imm 0)
        let v ← chain 8 (live.map fun (pe : Path × Arg) => pe.2) vs
        pure (m.insert k v)) m0m).run d = .ok (m, d') →
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      (∀ k ∈ ks, (m.getD k (.imm 0)).val V 8 = (live[i0]!.1.th.priv.allocs[i]!.bytes.getD k (.imm 0)).val V 8) ∧
      (∀ k, k ∉ ks → m.get? k = m0m.get? k)
  | [], m0m, m, d, d', h => by
    simp only [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => ⟨fun _ hk => by simp at hk, fun _ _ => rfl⟩⟩
  | k :: ks, m0m, m, d, d', h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨m1, d1, h1, h2⟩ := DM.bind_ok h
    obtain ⟨v, d2, hv, hpure⟩ := DM.bind_ok h1
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    have hcv : d.Sub d1 ∧ ∀ V mf, d1.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
        v.val V 8 = (live[i0]!.1.th.priv.allocs[i]!.bytes.getD k (.imm 0)).val V 8 := by
      by_cases h0 : live.size = 0
      · have h0' : (live.map fun (p, _) => p.th.priv.allocs[i]!.bytes.getD k (.imm 0)).size - 1 = 0 := by simp [h0]
        unfold chain at hv; dsimp only at hv; rw [h0'] at hv
        simp only [List.range_zero, List.foldlM_nil] at hv
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hv
        exact ⟨Dag.Sub.refl _, fun _ _ _ i0 hp => by have := hp.1; omega⟩
      · obtain ⟨sc, vc⟩ := chain_val (by simp; omega) hv
        refine ⟨sc, fun V mf hc i0 hpick => ?_⟩
        have := vc V m0 mf hc i0 (by simp; exact hpick.1) (by simpa using hpick.2.1) (by simpa using hpick.2.2)
        rw [amap_get! hpick.1] at this
        exact this
    obtain ⟨s2, v2⟩ := privBytes_fold_ok ks (m0m.insert k v) m d1 d' h2
    refine ⟨hcv.1.trans s2, fun V mf hc i0 hpick => ?_⟩
    obtain ⟨hin, hout⟩ := v2 V mf hc i0 hpick
    refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
    · by_cases hmem : k' ∈ ks
      · exact hin k' hmem
      · have ek : k' = k := by
          rcases List.mem_cons.mp hk' with rfl | h'
          · rfl
          · exact (hmem h').elim
        subst ek
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hout k' hmem]
        simp only [Std.HashMap.get?_insert, beq_self_eq_true, ite_true, Option.getD_some]
        exact hcv.2 V mf (hc.mono s2) i0 hpick
    · have hne : k' ≠ k := fun e => hk' (e ▸ List.mem_cons_self)
      have hnin : k' ∉ ks := fun h' => hk' (List.mem_cons_of_mem _ h')
      rw [hout k' hnin, Std.HashMap.get?_insert, beq_false_of_ne (fun e => hne e.symm)]
      rfl

private def AllocP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (i : Nat) (sa : SAlloc) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ a : Sem.Alloc, AllocOK V live[i0]!.1.th.priv.allocs[i]! a → AllocOK V sa a

private theorem allocP_mono {live : Array (Path × Arg)} {i : Nat} {sa : SAlloc} {d d' : Dag}
    (hp : AllocP m0 live i sa d) (hs : d.Sub d') : AllocP m0 live i sa d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private theorem allocP_step {live : Array (Path × Arg)} {i : Nat} {d d' : Dag} {sa : SAlloc}
    (e : (mergeAlloc (live.map (·.2)) live i).run d = .ok (sa, d')) :
    d.Sub d' ∧ AllocP m0 live i sa d' := by
  unfold mergeAlloc at e
  dsimp only at e
  split at e
  rotate_left; · exact (DM.throw_ok (DM.bind_ok e).choose_spec.choose_spec.1).elim
  rename_i hasz
  obtain ⟨bytes, d1', hbytes, hpure'⟩ := DM.bind_ok e
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure'
  have hasz' : ∀ j (hj : j < live.size),
      live[j].1.th.priv.allocs[i]!.size = live[0]!.1.th.priv.allocs[i]!.size ∧
      live[j].1.th.priv.allocs[i]!.live = live[0]!.1.th.priv.allocs[i]!.live := by
    rw [Array.all_eq_true] at hasz
    intro j hj
    have h' := hasz j hj
    simpa [Bool.and_eq_true, beq_iff_eq] using h'
  obtain ⟨sb, vb⟩ := privBytes_fold_ok (m0 := m0) (live := live) (i := i) _ {} _ _ _ hbytes
  refine ⟨sb, fun V mf hc i0 hpick a ha => ?_⟩
  obtain ⟨hin, hout⟩ := vb V mf hc i0 hpick
  obtain ⟨hszeq, hlveq⟩ := hasz' i0 hpick.1
  rw [← getElem!_pos live i0 hpick.1] at hszeq hlveq
  refine ⟨ha.1, ha.2.1, hszeq ▸ ha.2.2.1, hlveq ▸ ha.2.2.2.1, fun j hj => ?_⟩
  have hj' : j < live[i0]!.1.th.priv.allocs[i]!.size := by dsimp only at hj; omega
  obtain ⟨hdat, hst1, hst2⟩ := ha.2.2.2.2 j hj'
  refine ⟨?_, hst1, hst2⟩
  rw [hdat]
  by_cases hk : j ∈ (live.toList.foldl (fun (os : Array Nat × Std.HashSet Nat) (p : Path × Arg) =>
      p.1.th.priv.allocs[i]!.bytes.toList.foldl (fun (os : Array Nat × Std.HashSet Nat) (kv : Nat × Arg) =>
        if os.2.contains kv.1 then os else (os.1.push kv.1, os.2.insert kv.1)) os) (#[], {})).1.toList
  · rw [hin j hk]
  · have hnone_m : bytes.get? j = none := by
      rw [hout j hk]; simp
    have hnone_p : live[i0]!.1.th.priv.allocs[i]!.bytes.get? j = none := by
      cases hgp : live[i0]!.1.th.priv.allocs[i]!.bytes.get? j with
      | none => rfl
      | some v =>
        exfalso; apply hk
        obtain ⟨o1, o2, -⟩ := pk_outer i live.toList #[] {} (fun _ h => by simp at h)
        have hmem_l : live[i0]! ∈ live.toList := by
          rw [getElem!_pos live i0 hpick.1]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpick.1)
        have hmem_kv : (j, v) ∈ live[i0]!.1.th.priv.allocs[i]!.bytes.toList := by
          rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, ← Std.HashMap.get?_eq_getElem?]; exact hgp
        exact Array.mem_toList_iff.mpr (o1 j (o2 _ hmem_l (j, v) hmem_kv))
    simp [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hnone_m, hnone_p]

/-- Merging `SPriv` across live paths at a barrier preserves `PrivOK`. -/
theorem mergePriv_ok {live : Array (Path × Arg)} {sp : SPriv} {d d' : Dag}
    (h : (mergePriv (live.map (·.2)) live).run d = .ok (sp, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      ∀ pm, PrivOK V live[i0]!.1.th.priv pm → PrivOK V sp pm := by
  unfold mergePriv at h
  dsimp only at h
  split at h
  · rename_i h1
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    have hs1 : live.size = 1 := by simpa using h1
    refine ⟨Dag.Sub.refl _, fun V mf _ i0 hpick pm hpm => ?_⟩
    have hi0 : i0 = 0 := by have := hpick.1; omega
    subst hi0; exact hpm
  · split at h
    rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    rename_i hshape
    obtain ⟨allocs, d1, hallocs, hpure⟩ := DM.bind_ok h
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    have hshape' : ∀ i (hi : i < live.size),
        live[i].1.th.priv.base = live[0]!.1.th.priv.base ∧
        live[i].1.th.priv.allocs.size = live[0]!.1.th.priv.allocs.size := by
      rw [Array.all_eq_true] at hshape
      intro i hi
      have h' := hshape i hi
      simpa [Bool.and_eq_true, beq_iff_eq] using h'
    obtain ⟨s1, hlen, valloc⟩ := DM.mapM_ok (AllocP m0 live)
      (fun _ _ _ _ e => allocP_step e) (fun _ _ _ _ hp hs => allocP_mono hp hs) _ _ _ _ hallocs
    refine ⟨s1, fun V mf hc i0 hpick pm hpm => ?_⟩
    obtain ⟨hbase, hsz⟩ := hshape' i0 hpick.1
    rw [← getElem!_pos live i0 hpick.1] at hbase hsz
    refine ⟨hbase ▸ hpm.1, hbase ▸ hpm.2.1, by simp [hlen, ← hsz, hpm.2.2.1], fun i h1 h2 => ?_⟩
    have hi1 : i < allocs.length := by simpa using h1
    have hi2 : i < (List.range live[0]!.1.th.priv.allocs.size).length := by rw [← hlen]; exact hi1
    have hi_p : i < live[i0]!.1.th.priv.allocs.size := by rw [hsz]; simpa using hi2
    have hvi := valloc i hi1 hi2 V mf hc i0 hpick pm.mem.allocs[i]
      (by simp only [List.getElem_range]; rw [getElem!_pos _ i hi_p]; exact hpm.2.2.2 i hi_p h2)
    simpa [List.getElem_range] using hvi

private theorem stackOK_length {V : Nat → PBV} : ∀ {sfs : List SFrame} {fs : List Frame},
    StackOK V sfs fs → sfs.length = fs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (stackOK_length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem stackOK_getElem {V : Nat → PBV} : ∀ {sfs : List SFrame} {fs : List Frame},
    StackOK V sfs fs → ∀ i (h1 : i < sfs.length) (h2 : i < fs.length), FrameOK V sfs[i] fs[i]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, h, 0, _, _ => h.1
  | _ :: _, _ :: _, h, i + 1, h1, h2 => stackOK_getElem h.2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

private theorem stackOK_of_getElem {V : Nat → PBV} : ∀ {sfs : List SFrame} {fs : List Frame},
    sfs.length = fs.length → (∀ i (h1 : i < sfs.length) (h2 : i < fs.length), FrameOK V sfs[i] fs[i]) →
    StackOK V sfs fs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hl, hall =>
    ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
      stackOK_of_getElem (Nat.succ.inj hl) fun i h1 h2 =>
        hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

private def FrameRegP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (fi r : Nat) (sv : SV) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ v, SVOK V (live[i0]!.1.th.stack[fi]!.regs.getD r .unset) v → SVOK V sv v

private theorem frameRegP_mono {live : Array (Path × Arg)} {fi r : Nat} {sv : SV} {d d' : Dag}
    (hp : FrameRegP m0 live fi r sv d) (hs : d.Sub d') : FrameRegP m0 live fi r sv d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private def FrameP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (fi : Nat) (sf : SFrame) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ f : Frame, FrameOK V live[i0]!.1.th.stack[fi]! f → FrameOK V sf f

private theorem frameP_mono {live : Array (Path × Arg)} {fi : Nat} {sf : SFrame} {d d' : Dag}
    (hp : FrameP m0 live fi sf d) (hs : d.Sub d') : FrameP m0 live fi sf d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private theorem frameP_step {live : Array (Path × Arg)} {fi : Nat} {d d' : Dag} {sf : SFrame}
    (e : (mergeFrame (live.map (·.2)) live fi).run d = .ok (sf, d')) :
    d.Sub d' ∧ FrameP m0 live fi sf d' := by
  unfold mergeFrame at e
  dsimp only at e
  split at e
  rotate_left; · exact (DM.throw_ok (DM.bind_ok e).choose_spec.choose_spec.1).elim
  rename_i hfsh
  obtain ⟨regs, d1', hregs, hpure'⟩ := DM.bind_ok e
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure'
  have hfsh' : ∀ j (hj : j < live.size),
      live[j].1.th.stack[fi]!.fn = live[0]!.1.th.stack[fi]!.fn ∧
      live[j].1.th.stack[fi]!.pc = live[0]!.1.th.stack[fi]!.pc ∧
      live[j].1.th.stack[fi]!.rdst = live[0]!.1.th.stack[fi]!.rdst ∧
      live[j].1.th.stack[fi]!.allocs = live[0]!.1.th.stack[fi]!.allocs ∧
      live[j].1.th.stack[fi]!.regs.size = live[0]!.1.th.stack[fi]!.regs.size := by
    rw [Array.all_eq_true] at hfsh
    intro j hj
    have h' := hfsh j hj
    simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using h'
  obtain ⟨sr, hrl, vr⟩ := DM.mapM_ok (FrameRegP m0 live fi)
    (fun r d sv d' e' => by
      obtain ⟨s', v'⟩ := mergeSV_ok e'
      refine ⟨s', fun V mf hc i0 hpick v hv => v' V m0 mf hc i0 (by simpa using hpick) v ?_⟩
      rw [amap_get! hpick.1]; exact hv)
    (fun _ _ _ _ hp hs => frameRegP_mono hp hs) _ _ _ _ hregs
  refine ⟨sr, fun V mf hc i0 hpick f hf => ?_⟩
  obtain ⟨hfn, hpc, hrd, hall, hrsz⟩ := hfsh' i0 hpick.1
  rw [← getElem!_pos live i0 hpick.1] at hfn hpc hrd hall hrsz
  refine ⟨hfn ▸ hf.fn, hpc ▸ hf.pc, ⟨by rw [List.size_toArray, hrl, List.length_range, ← hrsz, hf.regs.1], fun j h1 h2 => ?_⟩,
    hall ▸ hf.allocs, hrd ▸ hf.rdst⟩
  have hj1 : j < regs.length := by simpa using h1
  have hj2 : j < (List.range live[0]!.1.th.stack[fi]!.regs.size).length := by rw [← hrl]; exact hj1
  have hvr := vr j hj1 hj2 V mf hc i0 hpick f.regs[j]
  simp only [List.getElem_range] at hvr
  simp only [List.getElem_toArray]
  apply hvr
  have hjp : j < live[i0]!.1.th.stack[fi]!.regs.size := by rw [hf.regs.1]; exact h2
  simp only [Array.getD, hjp, dite_true]
  exact hf.regs.2 j hjp h2

/-- Merging call stacks across live paths at a barrier preserves `StackOK`. -/
theorem mergeStack_ok {live : Array (Path × Arg)} {stk : List SFrame} {d d' : Dag}
    (h : (mergeStack (live.map (·.2)) live).run d = .ok (stk, d')) :
    d.Sub d' ∧ ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      ∀ fs, StackOK V live[i0]!.1.th.stack fs → StackOK V stk fs := by
  unfold mergeStack at h
  dsimp only at h
  split at h
  · rename_i h1
    obtain ⟨rfl, rfl⟩ := DM.pure_ok h
    have hs1 : live.size = 1 := by simpa using h1
    refine ⟨Dag.Sub.refl _, fun V mf _ i0 hpick fs hfs => ?_⟩
    have hi0 : i0 = 0 := by have := hpick.1; omega
    subst hi0; exact hfs
  · split at h
    rotate_left; · exact (DM.throw_ok (DM.bind_ok h).choose_spec.choose_spec.1).elim
    rename_i hslen
    have hslen' : ∀ j (hj : j < live.size), live[j].1.th.stack.length = live[0]!.1.th.stack.length := by
      rw [Array.all_eq_true] at hslen
      intro j hj; simpa [beq_iff_eq] using hslen j hj
    obtain ⟨s1, hlen, vfr⟩ := DM.mapM_ok (FrameP m0 live)
      (fun _ _ _ _ e => frameP_step e) (fun _ _ _ _ hp hs => frameP_mono hp hs) _ _ _ _ h
    refine ⟨s1, fun V mf hc i0 hpick fs hfs => ?_⟩
    have hli0 := hslen' i0 hpick.1
    rw [← getElem!_pos live i0 hpick.1] at hli0
    have hfslen : stk.length = fs.length := by
      rw [hlen, List.length_range, ← hli0, stackOK_length hfs]
    refine stackOK_of_getElem hfslen fun fi h1 h2 => ?_
    have hfi2 : fi < (List.range live[0]!.1.th.stack.length).length := by rw [← hlen]; exact h1
    have hfip : fi < live[i0]!.1.th.stack.length := by rw [hli0]; simpa using hfi2
    have hv := vfr fi h1 hfi2 V mf hc i0 hpick fs[fi]
      (by simp only [List.getElem_range]; rw [getElem!_pos _ fi hfip]; exact stackOK_getElem hfs fi hfip h2)
    simpa [List.getElem_range] using hv

private def CollArgP (m0 : Loc → UInt8) (live : Array (Path × Arg)) (collArgs : Array (Array SV))
    (k : Nat) (sv : SV) (d : Dag) : Prop :=
  ∀ V mf, d.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
    ∀ v, SVOK V (collArgs[i0]!.getD k .unset) v → SVOK V sv v

private theorem collArgP_mono {live : Array (Path × Arg)} {collArgs : Array (Array SV)}
    {k : Nat} {sv : SV} {d d' : Dag}
    (hp : CollArgP m0 live collArgs k sv d) (hs : d.Sub d') : CollArgP m0 live collArgs k sv d' :=
  fun V mf hc => hp V mf (hc.mono hs)

private theorem mergeCollArgs_ok {live : Array (Path × Arg)} {collArgs : Array (Array SV)}
    (hcasz : collArgs.size = live.size) {n : Nat} {margs : List SV} {d d' : Dag}
    (h : ((List.range n).mapM fun k =>
        mergeSV (live.map (·.2)) (collArgs.map fun xs => xs.getD k .unset)).run d = .ok (margs, d')) :
    d.Sub d' ∧ margs.length = n ∧
    ∀ V mf, d'.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
      ∀ (a3 : Array SV) (argsC : Array Val), collArgs[i0]! = a3 → a3.size = n →
        SVsOK V a3.toList argsC.toList → SVsOK V margs.toArray.toList argsC.toList := by
  obtain ⟨s, hlen, vm⟩ := DM.mapM_ok (CollArgP m0 live collArgs)
    (fun k dd sv dd' e => by
      obtain ⟨sm, v⟩ := mergeSV_ok e
      refine ⟨sm, fun V mf hc i0 hp w hw => ?_⟩
      refine v V m0 mf hc i0 ⟨by rw [Array.size_map, hcasz]; exact hp.1,
        fun hlt => hp.2.1 (by rw [Array.size_map, hcasz] at hlt; exact hlt), hp.2.2⟩ w ?_
      rw [amap_get! (by rw [hcasz]; exact hp.1)]; exact hw)
    (fun _ _ _ _ hp hs => collArgP_mono hp hs) _ _ _ _ h
  simp only [List.length_range] at hlen
  refine ⟨s, hlen, fun V mf hc i0 hp a3 argsC hca3 ha3sz hargsC => ?_⟩
  have hlenC : margs.toArray.toList.length = argsC.toList.length := by
    have htl : margs.toArray.toList = margs := rfl
    rw [htl, hlen, ← ha3sz, ← Array.length_toList, SVsOK.length hargsC]
  refine svsOK_of_getElem hlenC fun k hk1 hk2 => ?_
  have hk1' : k < margs.length := by simpa using hk1
  have hk2' : k < (List.range n).length := by simp; omega
  have hk_a3 : k < a3.size := by omega
  have hvk := vm k hk1' hk2' V mf hc i0 hp argsC.toList[k]
  simp only [List.getElem_range] at hvk
  simp only [List.getElem_toArray]
  apply hvk
  rw [hca3, Array.getD, dif_pos hk_a3]
  exact SVsOK.getElem hargsC k (by simpa using hk_a3) hk2

/-- Every non-empty condition array has an index selected by `chain`. -/
theorem exists_pick (V : Nat → PBV) (cs : Array Arg) :
    ∀ {n : Nat}, 0 < n → ∃ i0, Pick V cs n i0 := by
  suffices ∀ m k, 0 < m → (∀ i < k, ¬ holds V cs[i]!) → ∃ i0, k ≤ i0 ∧ Pick V cs (k + m) i0 by
    intro n hn
    obtain ⟨i0, _, hp⟩ := this n 0 hn (fun _ h => by omega)
    rw [Nat.zero_add] at hp
    exact ⟨i0, hp⟩
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro k _ hprev
    cases m with
    | zero => exact ⟨k, Nat.le_refl _, ⟨by omega, fun h => by omega, hprev⟩⟩
    | succ m' =>
      by_cases hk : holds V cs[k]!
      · exact ⟨k, Nat.le_refl _, ⟨by omega, fun _ => hk, hprev⟩⟩
      · obtain ⟨i0, hge, hi1, hi2, hi3⟩ := ih (k + 1) (by omega) fun i hi => by
          by_cases hlt : i < k
          · exact hprev i hlt
          · have : i = k := by omega
            subst this; exact hk
        exact ⟨i0, by omega, by omega, fun h => hi2 (by omega), hi3⟩

/-- Lookup specification for building a `Std.HashMap` from an association list `ws`. -/
theorem wmap_fold_spec : ∀ (ws : List (Loc × Arg)) (m : Std.HashMap Loc Arg) (l : Loc) (Q : Arg → Prop),
    (∀ e ∈ ws, e.1 = l → Q e.2) →
    ((∃ e ∈ ws, e.1 = l) → ∃ b, (ws.foldl (fun m (k, v) => m.insert k v) m).get? l = some b ∧ Q b) ∧
    ((∀ e ∈ ws, e.1 ≠ l) → (ws.foldl (fun m (k, v) => m.insert k v) m).get? l = m.get? l)
  | [], m, l, _, _ => ⟨fun ⟨_, h, _⟩ => by simp at h, fun _ => rfl⟩
  | (k, v) :: ws, m, l, Q, hQ => by
    have hQ' : ∀ e ∈ ws, e.1 = l → Q e.2 := fun e he => hQ e (List.mem_cons_of_mem _ he)
    obtain ⟨h1, h2⟩ := wmap_fold_spec ws (m.insert k v) l Q hQ'
    refine ⟨fun ⟨e, he, hel⟩ => ?_, fun hne => ?_⟩
    · by_cases hrest : ∃ e' ∈ ws, e'.1 = l
      · exact h1 hrest
      · have hne' : ∀ e' ∈ ws, e'.1 ≠ l := fun e' he' h => hrest ⟨e', he', h⟩
        rcases List.mem_cons.mp he with rfl | he'
        · have hkl : k = l := hel
          subst hkl
          refine ⟨v, ?_, hQ (k, v) List.mem_cons_self rfl⟩
          simp only [List.foldl_cons, h2 hne', Std.HashMap.get?_insert, beq_self_eq_true, ↓reduceIte]
        · exact (hne' e he' hel).elim
    · rw [List.foldl_cons, h2 (fun e he => hne e (List.mem_cons_of_mem _ he)),
          Std.HashMap.get?_insert, show (k == l) = false by
            simp only [beq_eq_false_iff_ne]; exact hne (k, v) List.mem_cons_self]
      rfl

/-- Merging thread states across live paths (at a barrier, collective, or diamond join). -/
theorem mergeTh_ok {endAt0 : PEnd} {live : Array (Path × Arg)} {d3 d4 : Dag} {thM : STh}
    (hthM : (mergeTh endAt0 (live.map (·.2)) live).run d3 = .ok (thM, d4)) :
    d3.Sub d4 ∧
    (endAt0 ≠ .done → (∀ why, endAt0 ≠ .fault why) →
      ∀ V mf, d4.Cons V m0 mf → ∀ i0, Pick V (live.map (·.2)) live.size i0 →
        ∀ th', GThOK V live[i0]!.1.th th' → GThOK V thM th') := by
  unfold mergeTh at hthM
  cases endAt0 with
  | done =>
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hthM
    exact ⟨Dag.Sub.refl _, fun h => (h rfl).elim⟩
  | fault why =>
    dsimp only at hthM
    split at hthM
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hthM).choose_spec.choose_spec.1).elim
    obtain ⟨regs, d4a, hregs, hthM⟩ := DM.bind_ok hthM
    obtain ⟨stk, d4b, hstk, hthM⟩ := DM.bind_ok hthM
    obtain ⟨priv, d4c, hpriv, hpure⟩ := DM.bind_ok hthM
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    obtain ⟨s4a, _, _⟩ := DM.mapM_ok (RegP m0 live) (fun r d sv d' e => regP_step e)
      (fun _ _ _ _ hp hs => regP_mono hp hs) _ _ _ _ hregs
    obtain ⟨s4b, _⟩ := mergeStack_ok (m0 := m0) hstk
    obtain ⟨s4c, _⟩ := mergePriv_ok (m0 := m0) hpriv
    exact ⟨s4a.trans (s4b.trans s4c), fun _ h => (h why rfl).elim⟩
  | barrier prio line pc | coll site prio coll args0 dst pc | join fn jpc depth =>
    dsimp only at hthM
    split at hthM
    rotate_left; · exact (DM.throw_ok (DM.bind_ok hthM).choose_spec.choose_spec.1).elim
    rename_i hstAll
    obtain ⟨regs, d4a, hregs, hthM⟩ := DM.bind_ok hthM
    obtain ⟨stk, d4b, hstk, hthM⟩ := DM.bind_ok hthM
    obtain ⟨priv, d4c, hpriv, hpure⟩ := DM.bind_ok hthM
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    obtain ⟨s4a, hrl, vr⟩ := DM.mapM_ok (RegP m0 live) (fun r d sv d' e => regP_step e)
      (fun _ _ _ _ hp hs => regP_mono hp hs) _ _ _ _ hregs
    obtain ⟨s4b, vstk⟩ := mergeStack_ok (m0 := m0) hstk
    obtain ⟨s4c, vpriv⟩ := mergePriv_ok (m0 := m0) hpriv
    have hstAll' : ∀ j (hj : j < live.size),
        live[j].1.th.fn = live[0]!.1.th.fn ∧
        live[j].1.th.pc = live[0]!.1.th.pc ∧
        live[j].1.th.rdst = live[0]!.1.th.rdst ∧
        live[j].1.th.allocs = live[0]!.1.th.allocs ∧
        live[j].1.th.depth = live[0]!.1.th.depth ∧
        live[j].1.th.regs.size = live[0]!.1.th.regs.size ∧
        live[j].1.th.lane = live[0]!.1.th.lane := by
      rw [Array.all_eq_true] at hstAll
      intro j hj
      have h' := hstAll j hj
      simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using h'
    refine ⟨s4a.trans (s4b.trans s4c), fun _ _ V mf hc4 i0 hpick th' hg' => ?_⟩
    obtain ⟨hfn, hpc, hrd, hall, hdp, hrsz, hlane⟩ := hstAll' i0 hpick.1
    rw [← getElem!_pos live i0 hpick.1] at hfn hpc hrd hall hdp hrsz hlane
    refine ⟨⟨hfn ▸ hg'.t.fn, hpc ▸ hg'.t.pc, ⟨by simp [hrl, ← hrsz, hg'.t.regs.1], fun j h1 h2 => ?_⟩,
      hall ▸ hg'.t.allocs, hrd ▸ hg'.t.rdst,
      vstk V mf (hc4.mono s4c) i0 hpick th'.t.stack hg'.t.stack,
      hdp ▸ hg'.t.depth, ?_, vpriv V mf hc4 i0 hpick th'.pm hg'.t.priv⟩,
      hg'.stage, hg'.spin, hg'.cap, hlane ▸ hg'.lane⟩
    · have hj : j < regs.length := by simpa using h1
      have hj' : j < (List.range live[0]!.1.th.regs.size).length := by rw [← hrl]; exact hj
      have := vr j hj hj' V mf (hc4.mono (s4b.trans s4c)) i0 hpick th'.t.regs[j]
      simp only [List.getElem_range] at this
      simp only [List.getElem_toArray]
      apply this
      have hjq : j < live[i0]!.1.th.regs.size := by rw [hg'.t.regs.1]; exact h2
      simp only [Array.getD, hjq, dite_true]
      exact hg'.t.regs.2 j hjq h2
    · refine Nat.le_trans hg'.t.steps ?_
      show live[i0]!.1.th.steps ≤ Array.foldl (fun m (x : Path × Arg) => max m x.1.th.steps) 0 live
      rw [← Array.foldl_toList, getElem!_pos live i0 hpick.1]
      exact (foldl_max_ge 0).2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hpick.1))

/-! ## Local diamond join merge (`tryMergeJoin`) -/

/-- Relative path condition: all conditions added to `q` after prefix length `nCond`. -/
def RelPC (V : Nat → PBV) (nCond : Nat) (q : Path) : Prop :=
  ∀ x ∈ q.conds.extract nCond q.conds.size, holds V x

theorem array_extract_append_right {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_append_right (by omega)]
    congr 1; omega

theorem relPC_iff_pc {V : Nat → PBV} {base q : Path}
    (hex : ∃ cs, q.conds = base.conds ++ cs) (hpb : PC V base) :
    RelPC V base.conds.size q ↔ PC V q := by
  obtain ⟨cs, hcs⟩ := hex
  simp only [RelPC, PC, hcs, array_extract_append_right]
  constructor
  · intro hr x hx
    rcases Array.mem_append.mp hx with h1 | h2
    · exact hpb x h1
    · exact hr x h2
  · intro hq x hx
    exact hq x (Array.mem_append_right _ hx)

theorem mergeJoinOne_ok {nCond : Nat} {acc acc' : JAcc} {pe : Path × PEnd} {d d' : Dag}
    (h : (mergeJoinOne nCond acc pe).run d = .ok (acc', d')) :
    d.Sub d' ∧
    (∀ o ∈ acc.obls, o ∈ acc'.obls) ∧
    (∀ l, l ∈ acc'.reads ↔ l ∈ pe.1.reads ∨ l ∈ acc.reads) ∧
    (∀ r ∈ acc.regions, r ∈ acc'.regions) ∧ (∀ r ∈ pe.1.regions, r ∈ acc'.regions) ∧
    (∀ V mf, d'.Cons V m0 mf → (∀ o ∈ acc'.obls, holds V o.1) → (∀ o ∈ acc.obls, holds V o.1) ∧
      (RelPC V nCond pe.1 → (∀ o ∈ pe.1.obls, holds V o.1) ∧ ∀ why, pe.2 ≠ .fault why)) ∧
    ((∃ why, pe.2 = .fault why) → acc'.live = acc.live) ∧
    ((∀ why, pe.2 ≠ .fault why) → ∃ pc, acc'.live = acc.live.push (pe.1, pc) ∧
      (∀ V m0 mf, d'.Cons V m0 mf → (holds V pc ↔ RelPC V nCond pe.1))) := by
  obtain ⟨q, e⟩ := pe
  unfold mergeJoinOne at h
  obtain ⟨pc, d2, h1, hA⟩ := DM.bind_ok h
  clear h
  obtain ⟨s1, v1⟩ := all_val (DM.dm_ok h1)
  obtain ⟨obls, d3, h2, hB⟩ := DM.bind_ok hA
  clear hA
  obtain ⟨s2, v2⟩ := DM.foldlM_ok (q.obls.toList) (fun xs (obls : Array (Arg × String)) d =>
      (∀ o ∈ acc.obls, o ∈ obls) ∧
      ∀ V mf, d.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
        (∀ o ∈ acc.obls, holds V o.1) ∧ (holds V pc → ∀ o ∈ xs, holds V o.1))
    (fun xs x rest b d b' d' _ hp e => by
      obtain ⟨a, d4, e1, e2⟩ := DM.bind_ok e
      obtain ⟨he, rfl⟩ := DM.pure_ok e2
      obtain ⟨s, v⟩ := imp_val (DM.dm_ok e1)
      subst he
      refine ⟨s, fun o ho => Array.mem_push.mpr (.inl (hp.1 o ho)), fun V mf hc ho => ?_⟩
      have := hp.2 V mf (hc.mono s) fun o h => ho o (Array.mem_push.mpr (.inl h))
      refine ⟨this.1, fun hpc o ho' => ?_⟩
      rcases List.mem_append.mp ho' with h' | h'
      · exact this.2 hpc o h'
      · simp only [List.mem_singleton] at h'
        subst h'
        exact (v V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl))) hpc)
    q.obls.toList [] acc.obls d2 obls d3 rfl
    ⟨fun _ h => h, fun V mf _ ho => ⟨ho, fun _ o h => by simp at h⟩⟩ h2
  have hobl_sub : ∀ o ∈ acc.obls, o ∈ obls := v2.1
  have hpcv : ∀ V m0 mf, d3.Cons V m0 mf → (holds V pc ↔ RelPC V nCond q) := fun V m0 mf hc => by
    rw [v1 V m0 mf (hc.mono s2)]
    simp only [RelPC, Array.mem_toList_iff]
  have hobl : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ obls, holds V o.1) →
      (∀ o ∈ acc.obls, holds V o.1) ∧ (RelPC V nCond q → ∀ o ∈ q.obls, holds V o.1) := by
    intro V mf hc ho
    have := v2.2 V mf hc ho
    refine ⟨this.1, fun hpc o h => this.2 ((hpcv V m0 mf hc).mpr hpc) o (by simpa using h)⟩
  have hrd : ∀ l, l ∈ q.reads.fold (·.insert ·) acc.reads ↔ l ∈ q.reads ∨ l ∈ acc.reads :=
    hs_fold_insert _ _
  by_cases hf : ∃ why, e = .fault why
  · obtain ⟨why, rfl⟩ := hf
    dsimp only at hB
    obtain ⟨n1, d4, h3, hC⟩ := DM.bind_ok hB
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hC
    obtain ⟨s3, v3⟩ := not1_val (DM.dm_ok h3)
    refine ⟨s1.trans (s2.trans s3), fun o ho => Array.mem_push.mpr (.inl (hobl_sub o ho)),
      hrd, fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun _ => rfl, fun hn => (hn why rfl).elim⟩
    have := hobl V mf (hc.mono s3) fun o h => ho o (Array.mem_push.mpr (.inl h))
    have hn := (v3 V m0 mf hc).mp (ho _ (Array.mem_push.mpr (.inr rfl)))
    exact ⟨this.1, fun hpc => (hn ((hpcv V m0 mf (hc.mono s3)).mpr hpc)).elim⟩
  · have hnf : ∀ why, e ≠ .fault why := fun why h => hf ⟨why, h⟩
    split at hB
    · exact (hnf _ rfl).elim
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hB
    refine ⟨s1.trans s2, hobl_sub, hrd,
      fun r h => Array.mem_append_left _ h, fun r h => Array.mem_append_right _ h,
      fun V mf hc ho => ?_, fun ⟨why, hw⟩ => (hnf why hw).elim,
      fun _ => ⟨pc, rfl, hpcv⟩⟩
    have := hobl V mf hc ho
    exact ⟨this.1, fun hpc => ⟨this.2 hpc, hnf⟩⟩

/-- Invariant gathered while folding `mergeJoinOne` over diamond arm paths. -/
def JInv (m0 : Loc → UInt8) (nCond : Nat) (acc0 : JAcc) (xs : List (Path × PEnd)) (acc : JAcc) (d : Dag) : Prop :=
  (∀ o ∈ acc0.obls, o ∈ acc.obls) ∧
  (∀ l ∈ acc0.reads, l ∈ acc.reads) ∧ (∀ q ∈ xs, ∀ l ∈ q.1.reads, l ∈ acc.reads) ∧
  (∀ r ∈ acc0.regions, r ∈ acc.regions) ∧ (∀ q ∈ xs, ∀ r ∈ q.1.regions, r ∈ acc.regions) ∧
  (∀ V mf, d.Cons V m0 mf → (∀ o ∈ acc.obls, holds V o.1) →
    (∀ o ∈ acc0.obls, holds V o.1) ∧
    ∀ q ∈ xs, RelPC V nCond q.1 → (∀ o ∈ q.1.obls, holds V o.1) ∧ ∀ why, q.2 ≠ .fault why) ∧
  (∃ ys : List (Path × PEnd), ys.Sublist xs ∧ acc.live.toList.map (·.1) = ys.map (·.1) ∧
    (∀ q ∈ xs, (∀ why, q.2 ≠ .fault why) → q ∈ ys)) ∧
  (∀ i (h : i < acc.live.size), ∀ V mf, d.Cons V m0 mf →
    (holds V acc.live[i].2 ↔ RelPC V nCond acc.live[i].1))

theorem mergeJoin_fold {nCond : Nat} {acc0 a : JAcc} (hinitL : acc0.live = #[])
    {ps : List (Path × PEnd)} {d d' : Dag}
    (h : (ps.foldlM (mergeJoinOne nCond) acc0).run d = .ok (a, d')) :
    d.Sub d' ∧ JInv m0 nCond acc0 ps a d' := by
  refine DM.foldlM_ok ps (JInv m0 nCond acc0) ?_ ps [] acc0 d a d' rfl ?_ h
  · intro xs x rest acc d acc' d' _ hp e
    obtain ⟨ho0, hr0, hr1, hg0, hg1, hob1, ⟨ys, hsub, hmap, hin⟩, hlv1⟩ := hp
    obtain ⟨hs, hsubO, hrd, hrg0, hrg, hob, hf, hnf⟩ := mergeJoinOne_ok (m0 := m0) e
    refine ⟨hs, fun o ho => hsubO o (ho0 o ho), fun l hl => (hrd l).mpr (.inr (hr0 l hl)),
      ?_, fun r hr => hrg0 r (hg0 r hr), ?_, ?_, ?_, ?_⟩
    · intro q hq l hl
      rcases List.mem_append.mp hq with hq | hq
      · exact (hrd l).mpr (.inr (hr1 q hq l hl))
      · simp only [List.mem_singleton] at hq; subst hq; exact (hrd l).mpr (.inl hl)
    · intro q hq r hr
      rcases List.mem_append.mp hq with hq | hq
      · exact hrg0 r (hg1 q hq r hr)
      · simp only [List.mem_singleton] at hq; subst hq; exact hrg r hr
    · intro V mf hc ho
      have h1 := hob V mf hc ho
      have h0 := hob1 V mf (hc.mono hs) h1.1
      refine ⟨h0.1, fun q hq hpc => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h0.2 q hq hpc
      · simp only [List.mem_singleton] at hq; subst hq; exact h1.2 hpc
    · by_cases hfx : ∃ why, x.2 = .fault why
      · have hlv := hf hfx
        refine ⟨ys, hsub.trans (List.sublist_append_left _ _), by rw [hlv]; exact hmap, fun q hq hq' => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact hin q hq hq'
        · simp only [List.mem_singleton] at hq; subst hq
          obtain ⟨why, hw⟩ := hfx; exact (hq' why hw).elim
      · have hn : ∀ why, x.2 ≠ .fault why := fun why h => hfx ⟨why, h⟩
        obtain ⟨pc, hlv, _⟩ := hnf hn
        refine ⟨ys ++ [x], hsub.append (List.Sublist.refl _), by rw [hlv]; simp [hmap], fun q hq hq' => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact List.mem_append_left _ (hin q hq hq')
        · exact List.mem_append_right _ hq
    · intro i hi V mf hc
      by_cases hfx : ∃ why, x.2 = .fault why
      · have hlv := hf hfx
        have hi' : i < acc.live.size := by rw [← hlv]; exact hi
        have := hlv1 i hi' V mf (hc.mono hs)
        simp only [hlv]; exact this
      · obtain ⟨pc, hlv, hpc⟩ := hnf fun why h => hfx ⟨why, h⟩
        simp only [hlv, Array.size_push] at hi ⊢
        rw [Array.getElem_push]
        split
        · exact hlv1 i (by assumption) V mf (hc.mono hs)
        · exact hpc V m0 mf hc
  · refine ⟨fun _ h => h, fun _ h => h, fun _ h => by simp at h,
      fun _ h => h, fun _ h => by simp at h,
      fun _ _ _ ho => ⟨ho, fun _ h => by simp at h⟩,
      ⟨[], List.Sublist.slnil, by simp [hinitL], fun _ h => by simp at h⟩,
      fun i hi => by simp [hinitL] at hi⟩

end Merge

/-! ## Diamond IPDOM merge (`ex_join_stop`, `ex_diamond`) and `exploreUntil_sim` -/

section Diamond
variable {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog} {L : Launch}
variable {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} {shared : Std.HashMap Loc Arg}

/-- Stopping at the target join point `(sfn, spc, sdp)` of `exploreUntil`. -/
theorem ex_join_stop {sfn spc sdp : Nat} {pa : Path} {d : Dag} :
    ExOK M c p L shared tg m0 (some (sfn, spc, sdp)) pa d d #[(pa, .join sfn spc sdp)] := by
  refine ⟨Dag.Sub.refl _, fun q hq => ?_, fun V mf _ => ⟨fun h => ⟨_, Array.mem_singleton.mpr rfl, h⟩,
    by simp, fun q hq l => by rw [Array.mem_singleton.mp hq]; exact ⟨id, id⟩,
    fun q hq _ _ _ th Mm hth hmem _ hcont => ?_⟩⟩
  · rw [Array.mem_singleton.mp hq]
    exact ⟨Ext.refl pa, ⟨by simp, by simp⟩⟩
  · rw [Array.mem_singleton.mp hq] at hcont ⊢
    exact ⟨hcont sfn spc sdp th rfl hth, 0, _, Mm, fun _ => False, fun _ => False,
      GroupLink.Steps.refl _ _ _ _, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => by simp at h, hmem, fun _ _ => rfl, ⟨th, rfl, hth⟩⟩

set_option maxHeartbeats 600000 in
/-- Merging an acyclic diamond `(pT, pF)` at join point `(pa.th.fn, jpc, pa.th.stack.length)` and
continuing symbolically from the merged path `pm`. -/
theorem ex_diamond (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    {stop : Option (Nat × Nat × Nat)} {pa pm : Path} {d d' d2 d3 d4 dM d1 : Dag}
    {a b ps : Array (Path × PEnd)} {x nx : Arg} {t f : STh} {jpc : Nat}
    {obls' : Array (Arg × String)}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.branch x t f, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hnx : d'.not1 x = (d2, nx))
    (IHa : ExOK M c p L shared tg m0 (some (pa.th.fn, jpc, pa.th.stack.length))
      { pa with th := t, conds := pa.conds.push x, obls := #[], regions := #[] } d2 d3 a)
    (IHb : ExOK M c p L shared tg m0 (some (pa.th.fn, jpc, pa.th.stack.length))
      { pa with th := f, conds := pa.conds.push nx, obls := #[], regions := #[] } d3 d4 b)
    (hmj : (tryMergeJoin shared init { pa with obls := obls' } (a ++ b) pa.th.fn jpc pa.th.stack.length).run d4 =
      .ok (.merged pm, dM))
    (IHm : ExOK M c p L shared tg m0 stop pm dM d1 ps) :
    ExOK M c p L shared tg m0 stop pa d d1 ps := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  obtain ⟨sn, vn⟩ := not1_val hnx
  obtain ⟨sa, hexta, halla⟩ := IHa
  obtain ⟨sb, hextb, hallb⟩ := IHb
  obtain ⟨sm2, hext2, hall2⟩ := IHm
  let p0 : Path := { pa with obls := obls' }
  let want := PEnd.join pa.th.fn jpc pa.th.stack.length
  unfold tryMergeJoin at hmj
  dsimp only at hmj
  split at hmj
  rotate_left
  · obtain ⟨hEq, _⟩ := DM.pure_ok hmj; cases hEq
  rename_i hallWant
  obtain ⟨acc, d4a, hfold, hmj⟩ := DM.bind_ok hmj
  split at hmj
  · obtain ⟨hEq, _⟩ := DM.pure_ok hmj; cases hEq
  rename_i hneLive
  have hlive_pos : 0 < acc.live.size := by
    cases hsz : acc.live.size with
    | zero =>
      exfalso; apply hneLive
      simp [Array.isEmpty, hsz]
    | succ k => omega
  obtain ⟨d0, d4a', hget, hmj⟩ := DM.bind_ok hmj
  have hd0 : d0 = d4a ∧ d4a' = d4a := by
    change Except.ok (d4a, d4a) = Except.ok (d0, d4a') at hget
    simp only [Except.ok.injEq, Prod.mk.injEq] at hget
    exact ⟨hget.1.symm, hget.2.symm⟩
  obtain ⟨hd01, hd02⟩ := hd0; subst d0; subst d4a'
  cases hbuild : (mergeJoinBuild shared init p0 want acc).run d4a with
  | error err =>
    rw [hbuild] at hmj
    obtain ⟨h, _⟩ := DM.pure_ok hmj
    cases h
  | ok res =>
    rcases res with ⟨pm', dM'⟩
    rw [hbuild] at hmj
    obtain ⟨_, dM'', hset, hmj⟩ := DM.bind_ok hmj
    have hdM'' : dM'' = dM' := by
      change Except.ok ((), dM') = Except.ok (_, dM'') at hset
      simp only [Except.ok.injEq, Prod.mk.injEq] at hset
      exact hset.2.symm
    subst hdM''
    obtain ⟨h1, rfl⟩ := DM.pure_ok hmj
    cases h1
    obtain ⟨sfold, hO0, hR0, hRd1, hG0, hG1, hOb, ⟨ys, hsubY, hmapY, hinY⟩, hlvY⟩ :=
      mergeJoin_fold (m0 := m0) (acc0 := { obls := p0.obls, reads := p0.reads, regions := p0.regions, live := #[] })
        rfl hfold
    unfold mergeJoinBuild at hbuild
    obtain ⟨thM, d4b, hthM, hbuild⟩ := DM.bind_ok hbuild
    obtain ⟨writes, d4c, hwrs, hbuild⟩ := DM.bind_ok hbuild
    obtain ⟨wcond, d4d, hwcs, hbuild⟩ := DM.bind_ok hbuild
    obtain ⟨rcond, d4e, hrcs, hpure⟩ := DM.bind_ok hbuild
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hpure
    obtain ⟨s4b, vthM⟩ := mergeTh_ok (m0 := m0) hthM
    obtain ⟨s4c, hwl, vw⟩ := DM.mapM_ok (WrP m0 tg shared acc.live)
      (fun l d e d' h => write_entry hinit h)
      (fun _ _ _ _ hp hs => wrP_mono hp hs) _ _ _ _ hwrs
    obtain ⟨s4d, vwc⟩ := cond_fold_ok (m0 := m0) (·.wcond) _ p0.wcond _ _ _ hwcs
    obtain ⟨s4e, vrc⟩ := cond_fold_ok (m0 := m0) (·.rcond) _ p0.rcond _ _ _ hrcs
    have sm : d4.Sub dM := sfold.trans (s4b.trans (s4c.trans (s4d.trans s4e)))
    have hlenY : acc.live.size = ys.length := by
      have := congrArg List.length hmapY; simpa using this
    have hli : ∀ i (h1 : i < acc.live.size) (h2 : i < ys.length), acc.live[i].1 = ys[i].1 := by
      intro i h1 h2
      have := congrArg (fun l => l[i]?) hmapY
      simp only [List.getElem?_map, Array.getElem?_toList] at this
      rw [Array.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
      simpa using this
    have hlive_mem : ∀ i (hi : i < acc.live.size), ∃ q ∈ a ++ b, q.1 = acc.live[i].1 := by
      intro i hi
      have hmemY : ys[i]'(by omega) ∈ (a ++ b).toList := hsubY.subset (List.getElem_mem _)
      exact ⟨ys[i]'(by omega), Array.mem_toList_iff.mp hmemY, (hli i hi (by omega)).symm⟩
    have hlive_ext_cond : ∀ q ∈ a ++ b, ∃ cs, q.1.conds = pa.conds ++ cs := by
      intro q hq
      rcases Array.mem_append.mp hq with hqa | hqb
      · obtain ⟨cs, hcs⟩ := (hexta q hqa).1.conds
        exact ⟨#[x] ++ cs, by rw [hcs]; simp⟩
      · obtain ⟨cs, hcs⟩ := (hextb q hqb).1.conds
        exact ⟨#[nx] ++ cs, by rw [hcs]; simp⟩
    have hlive_worder : ∀ q ∈ a ++ b, ∀ l ∈ pa.worder, l ∈ q.1.worder := by
      intro q hq l hl
      rcases Array.mem_append.mp hq with hqa | hqb
      · exact (hexta q hqa).1.worder l hl
      · exact (hextb q hqb).1.worder l hl
    let worder := writeOrder acc.live
    let wmap := writes.foldl (fun (m : Std.HashMap Loc Arg) (l, v) => m.insert l v) {}
    have hwmap_inv : ∀ l, l ∈ worder ↔ wmap.contains l := by
      intro l
      have hkeys : (∃ e ∈ writes, e.1 = l) ↔ l ∈ worder := by
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hj' : j < worder.toList.length := by rw [← hwl]; exact hj
          rw [(vw j hj hj').1]
          exact Array.mem_toList_iff.mp (List.getElem_mem hj')
        · intro hl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hl)
          have hj' : j < writes.length := by rw [hwl]; exact hj
          exact ⟨writes[j], List.getElem_mem hj', (vw j hj' hj).1⟩
      have hcont_fold : ∀ (ws : List (Loc × Arg)) (m : Std.HashMap Loc Arg),
          (ws.foldl (fun m (k, v) => m.insert k v) m).contains l = true ↔
          (∃ e ∈ ws, e.1 = l) ∨ m.contains l = true := by
        intro ws
        induction ws with
        | nil => intro m; simp
        | cons kv rest ih =>
          intro m
          rcases kv with ⟨k, v⟩
          rw [List.foldl_cons, ih (m.insert k v), Std.HashMap.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
          constructor
          · rintro (⟨e, he, hel⟩ | hkl | hm)
            · exact .inl ⟨e, .inr he, hel⟩
            · exact .inl ⟨(k, v), .inl rfl, hkl⟩
            · exact .inr hm
          · rintro (⟨e, rfl | he, hel⟩ | hm)
            · exact .inr (.inl hel)
            · exact .inl ⟨e, he, hel⟩
            · exact .inr (.inr hm)
      have hcf := hcont_fold writes {}
      simp only [Std.HashMap.contains_empty, Bool.false_eq_true, or_false] at hcf
      exact hkeys.symm.trans hcf.symm
    let pmVal : Path := Path.mk thM p0.conds acc.obls wmap worder wcond acc.reads rcond acc.regions
      (acc.live.foldl (fun (acc : Std.HashMap (Nat × Nat) Nat) (q, _) =>
        q.visits.fold (fun m k v => m.insert k (max (m.getD k 0) v)) acc) p0.visits)
    have hpm_ext : Ext pa pmVal := by
      refine ⟨⟨#[], by simp [pmVal, p0]⟩, fun o ho => hO0 o (hobl o ho), fun l hl => ?_,
        fun l hl => hR0 l hl, fun r hr => hG0 r hr, fun _ => hwmap_inv⟩
      obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem 0 hlive_pos
      have h0 : l ∈ acc.live[0].1.worder := by rw [← hq0eq]; exact hlive_worder q0 hq0 l hl
      exact writeOrder_mem (live := acc.live) (pe := acc.live[0]) (Array.getElem_mem hlive_pos) h0
    refine ⟨hsub.trans (sn.trans (sa.trans (sb.trans (sm.trans sm2)))),
      fun q hq => ⟨hpm_ext.trans (hext2 q hq).1, (hext2 q hq).2⟩, fun V mf hV => ?_⟩
    have hVd4e := hV.mono sm2
    have hVd4d := hVd4e.mono s4e
    have hVd4c := hVd4d.mono s4d
    have hVd4b := hVd4c.mono s4c
    have hVd4a := hVd4b.mono s4b
    have hVd4 := hVd4a.mono sfold
    have hVd3 := hVd4.mono sb
    have hVd2 := hVd3.mono sa
    have hnot := vn V m0 mf hVd2
    obtain ⟨cova, pwa, hwma, fola⟩ := halla V mf hVd3
    obtain ⟨covb, pwb, hwmb, folb⟩ := hallb V mf hVd4
    obtain ⟨cov2, pw2, hwm2, fol2⟩ := hall2 V mf hV
    have hwc_pm : ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (wcond.getD l (.imm 0)) := by
      intro l hl
      obtain ⟨i0, hpick⟩ := exists_pick V (acc.live.map (·.2)) hlive_pos
      obtain ⟨hinW, houtW⟩ := vwc V mf hVd4d i0 hpick
      by_cases hmemW : l ∈ worder.toList
      · rw [hinW l hmemW]
        obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem i0 hpick.1
        rw [getElem!_pos acc.live i0 hpick.1, ← hq0eq]
        rcases Array.mem_append.mp hq0 with hqa | hqb
        · exact (hwma q0 hqa l).1 hl
        · exact (hwmb q0 hqb l).1 hl
      · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, houtW l hmemW]
        simpa [p0, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?] using hl
    have hrc_pm : ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (rcond.getD l (.imm 0)) := by
      intro l hl
      obtain ⟨i0, hpick⟩ := exists_pick V (acc.live.map (·.2)) hlive_pos
      obtain ⟨hinR, houtR⟩ := vrc V mf hVd4e i0 hpick
      by_cases hmemR : l ∈ acc.reads.toList
      · rw [hinR l hmemR]
        obtain ⟨q0, hq0, hq0eq⟩ := hlive_mem i0 hpick.1
        rw [getElem!_pos acc.live i0 hpick.1, ← hq0eq]
        rcases Array.mem_append.mp hq0 with hqa | hqb
        · exact (hwma q0 hqa l).2 hl
        · exact (hwmb q0 hqb l).2 hl
      · rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, houtR l hmemR]
        simpa [p0, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.get?_eq_getElem?] using hl
    refine ⟨cov2, pw2, fun q hq l => ⟨fun hl => (hwm2 q hq l).1 (hwc_pm l hl), fun hl => (hwm2 q hq l).2 (hrc_pm l hl)⟩,
      fun q2 hq2 hpc2 hob2 hnf2 th Mm hth hmem hw hcont2 => ?_⟩
    have hpc_pa : PC V pa := PC.of_ext (hpm_ext.trans (hext2 q2 hq2).1) hpc2
    have hob_acc : ∀ o ∈ acc.obls, holds V o.1 := fun o ho => hob2 o ((hext2 q2 hq2).1.obls o ho)
    obtain ⟨hob_p0, hob_arms⟩ := hOb V mf hVd4a hob_acc
    have hob_obls' : ∀ o ∈ obls', holds V o.1 := hob_p0
    obtain ⟨⟨t', he, hok⟩, hlt⟩ := step_follow hc hcap hstep hsteps
      (sn.trans (sa.trans (sb.trans (sm.trans sm2)))) hV hob_obls' hth
    have hst := GroupLink.steps_of_next he
    have hn := GroupLink.next_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he
    have hfol_step : (∀ f, L.cap - ({ th with t := t' } : CTh).t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f { th with t := t' } = nxOf M c p L.cap { th with t := t' }) →
        ∀ f, L.cap - th.t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f th = nxOf M c p L.cap th := fun hgo' f hf => by
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog] at hgo' ⊢
        rw [GroupLink.go_step (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz) L.cap
          hth.stage hth.spin hth.cap hlt he f', hgo' (f' + 1) (by omega)]
        unfold nxOf; rw [← hn]
    have pct : ∀ q ∈ a, PC V q.1 → holds V x := fun q hq h =>
      PC.of_ext (hexta q hq).1 h x (by simp)
    have pcf : ∀ q ∈ b, PC V q.1 → ¬ holds V x := fun q hq h =>
      hnot.mp (PC.of_ext (hextb q hq).1 h nx (by simp))
    have hpw_ab : (a ++ b).toList.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) := by
      rw [Array.toList_append, List.pairwise_append]
      exact ⟨pwa, pwb, fun q hq q' hq' ⟨h1, h2⟩ =>
        pcf q' (Array.mem_toList_iff.mp hq') h2 (pct q (Array.mem_toList_iff.mp hq) h1)⟩
    -- Pick the unique path `q1 ∈ a ++ b` whose path condition holds under `V`.
    have hq1_ex : ∃ q1 ∈ a ++ b, PC V q1.1 ∧
        ((q1 ∈ a ∧ (x.val V 1).getLsbD 0 = true) ∨ (q1 ∈ b ∧ (x.val V 1).getLsbD 0 = false)) := by
      by_cases hxV : holds V x
      · obtain ⟨q1, hq1, hpc1⟩ := cova fun y hy => by
          simp only [Array.mem_push] at hy
          rcases hy with hy | rfl
          · exact hpc_pa y hy
          · exact hxV
        exact ⟨q1, Array.mem_append_left _ hq1, hpc1, .inl ⟨hq1, hxV⟩⟩
      · obtain ⟨q1, hq1, hpc1⟩ := covb fun y hy => by
          simp only [Array.mem_push] at hy
          rcases hy with hy | rfl
          · exact hpc_pa y hy
          · exact hnot.mpr hxV
        have hxf : (x.val V 1).getLsbD 0 = false := by simpa [holds] using hxV
        exact ⟨q1, Array.mem_append_right _ hq1, hpc1, .inr ⟨hq1, hxf⟩⟩
    obtain ⟨q1, hq1_ab, hpc1, hq1_side⟩ := hq1_ex
    have hrel1 : RelPC V pa.conds.size q1.1 :=
      (relPC_iff_pc (hlive_ext_cond q1 hq1_ab) hpc_pa).mpr hpc1
    obtain ⟨hq1_obls, hq1_nf⟩ := hob_arms q1 (Array.mem_toList_iff.mpr hq1_ab) hrel1
    have hq1_end : q1.2 = want := by
      rw [Array.all_eq_true] at hallWant
      obtain ⟨idx, hidx, hidxEq⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hq1_ab)
      have hokW := hallWant idx (by simpa using hidx)
      rw [← Array.getElem_toList (h := by simpa using hidx), hidxEq] at hokW
      simp only [Bool.or_eq_true] at hokW
      rcases hokW with hEq | hFlt
      · cases hq2 : q1.2 with
        | join fn pc dp =>
          rw [hq2] at hEq
          change (fn == pa.th.fn && (pc == jpc && dp == pa.th.stack.length)) = true at hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨h1, h2, h3⟩
          rw [h1, h2, h3]
        | _ =>
          rw [hq2] at hEq
          change false = true at hEq
          cases hEq
      · cases hq2 : q1.2 with
        | fault why => exact (hq1_nf why hq2).elim
        | _ => simp at hFlt
    have hq1_ys : q1 ∈ ys := hinY q1 (Array.mem_toList_iff.mpr hq1_ab) hq1_nf
    obtain ⟨i0, hi0, hyq1⟩ := List.getElem_of_mem hq1_ys
    have hl0 : acc.live[i0]!.1 = q1.1 := by
      rw [getElem!_pos acc.live i0 (by omega), hli i0 (by omega) hi0, hyq1]
    have hpw_ys : ys.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) := hpw_ab.sublist hsubY
    have hpick : Pick V (acc.live.map (·.2)) acc.live.size i0 := by
      refine ⟨by omega, fun _ => ?_, fun i hi => ?_⟩
      · rw [amap_get! (by omega), getElem!_pos acc.live i0 (by omega),
          hlvY i0 (by omega) V mf hVd4a, hli i0 (by omega) hi0, hyq1]
        exact hrel1
      · rw [amap_get! (by omega), getElem!_pos acc.live i (by omega),
          hlvY i (by omega) V mf hVd4a, hli i (by omega) (by omega)]
        intro hrel_i
        have hmem_i : ys[i]'(by omega) ∈ a ++ b :=
          Array.mem_toList_iff.mp (hsubY.subset (List.getElem_mem _))
        have hpc_i : PC V (ys[i]'(by omega)).1 :=
          (relPC_iff_pc (hlive_ext_cond _ hmem_i) hpc_pa).mp hrel_i
        exact List.pairwise_iff_getElem.mp hpw_ys i i0 (by omega) hi0 hi
          ⟨hpc_i, by rw [hyq1]; exact hpc1⟩
    -- Continuation for `fola`/`folb`: `q1` ends at `.join`, and `fol2` runs from `pmVal`.
    have hcont1 : ∀ fn pc dp th_end, q1.2 = .join fn pc dp → GThOK V q1.1.th th_end →
        ∀ f, L.cap - th_end.t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f th_end = nxOf M c p L.cap th_end := by
      intro fn pc dp th_end _ hth_end
      have hth_pm : GThOK V pmVal.th th_end :=
        vthM (by simp [want]) (fun _ h => by simp [want] at h) V mf hVd4b i0 hpick th_end (by rwa [hl0])
      let M_canon : Loc → UInt8 := fun l =>
        match PView pmVal shared l with
        | some a => UInt8.ofNat (a.val V 8).toNat
        | none => m0 l
      have hmem_canon : MemOK V m0 tg (PView pmVal shared) M_canon := by
        intro l
        cases hv : PView pmVal shared l with
        | none => simp [M_canon, hv]
        | some a =>
          simp only [M_canon, hv]
          have hlt8 : (a.val V 8).toNat < 256 := BitVec.isLt _
          simp [UInt8.ofNat]
      exact (fol2 q2 hq2 hpc2 hob2 hnf2 th_end M_canon hth_pm hmem_canon hwmap_inv hcont2).1
    have hfol1 : (∀ f, L.cap - ({ th with t := t' } : CTh).t.steps < f →
          GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
            L.cap (yprog p) f { th with t := t' } = nxOf M c p L.cap { th with t := t' }) ∧
        ∃ k1 x1 M1 W1 R1,
          GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
            (⟨nxOf M c p L.cap { th with t := t' }, 0, #[]⟩, Mm) k1 (x1, M1) W1 R1 ∧
          (∀ a, W1 a → a ∈ q1.1.worder ∧ holds V (q1.1.wcond.getD a (.imm 0))) ∧
          (∀ a, R1 a → (a ∈ q1.1.reads ∧ holds V (q1.1.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ q1.1.regions) ∧
          (∀ a, W1 a ∨ R1 a → InB L a) ∧ MemOK V m0 tg (PView q1.1 shared) M1 ∧
          (∀ a, a ∉ q1.1.worder → M1 a = Mm a) ∧ EndOK (nxOf M c p L.cap) V q1.1 q1.2 x1 := by
      rcases hq1_side with ⟨hqa, hxt⟩ | ⟨hqb, hxf⟩
      · simp only [hxt, Bool.cond_true] at hok
        exact fola q1 hqa hpc1 hq1_obls hq1_nf { th with t := t' } Mm
          ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).1⟩ hmem hw hcont1
      · simp only [hxf, Bool.cond_false] at hok
        exact folb q1 hqb hpc1 hq1_obls hq1_nf { th with t := t' } Mm
          ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_next hth he (step_lane hstep).2⟩ hmem hw hcont1
    obtain ⟨hgo1, k1, x1, M1, W1, R1, hstp1, hW1, hR1, hB1, hM1, hun1, hend1⟩ := hfol1
    rw [hq1_end] at hend1
    obtain ⟨th_mid, rfl, hth_mid_q1⟩ := hend1
    have hth_mid : GThOK V pmVal.th th_mid :=
      vthM (by simp [want]) (fun _ h => by simp [want] at h) V mf hVd4b i0 hpick th_mid (by rwa [hl0])
    have hwq1 : WInv q1.1 := by
      rcases hq1_side with ⟨hqa, _⟩ | ⟨hqb, _⟩
      · exact (hexta q1 hqa).1.winv hw
      · exact (hextb q1 hqb).1.winv hw
    have hq1_wo_sub : ∀ l, l ∈ q1.1.worder → l ∈ worder := fun l hl =>
      writeOrder_mem (live := acc.live) (pe := acc.live[i0]'(by omega))
        (Array.getElem_mem (by omega)) (by rw [← getElem!_pos acc.live i0 (by omega), hl0]; exact hl)
    have hmem_pm : MemOK V m0 tg (PView pmVal shared) M1 := by
      intro l
      have hQ : ∀ e ∈ writes, e.1 = l → (M1 l).toNat = (e.2.val V 8).toNat := by
        intro e he hel
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        obtain ⟨h1, h2, h3⟩ := vw j hj (by rw [← hwl]; exact hj)
        rw [h3 V mf hVd4c i0 hpick, hl0, ← hel, h1]
        refine memOK_cb hM1 fun hnone => ?_
        have := h2 i0 (by omega)
        rw [← getElem!_pos acc.live i0 (by omega), hl0] at this
        exact this hnone
      obtain ⟨hg1, hg2⟩ := wmap_fold_spec writes {} l (fun b => (M1 l).toNat = (b.val V 8).toNat) hQ
      by_cases hlW : l ∈ worder
      · have hexW : ∃ e ∈ writes, e.1 = l := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hlW)
          have hj' : j < writes.length := by rw [hwl]; exact hj
          exact ⟨writes[j], List.getElem_mem hj', (vw j hj' hj).1⟩
        obtain ⟨b, hb, hqb⟩ := hg1 hexW
        have hview : PView pmVal shared l = some b := by
          simp only [PView, pmVal, wmap, hb]; rfl
        rw [hview]; exact hqb
      · have hneW : ∀ e ∈ writes, e.1 ≠ l := by
          intro e he hel
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hj' : j < worder.toList.length := by rw [← hwl]; exact hj
          have := (vw j hj hj').1
          rw [this] at hel
          exact hlW (hel ▸ Array.mem_toList_iff.mp (List.getElem_mem hj'))
        have hnone : wmap.get? l = none := by
          have h := hg2 hneW
          simp only [wmap, h, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty]
        have hview : PView pmVal shared l = shared.get? l := by
          simp only [PView, pmVal, hnone]; rfl
        rw [hview]
        have hnotq1 : l ∉ q1.1.worder := fun h => hlW (hq1_wo_sub l h)
        have hv := hM1 l
        rw [view_notin hwq1 hnotq1] at hv
        exact hv
    obtain ⟨_, k2, x2, M2, W2, R2, hstp2, hW2, hR2, hB2, hM2, hun2, hend2⟩ :=
      fol2 q2 hq2 hpc2 hob2 hnf2 th_mid M1 hth_mid hmem_pm hwmap_inv hcont2
    refine ⟨hfol_step hgo1, k1 + k2, x2, M2, fun a => W1 a ∨ W2 a, fun a => R1 a ∨ R2 a,
      ?_, ?_, ?_, ?_, hM2, ?_, hend2⟩
    · unfold nxOf at hstp1 hstp2 ⊢
      rw [hn]
      exact GroupLink.Steps.trans _ hstp1 hstp2
    · rintro l (h1 | h2)
      · obtain ⟨hl_wo, hl_wc⟩ := hW1 l h1
        have hl_pm : l ∈ worder := hq1_wo_sub l hl_wo
        refine ⟨(hext2 q2 hq2).1.worder l hl_pm, (hwm2 q2 hq2 l).1 ?_⟩
        rw [(vwc V mf hVd4d i0 hpick).1 l (Array.mem_toList_iff.mpr hl_pm), hl0]
        exact hl_wc
      · exact hW2 l h2
    · rintro l (h1 | h2)
      · rcases hR1 l h1 with ⟨hr, hrc⟩ | hrg
        · have hl_rd : l ∈ acc.reads := hRd1 q1 (Array.mem_toList_iff.mpr hq1_ab) l hr
          refine .inl ⟨(hext2 q2 hq2).1.reads l hl_rd, (hwm2 q2 hq2 l).2 ?_⟩
          rw [(vrc V mf hVd4e i0 hpick).1 l (Std.HashSet.mem_toList.mpr hl_rd), hl0]
          exact hrc
        · exact .inr ((hext2 q2 hq2).1.regions _ (hG1 q1 (Array.mem_toList_iff.mpr hq1_ab) _ hrg))
      · exact hR2 l h2
    · rintro l ((h1 | h2) | (h1 | h2))
      · exact hB1 l (.inl h1)
      · exact hB2 l (.inl h2)
      · exact hB1 l (.inr h1)
      · exact hB2 l (.inr h2)
    · intro l hl
      have hl_pm : l ∉ worder := fun h => hl ((hext2 q2 hq2).1.worder l h)
      have hl_q1 : l ∉ q1.1.worder := fun h => hl_pm (hq1_wo_sub l h)
      rw [hun2 l hl, hun1 l hl_q1]

private theorem svsOK_rep_unset (V : Nat → PBV) :
    ∀ (k : Nat) (vs : List Val), vs.length = k → SVsOK V (List.replicate k SV.unset) vs
  | 0, [], _ => trivial
  | k + 1, _ :: vs, h => ⟨trivial, svsOK_rep_unset V k vs (by simp at h; omega)⟩
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h

private theorem matLoadElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {mk : Arg → DM SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (matLoadElem shared init as al S n mk off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold matLoadElem at h
  cases off with
  | imm o =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1
  | node _ =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1

private theorem matStoreElem_err {shared : Std.HashMap Loc Arg} {init : Loc → DM Arg}
    {as al S n : Nat} {ety : Ty} {v : SV} {off : Arg} {pa : Path} {why : String} {d d' : Dag}
    (h : (matStoreElem shared init as al S n ety v off pa).run d = .ok (.error why, d')) : d = d' := by
  unfold matStoreElem at h
  cases off with
  | imm o =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1
  | node _ =>
    dsimp only at h
    split at h
    · exact (DM.pure_ok h).2.symm
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    obtain ⟨_, _, _, h⟩ := DM.bind_ok h
    cases (DM.pure_ok h).1

private theorem ex_fault_gen {stop : Option (Nat × Nat × Nat)} {pa p1 : Path} {d d2 : Dag} {why : String}
    (hs : d.Sub d2) (he : Ext pa p1) (hcond : p1.conds = pa.conds)
    (hwc : ∀ V mf, d2.Cons V m0 mf → ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (p1.wcond.getD l (.imm 0)))
    (hrc : ∀ V mf, d2.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (p1.rcond.getD l (.imm 0))) :
    ExOK M c p L shared tg m0 stop pa d d2 #[pathFault p1 why] :=
  ⟨hs, fun q hq => by
      simp only [Array.mem_singleton] at hq; subst hq
      exact ⟨he, ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩⟩,
   fun V mf hV => ⟨fun hpc => ⟨pathFault p1 why, by simp, fun x hx => hpc x (hcond ▸ hx)⟩,
     by simp,
     fun q hq l => by
       simp only [Array.mem_singleton] at hq; subst hq
       exact ⟨hwc V mf hV l, hrc V mf hV l⟩,
     fun q hq _ _ hnf => by simp only [Array.mem_singleton] at hq; subst hq; exact (hnf why rfl).elim⟩⟩

/-- Soundness of one element load of `simdgroup_matrix_8x8_load` (`matLoadElem`). -/
theorem matLoadElem_ok (hinit : InitOK init tg m0)
    {pa pl : Path} {ety : Ty} {mk : Arg → DM SV} {as al S n : Nat} {off : Arg}
    {sv : SV} {d d' : Dag}
    (hS : S ≤ 2 ^ 63) (hsc : scalarOf ety = some (n, mk))
    (hrun : (matLoadElem shared init as al S n mk off pa).run d = .ok (.ok (sv, pl), d')) :
    d.Sub d' ∧ Ext pa pl ∧
    pl.th = pa.th ∧ pl.conds = pa.conds ∧ pl.writes = pa.writes ∧
    pl.worder = pa.worder ∧ pl.wcond = pa.wcond ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.rcond.getD l (.imm 0)) → holds V (pl.rcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ pl.obls, holds V o.1) →
      ∀ Mm, MemOK V m0 tg (PView pa shared) Mm →
        ∃ (o0 : Nat) (val : Val), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ pl.reads ∧
            holds V (pl.rcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          0 < n ∧ (Concrete.codec c.L c.ftz).size ety = n ∧
          (Concrete.codec c.L c.ftz).dec ety
            ⟨((List.range n).map fun i => Mm ((⟨as, al, o0⟩ : Loc).add i)).toArray⟩ = .ok val ∧
          SVOK V sv val := by
  unfold matLoadElem at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i ho63 hon
    obtain ⟨bl, d2, hbl, hrun⟩ := DM.bind_ok hrun
    obtain ⟨v0, d3, hcat, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d4, hmk, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨hn0, hnsz, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
    have hlen : ((Array.map (fun i => ({ space := as, alloc := al, off := o + i } : Loc))
        (Array.range n)).toList).length = n := by simp
    obtain ⟨sw, vw⟩ := word_val hinit (by omega) hbl hcat
    let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
    obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
    refine ⟨sw.trans smk, ⟨⟨#[], by simp⟩, fun _ h => h, fun _ h => h, hcr1, fun _ h => h, id⟩,
      rfl, rfl, rfl, rfl, rfl, fun V _ _ => hcr3 V, fun V mf hV _ Mm hm => ?_⟩
    have hadd : ∀ i, (⟨as, al, o⟩ : Loc).add i = ⟨as, al, o + i⟩ := fun _ => rfl
    have hval := vw V mf (hV.mono smk) Mm hm
    rw [hlen] at hval
    obtain ⟨val, hdec, hsv⟩ := vmk V m0 mf hV
      ⟨((List.range n).map fun i => Mm ((⟨as, al, o⟩ : Loc).add i)).toArray⟩
      (by simp [ByteArray.size]) (by rw [leNat_read]; simp only [hadd]; simpa [Function.comp_def] using hval.symm)
    refine ⟨o, val, imm_toInt (by omega), by omega, fun i hi => ?_, hn0, hnsz.symm, hdec, hsv⟩
    have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
    exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
  | node nid =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i hSn
    obtain ⟨⟨hitOf, more⟩, d3, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨acc, d5, hacc, hrun⟩ := DM.bind_ok hrun
    obtain ⟨sv0, d6, hmk, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨r', rc'⟩, d7, hgr, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨hn0, hnsz, smk, vmk⟩ := load_dec c.L c.ftz hsc hmk
    obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS)
      hn0 (by omega) hgen
    have hh' : ∀ j d a d', (hitOf j).run d = .ok (a, d') → d.Sub d' ∧
        ∀ V mf, d'.Cons V m0 mf → (holds V a ↔ Hit V j) :=
      fun j d a d' e => let r := hh j d a d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
    obtain ⟨sacc, hq, hv⟩ := gather_val (w := 8 * n) (m0 := m0) Hit
      (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
        cb V m0 (PView pa shared) ⟨as, al, j * n + i⟩)))
      (fun j => ∀ i < n, PView pa shared ⟨as, al, j * n + i⟩ = none → tg ⟨as, al, j * n + i⟩ = false)
      hh' (fun j d a d' _ e => wordJ_val (loc := fun i => ⟨as, al, j * n + i⟩) hinit hn0 e) hacc
    obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
    refine ⟨sg.trans (sacc.trans (smk.trans sgr)),
      ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl h), fun _ h => h, hgr1, fun _ h => h, id⟩,
      rfl, rfl, rfl, rfl, rfl, fun V mf hV => (hgr3 V mf hV).1, fun V mf hV hob Mm hm => ?_⟩
    obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sacc.trans (smk.trans sgr)))
      (fun o h => hob o (Array.mem_append.mpr (.inr h)))
    have hj0n : j0 * n + n ≤ S := by
      have := Nat.div_mul_le_self S n
      have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
      rw [Nat.succ_mul] at this; omega
    have hval0 := hv V mf (hV.mono (smk.trans sgr)) j0 hj0 hhit0 hlt0
    have hadd : ∀ i, (⟨as, al, j0 * n⟩ : Loc).add i = ⟨as, al, j0 * n + i⟩ := fun _ => rfl
    have hbyte_eq : ∀ i < n, cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩ = (Mm ⟨as, al, j0 * n + i⟩).toNat := by
      intro i hi
      have htg0 := hq j0 hj0 i hi
      have hm0 := hm ⟨as, al, j0 * n + i⟩
      unfold cb
      cases hpv : PView pa shared ⟨as, al, j0 * n + i⟩ with
      | none => rw [hpv] at hm0; rw [hm0 (htg0 hpv)]
      | some a => rw [hpv] at hm0; exact hm0.symm
    have hle_eq : leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩) =
        leL ((List.range n).map fun i => (Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toNat) := by
      congr 1; apply List.map_congr_left; intro i hi
      rw [hadd]; exact hbyte_eq i (List.mem_range.mp hi)
    have hlt_pow : leL ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩) < 2 ^ (8 * n) := by
      have := leL_lt ((List.range n).map fun i => cb V m0 (PView pa shared) ⟨as, al, j0 * n + i⟩)
        (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          rw [hbyte_eq i (List.mem_range.mp hi)]; exact UInt8.toNat_lt _)
      simpa using this
    have hacc_val : (acc.val V (8 * n)).toNat =
        GroupLink.leNat ⟨((List.range n).map fun i => Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toArray⟩ := by
      rw [leNat_read, hval0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow, hle_eq]
    obtain ⟨val, hdec, hsv⟩ := vmk V m0 mf (hV.mono sgr)
      ⟨((List.range n).map fun i => Mm ((⟨as, al, j0 * n⟩ : Loc).add i)).toArray⟩
      (by simp [ByteArray.size]) hacc_val.symm
    refine ⟨j0 * n, val, hoff, hj0n, fun i hi => ⟨hgr2 j0 hj0 i hi, (hgr3 V mf hV).2 j0 hj0 hhit0 i hi⟩,
      hn0, hnsz.symm, hdec, hsv⟩

/-- Soundness of one element store of `simdgroup_matrix_8x8_store` (`matStoreElem`). -/
theorem matStoreElem_ok (hinit : InitOK init tg m0)
    {pa ps : Path} {ety : Ty} {mk : Arg → DM SV} {as al S n : Nat} {sv : SV} {off : Arg}
    {d d' : Dag}
    (hS : S ≤ 2 ^ 63) (hsc : scalarOf ety = some (n, mk))
    (hrun : (matStoreElem shared init as al S n ety sv off pa).run d = .ok (.ok ps, d')) :
    d.Sub d' ∧ Ext pa ps ∧
    ps.th = pa.th ∧ ps.conds = pa.conds ∧ ps.reads = pa.reads ∧
    ps.rcond = pa.rcond ∧ ps.regions = pa.regions ∧
    (∀ V mf, d'.Cons V m0 mf → ∀ l, holds V (pa.wcond.getD l (.imm 0)) → holds V (ps.wcond.getD l (.imm 0))) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ ps.obls, holds V o.1) →
      ∀ vc, SVOK V sv vc → ∀ Mm, MemOK V m0 tg (PView pa shared) Mm → WInv pa →
        ∃ (o0 : Nat) (bsC : ByteArray), (off.val V 64).toInt = (o0 : Int) ∧ o0 + n ≤ S ∧
          0 < bsC.size ∧ bsC.size = n ∧
          (Concrete.codec c.L c.ftz).enc ety vc = .ok bsC ∧
          bsC.size ≤ (Concrete.codec c.L c.ftz).size ety ∧
          (∀ i < n, ({ space := as, alloc := al, off := o0 + i } : Loc) ∈ ps.worder ∧
            holds V (ps.wcond.getD ⟨as, al, o0 + i⟩ (.imm 0))) ∧
          MemOK V m0 tg (PView ps shared) (writeN Mm ⟨as, al, o0⟩ bsC bsC.size) ∧
          (∀ a, a ∉ ps.worder → writeN Mm ⟨as, al, o0⟩ bsC bsC.size a = Mm a) := by
  unfold matStoreElem at hrun
  cases off with
  | imm o =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i ho63 hon
    obtain ⟨bs, d2, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
    obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
    obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := storeFold_spec bs as al o pa.writes pa.worder pa.wcond n
    have hfold_eq : (List.foldl (fun (w, wo, wc) i =>
        let l : Loc := { space := as, alloc := al, off := o + i }
        (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
        (pa.writes, pa.worder, pa.wcond) (List.range n)) =
        List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n) := rfl
    refine ⟨s2, ⟨⟨#[], by simp⟩, fun _ h => h, F3, fun _ h => h, fun _ h => h, fun hw => (F5 hw).2⟩,
      rfl, rfl, rfl, rfl, rfl, ?_, fun V mf hV _ vc hvc Mm hmem hw => ?_⟩
    · intro V mf _ l hl
      change holds V ((List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2.getD l (.imm 0))
      by_cases ha : ∃ i < n, l = sloc as al o i
      · obtain ⟨i, hi, rfl⟩ := ha
        rw [getD_of_get? (F6 i hi)]
        exact holds_one V
      · have hne : ∀ i < n, l ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
        simp only [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, F7 l hne] at hl ⊢
        exact hl
    · obtain ⟨hn0, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
        (fun i hi => vbs V m0 mf hV i hi) hvc
      have hadd_eq : ∀ i, (⟨as, al, o⟩ : Loc).add i = sloc as al o i := fun _ => rfl
      refine ⟨o, bsC, imm_toInt (by omega), by omega, by omega, hsize, henc, hsz, fun i hi => ?_, ?_, ?_⟩
      · refine ⟨(F5 hw).1 i hi, ?_⟩
        change holds V ((List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2.getD (sloc as al o i) (.imm 0))
        rw [getD_of_get? (F6 i hi)]
        exact holds_one V
      · intro a
        by_cases ha : ∃ i < n, a = sloc as al o i
        · obtain ⟨i, hi, rfl⟩ := ha
          have hpv : PView { pa with
              writes := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).1,
              worder := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.1,
              wcond := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2 }
              shared (sloc as al o i) = some bs[i]! := by
            simp only [PView]; rw [F1 i hi]; rfl
          rw [hfold_eq, hpv]; simp only
          rw [← hadd_eq, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi]
        · have hne : ∀ i < n, a ≠ sloc as al o i := fun i hi e => ha ⟨i, hi, e⟩
          have hpv : PView { pa with
              writes := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).1,
              worder := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.1,
              wcond := (List.foldl (storeStep bs as al o) (pa.writes, pa.worder, pa.wcond) (List.range n)).2.2 }
              shared a = PView pa shared a := by
            simp only [PView]; rw [F2 a hne]
          rw [hfold_eq, hpv, GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (hadd_eq i))]
          exact hmem a
      · intro a ha
        rw [GroupLink.writeN_off]
        intro i hi e
        exact ha (e ▸ (hadd_eq i ▸ (F5 hw).1 i (by omega)))
  | node nid =>
    dsimp only at hrun
    split at hrun
    · obtain ⟨h, _⟩ := DM.pure_ok hrun; cases h
    rename_i hSn
    obtain ⟨bs, d2, hbs, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨hitOf, more⟩, d3, hgen, hrun⟩ := DM.bind_ok hrun
    obtain ⟨⟨w, wo, wc⟩, d4, hscat, hrun⟩ := DM.bind_ok hrun
    obtain ⟨hpair, rfl⟩ := DM.pure_ok hrun
    cases hpair
    obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
    obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
    have hn0 : 0 < n := by
      rcases hty with ⟨w, _, _, _, hw0, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
      · omega
      · cases k <;> simp [FKind.bits]
    obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS)
      hn0 (by omega) hgen
    obtain ⟨s4, hsc1, hsc2, hsc3⟩ := scatterStore_ok hinit Hit hh hscat
    refine ⟨s2.trans (sg.trans s4),
      ⟨⟨#[], by simp⟩, fun o h => Array.mem_append.mpr (.inl h), hsc1, fun _ h => h, fun _ h => h, fun hw => (hsc2 hw).2⟩,
      rfl, rfl, rfl, rfl, rfl, fun V mf hV => (hsc3 V mf hV).1,
      fun V mf hV hob vc hvc Mm hmem hw => ?_⟩
    obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono s4)
      (fun o h => hob o (Array.mem_append.mpr (.inr h)))
    have hj0n : j0 * n + n ≤ S := by
      have := Nat.div_mul_le_self S n
      have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
      rw [Nat.succ_mul] at this; omega
    obtain ⟨_, bsC, henc, hsize, hsz, hbyte⟩ := store_enc c.L c.ftz hty hbsz
      (fun i hi => vbs V m0 mf (hV.mono (sg.trans s4)) i hi) hvc
    obtain ⟨hwc_j0, hmem_j0⟩ := (hsc3 V mf hV).2 j0 hj0 hhit0 huniq
    obtain ⟨hmHit, hmOff⟩ := hmem_j0 Mm hmem
    have hadd_eq : ∀ i, (⟨as, al, j0 * n⟩ : Loc).add i = sloc as al (j0 * n) i := fun _ => rfl
    refine ⟨j0 * n, bsC, hoff, hj0n, by omega, hsize, henc, hsz,
      fun i hi => ⟨(hsc2 hw).1 j0 i ⟨hj0, hi⟩, hwc_j0 i hi ⟨hj0, hi⟩⟩, ?_, ?_⟩
    · intro a
      by_cases ha : ∃ i < n, a = sloc as al (j0 * n) i
      · obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨b, hb, hbv⟩ := hmHit i hi ⟨hj0, hi⟩
        have hpv : PView { pa with obls := pa.obls ++ more, writes := w, worder := wo, wcond := wc } shared
            (sloc as al (j0 * n) i) = some b := by
          simp only [PView]; rw [hb]; rfl
        rw [hpv]; simp only
        rw [← hadd_eq, GroupLink.writeN_at _ _ _ (by omega), hbyte i hi, hbv]
      · have hne : ∀ i < n, a ≠ sloc as al (j0 * n) i := fun i hi e => ha ⟨i, hi, e⟩
        have h1 := hmOff a fun i hi _ => hne i hi
        rw [GroupLink.writeN_off _ _ _ fun i hi e => hne i (by omega) (e.trans (hadd_eq i))]
        exact h1
    · intro a ha
      rw [GroupLink.writeN_off]
      intro i hi e
      exact ha (e ▸ (hadd_eq i ▸ (hsc2 hw).1 j0 i ⟨hj0, by omega⟩))

/-- `explore` after `air.simdgroup_matrix_8x8_load`. -/
theorem ex_matLoad (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {stop : Option (Nat × Nat × Nat)}
    {pa p' p'' : Path} {d d' d1 d2 dEnd : Dag} {ps : Array (Path × PEnd)}
    {ety : Ty} {vn as al S n dst : Nat} {off0 off1 : Arg} {v0 v1 : SV} {th1 : STh}
    {obls' : Array (Arg × String)} {mk : Arg → DM SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.matLoad ety vn (.ptr as al off0) (.ptr as al off1) dst th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3) (hvn : 2 ≤ vn)
    (hSz : L.sizes.get? (as, al) = some S)
    (hsc : scalarOf ety = some (n, mk))
    (hm0 : (matLoadElem shared init as al S n mk off0 { pa with obls := obls' }).run d' = .ok (.ok (v0, p'), d1))
    (hm1 : (matLoadElem shared init as al S n mk off1 p').run d1 = .ok (.ok (v1, p''), d2))
    (IH : ExOK M c p L shared tg m0 stop
      { p'' with th := { th1 with regs := th1.regs.setIfInBounds dst (SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)) } }
      d2 dEnd ps) :
    ExOK M c p L shared tg m0 stop pa d dEnd ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hS' := hS _ _ hSz
  obtain ⟨s0, e1, _, hcond1, hwr1, hwo1, hwc1, hrc1, hsem0⟩ := matLoadElem_ok (c := c) hinit hS' hsc hm0
  obtain ⟨s1, e2, _, hcond2, hwr2, hwo2, hwc2, hrc2, hsem1⟩ := matLoadElem_ok (c := c) hinit hS' hsc hm1
  have e0 : Ext pa { pa with obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  let rv := SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)
  let pl : Path := { p'' with th := { th1 with regs := th1.regs.setIfInBounds dst rv } }
  have e3 : Ext p'' pl := ⟨⟨#[], by simp [pl]⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  have eAll : Ext pa pl := ((e0.trans e1).trans e2).trans e3
  obtain ⟨sEnd, hext, hall⟩ := IH
  refine ⟨hsub.trans (s0.trans (s1.trans sEnd)), fun q hq => ⟨eAll.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (by rw [show pl.conds = pa.conds from by simp [pl, hcond2, hcond1]] at hx; exact hx)),
    pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (by simp only [hwc2, hwc1]; exact hl),
      fun hl => (hwm q hq l).2 (hrc2 V mf (hV.mono sEnd) l (hrc1 V mf (hV.mono (s1.trans sEnd)) l hl))⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_pl : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  have hob_p'' : ∀ o ∈ p''.obls, holds V o.1 := fun o h => hob_pl o (e3.obls o h)
  have hob_p' : ∀ o ∈ p'.obls, holds V o.1 := fun o h => hob_p'' o (e2.obls o h)
  have hob_step : ∀ o ∈ obls', holds V o.1 := fun o h => hob_p' o (e1.obls o h)
  obtain ⟨⟨_, _, t', name, rty, vs, line, as', al', off0', off1', d0, d1', he, hnl, hml, hrty, hp0, hp1,
      _, _, _, ⟨po, hvs0, hmat, hpo0, hpo1⟩, hok, hpend⟩, hlt⟩ :=
    step_follow hc hcap hstep hsteps (s0.trans (s1.trans sEnd)) hV hob_step hth
  cases hp0; cases hp1; subst hrty
  have hview0 : PView { pa with obls := obls' } shared = PView pa shared := rfl
  have hview1 : PView p' shared = PView pa shared := by funext l; simp [PView, hwr1]
  have hview2 : PView pl shared = PView pa shared := by funext l; simp [PView, pl, hwr2, hwr1]
  obtain ⟨o0, val0, hoff0, ho0S, hrd0, hn0, hnsz0, hdec0, hsv0⟩ :=
    hsem0 V mf (hV.mono (s1.trans sEnd)) hob_p' Mm (hview0 ▸ hmem)
  obtain ⟨o1, val1, hoff1, ho1S, hrd1, _, _, hdec1, hsv1⟩ :=
    hsem1 V mf (hV.mono sEnd) hob_p'' Mm (hview1 ▸ hmem)
  have hpo0_eq : po + d0 = (o0 : Int) := hpo0.trans hoff0
  have hpo1_eq : po + d1' = (o1 : Int) := hpo1.trans hoff1
  have hpo0_nn : 0 ≤ po + d0 := by omega
  have hpo1_nn : 0 ≤ po + d1' := by omega
  have htoNat0 : (po + d0).toNat = o0 := by omega
  have htoNat1 : (po + d1').toNat = o1 := by omega
  let l0 : Loc := ⟨as, al, o0⟩
  let l1 : Loc := ⟨as, al, o1⟩
  let thM2 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [l0, l1] #[] }
  let thM1 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [l1] #[val0] }
  let thM0 : CTh := { th with t := t', pm := th.pm, stage := .mload ety vn line [] #[val0, val1] }
  let valVec : Val := .vec (#[val0, val1] ++ Array.replicate (vn - 2) (.undef ety))
  let thRes : CTh := GroupEval.resumed { th with t := t', pm := th.pm } (some valVec)
  have hgo2 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } k thM2 := fun k => by
    have h := GroupLink.go_matLoad (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he hnl hml hvs0 hmat has has3 hpo0_nn hpo1_nn k
    simpa only [thM2, l0, l1, htoNat0, htoNat1] using h
  have hgo1 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thM2 =
      .load l0 ((Concrete.codec c.L c.ftz).size ety) line thM2 fun th bs =>
        let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
        match (Concrete.codec c.L c.ftz).dec ety bs with
        | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
        | .error f => GroupEval.failed th f line := fun k =>
    GroupLink.go_mload_cons (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap (th := thM2) hth.spin rfl k
  have hgo0 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thM1 =
      .load l1 ((Concrete.codec c.L c.ftz).size ety) line thM1 fun th bs =>
        let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
        match (Concrete.codec c.L c.ftz).dec ety bs with
        | .ok v => { th with stage := .mload ety vn line [] (#[val0].push v) }
        | .error f => GroupEval.failed th f line := fun k =>
    GroupLink.go_mload_cons (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap (th := thM1) hth.spin rfl k
  have hgoNil : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thM0 =
      GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } k thRes := fun k =>
    GroupLink.go_mload_nil (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.spin (th := thM0) rfl k
  have hsvVec : SVOK V rv valVec := by
    simp only [rv, valVec, SVOK, Array.toList_append, Array.toList_replicate]
    exact ⟨hsv0, hsv1, svsOK_rep_unset V (vn - 2) _ (by simp)⟩
  have hgRes : GThOK V pl.th thRes :=
    gth_resumed_some hth hok hpend hsvVec (lane_of_stop hth he (step_lane hstep))
  have hw2 : WInv pl := by unfold WInv; simp only [pl, hwo2, hwo1, hwr2, hwr1]; exact hw
  obtain ⟨hgoRes, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf thRes Mm hgRes (hview2 ▸ hmem) hw2 hcont
  have hts_res : thRes.t.steps = th.t.steps + 1 := by
    simp only [thRes, GroupEval.resumed, resume_some]
    exact GroupLink.steps_of_stop he
  have hnx0 : nxOf M c p L.cap thM0 = nxOf M c p L.cap thRes := by
    unfold nxOf GroupEval.next
    rw [hgoNil L.cap]
    exact hgoRes L.cap (by omega)
  have hlr0 := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ety)
    (by omega) l0 line thM2
    (fun th bs =>
      let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
      match (Concrete.codec c.L c.ftz).dec ety bs with
      | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
      | .error f => GroupEval.failed th f line) Mm
  have hlr1 := GroupLink.load_run (nxOf M c p L.cap) (n := (Concrete.codec c.L c.ftz).size ety)
    (by omega) l1 line thM1
    (fun th bs =>
      let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
      match (Concrete.codec c.L c.ftz).dec ety bs with
      | .ok v => { th with stage := .mload ety vn line [] (#[val0].push v) }
      | .error f => GroupEval.failed th f line) Mm
  rw [hnsz0] at hlr0 hlr1
  have hu0 : (Concrete.codec c.L c.ftz).uninit n
      ⟨((List.range n).map fun i => Mm (l0.add i)).toArray⟩ = false :=
    GroupLink.uninit_eq c.L c.ftz (by simp [ByteArray.size])
  have hu1 : (Concrete.codec c.L c.ftz).uninit n
      ⟨((List.range n).map fun i => Mm (l1.add i)).toArray⟩ = false :=
    GroupLink.uninit_eq c.L c.ftz (by simp [ByteArray.size])
  have hgot0 : GroupEval.got (Concrete.codec c.L c.ftz) thM2 line n
      ⟨((List.range n).map fun i => Mm (l0.add i)).toArray⟩ = thM2 := by
    simp [GroupEval.got, hu0]
  have hgot1 : GroupEval.got (Concrete.codec c.L c.ftz) thM1 line n
      ⟨((List.range n).map fun i => Mm (l1.add i)).toArray⟩ = thM1 := by
    simp [GroupEval.got, hu1]
  have hdec0' : (Concrete.codec c.L c.ftz).dec ety
      ⟨((List.range n).map fun i => Mm (l0.add i)).toArray⟩ = .ok val0 := by
    simpa [l0] using hdec0
  have hdec1' : (Concrete.codec c.L c.ftz).dec ety
      ⟨((List.range n).map fun i => Mm (l1.add i)).toArray⟩ = .ok val1 := by
    simpa [l1] using hdec1
  have hgo1_cap : GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } L.cap thM2 =
      .load l0 ((Concrete.codec c.L c.ftz).size ety) line thM2 fun th bs =>
        let th := GroupEval.got (Concrete.codec c.L c.ftz) th line ((Concrete.codec c.L c.ftz).size ety) bs
        match (Concrete.codec c.L c.ftz).dec ety bs with
        | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
        | .error f => GroupEval.failed th f line := by
    have h := hgo1 (L.cap - 1)
    rwa [show L.cap - 1 + 1 = L.cap by omega] at h
  have hstep0 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) n (⟨nxOf M c p L.cap thM1, 0, #[]⟩, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = l0.add i) := by
    have hnxTh : nxOf M c p L.cap th =
        .load l0 n line thM2 fun th bs =>
          let th := GroupEval.got (Concrete.codec c.L c.ftz) th line n bs
          match (Concrete.codec c.L c.ftz).dec ety bs with
          | .ok v => { th with stage := .mload ety vn line [l1] (#[].push v) }
          | .error f => GroupEval.failed th f line := by
      unfold nxOf GroupEval.next
      rw [hgo2 L.cap, hgo1_cap, hnsz0]
    rw [hnxTh]
    have hpush0 : (#[] : Array Val).push val0 = #[val0] := rfl
    simpa only [hnsz0, hgot0, hdec0', hpush0, thM2, thM1] using hlr0
  have hstep1 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap thM1, 0, #[]⟩, Mm) n (⟨nxOf M c p L.cap thRes, 0, #[]⟩, Mm)
      (fun _ => False) (fun a => ∃ i < n, a = l1.add i) := by
    have hnxM1 : nxOf M c p L.cap thM1 =
        .load l1 n line thM1 fun th bs =>
          let th := GroupEval.got (Concrete.codec c.L c.ftz) th line n bs
          match (Concrete.codec c.L c.ftz).dec ety bs with
          | .ok v => { th with stage := .mload ety vn line [] (#[val0].push v) }
          | .error f => GroupEval.failed th f line := by
      unfold nxOf GroupEval.next; rw [hgo0 L.cap, hnsz0]
    rw [hnxM1, ← hnx0]
    have hpush1 : (#[val0] : Array Val).push val1 = #[val0, val1] := rfl
    simpa only [hnsz0, hgot1, hdec1', hpush1, thM1, thM0] using hlr1
  have hadd0 : ∀ i, l0.add i = ⟨as, al, o0 + i⟩ := fun i => by simp [l0, Loc.add]
  have hadd1 : ∀ i, l1.add i = ⟨as, al, o1 + i⟩ := fun i => by simp [l1, Loc.add]
  refine ⟨fun f hf => ?_, n + (n + k), x', M',
    fun a => False ∨ (False ∨ W a),
    fun a => (∃ i < n, a = l0.add i) ∨ ((∃ i < n, a = l1.add i) ∨ R a),
    GroupLink.Steps.trans _ hstep0 (GroupLink.Steps.trans _ hstep1 hst),
    ?_, ?_, ?_, hM, hun, hend⟩
  · cases f with
    | zero => omega
    | succ f1 =>
      cases f1 with
      | zero => omega
      | succ f2 =>
        dsimp only [yprog]
        rw [hgo2 (f2 + 1), hgo1 f2]
        unfold nxOf GroupEval.next
        rw [hgo2 L.cap, hgo1_cap]
  · rintro a (h | h | h)
    · exact h.elim
    · exact h.elim
    · exact hW a h
  · rintro a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h)
    · rw [hadd0]
      obtain ⟨hr, hrc⟩ := hrd0 i hi
      exact .inl ⟨(hext q hq).1.reads _ (e3.reads _ (e2.reads _ hr)),
        (hwm q hq _).2 (hrc2 V mf (hV.mono sEnd) _ hrc)⟩
    · rw [hadd1]
      obtain ⟨hr, hrc⟩ := hrd1 i hi
      exact .inl ⟨(hext q hq).1.reads _ (e3.reads _ hr), (hwm q hq _).2 hrc⟩
    · exact hR a h
  · rintro a ((h | h | h) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h))
    · exact h.elim
    · exact h.elim
    · exact hB a (.inl h)
    · exact ⟨S, hSz, by simp [l0, Loc.add]; omega⟩
    · exact ⟨S, hSz, by simp [l1, Loc.add]; omega⟩
    · exact hB a (.inr h)

/-- `explore` after `air.simdgroup_matrix_8x8_store`. -/
theorem ex_matStore (hc : ProgOK c p) (hcap : 0 < L.cap) (hinit : InitOK init tg m0)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {stop : Option (Nat × Nat × Nat)}
    {pa p' p'' : Path} {d d' d1 d2 dEnd : Dag} {ps : Array (Path × PEnd)}
    {ety : Ty} {as al S n : Nat} {v0 v1 : SV} {off0 off1 : Arg} {th1 : STh}
    {obls' : Array (Arg × String)} {mk : Arg → DM SV}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } =
      .ok (.matStore ety v0 v1 (.ptr as al off0) (.ptr as al off1) th1, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (has : 0 < as) (has3 : as ≤ 3)
    (hSz : L.sizes.get? (as, al) = some S)
    (hsc : scalarOf ety = some (n, mk))
    (hm0 : (matStoreElem shared init as al S n ety v0 off0 { pa with obls := obls' }).run d' = .ok (.ok p', d1))
    (hm1 : (matStoreElem shared init as al S n ety v1 off1 p').run d1 = .ok (.ok p'', d2))
    (IH : ExOK M c p L shared tg m0 stop { p'' with th := th1 } d2 dEnd ps) :
    ExOK M c p L shared tg m0 stop pa d dEnd ps := by
  obtain ⟨hsub, hobl0⟩ := step_ext hstep
  have hS' := hS _ _ hSz
  obtain ⟨s0, e1, _, hcond1, hrd1, hrc1, hrg1, hwc1, hsem0⟩ := matStoreElem_ok (c := c) hinit hS' hsc hm0
  obtain ⟨s1, e2, _, hcond2, hrd2, hrc2, hrg2, hwc2, hsem1⟩ := matStoreElem_ok (c := c) hinit hS' hsc hm1
  have e0 : Ext pa { pa with obls := obls' } :=
    ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  let pl : Path := { p'' with th := th1 }
  have e3 : Ext p'' pl := ⟨⟨#[], by simp [pl]⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
  have eAll : Ext pa pl := ((e0.trans e1).trans e2).trans e3
  obtain ⟨sEnd, hext, hall⟩ := IH
  refine ⟨hsub.trans (s0.trans (s1.trans sEnd)), fun q hq => ⟨eAll.trans (hext q hq).1, (hext q hq).2⟩,
    fun V mf hV => ?_⟩
  obtain ⟨cov, pw, hwm, fol⟩ := hall V mf hV
  refine ⟨fun h => cov (fun x hx => h x (by rw [show pl.conds = pa.conds from by simp [pl, hcond2, hcond1]] at hx; exact hx)),
    pw, fun q hq l => ⟨fun hl => (hwm q hq l).1 (hwc2 V mf (hV.mono sEnd) l (hwc1 V mf (hV.mono (s1.trans sEnd)) l hl)),
      fun hl => (hwm q hq l).2 (by simp only [hrc2, hrc1]; exact hl)⟩,
    fun q hq hpc hob hnf th Mm hth hmem hw hcont => ?_⟩
  have hob_pl : ∀ o ∈ pl.obls, holds V o.1 := fun o h => hob o ((hext q hq).1.obls o h)
  have hob_p'' : ∀ o ∈ p''.obls, holds V o.1 := fun o h => hob_pl o (e3.obls o h)
  have hob_p' : ∀ o ∈ p'.obls, holds V o.1 := fun o h => hob_p'' o (e2.obls o h)
  have hob_step : ∀ o ∈ obls', holds V o.1 := fun o h => hob_p' o (e1.obls o h)
  obtain ⟨⟨_, t', name, rty, vs, line, as', al', off0', off1', d0, d1', es, he, hnl, hnml, hms,
      hvs0, hleaf, hv0, hv1, hp0, hp1, _, _, _, ⟨po, hvs1, hmat, hpo0, hpo1⟩, hok⟩, hlt⟩ :=
    step_follow hc hcap hstep hsteps (s0.trans (s1.trans sEnd)) hV hob_step hth
  cases hp0; cases hp1
  have hview0 : PView { pa with obls := obls' } shared = PView pa shared := rfl
  have hw0 : WInv { pa with obls := obls' } := hw
  obtain ⟨o0, bs0, hoff0, ho0S, hbs0_pos, hbs0_sz, henc0, hsz0, hwo0, hmem1, hun0⟩ :=
    hsem0 V mf (hV.mono (s1.trans sEnd)) hob_p' (es.getD 0 default) hv0 Mm (hview0 ▸ hmem) hw0
  have hw1 : WInv p' := e1.winv hw0
  let M1 := writeN Mm ⟨as, al, o0⟩ bs0 bs0.size
  obtain ⟨o1, bs1, hoff1, ho1S, hbs1_pos, hbs1_sz, henc1, hsz1, hwo1, hmem2, hun1⟩ :=
    hsem1 V mf (hV.mono sEnd) hob_p'' (es.getD 1 default) hv1 M1 hmem1 hw1
  have hw2 : WInv pl := e3.winv (e2.winv hw1)
  have hview2 : PView pl shared = PView p'' shared := rfl
  let M2 := writeN M1 ⟨as, al, o1⟩ bs1 bs1.size
  have hpo0_eq : po + d0 = (o0 : Int) := hpo0.trans hoff0
  have hpo1_eq : po + d1' = (o1 : Int) := hpo1.trans hoff1
  have hpo0_nn : 0 ≤ po + d0 := by omega
  have hpo1_nn : 0 ≤ po + d1' := by omega
  have htoNat0 : (po + d0).toNat = o0 := by omega
  have htoNat1 : (po + d1').toNat = o1 := by omega
  let l0 : Loc := ⟨as, al, o0⟩
  let l1 : Loc := ⟨as, al, o1⟩
  let thS1 : CTh := { th with t := t', pm := th.pm, stage := .stores [(l1, bs1)] line }
  let thRes : CTh := GroupEval.resumed { th with t := t', pm := th.pm } none
  have hgoS0 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) th = .store l0 bs0 line thS1 := fun k => by
    have h := GroupLink.go_matStore (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap hth.stage hth.spin hth.cap hlt he hnl hnml hms hvs0 hleaf hvs1 hmat has has3
      hpo0_nn hpo1_nn henc0 hsz0 henc1 hsz1 k
    simpa only [thS1, l0, l1, htoNat0, htoNat1] using h
  have hgoS1 : ∀ k, GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
      L.cap { p with yieldShared := true } (k + 1) thS1 = .store l1 bs1 line thRes := fun k =>
    GroupLink.go_stores_single (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
      L.cap (th := thS1) hth.spin rfl k
  have hsr0 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) bs0.size (⟨nxOf M c p L.cap thS1, 0, #[]⟩, M1)
      (fun a => ∃ i < bs0.size, a = l0.add i) (fun _ => False) := by
    have hnx0 : nxOf M c p L.cap th = .store l0 bs0 line thS1 := by
      unfold nxOf GroupEval.next; exact hgoS0 L.cap
    rw [hnx0]
    simpa only [M1, l0] using GroupLink.store_run (nxOf M c p L.cap) hbs0_pos l0 line thS1 Mm
  have hsr1 : GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
      (⟨nxOf M c p L.cap thS1, 0, #[]⟩, M1) bs1.size (⟨nxOf M c p L.cap thRes, 0, #[]⟩, M2)
      (fun a => ∃ i < bs1.size, a = l1.add i) (fun _ => False) := by
    have hnx1 : nxOf M c p L.cap thS1 = .store l1 bs1 line thRes := by
      unfold nxOf GroupEval.next; exact hgoS1 L.cap
    rw [hnx1]
    simpa only [M2, l1] using GroupLink.store_run (nxOf M c p L.cap) hbs1_pos l1 line thRes M1
  have hgRes : GThOK V pl.th thRes :=
    gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))
  obtain ⟨_, k, x', M', W, R, hst, hW, hR, hB, hM, hun, hend⟩ :=
    fol q hq hpc hob hnf thRes M2 hgRes (hview2 ▸ hmem2) hw2 hcont
  have hadd0 : ∀ i, l0.add i = ⟨as, al, o0 + i⟩ := fun i => by simp [l0, Loc.add]
  have hadd1 : ∀ i, l1.add i = ⟨as, al, o1 + i⟩ := fun i => by simp [l1, Loc.add]
  refine ⟨fun f hf => ?_, bs0.size + (bs1.size + k), x', M',
    fun a => (∃ i < bs0.size, a = l0.add i) ∨ ((∃ i < bs1.size, a = l1.add i) ∨ W a),
    fun a => False ∨ (False ∨ R a),
    GroupLink.Steps.trans _ hsr0 (GroupLink.Steps.trans _ hsr1 hst),
    ?_, ?_, ?_, hM, ?_, hend⟩
  · cases f with
    | zero => omega
    | succ f' =>
      dsimp only [yprog]
      rw [hgoS0 f']
      unfold nxOf GroupEval.next
      exact (hgoS0 L.cap).symm
  · rintro a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h)
    · rw [hadd0]
      obtain ⟨hwo', hwc'⟩ := hwo0 i (by omega)
      exact ⟨(hext q hq).1.worder _ (e3.worder _ (e2.worder _ hwo')),
        (hwm q hq _).1 (hwc2 V mf (hV.mono sEnd) _ hwc')⟩
    · rw [hadd1]
      obtain ⟨hwo', hwc'⟩ := hwo1 i (by omega)
      exact ⟨(hext q hq).1.worder _ (e3.worder _ hwo'), (hwm q hq _).1 hwc'⟩
    · exact hW a h
  · rintro a (h | h | h)
    · exact h.elim
    · exact h.elim
    · exact hR a h
  · rintro a ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h) | (h | h | h))
    · exact ⟨S, hSz, by simp [l0, Loc.add]; omega⟩
    · exact ⟨S, hSz, by simp [l1, Loc.add]; omega⟩
    · exact hB a (.inl h)
    · exact h.elim
    · exact h.elim
    · exact hB a (.inr h)
  · intro a ha
    have ha_p'' : a ∉ p''.worder := fun h => ha ((hext q hq).1.worder _ (e3.worder _ h))
    have ha_p' : a ∉ p'.worder := fun h => ha_p'' (e2.worder _ h)
    rw [hun a ha]
    exact (hun1 a ha_p'').trans (hun0 a ha_p')

set_option maxHeartbeats 600000 in
/-- **`exploreUntil`** (soundness with acyclic diamond IPDOM merging and bounded loop unrolling). -/
theorem exploreUntil_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63) :
    ∀ fuel (stop : Option (Nat × Nat × Nat)) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd)),
    (exploreUntil c L shared init stop fuel pa).run d = .ok (ps, d1) →
    ExOK M c p L shared tg m0 stop pa d d1 ps
  | 0, _, pa, d, d1, ps, hx => by
    rw [exploreUntil] at hx
    exact (DM.throw_ok hx).elim
  | fuel + 1, stop, pa, d, d1, ps, hx => by
    have IHany := exploreUntil_sim hc hcap hinit hS fuel
    have IH := IHany stop
    rw [exploreUntil] at hx
    rcases (by
      cases hhit : hitStop stop pa.th with
      | some e =>
        rw [hhit] at hx
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        cases stop with
        | none => simp [hitStop] at hhit
        | some st =>
          rcases st with ⟨sfn, spc, sdp⟩
          simp only [hitStop] at hhit
          split at hhit
          · cases hhit; exact Or.inl ex_join_stop
          · cases hhit
      | none =>
        rw [hhit] at hx
        exact Or.inr hx
      : ExOK M c p L shared tg m0 stop pa d d1 ps ∨ _) with hdone | hx
    · exact hdone
    by_cases hsteps : 2 * pa.th.steps > L.cap
    · simp only [hsteps, ↓reduceIte] at hx
      obtain ⟨_, _, h1, _⟩ := DM.bind_ok hx
      exact (DM.throw_ok h1).elim
    simp only [hsteps, ↓reduceIte] at hx
    obtain ⟨⟨o, obls'⟩, d', h1, hx⟩ := DM.bind_ok hx
    have hstep := runSM_ok h1
    dsimp only at hx
    cases ho : o with
    | next th1 =>
      rw [ho] at hstep hx
      exact ex_next hc hcap hstep hsteps (IH _ _ _ _ hx)
    | branch x t f =>
      rw [ho] at hstep hx
      obtain ⟨nx, d2, hn, hx⟩ := DM.bind_ok hx
      split at hx
      · rename_i hcx
        exact ex_branch_pruned hc hcap true hstep hsteps (DM.dm_ok hn)
          (Array.contains_iff_mem.mp hcx) (IH _ _ _ _ hx)
      split at hx
      · rename_i hcnx
        exact ex_branch_pruned hc hcap false hstep hsteps (DM.dm_ok hn)
          (Array.contains_iff_mem.mp hcnx) (IH _ _ _ _ hx)
      have hfallback : ∀ (dM : Dag), d2.Sub dM →
          (if pa.visits.getD (pa.th.fn, pa.th.pc) 0 ≥ L.maxVisits then
            pure #[pathFault { pa with obls := obls' } "symbolic loop unroll bound exceeded"]
          else do
            let visits' := pa.visits.insert (pa.th.fn, pa.th.pc) (pa.visits.getD (pa.th.fn, pa.th.pc) 0 + 1)
            let a ← exploreUntil c L shared init stop fuel
              { pa with th := t, conds := pa.conds.push x, obls := obls', visits := visits' }
            let b ← exploreUntil c L shared init stop fuel
              { pa with th := f, conds := pa.conds.push nx, obls := obls', visits := visits' }
            if a.size + b.size > L.maxPaths then throw "too many paths"
            pure (a ++ b)).run dM = .ok (ps, d1) →
          ExOK M c p L shared tg m0 stop pa d d1 ps := by
        intro dM hsM hfb
        split at hfb
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hfb
          obtain ⟨hsub, hobl⟩ := step_ext hstep
          obtain ⟨sn, _⟩ := not1_val (DM.dm_ok hn)
          have e0 : Ext pa { pa with obls := obls' } :=
            ⟨⟨#[], by simp⟩, hobl, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
          exact ex_fault (hsub.trans (sn.trans hsM)) e0 rfl rfl (fun _ _ h => h)
        · obtain ⟨a, d3, ha, hfb⟩ := DM.bind_ok hfb
          obtain ⟨b, d4, hb, hfb⟩ := DM.bind_ok hfb
          split at hfb
          · exact (DM.throw_ok (DM.bind_ok hfb).choose_spec.choose_spec.1).elim
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hfb
          exact ex_branch hc hcap hstep hsteps (DM.dm_ok hn) hsM (IH _ _ _ _ ha) (IH _ _ _ _ hb)
      split at hx
      · rename_i jpc _
        split at hx
        · obtain ⟨a, d3, ha, hx⟩ := DM.bind_ok hx
          obtain ⟨b, d4, hb, hx⟩ := DM.bind_ok hx
          split at hx
          · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
          obtain ⟨merged?, dM, hmj, hx⟩ := DM.bind_ok hx
          have hIa := IHany _ _ _ _ _ ha
          have hIb := IHany _ _ _ _ _ hb
          cases merged? with
          | merged pm =>
            exact ex_diamond hc hcap hinit hstep hsteps (DM.dm_ok hn) hIa hIb hmj (IH _ _ _ _ hx)
          | allFault pm =>
            obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            unfold tryMergeJoin at hmj
            dsimp only at hmj
            split at hmj
            rotate_left
            · obtain ⟨h, _⟩ := DM.pure_ok hmj; cases h
            obtain ⟨acc, d4a, hfold, hmj⟩ := DM.bind_ok hmj
            split at hmj
            · obtain ⟨hEq, rfl⟩ := DM.pure_ok hmj
              cases hEq
              obtain ⟨sfold, hO0, hR0, _, hG0, _, _, _, _⟩ :=
                mergeJoin_fold (m0 := m0)
                  (acc0 := { obls := obls', reads := pa.reads, regions := pa.regions, live := #[] })
                  rfl hfold
              obtain ⟨hsub, hobl⟩ := step_ext hstep
              obtain ⟨sn, _⟩ := not1_val (DM.dm_ok hn)
              have e0 : Ext pa { pa with obls := acc.obls, reads := acc.reads, regions := acc.regions } :=
                ⟨⟨#[], by simp⟩, fun o ho => hO0 o (hobl o ho), fun _ h => h, hR0, hG0, id⟩
              exact ex_fault (hsub.trans (sn.trans (hIa.1.trans (hIb.1.trans sfold)))) e0 rfl rfl (fun _ _ h => h)
            · obtain ⟨d0, d4a', hget, hmj⟩ := DM.bind_ok hmj
              have hd0 : d0 = d4a ∧ d4a' = d4a := by
                change Except.ok (d4a, d4a) = Except.ok (d0, d4a') at hget
                simp only [Except.ok.injEq, Prod.mk.injEq] at hget
                exact ⟨hget.1.symm, hget.2.symm⟩
              obtain ⟨hd01, hd02⟩ := hd0; subst d0; subst d4a'
              cases hbuild : (mergeJoinBuild shared init { pa with obls := obls' }
                  (.join pa.th.fn jpc pa.th.stack.length) acc).run d4a with
              | error err =>
                rw [hbuild] at hmj
                obtain ⟨h, _⟩ := DM.pure_ok hmj; cases h
              | ok res =>
                rcases res with ⟨pm', dM'⟩
                rw [hbuild] at hmj
                obtain ⟨_, dM'', _, hmj⟩ := DM.bind_ok hmj
                obtain ⟨h, _⟩ := DM.pure_ok hmj; cases h
          | fallback =>
            have hsM : d2.Sub dM := by
              unfold tryMergeJoin at hmj
              dsimp only at hmj
              split at hmj
              rotate_left
              · obtain ⟨_, rfl⟩ := DM.pure_ok hmj
                exact hIa.1.trans hIb.1
              obtain ⟨acc, d4a, hfold, hmj⟩ := DM.bind_ok hmj
              split at hmj
              · obtain ⟨h, _⟩ := DM.pure_ok hmj; cases h
              obtain ⟨sfold, _⟩ :=
                mergeJoin_fold (m0 := m0)
                  (acc0 := { obls := obls', reads := pa.reads, regions := pa.regions, live := #[] })
                  rfl hfold
              obtain ⟨d0, d4a', hget, hmj⟩ := DM.bind_ok hmj
              have hd0 : d0 = d4a ∧ d4a' = d4a := by
                change Except.ok (d4a, d4a) = Except.ok (d0, d4a') at hget
                simp only [Except.ok.injEq, Prod.mk.injEq] at hget
                exact ⟨hget.1.symm, hget.2.symm⟩
              obtain ⟨hd01, hd02⟩ := hd0; subst d0; subst d4a'
              cases hbuild : (mergeJoinBuild shared init { pa with obls := obls' }
                  (.join pa.th.fn jpc pa.th.stack.length) acc).run d4a with
              | error err =>
                rw [hbuild] at hmj
                obtain ⟨_, rfl⟩ := DM.pure_ok hmj
                exact hIa.1.trans (hIb.1.trans sfold)
              | ok res =>
                rcases res with ⟨pm', dM'⟩
                rw [hbuild] at hmj
                obtain ⟨_, dM'', _, hmj⟩ := DM.bind_ok hmj
                obtain ⟨h, _⟩ := DM.pure_ok hmj; cases h
            exact hfallback dM hsM hx
        · exact hfallback d2 (Dag.Sub.refl _) hx
      · exact hfallback d2 (Dag.Sub.refl _) hx
    | switch cs dflt =>
      rw [ho] at hstep hx
      exact ex_switch hc hcap hstep hsteps IH hx
    | done =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      refine ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf th hth hlt hs => ?_
      obtain ⟨t', rv, pm', he⟩ := hs
      have := GroupLink.next_done (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he
      refine ⟨fun f hf => ?_, _, by unfold nxOf; rw [this]⟩
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog]
        exact GroupLink.go_done (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap hth.stage hth.spin hth.cap hlt he f'
    | fault why =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf => (hnf _ rfl).elim
    | barrier prio line th1 =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      refine ex_end hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf th hth hlt hs => ?_
      obtain ⟨t', args, he, hok⟩ := hs
      have := GroupLink.next_barrier (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
        L.cap hth.stage hth.spin hth.cap hlt he
      refine ⟨fun f hf => ?_, GroupEval.resumed { th with t := t', pm := th.pm } none, _,
        by unfold nxOf; rw [this], gth_resumed_none hth hok (lane_of_stop hth he (step_lane hstep))⟩
      cases f with
      | zero => omega
      | succ f' =>
        dsimp only [yprog]
        exact GroupLink.go_barrier (M := M) (Concrete.ops c.L c.ftz) p (Concrete.codec c.L c.ftz)
          L.cap hth.stage hth.spin hth.cap hlt he f'
    | coll site prio coll args dst th1 =>
      rw [ho] at hstep hx
      obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
      refine ex_end hc hcap hstep hsteps (by simp)
        fun V mf hV hob hnf th hth hlt hs => ?_
      obtain ⟨t', cargs, hcase, hok⟩ := hs
      rcases hcase with ⟨rfl, rfl, rfl, bargs, he⟩ | ⟨name, rty, consts, he, hco, hargs, hvoid, hnvoid⟩
      · have hnx := GroupLink.next_coll_barrier (M := M) (Concrete.ops c.L c.ftz) p
          (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he
        refine ⟨fun f hf => ?_, { th with t := t', pm := th.pm }, #[], _,
          by unfold nxOf; rw [hnx], trivial, ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_stop hth he (step_lane hstep)⟩,
          fun s hs' _ => gth_resumed_none hs' hs'.t hs'.lane⟩
        cases f with
        | zero => omega
        | succ f' =>
          dsimp only [yprog]
          exact GroupLink.go_coll_barrier (M := M) (Concrete.ops c.L c.ftz) p
            (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he f'
      · have hnx := GroupLink.next_coll_simd (M := M) (Concrete.ops c.L c.ftz) p
          (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he hco
        refine ⟨fun f hf => ?_, { th with t := t', pm := th.pm }, cargs, _,
          by unfold nxOf; rw [hnx], hargs, ⟨hok, hth.stage, hth.spin, hth.cap, lane_of_stop hth he (step_lane hstep)⟩, fun s hs' o => ?_⟩
        · cases f with
          | zero => omega
          | succ f' =>
            dsimp only [yprog]
            exact GroupLink.go_coll_simd (M := M) (Concrete.ops c.L c.ftz) p
              (Concrete.codec c.L c.ftz) L.cap hth.stage hth.spin hth.cap hlt he hco f'
        · cases hv : (rty == .void) with
          | true =>
            have hdst : dst = none := hvoid hv
            subst hdst
            simp only [hv, ↓reduceIte]
            have hg := gth_resumed_none hs' hs'.t hs'.lane
            exact ⟨hg.t, hg.stage, hg.spin, hg.cap, hg.lane⟩
          | false =>
            have hdst : dst = some t'.pending := hnvoid hv
            subst hdst
            intro sv' hsv'
            simp only [hv, Bool.false_eq_true, ↓reduceIte]
            have hg := gth_resumed_some hs' hs'.t rfl hsv' hs'.lane
            exact ⟨hg.t, hg.stage, hg.spin, hg.cap, hg.lane⟩
    | matLoad ety vn p0 p1 dst th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as al off0
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as1 al1 off1
      split at hx
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      rename_i hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨rfl, rfl⟩, has⟩, has3⟩, hvn⟩ := hchk
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i S hSz
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i n mk hsc
      obtain ⟨r0, dM1, hr0, hx⟩ := DM.bind_ok hx
      cases r0 with
      | error why =>
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        have hdEq := matLoadElem_err hr0
        subst hdEq
        obtain ⟨hsub, hobl0⟩ := step_ext hstep
        have e0 : Ext pa { pa with obls := obls' } :=
          ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
        exact ex_fault_gen hsub e0 rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      | ok res0 =>
        rcases res0 with ⟨v0, p'⟩
        obtain ⟨r1, dM2, hr1, hx⟩ := DM.bind_ok hx
        cases r1 with
        | error why =>
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          have hdEq := matLoadElem_err hr1
          subst hdEq
          obtain ⟨hsub, hobl0⟩ := step_ext hstep
          obtain ⟨s0, e1, _, hcond1, _, _, hwc1, hrc1, _⟩ := matLoadElem_ok (c := c) hinit (hS _ _ hSz) hsc hr0
          have e0 : Ext pa { pa with obls := obls' } :=
            ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
          exact ex_fault_gen (hsub.trans s0) (e0.trans e1) hcond1
            (fun _ _ _ l h => hwc1.symm ▸ h) (fun V mf hV l h => hrc1 V mf hV l h)
        | ok res1 =>
          rcases res1 with ⟨v1, p''⟩
          exact ex_matLoad hc hcap hinit hS hstep hsteps has has3 hvn hSz hsc hr0 hr1 (IH _ _ _ _ hx)
    | matStore ety v0 v1 p0 p1 th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as al off0
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as1 al1 off1
      split at hx
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      rename_i hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨rfl, rfl⟩, has⟩, has3⟩ := hchk
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i S hSz
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i n mk hsc
      obtain ⟨r0, dM1, hr0, hx⟩ := DM.bind_ok hx
      cases r0 with
      | error why =>
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        have hdEq := matStoreElem_err hr0
        subst hdEq
        obtain ⟨hsub, hobl0⟩ := step_ext hstep
        have e0 : Ext pa { pa with obls := obls' } :=
          ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
        exact ex_fault_gen hsub e0 rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      | ok p' =>
        obtain ⟨r1, dM2, hr1, hx⟩ := DM.bind_ok hx
        cases r1 with
        | error why =>
          obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          have hdEq := matStoreElem_err hr1
          subst hdEq
          obtain ⟨hsub, hobl0⟩ := step_ext hstep
          obtain ⟨s0, e1, _, hcond1, _, hrc1, _, hwc1, _⟩ := matStoreElem_ok (c := c) hinit (hS _ _ hSz) hsc hr0
          have e0 : Ext pa { pa with obls := obls' } :=
            ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, fun _ h => h, fun _ h => h, id⟩
          exact ex_fault_gen (hsub.trans s0) (e0.trans e1) hcond1
            (fun V mf hV l h => hwc1 V mf hV l h) (fun _ _ _ l h => hrc1.symm ▸ h)
        | ok p'' =>
          exact ex_matStore hc hcap hinit hS hstep hsteps has has3 hSz hsc hr0 hr1 (IH _ _ _ _ hx)
    | pload ty ptr dst th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i al off
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      split at hx
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      rename_i hrange
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
      obtain ⟨hlo, hhi⟩ := hrange
      have hidx : al - th1.priv.base < th1.priv.allocs.size := by omega
      have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base] :=
        getElem!_pos th1.priv.allocs (al - th1.priv.base) hidx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i hnlv
      have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by
        rw [ha_eq] at hnlv; simpa using hnlv
      split at hx
      · rename_i n mk hsc
        cases off with
        | imm o =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i ho63 hon
          rw [ha_eq] at hon hx
          obtain ⟨acc, d2, hcat, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d3, hmk, hx⟩ := DM.bind_ok hx
          have hn0 := (priv_load_scalar c.L c.ftz hsc hmk).1
          have hsmk := (priv_load_scalar c.L c.ftz hsc hmk).2.1
          obtain ⟨scat, vcat⟩ := concatBytes_val (by simp; exact hn0) hcat
          have hI := IH _ _ _ _ hx
          refine ex_pload (pl := { pa with obls := obls', th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
            hc hcap hstep hsteps hsc hlo hhi hlv scat hmk rfl rfl (fun _ h => h)
            rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf hV _ => ?_) hI
          refine ⟨o, imm_toInt (by omega), by omega, ?_⟩
          have hv := vcat V m0 mf (hV.mono (hsmk.trans hI.1))
          rw [Array.size_map, Array.size_range] at hv
          rw [hv]; congr 1
          simp [vals8]
        | node id =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · exact (DM.throw_ok hx).elim
          rename_i hSn hS63
          rw [ha_eq] at hSn hS63 hx
          obtain ⟨⟨hitOf, more⟩, d2, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨acc, d3, hacc, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d4, hmk, hx⟩ := DM.bind_ok hx
          have hn0 := (priv_load_scalar c.L c.ftz hsc hmk).1
          have hsmk := (priv_load_scalar c.L c.ftz hsc hmk).2.1
          have hI := IH _ _ _ _ hx
          let a := th1.priv.allocs[al - th1.priv.base]
          have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
          have haSn : n ≤ a.size := by dsimp only [a]; omega
          obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
            hn0 (by omega) hgen
          have hh' : ∀ j d a' d', (hitOf j).run d = .ok (a', d') → d.Sub d' ∧
              ∀ V mf, d'.Cons V m0 mf → (holds V a' ↔ Hit V j) :=
            fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
          obtain ⟨sg2, _, hgv⟩ := gather_val (w := 8 * n) (m0 := m0)
            (word := fun j => concatBytes ((Array.range n).map fun i => a.bytes.getD (j * n + i) (.imm 0)))
            Hit
            (fun V j => BitVec.ofNat (8 * n) (leL ((List.range n).map fun i =>
              ((a.bytes.getD (j * n + i) (.imm 0)).val V 8).toNat)))
            (fun _ => True) hh'
            (fun j d a' d' _ e => by
              obtain ⟨sc, vc⟩ := concatBytes_val (by simp; exact hn0) e
              refine ⟨sc, trivial, fun V mf hc => ?_⟩
              apply BitVec.eq_of_toNat_eq
              have hv := vc V m0 mf hc
              rw [Array.size_map, Array.size_range] at hv
              rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
              · congr 1; simp [vals8]
              · have := leL_lt ((List.range n).map fun i => ((a.bytes.getD (j * n + i) (.imm 0)).val V 8).toNat)
                  (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact BitVec.isLt _)
                simpa using this) hacc
          refine ex_pload (pl := { pa with obls := obls' ++ more, th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
            hc hcap hstep hsteps hsc hlo hhi hlv (sg.trans sg2) hmk rfl rfl
            (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
            (fun V mf hV hob => ?_) hI
          obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sg2.trans (hsmk.trans hI.1)))
            (fun o h => hob o (Array.mem_append.mpr (.inr h)))
          have hj0n : j0 * n + n ≤ a.size := by
            have := Nat.div_mul_le_self a.size n
            have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
            rw [Nat.succ_mul] at this; omega
          refine ⟨j0 * n, hoff, hj0n, ?_⟩
          rw [hgv V mf (hV.mono (hsmk.trans hI.1)) j0 hj0 hhit0 hlt0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
          have := leL_lt ((List.range n).map fun i => ((a.bytes.getD (j0 * n + i) (.imm 0)).val V 8).toNat)
            (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact BitVec.isLt _)
          simpa using this
      · split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i n hcsz
        cases off with
        | imm o =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i ho63 hon
          rw [ha_eq] at hon hx
          obtain ⟨sv, d2, hdec, hx⟩ := DM.bind_ok hx
          have hI := IH _ _ _ _ hx
          refine ex_pload_comp
            (pl := { pa with obls := obls', th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
            hc hcap hstep hsteps hcsz (by simp) hlo hhi hlv (Dag.Sub.refl _) hdec
            rfl rfl (fun _ h => h) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
            (fun V mf _ _ => ⟨o, imm_toInt (by omega), by omega, fun i hi => by
              rw [getElem!_pos _ i (by rw [Array.size_map, Array.size_range]; exact hi),
                Array.getElem_map, Array.getElem_range]⟩) hI
        | node id =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · exact (DM.throw_ok hx).elim
          rename_i hSn hS63
          rw [ha_eq] at hSn hS63 hx
          obtain ⟨⟨hitOf, more⟩, d2, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨bs, d3, hgb, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d4, hdec, hx⟩ := DM.bind_ok hx
          have hn0 := (codecSize_ok c.L c.ftz hcsz).1
          have hI := IH _ _ _ _ hx
          let a := th1.priv.allocs[al - th1.priv.base]
          have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
          have haSn : n ≤ a.size := by dsimp only [a]; omega
          obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
            hn0 (by omega) hgen
          have hh' : ∀ j d a' d', (hitOf j).run d = .ok (a', d') → d.Sub d' ∧
              ∀ V mf, d'.Cons V m0 mf → (holds V a' ↔ Hit V j) :=
            fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
          obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Unit) (m0 := m0) Hit
            (fun _ _ => True) (fun _ V off => ((a.bytes.getD off (.imm 0)).val V 8).toNat)
            hh' (fun off d a' d' e => by
              obtain ⟨rfl, rfl⟩ := DM.pure_ok e
              exact ⟨Dag.Sub.refl _, fun _ _ _ _ _ => rfl⟩) hgb
          have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
          refine ex_pload_comp
            (pl := { pa with obls := obls' ++ more, th := { th1 with regs := th1.regs.setIfInBounds dst sv } })
            hc hcap hstep hsteps hcsz hbsz hlo hhi hlv (sg.trans sgb) hdec
            rfl rfl (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
            (fun V mf hV hob => ?_) hI
          obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sgb.trans (hsdec.trans hI.1)))
            (fun o h => hob o (Array.mem_append.mpr (.inr h)))
          have hj0n : j0 * n + n ≤ a.size := by
            have := Nat.div_mul_le_self a.size n
            have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
            rw [Nat.succ_mul] at this; omega
          refine ⟨j0 * n, hoff, hj0n, fun i hi => ?_⟩
          exact (vgb V mf (hV.mono (hsdec.trans hI.1)) () trivial j0 hj0 hhit0 hlt0 i hi).symm
    | pstore ty v ptr th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i al off
      by_cases hal0 : al = 0
      · simp only [hal0, beq_self_eq_true, ↓reduceIte] at hx
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      simp only [beq_false_of_ne hal0, Bool.false_eq_true, ↓reduceIte] at hx
      split at hx
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      rename_i hrange
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
      obtain ⟨hlo, hhi⟩ := hrange
      have hidx : al - th1.priv.base < th1.priv.allocs.size := by omega
      have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base] :=
        getElem!_pos th1.priv.allocs (al - th1.priv.base) hidx
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i hnlv
      have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by
        rw [ha_eq] at hnlv; simpa using hnlv
      split at hx
      · rename_i n mk hsc
        cases off with
        | imm o =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i ho63 hon
          rw [ha_eq] at hon
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
          obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
          rw [setBytes_eq_set! th1.priv al _ hlo hhi, ha_eq] at hx
          have hI := IH _ _ _ _ hx
          let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) (th1.priv.allocs[al - th1.priv.base]).bytes
          obtain ⟨hin, hout⟩ := priv_foldl_insert (th1.priv.allocs[al - th1.priv.base]).bytes o (fun i => bs[i]!) n
          refine ex_pstore (pl := { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' } })
            hc hcap hstep hsteps hty hlo hhi hlv s2 rfl rfl (fun _ h => h)
            rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf hV _ => ?_) hI
          refine ⟨o, imm_toInt (by omega), by omega, fun i hi => ?_, fun j _ hj => by rw [hout j hj]⟩
          rw [hin i hi, getElem!_pos bs i (by omega)]
          exact vbs V m0 mf (hV.mono hI.1) i (by omega)
        | node id =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · exact (DM.throw_ok hx).elim
          rename_i hSn hS63
          rw [ha_eq] at hSn hS63
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
          obtain ⟨hbsz, s2, vbs⟩ := bytesOf_val hby
          obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨bytes', d4, hscat, hx⟩ := DM.bind_ok hx
          have hn0 : 0 < n := by
            rcases hty with ⟨w, _, _, _, hw0, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
            · omega
            · cases k <;> simp [FKind.bits]
          let a := th1.priv.allocs[al - th1.priv.base]
          have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
          have haSn : n ≤ a.size := by dsimp only [a]; omega
          obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
            hn0 (by omega) (by simpa [ha_eq] using hgen)
          obtain ⟨s4, vscat⟩ := privScatterStore_ok (m0 := m0) Hit hh (by simpa [ha_eq] using hscat)
          rw [setBytes_eq_set! th1.priv al _ hlo hhi] at hx
          have hI := IH _ _ _ _ hx
          refine ex_pstore (pl := { pa with obls := obls' ++ more, th := { th1 with priv := th1.priv.setBytes al bytes' } })
            hc hcap hstep hsteps hty hlo hhi hlv (s2.trans (sg.trans s4)) rfl rfl
            (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
            (fun V mf hV hob => ?_) hI
          obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono (s4.trans hI.1))
            (fun o h => hob o (Array.mem_append.mpr (.inr h)))
          have hj0n : j0 * n + n ≤ a.size := by
            have := Nat.div_mul_le_self a.size n
            have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
            rw [Nat.succ_mul] at this; omega
          obtain ⟨hin, hout⟩ := vscat V mf (hV.mono hI.1) j0 hj0 hhit0 huniq
          refine ⟨j0 * n, hoff, hj0n, fun i hi => ?_, fun j _ hj => hout j hj⟩
          rw [hin i hi, getElem!_pos bs i (by omega)]
          exact vbs V m0 mf (hV.mono (sg.trans (s4.trans hI.1))) i (by omega)
      · split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i n hcsz
        split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i hdense
        cases off with
        | imm o =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i ho63 hon
          rw [ha_eq] at hon
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          rw [setBytes_eq_set! th1.priv al _ hlo hhi, ha_eq] at hx
          have hI := IH _ _ _ _ hx
          let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) (th1.priv.allocs[al - th1.priv.base]).bytes
          obtain ⟨hin, hout⟩ := priv_foldl_insert (th1.priv.allocs[al - th1.priv.base]).bytes o (fun i => bs[i]!) n
          refine ex_pstore_comp
            (pl := { pa with obls := obls', th := { th1 with priv := th1.priv.setBytes al bytes' } })
            hc hcap hstep hsteps hcsz hdense hlo hhi hlv hbs (Dag.Sub.refl _) rfl rfl (fun _ h => h)
            rfl rfl rfl rfl (fun _ h => h) (fun _ h => h) (fun V mf _ _ => ?_) hI
          refine ⟨o, imm_toInt (by omega), by omega, fun i hi => by rw [hin i hi], fun j _ hj => by rw [hout j hj]⟩
        | node id =>
          dsimp only at hx
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · exact (DM.throw_ok hx).elim
          rename_i hSn hS63
          rw [ha_eq] at hSn hS63
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨bytes', d4, hscat, hx⟩ := DM.bind_ok hx
          have hn0 := (codecSize_ok c.L c.ftz hcsz).1
          let a := th1.priv.allocs[al - th1.priv.base]
          have haS63 : a.size ≤ 2 ^ 63 := by dsimp only [a]; omega
          have haSn : n ≤ a.size := by dsimp only [a]; omega
          obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self a.size n) haS63)
            hn0 (by omega) (by simpa [ha_eq] using hgen)
          obtain ⟨s4, vscat⟩ := privScatterStore_ok (m0 := m0) Hit hh (by simpa [ha_eq] using hscat)
          rw [setBytes_eq_set! th1.priv al _ hlo hhi] at hx
          have hI := IH _ _ _ _ hx
          refine ex_pstore_comp
            (pl := { pa with obls := obls' ++ more, th := { th1 with priv := th1.priv.setBytes al bytes' } })
            hc hcap hstep hsteps hcsz hdense hlo hhi hlv hbs (sg.trans s4) rfl rfl
            (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl rfl (fun _ h => h) (fun _ h => h)
            (fun V mf hV hob => ?_) hI
          obtain ⟨j0, hj0, hhit0, huniq, hoff⟩ := hsel V m0 mf (hV.mono (s4.trans hI.1))
            (fun o h => hob o (Array.mem_append.mpr (.inr h)))
          have hj0n : j0 * n + n ≤ a.size := by
            have := Nat.div_mul_le_self a.size n
            have : (j0 + 1) * n ≤ a.size / n * n := Nat.mul_le_mul_right n hj0
            rw [Nat.succ_mul] at this; omega
          obtain ⟨hin, hout⟩ := vscat V mf (hV.mono hI.1) j0 hj0 hhit0 huniq
          exact ⟨j0 * n, hoff, hj0n, hin, fun j _ hj => hout j hj⟩
    | memset v ptr n th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as al off
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i o
      split at hx
      · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      rename_i ho63
      split at hx
      · rename_i has0
        have has0' : as = 0 := by simpa using has0
        subst has0'
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i hrange
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        obtain ⟨hlo, hhi⟩ := hrange
        have hidx : al - th1.priv.base < th1.priv.allocs.size := by omega
        have ha_eq : th1.priv.allocs[al - th1.priv.base]! = th1.priv.allocs[al - th1.priv.base] :=
          getElem!_pos th1.priv.allocs (al - th1.priv.base) hidx
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        rename_i hnlv
        have hlv : (th1.priv.allocs[al - th1.priv.base]).live = true := by
          rw [ha_eq] at hnlv; simpa using hnlv
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        rename_i hon
        rw [ha_eq] at hon
        rw [setBytes_eq_set! th1.priv al _ hlo hhi, ha_eq] at hx
        exact ex_memset_priv hc hcap hstep hsteps (by omega) hlo hhi hlv (by omega) (IH _ _ _ _ hx)
      · split at hx
        rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
        rename_i has
        have has' : 0 < as ∧ as ≤ 3 := by simpa using has
        split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i S hSz
        split at hx
        · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
          exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
            fun V mf hV hob hnf => (hnf _ rfl).elim
        rename_i hon
        have hfold_eq : (List.range n).foldl (fun (x : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
            let l : Loc := { space := as, alloc := al, off := o + i }
            (x.1.insert l v, if x.1.contains l then x.2.1 else x.2.1.push l, x.2.2.insert l (.imm 1)))
            (pa.writes, pa.worder, pa.wcond) =
          (List.range n).foldl (storeStep (Array.replicate n v) as al o) (pa.writes, pa.worder, pa.wcond) := by
          have haux : ∀ k ≤ n, ∀ init0,
              (List.range k).foldl (fun (x : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) i =>
                let l : Loc := { space := as, alloc := al, off := o + i }
                (x.1.insert l v, if x.1.contains l then x.2.1 else x.2.1.push l, x.2.2.insert l (.imm 1))) init0 =
              (List.range k).foldl (storeStep (Array.replicate n v) as al o) init0 := by
            intro k hk
            induction k with
            | zero => intro _; rfl
            | succ k ih =>
              intro init0
              simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rw [ih (by omega)]
              simp [storeStep, sloc, getElem!_pos (Array.replicate n v) k (by simp; omega)]
          exact haux n (Nat.le_refl _) _
        rw [hfold_eq] at hx
        exact ex_memset_shared hc hcap hstep hsteps has'.1 has'.2 hSz (by omega) (by omega)
          (IH _ _ _ _ hx)
    | memcpy dst src n th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i asD alD offD
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i asS alS offS
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i oD
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i oS
      by_cases ho63 : oS ≥ 2 ^ 63 ∨ oD ≥ 2 ^ 63
      · have hb : (decide (oS ≥ 2 ^ 63) || decide (oD ≥ 2 ^ 63)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact ho63
        simp only [hb, ↓reduceIte] at hx
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      have hoS63 : oS < 2 ^ 63 := by omega
      have hoD63 : oD < 2 ^ 63 := by omega
      have hb : (decide (oS ≥ 2 ^ 63) || decide (oD ≥ 2 ^ 63)) = false := by
        have h1 : decide (oS ≥ 2 ^ 63) = false := decide_eq_false (by omega)
        have h2 : decide (oD ≥ 2 ^ 63) = false := decide_eq_false (by omega)
        rw [h1, h2]; rfl
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨srcRes, d2, hsrc, hx⟩ := DM.bind_ok hx
      unfold memcpyRead at hsrc
      cases srcRes with
      | error why =>
        obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
        have hd1 : d1 = d' := by
          by_cases hasS0 : asS = 0
          · subst hasS0
            simp only [beq_self_eq_true, ↓reduceIte] at hsrc
            split at hsrc
            · exact (DM.pure_ok hsrc).2
            split at hsrc
            rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
            split at hsrc
            · exact (DM.pure_ok hsrc).2
            split at hsrc
            · exact (DM.pure_ok hsrc).2
            cases (DM.pure_ok hsrc).1
          · simp only [beq_false_of_ne hasS0, Bool.false_eq_true, ↓reduceIte] at hsrc
            split at hsrc
            rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
            split at hsrc
            rotate_left; · exact (DM.throw_ok hsrc).elim
            split at hsrc
            · exact (DM.pure_ok hsrc).2
            obtain ⟨_, _, _, hsrc'⟩ := DM.bind_ok hsrc
            cases (DM.pure_ok hsrc').1
        subst hd1
        exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
          fun V mf hV hob hnf => (hnf _ rfl).elim
      | ok bsp =>
        obtain ⟨bs, p1⟩ := bsp
        by_cases hasS0 : asS = 0
        · subst hasS0
          simp only [beq_self_eq_true, ↓reduceIte] at hsrc
          split at hsrc
          · cases (DM.pure_ok hsrc).1
          split at hsrc
          rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
          rename_i hrangeS
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrangeS
          obtain ⟨hloS, hhiS⟩ := hrangeS
          have hidxS : alS - th1.priv.base < th1.priv.allocs.size := by omega
          have haS_eq : th1.priv.allocs[alS - th1.priv.base]! = th1.priv.allocs[alS - th1.priv.base] :=
            getElem!_pos th1.priv.allocs (alS - th1.priv.base) hidxS
          split at hsrc
          · cases (DM.pure_ok hsrc).1
          rename_i hnlvS
          have hlvS : (th1.priv.allocs[alS - th1.priv.base]).live = true := by
            rw [haS_eq] at hnlvS; simpa using hnlvS
          split at hsrc
          · cases (DM.pure_ok hsrc).1
          rename_i hbS
          rw [haS_eq] at hbS
          obtain ⟨hpair, rfl⟩ := DM.pure_ok hsrc
          simp only [Except.ok.injEq, Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          by_cases hasD0 : asD = 0
          · subst hasD0
            simp only [beq_self_eq_true, ↓reduceIte] at hx
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
                fun V mf hV hob hnf => (hnf _ rfl).elim
            split at hx
            rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
            rename_i hrangeD
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrangeD
            obtain ⟨hloD, hhiD⟩ := hrangeD
            have hidxD : alD - th1.priv.base < th1.priv.allocs.size := by omega
            have haD_eq : th1.priv.allocs[alD - th1.priv.base]! = th1.priv.allocs[alD - th1.priv.base] :=
              getElem!_pos th1.priv.allocs (alD - th1.priv.base) hidxD
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
                fun V mf hV hob hnf => (hnf _ rfl).elim
            rename_i hnlvD
            have hlvD : (th1.priv.allocs[alD - th1.priv.base]).live = true := by
              rw [haD_eq] at hnlvD; simpa using hnlvD
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
                fun V mf hV hob hnf => (hnf _ rfl).elim
            rename_i hbD
            rw [haD_eq] at hbD
            rw [setBytes_eq_set! th1.priv alD _ hloD hhiD, haD_eq, haS_eq] at hx
            exact ex_memcpy_pp hc hcap hstep hsteps hoD63 hoS63 hloS hhiS hlvS (by omega)
              hloD hhiD hlvD (by omega) (IH _ _ _ _ hx)
          · simp only [beq_false_of_ne hasD0, Bool.false_eq_true, ↓reduceIte] at hx
            split at hx
            rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
            rename_i hasD
            have hasD' : 0 < asD ∧ asD ≤ 3 := by simpa using hasD
            split at hx
            rotate_left; · exact (DM.throw_ok hx).elim
            rename_i SD hSD
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
                fun V mf hV hob hnf => (hnf _ rfl).elim
            rename_i hoDS
            rw [haS_eq] at hx
            exact ex_memcpy_ps hc hcap hstep hsteps hasD'.1 hasD'.2 hSD hoD63 hoS63 (by omega)
              hloS hhiS hlvS (by omega) (IH _ _ _ _ hx)
        · simp only [beq_false_of_ne hasS0, Bool.false_eq_true, ↓reduceIte] at hsrc
          split at hsrc
          rotate_left; · exact (DM.throw_ok (DM.bind_ok hsrc).choose_spec.choose_spec.1).elim
          rename_i hasS
          have hasS' : 0 < asS ∧ asS ≤ 3 := by simpa using hasS
          split at hsrc
          rotate_left; · exact (DM.throw_ok hsrc).elim
          rename_i SS hSS
          split at hsrc
          · cases (DM.pure_ok hsrc).1
          rename_i hoSS
          obtain ⟨bl, d2', hbl, hsrc2⟩ := DM.bind_ok hsrc
          obtain ⟨hpair, rfl⟩ := DM.pure_ok hsrc2
          simp only [Except.ok.injEq, Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          obtain ⟨hsub0, hobl0⟩ := step_ext hstep
          have hs_bl : d'.Sub d2 := (DM.mapM_ok (fun _ _ _ => True)
            (fun l d a d' e => ⟨(byte_val hinit e).1, trivial⟩) (fun _ _ _ _ _ _ => trivial) _ _ _ _ hbl).1
          let lsS := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
          obtain ⟨hcrS1, _, hcrS3, _⟩ := addConstReads_spec lsS pa.reads pa.rcond
          have he_p1 : Ext pa ({ pa with obls := obls', reads := (addConstReads lsS pa.reads pa.rcond).1, rcond := (addConstReads lsS pa.reads pa.rcond).2 } : Path) :=
            ⟨⟨#[], by simp⟩, hobl0, fun _ h => h, hcrS1, fun _ h => h, id⟩
          by_cases hasD0 : asD = 0
          · subst hasD0
            simp only [beq_self_eq_true, ↓reduceIte] at hx
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
            split at hx
            rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
            rename_i hrangeD
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrangeD
            obtain ⟨hloD, hhiD⟩ := hrangeD
            have hidxD : alD - th1.priv.base < th1.priv.allocs.size := by omega
            have haD_eq : th1.priv.allocs[alD - th1.priv.base]! = th1.priv.allocs[alD - th1.priv.base] :=
              getElem!_pos th1.priv.allocs (alD - th1.priv.base) hidxD
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
            rename_i hnlvD
            have hlvD : (th1.priv.allocs[alD - th1.priv.base]).live = true := by
              rw [haD_eq] at hnlvD; simpa using hnlvD
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
            rename_i hbD
            rw [haD_eq] at hbD
            rw [setBytes_eq_set! th1.priv alD _ hloD hhiD, haD_eq] at hx
            exact ex_memcpy_sp hc hcap hinit hstep hsteps hasS'.1 hasS'.2 hSS hoD63 hoS63 (by omega)
              hloD hhiD hlvD (by omega) hbl (IH _ _ _ _ hx)
          · simp only [beq_false_of_ne hasD0, Bool.false_eq_true, ↓reduceIte] at hx
            split at hx
            rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
            rename_i hasD
            have hasD' : 0 < asD ∧ asD ≤ 3 := by simpa using hasD
            split at hx
            rotate_left; · exact (DM.throw_ok hx).elim
            rename_i SD hSD
            split at hx
            · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
              exact ex_fault (hsub0.trans hs_bl) he_p1 rfl rfl hcrS3
            rename_i hoDS
            exact ex_memcpy_ss hc hcap hinit hstep hsteps hasS'.1 hasS'.2 hSS hasD'.1 hasD'.2 hSD
              hoD63 hoS63 (by omega) (by omega) hbl (IH _ _ _ _ hx)
    | load ty ptr dst th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as al off
      split at hx
      rotate_left
      · first
          | exact (DM.throw_ok hx).elim
          | exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      rename_i has
      have has' : 0 < as ∧ as ≤ 3 := by simpa using has
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i S hSz
      split at hx
      · rename_i n mk hsc
        split at hx
        · rename_i o
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i ho63 hon
          obtain ⟨bl, d2, hbl, hx⟩ := DM.bind_ok hx
          obtain ⟨v0, d3, hcat, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d4, hmk, hx⟩ := DM.bind_ok hx
          have hn0 := (load_dec c.L c.ftz hsc hmk).1
          have hlen : ((Array.map (fun i => ({ space := as, alloc := al, off := o + i } : Loc))
              (Array.range n)).toList).length = n := by simp
          obtain ⟨sw, vw⟩ := word_val hinit (by omega) hbl hcat
          let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
          obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
          have hI := IH _ _ _ _ hx
          let plL : Path := { pa with obls := obls', reads := (addConstReads lsL pa.reads pa.rcond).1, rcond := (addConstReads lsL pa.reads pa.rcond).2, th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
          refine ex_load (pl := plL) hc hcap hstep hsteps hsc has'.1 has'.2 hSz sw hmk (Dag.Sub.refl _)
            rfl rfl (fun _ h => h) rfl rfl rfl hcr1 (fun _ h => h) (fun V _ _ => hcr3 V) ?_ hI
          refine fun V mf hV _ Mm hm => ⟨o, imm_toInt (by omega), by omega, fun i hi => .inl ?_, ?_⟩
          · have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
            exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
          · have := vw V mf (hV.mono ((load_dec c.L c.ftz hsc hmk).2.2.1.trans hI.1)) Mm hm
            rw [hlen] at this
            rw [this]
            congr 1
            simp
        · rename_i x hxi
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i hSn
          obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨acc, d5, hacc, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d6, hmk, hx⟩ := DM.bind_ok hx
          obtain ⟨⟨r', rc'⟩, d7, hgr, hx⟩ := DM.bind_ok hx
          have hn0 := (load_dec c.L c.ftz hsc hmk).1
          have hI := IH _ _ _ _ hx
          have hS' := hS _ _ hSz
          obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
            hn0 (by omega) hgen
          obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
          exact ex_gather2 hc hcap hinit Hit hstep hsteps hsc has'.1 has'.2 hSz sg hh hacc hmk rfl sgr hI
            (fun V mf hV hob => hsel V m0 mf hV hob)
            rfl rfl (fun o h => Array.mem_append.mpr (.inl h))
            (fun o h => Array.mem_append.mpr (.inr h)) rfl rfl rfl hgr1 (fun _ h => h)
            (fun V mf hc => (hgr3 V mf hc).1) hgr2 (fun V mf hc => (hgr3 V mf hc).2)
      · split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i n hcsz
        split at hx
        · rename_i o
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i ho63 hon
          obtain ⟨bl, d2, hbl, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d3, hdec, hx⟩ := DM.bind_ok hx
          obtain ⟨sbl, hlen, vbl⟩ := DM.mapM_ok
            (fun (l : Loc) (a : Arg) (dd : Dag) => ∀ (V : Nat → PBV) (mf : Loc → UInt8), dd.Cons V m0 mf →
              ∀ Mm, MemOK V m0 tg (PView { pa with obls := obls' } shared) Mm → (Mm l).toNat = (a.val V 8).toNat)
            (fun l dd a dd' e => byte_val hinit e)
            (fun _ _ _ _ hp hs V mf hc Mm hm => hp V mf (hc.mono hs) Mm hm) _ _ _ _ hbl
          have hbsz : bl.toArray.size = n := by simp [hlen]
          have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
          let lsL := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
          obtain ⟨hcr1, hcr2, hcr3, hcr4⟩ := addConstReads_spec lsL pa.reads pa.rcond
          have hI := IH _ _ _ _ hx
          let plC : Path := { pa with obls := obls', reads := (addConstReads lsL pa.reads pa.rcond).1, rcond := (addConstReads lsL pa.reads pa.rcond).2, th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
          refine ex_load_comp (pl := plC)
            hc hcap hstep hsteps hcsz hbsz has'.1 has'.2 hSz sbl hdec (Dag.Sub.refl _)
            rfl rfl (fun _ h => h) rfl rfl rfl hcr1 (fun _ h => h) (fun V _ _ => hcr3 V) ?_ hI
          refine fun V mf hV _ Mm hm => ⟨o, imm_toInt (by omega), by omega, fun i hi => .inl ?_, fun i hi => ?_⟩
          · have hmem_ls : ({ space := as, alloc := al, off := o + i } : Loc) ∈ lsL := by simp [lsL]; omega
            exact ⟨hcr2 _ hmem_ls, hcr4 V _ hmem_ls⟩
          · have hi1 : i < bl.length := by rw [hlen]; simp [hi]
            have hi2 : i < ((Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)).toList.length := by
              simp [hi]
            have hv := vbl i hi1 hi2 V mf (hV.mono (hsdec.trans hI.1)) Mm hm
            rw [getElem!_pos bl.toArray i (by omega)]
            simpa [List.getElem_toArray] using hv
        · rename_i x hxi
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i hSn
          obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨bs, d4, hgb, hx⟩ := DM.bind_ok hx
          obtain ⟨sv, d5, hdec, hx⟩ := DM.bind_ok hx
          obtain ⟨⟨r', rc'⟩, d6, hgr, hx⟩ := DM.bind_ok hx
          have hn0 := (codecSize_ok c.L c.ftz hcsz).1
          have hS' := hS _ _ hSz
          obtain ⟨Hit, sg, hh, hsel⟩ := gatherSel_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
            hn0 (by omega) hgen
          have hh' : ∀ j d a' d', (hitOf j).run d = .ok (a', d') → d.Sub d' ∧
              ∀ V mf, d'.Cons V m0 mf → (holds V a' ↔ Hit V j) :=
            fun j d a' d' e => let r := hh j d a' d' e; ⟨r.1, fun V mf hc => r.2 V m0 mf hc⟩
          obtain ⟨hbsz, sgb, vgb⟩ := gatherBytes_ok (α := Loc → UInt8) (m0 := m0) Hit
            (fun Mm V => MemOK V m0 tg (PView pa shared) Mm)
            (fun Mm _ off => (Mm ⟨as, al, off⟩).toNat)
            hh' (fun off dd a' dd' e => by
              obtain ⟨sb, vb⟩ := byte_val hinit e
              exact ⟨sb, fun V mf hc Mm hm => (vb V mf hc Mm hm).symm⟩) hgb
          have hsdec := (decodeBytes_ok_mem_at c.L hdec).1
          obtain ⟨sgr, hgr1, hgr2, hgr3⟩ := gatherReads_ok (m0 := m0) Hit hh hgr
          have hI := IH _ _ _ _ hx
          let plG : Path := { pa with obls := obls' ++ more, reads := r', rcond := rc', th := { th1 with regs := th1.regs.setIfInBounds dst sv } }
          refine ex_load_comp (pl := plG)
            hc hcap hstep hsteps hcsz hbsz has'.1 has'.2 hSz (sg.trans sgb) hdec sgr
            rfl rfl (fun o h => Array.mem_append.mpr (.inl h)) rfl rfl rfl
            hgr1 (fun _ h => h) (fun V mf hc => (hgr3 V mf hc).1) ?_ hI
          refine fun V mf hV hob Mm hm => ?_
          obtain ⟨j0, hj0, hhit0, hlt0, hoff⟩ := hsel V m0 mf (hV.mono (sgb.trans (hsdec.trans (sgr.trans hI.1))))
            (fun o h => hob o (Array.mem_append.mpr (.inr h)))
          have hj0n : j0 * n + n ≤ S := by
            have := Nat.div_mul_le_self S n
            have : (j0 + 1) * n ≤ S / n * n := Nat.mul_le_mul_right n hj0
            rw [Nat.succ_mul] at this; omega
          refine ⟨j0 * n, hoff, hj0n, fun i hi => .inl ⟨hgr2 j0 hj0 i hi, (hgr3 V mf (hV.mono hI.1)).2 j0 hj0 hhit0 i hi⟩, fun i hi => ?_⟩
          exact (vgb V mf (hV.mono (hsdec.trans (sgr.trans hI.1))) Mm hm j0 hj0 hhit0 hlt0 i hi).symm
    | store ty v ptr th1 =>
      rw [ho] at hstep hx
      dsimp only at hx
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i as al off
      split at hx
      rotate_left; · exact (DM.throw_ok (DM.bind_ok hx).choose_spec.choose_spec.1).elim
      rename_i has
      have has' : 0 < as ∧ as ≤ 3 := by simpa using has
      split at hx
      rotate_left; · exact (DM.throw_ok hx).elim
      rename_i S hSz
      split at hx
      · rename_i n mk hsc
        split at hx
        · rename_i o
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
          exact ex_store hc hcap hstep hsteps hty has'.1 has'.2 hSz (by omega) (by omega) hby
            (IH _ _ _ _ hx)
        · rename_i offA hoffA
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i hSn
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          obtain ⟨aw, x, hty, hby⟩ := storeBytes_ok hsc hbs
          obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨⟨w, wo, wc⟩, d4, hscat, hx⟩ := DM.bind_ok hx
          have hn0 : 0 < n := by
            rcases hty with ⟨w, _, _, _, hw0, _, rfl⟩ | ⟨k, _, _, _, _, rfl⟩
            · omega
            · cases k <;> simp [FKind.bits]
          have hS' := hS _ _ hSz
          obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
            hn0 (by omega) hgen
          exact ex_scatter hc hcap hinit Hit hstep hsteps hty has'.1 has'.2 hSz hSn hby sg hh
            (fun V mf hV hob => hsel V m0 mf hV hob) hscat (IH _ _ _ _ hx)
      · split at hx
        rotate_left; · exact (DM.throw_ok hx).elim
        rename_i n hcsz
        split at hx
        · rename_i o
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          exact ex_store_comp hc hcap hstep hsteps hcsz has'.1 has'.2 hSz (by omega) (by omega) hbs
            (IH _ _ _ _ hx)
        · rename_i offA hoffA
          split at hx
          · obtain ⟨rfl, rfl⟩ := DM.pure_ok hx
            exact ex_end (th1 := pa.th) hc hcap hstep hsteps (by simp)
              fun V mf hV hob hnf => (hnf _ rfl).elim
          rename_i hSn
          obtain ⟨bs, d2, hbs, hx⟩ := DM.bind_ok hx
          obtain ⟨⟨hitOf, more⟩, d3, hgen, hx⟩ := DM.bind_ok hx
          obtain ⟨⟨w, wo, wc⟩, d4, hscat, hx⟩ := DM.bind_ok hx
          have hn0 := (codecSize_ok c.L c.ftz hcsz).1
          have hS' := hS _ _ hSz
          obtain ⟨Hit, sg, hh, hsel⟩ := selOf_ok (Nat.le_trans (Nat.div_mul_le_self S n) hS')
            hn0 (by omega) hgen
          exact ex_scatter_comp hc hcap hinit Hit hstep hsteps hcsz has'.1 has'.2 hSz hSn hbs sg hh
            (fun V mf hV hob => hsel V m0 mf hV hob) hscat (IH _ _ _ _ hx)

/-- Top-level `explore` (`exploreUntil` with `stop = none`) satisfies `ExOK` and never emits `.join`. -/
theorem explore_sim (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    (fuel : Nat) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd))
    (hx : (explore c L shared init fuel pa).run d = .ok (ps, d1)) :
    ExOK M c p L shared tg m0 none pa d d1 ps :=
  exploreUntil_sim hc hcap hinit hS fuel none pa d d1 ps hx

/-- Top-level `explore` never emits a local `.join` stop. -/
theorem exploreUntil_noJoin (hc : ProgOK c p) (hcap : 0 < L.cap)
    (hinit : InitOK init tg m0) (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    (fuel : Nat) (pa : Path) (d d1 : Dag) (ps : Array (Path × PEnd))
    (hx : (exploreUntil c L shared init none fuel pa).run d = .ok (ps, d1)) :
    ∀ q ∈ ps, ∀ fn pc dp, q.2 ≠ .join fn pc dp := fun q hq =>
  (exploreUntil_sim (M := Unit) hc hcap hinit hS fuel none pa d d1 ps hx).2.1 q hq |>.2.2 rfl

end Diamond

private def EndSplitRel (m0 : Loc → UInt8) (a : MAcc) (d4' : Dag) (endAt0 endAt e : PEnd) : Prop :=
  match endAt0, endAt, e with
  | .done, .done, .done => True
  | .barrier p1 l1 pc1, .barrier p2 l2 pc2, .barrier p3 l3 pc3 =>
      p1 = p2 ∧ l1 = l2 ∧ pc1 = pc2 ∧ p2 = p3 ∧ l2 = l3 ∧ pc2 = pc3
  | .coll _ _ _ _ _ _, .coll s2 p2 c2 a2 d2 pc2, .coll s3 p3 c3 a3 d3 pc3 =>
      s2 = s3 ∧ p2 = p3 ∧ c2 = c3 ∧ d2 = d3 ∧ pc2 = pc3 ∧ a2.size = a3.size ∧
      ∀ V mf, d4'.Cons V m0 mf → ∀ i0, Pick V (a.live.map (·.2)) a.live.size i0 →
        a.collArgs[i0]! = a3 → ∀ argsC : Array Val, SVsOK V a3.toList argsC.toList →
        SVsOK V a2.toList argsC.toList
  | _, _, _ => False

set_option maxHeartbeats 600000 in
/-- **One thread, one interval.** -/
theorem thread_sim {M : Type} [Inhabited M] {c : Code} {p : Eval.Prog}
    (hc : ProgOK c p) {L : Launch} (hcap : 0 < L.cap)
    (hS : ∀ k S, L.sizes.get? k = some S → S ≤ 2 ^ 63)
    {init : Loc → DM Arg} {tg : Loc → Bool} {m0 : Loc → UInt8} (hinit : InitOK init tg m0)
    {shared : Std.HashMap Loc Arg} {s : STh} {d d1 d2 : Dag} {ps : Array (Path × PEnd)}
    {ts : TSum}
    (hx : (explore c L shared init (L.cap + 2) { th := s }).run d = .ok (ps, d1))
    (hm : (merge shared init ps).run d1 = .ok (ts, d2)) :
    d.Sub d2 ∧ ∀ V mf, d2.Cons V m0 mf → (∀ o ∈ ts.obls, holds V o.1) →
    ∀ (th : CTh) (Mm : Loc → UInt8), GThOK V s th → MemOK V m0 tg shared.get? Mm →
    ∃ k x' M' W R,
      GroupLink.Steps (Phases.proj (kstep (nxOf M c p L.cap)))
        (⟨nxOf M c p L.cap th, 0, #[]⟩, Mm) k (x', M') W R ∧
      (∀ a, W a → a ∈ ts.wset ∧ holds V (ts.wcond.getD a (.imm 0))) ∧
      (∀ a, R a → (a ∈ ts.reads ∧ holds V (ts.rcond.getD a (.imm 0))) ∨ (a.space, a.alloc) ∈ ts.regions) ∧
      (∀ a, W a ∨ R a → InB L a) ∧
      MemOK V m0 tg (applyWrites shared ts.writes).get? M' ∧
      (∀ a, ts.writes.any (·.1 == a) = false → M' a = Mm a) ∧
      match ts.endAt with
      | .done => ∃ th', x' = ⟨.done th', 0, #[]⟩
      | .barrier prio line _ => ∃ th' f, x' = ⟨.barrier line prio f th', 0, #[]⟩ ∧
          GThOK V ts.th th'
      | .coll site prio coll args dst _ =>
        ∃ th' argsC k, x' = ⟨.coll site prio coll argsC th' k, 0, #[]⟩ ∧
          SVsOK V args.toList argsC.toList ∧ GThOK V ts.th th' ∧
          ∀ o : Sem.Group.Out,
            match dst with
            | some r => ∀ sv', SVOK V sv' o.val →
                GThOK V { ts.th with regs := ts.th.regs.setIfInBounds r sv' } (k th' o)
            | none => GThOK V ts.th (k th' o)
      | .fault _ | .join .. => False := by
  obtain ⟨sx, hext, hall⟩ := explore_sim (M := M) (p := p) hc hcap hinit hS _ _ _ _ _ hx
  unfold merge at hm
  obtain ⟨a, d3, hf, hm1⟩ := DM.bind_ok hm
  clear hm
  have hnj : ∀ q ∈ ps.toList, ∀ fn pc dp, q.2 ≠ .join fn pc dp := fun q hq =>
    (hext q (Array.mem_toList_iff.mp hq)).2.2 rfl
  obtain ⟨sf, hr, hw, hg, hob, ⟨ys, hsub, hmap, hcasz, hin, hstop, hca⟩, hlive⟩ := merge_fold (m0 := m0) hnj hf
  -- the path whose condition holds, under `V`
  have key : ∀ V mf, d3.Cons V m0 mf → (∀ o ∈ a.obls, holds V o.1) →
      ∃ q ∈ ps, PC V q.1 ∧ (∀ o ∈ q.1.obls, holds V o.1) ∧ (∀ why, q.2 ≠ .fault why) ∧
        q ∈ ys ∧ ∃ e0, a.stop = some e0 ∧ e0.sameStop q.2 = true := by
    intro V mf hc3 hobl
    obtain ⟨q, hq, hpc⟩ := (hall V mf (hc3.mono sf)).1 (fun x hx => by simp at hx)
    obtain ⟨ho, hnf⟩ := hob V mf hc3 hobl q (by simpa using hq) hpc
    have hy := hin q (by simpa using hq) hnf
    exact ⟨q, hq, hpc, ho, hnf, hy, hstop q hy⟩
  dsimp only at hm1
  split at hm1
  rotate_left
  · rename_i hnone
    obtain ⟨rfl, rfl⟩ := DM.pure_ok hm1
    refine ⟨sx.trans sf, fun V mf hc3 hobl => ?_⟩
    obtain ⟨q, -, -, -, -, -, e0, hst, -⟩ := key V mf hc3 hobl
    exact (hnone e0 hst).elim
  rename_i endAt0 hendAt0
  obtain ⟨thM, d4, hthM, hm2⟩ := DM.bind_ok hm1
  -- merged collective operands (when stopping at a collective)
  have hend_split : ∃ endAt d4', d4.Sub d4' ∧
      (∀ e : PEnd, endAt0.sameStop e = true → EndSplitRel m0 a d4' endAt0 endAt e) ∧
      (do
        let worder := writeOrder a.live
        let writes ← worder.toList.mapM fun l => do
          let vs ← a.live.toList.mapM fun (p, _) => p.byte shared init l
          pure (l, ← chain 8 (a.live.map (·.2)) vs.toArray)
        let wcond ← worder.toList.foldlM (fun (wc : Std.HashMap Loc Arg) l => do
          let wcs := a.live.map fun (p, _) => p.wcond.getD l (.imm 0)
          let g ← if wcs.all (· == .imm 1) then pure (.imm 1) else chain 1 (a.live.map (·.2)) wcs
          pure (wc.insert l g)) {}
        let rcond ← a.reads.toList.foldlM (fun (rc : Std.HashMap Loc Arg) l => do
          let rcs := a.live.map fun (p, _) => p.rcond.getD l (.imm 0)
          let g ← if rcs.all (· == .imm 1) then pure (.imm 1) else chain 1 (a.live.map (·.2)) rcs
          pure (rc.insert l g)) {}
        pure ({ endAt, th := thM, writes := writes.toArray
                reads := a.reads, wset := a.wset, wcond, rcond, regions := a.regions, obls := a.obls } : TSum) : DM TSum).run d4' =
        .ok (ts, d2) := by
    cases h0 : endAt0 with
    | done =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.done, d4, Dag.Sub.refl _, fun e hss => by rw [(sameStop_cases hss).1 rfl]; trivial, hm2⟩
    | barrier p1 l1 pc1 =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.barrier p1 l1 pc1, d4, Dag.Sub.refl _, fun e hss => by
        rw [(sameStop_cases hss).2.1 p1 l1 pc1 rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm2⟩
    | fault why =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.fault why, d4, Dag.Sub.refl _, fun e hss => ((sameStop_cases hss).2.2.2.1 why rfl).elim, hm2⟩
    | join fn jpc dp =>
      rw [h0] at hm2; simp only [bind, pure_bind] at hm2
      exact ⟨.join fn jpc dp, d4, Dag.Sub.refl _, fun e hss => ((sameStop_cases hss).2.2.2.2 fn jpc dp rfl).elim, hm2⟩
    | coll s1 p1 c1 a1 d1 pc1 =>
      rw [h0] at hm2; dsimp only at hm2
      obtain ⟨margs, d4', hmargs, hm2'⟩ := DM.bind_ok hm2
      obtain ⟨s4', hmlen, vmargs⟩ := mergeCollArgs_ok (m0 := m0) hcasz hmargs
      refine ⟨.coll s1 p1 c1 margs.toArray d1 pc1, d4', s4', fun e hss => ?_, hm2'⟩
      obtain ⟨a3, rfl, ha3sz⟩ := (sameStop_cases hss).2.2.1 s1 p1 c1 a1 d1 pc1 rfl
      exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [hmlen, ha3sz],
        fun V mf hc i0 hp hca3 argsC hargsC => vmargs V mf hc i0 hp a3 argsC hca3 ha3sz hargsC⟩
  obtain ⟨s4, vthM⟩ := mergeTh_ok (m0 := m0) hthM
  obtain ⟨endAt, d4', s4', vendAt, hm2'⟩ := hend_split
  obtain ⟨writes, d5, hwrs, hm3⟩ := DM.bind_ok hm2'
  obtain ⟨wcond, d6, hwcs, hm4⟩ := DM.bind_ok hm3
  obtain ⟨rcond, d7, hrcs, hm5⟩ := DM.bind_ok hm4
  obtain ⟨rfl, rfl⟩ := DM.pure_ok hm5
  obtain ⟨s5, hwl, vw⟩ := DM.mapM_ok (WrP m0 tg shared a.live)
    (fun l d e d' h => write_entry hinit h)
    (fun _ _ _ _ hp hs => wrP_mono hp hs) _ _ _ _ hwrs
  obtain ⟨s6, vwc⟩ := cond_fold_ok (m0 := m0) (·.wcond) _ {} _ _ _ hwcs
  obtain ⟨s7, vrc⟩ := cond_fold_ok (m0 := m0) (·.rcond) _ {} _ _ _ hrcs
  refine ⟨sx.trans (sf.trans (s4.trans (s4'.trans (s5.trans (s6.trans s7))))),
    fun V mf hc7 hobl th Mm hth hmem => ?_⟩
  have hc6 := hc7.mono s7
  have hc5 := hc6.mono s6
  have hc4' := hc5.mono s5
  have hc4 := hc4'.mono s4'
  have hc3 := hc4.mono s4
  obtain ⟨q, hq, hpc, hqo, hnf, hy, e0, hst, hss⟩ := key V mf hc3 hobl
  have hqps : q ∈ ps.toList := by simpa using hq
  have he0 : endAt0 = e0 := by rw [hendAt0] at hst; exact Option.some.inj hst
  subst he0
  obtain ⟨i0, hi0, hyq⟩ := List.getElem_of_mem hy
  have hlen : a.live.size = ys.length := by
    have := congrArg List.length hmap; simpa using this
  have hli : ∀ i (h1 : i < a.live.size) (h2 : i < ys.length), a.live[i].1 = ys[i].1 := by
    intro i h1 h2
    have := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, Array.getElem?_toList] at this
    rw [Array.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    simpa using this
  have hl0 : a.live[i0]!.1 = q.1 := by
    rw [getElem!_pos a.live i0 (by omega), hli i0 (by omega) hi0, hyq]
  have hpw : ys.Pairwise (fun q q' => ¬ (PC V q.1 ∧ PC V q'.1)) :=
    (hall V mf (hc3.mono sf)).2.1.sublist hsub
  have hpick : Pick V (a.live.map (·.2)) a.live.size i0 := by
    refine ⟨by omega, fun _ => ?_, fun i hi => ?_⟩
    · rw [amap_get! (by omega), getElem!_pos a.live i0 (by omega),
        hlive i0 (by omega) V mf hc3, hli i0 (by omega) hi0, hyq]
      exact hpc
    · rw [amap_get! (by omega), getElem!_pos a.live i (by omega),
        hlive i (by omega) V mf hc3, hli i (by omega) (by omega)]
      intro hpi
      exact List.pairwise_iff_getElem.mp hpw i i0 (by omega) hi0 hi ⟨hpi, by rw [hyq]; exact hpc⟩
  have hfol := (hall V mf (hc3.mono sf)).2.2.2 q hq hpc hqo hnf th Mm hth
    (by rw [pempty_view]; exact hmem) (pempty_winv s)
    (fun fn pc dp _ hj => ((hext q hq).2.2 rfl fn pc dp hj).elim)
  obtain ⟨_, k, x', M', W, R, hstp, hW, hR, hB, hM, hun, hend⟩ := hfol
  have hwq : WInv q.1 := (hext q hq).1.winv (pempty_winv s)
  -- a byte the path writes is a key of the merged writes
  have hkey : ∀ l, l ∈ q.1.worder → writes.toArray.any (·.1 == l) = true := by
    intro l hl
    have hwo := writeOrder_mem (live := a.live) (pe := a.live[i0]'(by omega))
      (by simp) (l := l) (by rw [← getElem!_pos a.live i0 (by omega), hl0]; exact hl)
    obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem (Array.mem_toList_iff.mpr hwo)
    have hj' : j < writes.length := by rw [hwl]; exact hj
    refine Array.any_eq_true.mpr ⟨j, by simpa using hj', ?_⟩
    have := (vw j hj' hj).1
    simp only [List.getElem_toArray, beq_iff_eq]
    rw [this, hjl]
  have hnot : ∀ l, writes.toArray.any (·.1 == l) = false → l ∉ q.1.worder := by
    intro l h hl; rw [hkey l hl] at h; cases h
  refine ⟨k, x', M', W, R, hstp, fun l h => ?_,
    fun l h => ?_,
    hB, fun l => ?_, fun l h => hun l (hnot l h), ?_⟩
  · obtain ⟨hwo_l, hwc_l⟩ := hW l h
    refine ⟨hw q hqps l hwo_l, ?_⟩
    have hwo_mem := writeOrder_mem (live := a.live) (pe := a.live[i0]'(by omega))
      (by simp) (l := l) (by rw [← getElem!_pos a.live i0 (by omega), hl0]; exact hwo_l)
    rw [(vwc V mf hc6 i0 hpick).1 l (Array.mem_toList_iff.mpr hwo_mem), hl0]
    exact hwc_l
  · rcases hR l h with ⟨hr_l, hrc_l⟩ | hrg_l
    · have hl_rd : l ∈ a.reads := hr q hqps l hr_l
      refine .inl ⟨hl_rd, ?_⟩
      rw [(vrc V mf hc7 i0 hpick).1 l (Std.HashSet.mem_toList.mpr hl_rd), hl0]
      exact hrc_l
    · exact .inr (hg q hqps _ hrg_l)
  · -- the memory after the merged writes
    have hQ : ∀ e ∈ writes.toArray, e.1 = l → (M' l).toNat = (e.2.val V 8).toNat := by
      intro e he hel
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa using he)
      obtain ⟨h1, h2, h3⟩ := vw j hj (by rw [← hwl]; exact hj)
      rw [h3 V mf hc5 i0 hpick, hl0, ← hel, h1]
      refine memOK_cb hM fun hn => ?_
      have := h2 i0 (by omega)
      rw [← getElem!_pos a.live i0 (by omega), hl0] at this
      exact this hn
    obtain ⟨g1, g2⟩ := applyWrites_get shared writes.toArray l
      (fun b => (M' l).toNat = (b.val V 8).toNat) hQ
    cases hany : writes.toArray.any (·.1 == l)
    · have := g2 hany
      unfold applyWrites at this ⊢
      rw [this]
      have hv := hM l
      rw [view_notin hwq (hnot l hany)] at hv
      exact hv
    · obtain ⟨b, hb, hqb⟩ := g1 hany
      unfold applyWrites at hb ⊢
      rw [hb]
      exact hqb
  · -- where the thread stops
    dsimp only
    have hve := vendAt q.2 hss
    revert hend hve
    unfold EndOK EndSplitRel
    cases endAt0 with
    | done =>
      cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
      exact fun h _ => h
    | barrier p1 l1 pc1 =>
      cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
      rintro ⟨th', f, hx', hg'⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨th', f, hx', vthM (by simp) (fun _ h => by cases h) V mf hc4 i0 hpick th' ?_⟩
      rwa [hl0]
    | coll s1 p1 c1 a1 d1 pc1 =>
      cases endAt <;> cases hq2 : q.2 <;> try exact fun _ h => h.elim
      rename_i _ _ _ _ _ _ _ _ _ a3 _ _
      rintro ⟨th', argsC, kC, hx', hargs, hg', hcont⟩ ⟨rfl, rfl, rfl, rfl, rfl, _, hmerge⟩
      have hca_i0 : a.collArgs[i0]! = a3 := by
        have := hca i0 (by omega) hi0
        rw [hyq, hq2] at this
        rw [getElem!_pos a.collArgs i0 (by omega)]
        exact this
      have hgM : GThOK V thM th' :=
        vthM (by simp) (fun _ h => by cases h) V mf hc4 i0 hpick th' (by rwa [hl0])
      refine ⟨th', argsC, kC, hx', hmerge V mf hc4' i0 hpick hca_i0 argsC hargs, hgM, fun o => ?_⟩
      exact hcont thM hgM o
    | fault why =>
      cases endAt <;> cases hq2 : q.2 <;> exact fun _ h => h.elim
    | join fn jpc dp =>
      cases endAt <;> cases hq2 : q.2 <;> exact fun _ h => h.elim


end AIRLean.Prove
