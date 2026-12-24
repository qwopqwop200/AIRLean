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
    {bf : Nat}
    (hstep : (step c pa.th).run { dag := d, obls := pa.obls } = .ok (o, { dag := d', obls := obls' }))
    (hsteps : ¬ 2 * pa.th.steps > L.cap)
    (hpc : (∀ prio line pc, e = .barrier prio line pc → pc = th1.pc) ∧ (∀ fn pc dp, e ≠ .join fn pc dp))
    (hend : ∀ V mf, d'.Cons V m0 mf → (∀ x ∈ obls', holds V x.1) → (∀ why, e ≠ .fault why) →
      ∀ th : CTh, GThOK V pa.th th → th.t.steps < L.cap →
      StepSim V c th.pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook th.t th.pm ()) →
      (∀ f, L.cap - th.t.steps < f →
        GroupEval.next.go (M := M) (Concrete.ops c.L c.ftz) (Concrete.codec c.L c.ftz)
          L.cap (yprog p) f th = nxOf M c p L.cap th) ∧
      EndOK (nxOf M c p L.cap) V { pa with th := th1, obls := obls', barFlags := bf } e (⟨nxOf M c p L.cap th, 0, #[]⟩ : MTh CTh M)) :
    ExOK M c p L shared tg m0 stop pa d d' #[({ pa with th := th1, obls := obls', barFlags := bf }, e)] := by
  obtain ⟨hsub, hobl⟩ := step_ext hstep
  have e0 : Ext pa { pa with th := th1, obls := obls', barFlags := bf } :=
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

end Explore

end AIRLean.Prove
