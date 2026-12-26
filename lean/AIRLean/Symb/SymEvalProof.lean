import AIRLean.Symb.SymEvalAux
import AIRLean.Symb.Simp
import AIRLean.Symb.SolveProofs
import AIRLean.Symb.ProofUtil
import AIRLean.IR.CoreExec
import AIRLean.IR.EvalDomain
import AIRLean.Sem.IntVProof

/-!
# Soundness of the symbolic evaluator

A simulation: a symbolic thread `s` stands for the concrete threads `s.th regs st` whose registers
(`RegsOK`), call stack (`StackOK`), and private memory (`PrivOK.rel`) agree with it under the
values `V` of the formula's nodes. Integer binary ops, comparisons, casts, overflow checks, and
66-bit OOB bounds checks reuse `IR.CoreExec` soundness theorems directly via `bBvOps_sound`;
vector/select loops share `sVecLoop_ok`, and unary/binary pure ops share `pureUnStep_ok` /
`pureBinStep_ok`.
-/

namespace AIRLean.Symb.SymEval
open AIRLean.IR AIRLean.IR.EvalDomain AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64 ofW)
open AIRLean.Sem.Int.V (binSpec isFloat)

/-- The concrete thread of `s` with registers `regs` and call stack `st`. -/
def SThread.th (s : SThread) (regs : Array Val) (st : List Frame) : Thread :=
  ⟨s.ctx, s.fn, s.pc, regs, s.allocs, s.dst, st, s.depth, s.steps, s.notes, s.pending⟩

def PV.elim {β : Type} (put : R Val → UInt8 → β) (fault : Fault → β) : PV → β
  | .put r n => put r n
  | .fault f => fault f

section
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog)

theorem pvK_eq {β : Type} (put : R Val → UInt8 → β) (fault : Fault → β) (f : Opnd → Val)
    (op : POp) : pvK ops put fault f op = (pv ops f op).elim put fault := by
  cases op <;> simp only [pv, pvK] <;> repeat' (first | rfl | split)

/-- `Eval.step`'s `fault` on the thread `s.th regs st` at instruction `ins`. -/
def cfault (s : SThread) (regs : Array Val) (st : List Frame) (ins : PI) (m : σ) (f : Fault) :
    Out σ Unit :=
  .stop (.fault f ins.line) ({ s with steps := s.steps + 1 }.th regs st) m ()

/-- `Eval.step`'s `put`. -/
def cput (s : SThread) (regs : Array Val) (st : List Frame) (ins : PI) (m : σ) (r : R Val)
    (n : UInt8) : Out σ Unit :=
  match r with
  | .ok v => .next ({ s with
      pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| (n ||| ins.note) }.th
        (regs.setIfInBounds ins.dst v) st) m ()
  | .error f => cfault s regs st ins m f

local macro "step_unfold" p:ident s:ident h:ident : tactic =>
  `(tactic| (
    unfold step SThread.th
    simp only [insAt] at $h:ident ⊢
    generalize (($p:ident).fns.getD ($s:ident).fn default).code.getD ($s:ident).pc default = ins at *
    obtain ⟨op, dst, line, note⟩ := ins
    simp only at $h:ident
    subst $h:ident))

theorem step_pure (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {os : Array Opnd}
    (hpo : pureOpnds (insAt p s.fn s.pc).op = some os) :
    step ops p nh (s.th regs st) m () =
      pvK ops (cput s regs st (insAt p s.fn s.pc) m) (cfault s regs st (insAt p s.fn s.pc) m)
        (fetch regs) (insAt p s.fn s.pc).op := by
  unfold step SThread.th; simp only [insAt] at hpo ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, _, _, _⟩ := ins
  cases op <;> simp only [pureOpnds, reduceCtorEq] at hpo <;> rfl

/-- `Eval.step`'s thread after an event. -/
def yth (s : SThread) (regs : Array Val) (st : List Frame) (ins : PI) : Thread :=
  { s with pc := s.pc + 1, steps := s.steps + 1, pending := ins.dst }.th regs st

theorem step_load (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {ty : Ty} {a : Opnd}
    {al : Option Nat} (hop : (insAt p s.fn s.pc).op = .load ty a al) :
    step ops p nh (s.th regs st) m () =
      match address (fetch regs a) with
      | .ok ptr =>
        if p.shared ptr then
          .stop (.load ty ptr al (insAt p s.fn s.pc).line) (yth s regs st (insAt p s.fn s.pc)) m ()
        else cput s regs st (insAt p s.fn s.pc) m (ops.load m ty ptr al) 0
      | .error f => cfault s regs st (insAt p s.fn s.pc) m f := by
  step_unfold p s hop; rfl

theorem step_store (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {ty : Ty} {v a : Opnd}
    {al : Option Nat} (hop : (insAt p s.fn s.pc).op = .store ty v a al) :
    step ops p nh (s.th regs st) m () =
      if isUnset (fetch regs v) then
        cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
      else match address (fetch regs a) with
      | .ok ptr =>
        if p.shared ptr then
          .stop (.store ty (fetch regs v) ptr al (insAt p s.fn s.pc).line)
            (yth s regs st (insAt p s.fn s.pc)) m ()
        else match ops.store m ty (fetch regs v) ptr al with
          | .ok m' => .next ({ s with
              pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs st) m' ()
          | .error f => cfault s regs st (insAt p s.fn s.pc) m f
      | .error f => cfault s regs st (insAt p s.fn s.pc) m f := by
  step_unfold p s hop; rfl

/-- `Eval.step`'s count of an `alloca`. -/
def cntOf (regs : Array Val) : Option Opnd → R Nat
  | none => pure 1
  | some c => countOf (fetch regs c)

theorem step_alloca (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {ty : Ty}
    {cnt : Option Opnd} {al : Option Nat} (hop : (insAt p s.fn s.pc).op = .alloca ty cnt al) :
    step ops p nh (s.th regs st) m () =
      match cntOf regs cnt with
      | .error f => cfault s regs st (insAt p s.fn s.pc) m f
      | .ok n => match ops.alloca m ty n al with
        | .ok (m', ptr) => .next ({ s with
            pc := s.pc + 1, allocs := ptr :: s.allocs, steps := s.steps + 1 }.th
              (regs.setIfInBounds (insAt p s.fn s.pc).dst ptr) st) m' ()
        | .error f => cfault s regs st (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢; simp only [hop]; rfl

theorem step_call (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {g : Nat}
    {args : Array Opnd} (hop : (insAt p s.fn s.pc).op = .call g args) :
    step ops p nh (s.th regs st) m () =
      if s.depth ≥ p.maxDepth then
        cfault s regs st (insAt p s.fn s.pc) m (.unsupported s!"call depth above {p.maxDepth}")
      else
        let callee := p.fns.getD g default
        let init := Array.replicate callee.nregs unset
        let fregs := (List.range args.size).foldl
          (fun r i => r.setIfInBounds (i + 1) (fetch regs args[i]!)) init
        .next ({ s with
          fn := g, pc := 0, allocs := [], dst := (insAt p s.fn s.pc).dst,
          depth := s.depth + 1, steps := s.steps + 1 }.th
            fregs (⟨s.fn, s.pc + 1, regs, s.allocs, s.dst⟩ :: st)) m () := by
  step_unfold p s hop; rfl

theorem step_ret (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {v : Option Opnd}
    (hop : (insAt p s.fn s.pc).op = .ret v) :
    step ops p nh (s.th regs st) m () =
      let rv := v.map (fetch regs)
      if rv.any isUnset then
        cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
      else
        let m' := s.allocs.foldl ops.free m
        match st with
        | [] => .stop (.done rv) ({ s with allocs := [], steps := s.steps + 1 }.th regs []) m' ()
        | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
          let cregs := match rv with
            | some x => cregs.setIfInBounds s.dst x
            | none => cregs
          .next ({ s with
            fn := cf, pc := cpc, allocs := calloc, dst := cdst,
            depth := s.depth - 1, steps := s.steps + 1 }.th cregs rest) m' () := by
  step_unfold p s hop; dsimp only; split
  · rfl
  · cases st <;> (try cases ‹Frame›) <;> cases v.map (fetch regs) <;> rfl

theorem step_ext (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {name : String}
    {rty : Ty} {args : Array Opnd} (hop : (insAt p s.fn s.pc).op = .ext name rty args)
    (hu : (args.map (fetch regs)).any hasUndef = false)
    (hni1 : (name == "airlean.function_table_entry_not_set") = false)
    (hni2 : (name == "airlean.indirect_call") = false) :
    step ops p nh (s.th regs st) m () =
      if (args.map (fetch regs)).any isUnset then
        cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
      else if p.yieldShared && (args.map (fetch regs)).any p.shared then
        .stop (.call name rty (args.map (fetch regs)) (insAt p s.fn s.pc).line)
          (yth s regs st (insAt p s.fn s.pc)) m ()
      else match ops.call s.ctx name rty (args.map (fetch regs)) m with
      | .ok (some v, m') => .next ({ s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note }.th
            (regs.setIfInBounds (insAt p s.fn s.pc).dst v) st) m' ()
      | .ok (none, m') => .next ({ s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs st) m' ()
      | .error f => cfault s regs st (insAt p s.fn s.pc) m f := by
  step_unfold p s hop
  simp only [hu, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false, undefNote, UInt8.or_zero]; rfl

/-- `Eval.step` on a `sync` instruction whose operands `vs` are set. -/
def syncOut (s : SThread) (regs : Array Val) (st : List Frame) (ins : PI) (m : σ) (k : Sync)
    (rty : Ty) (vs : Array Val) (prio : Nat) : Out σ Unit :=
  match k with
  | .barrier simd => .stop (.barrier simd vs prio ins.line) (yth s regs st ins) m ()
  | .simd name consts => .stop (.simd name rty vs consts prio ins.line) (yth s regs st ins) m ()
  | .fence => .stop (.fence none vs ins.line) (yth s regs st ins) m ()
  | .atomic name =>
    let (ptrVal, argVals) :=
      if name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent." then
        (vs.getD 1 unset, #[vs.getD 0 unset])
      else (vs.getD 0 unset, vs.extract 1 vs.size)
    match address ptrVal with
    | .ok ptr => .stop (.atomic (.air name) rty ptr argVals ins.line) (yth s regs st ins) m ()
    | .error f => cfault s regs st ins m f

theorem step_sync (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio : Nat} (hop : (insAt p s.fn s.pc).op = .sync k rty args prio)
    (hu : (args.map (fetch regs)).any isUnset = false) :
    step ops p nh (s.th regs st) m () =
      syncOut s regs st (insAt p s.fn s.pc) m k rty (args.map (fetch regs)) prio := by
  unfold step SThread.th; simp only [insAt] at hop hu ⊢
  simp only [hop, hu, Bool.false_eq_true, ite_false]; cases k <;> rfl

theorem step_sync_unset (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {k : Sync}
    {rty : Ty} {args : Array Opnd} {prio : Nat}
    (hop : (insAt p s.fn s.pc).op = .sync k rty args prio)
    (hu : (args.map (fetch regs)).any isUnset = true) :
    step ops p nh (s.th regs st) m () =
      cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition") := by
  unfold step SThread.th; simp only [insAt] at hop hu ⊢; simp only [hop, hu, ite_true]; rfl

theorem step_fence (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {ord : IR.Ordering}
    (hop : (insAt p s.fn s.pc).op = .fence ord) :
    step ops p nh (s.th regs st) m () =
      .stop (.fence (some ord) #[] (insAt p s.fn s.pc).line) (yth s regs st (insAt p s.fn s.pc)) m () := by
  step_unfold p s hop; rfl

/-- `Eval.step`'s `jump`. -/
def jth (s : SThread) (regs : Array Val) (st : List Frame) (e : Edge) : Thread :=
  { s with pc := e.pc, steps := s.steps + 1 }.th (applyMoves regs e.moves) st

theorem step_br (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {e : Edge}
    (hop : (insAt p s.fn s.pc).op = .br e) :
    step ops p nh (s.th regs st) m () = .next (jth s regs st e) m () := by
  step_unfold p s hop; rfl

theorem step_condbr (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {c : Opnd}
    {te fe : Edge} (hop : (insAt p s.fn s.pc).op = .condbr c te fe) :
    step ops p nh (s.th regs st) m () =
      match fetch regs c with
      | .int _ b => .next (jth s regs st (if b &&& 1 != 0 then te else fe)) m ()
      | x => if isUnset x then
          cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
        else cfault s regs st (insAt p s.fn s.pc) m (.poisonUse "branch condition") := by
  step_unfold p s hop; rfl

theorem step_switch (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {c : Opnd}
    {dflt : Edge} {cases : Array (UInt64 × Edge)}
    (hop : (insAt p s.fn s.pc).op = .switch c dflt cases) :
    step ops p nh (s.th regs st) m () =
      match fetch regs c with
      | .int _ b => .next (jth s regs st ((cases.find? (·.1 == b)).elim dflt (·.2))) m ()
      | .wide _ lo hi => .next (jth s regs st (if hi == 0 then (cases.find? (·.1 == lo)).elim dflt (·.2) else dflt)) m ()
      | x => if isUnset x then
          cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
        else cfault s regs st (insAt p s.fn s.pc) m (.poisonUse "switch condition") := by
  step_unfold p s hop; rfl

theorem step_fault (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {f : Fault}
    (hop : (insAt p s.fn s.pc).op = .fault f) :
    step ops p nh (s.th regs st) m () = cfault s regs st (insAt p s.fn s.pc) m f := by
  step_unfold p s hop; rfl

end

/-! ## One step (`StepOK` and combinators) -/

private theorem havocS_preserves {ins : PI} {s s' : SThread} (h : havocS ins s = some s') :
    s'.stack = s.stack ∧ s'.sm = s.sm := by
  unfold havocS SThread.withRegs at h; split at h
  · split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

theorem havoc_ok {V : Nat → PBV} {s s' : SThread} {regs : Array Val} {st : List Frame}
    {ins : PI} (h : RegsOK V s.regs regs) (hh : havocS ins s = some s') (x : UInt64) :
    ∃ regs', havoc ins x (s.th regs st) = some (s'.th regs' st) ∧ RegsOK V s'.regs regs' := by
  unfold havoc; unfold havocS at hh
  by_cases ha : approxIns ins = true
  · simp only [ha, ite_true] at hh ⊢
    by_cases hd : ins.dst < s.regs.size
    · have hd' : ins.dst < regs.size := h.1 ▸ hd
      have hr := h.2 _ hd hd'
      simp only [SThread.th, Array.getElem?_eq_getElem hd, Array.getElem?_eq_getElem hd'] at hh ⊢
      revert hr hh; generalize s.regs[ins.dst] = sv; generalize regs[ins.dst] = v; intro hr hh
      cases sv with
      | conc _ =>
        simp only [RegOK] at hr; subst hr; cases v <;> (dsimp only at hh; cases hh)
        exact ⟨_, rfl, h.set (RegOK.mkFlt x) _⟩
      | flt _ =>
        simp only [RegOK] at hr; obtain ⟨_, rfl⟩ := hr
        dsimp only at hh; cases hh; exact ⟨_, rfl, h.set (RegOK.mkFlt x) _⟩
      | _ => dsimp only at hh; cases hh
    · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hd)] at hh; cases hh
  · simp only [ha, Bool.false_eq_true, ite_false] at hh ⊢; cases hh; exact ⟨regs, rfl, h⟩

section Sim
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog) (E : Env) (tgt : Target) (ans fa : Nat → UInt64)
  (V : Nat → PBV) (bF : B)

/-- One symbolic step `o` from `s` (formula `b`) is simulated by `cstep`. -/
def StepOK (hP : PrivOK ops E.layout) (s : SThread) (m : σ) (b : B) : SOut σ → Prop
  | .next s' m' b' => b.le b' ∧ (b'.le bF → ∀ regs st cm,
      RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ regs' st' cm',
        cstep ops p E tgt ans fa (s.th regs st) cm b.vars.size =
          .cont (s'.th regs' st') cm' b'.vars.size ∧
        RegsOK V s'.regs regs' ∧ StackOK V s'.stack st' ∧ hP.rel V m' s'.sm cm')
  | .hit b' c => b.le b' ∧ (b'.le bF → holds V c → ∀ regs st cm,
      RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      cstep ops p E tgt ans fa (s.th regs st) cm b.vars.size = .stop true)
  | .stop _ => True

variable {ops p E tgt ans fa V bF}

theorem cstep_next {s s1 s2 : SThread} {regs r1 : Array Val} {st st1 : List Frame} {cm cm' : σ} {j : Nat}
    (hstep : step ops p nh (s.th regs st) cm () = .next (s1.th r1 st1) cm' ())
    (hr : RegsOK V s1.regs r1) (hh : havocS (insAt p s.fn s.pc) s1 = some s2) :
    ∃ regs', cstep ops p E tgt ans fa (s.th regs st) cm j = .cont (s2.th regs' st1) cm' j ∧
      RegsOK V s2.regs regs' := by
  obtain ⟨r', h1, h2⟩ := havoc_ok (st := st1) hr hh (fa s.steps)
  refine ⟨r', ?_, h2⟩
  unfold cstep; rw [hstep]
  change (match havoc (insAt p s.fn s.pc) (fa s.steps) (s1.th r1 st1) with
    | some t'' => CS.cont t'' cm' j | none => CS.stop false) = _
  rw [h1]

theorem snext_ok {hP : PrivOK ops E.layout} {s s1 : SThread} {m m' : σ} {b0 b : B}
    (hb : b0.le b) (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ r1 st1 cm',
        step ops p nh (s.th regs st) cm () = .next (s1.th r1 st1) cm' () ∧
        RegsOK V s1.regs r1 ∧ StackOK V s1.stack st1 ∧ hP.rel V m' s1.sm cm') :
    StepOK ops p E tgt ans fa V bF hP s m b0 (snext (insAt p s.fn s.pc) s1 m' b) := by
  unfold snext; cases hh : havocS (insAt p s.fn s.pc) s1 with
  | none => trivial
  | some s2 =>
    refine ⟨hb, fun hle regs st cm hr hst hm => ?_⟩
    obtain ⟨r1, st1, cm', hs, hr1, hst1, hm'⟩ := hstep hle regs st cm hr hst hm
    obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
      (j := b0.vars.size) hs hr1 hh
    exact ⟨r', st1, cm', by rw [h1, hj], h2, by rw [(havocS_preserves hh).1]; exact hst1,
      by rw [(havocS_preserves hh).2]; exact hm'⟩

theorem cstep_stop {s : SThread} {regs : Array Val} {st : List Frame} {cm cm' : σ} {j : Nat}
    {e : ThreadEvent} {t' : Thread}
    (hstep : step ops p nh (s.th regs st) cm () = .stop e t' cm' ()) :
    cstep ops p E tgt ans fa (s.th regs st) cm j = react E tgt ans e t' cm' j := by
  unfold cstep; rw [hstep]

theorem sput_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 b : B} {sv : SV} {n : UInt8}
    (hb : b0.le b) (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ v, RegOK V sv v ∧
        step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm (.ok v) n) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sput (insAt p s.fn s.pc) s m b sv n) := by
  unfold sput; split
  · trivial
  · exact snext_ok hb hj fun hle regs st cm hr hst hm =>
      let ⟨_, hv, hs⟩ := hstep hle regs st cm hr hst hm; ⟨_, st, cm, hs, hr.set hv _, hst, hm⟩

theorem sfault_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 b : B} {f : Fault}
    (hb : b0.le b)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      step ops p nh (s.th regs st) cm () = cfault s regs st (insAt p s.fn s.pc) cm f) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sfault E tgt (insAt p s.fn s.pc) b f) := by
  unfold sfault; split
  · rename_i hhit; refine ⟨hb, fun hle _ regs st cm hr hst hm => ?_⟩
    rw [cstep_stop (hstep hle regs st cm hr hst hm)]; simp [react, hhit]
  · trivial

theorem sjump_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 b : B} {e : Edge}
    (hb : b0.le b) (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      step ops p nh (s.th regs st) cm () = .next (jth s regs st e) cm ()) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sjump (insAt p s.fn s.pc) s m b e) := by
  unfold sjump
  exact snext_ok hb hj fun hle regs st cm hr hst hm =>
    ⟨_, st, cm, hstep hle regs st cm hr hst hm, hr.moves e.moves, hst, hm⟩

theorem sresume_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 b : B} {ov : Option SV}
    (hb : b0.le b)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ cv : Option Val,
        (match ov, cv with | some x, some v => RegOK V x v | none, none => True | _, _ => False) ∧
        cstep ops p E tgt ans fa (s.th regs st) cm b0.vars.size =
          .cont (resume (yth s regs st (insAt p s.fn s.pc)) cv) cm b.vars.size) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sresume s m b (insAt p s.fn s.pc) ov) := by
  refine ⟨hb, fun hle regs st cm hr hst hm => ?_⟩
  obtain ⟨cv, hrel, hc⟩ := hstep hle regs st cm hr hst hm
  cases ov <;> cases cv <;> simp only at hrel
  · exact ⟨regs, st, cm, hc, hr, hst, hm⟩
  · exact ⟨_, st, cm, hc, hr.set hrel _, hst, hm⟩

/-! ## Oracle answers (`sanswer` / `answer`) -/

private theorem sanswerF_goRep_eq_goList (L : Layout) (fuel : Nat) (elem : Ty) :
    ∀ n b acc, sanswerF.goRep L fuel elem n b acc = sanswerF.goList L fuel (List.replicate n elem) b acc
  | 0, _, _ => by unfold sanswerF.goRep sanswerF.goList; rfl
  | n + 1, b, acc => by
    rw [List.replicate_succ]; unfold sanswerF.goRep sanswerF.goList
    cases sanswerF L fuel elem b with
    | none => rfl
    | some p => exact sanswerF_goRep_eq_goList L fuel elem n p.1 (acc.push p.2)

private theorem answerF_goRep_eq_goList (L : Layout) (ans : Nat → UInt64) (fuel : Nat) (elem : Ty) :
    ∀ n j acc, answerF.goRep L ans fuel elem n j acc = answerF.goList L ans fuel (List.replicate n elem) j acc
  | 0, _, _ => by unfold answerF.goRep answerF.goList; rfl
  | n + 1, j, acc => by
    rw [List.replicate_succ]; unfold answerF.goRep answerF.goList
    cases answerF L ans fuel elem j with
    | none => rfl
    | some p => exact answerF_goRep_eq_goList L ans fuel elem n p.2 (acc.push p.1)

private theorem sanswerF_ok {env : Nat → Nat} (G : Good env V bF ans) (L : Layout) :
    ∀ fuel ty b b' x, sanswerF L fuel ty b = some (b', x) →
      b.le b' ∧ (b'.le bF → ∃ v, answerF L ans fuel ty b.vars.size = some (v, b'.vars.size) ∧ RegOK V x v) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; simp [sanswerF] at h
  | succ fuel ih =>
    have hList : ∀ ts b acc b' out, sanswerF.goList L fuel ts b acc = some (b', out) →
        b.le b' ∧ ∀ cacc, RegsOK V acc cacc → b'.le bF →
          ∃ cout, answerF.goList L ans fuel ts b.vars.size cacc = some (cout, b'.vars.size) ∧ RegsOK V out cout := by
      intro ts; induction ts with
      | nil =>
        intro b acc b' out h; simp [sanswerF.goList] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨B.le_refl _, fun cacc hca _ => ⟨cacc, by simp [answerF.goList], hca⟩⟩
      | cons t ts iht =>
        intro b acc b' out h; unfold sanswerF.goList at h
        obtain ⟨⟨b1, v⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hle1, hv1⟩ := ih t b b1 v h1
        obtain ⟨hle2, hrest⟩ := iht b1 (acc.push v) b' out h2
        refine ⟨B.le_trans hle1 hle2, fun cacc hca hleF => ?_⟩
        obtain ⟨cv, hcv, hrv⟩ := hv1 (B.le_trans hle2 hleF)
        obtain ⟨cout, hcout, hrout⟩ := hrest (cacc.push cv) (hca.push hrv) hleF
        exact ⟨cout, by simp [answerF.goList, hcv, hcout, bind, Option.bind], hrout⟩
    have hWrap : ∀ (ts : List Ty) (b b' : B) (x : SV) (mkS : Array SV → SV) (mkC : Array Val → Val),
        (∀ ses ces, RegsOK V ses ces → RegOK V (mkS ses) (mkC ces)) →
        (sanswerF.goList L fuel ts b #[]).bind (fun (b1, es) => some (b1, mkS es)) = some (b', x) →
        b.le b' ∧ (b'.le bF → ∃ v,
          ((answerF.goList L ans fuel ts b.vars.size #[]).bind fun (es, j) => some (mkC es, j)) =
            some (v, b'.vars.size) ∧ RegOK V x v) := by
      intro ts b b' x mkS mkC hmk h
      obtain ⟨⟨b1, es⟩, hgo, hpair⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq, Prod.mk.injEq] at hpair; obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨hle, hfn⟩ := hList ts b #[] b1 es hgo
      exact ⟨hle, fun hleF => let ⟨cout, hcout, hrout⟩ := hfn #[] ⟨rfl, fun _ hi => by cases hi⟩ hleF
        ⟨mkC cout, by simp [hcout], hmk es cout hrout⟩⟩
    intro ty b b' x h; unfold sanswerF at h
    cases hres : L.resolve ty with
    | int w =>
      simp only [hres] at h; split at h
      · rename_i hw; cases h
        refine ⟨B.le_fresh b w, fun hle => ⟨.int w (ans b.vars.size &&& mask w), by simp [answerF, hres, hw], ?_⟩⟩
        simp only [RegOK, G.fresh hle]; congr 1
        apply UInt64.toNat_inj.mp; rw [Int.toNat_and_mask hw.2]
        simp [u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by omega) hw.2))]
      · cases h
    | float k =>
      simp only [hres, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨B.le_fresh b 64, fun _ => ⟨.flt k (ans b.vars.size), by simp [answerF, hres], RegOK.mkFlt _⟩⟩
    | vec n elem =>
      simp only [hres, sanswerF_goRep_eq_goList, bind, pure] at h
      simpa only [answerF, hres, answerF_goRep_eq_goList, bind, pure] using
        hWrap (List.replicate n elem) b b' x .vec .vec (fun _ _ => RegOK.mkVec) h
    | arr n elem =>
      simp only [hres, sanswerF_goRep_eq_goList, bind, pure] at h
      simpa only [answerF, hres, answerF_goRep_eq_goList, bind, pure] using
        hWrap (List.replicate n elem) b b' x .agg .agg (fun _ _ => RegOK.mkAgg) h
    | struct fs _ =>
      simp only [hres, bind, pure] at h
      simpa only [answerF, hres, bind, pure] using hWrap fs b b' x .agg .agg (fun _ _ => RegOK.mkAgg) h
    | _ => simp [hres] at h

theorem sanswer_ok {env : Nat → Nat} (G : Good env V bF ans) (L : Layout) {ty : Ty} {b b' : B}
    {x : SV} (h : sanswer L ty b = some (b', x)) :
    b.le b' ∧ (b'.le bF → ∃ v, answer L ty ans b.vars.size = some (v, b'.vars.size) ∧ RegOK V x v) :=
  sanswerF_ok G L answerFuel ty b b' x h

theorem fetch_conc {s : SThread} {o : Opnd} {u : Val} (h : sfetch s.regs o = .conc u)
    {regs : Array Val} (hr : RegsOK V s.regs regs) : fetch regs o = u := by
  have := hr.fetch o; rw [h] at this; simpa [RegOK] using this

/-! ## Lane-level simulation (`sVecLoop_ok`, `pureUnStep_ok`, `pureBinStep_ok`) -/

/-- One lane operation `lo` from formula `b0` is matched by concrete result `cf : R Val`. -/
def LaneOK (E : Env) (tgt : Target) (ins : PI) (V : Nat → PBV) (bF b0 : B) (cf : R Val) :
    LaneOut → Prop
  | .ok b' sv => b0.le b' ∧ b'.vars = b0.vars ∧ (b'.le bF → ∃ v, cf = .ok v ∧ RegOK V sv v)
  | .fault b' f => b0.le b' ∧ b'.vars = b0.vars ∧ (b'.le bF → cf = .error f)
  | .hit b' c => b0.le b' ∧ b'.vars = b0.vars ∧
      (b'.le bF → holds V c → ∃ f, cf = .error f ∧ tgt.hit E (.fault f ins.line) = true)
  | .stop _ => True

private def LaneMono (b0 : B) : LaneOut → Prop
  | .ok b' _ | .fault b' _ | .hit b' _ => BStep b0 b'
  | .stop _ => True

private theorem LaneOK.mono {E : Env} {tgt : Target} {ins : PI} {V : Nat → PBV} {bF b0 : B}
    {cf : R Val} {lo : LaneOut} (h : LaneOK E tgt ins V bF b0 cf lo) : LaneMono b0 lo := by
  cases lo with
  | stop _ => trivial
  | ok _ _ | fault _ _ | hit _ _ => exact ⟨h.1, h.2.1⟩

private theorem regOK_inhabited (V : Nat → PBV) : ∀ sv : SV, ∃ v : Val, RegOK V sv v
  | .conc u => ⟨u, RegOK.mkConc u⟩
  | .int w a => ⟨.int w (u64 (a.val V w)), by simp [RegOK]⟩
  | .flt k => ⟨.flt k 0, RegOK.mkFlt 0⟩
  | .ptr as alloc baseOff off => ⟨.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩, by simp [RegOK]⟩
  | .vec es =>
    have hsub : ∀ i (hi : i < es.size), ∃ v, RegOK V es[i] v := fun i hi =>
      have : sizeOf es[i] < sizeOf (SV.vec es) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); simp; omega
      regOK_inhabited V es[i]
    ⟨.vec (Array.ofFn fun i : Fin es.size => Classical.choose (hsub i.1 i.2)),
      RegOK.mkVec ⟨by simp, fun i h1 _ => by simp only [Array.getElem_ofFn]; exact Classical.choose_spec (hsub i h1)⟩⟩
  | .agg es =>
    have hsub : ∀ i (hi : i < es.size), ∃ v, RegOK V es[i] v := fun i hi =>
      have : sizeOf es[i] < sizeOf (SV.agg es) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); simp; omega
      regOK_inhabited V es[i]
    ⟨.agg (Array.ofFn fun i : Fin es.size => Classical.choose (hsub i.1 i.2)),
      RegOK.mkAgg ⟨by simp, fun i h1 _ => by simp only [Array.getElem_ofFn]; exact Classical.choose_spec (hsub i h1)⟩⟩

private theorem regsOK_inhabited (V : Nat → PBV) (sregs : Array SV) :
    ∃ regs : Array Val, RegsOK V sregs regs :=
  ⟨Array.ofFn fun i : Fin sregs.size => Classical.choose (regOK_inhabited V sregs[i]),
    by simp, fun i h1 _ => by simp only [Array.getElem_ofFn]; exact Classical.choose_spec (regOK_inhabited V sregs[i])⟩

theorem finishLane_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 : B} {lo : LaneOut}
    (hmono : LaneMono b0 lo)
    (h : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ cf : R Val,
        step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
        LaneOK E tgt (insAt p s.fn s.pc) V bF b0 cf lo) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (finishLane E tgt (insAt p s.fn s.pc) s m lo) := by
  cases lo with
  | ok _ _ =>
    exact sput_ok hmono.1 hmono.2 fun hle regs st cm hr hst hm => by
      obtain ⟨_, hstep, _, _, hres⟩ := h regs st cm hr hst hm
      obtain ⟨v, hcf, hrv⟩ := hres hle; exact ⟨v, hrv, by rw [hstep, hcf]⟩
  | fault _ _ =>
    exact sfault_ok hmono.1 fun hle regs st cm hr hst hm => by
      obtain ⟨_, hstep, _, _, hres⟩ := h regs st cm hr hst hm; rw [hstep, hres hle]; rfl
  | hit _ _ =>
    refine ⟨hmono.1, fun hle hc regs st cm hr hst hm => ?_⟩
    obtain ⟨_, hstep, _, _, hres⟩ := h regs st cm hr hst hm
    obtain ⟨_, hcf, hhit⟩ := hres hle hc; rw [hcf] at hstep; rw [cstep_stop hstep]; simp [react, hhit]
  | stop _ => trivial

private theorem finishLane_of_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b : B}
    {res : LaneOut}
    (hmono : ∃ cf, LaneOK E tgt (insAt p s.fn s.pc) V bF b cf res)
    (hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
        LaneOK E tgt (insAt p s.fn s.pc) V bF b cf res) :
    StepOK ops p E tgt ans fa V bF hP s m b (finishLane E tgt (insAt p s.fn s.pc) s m res) :=
  finishLane_ok hmono.choose_spec.mono hlane

/-- Direct inductive soundness for `sVecLoop.go` against `List.mapM` over `0 .. n - 1`. -/
private theorem sVecLoop_go_ok {ins : PI} (n : Nat)
    (sf : (i : Nat) → i < n → B → LaneOut) (cf : Nat → R Val)
    (hf : ∀ i (hi : i < n) b0, LaneOK E tgt ins V bF b0 (cf i) (sf i hi b0)) :
    ∀ rem i b0 (sacc : Array SV) (cacc : Array Val),
      rem = n - i → i ≤ n → RegsOK V sacc cacc →
      LaneOK E tgt ins V bF b0
        (((List.range n).drop i).mapM cf >>= fun rest => pure (.vec (cacc ++ rest.toArray)))
        (sVecLoop.go n sf i b0 sacc) := by
  intro rem; induction rem with
  | zero =>
    intro i b0 sacc cacc hrem hi hacc
    have hge : ¬ i < n := by omega
    have hdrop : (List.range n).drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    unfold sVecLoop.go; simp only [hge, ↓reduceDIte, hdrop, List.mapM_nil, bind, Except.bind,
      pure, Except.pure]
    exact ⟨B.le_refl _, rfl, fun _ => ⟨.vec cacc, by simp, RegOK.mkVec hacc⟩⟩
  | succ rem ih =>
    intro i b0 sacc cacc hrem hi hacc
    have hlt : i < n := by omega
    have hdrop : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    unfold sVecLoop.go; simp only [hlt, ↓reduceDIte, hdrop, List.mapM_cons, bind, Except.bind]
    have hstep := hf i hlt b0
    cases hsf : sf i hlt b0 with
    | stop _ => dsimp only; trivial
    | fault b1 f =>
      dsimp only; rw [hsf] at hstep; obtain ⟨hl1, hv1, hcf⟩ := hstep
      exact ⟨hl1, hv1, fun hle => by rw [hcf hle]⟩
    | hit b1 c =>
      dsimp only; rw [hsf] at hstep; obtain ⟨hl1, hv1, hcf⟩ := hstep
      exact ⟨hl1, hv1, fun hle hc => let ⟨f, h1, h2⟩ := hcf hle hc; ⟨f, by rw [h1], h2⟩⟩
    | ok b1 sv =>
      dsimp only; rw [hsf] at hstep; obtain ⟨hl1, hv1, hcf⟩ := hstep
      obtain ⟨cv0, hcv0⟩ := regOK_inhabited V sv
      have hnext0 := ih (i + 1) b1 (sacc.push sv) (cacc.push cv0) (by omega) (by omega) (hacc.push hcv0)
      cases hgo : sVecLoop.go n sf (i + 1) b1 (sacc.push sv) with
      | stop _ => trivial
      | ok b2 out =>
        rw [hgo] at hnext0; obtain ⟨hl2, hv2, _⟩ := hnext0
        refine ⟨B.le_trans hl1 hl2, hv2.trans hv1, fun hle2 => ?_⟩
        obtain ⟨cv, hcv, hrsv⟩ := hcf (B.le_trans hl2 hle2)
        have hnext := ih (i + 1) b1 (sacc.push sv) (cacc.push cv) (by omega) (by omega) (hacc.push hrsv)
        rw [hgo] at hnext; obtain ⟨v, hv, hrv⟩ := hnext.2.2 hle2
        refine ⟨v, ?_, hrv⟩; rw [hcv]; dsimp only
        cases hr : ((List.range n).drop (i + 1)).mapM cf with
        | error _ => rw [hr] at hv; cases hv
        | ok rest =>
          rw [hr] at hv; simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hv ⊢
          rw [← hv]; congr 1
          apply Array.ext (by simp); intro j h1 h2
          simp only [Array.getElem_append, Array.size_push]
          by_cases hj : j < cacc.size
          · simp [hj, show j < cacc.size + 1 by omega, Array.getElem_push_lt hj]
          · by_cases hje : j = cacc.size
            · subst hje; simp [Array.getElem_push_eq]
            · simp [hj, show ¬ j < cacc.size + 1 by omega, show j - cacc.size = (j - (cacc.size + 1)) + 1 by omega]
      | fault b2 f =>
        rw [hgo] at hnext0; obtain ⟨hl2, hv2, _⟩ := hnext0
        refine ⟨B.le_trans hl1 hl2, hv2.trans hv1, fun hle2 => ?_⟩
        obtain ⟨cv, hcv, hrsv⟩ := hcf (B.le_trans hl2 hle2)
        have hnext := ih (i + 1) b1 (sacc.push sv) (cacc.push cv) (by omega) (by omega) (hacc.push hrsv)
        rw [hgo] at hnext; rw [hcv]; dsimp only
        cases hr : ((List.range n).drop (i + 1)).mapM cf with
        | error _ => rw [hr] at hnext; exact hnext.2.2 hle2
        | ok _ => have := hnext.2.2 hle2; rw [hr] at this; simp [bind, Except.bind, pure, Except.pure] at this
      | hit b2 c =>
        rw [hgo] at hnext0; obtain ⟨hl2, hv2, _⟩ := hnext0
        refine ⟨B.le_trans hl1 hl2, hv2.trans hv1, fun hle2 hc => ?_⟩
        obtain ⟨cv, hcv, hrsv⟩ := hcf (B.le_trans hl2 hle2)
        have hnext := ih (i + 1) b1 (sacc.push sv) (cacc.push cv) (by omega) (by omega) (hacc.push hrsv)
        rw [hgo] at hnext; obtain ⟨f, hf1, hf2⟩ := hnext.2.2 hle2 hc
        refine ⟨f, ?_, hf2⟩; rw [hcv]; dsimp only
        cases hr : ((List.range n).drop (i + 1)).mapM cf with
        | error _ => rw [hr] at hf1; exact hf1
        | ok _ => rw [hr] at hf1; simp [bind, Except.bind, pure, Except.pure] at hf1

private theorem sVecLoop_ok {ins : PI} (n : Nat)
    (sf : (i : Nat) → i < n → B → LaneOut) (cf : Nat → R Val) (b0 : B)
    (hf : ∀ i (hi : i < n) b, LaneOK E tgt ins V bF b (cf i) (sf i hi b)) :
    LaneOK E tgt ins V bF b0
      (Val.vec <$> (List.range n).toArray.mapM cf) (sVecLoop n sf b0) := by
  have h := sVecLoop_go_ok n sf cf hf n 0 b0 #[] #[] (by omega) (Nat.zero_le _) ⟨rfl, fun _ hi => by cases hi⟩
  have heq : (((List.range n).drop 0).mapM cf >>= fun rest => pure (Val.vec (#[] ++ rest.toArray))) =
      (Val.vec <$> (List.range n).toArray.mapM cf) := by
    rw [List.drop_zero, Array.mapM_eq_mapM_toList]
    cases (List.range n).mapM cf <;> simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  rw [heq] at h; exact h

private theorem array_mapM_eq_range {α β : Type} (xs : Array α) (f : α → R β) (g : Nat → R β)
    (h : ∀ i (hi : i < xs.size), f xs[i] = g i) :
    xs.mapM f = (List.range xs.size).toArray.mapM g := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  have go : ∀ (k : Nat) (l : List α) (hk : k ≤ xs.size) (hl : l.length = xs.size - k),
      (∀ j (hj : j < l.length), l[j] = xs[k + j]'(by omega)) →
      l.mapM f = ((List.range xs.size).drop k).mapM g := by
    intro k l; induction l generalizing k with
    | nil => intro hk hl _; rw [List.drop_eq_nil_of_le (by simp at hl ⊢; omega)]; rfl
    | cons a l ih =>
      intro hk hl hget
      have hlt : k < xs.size := by simp at hl; omega
      rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range, List.mapM_cons, List.mapM_cons]
      have h0 := hget 0 (by simp); simp at h0; rw [h0, h k hlt]
      rw [ih (k + 1) (by omega) (by simp at hl; omega) (fun j hj => by
        have := hget (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)]
  rw [show xs.toList.mapM f = (List.range xs.size).mapM g by
    simpa using go 0 xs.toList (Nat.zero_le _) (by simp) (fun j hj => by simp)]

/-- Unary vector lifting simulation via `sVecLoop_ok`. -/
private theorem sVecUn_ok {ins : PI} (f : B → SV → LaneOut) (cf : Val → R Val)
    {b : B} {xs : Array SV} {cvs : Array Val} (hr : RegsOK V xs cvs)
    (hf : ∀ b i (h1 : i < xs.size) (h2 : i < cvs.size),
      LaneOK E tgt ins V bF b (cf cvs[i]) (f b xs[i])) :
    LaneOK E tgt ins V bF b (lift1 cf (.vec cvs)) (sVecUn f b xs) := by
  have hmap : lift1 cf (.vec cvs) = Val.vec <$> (List.range xs.size).toArray.mapM (fun i => cf cvs[i]!) := by
    simp only [lift1, hr.1]
    rw [array_mapM_eq_range cvs cf (fun i => cf cvs[i]!) fun i hi => by simp [hi]]
  rw [hmap]; unfold sVecUn
  exact sVecLoop_ok xs.size _ _ b fun i hi b0 => by
    simpa [hr.1 ▸ hi] using hf b0 i hi (hr.1 ▸ hi)

/-- Binary vector lifting simulation via `sVecLoop_ok`. -/
private theorem sVecBin_ok {ins : PI} (f : B → SV → SV → LaneOut) (cf : Val → Val → R Val)
    {b : B} {xs ys : Array SV} {cvs dvs : Array Val}
    (hrx : RegsOK V xs cvs) (hry : RegsOK V ys dvs)
    (hf : ∀ b i (h1 : i < xs.size) (h2 : i < ys.size) (h1' : i < cvs.size) (h2' : i < dvs.size),
      LaneOK E tgt ins V bF b (cf cvs[i] dvs[i]) (f b xs[i] ys[i])) :
    LaneOK E tgt ins V bF b (lift2 cf (.vec cvs) (.vec dvs)) (sVecBin f b xs ys) := by
  unfold sVecBin
  by_cases hsz : xs.size = ys.size
  · have hszc : cvs.size = dvs.size := hrx.1.symm.trans (hsz.trans hry.1)
    simp only [hsz, ↓reduceDIte]
    have hzip : (cvs.zip dvs).size = xs.size := by simp [Array.size_zip, hszc, hrx.1]
    have hmap : lift2 cf (.vec cvs) (.vec dvs) =
        Val.vec <$> (List.range xs.size).toArray.mapM (fun i => cf cvs[i]! dvs[i]!) := by
      simp only [lift2, hszc, beq_self_eq_true, ↓reduceIte]
      rw [← hzip, array_mapM_eq_range (cvs.zip dvs) (fun ab => cf ab.1 ab.2) (fun i => cf cvs[i]! dvs[i]!)
        fun i hi => by
          have h1 : i < cvs.size := by rw [hzip, hrx.1] at hi; exact hi
          simp [Array.getElem_zip, h1, hszc ▸ h1]]
    rw [hmap]
    exact sVecLoop_ok xs.size _ _ b fun i hi b0 => by
      simpa [hrx.1 ▸ hi, hszc ▸ hrx.1 ▸ hi] using hf b0 i hi (hsz ▸ hi) (hrx.1 ▸ hi) (hszc ▸ hrx.1 ▸ hi)
  · simp only [hsz, ↓reduceDIte]; trivial

private theorem unset_false_of_hasUndef_false {sv : SV} (h : sv.hasUndef = false) :
    sv.unset = false := by
  cases sv with
  | conc u => cases u with | undef _ => simp [SV.hasUndef, valHasUndef] at h | _ => rfl
  | _ => rfl

private theorem asVec_hasUndef_false {sv : SV} {es : Array SV}
    (hav : sv.asVec = some es) (hu : sv.hasUndef = false) {i : Nat} (hi : i < es.size) :
    es[i].hasUndef = false := by
  cases sv with
  | vec es0 =>
    simp only [SV.asVec, Option.some.injEq] at hav; subst hav; simp only [SV.hasUndef] at hu
    cases h : es0[i].hasUndef
    · rfl
    · exfalso; have : (es0.attach.any fun ⟨e, _⟩ => e.hasUndef) = true := by
        rw [Array.any_eq_true]; exact ⟨i, by simpa using hi, by simp [h]⟩
      rw [this] at hu; cases hu
  | conc u =>
    cases u with
    | vec vs =>
      simp only [SV.asVec, Option.some.injEq] at hav; subst hav
      simp only [SV.hasUndef, valHasUndef] at hu; simp only [Array.getElem_map, SV.hasUndef]
      have hiv : i < vs.size := by simpa using hi
      cases h : valHasUndef vs[i]
      · rfl
      · exfalso; have : (vs.attach.any fun ⟨e, _⟩ => valHasUndef e) = true := by
          rw [Array.any_eq_true]; exact ⟨i, by simpa using hiv, by simp [h]⟩
        rw [this] at hu; cases hu
    | _ => simp [SV.asVec] at hav
  | _ => simp [SV.asVec] at hav

/-- Shared step combinator for `sPureUn` (`fneg`, non-bitcast `cast`). -/
private theorem pureUnStep_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b : B}
    {a : Opnd} (sf : B → SV → LaneOut) (cf : Val → R Val)
    (hunset : ∀ regs st cm, RegsOK V s.regs regs → isUnset (fetch regs a) = true →
      step ops p nh (s.th regs st) cm () =
        cfault s regs st (insAt p s.fn s.pc) cm (.unsupported "use of a local before its definition"))
    (hstep : ∀ regs st cm, RegsOK V s.regs regs →
      isUnset (fetch regs a) = false → Eval.hasUndef (fetch regs a) = false →
      step ops p nh (s.th regs st) cm () =
        cput s regs st (insAt p s.fn s.pc) cm (lift1 cf (fetch regs a)) 0)
    (hlane : ∀ b0 sx vx, RegOK V sx vx → sx.hasUndef = false →
      LaneOK E tgt (insAt p s.fn s.pc) V bF b0 (cf vx) (sf b0 sx)) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sPureUn E tgt (insAt p s.fn s.pc) s m b sf (sfetch s.regs a)) := by
  unfold sPureUn
  by_cases hu : (sfetch s.regs a).unset = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ =>
      hunset regs st cm hr (by rw [← (hr.fetch a).unset]; exact hu)
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : (sfetch s.regs a).hasUndef = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have hux : (sfetch s.regs a).hasUndef = false := Bool.eq_false_iff.mpr hud
      have hst : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm (lift1 cf (fetch regs a)) 0 := fun regs st cm hr =>
        hstep regs st cm hr (by rw [← (hr.fetch a).unset]; exact unset_false_of_hasUndef_false hux)
          ((hr.fetch a).hasUndef_false hux)
      cases hva : (sfetch s.regs a).asVec with
      | some xs =>
        have hok : ∀ {cvs}, RegsOK V xs cvs →
            LaneOK E tgt (insAt p s.fn s.pc) V bF b (lift1 cf (.vec cvs)) (sVecUn sf b xs) :=
          fun hrx => sVecUn_ok _ _ hrx fun b0 i h1 h1' =>
            hlane b0 _ _ (hrx.2 i h1 h1') (asVec_hasUndef_false hva hux h1)
        refine finishLane_of_ok ?_ fun regs st cm hr _ _ => ?_
        · obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
          obtain ⟨_, _, hrx⟩ := asVec_some hva (hr0.fetch a); exact ⟨_, hok hrx⟩
        · obtain ⟨_, hfa, hrx⟩ := asVec_some hva (hr.fetch a)
          exact ⟨_, by rw [hst regs st cm hr, hfa], hok hrx⟩
      | none =>
        refine finishLane_of_ok ?_ fun regs st cm hr _ _ => ?_
        · obtain ⟨_, hvx⟩ := regOK_inhabited V (sfetch s.regs a); exact ⟨_, hlane b _ _ hvx hux⟩
        · have hnv := asVec_none hva (hr.fetch a)
          have hlift : lift1 cf (fetch regs a) = cf (fetch regs a) := by
            cases h1 : fetch regs a <;> simp [lift1]; exact absurd h1 (hnv _)
          exact ⟨_, by rw [hst regs st cm hr, hlift], hlane b _ _ (hr.fetch a) hux⟩

/-- Shared step combinator for `sPureBin` (`ibin`, `icmp`, `fbin`). -/
private theorem pureBinStep_pv {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b : B}
    {a c : Opnd} {msg : String} (sf : B → SV → SV → LaneOut) (cf : Val → Val → R Val)
    (hpo : pureOpnds (insAt p s.fn s.pc).op = some #[a, c])
    (hpv : ∀ f : Opnd → Val,
      (isUnset (f a) || isUnset (f c)) = true →
        pv ops f (insAt p s.fn s.pc).op = .fault (.unsupported "use of a local before its definition"))
    (hpvOk : ∀ f : Opnd → Val,
      isUnset (f a) = false → isUnset (f c) = false →
      Eval.hasUndef (f a) = false → Eval.hasUndef (f c) = false →
        pv ops f (insAt p s.fn s.pc).op = .put (lift2 cf (f a) (f c)) 0)
    (hlane : ∀ b0 sx sy vx vy, RegOK V sx vx → RegOK V sy vy →
      sx.hasUndef = false → sy.hasUndef = false →
      LaneOK E tgt (insAt p s.fn s.pc) V bF b0 (cf vx vy) (sf b0 sx sy)) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sPureBin E tgt (insAt p s.fn s.pc) s m b sf (sfetch s.regs a) (sfetch s.regs c) msg) := by
  unfold sPureBin
  by_cases hu : ((sfetch s.regs a).unset || (sfetch s.regs c).unset) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_pure ops p s regs st cm hpo, pvK_eq,
        hpv (fetch regs) (by rw [← (hr.fetch a).unset, ← (hr.fetch c).unset]; exact hu)]; rfl
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : ((sfetch s.regs a).hasUndef || (sfetch s.regs c).hasUndef) = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have ⟨hux, huy⟩ : (sfetch s.regs a).hasUndef = false ∧ (sfetch s.regs c).hasUndef = false :=
        Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hud)
      have hst : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm (lift2 cf (fetch regs a) (fetch regs c)) 0 := fun regs st cm hr => by
        rw [step_pure ops p s regs st cm hpo, pvK_eq,
          hpvOk (fetch regs)
            (by rw [← (hr.fetch a).unset]; exact unset_false_of_hasUndef_false hux)
            (by rw [← (hr.fetch c).unset]; exact unset_false_of_hasUndef_false huy)
            ((hr.fetch a).hasUndef_false hux) ((hr.fetch c).hasUndef_false huy)]; rfl
      cases hva : (sfetch s.regs a).asVec with
      | some xs =>
        cases hvc : (sfetch s.regs c).asVec with
        | none => trivial
        | some ys =>
          have hok : ∀ {cvs dvs}, RegsOK V xs cvs → RegsOK V ys dvs →
              LaneOK E tgt (insAt p s.fn s.pc) V bF b (lift2 cf (.vec cvs) (.vec dvs)) (sVecBin sf b xs ys) :=
            fun hrx hry => sVecBin_ok _ _ hrx hry fun b0 i h1 h2 h1' h2' =>
              hlane b0 _ _ _ _ (hrx.2 i h1 h1') (hry.2 i h2 h2')
                (asVec_hasUndef_false hva hux h1) (asVec_hasUndef_false hvc huy h2)
          refine finishLane_of_ok ?_ fun regs st cm hr _ _ => ?_
          · obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
            obtain ⟨_, _, hrx⟩ := asVec_some hva (hr0.fetch a)
            obtain ⟨_, _, hry⟩ := asVec_some hvc (hr0.fetch c); exact ⟨_, hok hrx hry⟩
          · obtain ⟨_, hfa, hrx⟩ := asVec_some hva (hr.fetch a)
            obtain ⟨_, hfc, hry⟩ := asVec_some hvc (hr.fetch c)
            exact ⟨_, by rw [hst regs st cm hr, hfa, hfc], hok hrx hry⟩
      | none =>
        cases hvc : (sfetch s.regs c).asVec with
        | some _ => trivial
        | none =>
          refine finishLane_of_ok ?_ fun regs st cm hr _ _ => ?_
          · obtain ⟨_, hvx⟩ := regOK_inhabited V (sfetch s.regs a)
            obtain ⟨_, hvy⟩ := regOK_inhabited V (sfetch s.regs c); exact ⟨_, hlane b _ _ _ _ hvx hvy hux huy⟩
          · have hnv1 := asVec_none hva (hr.fetch a); have hnv2 := asVec_none hvc (hr.fetch c)
            have hlift : lift2 cf (fetch regs a) (fetch regs c) = cf (fetch regs a) (fetch regs c) := by
              cases h1 : fetch regs a <;> cases h2 : fetch regs c <;> simp [lift2]
              all_goals first | exact absurd h1 (hnv1 _) | exact absurd h2 (hnv2 _)
            exact ⟨_, by rw [hst regs st cm hr, hlift], hlane b _ _ _ _ (hr.fetch a) (hr.fetch c) hux huy⟩

/-! ## Integer arithmetic, shifts, division (`sibin`, via `CoreExec.intBinCore_sound`) -/

private theorem not_holds_false {env : Nat → Nat} (G : Good env V bF ans) {b : B} {a : Arg}
    (h : ((b.node { op := .not, w := 1, a }).1.assume (b.node { op := .not, w := 1, a }).2).le bF) :
    (a.val V 1).getLsbD 0 = false := by
  have hnc := G.assumed h; rw [G.holds_node (B.le_of_assume h)] at hnc
  simp only [Node.sem, BitVec.getLsbD_not] at hnc; cases hb : (a.val V 1).getLsbD 0 <;> simp_all

private theorem assume_not_false {env : Nat → Nat} (G : Good env V bF ans) {b b1 : B}
    {a na : Arg} (hn : b.node { op := .not, w := 1, a } = (b1, na))
    (hle : (b1.assume na).le bF) : (a.val V 1).getLsbD 0 = false := by
  have ha := G.assumed hle
  simp only [holds, G.val_node hn (B.le_of_assume hle) 1, Node.sem, BitVec.setWidth_eq,
    BitVec.getLsbD_not] at ha; simpa using ha

private theorem assume_eq_imm {env : Nat → Nat} (G : Good env V bF ans) {b b1 : B} {w : Nat}
    {a : Arg} {k : Nat} {eq : Arg}
    (heq : b.node { op := .eq, w := 1, aw := w, a, b := .imm k } = (b1, eq))
    (hle : (b1.assume eq).le bF) : a.val V w = BitVec.ofNat w k := by
  have ha := G.assumed hle
  simp only [holds, G.val_node heq (B.le_of_assume hle) 1, Node.sem, BitVec.setWidth_eq, Arg.val_imm] at ha
  cases hbb : (a.val V w == BitVec.ofNat w k)
  · simp [hbb, BitVec.ofBool] at ha
  · exact beq_iff_eq.mp hbb

/-- State-free lane relation lifting `CoreExec.IntBinPolicy.Sound` to `LaneOK`. -/
private def laneResOK (E : Env) (tgt : Target) (ins : PI) (V : Nat → PBV) {w : Nat}
    (cf : R (PoisonOr (BitVec w))) : LaneRes → Prop
  | .ok sv => ∃ v, cf.map (ofW w) = .ok v ∧ RegOK V sv v
  | .fault f => cf.map (ofW w) = .error f
  | .hit c => holds V c → ∃ f, cf.map (ofW w) = .error f ∧ tgt.hit E (.fault f ins.line) = true
  | .stop _ => True

private theorem bBvLogic_run {α : Type} {m : StateM B α} {P : α → Prop}
    (h : (bBvLogic bF).Wp m P) (b : B) {a : α} {b' : B} (hrun : m.run b = (a, b')) :
    BStep b b' ∧ (b'.le bF → P a) := by
  have h0 := h b; rwa [hrun] at h0

private theorem laneOK_of_runLane {ins : PI} {b : B} {w : Nat} {cf : R (PoisonOr (BitVec w))}
    {m : StateM B LaneRes} (h : (bBvLogic bF).Wp m (laneResOK E tgt ins V cf)) :
    LaneOK E tgt ins V bF b (cf.map (ofW w)) (runLane b m) := by
  unfold runLane
  cases hm : m.run b with | mk r b' =>
  have ⟨hs, hp⟩ := bBvLogic_run h b hm
  cases r with
  | stop _ => trivial
  | ok _ | fault _ | hit _ => exact ⟨hs.1, hs.2, hp⟩

private theorem symGuardSafe_wp {env : Nat → Nat} (G : Good env V bF ans) (ins : PI)
    {w : Nat} {okB : Bool} {c : Arg} {k : StateM B LaneRes} {cf : R (PoisonOr (BitVec w))}
    (hfail : okB = false → cf = .ok .poison)
    (hk : (bBvLogic bF).Wp k fun r => okB = true → laneResOK E tgt ins V cf r) :
    (bBvLogic bF).Wp (symGuardSafe w c k) fun r =>
      (c.val V 1).getLsbD 0 = okB → laneResOK E tgt ins V cf r := by
  intro b
  dsimp only [symGuardSafe, bBvLogic, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
    Id.run, bBvOps, bNode]
  by_cases hbit : b.bit c = true
  · simp only [hbit, ↓reduceIte]
    have ⟨hs, hp⟩ := hk (b.assume c)
    exact ⟨bStep_trans ⟨B.le_assume b c, rfl⟩ hs, fun hle hc =>
      hp hle (by rw [← hc]; exact G.assumed (B.le_trans hs.1 hle))⟩
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨B.le_trans (B.le_node _ _) (B.le_assume _ _), rfl⟩, fun hle hc => ?_⟩
    have h0 : okB = false := hc ▸ not_holds_false G hle
    exact ⟨.poison (.int w), by rw [hfail h0]; rfl, RegOK.mkConc _⟩

private theorem symIntBinPolicy_sound {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) :
    (symIntBinPolicy tgt ins.line).Sound (bBvLogic bF) V (laneResOK E tgt ins V) where
  retVal {w a res} hr _ := ⟨bStep_refl _, fun _ => ⟨.int w (u64 res), rfl, by simp [RegOK, hr]⟩⟩
  guardSafe hc hfail hk := (bBvLogic bF).wp_mono (symGuardSafe_wp G ins hfail hk) fun _ h => h hc
  guardSafe2 {w _ _ c1 c2 ok1 ok2 k cf} h1 h2 hfail hk :=
    (bBvLogic bF).wp_seq ((bBvOps_sound G).and1 c1 c2) fun c =>
      (bBvLogic bF).wp_mono
        (symGuardSafe_wp G ins (okB := ok1 && ok2) hfail
          ((bBvLogic bF).wp_mono hk fun _ hr h12 => by
            obtain ⟨h1', h2'⟩ := Bool.and_eq_true_iff.mp h12; exact hr h1' h2'))
        fun _ hres hc => hres (by rw [hc, h1, h2])
  guardDivFault {w x y signed k cf} _ hzero hovf hk := by
    have hcont : ∀ (c : Arg),
        (bBvLogic bF).Wp (do
          if (← get).bit c then
            pure (if tgt.kind == .div && tgt.line == ins.line then .hit c else .stop "division fault")
          else
            let nc ← bBvOps.not1 c
            modify (·.assume nc)
            k)
        fun r =>
          (c.val V 1).getLsbD 0 =
            ((y.val V w == 0#w) || (signed && ((x.val V w == BitVec.intMin w) && (y.val V w == BitVec.allOnes w)))) →
          laneResOK E tgt ins V cf r := fun c b => by
      dsimp only [bBvLogic, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
        Id.run, bBvOps, bNode]
      by_cases hbit : b.bit c = true
      · simp only [hbit, ↓reduceIte]
        by_cases htg : (tgt.kind == .div && tgt.line == ins.line) = true
        · simp only [htg, ↓reduceIte]
          refine ⟨bStep_refl _, fun _ hcval hc => ?_⟩
          simp only [holds, hcval, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          simp only [Bool.and_eq_true, beq_iff_eq] at htg
          rcases hc with hy | ⟨hsig, hx, hy⟩
          · exact ⟨.divByZero, by rw [hzero hy]; rfl, by simp [Target.hit, kindOf, htg.1, htg.2]⟩
          · exact ⟨.divOverflow, by rw [hovf hsig hx hy]; rfl, by simp [Target.hit, kindOf, htg.1, htg.2]⟩
        · simp only [htg, Bool.false_eq_true, ↓reduceIte]; exact ⟨bStep_refl _, fun _ _ => trivial⟩
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        let b1 := (b.node { op := .not, w := 1, a := c }).1.assume (b.node { op := .not, w := 1, a := c }).2
        have hb1 : BStep b b1 := ⟨B.le_trans (B.le_node _ _) (B.le_assume _ _), rfl⟩
        have ⟨hs, hp⟩ := hk b1
        refine ⟨bStep_trans hb1 hs, fun hle hcval => ?_⟩
        have h0 : ((y.val V w == 0#w) || (signed && ((x.val V w == BitVec.intMin w) && (y.val V w == BitVec.allOnes w)))) = false :=
          hcval ▸ not_holds_false G (B.le_trans hs.1 hle)
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h0
        refine hp hle h0.1 fun hsig ⟨hx, hy⟩ => ?_
        rcases h0.2 with hns | hnx | hny
        · rw [hsig] at hns; cases hns
        · exact hnx hx
        · exact hny hy
    refine (bBvLogic bF).wp_seq (CoreExec.divZeroCond_sound (bBvOps_sound G) w y) fun z => ?_
    cases signed
    · exact (bBvLogic bF).wp_mono (hcont z) fun _ hr hz => hr (by simpa using hz)
    · exact (bBvLogic bF).wp_seq (CoreExec.sdivOvfCond_sound (bBvOps_sound G) w x y) fun ov =>
        (bBvLogic bF).wp_seq ((bBvOps_sound G).or1 z ov) fun c =>
          (bBvLogic bF).wp_mono (hcont c) fun _ hr hor hov hz => hr (by rw [hor, hz, hov]; rfl)
  unsup _ := ⟨bStep_refl _, fun _ => trivial⟩

theorem sibinWLane_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : BinOp) (fl : Flags) {w : Nat} (hw : 0 < w ∧ w ≤ 64) (xa ya : Arg) :
    LaneOK E tgt ins V bF b
      ((binSpec op (Concrete.intFlags fl) (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w))
      (sibinWLane tgt ins.line b op fl w xa ya) :=
  laneOK_of_runLane (CoreExec.intBinCore_sound (bBvOps_sound G) (symIntBinPolicy_sound G ins) op fl hw.1 xa ya)

private theorem regOK_eq_conc_of_non_int {sv : SV} {v : Val} (h : RegOK V sv v)
    (hnint : ∀ w a, sv ≠ .int w a) (hv : ∀ k b, v ≠ .flt k b)
    (hp : ∀ as q, v ≠ .ptr as q) (hvec : ∀ vs, v ≠ .vec vs) (hagg : ∀ vs, v ≠ .agg vs) :
    sv = .conc v := by
  cases sv with
  | conc _ => simp only [RegOK] at h; rw [h]
  | int w a => exact absurd rfl (hnint w a)
  | flt k => simp only [RegOK] at h; obtain ⟨b, rfl⟩ := h; exact absurd rfl (hv k b)
  | ptr _ _ _ _ => simp only [RegOK] at h; exact absurd h (hp _ _)
  | vec _ => simp only [RegOK] at h; obtain ⟨vs, rfl, _⟩ := h; exact absurd rfl (hvec vs)
  | agg _ => simp only [RegOK] at h; obtain ⟨vs, rfl, _⟩ := h; exact absurd rfl (hagg vs)

theorem sibinLane_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : BinOp) (fl : Flags) (lane : Ty) {sx sy : SV} {vx vy : Val}
    (hx : RegOK V sx vx) (hy : RegOK V sy vy) (huy : sy.hasUndef = false) :
    LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy)
      (sibinLane tgt ins.line b op fl lane sx sy) := by
  unfold sibinLane
  have hgen : LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy)
      (match SV.width2 sx sy with
       | none => .stop "operands"
       | some w =>
         if !(0 < w ∧ w ≤ 64) then .stop "width" else
         match intArg w sx, intArg w sy with
         | some xa, some ya => sibinWLane tgt ins.line b op fl w xa ya
         | _, _ => .stop "operands") := by
    cases SV.width2 sx sy with
    | none => trivial
    | some w =>
      dsimp only; split
      · trivial
      · rename_i hw; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        cases hxa : intArg w sx with
        | none => trivial
        | some xa =>
          cases hya : intArg w sy with
          | none => trivial
          | some ya =>
            rw [intArg_ok hxa hx, intArg_ok hya hy]; simp only [ibinLane, choose]
            rw [hI.bin op fl lane w _ _ hw.1 hw.2]; exact sibinWLane_ok G ins b op fl hw xa ya
  split
  · simp only [RegOK] at hy; subst hy
    cases hd : Eval.isDiv op <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, by cases vx <;> (simp [ibinLane, hd]; try rfl), RegOK.mkConc _⟩⟩
    · exact ⟨B.le_refl _, rfl, fun _ => by cases vx <;> (simp [ibinLane, hd]; try rfl)⟩
  · simp only [RegOK] at hx hy; subst hx hy
    cases hd : Eval.isDiv op <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, by simp [ibinLane, hd]; rfl, RegOK.mkConc _⟩⟩
    · exact ⟨B.le_refl _, rfl, fun _ => by simp [ibinLane, hd]; rfl⟩
  · simp only [RegOK] at hx hy; subst hx hy
    cases hd : Eval.isDiv op <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, by simp [ibinLane, hd]; rfl, RegOK.mkConc _⟩⟩
    · exact ⟨B.le_refl _, rfl, fun _ => by simp [ibinLane, hd]; rfl⟩
  · simp only [RegOK] at hx; subst hx
    cases hd : Eval.isDiv op <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, ?_, RegOK.mkConc _⟩⟩
      unfold ibinLane; dsimp only; split <;> simp_all <;> rfl
    · trivial
  · rename_i _ _ _ h1 h2 h3 h4
    simp only [RegOK] at hx; subst hx
    have hvu : valHasUndef vy = false := hy.valHasUndef ▸ huy
    have hnint : ∀ w a, sy ≠ .int w a := fun w a heq => h4 w a heq
    have hny_p : ∀ ty, vy ≠ .poison ty := fun ty heq =>
      h1 ty (heq ▸ regOK_eq_conc_of_non_int hy hnint (by simp [heq]) (by simp [heq]) (by simp [heq]) (by simp [heq]))
    have hny_u : ∀ ty, vy ≠ .undef ty := fun ty heq => by rw [heq] at hvu; simp [valHasUndef] at hvu
    have hny_i0 : ∀ w, vy ≠ .int w 0 := fun w heq =>
      h2 w (heq ▸ regOK_eq_conc_of_non_int hy hnint (by simp [heq]) (by simp [heq]) (by simp [heq]) (by simp [heq]))
    have hny_w0 : ∀ w, vy ≠ .wide w 0 0 := fun w heq =>
      h3 w (heq ▸ regOK_eq_conc_of_non_int hy hnint (by simp [heq]) (by simp [heq]) (by simp [heq]) (by simp [heq]))
    refine ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, ?_, RegOK.mkConc _⟩⟩
    unfold ibinLane; dsimp only; split <;> first | rfl | simp_all
  · exact hgen

theorem sibin_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {op : BinOp} {fl : Flags} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .ibin op fl lane a c) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sPureBin E tgt (insAt p s.fn s.pc) s m b (sibinLane tgt (insAt p s.fn s.pc).line · op fl lane)
        (sfetch s.regs a) (sfetch s.regs c)) :=
  pureBinStep_pv _ (ibinLane ops op fl lane) (by rw [hop]; rfl)
    (fun f hu => by rw [hop]; simp only [pv, pvK]; cases h1 : f a <;> cases h2 : f c <;>
      (rw [h1, h2] at hu; first | (simp [hu]; done) | simp [isUnset] at hu))
    (fun f hu1 hu2 hd1 hd2 => by
      rw [hop]; simp only [pv, pvK]; cases h1 : f a <;> cases h2 : f c
      case int.int => simp [lift2, ibinLane, choose]
      all_goals rw [h1] at hu1 hd1; rw [h2] at hu2 hd2; simp [hu1, hu2, hd1, hd2, undefNote])
    (fun b0 _ _ _ _ hx hy _ huy => sibinLane_ok hI G _ b0 op fl lane hx hy huy)

/-! ## Integer comparisons (`sicmp`, via `CoreExec.icmpCore_sound`) -/

theorem sicmpWLane_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (pr : ICmp) (w : Nat) (xa ya : Arg) :
    LaneOK E tgt ins V bF b
      (.ok (.int 1 (u64 (BitVec.ofBool (IntSpec.icmp pr (xa.val V w) (ya.val V w))))))
      (sicmpWLane b pr w xa ya) := by
  unfold sicmpWLane
  cases hm : (CoreExec.icmpCore bBvOps pr w xa ya).run b with | mk r b' =>
  have ⟨hs, hp⟩ := bBvLogic_run (CoreExec.icmpCore_sound (bBvOps_sound G) pr w xa ya) b hm
  exact ⟨hs.1, hs.2, fun hle => ⟨_, rfl, by simp [RegOK, hp hle]⟩⟩

theorem sicmpLane_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (ins : PI)
    (b : B) (pr : ICmp) (lane : Ty) {sx sy : SV} {vx vy : Val}
    (hx : RegOK V sx vx) (hy : RegOK V sy vy) :
    LaneOK E tgt ins V bF b (icmpLane ops pr lane vx vy) (sicmpLane b pr sx sy) := by
  unfold sicmpLane
  split
  · simp only [RegOK] at hx; rw [hx]; exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.int 1), rfl, RegOK.mkConc _⟩⟩
  · simp only [RegOK] at hy; rw [hy]; exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.int 1), by cases vx <;> rfl, RegOK.mkConc _⟩⟩
  · cases SV.width2 sx sy with
    | none => trivial
    | some w =>
      dsimp only; split
      · trivial
      · rename_i hw; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        cases hxa : intArg w sx with
        | none => trivial
        | some xa =>
          cases hya : intArg w sy with
          | none => trivial
          | some ya =>
            rw [intArg_ok hxa hx, intArg_ok hya hy]
            simp only [icmpLane, choose, hI.cmp pr lane w _ _ hw.1 hw.2]
            exact sicmpWLane_ok G ins b pr w xa ya

theorem sicmp_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {pr : ICmp} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .icmp pr lane a c) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sPureBin E tgt (insAt p s.fn s.pc) s m b (sicmpLane · pr) (sfetch s.regs a) (sfetch s.regs c)) :=
  pureBinStep_pv _ (icmpLane ops pr lane) (by rw [hop]; rfl)
    (fun f hu => by rw [hop]; simp only [pv, pvK]; cases h1 : f a <;> cases h2 : f c <;>
      (rw [h1, h2] at hu; first | (simp [hu]; done) | simp [isUnset] at hu))
    (fun f hu1 hu2 hd1 hd2 => by
      rw [hop]; simp only [pv, pvK]; cases h1 : f a <;> cases h2 : f c
      case int.int => simp [lift2, icmpLane, choose]
      all_goals rw [h1] at hu1 hd1; rw [h2] at hu2 hd2; simp [hu1, hu2, hd1, hd2, undefNote])
    (fun b0 _ _ _ _ hx hy _ _ => sicmpLane_ok hI G _ b0 pr lane hx hy)

/-! ## Casts (`scast`, via `CoreExec.icastCore_sound`) -/

private def castLaneVal (ops : Ops σ) (op : CastOp) (fl : Flags) (sl dl : Ty) (vx : Val) : R Val :=
  let f : Val → R Val := match op with
    | .zext | .sext | .trunc => ops.icast op sl dl
    | .ptrtoint | .inttoptr | .addrspacecast => ops.pcast op sl dl
    | _ => ops.fcast op fl sl dl
  match vx with | .poison _ => pure (.poison dl) | _ => f (choose vx)

theorem scastLane_ok (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : CastOp) (fl : Flags) (sl dl : Ty) {sx : SV} {vx : Val}
    (hx : RegOK V sx vx) :
    LaneOK E tgt ins V bF b (castLaneVal ops op fl sl dl vx) (scastLane b op sl dl sx) := by
  unfold scastLane
  split
  · simp only [RegOK] at hx; subst hx; exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison dl, rfl, RegOK.mkConc _⟩⟩
  · have hintCast : ∀ (w v : Nat), (op = .zext ∨ op = .sext ∨ op = .trunc) →
        sl = .int w → dl = .int v →
        LaneOK E tgt ins V bF b (castLaneVal ops op fl sl dl vx)
          (match intArg w sx with
           | some xa => match CoreExec.icastCore bBvOps op w v xa with
             | some m => let (r, b') := m.run b; .ok b' (.int v r)
             | none => .stop "int cast widths"
           | none => .stop "int cast operand") := fun w v hop hsl hdl => by
      subst hsl hdl
      cases hxa : intArg w sx with
      | none => trivial
      | some xa =>
        dsimp only
        cases hm : CoreExec.icastCore bBvOps op w v xa with
        | none => trivial
        | some mc =>
          dsimp only; rw [intArg_ok hxa hx]
          have hsound := CoreExec.icastCore_sound (bBvOps_sound G) hm
          cases hr : mc.run b with | mk r b' =>
          have hr' : mc b = (r, b') := hr
          rcases hop with rfl | rfl | rfl <;>
            (obtain ⟨h1, h2, h3, hwp⟩ := hsound; have ⟨hs, hp⟩ := hwp b; rw [hr'] at hs hp
             exact ⟨hs.1, hs.2, fun hle => ⟨_, by
               simp only [castLaneVal, choose]
               first | exact hI.zext w v _ h1 h2 h3 | exact hI.sext w v _ h1 h2 h3 | exact hI.trunc w v _ h1 h2 h3,
               by simp [RegOK, hp hle]⟩⟩)
    have hfp : ∀ (k ko : FKind) (hf : ∀ bits, ∃ c, ops.fcast op fl (.float k) (.float ko) (.flt k bits) = .ok (.flt ko c)),
        sl = .float k → dl = .float ko → (op = .fpext ∨ op = .fptrunc) →
        LaneOK E tgt ins V bF b (castLaneVal ops op fl sl dl vx)
          (if sx.isFlt k then .ok b (.flt ko) else .stop "float cast operand") := fun k ko hf hsl hdl hop => by
      subst hsl hdl; by_cases hfl : sx.isFlt k = true
      · simp only [hfl, ↓reduceIte]; obtain ⟨bits, rfl⟩ := isFlt_ok hfl hx; obtain ⟨c, hc⟩ := hf bits
        exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt ko c, by rcases hop with rfl | rfl <;> simpa [castLaneVal, choose] using hc, RegOK.mkFlt c⟩⟩
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
    have hitof : ∀ (w : Nat) (ko : FKind)
        (hf : ∀ a, 0 < w → w ≤ 64 → ∃ c, ops.fcast op fl (.int w) (.float ko) (.int w a) = .ok (.flt ko c)),
        sl = .int w → dl = .float ko → (op = .sitofp ∨ op = .uitofp) →
        LaneOK E tgt ins V bF b (castLaneVal ops op fl sl dl vx)
          (if 0 < w ∧ w ≤ 64 ∧ (intArg w sx).isSome then .ok b (.flt ko) else .stop "itof cast operand") := fun w ko hf hsl hdl hop => by
      subst hsl hdl; by_cases hcond : 0 < w ∧ w ≤ 64 ∧ (intArg w sx).isSome
      · simp only [hcond]
        obtain ⟨hw0, hw64, his⟩ := hcond; obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.mp his
        rw [intArg_ok hxa hx]; obtain ⟨c, hc⟩ := hf _ hw0 hw64
        exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt ko c, by rcases hop with rfl | rfl <;> simpa [castLaneVal, choose] using hc, RegOK.mkFlt c⟩⟩
      · simp only [hcond, ↓reduceIte]; trivial
    cases op with
    | zext => cases sl with | int w => (cases dl with | int v => exact hintCast w v (.inl rfl) rfl rfl | _ => trivial) | _ => trivial
    | sext => cases sl with | int w => (cases dl with | int v => exact hintCast w v (.inr (.inl rfl)) rfl rfl | _ => trivial) | _ => trivial
    | trunc => cases sl with | int w => (cases dl with | int v => exact hintCast w v (.inr (.inr rfl)) rfl rfl | _ => trivial) | _ => trivial
    | fpext => cases sl with | float k => (cases dl with | float ko => exact hfp k ko (hF.fpext fl k ko) rfl rfl (.inl rfl) | _ => trivial) | _ => trivial
    | fptrunc => cases sl with | float k => (cases dl with | float ko => exact hfp k ko (hF.fptrunc fl k ko) rfl rfl (.inr rfl) | _ => trivial) | _ => trivial
    | sitofp => cases sl with | int w => (cases dl with | float ko => exact hitof w ko (hF.sitofp fl w ko) rfl rfl (.inl rfl) | _ => trivial) | _ => trivial
    | uitofp => cases sl with | int w => (cases dl with | float ko => exact hitof w ko (hF.uitofp fl w ko) rfl rfl (.inr rfl) | _ => trivial) | _ => trivial
    | addrspacecast =>
      cases dl with
      | ptr pt as =>
        cases sx with
        | ptr as0 alloc baseOff off =>
          simp only [RegOK] at hx; subst hx
          exact ⟨B.le_refl _, rfl, fun _ => ⟨.ptr (if alloc == 0 then as else as0) ⟨alloc, baseOff + (off.val V 64).toInt⟩,
            by simp only [castLaneVal, choose]; exact hG.addrspacecast sl pt as as0 _, by simp [RegOK]⟩⟩
        | conc u =>
          cases u with
          | ptr as0 q =>
            simp only [RegOK] at hx; subst hx
            exact ⟨B.le_refl _, rfl, fun _ => ⟨.ptr (if q.alloc == 0 then as else as0) q,
              by simp only [castLaneVal, choose]; exact hG.addrspacecast sl pt as as0 _, RegOK.mkConc _⟩⟩
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial

theorem scast_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {op : CastOp} {fl : Flags} {src dst : Ty} {a : Opnd} {pz : Val}
    (hop : (insAt p s.fn s.pc).op = .cast op fl src dst a pz) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (scast E tgt (insAt p s.fn s.pc) s m b op src dst pz (sfetch s.regs a)) := by
  have hunset : ∀ regs st cm, RegsOK V s.regs regs → isUnset (fetch regs a) = true →
      step ops p nh (s.th regs st) cm () =
        cfault s regs st (insAt p s.fn s.pc) cm (.unsupported "use of a local before its definition") :=
    fun regs st cm _ hu => by rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]; simp [pvK, hu]
  have hstep : ∀ regs st cm, RegsOK V s.regs regs →
      isUnset (fetch regs a) = false → Eval.hasUndef (fetch regs a) = false →
      step ops p nh (s.th regs st) cm () =
        cput s regs st (insAt p s.fn s.pc) cm (castVal ops op fl src dst pz (fetch regs a)) 0 :=
    fun regs st cm _ hu hd => by rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]; simp [pvK, hu, hd, undefNote]
  unfold scast
  cases hbc : op with
  | bitcast =>
    subst hbc
    by_cases hu : (sfetch s.regs a).unset = true
    · simp only [hu, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => hunset regs st cm hr (by rw [← (hr.fetch a).unset]; exact hu)
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hud : (sfetch s.regs a).hasUndef = true
      · simp only [hud, ↓reduceIte]; trivial
      · simp only [hud, Bool.false_eq_true, ↓reduceIte]
        have hux : (sfetch s.regs a).hasUndef = false := Bool.eq_false_iff.mpr hud
        by_cases hp : (isPtrTy src && isPtrTy dst) = true
        · simp only [hp, ↓reduceIte]
          exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ =>
            ⟨fetch regs a, hr.fetch a, by
              rw [hstep regs st cm hr (by rw [← (hr.fetch a).unset]; exact unset_false_of_hasUndef_false hux) ((hr.fetch a).hasUndef_false hux)]
              simp [castVal, hp]; rfl⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          cases hsa : sfetch s.regs a with
          | conc u =>
            cases u with
            | poison _ =>
              exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ =>
                ⟨pz, RegOK.mkConc pz, by
                  rw [hstep regs st cm hr (by rw [← (hr.fetch a).unset]; exact unset_false_of_hasUndef_false hux) ((hr.fetch a).hasUndef_false hux), fetch_conc hsa hr]
                  simp [castVal, hp]; rfl⟩
            | _ => trivial
          | _ => trivial
  | zext | sext | trunc | fpext | fptrunc | sitofp | uitofp | fptosi | fptoui | ptrtoint | inttoptr | addrspacecast =>
    exact pureUnStep_ok _ (castLaneVal ops op fl (laneOf src) (laneOf dst)) hunset
      (fun regs st cm hr hu hd => by rw [hstep regs st cm hr hu hd, hbc]; rfl)
      (fun b0 _ _ hx _ => by rw [hbc]; exact scastLane_ok hI hF hG G _ b0 _ fl _ _ hx)

/-! ## Select (`sselect`, via `sVecLoop_ok`) -/

private def selectLaneVal (err : String) (vc vx vy pz : Val) : R Val :=
  match vc with
  | .int _ b => pure (if b &&& 1 != 0 then vx else vy)
  | .poison _ => pure pz
  | .undef _ => pure vy
  | _ => throw (.unsupported err)

theorem sselectLane_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B) (err : String)
    {sc sx sy : SV} {vc vx vy pz : Val}
    (hc : RegOK V sc vc) (hx : RegOK V sx vx) (hy : RegOK V sy vy) :
    LaneOK E tgt ins V bF b (selectLaneVal err vc vx vy pz) (sselectLane b sc sx sy pz) := by
  unfold sselectLane
  cases sc with
  | conc _ =>
    simp only [RegOK] at hc; subst hc
    cases vc with
    | int _ cb => refine ⟨B.le_refl _, rfl, fun _ => ⟨if cb &&& 1 != 0 then vx else vy, rfl, by split <;> assumption⟩⟩
    | poison _ => exact ⟨B.le_refl _, rfl, fun _ => ⟨pz, rfl, RegOK.mkConc pz⟩⟩
    | _ => trivial
  | int w ca =>
    cases w with
    | zero => trivial
    | succ w' =>
      cases w' with
      | succ _ => trivial
      | zero =>
        simp only [RegOK] at hc; subst hc; dsimp only
        have hbr : LaneOK E tgt ins V bF b (selectLaneVal err (.int 1 (u64 (ca.val V 1))) vx vy pz)
            (if b.bit ca then .ok (b.assume ca) sx
             else let (b, nc) := b.node { op := .not, w := 1, a := ca }; .ok (b.assume nc) sy) := by
          by_cases hb : b.bit ca = true
          · simp only [hb, ↓reduceIte]
            exact ⟨B.le_assume _ _, rfl, fun hle => ⟨vx, by simp only [selectLaneVal, u64_bit, show (ca.val V 1).getLsbD 0 = true from G.assumed hle, ↓reduceIte]; rfl, hx⟩⟩
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨B.le_trans (B.le_node _ _) (B.le_assume _ _), rfl, fun hle => ⟨vy, by simp only [selectLaneVal, u64_bit, not_holds_false G hle, Bool.false_eq_true, ↓reduceIte]; rfl, hy⟩⟩
        generalize (SV.width2 sx sy).getD 0 = w
        cases hxa : intArg w sx with
        | none => exact hbr
        | some xa =>
          cases hya : intArg w sy with
          | none => exact hbr
          | some ya =>
            by_cases hw : 0 < w ∧ w ≤ 64
            · simp only [hw]
              refine ⟨B.le_node _ _, rfl, fun hle => ⟨_, rfl, ?_⟩⟩
              simp only [RegOK, G.val hle, Node.sem, intArg_ok hxa hx, intArg_ok hya hy, u64_bit]
              cases (ca.val V 1).getLsbD 0 <;> rfl
            · simp only [hw, ↓reduceIte]; trivial
  | _ => trivial

theorem sselect_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {c a d : Opnd} {pz : Val}
    (hop : (insAt p s.fn s.pc).op = .select c a d pz) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sselect E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs c) (sfetch s.regs a) (sfetch s.regs d) pz) := by
  unfold sselect
  by_cases hu : (sfetch s.regs c).unset = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_pure ops p s regs st cm (os := #[c, a, d]) (by rw [hop]; rfl), hop]
      have hu' : isUnset (fetch regs c) = true := by rw [← (hr.fetch c).unset]; exact hu
      simp [pvK, hu']
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : (sfetch s.regs c).hasUndef = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have huc : (sfetch s.regs c).hasUndef = false := Bool.eq_false_iff.mpr hud
      have hstep : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm
              (selectVal (fetch regs c) (fetch regs a) (fetch regs d) pz) 0 := fun regs st cm hr => by
        rw [step_pure ops p s regs st cm (os := #[c, a, d]) (by rw [hop]; rfl), hop]
        have hu' : isUnset (fetch regs c) = false := by rw [← (hr.fetch c).unset]; exact unset_false_of_hasUndef_false huc
        simp [pvK, hu', (hr.fetch c).hasUndef_false huc, undefNote]
      cases hvc : (sfetch s.regs c).asVec with
      | some cs =>
        cases hva : (sfetch s.regs a).asVec with
        | none => trivial
        | some xs =>
          cases hvd : (sfetch s.regs d).asVec with
          | none => trivial
          | some ys =>
            cases hpz : pz with
            | vec pzs =>
              by_cases hsz : cs.size = xs.size ∧ xs.size = ys.size ∧ ys.size = pzs.size
              · simp only [hsz]
                have ⟨hsz1, hsz2, hsz3⟩ := hsz
                have hgo_ok : ∀ {ccs cts cfs : Array Val},
                    RegsOK V cs ccs → RegsOK V xs cts → RegsOK V ys cfs →
                    LaneOK E tgt (insAt p s.fn s.pc) V bF b
                      (selectVal (.vec ccs) (.vec cts) (.vec cfs) (.vec pzs))
                      (sVecLoop cs.size (fun i hi b0 =>
                        sselectLane b0 cs[i] (xs[i]'(hsz1 ▸ hi)) (ys[i]'(hsz2 ▸ hsz1 ▸ hi))
                          (pzs[i]'(hsz3 ▸ hsz2 ▸ hsz1 ▸ hi))) b) := fun {ccs cts cfs} hrc hrx hry => by
                  have hclen1 : ccs.size = cts.size := hrc.1.symm.trans (hsz1.trans hrx.1)
                  have hclen2 : cts.size = cfs.size := hrx.1.symm.trans (hsz2.trans hry.1)
                  have hcpz : cfs.size = pzs.size := hry.1.symm.trans hsz3
                  have hselEq : selectVal (.vec ccs) (.vec cts) (.vec cfs) (.vec pzs) =
                      .vec <$> (List.range cs.size).toArray.mapM
                        (fun i => selectLaneVal "select condition lane" ccs[i]! cts[i]! cfs[i]! pzs[i]!) := by
                    simp only [selectVal, hclen1, hclen2, hcpz, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                      show pzs.size = cs.size by omega]
                    congr 1; rw [List.mapM_toArray, List.mapM_toArray]; congr 1
                    induction (List.range cs.size) with
                    | nil => rfl
                    | cons k l ih => simp only [List.mapM_cons, ih]; cases ccs[k]! <;> rfl
                  rw [hselEq]
                  exact sVecLoop_ok cs.size _ _ b fun i hi b0 => by
                    have h1 : i < ccs.size := hrc.1 ▸ hi
                    have h2 : i < cts.size := hclen1 ▸ h1
                    have h3 : i < cfs.size := hclen2 ▸ h2
                    have h4 : i < pzs.size := hcpz ▸ h3
                    simpa [h1, h2, h3, h4] using
                      sselectLane_ok G (insAt p s.fn s.pc) b0 "select condition lane"
                        (hrc.2 i hi h1) (hrx.2 i (hsz1 ▸ hi) h2) (hry.2 i (hsz2 ▸ hsz1 ▸ hi) h3)
                        (pz := pzs[i])
                refine finishLane_of_ok ?_ fun regs st cm hr _ _ => ?_
                · obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
                  obtain ⟨_, _, hrc⟩ := asVec_some hvc (hr0.fetch c)
                  obtain ⟨_, _, hrx⟩ := asVec_some hva (hr0.fetch a)
                  obtain ⟨_, _, hry⟩ := asVec_some hvd (hr0.fetch d); exact ⟨_, hgo_ok hrc hrx hry⟩
                · obtain ⟨_, hfc, hrc⟩ := asVec_some hvc (hr.fetch c)
                  obtain ⟨_, hfa, hrx⟩ := asVec_some hva (hr.fetch a)
                  obtain ⟨_, hfd, hry⟩ := asVec_some hvd (hr.fetch d)
                  exact ⟨_, by rw [hstep regs st cm hr, hfc, hfa, hfd, hpz], hgo_ok hrc hrx hry⟩
              · simp only [hsz]; trivial
            | _ => trivial
      | none =>
        refine finishLane_of_ok ?_ fun regs st cm hr _ _ => ?_
        · obtain ⟨_, hvc'⟩ := regOK_inhabited V (sfetch s.regs c)
          obtain ⟨_, hva'⟩ := regOK_inhabited V (sfetch s.regs a)
          obtain ⟨_, hvd'⟩ := regOK_inhabited V (sfetch s.regs d)
          exact ⟨_, sselectLane_ok G _ b "select condition" hvc' hva' hvd' (pz := pz)⟩
        · have hnv := asVec_none hvc (hr.fetch c)
          have hsel : selectVal (fetch regs c) (fetch regs a) (fetch regs d) pz =
              selectLaneVal "select condition" (fetch regs c) (fetch regs a) (fetch regs d) pz := by
            cases h1 : fetch regs c
            case vec vs => exact absurd h1 (hnv vs)
            all_goals simp [selectVal, selectLaneVal]
          exact ⟨_, by rw [hstep regs st cm hr, hsel],
            sselectLane_ok G _ b "select condition" (hr.fetch c) (hr.fetch a) (hr.fetch d)⟩

/-! ## Float ops (`sfbin`, `sfneg`) -/

theorem sfbinLane_ok (hF : FltOK ops) (ins : PI) (b : B) (op : BinOp) (fl : Flags) (k : FKind)
    {sx sy : SV} {vx vy : Val} (hx : RegOK V sx vx) (hy : RegOK V sy vy) :
    LaneOK E tgt ins V bF b (fbinLane ops op fl k vx vy) (sfbinLane b op k sx sy) := by
  unfold sfbinLane
  by_cases hfo : isFltOp op = true
  · simp only [hfo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hisf : isFloat op = true := by cases op <;> simp [isFltOp, isFloat] at hfo ⊢
    split
    · simp only [RegOK] at hx; rw [hx]; exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), rfl, RegOK.mkConc _⟩⟩
    · simp only [RegOK] at hy; rw [hy]; exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), by cases vx <;> rfl, RegOK.mkConc _⟩⟩
    · by_cases hfl : (sx.isFlt k && sy.isFlt k) = true
      · simp only [hfl, ↓reduceIte]; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hfl
        obtain ⟨a, rfl⟩ := isFlt_ok h1 hx; obtain ⟨c, rfl⟩ := isFlt_ok h2 hy
        obtain ⟨res, hres⟩ := hF.bin op fl k a c hisf
        exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt k res, by simpa [fbinLane, choose] using hres, RegOK.mkFlt res⟩⟩
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
  · simp only [Bool.eq_false_iff.mpr hfo, Bool.not_false, ↓reduceIte]; trivial

private def fnegLaneVal (ops : Ops σ) (fl : Flags) (k : FKind) (vx : Val) : R Val :=
  match vx with | .poison _ => pure (.poison (.float k)) | _ => ops.fneg fl k (choose vx)

theorem sfnegLane_ok (hF : FltOK ops) (ins : PI) (b : B) (fl : Flags) (k : FKind)
    {sx : SV} {vx : Val} (hx : RegOK V sx vx) :
    LaneOK E tgt ins V bF b (fnegLaneVal ops fl k vx) (sfnegLane b k sx) := by
  unfold sfnegLane; split
  · simp only [RegOK] at hx; subst hx; exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), rfl, RegOK.mkConc _⟩⟩
  · by_cases hfl : sx.isFlt k = true
    · simp only [hfl, ↓reduceIte]; obtain ⟨bits, rfl⟩ := isFlt_ok hfl hx
      obtain ⟨res, hres⟩ := hF.neg fl k bits
      exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt k res, by simpa [fnegLaneVal, choose] using hres, RegOK.mkFlt res⟩⟩
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial

/-! ## GEP, shuffle, aggregate, and pure instruction dispatch (`sgep`, `ssym`, `sconc`) -/

private theorem any_unset {s : SThread} {args : Array Opnd} {regs : Array Val}
    (hr : RegsOK V s.regs regs) :
    (args.map (fetch regs)).any isUnset = (args.map (sfetch s.regs)).any (·.unset) := by
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by simpa using hi, by simp only [Array.getElem_map] at h ⊢; rw [(hr.fetch _).unset]; exact h⟩,
         fun ⟨i, hi, h⟩ => ⟨i, by simpa using hi, by simp only [Array.getElem_map] at h ⊢; rw [← (hr.fetch _).unset]; exact h⟩⟩

theorem sgep_ok {hP : PrivOK ops E.layout} (hG : GepOK ops E.layout) {env : Nat → Nat}
    (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {srcTy : Ty} {fl : Flags} {base : Opnd} {idx : Array Opnd} {pz : Val}
    (hop : (insAt p s.fn s.pc).op = .gep srcTy fl base idx pz) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sgep E tgt (insAt p s.fn s.pc) s m b srcTy (sfetch s.regs base) (idx.map (sfetch s.regs)) pz) := by
  unfold sgep
  by_cases hu : ((sfetch s.regs base).unset || (idx.map (sfetch s.regs)).any (·.unset)) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_pure ops p s regs st cm (os := #[base] ++ idx) (by rw [hop]; rfl), hop]
      have hu' : (isUnset (fetch regs base) || (idx.map (fetch regs)).any isUnset) = true := by
        rw [← (hr.fetch base).unset, any_unset hr]; exact hu
      simp only [pvK, hu', ↓reduceIte]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : ((sfetch s.regs base).hasUndef || (idx.map (sfetch s.regs)).any (·.hasUndef)) = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have ⟨_, hui⟩ : (sfetch s.regs base).hasUndef = false ∧ (idx.map (sfetch s.regs)).any (·.hasUndef) = false :=
        Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hud)
      have hisUnsetFalse : ∀ regs, RegsOK V s.regs regs →
          (isUnset (fetch regs base) || (idx.map (fetch regs)).any isUnset) = false := fun regs hr => by
        rw [← (hr.fetch base).unset, any_unset hr]; exact Bool.eq_false_iff.mpr hu
      have hisUndefFalse : ∀ regs, RegsOK V s.regs regs → (idx.map (fetch regs)).any Eval.hasUndef = false := fun regs hr => by
        rw [Bool.eq_false_iff]; intro ha; rw [Array.any_eq_true] at ha; obtain ⟨i, hi, h3⟩ := ha
        have hi' : i < idx.size := by simpa using hi
        simp only [Array.getElem_map] at h3
        have h4 : (sfetch s.regs idx[i]).hasUndef = false := by
          cases hd : (sfetch s.regs idx[i]).hasUndef
          · rfl
          · have : (idx.map (sfetch s.regs)).any (·.hasUndef) = true :=
              Array.any_eq_true.mpr ⟨i, by simpa using hi', by simp [hd]⟩
            rw [hui] at this; cases this
        rw [(hr.fetch _).hasUndef_false h4] at h3; cases h3
      by_cases hpz : ((sfetch s.regs base).isPoison || (idx.map (sfetch s.regs)).any (·.isPoison)) = true
      · simp only [hpz, ↓reduceIte]
        have hisP : ∀ {sv v}, RegOK V sv v → sv.isPoison = true → isPoison v = true := fun {sv _} h hp => by
          cases sv with
          | conc u => cases u <;> simp [SV.isPoison] at hp; simp [RegOK] at h; rw [h]; rfl
          | _ => simp [SV.isPoison] at hp
        exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
          refine ⟨pz, RegOK.mkConc pz, ?_⟩
          rw [step_pure ops p s regs st cm (os := #[base] ++ idx) (by rw [hop]; rfl), hop]
          simp only [pvK, hisUnsetFalse regs hr, Bool.false_eq_true, ↓reduceIte]
          have hpb : (isPoison (fetch regs base) || (idx.map (fetch regs)).any isPoison) = true := by
            rcases Bool.or_eq_true_iff.mp hpz with hb | hi
            · simp [hisP (hr.fetch base) hb]
            · obtain ⟨i, hi', hp'⟩ := Array.any_eq_true.mp hi
              have hi'' : i < idx.size := by simpa using hi'
              simp only [Array.getElem_map] at hp'
              exact Bool.or_eq_true_iff.mpr (.inr (Array.any_eq_true.mpr ⟨i, by simpa using hi'',
                by simp only [Array.getElem_map]; exact hisP (hr.fetch idx[i]) hp'⟩))
          simp only [hpb, ↓reduceIte]; rfl
      · simp only [hpz, Bool.false_eq_true, ↓reduceIte]
        cases hdelta : sgepDelta E.layout b srcTy (idx.map (sfetch s.regs)).toList with
        | none => trivial
        | some bd =>
          obtain ⟨b1, d⟩ := bd
          have hstepGep : ∀ regs st cm, RegsOK V s.regs regs →
              ∀ as q, fetch regs base = .ptr as q →
              (∀ i (hi : i < (idx.map (fetch regs)).size), ∃ w x, (idx.map (fetch regs))[i] = .int w x) →
              step ops p nh (s.th regs st) cm () =
                cput s regs st (insAt p s.fn s.pc) cm
                  (Concrete.gep E.layout srcTy (.ptr as q) (idx.map (fetch regs))) 0 := fun regs st cm hr as q hfb hint => by
            rw [step_pure ops p s regs st cm (os := #[base] ++ idx) (by rw [hop]; rfl), hop]
            simp only [pvK, hisUnsetFalse regs hr, Bool.false_eq_true, ↓reduceIte]; rw [hfb]
            have hnp : (idx.map (fetch regs)).any isPoison = false := by
              rw [Bool.eq_false_iff]; intro ha; rw [Array.any_eq_true] at ha; obtain ⟨i, hi, hp⟩ := ha
              obtain ⟨_, _, hx⟩ := hint i hi; rw [hx] at hp; simp [isPoison] at hp
            have hch : (idx.map (fetch regs)).map choose = idx.map (fetch regs) :=
              Array.ext (by simp) fun i _ h2 => by
                simp only [Array.getElem_map]; obtain ⟨_, _, hx⟩ := hint i h2
                simp only [Array.getElem_map] at hx; rw [hx]; rfl
            simp only [isPoison, hnp, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hisUndefFalse regs hr, undefNote, hch]; rw [hG.gep]
          have hidxInt : ∀ regs, RegsOK V s.regs regs →
              b.le b1 ∧ b1.vars = b.vars ∧
              (b1.le bF → ∀ as q, Concrete.gep E.layout srcTy (.ptr as q) (idx.map (fetch regs)) =
                .ok (.ptr as ⟨q.alloc, q.off + (d.val V 64).toInt⟩)) ∧
              (∀ i (hi : i < (idx.map (fetch regs)).size), ∃ w x, (idx.map (fetch regs))[i] = .int w x) := fun regs hr => by
            have hlen : (idx.map (sfetch s.regs)).toList.length = (idx.map (fetch regs)).toList.length := by simp
            have hall : ∀ i (h1 : i < (idx.map (sfetch s.regs)).toList.length)
                (h2 : i < (idx.map (fetch regs)).toList.length),
                RegOK V (idx.map (sfetch s.regs)).toList[i] (idx.map (fetch regs)).toList[i] := fun i h1 _ => by
              simp only [Array.getElem_toList, Array.getElem_map]; exact hr.fetch (idx[i]'(by simpa using h1))
            obtain ⟨hl1, hv1, hgep⟩ := sgepDelta_ok G E.layout hlen hall hdelta
            exact ⟨hl1, hv1, fun hle as q => by simpa only [Array.toArray_toList] using hgep hle as q,
              fun i hi => sgepDelta_allInt G E.layout hlen hall hdelta _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))⟩
          obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
          obtain ⟨hl1, hv1, _, _⟩ := hidxInt regs0 hr0
          cases hsb : sfetch s.regs base with
          | conc u =>
            cases u with
            | ptr as q =>
              exact sput_ok hl1 hv1 fun hle regs st cm hr _ _ => by
                obtain ⟨_, _, hgep, hint⟩ := hidxInt regs hr
                exact ⟨.ptr as ⟨q.alloc, q.off + (d.val V 64).toInt⟩, by simp [RegOK], by
                  rw [hstepGep regs st cm hr as q (fetch_conc hsb hr) hint, hgep hle as q]⟩
            | _ => trivial
          | ptr as alloc baseOff off1 =>
            have hwp' : (bBvLogic bF).Wp (do
                let off' ← bBvOps.bin .add 64 off1 d
                let ok ← CoreExec.noOvfCond bBvOps true .add 64 65 off1 d off'
                pure (off', ok))
                fun p => p.1.val V 64 = off1.val V 64 + d.val V 64 ∧
                  (p.2.val V 1).getLsbD 0 = !((off1.val V 64).saddOverflow (d.val V 64)) := by
              refine (bBvLogic bF).wp_seq ((bBvOps_sound G).bin .add (by decide) 64 off1 d) fun off' =>
                (bBvLogic bF).wp_seq (CoreExec.noOvfCond_sound (bBvOps_sound G) true .add (by decide) 64 65 off1 d off' (· + ·) fun _ _ => rfl) fun ok =>
                  (bBvLogic bF).wp_pure fun hok hoff => ?_
              have hoff' : off'.val V 64 = off1.val V 64 + d.val V 64 := hoff
              refine ⟨hoff', ?_⟩
              rw [hok, hoff']; simp [CoreExec.noOvf_sadd_iff (by omega : 0 < 64)]
            dsimp only
            cases hrun : (do let off' ← bBvOps.bin .add 64 off1 d
                             let ok ← CoreExec.noOvfCond bBvOps true .add 64 65 off1 d off'
                             pure (off', ok)).run b1 with | mk oo b2 =>
            obtain ⟨off', ok⟩ := oo
            have ⟨hs2, hp2⟩ := bBvLogic_run hwp' b1 hrun
            dsimp only
            by_cases hbit : b2.bit ok = true
            · simp only [hbit, ↓reduceIte]
              refine sput_ok (B.le_trans hl1 (B.le_trans hs2.1 (B.le_assume _ _)))
                (by simpa [B.assume, hs2.2] using hv1) fun hle regs st cm hr _ _ => ?_
              obtain ⟨_, _, hgep, hint⟩ := hidxInt regs hr
              have hfb : fetch regs base = .ptr as ⟨alloc, baseOff + (off1.val V 64).toInt⟩ := by
                have := hr.fetch base; rw [hsb] at this; simpa [RegOK] using this
              have hle2 : b2.le bF := B.le_of_assume hle
              obtain ⟨hoffEq, hokEq⟩ := hp2 hle2
              have hnov : (off1.val V 64).saddOverflow (d.val V 64) = false := by
                have ha := G.assumed hle; simp only [holds, hokEq, Bool.not_eq_true'] at ha; exact ha
              have htoInt : (off'.val V 64).toInt = (off1.val V 64).toInt + (d.val V 64).toInt := by
                rw [hoffEq]; exact BitVec.toInt_add_of_not_saddOverflow (by simp [hnov])
              refine ⟨.ptr as ⟨alloc, baseOff + (off'.val V 64).toInt⟩, by simp [RegOK], ?_⟩
              rw [hstepGep regs st cm hr as _ hfb hint, hgep (B.le_trans hs2.1 hle2) as _]
              simp only [htoInt, Int.add_assoc]
            · simp only [hbit, Bool.false_eq_true, ↓reduceIte]; trivial
          | _ => trivial

private theorem sShuffleFill_ok {sas sbs : Array SV} {cas cbs : Array Val}
    {mask : Array (Option Nat)} {ud : Val} {keep : Nat}
    (ha : RegsOK V sas cas) (hb : RegsOK V sbs cbs) :
    ∀ rem i sout cout, rem = mask.size - i → RegsOK V sout cout →
    match sShuffleFill sas sbs mask (.conc ud) keep i sout,
          shuffleFill cas cbs mask ud keep i cout with
    | some sr, some cr => RegsOK V sr cr
    | none, none => True
    | _, _ => False := by
  intro rem; induction rem with
  | zero =>
    intro i sout cout hrem hout
    unfold sShuffleFill shuffleFill; simp only [show ¬ i < mask.size by omega, ↓reduceDIte]; exact hout
  | succ rem ih =>
    intro i sout cout hrem hout; unfold sShuffleFill shuffleFill
    by_cases hi : i < mask.size
    · simp only [hi, ↓reduceDIte, ha.1, hb.1]
      cases mask[i] with
      | none =>
        by_cases hk : (keep != 0) = true <;> simp only [hk, Bool.false_eq_true, ↓reduceIte]
        · exact ih (i + 1) _ _ (by omega) (hout.set! (RegOK.mkConc ud) i)
        · exact ih (i + 1) _ _ (by omega) hout
      | some k =>
        by_cases hk1 : k < cas.size
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : (keep == 2 && k == i) = true <;> simp only [hk2, Bool.false_eq_true, ↓reduceIte]
          · exact ih (i + 1) _ _ (by omega) hout
          · exact ih (i + 1) _ _ (by omega) (hout.set! (ha.getElem! k) i)
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : k < cas.size + cbs.size
          · simp only [hk2, ↓reduceIte]
            by_cases hk3 : (keep == 1 && k == cas.size + i) = true <;> simp only [hk3, Bool.false_eq_true, ↓reduceIte]
            · exact ih (i + 1) _ _ (by omega) hout
            · exact ih (i + 1) _ _ (by omega) (hout.set! (hb.getElem! (k - cas.size)) i)
          · simp only [hk2, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]; exact hout

private theorem shufBase_ok {sas sbs : Array SV} {cas cbs : Array Val} {ud : Val} (keep n : Nat)
    (ha : RegsOK V sas cas) (hb : RegsOK V sbs cbs) :
    RegsOK V (if keep == 1 then sbs else if keep == 2 then sas else Array.replicate n (.conc ud))
      (if keep == 1 then cbs else if keep == 2 then cas else Array.replicate n ud) := by
  split
  · exact hb
  · split
    · exact ha
    · exact arrRel_replicate n (RegOK.mkConc ud)

private theorem sShuffleVal_ok {sas sbs : Array SV} {cas cbs : Array Val}
    {sh : Shuf} {ud : Val} (ha : RegsOK V sas cas) (hb : RegsOK V sbs cbs) :
    match sShuffleVal sas sbs sh (.conc ud), shuffleVal cas cbs sh ud with
    | some sv, some cv => RegOK V sv cv
    | none, none => True
    | _, _ => False := by
  unfold sShuffleVal shuffleVal; simp only [ha.1, hb.1]
  by_cases hir : (sh.inRange && cas.size == sh.n1 && cbs.size == sh.n2) = true
  · simp only [hir, ↓reduceIte]
    have hfold : ∀ (l : List (Nat × Option Nat)) (sout : Array SV) (cout : Array Val),
        RegsOK V sout cout →
        RegsOK V
          (l.foldl (fun out (im : Nat × Option Nat) => out.set! im.1 (match im.2 with
            | some k => if k < sh.n1 then sas[k]! else sbs[k - sh.n1]!
            | none => .conc ud)) sout)
          (l.foldl (fun out (im : Nat × Option Nat) => out.set! im.1 (match im.2 with
            | some k => if k < sh.n1 then cas[k]! else cbs[k - sh.n1]!
            | none => ud)) cout) := by
      intro l; induction l with
      | nil => intro _ _ h; exact h
      | cons im _ ih =>
        intro sout cout h; simp only [List.foldl_cons]; apply ih; apply h.set!
        cases im.2 with
        | none => exact RegOK.mkConc ud
        | some k => by_cases hk : k < sh.n1 <;> simp only [hk, ↓reduceIte]
                    · exact ha.getElem! k
                    · exact hb.getElem! (k - sh.n1)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact RegOK.mkVec (hfold sh.sets.toList _ _ (shufBase_ok sh.keep sh.mask.size ha hb))
  · simp only [hir, Bool.false_eq_true, ↓reduceIte]
    unfold sShuffleValGen shuffleValGen; simp only [ha.1, hb.1]
    let keep := if sh.mask.size > 0 && sh.mask.size == cbs.size && sh.mask[sh.mask.size - 1]?.getD none == some (cas.size + sh.mask.size - 1) then 1
      else if sh.mask.size > 0 && sh.mask.size == cas.size && sh.mask[sh.mask.size - 1]?.getD none == some (sh.mask.size - 1) then 2 else 0
    have hf := sShuffleFill_ok (V := V) (mask := sh.mask) (ud := ud) (keep := keep)
      ha hb sh.mask.size 0 _ _ (by omega) (shufBase_ok (ud := ud) keep sh.mask.size ha hb)
    dsimp only [keep] at hf
    cases h1 : sShuffleFill sas sbs sh.mask (.conc ud) _ 0 _ <;>
      cases h2 : shuffleFill cas cbs sh.mask ud _ 0 _ <;> simp only [h1, h2, Option.map] at hf ⊢
    exact RegOK.mkVec hf

private theorem sExtractVal_ok : ∀ (idx : List Nat) {sv : SV} {cv : Val},
    RegOK V sv cv →
    match sExtractVal sv idx, extractVal cv idx with
    | .ok sr, .ok cr => RegOK V sr cr
    | .error e1, .error e2 => e1 = e2
    | _, _ => False
  | [], _, _, h => h
  | i :: is, sv, cv, h => by
    unfold sExtractVal extractVal
    cases ha : sv.asAgg with
    | some ses =>
      obtain ⟨ces, rfl, hre⟩ := asAgg_some ha h
      by_cases hi : i < ses.size
      · simp only [hi, hre.1 ▸ hi, ↓reduceDIte]; exact sExtractVal_ok is (hre.2 i hi (hre.1 ▸ hi))
      · simp only [hi, hre.1 ▸ hi, ↓reduceDIte]; rfl
    | none => cases hcv : cv with | agg ces => exact absurd hcv (asAgg_none ha h ces) | _ => rfl

private theorem sInsertVal_ok : ∀ (idx : List Nat) {sv se : SV} {cv ce : Val},
    RegOK V sv cv → RegOK V se ce →
    match sInsertVal sv idx se, insertVal cv idx ce with
    | .ok sr, .ok cr => RegOK V sr cr
    | .error e1, .error e2 => e1 = e2
    | _, _ => False
  | [], _, _, _, _, _, he => he
  | i :: is, sv, se, cv, ce, h, he => by
    unfold sInsertVal insertVal
    cases ha : sv.asAgg with
    | some ses =>
      obtain ⟨ces, rfl, hre⟩ := asAgg_some ha h
      by_cases hi : i < ses.size
      · simp only [hi, hre.1 ▸ hi, ↓reduceDIte]
        have hih := sInsertVal_ok is (hre.2 i hi (hre.1 ▸ hi)) he
        cases h1 : sInsertVal ses[i] is se <;> cases h2 : insertVal (ces[i]'(hre.1 ▸ hi)) is ce <;>
          simp [h1, h2, bind, Except.bind, pure, Except.pure] at hih ⊢
        · exact hih
        · exact RegOK.mkAgg (arrRel_set hre hi (hre.1 ▸ hi) hih)
      · simp only [hi, hre.1 ▸ hi, ↓reduceDIte]; rfl
    | none => cases hcv : cv with | agg ces => exact absurd hcv (asAgg_none ha h ces) | _ => rfl

private theorem svecIdx_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    {s : SThread} {m : σ} {b : B} {v i : Opnd} {pz : Val} {err : String}
    (sf : Array SV → Nat → SV) (cf : Array Val → Array Val → Nat → Val)
    (hres : ∀ es regs ces k, RegsOK V s.regs regs → RegsOK V es ces → RegOK V (sf es k) (cf regs ces k))
    (hstep : ∀ regs st cm ces, RegsOK V s.regs regs → fetch regs v = .vec ces →
      step ops p nh (s.th regs st) cm () =
        match fetch regs i with
        | .poison _ => cput s regs st (insAt p s.fn s.pc) cm (pure pz) 0
        | iv => match indexOf iv with
          | some k => cput s regs st (insAt p s.fn s.pc) cm (pure (cf regs ces k)) (undefNote (Eval.hasUndef iv))
          | none => cfault s regs st (insAt p s.fn s.pc) cm (.unsupported err)) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (svecIdx E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs v) (sfetch s.regs i) pz err sf) := by
  unfold svecIdx
  cases hvv : (sfetch s.regs v).asVec with
  | none => cases sfetch s.regs i <;> trivial
  | some es =>
    cases hsi : sfetch s.regs i with
    | conc iv =>
      have hnp : (∀ ty, iv ≠ .poison ty) →
          StepOK ops p E tgt ans fa V bF hP s m b
            (if Eval.hasUndef iv then .stop "undef operand" else
             match indexOf iv with
             | some k => sput (insAt p s.fn s.pc) s m b (sf es k) 0
             | none => sfault E tgt (insAt p s.fn s.pc) b (.unsupported err)) := fun hnp => by
        by_cases hnu : Eval.hasUndef iv = true
        · simp only [hnu, ↓reduceIte]; trivial
        · have hnu' := Bool.eq_false_iff.mpr hnu; simp only [hnu', Bool.false_eq_true, ↓reduceIte]
          cases hidx : indexOf iv with
          | some k =>
            exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
              obtain ⟨ces, hfv, hre⟩ := asVec_some hvv (hr.fetch v)
              refine ⟨cf regs ces k, hres es regs ces k hr hre, ?_⟩
              rw [hstep regs st cm ces hr hfv, fetch_conc hsi hr]
              cases iv with | poison ty => exact absurd rfl (hnp ty) | _ => simp [hidx, hnu', undefNote]; rfl
          | none =>
            exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
              obtain ⟨ces, hfv, _⟩ := asVec_some hvv (hr.fetch v)
              rw [hstep regs st cm ces hr hfv, fetch_conc hsi hr]
              cases iv with | poison ty => exact absurd rfl (hnp ty) | _ => simp [hidx]
      cases iv with
      | poison _ =>
        exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
          obtain ⟨ces, hfv, _⟩ := asVec_some hvv (hr.fetch v)
          exact ⟨pz, RegOK.mkConc pz, by rw [hstep regs st cm ces hr hfv, fetch_conc hsi hr]; rfl⟩
      | int _ _ | wide _ _ _ | flt _ _ | ptr _ _ | undef _ | vec _ | agg _ => exact hnp (fun _ h => by cases h)
    | int w ia =>
      dsimp only; split
      · trivial
      · rename_i hw; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        let k := (b.val w ia).toNat
        cases heq : b.node { op := .eq, w := 1, aw := w, a := ia, b := .imm k } with | mk b1 eq =>
        obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
        refine sput_ok (B.le_trans hl1 (B.le_assume _ _)) (by simpa using hv1) fun hle regs st cm hr _ _ => ?_
        obtain ⟨ces, hfv, hre⟩ := asVec_some hvv (hr.fetch v)
        have hfi : fetch regs i = .int w (u64 (ia.val V w)) := by
          have := hr.fetch i; rw [hsi] at this; simpa [RegOK] using this
        have hklt : k < 2 ^ w := (b.val w ia).isLt
        have htoNat : (u64 (ia.val V w)).toNat = k := by
          rw [assume_eq_imm G heq hle]
          simp only [u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hklt (Nat.pow_le_pow_right (by omega) hw.2))]
        exact ⟨cf regs ces k, hres es regs ces k hr hre, by
          rw [hstep regs st cm ces hr hfv, hfi]; simp [indexOf, htoNat, Eval.hasUndef, undefNote]; rfl⟩
    | _ => trivial

private theorem sexcept_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b : B}
    (sr : R SV) (cr : Array Val → R Val)
    (hstep : ∀ regs st cm, RegsOK V s.regs regs →
      step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm (cr regs) 0)
    (hrel : ∀ regs, RegsOK V s.regs regs →
      match sr, cr regs with | .ok sv, .ok cv => RegOK V sv cv | .error e1, .error e2 => e1 = e2 | _, _ => False) :
    StepOK ops p E tgt ans fa V bF hP s m b
      ((fun | .ok sv => sput (insAt p s.fn s.pc) s m b sv 0 | .error e => sfault E tgt (insAt p s.fn s.pc) b e) sr) := by
  cases sr with
  | ok _ =>
    exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
      have h := hrel regs hr; cases hcr : cr regs with
      | error _ => simp [hcr] at h
      | ok cv => simp only [hcr] at h; exact ⟨cv, h, by rw [hstep regs st cm hr, hcr]⟩
  | error _ =>
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      have h := hrel regs hr; cases hcr : cr regs with
      | ok _ => simp [hcr] at h
      | error _ => simp only [hcr] at h; subst h; rw [hstep regs st cm hr, hcr]; rfl

theorem ssym_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B) :
    StepOK ops p E tgt ans fa V bF hP s m b (ssym E tgt (insAt p s.fn s.pc) s m b) := by
  unfold ssym
  cases hop : (insAt p s.fn s.pc).op
  case ibin => exact sibin_ok hI G s m b hop
  case icmp => exact sicmp_ok hI G s m b hop
  case cast => exact scast_ok hI hF hG G s m b hop
  case select => exact sselect_ok G s m b hop
  case gep => exact sgep_ok hG G s m b hop
  case freeze a =>
    dsimp only
    by_cases hu : (sfetch s.regs a).unset = true
    · simp only [hu, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
        have hu' : isUnset (fetch regs a) = true := by rw [← (hr.fetch a).unset]; exact hu
        simp [pvK, hu']
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : ((sfetch s.regs a).hasUndef || (sfetch s.regs a).poisoned) = true
      · simp only [hp, ↓reduceIte]; trivial
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have ⟨hux, hpx⟩ : (sfetch s.regs a).hasUndef = false ∧ (sfetch s.regs a).poisoned = false :=
          Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hp)
        exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ =>
          ⟨fetch regs a, hr.fetch a, by
            rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
            have hu' : isUnset (fetch regs a) = false := by rw [← (hr.fetch a).unset]; exact unset_false_of_hasUndef_false hux
            have hvu : valHasUndef (fetch regs a) = false := (hr.fetch a).valHasUndef ▸ hux
            have hvp : poisoned (fetch regs a) = false := (hr.fetch a).poisoned ▸ hpx
            simp [pvK, hu', hasPoisonOrUndef_false hvu hvp, freezeVal_clean hvu hvp, undefNote]⟩
  case fbin op fl k a c =>
    dsimp only
    exact pureBinStep_pv _ (fbinLane ops op fl k) (by rw [hop]; rfl)
      (fun f hu => by rw [hop]; simp only [pv, pvK]; cases h1 : f a <;> cases h2 : f c <;>
        (rw [h1, h2] at hu; first | (simp [hu]; done) | simp [isUnset] at hu))
      (fun f hu1 hu2 hd1 hd2 => by
        rw [hop]; simp only [pv, pvK]; cases h1 : f a <;> cases h2 : f c
        case flt.flt => simp [lift2, fbinLane, choose]
        all_goals rw [h1] at hu1 hd1; rw [h2] at hu2 hd2; simp [hu1, hu2, hd1, hd2, undefNote])
      (fun b0 _ _ _ _ hx hy _ _ => sfbinLane_ok hF _ b0 op fl k hx hy)
  case fneg fl k a =>
    dsimp only
    exact pureUnStep_ok _ (fnegLaneVal ops fl k)
      (fun regs st cm _ hu => by rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]; simp [pvK, hu])
      (fun regs st cm _ hu hd => by
        rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
        simp only [pvK, hu, hd, Bool.false_eq_true, ↓reduceIte, undefNote]; rfl)
      (fun b0 _ _ hx _ => sfnegLane_ok hF _ b0 fl k hx)
  case extractelement v i pz =>
    dsimp only
    exact svecIdx_ok G (fun es k => es.getD k (.conc pz)) (fun _ ces k => ces.getD k pz)
      (fun _ _ _ k _ hre => hre.getD_val (RegOK.mkConc pz) k)
      (fun regs st cm ces _ hfv => by
        rw [step_pure ops p s regs st cm (os := #[v, i]) (by rw [hop]; rfl), hop]
        simp only [pvK, hfv]; cases fetch regs i <;> rfl)
  case insertelement v e i pz =>
    dsimp only
    by_cases hun : ((sfetch s.regs v).unset || (sfetch s.regs e).unset || (sfetch s.regs i).unset) = true
    · simp only [hun, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
        have hu' : (isUnset (fetch regs v) || isUnset (fetch regs e) || isUnset (fetch regs i)) = true := by
          rw [← (hr.fetch v).unset, ← (hr.fetch e).unset, ← (hr.fetch i).unset]; exact hun
        simp [pvK, hu']
    · have hunF := Bool.eq_false_iff.mpr hun; simp only [hunF, Bool.false_eq_true, ↓reduceIte]
      exact svecIdx_ok G
        (fun es k => if k < es.size then .vec (es.set! k (sfetch s.regs e)) else .conc pz)
        (fun regs ces k => if k < ces.size then .vec (ces.set! k (fetch regs e)) else pz)
        (fun _ regs _ k hr hre => by
          rw [← hre.1]; split
          · exact RegOK.mkVec (hre.set! (hr.fetch e) k)
          · exact RegOK.mkConc pz)
        (fun regs st cm ces hr hfv => by
          rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
          have hu0 : (isUnset (fetch regs v) || isUnset (fetch regs e) || isUnset (fetch regs i)) = false := by
            rw [← (hr.fetch v).unset, ← (hr.fetch e).unset, ← (hr.fetch i).unset]; exact hunF
          dsimp only [pvK]; rw [hu0]; simp only [Bool.false_eq_true, ↓reduceIte, hfv]
          cases fetch regs i <;> rfl)
  case shufflevector a c sh ud =>
    dsimp only
    cases hva : (sfetch s.regs a).asVec with
    | none => trivial
    | some sas =>
      cases hvc : (sfetch s.regs c).asVec with
      | none => trivial
      | some sbs =>
        dsimp only
        cases hsh : sShuffleVal sas sbs sh (.conc ud) with
        | some sv =>
          dsimp only
          exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
            obtain ⟨cas, hfa, hra⟩ := asVec_some hva (hr.fetch a)
            obtain ⟨cbs, hfc, hrb⟩ := asVec_some hvc (hr.fetch c)
            have hok := sShuffleVal_ok (sh := sh) (ud := ud) hra hrb; rw [hsh] at hok
            cases hcs : shuffleVal cas cbs sh ud with
            | none => simp [hcs] at hok
            | some cv =>
              simp only [hcs] at hok
              exact ⟨cv, hok, by rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]; simp [pvK, hfa, hfc, hcs]; rfl⟩
        | none =>
          dsimp only
          exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
            obtain ⟨cas, hfa, hra⟩ := asVec_some hva (hr.fetch a)
            obtain ⟨cbs, hfc, hrb⟩ := asVec_some hvc (hr.fetch c)
            have hok := sShuffleVal_ok (sh := sh) (ud := ud) hra hrb; rw [hsh] at hok
            cases hcs : shuffleVal cas cbs sh ud with
            | some _ => simp [hcs] at hok
            | none => rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]; simp [pvK, hfa, hfc, hcs]
  case extractvalue a idx =>
    dsimp only
    exact sexcept_ok (sExtractVal (sfetch s.regs a) idx) (fun regs => extractVal (fetch regs a) idx)
      (fun regs st cm _ => by rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]; rfl)
      (fun _ hr => sExtractVal_ok idx (hr.fetch a))
  case insertvalue a e idx =>
    dsimp only
    by_cases hun : ((sfetch s.regs a).unset || (sfetch s.regs e).unset) = true
    · simp only [hun, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[a, e]) (by rw [hop]; rfl), hop]
        have hu' : (isUnset (fetch regs a) || isUnset (fetch regs e)) = true := by
          rw [← (hr.fetch a).unset, ← (hr.fetch e).unset]; exact hun
        simp [pvK, hu']
    · have hunF := Bool.eq_false_iff.mpr hun; simp only [hunF, Bool.false_eq_true, ↓reduceIte]
      exact sexcept_ok (sInsertVal (sfetch s.regs a) idx (sfetch s.regs e)) (fun regs => insertVal (fetch regs a) idx (fetch regs e))
        (fun regs st cm hr => by
          rw [step_pure ops p s regs st cm (os := #[a, e]) (by rw [hop]; rfl), hop]
          have hu0 : (isUnset (fetch regs a) || isUnset (fetch regs e)) = false := by
            rw [← (hr.fetch a).unset, ← (hr.fetch e).unset]; exact hunF
          dsimp only [pvK]; rw [hu0]; rfl)
        (fun _ hr => sInsertVal_ok idx (hr.fetch a) (hr.fetch e))
  all_goals trivial

theorem sconc_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B) {os : Array Opnd}
    (hpo : pureOpnds (insAt p s.fn s.pc).op = some os)
    (hall : os.all (fun o => (sfetch s.regs o).isConc) = true) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (match pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op with
      | .put (.ok v) n => sput (insAt p s.fn s.pc) s m b (.conc v) n
      | .put (.error e) _ => sfault E tgt (insAt p s.fn s.pc) b e
      | .fault e => sfault E tgt (insAt p s.fn s.pc) b e) := by
  have hst : ∀ regs st cm, RegsOK V s.regs regs →
      step ops p nh (s.th regs st) cm () =
        (pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op).elim
          (cput s regs st (insAt p s.fn s.pc) cm) (cfault s regs st (insAt p s.fn s.pc) cm) := fun regs st cm hr => by
    rw [step_pure ops p s regs st cm hpo, pvK_eq]
    have hEq : ∀ o ∈ os, fetch regs o = (sfetch s.regs o).val := fun o ho => by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
      exact (hr.fetch os[i]).val (Array.all_eq_true.mp hall i hi)
    congr 1; generalize (insAt p s.fn s.pc).op = op at hpo ⊢
    cases op <;> simp only [pureOpnds, Option.some.injEq, reduceCtorEq] at hpo
    all_goals subst hpo; simp only [pv, pvK]
    case gep _ _ base idx _ =>
      have hi : idx.map (fetch regs) = idx.map (fun o => (sfetch s.regs o).val) :=
        Array.ext (by simp) fun i h1 _ => by
          have hi' : i < idx.size := by simpa using h1
          simp only [Array.getElem_map]; exact hEq idx[i] (Array.mem_append.mpr (.inr (Array.getElem_mem hi')))
      rw [hEq base (by simp), hi]
    all_goals simp (discharger := simp) only [hEq]
  cases hpv : pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op with
  | put r _ =>
    cases r with
    | ok v => exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => ⟨v, RegOK.mkConc v, by rw [hst regs st cm hr, hpv]; rfl⟩
    | error _ => exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by rw [hst regs st cm hr, hpv]; rfl
  | fault _ => exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by rw [hst regs st cm hr, hpv]; rfl

/-! ## Memory, calls and control flow -/

private theorem slotTyEq_eq : ∀ {a b : Ty}, slotTyEq a b = true → a = b
  | .int _, .int _, h => by simpa [slotTyEq] using h
  | .float k1, .float k2, h => by
    have : k1 = k2 := by cases k1 <;> cases k2 <;> first | rfl | exact absurd h (by decide)
    rw [this]

private theorem address_ok_ptr {av : Val} {as : AddrSpace} {q : Ptr}
    (had : address av = .ok (.ptr as q)) : av = .ptr as q := by
  cases av <;> simp [address, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at had
  · rcases had with ⟨rfl, rfl⟩; rfl
  all_goals split at had <;> cases had

private theorem oob_not_inb {E : Env} {ty : Ty} {q : Ptr} {n : Nat}
    (hsz : E.size q.alloc = some n) : E.inb ty q = !E.oob ty q := by
  unfold Env.inb Env.oob; rw [hsz]
  have h1 : (q.off < 0) ↔ ¬(0 ≤ q.off) := by omega
  have h2 : (q.off + ↑(E.bytes ty) > ↑n) ↔ ¬(q.off + ↑(E.bytes ty) ≤ ↑n) := by omega
  by_cases ha : 0 ≤ q.off <;> by_cases hb : q.off + ↑(E.bytes ty) ≤ ↑n <;> simp [ha, hb, h1, h2]

/-- Shared private-pointer offset pinning combinator used by both `sload_ok` and `sstore_ok`. -/
private theorem pinPrivOff_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    {s : SThread} {m : σ} {b : B} {a : Opnd} {as : AddrSpace} {alloc : Nat} {baseOff : Int} {off : Arg}
    (hsa : sfetch s.regs a = .ptr as alloc baseOff off)
    (k : B → Ptr → SOut σ)
    (hk : ∀ b1 eq, b.node { op := .eq, w := 1, aw := 64, a := off, b := .imm (b.val 64 off).toNat } = (b1, eq) →
      let b' := b1.assume eq
      b.le b' → b'.vars = b.vars →
      (∀ regs, RegsOK V s.regs regs → b'.le bF → fetch regs a = .ptr as ⟨alloc, baseOff + (b.val 64 off).toInt⟩) →
      StepOK ops p E tgt ans fa V bF hP s m b (k b' ⟨alloc, baseOff + (b.val 64 off).toInt⟩)) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (let (b', offVal) := b.pinOff off
       k b' ⟨alloc, baseOff + offVal⟩) := by
  unfold B.pinOff; dsimp only
  cases heq : b.node { op := .eq, w := 1, aw := 64, a := off, b := .imm (b.val 64 off).toNat } with | mk b1 eq =>
  dsimp only; obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
  refine hk b1 eq heq (B.le_trans hl1 (B.le_assume _ _)) (by simpa [B.assume] using hv1) fun regs hr hle => ?_
  have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
    have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
  have hoffEq : off.val V 64 = b.val 64 off := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using assume_eq_imm G heq hle
  rw [hfa, hoffEq]

/-- Shared symbolic shared-pointer OOB check combinator (`CoreExec.oob66Cond_sound`), used by both
`sload_ok` and `sstore_ok`. -/
private theorem sharedOob_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    {s : SThread} {m : σ} {b : B} {ty : Ty} {alloc : Nat} {baseOff : Int} {off : Arg}
    {msgSz msgRng : String} {kOob kInb : B → Arg → SOut σ}
    (hOob : ∀ n b1 oob, E.size alloc = some n → b.le b1 → b1.vars = b.vars →
      (b1.le bF → (oob.val V 1).getLsbD 0 = E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩) →
      b1.bit oob = true → StepOK ops p E tgt ans fa V bF hP s m b (kOob b1 oob))
    (hInb : ∀ n b1 oob, E.size alloc = some n → b.le b1 → b1.vars = b.vars →
      (b1.le bF → (oob.val V 1).getLsbD 0 = E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩) →
      b1.bit oob = false → StepOK ops p E tgt ans fa V bF hP s m b (kInb b1 oob)) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (match E.size alloc with
       | none => .stop msgSz
       | some n => match b.oob66 baseOff off n (E.bytes ty) with
         | none => .stop msgRng
         | some (b1, oob) => if b1.bit oob then kOob b1 oob else kInb b1 oob) := by
  cases hsz : E.size alloc with
  | none => dsimp only; trivial
  | some n =>
    dsimp only; unfold B.oob66
    cases hoob : CoreExec.oob66Cond bBvOps baseOff off n (E.bytes ty) with
    | none => trivial
    | some mk =>
      cases hrun : mk.run b with | mk oob b1 =>
      have ⟨hs, hp⟩ := bBvLogic_run (CoreExec.oob66Cond_sound (bBvOps_sound G) baseOff off n (E.bytes ty) hoob) b hrun
      simp only [Option.map, hrun]
      have hqOob : ∀ hle : b1.le bF, (oob.val V 1).getLsbD 0 = E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ :=
        fun hle => by rw [hp hle]; simp [Env.oob, hsz]
      by_cases hbit : b1.bit oob = true
      · simp only [hbit, ↓reduceIte]; exact hOob n b1 oob hsz hs.1 hs.2 hqOob hbit
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        exact hInb n b1 oob hsz hs.1 hs.2 hqOob (Bool.eq_false_iff.mpr hbit)

private theorem sloadPriv_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) {b0 b : B}
    (hle0 : b0.le b) (hv0 : b.vars = b0.vars)
    {ty : Ty} {a : Opnd} {al : Option Nat} {as : AddrSpace} {q : Ptr}
    (hop : (insAt p s.fn s.pc).op = .load ty a al)
    (hptr : ∀ regs, RegsOK V s.regs regs → b.le bF → fetch regs a = .ptr as q)
    (hnsh : p.shared (.ptr as q) = false) :
    StepOK ops p E tgt ans fa V bF hP s m b0
      (sloadPriv ops E tgt (insAt p s.fn s.pc) s m b ty as q al) := by
  unfold sloadPriv
  have hstep : ∀ regs st cm, RegsOK V s.regs regs → b.le bF →
      step ops p nh (s.th regs st) cm () =
        cput s regs st (insAt p s.fn s.pc) cm (ops.load cm ty (.ptr as q) al) 0 := fun regs st cm hr hle => by
    rw [step_load ops p s regs st cm hop, hptr regs hr hle]; simp [address, pure, Except.pure, hnsh]
  cases hf : s.sm.find? (fun sl => sl.alloc == q.alloc && sl.off == q.off && slotTyEq sl.ty ty && sl.val.isSome) with
  | some sl =>
    dsimp only
    have hmem : sl ∈ s.sm := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨⟨⟨hal, hoff⟩, htyB⟩, _⟩ := hpred
    cases hval : sl.val with
    | none => trivial
    | some sv =>
      dsimp only
      by_cases hok : (ops.load m ty (.ptr as q) al).isOk = true
      · simp only [hok, ↓reduceIte]
        exact sput_ok hle0 hv0 fun hle regs st cm hr _ hm => by
          obtain ⟨v, hcl, hrv⟩ := hP.load_slot V m s.sm cm ty as q al sl sv hm hmem hal hoff (slotTyEq_eq htyB) hval hok
          exact ⟨v, hrv, by rw [hstep regs st cm hr hle, hcl]⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        cases hml : ops.load m ty (.ptr as q) al with
        | ok _ => rw [hml] at hok; exact absurd rfl hok
        | error f =>
          dsimp only
          exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
            rw [hstep regs st cm hr hle, hP.load_slot_err V m s.sm cm ty as q al sl f hm hmem htyB hml]; rfl
  | none =>
    dsimp only
    have hload_eq : (∀ cm, hP.rel V m s.sm cm → ops.load cm ty (.ptr as q) al = ops.load m ty (.ptr as q) al) →
        StepOK ops p E tgt ans fa V bF hP s m b0
          (match ops.load m ty (.ptr as q) al with
           | .ok v => sput (insAt p s.fn s.pc) s m b (.conc v) 0
           | .error f => sfault E tgt (insAt p s.fn s.pc) b f) := fun heq => by
      cases hml : ops.load m ty (.ptr as q) al with
      | ok v => exact sput_ok hle0 hv0 fun hle regs st cm hr _ hm => ⟨v, RegOK.mkConc v, by rw [hstep regs st cm hr hle, heq cm hm, hml]⟩
      | error _ => exact sfault_ok hle0 fun hle regs st cm hr _ hm => by rw [hstep regs st cm hr hle, heq cm hm, hml]; rfl
    by_cases hcln : s.sm.all (·.alloc != q.alloc) = true
    · simp only [hcln, ↓reduceIte]; exact hload_eq fun cm hm => hP.load_alloc_clean V m s.sm cm ty as q al hm hcln
    · simp only [hcln, Bool.false_eq_true, ↓reduceIte]
      by_cases hleaf : (isScalarLeaf ty && s.sm.all (!SSlot.overlaps q.alloc q.off (leafSize ty) ·)) = true
      · simp only [hleaf, ↓reduceIte]; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hleaf
        exact hload_eq fun cm hm => hP.load_leaf_disjoint V m s.sm cm ty as q al hm h1 h2
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]; trivial

theorem sload_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {ty : Ty} {a : Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .load ty a al) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sload ops p E tgt (insAt p s.fn s.pc) s m b ty a al) := by
  unfold sload
  cases hsa : sfetch s.regs a with
  | conc av =>
    dsimp only
    cases had : address av with
    | error _ =>
      dsimp only
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_load ops p s regs st cm hop, fetch_conc hsa hr, had]
    | ok ptr =>
      dsimp only
      by_cases hsh : p.shared ptr = true
      · simp only [hsh, ↓reduceIte]
        have hst : ∀ regs st cm, RegsOK V s.regs regs →
            step ops p nh (s.th regs st) cm () =
              .stop (.load ty ptr al (insAt p s.fn s.pc).line) (yth s regs st (insAt p s.fn s.pc)) cm () :=
          fun regs st cm hr => by rw [step_load ops p s regs st cm hop, fetch_conc hsa hr, had]; simp only [hsh, ↓reduceIte]
        by_cases hhit : tgt.hit E (.load ty ptr al (insAt p s.fn s.pc).line) = true
        · simp only [hhit, ↓reduceIte]
          exact ⟨B.le_refl _, fun _ _ regs st cm hr _ _ => by rw [cstep_stop (hst regs st cm hr)]; simp [react, hhit]⟩
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
          cases hptr : ptr with
          | ptr as q =>
            dsimp only
            by_cases hsz : (E.size q.alloc).isNone = true
            · simp only [hsz, ↓reduceIte]; trivial
            · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
              have hszF : (E.size q.alloc).isNone = false := Bool.eq_false_iff.mpr hsz
              cases hrd : E.read ty q with
              | some v =>
                dsimp only
                exact sresume_ok (B.le_refl _) fun _ regs st cm hr _ _ =>
                  ⟨v, RegOK.mkConc v, by rw [cstep_stop (hst regs st cm hr), hptr]; simp [react, hptr ▸ hhit, hszF, hrd]⟩
              | none =>
                dsimp only
                cases hans : sanswer E.layout ty b with
                | none => trivial
                | some bx =>
                  dsimp only; obtain ⟨_, _⟩ := bx; obtain ⟨hle, hok⟩ := sanswer_ok G E.layout hans
                  exact sresume_ok hle fun hle' regs st cm hr _ _ =>
                    let ⟨v, hv, hrv⟩ := hok hle'
                    ⟨v, hrv, by rw [cstep_stop (hst regs st cm hr), hptr]; simp [react, hptr ▸ hhit, hszF, hrd, hv]⟩
          | _ => dsimp only; trivial
      · have hshF : p.shared ptr = false := Bool.eq_false_iff.mpr hsh
        simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        cases hptr : ptr with
        | ptr as q =>
          dsimp only
          exact sloadPriv_ok s m (B.le_refl _) rfl hop
            (fun regs hr _ => (fetch_conc hsa hr).trans (address_ok_ptr (hptr ▸ had))) (hptr ▸ hshF)
        | _ => dsimp only; trivial
  | ptr as alloc baseOff off =>
    dsimp only
    by_cases hsh : p.shared (.ptr as ⟨alloc, 0⟩) = true
    · simp only [hsh, ↓reduceIte]
      have hstepSh : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            .stop (.load ty (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) al (insAt p s.fn s.pc).line)
              (yth s regs st (insAt p s.fn s.pc)) cm () := fun regs st cm hr => by
        have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
          have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
        rw [step_load ops p s regs st cm hop, hfa]
        have hsh' : p.shared (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) = true := hsh
        simp [address, pure, Except.pure, hsh']
      exact sharedOob_ok (ty := ty) (alloc := alloc) (baseOff := baseOff) (off := off) G
        (fun n b1 oob hsz hl1 hv1 hqOob _ => by
          by_cases htgt : (tgt.kind == .read && tgt.line == (insAt p s.fn s.pc).line) = true
          · simp only [htgt, ↓reduceIte]
            refine ⟨hl1, fun hle hc regs st cm hr _ _ => ?_⟩
            rw [cstep_stop (hstepSh regs st cm hr)]
            have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by rw [← hqOob hle]; exact hc
            simp only [Bool.and_eq_true, beq_iff_eq] at htgt; simp [react, Target.hit, htgt.1, htgt.2, ho]
          · simp only [htgt, Bool.false_eq_true, ↓reduceIte]
            cases hans : sanswer E.layout ty (b1.assume oob) with
            | none => trivial
            | some bx =>
              dsimp only; obtain ⟨_, _⟩ := bx; obtain ⟨hl2, hok⟩ := sanswer_ok G E.layout hans
              exact sresume_ok (B.le_trans hl1 (B.le_trans (B.le_assume _ _) hl2))
                fun hle regs st cm hr _ _ => by
                  obtain ⟨v, hv, hrv⟩ := hok hle
                  have hleA : (b1.assume oob).le bF := B.le_trans hl2 hle
                  have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by
                    rw [← hqOob (B.le_of_assume hleA)]; exact G.assumed hleA
                  have hrd : E.read ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = none := by
                    simp [Env.read, oob_not_inb (q := ⟨alloc, baseOff + (off.val V 64).toInt⟩) hsz, ho]
                  have hnhit : tgt.hit E (.load ty (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) al (insAt p s.fn s.pc).line) = false := by
                    simp only [Target.hit, ho, Bool.and_true]; rw [Bool.eq_false_iff]; intro h
                    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact htgt (by simp [h.1, h.2])
                  rw [show (b1.assume oob).vars.size = b.vars.size by simp [B.assume, hv1]] at hv
                  exact ⟨v, hrv, by rw [cstep_stop (hstepSh regs st cm hr)]; simp [react, hnhit, hsz, hrd, hv]⟩)
        (fun n b1 oob hsz hl1 hv1 hqOob _ => by
          by_cases hfx : E.fixed alloc = true
          · simp only [hfx, ↓reduceIte]; trivial
          · simp only [hfx, Bool.false_eq_true, ↓reduceIte]
            have hfxF : E.fixed alloc = false := Bool.eq_false_iff.mpr hfx
            cases hinbN : b1.node { op := .not, w := 1, a := oob } with | mk b2 inb =>
            dsimp only; obtain ⟨hl2, hv2⟩ := B.le_node_eq hinbN
            cases hans : sanswer E.layout ty (b2.assume inb) with
            | none => trivial
            | some bx =>
              dsimp only; obtain ⟨_, _⟩ := bx; obtain ⟨hl3, hok⟩ := sanswer_ok G E.layout hans
              exact sresume_ok (B.le_trans hl1 (B.le_trans hl2 (B.le_trans (B.le_assume _ _) hl3)))
                fun hle regs st cm hr _ _ => by
                  obtain ⟨v, hv, hrv⟩ := hok hle
                  have hleA : (b2.assume inb).le bF := B.le_trans hl3 hle
                  have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = false := by
                    rw [← hqOob (B.le_trans hl2 (B.le_of_assume hleA))]; exact assume_not_false G hinbN hleA
                  rw [show (b2.assume inb).vars.size = b.vars.size by simp [B.assume, hv2, hv1]] at hv
                  exact ⟨v, hrv, by rw [cstep_stop (hstepSh regs st cm hr)]; simp [react, Target.hit, ho, Env.read, hfxF, hsz, hv]⟩)
    · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
      exact pinPrivOff_ok G hsa (fun b' q => sloadPriv ops E tgt (insAt p s.fn s.pc) s m b' ty as q al)
        fun _ _ _ hle hv hptr => sloadPriv_ok s m hle hv hop hptr (Bool.eq_false_iff.mpr hsh)
  | _ => dsimp only; trivial

private theorem hit_store (E : Env) (tgt : Target) (ty : Ty) (v w ptr : Val) (al : Option Nat)
    (l : Nat) : tgt.hit E (.store ty v ptr al l) = tgt.hit E (.store ty w ptr al l) := by
  cases ptr <;> rfl

private theorem sstorePriv_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) {b0 b : B}
    (hle0 : b0.le b) (hv0 : b.vars = b0.vars)
    {ty : Ty} {v a : Opnd} {al : Option Nat} {as : AddrSpace} {q : Ptr}
    (hop : (insAt p s.fn s.pc).op = .store ty v a al)
    (hnu : (sfetch s.regs v).unset = false)
    (hptr : ∀ regs, RegsOK V s.regs regs → b.le bF → fetch regs a = .ptr as q)
    (hnsh : p.shared (.ptr as q) = false) :
    StepOK ops p E tgt ans fa V bF hP s m b0
      (sstorePriv ops E tgt (insAt p s.fn s.pc) s m b ty (sfetch s.regs v) as q al) := by
  have hstep : ∀ regs st cm, RegsOK V s.regs regs → b.le bF →
      step ops p nh (s.th regs st) cm () =
        match ops.store cm ty (fetch regs v) (.ptr as q) al with
        | .ok cm' => .next ({ s with pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs st) cm' ()
        | .error f => cfault s regs st (insAt p s.fn s.pc) cm f := fun regs st cm hr hle => by
    have hnu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
    rw [step_store ops p s regs st cm hop, hnu']
    simp only [Bool.false_eq_true, ↓reduceIte, hptr regs hr hle, address, pure, Except.pure, hnsh]
  have hstore : ∀ {mv : Val} {sm' : List SSlot} (smUp : σ → SThread),
      (∀ m', (smUp m').regs = s.regs ∧ (smUp m').stack = s.stack ∧ (smUp m').sm = sm' ∧
        ∀ regs st, (smUp m').th regs st = { s with pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs st) →
      (∀ regs cm m', RegsOK V s.regs regs → hP.rel V m s.sm cm → ops.store m ty mv (.ptr as q) al = .ok m' →
        ∃ cm', ops.store cm ty (fetch regs v) (.ptr as q) al = .ok cm' ∧ hP.rel V m' sm' cm') →
      (∀ regs cm f, RegsOK V s.regs regs → hP.rel V m s.sm cm → ops.store m ty mv (.ptr as q) al = .error f →
        ops.store cm ty (fetch regs v) (.ptr as q) al = .error f) →
      StepOK ops p E tgt ans fa V bF hP s m b0
        (match ops.store m ty mv (.ptr as q) al with
         | .ok m' => snext (insAt p s.fn s.pc) (smUp m') m' b
         | .error f => sfault E tgt (insAt p s.fn s.pc) b f) := fun smUp hup hok herr => by
    cases hst : ops.store m ty _ (.ptr as q) al with
    | ok m' =>
      exact snext_ok hle0 hv0 fun hle regs st cm hr hstk hm => by
        obtain ⟨cm', hcs, hm'⟩ := hok regs cm m' hr hm hst; obtain ⟨hr1, hr2, hr3, hr4⟩ := hup m'
        exact ⟨regs, st, cm', by rw [hstep regs st cm hr hle, hcs, hr4], hr1 ▸ hr, hr2 ▸ hstk, hr3 ▸ hm'⟩
    | error f =>
      exact sfault_ok hle0 fun hle regs st cm hr _ hm => by rw [hstep regs st cm hr hle, herr regs cm f hr hm hst]
  unfold sstorePriv sstoreSymSlot
  cases hsv : sfetch s.regs v with
  | conc xv =>
    cases hinfo : E.layout.info ty with
    | ok info =>
      exact hstore _ (fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
        (fun regs cm m' hr hm hst => by rw [fetch_conc hsv hr]; exact hP.store_conc_ok V m s.sm cm ty xv as q al info m' hm hinfo hst)
        (fun regs cm f hr hm hst => by rw [fetch_conc hsv hr]; exact hP.store_conc_err V m s.sm cm ty xv as q al f hm hst)
    | error _ =>
      by_cases hemp : s.sm.isEmpty = true
      · simp only [hemp, ↓reduceIte]; have hsmNil : s.sm = [] := List.isEmpty_iff.mp hemp
        exact hstore _ (fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
          (fun regs cm m' hr hm hst => by
            have := hP.empty_eq V m cm (hsmNil ▸ hm); subst cm
            exact ⟨m', by rw [fetch_conc hsv hr, hst], hsmNil.symm ▸ hP.refl V m'⟩)
          (fun regs cm f hr hm hst => by
            have := hP.empty_eq V m cm (hsmNil ▸ hm); subst cm; rw [fetch_conc hsv hr, hst])
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]; trivial
  | int w ia =>
    cases ty with
    | int w' =>
      dsimp only; split
      · trivial
      · rename_i hw; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        obtain ⟨hwEq, hw0, hw64⟩ := hw; subst w'
        have hfv : ∀ regs, RegsOK V s.regs regs → fetch regs v = .int w (u64 (ia.val V w)) := fun regs hr => by
          have := hr.fetch v; rw [hsv] at this; simpa [RegOK] using this
        exact hstore _ (fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
          (fun regs cm m' hr hm hst => by rw [hfv regs hr]; exact hP.store_sym_int_ok V m s.sm cm w ia as q al m' hm hw0 hw64 hst)
          (fun regs cm f hr hm hst => by rw [hfv regs hr]; exact hP.store_sym_int_err V m s.sm cm w ia as q al f hm hw0 hw64 hst)
    | _ => trivial
  | flt k =>
    cases ty with
    | float k' =>
      dsimp only; split
      · trivial
      · rename_i hk
        have : k' = k := by cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)
        subst k'
        have hfv : ∀ regs, RegsOK V s.regs regs → ∃ bits, fetch regs v = .flt k bits := fun regs hr => by
          have := hr.fetch v; rw [hsv] at this; simpa [RegOK] using this
        exact hstore _ (fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
          (fun regs cm m' hr hm hst => by obtain ⟨bits, hb⟩ := hfv regs hr; rw [hb]; exact hP.store_sym_flt_ok V m s.sm cm k bits as q al m' hm hst)
          (fun regs cm f hr hm hst => by obtain ⟨bits, hb⟩ := hfv regs hr; rw [hb]; exact hP.store_sym_flt_err V m s.sm cm k bits as q al f hm hst)
    | _ => trivial
  | _ => trivial

theorem sstore_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {ty : Ty} {v a : Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .store ty v a al) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sstore ops p E tgt (insAt p s.fn s.pc) s m b ty v a al) := by
  unfold sstore
  by_cases hu : (sfetch s.regs v).unset = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      have hu' : isUnset (fetch regs v) = true := by rw [← (hr.fetch v).unset]; exact hu
      rw [step_store ops p s regs st cm hop, ite_eq_left hu']
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    have hnu : (sfetch s.regs v).unset = false := Bool.eq_false_iff.mpr hu
    cases hsa : sfetch s.regs a with
    | conc av =>
      dsimp only
      cases had : address av with
      | error _ =>
        dsimp only
        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
          have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
          rw [step_store ops p s regs st cm hop, hu']
          simp only [Bool.false_eq_true, ↓reduceIte, fetch_conc hsa hr, had]
      | ok ptr =>
        dsimp only
        by_cases hsh : p.shared ptr = true
        · simp only [hsh, ↓reduceIte]
          have hst : ∀ regs st cm, RegsOK V s.regs regs →
              step ops p nh (s.th regs st) cm () =
                .stop (.store ty (fetch regs v) ptr al (insAt p s.fn s.pc).line)
                  (yth s regs st (insAt p s.fn s.pc)) cm () := fun regs st cm hr => by
            have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
            rw [step_store ops p s regs st cm hop, hu']
            simp only [Bool.false_eq_true, ↓reduceIte, fetch_conc hsa hr, had, hsh]
          by_cases hhit : tgt.hit E (.store ty (sfetch s.regs v).val ptr al (insAt p s.fn s.pc).line) = true
          · simp only [hhit, ↓reduceIte]
            exact ⟨B.le_refl _, fun _ _ regs st cm hr _ _ => by
              rw [cstep_stop (hst regs st cm hr)]
              simp [react, hit_store E tgt ty (fetch regs v) (sfetch s.regs v).val ptr al _, hhit]⟩
          · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
            cases hptr : ptr with
            | ptr as q =>
              dsimp only
              by_cases hok : (E.inb ty q && !E.fixed q.alloc && !(sfetch s.regs v).poisoned) = true
              · simp only [hok, ↓reduceIte]
                exact sresume_ok (B.le_refl _) (ov := none) fun _ regs st cm hr _ _ => ⟨none, trivial, by
                  rw [cstep_stop (hst regs st cm hr), hptr]
                  have hnhit : tgt.hit E (.store ty (fetch regs v) (.ptr as q) al (insAt p s.fn s.pc).line) = false := by
                    rw [hit_store E tgt ty (fetch regs v) (sfetch s.regs v).val (.ptr as q) al _, ← hptr]
                    exact Bool.eq_false_iff.mpr hhit
                  simp [react, hnhit, ← (hr.fetch v).poisoned, hok]⟩
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]; trivial
            | _ => dsimp only; trivial
        · have hshF : p.shared ptr = false := Bool.eq_false_iff.mpr hsh
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          cases hptr : ptr with
          | ptr as q =>
            dsimp only
            exact sstorePriv_ok s m (B.le_refl _) rfl hop hnu
              (fun regs hr _ => (fetch_conc hsa hr).trans (address_ok_ptr (hptr ▸ had))) (hptr ▸ hshF)
          | _ => dsimp only; trivial
    | ptr as alloc baseOff off =>
      dsimp only
      by_cases hsh : p.shared (.ptr as ⟨alloc, 0⟩) = true
      · simp only [hsh, ↓reduceIte]
        have hstepSh : ∀ regs st cm, RegsOK V s.regs regs →
            step ops p nh (s.th regs st) cm () =
              .stop (.store ty (fetch regs v) (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩)
                  al (insAt p s.fn s.pc).line) (yth s regs st (insAt p s.fn s.pc)) cm () := fun regs st cm hr => by
          have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
          have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
            have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
          rw [step_store ops p s regs st cm hop, hu']; simp only [Bool.false_eq_true, ↓reduceIte, hfa]
          have hsh' : p.shared (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) = true := hsh
          simp [address, pure, Except.pure, hsh']
        exact sharedOob_ok (ty := ty) (alloc := alloc) (baseOff := baseOff) (off := off) G
          (fun _ b1 oob _ hl1 _ hqOob _ => by
            by_cases htgt : (tgt.kind == .write && tgt.line == (insAt p s.fn s.pc).line) = true
            · simp only [htgt, ↓reduceIte]
              refine ⟨hl1, fun hle hc regs st cm hr _ _ => ?_⟩
              rw [cstep_stop (hstepSh regs st cm hr)]
              have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by rw [← hqOob hle]; exact hc
              simp only [Bool.and_eq_true, beq_iff_eq] at htgt; simp [react, Target.hit, htgt.1, htgt.2, ho]
            · simp only [htgt, Bool.false_eq_true, ↓reduceIte]; trivial)
          (fun _ b1 oob hsz hl1 hv1 hqOob _ => by
            by_cases hok : (!E.fixed alloc && !(sfetch s.regs v).poisoned) = true
            · simp only [hok, ↓reduceIte]
              cases hinbN : b1.node { op := .not, w := 1, a := oob } with | mk b2 inb =>
              dsimp only; obtain ⟨hl2, hv2⟩ := B.le_node_eq hinbN
              refine sresume_ok (B.le_trans hl1 (B.le_trans hl2 (B.le_assume _ _))) (ov := none)
                fun hle regs st cm hr _ _ => ⟨none, trivial, ?_⟩
              have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = false := by
                rw [← hqOob (B.le_trans hl2 (B.le_of_assume hle))]; exact assume_not_false G hinbN hle
              have hinb : E.inb ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by rw [oob_not_inb hsz, ho]; rfl
              have hvars : (b2.assume inb).vars.size = b.vars.size := by simp [B.assume, hv2, hv1]
              rw [cstep_stop (hstepSh regs st cm hr), hvars]
              simp [react, Target.hit, ho, hinb, ← (hr.fetch v).poisoned, hok]
            · simp only [hok, Bool.false_eq_true, ↓reduceIte]; trivial)
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        exact pinPrivOff_ok G hsa (fun b' q => sstorePriv ops E tgt (insAt p s.fn s.pc) s m b' ty (sfetch s.regs v) as q al)
          fun _ _ _ hle hv hptr => sstorePriv_ok s m hle hv hop hnu hptr (Bool.eq_false_iff.mpr hsh)
    | _ => dsimp only; trivial

theorem salloca_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B)
    {ty : Ty} {cnt : Option Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .alloca ty cnt al) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (match scount s.regs cnt with
      | .error e => sfault E tgt (insAt p s.fn s.pc) b e
      | .ok n => match ops.alloca m ty n al with
        | .ok (m', ptr) =>
          snext (insAt p s.fn s.pc) { s with
            pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst (.conc ptr),
            allocs := ptr :: s.allocs, steps := s.steps + 1 } m' b
        | .error e => sfault E tgt (insAt p s.fn s.pc) b e) := by
  have hcnt : ∀ n, scount s.regs cnt = .ok n → ∀ regs, RegsOK V s.regs regs → cntOf regs cnt = .ok n := by
    intro n h regs hr; cases cnt with
    | none => exact h
    | some c =>
      simp only [scount, cntOf] at h ⊢
      cases hsc : sfetch s.regs c with
      | conc _ => rw [hsc] at h; rw [fetch_conc hsc hr]; exact h
      | _ => rw [hsc] at h; cases h
  cases hsc : scount s.regs cnt with
  | error _ =>
    dsimp only
    cases cnt with
    | none => cases hsc
    | some c =>
      simp only [scount] at hsc; cases hfc : sfetch s.regs c with
      | conc _ =>
        rw [hfc] at hsc
        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
          rw [step_alloca ops p s regs st cm hop]; simp [cntOf, fetch_conc hfc hr, hsc]
      | _ => rw [hfc] at hsc; cases hsc; unfold sfault; simp [Target.hit, kindOf]; trivial
  | ok n =>
    dsimp only
    cases hal : ops.alloca m ty n al with
    | ok mp =>
      dsimp only; obtain ⟨m', ptr⟩ := mp
      exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
        obtain ⟨cm', hca, hm'⟩ := hP.alloca_ok V m s.sm cm ty n al m' ptr hm hal
        exact ⟨_, st, cm', by rw [step_alloca ops p s regs st cm hop, hcnt n hsc regs hr]; dsimp only; rw [hca]; rfl,
          hr.set (RegOK.mkConc ptr) _, hstk, hm'⟩
    | error f =>
      dsimp only
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by
        rw [step_alloca ops p s regs st cm hop, hcnt n hsc regs hr]; dsimp only
        rw [hP.alloca_err V m s.sm cm ty n al f hm hal]

private theorem map_val {s : SThread} {args : Array Opnd}
    (hc : (args.map (sfetch s.regs)).all (·.isConc) = true) {regs : Array Val}
    (hr : RegsOK V s.regs regs) :
    args.map (fetch regs) = (args.map (sfetch s.regs)).map (·.val) :=
  Array.ext (by simp) fun i h1 _ => by
    have hi' : i < args.size := by simpa using h1
    simp only [Array.getElem_map]
    exact (hr.fetch args[i]).val (by have h0 := Array.all_eq_true.mp hc i (by simpa using hi'); simpa using h0)

theorem sext_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B)
    {name : String} {rty : Ty} {args : Array Opnd}
    (hop : (insAt p s.fn s.pc).op = .ext name rty args) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (if name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call" then
         .stop "indirect call" else
       let vs := args.map (sfetch s.regs)
       if !vs.all (·.isConc) then .stop "call with unknown arguments" else
       let vs := vs.map (·.val)
       if vs.any hasUndef then .stop "undef argument" else
       if vs.any isUnset then
         sfault E tgt (insAt p s.fn s.pc) b (.unsupported "use of a local before its definition") else
       if p.yieldShared && vs.any p.shared then .stop "call on shared memory" else
       if Monitor.isSincos name || Monitor.isFrexp name then
         .stop "approximate sincos/frexp output to private memory" else
       if s.sm.isEmpty || isNoopExt name then
         match ops.call s.ctx name rty vs m with
         | .ok (some v, m') =>
           snext (insAt p s.fn s.pc) { s with
             pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst (.conc v),
             steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note } m' b
         | .ok (none, m') => snext (insAt p s.fn s.pc) { s with
             pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
         | .error e => sfault E tgt (insAt p s.fn s.pc) b e
       else match lifetimeDir name, (vs[1]? : Option Val) with
       | some false, some (.ptr _ _) =>
         scallVoid ops E tgt (insAt p s.fn s.pc) s m b name rty vs "lifetime.end returned value"
       | some true, some (.ptr 0 q) =>
         if s.sm.all (·.alloc != q.alloc) then
           scallVoid ops E tgt (insAt p s.fn s.pc) s m b name rty vs "lifetime.start returned value"
         else .stop "lifetime.start on allocation with symbolic slots"
       | _, _ => .stop "call while symbolic private memory is live") := by
  dsimp only
  by_cases hni : (name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call") = true
  · simp only [hni, ↓reduceIte]; trivial
  have hniF := Bool.eq_false_iff.mpr hni; simp only [hniF, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hni1, hni2⟩ := Bool.or_eq_false_iff.mp hniF
  by_cases hc : (!(args.map (sfetch s.regs)).all (·.isConc)) = true
  · simp only [hc, ↓reduceIte]; trivial
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have hconc : (args.map (sfetch s.regs)).all (·.isConc) = true := by simpa using hc
  let vs := (args.map (sfetch s.regs)).map (·.val)
  by_cases hud : vs.any hasUndef = true
  · simp only [vs] at hud; simp only [hud, ↓reduceIte]; trivial
  have hudF := Bool.eq_false_iff.mpr hud; simp only [vs] at hud; simp only [hud, Bool.false_eq_true, ↓reduceIte]
  by_cases hun : vs.any isUnset = true
  · simp only [vs] at hun; simp only [hun, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      have hm := map_val hconc hr
      rw [step_ext ops p s regs st cm hop (by rw [hm]; exact hudF) hni1 hni2, hm]; simp only [hun, ↓reduceIte]
  have hunF := Bool.eq_false_iff.mpr hun; simp only [vs] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
  by_cases hsh : (p.yieldShared && vs.any p.shared) = true
  · simp only [vs] at hsh; simp only [hsh, ↓reduceIte]; trivial
  have hshF := Bool.eq_false_iff.mpr hsh; simp only [vs] at hsh; simp only [hsh, Bool.false_eq_true, ↓reduceIte]
  by_cases hsc : (Monitor.isSincos name || Monitor.isFrexp name) = true
  · simp only [hsc, ↓reduceIte]; trivial
  simp only [hsc, Bool.false_eq_true, ↓reduceIte]
  have hstepCall : ∀ regs st cm, RegsOK V s.regs regs →
      step ops p nh (s.th regs st) cm () =
        match ops.call s.ctx name rty vs cm with
        | .ok (some v, cm') => .next ({ s with
            pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note }.th
              (regs.setIfInBounds (insAt p s.fn s.pc).dst v) st) cm' ()
        | .ok (none, cm') => .next ({ s with
            pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs st) cm' ()
        | .error f => cfault s regs st (insAt p s.fn s.pc) cm f := fun regs st cm hr => by
    have hm := map_val hconc hr
    rw [step_ext ops p s regs st cm hop (by rw [hm]; exact hudF) hni1 hni2, hm]
    simp only [vs] at hunF hshF; simp only [hunF, hshF, Bool.false_eq_true, ↓reduceIte]; rfl
  have hcall_none : ∀ (msg : String),
      (∀ cm m', hP.rel V m s.sm cm → ops.call s.ctx name rty vs m = .ok (none, m') →
        ∃ cm', ops.call s.ctx name rty vs cm = .ok (none, cm') ∧ hP.rel V m' s.sm cm') →
      (∀ cm f, hP.rel V m s.sm cm → ops.call s.ctx name rty vs m = .error f →
        ops.call s.ctx name rty vs cm = .error f) →
      StepOK ops p E tgt ans fa V bF hP s m b
        (scallVoid ops E tgt (insAt p s.fn s.pc) s m b name rty vs msg) := fun _ hok herr => by
    unfold scallVoid
    cases hcl : ops.call s.ctx name rty vs m with
    | error f => exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by rw [hstepCall regs st cm hr, herr cm f hm hcl]
    | ok rm =>
      obtain ⟨r, m'⟩ := rm; cases r with
      | some _ => trivial
      | none => exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm =>
          let ⟨cm', hcc, hm'⟩ := hok cm m' hm hcl; ⟨regs, st, cm', by rw [hstepCall regs st cm hr, hcc], hr, hstk, hm'⟩
  by_cases hok1 : (s.sm.isEmpty || isNoopExt name) = true
  · simp only [hok1, ↓reduceIte]
    have hsim : (∀ cm r m', hP.rel V m s.sm cm → ops.call s.ctx name rty vs m = .ok (r, m') →
        ∃ cm', ops.call s.ctx name rty vs cm = .ok (r, cm') ∧ hP.rel V m' s.sm cm') ∧
      (∀ cm f, hP.rel V m s.sm cm → ops.call s.ctx name rty vs m = .error f →
        ops.call s.ctx name rty vs cm = .error f) := by
      rcases Bool.or_eq_true_iff.mp hok1 with hemp | hnoop
      · have hsmNil : s.sm = [] := List.isEmpty_iff.mp hemp
        exact ⟨fun cm _ m' hm hcl => by have := hP.empty_eq V m cm (hsmNil ▸ hm); subst cm; exact ⟨m', hcl, hsmNil.symm ▸ hP.refl V m'⟩,
          fun cm _ hm hcl => by have := hP.empty_eq V m cm (hsmNil ▸ hm); subst cm; exact hcl⟩
      · exact ⟨fun cm r m' hm hcl => let ⟨rfl, hcc⟩ := (hP.call_noop V m s.sm cm s.ctx name rty vs hm hnoop).1 r m' hcl; ⟨cm, hcc, hm⟩,
          fun cm f hm hcl => (hP.call_noop V m s.sm cm s.ctx name rty vs hm hnoop).2 f hcl⟩
    cases hcl : ops.call s.ctx name rty vs m with
    | error f => exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by rw [hstepCall regs st cm hr, hsim.2 cm f hm hcl]
    | ok rm =>
      obtain ⟨r, m'⟩ := rm; cases r with
      | some v => exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm =>
          let ⟨cm', hcc, hm'⟩ := hsim.1 cm (some v) m' hm hcl
          ⟨_, st, cm', by rw [hstepCall regs st cm hr, hcc]; rfl, hr.set (RegOK.mkConc v) _, hstk, hm'⟩
      | none => exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm =>
          let ⟨cm', hcc, hm'⟩ := hsim.1 cm none m' hm hcl
          ⟨regs, st, cm', by rw [hstepCall regs st cm hr, hcc], hr, hstk, hm'⟩
  · simp only [hok1, Bool.false_eq_true, ↓reduceIte]
    cases hld : lifetimeDir name with
    | none => trivial
    | some isStart =>
      cases hv1 : (vs[1]? : Option Val) with
      | none => cases isStart <;> trivial
      | some v1 =>
        cases isStart with
        | false =>
          cases v1 with
          | ptr as q =>
            exact hcall_none _
              (fun cm m' hm hcl => (hP.call_lifetime_end V m s.sm cm s.ctx name rty vs as q hm hld hv1).1 m' hcl)
              (fun cm f hm hcl => (hP.call_lifetime_end V m s.sm cm s.ctx name rty vs as q hm hld hv1).2 f hcl)
          | _ => trivial
        | true =>
          cases v1 with
          | ptr as q =>
            cases as with
            | succ _ => trivial
            | zero =>
              by_cases halloc : s.sm.all (·.alloc != q.alloc) = true
              · simp only [halloc, ↓reduceIte]
                exact hcall_none _
                  (fun cm m' hm hcl => (hP.call_lifetime_start V m s.sm cm s.ctx name rty vs q hm hld hv1 halloc).1 m' hcl)
                  (fun cm f hm hcl => (hP.call_lifetime_start V m s.sm cm s.ctx name rty vs q hm hld hv1 halloc).2 f hcl)
              · simp only [halloc, Bool.false_eq_true, ↓reduceIte]; trivial
          | _ => trivial

theorem ssync_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {k : Sync} {rty : Ty} {args : Array Opnd} {prio : Nat}
    (hop : (insAt p s.fn s.pc).op = .sync k rty args prio) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (ssync E tgt (insAt p s.fn s.pc) s m b k rty (args.map (sfetch s.regs))) := by
  unfold ssync
  by_cases hu : (args.map (sfetch s.regs)).any (·.unset) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ =>
      step_sync_unset ops p s regs st cm hop (by rw [any_unset hr]; exact hu)
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    have huF : (args.map (sfetch s.regs)).any (·.unset) = false := Bool.eq_false_iff.mpr hu
    cases k with
    | barrier _ | fence =>
      exact sresume_ok (B.le_refl _) (ov := none) fun _ regs st cm hr _ _ => ⟨none, trivial, by
        rw [cstep_stop (step_sync ops p s regs st cm hop (by rw [any_unset hr]; exact huF))]; simp [react, Target.hit]⟩
    | simd _ _ =>
      cases hans : sanswer E.layout rty b with
      | none => trivial
      | some bx =>
        obtain ⟨_, _⟩ := bx; obtain ⟨hle, hok⟩ := sanswer_ok G E.layout hans
        exact sresume_ok hle fun hle' regs st cm hr _ _ =>
          let ⟨v, hv, hrv⟩ := hok hle'
          ⟨v, hrv, by rw [cstep_stop (step_sync ops p s regs st cm hop (by rw [any_unset hr]; exact huF))]; simp [react, Target.hit, hv]⟩
    | atomic _ => trivial

theorem sfence_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B) {ord : IR.Ordering}
    (hop : (insAt p s.fn s.pc).op = .fence ord) :
    StepOK ops p E tgt ans fa V bF hP s m b (sresume s m b (insAt p s.fn s.pc) none) :=
  sresume_ok (B.le_refl _) (ov := none) fun _ regs st cm _ _ _ => ⟨none, trivial, by
    rw [cstep_stop (step_fence ops p s regs st cm hop)]; simp [react, Target.hit]⟩

theorem scondbr_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {c : Opnd} {te fe : Edge}
    (hop : (insAt p s.fn s.pc).op = .condbr c te fe) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (scondbr E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs c) te fe) := by
  unfold scondbr
  cases hsc : sfetch s.regs c with
  | conc x =>
    cases x with
    | int _ _ => exact sjump_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by rw [step_condbr ops p s regs st cm hop, fetch_conc hsc hr]
    | _ => exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by rw [step_condbr ops p s regs st cm hop, fetch_conc hsc hr]; dsimp only; split <;> rfl
  | int w ca =>
    cases w with | zero => trivial | succ w' => cases w' with
    | succ _ => trivial
    | zero =>
      by_cases hb : b.bit ca = true
      · simp only [hb, ↓reduceIte]
        exact sjump_ok (B.le_assume _ _) rfl fun hle regs st cm hr _ _ => by
          have hfc : fetch regs c = .int 1 (u64 (ca.val V 1)) := by have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
          rw [step_condbr ops p s regs st cm hop, hfc]; dsimp only; simp [u64_bit, show (ca.val V 1).getLsbD 0 = true from G.assumed hle]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact sjump_ok (B.le_trans (B.le_node _ _) (B.le_assume _ _)) rfl fun hle regs st cm hr _ _ => by
          have hfc : fetch regs c = .int 1 (u64 (ca.val V 1)) := by have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
          have h0 : (ca.val V 1)[0] = false := by simpa [BitVec.getLsbD_eq_getElem] using not_holds_false G hle
          rw [step_condbr ops p s regs st cm hop, hfc]; dsimp only; simp [u64_bit, h0]
  | _ => trivial

theorem assumeNe_ok {env : Nat → Nat} (G : Good env V bF ans) (b : B) (w : Nat) (a : Arg)
    (v : Nat) :
    b.le (b.assumeNe w a v) ∧ (b.assumeNe w a v).vars = b.vars ∧
      ((b.assumeNe w a v).le bF → a.val V w ≠ BitVec.ofNat w v) := by
  unfold B.assumeNe
  refine ⟨B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_assume _ _)), rfl, fun hle heq => ?_⟩
  have h0 := not_holds_false G hle; rw [G.val (B.le_of_node (B.le_of_assume hle))] at h0; simp [Node.sem, heq] at h0

theorem sswitch_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {c : Opnd} {dflt : Edge} {cases_ : Array (UInt64 × Edge)}
    (hop : (insAt p s.fn s.pc).op = .switch c dflt cases_) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sswitch E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs c) dflt cases_) := by
  unfold sswitch
  cases hsc : sfetch s.regs c with
  | conc x =>
    cases x with
    | int _ _ | wide _ _ _ => exact sjump_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by rw [step_switch ops p s regs st cm hop, fetch_conc hsc hr]
    | _ => exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by rw [step_switch ops p s regs st cm hop, fetch_conc hsc hr]; dsimp only; split <;> rfl
  | int w ca =>
    dsimp only; split
    · trivial
    · rename_i hw; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
      obtain ⟨_, hw64, hall⟩ := hw; let g := u64 (b.val w ca)
      cases hf : cases_.find? (·.1 == g) with
      | some ve =>
        dsimp only; obtain ⟨v, _⟩ := ve
        cases heq : b.node { op := .eq, w := 1, aw := w, a := ca, b := .imm v.toNat } with | mk b1 q =>
        dsimp only; obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
        refine sjump_ok (B.le_trans hl1 (B.le_assume _ _)) (by simpa [B.assume] using hv1) fun hle regs st cm hr _ _ => ?_
        have hfc : fetch regs c = .int w (u64 (ca.val V w)) := by have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
        have hvLt : v.toNat < 2 ^ w := by
          obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some hf)
          simpa [hget] using Array.all_eq_true.mp hall i hi
        have hu64 : u64 (ca.val V w) = g := by
          have hvg := Array.find?_some hf; dsimp only at hvg
          rw [assume_eq_imm G heq hle, u64_ofNat v hvLt, beq_iff_eq.mp hvg]
        rw [step_switch ops p s regs st cm hop, hfc, hu64]; dsimp only; rw [hf]; rfl
      | none =>
        dsimp only
        have hfold : ∀ (l : List (UInt64 × Edge)) (b0 : B),
            b0.le (l.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b0) ∧
            (l.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b0).vars = b0.vars ∧
            ((l.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b0).le bF →
              ∀ ce ∈ l, ca.val V w ≠ BitVec.ofNat w ce.1.toNat) := by
          intro l; induction l with
          | nil => intro _; exact ⟨B.le_refl _, rfl, fun _ _ h => by cases h⟩
          | cons ce _ ih =>
            intro b0; obtain ⟨hl1, hv1, hne1⟩ := assumeNe_ok G b0 w ca ce.1.toNat
            obtain ⟨hl2, hv2, hne2⟩ := ih (b0.assumeNe w ca ce.1.toNat)
            exact ⟨B.le_trans hl1 hl2, hv2.trans hv1, fun hle ce' hmem =>
              (List.mem_cons.mp hmem).elim (fun h => h ▸ hne1 (B.le_trans hl2 hle)) (hne2 hle ce')⟩
        obtain ⟨hlf, hvf, hnef⟩ := hfold cases_.toList b
        rw [Array.foldl_toList] at hlf hvf hnef
        refine sjump_ok hlf hvf fun hle regs st cm hr _ _ => ?_
        have hfc : fetch regs c = .int w (u64 (ca.val V w)) := by have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
        have hfind : cases_.find? (·.1 == u64 (ca.val V w)) = none := by
          cases hf2 : cases_.find? (·.1 == u64 (ca.val V w)) with
          | none => rfl
          | some ce =>
            exfalso; apply hnef hle ce (by simpa using Array.mem_of_find?_eq_some hf2)
            have hce := Array.find?_some hf2
            apply BitVec.eq_of_toNat_eq; rw [beq_iff_eq.mp hce]
            simp only [u64, BitVec.toNat_ofNat, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ca.val V w).isLt (Nat.pow_le_pow_right (by omega) hw64)),
              Nat.mod_eq_of_lt (ca.val V w).isLt]
        rw [step_switch ops p s regs st cm hop, hfc]; dsimp only; rw [hfind]; rfl
  | _ => trivial

theorem scall_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B)
    {g : Nat} {args : Array Opnd} (hop : (insAt p s.fn s.pc).op = .call g args) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (scall p E tgt (insAt p s.fn s.pc) s m b g args) := by
  unfold scall
  by_cases hd : s.depth ≥ p.maxDepth
  · simp only [hd, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm _ _ _ => by rw [step_call ops p s regs st cm hop, ite_eq_left hd]
  · simp only [hd, ↓reduceIte]
    exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
      have hfold : ∀ (l : List Nat) (sr : Array SV) (cr : Array Val), RegsOK V sr cr →
          RegsOK V (l.foldl (fun r i => r.setIfInBounds (i + 1) (sfetch s.regs args[i]!)) sr)
            (l.foldl (fun r i => r.setIfInBounds (i + 1) (fetch regs args[i]!)) cr) := by
        intro l; induction l with
        | nil => intro _ _ h; exact h
        | cons i _ ih => intro _ _ h; exact ih _ _ (h.set (hr.fetch args[i]!) (i + 1))
      exact ⟨_, ⟨s.fn, s.pc + 1, regs, s.allocs, s.dst⟩ :: st, cm,
        by rw [step_call ops p s regs st cm hop]; simp only [hd, ↓reduceIte]; rfl,
        hfold (List.range args.size) _ _ (arrRel_replicate _ (RegOK.mkConc unset)),
        ⟨⟨rfl, rfl, hr, rfl, rfl⟩, hstk⟩, hm⟩

theorem sret_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B)
    {v : Option Opnd} (hop : (insAt p s.fn s.pc).op = .ret v) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sret ops E tgt (insAt p s.fn s.pc) s m b v) := by
  unfold sret
  have hrvAny : ∀ regs, RegsOK V s.regs regs →
      (v.map (fetch regs)).any isUnset = (v.map (sfetch s.regs)).any (·.unset) := fun regs hr => by
    cases v with | none => rfl | some o => simp only [Option.map_some, Option.any_some]; exact (hr.fetch o).unset.symm
  by_cases hu : (v.map (sfetch s.regs)).any (·.unset) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_ret ops p s regs st cm hop]; dsimp only; rw [hrvAny regs hr]; simp only [hu, ↓reduceIte]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    have huF : (v.map (sfetch s.regs)).any (·.unset) = false := Bool.eq_false_iff.mpr hu
    cases hstS : s.stack with
    | nil => trivial
    | cons sfr srest =>
      obtain ⟨cf, cpc, scregs, calloc, cdst⟩ := sfr
      exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
        cases st with
        | nil => rw [hstS] at hstk; cases hstk
        | cons cfr crest =>
          rw [hstS] at hstk; obtain ⟨⟨hfn, hpc, hcregs, hal, hdst⟩, hrestOK⟩ := hstk
          obtain ⟨cf', cpc', cregs, calloc', cdst'⟩ := cfr; simp only at hfn hpc hcregs hal hdst
          subst hfn; subst hpc; subst hal; subst hdst
          have hfree : ∀ (als : List Val) (m0 cm0 : σ), hP.rel V m0 s.sm cm0 →
              hP.rel V (als.foldl ops.free m0) s.sm (als.foldl ops.free cm0) := by
            intro als; induction als with
            | nil => intro _ _ h; exact h
            | cons ptr _ ih => intro _ _ h; exact ih _ _ (hP.free_ok V _ s.sm _ ptr h)
          have hcregs' : RegsOK V
              (match v.map (sfetch s.regs) with | some x => scregs.setIfInBounds s.dst x | none => scregs)
              (match v.map (fetch regs) with | some x => cregs.setIfInBounds s.dst x | none => cregs) := by
            cases v with | none => exact hcregs | some o => exact hcregs.set (hr.fetch o) s.dst
          exact ⟨_, crest, s.allocs.foldl ops.free cm,
            by rw [step_ret ops p s regs _ cm hop]; dsimp only; rw [hrvAny regs hr, huF]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl,
            hcregs', hrestOK, hfree s.allocs m cm hm⟩

theorem sstep_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B) :
    StepOK ops p E tgt ans fa V bF hP s m b (sstep ops p E tgt s m b) := by
  unfold sstep; dsimp only
  cases hpo : pureOpnds (insAt p s.fn s.pc).op with
  | some os =>
    dsimp only
    by_cases hall : os.all (fun o => (sfetch s.regs o).isConc) = true
    · simp only [hall, ↓reduceIte]; exact sconc_ok s m b hpo hall
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]; exact ssym_ok hI hF hG G s m b
  | none =>
    dsimp only
    cases hop : (insAt p s.fn s.pc).op with
    | load _ _ _ => dsimp only; exact sload_ok G s m b hop
    | store _ _ _ _ => dsimp only; exact sstore_ok G s m b hop
    | alloca _ _ _ => dsimp only; exact salloca_ok s m b hop
    | call _ _ => dsimp only; exact scall_ok s m b hop
    | ext _ _ _ => dsimp only; exact sext_ok s m b hop
    | sync _ _ _ _ => dsimp only; exact ssync_ok G s m b hop
    | fence _ => dsimp only; exact sfence_ok s m b hop
    | br _ => dsimp only; exact sjump_ok (B.le_refl _) rfl fun _ regs st cm _ _ _ => step_br ops p s regs st cm hop
    | condbr _ _ _ => dsimp only; exact scondbr_ok G s m b hop
    | switch _ _ _ => dsimp only; exact sswitch_ok G s m b hop
    | fault _ => dsimp only; exact sfault_ok (B.le_refl _) fun _ regs st cm _ _ _ => step_fault ops p s regs st cm hop
    | ret _ => dsimp only; exact sret_ok s m b hop
    | _ => dsimp only; trivial

end Sim

/-! ## The whole run -/

section Run
variable {σ : Type} {ops : Ops σ} {p : Eval.Prog} {E : Env} {tgt : Target}
variable {ans fa : Nat → UInt64} {V : Nat → PBV} {bF : B}

theorem run_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) {c : Arg} (hc : holds V c) :
    ∀ n s m b, run ops p E tgt n s m b = .ok (bF, c) →
      b.le bF ∧ ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
        drive ops p E tgt ans fa n (s.th regs st) cm b.vars.size = true := by
  intro n; induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro s m b h; unfold run at h
    have hS := sstep_ok (p := p) (E := E) (tgt := tgt) (ans := ans) (fa := fa) (hP := hP) hI hF hG G s m b
    cases hs : sstep ops p E tgt s m b with
    | next s' m' b' =>
      rw [hs] at h hS; obtain ⟨hle', hd⟩ := ih s' m' b' h; obtain ⟨hle, hsim⟩ := hS
      refine ⟨B.le_trans hle hle', fun regs st cm hr hstk hm => ?_⟩
      obtain ⟨regs', st', cm', hc', hr', hstk', hm'⟩ := hsim hle' regs st cm hr hstk hm
      simp only [drive, hc']; exact hd regs' st' cm' hr' hstk' hm'
    | hit _ _ =>
      rw [hs] at h hS; cases h; obtain ⟨hle, hhit⟩ := hS
      exact ⟨hle, fun regs st cm hr hstk hm => by simp only [drive, hhit (B.le_refl _) hc regs st cm hr hstk hm]⟩
    | stop _ => rw [hs] at h; cases h

/-- The values `V` of the nodes `ns` under `env`. -/
def NodesOK (env : Nat → Nat) (V : Nat → PBV) (ns : Array Node) : Prop :=
  ∀ k n, ns[k]? = some n → V k = ⟨n.sem k env V⟩

theorem conj_ok {env : Nat → Nat} (l : List Arg) (bc : B × Arg) :
    (∃ ns, (l.foldl B.conj bc).1.nodes = bc.1.nodes ++ ns) ∧
      (NodesOK env V (l.foldl B.conj bc).1.nodes → holds V (l.foldl B.conj bc).2 →
        holds V bc.2 ∧ ∀ q ∈ l, holds V q) := by
  induction l generalizing bc with
  | nil => exact ⟨⟨#[], by simp⟩, fun _ h => ⟨h, fun _ hq => by cases hq⟩⟩
  | cons q l ih =>
    obtain ⟨⟨ns, hns⟩, h⟩ := ih (B.conj bc q); simp only [List.foldl_cons]
    refine ⟨⟨#[{ op := .and, w := 1, a := bc.2, b := q }] ++ ns, by rw [hns]; simp [B.conj, B.node]⟩, fun hN hg => ?_⟩
    obtain ⟨h1, h2⟩ := h hN hg
    have hk : (List.foldl B.conj (B.conj bc q) l).1.nodes[bc.1.nodes.size]? =
        some { op := .and, w := 1, a := bc.2, b := q } := by rw [hns]; simp [B.conj, B.node, Array.getElem?_append_left]
    simp only [holds, B.conj, B.node, Arg.val] at h1; rw [hN _ _ hk] at h1; simp [Node.sem] at h1
    exact ⟨h1.1, fun q' hq' => (List.mem_cons.mp hq').elim (fun he => he ▸ h1.2) (h2 q')⟩

theorem ofThread_th {t : Thread} (h : t.stack = []) : (SThread.ofThread t).th t.regs [] = t := by
  cases t; simp_all [SThread.ofThread, SThread.th]

/-- **Soundness of the formula**: if it holds for every value of its inputs, the thread reaches
the claimed fault for every answer of the launch (`ans`) and every result of the approximate
instructions (`fa`). -/
theorem formula_sound (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    (hP : PrivOK ops E.layout) {n : Nat} {t : Thread} {m : σ}
    {F : Symb.Prog} {vars : Array Nat} (h : formula ops p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (hall : ∀ env, F.holds env) (ans fa : Nat → UInt64) :
    drive ops p E tgt ans fa n t m 0 = true := by
  unfold formula at h; split at h; · cases h
  rename_i hst; simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at hst
  split at h; · cases h
  rename_i b c hrun; split at h; case isFalse => cases h
  rename_i hnd; cases h
  let env : Nat → Nat := fun k => (ans (b.vars.toList.idxOf k)).toNat
  let V := getA ((b.goal c).vals env)
  have hN : NodesOK env V (b.goal c).nodes := fun k n hk => by
    obtain ⟨hk', rfl⟩ := Array.getElem?_eq_some_iff.mp hk; exact Prog.vals_eq _ hwf env k hk'
  obtain ⟨⟨ns, hns⟩, hfold⟩ := conj_ok (env := env) (V := V) b.path.toList (b, c)
  rw [Array.foldl_toList] at hns hfold; obtain ⟨hc, hpath⟩ := hfold hN (hall env)
  have G : Good env V b ans :=
    { node := fun k n hk => hN k n (by
        have hk' : k < b.nodes.size := (Array.getElem?_eq_some_iff.mp hk).1
        change (b.path.foldl B.conj (b, c)).1.nodes[k]? = some n
        rw [hns, Array.getElem?_append_left hk']; exact hk)
      path := fun q hq => hpath q (by simpa using hq)
      vars := fun i v hv => by
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hv; simp only [env]
        rw [← Array.getElem_toList, List.Nodup.idxOf_getElem hnd i (by simpa using hi)] }
  have := (run_ok (fa := fa) (hP := hP) hI hF hG G hc n _ m {} hrun).2
    t.regs [] m RegsOK.conc trivial (hP.refl V m)
  rwa [ofThread_th hst] at this

/-- With Lean's LRAT checker: a checked proof that the formula's negation is unsatisfiable. -/
theorem formula_sound_of_check (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    (hP : PrivOK ops E.layout) {n : Nat} {t : Thread} {m : σ}
    {F : Symb.Prog} {vars : Array Nat} (h : formula ops p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hchk : Std.Tactic.BVDecide.LRAT.check proof F.cnfS = true) (ans fa : Nat → UInt64) :
    drive ops p E tgt ans fa n t m 0 = true :=
  formula_sound hI hF hG hP h hwf (holds_of_check_simp F hwf proof hchk) ans fa

/-- The same for the concrete primitives of the interpreter. -/
theorem concrete_sound_of_check (L : Layout) (ftz : Bool) (hL : E.layout = L)
    {n : Nat} {t : Thread} {m : Concrete.Priv} {F : Symb.Prog} {vars : Array Nat}
    (h : formula (Concrete.ops L ftz) p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hchk : Std.Tactic.BVDecide.LRAT.check proof F.cnfS = true) (ans fa : Nat → UInt64) :
    drive (Concrete.ops L ftz) p E tgt ans fa n t m 0 = true :=
  formula_sound_of_check (intOK_concrete L ftz) (fltOK_concrete L ftz)
    (hL ▸ gepOK_concrete L ftz) (hL ▸ privOK_concrete L ftz) h hwf proof hchk ans fa

/-- Concrete soundness matching `Symb.solve`'s LRAT check on `F.optProg`. -/
theorem concrete_sound_of_check_opt (L : Layout) (ftz : Bool) (hL : E.layout = L)
    {n : Nat} {t : Thread} {m : Concrete.Priv} {F : Symb.Prog} {vars : Array Nat}
    (h : formula (Concrete.ops L ftz) p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hchk : Std.Tactic.BVDecide.LRAT.check proof F.optProg.1.cnfS = true) (ans fa : Nat → UInt64) :
    drive (Concrete.ops L ftz) p E tgt ans fa n t m 0 = true :=
  formula_sound (intOK_concrete L ftz) (fltOK_concrete L ftz)
    (hL ▸ gepOK_concrete L ftz) (hL ▸ privOK_concrete L ftz) h hwf
    (F.holds_of_check_opt hwf proof hchk) ans fa

/-- Concrete soundness matching `Symb.solve`'s constant-true short-circuit on `F.optProg`. -/
theorem concrete_sound_of_opt_imm (L : Layout) (ftz : Bool) (hL : E.layout = L)
    {n : Nat} {t : Thread} {m : Concrete.Priv} {F : Symb.Prog} {vars : Array Nat}
    (h : formula (Concrete.ops L ftz) p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) {v : Nat}
    (hrep : F.optProg.1.goal.rep F.optProg.1.simp.reps = .imm v)
    (hv : (v % 2 == 1) = true) (ans fa : Nat → UInt64) :
    drive (Concrete.ops L ftz) p E tgt ans fa n t m 0 = true :=
  formula_sound (intOK_concrete L ftz) (fltOK_concrete L ftz)
    (hL ▸ gepOK_concrete L ftz) (hL ▸ privOK_concrete L ftz) h hwf
    (F.holds_of_opt_imm hwf hrep hv) ans fa

end Run

end AIRLean.Symb.SymEval
