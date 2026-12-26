import AIRLean.Symb.SymEvalAux
import AIRLean.Symb.Simp
import AIRLean.Symb.SolveProofs
import AIRLean.Sem.IntVProof

/-!
# Soundness of the symbolic evaluator

A simulation: a symbolic thread `s` stands for the concrete threads `s.th regs st` whose registers
(`RegsOK`), call stack (`StackOK`), and private memory (`PrivOK.rel`) agree with it under the
values `V` of the formula's nodes. `StepOK` says one symbolic step is matched by one `cstep`
(to a related thread, or to the claimed fault when the condition holds), provided the final
formula `bF` holds (`Good`: its node values, its assumptions, and its inputs equal to the
oracle's answers). `sstep_ok` proves it for every instruction, from `Eval.step` unfolded per
opcode (`step_pure`, `step_load`, ...) and the primitives' specification (`IntOK`, `FltOK`,
`GepOK`, `PrivOK`, proved of the interpreter's by `intOK_concrete`, `fltOK_concrete`,
`gepOK_concrete`, `privOK_concrete`); `run_ok` chains the steps, and `formula_sound` builds
`Good` from a formula that holds for every input.
-/

namespace AIRLean.Symb.SymEval
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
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

theorem step_pure (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {os : Array Opnd}
    (hpo : pureOpnds (insAt p s.fn s.pc).op = some os) :
    step ops p nh (s.th regs st) m () =
      pvK ops (cput s regs st (insAt p s.fn s.pc) m) (cfault s regs st (insAt p s.fn s.pc) m)
        (fetch regs) (insAt p s.fn s.pc).op := by
  unfold step SThread.th
  simp only [insAt] at hpo ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins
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
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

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
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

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
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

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
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop
  dsimp only
  split
  · rfl
  · cases st with
    | nil => cases v.map (fetch regs) <;> rfl
    | cons fr rest => cases fr; cases v.map (fetch regs) <;> rfl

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
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop
  simp only [hu, hni1, hni2, Bool.and_false, Bool.false_eq_true, ite_false, undefNote, UInt8.or_zero]
  rfl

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
    | .ok ptr =>
      .stop (.atomic (.air name) rty ptr argVals ins.line) (yth s regs st ins) m ()
    | .error f => cfault s regs st ins m f

theorem step_sync (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio : Nat} (hop : (insAt p s.fn s.pc).op = .sync k rty args prio)
    (hu : (args.map (fetch regs)).any isUnset = false) :
    step ops p nh (s.th regs st) m () =
      syncOut s regs st (insAt p s.fn s.pc) m k rty (args.map (fetch regs)) prio := by
  unfold step SThread.th; simp only [insAt] at hop hu ⊢
  simp only [hop, hu, Bool.false_eq_true, ite_false]
  cases k <;> rfl

theorem step_sync_unset (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {k : Sync}
    {rty : Ty} {args : Array Opnd} {prio : Nat}
    (hop : (insAt p s.fn s.pc).op = .sync k rty args prio)
    (hu : (args.map (fetch regs)).any isUnset = true) :
    step ops p nh (s.th regs st) m () =
      cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition") := by
  unfold step SThread.th; simp only [insAt] at hop hu ⊢
  simp only [hop, hu, ite_true]; rfl

theorem step_fence (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {ord : IR.Ordering}
    (hop : (insAt p s.fn s.pc).op = .fence ord) :
    step ops p nh (s.th regs st) m () =
      .stop (.fence (some ord) #[] (insAt p s.fn s.pc).line) (yth s regs st (insAt p s.fn s.pc)) m () := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

/-- `Eval.step`'s `jump`. -/
def jth (s : SThread) (regs : Array Val) (st : List Frame) (e : Edge) : Thread :=
  { s with pc := e.pc, steps := s.steps + 1 }.th (applyMoves regs e.moves) st

theorem step_br (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {e : Edge}
    (hop : (insAt p s.fn s.pc).op = .br e) :
    step ops p nh (s.th regs st) m () = .next (jth s regs st e) m () := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

theorem step_condbr (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {c : Opnd}
    {te fe : Edge} (hop : (insAt p s.fn s.pc).op = .condbr c te fe) :
    step ops p nh (s.th regs st) m () =
      match fetch regs c with
      | .int _ b => .next (jth s regs st (if b &&& 1 != 0 then te else fe)) m ()
      | x => if isUnset x then
          cfault s regs st (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
        else cfault s regs st (insAt p s.fn s.pc) m (.poisonUse "branch condition") := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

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
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

theorem step_fault (s : SThread) (regs : Array Val) (st : List Frame) (m : σ) {f : Fault}
    (hop : (insAt p s.fn s.pc).op = .fault f) :
    step ops p nh (s.th regs st) m () = cfault s regs st (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

end

/-! ## One step -/

private theorem RegOK.mkFlt {V : Nat → PBV} {k : FKind} (bits : UInt64) : RegOK V (.flt k) (.flt k bits) := by
  simp [RegOK]

private theorem RegOK.mkVec {V : Nat → PBV} {ses : Array SV} {ces : Array Val} (h : RegsOK V ses ces) :
    RegOK V (.vec ses) (.vec ces) := by
  simp only [RegOK]; exact ⟨ces, rfl, h.1, h.2⟩

private theorem RegOK.mkAgg {V : Nat → PBV} {ses : Array SV} {ces : Array Val} (h : RegsOK V ses ces) :
    RegOK V (.agg ses) (.agg ces) := by
  simp only [RegOK]; exact ⟨ces, rfl, h.1, h.2⟩

private theorem RegOK.mkConc {V : Nat → PBV} (u : Val) : RegOK V (.conc u) u := by
  simp [RegOK]

private theorem havocS_stack {ins : PI} {s s' : SThread} (h : havocS ins s = some s') :
    s'.stack = s.stack := by
  unfold havocS SThread.withRegs at h
  split at h
  · split at h <;> cases h <;> rfl
  · cases h; rfl

private theorem havocS_sm {ins : PI} {s s' : SThread} (h : havocS ins s = some s') :
    s'.sm = s.sm := by
  unfold havocS SThread.withRegs at h
  split at h
  · split at h <;> cases h <;> rfl
  · cases h; rfl

theorem havoc_ok {V : Nat → PBV} {s s' : SThread} {regs : Array Val} {st : List Frame}
    {ins : PI} (h : RegsOK V s.regs regs) (hh : havocS ins s = some s') (x : UInt64) :
    ∃ regs', havoc ins x (s.th regs st) = some (s'.th regs' st) ∧
      RegsOK V s'.regs regs' := by
  unfold havoc
  unfold havocS at hh
  by_cases ha : approxIns ins = true
  · simp only [ha, ite_true] at hh ⊢
    by_cases hd : ins.dst < s.regs.size
    · have hd' : ins.dst < regs.size := h.1 ▸ hd
      have hr := h.2 _ hd hd'
      simp only [SThread.th, Array.getElem?_eq_getElem hd, Array.getElem?_eq_getElem hd'] at hh ⊢
      revert hr hh
      generalize s.regs[ins.dst] = sv
      generalize regs[ins.dst] = v
      intro hr hh
      cases sv with
      | conc u =>
        simp only [RegOK] at hr; subst hr
        cases v with
        | flt k b =>
          dsimp only at hh; cases hh
          exact ⟨_, rfl, h.set (RegOK.mkFlt x) _⟩
        | _ => dsimp only at hh; cases hh
      | flt k =>
        simp only [RegOK] at hr; obtain ⟨b, rfl⟩ := hr
        dsimp only at hh; cases hh
        exact ⟨_, rfl, h.set (RegOK.mkFlt x) _⟩
      | int _ _ => dsimp only at hh; cases hh
      | ptr _ _ _ _ => dsimp only at hh; cases hh
      | vec _ => dsimp only at hh; cases hh
      | agg _ => dsimp only at hh; cases hh
    · simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hd)] at hh
      cases hh
  · simp only [ha, Bool.false_eq_true, ite_false] at hh ⊢
    cases hh
    exact ⟨regs, rfl, h⟩

section Sim
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog) (E : Env) (tgt : Target) (ans fa : Nat → UInt64)
  (V : Nat → PBV) (bF : B)

/-- One symbolic step `o` from `s` (formula `b`) is simulated by `cstep`: from every concrete
thread and private memory related to `s` it continues to a related thread/memory, or hits the
fault, provided the formula `bF` that the run ends with holds. -/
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
    ∃ regs', cstep ops p E tgt ans fa (s.th regs st) cm j =
        .cont (s2.th regs' st1) cm' j ∧
      RegsOK V s2.regs regs' := by
  obtain ⟨r', h1, h2⟩ := havoc_ok hr hh (fa s.steps)
  refine ⟨r', ?_, h2⟩
  unfold cstep
  rw [hstep]
  dsimp only
  have h1' : havoc (insAt p (s.th regs st).fn (s.th regs st).pc) (fa (s.th regs st).steps) (s1.th r1 st1) =
      some (s2.th r' st1) := h1
  rw [h1']

theorem snext_ok {hP : PrivOK ops E.layout} {s s1 : SThread} {m m' : σ} {b0 b : B}
    (hb : b0.le b) (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ r1 st1 cm',
        step ops p nh (s.th regs st) cm () = .next (s1.th r1 st1) cm' () ∧
        RegsOK V s1.regs r1 ∧ StackOK V s1.stack st1 ∧ hP.rel V m' s1.sm cm') :
    StepOK ops p E tgt ans fa V bF hP s m b0 (snext (insAt p s.fn s.pc) s1 m' b) := by
  unfold snext
  cases hh : havocS (insAt p s.fn s.pc) s1 with
  | none => trivial
  | some s2 =>
    refine ⟨hb, fun hle regs st cm hr hst hm => ?_⟩
    obtain ⟨r1, st1, cm', hs, hr1, hst1, hm'⟩ := hstep hle regs st cm hr hst hm
    obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
      (j := b0.vars.size) hs hr1 hh
    exact ⟨r', st1, cm', by rw [h1, hj], h2, by rw [havocS_stack hh]; exact hst1, by rw [havocS_sm hh]; exact hm'⟩

theorem cstep_stop {s : SThread} {regs : Array Val} {st : List Frame} {cm cm' : σ} {j : Nat}
    {e : ThreadEvent} {t' : Thread}
    (hstep : step ops p nh (s.th regs st) cm () = .stop e t' cm' ()) :
    cstep ops p E tgt ans fa (s.th regs st) cm j = react E tgt ans e t' cm' j := by
  unfold cstep
  rw [hstep]

theorem sput_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 b : B} {sv : SV} {n : UInt8}
    (hb : b0.le b) (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ v, RegOK V sv v ∧
        step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm (.ok v) n) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sput (insAt p s.fn s.pc) s m b sv n) := by
  unfold sput
  split
  · trivial
  · exact snext_ok hb hj fun hle regs st cm hr hst hm =>
      let ⟨v, hv, hs⟩ := hstep hle regs st cm hr hst hm
      ⟨_, st, cm, hs, hr.set hv _, hst, hm⟩

theorem sfault_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 b : B} {f : Fault}
    (hb : b0.le b)
    (hstep : b.le bF → ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      step ops p nh (s.th regs st) cm () = cfault s regs st (insAt p s.fn s.pc) cm f) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sfault E tgt (insAt p s.fn s.pc) b f) := by
  unfold sfault
  split
  · rename_i hhit
    refine ⟨hb, fun hle _ regs st cm hr hst hm => ?_⟩
    rw [cstep_stop (hstep hle regs st cm hr hst hm)]
    simp [react, hhit]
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
        (match ov, cv with
          | some x, some v => RegOK V x v
          | none, none => True
          | _, _ => False) ∧
        cstep ops p E tgt ans fa (s.th regs st) cm b0.vars.size =
          .cont (resume (yth s regs st (insAt p s.fn s.pc)) cv) cm b.vars.size) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (sresume s m b (insAt p s.fn s.pc) ov) := by
  refine ⟨hb, fun hle regs st cm hr hst hm => ?_⟩
  obtain ⟨cv, hrel, hc⟩ := hstep hle regs st cm hr hst hm
  cases ov <;> cases cv <;> simp only at hrel
  · exact ⟨regs, st, cm, hc, hr, hst, hm⟩
  · exact ⟨_, st, cm, hc, hr.set hrel _, hst, hm⟩

/-! ## Oracle answers (`sanswer` / `answer`) -/

private theorem regsOK_push {acc : Array SV} {cacc : Array Val} {sv : SV} {cv : Val}
    (h : RegsOK V acc cacc) (hv : RegOK V sv cv) : RegsOK V (acc.push sv) (cacc.push cv) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  simp only [Array.size_push] at h1 h2
  by_cases hi : i < acc.size
  · have hi' : i < cacc.size := h.1 ▸ hi
    simp only [Array.getElem_push_lt hi, Array.getElem_push_lt hi']
    exact h.2 i hi hi'
  · have heq : i = acc.size := by omega
    subst heq
    have hsz : cacc.size = acc.size := h.1.symm
    rw [Array.getElem_push_eq]
    simp only [← hsz, Array.getElem_push_eq]
    exact hv

private theorem sanswerF_ok {env : Nat → Nat} (G : Good env V bF ans) (L : Layout) :
    ∀ fuel ty b b' x, sanswerF L fuel ty b = some (b', x) →
      b.le b' ∧ (b'.le bF → ∃ v, answerF L ans fuel ty b.vars.size = some (v, b'.vars.size) ∧ RegOK V x v) := by
  intro fuel
  induction fuel with
  | zero => intro ty b b' x h; simp [sanswerF] at h
  | succ fuel ih =>
    have hRep : ∀ elem n b acc b' out, sanswerF.goRep L fuel elem n b acc = some (b', out) →
        b.le b' ∧ ∀ cacc, RegsOK V acc cacc → b'.le bF →
          ∃ cout, answerF.goRep L ans fuel elem n b.vars.size cacc = some (cout, b'.vars.size) ∧
            RegsOK V out cout := by
      intro elem n
      induction n with
      | zero =>
        intro b acc b' out h
        simp [sanswerF.goRep] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨B.le_refl _, fun cacc hca _ => ⟨cacc, by simp [answerF.goRep], hca⟩⟩
      | succ n ihn =>
        intro b acc b' out h
        unfold sanswerF.goRep at h
        cases h1 : sanswerF L fuel elem b with
        | none => simp [h1, bind, Option.bind] at h
        | some b1v =>
          obtain ⟨b1, v⟩ := b1v
          simp only [h1, bind, Option.bind] at h
          obtain ⟨hle1, hv1⟩ := ih elem b b1 v h1
          obtain ⟨hle2, hrest⟩ := ihn b1 (acc.push v) b' out h
          refine ⟨B.le_trans hle1 hle2, fun cacc hca hleF => ?_⟩
          obtain ⟨cv, hcv, hrv⟩ := hv1 (B.le_trans hle2 hleF)
          obtain ⟨cout, hcout, hrout⟩ := hrest (cacc.push cv) (regsOK_push hca hrv) hleF
          exact ⟨cout, by simp [answerF.goRep, hcv, hcout, bind, Option.bind], hrout⟩
    have hList : ∀ ts b acc b' out, sanswerF.goList L fuel ts b acc = some (b', out) →
        b.le b' ∧ ∀ cacc, RegsOK V acc cacc → b'.le bF →
          ∃ cout, answerF.goList L ans fuel ts b.vars.size cacc = some (cout, b'.vars.size) ∧
            RegsOK V out cout := by
      intro ts
      induction ts with
      | nil =>
        intro b acc b' out h
        simp [sanswerF.goList] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨B.le_refl _, fun cacc hca _ => ⟨cacc, by simp [answerF.goList], hca⟩⟩
      | cons t ts iht =>
        intro b acc b' out h
        unfold sanswerF.goList at h
        cases h1 : sanswerF L fuel t b with
        | none => simp [h1, bind, Option.bind] at h
        | some b1v =>
          obtain ⟨b1, v⟩ := b1v
          simp only [h1, bind, Option.bind] at h
          obtain ⟨hle1, hv1⟩ := ih t b b1 v h1
          obtain ⟨hle2, hrest⟩ := iht b1 (acc.push v) b' out h
          refine ⟨B.le_trans hle1 hle2, fun cacc hca hleF => ?_⟩
          obtain ⟨cv, hcv, hrv⟩ := hv1 (B.le_trans hle2 hleF)
          obtain ⟨cout, hcout, hrout⟩ := hrest (cacc.push cv) (regsOK_push hca hrv) hleF
          exact ⟨cout, by simp [answerF.goList, hcv, hcout, bind, Option.bind], hrout⟩
    intro ty b b' x h
    unfold sanswerF at h
    cases hres : L.resolve ty with
    | int w =>
      simp only [hres] at h
      split at h
      · rename_i hw
        cases h
        refine ⟨B.le_fresh b w, fun hle => ?_⟩
        refine ⟨.int w (ans b.vars.size &&& mask w), ?_, ?_⟩
        · simp [answerF, hres, hw]
        · simp only [RegOK, G.fresh hle]
          congr 1
          apply UInt64.toNat_inj.mp
          rw [Int.toNat_and_mask hw.2]
          simp [u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
            (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by omega) hw.2))]
      · cases h
    | float k =>
      simp only [hres, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨B.le_fresh b 64, fun _ => ⟨.flt k (ans b.vars.size), by simp [answerF, hres], RegOK.mkFlt _⟩⟩
    | vec n elem =>
      simp only [hres] at h
      cases hgo : sanswerF.goRep L fuel elem n b #[] with
      | none => simp [hgo, bind, Option.bind] at h
      | some bo =>
        obtain ⟨b1, es⟩ := bo
        simp only [hgo, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hle, hfn⟩ := hRep elem n b #[] b1 es hgo
        refine ⟨hle, fun hleF => ?_⟩
        obtain ⟨cout, hcout, hrout⟩ := hfn #[] ⟨rfl, fun _ hi => by cases hi⟩ hleF
        exact ⟨.vec cout, by simp [answerF, hres, hcout, bind, Option.bind, pure], RegOK.mkVec hrout⟩
    | arr n elem =>
      simp only [hres] at h
      cases hgo : sanswerF.goRep L fuel elem n b #[] with
      | none => simp [hgo, bind, Option.bind] at h
      | some bo =>
        obtain ⟨b1, es⟩ := bo
        simp only [hgo, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hle, hfn⟩ := hRep elem n b #[] b1 es hgo
        refine ⟨hle, fun hleF => ?_⟩
        obtain ⟨cout, hcout, hrout⟩ := hfn #[] ⟨rfl, fun _ hi => by cases hi⟩ hleF
        exact ⟨.agg cout, by simp [answerF, hres, hcout, bind, Option.bind, pure], RegOK.mkAgg hrout⟩
    | struct fs packed =>
      simp only [hres] at h
      cases hgo : sanswerF.goList L fuel fs b #[] with
      | none => simp [hgo, bind, Option.bind] at h
      | some bo =>
        obtain ⟨b1, es⟩ := bo
        simp only [hgo, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hle, hfn⟩ := hList fs b #[] b1 es hgo
        refine ⟨hle, fun hleF => ?_⟩
        obtain ⟨cout, hcout, hrout⟩ := hfn #[] ⟨rfl, fun _ hi => by cases hi⟩ hleF
        exact ⟨.agg cout, by simp [answerF, hres, hcout, bind, Option.bind, pure], RegOK.mkAgg hrout⟩
    | void | label | metadata | ptr _ _ | named _ | func _ _ =>
      simp [hres] at h

theorem sanswer_ok {env : Nat → Nat} (G : Good env V bF ans) (L : Layout) {ty : Ty} {b b' : B}
    {x : SV} (h : sanswer L ty b = some (b', x)) :
    b.le b' ∧ (b'.le bF → ∃ v, answer L ty ans b.vars.size = some (v, b'.vars.size) ∧ RegOK V x v) :=
  sanswerF_ok G L answerFuel ty b b' x h

/-- A known operand is the concrete one. -/
theorem fetch_conc {s : SThread} {o : Opnd} {u : Val} (h : sfetch s.regs o = .conc u)
    {regs : Array Val} (hr : RegsOK V s.regs regs) : fetch regs o = u := by
  have := hr.fetch o; rw [h] at this; simpa [RegOK] using this

/-! ## Lane-level simulation (`LaneOK`, `sVecBin`, `sVecUn`) -/

/-- One lane operation `lo` from formula `b0` is matched by concrete result `cf : R Val`. -/
def LaneOK (E : Env) (tgt : Target) (ins : PI) (V : Nat → PBV) (bF b0 : B) (cf : R Val) :
    LaneOut → Prop
  | .ok b' sv => b0.le b' ∧ b'.vars = b0.vars ∧ (b'.le bF → ∃ v, cf = .ok v ∧ RegOK V sv v)
  | .fault b' f => b0.le b' ∧ b'.vars = b0.vars ∧ (b'.le bF → cf = .error f)
  | .hit b' c => b0.le b' ∧ b'.vars = b0.vars ∧
      (b'.le bF → holds V c → ∃ f, cf = .error f ∧ tgt.hit E (.fault f ins.line) = true)
  | .stop _ => True

private def LaneMono (b0 : B) : LaneOut → Prop
  | .ok b' _ | .fault b' _ | .hit b' _ => b0.le b' ∧ b'.vars = b0.vars
  | .stop _ => True

private theorem LaneOK.mono {E : Env} {tgt : Target} {ins : PI} {V : Nat → PBV} {bF b0 : B}
    {cf : R Val} {lo : LaneOut} (h : LaneOK E tgt ins V bF b0 cf lo) : LaneMono b0 lo := by
  cases lo with
  | ok _ _ => exact ⟨h.1, h.2.1⟩
  | fault _ _ => exact ⟨h.1, h.2.1⟩
  | hit _ _ => exact ⟨h.1, h.2.1⟩
  | stop _ => trivial

theorem finishLane_ok {hP : PrivOK ops E.layout} {s : SThread} {m : σ} {b0 : B} {lo : LaneOut}
    (hmono : LaneMono b0 lo)
    (h : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
      ∃ cf : R Val,
        step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
        LaneOK E tgt (insAt p s.fn s.pc) V bF b0 cf lo) :
    StepOK ops p E tgt ans fa V bF hP s m b0 (finishLane E tgt (insAt p s.fn s.pc) s m lo) := by
  cases lo with
  | ok b' sv =>
    exact sput_ok hmono.1 hmono.2 fun hle regs st cm hr hst hm => by
      obtain ⟨cf, hstep, _, _, hres⟩ := h regs st cm hr hst hm
      obtain ⟨v, hcf, hrv⟩ := hres hle
      exact ⟨v, hrv, by rw [hstep, hcf]⟩
  | fault b' f =>
    exact sfault_ok hmono.1 fun hle regs st cm hr hst hm => by
      obtain ⟨cf, hstep, _, _, hres⟩ := h regs st cm hr hst hm
      rw [hstep, hres hle]; rfl
  | hit b' c =>
    refine ⟨hmono.1, fun hle hc regs st cm hr hst hm => ?_⟩
    obtain ⟨cf, hstep, _, _, hres⟩ := h regs st cm hr hst hm
    obtain ⟨f, hcf, hhit⟩ := hres hle hc
    rw [hcf] at hstep
    rw [cstep_stop hstep]
    simp [react, hhit]
  | stop why => trivial

private theorem array_mapM_ok_at {α β : Type} (xs : Array α) (f : α → R β) (acc : Array β)
    (hsz : acc.size = xs.size)
    (hall : ∀ j (hj1 : j < xs.size) (hj2 : j < acc.size), f xs[j] = .ok acc[j]) :
    xs.mapM f = .ok acc := by
  have hlist : ∀ (l : List α) (a : List β), l.length = a.length →
      (∀ j (h1 : j < l.length) (h2 : j < a.length), f l[j] = .ok a[j]) →
      l.mapM f = .ok a := by
    intro l
    induction l with
    | nil => intro a h _; cases a with | nil => rfl | cons _ _ => simp at h
    | cons x l ih =>
      intro a h ha
      cases a with
      | nil => simp at h
      | cons y a =>
        have hx := ha 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at hx
        have ht := ih a (by simpa using h) (fun j h1 h2 => ha (j + 1) (by simpa using h1) (by simpa using h2))
        rw [List.mapM_cons, hx, ht]; rfl
  cases xs with | mk l =>
  cases acc with | mk a =>
  rw [List.mapM_toArray, hlist l a (by simpa using hsz.symm) (fun j h1 h2 => hall j h1 h2)]
  rfl

private theorem array_mapM_err_at {α β : Type} (xs : Array α) (f : α → R β) (i : Nat)
    (hi : i < xs.size) (e : Fault)
    (hpre : ∀ j (hj : j < i), ∃ v, f (xs[j]'(by omega)) = .ok v)
    (herr : f xs[i] = .error e) :
    xs.mapM f = .error e := by
  have hlist : ∀ (l : List α) (i : Nat) (hi : i < l.length),
      (∀ j (hj : j < i), ∃ v, f (l[j]'(by omega)) = .ok v) →
      f l[i] = .error e →
      l.mapM f = .error e := by
    intro l
    induction l with
    | nil => intro _ hi; cases hi
    | cons x l ih =>
      intro i hi hp he
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at he
        rw [List.mapM_cons, he]; rfl
      | succ i =>
        obtain ⟨v, hv⟩ := hp 0 (by omega)
        simp only [List.getElem_cons_zero] at hv
        have ht := ih i (by simpa using hi)
          (fun j hj => hp (j + 1) (by omega)) (by simpa using he)
        rw [List.mapM_cons, hv, ht]; rfl
  cases xs with | mk l =>
  rw [List.mapM_toArray, hlist l i hi hpre herr]
  rfl

private theorem sVecUn_ok {ins : PI} (f : B → SV → LaneOut) (cf : Val → R Val)
    {b : B} {xs : Array SV} {cvs : Array Val} (hr : RegsOK V xs cvs)
    (hf : ∀ b i (h1 : i < xs.size) (h2 : i < cvs.size),
      LaneOK E tgt ins V bF b (cf cvs[i]) (f b xs[i])) :
    LaneOK E tgt ins V bF b (.vec <$> cvs.mapM cf) (sVecUn f b xs) := by
  have hgo : ∀ rem i b0 acc, rem = xs.size - i → (hi : i ≤ xs.size) → acc.size = i →
      (b0.le bF → ∃ cacc : Array Val, RegsOK V acc cacc ∧
        ∀ j (hj1 : j < i) (hj2 : j < cacc.size), cf (cvs[j]'(by have := hr.1; omega)) = .ok cacc[j]) →
      LaneOK E tgt ins V bF b0 (.vec <$> cvs.mapM cf) (sVecUn.go f xs i b0 acc) := by
    intro rem
    induction rem with
    | zero =>
      intro i b0 acc hrem hi hsz hpre
      have heq : i = xs.size := by omega
      unfold sVecUn.go
      have hnlt : ¬ i < xs.size := by omega
      simp only [hnlt, ↓reduceDIte]
      refine ⟨B.le_refl _, rfl, fun hleF => ?_⟩
      obtain ⟨cacc, hca, hcf⟩ := hpre hleF
      have hc : cvs.mapM cf = .ok cacc :=
        array_mapM_ok_at cvs cf cacc (by rw [← hca.1, hsz, heq, hr.1])
          (fun j hj1 hj2 => hcf j (by have := hr.1; omega) hj2)
      exact ⟨.vec cacc, by rw [hc]; rfl, RegOK.mkVec hca⟩
    | succ rem ih =>
      intro i b0 acc hrem hi hsz hpre
      have hlt : i < xs.size := by omega
      have hlt' : i < cvs.size := hr.1 ▸ hlt
      unfold sVecUn.go
      simp only [hlt, ↓reduceDIte]
      have hl := hf b0 i hlt hlt'
      cases hfi : f b0 xs[i] with
      | stop why => trivial
      | fault b1 flt =>
        rw [hfi] at hl
        obtain ⟨hle1, hv1, hres1⟩ := hl
        refine ⟨hle1, hv1, fun hleF => ?_⟩
        obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
        have herr := array_mapM_err_at cvs cf i hlt' flt
          (fun j hj => ⟨cacc[j]'(by rw [← hca.1, hsz]; exact hj), hcf j hj _⟩) (hres1 hleF)
        rw [herr]; rfl
      | hit b1 c =>
        rw [hfi] at hl
        obtain ⟨hle1, hv1, hres1⟩ := hl
        refine ⟨hle1, hv1, fun hleF hc => ?_⟩
        obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
        obtain ⟨flt, hflt, hhit⟩ := hres1 hleF hc
        have herr := array_mapM_err_at cvs cf i hlt' flt
          (fun j hj => ⟨cacc[j]'(by rw [← hca.1, hsz]; exact hj), hcf j hj _⟩) hflt
        exact ⟨flt, by rw [herr]; rfl, hhit⟩
      | ok b1 v1 =>
        rw [hfi] at hl
        obtain ⟨hle1, hv1, hres1⟩ := hl
        have hnext := ih (i + 1) b1 (acc.push v1) (by omega) (by omega) (by simp [hsz]) (fun hleF => by
          obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
          obtain ⟨cv1, hcv1, hrv1⟩ := hres1 hleF
          refine ⟨cacc.push cv1, regsOK_push hca hrv1, fun j hj1 hj2 => ?_⟩
          by_cases hj : j < i
          · have hj' : j < cacc.size := by rw [← hca.1, hsz]; exact hj
            rw [Array.getElem_push_lt hj']
            exact hcf j hj hj'
          · have hje : j = i := by omega
            subst hje
            have hcsz : cacc.size = j := hca.1.symm.trans hsz
            simp only [Array.getElem_push, hcsz, Nat.lt_irrefl, ↓reduceDIte]
            exact hcv1)
        dsimp only
        cases hres : sVecUn.go f xs (i + 1) b1 (acc.push v1) with
        | stop _ => simp [LaneOK]
        | ok b2 sv =>
          rw [hres] at hnext
          simp only [LaneOK] at hnext ⊢
          exact ⟨B.le_trans hle1 hnext.1, hnext.2.1.trans hv1, hnext.2.2⟩
        | fault b2 flt =>
          rw [hres] at hnext
          simp only [LaneOK] at hnext ⊢
          exact ⟨B.le_trans hle1 hnext.1, hnext.2.1.trans hv1, hnext.2.2⟩
        | hit b2 c =>
          rw [hres] at hnext
          simp only [LaneOK] at hnext ⊢
          exact ⟨B.le_trans hle1 hnext.1, hnext.2.1.trans hv1, hnext.2.2⟩
  exact hgo xs.size 0 b #[] (by omega) (Nat.zero_le _) rfl
    (fun _ => ⟨#[], ⟨rfl, fun _ h => by cases h⟩, fun _ h => by cases h⟩)

private theorem sVecBin_ok {ins : PI} (f : B → SV → SV → LaneOut) (cf : Val → Val → R Val)
    {b : B} {xs ys : Array SV} {cvs dvs : Array Val}
    (hrx : RegsOK V xs cvs) (hry : RegsOK V ys dvs)
    (hf : ∀ b i (h1 : i < xs.size) (h2 : i < ys.size) (h1' : i < cvs.size) (h2' : i < dvs.size),
      LaneOK E tgt ins V bF b (cf cvs[i] dvs[i]) (f b xs[i] ys[i])) :
    LaneOK E tgt ins V bF b (lift2 cf (.vec cvs) (.vec dvs)) (sVecBin f b xs ys) := by
  unfold sVecBin
  by_cases hsz : xs.size = ys.size
  · have hszc : cvs.size = dvs.size := hrx.1.symm.trans (hsz.trans hry.1)
    have hneq : (xs.size != ys.size) = false := by simp [hsz]
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    have hlift : lift2 cf (.vec cvs) (.vec dvs) = .vec <$> (cvs.zip dvs).mapM (fun ab => cf ab.1 ab.2) := by
      simp [lift2, hszc]
    rw [hlift]
    have hzipSz : (cvs.zip dvs).size = xs.size := by simp [Array.size_zip, ← hrx.1, ← hry.1, hsz]
    have hgo : ∀ rem i b0 acc, rem = xs.size - i → (hi : i ≤ xs.size) → acc.size = i →
        (b0.le bF → ∃ cacc : Array Val, RegsOK V acc cacc ∧
          ∀ j (hj1 : j < i) (hj2 : j < cacc.size),
            cf (cvs[j]'(by have := hrx.1; omega)) (dvs[j]'(by have := hry.1; omega)) = .ok cacc[j]) →
        LaneOK E tgt ins V bF b0 (.vec <$> (cvs.zip dvs).mapM fun ab => cf ab.1 ab.2)
          (sVecBin.go f xs ys i b0 acc) := by
      intro rem
      induction rem with
      | zero =>
        intro i b0 acc hrem hi hszA hpre
        have heq : i = xs.size := by omega
        unfold sVecBin.go
        have hnlt : ¬ i < xs.size := by omega
        simp only [hnlt, ↓reduceDIte]
        refine ⟨B.le_refl _, rfl, fun hleF => ?_⟩
        obtain ⟨cacc, hca, hcf⟩ := hpre hleF
        have hc : (cvs.zip dvs).mapM (fun ab => cf ab.1 ab.2) = .ok cacc :=
          array_mapM_ok_at (cvs.zip dvs) (fun ab => cf ab.1 ab.2) cacc
            (by rw [← hca.1, hszA, heq, hzipSz])
            (fun j hj1 hj2 => by
              simp only [Array.getElem_zip]
              exact hcf j (by omega) hj2)
        exact ⟨.vec cacc, by rw [hc]; rfl, RegOK.mkVec hca⟩
      | succ rem ih =>
        intro i b0 acc hrem hi hszA hpre
        have hlt1 : i < xs.size := by omega
        have hlt2 : i < ys.size := by omega
        have hlt1' : i < cvs.size := hrx.1 ▸ hlt1
        have hlt2' : i < dvs.size := hry.1 ▸ hlt2
        unfold sVecBin.go
        simp only [hlt1, hlt2, ↓reduceDIte]
        have hl := hf b0 i hlt1 hlt2 hlt1' hlt2'
        cases hfi : f b0 xs[i] ys[i] with
        | stop why => trivial
        | fault b1 flt =>
          rw [hfi] at hl
          obtain ⟨hle1, hv1, hres1⟩ := hl
          refine ⟨hle1, hv1, fun hleF => ?_⟩
          obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
          have herr := array_mapM_err_at (cvs.zip dvs) (fun ab => cf ab.1 ab.2) i (by omega) flt
            (fun j hj => ⟨cacc[j]'(by rw [← hca.1, hszA]; exact hj), by
              simp only [Array.getElem_zip]; exact hcf j hj _⟩)
            (by simp only [Array.getElem_zip]; exact hres1 hleF)
          rw [herr]; rfl
        | hit b1 c =>
          rw [hfi] at hl
          obtain ⟨hle1, hv1, hres1⟩ := hl
          refine ⟨hle1, hv1, fun hleF hc => ?_⟩
          obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
          obtain ⟨flt, hflt, hhit⟩ := hres1 hleF hc
          have herr := array_mapM_err_at (cvs.zip dvs) (fun ab => cf ab.1 ab.2) i (by omega) flt
            (fun j hj => ⟨cacc[j]'(by rw [← hca.1, hszA]; exact hj), by
              simp only [Array.getElem_zip]; exact hcf j hj _⟩)
            (by simp only [Array.getElem_zip]; exact hflt)
          exact ⟨flt, by rw [herr]; rfl, hhit⟩
        | ok b1 v1 =>
          rw [hfi] at hl
          obtain ⟨hle1, hv1, hres1⟩ := hl
          have hnext := ih (i + 1) b1 (acc.push v1) (by omega) (by omega) (by simp [hszA]) (fun hleF => by
            obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
            obtain ⟨cv1, hcv1, hrv1⟩ := hres1 hleF
            refine ⟨cacc.push cv1, regsOK_push hca hrv1, fun j hj1 hj2 => ?_⟩
            by_cases hj : j < i
            · have hj' : j < cacc.size := by rw [← hca.1, hszA]; exact hj
              rw [Array.getElem_push_lt hj']
              exact hcf j hj hj'
            · have hje : j = i := by omega
              subst hje
              have hcsz : cacc.size = j := hca.1.symm.trans hszA
              simp only [Array.getElem_push, hcsz, Nat.lt_irrefl, ↓reduceDIte]
              exact hcv1)
          dsimp only
          cases hres : sVecBin.go f xs ys (i + 1) b1 (acc.push v1) with
          | stop _ => simp [LaneOK]
          | ok b2 sv =>
            rw [hres] at hnext
            simp only [LaneOK] at hnext ⊢
            exact ⟨B.le_trans hle1 hnext.1, hnext.2.1.trans hv1, hnext.2.2⟩
          | fault b2 flt =>
            rw [hres] at hnext
            simp only [LaneOK] at hnext ⊢
            exact ⟨B.le_trans hle1 hnext.1, hnext.2.1.trans hv1, hnext.2.2⟩
          | hit b2 c =>
            rw [hres] at hnext
            simp only [LaneOK] at hnext ⊢
            exact ⟨B.le_trans hle1 hnext.1, hnext.2.1.trans hv1, hnext.2.2⟩
    exact hgo xs.size 0 b #[] (by omega) (Nat.zero_le _) rfl
      (fun _ => ⟨#[], ⟨rfl, fun _ h => by cases h⟩, fun _ h => by cases h⟩)
  · have hneq : (xs.size != ys.size) = true := by simp [hsz]
    simp only [hneq, ↓reduceIte]; trivial

/-! ## Integer arithmetic, shifts, division (`sibin`) -/

theorem intMinArg_val (get : Nat → PBV) (w : Nat) : (intMinArg w).val get w = BitVec.intMin w := by
  apply BitVec.eq_of_toNat_eq
  simp [intMinArg, Arg.val, BitVec.intMin, BitVec.toNat_twoPow]

theorem onesArg_val (get : Nat → PBV) (w : Nat) : (onesArg w).val get w = BitVec.allOnes w := by
  rw [allOnes_eq_ofNat]; rfl

theorem smtSDiv_ne {w : Nat} (x y : BitVec w) (hy : y ≠ 0) : x.smtSDiv y = x.sdiv y := by
  unfold BitVec.smtSDiv BitVec.sdiv BitVec.smtUDiv
  cases x.msb <;> cases y.msb <;> simp <;> intro h <;> exact absurd h hy

private theorem not_holds_false {env : Nat → Nat} (G : Good env V bF ans) {b : B} {a : Arg}
    (h : ((b.node { op := .not, w := 1, a }).1.assume (b.node { op := .not, w := 1, a }).2).le bF) :
    (a.val V 1).getLsbD 0 = false := by
  have hnc := G.assumed h
  rw [G.holds_node (B.le_of_assume h)] at hnc
  simp only [Node.sem, BitVec.getLsbD_not] at hnc
  cases hb : (a.val V 1).getLsbD 0
  · rfl
  · rw [hb] at hnc; cases hnc

private theorem checked_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (w : Nat) (xa ya : Arg) (o : Symb.Op) (nsw nuw : Bool) (ps pu : Bool)
    (mkS mkU : B → B × Arg)
    (hS : ∀ b0, b0.le (mkS b0).1 ∧ (mkS b0).1.vars = b0.vars ∧
      ((mkS b0).1.le bF → ((mkS b0).2.val V 1).getLsbD 0 = ps))
    (hU : ∀ b0, b0.le (mkU b0).1 ∧ (mkU b0).1.vars = b0.vars ∧
      ((mkU b0).1.le bF → ((mkU b0).2.val V 1).getLsbD 0 = pu))
    (res : BitVec w)
    (hsem : ∀ k, ({ op := o, w, a := xa, b := ya } : Node).sem k env V = res) :
    LaneOK E tgt ins V bF b
      (.ok (if nsw && ps || nuw && pu then .poison (.int w) else .int w (u64 res)))
      (match b.flagOvf nsw nuw mkS mkU with
        | none => let (b', r) := b.node { op := o, w, a := xa, b := ya }; .ok b' (.int w r)
        | some (b1, ov) =>
          if b1.bit ov then .ok (b1.assume ov) (.conc (.poison (.int w)))
          else
            let (b2, nov) := b1.node { op := .not, w := 1, a := ov }
            let (b3, r) := (b2.assume nov).node { op := o, w, a := xa, b := ya }
            .ok b3 (.int w r)) := by
  have hfl := B.flagOvf_ok G b nsw nuw ps pu mkS mkU hS hU
  cases hfo : b.flagOvf nsw nuw mkS mkU with
  | none =>
    rw [hfo] at hfl
    obtain ⟨hns, hnu⟩ := hfl
    refine ⟨B.le_node _ _, rfl, fun hle => ⟨.int w (u64 res), by simp [hns, hnu], ?_⟩⟩
    simp only [RegOK]; rw [G.val_at' (n := { op := o, w, a := xa, b := ya }) hle w, hsem]; simp
  | some bo =>
    obtain ⟨b1, ov⟩ := bo
    rw [hfo] at hfl
    obtain ⟨hle1, hv1, hov⟩ := hfl
    dsimp only
    by_cases hbit : b1.bit ov = true
    · simp only [hbit, ↓reduceIte]
      refine ⟨B.le_trans hle1 (B.le_assume _ _), by simpa using hv1, fun hle => ?_⟩
      have h1 := G.assumed hle
      simp only [holds, hov (B.le_of_assume hle)] at h1
      exact ⟨.poison (.int w), by simp [h1], RegOK.mkConc _⟩
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      refine ⟨B.le_trans hle1 (B.le_trans (B.le_node _ _) (B.le_trans (B.le_assume _ _) (B.le_node _ _))),
        by simpa using hv1, fun hle => ?_⟩
      have h0 := not_holds_false G (B.le_of_node hle)
      rw [hov (B.le_of_node (B.le_of_assume (B.le_of_node hle)))] at h0
      refine ⟨.int w (u64 res), by simp [h0], ?_⟩
      simp only [RegOK, G.val hle, hsem]

private theorem sibinShift_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : BinOp) (fl : Flags) {w : Nat} (xa ya : Arg)
    (hop : op = .shl ∨ op = .lshr ∨ op = .ashr) :
    LaneOK E tgt ins V bF b
      ((binSpec op (Concrete.intFlags fl) (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w))
      (let f := Concrete.intFlags fl
       let (b, c) := b.node { op := .ult, w := 1, aw := w, a := ya, b := .imm w }
       if !b.bit c then
         let (b, nc) := b.node { op := .not, w := 1, a := c }
         .ok (b.assume nc) (.conc (.poison (.int w)))
       else
       let b := b.assume c
       let (b, r) := b.node
         { op := match op with | .shl => .shl | .lshr => .lshr | _ => .ashr, w, a := xa, b := ya }
       let ov? : Option (B × Arg) := match op with
         | .shl =>
           b.flagOvf f.nsw f.nuw
             (fun b =>
               let (b, bk) := b.node { op := .ashr, w, a := r, b := ya }
               let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
               b.node { op := .not, w := 1, a := eq })
             (fun b =>
               let (b, bk) := b.node { op := .lshr, w, a := r, b := ya }
               let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
               b.node { op := .not, w := 1, a := eq })
         | .lshr | .ashr =>
           if f.exact then
             let (b, ls) := b.node { op := .lshr, w, a := xa, b := ya }
             let (b, bk) := b.node { op := .shl, w, a := ls, b := ya }
             let (b, eq) := b.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
             some (b.node { op := .not, w := 1, a := eq })
           else none
         | _ => none
       match ov? with
       | none => .ok b (.int w r)
       | some (b, ov) =>
         if b.bit ov then .ok (b.assume ov) (.conc (.poison (.int w)))
         else
           let (b, nov) := b.node { op := .not, w := 1, a := ov }
           .ok (b.assume nov) (.int w r)) := by
  dsimp only
  generalize Concrete.intFlags fl = f
  cases hc : b.node { op := .ult, w := 1, aw := w, a := ya, b := .imm w } with | mk b1 c =>
  obtain ⟨hle1, hv1⟩ := B.le_node_eq hc
  have hcVal : ∀ (hle : b1.le bF), (c.val V 1).getLsbD 0 = decide ((ya.val V w).toNat < w) := by
    intro hle
    rw [G.val_node hc hle 1]
    simp only [Node.sem, BitVec.setWidth_eq, Arg.val_imm, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt Nat.lt_two_pow_self]
    cases decide ((ya.val V w).toNat < w) <;> rfl
  by_cases hbit : (!b1.bit c) = true
  · simp only [hbit, ↓reduceIte]
    refine ⟨B.le_trans hle1 (B.le_trans (B.le_node _ _) (B.le_assume _ _)), by simpa using hv1, fun hle => ?_⟩
    have h0 := not_holds_false G hle
    rw [hcVal (B.le_of_node (B.le_of_assume hle))] at h0
    have hge : w ≤ (ya.val V w).toNat := by simp at h0; omega
    rcases hop with rfl | rfl | rfl <;>
      exact ⟨.poison (.int w), by simp [binSpec, IntSpec.lift2, IntSpec.shl, IntSpec.lshr, IntSpec.ashr, hge]; rfl, RegOK.mkConc _⟩
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    have hle2 : b1.le (b1.assume c) := B.le_assume _ _
    cases hrn : (b1.assume c).node
        { op := match op with | .shl => .shl | .lshr => .lshr | _ => .ashr, w, a := xa, b := ya } with | mk b2 r =>
    obtain ⟨hle3, hv3'⟩ := B.le_node_eq hrn
    have hv3 : b2.vars = b.vars := by simpa [B.assume, hv1] using hv3'
    have hltOf : ∀ (hle : b2.le bF), ¬ w ≤ (ya.val V w).toNat := by
      intro hle
      have ha := G.assumed (B.le_trans hle3 hle)
      simp only [holds, hcVal (B.le_trans (B.le_trans hle2 hle3) hle)] at ha
      simp at ha; omega
    have hrVal : ∀ (hle : b2.le bF), r.val V w =
        match op with
        | .shl => xa.val V w <<< ya.val V w
        | .lshr => xa.val V w >>> ya.val V w
        | _ => (xa.val V w).sshiftRight (ya.val V w).toNat := by
      intro hle
      rw [G.val_node hrn hle w]
      rcases hop with rfl | rfl | rfl <;> simp [Node.sem, BitVec.sshiftRight']
    have hfinish : ∀ (opB : Bool) (ov? : Option (B × Arg)),
        (match ov? with
          | none => opB = false
          | some (b3, ov) => b2.le b3 ∧ b3.vars = b2.vars ∧
              (b3.le bF → (ov.val V 1).getLsbD 0 = opB)) →
        LaneOK E tgt ins V bF b
          (.ok (if w ≤ (ya.val V w).toNat then .poison (.int w)
                else if opB then .poison (.int w)
                else .int w (u64 (match op with
                  | .shl => xa.val V w <<< ya.val V w
                  | .lshr => xa.val V w >>> ya.val V w
                  | _ => (xa.val V w).sshiftRight (ya.val V w).toNat))))
          (match ov? with
            | none => .ok b2 (.int w r)
            | some (b3, ov) =>
              if b3.bit ov then .ok (b3.assume ov) (.conc (.poison (.int w)))
              else
                let (b4, nov) := b3.node { op := .not, w := 1, a := ov }
                .ok (b4.assume nov) (.int w r)) := by
      intro opB ov? hov
      cases ov? with
      | none =>
        refine ⟨B.le_trans hle1 (B.le_trans hle2 hle3), hv3, fun hle => ?_⟩
        have hlt := hltOf hle
        exact ⟨.int w (u64 (match op with
          | .shl => xa.val V w <<< ya.val V w
          | .lshr => xa.val V w >>> ya.val V w
          | _ => (xa.val V w).sshiftRight (ya.val V w).toNat)), by simp [hlt, hov],
          by simp only [RegOK, hrVal hle]; rcases hop with rfl | rfl | rfl <;> rfl⟩
      | some bo =>
        obtain ⟨b3, ov⟩ := bo
        obtain ⟨hle4, hv4, hovVal⟩ := hov
        by_cases hbo : b3.bit ov = true
        · simp only [hbo, ↓reduceIte]
          refine ⟨B.le_trans hle1 (B.le_trans hle2 (B.le_trans hle3 (B.le_trans hle4 (B.le_assume _ _)))),
            by simpa [hv4] using hv3, fun hle => ?_⟩
          have hlt := hltOf (B.le_trans hle4 (B.le_of_assume hle))
          have h1 := G.assumed hle
          simp only [holds, hovVal (B.le_of_assume hle)] at h1
          exact ⟨.poison (.int w), by simp [hlt, h1], RegOK.mkConc _⟩
        · simp only [hbo, Bool.false_eq_true, ↓reduceIte]
          refine ⟨B.le_trans hle1 (B.le_trans hle2 (B.le_trans hle3 (B.le_trans hle4
              (B.le_trans (B.le_node _ _) (B.le_assume _ _))))),
            by simpa [hv4] using hv3, fun hle => ?_⟩
          have hle3' := B.le_of_node (B.le_of_assume hle)
          have hlt := hltOf (B.le_trans hle4 hle3')
          have h0 := not_holds_false G hle
          rw [hovVal hle3'] at h0
          exact ⟨.int w (u64 (match op with
            | .shl => xa.val V w <<< ya.val V w
            | .lshr => xa.val V w >>> ya.val V w
            | _ => (xa.val V w).sshiftRight (ya.val V w).toNat)), by simp [hlt, h0],
            by simp only [RegOK, hrVal (B.le_trans hle4 hle3')]; rcases hop with rfl | rfl | rfl <;> rfl⟩
    rcases hop with rfl | rfl | rfl
    · have hmkS : ∀ b0, b2.le b0 →
          let mk := fun b0 : B =>
            let (b0, bk) := b0.node { op := .ashr, w, a := r, b := ya }
            let (b0, eq) := b0.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
            b0.node { op := .not, w := 1, a := eq }
          b0.le (mk b0).1 ∧ (mk b0).1.vars = b0.vars ∧
            ((mk b0).1.le bF → ((mk b0).2.val V 1).getLsbD 0 =
              (((xa.val V w <<< ya.val V w).sshiftRight (ya.val V w).toNat) != xa.val V w)) := by
        intro b0 hb0
        dsimp only
        cases h1 : b0.node { op := .ashr, w, a := r, b := ya } with | mk bn1 bk =>
        dsimp only
        cases h2 : bn1.node { op := .eq, w := 1, aw := w, a := bk, b := xa } with | mk bn2 eq =>
        dsimp only
        cases h3 : bn2.node { op := .not, w := 1, a := eq } with | mk bn3 ov =>
        obtain ⟨hl1, hv1'⟩ := B.le_node_eq h1
        obtain ⟨hl2, hv2'⟩ := B.le_node_eq h2
        obtain ⟨hl3, hv3''⟩ := B.le_node_eq h3
        refine ⟨B.le_trans hl1 (B.le_trans hl2 hl3), by rw [hv3'', hv2', hv1'], fun hle => ?_⟩
        have hr' := hrVal (B.le_trans hb0 (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hle))))
        rw [G.val_node h3 hle 1]
        simp only [Node.sem, G.val_node h2 (B.le_trans hl3 hle) 1,
          G.val_node h1 (B.le_trans hl2 (B.le_trans hl3 hle)) w, BitVec.setWidth_eq,
          BitVec.sshiftRight', hr']
        rw [show ∀ b : Bool, (~~~BitVec.ofBool b).getLsbD 0 = !b by decide]; rfl
      have hmkU : ∀ b0, b2.le b0 →
          let mk := fun b0 : B =>
            let (b0, bk) := b0.node { op := .lshr, w, a := r, b := ya }
            let (b0, eq) := b0.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
            b0.node { op := .not, w := 1, a := eq }
          b0.le (mk b0).1 ∧ (mk b0).1.vars = b0.vars ∧
            ((mk b0).1.le bF → ((mk b0).2.val V 1).getLsbD 0 =
              (((xa.val V w <<< ya.val V w) >>> ya.val V w) != xa.val V w)) := by
        intro b0 hb0
        dsimp only
        cases h1 : b0.node { op := .lshr, w, a := r, b := ya } with | mk bn1 bk =>
        dsimp only
        cases h2 : bn1.node { op := .eq, w := 1, aw := w, a := bk, b := xa } with | mk bn2 eq =>
        dsimp only
        cases h3 : bn2.node { op := .not, w := 1, a := eq } with | mk bn3 ov =>
        obtain ⟨hl1, hv1'⟩ := B.le_node_eq h1
        obtain ⟨hl2, hv2'⟩ := B.le_node_eq h2
        obtain ⟨hl3, hv3''⟩ := B.le_node_eq h3
        refine ⟨B.le_trans hl1 (B.le_trans hl2 hl3), by rw [hv3'', hv2', hv1'], fun hle => ?_⟩
        have hr' := hrVal (B.le_trans hb0 (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hle))))
        rw [G.val_node h3 hle 1]
        simp only [Node.sem, G.val_node h2 (B.le_trans hl3 hle) 1,
          G.val_node h1 (B.le_trans hl2 (B.le_trans hl3 hle)) w, BitVec.setWidth_eq, hr']
        rw [show ∀ b : Bool, (~~~BitVec.ofBool b).getLsbD 0 = !b by decide]; rfl
      have hfl : match b2.flagOvf f.nsw f.nuw
          (fun b0 => let (b0, bk) := b0.node { op := .ashr, w, a := r, b := ya }
                     let (b0, eq) := b0.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
                     b0.node { op := .not, w := 1, a := eq })
          (fun b0 => let (b0, bk) := b0.node { op := .lshr, w, a := r, b := ya }
                     let (b0, eq) := b0.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
                     b0.node { op := .not, w := 1, a := eq }) with
        | none => (f.nsw && (((xa.val V w <<< ya.val V w).sshiftRight (ya.val V w).toNat) != xa.val V w) ||
                   f.nuw && (((xa.val V w <<< ya.val V w) >>> ya.val V w) != xa.val V w)) = false
        | some (b3, ov) => b2.le b3 ∧ b3.vars = b2.vars ∧
            (b3.le bF → (ov.val V 1).getLsbD 0 =
              (f.nsw && (((xa.val V w <<< ya.val V w).sshiftRight (ya.val V w).toNat) != xa.val V w) ||
               f.nuw && (((xa.val V w <<< ya.val V w) >>> ya.val V w) != xa.val V w))) := by
        cases f.nsw <;> cases f.nuw <;> simp only [B.flagOvf]
        · rfl
        · obtain ⟨h1, h2, h3⟩ := hmkU b2 (B.le_refl _)
          exact ⟨h1, h2, fun hle => by simpa using h3 hle⟩
        · obtain ⟨h1, h2, h3⟩ := hmkS b2 (B.le_refl _)
          exact ⟨h1, h2, fun hle => by simpa using h3 hle⟩
        · obtain ⟨h1s, h2s, h3s⟩ := hmkS b2 (B.le_refl _)
          obtain ⟨h1u, h2u, h3u⟩ := hmkU _ h1s
          refine ⟨B.le_trans h1s (B.le_trans h1u (B.le_node _ _)), by rw [B.node_vars, h2u, h2s], fun hle => ?_⟩
          have hleU := B.le_of_node hle
          have hleS := B.le_trans h1u hleU
          rw [G.val_at hle 1]
          simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_or, h3s hleS, h3u hleU, Bool.true_and]
      have hspec : (binSpec .shl f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w) =
          .ok (if w ≤ (ya.val V w).toNat then .poison (.int w)
               else if f.nsw && ((xa.val V w <<< ya.val V w).sshiftRight (ya.val V w).toNat != xa.val V w) ||
                       f.nuw && ((xa.val V w <<< ya.val V w) >>> ya.val V w != xa.val V w)
               then .poison (.int w) else .int w (u64 (xa.val V w <<< ya.val V w))) := by
        simp [binSpec, IntSpec.lift2, IntSpec.shl]; split <;> (try rfl); split <;> rfl
      rw [hspec]; exact hfinish _ _ hfl
    · have hfl : match (if f.exact then
          let (b0, ls) := b2.node { op := .lshr, w, a := xa, b := ya }
          let (b0, bk) := b0.node { op := .shl, w, a := ls, b := ya }
          let (b0, eq) := b0.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
          some (b0.node { op := .not, w := 1, a := eq })
        else none) with
        | none => (f.exact && (((xa.val V w >>> ya.val V w) <<< ya.val V w) != xa.val V w)) = false
        | some (b3, ov) => b2.le b3 ∧ b3.vars = b2.vars ∧
            (b3.le bF → (ov.val V 1).getLsbD 0 =
              (f.exact && (((xa.val V w >>> ya.val V w) <<< ya.val V w) != xa.val V w))) := by
        cases f.exact
        · rfl
        · simp only [↓reduceIte]
          cases h1 : b2.node { op := .lshr, w, a := xa, b := ya } with | mk bn1 ls =>
          dsimp only
          cases h2 : bn1.node { op := .shl, w, a := ls, b := ya } with | mk bn2 bk =>
          dsimp only
          cases h3 : bn2.node { op := .eq, w := 1, aw := w, a := bk, b := xa } with | mk bn3 eq =>
          dsimp only
          cases h4 : bn3.node { op := .not, w := 1, a := eq } with | mk bn4 ov =>
          obtain ⟨hl1, hv1'⟩ := B.le_node_eq h1; obtain ⟨hl2, hv2'⟩ := B.le_node_eq h2
          obtain ⟨hl3, hv3''⟩ := B.le_node_eq h3; obtain ⟨hl4, hv4'⟩ := B.le_node_eq h4
          refine ⟨B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hl4)),
            by rw [hv4', hv3'', hv2', hv1'], fun hle => ?_⟩
          rw [G.val_node h4 hle 1]
          simp only [Node.sem, G.val_node h3 (B.le_trans hl4 hle) 1,
            G.val_node h2 (B.le_trans hl3 (B.le_trans hl4 hle)) w,
            G.val_node h1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 hle))) w, BitVec.setWidth_eq]
          rw [show ∀ b : Bool, (~~~BitVec.ofBool b).getLsbD 0 = !b by decide]; rfl
      have hspec : (binSpec .lshr f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w) =
          .ok (if w ≤ (ya.val V w).toNat then .poison (.int w)
               else if f.exact && ((xa.val V w >>> ya.val V w) <<< ya.val V w != xa.val V w)
               then .poison (.int w) else .int w (u64 (xa.val V w >>> ya.val V w))) := by
        simp [binSpec, IntSpec.lift2, IntSpec.lshr]; split <;> (try rfl); split <;> rfl
      rw [hspec]; exact hfinish _ _ hfl
    · have hfl : match (if f.exact then
          let (b0, ls) := b2.node { op := .lshr, w, a := xa, b := ya }
          let (b0, bk) := b0.node { op := .shl, w, a := ls, b := ya }
          let (b0, eq) := b0.node { op := .eq, w := 1, aw := w, a := bk, b := xa }
          some (b0.node { op := .not, w := 1, a := eq })
        else none) with
        | none => (f.exact && (((xa.val V w >>> ya.val V w) <<< ya.val V w) != xa.val V w)) = false
        | some (b3, ov) => b2.le b3 ∧ b3.vars = b2.vars ∧
            (b3.le bF → (ov.val V 1).getLsbD 0 =
              (f.exact && (((xa.val V w >>> ya.val V w) <<< ya.val V w) != xa.val V w))) := by
        cases f.exact
        · rfl
        · simp only [↓reduceIte]
          cases h1 : b2.node { op := .lshr, w, a := xa, b := ya } with | mk bn1 ls =>
          dsimp only
          cases h2 : bn1.node { op := .shl, w, a := ls, b := ya } with | mk bn2 bk =>
          dsimp only
          cases h3 : bn2.node { op := .eq, w := 1, aw := w, a := bk, b := xa } with | mk bn3 eq =>
          dsimp only
          cases h4 : bn3.node { op := .not, w := 1, a := eq } with | mk bn4 ov =>
          obtain ⟨hl1, hv1'⟩ := B.le_node_eq h1; obtain ⟨hl2, hv2'⟩ := B.le_node_eq h2
          obtain ⟨hl3, hv3''⟩ := B.le_node_eq h3; obtain ⟨hl4, hv4'⟩ := B.le_node_eq h4
          refine ⟨B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hl4)),
            by rw [hv4', hv3'', hv2', hv1'], fun hle => ?_⟩
          rw [G.val_node h4 hle 1]
          simp only [Node.sem, G.val_node h3 (B.le_trans hl4 hle) 1,
            G.val_node h2 (B.le_trans hl3 (B.le_trans hl4 hle)) w,
            G.val_node h1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 hle))) w, BitVec.setWidth_eq]
          rw [show ∀ b : Bool, (~~~BitVec.ofBool b).getLsbD 0 = !b by decide]; rfl
      have hspec : (binSpec .ashr f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w) =
          .ok (if w ≤ (ya.val V w).toNat then .poison (.int w)
               else if f.exact && ((xa.val V w >>> ya.val V w) <<< ya.val V w != xa.val V w)
               then .poison (.int w) else .int w (u64 ((xa.val V w).sshiftRight (ya.val V w).toNat))) := by
        simp [binSpec, IntSpec.lift2, IntSpec.ashr]; split <;> (try rfl); split <;> rfl
      rw [hspec]; exact hfinish _ _ hfl

private theorem sibinDiv_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : BinOp) (fl : Flags) {w : Nat} (hw : 0 < w ∧ w ≤ 64) (xa ya : Arg)
    (hop : op = .udiv ∨ op = .urem ∨ op = .sdiv ∨ op = .srem) :
    LaneOK E tgt ins V bF b
      ((binSpec op (Concrete.intFlags fl) (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w))
      (let f := Concrete.intFlags fl
       let (b, z) := b.node { op := .eq, w := 1, aw := w, a := ya, b := .imm 0 }
       let (b, c) := match op with
         | .sdiv | .srem =>
           let (b, x1) := b.node { op := .eq, w := 1, aw := w, a := xa, b := intMinArg w }
           let (b, y1) := b.node { op := .eq, w := 1, aw := w, a := ya, b := onesArg w }
           let (b, ov) := b.node { op := .and, w := 1, a := x1, b := y1 }
           b.node { op := .or, w := 1, a := z, b := ov }
         | _ => (b, z)
       if b.bit c then
         if tgt.kind == .div && tgt.line == ins.line then .hit b c else .stop "division fault"
       else
       let (b, nc) := b.node { op := .not, w := 1, a := c }
       let b := b.assume nc
       let ex? : Option (B × Arg) := match op with
         | .udiv => if f.exact then
             let (b, rem) := b.node { op := .urem, w, a := xa, b := ya }
             let (b, rz) := b.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 }
             some (b.node { op := .not, w := 1, a := rz })
           else none
         | .sdiv => if f.exact then
             let (b, rem) := b.node { op := .srem, w, a := xa, b := ya }
             let (b, rz) := b.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 }
             some (b.node { op := .not, w := 1, a := rz })
           else none
         | _ => none
       match ex? with
       | some (b, ov) =>
         if b.bit ov then .ok (b.assume ov) (.conc (.poison (.int w)))
         else
           let (b, nov) := b.node { op := .not, w := 1, a := ov }
           let (b, r) := (b.assume nov).node
             { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
               w, a := xa, b := ya }
           .ok b (.int w r)
       | none =>
         let (b, r) := b.node
           { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
             w, a := xa, b := ya }
         .ok b (.int w r)) := by
  dsimp only
  generalize Concrete.intFlags fl = f
  cases hz : b.node { op := .eq, w := 1, aw := w, a := ya, b := .imm 0 } with | mk b1 z =>
  obtain ⟨hle1, hv1⟩ := B.le_node_eq hz
  have hzVal : ∀ (hle : b1.le bF), (z.val V 1).getLsbD 0 = (ya.val V w == 0#w) := by
    intro hle
    rw [G.val_node hz hle 1]
    simp only [Node.sem, BitVec.setWidth_eq, Arg.val_imm]
    cases (ya.val V w == 0#w) <;> rfl
  have hdivF : ∀ (b2 : B) (c : Arg) (hb2 : b1.le b2) (hv2 : b2.vars = b1.vars)
      (hcVal : ∀ (hle : b2.le bF), (c.val V 1).getLsbD 0 =
        match op with
        | .sdiv | .srem => (ya.val V w == 0#w) || ((xa.val V w == BitVec.intMin w) && (ya.val V w == BitVec.allOnes w))
        | _ => (ya.val V w == 0#w)),
      LaneOK E tgt ins V bF b
        ((binSpec op f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w))
        (if b2.bit c then
          if tgt.kind == .div && tgt.line == ins.line then .hit b2 c else .stop "division fault"
        else
          let (b3, nc) := b2.node { op := .not, w := 1, a := c }
          let b3 := b3.assume nc
          let ex? : Option (B × Arg) := match op with
            | .udiv => if f.exact then
                let (b3, rem) := b3.node { op := .urem, w, a := xa, b := ya }
                let (b3, rz) := b3.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 }
                some (b3.node { op := .not, w := 1, a := rz })
              else none
            | .sdiv => if f.exact then
                let (b3, rem) := b3.node { op := .srem, w, a := xa, b := ya }
                let (b3, rz) := b3.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 }
                some (b3.node { op := .not, w := 1, a := rz })
              else none
            | _ => none
          match ex? with
          | some (b4, ov) =>
            if b4.bit ov then .ok (b4.assume ov) (.conc (.poison (.int w)))
            else
              let (b5, nov) := b4.node { op := .not, w := 1, a := ov }
              let (b6, r) := (b5.assume nov).node
                { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
                  w, a := xa, b := ya }
              .ok b6 (.int w r)
          | none =>
            let (b4, r) := b3.node
              { op := match op with | .udiv => .udiv | .urem => .urem | .sdiv => .sdiv | _ => .srem,
                w, a := xa, b := ya }
            .ok b4 (.int w r)) := by
    intro b2 c hb2 hv2 hcVal
    by_cases hbit : b2.bit c = true
    · simp only [hbit, ↓reduceIte]
      by_cases hk : (tgt.kind == .div && tgt.line == ins.line) = true
      · simp only [hk, ↓reduceIte]
        refine ⟨B.le_trans hle1 hb2, hv2.trans hv1, fun hle hc => ?_⟩
        simp only [holds, hcVal hle] at hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        rcases hop with rfl | rfl | rfl | rfl
        · have hy : ya.val V w = 0#w := by simpa using hc
          exact ⟨.divByZero, by simp [binSpec, IntSpec.liftDiv, IntSpec.udiv, hy]; rfl,
            by simp [Target.hit, kindOf, hk.1, hk.2]⟩
        · have hy : ya.val V w = 0#w := by simpa using hc
          exact ⟨.divByZero, by simp [binSpec, IntSpec.liftDiv, IntSpec.urem, hy]; rfl,
            by simp [Target.hit, kindOf, hk.1, hk.2]⟩
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with hy | ⟨hx, hy⟩
          · exact ⟨.divByZero, by simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hy]; rfl,
              by simp [Target.hit, kindOf, hk.1, hk.2]⟩
          · exact ⟨.divOverflow, by
              simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hx, hy,
                Nat.pos_iff_ne_zero.mp hw.1]; rfl,
              by simp [Target.hit, kindOf, hk.1, hk.2]⟩
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with hy | ⟨hx, hy⟩
          · exact ⟨.divByZero, by simp [binSpec, IntSpec.liftDiv, IntSpec.srem, hy]; rfl,
              by simp [Target.hit, kindOf, hk.1, hk.2]⟩
          · exact ⟨.divOverflow, by
              simp [binSpec, IntSpec.liftDiv, IntSpec.srem, hx, hy,
                Nat.pos_iff_ne_zero.mp hw.1]; rfl,
              by simp [Target.hit, kindOf, hk.1, hk.2]⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; trivial
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      let b3 := (b2.node { op := .not, w := 1, a := c }).1.assume (b2.node { op := .not, w := 1, a := c }).2
      have hle3 : b2.le b3 := B.le_trans (B.le_node _ _) (B.le_assume _ _)
      have hv3 : b3.vars = b.vars := by simp [b3, hv2, hv1]
      have hsafe : ∀ (hle : b3.le bF), ya.val V w ≠ 0#w ∧
          (op = .sdiv ∨ op = .srem → ¬ (xa.val V w = BitVec.intMin w ∧ ya.val V w = BitVec.allOnes w)) := by
        intro hle
        have h0 := not_holds_false G hle
        rw [hcVal (B.le_of_node (B.le_of_assume hle))] at h0
        rcases hop with rfl | rfl | rfl | rfl
        · exact ⟨by simpa using h0, fun h => by rcases h with h | h <;> cases h⟩
        · exact ⟨by simpa using h0, fun h => by rcases h with h | h <;> cases h⟩
        · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h0
          exact ⟨h0.1, fun _ ⟨hx, hy⟩ => by rcases h0.2 with h1 | h2; exact h1 hx; exact h2 hy⟩
        · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h0
          exact ⟨h0.1, fun _ ⟨hx, hy⟩ => by rcases h0.2 with h1 | h2; exact h1 hx; exact h2 hy⟩
      rcases hop with rfl | rfl | rfl | rfl
      · cases hex : f.exact
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_node _ _))),
            by rw [B.node_vars]; exact hv3, fun hle => ?_⟩
          have hy := (hsafe (B.le_of_node hle)).1
          exact ⟨.int w (u64 (xa.val V w / ya.val V w)),
            by simp [binSpec, IntSpec.liftDiv, IntSpec.udiv, hy, hex]; rfl,
            by simp [RegOK, G.val hle, Node.sem, BitVec.smtUDiv, hy]⟩
        · simp only [↓reduceIte]
          cases h1 : b3.node { op := .urem, w, a := xa, b := ya } with | mk bn1 rem =>
          dsimp only
          cases h2 : bn1.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 } with | mk bn2 rz =>
          dsimp only
          cases h3 : bn2.node { op := .not, w := 1, a := rz } with | mk bn3 ov =>
          obtain ⟨hl1, hv1'⟩ := B.le_node_eq h1; obtain ⟨hl2, hv2'⟩ := B.le_node_eq h2
          obtain ⟨hl3, hv3'⟩ := B.le_node_eq h3
          have hovVal : ∀ (hle : bn3.le bF), (ov.val V 1).getLsbD 0 = (xa.val V w % ya.val V w != 0#w) := by
            intro hle
            rw [G.val_node h3 hle 1]
            simp only [Node.sem, G.val_node h2 (B.le_trans hl3 hle) 1,
              G.val_node h1 (B.le_trans hl2 (B.le_trans hl3 hle)) w, BitVec.setWidth_eq, Arg.val_imm]
            change (~~~BitVec.ofBool (xa.val V w % ya.val V w == 0#w)).getLsbD 0 = _
            cases hbb : (xa.val V w % ya.val V w == 0#w) <;> simp [bne, hbb]
          dsimp only
          by_cases hbo : bn3.bit ov = true
          · simp only [hbo, ↓reduceIte]
            refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_assume _ _)))))),
              by rw [B.assume_vars, hv3', hv2', hv1', hv3], fun hle => ?_⟩
            have hy := (hsafe (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_of_assume hle))))).1
            have h1' := G.assumed hle
            simp only [holds, hovVal (B.le_of_assume hle)] at h1'
            exact ⟨.poison (.int w), by simp [binSpec, IntSpec.liftDiv, IntSpec.udiv, hy, hex, h1']; rfl, RegOK.mkConc _⟩
          · simp only [hbo, Bool.false_eq_true, ↓reduceIte]
            refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3
                (B.le_trans (B.le_node _ _) (B.le_trans (B.le_assume _ _) (B.le_node _ _)))))))),
              by rw [B.node_vars, B.assume_vars, B.node_vars, hv3', hv2', hv1', hv3], fun hle => ?_⟩
            have hle3' := B.le_of_node (B.le_of_assume (B.le_of_node hle))
            have hy := (hsafe (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hle3')))).1
            have h0 := not_holds_false G (B.le_of_node hle)
            rw [hovVal hle3'] at h0
            exact ⟨.int w (u64 (xa.val V w / ya.val V w)),
              by simp [binSpec, IntSpec.liftDiv, IntSpec.udiv, hy, hex, h0]; rfl,
              by simp [RegOK, G.val hle, Node.sem, BitVec.smtUDiv, hy]⟩
      · refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_node _ _))),
          by rw [B.node_vars]; exact hv3, fun hle => ?_⟩
        have hy := (hsafe (B.le_of_node hle)).1
        exact ⟨.int w (u64 (xa.val V w % ya.val V w)),
          by simp [binSpec, IntSpec.liftDiv, IntSpec.urem, hy]; rfl,
          by simp only [RegOK]; rw [G.val hle]; rfl⟩
      · cases hex : f.exact
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_node _ _))),
            by rw [B.node_vars]; exact hv3, fun hle => ?_⟩
          have hs := hsafe (B.le_of_node hle)
          exact ⟨.int w (u64 ((xa.val V w).sdiv (ya.val V w))),
            by simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hs.1, hs.2 (.inl rfl), hex]; rfl,
            by simp [RegOK, G.val hle, Node.sem, smtSDiv_ne _ _ hs.1]⟩
        · simp only [↓reduceIte]
          cases h1 : b3.node { op := .srem, w, a := xa, b := ya } with | mk bn1 rem =>
          dsimp only
          cases h2 : bn1.node { op := .eq, w := 1, aw := w, a := rem, b := .imm 0 } with | mk bn2 rz =>
          dsimp only
          cases h3 : bn2.node { op := .not, w := 1, a := rz } with | mk bn3 ov =>
          obtain ⟨hl1, hv1'⟩ := B.le_node_eq h1; obtain ⟨hl2, hv2'⟩ := B.le_node_eq h2
          obtain ⟨hl3, hv3'⟩ := B.le_node_eq h3
          have hovVal : ∀ (hle : bn3.le bF), (ov.val V 1).getLsbD 0 = ((xa.val V w).srem (ya.val V w) != 0#w) := by
            intro hle
            rw [G.val_node h3 hle 1]
            simp only [Node.sem, G.val_node h2 (B.le_trans hl3 hle) 1,
              G.val_node h1 (B.le_trans hl2 (B.le_trans hl3 hle)) w, BitVec.setWidth_eq, Arg.val_imm]
            cases hbb : ((xa.val V w).srem (ya.val V w) == 0#w) <;> simp [bne, hbb]
          dsimp only
          by_cases hbo : bn3.bit ov = true
          · simp only [hbo, ↓reduceIte]
            refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_assume _ _)))))),
              by rw [B.assume_vars, hv3', hv2', hv1', hv3], fun hle => ?_⟩
            have hs := hsafe (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_of_assume hle))))
            have h1' := G.assumed hle
            simp only [holds, hovVal (B.le_of_assume hle)] at h1'
            exact ⟨.poison (.int w), by simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hs.1, hs.2 (.inl rfl), hex, h1']; rfl, RegOK.mkConc _⟩
          · simp only [hbo, Bool.false_eq_true, ↓reduceIte]
            refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3
                (B.le_trans (B.le_node _ _) (B.le_trans (B.le_assume _ _) (B.le_node _ _)))))))),
              by rw [B.node_vars, B.assume_vars, B.node_vars, hv3', hv2', hv1', hv3], fun hle => ?_⟩
            have hle3' := B.le_of_node (B.le_of_assume (B.le_of_node hle))
            have hs := hsafe (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hle3')))
            have h0 := not_holds_false G (B.le_of_node hle)
            rw [hovVal hle3'] at h0
            exact ⟨.int w (u64 ((xa.val V w).sdiv (ya.val V w))),
              by simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, hs.1, hs.2 (.inl rfl), hex, h0]; rfl,
              by simp [RegOK, G.val hle, Node.sem, smtSDiv_ne _ _ hs.1]⟩
      · refine ⟨B.le_trans hle1 (B.le_trans hb2 (B.le_trans hle3 (B.le_node _ _))),
          by rw [B.node_vars]; exact hv3, fun hle => ?_⟩
        have hs := hsafe (B.le_of_node hle)
        exact ⟨.int w (u64 ((xa.val V w).srem (ya.val V w))),
          by simp [binSpec, IntSpec.liftDiv, IntSpec.srem, hs.1, hs.2 (.inr rfl)]; rfl,
          by simp [RegOK, G.val hle, Node.sem]⟩
  rcases hop with rfl | rfl | rfl | rfl
  · exact hdivF b1 z (B.le_refl _) rfl hzVal
  · exact hdivF b1 z (B.le_refl _) rfl hzVal
  · cases hx1 : b1.node { op := .eq, w := 1, aw := w, a := xa, b := intMinArg w } with | mk bn1 x1 =>
    cases hy1 : bn1.node { op := .eq, w := 1, aw := w, a := ya, b := onesArg w } with | mk bn2 y1 =>
    cases hov : bn2.node { op := .and, w := 1, a := x1, b := y1 } with | mk bn3 ov =>
    cases hc : bn3.node { op := .or, w := 1, a := z, b := ov } with | mk bn4 c =>
    obtain ⟨hl1, hv1'⟩ := B.le_node_eq hx1; obtain ⟨hl2, hv2'⟩ := B.le_node_eq hy1
    obtain ⟨hl3, hv3'⟩ := B.le_node_eq hov; obtain ⟨hl4, hv4'⟩ := B.le_node_eq hc
    exact hdivF bn4 c (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hl4)))
      (by rw [hv4', hv3', hv2', hv1']) (fun hle => by
        have hz' := hzVal (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 hle))))
        rw [G.val_node hc hle 1]
        simp only [Node.sem, G.val_node hov (B.le_trans hl4 hle) 1,
          G.val_node hy1 (B.le_trans hl3 (B.le_trans hl4 hle)) 1,
          G.val_node hx1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 hle))) 1,
          BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, hz', intMinArg_val, onesArg_val]
        cases (xa.val V w == BitVec.intMin w) <;> cases (ya.val V w == BitVec.allOnes w) <;> rfl)
  · cases hx1 : b1.node { op := .eq, w := 1, aw := w, a := xa, b := intMinArg w } with | mk bn1 x1 =>
    cases hy1 : bn1.node { op := .eq, w := 1, aw := w, a := ya, b := onesArg w } with | mk bn2 y1 =>
    cases hov : bn2.node { op := .and, w := 1, a := x1, b := y1 } with | mk bn3 ov =>
    cases hc : bn3.node { op := .or, w := 1, a := z, b := ov } with | mk bn4 c =>
    obtain ⟨hl1, hv1'⟩ := B.le_node_eq hx1; obtain ⟨hl2, hv2'⟩ := B.le_node_eq hy1
    obtain ⟨hl3, hv3'⟩ := B.le_node_eq hov; obtain ⟨hl4, hv4'⟩ := B.le_node_eq hc
    exact hdivF bn4 c (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 hl4)))
      (by rw [hv4', hv3', hv2', hv1']) (fun hle => by
        have hz' := hzVal (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 hle))))
        rw [G.val_node hc hle 1]
        simp only [Node.sem, G.val_node hov (B.le_trans hl4 hle) 1,
          G.val_node hy1 (B.le_trans hl3 (B.le_trans hl4 hle)) 1,
          G.val_node hx1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 hle))) 1,
          BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, hz', intMinArg_val, onesArg_val]
        cases (xa.val V w == BitVec.intMin w) <;> cases (ya.val V w == BitVec.allOnes w) <;> rfl)

theorem sibinWLane_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : BinOp) (fl : Flags) {w : Nat} (hw : 0 < w ∧ w ≤ 64) (xa ya : Arg) :
    LaneOK E tgt ins V bF b
      ((binSpec op (Concrete.intFlags fl) (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w))
      (sibinWLane tgt ins.line b op fl w xa ya) := by
  unfold sibinWLane
  cases op with
  | add =>
    generalize Concrete.intFlags fl = f
    have h := checked_ok (E := E) (tgt := tgt) G ins b w xa ya .add f.nsw f.nuw
      ((xa.val V w).saddOverflow (ya.val V w)) ((xa.val V w).uaddOverflow (ya.val V w))
      (fun b0 => b0.saddOvf w xa ya) (fun b0 => b0.uaddOvf w xa ya)
      (fun b0 => B.saddOvf_ok G b0 hw.1 xa ya) (fun b0 => B.uaddOvf_ok G b0 w xa ya)
      (xa.val V w + ya.val V w) (fun _ => rfl)
    have hsp : (binSpec .add f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w) =
        .ok (if f.nsw && (xa.val V w).saddOverflow (ya.val V w) ||
                f.nuw && (xa.val V w).uaddOverflow (ya.val V w)
             then .poison (.int w) else .int w (u64 (xa.val V w + ya.val V w))) := by
      simp [binSpec, IntSpec.lift2, IntSpec.add]; split <;> rfl
    rwa [hsp]
  | sub =>
    generalize Concrete.intFlags fl = f
    have h := checked_ok (E := E) (tgt := tgt) G ins b w xa ya .sub f.nsw f.nuw
      ((xa.val V w).ssubOverflow (ya.val V w)) ((xa.val V w).usubOverflow (ya.val V w))
      (fun b0 => b0.ssubOvf w xa ya) (fun b0 => b0.usubOvf w xa ya)
      (fun b0 => B.ssubOvf_ok G b0 hw.1 xa ya) (fun b0 => B.usubOvf_ok G b0 w xa ya)
      (xa.val V w - ya.val V w) (fun _ => rfl)
    have hsp : (binSpec .sub f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w) =
        .ok (if f.nsw && (xa.val V w).ssubOverflow (ya.val V w) ||
                f.nuw && (xa.val V w).usubOverflow (ya.val V w)
             then .poison (.int w) else .int w (u64 (xa.val V w - ya.val V w))) := by
      simp [binSpec, IntSpec.lift2, IntSpec.sub]; split <;> rfl
    rwa [hsp]
  | mul =>
    generalize Concrete.intFlags fl = f
    have h := checked_ok (E := E) (tgt := tgt) G ins b w xa ya .mul f.nsw f.nuw
      ((xa.val V w).smulOverflow (ya.val V w)) ((xa.val V w).umulOverflow (ya.val V w))
      (fun b0 => b0.smulOvf w xa ya) (fun b0 => b0.umulOvf w xa ya)
      (fun b0 => B.smulOvf_ok G b0 hw.1 xa ya) (fun b0 => B.umulOvf_ok G b0 w xa ya)
      (xa.val V w * ya.val V w) (fun _ => rfl)
    have hsp : (binSpec .mul f (.value (xa.val V w)) (.value (ya.val V w))).map (ofW w) =
        .ok (if f.nsw && (xa.val V w).smulOverflow (ya.val V w) ||
                f.nuw && (xa.val V w).umulOverflow (ya.val V w)
             then .poison (.int w) else .int w (u64 (xa.val V w * ya.val V w))) := by
      simp [binSpec, IntSpec.lift2, IntSpec.mul]; split <;> rfl
    rwa [hsp]
  | and =>
    refine ⟨B.le_node _ _, rfl, fun hle => ⟨.int w (u64 (xa.val V w &&& ya.val V w)),
      by simp [binSpec, IntSpec.lift2, IntSpec.and]; rfl,
      by simp only [RegOK]; rw [G.val_at' (n := { op := .and, w, a := xa, b := ya }) hle w]; simp [Node.sem]⟩⟩
  | or =>
    refine ⟨B.le_node _ _, rfl, fun hle => ⟨.int w (u64 (xa.val V w ||| ya.val V w)),
      by simp [binSpec, IntSpec.lift2, IntSpec.or]; rfl,
      by simp only [RegOK]; rw [G.val_at' (n := { op := .or, w, a := xa, b := ya }) hle w]; simp [Node.sem]⟩⟩
  | xor =>
    refine ⟨B.le_node _ _, rfl, fun hle => ⟨.int w (u64 (xa.val V w ^^^ ya.val V w)),
      by simp [binSpec, IntSpec.lift2, IntSpec.xor]; rfl,
      by simp only [RegOK]; rw [G.val_at' (n := { op := .xor, w, a := xa, b := ya }) hle w]; simp [Node.sem]⟩⟩
  | shl => exact sibinShift_ok G ins b .shl fl xa ya (.inl rfl)
  | lshr => exact sibinShift_ok G ins b .lshr fl xa ya (.inr (.inl rfl))
  | ashr => exact sibinShift_ok G ins b .ashr fl xa ya (.inr (.inr rfl))
  | udiv => exact sibinDiv_ok G ins b .udiv fl hw xa ya (.inl rfl)
  | urem => exact sibinDiv_ok G ins b .urem fl hw xa ya (.inr (.inl rfl))
  | sdiv => exact sibinDiv_ok G ins b .sdiv fl hw xa ya (.inr (.inr (.inl rfl)))
  | srem => exact sibinDiv_ok G ins b .srem fl hw xa ya (.inr (.inr (.inr rfl)))
  | fadd | fsub | fmul | fdiv | frem => trivial

private theorem unset_false_of_hasUndef_false {sv : SV} (h : sv.hasUndef = false) :
    sv.unset = false := by
  cases sv with
  | conc u =>
    cases u with
    | undef _ => simp [SV.hasUndef, valHasUndef] at h
    | _ => rfl
  | _ => rfl

private theorem asVec_hasUndef_false {sv : SV} {es : Array SV}
    (hav : sv.asVec = some es) (hu : sv.hasUndef = false) {i : Nat} (hi : i < es.size) :
    es[i].hasUndef = false := by
  cases sv with
  | vec es0 =>
    simp only [SV.asVec, Option.some.injEq] at hav; subst hav
    simp only [SV.hasUndef] at hu
    cases h : es0[i].hasUndef
    · rfl
    · exfalso
      have : (es0.attach.any fun ⟨e, _⟩ => e.hasUndef) = true := by
        rw [Array.any_eq_true]; exact ⟨i, by simpa using hi, by simp [h]⟩
      rw [this] at hu; cases hu
  | conc u =>
    cases u with
    | vec vs =>
      simp only [SV.asVec, Option.some.injEq] at hav; subst hav
      simp only [SV.hasUndef, valHasUndef] at hu
      simp only [Array.getElem_map, SV.hasUndef]
      have hiv : i < vs.size := by simpa using hi
      cases h : valHasUndef vs[i]
      · rfl
      · exfalso
        have : (vs.attach.any fun ⟨e, _⟩ => valHasUndef e) = true := by
          rw [Array.any_eq_true]; exact ⟨i, by simpa using hiv, by simp [h]⟩
        rw [this] at hu; cases hu
    | _ => simp [SV.asVec] at hav
  | _ => simp [SV.asVec] at hav

private theorem asVec_none_not_vec {sv : SV} {v : Val} (h : RegOK V sv v)
    (hnone : sv.asVec = none) : ∀ vs, v ≠ .vec vs := by
  intro vs heq
  cases sv with
  | conc u => simp [RegOK] at h; rw [heq] at h; subst h; simp [SV.asVec] at hnone
  | vec _ => simp [SV.asVec] at hnone
  | agg _ => simp only [RegOK] at h; obtain ⟨_, h', _⟩ := h; rw [heq] at h'; cases h'
  | int _ _ => simp [RegOK] at h; rw [heq] at h; cases h
  | flt _ => simp only [RegOK] at h; obtain ⟨_, h'⟩ := h; rw [heq] at h'; cases h'
  | ptr _ _ _ _ => simp [RegOK] at h; rw [heq] at h; cases h

private theorem regOK_asVec {sv : SV} {v : Val} {es : Array SV}
    (h : RegOK V sv v) (hav : sv.asVec = some es) :
    ∃ vs, v = .vec vs ∧ RegsOK V es vs := by
  cases sv with
  | vec es0 =>
    simp only [SV.asVec, Option.some.injEq] at hav; subst hav
    simp only [RegOK] at h; obtain ⟨vs, rfl, hsz, hall⟩ := h
    exact ⟨vs, rfl, hsz, hall⟩
  | conc u =>
    simp only [RegOK] at h; subst h
    cases v with
    | vec vs =>
      simp only [SV.asVec, Option.some.injEq] at hav; subst hav
      exact ⟨vs, rfl, RegsOK.conc⟩
    | _ => simp [SV.asVec] at hav
  | _ => simp [SV.asVec] at hav

private theorem regOK_asAgg {sv : SV} {v : Val} {es : Array SV}
    (h : RegOK V sv v) (haa : sv.asAgg = some es) :
    ∃ vs, v = .agg vs ∧ RegsOK V es vs := by
  cases sv with
  | agg es0 =>
    simp only [SV.asAgg, Option.some.injEq] at haa; subst haa
    simp only [RegOK] at h; obtain ⟨vs, rfl, hsz, hall⟩ := h
    exact ⟨vs, rfl, hsz, hall⟩
  | conc u =>
    simp only [RegOK] at h; subst h
    cases v with
    | agg vs =>
      simp only [SV.asAgg, Option.some.injEq] at haa; subst haa
      exact ⟨vs, rfl, RegsOK.conc⟩
    | _ => simp [SV.asAgg] at haa
  | _ => simp [SV.asAgg] at haa

private theorem asAgg_none_not_agg {sv : SV} {v : Val} (h : RegOK V sv v)
    (hnone : sv.asAgg = none) : ∀ vs, v ≠ .agg vs := by
  intro vs heq
  cases sv with
  | conc u => simp [RegOK] at h; rw [heq] at h; subst h; simp [SV.asAgg] at hnone
  | agg _ => simp [SV.asAgg] at hnone
  | vec _ => simp only [RegOK] at h; obtain ⟨_, h', _⟩ := h; rw [heq] at h'; cases h'
  | int _ _ => simp [RegOK] at h; rw [heq] at h; cases h
  | flt _ => simp only [RegOK] at h; obtain ⟨_, h'⟩ := h; rw [heq] at h'; cases h'
  | ptr _ _ _ _ => simp [RegOK] at h; rw [heq] at h; cases h

theorem sibinLane_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : BinOp) (fl : Flags) (lane : Ty) {sx sy : SV} {vx vy : Val}
    (hx : RegOK V sx vx) (hy : RegOK V sy vy)
    (hux : sx.hasUndef = false) (huy : sy.hasUndef = false) :
    LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy)
      (sibinLane tgt ins.line b op fl lane sx sy) := by
  unfold sibinLane
  have h1 : sx.unset = false := unset_false_of_hasUndef_false hux
  have h2 : sy.unset = false := unset_false_of_hasUndef_false huy
  simp only [h1, h2, hux, huy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hpy : ∀ t, RegOK V (.conc (.poison t)) vy →
      LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy)
        (if Eval.isDiv op then .fault b (.poisonUse "divisor") else .ok b (.conc (.poison lane))) := by
    intro t h; simp only [RegOK] at h; subst h
    by_cases hd : Eval.isDiv op = true
    · simp only [hd, ↓reduceIte]
      refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
      cases vx <;> (simp [ibinLane, hd]; try rfl)
    · have hdF : Eval.isDiv op = false := by cases h : Eval.isDiv op <;> simp_all
      simp only [hdF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, ?_, RegOK.mkConc _⟩⟩
      cases vx <;> (simp [ibinLane, hdF]; try rfl)
  have hpx_zero : ∀ t, RegOK V (.conc (.poison t)) vx →
      ((∃ w, vy = .int w 0) ∨ (∃ w, vy = .wide w 0 0)) →
      LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy)
        (if Eval.isDiv op then .fault b .divByZero else .ok b (.conc (.poison lane))) := by
    intro t h hz; simp only [RegOK] at h; subst h
    by_cases hd : Eval.isDiv op = true
    · simp only [hd, ↓reduceIte]
      refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
      rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> (simp [ibinLane, hd]; rfl)
    · have hdF : Eval.isDiv op = false := by cases h' : Eval.isDiv op <;> simp_all
      simp only [hdF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, ?_, RegOK.mkConc _⟩⟩
      rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> (simp [ibinLane, hdF]; rfl)
  have hpx_int : ∀ t, RegOK V (.conc (.poison t)) vx →
      LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy)
        (if Eval.isDiv op then .stop "symbolic divisor with poison dividend"
         else .ok b (.conc (.poison lane))) := by
    intro t h; simp only [RegOK] at h; subst h
    by_cases hd : Eval.isDiv op = true
    · simp only [hd, ↓reduceIte]; trivial
    · have hdF : Eval.isDiv op = false := by cases h' : Eval.isDiv op <;> simp_all
      simp only [hdF, Bool.false_eq_true, ↓reduceIte]
      have hvu : valHasUndef vy = false := hy.valHasUndef ▸ huy
      refine ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, ?_, RegOK.mkConc _⟩⟩
      unfold ibinLane; dsimp only
      split
      · simp [hdF]; rfl
      · simp [hdF]; rfl
      · simp [hdF]; rfl
      · simp [hdF]; rfl
      · rfl
      · simp_all
  have hpx : ∀ t, RegOK V (.conc (.poison t)) vx →
      (∀ t', sy ≠ .conc (.poison t')) →
      (∀ w, sy ≠ .conc (.int w 0)) →
      (∀ w, sy ≠ .conc (.wide w 0 0)) →
      (∀ w a, sy ≠ .int w a) →
      LaneOK E tgt ins V bF b (ibinLane ops op fl lane vx vy) (.ok b (.conc (.poison lane))) := by
    intro t h hny hnz1 hnz2 hnint; simp only [RegOK] at h; subst h
    have hvu : valHasUndef vy = false := hy.valHasUndef ▸ huy
    have hny_p : ∀ ty, vy ≠ .poison ty := by
      intro ty heq
      cases sy with
      | conc u => simp only [RegOK] at hy; rw [heq] at hy; exact hny ty (by rw [hy])
      | int w a => exact hnint w a rfl
      | flt _ => simp only [RegOK] at hy; obtain ⟨_, h'⟩ := hy; rw [heq] at h'; cases h'
      | ptr _ _ _ _ => simp only [RegOK] at hy; rw [heq] at hy; cases hy
      | vec _ => simp only [RegOK] at hy; obtain ⟨_, h', _⟩ := hy; rw [heq] at h'; cases h'
      | agg _ => simp only [RegOK] at hy; obtain ⟨_, h', _⟩ := hy; rw [heq] at h'; cases h'
    have hny_u : ∀ ty, vy ≠ .undef ty := fun ty heq => by rw [heq] at hvu; simp [valHasUndef] at hvu
    have hny_i0 : ∀ w, vy ≠ .int w 0 := by
      intro w heq
      cases sy with
      | conc u => simp only [RegOK] at hy; rw [heq] at hy; exact hnz1 w (by rw [hy])
      | int w' a => exact hnint w' a rfl
      | flt _ => simp only [RegOK] at hy; obtain ⟨_, h'⟩ := hy; rw [heq] at h'; cases h'
      | ptr _ _ _ _ => simp only [RegOK] at hy; rw [heq] at hy; cases hy
      | vec _ => simp only [RegOK] at hy; obtain ⟨_, h', _⟩ := hy; rw [heq] at h'; cases h'
      | agg _ => simp only [RegOK] at hy; obtain ⟨_, h', _⟩ := hy; rw [heq] at h'; cases h'
    have hny_w0 : ∀ w, vy ≠ .wide w 0 0 := by
      intro w heq
      cases sy with
      | conc u => simp only [RegOK] at hy; rw [heq] at hy; exact hnz2 w (by rw [hy])
      | int w' a => exact hnint w' a rfl
      | flt _ => simp only [RegOK] at hy; obtain ⟨_, h'⟩ := hy; rw [heq] at h'; cases h'
      | ptr _ _ _ _ => simp only [RegOK] at hy; rw [heq] at hy; cases hy
      | vec _ => simp only [RegOK] at hy; obtain ⟨_, h', _⟩ := hy; rw [heq] at h'; cases h'
      | agg _ => simp only [RegOK] at hy; obtain ⟨_, h', _⟩ := hy; rw [heq] at h'; cases h'
    refine ⟨B.le_refl _, rfl, fun _ => ⟨.poison lane, ?_, RegOK.mkConc _⟩⟩
    unfold ibinLane; dsimp only
    split
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · rfl
    · simp_all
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
      dsimp only
      split
      · trivial
      · rename_i hw
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        cases hxa : intArg w sx with
        | none => trivial
        | some xa =>
          cases hya : intArg w sy with
          | none => trivial
          | some ya =>
            have hvx := intArg_ok hxa hx
            have hvy := intArg_ok hya hy
            rw [hvx, hvy]; simp only [ibinLane, choose]
            rw [hI.bin op fl lane w _ _ hw.1 hw.2]
            exact sibinWLane_ok G ins b op fl hw xa ya
  split
  · exact hpy _ hy
  · exact hpx_zero _ hx (.inl ⟨_, by simpa [RegOK] using hy⟩)
  · exact hpx_zero _ hx (.inr ⟨_, by simpa [RegOK] using hy⟩)
  · exact hpx_int _ hx
  · exact hpx _ hx (by simp_all) (by simp_all) (by simp_all) (by simp_all)
  · exact hgen

private theorem step_ibin_eq (s : SThread) (regs : Array Val) (st : List Frame) (cm : σ)
    {op : BinOp} {fl : Flags} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .ibin op fl lane a c)
    (hun : isUnset (fetch regs a) = false ∧ isUnset (fetch regs c) = false)
    (hud : Eval.hasUndef (fetch regs a) = false ∧ Eval.hasUndef (fetch regs c) = false) :
    step ops p nh (s.th regs st) cm () =
      cput s regs st (insAt p s.fn s.pc) cm
        (lift2 (ibinLane ops op fl lane) (fetch regs a) (fetch regs c)) 0 := by
  rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
  simp only [pvK]
  cases ha : fetch regs a <;> cases hc : fetch regs c
  case int.int => simp [lift2, ibinLane, choose]
  all_goals rw [ha, hc] at hun hud; simp [hun.1, hun.2, hud.1, hud.2, undefNote]

private theorem regOK_inhabited (V : Nat → PBV) : ∀ sv : SV, ∃ v : Val, RegOK V sv v
  | .conc u => ⟨u, RegOK.mkConc u⟩
  | .int w a => ⟨.int w (u64 (a.val V w)), by simp [RegOK]⟩
  | .flt k => ⟨.flt k 0, RegOK.mkFlt 0⟩
  | .ptr as alloc baseOff off => ⟨.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩, by simp [RegOK]⟩
  | .vec es =>
    have hsub : ∀ i (hi : i < es.size), ∃ v, RegOK V es[i] v := fun i hi => by
      have : sizeOf es[i] < sizeOf (SV.vec es) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); simp; omega
      exact regOK_inhabited V es[i]
    ⟨.vec (Array.ofFn fun i : Fin es.size => Classical.choose (hsub i.1 i.2)),
      RegOK.mkVec ⟨by simp, fun i h1 _ => by simp only [Array.getElem_ofFn]; exact Classical.choose_spec (hsub i h1)⟩⟩
  | .agg es =>
    have hsub : ∀ i (hi : i < es.size), ∃ v, RegOK V es[i] v := fun i hi => by
      have : sizeOf es[i] < sizeOf (SV.agg es) := by
        have := Array.sizeOf_lt_of_mem (Array.getElem_mem hi); simp; omega
      exact regOK_inhabited V es[i]
    ⟨.agg (Array.ofFn fun i : Fin es.size => Classical.choose (hsub i.1 i.2)),
      RegOK.mkAgg ⟨by simp, fun i h1 _ => by simp only [Array.getElem_ofFn]; exact Classical.choose_spec (hsub i h1)⟩⟩

private theorem regsOK_inhabited (V : Nat → PBV) (sregs : Array SV) :
    ∃ regs : Array Val, RegsOK V sregs regs :=
  ⟨Array.ofFn fun i : Fin sregs.size => Classical.choose (regOK_inhabited V sregs[i]),
    by simp, fun i h1 _ => by simp only [Array.getElem_ofFn]; exact Classical.choose_spec (regOK_inhabited V sregs[i])⟩

theorem sibin_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {op : BinOp} {fl : Flags} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .ibin op fl lane a c) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sibin E tgt (insAt p s.fn s.pc) s m b op fl lane (sfetch s.regs a) (sfetch s.regs c)) := by
  unfold sibin
  by_cases hu : ((sfetch s.regs a).unset || (sfetch s.regs c).unset) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
      have hu' : (isUnset (fetch regs a) || isUnset (fetch regs c)) = true := by
        rw [← (hr.fetch a).unset, ← (hr.fetch c).unset]; exact hu
      simp only [pvK]
      cases ha : fetch regs a <;> cases hc : fetch regs c
      case int.int => rw [ha, hc] at hu'; simp [isUnset] at hu'
      all_goals rw [ha, hc] at hu'; simp [hu']
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : ((sfetch s.regs a).hasUndef || (sfetch s.regs c).hasUndef) = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have hux : (sfetch s.regs a).hasUndef = false := by revert hud; cases (sfetch s.regs a).hasUndef <;> simp
      have huy : (sfetch s.regs c).hasUndef = false := by revert hud; cases (sfetch s.regs c).hasUndef <;> simp
      have hun1 : (sfetch s.regs a).unset = false := unset_false_of_hasUndef_false hux
      have hun2 : (sfetch s.regs c).unset = false := unset_false_of_hasUndef_false huy
      have hstep : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm
              (lift2 (ibinLane ops op fl lane) (fetch regs a) (fetch regs c)) 0 :=
        fun regs st cm hr => step_ibin_eq s regs st cm hop
          ⟨by rw [← (hr.fetch a).unset]; exact hun1, by rw [← (hr.fetch c).unset]; exact hun2⟩
          ⟨(hr.fetch a).hasUndef_false hux, (hr.fetch c).hasUndef_false huy⟩
      cases hva : (sfetch s.regs a).asVec with
      | some xs =>
        cases hvc : (sfetch s.regs c).asVec with
        | some ys =>
          have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
              ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
                  (sVecBin (sibinLane tgt (insAt p s.fn s.pc).line · op fl lane) b xs ys) := by
            intro regs st cm hr _ _
            obtain ⟨cvs, hfa, hrx⟩ := regOK_asVec (hr.fetch a) hva
            obtain ⟨dvs, hfc, hry⟩ := regOK_asVec (hr.fetch c) hvc
            refine ⟨lift2 (ibinLane ops op fl lane) (.vec cvs) (.vec dvs),
              by rw [hstep regs st cm hr, hfa, hfc], ?_⟩
            exact sVecBin_ok _ _ hrx hry fun b0 i h1 h2 h1' h2' =>
              sibinLane_ok hI G (insAt p s.fn s.pc) b0 op fl lane
                (hrx.2 i h1 h1') (hry.2 i h2 h2')
                (asVec_hasUndef_false hva hux h1) (asVec_hasUndef_false hvc huy h2)
          have hmono : LaneMono b (sVecBin (sibinLane tgt (insAt p s.fn s.pc).line · op fl lane) b xs ys) := by
            obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
            obtain ⟨cvs, _, hrx⟩ := regOK_asVec (hr0.fetch a) hva
            obtain ⟨dvs, _, hry⟩ := regOK_asVec (hr0.fetch c) hvc
            exact (sVecBin_ok (E := E) (tgt := tgt) (ins := insAt p s.fn s.pc) (bF := bF) (b := b)
              _ (ibinLane ops op fl lane) hrx hry fun b0 i h1 h2 h1' h2' =>
                sibinLane_ok hI G (insAt p s.fn s.pc) b0 op fl lane
                  (hrx.2 i h1 h1') (hry.2 i h2 h2')
                  (asVec_hasUndef_false hva hux h1) (asVec_hasUndef_false hvc huy h2)).mono
          exact finishLane_ok hmono hlane
        | none => trivial
      | none =>
        cases hvc : (sfetch s.regs c).asVec with
        | some _ => trivial
        | none =>
          have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
              ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
                  (sibinLane tgt (insAt p s.fn s.pc).line b op fl lane (sfetch s.regs a) (sfetch s.regs c)) := by
            intro regs st cm hr _ _
            have hnv1 := asVec_none_not_vec (hr.fetch a) hva
            have hnv2 := asVec_none_not_vec (hr.fetch c) hvc
            have hlift : lift2 (ibinLane ops op fl lane) (fetch regs a) (fetch regs c) =
                ibinLane ops op fl lane (fetch regs a) (fetch regs c) := by
              cases h1 : fetch regs a <;> cases h2 : fetch regs c <;> simp [lift2]
              all_goals first | exact absurd h1 (hnv1 _) | exact absurd h2 (hnv2 _)
            refine ⟨ibinLane ops op fl lane (fetch regs a) (fetch regs c),
              by rw [hstep regs st cm hr, hlift],
              sibinLane_ok hI G (insAt p s.fn s.pc) b op fl lane (hr.fetch a) (hr.fetch c) hux huy⟩
          have hmono : LaneMono b (sibinLane tgt (insAt p s.fn s.pc).line b op fl lane (sfetch s.regs a) (sfetch s.regs c)) := by
            obtain ⟨vx, hvx⟩ := regOK_inhabited V (sfetch s.regs a)
            obtain ⟨vy, hvy⟩ := regOK_inhabited V (sfetch s.regs c)
            exact (sibinLane_ok (E := E) (tgt := tgt) (bF := bF) hI G (insAt p s.fn s.pc) b op fl lane hvx hvy hux huy).mono
          exact finishLane_ok hmono hlane

theorem sicmpWLane_ok {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (pr : ICmp) (w : Nat) (xa ya : Arg) :
    LaneOK E tgt ins V bF b
      (.ok (.int 1 (u64 (BitVec.ofBool (IntSpec.icmp pr (xa.val V w) (ya.val V w))))))
      (sicmpWLane b pr w xa ya) := by
  unfold sicmpWLane
  cases pr
  case ne =>
    refine ⟨B.le_trans (B.le_node _ _) (B.le_node _ _), rfl, fun hle => ?_⟩
    refine ⟨_, rfl, ?_⟩
    simp only [RegOK, G.val hle, Node.sem, G.val_at (B.le_of_node hle) 1, BitVec.setWidth_eq,
      IntSpec.icmp, bne]
    rw [show ∀ b : Bool, ~~~BitVec.ofBool b = BitVec.ofBool !b by decide]
  all_goals
    refine ⟨B.le_node _ _, rfl, fun hle => ?_⟩
    refine ⟨_, rfl, ?_⟩
    simp only [RegOK, G.val hle, Node.sem, BitVec.setWidth_eq, IntSpec.icmp]

theorem sicmpLane_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (ins : PI)
    (b : B) (pr : ICmp) (lane : Ty) {sx sy : SV} {vx vy : Val}
    (hx : RegOK V sx vx) (hy : RegOK V sy vy)
    (hux : sx.hasUndef = false) (huy : sy.hasUndef = false) :
    LaneOK E tgt ins V bF b (icmpLane ops pr lane vx vy) (sicmpLane b pr sx sy) := by
  have hunx : sx.unset = false := unset_false_of_hasUndef_false hux
  have huny : sy.unset = false := unset_false_of_hasUndef_false huy
  unfold sicmpLane
  simp only [hunx, huny, hux, huy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have h1 : ∀ t, RegOK V (.conc (.poison t)) vx → icmpLane ops pr lane vx vy = .ok (.poison (.int 1)) := by
    intro t h; simp only [RegOK] at h; rw [h]; rfl
  have h2 : ∀ t, RegOK V (.conc (.poison t)) vy → icmpLane ops pr lane vx vy = .ok (.poison (.int 1)) := by
    intro t h; simp only [RegOK] at h; rw [h]; cases vx <;> rfl
  have hgen : (∀ t, sx ≠ .conc (.poison t)) → (∀ t, sy ≠ .conc (.poison t)) →
      LaneOK E tgt ins V bF b (icmpLane ops pr lane vx vy)
        (match SV.width2 sx sy with
         | none => .stop "operands"
         | some w =>
           if !(0 < w ∧ w ≤ 64) then .stop "width" else
           match intArg w sx, intArg w sy with
           | some xa, some ya => sicmpWLane b pr w xa ya
           | _, _ => .stop "operands") := by
    intro _ _
    cases SV.width2 sx sy with
    | none => trivial
    | some w =>
      dsimp only
      split
      · trivial
      · rename_i hw
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        cases hxa : intArg w sx with
        | none => trivial
        | some xa =>
          cases hya : intArg w sy with
          | none => trivial
          | some ya =>
            have hvx := intArg_ok hxa hx
            have hvy := intArg_ok hya hy
            rw [hvx, hvy]
            simp only [icmpLane, choose, hI.cmp pr lane w _ _ hw.1 hw.2]
            exact sicmpWLane_ok G ins b pr w xa ya
  cases sx with
  | conc ux =>
    cases ux with
    | poison tx =>
      exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.int 1), h1 tx hx, RegOK.mkConc _⟩⟩
    | _ =>
      cases sy with
      | conc uy =>
        cases uy with
        | poison ty =>
          exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.int 1), h2 ty hy, RegOK.mkConc _⟩⟩
        | _ => exact hgen (fun _ h => by cases h) (fun _ h => by cases h)
      | _ => exact hgen (fun _ h => by cases h) (fun _ h => by cases h)
  | _ =>
    cases sy with
    | conc uy =>
      cases uy with
      | poison ty =>
        exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.int 1), h2 ty hy, RegOK.mkConc _⟩⟩
      | _ => exact hgen (fun _ h => by cases h) (fun _ h => by cases h)
    | _ => exact hgen (fun _ h => by cases h) (fun _ h => by cases h)

private theorem step_icmp_eq (s : SThread) (regs : Array Val) (st : List Frame) (cm : σ)
    {pr : ICmp} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .icmp pr lane a c)
    (hun : isUnset (fetch regs a) = false ∧ isUnset (fetch regs c) = false)
    (hud : Eval.hasUndef (fetch regs a) = false ∧ Eval.hasUndef (fetch regs c) = false) :
    step ops p nh (s.th regs st) cm () =
      cput s regs st (insAt p s.fn s.pc) cm
        (lift2 (icmpLane ops pr lane) (fetch regs a) (fetch regs c)) 0 := by
  rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
  simp only [pvK]
  cases ha : fetch regs a <;> cases hc : fetch regs c
  case int.int => simp [lift2, icmpLane, choose]
  all_goals rw [ha, hc] at hun hud; simp [hun.1, hun.2, hud.1, hud.2, undefNote]

theorem sicmp_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {pr : ICmp} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .icmp pr lane a c) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sicmp E tgt (insAt p s.fn s.pc) s m b pr (sfetch s.regs a) (sfetch s.regs c)) := by
  unfold sicmp
  by_cases hu : ((sfetch s.regs a).unset || (sfetch s.regs c).unset) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
      have hu' : (isUnset (fetch regs a) || isUnset (fetch regs c)) = true := by
        rw [← (hr.fetch a).unset, ← (hr.fetch c).unset]; exact hu
      simp only [pvK]
      cases ha : fetch regs a <;> cases hc : fetch regs c
      case int.int => rw [ha, hc] at hu'; simp [isUnset] at hu'
      all_goals rw [ha, hc] at hu'; simp [hu']
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : ((sfetch s.regs a).hasUndef || (sfetch s.regs c).hasUndef) = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have hux : (sfetch s.regs a).hasUndef = false := by revert hud; cases (sfetch s.regs a).hasUndef <;> simp
      have huy : (sfetch s.regs c).hasUndef = false := by revert hud; cases (sfetch s.regs c).hasUndef <;> simp
      have hun1 : (sfetch s.regs a).unset = false := unset_false_of_hasUndef_false hux
      have hun2 : (sfetch s.regs c).unset = false := unset_false_of_hasUndef_false huy
      have hstep : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm
              (lift2 (icmpLane ops pr lane) (fetch regs a) (fetch regs c)) 0 :=
        fun regs st cm hr => step_icmp_eq s regs st cm hop
          ⟨by rw [← (hr.fetch a).unset]; exact hun1, by rw [← (hr.fetch c).unset]; exact hun2⟩
          ⟨(hr.fetch a).hasUndef_false hux, (hr.fetch c).hasUndef_false huy⟩
      cases hva : (sfetch s.regs a).asVec with
      | some xs =>
        cases hvc : (sfetch s.regs c).asVec with
        | some ys =>
          have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
              ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                LaneOK E tgt (insAt p s.fn s.pc) V bF b cf (sVecBin (sicmpLane · pr) b xs ys) := by
            intro regs st cm hr _ _
            obtain ⟨cvs, hfa, hrx⟩ := regOK_asVec (hr.fetch a) hva
            obtain ⟨dvs, hfc, hry⟩ := regOK_asVec (hr.fetch c) hvc
            refine ⟨lift2 (icmpLane ops pr lane) (.vec cvs) (.vec dvs),
              by rw [hstep regs st cm hr, hfa, hfc], ?_⟩
            exact sVecBin_ok _ _ hrx hry fun b0 i h1 h2 h1' h2' =>
              sicmpLane_ok hI G (insAt p s.fn s.pc) b0 pr lane
                (hrx.2 i h1 h1') (hry.2 i h2 h2')
                (asVec_hasUndef_false hva hux h1) (asVec_hasUndef_false hvc huy h2)
          have hmono : LaneMono b (sVecBin (sicmpLane · pr) b xs ys) := by
            obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
            obtain ⟨cvs, _, hrx⟩ := regOK_asVec (hr0.fetch a) hva
            obtain ⟨dvs, _, hry⟩ := regOK_asVec (hr0.fetch c) hvc
            exact (sVecBin_ok (E := E) (tgt := tgt) (ins := insAt p s.fn s.pc) (bF := bF) (b := b)
              _ (icmpLane ops pr lane) hrx hry fun b0 i h1 h2 h1' h2' =>
                sicmpLane_ok hI G (insAt p s.fn s.pc) b0 pr lane
                  (hrx.2 i h1 h1') (hry.2 i h2 h2')
                  (asVec_hasUndef_false hva hux h1) (asVec_hasUndef_false hvc huy h2)).mono
          exact finishLane_ok hmono hlane
        | none => trivial
      | none =>
        cases hvc : (sfetch s.regs c).asVec with
        | some _ => trivial
        | none =>
          have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
              ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
                  (sicmpLane b pr (sfetch s.regs a) (sfetch s.regs c)) := by
            intro regs st cm hr _ _
            have hnv1 := asVec_none_not_vec (hr.fetch a) hva
            have hnv2 := asVec_none_not_vec (hr.fetch c) hvc
            have hlift : lift2 (icmpLane ops pr lane) (fetch regs a) (fetch regs c) =
                icmpLane ops pr lane (fetch regs a) (fetch regs c) := by
              cases h1 : fetch regs a <;> cases h2 : fetch regs c <;> simp [lift2]
              all_goals first | exact absurd h1 (hnv1 _) | exact absurd h2 (hnv2 _)
            refine ⟨icmpLane ops pr lane (fetch regs a) (fetch regs c),
              by rw [hstep regs st cm hr, hlift],
              sicmpLane_ok hI G (insAt p s.fn s.pc) b pr lane (hr.fetch a) (hr.fetch c) hux huy⟩
          have hmono : LaneMono b (sicmpLane b pr (sfetch s.regs a) (sfetch s.regs c)) := by
            obtain ⟨vx, hvx⟩ := regOK_inhabited V (sfetch s.regs a)
            obtain ⟨vy, hvy⟩ := regOK_inhabited V (sfetch s.regs c)
            exact (sicmpLane_ok (E := E) (tgt := tgt) (bF := bF) hI G (insAt p s.fn s.pc) b pr lane hvx hvy hux huy).mono
          exact finishLane_ok hmono hlane

private def castLaneVal (ops : Ops σ) (op : CastOp) (fl : Flags) (sl dl : Ty) (vx : Val) : R Val :=
  let f : Val → R Val := match op with
    | .zext | .sext | .trunc => ops.icast op sl dl
    | .ptrtoint | .inttoptr | .addrspacecast => ops.pcast op sl dl
    | _ => ops.fcast op fl sl dl
  match vx with | .poison _ => pure (.poison dl) | _ => f (choose vx)

theorem scastLane_ok (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (ins : PI) (b : B)
    (op : CastOp) (fl : Flags) (sl dl : Ty) {sx : SV} {vx : Val}
    (hx : RegOK V sx vx) (hux : sx.hasUndef = false) :
    LaneOK E tgt ins V bF b (castLaneVal ops op fl sl dl vx) (scastLane b op sl dl sx) := by
  have hunx : sx.unset = false := unset_false_of_hasUndef_false hux
  unfold scastLane
  simp only [hunx, hux, Bool.false_eq_true, ↓reduceIte]
  have hgen : ∀ (sx : SV) (vx : Val), RegOK V sx vx →
      LaneOK E tgt ins V bF b (castLaneVal ops op fl sl dl vx)
        (match op, sl, dl, sx with
          | .zext, .int w, .int v, _ =>
            if !(0 < w ∧ w < v ∧ v ≤ 64) then .stop "zext widths" else
            match intArg w sx with
            | some xa => let (b, r) := b.node { op := .zext, w := v, aw := w, a := xa }; .ok b (.int v r)
            | none => .stop "zext operand"
          | .sext, .int w, .int v, _ =>
            if !(0 < w ∧ w < v ∧ v ≤ 64) then .stop "sext widths" else
            match intArg w sx with
            | some xa => let (b, r) := b.node { op := .sext, w := v, aw := w, a := xa }; .ok b (.int v r)
            | none => .stop "sext operand"
          | .trunc, .int w, .int v, _ =>
            if !(0 < v ∧ v < w ∧ w ≤ 64) then .stop "trunc widths" else
            match intArg w sx with
            | some xa => let (b, r) := b.node { op := .extract 0, w := v, aw := w, a := xa }; .ok b (.int v r)
            | none => .stop "trunc operand"
          | .fpext, .float k, .float ko, _ | .fptrunc, .float k, .float ko, _ =>
            if sx.isFlt k then .ok b (.flt ko) else .stop "float cast operand"
          | .sitofp, .int w, .float ko, _ | .uitofp, .int w, .float ko, _ =>
            if 0 < w ∧ w ≤ 64 ∧ (intArg w sx).isSome then .ok b (.flt ko) else .stop "itof cast operand"
          | .addrspacecast, _, .ptr _ as, .ptr as0 alloc baseOff off =>
            .ok b (.ptr (if alloc == 0 then as else as0) alloc baseOff off)
          | .addrspacecast, _, .ptr _ as, .conc (.ptr as0 p) =>
            .ok b (.conc (.ptr (if p.alloc == 0 then as else as0) p))
          | _, _, _, _ => .stop "cast of an unknown value") := by
    intro sx vx hx
    cases op with
    | zext =>
      cases sl with
      | int w =>
        cases dl with
        | int v =>
          dsimp only
          by_cases hw : 0 < w ∧ w < v ∧ v ≤ 64
          · simp only [hw, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hxa : intArg w sx with
            | none => trivial
            | some xa =>
              have hvx := intArg_ok hxa hx
              rw [hvx]
              refine ⟨B.le_node _ _, rfl, fun hle => ?_⟩
              exact ⟨.int v (u64 ((xa.val V w).setWidth v)),
                by simp only [castLaneVal, choose, hI.zext w v _ hw.1 hw.2.1 hw.2.2],
                by simp only [RegOK]; rw [G.val hle]; simp [Node.sem]⟩
          · simp only [hw, decide_false, Bool.not_false, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | sext =>
      cases sl with
      | int w =>
        cases dl with
        | int v =>
          dsimp only
          by_cases hw : 0 < w ∧ w < v ∧ v ≤ 64
          · simp only [hw, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hxa : intArg w sx with
            | none => trivial
            | some xa =>
              have hvx := intArg_ok hxa hx
              rw [hvx]
              refine ⟨B.le_node _ _, rfl, fun hle => ?_⟩
              exact ⟨.int v (u64 ((xa.val V w).signExtend v)),
                by simp only [castLaneVal, choose, hI.sext w v _ hw.1 hw.2.1 hw.2.2],
                by simp only [RegOK]; rw [G.val hle]; simp [Node.sem]⟩
          · simp only [hw, decide_false, Bool.not_false, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | trunc =>
      cases sl with
      | int w =>
        cases dl with
        | int v =>
          dsimp only
          by_cases hw : 0 < v ∧ v < w ∧ w ≤ 64
          · simp only [hw, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hxa : intArg w sx with
            | none => trivial
            | some xa =>
              have hvx := intArg_ok hxa hx
              rw [hvx]
              refine ⟨B.le_node _ _, rfl, fun hle => ?_⟩
              refine ⟨.int v (u64 ((xa.val V w).setWidth v)),
                by simp only [castLaneVal, choose, hI.trunc w v _ hw.1 hw.2.1 hw.2.2], ?_⟩
              simp only [RegOK]
              rw [G.val hle]
              congr 2
              apply BitVec.eq_of_toNat_eq
              simp [Node.sem]
          · simp only [hw, decide_false, Bool.not_false, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | fpext =>
      cases sl with
      | float k =>
        cases dl with
        | float ko =>
          dsimp only
          by_cases hfl : sx.isFlt k = true
          · simp only [hfl, ↓reduceIte]
            obtain ⟨bits, rfl⟩ := isFlt_ok hfl hx
            refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
            obtain ⟨c, hc⟩ := hF.fpext fl k ko bits
            exact ⟨.flt ko c, by simpa [castLaneVal, choose] using hc, RegOK.mkFlt c⟩
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | fptrunc =>
      cases sl with
      | float k =>
        cases dl with
        | float ko =>
          dsimp only
          by_cases hfl : sx.isFlt k = true
          · simp only [hfl, ↓reduceIte]
            obtain ⟨bits, rfl⟩ := isFlt_ok hfl hx
            refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
            obtain ⟨c, hc⟩ := hF.fptrunc fl k ko bits
            exact ⟨.flt ko c, by simpa [castLaneVal, choose] using hc, RegOK.mkFlt c⟩
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | sitofp =>
      cases sl with
      | int w =>
        cases dl with
        | float ko =>
          dsimp only
          by_cases hcond : 0 < w ∧ w ≤ 64 ∧ (intArg w sx).isSome
          · simp only [hcond, ↓reduceIte]
            obtain ⟨hw0, hw64, his⟩ := hcond
            obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.mp his
            have hvx := intArg_ok hxa hx
            rw [hvx]
            refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
            obtain ⟨c, hc⟩ := hF.sitofp fl w ko (u64 (xa.val V w)) hw0 hw64
            exact ⟨.flt ko c, by simpa [castLaneVal, choose] using hc, RegOK.mkFlt c⟩
          · simp only [hcond, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | uitofp =>
      cases sl with
      | int w =>
        cases dl with
        | float ko =>
          dsimp only
          by_cases hcond : 0 < w ∧ w ≤ 64 ∧ (intArg w sx).isSome
          · simp only [hcond, ↓reduceIte]
            obtain ⟨hw0, hw64, his⟩ := hcond
            obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.mp his
            have hvx := intArg_ok hxa hx
            rw [hvx]
            refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
            obtain ⟨c, hc⟩ := hF.uitofp fl w ko (u64 (xa.val V w)) hw0 hw64
            exact ⟨.flt ko c, by simpa [castLaneVal, choose] using hc, RegOK.mkFlt c⟩
          · simp only [hcond, ↓reduceIte]; trivial
        | _ => trivial
      | _ => trivial
    | addrspacecast =>
      cases dl with
      | ptr pt as =>
        cases sx with
        | ptr as0 alloc baseOff off =>
          simp only [RegOK] at hx; subst hx
          refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
          exact ⟨.ptr (if alloc == 0 then as else as0) ⟨alloc, baseOff + (off.val V 64).toInt⟩,
            by simp only [castLaneVal, choose, hG.addrspacecast], by simp [RegOK]⟩
        | conc u =>
          cases u with
          | ptr as0 q =>
            simp only [RegOK] at hx; subst hx
            refine ⟨B.le_refl _, rfl, fun _ => ?_⟩
            exact ⟨.ptr (if q.alloc == 0 then as else as0) q,
              by simp only [castLaneVal, choose, hG.addrspacecast], RegOK.mkConc _⟩
          | _ => trivial
        | _ => trivial
      | _ => trivial
    | _ => trivial
  cases sx with
  | conc ux =>
    cases ux with
    | poison t =>
      simp only [RegOK] at hx; subst hx
      exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison dl, rfl, RegOK.mkConc _⟩⟩
    | _ => exact hgen _ _ hx
  | _ => exact hgen _ _ hx

private theorem scast_nonbc_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops)
    (hG : GepOK ops E.layout) {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ)
    (b : B) {op : CastOp} {fl : Flags} {src dst : Ty} {a : Opnd} {pz : Val}
    (hbc : op ≠ .bitcast)
    (hux : (sfetch s.regs a).hasUndef = false)
    (hstep : ∀ regs st cm, RegsOK V s.regs regs →
      step ops p nh (s.th regs st) cm () =
        cput s regs st (insAt p s.fn s.pc) cm (castVal ops op fl src dst pz (fetch regs a)) 0) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (let sl := laneOf src
       let dl := laneOf dst
       match (sfetch s.regs a).asVec with
       | some xs => finishLane E tgt (insAt p s.fn s.pc) s m (sVecUn (scastLane · op sl dl) b xs)
       | none => finishLane E tgt (insAt p s.fn s.pc) s m (scastLane b op sl dl (sfetch s.regs a))) := by
  have hcastEq : ∀ v, castVal ops op fl src dst pz v =
      lift1 (castLaneVal ops op fl (laneOf src) (laneOf dst)) v := by
    intro v; cases op with | bitcast => exact absurd rfl hbc | _ => rfl
  dsimp only
  cases hva : (sfetch s.regs a).asVec with
  | some xs =>
    have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
        ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
          LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
            (sVecUn (scastLane · op (laneOf src) (laneOf dst)) b xs) := by
      intro regs st cm hr _ _
      obtain ⟨cvs, hfa, hrx⟩ := regOK_asVec (hr.fetch a) hva
      refine ⟨castVal ops op fl src dst pz (.vec cvs), by rw [hstep regs st cm hr, hfa], ?_⟩
      rw [hcastEq]; simp only [lift1]
      exact sVecUn_ok _ _ hrx fun b0 i h1 h1' =>
        scastLane_ok hI hF hG G (insAt p s.fn s.pc) b0 op fl (laneOf src) (laneOf dst)
          (hrx.2 i h1 h1') (asVec_hasUndef_false hva hux h1)
    have hmono : LaneMono b (sVecUn (scastLane · op (laneOf src) (laneOf dst)) b xs) := by
      obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
      obtain ⟨cvs, _, hrx⟩ := regOK_asVec (hr0.fetch a) hva
      exact (sVecUn_ok (E := E) (tgt := tgt) (ins := insAt p s.fn s.pc) (bF := bF) (b := b)
        _ (castLaneVal ops op fl (laneOf src) (laneOf dst)) hrx fun b0 i h1 h1' =>
          scastLane_ok hI hF hG G (insAt p s.fn s.pc) b0 op fl (laneOf src) (laneOf dst)
            (hrx.2 i h1 h1') (asVec_hasUndef_false hva hux h1)).mono
    exact finishLane_ok hmono hlane
  | none =>
    have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
        ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
          LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
            (scastLane b op (laneOf src) (laneOf dst) (sfetch s.regs a)) := by
      intro regs st cm hr _ _
      have hnv := asVec_none_not_vec (hr.fetch a) hva
      refine ⟨castVal ops op fl src dst pz (fetch regs a), hstep regs st cm hr, ?_⟩
      rw [hcastEq]
      have hlift : lift1 (castLaneVal ops op fl (laneOf src) (laneOf dst)) (fetch regs a) =
          castLaneVal ops op fl (laneOf src) (laneOf dst) (fetch regs a) := by
        cases hv : fetch regs a <;> simp [lift1]
        exact absurd hv (hnv _)
      rw [hlift]
      exact scastLane_ok hI hF hG G (insAt p s.fn s.pc) b op fl (laneOf src) (laneOf dst)
        (hr.fetch a) hux
    have hmono : LaneMono b (scastLane b op (laneOf src) (laneOf dst) (sfetch s.regs a)) := by
      obtain ⟨vx, hvx⟩ := regOK_inhabited V (sfetch s.regs a)
      exact (scastLane_ok (E := E) (tgt := tgt) (bF := bF) hI hF hG G (insAt p s.fn s.pc) b
        op fl (laneOf src) (laneOf dst) hvx hux).mono
    exact finishLane_ok hmono hlane

theorem scast_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {op : CastOp} {fl : Flags} {src dst : Ty} {a : Opnd} {pz : Val}
    (hop : (insAt p s.fn s.pc).op = .cast op fl src dst a pz) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (scast E tgt (insAt p s.fn s.pc) s m b op src dst pz (sfetch s.regs a)) := by
  unfold scast
  by_cases hu : (sfetch s.regs a).unset = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
      have hu' : isUnset (fetch regs a) = true := by rw [← (hr.fetch a).unset]; exact hu
      simp [pvK, hu']
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : (sfetch s.regs a).hasUndef = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have hux : (sfetch s.regs a).hasUndef = false := by cases h : (sfetch s.regs a).hasUndef <;> simp_all
      have hun : (sfetch s.regs a).unset = false := unset_false_of_hasUndef_false hux
      have hstep : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm (castVal ops op fl src dst pz (fetch regs a)) 0 := by
        intro regs st cm hr
        rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
        have hu' : isUnset (fetch regs a) = false := by rw [← (hr.fetch a).unset]; exact hun
        have hd' : Eval.hasUndef (fetch regs a) = false := (hr.fetch a).hasUndef_false hux
        simp [pvK, hu', hd', undefNote]
      cases op with
      | bitcast =>
        dsimp only
        by_cases hp : (isPtrTy src && isPtrTy dst) = true
        · simp only [hp, ↓reduceIte]
          exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ =>
            ⟨fetch regs a, hr.fetch a, by rw [hstep regs st cm hr]; simp [castVal, hp]; rfl⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          cases hsa : sfetch s.regs a with
          | conc u =>
            cases u with
            | poison t =>
              exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ =>
                ⟨pz, RegOK.mkConc pz, by
                  rw [hstep regs st cm hr, fetch_conc hsa hr]
                  simp [castVal, hp]; rfl⟩
            | _ => trivial
          | _ => trivial
      | _ => exact scast_nonbc_ok hI hF hG G s m b (by intro h; cases h) hux hstep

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
  | conc uc =>
    simp only [RegOK] at hc; subst hc
    cases vc with
    | int w cb =>
      refine ⟨B.le_refl _, rfl, fun _ => ⟨if cb &&& 1 != 0 then vx else vy, rfl, ?_⟩⟩
      split <;> assumption
    | poison t => exact ⟨B.le_refl _, rfl, fun _ => ⟨pz, rfl, RegOK.mkConc pz⟩⟩
    | _ => trivial
  | int w ca =>
    cases w with
    | zero => trivial
    | succ w' =>
      cases w' with
      | succ _ => trivial
      | zero =>
        simp only [RegOK] at hc; subst hc
        dsimp only
        generalize (SV.width2 sx sy).getD 0 = w
        cases hxa : intArg w sx with
        | some xa =>
          cases hya : intArg w sy with
          | some ya =>
            by_cases hw : 0 < w ∧ w ≤ 64
            · simp only [hw, ↓reduceIte]
              refine ⟨B.le_node _ _, rfl, fun hle => ?_⟩
              have hvx := intArg_ok hxa hx
              have hvy := intArg_ok hya hy
              refine ⟨if u64 (ca.val V 1) &&& 1 != 0 then vx else vy, rfl, ?_⟩
              simp only [RegOK, G.val hle, Node.sem, BitVec.setWidth_eq, hvx, hvy, u64_bit]
              cases (ca.val V 1).getLsbD 0 <;> rfl
            · simp only [hw, ↓reduceIte]; trivial
          | none =>
            dsimp only
            by_cases hb : b.bit ca = true
            · simp only [hb, ↓reduceIte]
              refine ⟨B.le_assume _ _, rfl, fun hle => ?_⟩
              have h1 := G.assumed hle
              simp only [holds] at h1
              exact ⟨vx, by simp only [selectLaneVal, u64_bit, h1, ↓reduceIte]; rfl, hx⟩
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              refine ⟨B.le_trans (B.le_node _ _) (B.le_assume _ _), rfl, fun hle => ?_⟩
              have h0 := not_holds_false G hle
              exact ⟨vy, by simp only [selectLaneVal, u64_bit, h0, Bool.false_eq_true, ↓reduceIte]; rfl, hy⟩
        | none =>
          dsimp only
          by_cases hb : b.bit ca = true
          · simp only [hb, ↓reduceIte]
            refine ⟨B.le_assume _ _, rfl, fun hle => ?_⟩
            have h1 := G.assumed hle
            simp only [holds] at h1
            exact ⟨vx, by simp only [selectLaneVal, u64_bit, h1, ↓reduceIte]; rfl, hx⟩
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            refine ⟨B.le_trans (B.le_node _ _) (B.le_assume _ _), rfl, fun hle => ?_⟩
            have h0 := not_holds_false G hle
            exact ⟨vy, by simp only [selectLaneVal, u64_bit, h0, Bool.false_eq_true, ↓reduceIte]; rfl, hy⟩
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
      have huc : (sfetch s.regs c).hasUndef = false := by cases h : (sfetch s.regs c).hasUndef <;> simp_all
      have hun : (sfetch s.regs c).unset = false := unset_false_of_hasUndef_false huc
      have hstep : ∀ regs st cm, RegsOK V s.regs regs →
          step ops p nh (s.th regs st) cm () =
            cput s regs st (insAt p s.fn s.pc) cm
              (selectVal (fetch regs c) (fetch regs a) (fetch regs d) pz) 0 := by
        intro regs st cm hr
        rw [step_pure ops p s regs st cm (os := #[c, a, d]) (by rw [hop]; rfl), hop]
        have hu' : isUnset (fetch regs c) = false := by rw [← (hr.fetch c).unset]; exact hun
        have hd' : Eval.hasUndef (fetch regs c) = false := (hr.fetch c).hasUndef_false huc
        simp [pvK, hu', hd', undefNote]
      cases hvc : (sfetch s.regs c).asVec with
      | some cs =>
        cases hva : (sfetch s.regs a).asVec with
        | some xs =>
          cases hvd : (sfetch s.regs d).asVec with
          | some ys =>
            cases hpz : pz with
            | vec pzs =>
              by_cases hsz : (cs.size == xs.size && xs.size == ys.size && ys.size == pzs.size) = true
              · simp only [hsz, ↓reduceIte]
                have hsz1 : cs.size = xs.size := by simp at hsz; exact hsz.1.1
                have hsz2 : xs.size = ys.size := by simp at hsz; exact hsz.1.2
                have hsz3 : ys.size = pzs.size := by simp at hsz; exact hsz.2
                have hgo_ok : ∀ (ccs cts cfs : Array Val),
                    RegsOK V cs ccs → RegsOK V xs cts → RegsOK V ys cfs →
                    ∀ rem i b0 acc, rem = cs.size - i → i ≤ cs.size → acc.size = i →
                    (b0.le bF → ∃ cacc : Array Val, RegsOK V acc cacc ∧
                      ∀ j (hj1 : j < i) (hj2 : j < cacc.size),
                        selectLaneVal "select condition lane" ccs[j]! cts[j]! cfs[j]! pzs[j]! = .ok cacc[j]) →
                    LaneOK E tgt (insAt p s.fn s.pc) V bF b0
                      (selectVal (.vec ccs) (.vec cts) (.vec cfs) (.vec pzs))
                      (sselect.go cs xs ys pzs i b0 acc) := by
                  intro ccs cts cfs hrc hrx hry
                  have hszc : ccs.size = cs.size := hrc.1.symm
                  have hszt : cts.size = cs.size := by rw [← hrx.1, ← hsz1]
                  have hszf : cfs.size = cs.size := by rw [← hry.1, ← hsz2, ← hsz1]
                  have hselEq : selectVal (.vec ccs) (.vec cts) (.vec cfs) (.vec pzs) =
                      .vec <$> (List.range ccs.size).toArray.mapM
                        (fun i => selectLaneVal "select condition lane" ccs[i]! cts[i]! cfs[i]! pzs[i]!) := by
                    simp only [selectVal, hszc, hszt, hszf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                    congr 1
                    have hmeq : ∀ (f g : Nat → R Val) (l : List Nat),
                        (∀ k, f k = g k) → l.mapM f = l.mapM g := by
                      intro f g l hfg
                      induction l with
                      | nil => rfl
                      | cons k l ih => rw [List.mapM_cons, List.mapM_cons, hfg, ih]
                    rw [List.mapM_toArray, List.mapM_toArray]
                    congr 1
                    exact hmeq _ _ _ fun k => by cases ccs[k]! <;> rfl
                  intro rem
                  induction rem with
                  | zero =>
                    intro i b0 acc hrem hi hacc hpre
                    have heq : i = cs.size := by omega
                    unfold sselect.go
                    have hnlt : ¬ i < cs.size := by omega
                    simp only [hnlt, ↓reduceDIte]
                    refine ⟨B.le_refl _, rfl, fun hleF => ?_⟩
                    obtain ⟨cacc, hca, hcf⟩ := hpre hleF
                    rw [hselEq]
                    have hmap : (List.range ccs.size).toArray.mapM
                        (fun j => selectLaneVal "select condition lane" ccs[j]! cts[j]! cfs[j]! pzs[j]!) = .ok cacc := by
                      apply array_mapM_ok_at _ _ cacc (by simp [← hca.1, hacc, heq, hszc])
                      intro j hj1 hj2
                      have hjeq : (List.range ccs.size).toArray[j] = j := by
                        simp at hj1 ⊢
                      rw [hjeq]
                      exact hcf j (by simp at hj1; omega) hj2
                    exact ⟨.vec cacc, by rw [hmap]; rfl, RegOK.mkVec hca⟩
                  | succ rem ih =>
                    intro i b0 acc hrem hi hacc hpre
                    have h1 : i < cs.size := by omega
                    have h2 : i < xs.size := by omega
                    have h3 : i < ys.size := by omega
                    have h4 : i < pzs.size := by omega
                    unfold sselect.go
                    simp only [h1, h2, h3, h4, ↓reduceDIte]
                    have hc1 : i < ccs.size := by omega
                    have ht1 : i < cts.size := by omega
                    have hf1 : i < cfs.size := by omega
                    have hl := sselectLane_ok (E := E) (tgt := tgt) G (insAt p s.fn s.pc) b0 "select condition lane"
                      (hrc.2 i h1 hc1) (hrx.2 i h2 ht1) (hry.2 i h3 hf1) (pz := pzs[i])
                    have hbang : selectLaneVal "select condition lane" ccs[i]! cts[i]! cfs[i]! pzs[i]! =
                        selectLaneVal "select condition lane" ccs[i] cts[i] cfs[i] pzs[i] := by
                      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hc1, ht1, hf1, h4]
                    cases hsi : sselectLane b0 cs[i] xs[i] ys[i] pzs[i] with
                    | stop why => trivial
                    | fault b1 flt =>
                      rw [hsi] at hl
                      obtain ⟨hle1, hv1, hres1⟩ := hl
                      refine ⟨hle1, hv1, fun hleF => ?_⟩
                      obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
                      rw [hselEq]
                      have herr := array_mapM_err_at (List.range ccs.size).toArray
                        (fun j => selectLaneVal "select condition lane" ccs[j]! cts[j]! cfs[j]! pzs[j]!) i (by simp [hc1]) flt
                        (fun j hj => by
                          have hjeq : (List.range ccs.size).toArray[j]'(by simp; omega) = j := by simp
                          rw [hjeq]
                          exact ⟨cacc[j]'(by rw [← hca.1, hacc]; exact hj), hcf j hj _⟩)
                        (by
                          have hieq : (List.range ccs.size).toArray[i]'(by simp [hc1]) = i := by simp
                          rw [hieq, hbang]; exact hres1 hleF)
                      rw [herr]; rfl
                    | hit b1 c' =>
                      rw [hsi] at hl
                      obtain ⟨hle1, hv1, hres1⟩ := hl
                      refine ⟨hle1, hv1, fun hleF hc' => ?_⟩
                      obtain ⟨f, hcf', hhit⟩ := hres1 hleF hc'
                      obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
                      rw [hselEq]
                      have herr := array_mapM_err_at (List.range ccs.size).toArray
                        (fun j => selectLaneVal "select condition lane" ccs[j]! cts[j]! cfs[j]! pzs[j]!) i (by simp [hc1]) f
                        (fun j hj => by
                          have hjeq : (List.range ccs.size).toArray[j]'(by simp; omega) = j := by simp
                          rw [hjeq]
                          exact ⟨cacc[j]'(by rw [← hca.1, hacc]; exact hj), hcf j hj _⟩)
                        (by
                          have hieq : (List.range ccs.size).toArray[i]'(by simp [hc1]) = i := by simp
                          rw [hieq, hbang]; exact hcf')
                      exact ⟨f, by rw [herr]; rfl, hhit⟩
                    | ok b1 sv =>
                      rw [hsi] at hl
                      obtain ⟨hle1, hv1, hres1⟩ := hl
                      have hrest := ih (i + 1) b1 (acc.push sv) (by omega) (by omega) (by simp [hacc])
                        (fun hleF => by
                          obtain ⟨cacc, hca, hcf⟩ := hpre (B.le_trans hle1 hleF)
                          obtain ⟨cv, hcv, hrv⟩ := hres1 hleF
                          refine ⟨cacc.push cv, regsOK_push hca hrv, fun j hj1 hj2 => ?_⟩
                          by_cases hji : j < i
                          · have hjc : j < cacc.size := by rw [← hca.1, hacc]; exact hji
                            rw [Array.getElem_push_lt hjc]; exact hcf j hji hjc
                          · have hje : j = i := by omega
                            subst hje
                            have hcsz : cacc.size = j := by rw [← hca.1, hacc]
                            simp only [Array.getElem_push, hcsz, Nat.lt_irrefl, ↓reduceDIte, hbang, hcv])
                      dsimp only
                      cases hgo : sselect.go cs xs ys pzs (i + 1) b1 (acc.push sv) with
                      | stop _ => simp [LaneOK]
                      | ok b2 v =>
                        rw [hgo] at hrest; simp only [LaneOK] at hrest ⊢
                        exact ⟨B.le_trans hle1 hrest.1, hrest.2.1.trans hv1, hrest.2.2⟩
                      | fault b2 flt =>
                        rw [hgo] at hrest; simp only [LaneOK] at hrest ⊢
                        exact ⟨B.le_trans hle1 hrest.1, hrest.2.1.trans hv1, hrest.2.2⟩
                      | hit b2 c' =>
                        rw [hgo] at hrest; simp only [LaneOK] at hrest ⊢
                        exact ⟨B.le_trans hle1 hrest.1, hrest.2.1.trans hv1, hrest.2.2⟩
                have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
                    ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                      LaneOK E tgt (insAt p s.fn s.pc) V bF b cf (sselect.go cs xs ys pzs 0 b #[]) := by
                  intro regs st cm hr _ _
                  obtain ⟨ccs, hfc, hrc⟩ := regOK_asVec (hr.fetch c) hvc
                  obtain ⟨cts, hfa, hrx⟩ := regOK_asVec (hr.fetch a) hva
                  obtain ⟨cfs, hfd, hry⟩ := regOK_asVec (hr.fetch d) hvd
                  refine ⟨selectVal (.vec ccs) (.vec cts) (.vec cfs) (.vec pzs),
                    by rw [hstep regs st cm hr, hfc, hfa, hfd, hpz], ?_⟩
                  exact hgo_ok ccs cts cfs hrc hrx hry cs.size 0 b #[] (by omega) (by omega) rfl
                    (fun _ => ⟨#[], ⟨rfl, fun _ h => by cases h⟩, fun _ h => by cases h⟩)
                have hmono : LaneMono b (sselect.go cs xs ys pzs 0 b #[]) := by
                  obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
                  obtain ⟨ccs, _, hrc⟩ := regOK_asVec (hr0.fetch c) hvc
                  obtain ⟨cts, _, hrx⟩ := regOK_asVec (hr0.fetch a) hva
                  obtain ⟨cfs, _, hry⟩ := regOK_asVec (hr0.fetch d) hvd
                  exact (hgo_ok ccs cts cfs hrc hrx hry cs.size 0 b #[] (by omega) (by omega) rfl
                    (fun _ => ⟨#[], ⟨rfl, fun _ h => by cases h⟩, fun _ h => by cases h⟩)).mono
                exact finishLane_ok hmono hlane
              · simp only [hsz, Bool.false_eq_true, ↓reduceIte]; trivial
            | _ => trivial
          | none => trivial
        | none => trivial
      | none =>
        have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
            ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
              LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
                (sselectLane b (sfetch s.regs c) (sfetch s.regs a) (sfetch s.regs d) pz) := by
          intro regs st cm hr _ _
          have hnv := asVec_none_not_vec (hr.fetch c) hvc
          have hsel : selectVal (fetch regs c) (fetch regs a) (fetch regs d) pz =
              selectLaneVal "select condition" (fetch regs c) (fetch regs a) (fetch regs d) pz := by
            cases h1 : fetch regs c
            case vec vs => exact absurd h1 (hnv vs)
            all_goals simp [selectVal, selectLaneVal]
          refine ⟨selectLaneVal "select condition" (fetch regs c) (fetch regs a) (fetch regs d) pz,
            by rw [hstep regs st cm hr, hsel],
            sselectLane_ok G (insAt p s.fn s.pc) b "select condition" (hr.fetch c) (hr.fetch a) (hr.fetch d)⟩
        have hmono : LaneMono b (sselectLane b (sfetch s.regs c) (sfetch s.regs a) (sfetch s.regs d) pz) := by
          obtain ⟨vc, hvc'⟩ := regOK_inhabited V (sfetch s.regs c)
          obtain ⟨va, hva'⟩ := regOK_inhabited V (sfetch s.regs a)
          obtain ⟨vd, hvd'⟩ := regOK_inhabited V (sfetch s.regs d)
          exact (sselectLane_ok (E := E) (tgt := tgt) (bF := bF) G (insAt p s.fn s.pc) b "select condition" hvc' hva' hvd' (pz := pz)).mono
        exact finishLane_ok hmono hlane

theorem sfbinLane_ok (hF : FltOK ops) (ins : PI) (b : B) (op : BinOp) (fl : Flags) (k : FKind)
    {sx sy : SV} {vx vy : Val} (hx : RegOK V sx vx) (hy : RegOK V sy vy) :
    LaneOK E tgt ins V bF b (fbinLane ops op fl k vx vy) (sfbinLane b op k sx sy) := by
  unfold sfbinLane
  by_cases hfo : isFltOp op = true
  · simp only [hfo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hisf : isFloat op = true := by cases op <;> simp [isFltOp, isFloat] at hfo ⊢
    have h1 : ∀ t, RegOK V (.conc (.poison t)) vx → fbinLane ops op fl k vx vy = .ok (.poison (.float k)) := by
      intro t h; simp only [RegOK] at h; rw [h]; rfl
    have h2 : ∀ t, RegOK V (.conc (.poison t)) vy → fbinLane ops op fl k vx vy = .ok (.poison (.float k)) := by
      intro t h; simp only [RegOK] at h; rw [h]; cases vx <;> rfl
    have hgen : LaneOK E tgt ins V bF b (fbinLane ops op fl k vx vy)
        (if sx.isFlt k && sy.isFlt k then .ok b (.flt k) else .stop "float operation on unknown values") := by
      by_cases hfl : (sx.isFlt k && sy.isFlt k) = true
      · simp only [hfl, ↓reduceIte]
        simp only [Bool.and_eq_true] at hfl
        obtain ⟨a, rfl⟩ := isFlt_ok hfl.1 hx
        obtain ⟨c, rfl⟩ := isFlt_ok hfl.2 hy
        obtain ⟨res, hres⟩ := hF.bin op fl k a c hisf
        exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt k res, by simpa [fbinLane, choose] using hres, RegOK.mkFlt res⟩⟩
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
    cases sx with
    | conc ux =>
      cases ux with
      | poison tx => exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), h1 tx hx, RegOK.mkConc _⟩⟩
      | _ =>
        cases sy with
        | conc uy =>
          cases uy with
          | poison ty => exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), h2 ty hy, RegOK.mkConc _⟩⟩
          | _ => exact hgen
        | _ => exact hgen
    | _ =>
      cases sy with
      | conc uy =>
        cases uy with
        | poison ty => exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), h2 ty hy, RegOK.mkConc _⟩⟩
        | _ => exact hgen
      | _ => exact hgen
  · have hfo' : isFltOp op = false := by cases h : isFltOp op <;> simp_all
    simp only [hfo', Bool.not_false, ↓reduceIte]; trivial

private def fnegLaneVal (ops : Ops σ) (fl : Flags) (k : FKind) (vx : Val) : R Val :=
  match vx with | .poison _ => pure (.poison (.float k)) | _ => ops.fneg fl k (choose vx)

theorem sfnegLane_ok (hF : FltOK ops) (ins : PI) (b : B) (fl : Flags) (k : FKind)
    {sx : SV} {vx : Val} (hx : RegOK V sx vx) :
    LaneOK E tgt ins V bF b (fnegLaneVal ops fl k vx) (sfnegLane b k sx) := by
  unfold sfnegLane
  cases sx with
  | conc u =>
    simp only [RegOK] at hx; subst hx
    cases vx with
    | poison t => exact ⟨B.le_refl _, rfl, fun _ => ⟨.poison (.float k), rfl, RegOK.mkConc _⟩⟩
    | flt k' bits =>
      dsimp only
      by_cases hfl : (SV.conc (.flt k' bits)).isFlt k = true
      · simp only [hfl, ↓reduceIte]
        obtain ⟨b0, hb0⟩ := isFlt_ok (V := V) hfl (RegOK.mkConc (.flt k' bits))
        cases hb0
        obtain ⟨res, hres⟩ := hF.neg fl k bits
        exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt k res, by simpa [fnegLaneVal, choose] using hres, RegOK.mkFlt res⟩⟩
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
    | _ => simp [SV.isFlt]; trivial
  | flt k' =>
    dsimp only
    by_cases hfl : (SV.flt k').isFlt k = true
    · simp only [hfl, ↓reduceIte]
      obtain ⟨bits, rfl⟩ := isFlt_ok hfl hx
      obtain ⟨res, hres⟩ := hF.neg fl k bits
      exact ⟨B.le_refl _, rfl, fun _ => ⟨.flt k res, by simpa [fnegLaneVal, choose] using hres, RegOK.mkFlt res⟩⟩
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; trivial
  | _ => simp [SV.isFlt]; trivial

private theorem saddOverflow_false_toInt {w : Nat} (hw : 0 < w) (x y : BitVec w)
    (h : x.saddOverflow y = false) : (x + y).toInt = x.toInt + y.toInt := by
  have h1 := saddOvf_bv hw x y
  rw [h] at h1
  simp only [Bool.not_eq_false', beq_iff_eq] at h1
  have hsx : (x.signExtend (w + 1)).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hsy : (y.signExtend (w + 1)).toInt = y.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hse : ((x + y).signExtend (w + 1)).toInt = (x + y).toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hpow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    cases w with | zero => omega | succ k => simp [Int.pow_succ, Int.mul_comm]
  have hx1 := BitVec.le_toInt x; have hx2 := @BitVec.toInt_lt _ x
  have hy1 := BitVec.le_toInt y; have hy2 := @BitVec.toInt_lt _ y
  have hadd : (x.signExtend (w + 1) + y.signExtend (w + 1)).toInt = x.toInt + y.toInt := by
    rw [BitVec.toInt_add, hsx, hsy]
    have hp : ((2 ^ (w + 1) : Nat) : Int) = 2 * (2 : Int) ^ w := by simp [Nat.pow_succ, Int.mul_comm]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [← hse, ← h1, hadd]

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
        have hmap : (idx.map (fetch regs)).any isUnset = (idx.map (sfetch s.regs)).any (·.unset) := by
          rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
          constructor
          · rintro ⟨i, hi, h1⟩
            have hi' : i < idx.size := by simpa using hi
            refine ⟨i, by simpa using hi', ?_⟩
            simp only [Array.getElem_map] at h1 ⊢
            rw [(hr.fetch idx[i]).unset]; exact h1
          · rintro ⟨i, hi, h1⟩
            have hi' : i < idx.size := by simpa using hi
            refine ⟨i, by simpa using hi', ?_⟩
            simp only [Array.getElem_map] at h1 ⊢
            rw [← (hr.fetch idx[i]).unset]; exact h1
        rw [← (hr.fetch base).unset, hmap]; exact hu
      simp only [pvK, hu', ↓reduceIte]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    by_cases hud : ((sfetch s.regs base).hasUndef || (idx.map (sfetch s.regs)).any (·.hasUndef)) = true
    · simp only [hud, ↓reduceIte]; trivial
    · simp only [hud, Bool.false_eq_true, ↓reduceIte]
      have hub : (sfetch s.regs base).hasUndef = false := by
        revert hud; cases (sfetch s.regs base).hasUndef <;> simp
      have hui : (idx.map (sfetch s.regs)).any (·.hasUndef) = false := by
        revert hud; cases (idx.map (sfetch s.regs)).any (·.hasUndef) <;> simp
      have hunb : (sfetch s.regs base).unset = false := unset_false_of_hasUndef_false hub
      have huni : (idx.map (sfetch s.regs)).any (·.unset) = false := by
        rw [Bool.eq_false_iff]; intro ha
        rw [Array.any_eq_true] at ha
        obtain ⟨i, hi, h1⟩ := ha
        have hi' : i < idx.size := by simpa using hi
        simp only [Array.getElem_map] at h1
        have h2 : (idx.map (sfetch s.regs)).any (·.hasUndef) = true := by
          rw [Array.any_eq_true]
          refine ⟨i, hi, ?_⟩
          simp only [Array.getElem_map]
          cases hd : (sfetch s.regs idx[i]).hasUndef
          · exact absurd h1 (by rw [unset_false_of_hasUndef_false hd]; decide)
          · rfl
        rw [h2] at hui; cases hui
      have hisUnsetFalse : ∀ regs, RegsOK V s.regs regs →
          (isUnset (fetch regs base) || (idx.map (fetch regs)).any isUnset) = false := by
        intro regs hr
        have h1 : isUnset (fetch regs base) = false := by rw [← (hr.fetch base).unset]; exact hunb
        have h2 : (idx.map (fetch regs)).any isUnset = false := by
          rw [Bool.eq_false_iff]; intro ha
          rw [Array.any_eq_true] at ha
          obtain ⟨i, hi, h3⟩ := ha
          simp only [Array.getElem_map] at h3
          have h4 : (idx.map (sfetch s.regs)).any (·.unset) = true := by
            rw [Array.any_eq_true]
            exact ⟨i, by simpa using hi, by simp only [Array.getElem_map]; rw [(hr.fetch _).unset]; exact h3⟩
          rw [h4] at huni; cases huni
        simp only [h1, h2, Bool.or_false]
      have hisUndefFalse : ∀ regs, RegsOK V s.regs regs → (idx.map (fetch regs)).any Eval.hasUndef = false := by
        intro regs hr
        rw [Bool.eq_false_iff]; intro ha
        rw [Array.any_eq_true] at ha
        obtain ⟨i, hi, h3⟩ := ha
        have hi' : i < idx.size := by simpa using hi
        simp only [Array.getElem_map] at h3
        have h4 : (sfetch s.regs idx[i]).hasUndef = false := by
          cases hd : (sfetch s.regs idx[i]).hasUndef
          · rfl
          · exfalso
            have : (idx.map (sfetch s.regs)).any (·.hasUndef) = true :=
              Array.any_eq_true.mpr ⟨i, by simpa using hi', by simp [hd]⟩
            rw [this] at hui; cases hui
        rw [(hr.fetch _).hasUndef_false h4] at h3; cases h3
      by_cases hpz : ((sfetch s.regs base).isPoison || (idx.map (sfetch s.regs)).any (·.isPoison)) = true
      · simp only [hpz, ↓reduceIte]
        exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
          refine ⟨pz, RegOK.mkConc pz, ?_⟩
          rw [step_pure ops p s regs st cm (os := #[base] ++ idx) (by rw [hop]; rfl), hop]
          simp only [pvK, hisUnsetFalse regs hr, Bool.false_eq_true, ↓reduceIte]
          have hpb : (isPoison (fetch regs base) || (idx.map (fetch regs)).any isPoison) = true := by
            rcases Bool.or_eq_true_iff.mp hpz with hb | hi
            · cases hsb : sfetch s.regs base with
              | conc u =>
                rw [hsb] at hb
                cases u <;> simp [SV.isPoison] at hb
                rw [fetch_conc hsb hr]; simp [isPoison]
              | _ => rw [hsb] at hb; simp [SV.isPoison] at hb
            · rw [Array.any_eq_true] at hi
              obtain ⟨i, hi', hp'⟩ := hi
              have hi'' : i < idx.size := by simpa using hi'
              simp only [Array.getElem_map] at hp'
              apply Bool.or_eq_true_iff.mpr; right
              rw [Array.any_eq_true]
              refine ⟨i, by simpa using hi'', ?_⟩
              simp only [Array.getElem_map]
              cases hsi : sfetch s.regs idx[i] with
              | conc u =>
                rw [hsi] at hp'
                cases u <;> simp [SV.isPoison] at hp'
                rw [fetch_conc hsi hr]; rfl
              | _ => rw [hsi] at hp'; simp [SV.isPoison] at hp'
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
                  (Concrete.gep E.layout srcTy (.ptr as q) (idx.map (fetch regs))) 0 := by
            intro regs st cm hr as q hfb hint
            rw [step_pure ops p s regs st cm (os := #[base] ++ idx) (by rw [hop]; rfl), hop]
            simp only [pvK, hisUnsetFalse regs hr, Bool.false_eq_true, ↓reduceIte]
            rw [hfb]
            have hnp : (idx.map (fetch regs)).any isPoison = false := by
              rw [Bool.eq_false_iff]; intro ha
              rw [Array.any_eq_true] at ha
              obtain ⟨i, hi, hp⟩ := ha
              obtain ⟨w, x, hx⟩ := hint i hi
              rw [hx] at hp; simp [isPoison] at hp
            have hch : (idx.map (fetch regs)).map choose = idx.map (fetch regs) := by
              apply Array.ext (by simp)
              intro i h1 h2
              simp only [Array.getElem_map]
              obtain ⟨w, x, hx⟩ := hint i h2
              simp only [Array.getElem_map] at hx
              rw [hx]; rfl
            simp only [isPoison, hnp, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hisUndefFalse regs hr, undefNote, hch, hG.gep]
          have hidxInt : ∀ regs, RegsOK V s.regs regs →
              b.le b1 ∧ b1.vars = b.vars ∧
              (b1.le bF → ∀ as q, Concrete.gep E.layout srcTy (.ptr as q) (idx.map (fetch regs)) =
                .ok (.ptr as ⟨q.alloc, q.off + (d.val V 64).toInt⟩)) ∧
              (∀ i (hi : i < (idx.map (fetch regs)).size), ∃ w x, (idx.map (fetch regs))[i] = .int w x) := by
            intro regs hr
            have hlen : (idx.map (sfetch s.regs)).toList.length = (idx.map (fetch regs)).toList.length := by simp
            have hall : ∀ i (h1 : i < (idx.map (sfetch s.regs)).toList.length)
                (h2 : i < (idx.map (fetch regs)).toList.length),
                RegOK V (idx.map (sfetch s.regs)).toList[i] (idx.map (fetch regs)).toList[i] := by
              intro i h1 h2
              have hi' : i < idx.size := by simp at h1; exact h1
              simp only [Array.getElem_toList, Array.getElem_map]
              exact hr.fetch idx[i]
            obtain ⟨hl1, hv1, hgep⟩ := sgepDelta_ok G E.layout hlen hall hdelta
            refine ⟨hl1, hv1, fun hle as q => ?_, fun i hi => ?_⟩
            · have h := hgep hle as q
              rw [Array.toArray_toList] at h
              exact h
            -- Each index in `sgepDelta` must be concrete/symbolic int (via `sgepDelta` structure)
            -- Even simpler: prove from `sgepDelta` directly that `sv` is `.int` or `.conc (.int ..)`
            have hlist : ∀ (svs : List SV) (vs : List Val) (b0 b' : B) (t : Ty) (out : Arg),
                svs.length = vs.length →
                (∀ j (h1 : j < svs.length) (h2 : j < vs.length), RegOK V svs[j] vs[j]) →
                sgepDelta E.layout b0 t svs = some (b', out) →
                ∀ j (hj : j < vs.length), ∃ w x, vs[j] = .int w x := by
              have hrest : ∀ fuel b0 t (svs : List SV) (vs : List Val) acc b' out,
                  svs.length = vs.length →
                  (∀ j (h1 : j < svs.length) (h2 : j < vs.length), RegOK V svs[j] vs[j]) →
                  sgepRest E.layout fuel b0 t svs acc = some (b', out) →
                  ∀ j (hj : j < vs.length), ∃ w x, vs[j] = .int w x := by
                intro fuel
                induction fuel with
                | zero =>
                  intro _ _ svs vs _ _ _ hln _ hr j hj
                  cases svs with
                  | nil => cases vs with | nil => cases hj | cons _ _ => simp at hln
                  | cons _ _ => simp [sgepRest] at hr
                | succ fuel ih =>
                  intro b0 t svs vs acc b' out hln ha hr j hj
                  cases svs with
                  | nil => cases vs with | nil => cases hj | cons _ _ => simp at hln
                  | cons sv rest =>
                    cases vs with
                    | nil => simp at hln
                    | cons v vrest =>
                      have hv0 := ha 0 (by simp) (by simp)
                      have ha' : ∀ k (h1 : k < rest.length) (h2 : k < vrest.length), RegOK V rest[k] vrest[k] :=
                        fun k h1 h2 => ha (k + 1) (by simpa using h1) (by simpa using h2)
                      unfold sgepRest at hr
                      cases hres : E.layout.resolve t <;> simp only [hres] at hr
                      case struct fs packed =>
                        cases sv with
                        | conc u =>
                          simp only [List.getElem_cons_zero, RegOK] at hv0; subst hv0
                          cases v with
                          | int w x =>
                            simp only at hr
                            split at hr
                            · cases hfk : fs[(x &&& mask w).toNat]? <;> simp only [hfk] at hr
                              · cases hr
                              · cases hfo : E.layout.fieldOffsets fs packed <;> simp only [hfo] at hr
                                · cases hr
                                · cases j with
                                  | zero => exact ⟨w, x, rfl⟩
                                  | succ j' => exact ih _ _ rest vrest _ b' out (by simpa using hln) ha' hr j' (by simpa using hj)
                            · cases hr
                          | _ => simp at hr
                        | _ => simp at hr
                      case arr n e =>
                        cases hie : E.layout.info e <;> simp only [hie] at hr
                        · cases hr
                        · cases hix : sgepIdx64 b0 sv <;> simp only [hix] at hr
                          · cases hr
                          · obtain ⟨_, _, w, x, hv, _, _, _⟩ := sgepIdx64_ok G hix hv0
                            cases j with
                            | zero => exact ⟨w, x, hv⟩
                            | succ j' => exact ih _ _ rest vrest _ b' out (by simpa using hln) ha' hr j' (by simpa using hj)
                      case vec n e =>
                        split at hr
                        · cases hr
                        · cases hie : E.layout.info e <;> simp only [hie] at hr
                          · cases hr
                          · cases hix : sgepIdx64 b0 sv <;> simp only [hix] at hr
                            · cases hr
                            · obtain ⟨_, _, w, x, hv, _, _, _⟩ := sgepIdx64_ok G hix hv0
                              cases j with
                              | zero => exact ⟨w, x, hv⟩
                              | succ j' => exact ih _ _ rest vrest _ b' out (by simpa using hln) ha' hr j' (by simpa using hj)
                      all_goals cases hr
              intro svs vs b0 b' t out hln ha hd j hj
              cases svs with
              | nil => cases vs with | nil => cases hj | cons _ _ => simp at hln
              | cons sv rest =>
                cases vs with
                | nil => simp at hln
                | cons v vrest =>
                  unfold sgepDelta at hd
                  cases hi0 : E.layout.info t <;> simp only [hi0] at hd
                  · cases hd
                  · cases hix : sgepIdx64 b0 sv <;> simp only [hix] at hd
                    · cases hd
                    · obtain ⟨_, _, w, x, hv, _, _, _⟩ := sgepIdx64_ok G hix (ha 0 (by simp) (by simp))
                      cases j with
                      | zero => exact ⟨w, x, hv⟩
                      | succ j' =>
                        exact hrest layoutFuel _ t rest vrest _ b' out (by simpa using hln)
                          (fun k h1 h2 => ha (k + 1) (by simpa using h1) (by simpa using h2)) hd j' (by simpa using hj)
            simpa using hlist _ _ b b1 srcTy d hlen hall hdelta i (by simpa using hi)
          obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
          obtain ⟨hl1, hv1, _, _⟩ := hidxInt regs0 hr0
          cases hsb : sfetch s.regs base with
          | conc u =>
            cases u with
            | ptr as q =>
              exact sput_ok hl1 hv1 fun hle regs st cm hr _ _ => by
                obtain ⟨_, _, hgep, hint⟩ := hidxInt regs hr
                have hfb := fetch_conc hsb hr
                refine ⟨.ptr as ⟨q.alloc, q.off + (d.val V 64).toInt⟩, by simp [RegOK], ?_⟩
                rw [hstepGep regs st cm hr as q hfb hint, hgep hle as q]
            | _ => trivial
          | ptr as alloc baseOff off1 =>
            cases hov : b1.saddOvf 64 off1 d with | mk b2 ov =>
            obtain ⟨hl2, hv2, hovVal⟩ := B.saddOvf_ok G b1 (by omega : 0 < 64) off1 d
            rw [hov] at hl2 hv2 hovVal
            dsimp only at hl2 hv2 hovVal
            simp only [hov]
            by_cases hbit : b2.bit ov = true
            · simp only [hbit, ↓reduceIte]; trivial
            · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
              cases hnov : b2.node { op := .not, w := 1, a := ov } with | mk b3 nov =>
              cases hoff : (b3.assume nov).node { op := .add, w := 64, a := off1, b := d } with | mk b4 off' =>
              obtain ⟨hl3, hv3⟩ := B.le_node_eq hnov
              obtain ⟨hl4, hv4⟩ := B.le_node_eq hoff
              refine sput_ok (B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans (B.le_assume _ _) hl4))))
                (by rw [hv4]; simp [B.assume, hv3, hv2, hv1]) fun hle regs st cm hr _ _ => ?_
              obtain ⟨_, _, hgep, hint⟩ := hidxInt regs hr
              have hfb : fetch regs base = .ptr as ⟨alloc, baseOff + (off1.val V 64).toInt⟩ := by
                have := hr.fetch base; rw [hsb] at this; simpa [RegOK] using this
              have hle3a : (b3.assume nov).le bF := B.le_trans hl4 hle
              have hle2 : b2.le bF := B.le_trans hl3 (B.le_of_assume hle3a)
              have hle1 : b1.le bF := B.le_trans hl2 hle2
              have h0 : (ov.val V 1).getLsbD 0 = false := by
                have ha := G.assumed hle3a
                have hnval := G.val_node hnov (B.le_of_assume hle3a) 1
                simp only [holds, hnval, Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_not] at ha
                simpa using ha
              rw [hovVal hle2] at h0
              have hoffVal : off'.val V 64 = off1.val V 64 + d.val V 64 := by
                rw [G.val_node hoff hle 64]; rfl
              have htoInt : (off'.val V 64).toInt = (off1.val V 64).toInt + (d.val V 64).toInt := by
                rw [hoffVal]; exact saddOverflow_false_toInt (by omega) _ _ h0
              refine ⟨.ptr as ⟨alloc, baseOff + (off'.val V 64).toInt⟩, by simp [RegOK], ?_⟩
              rw [hstepGep regs st cm hr as _ hfb hint, hgep hle1 as _]
              simp only [htoInt, Int.add_assoc]
          | _ => trivial

private theorem regsOK_getElem! {sxs : Array SV} {cxs : Array Val}
    (h : RegsOK V sxs cxs) (k : Nat) : RegOK V sxs[k]! cxs[k]! := by
  by_cases hk : k < sxs.size
  · have hk' : k < cxs.size := h.1 ▸ hk
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hk, hk',
      Array.getElem?_eq_getElem, Option.getD_some]
    exact h.2 k hk hk'
  · have hk' : ¬ k < cxs.size := h.1 ▸ hk
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (Nat.le_of_not_lt hk),
      Array.getElem?_eq_none (Nat.le_of_not_lt hk'), Option.getD_none]
    exact RegOK.mkConc default

private theorem regsOK_set! {sxs : Array SV} {cxs : Array Val} {sv : SV} {cv : Val}
    (h : RegsOK V sxs cxs) (hv : RegOK V sv cv) (i : Nat) :
    RegsOK V (sxs.set! i sv) (cxs.set! i cv) := by
  simpa [Array.set!_eq_setIfInBounds] using h.set hv i

private theorem sShuffleFill_ok {sas sbs : Array SV} {cas cbs : Array Val}
    {mask : Array (Option Nat)} {ud : Val} {keep : Nat}
    (ha : RegsOK V sas cas) (hb : RegsOK V sbs cbs) :
    ∀ rem i sout cout, rem = mask.size - i → RegsOK V sout cout →
    match sShuffleFill sas sbs mask (.conc ud) keep i sout,
          shuffleFill cas cbs mask ud keep i cout with
    | some sr, some cr => RegsOK V sr cr
    | none, none => True
    | _, _ => False := by
  intro rem
  induction rem with
  | zero =>
    intro i sout cout hrem hout
    have hnlt : ¬ i < mask.size := by omega
    unfold sShuffleFill shuffleFill
    simp only [hnlt, ↓reduceDIte]
    exact hout
  | succ rem ih =>
    intro i sout cout hrem hout
    by_cases hi : i < mask.size
    · unfold sShuffleFill shuffleFill
      simp only [hi, ↓reduceDIte, ha.1, hb.1]
      cases mask[i] with
      | none =>
        by_cases hk : (keep != 0) = true
        · simp only [hk, ↓reduceIte]
          exact ih (i + 1) _ _ (by omega) (regsOK_set! hout (RegOK.mkConc ud) i)
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          exact ih (i + 1) _ _ (by omega) hout
      | some k =>
        by_cases hk1 : k < cas.size
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : (keep == 2 && k == i) = true
          · simp only [hk2, ↓reduceIte]
            exact ih (i + 1) _ _ (by omega) hout
          · simp only [hk2, Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) _ _ (by omega) (regsOK_set! hout (regsOK_getElem! ha k) i)
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : k < cas.size + cbs.size
          · simp only [hk2, ↓reduceIte]
            by_cases hk3 : (keep == 1 && k == cas.size + i) = true
            · simp only [hk3, ↓reduceIte]
              exact ih (i + 1) _ _ (by omega) hout
            · simp only [hk3, Bool.false_eq_true, ↓reduceIte]
              exact ih (i + 1) _ _ (by omega) (regsOK_set! hout (regsOK_getElem! hb (k - cas.size)) i)
          · simp only [hk2, ↓reduceIte]
    · unfold sShuffleFill shuffleFill
      simp only [hi, ↓reduceDIte]
      exact hout

private theorem sShuffleVal_ok {sas sbs : Array SV} {cas cbs : Array Val}
    {sh : Shuf} {ud : Val} (ha : RegsOK V sas cas) (hb : RegsOK V sbs cbs) :
    match sShuffleVal sas sbs sh (.conc ud), shuffleVal cas cbs sh ud with
    | some sv, some cv => RegOK V sv cv
    | none, none => True
    | _, _ => False := by
  unfold sShuffleVal shuffleVal
  simp only [ha.1, hb.1]
  by_cases hir : (sh.inRange && cas.size == sh.n1 && cbs.size == sh.n2) = true
  · simp only [hir, ↓reduceIte]
    have hbase : RegsOK V
        (if sh.keep == 1 then sbs else if sh.keep == 2 then sas else Array.replicate sh.mask.size (.conc ud))
        (if sh.keep == 1 then cbs else if sh.keep == 2 then cas else Array.replicate sh.mask.size ud) := by
      split
      · exact hb
      · split
        · exact ha
        · refine ⟨by simp, fun i h1 h2 => ?_⟩
          simp [RegOK]
    have hfold : ∀ (l : List (Nat × Option Nat)) (sout : Array SV) (cout : Array Val),
        RegsOK V sout cout →
        RegsOK V
          (l.foldl (fun out (im : Nat × Option Nat) => out.set! im.1 (match im.2 with
            | some k => if k < sh.n1 then sas[k]! else sbs[k - sh.n1]!
            | none => .conc ud)) sout)
          (l.foldl (fun out (im : Nat × Option Nat) => out.set! im.1 (match im.2 with
            | some k => if k < sh.n1 then cas[k]! else cbs[k - sh.n1]!
            | none => ud)) cout) := by
      intro l
      induction l with
      | nil => intro _ _ h; exact h
      | cons im l ih =>
        intro sout cout h
        simp only [List.foldl_cons]
        apply ih
        apply regsOK_set! h
        cases im.2 with
        | none => exact RegOK.mkConc ud
        | some k =>
          by_cases hkn : k < sh.n1
          · simp only [hkn, ↓reduceIte]; exact regsOK_getElem! ha k
          · simp only [hkn, ↓reduceIte]; exact regsOK_getElem! hb (k - sh.n1)
    have hres := hfold sh.sets.toList _ _ hbase
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact RegOK.mkVec hres
  · simp only [hir, Bool.false_eq_true, ↓reduceIte]
    unfold sShuffleValGen shuffleValGen
    simp only [ha.1, hb.1]
    let keep : Nat := if sh.mask.size > 0 && sh.mask.size == cbs.size && sh.mask[sh.mask.size - 1]?.getD none == some (cas.size + sh.mask.size - 1) then 1
      else if sh.mask.size > 0 && sh.mask.size == cas.size && sh.mask[sh.mask.size - 1]?.getD none == some (sh.mask.size - 1) then 2 else 0
    let sout0 : Array SV := if keep == 1 then sbs else if keep == 2 then sas else Array.replicate sh.mask.size (.conc ud)
    let cout0 : Array Val := if keep == 1 then cbs else if keep == 2 then cas else Array.replicate sh.mask.size ud
    have hbase : RegsOK V sout0 cout0 := by
      dsimp only [sout0, cout0]
      split
      · exact hb
      · split
        · exact ha
        · exact ⟨by simp, fun i _ _ => by simp [RegOK]⟩
    have hf := sShuffleFill_ok (V := V) (mask := sh.mask) (ud := ud) (keep := keep)
      ha hb sh.mask.size 0 sout0 cout0 (by omega) hbase
    change match (sShuffleFill sas sbs sh.mask (.conc ud) keep 0 sout0).map SV.vec,
                 (shuffleFill cas cbs sh.mask ud keep 0 cout0).map Val.vec with
      | some sv, some cv => RegOK V sv cv
      | none, none => True
      | _, _ => False
    cases h1 : sShuffleFill sas sbs sh.mask (.conc ud) keep 0 sout0 with
    | none =>
      cases h2 : shuffleFill cas cbs sh.mask ud keep 0 cout0 with
      | none => trivial
      | some cr => simp only [h1, h2] at hf
    | some sr =>
      cases h2 : shuffleFill cas cbs sh.mask ud keep 0 cout0 with
      | none => simp only [h1, h2] at hf
      | some cr => simp only [h1, h2] at hf; exact RegOK.mkVec hf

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
      obtain ⟨ces, rfl, hre⟩ := regOK_asAgg h ha
      by_cases hi : i < ses.size
      · have hi' : i < ces.size := hre.1 ▸ hi
        simp only [hi, hi', ↓reduceDIte]
        exact sExtractVal_ok is (hre.2 i hi hi')
      · have hi' : ¬ i < ces.size := hre.1 ▸ hi
        simp only [hi, hi', ↓reduceDIte]
        rfl
    | none =>
      have hna := asAgg_none_not_agg h ha
      cases hcv : cv with
      | agg ces => exact absurd hcv (hna ces)
      | _ => rfl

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
      obtain ⟨ces, rfl, hre⟩ := regOK_asAgg h ha
      by_cases hi : i < ses.size
      · have hi' : i < ces.size := hre.1 ▸ hi
        simp only [hi, hi', ↓reduceDIte]
        have hih := sInsertVal_ok is (hre.2 i hi hi') he
        cases h1 : sInsertVal ses[i] is se <;> cases h2 : insertVal ces[i] is ce <;>
          simp [h1, h2, bind, Except.bind, pure, Except.pure] at hih ⊢
        · exact hih
        · refine RegOK.mkAgg ⟨by simp [hre.1], fun j hj1 hj2 => ?_⟩
          by_cases hji : j = i
          · subst hji; simp [hih]
          · simp [Array.getElem_set, Ne.symm hji, hre.2 j (by simpa using hj1) (by simpa using hj2)]
      · have hi' : ¬ i < ces.size := hre.1 ▸ hi
        simp only [hi, hi', ↓reduceDIte]
        rfl
    | none =>
      have hna := asAgg_none_not_agg h ha
      cases hcv : cv with
      | agg ces => exact absurd hcv (hna ces)
      | _ => rfl

theorem ssym_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B) :
    StepOK ops p E tgt ans fa V bF hP s m b (ssym E tgt (insAt p s.fn s.pc) s m b) := by
  unfold ssym
  cases hop : (insAt p s.fn s.pc).op
  case ibin op fl lane a c => exact sibin_ok hI G s m b hop
  case icmp pr lane a c => exact sicmp_ok hI G s m b hop
  case cast op fl src dst a pz => exact scast_ok hI hF hG G s m b hop
  case select c a d pz => exact sselect_ok G s m b hop
  case gep srcTy fl base idx pz => exact sgep_ok hG G s m b hop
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
        have hux : (sfetch s.regs a).hasUndef = false := by revert hp; cases (sfetch s.regs a).hasUndef <;> simp
        have hpx : (sfetch s.regs a).poisoned = false := by revert hp; cases (sfetch s.regs a).poisoned <;> simp
        have hun : (sfetch s.regs a).unset = false := unset_false_of_hasUndef_false hux
        exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
          refine ⟨fetch regs a, hr.fetch a, ?_⟩
          rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
          have hu' : isUnset (fetch regs a) = false := by rw [← (hr.fetch a).unset]; exact hun
          have hvu : valHasUndef (fetch regs a) = false := (hr.fetch a).valHasUndef ▸ hux
          have hvp : poisoned (fetch regs a) = false := (hr.fetch a).poisoned ▸ hpx
          simp [pvK, hu', hasPoisonOrUndef_false hvu hvp, freezeVal_clean hvu hvp, undefNote]
  case fbin op fl k a c =>
    dsimp only
    by_cases hu : ((sfetch s.regs a).unset || (sfetch s.regs c).unset) = true
    · simp only [hu, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
        have hu' : (isUnset (fetch regs a) || isUnset (fetch regs c)) = true := by
          rw [← (hr.fetch a).unset, ← (hr.fetch c).unset]; exact hu
        simp only [pvK]
        cases ha : fetch regs a <;> cases hc : fetch regs c
        case flt.flt => rw [ha, hc] at hu'; simp [isUnset] at hu'
        all_goals rw [ha, hc] at hu'; simp [hu']
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hud : ((sfetch s.regs a).hasUndef || (sfetch s.regs c).hasUndef) = true
      · simp only [hud, ↓reduceIte]; trivial
      · simp only [hud, Bool.false_eq_true, ↓reduceIte]
        have hux : (sfetch s.regs a).hasUndef = false := by revert hud; cases (sfetch s.regs a).hasUndef <;> simp
        have huy : (sfetch s.regs c).hasUndef = false := by revert hud; cases (sfetch s.regs c).hasUndef <;> simp
        have hun1 : (sfetch s.regs a).unset = false := unset_false_of_hasUndef_false hux
        have hun2 : (sfetch s.regs c).unset = false := unset_false_of_hasUndef_false huy
        have hstep : ∀ regs st cm, RegsOK V s.regs regs →
            step ops p nh (s.th regs st) cm () =
              cput s regs st (insAt p s.fn s.pc) cm
                (lift2 (fbinLane ops op fl k) (fetch regs a) (fetch regs c)) 0 := by
          intro regs st cm hr
          rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
          have hu1 : isUnset (fetch regs a) = false := by rw [← (hr.fetch a).unset]; exact hun1
          have hu2 : isUnset (fetch regs c) = false := by rw [← (hr.fetch c).unset]; exact hun2
          have hd1 : Eval.hasUndef (fetch regs a) = false := (hr.fetch a).hasUndef_false hux
          have hd2 : Eval.hasUndef (fetch regs c) = false := (hr.fetch c).hasUndef_false huy
          simp only [pvK]
          cases ha : fetch regs a <;> cases hc : fetch regs c
          case flt.flt => simp [lift2, fbinLane, choose]
          all_goals rw [ha] at hu1 hd1; rw [hc] at hu2 hd2; simp [hu1, hu2, hd1, hd2, undefNote]
        cases hva : (sfetch s.regs a).asVec with
        | some xs =>
          cases hvc : (sfetch s.regs c).asVec with
          | some ys =>
            have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
                ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                  LaneOK E tgt (insAt p s.fn s.pc) V bF b cf (sVecBin (sfbinLane · op k) b xs ys) := by
              intro regs st cm hr _ _
              obtain ⟨cvs, hfa, hrx⟩ := regOK_asVec (hr.fetch a) hva
              obtain ⟨dvs, hfc, hry⟩ := regOK_asVec (hr.fetch c) hvc
              refine ⟨lift2 (fbinLane ops op fl k) (.vec cvs) (.vec dvs),
                by rw [hstep regs st cm hr, hfa, hfc], ?_⟩
              exact sVecBin_ok _ _ hrx hry fun b0 i h1 h2 h1' h2' =>
                sfbinLane_ok hF (insAt p s.fn s.pc) b0 op fl k (hrx.2 i h1 h1') (hry.2 i h2 h2')
            have hmono : LaneMono b (sVecBin (sfbinLane · op k) b xs ys) := by
              obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
              obtain ⟨cvs, _, hrx⟩ := regOK_asVec (hr0.fetch a) hva
              obtain ⟨dvs, _, hry⟩ := regOK_asVec (hr0.fetch c) hvc
              exact (sVecBin_ok (E := E) (tgt := tgt) (ins := insAt p s.fn s.pc) (bF := bF) (b := b)
                _ (fbinLane ops op fl k) hrx hry fun b0 i h1 h2 h1' h2' =>
                  sfbinLane_ok hF (insAt p s.fn s.pc) b0 op fl k (hrx.2 i h1 h1') (hry.2 i h2 h2')).mono
            exact finishLane_ok hmono hlane
          | none => trivial
        | none =>
          cases hvc : (sfetch s.regs c).asVec with
          | some _ => trivial
          | none =>
            have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
                ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                  LaneOK E tgt (insAt p s.fn s.pc) V bF b cf
                    (sfbinLane b op k (sfetch s.regs a) (sfetch s.regs c)) := by
              intro regs st cm hr _ _
              have hnv1 := asVec_none_not_vec (hr.fetch a) hva
              have hnv2 := asVec_none_not_vec (hr.fetch c) hvc
              have hlift : lift2 (fbinLane ops op fl k) (fetch regs a) (fetch regs c) =
                  fbinLane ops op fl k (fetch regs a) (fetch regs c) := by
                cases h1 : fetch regs a <;> cases h2 : fetch regs c <;> simp [lift2]
                all_goals first | exact absurd h1 (hnv1 _) | exact absurd h2 (hnv2 _)
              refine ⟨fbinLane ops op fl k (fetch regs a) (fetch regs c),
                by rw [hstep regs st cm hr, hlift],
                sfbinLane_ok hF (insAt p s.fn s.pc) b op fl k (hr.fetch a) (hr.fetch c)⟩
            have hmono : LaneMono b (sfbinLane b op k (sfetch s.regs a) (sfetch s.regs c)) := by
              obtain ⟨vx, hvx⟩ := regOK_inhabited V (sfetch s.regs a)
              obtain ⟨vy, hvy⟩ := regOK_inhabited V (sfetch s.regs c)
              exact (sfbinLane_ok (E := E) (tgt := tgt) (bF := bF) hF (insAt p s.fn s.pc) b op fl k hvx hvy).mono
            exact finishLane_ok hmono hlane
  case fneg fl k a =>
    dsimp only
    by_cases hu : (sfetch s.regs a).unset = true
    · simp only [hu, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
        have hu' : isUnset (fetch regs a) = true := by rw [← (hr.fetch a).unset]; exact hu
        simp [pvK, hu']
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hud : (sfetch s.regs a).hasUndef = true
      · simp only [hud, ↓reduceIte]; trivial
      · simp only [hud, Bool.false_eq_true, ↓reduceIte]
        have hux : (sfetch s.regs a).hasUndef = false := by cases h : (sfetch s.regs a).hasUndef <;> simp_all
        have hun : (sfetch s.regs a).unset = false := unset_false_of_hasUndef_false hux
        have hstep : ∀ regs st cm, RegsOK V s.regs regs →
            step ops p nh (s.th regs st) cm () =
              cput s regs st (insAt p s.fn s.pc) cm (lift1 (fnegLaneVal ops fl k) (fetch regs a)) 0 := by
          intro regs st cm hr
          rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
          have hu' : isUnset (fetch regs a) = false := by rw [← (hr.fetch a).unset]; exact hun
          have hd' : Eval.hasUndef (fetch regs a) = false := (hr.fetch a).hasUndef_false hux
          simp only [pvK, hu', hd', Bool.false_eq_true, ↓reduceIte, undefNote]
          rfl
        cases hva : (sfetch s.regs a).asVec with
        | some xs =>
          have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
              ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                LaneOK E tgt (insAt p s.fn s.pc) V bF b cf (sVecUn (sfnegLane · k) b xs) := by
            intro regs st cm hr _ _
            obtain ⟨cvs, hfa, hrx⟩ := regOK_asVec (hr.fetch a) hva
            refine ⟨_, by rw [hstep regs st cm hr, hfa], ?_⟩
            simp only [lift1]
            exact sVecUn_ok _ _ hrx fun b0 i h1 h1' =>
              sfnegLane_ok hF (insAt p s.fn s.pc) b0 fl k (hrx.2 i h1 h1')
          have hmono : LaneMono b (sVecUn (sfnegLane · k) b xs) := by
            obtain ⟨regs0, hr0⟩ := regsOK_inhabited V s.regs
            obtain ⟨cvs, _, hrx⟩ := regOK_asVec (hr0.fetch a) hva
            exact (sVecUn_ok (E := E) (tgt := tgt) (ins := insAt p s.fn s.pc) (bF := bF) (b := b)
              _ (fnegLaneVal ops fl k)
              hrx fun b0 i h1 h1' => sfnegLane_ok hF (insAt p s.fn s.pc) b0 fl k (hrx.2 i h1 h1')).mono
          exact finishLane_ok hmono hlane
        | none =>
          have hlane : ∀ regs st cm, RegsOK V s.regs regs → StackOK V s.stack st → hP.rel V m s.sm cm →
              ∃ cf, step ops p nh (s.th regs st) cm () = cput s regs st (insAt p s.fn s.pc) cm cf 0 ∧
                LaneOK E tgt (insAt p s.fn s.pc) V bF b cf (sfnegLane b k (sfetch s.regs a)) := by
            intro regs st cm hr _ _
            have hnv := asVec_none_not_vec (hr.fetch a) hva
            have hlift : lift1 (fnegLaneVal ops fl k) (fetch regs a) = fnegLaneVal ops fl k (fetch regs a) := by
              cases h1 : fetch regs a <;> simp [lift1]
              exact absurd h1 (hnv _)
            refine ⟨_, by rw [hstep regs st cm hr, hlift],
              sfnegLane_ok hF (insAt p s.fn s.pc) b fl k (hr.fetch a)⟩
          have hmono : LaneMono b (sfnegLane b k (sfetch s.regs a)) := by
            obtain ⟨vx, hvx⟩ := regOK_inhabited V (sfetch s.regs a)
            exact (sfnegLane_ok (E := E) (tgt := tgt) (bF := bF) hF (insAt p s.fn s.pc) b fl k hvx).mono
          exact finishLane_ok hmono hlane
  case extractelement v i pz =>
    dsimp only
    cases hvv : (sfetch s.regs v).asVec with
    | none => trivial
    | some es =>
      cases hsi : sfetch s.regs i with
      | conc iv =>
        have hconc : ∀ (iv : Val), sfetch s.regs i = .conc iv → (∀ t, iv ≠ .poison t) →
            StepOK ops p E tgt ans fa V bF hP s m b
              (if Eval.hasUndef iv then .stop "undef operand" else
               match indexOf iv with
               | some k => sput (insAt p s.fn s.pc) s m b (es.getD k (.conc pz)) 0
               | none => sfault E tgt (insAt p s.fn s.pc) b (.unsupported "extractelement index")) := by
          intro iv hsi' hnp
          by_cases hnu : Eval.hasUndef iv = true
          · simp only [hnu, ↓reduceIte]; trivial
          · have hnu' : Eval.hasUndef iv = false := by cases h : Eval.hasUndef iv <;> simp_all
            simp only [hnu, Bool.false_eq_true, ↓reduceIte]
            cases hidx : indexOf iv with
            | some k =>
              exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
                obtain ⟨ces, hfv, hre⟩ := regOK_asVec (hr.fetch v) hvv
                have hgd : RegOK V (es.getD k (.conc pz)) (ces.getD k pz) := by
                  by_cases hk : k < es.size
                  · have hk' : k < ces.size := hre.1 ▸ hk
                    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
                      Array.getElem?_eq_getElem hk', Option.getD_some]
                    exact hre.2 k hk hk'
                  · have hk' : ¬ k < ces.size := hre.1 ▸ hk
                    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hk),
                      Array.getElem?_eq_none (Nat.le_of_not_lt hk'), Option.getD_none]
                    exact RegOK.mkConc pz
                refine ⟨ces.getD k pz, hgd, ?_⟩
                rw [step_pure ops p s regs st cm (os := #[v, i]) (by rw [hop]; rfl), hop]
                simp only [pvK, hfv, fetch_conc hsi' hr]
                cases iv with
                | poison t => exact absurd rfl (hnp t)
                | _ => simp [hidx, hnu', undefNote]; rfl
            | none =>
              exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
                obtain ⟨ces, hfv, _⟩ := regOK_asVec (hr.fetch v) hvv
                rw [step_pure ops p s regs st cm (os := #[v, i]) (by rw [hop]; rfl), hop]
                simp only [pvK, hfv, fetch_conc hsi' hr]
                cases iv with
                | poison t => exact absurd rfl (hnp t)
                | _ => simp [hidx]
        cases iv with
        | poison t =>
          exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
            obtain ⟨ces, hfv, _⟩ := regOK_asVec (hr.fetch v) hvv
            refine ⟨pz, RegOK.mkConc pz, ?_⟩
            rw [step_pure ops p s regs st cm (os := #[v, i]) (by rw [hop]; rfl), hop]
            simp [pvK, hfv, fetch_conc hsi hr]; rfl
        | _ => exact hconc _ hsi (fun _ h => by cases h)
      | int w ia =>
        dsimp only
        split
        · trivial
        · rename_i hw
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
          let k := (b.val w ia).toNat
          cases heq : b.node { op := .eq, w := 1, aw := w, a := ia, b := .imm k } with | mk b1 eq =>
          obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
          refine sput_ok (B.le_trans hl1 (B.le_assume _ _)) (by simpa using hv1) fun hle regs st cm hr _ _ => ?_
          obtain ⟨ces, hfv, hre⟩ := regOK_asVec (hr.fetch v) hvv
          have hfi : fetch regs i = .int w (u64 (ia.val V w)) := by
            have := hr.fetch i; rw [hsi] at this; simpa [RegOK] using this
          have ha := G.assumed hle
          have hvalEq := G.val_node heq (B.le_of_assume hle) 1
          simp only [holds, hvalEq, Node.sem, BitVec.setWidth_eq, Arg.val_imm] at ha
          have hiaEq : ia.val V w = BitVec.ofNat w k := by
            cases hbb : (ia.val V w == BitVec.ofNat w k)
            · simp [hbb] at ha
            · exact beq_iff_eq.mp hbb
          have hklt : k < 2 ^ w := (b.val w ia).isLt
          have htoNat : (u64 (ia.val V w)).toNat = k := by
            rw [hiaEq]
            simp only [u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hklt (Nat.pow_le_pow_right (by omega) hw.2))]
          have hgd : RegOK V (es.getD k (.conc pz)) (ces.getD k pz) := by
            by_cases hk : k < es.size
            · have hk' : k < ces.size := hre.1 ▸ hk
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
                Array.getElem?_eq_getElem hk', Option.getD_some]
              exact hre.2 k hk hk'
            · have hk' : ¬ k < ces.size := hre.1 ▸ hk
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hk),
                Array.getElem?_eq_none (Nat.le_of_not_lt hk'), Option.getD_none]
              exact RegOK.mkConc pz
          refine ⟨ces.getD k pz, hgd, ?_⟩
          rw [step_pure ops p s regs st cm (os := #[v, i]) (by rw [hop]; rfl), hop]
          simp [pvK, hfv, hfi, indexOf, htoNat, Eval.hasUndef, undefNote]; rfl
      | _ => trivial
  case insertelement v e i pz =>
    dsimp only
    by_cases hun : ((sfetch s.regs v).unset || (sfetch s.regs e).unset || (sfetch s.regs i).unset) = true
    · simp only [hun, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
        have hu' : (isUnset (fetch regs v) || isUnset (fetch regs e) || isUnset (fetch regs i)) = true := by
          rw [← (hr.fetch v).unset, ← (hr.fetch e).unset, ← (hr.fetch i).unset]; exact hun
        simp [pvK, hu']
    · have hunF : ((sfetch s.regs v).unset || (sfetch s.regs e).unset || (sfetch s.regs i).unset) = false :=
        Bool.eq_false_iff.mpr hun
      simp only [hunF, Bool.false_eq_true, ↓reduceIte]
      have mkHun : ∀ {regs : Array Val}, RegsOK V s.regs regs →
          (isUnset (fetch regs v) || isUnset (fetch regs e) || isUnset (fetch regs i)) = false := by
        intro regs hr
        rw [← (hr.fetch v).unset, ← (hr.fetch e).unset, ← (hr.fetch i).unset]; exact hunF
      cases hvv : (sfetch s.regs v).asVec with
      | none => trivial
      | some es =>
        cases hsi : sfetch s.regs i with
        | conc iv =>
          have hconc : ∀ (iv : Val), sfetch s.regs i = .conc iv → (∀ t, iv ≠ .poison t) →
              StepOK ops p E tgt ans fa V bF hP s m b
                (if Eval.hasUndef iv then .stop "undef operand" else
                 match indexOf iv with
                 | some k => sput (insAt p s.fn s.pc) s m b (if k < es.size then .vec (es.set! k (sfetch s.regs e)) else .conc pz) 0
                 | none => sfault E tgt (insAt p s.fn s.pc) b (.unsupported "insertelement index")) := by
            intro iv hsi' hnp
            by_cases hnu : Eval.hasUndef iv = true
            · simp only [hnu, ↓reduceIte]; trivial
            · have hnu' : Eval.hasUndef iv = false := by cases h : Eval.hasUndef iv <;> simp_all
              simp only [hnu, Bool.false_eq_true, ↓reduceIte]
              cases hidx : indexOf iv with
              | some k =>
                exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
                  obtain ⟨ces, hfv, hre⟩ := regOK_asVec (hr.fetch v) hvv
                  refine ⟨if k < ces.size then .vec (ces.set! k (fetch regs e)) else pz, ?_, ?_⟩
                  · rw [← hre.1]
                    by_cases hk : k < es.size
                    · simp only [hk, ↓reduceIte]
                      exact RegOK.mkVec (regsOK_set! hre (hr.fetch e) k)
                    · simp only [hk, ↓reduceIte]; exact RegOK.mkConc pz
                  · rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
                    have hu0 := mkHun hr
                    simp only [pvK]; rw [hu0]; simp only [Bool.false_eq_true, ↓reduceIte, hfv, fetch_conc hsi' hr]
                    cases iv with
                    | poison t => exact absurd rfl (hnp t)
                    | _ => simp [hidx, hnu', undefNote]; rfl
              | none =>
                exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
                  obtain ⟨ces, hfv, _⟩ := regOK_asVec (hr.fetch v) hvv
                  rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
                  have hu0 := mkHun hr
                  simp only [pvK]; rw [hu0]; simp only [Bool.false_eq_true, ↓reduceIte, hfv, fetch_conc hsi' hr]
                  cases iv with
                  | poison t => exact absurd rfl (hnp t)
                  | _ => simp [hidx]
          cases iv with
          | poison t =>
            exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
              obtain ⟨ces, hfv, _⟩ := regOK_asVec (hr.fetch v) hvv
              refine ⟨pz, RegOK.mkConc pz, ?_⟩
              rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
              have hu0 := mkHun hr
              simp only [pvK]; rw [hu0]; simp [hfv, fetch_conc hsi hr]; rfl
          | _ => exact hconc _ hsi (fun _ h => by cases h)
        | int w ia =>
          dsimp only
          split
          · trivial
          · rename_i hw
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
            let k := (b.val w ia).toNat
            cases heq : b.node { op := .eq, w := 1, aw := w, a := ia, b := .imm k } with | mk b1 eq =>
            obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
            refine sput_ok (B.le_trans hl1 (B.le_assume _ _)) (by simpa using hv1) fun hle regs st cm hr _ _ => ?_
            obtain ⟨ces, hfv, hre⟩ := regOK_asVec (hr.fetch v) hvv
            have hfi : fetch regs i = .int w (u64 (ia.val V w)) := by
              have := hr.fetch i; rw [hsi] at this; simpa [RegOK] using this
            have ha := G.assumed hle
            have hvalEq := G.val_node heq (B.le_of_assume hle) 1
            simp only [holds, hvalEq, Node.sem, BitVec.setWidth_eq, Arg.val_imm] at ha
            have hiaEq : ia.val V w = BitVec.ofNat w k := by
              cases hbb : (ia.val V w == BitVec.ofNat w k)
              · simp [hbb] at ha
              · exact beq_iff_eq.mp hbb
            have hklt : k < 2 ^ w := (b.val w ia).isLt
            have htoNat : (u64 (ia.val V w)).toNat = k := by
              rw [hiaEq]
              simp only [u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, UInt64.toNat_ofNat',
                Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hklt (Nat.pow_le_pow_right (by omega) hw.2))]
            refine ⟨if k < ces.size then .vec (ces.set! k (fetch regs e)) else pz, ?_, ?_⟩
            · change RegOK V (if k < es.size then .vec (es.set! k (sfetch s.regs e)) else .conc pz) _
              rw [← hre.1]
              by_cases hk : k < es.size
              · simp only [hk, ↓reduceIte]
                exact RegOK.mkVec (regsOK_set! hre (hr.fetch e) k)
              · simp only [hk, ↓reduceIte]; exact RegOK.mkConc pz
            · rw [step_pure ops p s regs st cm (os := #[v, e, i]) (by rw [hop]; rfl), hop]
              have hu0 := mkHun hr
              simp only [pvK]; rw [hu0]; simp [hfv, hfi, indexOf, htoNat, Eval.hasUndef, undefNote]; rfl
        | _ => trivial
  case shufflevector a c sh ud =>
    dsimp only
    cases hva : (sfetch s.regs a).asVec with
    | none => simp only [hva]; trivial
    | some sas =>
      cases hvc : (sfetch s.regs c).asVec with
      | none => simp only [hva, hvc]; trivial
      | some sbs =>
        simp only [hva, hvc]
        cases hsh : sShuffleVal sas sbs sh (.conc ud) with
        | some sv =>
          exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
            obtain ⟨cas, hfa, hra⟩ := regOK_asVec (hr.fetch a) hva
            obtain ⟨cbs, hfc, hrb⟩ := regOK_asVec (hr.fetch c) hvc
            have hok := sShuffleVal_ok (sh := sh) (ud := ud) hra hrb
            rw [hsh] at hok
            cases hcs : shuffleVal cas cbs sh ud with
            | none => simp [hcs] at hok
            | some cv =>
              simp only [hcs] at hok
              refine ⟨cv, hok, ?_⟩
              rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
              simp [pvK, hfa, hfc, hcs]; rfl
        | none =>
          exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
            obtain ⟨cas, hfa, hra⟩ := regOK_asVec (hr.fetch a) hva
            obtain ⟨cbs, hfc, hrb⟩ := regOK_asVec (hr.fetch c) hvc
            have hok := sShuffleVal_ok (sh := sh) (ud := ud) hra hrb
            rw [hsh] at hok
            cases hcs : shuffleVal cas cbs sh ud with
            | some _ => simp [hcs] at hok
            | none =>
              rw [step_pure ops p s regs st cm (os := #[a, c]) (by rw [hop]; rfl), hop]
              simp [pvK, hfa, hfc, hcs]
  case extractvalue a idx =>
    dsimp only
    cases hex : sExtractVal (sfetch s.regs a) idx with
    | ok sv =>
      exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
        have hok := sExtractVal_ok idx (hr.fetch a)
        rw [hex] at hok
        cases hce : extractVal (fetch regs a) idx with
        | error _ => simp [hce] at hok
        | ok cv =>
          simp only [hce] at hok
          refine ⟨cv, hok, ?_⟩
          rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
          simp [pvK, hce]
    | error e =>
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        have hok := sExtractVal_ok idx (hr.fetch a)
        rw [hex] at hok
        cases hce : extractVal (fetch regs a) idx with
        | ok _ => simp [hce] at hok
        | error e2 =>
          simp only [hce] at hok; subst hok
          rw [step_pure ops p s regs st cm (os := #[a]) (by rw [hop]; rfl), hop]
          simp [pvK, hce]; rfl
  case insertvalue a e idx =>
    dsimp only
    by_cases hun : ((sfetch s.regs a).unset || (sfetch s.regs e).unset) = true
    · simp only [hun, ↓reduceIte]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_pure ops p s regs st cm (os := #[a, e]) (by rw [hop]; rfl), hop]
        have hu' : (isUnset (fetch regs a) || isUnset (fetch regs e)) = true := by
          rw [← (hr.fetch a).unset, ← (hr.fetch e).unset]; exact hun
        simp [pvK, hu']
    · have hunF : ((sfetch s.regs a).unset || (sfetch s.regs e).unset) = false :=
        Bool.eq_false_iff.mpr hun
      simp only [hunF, Bool.false_eq_true, ↓reduceIte]
      cases hin : sInsertVal (sfetch s.regs a) idx (sfetch s.regs e) with
      | ok sv =>
        exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
          have hok := sInsertVal_ok idx (hr.fetch a) (hr.fetch e)
          rw [hin] at hok
          cases hci : insertVal (fetch regs a) idx (fetch regs e) with
          | error _ => simp [hci] at hok
          | ok cv =>
            simp only [hci] at hok
            refine ⟨cv, hok, ?_⟩
            rw [step_pure ops p s regs st cm (os := #[a, e]) (by rw [hop]; rfl), hop]
            have hu0 : (isUnset (fetch regs a) || isUnset (fetch regs e)) = false := by
              rw [← (hr.fetch a).unset, ← (hr.fetch e).unset]; exact hunF
            simp only [pvK]; rw [hu0]; simp [hci]
      | error err =>
        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
          have hok := sInsertVal_ok idx (hr.fetch a) (hr.fetch e)
          rw [hin] at hok
          cases hci : insertVal (fetch regs a) idx (fetch regs e) with
          | ok _ => simp [hci] at hok
          | error e2 =>
            simp only [hci] at hok; subst hok
            rw [step_pure ops p s regs st cm (os := #[a, e]) (by rw [hop]; rfl), hop]
            have hu0 : (isUnset (fetch regs a) || isUnset (fetch regs e)) = false := by
              rw [← (hr.fetch a).unset, ← (hr.fetch e).unset]; exact hunF
            simp only [pvK]; rw [hu0]; simp [hci]; rfl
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
          (cput s regs st (insAt p s.fn s.pc) cm) (cfault s regs st (insAt p s.fn s.pc) cm) := by
    intro regs st cm hr
    rw [step_pure ops p s regs st cm hpo, pvK_eq]
    have hEq : ∀ o ∈ os, fetch regs o = (sfetch s.regs o).val := fun o ho => by
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
      have hc : (sfetch s.regs os[i]).isConc = true := by
        have := Array.all_eq_true.mp hall i hi
        exact this
      have hreg := hr.fetch os[i]
      cases hsv : sfetch s.regs os[i] with
      | conc u => rw [hsv] at hreg; simpa [RegOK, SV.val] using hreg
      | _ => simp [hsv, SV.isConc] at hc
    congr 1
    generalize (insAt p s.fn s.pc).op = op at hpo ⊢
    cases op <;> simp only [pureOpnds, Option.some.injEq, reduceCtorEq] at hpo
    all_goals subst hpo; simp only [pv, pvK]
    case gep srcTy fl base idx pz =>
      have hb : fetch regs base = (sfetch s.regs base).val := hEq base (by simp)
      have hi : idx.map (fetch regs) = idx.map (fun o => (sfetch s.regs o).val) := by
        apply Array.ext (by simp)
        intro i h1 h2
        have hi' : i < idx.size := by simpa using h1
        simp only [Array.getElem_map]
        exact hEq idx[i] (Array.mem_append.mpr (Or.inr (Array.getElem_mem hi')))
      rw [hb, hi]
    all_goals simp (discharger := simp) only [hEq]
  cases hpv : pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op with
  | put r n =>
    cases r with
    | ok v =>
      exact sput_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ =>
        ⟨v, RegOK.mkConc v, by rw [hst regs st cm hr, hpv]; rfl⟩
    | error e =>
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [hst regs st cm hr, hpv]; rfl
  | fault e =>
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [hst regs st cm hr, hpv]; rfl



/-! ## Memory, calls and control flow -/

private theorem slotTyEq_eq : ∀ {a b : Ty}, slotTyEq a b = true → a = b
  | .int w1, .int w2, h => by simpa [slotTyEq] using h
  | .float k1, .float k2, h => by
    have : k1 = k2 := by cases k1 <;> cases k2 <;> first | rfl | exact absurd h (by decide)
    rw [this]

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
        cput s regs st (insAt p s.fn s.pc) cm (ops.load cm ty (.ptr as q) al) 0 := by
    intro regs st cm hr hle
    rw [step_load ops p s regs st cm hop, hptr regs hr hle]
    simp [address, pure, Except.pure, hnsh]
  cases hf : s.sm.find? (fun sl => sl.alloc == q.alloc && sl.off == q.off && slotTyEq sl.ty ty && sl.val.isSome) with
  | some sl =>
    have hmem : sl ∈ s.sm := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨⟨⟨hal, hoff⟩, htyB⟩, _⟩ := hpred
    have hty : sl.ty = ty := slotTyEq_eq htyB
    cases hval : sl.val with
    | none => simp only [hval]; trivial
    | some sv =>
      simp only [hval]
      by_cases hok : (ops.load m ty (.ptr as q) al).isOk = true
      · simp only [hok, ↓reduceIte]
        exact sput_ok hle0 hv0 fun hle regs st cm hr _ hm => by
          obtain ⟨v, hcl, hrv⟩ := hP.load_slot V m s.sm cm ty as q al sl sv hm hmem hal hoff hty hval hok
          exact ⟨v, hrv, by rw [hstep regs st cm hr hle, hcl]⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        cases hml : ops.load m ty (.ptr as q) al with
        | ok _ => rw [hml] at hok; exact absurd rfl hok
        | error f =>
          simp only [hml]
          exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
            rw [hstep regs st cm hr hle, hP.load_slot_err V m s.sm cm ty as q al sl f hm hmem htyB hml]
            rfl
  | none =>
    by_cases hcln : s.sm.all (·.alloc != q.alloc) = true
    · simp only [hcln, ↓reduceIte]
      cases hml : ops.load m ty (.ptr as q) al with
      | ok v =>
        exact sput_ok hle0 hv0 fun hle regs st cm hr _ hm =>
          ⟨v, RegOK.mkConc v, by rw [hstep regs st cm hr hle, hP.load_alloc_clean V m s.sm cm ty as q al hm hcln, hml]⟩
      | error f =>
        exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
          rw [hstep regs st cm hr hle, hP.load_alloc_clean V m s.sm cm ty as q al hm hcln, hml]; rfl
    · simp only [hcln, Bool.false_eq_true, ↓reduceIte]
      by_cases hleaf : (isScalarLeaf ty && s.sm.all (!SSlot.overlaps q.alloc q.off (leafSize ty) ·)) = true
      · simp only [hleaf, ↓reduceIte]
        simp only [Bool.and_eq_true] at hleaf
        cases hml : ops.load m ty (.ptr as q) al with
        | ok v =>
          exact sput_ok hle0 hv0 fun hle regs st cm hr _ hm =>
            ⟨v, RegOK.mkConc v, by
              rw [hstep regs st cm hr hle,
                hP.load_leaf_disjoint V m s.sm cm ty as q al hm hleaf.1 hleaf.2, hml]⟩
        | error f =>
          exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
            rw [hstep regs st cm hr hle,
              hP.load_leaf_disjoint V m s.sm cm ty as q al hm hleaf.1 hleaf.2, hml]; rfl
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]; trivial

theorem sload_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {ty : Ty} {a : Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .load ty a al) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sload ops p E tgt (insAt p s.fn s.pc) s m b ty a al) := by
  unfold sload
  cases hsa : sfetch s.regs a with
  | conc av =>
    simp only [hsa]
    cases had : address av with
    | error f =>
      simp only [had]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_load ops p s regs st cm hop, fetch_conc hsa hr, had]
    | ok ptr =>
      simp only [had]
      by_cases hsh : p.shared ptr = true
      · simp only [hsh, ↓reduceIte]
        by_cases hhit : tgt.hit E (.load ty ptr al (insAt p s.fn s.pc).line) = true
        · simp only [hhit, ↓reduceIte]
          refine ⟨B.le_refl _, fun _ _ regs st cm hr _ _ => ?_⟩
          have hst : step ops p nh (s.th regs st) cm () =
              .stop (.load ty ptr al (insAt p s.fn s.pc).line) (yth s regs st (insAt p s.fn s.pc)) cm () := by
            rw [step_load ops p s regs st cm hop, fetch_conc hsa hr, had]
            simp only [hsh, ↓reduceIte]
          rw [cstep_stop hst]; simp [react, hhit]
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
          cases hptr : ptr with
          | ptr as q =>
            by_cases hsz : (E.size q.alloc).isNone = true
            · simp only [hsz, ↓reduceIte]; trivial
            · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
              have hszF : (E.size q.alloc).isNone = false := by cases h : (E.size q.alloc).isNone <;> simp_all
              cases hrd : E.read ty q with
              | some v =>
                simp only [hrd]
                exact sresume_ok (B.le_refl _) fun _ regs st cm hr _ _ =>
                  ⟨v, RegOK.mkConc v, by
                    have hst : step ops p nh (s.th regs st) cm () =
                        .stop (.load ty (.ptr as q) al (insAt p s.fn s.pc).line)
                          (yth s regs st (insAt p s.fn s.pc)) cm () := by
                      rw [step_load ops p s regs st cm hop, fetch_conc hsa hr, had, hptr]
                      simp only [hptr ▸ hsh, ↓reduceIte]
                    rw [cstep_stop hst]
                    simp [react, hptr ▸ hhit, hszF, hrd]⟩
              | none =>
                simp only [hrd]
                cases hans : sanswer E.layout ty b with
                | none => simp only [hans]; trivial
                | some bx =>
                  obtain ⟨b', x⟩ := bx
                  simp only [hans]
                  obtain ⟨hle, hok⟩ := sanswer_ok G E.layout hans
                  exact sresume_ok hle fun hle' regs st cm hr _ _ => by
                    obtain ⟨v, hv, hrv⟩ := hok hle'
                    refine ⟨v, hrv, ?_⟩
                    have hst : step ops p nh (s.th regs st) cm () =
                        .stop (.load ty (.ptr as q) al (insAt p s.fn s.pc).line)
                          (yth s regs st (insAt p s.fn s.pc)) cm () := by
                      rw [step_load ops p s regs st cm hop, fetch_conc hsa hr, had, hptr]
                      simp only [hptr ▸ hsh, ↓reduceIte]
                    rw [cstep_stop hst]
                    simp [react, hptr ▸ hhit, hszF, hrd, hv]
          | _ => trivial
      · have hshF : p.shared ptr = false := by cases h : p.shared ptr <;> simp_all
        simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        cases hptr : ptr with
        | ptr as q =>
          have hfa : ∀ regs, RegsOK V s.regs regs → fetch regs a = .ptr as q := fun regs hr => by
            have h1 := fetch_conc hsa hr
            rw [h1]
            cases av <;> simp [address, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at had
            · subst had; exact hptr
            · split at had <;> cases had
            · split at had <;> cases had
          exact sloadPriv_ok s m (B.le_refl _) rfl hop (fun regs hr _ => hfa regs hr) (hptr ▸ hshF)
        | _ => trivial
  | ptr as alloc baseOff off =>
    simp only [hsa]
    by_cases hsh : p.shared (.ptr as ⟨alloc, 0⟩) = true
    · simp only [hsh, ↓reduceIte]
      cases hsz : E.size alloc with
      | none => simp only [hsz]; trivial
      | some n =>
        simp only [hsz]
        cases hoob : b.oob66 baseOff off n (E.bytes ty) with
        | none => simp only [hoob]; trivial
        | some bo =>
          obtain ⟨b1, oob⟩ := bo
          simp only [hoob]
          obtain ⟨hl1, hv1, hoobVal⟩ := B.oob66_ok G b baseOff off n (E.bytes ty) hoob
          have hqOob : ∀ (hle : b1.le bF),
              (oob.val V 1).getLsbD 0 = E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
            intro hle
            rw [hoobVal hle]
            simp [Env.oob, hsz]
          have hstepSh : ∀ regs st cm, RegsOK V s.regs regs →
              step ops p nh (s.th regs st) cm () =
                .stop (.load ty (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) al (insAt p s.fn s.pc).line)
                  (yth s regs st (insAt p s.fn s.pc)) cm () := by
            intro regs st cm hr
            have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
              have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
            rw [step_load ops p s regs st cm hop, hfa]
            have hsh' : p.shared (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) = true := hsh
            simp [address, pure, Except.pure, hsh']
          by_cases hbit : b1.bit oob = true
          · simp only [hbit, ↓reduceIte]
            by_cases htgt : (tgt.kind == .read && tgt.line == (insAt p s.fn s.pc).line) = true
            · simp only [htgt, ↓reduceIte]
              refine ⟨hl1, fun hle hc regs st cm hr _ _ => ?_⟩
              rw [cstep_stop (hstepSh regs st cm hr)]
              have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by
                rw [← hqOob hle]; exact hc
              simp only [Bool.and_eq_true, beq_iff_eq] at htgt
              simp [react, Target.hit, htgt.1, htgt.2, ho]
            · simp only [htgt, Bool.false_eq_true, ↓reduceIte]
              cases hans : sanswer E.layout ty (b1.assume oob) with
              | none => simp only [hans]; trivial
              | some bx =>
                obtain ⟨b2, x⟩ := bx
                simp only [hans]
                obtain ⟨hl2, hok⟩ := sanswer_ok G E.layout hans
                exact sresume_ok (B.le_trans hl1 (B.le_trans (B.le_assume _ _) hl2))
                  fun hle regs st cm hr _ _ => by
                    obtain ⟨v, hv, hrv⟩ := hok hle
                    have hleA : (b1.assume oob).le bF := B.le_trans hl2 hle
                    have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by
                      rw [← hqOob (B.le_of_assume hleA)]; exact G.assumed hleA
                    have hinb : E.inb ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = false := by
                      unfold Env.inb
                      unfold Env.oob at ho
                      rw [hsz] at ho ⊢
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at ho
                      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                      omega
                    have hrd : E.read ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = none := by
                      simp [Env.read, hinb]
                    have hnhit : tgt.hit E (.load ty (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩)
                        al (insAt p s.fn s.pc).line) = false := by
                      simp only [Target.hit, ho, Bool.and_true]
                      rw [Bool.eq_false_iff]; intro h
                      simp only [Bool.and_eq_true, beq_iff_eq] at h
                      exact htgt (by simp [h.1, h.2])
                    refine ⟨v, hrv, ?_⟩
                    rw [cstep_stop (hstepSh regs st cm hr)]
                    have hvars : (b1.assume oob).vars.size = b.vars.size := by simp [B.assume, hv1]
                    rw [hvars] at hv
                    simp [react, hnhit, hsz, hrd, hv]
          · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
            by_cases hfx : E.fixed alloc = true
            · simp only [hfx, ↓reduceIte]; trivial
            · simp only [hfx, Bool.false_eq_true, ↓reduceIte]
              have hfxF : E.fixed alloc = false := by cases h : E.fixed alloc <;> simp_all
              cases hinbN : b1.node { op := .not, w := 1, a := oob } with | mk b2 inb =>
              obtain ⟨hl2, hv2⟩ := B.le_node_eq hinbN
              simp only [hinbN]
              cases hans : sanswer E.layout ty (b2.assume inb) with
              | none => simp only [hans]; trivial
              | some bx =>
                obtain ⟨b3, x⟩ := bx
                simp only [hans]
                obtain ⟨hl3, hok⟩ := sanswer_ok G E.layout hans
                exact sresume_ok (B.le_trans hl1 (B.le_trans hl2 (B.le_trans (B.le_assume _ _) hl3)))
                  fun hle regs st cm hr _ _ => by
                    obtain ⟨v, hv, hrv⟩ := hok hle
                    have hleA : (b2.assume inb).le bF := B.le_trans hl3 hle
                    have h0 : (oob.val V 1).getLsbD 0 = false := by
                      have ha := G.assumed hleA
                      have hnval := G.val_node hinbN (B.le_of_assume hleA) 1
                      simp only [holds, hnval, Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_not] at ha
                      simpa using ha
                    have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = false := by
                      rw [← hqOob (B.le_trans hl2 (B.le_of_assume hleA))]; exact h0
                    have hrd : E.read ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = none := by
                      simp [Env.read, hfxF]
                    have hnhit : tgt.hit E (.load ty (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩)
                        al (insAt p s.fn s.pc).line) = false := by
                      simp [Target.hit, ho]
                    refine ⟨v, hrv, ?_⟩
                    rw [cstep_stop (hstepSh regs st cm hr)]
                    have hvars : (b2.assume inb).vars.size = b.vars.size := by simp [B.assume, hv2, hv1]
                    rw [hvars] at hv
                    simp [react, hnhit, hsz, hrd, hv]
    · have hshF : p.shared (.ptr as ⟨alloc, 0⟩) = false := by cases h : p.shared (.ptr as ⟨alloc, 0⟩) <;> simp_all
      simp only [hsh, Bool.false_eq_true, ↓reduceIte]
      let g := b.val 64 off
      cases heq : b.node { op := .eq, w := 1, aw := 64, a := off, b := .imm g.toNat } with | mk b1 eq =>
      obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
      simp only [heq]
      refine sloadPriv_ok s m (B.le_trans hl1 (B.le_assume _ _)) (by simpa [B.assume] using hv1) hop ?_ hshF
      intro regs hr hle
      have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
        have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
      have ha := G.assumed hle
      have hvalEq := G.val_node heq (B.le_of_assume hle) 1
      simp only [holds, hvalEq, Node.sem, BitVec.setWidth_eq, Arg.val_imm, BitVec.ofNat_toNat] at ha
      have hoffEq : off.val V 64 = g := by
        cases hbb : (off.val V 64 == g)
        · simp [hbb, BitVec.ofBool] at ha
        · exact beq_iff_eq.mp hbb
      rw [hfa, hoffEq]
  | _ => simp only [hsa]; trivial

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
        | .error f => cfault s regs st (insAt p s.fn s.pc) cm f := by
    intro regs st cm hr hle
    have hnu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
    rw [step_store ops p s regs st cm hop, hnu']
    simp only [Bool.false_eq_true, ↓reduceIte, hptr regs hr hle, address, pure, Except.pure, hnsh]
  unfold sstorePriv
  cases hsv : sfetch s.regs v with
  | conc xv =>
    simp only [hsv]
    cases hinfo : E.layout.info ty with
    | ok info =>
      simp only [hinfo]
      cases hst : ops.store m ty xv (.ptr as q) al with
      | ok m' =>
        simp only [hst]
        exact snext_ok hle0 hv0 fun hle regs st cm hr hstk hm => by
          obtain ⟨cm', hcs, hm'⟩ := hP.store_conc_ok V m s.sm cm ty xv as q al info m' hm hinfo hst
          have hfv := fetch_conc hsv hr
          exact ⟨regs, st, cm', by rw [hstep regs st cm hr hle, hfv, hcs]; rfl, hr, hstk, hm'⟩
      | error f =>
        simp only [hst]
        exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
          rw [hstep regs st cm hr hle, fetch_conc hsv hr,
            hP.store_conc_err V m s.sm cm ty xv as q al f hm hst]
    | error _ =>
      simp only [hinfo]
      by_cases hemp : s.sm.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hsmNil : s.sm = [] := List.isEmpty_iff.mp hemp
        cases hst : ops.store m ty xv (.ptr as q) al with
        | ok m' =>
          simp only [hst]
          exact snext_ok hle0 hv0 fun hle regs st cm hr hstk hm => by
            have hcmEq : cm = m := hP.empty_eq V m cm (hsmNil ▸ hm)
            subst cm
            exact ⟨regs, st, m', by rw [hstep regs st m hr hle, fetch_conc hsv hr, hst],
              hr, hstk, hsmNil.symm ▸ hP.refl V m'⟩
        | error f =>
          simp only [hst]
          exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
            have hcmEq : cm = m := hP.empty_eq V m cm (hsmNil ▸ hm)
            subst cm
            rw [hstep regs st m hr hle, fetch_conc hsv hr, hst]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]; trivial
  | int w ia =>
    simp only [hsv]
    cases ty with
    | int w' =>
      dsimp only
      split
      · trivial
      · rename_i hw
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
        obtain ⟨hweq, hw0, hw64⟩ := hw
        subst w'
        cases hst : ops.store m (.int w) (.int w 0) (.ptr as q) al with
        | ok m' =>
          exact snext_ok hle0 hv0 fun hle regs st cm hr hstk hm => by
            have hfv : fetch regs v = .int w (u64 (ia.val V w)) := by
              have := hr.fetch v; rw [hsv] at this; simpa [RegOK] using this
            obtain ⟨cm', hcs, hm'⟩ := hP.store_sym_int_ok V m s.sm cm w ia as q al m' hm hw0 hw64 hst
            exact ⟨regs, st, cm', by rw [hstep regs st cm hr hle, hfv, hcs]; rfl, hr, hstk, hm'⟩
        | error f =>
          exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
            have hfv : fetch regs v = .int w (u64 (ia.val V w)) := by
              have := hr.fetch v; rw [hsv] at this; simpa [RegOK] using this
            rw [hstep regs st cm hr hle, hfv,
              hP.store_sym_int_err V m s.sm cm w ia as q al f hm hw0 hw64 hst]
    | _ => trivial
  | flt k =>
    simp only [hsv]
    cases ty with
    | float k' =>
      dsimp only
      split
      · trivial
      · rename_i hk
        have hkeq : k' = k := by cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)
        subst k'
        cases hst : ops.store m (.float k) (.flt k 0) (.ptr as q) al with
        | ok m' =>
          exact snext_ok hle0 hv0 fun hle regs st cm hr hstk hm => by
            have hfv : ∃ bits, fetch regs v = .flt k bits := by
              have := hr.fetch v; rw [hsv] at this; simpa [RegOK] using this
            obtain ⟨bits, hfv⟩ := hfv
            obtain ⟨cm', hcs, hm'⟩ := hP.store_sym_flt_ok V m s.sm cm k bits as q al m' hm hst
            exact ⟨regs, st, cm', by rw [hstep regs st cm hr hle, hfv, hcs]; rfl, hr, hstk, hm'⟩
        | error f =>
          exact sfault_ok hle0 fun hle regs st cm hr _ hm => by
            have hfv : ∃ bits, fetch regs v = .flt k bits := by
              have := hr.fetch v; rw [hsv] at this; simpa [RegOK] using this
            obtain ⟨bits, hfv⟩ := hfv
            rw [hstep regs st cm hr hle, hfv,
              hP.store_sym_flt_err V m s.sm cm k bits as q al f hm hst]
    | _ => trivial
  | _ => simp only [hsv]; trivial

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
    have hnu : (sfetch s.regs v).unset = false := by cases h : (sfetch s.regs v).unset <;> simp_all
    cases hsa : sfetch s.regs a with
    | conc av =>
      simp only [hsa]
      cases had : address av with
      | error f =>
        simp only [had]
        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
          have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
          rw [step_store ops p s regs st cm hop, hu']
          simp only [Bool.false_eq_true, ↓reduceIte, fetch_conc hsa hr, had]
      | ok ptr =>
        simp only [had]
        by_cases hsh : p.shared ptr = true
        · simp only [hsh, ↓reduceIte]
          by_cases hhit : tgt.hit E (.store ty (sfetch s.regs v).val ptr al (insAt p s.fn s.pc).line) = true
          · simp only [hhit, ↓reduceIte]
            refine ⟨B.le_refl _, fun _ _ regs st cm hr _ _ => ?_⟩
            have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
            have hst : step ops p nh (s.th regs st) cm () =
                .stop (.store ty (fetch regs v) ptr al (insAt p s.fn s.pc).line)
                  (yth s regs st (insAt p s.fn s.pc)) cm () := by
              rw [step_store ops p s regs st cm hop, hu']
              simp only [Bool.false_eq_true, ↓reduceIte, fetch_conc hsa hr, had, hsh]
            rw [cstep_stop hst]
            simp [react, hit_store E tgt ty (fetch regs v) (sfetch s.regs v).val ptr al _, hhit]
          · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
            cases hptr : ptr with
            | ptr as q =>
              by_cases hok : (E.inb ty q && !E.fixed q.alloc && !(sfetch s.regs v).poisoned) = true
              · simp only [hok, ↓reduceIte]
                exact sresume_ok (B.le_refl _) (ov := none) fun _ regs st cm hr _ _ => ⟨none, trivial, by
                  have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
                  have hst : step ops p nh (s.th regs st) cm () =
                      .stop (.store ty (fetch regs v) (.ptr as q) al (insAt p s.fn s.pc).line)
                        (yth s regs st (insAt p s.fn s.pc)) cm () := by
                    rw [step_store ops p s regs st cm hop, hu']
                    simp only [Bool.false_eq_true, ↓reduceIte, fetch_conc hsa hr, had, hptr, hptr ▸ hsh]
                  rw [cstep_stop hst]
                  have hnhit : tgt.hit E (.store ty (fetch regs v) (.ptr as q) al (insAt p s.fn s.pc).line) = false := by
                    rw [hit_store E tgt ty (fetch regs v) (sfetch s.regs v).val (.ptr as q) al _, ← hptr]
                    cases h : tgt.hit E (.store ty (sfetch s.regs v).val ptr al (insAt p s.fn s.pc).line) <;> simp_all
                  simp [react, hnhit, ← (hr.fetch v).poisoned, hok]⟩
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]; trivial
            | _ => trivial
        · have hshF : p.shared ptr = false := by cases h : p.shared ptr <;> simp_all
          simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          cases hptr : ptr with
          | ptr as q =>
            have hfa : ∀ regs, RegsOK V s.regs regs → fetch regs a = .ptr as q := fun regs hr => by
              have h1 := fetch_conc hsa hr
              rw [h1]
              cases av <;> simp [address, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at had
              · subst had; exact hptr
              · split at had <;> cases had
              · split at had <;> cases had
            exact sstorePriv_ok s m (B.le_refl _) rfl hop hnu (fun regs hr _ => hfa regs hr) (hptr ▸ hshF)
          | _ => trivial
    | ptr as alloc baseOff off =>
      simp only [hsa]
      by_cases hsh : p.shared (.ptr as ⟨alloc, 0⟩) = true
      · simp only [hsh, ↓reduceIte]
        cases hsz : E.size alloc with
        | none => simp only [hsz]; trivial
        | some n =>
          simp only [hsz]
          cases hoob : b.oob66 baseOff off n (E.bytes ty) with
          | none => simp only [hoob]; trivial
          | some bo =>
            obtain ⟨b1, oob⟩ := bo
            simp only [hoob]
            obtain ⟨hl1, hv1, hoobVal⟩ := B.oob66_ok G b baseOff off n (E.bytes ty) hoob
            have hqOob : ∀ (hle : b1.le bF),
                (oob.val V 1).getLsbD 0 = E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
              intro hle; rw [hoobVal hle]; simp [Env.oob, hsz]
            have hstepSh : ∀ regs st cm, RegsOK V s.regs regs →
                step ops p nh (s.th regs st) cm () =
                  .stop (.store ty (fetch regs v) (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩)
                      al (insAt p s.fn s.pc).line)
                    (yth s regs st (insAt p s.fn s.pc)) cm () := by
              intro regs st cm hr
              have hu' : isUnset (fetch regs v) = false := by rw [← (hr.fetch v).unset]; exact hnu
              have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
                have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
              rw [step_store ops p s regs st cm hop, hu']
              simp only [Bool.false_eq_true, ↓reduceIte, hfa]
              have hsh' : p.shared (.ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩) = true := hsh
              simp [address, pure, Except.pure, hsh']
            by_cases hbit : b1.bit oob = true
            · simp only [hbit, ↓reduceIte]
              by_cases htgt : (tgt.kind == .write && tgt.line == (insAt p s.fn s.pc).line) = true
              · simp only [htgt, ↓reduceIte]
                refine ⟨hl1, fun hle hc regs st cm hr _ _ => ?_⟩
                rw [cstep_stop (hstepSh regs st cm hr)]
                have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by
                  rw [← hqOob hle]; exact hc
                simp only [Bool.and_eq_true, beq_iff_eq] at htgt
                simp [react, Target.hit, htgt.1, htgt.2, ho]
              · simp only [htgt, Bool.false_eq_true, ↓reduceIte]; trivial
            · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
              by_cases hok : (!E.fixed alloc && !(sfetch s.regs v).poisoned) = true
              · simp only [hok, ↓reduceIte]
                cases hinbN : b1.node { op := .not, w := 1, a := oob } with | mk b2 inb =>
                obtain ⟨hl2, hv2⟩ := B.le_node_eq hinbN
                simp only [hinbN]
                refine sresume_ok (B.le_trans hl1 (B.le_trans hl2 (B.le_assume _ _))) (ov := none)
                  fun hle regs st cm hr _ _ => ⟨none, trivial, ?_⟩
                have h0 : (oob.val V 1).getLsbD 0 = false := by
                  have ha := G.assumed hle
                  have hnval := G.val_node hinbN (B.le_of_assume hle) 1
                  simp only [holds, hnval, Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_not] at ha
                  simpa using ha
                have ho : E.oob ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = false := by
                  rw [← hqOob (B.le_trans hl2 (B.le_of_assume hle))]; exact h0
                have hinb : E.inb ty ⟨alloc, baseOff + (off.val V 64).toInt⟩ = true := by
                  unfold Env.inb
                  unfold Env.oob at ho
                  rw [hsz] at ho ⊢
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at ho
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  omega
                have hvars : (b2.assume inb).vars.size = b.vars.size := by simp [B.assume, hv2, hv1]
                rw [cstep_stop (hstepSh regs st cm hr), hvars]
                simp [react, Target.hit, ho, hinb, ← (hr.fetch v).poisoned, hok]
              · simp only [hok, Bool.false_eq_true, ↓reduceIte]; trivial
      · have hshF : p.shared (.ptr as ⟨alloc, 0⟩) = false := by cases h : p.shared (.ptr as ⟨alloc, 0⟩) <;> simp_all
        simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        let g := b.val 64 off
        cases heq : b.node { op := .eq, w := 1, aw := 64, a := off, b := .imm g.toNat } with | mk b1 eq =>
        obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
        simp only [heq]
        refine sstorePriv_ok s m (B.le_trans hl1 (B.le_assume _ _)) (by simpa [B.assume] using hv1) hop hnu ?_ hshF
        intro regs hr hle
        have hfa : fetch regs a = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩ := by
          have := hr.fetch a; rw [hsa] at this; simpa [RegOK] using this
        have ha := G.assumed hle
        have hvalEq := G.val_node heq (B.le_of_assume hle) 1
        simp only [holds, hvalEq, Node.sem, BitVec.setWidth_eq, Arg.val_imm, BitVec.ofNat_toNat] at ha
        have hoffEq : off.val V 64 = g := by
          cases hbb : (off.val V 64 == g)
          · simp [hbb, BitVec.ofBool] at ha
          · exact beq_iff_eq.mp hbb
        rw [hfa, hoffEq]
    | _ => simp only [hsa]; trivial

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
    intro n h regs hr
    cases cnt with
    | none => exact h
    | some c =>
      simp only [scount, cntOf] at h ⊢
      cases hsc : sfetch s.regs c with
      | conc x => rw [hsc] at h; rw [fetch_conc hsc hr]; exact h
      | _ => rw [hsc] at h; cases h
  cases hsc : scount s.regs cnt with
  | error e =>
    simp only [hsc]
    cases cnt with
    | none => cases hsc
    | some c =>
      simp only [scount] at hsc
      cases hfc : sfetch s.regs c with
      | conc x =>
        rw [hfc] at hsc
        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
          rw [step_alloca ops p s regs st cm hop]
          simp [cntOf, fetch_conc hfc hr, hsc]
      | _ =>
        rw [hfc] at hsc; cases hsc
        unfold sfault
        simp [Target.hit, kindOf]
        trivial
  | ok n =>
    simp only [hsc]
    cases hal : ops.alloca m ty n al with
    | ok mp =>
      obtain ⟨m', ptr⟩ := mp
      simp only [hal]
      exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
        obtain ⟨cm', hca, hm'⟩ := hP.alloca_ok V m s.sm cm ty n al m' ptr hm hal
        have hst : step ops p nh (s.th regs st) cm () =
            .next ({ s with pc := s.pc + 1, allocs := ptr :: s.allocs, steps := s.steps + 1 }.th
              (regs.setIfInBounds (insAt p s.fn s.pc).dst ptr) st) cm' () := by
          rw [step_alloca ops p s regs st cm hop, hcnt n hsc regs hr]
          dsimp only; rw [hca]
        exact ⟨_, st, cm', hst, hr.set (RegOK.mkConc ptr) _, hstk, hm'⟩
    | error f =>
      simp only [hal]
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by
        rw [step_alloca ops p s regs st cm hop, hcnt n hsc regs hr]
        dsimp only; rw [hP.alloca_err V m s.sm cm ty n al f hm hal]

private theorem map_val {s : SThread} {args : Array Opnd}
    (hc : (args.map (sfetch s.regs)).all (·.isConc) = true) {regs : Array Val}
    (hr : RegsOK V s.regs regs) :
    args.map (fetch regs) = (args.map (sfetch s.regs)).map (·.val) := by
  apply Array.ext (by simp)
  intro i h1 h2
  have hi' : i < args.size := by simpa using h1
  simp only [Array.getElem_map]
  have hci : (sfetch s.regs args[i]).isConc = true := by
    have := Array.all_eq_true.mp hc i (by simpa using hi')
    simpa using this
  have hreg := hr.fetch args[i]
  cases hsv : sfetch s.regs args[i] with
  | conc u => rw [hsv] at hreg; simpa [RegOK, SV.val] using hreg
  | _ => simp [hsv, SV.isConc] at hci

private theorem any_unset {s : SThread} {args : Array Opnd} {regs : Array Val}
    (hr : RegsOK V s.regs regs) :
    (args.map (fetch regs)).any isUnset = (args.map (sfetch s.regs)).any (·.unset) := by
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, by simpa using hi, ?_⟩
    simp only [Array.getElem_map] at h ⊢
    rw [(hr.fetch _).unset]; exact h
  · rintro ⟨i, hi, h⟩
    refine ⟨i, by simpa using hi, ?_⟩
    simp only [Array.getElem_map] at h ⊢
    rw [← (hr.fetch _).unset]; exact h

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
         match ops.call s.ctx name rty vs m with
         | .ok (none, m') => snext (insAt p s.fn s.pc) { s with
             pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
         | .error e => sfault E tgt (insAt p s.fn s.pc) b e
         | _ => .stop "lifetime.end returned value"
       | some true, some (.ptr 0 q) =>
         if s.sm.all (·.alloc != q.alloc) then
           match ops.call s.ctx name rty vs m with
           | .ok (none, m') => snext (insAt p s.fn s.pc) { s with
               pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 } m' b
           | .error e => sfault E tgt (insAt p s.fn s.pc) b e
           | _ => .stop "lifetime.start returned value"
         else .stop "lifetime.start on allocation with symbolic slots"
       | _, _ => .stop "call while symbolic private memory is live") := by
  dsimp only
  by_cases hni : (name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call") = true
  · simp only [hni, ↓reduceIte]; trivial
  have hniF : (name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call") = false :=
    Bool.eq_false_iff.mpr hni
  simp only [hniF, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hni1, hni2⟩ := Bool.or_eq_false_iff.mp hniF
  let svs := args.map (sfetch s.regs)
  by_cases hc : (!svs.all (·.isConc)) = true
  · simp only [svs] at hc; simp only [hc, ↓reduceIte]; trivial
  · simp only [svs] at hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hconc : (args.map (sfetch s.regs)).all (·.isConc) = true := by
      cases h : (args.map (sfetch s.regs)).all (·.isConc) <;> simp_all
    let vs := (args.map (sfetch s.regs)).map (·.val)
    by_cases hud : vs.any hasUndef = true
    · simp only [vs] at hud; simp only [hud, ↓reduceIte]; trivial
    · have hudF : vs.any hasUndef = false := Bool.eq_false_iff.mpr hud
      simp only [vs] at hud; simp only [hud, Bool.false_eq_true, ↓reduceIte]
      by_cases hun : vs.any isUnset = true
      · simp only [vs] at hun; simp only [hun, ↓reduceIte]
        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
          have hm := map_val hconc hr
          rw [step_ext ops p s regs st cm hop (by rw [hm]; exact hudF) hni1 hni2, hm]
          simp only [hun, ↓reduceIte]
      · have hunF : vs.any isUnset = false := Bool.eq_false_iff.mpr hun
        simp only [vs] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
        by_cases hsh : (p.yieldShared && vs.any p.shared) = true
        · simp only [vs] at hsh; simp only [hsh, ↓reduceIte]; trivial
        · have hshF : (p.yieldShared && vs.any p.shared) = false := Bool.eq_false_iff.mpr hsh
          simp only [vs] at hsh; simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          by_cases hsc : (Monitor.isSincos name || Monitor.isFrexp name) = true
          · simp only [hsc, ↓reduceIte]; trivial
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
            have hstepCall : ∀ regs st cm, RegsOK V s.regs regs →
                step ops p nh (s.th regs st) cm () =
                  match ops.call s.ctx name rty vs cm with
                  | .ok (some v, cm') => .next ({ s with
                      pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note }.th
                        (regs.setIfInBounds (insAt p s.fn s.pc).dst v) st) cm' ()
                  | .ok (none, cm') => .next ({ s with
                      pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs st) cm' ()
                  | .error f => cfault s regs st (insAt p s.fn s.pc) cm f := by
              intro regs st cm hr
              have hm := map_val hconc hr
              rw [step_ext ops p s regs st cm hop (by rw [hm]; exact hudF) hni1 hni2, hm]
              simp only [vs] at hunF hshF
              simp only [hunF, hshF, Bool.false_eq_true, ↓reduceIte]; rfl
            by_cases hok1 : (s.sm.isEmpty || isNoopExt name) = true
            · simp only [hok1, ↓reduceIte]
              rcases Bool.or_eq_true_iff.mp hok1 with hemp | hnoop
              · have hsmNil : s.sm = [] := List.isEmpty_iff.mp hemp
                cases hcl : ops.call s.ctx name rty vs m with
                | error f =>
                  exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by
                    have hcmEq : cm = m := hP.empty_eq V m cm (hsmNil ▸ hm)
                    subst cm
                    rw [hstepCall regs st m hr, hcl]
                | ok rm =>
                  obtain ⟨r, m'⟩ := rm
                  cases r with
                  | some v =>
                    exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
                      have hcmEq : cm = m := hP.empty_eq V m cm (hsmNil ▸ hm)
                      subst cm
                      have h1 : step ops p nh (s.th regs st) m () =
                          .next ({ s with
                            pc := s.pc + 1, steps := s.steps + 1,
                            notes := s.notes ||| (insAt p s.fn s.pc).note }.th
                              (regs.setIfInBounds (insAt p s.fn s.pc).dst v) st) m' () := by
                        rw [hstepCall regs st m hr, hcl]
                      exact ⟨_, st, m', h1, hr.set (RegOK.mkConc v) _, hstk, hsmNil.symm ▸ hP.refl V m'⟩
                  | none =>
                    exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
                      have hcmEq : cm = m := hP.empty_eq V m cm (hsmNil ▸ hm)
                      subst cm
                      have h1 : step ops p nh (s.th regs st) m () =
                          .next ({ s with
                            pc := s.pc + 1, steps := s.steps + 1,
                            notes := s.notes ||| 0 }.th regs st) m' () := by
                        rw [hstepCall regs st m hr, hcl]
                      exact ⟨regs, st, m', h1, hr, hstk, hsmNil.symm ▸ hP.refl V m'⟩
              · cases hcl : ops.call s.ctx name rty vs m with
                | error f =>
                  exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by
                    rw [hstepCall regs st cm hr, (hP.call_noop V m s.sm cm s.ctx name rty vs hm hnoop).2 f hcl]
                | ok rm =>
                  obtain ⟨r, m'⟩ := rm
                  cases r with
                  | some v =>
                    exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
                      obtain ⟨hmEq, hcc⟩ := (hP.call_noop V m s.sm cm s.ctx name rty vs hm hnoop).1 (some v) m' hcl
                      subst hmEq
                      have h1 : step ops p nh (s.th regs st) cm () =
                          .next ({ s with
                            pc := s.pc + 1, steps := s.steps + 1,
                            notes := s.notes ||| (insAt p s.fn s.pc).note }.th
                              (regs.setIfInBounds (insAt p s.fn s.pc).dst v) st) cm () := by
                        rw [hstepCall regs st cm hr, hcc]
                      exact ⟨_, st, cm, h1, hr.set (RegOK.mkConc v) _, hstk, hm⟩
                  | none =>
                    exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
                      obtain ⟨hmEq, hcc⟩ := (hP.call_noop V m s.sm cm s.ctx name rty vs hm hnoop).1 none m' hcl
                      subst hmEq
                      have h1 : step ops p nh (s.th regs st) cm () =
                          .next ({ s with
                            pc := s.pc + 1, steps := s.steps + 1,
                            notes := s.notes ||| 0 }.th regs st) cm () := by
                        rw [hstepCall regs st cm hr, hcc]
                      exact ⟨regs, st, cm, h1, hr, hstk, hm⟩
            · simp only [hok1, Bool.false_eq_true, ↓reduceIte]
              cases hld : lifetimeDir name with
              | none => trivial
              | some isStart =>
                cases hv1 : (vs[1]? : Option Val) with
                | none => simp only [hv1]; trivial
                | some v1 =>
                  cases isStart with
                  | false =>
                    cases v1 with
                    | ptr as q =>
                      cases hcl : ops.call s.ctx name rty vs m with
                      | error f =>
                        exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by
                          rw [hstepCall regs st cm hr,
                            (hP.call_lifetime_end V m s.sm cm s.ctx name rty vs as q hm hld hv1).2 f hcl]
                      | ok rm =>
                        obtain ⟨r, m'⟩ := rm
                        cases r with
                        | some _ => trivial
                        | none =>
                          exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
                            obtain ⟨cm', hcc, hm'⟩ :=
                              (hP.call_lifetime_end V m s.sm cm s.ctx name rty vs as q hm hld hv1).1 m' hcl
                            have h1 : step ops p nh (s.th regs st) cm () =
                                .next ({ s with
                                  pc := s.pc + 1, steps := s.steps + 1,
                                  notes := s.notes ||| 0 }.th regs st) cm' () := by
                              rw [hstepCall regs st cm hr, hcc]
                            exact ⟨regs, st, cm', h1, hr, hstk, hm'⟩
                    | _ => trivial
                  | true =>
                    cases v1 with
                    | ptr as q =>
                      cases as with
                      | succ _ => trivial
                      | zero =>
                        by_cases halloc : s.sm.all (·.alloc != q.alloc) = true
                        · simp only [halloc, ↓reduceIte]
                          cases hcl : ops.call s.ctx name rty vs m with
                          | error f =>
                            exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ hm => by
                              rw [hstepCall regs st cm hr,
                                (hP.call_lifetime_start V m s.sm cm s.ctx name rty vs q hm hld hv1 halloc).2 f hcl]
                          | ok rm =>
                            obtain ⟨r, m'⟩ := rm
                            cases r with
                            | some _ => trivial
                            | none =>
                              exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
                                obtain ⟨cm', hcc, hm'⟩ :=
                                  (hP.call_lifetime_start V m s.sm cm s.ctx name rty vs q hm hld hv1 halloc).1 m' hcl
                                have h1 : step ops p nh (s.th regs st) cm () =
                                    .next ({ s with
                                      pc := s.pc + 1, steps := s.steps + 1,
                                      notes := s.notes ||| 0 }.th regs st) cm' () := by
                                  rw [hstepCall regs st cm hr, hcc]
                                exact ⟨regs, st, cm', h1, hr, hstk, hm'⟩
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
    have huF : (args.map (sfetch s.regs)).any (·.unset) = false := by
      cases h : (args.map (sfetch s.regs)).any (·.unset) <;> simp_all
    cases k with
    | barrier simd =>
      exact sresume_ok (B.le_refl _) (ov := none) fun _ regs st cm hr _ _ => ⟨none, trivial, by
        have hst := step_sync ops p s regs st cm hop (by rw [any_unset hr]; exact huF)
        rw [cstep_stop hst]; simp [syncOut, react, Target.hit]⟩
    | fence =>
      exact sresume_ok (B.le_refl _) (ov := none) fun _ regs st cm hr _ _ => ⟨none, trivial, by
        have hst := step_sync ops p s regs st cm hop (by rw [any_unset hr]; exact huF)
        rw [cstep_stop hst]; simp [syncOut, react, Target.hit]⟩
    | simd name consts =>
      cases hans : sanswer E.layout rty b with
      | none => trivial
      | some bx =>
        obtain ⟨b', x⟩ := bx
        obtain ⟨hle, hok⟩ := sanswer_ok G E.layout hans
        exact sresume_ok hle fun hle' regs st cm hr _ _ => by
          obtain ⟨v, hv, hrv⟩ := hok hle'
          refine ⟨v, hrv, ?_⟩
          have hst := step_sync ops p s regs st cm hop (by rw [any_unset hr]; exact huF)
          rw [cstep_stop hst]; simp [syncOut, react, Target.hit, hv]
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
    | int w cb =>
      exact sjump_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
        rw [step_condbr ops p s regs st cm hop, fetch_conc hsc hr]
    | _ =>
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_condbr ops p s regs st cm hop, fetch_conc hsc hr]
        dsimp only; split <;> rfl
  | int w ca =>
    cases w with
    | zero => trivial
    | succ w' =>
      cases w' with
      | succ _ => trivial
      | zero =>
        by_cases hb : b.bit ca = true
        · simp only [hb, ↓reduceIte]
          exact sjump_ok (B.le_assume _ _) rfl fun hle regs st cm hr _ _ => by
            have hfc : fetch regs c = .int 1 (u64 (ca.val V 1)) := by
              have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
            have ha := G.assumed hle
            simp only [holds] at ha
            rw [step_condbr ops p s regs st cm hop, hfc]
            dsimp only; simp [u64_bit, ha]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact sjump_ok (B.le_trans (B.le_node _ _) (B.le_assume _ _)) rfl fun hle regs st cm hr _ _ => by
            have hfc : fetch regs c = .int 1 (u64 (ca.val V 1)) := by
              have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
            have h0 := not_holds_false G hle
            have h0' : (ca.val V 1)[0] = false := by
              simpa [BitVec.getLsbD_eq_getElem] using h0
            rw [step_condbr ops p s regs st cm hop, hfc]
            dsimp only; simp [u64_bit, h0']
  | _ => trivial

theorem assumeNe_ok {env : Nat → Nat} (G : Good env V bF ans) (b : B) (w : Nat) (a : Arg)
    (v : Nat) :
    b.le (b.assumeNe w a v) ∧ (b.assumeNe w a v).vars = b.vars ∧
      ((b.assumeNe w a v).le bF → a.val V w ≠ BitVec.ofNat w v) := by
  unfold B.assumeNe
  refine ⟨B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_assume _ _)), rfl, fun hle heq => ?_⟩
  have h0 := not_holds_false G hle
  have h1 := G.val (B.le_of_node (B.le_of_assume hle))
  rw [h1] at h0
  simp [Node.sem, heq] at h0

theorem sswitch_ok {hP : PrivOK ops E.layout} {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) {c : Opnd} {dflt : Edge} {cases_ : Array (UInt64 × Edge)}
    (hop : (insAt p s.fn s.pc).op = .switch c dflt cases_) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sswitch E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs c) dflt cases_) := by
  unfold sswitch
  cases hsc : sfetch s.regs c with
  | conc x =>
    cases x with
    | int w cb =>
      exact sjump_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
        rw [step_switch ops p s regs st cm hop, fetch_conc hsc hr]
    | wide w lo hi =>
      exact sjump_ok (B.le_refl _) rfl fun _ regs st cm hr _ _ => by
        rw [step_switch ops p s regs st cm hop, fetch_conc hsc hr]
    | _ =>
      exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
        rw [step_switch ops p s regs st cm hop, fetch_conc hsc hr]
        dsimp only; split <;> rfl
  | int w ca =>
    dsimp only
    split
    · trivial
    · rename_i hw
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
      obtain ⟨hw0, hw64, hall⟩ := hw
      let g := u64 (b.val w ca)
      cases hf : cases_.find? (·.1 == g) with
      | some ve =>
        obtain ⟨v, e⟩ := ve
        cases heq : b.node { op := .eq, w := 1, aw := w, a := ca, b := .imm v.toNat } with | mk b1 q =>
        obtain ⟨hl1, hv1⟩ := B.le_node_eq heq
        simp only [heq]
        refine sjump_ok (B.le_trans hl1 (B.le_assume _ _)) (by simpa [B.assume] using hv1)
          fun hle regs st cm hr _ _ => ?_
        have hfc : fetch regs c = .int w (u64 (ca.val V w)) := by
          have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
        have ha := G.assumed hle
        have hvalEq := G.val_node heq (B.le_of_assume hle) 1
        simp only [holds, hvalEq, Node.sem, BitVec.setWidth_eq, Arg.val_imm] at ha
        have hcaEq : ca.val V w = BitVec.ofNat w v.toNat := by
          cases hbb : (ca.val V w == BitVec.ofNat w v.toNat)
          · simp [hbb, BitVec.ofBool] at ha
          · exact beq_iff_eq.mp hbb
        have hvMem : (v, e) ∈ cases_ := Array.mem_of_find?_eq_some hf
        have hvLt : v.toNat < 2 ^ w := by
          obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hvMem
          have := Array.all_eq_true.mp hall i hi
          rw [hget] at this
          simpa using this
        have hu64 : u64 (ca.val V w) = v := by
          rw [hcaEq]; exact u64_ofNat v hvLt
        have hvg : v = g := by
          have := Array.find?_some hf
          exact beq_iff_eq.mp this
        rw [step_switch ops p s regs st cm hop, hfc, hu64, hvg]
        dsimp only; rw [hf]; rfl
      | none =>
        have hfold : ∀ (l : List (UInt64 × Edge)) (b0 : B),
            b0.le (l.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b0) ∧
            (l.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b0).vars = b0.vars ∧
            ((l.foldl (fun b ce => b.assumeNe w ca ce.1.toNat) b0).le bF →
              ∀ ce ∈ l, ca.val V w ≠ BitVec.ofNat w ce.1.toNat) := by
          intro l
          induction l with
          | nil => intro b0; exact ⟨B.le_refl _, rfl, fun _ _ h => by cases h⟩
          | cons ce l ih =>
            intro b0
            obtain ⟨hl1, hv1, hne1⟩ := assumeNe_ok G b0 w ca ce.1.toNat
            obtain ⟨hl2, hv2, hne2⟩ := ih (b0.assumeNe w ca ce.1.toNat)
            refine ⟨B.le_trans hl1 hl2, hv2.trans hv1, fun hle ce' hmem => ?_⟩
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hne1 (B.le_trans hl2 hle)
            · exact hne2 hle ce' hmem'
        obtain ⟨hlf, hvf, hnef⟩ := hfold cases_.toList b
        rw [Array.foldl_toList] at hlf hvf hnef
        refine sjump_ok hlf hvf fun hle regs st cm hr _ _ => ?_
        have hfc : fetch regs c = .int w (u64 (ca.val V w)) := by
          have := hr.fetch c; rw [hsc] at this; simpa [RegOK] using this
        have hfind : cases_.find? (·.1 == u64 (ca.val V w)) = none := by
          cases hf2 : cases_.find? (·.1 == u64 (ca.val V w)) with
          | none => rfl
          | some ce =>
            exfalso
            have hmem : ce ∈ cases_ := Array.mem_of_find?_eq_some hf2
            have hceEq : ce.1 = u64 (ca.val V w) := by
              have hbe := Array.find?_some hf2
              exact beq_iff_eq.mp hbe
            have hne := hnef hle ce (by simpa using hmem)
            apply hne
            apply BitVec.eq_of_toNat_eq
            rw [hceEq]
            simp only [u64, BitVec.toNat_ofNat, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ca.val V w).isLt (Nat.pow_le_pow_right (by omega) hw64)),
              Nat.mod_eq_of_lt (ca.val V w).isLt]
        rw [step_switch ops p s regs st cm hop, hfc]
        dsimp only; rw [hfind]; rfl
  | _ => trivial

theorem scall_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B)
    {g : Nat} {args : Array Opnd} (hop : (insAt p s.fn s.pc).op = .call g args) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (scall p E tgt (insAt p s.fn s.pc) s m b g args) := by
  unfold scall
  by_cases hd : s.depth ≥ p.maxDepth
  · simp only [hd, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm _ _ _ => by
      rw [step_call ops p s regs st cm hop, ite_eq_left hd]
  · simp only [hd, ↓reduceIte]
    exact snext_ok (B.le_refl _) rfl fun _ regs st cm hr hstk hm => by
      have hinit : RegsOK V (Array.replicate (p.fns.getD g default).nregs (.conc unset))
          (Array.replicate (p.fns.getD g default).nregs unset) :=
        ⟨by simp, fun _ _ _ => by simp [RegOK]⟩
      have hfold : ∀ (l : List Nat) (sr : Array SV) (cr : Array Val), RegsOK V sr cr →
          RegsOK V
            (l.foldl (fun r i => r.setIfInBounds (i + 1) (sfetch s.regs args[i]!)) sr)
            (l.foldl (fun r i => r.setIfInBounds (i + 1) (fetch regs args[i]!)) cr) := by
        intro l
        induction l with
        | nil => intro _ _ h; exact h
        | cons i l ih =>
          intro sr cr h
          exact ih _ _ (h.set (hr.fetch args[i]!) (i + 1))
      have hfregs := hfold (List.range args.size) _ _ hinit
      let st' := (⟨s.fn, s.pc + 1, regs, s.allocs, s.dst⟩ : Frame) :: st
      have hst : step ops p nh (s.th regs st) cm () =
          .next ({ s with
            fn := g, pc := 0,
            regs := (List.range args.size).foldl (fun r i => r.setIfInBounds (i + 1) (sfetch s.regs args[i]!))
              (Array.replicate (p.fns.getD g default).nregs (.conc unset)),
            allocs := [], dst := (insAt p s.fn s.pc).dst,
            stack := ⟨s.fn, s.pc + 1, s.regs, s.allocs, s.dst⟩ :: s.stack,
            depth := s.depth + 1, steps := s.steps + 1 }.th
            ((List.range args.size).foldl (fun r i => r.setIfInBounds (i + 1) (fetch regs args[i]!))
              (Array.replicate (p.fns.getD g default).nregs unset))
            st') cm () := by
        rw [step_call ops p s regs st cm hop]
        simp only [hd, ↓reduceIte]; rfl
      exact ⟨_, st', cm, hst, hfregs, ⟨⟨rfl, rfl, hr, rfl, rfl⟩, hstk⟩, hm⟩

theorem sret_ok {hP : PrivOK ops E.layout} (s : SThread) (m : σ) (b : B)
    {v : Option Opnd} (hop : (insAt p s.fn s.pc).op = .ret v) :
    StepOK ops p E tgt ans fa V bF hP s m b
      (sret ops E tgt (insAt p s.fn s.pc) s m b v) := by
  unfold sret
  have hrvAny : ∀ regs, RegsOK V s.regs regs →
      (v.map (fetch regs)).any isUnset = (v.map (sfetch s.regs)).any (·.unset) := by
    intro regs hr
    cases v with
    | none => rfl
    | some o => simp only [Option.map_some, Option.any_some]; exact (hr.fetch o).unset.symm
  by_cases hu : (v.map (sfetch s.regs)).any (·.unset) = true
  · simp only [hu, ↓reduceIte]
    exact sfault_ok (B.le_refl _) fun _ regs st cm hr _ _ => by
      rw [step_ret ops p s regs st cm hop]
      dsimp only; rw [hrvAny regs hr]; simp only [hu, ↓reduceIte]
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
          rw [hstS] at hstk
          obtain ⟨⟨hfn, hpc, hcregs, hal, hdst⟩, hrestOK⟩ := hstk
          obtain ⟨cf', cpc', cregs, calloc', cdst'⟩ := cfr
          simp only at hfn hpc hcregs hal hdst
          subst hfn; subst hpc; subst hal; subst hdst
          have hfree : ∀ (als : List Val) (m0 cm0 : σ), hP.rel V m0 s.sm cm0 →
              hP.rel V (als.foldl ops.free m0) s.sm (als.foldl ops.free cm0) := by
            intro als
            induction als with
            | nil => intro _ _ h; exact h
            | cons ptr als ih => intro _ _ h; exact ih _ _ (hP.free_ok V _ s.sm _ ptr h)
          have hm' := hfree s.allocs m cm hm
          have hcregs' : RegsOK V
              (match v.map (sfetch s.regs) with | some x => scregs.setIfInBounds s.dst x | none => scregs)
              (match v.map (fetch regs) with | some x => cregs.setIfInBounds s.dst x | none => cregs) := by
            cases v with
            | none => exact hcregs
            | some o => exact hcregs.set (hr.fetch o) s.dst
          have hstep : step ops p nh (s.th regs (⟨cf, cpc, cregs, calloc, cdst⟩ :: crest)) cm () =
              .next ({ s with
                fn := cf, pc := cpc,
                regs := match v.map (sfetch s.regs) with | some x => scregs.setIfInBounds s.dst x | none => scregs,
                allocs := calloc, dst := cdst, stack := srest,
                depth := s.depth - 1, steps := s.steps + 1 }.th
                (match v.map (fetch regs) with | some x => cregs.setIfInBounds s.dst x | none => cregs)
                crest) (s.allocs.foldl ops.free cm) () := by
            rw [step_ret ops p s regs _ cm hop]
            dsimp only; rw [hrvAny regs hr, huF]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          exact ⟨_, crest, s.allocs.foldl ops.free cm, hstep, hcregs', hrestOK, hm'⟩

theorem sstep_ok {hP : PrivOK ops E.layout} (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B) :
    StepOK ops p E tgt ans fa V bF hP s m b (sstep ops p E tgt s m b) := by
  unfold sstep
  cases hpo : pureOpnds (insAt p s.fn s.pc).op with
  | some os =>
    simp only [hpo]
    by_cases hall : os.all (fun o => (sfetch s.regs o).isConc) = true
    · simp only [hall, ↓reduceIte]
      exact sconc_ok s m b hpo hall
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      exact ssym_ok hI hF hG G s m b
  | none =>
    simp only [hpo]
    cases hop : (insAt p s.fn s.pc).op with
    | load ty a al => simp only [hop]; exact sload_ok G s m b hop
    | store ty v a al => simp only [hop]; exact sstore_ok G s m b hop
    | alloca ty cnt al => simp only [hop]; exact salloca_ok s m b hop
    | call g args => simp only [hop]; exact scall_ok s m b hop
    | ext name rty args => simp only [hop]; exact sext_ok s m b hop
    | sync k rty args prio => simp only [hop]; exact ssync_ok G s m b hop
    | fence ord => simp only [hop]; exact sfence_ok s m b hop
    | br e => simp only [hop]; exact sjump_ok (B.le_refl _) rfl fun _ regs st cm _ _ _ => step_br ops p s regs st cm hop
    | condbr c te fe => simp only [hop]; exact scondbr_ok G s m b hop
    | switch c dflt cases_ => simp only [hop]; exact sswitch_ok G s m b hop
    | fault f => simp only [hop]; exact sfault_ok (B.le_refl _) fun _ regs st cm _ _ _ => step_fault ops p s regs st cm hop
    | ret v => simp only [hop]; exact sret_ok s m b hop
    | _ => simp only [hop]; trivial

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
  intro n
  induction n with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    intro s m b h
    unfold run at h
    have hS := sstep_ok (p := p) (E := E) (tgt := tgt) (ans := ans) (fa := fa) (hP := hP) hI hF hG G s m b
    cases hs : sstep ops p E tgt s m b with
    | next s' m' b' =>
      rw [hs] at h hS
      obtain ⟨hle', hd⟩ := ih s' m' b' h
      obtain ⟨hle, hsim⟩ := hS
      refine ⟨B.le_trans hle hle', fun regs st cm hr hstk hm => ?_⟩
      obtain ⟨regs', st', cm', hc', hr', hstk', hm'⟩ := hsim hle' regs st cm hr hstk hm
      simp only [drive, hc']
      exact hd regs' st' cm' hr' hstk' hm'
    | hit b' c' =>
      rw [hs] at h hS
      cases h
      obtain ⟨hle, hhit⟩ := hS
      refine ⟨hle, fun regs st cm hr hstk hm => ?_⟩
      simp only [drive, hhit (B.le_refl _) hc regs st cm hr hstk hm]
    | stop _ =>
      rw [hs] at h; cases h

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
    obtain ⟨⟨ns, hns⟩, h⟩ := ih (B.conj bc q)
    simp only [List.foldl_cons]
    refine ⟨⟨#[{ op := .and, w := 1, a := bc.2, b := q }] ++ ns, by
      rw [hns]; simp [B.conj, B.node]⟩, fun hN hg => ?_⟩
    obtain ⟨h1, h2⟩ := h hN hg
    have hk : (l.foldl B.conj (B.conj bc q)).1.nodes[bc.1.nodes.size]? =
        some { op := .and, w := 1, a := bc.2, b := q } := by
      rw [hns]; simp [B.conj, B.node, Array.getElem?_append_left]
    have hv := hN _ _ hk
    simp only [holds, B.conj, B.node, Arg.val] at h1
    rw [hv] at h1
    simp [Node.sem] at h1
    refine ⟨h1.1, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact h1.2
    · exact h2 q' hq'

theorem ofThread_th {t : Thread} (h : t.stack = []) : (SThread.ofThread t).th t.regs [] = t := by
  cases t
  simp_all [SThread.ofThread, SThread.th]

/-- **Soundness of the formula**: if it holds for every value of its inputs, the thread reaches
the claimed fault for every answer of the launch (`ans`) and every result of the approximate
instructions (`fa`). -/
theorem formula_sound (hI : IntOK ops) (hF : FltOK ops) (hG : GepOK ops E.layout)
    (hP : PrivOK ops E.layout) {n : Nat} {t : Thread} {m : σ}
    {F : Symb.Prog} {vars : Array Nat} (h : formula ops p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (hall : ∀ env, F.holds env) (ans fa : Nat → UInt64) :
    drive ops p E tgt ans fa n t m 0 = true := by
  unfold formula at h
  split at h
  · cases h
  rename_i hst
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at hst
  split at h
  · cases h
  rename_i b c hrun
  split at h
  case isFalse => cases h
  rename_i hnd
  cases h
  let env : Nat → Nat := fun k => (ans (b.vars.toList.idxOf k)).toNat
  let V := getA ((b.goal c).vals env)
  have hN : NodesOK env V (b.goal c).nodes := fun k n hk => by
    obtain ⟨hk', rfl⟩ := Array.getElem?_eq_some_iff.mp hk
    exact Prog.vals_eq _ hwf env k hk'
  obtain ⟨⟨ns, hns⟩, hfold⟩ := conj_ok (env := env) (V := V) b.path.toList (b, c)
  rw [Array.foldl_toList] at hns hfold
  obtain ⟨hc, hpath⟩ := hfold hN (hall env)
  have G : Good env V b ans :=
    { node := fun k n hk => hN k n (by
        have hk' : k < b.nodes.size := (Array.getElem?_eq_some_iff.mp hk).1
        change (b.path.foldl B.conj (b, c)).1.nodes[k]? = some n
        rw [hns, Array.getElem?_append_left hk']
        exact hk)
      path := fun q hq => hpath q (by simpa using hq)
      vars := fun i v hv => by
        obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hv
        simp only [env]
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

/-- Concrete soundness matching `Symb.solve`'s LRAT check on `F.optProg`
(simplify → COI prune → `withDivFacts` → simplify → bit-blast). -/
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
