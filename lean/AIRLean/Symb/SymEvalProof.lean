import AIRLean.Symb.SymEval
import AIRLean.Symb.Simp
import AIRLean.Sem.IntVProof

/-!
# Soundness of the symbolic evaluator

A simulation: a symbolic thread `s` stands for the concrete threads `s.th regs` whose registers
agree with it (`RegsOK`) under the values `V` of the formula's nodes. `StepOK` says one symbolic
step is matched by one `cstep` (to a related thread, or to the claimed fault when the condition
holds), provided the final formula `bF` holds (`Good`: its node values, its assumptions, and its
inputs equal to the oracle's answers). `sstep_ok` proves it for every instruction, from
`Eval.step` unfolded per opcode (`step_pure`, `step_load`, ...) and the primitives'
specification (`IntOK`, `FltOK`, proved of the interpreter's by `intOK_concrete`,
`fltOK_concrete`); `run_ok` chains the steps, and `formula_sound` builds `Good` from a formula
that holds for every input.
-/

namespace AIRLean.Symb.SymEval
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-- The concrete thread of `s` with registers `regs`. -/
def SThread.th (s : SThread) (regs : Array Val) : Thread :=
  ⟨s.ctx, s.fn, s.pc, regs, s.allocs, s.dst, [], s.depth, s.steps, s.notes, s.pending⟩

def PV.elim {β : Type} (put : R Val → UInt8 → β) (fault : Fault → β) : PV → β
  | .put r n => put r n
  | .fault f => fault f

section
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog)

theorem pvK_eq {β : Type} (put : R Val → UInt8 → β) (fault : Fault → β) (f : Opnd → Val)
    (op : POp) : pvK ops put fault f op = (pv ops f op).elim put fault := by
  cases op <;> simp only [pv, pvK] <;> repeat' (first | rfl | split)

/-- `Eval.step`'s `fault` on the thread `s.th regs` at instruction `ins`. -/
def cfault (s : SThread) (regs : Array Val) (ins : PI) (m : σ) (f : Fault) : Out σ Unit :=
  .stop (.fault f ins.line) ({ s with steps := s.steps + 1 }.th regs) m ()

/-- `Eval.step`'s `put`. -/
def cput (s : SThread) (regs : Array Val) (ins : PI) (m : σ) (r : R Val) (n : UInt8) :
    Out σ Unit :=
  match r with
  | .ok v => .next ({ s with
      pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| (n ||| ins.note) }.th
        (regs.setIfInBounds ins.dst v)) m ()
  | .error f => cfault s regs ins m f

theorem step_pure (s : SThread) (regs : Array Val) (m : σ) {os : Array Opnd}
    (hpo : pureOpnds (insAt p s.fn s.pc).op = some os) :
    step ops p nh (s.th regs) m () =
      pvK ops (cput s regs (insAt p s.fn s.pc) m) (cfault s regs (insAt p s.fn s.pc) m)
        (fetch regs) (insAt p s.fn s.pc).op := by
  unfold step SThread.th
  simp only [insAt] at hpo ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins
  cases op <;> simp only [pureOpnds, reduceCtorEq] at hpo <;> rfl

/-- `Eval.step`'s thread after an event. -/
def yth (s : SThread) (regs : Array Val) (ins : PI) : Thread :=
  { s with pc := s.pc + 1, steps := s.steps + 1, pending := ins.dst }.th regs

theorem step_load (s : SThread) (regs : Array Val) (m : σ) {ty : Ty} {a : Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .load ty a al) :
    step ops p nh (s.th regs) m () =
      match address (fetch regs a) with
      | .ok ptr =>
        if p.shared ptr then
          .stop (.load ty ptr al (insAt p s.fn s.pc).line) (yth s regs (insAt p s.fn s.pc)) m ()
        else cput s regs (insAt p s.fn s.pc) m (ops.load m ty ptr al) 0
      | .error f => cfault s regs (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

theorem step_store (s : SThread) (regs : Array Val) (m : σ) {ty : Ty} {v a : Opnd}
    {al : Option Nat} (hop : (insAt p s.fn s.pc).op = .store ty v a al) :
    step ops p nh (s.th regs) m () =
      if isUnset (fetch regs v) then
        cfault s regs (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
      else match address (fetch regs a) with
      | .ok ptr =>
        if p.shared ptr then
          .stop (.store ty (fetch regs v) ptr al (insAt p s.fn s.pc).line)
            (yth s regs (insAt p s.fn s.pc)) m ()
        else match ops.store m ty (fetch regs v) ptr al with
          | .ok m' => .next ({ s with
              pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs) m' ()
          | .error f => cfault s regs (insAt p s.fn s.pc) m f
      | .error f => cfault s regs (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

/-- `Eval.step`'s count of an `alloca`. -/
def cntOf (regs : Array Val) : Option Opnd → R Nat
  | none => pure 1
  | some c => countOf (fetch regs c)

theorem step_alloca (s : SThread) (regs : Array Val) (m : σ) {ty : Ty} {cnt : Option Opnd}
    {al : Option Nat} (hop : (insAt p s.fn s.pc).op = .alloca ty cnt al) :
    step ops p nh (s.th regs) m () =
      match cntOf regs cnt with
      | .error f => cfault s regs (insAt p s.fn s.pc) m f
      | .ok n => match ops.alloca m ty n al with
        | .ok (m', ptr) => .next ({ s with
            pc := s.pc + 1, allocs := ptr :: s.allocs, steps := s.steps + 1 }.th
              (regs.setIfInBounds (insAt p s.fn s.pc).dst ptr)) m' ()
        | .error f => cfault s regs (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢; simp only [hop]; rfl

theorem step_ext (s : SThread) (regs : Array Val) (m : σ) {name : String} {rty : Ty}
    {args : Array Opnd} (hop : (insAt p s.fn s.pc).op = .ext name rty args)
    (hu : (args.map (fetch regs)).any hasUndef = false) :
    step ops p nh (s.th regs) m () =
      if (args.map (fetch regs)).any isUnset then
        cfault s regs (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
      else if p.yieldShared && (args.map (fetch regs)).any p.shared then
        .stop (.call name rty (args.map (fetch regs)) (insAt p s.fn s.pc).line)
          (yth s regs (insAt p s.fn s.pc)) m ()
      else match ops.call s.ctx name rty (args.map (fetch regs)) m with
      | .ok (some v, m') => .next ({ s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note }.th
            (regs.setIfInBounds (insAt p s.fn s.pc).dst v)) m' ()
      | .ok (none, m') => .next ({ s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }.th regs) m' ()
      | .error f => cfault s regs (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop
  simp only [hu, Bool.and_false, Bool.false_eq_true, ite_false, undefNote, UInt8.or_zero]
  rfl

/-- `Eval.step` on a `sync` instruction whose operands `vs` are set. -/
def syncOut (s : SThread) (regs : Array Val) (ins : PI) (m : σ) (k : Sync) (rty : Ty)
    (vs : Array Val) (prio : Nat) : Out σ Unit :=
  match k with
  | .barrier simd => .stop (.barrier simd vs prio ins.line) (yth s regs ins) m ()
  | .simd name consts => .stop (.simd name rty vs consts prio ins.line) (yth s regs ins) m ()
  | .fence => .stop (.fence none vs ins.line) (yth s regs ins) m ()
  | .atomic name =>
    let (ptrVal, argVals) :=
      if name.startsWith "air.store.system_coherent." || name.startsWith "air.store.device_coherent." then
        (vs.getD 1 unset, #[vs.getD 0 unset])
      else (vs.getD 0 unset, vs.extract 1 vs.size)
    match address ptrVal with
    | .ok ptr =>
      .stop (.atomic (.air name) rty ptr argVals ins.line) (yth s regs ins) m ()
    | .error f => cfault s regs ins m f

theorem step_sync (s : SThread) (regs : Array Val) (m : σ) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio : Nat} (hop : (insAt p s.fn s.pc).op = .sync k rty args prio)
    (hu : (args.map (fetch regs)).any isUnset = false) :
    step ops p nh (s.th regs) m () =
      syncOut s regs (insAt p s.fn s.pc) m k rty (args.map (fetch regs)) prio := by
  unfold step SThread.th; simp only [insAt] at hop hu ⊢
  simp only [hop, hu, Bool.false_eq_true, ite_false]
  cases k <;> rfl

theorem step_sync_unset (s : SThread) (regs : Array Val) (m : σ) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio : Nat} (hop : (insAt p s.fn s.pc).op = .sync k rty args prio)
    (hu : (args.map (fetch regs)).any isUnset = true) :
    step ops p nh (s.th regs) m () =
      cfault s regs (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition") := by
  unfold step SThread.th; simp only [insAt] at hop hu ⊢
  simp only [hop, hu, ite_true]; rfl

theorem step_fence (s : SThread) (regs : Array Val) (m : σ) {ord : IR.Ordering}
    (hop : (insAt p s.fn s.pc).op = .fence ord) :
    step ops p nh (s.th regs) m () =
      .stop (.fence (some ord) #[] (insAt p s.fn s.pc).line) (yth s regs (insAt p s.fn s.pc)) m () := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

/-- `Eval.step`'s `jump`. -/
def jth (s : SThread) (regs : Array Val) (e : Edge) : Thread :=
  { s with pc := e.pc, steps := s.steps + 1 }.th (applyMoves regs e.moves)

theorem step_br (s : SThread) (regs : Array Val) (m : σ) {e : Edge}
    (hop : (insAt p s.fn s.pc).op = .br e) :
    step ops p nh (s.th regs) m () = .next (jth s regs e) m () := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

theorem step_condbr (s : SThread) (regs : Array Val) (m : σ) {c : Opnd} {te fe : Edge}
    (hop : (insAt p s.fn s.pc).op = .condbr c te fe) :
    step ops p nh (s.th regs) m () =
      match fetch regs c with
      | .int _ b => .next (jth s regs (if b &&& 1 != 0 then te else fe)) m ()
      | x => if isUnset x then
          cfault s regs (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
        else cfault s regs (insAt p s.fn s.pc) m (.poisonUse "branch condition") := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

theorem step_switch (s : SThread) (regs : Array Val) (m : σ) {c : Opnd} {dflt : Edge}
    {cases : Array (UInt64 × Edge)} (hop : (insAt p s.fn s.pc).op = .switch c dflt cases) :
    step ops p nh (s.th regs) m () =
      match fetch regs c with
      | .int _ b => .next (jth s regs ((cases.find? (·.1 == b)).elim dflt (·.2))) m ()
      | .wide _ lo hi => .next (jth s regs (if hi == 0 then (cases.find? (·.1 == lo)).elim dflt (·.2) else dflt)) m ()
      | x => if isUnset x then
          cfault s regs (insAt p s.fn s.pc) m (.unsupported "use of a local before its definition")
        else cfault s regs (insAt p s.fn s.pc) m (.poisonUse "switch condition") := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

theorem step_fault (s : SThread) (regs : Array Val) (m : σ) {f : Fault}
    (hop : (insAt p s.fn s.pc).op = .fault f) :
    step ops p nh (s.th regs) m () = cfault s regs (insAt p s.fn s.pc) m f := by
  unfold step SThread.th; simp only [insAt] at hop ⊢
  generalize (p.fns.getD s.fn default).code.getD s.pc default = ins at *
  obtain ⟨op, dst, line, note⟩ := ins; simp only at hop; subst hop; rfl

end

/-! ## Registers -/

open AIRLean.Sem.Int (u64 ofW)

/-- A 1-bit operand that is true under the node values `V`. -/
def holds (V : Nat → PBV) (c : Arg) : Prop := (c.val V 1).getLsbD 0 = true

/-- A symbolic register and the concrete one, under the node values `V`. -/
def RegOK (V : Nat → PBV) : SV → Val → Prop
  | .conc v, x => x = v
  | .int w a, x => x = .int w (u64 (a.val V w))
  | .flt k, x => ∃ bits, x = .flt k bits

def RegsOK (V : Nat → PBV) (ss : Array SV) (vs : Array Val) : Prop :=
  ss.size = vs.size ∧ ∀ i (h1 : i < ss.size) (h2 : i < vs.size), RegOK V ss[i] vs[i]

section Regs
variable {V : Nat → PBV}

theorem RegsOK.getD {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) (i : Nat) :
    RegOK V (ss.getD i (.conc unset)) (vs.getD i unset) := by
  unfold Array.getD
  split
  · rename_i hi
    have hi' : i < vs.size := h.1 ▸ hi
    simp only [hi', ↓reduceDIte]
    exact h.2 i hi hi'
  · rename_i hi
    have hi' : ¬ i < vs.size := h.1 ▸ hi
    simp only [hi', ↓reduceDIte]
    rfl

theorem RegsOK.fetch {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) (o : Opnd) :
    RegOK V (sfetch ss o) (Eval.fetch vs o) := by
  cases o with
  | reg i => exact h.getD i
  | const v => rfl

theorem RegsOK.set {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) {sv : SV} {v : Val}
    (hv : RegOK V sv v) (d : Nat) : RegsOK V (ss.setIfInBounds d sv) (vs.setIfInBounds d v) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have h1' : i < ss.size := by simpa using h1
  have h2' : i < vs.size := by simpa using h2
  rw [Array.getElem_setIfInBounds h1', Array.getElem_setIfInBounds h2']
  split
  · exact hv
  · exact h.2 i h1' h2'

theorem RegsOK.writeAll {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs)
    {l : List (Nat × SV × Val)} (hl : ∀ x ∈ l, RegOK V x.2.1 x.2.2) :
    RegsOK V (swriteAll ss (l.map fun x => (x.1, x.2.1)))
      (Eval.writeAll vs (l.map fun x => (x.1, x.2.2))) := by
  induction l generalizing ss vs with
  | nil => exact h
  | cons x l ih =>
    simp only [swriteAll, Eval.writeAll, List.map_cons, List.foldl_cons] at ih ⊢
    exact ih (h.set (hl x (by simp)) _) (fun y hy => hl y (by simp [hy]))

theorem RegsOK.moves {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs)
    (ms : List (Nat × Opnd)) : RegsOK V (sApplyMoves ss ms) (applyMoves vs ms) := by
  rw [applyMoves_eq]
  have := h.writeAll (l := ms.map fun d => (d.1, sfetch ss d.2, Eval.fetch vs d.2))
    (fun x hx => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      exact h.fetch d.2)
  simpa [sApplyMoves, List.map_map, Function.comp_def] using this

theorem RegsOK.conc {vs : Array Val} : RegsOK V (vs.map .conc) vs :=
  ⟨by simp, fun _ _ _ => by simp [RegOK]⟩

@[simp] theorem Arg.val_imm (get : Nat → PBV) (w v : Nat) : (Arg.imm v).val get w = BitVec.ofNat w v :=
  rfl

/-- A known operand is the concrete one. -/
theorem RegOK.val {sv : SV} {v : Val} (h : RegOK V sv v) (hc : sv.isConc = true) : v = sv.val := by
  cases sv <;> simp_all [SV.isConc, RegOK, SV.val]

theorem RegOK.unset {sv : SV} {v : Val} (h : RegOK V sv v) : sv.unset = isUnset v := by
  cases sv with
  | conc u => simp [RegOK] at h; simp [h, SV.unset]
  | int w a => simp [RegOK] at h; simp [h, SV.unset, isUnset]
  | flt k => obtain ⟨_, rfl⟩ := h; simp [SV.unset, isUnset]

theorem RegOK.poisoned {sv : SV} {v : Val} (h : RegOK V sv v) : sv.poisoned = poisoned v := by
  cases sv with
  | conc u => simp [RegOK] at h; simp [h, SV.poisoned]
  | int w a => simp [RegOK] at h; simp [h, SV.poisoned, SymEval.poisoned]
  | flt k => obtain ⟨_, rfl⟩ := h; simp [SV.poisoned, SymEval.poisoned]

theorem u64_ofNat {w : Nat} (x : UInt64) (h : x.toNat < 2 ^ w) :
    u64 (BitVec.ofNat w x.toNat) = x := by
  apply UInt64.toNat_inj.mp
  simp only [u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt x.toNat_lt]

/-- An operand as a formula operand: the concrete register is its value. -/
theorem intArg_ok {w : Nat} {sv : SV} {a : Arg} {v : Val} (h : intArg w sv = some a)
    (hv : RegOK V sv v) : v = .int w (u64 (a.val V w)) := by
  cases sv with
  | int w' a' =>
    simp only [intArg] at h
    split at h
    · rename_i hw'
      cases h; cases hw'; exact hv
    · cases h
  | conc u =>
    simp only [RegOK] at hv
    rw [hv]
    cases u with
    | int w' x =>
      simp only [intArg] at h
      split at h
      · rename_i hx
        cases h
        obtain ⟨rfl, hlt⟩ := hx
        simp only [Arg.val, u64_ofNat x hlt]
      · cases h
    | _ => simp [intArg] at h
  | flt k => simp [intArg] at h

end Regs

/-! ## The formula so far -/

/-- `b'` extends `b`: more nodes, assumptions and inputs. -/
def B.le (b b' : B) : Prop :=
  ∃ ns ps vs, b'.nodes = b.nodes ++ ns ∧ b'.path = b.path ++ ps ∧ b'.vars = b.vars ++ vs

theorem B.le_refl (b : B) : b.le b := ⟨#[], #[], #[], by simp, by simp, by simp⟩

theorem B.le_trans {b b' b'' : B} (h : b.le b') (h' : b'.le b'') : b.le b'' := by
  obtain ⟨n, p, v, hn, hp, hv⟩ := h
  obtain ⟨n', p', v', hn', hp', hv'⟩ := h'
  exact ⟨n ++ n', p ++ p', v ++ v', by simp [hn', hn], by simp [hp', hp], by simp [hv', hv]⟩

theorem B.le_node (b : B) (n : Node) : b.le (b.node n).1 :=
  ⟨#[n], #[], #[], by simp [B.node], by simp [B.node], by simp [B.node]⟩

theorem B.le_of_node {b bF : B} {n : Node} (h : (b.node n).1.le bF) : b.le bF :=
  B.le_trans (B.le_node b n) h

theorem B.le_assume (b : B) (c : Arg) : b.le (b.assume c) :=
  ⟨#[], #[c], #[], by simp [B.assume], by simp [B.assume], by simp [B.assume]⟩

theorem B.le_of_assume {b bF : B} {c : Arg} (h : (b.assume c).le bF) : b.le bF :=
  B.le_trans (B.le_assume b c) h

theorem B.le_fresh (b : B) (w : Nat) : b.le (b.fresh w).1 :=
  ⟨#[{ op := .var, w }], #[], #[b.nodes.size], by simp [B.fresh, B.node], by simp [B.fresh, B.node],
    by simp [B.fresh, B.node]⟩

@[simp] theorem B.node_vars (b : B) (n : Node) : (b.node n).1.vars = b.vars := rfl
@[simp] theorem B.assume_vars (b : B) (c : Arg) : (b.assume c).vars = b.vars := rfl
@[simp] theorem B.fresh_vars (b : B) (w : Nat) : (b.fresh w).1.vars = b.vars.push b.nodes.size := rfl

/-- The final formula `bF` holds under `env` (node values `V`), and the inputs are the answers
of `ans`. -/
structure Good (env : Nat → Nat) (V : Nat → PBV) (bF : B) (ans : Nat → UInt64) : Prop where
  node : ∀ k n, bF.nodes[k]? = some n → V k = ⟨n.sem k env V⟩
  path : ∀ q ∈ bF.path, holds V q
  vars : ∀ i v, bF.vars[i]? = some v → env v = (ans i).toNat

section Good
variable {env : Nat → Nat} {V : Nat → PBV} {bF : B} {ans : Nat → UInt64}

theorem Good.val (G : Good env V bF ans) {b : B} {n : Node} (h : (b.node n).1.le bF) :
    (b.node n).2.val V n.w = n.sem b.nodes.size env V := by
  obtain ⟨ns, _, _, hn, _, _⟩ := h
  have : bF.nodes[b.nodes.size]? = some n := by
    simp [hn, B.node, Array.getElem?_append_left]
  simp only [B.node, Arg.val]
  rw [G.node _ _ this]
  simp

theorem Good.assumed (G : Good env V bF ans) {b : B} {c : Arg} (h : (b.assume c).le bF) :
    holds V c := by
  obtain ⟨_, ps, _, _, hp, _⟩ := h
  exact G.path c (by simp [hp, B.assume])

theorem Good.fresh (G : Good env V bF ans) {b : B} {w : Nat} (h : (b.fresh w).1.le bF) :
    (b.fresh w).2.val V w = BitVec.ofNat w (ans b.vars.size).toNat := by
  obtain ⟨ns, _, vs, hn, _, hv⟩ := h
  have hv : bF.vars[b.vars.size]? = some b.nodes.size := by
    simp [hv, B.fresh, B.node, Array.getElem?_append_left]
  have hn : bF.nodes[b.nodes.size]? = some { op := .var, w } := by
    simp [hn, B.fresh, B.node, Array.getElem?_append_left]
  simp only [B.fresh, B.node, Arg.val]
  rw [G.node _ _ hn]
  simp [Node.sem, G.vars _ _ hv]

theorem Good.val_at (G : Good env V bF ans) {b : B} {n : Node} (h : (b.node n).1.le bF) (w : Nat) :
    (b.node n).2.val V w = (n.sem b.nodes.size env V).setWidth w := by
  obtain ⟨ns, _, _, hn, _, _⟩ := h
  have : bF.nodes[b.nodes.size]? = some n := by
    simp [hn, B.node, Array.getElem?_append_left]
  simp only [B.node, Arg.val]
  rw [G.node _ _ this]

theorem Good.val_at' (G : Good env V bF ans) {b : B} {n : Node} (h : (b.node n).1.le bF) (w : Nat) :
    (Arg.node b.nodes.size).val V w = (n.sem b.nodes.size env V).setWidth w :=
  G.val_at h w

theorem Good.holds_node (G : Good env V bF ans) {b : B} {n : Node} (h : (b.node n).1.le bF) :
    holds V (b.node n).2 = (n.sem b.nodes.size env V).getLsbD 0 := by
  obtain ⟨ns, _, _, hn, _, _⟩ := h
  have : bF.nodes[b.nodes.size]? = some n := by
    simp [hn, B.node, Array.getElem?_append_left]
  simp only [holds, B.node, Arg.val]
  rw [G.node _ _ this]
  simp

end Good

/-! ## The primitives -/

open AIRLean.Sem.Int.V (binSpec isFloat)

/-- The integer primitives on values: the specification (`Int.V.binSpec`, `IntSpec`). -/
structure IntOK {σ : Type} (ops : Ops σ) : Prop where
  bin : ∀ op fl lane w (X Y : BitVec w), 0 < w → w ≤ 64 →
    ops.ibin op fl lane (.int w (u64 X)) (.int w (u64 Y)) =
      (binSpec op (Concrete.intFlags fl) (.value X) (.value Y)).map (ofW w)
  cmp : ∀ pr lane w (X Y : BitVec w), 0 < w → w ≤ 64 →
    ops.icmp pr lane (.int w (u64 X)) (.int w (u64 Y)) =
      .ok (.int 1 (u64 (BitVec.ofBool (IntSpec.icmp pr X Y))))
  zext : ∀ w v (X : BitVec w), 0 < w → w < v → v ≤ 64 →
    ops.icast .zext (.int w) (.int v) (.int w (u64 X)) = .ok (.int v (u64 (X.setWidth v)))
  sext : ∀ w v (X : BitVec w), 0 < w → w < v → v ≤ 64 →
    ops.icast .sext (.int w) (.int v) (.int w (u64 X)) = .ok (.int v (u64 (X.signExtend v)))
  trunc : ∀ w v (X : BitVec w), 0 < v → v < w → w ≤ 64 →
    ops.icast .trunc (.int w) (.int v) (.int w (u64 X)) = .ok (.int v (u64 (X.setWidth v)))

/-- The float primitives give a float of the format. -/
structure FltOK {σ : Type} (ops : Ops σ) : Prop where
  bin : ∀ op fl k a b, isFloat op = true →
    ∃ c, ops.fbin op fl k (.flt k a) (.flt k b) = .ok (.flt k c)
  neg : ∀ fl k a, ∃ c, ops.fneg fl k (.flt k a) = .ok (.flt k c)

theorem intOK_concrete (L : Layout) (ftz : Bool) : IntOK (Concrete.ops L ftz) where
  bin op fl lane w X Y h0 hw := by
    change Concrete.ibin op fl (.int w (u64 X)) (.int w (u64 Y)) = _
    simp only [Concrete.ibin, beq_self_eq_true, Concrete.okW, h0, hw, decide_true, Bool.and_self,
      ite_true]
    exact Int.V.binS_eq h0 hw op _ X Y
  cmp pr lane w X Y h0 hw := by
    change Concrete.icmp pr (.int w (u64 X)) (.int w (u64 Y)) = _
    simp only [Concrete.icmp, beq_self_eq_true, Concrete.okW, h0, hw, decide_true, Bool.and_self,
      ite_true, Int.icmp_eq h0 hw, Int.V.ofBool_eq]
    rfl
  zext w v X h0 hwv hv := by
    change Concrete.icast .zext (.int w) (.int v) (.int w (u64 X)) = _
    simp only [Concrete.icast, beq_self_eq_true, Concrete.okW, h0, hwv, decide_true,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      show w ≤ 64 by omega, show 0 < v by omega, hv]
    rw [(Int.rel_zext (Nat.le_of_lt hwv) (Int.rel_u64 (show w ≤ 64 by omega) X)).eq_u64]; rfl
  sext w v X h0 hwv hv := by
    change Concrete.icast .sext (.int w) (.int v) (.int w (u64 X)) = _
    simp only [Concrete.icast, beq_self_eq_true, Concrete.okW, h0, hwv, decide_true,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      show w ≤ 64 by omega, show 0 < v by omega, hv]
    rw [(Int.rel_sext h0 (Nat.le_of_lt hwv) hv (Int.rel_u64 (show w ≤ 64 by omega) X)).eq_u64]; rfl
  trunc w v X h0 hvw hw := by
    change Concrete.icast .trunc (.int w) (.int v) (.int w (u64 X)) = _
    simp only [Concrete.icast, beq_self_eq_true, Concrete.okW, h0, hvw, decide_true,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      show 0 < w by omega, show v ≤ 64 by omega, hw]
    rw [(Int.rel_trunc (show v ≤ 64 by omega) (Int.rel_u64 hw X)).eq_u64]; rfl

theorem fkind_beq (k : FKind) : (k == k) = true := by cases k <;> rfl

theorem fltOK_concrete (L : Layout) (ftz : Bool) : FltOK (Concrete.ops L ftz) where
  bin op fl k a b h := by
    change ∃ c, Concrete.fbin ftz op k (.flt k a) (.flt k b) = _
    cases op <;> simp [isFloat] at h <;>
      exact ⟨_, by simp [Concrete.fbin, Concrete.fbinOf, fkind_beq]; rfl⟩
  neg fl k a := ⟨_, rfl⟩

/-! ## One step -/

theorem havoc_ok {V : Nat → PBV} {s : SThread} {regs : Array Val} (h : RegsOK V s.regs regs)
    (ins : PI) (x : UInt64) :
    ∃ regs', havoc ins x (s.th regs) = (havocS ins s).th regs' ∧
      RegsOK V (havocS ins s).regs regs' := by
  unfold havoc havocS
  by_cases ha : approxIns ins = true
  · simp only [ha, ite_true]
    by_cases hd : ins.dst < s.regs.size
    · have hd' : ins.dst < regs.size := h.1 ▸ hd
      have hr := h.2 _ hd hd'
      simp only [SThread.th, Array.getElem?_eq_getElem hd, Array.getElem?_eq_getElem hd']
      revert hr
      generalize s.regs[ins.dst] = sv
      generalize regs[ins.dst] = v
      intro hr
      cases sv with
      | conc u =>
        simp only [RegOK] at hr
        subst hr
        cases v with
        | flt k b => exact ⟨_, rfl, h.set (show RegOK V (.flt k) _ from ⟨x, rfl⟩) _⟩
        | _ => exact ⟨regs, rfl, h⟩
      | int w a => simp only [RegOK] at hr; subst hr; exact ⟨regs, rfl, h⟩
      | flt k =>
        obtain ⟨b, rfl⟩ := hr
        exact ⟨_, rfl, h.set (show RegOK V (.flt k) _ from ⟨x, rfl⟩) _⟩
    · have hd' : ¬ ins.dst < regs.size := h.1 ▸ hd
      simp only [SThread.th, Array.getElem?_eq_none (Nat.le_of_not_lt hd),
        Array.getElem?_eq_none (Nat.le_of_not_lt hd')]
      exact ⟨regs, rfl, h⟩
  · simp only [ha, Bool.false_eq_true, ite_false]
    exact ⟨regs, rfl, h⟩

section Sim
variable {σ : Type} (ops : Ops σ) (p : Eval.Prog) (E : Env) (tgt : Target) (ans fa : Nat → UInt64)
  (V : Nat → PBV) (bF : B)

/-- One symbolic step `o` from `s` (formula `b`) is simulated by `cstep`: from every concrete
thread related to `s` it continues to a related thread, or hits the fault, provided the
formula `bF` that the run ends with holds. -/
def StepOK (s : SThread) (m : σ) (b : B) : SOut σ → Prop
  | .next s' m' b' => b.le b' ∧ (b'.le bF → ∀ regs, RegsOK V s.regs regs → ∃ regs',
      cstep ops p E tgt ans fa (s.th regs) m b.vars.size = .cont (s'.th regs') m' b'.vars.size ∧
        RegsOK V s'.regs regs')
  | .hit b' c => b.le b' ∧ (b'.le bF → holds V c → ∀ regs, RegsOK V s.regs regs →
      cstep ops p E tgt ans fa (s.th regs) m b.vars.size = .stop true)
  | .stop _ => True

variable {ops p E tgt ans fa V bF}

theorem cstep_next {s s1 : SThread} {regs r1 : Array Val} {m m' : σ} {j : Nat}
    (hstep : step ops p nh (s.th regs) m () = .next (s1.th r1) m' ()) (hr : RegsOK V s1.regs r1) :
    ∃ regs', cstep ops p E tgt ans fa (s.th regs) m j =
        .cont ((havocS (insAt p s.fn s.pc) s1).th regs') m' j ∧
      RegsOK V (havocS (insAt p s.fn s.pc) s1).regs regs' := by
  obtain ⟨r', h1, h2⟩ := havoc_ok hr (insAt p s.fn s.pc) (fa s.steps)
  refine ⟨r', ?_, h2⟩
  unfold cstep
  rw [hstep]
  exact congrArg (CS.cont · m' j) h1

theorem cstep_stop {s : SThread} {regs : Array Val} {m m' : σ} {j : Nat} {e : ThreadEvent}
    {t' : Thread} (hstep : step ops p nh (s.th regs) m () = .stop e t' m' ()) :
    cstep ops p E tgt ans fa (s.th regs) m j = react E tgt ans e t' m' j := by
  unfold cstep
  rw [hstep]

theorem sput_ok {s : SThread} {m : σ} {b0 b : B} {sv : SV} {n : UInt8} (hb : b0.le b)
    (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs, RegsOK V s.regs regs → ∃ v, RegOK V sv v ∧
      step ops p nh (s.th regs) m () = cput s regs (insAt p s.fn s.pc) m (.ok v) n) :
    StepOK ops p E tgt ans fa V bF s m b0 (sput (insAt p s.fn s.pc) s m b sv n) := by
  unfold sput
  split
  · trivial
  · refine ⟨hb, fun hle regs hr => ?_⟩
    obtain ⟨v, hv, hs⟩ := hstep hle regs hr
    obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
      (j := b0.vars.size) (s1 := { s with
        pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst sv, steps := s.steps + 1,
        notes := s.notes ||| (n ||| (insAt p s.fn s.pc).note) }) hs (hr.set hv _)
    exact ⟨r', by rw [h1, hj], h2⟩

theorem sfault_ok {s : SThread} {m : σ} {b0 b : B} {f : Fault} (hb : b0.le b)
    (hstep : ∀ regs, RegsOK V s.regs regs →
      step ops p nh (s.th regs) m () = cfault s regs (insAt p s.fn s.pc) m f) :
    StepOK ops p E tgt ans fa V bF s m b0 (sfault E tgt (insAt p s.fn s.pc) b f) := by
  unfold sfault
  split
  · rename_i hhit
    refine ⟨hb, fun _ _ regs hr => ?_⟩
    rw [cstep_stop (hstep regs hr)]
    simp [react, hhit]
  · trivial

theorem sjump_ok {s : SThread} {m : σ} {b0 b : B} {e : Edge} (hb : b0.le b)
    (hj : b.vars = b0.vars)
    (hstep : b.le bF → ∀ regs, RegsOK V s.regs regs →
      step ops p nh (s.th regs) m () = .next (jth s regs e) m ()) :
    StepOK ops p E tgt ans fa V bF s m b0 (sjump (insAt p s.fn s.pc) s m b e) := by
  refine ⟨hb, fun hle regs hr => ?_⟩
  obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
    (j := b0.vars.size) (s1 := { s with
      pc := e.pc, regs := sApplyMoves s.regs e.moves, steps := s.steps + 1 })
    (hstep hle regs hr) (hr.moves e.moves)
  exact ⟨r', by rw [h1, hj], h2⟩

theorem sresume_ok {s : SThread} {m : σ} {b0 b : B} {ov : Option SV} (hb : b0.le b)
    (hstep : b.le bF → ∀ regs, RegsOK V s.regs regs → ∃ cv : Option Val,
      (match ov, cv with
        | some x, some v => RegOK V x v
        | none, none => True
        | _, _ => False) ∧
      cstep ops p E tgt ans fa (s.th regs) m b0.vars.size =
        .cont (resume (yth s regs (insAt p s.fn s.pc)) cv) m b.vars.size) :
    StepOK ops p E tgt ans fa V bF s m b0 (sresume s m b (insAt p s.fn s.pc) ov) := by
  refine ⟨hb, fun hle regs hr => ?_⟩
  obtain ⟨cv, hrel, hc⟩ := hstep hle regs hr
  cases ov <;> cases cv <;> simp only at hrel
  · exact ⟨regs, hc, hr⟩
  · exact ⟨_, hc, hr.set hrel _⟩

theorem sanswer_ok {env : Nat → Nat} (G : Good env V bF ans) {ty : Ty} {b b' : B} {x : SV}
    (h : sanswer ty b = some (b', x)) :
    b.le b' ∧ b'.vars.size = b.vars.size + 1 ∧
      (b'.le bF → ∃ v, answer ty (ans b.vars.size) = some v ∧ RegOK V x v) := by
  unfold sanswer at h
  cases ty with
  | int w =>
    simp only at h
    split at h
    · rename_i hw
      cases h
      refine ⟨B.le_fresh b w, by simp, fun hle => ⟨.int w (ans b.vars.size &&& mask w),
        by simp [answer, hw], ?_⟩⟩
      simp only [RegOK, G.fresh hle]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [Int.toNat_and_mask hw.2]
      simp [u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by omega) hw.2))]
    · cases h
  | float k =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B.le_fresh b 64, by simp, fun _ => ⟨_, rfl, _, rfl⟩⟩
  | _ => cases h

/-- A known operand is the concrete one. -/
theorem fetch_conc {s : SThread} {o : Opnd} {u : Val} (h : sfetch s.regs o = .conc u) {regs : Array Val}
    (hr : RegsOK V s.regs regs) : fetch regs o = u := by
  have := hr.fetch o
  rw [h] at this
  exact this

theorem sload_ok {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B) {ty : Ty}
    {a : Opnd} {al : Option Nat} (hop : (insAt p s.fn s.pc).op = .load ty a al) :
    StepOK ops p E tgt ans fa V bF s m b (sload ops p E tgt (insAt p s.fn s.pc) s m b ty a al) := by
  unfold sload
  cases hsa : sfetch s.regs a with
  | conc av =>
    have hstep := fun regs (hr : RegsOK V s.regs regs) => (step_load ops p s regs m hop).trans
      (by rw [fetch_conc hsa hr])
    simp only
    cases had : address av with
    | ok ptr =>
      simp only
      by_cases hsh : p.shared ptr = true
      · simp only [hsh, ite_true]
        have hstop : ∀ regs, RegsOK V s.regs regs → ∀ j, cstep ops p E tgt ans fa (s.th regs) m j =
            react E tgt ans (.load ty ptr al (insAt p s.fn s.pc).line)
              (yth s regs (insAt p s.fn s.pc)) m j := fun regs hr j =>
          cstep_stop ((hstep regs hr).trans (by simp only [had, hsh, ite_true]))
        by_cases hhit : tgt.hit E (.load ty ptr al (insAt p s.fn s.pc).line) = true
        · simp only [hhit, ite_true]
          refine ⟨B.le_refl _, fun _ _ regs hr => ?_⟩
          rw [hstop regs hr]
          simp [react, hhit]
        · simp only [hhit, Bool.false_eq_true, ite_false]
          cases ptr with
          | ptr as q =>
            simp only
            split
            · trivial
            · rename_i hsz
              cases hrd : E.read ty q with
              | some v =>
                exact sresume_ok (B.le_refl _) fun _ regs hr => ⟨some v, rfl, by
                  rw [hstop regs hr]; simp [react, hhit, hsz, hrd]⟩
              | none =>
                simp only
                cases hsan : sanswer ty b with
                | none => trivial
                | some bx =>
                  obtain ⟨b', x⟩ := bx
                  obtain ⟨hle, hsize, hv⟩ := sanswer_ok G hsan
                  exact sresume_ok hle fun hle' regs hr => by
                    obtain ⟨v, hans, hxv⟩ := hv hle'
                    exact ⟨some v, hxv, by
                      rw [hstop regs hr, hsize]; simp [react, hhit, hsz, hrd, hans]⟩
          | _ => trivial
      · simp only [hsh, Bool.false_eq_true, ite_false]
        cases hl : ops.load m ty ptr al with
        | ok v =>
          exact sput_ok (B.le_refl _) rfl fun _ regs hr => ⟨v, rfl, (hstep regs hr).trans
            (by simp only [had, hsh, Bool.false_eq_true, ite_false, hl])⟩
        | error f =>
          exact sfault_ok (B.le_refl _) fun regs hr => (hstep regs hr).trans
            (by simp only [had, hsh, Bool.false_eq_true, ite_false, hl]; rfl)
    | error f =>
      exact sfault_ok (B.le_refl _) fun regs hr => (hstep regs hr).trans (by simp only [had])
  | _ => trivial

theorem hit_store (ty : Ty) (v v' ptr : Val) (al : Option Nat) (l : Nat) :
    tgt.hit E (.store ty v ptr al l) = tgt.hit E (.store ty v' ptr al l) := by
  cases ptr <;> rfl

theorem sstore_ok (s : SThread) (m : σ) (b : B) {ty : Ty} {v a : Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .store ty v a al) :
    StepOK ops p E tgt ans fa V bF s m b (sstore ops p E tgt (insAt p s.fn s.pc) s m b ty v a al) := by
  unfold sstore
  have hst := fun regs => step_store ops p s regs m hop
  have hx := fun regs (hr : RegsOK V s.regs regs) => hr.fetch v
  simp only
  split
  · rename_i hu
    exact sfault_ok (B.le_refl _) fun regs hr => by
      rw [hst regs, ← (hx regs hr).unset, hu]; rfl
  · rename_i hu
    have hu' : ∀ regs, RegsOK V s.regs regs → isUnset (fetch regs v) = false := fun regs hr => by
      rw [← (hx regs hr).unset]; simpa using hu
    cases hsa : sfetch s.regs a with
    | conc av =>
      have hstep := fun regs (hr : RegsOK V s.regs regs) => (hst regs).trans
        (by rw [hu' regs hr, fetch_conc hsa hr])
      simp only [Bool.false_eq_true, ite_false] at hstep
      simp only
      cases had : address av with
      | ok ptr =>
        simp only
        by_cases hsh : p.shared ptr = true
        · simp only [hsh, ite_true]
          have hstop : ∀ regs, RegsOK V s.regs regs → ∀ j,
              cstep ops p E tgt ans fa (s.th regs) m j = react E tgt ans (.store ty (fetch regs v) ptr al (insAt p s.fn s.pc).line)
                (yth s regs (insAt p s.fn s.pc)) m j := fun regs hr j =>
            cstep_stop ((hstep regs hr).trans (by simp only [had, hsh, ite_true]))
          by_cases hhit :
              tgt.hit E (.store ty (sfetch s.regs v).val ptr al (insAt p s.fn s.pc).line) = true
          · simp only [hhit, ite_true]
            refine ⟨B.le_refl _, fun _ _ regs hr => ?_⟩
            rw [hstop regs hr]
            rw [hit_store (v' := fetch regs v)] at hhit
            simp [react, hhit]
          · simp only [hhit, Bool.false_eq_true, ite_false]
            cases ptr with
            | ptr as q =>
              simp only
              split
              · rename_i hok
                exact sresume_ok (B.le_refl _) fun _ regs hr => ⟨none, trivial, by
                  rw [hstop regs hr]
                  rw [hit_store (v' := fetch regs v)] at hhit
                  rw [(hx regs hr).poisoned] at hok
                  simp [react, hhit, hok]⟩
              · trivial
            | _ => trivial
        · simp only [hsh, Bool.false_eq_true, ite_false]
          cases hxv : sfetch s.regs v with
          | conc xv =>
            simp only
            cases hs : ops.store m ty xv ptr al with
            | ok m' =>
              refine ⟨B.le_refl _, fun _ regs hr => ?_⟩
              obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
                (j := b.vars.size) (s1 := { s with
                  pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 })
                ((hstep regs hr).trans (by
                  simp only [had, hsh, Bool.false_eq_true, ite_false, fetch_conc hxv hr, hs]; rfl)) hr
              exact ⟨r', h1, h2⟩
            | error f =>
              exact sfault_ok (B.le_refl _) fun regs hr => (hstep regs hr).trans
                (by simp only [had, hsh, Bool.false_eq_true, ite_false, fetch_conc hxv hr, hs])
          | _ => trivial
      | error f =>
        exact sfault_ok (B.le_refl _) fun regs hr => (hstep regs hr).trans (by simp only [had])
    | _ => trivial

theorem pv_congr {f g : Opnd → Val} {op : POp} {os : Array Opnd} (hpo : pureOpnds op = some os)
    (h : ∀ o ∈ os, f o = g o) : pv ops f op = pv ops g op := by
  cases op <;> simp only [pureOpnds, Option.some.injEq, reduceCtorEq] at hpo <;> subst hpo <;>
    simp (disch := simp) only [pv, pvK, h]
  case gep base idx pz =>
    rw [Array.map_congr_left (fun o ho => h o (by simp [ho]))]

/-- A value instruction on known operands. -/
theorem sconc_ok (s : SThread) (m : σ) (b : B) {os : Array Opnd}
    (hpo : pureOpnds (insAt p s.fn s.pc).op = some os)
    (hall : (os.all fun o => (sfetch s.regs o).isConc) = true) :
    StepOK ops p E tgt ans fa V bF s m b
      (match pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op with
        | .put (.ok v) n => sput (insAt p s.fn s.pc) s m b (.conc v) n
        | .put (.error e) _ => sfault E tgt (insAt p s.fn s.pc) b e
        | .fault e => sfault E tgt (insAt p s.fn s.pc) b e) := by
  have hst : ∀ regs, RegsOK V s.regs regs → step ops p nh (s.th regs) m () =
      (pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op).elim
        (cput s regs (insAt p s.fn s.pc) m) (cfault s regs (insAt p s.fn s.pc) m) := by
    intro regs hr
    rw [step_pure ops p s regs m hpo, pvK_eq, pv_congr hpo (g := fun o => (sfetch s.regs o).val)
      (fun o ho => (hr.fetch o).val (Array.all_eq_true'.mp hall o ho))]
  cases hpv : pv ops (fun o => (sfetch s.regs o).val) (insAt p s.fn s.pc).op with
  | put r n =>
    cases r with
    | ok v =>
      exact sput_ok (B.le_refl _) rfl fun _ regs hr => ⟨v, rfl, by rw [hst regs hr, hpv]; rfl⟩
    | error e => exact sfault_ok (B.le_refl _) fun regs hr => by rw [hst regs hr, hpv]; rfl
  | fault e => exact sfault_ok (B.le_refl _) fun regs hr => by rw [hst regs hr, hpv]; rfl

/-- A node of the formula is the value of `g` on the operands. -/
theorem snode_ok {env : Nat → Nat} (G : Good env V bF ans) {s : SThread} {m : σ} {b0 b : B}
    {n : Node} {w : Nat} (hb : b0.le b) (hj : b.vars = b0.vars) (hn : n.w = w) {x : BitVec w}
    (hsem : (b.node n).1.le bF → n.sem b.nodes.size env V = hn ▸ x)
    (hst : (b.node n).1.le bF → ∀ regs, RegsOK V s.regs regs →
      step ops p nh (s.th regs) m () = cput s regs (insAt p s.fn s.pc) m (.ok (.int w (u64 x))) 0) :
    StepOK ops p E tgt ans fa V bF s m b0
      (sput (insAt p s.fn s.pc) s m (b.node n).1 (.int w (b.node n).2) 0) := by
  apply sput_ok (B.le_trans hb (B.le_node _ _)) hj
  intro hle regs hr
  refine ⟨_, ?_, hst hle regs hr⟩
  subst hn
  simp only [RegOK, G.val hle, hsem hle]

theorem intMinArg_val (get : Nat → PBV) (w : Nat) : (intMinArg w).val get w = BitVec.intMin w := by
  apply BitVec.eq_of_toNat_eq
  simp [intMinArg, Arg.val, BitVec.intMin, BitVec.toNat_twoPow]

theorem onesArg_val (get : Nat → PBV) (w : Nat) : (onesArg w).val get w = BitVec.allOnes w := by
  rw [allOnes_eq_ofNat]; rfl

theorem smtSDiv_ne {w : Nat} (x y : BitVec w) (hy : y ≠ 0) : x.smtSDiv y = x.sdiv y := by
  unfold BitVec.smtSDiv BitVec.sdiv BitVec.smtUDiv
  cases x.msb <;> cases y.msb <;> simp <;> intro h <;> exact absurd h hy

theorem hit_div {s : SThread} {m : σ} {regs : Array Val} {j : Nat} {e : Fault}
    (he : kindOf e = some .div)
    (hk : (tgt.kind == .div && tgt.line == (insAt p s.fn s.pc).line) = true)
    (hs : step ops p nh (s.th regs) m () = cput s regs (insAt p s.fn s.pc) m (.error e) 0) :
    cstep ops p E tgt ans fa (s.th regs) m j = .stop true := by
  rw [cstep_stop hs]
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  simp [react, Target.hit, he, hk.1, hk.2]

theorem sibinW_ok {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {op : BinOp} {fl : Flags} {w : Nat} {xa ya : Arg} (hw : 0 < w ∧ w ≤ 64)
    (hst : ∀ regs, RegsOK V s.regs regs → step ops p nh (s.th regs) m () =
      cput s regs (insAt p s.fn s.pc) m
        ((binSpec op (Concrete.intFlags fl) (.value (xa.val V w)) (.value (ya.val V w))).map
          (ofW w)) 0) :
    StepOK ops p E tgt ans fa V bF s m b (sibinW tgt (insAt p s.fn s.pc) s m b op fl w xa ya) := by
  unfold sibinW
  generalize Concrete.intFlags fl = f at hst ⊢
  cases op
  case add | sub | mul =>
    simp only
    split
    · trivial
    · rename_i hfl
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfl
      refine snode_ok G (B.le_refl _) rfl rfl (fun _ => rfl) fun _ regs hr => ?_
      rw [hst regs hr]
      simp [binSpec, IntSpec.lift2, IntSpec.add, IntSpec.sub, IntSpec.mul, hfl.1, hfl.2, Node.sem]
      rfl
  case and | or | xor =>
    refine snode_ok G (B.le_refl _) rfl rfl (fun _ => rfl) fun _ regs hr => ?_
    rw [hst regs hr]
    simp [binSpec, IntSpec.lift2, IntSpec.and, IntSpec.or, IntSpec.xor, Node.sem]
    rfl
  case shl | lshr | ashr =>
    simp only
    split
    · trivial
    · rename_i hfl
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfl
      split
      · trivial
      · refine snode_ok G (B.le_trans (B.le_node _ _) (B.le_assume _ _)) rfl rfl (fun _ => rfl)
          fun hle regs hr => ?_
        have hc := G.assumed (B.le_trans (B.le_node _ _) hle)
        rw [G.holds_node (B.le_trans (B.le_assume _ _) (B.le_trans (B.le_node _ _) hle))] at hc
        simp only [Node.sem, Arg.val_imm] at hc
        have hlt : ¬ w ≤ (ya.val V w).toNat := by
          simp [BitVec.ult, Nat.mod_eq_of_lt Nat.lt_two_pow_self] at hc; omega
        rw [hst regs hr]
        simp [binSpec, IntSpec.lift2, IntSpec.shl, IntSpec.lshr, IntSpec.ashr, hfl, Node.sem, hlt,
          BitVec.sshiftRight']
        rfl
  case udiv | urem =>
    simp only
    split
    · trivial
    · rename_i hex
      simp only [Bool.not_eq_true] at hex
      split
      · split
        · rename_i _ hk
          refine ⟨B.le_node _ _, fun hle hc regs hr => hit_div (e := .divByZero) rfl hk ?_⟩
          rw [G.holds_node hle] at hc
          simp only [Node.sem, Arg.val_imm] at hc
          have hy : ya.val V w = 0 := by simpa using hc
          rw [hst regs hr, hy]
          simp [binSpec, IntSpec.liftDiv]
          rfl
        · trivial
      · refine snode_ok G (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_assume _ _)))
          rfl rfl (fun _ => rfl) fun hle regs hr => ?_
        have h3 := B.le_of_node hle
        have h2 := B.le_of_assume h3
        have h1 := B.le_of_node h2
        have hnc := G.assumed h3
        rw [G.holds_node h2] at hnc
        simp only [Node.sem, G.val_at h1, Arg.val_imm] at hnc
        have hy : ya.val V w ≠ 0#w := by simpa using hnc
        rw [hst regs hr]
        simp [binSpec, IntSpec.liftDiv, IntSpec.udiv, IntSpec.urem, hy, hex, Node.sem,
          BitVec.smtUDiv]
        rfl
  case sdiv | srem =>
    simp only
    split
    · trivial
    · rename_i hex
      simp only [Bool.not_eq_true] at hex
      split
      · split
        · rename_i _ hk
          refine ⟨B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _)
            (B.le_trans (B.le_node _ _) (B.le_node _ _)))), fun hle hc regs hr => ?_⟩
          have h4 := B.le_of_node hle
          have h3 := B.le_of_node h4
          have h2 := B.le_of_node h3
          have h1 := B.le_of_node h2
          rw [G.holds_node hle] at hc
          simp only [Node.sem, G.val_at h1, G.val_at h2, G.val_at h3, G.val_at h4, Arg.val_imm,
            intMinArg_val, onesArg_val] at hc
          simp at hc
          rcases hc with hy | ⟨hx, hy⟩
          · refine hit_div (e := .divByZero) rfl hk ?_
            rw [hst regs hr, hy]
            simp [binSpec, IntSpec.liftDiv]
            rfl
          · refine hit_div (e := .divOverflow) rfl hk ?_
            rw [hst regs hr, hx, hy]
            simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, IntSpec.srem, Nat.pos_iff_ne_zero.mp hw.1]
            rfl
        · trivial
      · refine snode_ok G (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans
          (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans
          (B.le_node _ _) (B.le_assume _ _)))))))
          rfl rfl (fun _ => rfl) fun hle regs hr => ?_
        have h7 := B.le_of_node hle
        have h6 := B.le_of_assume h7
        have h5 := B.le_of_node h6
        have h4 := B.le_of_node h5
        have h3 := B.le_of_node h4
        have h2 := B.le_of_node h3
        have h1 := B.le_of_node h2
        have hnc := G.assumed h7
        rw [G.holds_node h6] at hnc
        simp only [Node.sem, G.val_at h1, G.val_at h2, G.val_at h3, G.val_at h4, G.val_at h5,
          Arg.val_imm, intMinArg_val, onesArg_val] at hnc
        simp at hnc
        have hy : ya.val V w ≠ 0#w := fun h => by simp [h] at hnc
        have hov : ¬ (xa.val V w = BitVec.intMin w ∧ ya.val V w = BitVec.allOnes w) :=
          fun ⟨h1, h2⟩ => by simp [h1, h2] at hnc
        rw [hst regs hr]
        simp [binSpec, IntSpec.liftDiv, IntSpec.sdiv, IntSpec.srem, hy, hov, hex, Node.sem,
          smtSDiv_ne _ _ hy]
        rfl
  all_goals trivial

theorem sibin_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ)
    (b : B) {op : BinOp} {fl : Flags} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .ibin op fl lane a c) :
    StepOK ops p E tgt ans fa V bF s m b
      (sibin tgt (insAt p s.fn s.pc) s m b op fl (sfetch s.regs a) (sfetch s.regs c)) := by
  unfold sibin
  split
  · trivial
  · rename_i w _
    split
    · trivial
    · rename_i hw
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
      split
      · rename_i xa ya hxa hya
        apply sibinW_ok G s m b hw
        intro regs hr
        rw [step_pure ops p s regs m (os := #[a, c]) (by rw [hop]; rfl), hop]
        simp only [pvK, intArg_ok hxa (hr.fetch a), intArg_ok hya (hr.fetch c)]
        rw [hI.bin _ _ _ _ _ _ hw.1 hw.2]
      · trivial

theorem sicmp_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ)
    (b : B) {pr : ICmp} {lane : Ty} {a c : Opnd}
    (hop : (insAt p s.fn s.pc).op = .icmp pr lane a c) :
    StepOK ops p E tgt ans fa V bF s m b
      (sicmp (insAt p s.fn s.pc) s m b pr (sfetch s.regs a) (sfetch s.regs c)) := by
  unfold sicmp
  split
  · trivial
  · rename_i w _
    split
    · trivial
    · rename_i hw
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
      split
      · rename_i xa ya hxa hya
        have hst : ∀ regs, RegsOK V s.regs regs → step ops p nh (s.th regs) m () =
            cput s regs (insAt p s.fn s.pc) m
              (.ok (.int 1 (u64 (BitVec.ofBool (IntSpec.icmp pr (xa.val V w) (ya.val V w)))))) 0 := by
          intro regs hr
          rw [step_pure ops p s regs m (os := #[a, c]) (by rw [hop]; rfl), hop]
          simp only [pvK, intArg_ok hxa (hr.fetch a), intArg_ok hya (hr.fetch c)]
          rw [hI.cmp _ _ _ _ _ hw.1 hw.2]
        unfold sicmpW
        cases pr
        case ne =>
          refine snode_ok G (B.le_node _ _) rfl rfl (fun hle => ?_) (fun _ => hst)
          simp [Node.sem, G.val_at (B.le_of_node hle), IntSpec.icmp, bne]
        all_goals
          refine snode_ok G (B.le_refl _) rfl rfl (fun _ => ?_) (fun _ => hst)
          simp [Node.sem, IntSpec.icmp]
      · trivial

theorem scast_ok (hI : IntOK ops) {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ)
    (b : B) {op : CastOp} {fl : Flags} {src dst : Ty} {a : Opnd} {pz : Val}
    (hop : (insAt p s.fn s.pc).op = .cast op fl src dst a pz) :
    StepOK ops p E tgt ans fa V bF s m b
      (scast (insAt p s.fn s.pc) s m b op src dst (sfetch s.regs a)) := by
  have hst : ∀ regs, RegsOK V s.regs regs → ∀ w (X : BitVec w), fetch regs a = .int w (u64 X) →
      step ops p nh (s.th regs) m () =
        cput s regs (insAt p s.fn s.pc) m (castVal ops op fl src dst pz (.int w (u64 X))) 0 := by
    intro regs hr w X hx
    rw [step_pure ops p s regs m (os := #[a]) (by rw [hop]; rfl), hop]
    simp only [pvK, hx]
    rfl
  unfold scast
  split
  · rename_i w v w' xa hsa
    split
    · trivial
    · rename_i hw
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
      obtain ⟨hww, hw0, hw64, hv0, hv64⟩ := hw
      subst w'
      have hx : ∀ regs, RegsOK V s.regs regs → fetch regs a = .int w (u64 (xa.val V w)) :=
        fun regs hr => by have := hr.fetch a; rwa [hsa] at this
      cases op
      case zext =>
        simp only
        split
        · rename_i hlt
          refine snode_ok G (B.le_refl _) rfl rfl (fun _ => rfl) fun _ regs hr => ?_
          rw [hst regs hr _ _ (hx regs hr)]
          simp only [castVal, lift1, laneOf, choose]
          rw [hI.zext _ _ _ hw0 hlt hv64]; rfl
        · trivial
      case sext =>
        simp only
        split
        · rename_i hlt
          refine snode_ok G (B.le_refl _) rfl rfl (fun _ => rfl) fun _ regs hr => ?_
          rw [hst regs hr _ _ (hx regs hr)]
          simp only [castVal, lift1, laneOf, choose]
          rw [hI.sext _ _ _ hw0 hlt hv64]; rfl
        · trivial
      case trunc =>
        simp only
        split
        · rename_i hlt
          refine snode_ok G (B.le_refl _) rfl rfl (x := (xa.val V w).setWidth v) (fun _ => ?_)
            fun _ regs hr => ?_
          · apply BitVec.eq_of_toNat_eq
            simp [Node.sem]
          · rw [hst regs hr _ _ (hx regs hr)]
            simp only [castVal, lift1, laneOf, choose]
            rw [hI.trunc _ _ _ hv0 hlt hw64]
        · trivial
      all_goals trivial
  · trivial

theorem u64_bit (C : BitVec 1) : (u64 C &&& 1 != 0) = C.getLsbD 0 := by
  have : C.toNat = 0 ∨ C.toNat = 1 := by have := C.isLt; omega
  rcases this with h | h
  · rw [show C = 0#1 from BitVec.eq_of_toNat_eq h]; rfl
  · rw [show C = 1#1 from BitVec.eq_of_toNat_eq h]; rfl

theorem sselect_ok {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {c a d : Opnd} {pz : Val} (hop : (insAt p s.fn s.pc).op = .select c a d pz) :
    StepOK ops p E tgt ans fa V bF s m b
      (sselect (insAt p s.fn s.pc) s m b (sfetch s.regs c) (sfetch s.regs a) (sfetch s.regs d)) := by
  have hst : ∀ regs, RegsOK V s.regs regs → ∀ w (cb : UInt64), fetch regs c = .int w cb →
      step ops p nh (s.th regs) m () = cput s regs (insAt p s.fn s.pc) m
        (.ok (if cb &&& 1 != 0 then fetch regs a else fetch regs d)) 0 := by
    intro regs hr w cb hc
    rw [step_pure ops p s regs m (os := #[c, a, d]) (by rw [hop]; rfl), hop]
    simp only [pvK, hc]
    rfl
  unfold sselect
  split
  · rename_i w cb hc
    refine sput_ok (B.le_refl _) rfl fun _ regs hr => ⟨_, ?_, hst regs hr w cb (fetch_conc hc hr)⟩
    split
    · exact hr.fetch a
    · exact hr.fetch d
  · rename_i ca hc
    have hcv : ∀ regs, RegsOK V s.regs regs → fetch regs c = .int 1 (u64 (ca.val V 1)) :=
      fun regs hr => by have := hr.fetch c; rwa [hc] at this
    simp only
    split
    · rename_i xa ya hxa hya
      split
      · refine snode_ok G (B.le_refl _) rfl rfl (x := bif (ca.val V 1).getLsbD 0 then xa.val V _
          else ya.val V _) (fun _ => rfl) fun _ regs hr => ?_
        rw [hst regs hr _ _ (hcv regs hr), u64_bit, intArg_ok hxa (hr.fetch a),
          intArg_ok hya (hr.fetch d)]
        cases (ca.val V 1).getLsbD 0 <;> rfl
      · trivial
    · split
      · rename_i hbit
        refine sput_ok (B.le_assume _ _) rfl
          fun hle regs hr => ⟨_, ?_, hst regs hr _ _ (hcv regs hr)⟩
        have hca := G.assumed hle
        simp only [holds] at hca
        rw [u64_bit, hca]
        exact hr.fetch a
      · refine sput_ok (B.le_trans (B.le_node _ _) (B.le_assume _ _)) rfl
          fun hle regs hr => ⟨_, ?_, hst regs hr _ _ (hcv regs hr)⟩
        have hnc := G.assumed hle
        rw [G.holds_node (B.le_of_assume hle)] at hnc
        simp only [Node.sem, BitVec.getLsbD_not] at hnc
        have h0 : (ca.val V 1).getLsbD 0 = false := by revert hnc; cases (ca.val V 1).getLsbD 0 <;> simp
        rw [u64_bit, h0]
        exact hr.fetch d
  · trivial

theorem isFlt_ok {sv : SV} {v : Val} {k : FKind} (h : sv.isFlt k = true) (hv : RegOK V sv v) :
    ∃ bits, v = .flt k bits := by
  have hk : ∀ k' : FKind, (k' == k) = true → k' = k := by
    intro k' hk; cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)
  cases sv with
  | conc u =>
    simp only [RegOK] at hv
    rw [hv]
    cases u <;> simp [SV.isFlt] at h
    rename_i k' bits
    exact ⟨bits, by rw [hk k' h]⟩
  | int w a => simp [SV.isFlt] at h
  | flt k' =>
    obtain ⟨bits, rfl⟩ := hv
    exact ⟨bits, by rw [hk k' h]⟩

theorem ssym_ok (hI : IntOK ops) (hF : FltOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) :
    StepOK ops p E tgt ans fa V bF s m b (ssym tgt (insAt p s.fn s.pc) s m b) := by
  unfold ssym
  cases hop : (insAt p s.fn s.pc).op
  case ibin => exact sibin_ok hI G s m b hop
  case icmp => exact sicmp_ok hI G s m b hop
  case cast => exact scast_ok hI G s m b hop
  case select => exact sselect_ok G s m b hop
  case freeze a =>
    simp only
    have hfr : ∀ regs, RegsOK V s.regs regs → ∀ x, (x matches .int .. | .flt ..) →
        fetch regs a = x →
          step ops p nh (s.th regs) m () = cput s regs (insAt p s.fn s.pc) m (.ok x) 0 := by
      intro regs hr x hx hfx
      rw [step_pure ops p s regs m (os := #[a]) (by rw [hop]; rfl), hop]
      simp only [pvK, hfx]
      cases x <;> simp at hx <;> rfl
    split
    · rename_i w a' hx
      refine sput_ok (B.le_refl _) rfl fun _ regs hr => ?_
      have h := hr.fetch a
      rw [hx] at h
      exact ⟨_, h, hfr regs hr _ (by simp only [RegOK] at h; simp [h]) rfl⟩
    · rename_i k hx
      refine sput_ok (B.le_refl _) rfl fun _ regs hr => ?_
      have h := hr.fetch a
      rw [hx] at h
      exact ⟨_, h, hfr regs hr _ (by obtain ⟨_, h⟩ := h; simp [h]) rfl⟩
    · trivial
  case fbin op fl k a c =>
    simp only
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hop', ha⟩, hc⟩ := h
      refine sput_ok (B.le_refl _) rfl fun _ regs hr => ?_
      obtain ⟨x, hx⟩ := isFlt_ok ha (hr.fetch a)
      obtain ⟨y, hy⟩ := isFlt_ok hc (hr.fetch c)
      obtain ⟨z, hz⟩ := hF.bin op fl k x y (by cases op <;> simp_all [isFloat, isFltOp])
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [step_pure ops p s regs m (os := #[a, c]) (by rw [hop]; rfl), hop]
      simp only [pvK, hx, hy, hz]
    · trivial
  case fneg fl k a =>
    simp only
    split
    · rename_i h
      refine sput_ok (B.le_refl _) rfl fun _ regs hr => ?_
      obtain ⟨x, hx⟩ := isFlt_ok h (hr.fetch a)
      obtain ⟨z, hz⟩ := hF.neg fl k x
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [step_pure ops p s regs m (os := #[a]) (by rw [hop]; rfl), hop]
      simp only [pvK, hx]
      simp [isUnset, lift1, choose, hz, hasUndef, undefNote]
    · trivial
  all_goals trivial

theorem sfault_unsupported {ins : PI} {b : B} {x : String} :
    sfault (σ := σ) E tgt ins b (.unsupported x) = .stop s!"fault at line {ins.line}" := by
  simp [sfault, Target.hit, kindOf]

theorem salloca_ok (s : SThread) (m : σ) (b : B) {ty : Ty} {cnt : Option Opnd} {al : Option Nat}
    (hop : (insAt p s.fn s.pc).op = .alloca ty cnt al) :
    StepOK ops p E tgt ans fa V bF s m b (match scount s.regs cnt with
      | .error e => sfault E tgt (insAt p s.fn s.pc) b e
      | .ok n => match ops.alloca m ty n al with
        | .ok (m', ptr) =>
          .next (havocS (insAt p s.fn s.pc) { s with
            pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst (.conc ptr),
            allocs := ptr :: s.allocs, steps := s.steps + 1 }) m' b
        | .error e => sfault E tgt (insAt p s.fn s.pc) b e) := by
  have hc : ∀ regs, RegsOK V s.regs regs →
      (∃ x, scount s.regs cnt = .error (.unsupported x)) ∨ cntOf regs cnt = scount s.regs cnt := by
    intro regs hr
    cases cnt with
    | none => exact .inr rfl
    | some c =>
      cases hsc : sfetch s.regs c with
      | conc x => right; simp only [cntOf, scount, fetch_conc hsc hr, hsc]
      | int => left; exact ⟨_, by simp only [scount, hsc]; rfl⟩
      | flt => left; exact ⟨_, by simp only [scount, hsc]; rfl⟩
  have hst := fun regs => step_alloca ops p s regs m hop
  generalize hnS : scount s.regs cnt = nS at hc
  cases nS with
  | error e =>
    by_cases hu : ∃ x, e = .unsupported x
    · obtain ⟨x, rfl⟩ := hu
      simp only [sfault_unsupported]
      trivial
    · exact sfault_ok (B.le_refl _) fun regs hr => by
        rcases hc regs hr with ⟨x, hx⟩ | hx
        · exact absurd ⟨x, by cases hx; rfl⟩ hu
        · rw [hst regs, hx]
  | ok n =>
    simp only
    cases ha : ops.alloca m ty n al with
    | ok mp =>
      obtain ⟨m', ptr⟩ := mp
      refine ⟨B.le_refl _, fun _ regs hr => ?_⟩
      have hx : cntOf regs cnt = .ok n := by
        rcases hc regs hr with ⟨x, hx⟩ | hx
        · cases hx
        · exact hx
      obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
        (j := b.vars.size) (s1 := { s with
          pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst (.conc ptr),
          allocs := ptr :: s.allocs, steps := s.steps + 1 })
        ((hst regs).trans (by simp only [hx, ha]; rfl)) (hr.set (sv := .conc ptr) (v := ptr) rfl _)
      exact ⟨r', h1, h2⟩
    | error e =>
      exact sfault_ok (B.le_refl _) fun regs hr => by
        have hx : cntOf regs cnt = .ok n := by
          rcases hc regs hr with ⟨x, hx⟩ | hx
          · cases hx
          · exact hx
        rw [hst regs, hx]
        simp only [ha]

theorem map_val {s : SThread} {regs : Array Val} (hr : RegsOK V s.regs regs) {args : Array Opnd}
    (h : (args.map (sfetch s.regs)).all (·.isConc) = true) :
    (args.map (sfetch s.regs)).map (·.val) = args.map (fetch regs) := by
  rw [Array.map_map]
  apply Array.map_congr_left
  intro o ho
  exact ((hr.fetch o).val (Array.all_eq_true'.mp h _ (Array.mem_map_of_mem ho))).symm

theorem any_unset {s : SThread} {regs : Array Val} (hr : RegsOK V s.regs regs) (args : Array Opnd) :
    (args.map (sfetch s.regs)).any (·.unset) = (args.map (fetch regs)).any isUnset := by
  simp only [Array.any_map]
  congr 1
  funext o
  exact (hr.fetch o).unset

theorem sext_ok (s : SThread) (m : σ) (b : B) {name : String} {rty : Ty} {args : Array Opnd}
    (hop : (insAt p s.fn s.pc).op = .ext name rty args) :
    StepOK ops p E tgt ans fa V bF s m b
      (if !(args.map (sfetch s.regs)).all (·.isConc) then .stop "call with unknown arguments" else
      if ((args.map (sfetch s.regs)).map (·.val)).any hasUndef then .stop "undef argument" else
      if ((args.map (sfetch s.regs)).map (·.val)).any isUnset then
        sfault E tgt (insAt p s.fn s.pc) b (.unsupported "use of a local before its definition") else
      if p.yieldShared && ((args.map (sfetch s.regs)).map (·.val)).any p.shared then
        .stop "call on shared memory" else
      match ops.call s.ctx name rty ((args.map (sfetch s.regs)).map (·.val)) m with
      | .ok (some v, m') =>
        .next (havocS (insAt p s.fn s.pc) { s with
          pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst (.conc v),
          steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note }) m' b
      | .ok (none, m') => .next (havocS (insAt p s.fn s.pc) { s with
          pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 }) m' b
      | .error e => sfault E tgt (insAt p s.fn s.pc) b e) := by
  split
  · trivial
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    have hv := fun regs (hr : RegsOK V s.regs regs) => map_val hr hc
    split
    · trivial
    · rename_i hund
      have hst := fun regs (hr : RegsOK V s.regs regs) => step_ext ops p s regs m hop
        (by rw [← hv regs hr]; simpa using hund)
      split
      · rename_i hu
        simp only [sfault_unsupported]
        trivial
      · rename_i hu
        have hst' : ∀ regs, RegsOK V s.regs regs → (args.map (fetch regs)).any isUnset = false :=
          fun regs hr => by rw [← hv regs hr]; simpa using hu
        split
        · trivial
        · rename_i hsh
          have hsh' : ∀ regs, RegsOK V s.regs regs →
              (p.yieldShared && (args.map (fetch regs)).any p.shared) = false :=
            fun regs hr => by rw [← hv regs hr]; simpa using hsh
          split
          · rename_i v m' hcall
            refine ⟨B.le_refl _, fun _ regs hr => ?_⟩
            obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
              (j := b.vars.size) (s1 := { s with
                pc := s.pc + 1, regs := s.regs.setIfInBounds (insAt p s.fn s.pc).dst (.conc v),
                steps := s.steps + 1, notes := s.notes ||| (insAt p s.fn s.pc).note })
              ((hst regs hr).trans (by
                rw [hv regs hr] at hcall
                simp only [hst' regs hr, hsh' regs hr, Bool.false_eq_true, ite_false, hcall]; rfl))
              (hr.set (sv := .conc v) (v := v) rfl _)
            exact ⟨r', h1, h2⟩
          · rename_i m' hcall
            refine ⟨B.le_refl _, fun _ regs hr => ?_⟩
            obtain ⟨r', h1, h2⟩ := cstep_next (E := E) (tgt := tgt) (ans := ans) (fa := fa)
              (j := b.vars.size) (s1 := { s with
                pc := s.pc + 1, steps := s.steps + 1, notes := s.notes ||| 0 })
              ((hst regs hr).trans (by
                rw [hv regs hr] at hcall
                simp only [hst' regs hr, hsh' regs hr, Bool.false_eq_true, ite_false, hcall]; rfl)) hr
            exact ⟨r', h1, h2⟩
          · rename_i e hcall
            exact sfault_ok (B.le_refl _) fun regs hr => (hst regs hr).trans (by
              rw [hv regs hr] at hcall
              simp only [hst' regs hr, hsh' regs hr, Bool.false_eq_true, ite_false, hcall])

theorem ssync_ok {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B) {k : Sync}
    {rty : Ty} {args : Array Opnd} {prio : Nat} (hop : (insAt p s.fn s.pc).op = .sync k rty args prio) :
    StepOK ops p E tgt ans fa V bF s m b
      (ssync E tgt (insAt p s.fn s.pc) s m b k rty (args.map (sfetch s.regs))) := by
  unfold ssync
  split
  · simp only [sfault_unsupported]
    trivial
  · rename_i hu
    have hs := fun regs (hr : RegsOK V s.regs regs) =>
      step_sync ops p s regs m hop (by rw [← any_unset hr]; simpa using hu)
    cases k with
    | barrier simd =>
      exact sresume_ok (B.le_refl _) fun _ regs hr => ⟨none, trivial, by
        rw [cstep_stop (hs regs hr)]; rfl⟩
    | fence =>
      exact sresume_ok (B.le_refl _) fun _ regs hr => ⟨none, trivial, by
        rw [cstep_stop (hs regs hr)]; rfl⟩
    | simd name consts =>
      simp only
      cases hsan : sanswer rty b with
      | none => trivial
      | some bx =>
        obtain ⟨b', x⟩ := bx
        obtain ⟨hle, hsize, hv⟩ := sanswer_ok G hsan
        exact sresume_ok hle fun hle' regs hr => by
          obtain ⟨v, hans, hxv⟩ := hv hle'
          exact ⟨some v, hxv, by
            rw [cstep_stop (hs regs hr), hsize]; simp [react, Target.hit, hans]⟩
    | atomic => trivial

theorem sfence_ok (s : SThread) (m : σ) (b : B) {ord : IR.Ordering}
    (hop : (insAt p s.fn s.pc).op = .fence ord) :
    StepOK ops p E tgt ans fa V bF s m b (sresume s m b (insAt p s.fn s.pc) none) :=
  sresume_ok (B.le_refl _) fun _ regs _ => ⟨none, trivial, by
    rw [cstep_stop (step_fence ops p s regs m hop)]; rfl⟩

theorem scondbr_ok {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {c : Opnd} {te fe : Edge} (hop : (insAt p s.fn s.pc).op = .condbr c te fe) :
    StepOK ops p E tgt ans fa V bF s m b
      (scondbr E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs c) te fe) := by
  have hst := fun regs => step_condbr ops p s regs m hop
  unfold scondbr
  split
  · rename_i w cb hc
    exact sjump_ok (B.le_refl _) rfl fun _ regs hr => by rw [hst regs, fetch_conc hc hr]
  · rename_i ca hc
    have hcv : ∀ regs, RegsOK V s.regs regs → fetch regs c = .int 1 (u64 (ca.val V 1)) :=
      fun regs hr => by have := hr.fetch c; rwa [hc] at this
    split
    · exact sjump_ok (B.le_assume _ _) rfl fun hle regs hr => by
        have hca := G.assumed hle
        simp only [holds] at hca
        rw [hst regs, hcv regs hr]
        simp only [u64_bit, hca]
        rfl
    · refine sjump_ok (B.le_trans (B.le_node _ _) (B.le_assume _ _)) rfl fun hle regs hr => ?_
      have hnc := Eq.mp (G.holds_node (B.le_of_assume hle)) (G.assumed hle)
      simp only [Node.sem, BitVec.getLsbD_not] at hnc
      have h0 : (ca.val V 1).getLsbD 0 = false := by
        revert hnc; cases (ca.val V 1).getLsbD 0 <;> simp
      rw [hst regs, hcv regs hr]
      simp only [u64_bit, h0]
      rfl
  · rename_i x hx hc
    refine sfault_ok (B.le_refl _) fun regs hr => ?_
    rw [hst regs, fetch_conc hc hr]
    cases x with
    | int w cb => exact absurd rfl (hx w cb)
    | _ => simp only; split <;> rfl
  · trivial

theorem assumeNe_ok {env : Nat → Nat} (G : Good env V bF ans) (w : Nat) (a : Arg)
    (l : List (UInt64 × Edge)) (b : B) :
    b.le (l.foldl (fun b ce => b.assumeNe w a ce.1.toNat) b) ∧
      (l.foldl (fun b ce => b.assumeNe w a ce.1.toNat) b).vars = b.vars ∧
      ((l.foldl (fun b ce => b.assumeNe w a ce.1.toNat) b).le bF →
        ∀ ce ∈ l, a.val V w ≠ BitVec.ofNat w ce.1.toNat) := by
  induction l generalizing b with
  | nil => exact ⟨B.le_refl _, rfl, fun _ _ h => by cases h⟩
  | cons ce l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (b.assumeNe w a ce.1.toNat)
    have hb : b.le (b.assumeNe w a ce.1.toNat) :=
      B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_assume _ _))
    refine ⟨B.le_trans hb h1, h2, fun hle ce' hce' => ?_⟩
    simp only [List.foldl_cons] at hle
    rcases List.mem_cons.mp hce' with rfl | hce'
    · have hle' := B.le_trans h1 hle
      have hnc := G.assumed hle'
      have h2' := B.le_of_assume hle'
      rw [G.holds_node h2'] at hnc
      simp only [Node.sem, BitVec.getLsbD_not, G.val_at (B.le_of_node h2'), Arg.val_imm] at hnc
      intro heq
      simp [heq] at hnc
    · exact h3 hle ce' hce'

theorem sswitch_ok {env : Nat → Nat} (G : Good env V bF ans) (s : SThread) (m : σ) (b : B)
    {c : Opnd} {dflt : Edge} {cases : Array (UInt64 × Edge)}
    (hop : (insAt p s.fn s.pc).op = .switch c dflt cases) :
    StepOK ops p E tgt ans fa V bF s m b
      (sswitch E tgt (insAt p s.fn s.pc) s m b (sfetch s.regs c) dflt cases) := by
  have hst := fun regs => step_switch ops p s regs m hop
  unfold sswitch
  split
  · rename_i w cb hc
    exact sjump_ok (B.le_refl _) rfl fun _ regs hr => by rw [hst regs, fetch_conc hc hr]
  · rename_i w lo hi hc
    exact sjump_ok (B.le_refl _) rfl fun _ regs hr => by rw [hst regs, fetch_conc hc hr]
  · rename_i w ca hc
    have hcv : ∀ regs, RegsOK V s.regs regs → fetch regs c = .int w (u64 (ca.val V w)) :=
      fun regs hr => by have := hr.fetch c; rwa [hc] at this
    split
    · trivial
    · rename_i hw
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hw
      obtain ⟨hw0, hw64, hcs⟩ := hw
      have hlt : ∀ ce ∈ cases, ce.1.toNat < 2 ^ w := fun ce hce => by
        simpa using Array.all_eq_true'.mp hcs ce hce
      dsimp only
      split
      · rename_i v e hf
        refine sjump_ok (B.le_trans (B.le_node _ _) (B.le_assume _ _)) rfl fun hle regs hr => ?_
        have hq := G.assumed hle
        rw [G.holds_node (B.le_of_assume hle)] at hq
        simp only [Node.sem, Arg.val_imm] at hq
        have hq' : ca.val V w = BitVec.ofNat w v.toNat := by simpa using hq
        have hg := Array.find?_some hf
        simp only [beq_iff_eq] at hg
        have hv : u64 (ca.val V w) = v := by
          rw [hq']; exact u64_ofNat v (hlt _ (Array.mem_of_find?_eq_some hf))
        rw [hst regs, hcv regs hr, hv]
        rw [← hg] at hf
        simp only [hf]
        rfl
      · rename_i hf
        obtain ⟨h1, h2, h3⟩ := assumeNe_ok G w ca cases.toList b
        rw [Array.foldl_toList] at h1 h2 h3
        refine sjump_ok h1 h2 fun hle regs hr => ?_
        have hn : cases.find? (·.1 == u64 (ca.val V w)) = none := by
          refine Array.find?_eq_none.mpr fun ce hce heq => h3 hle ce (by simpa using hce) ?_
          have := eq_of_beq heq
          rw [this]
          apply BitVec.eq_of_toNat_eq
          simp [u64, Nat.mod_eq_of_lt
            (Nat.lt_of_lt_of_le (BitVec.isLt (ca.val V w)) (Nat.pow_le_pow_right (by omega) hw64))]
        rw [hst regs, hcv regs hr]
        simp only [hn]
        rfl
  · rename_i x hx hxw hc
    refine sfault_ok (B.le_refl _) fun regs hr => ?_
    rw [hst regs, fetch_conc hc hr]
    cases x with
    | int w cb => exact absurd rfl (hx w cb)
    | wide w lo hi => exact absurd rfl (hxw w lo hi)
    | _ => simp only; split <;> rfl
  · trivial

theorem sstep_ok (hI : IntOK ops) (hF : FltOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    (s : SThread) (m : σ) (b : B) : StepOK ops p E tgt ans fa V bF s m b (sstep ops p E tgt s m b) := by
  unfold sstep
  dsimp only
  split
  · rename_i os hpo
    split
    · exact sconc_ok s m b hpo ‹_›
    · exact ssym_ok hI hF G s m b
  · split
    · rename_i hop; exact sload_ok G s m b hop
    · rename_i hop; exact sstore_ok s m b hop
    · rename_i hop; exact salloca_ok s m b hop
    · rename_i hop; exact sext_ok s m b hop
    · rename_i hop; exact ssync_ok G s m b hop
    · rename_i hop; exact sfence_ok s m b hop
    · rename_i hop
      exact sjump_ok (B.le_refl _) rfl fun _ regs _ => step_br ops p s regs m hop
    · rename_i hop; exact scondbr_ok G s m b hop
    · rename_i hop; exact sswitch_ok G s m b hop
    · rename_i hop
      exact sfault_ok (B.le_refl _) fun regs _ => step_fault ops p s regs m hop
    · trivial
    · trivial

end Sim


/-! ## The run and the formula -/

section Run
variable {σ : Type} {ops : Ops σ} {p : Eval.Prog} {E : Env} {tgt : Target} {ans fa : Nat → UInt64}
  {V : Nat → PBV} {bF : B}

theorem run_ok (hI : IntOK ops) (hF : FltOK ops) {env : Nat → Nat} (G : Good env V bF ans)
    {c : Arg} (hc : holds V c) : ∀ n s m b, run ops p E tgt n s m b = .ok (bF, c) →
      b.le bF ∧ ∀ regs, RegsOK V s.regs regs →
        drive ops p E tgt ans fa n (s.th regs) m b.vars.size = true := by
  intro n
  induction n with
  | zero => intro s m b h; simp [run] at h
  | succ n ih =>
    intro s m b h
    have hS := sstep_ok (p := p) (E := E) (tgt := tgt) (fa := fa) hI hF G s m b
    simp only [run] at h
    split at h
    · rename_i s' m' b' hs
      rw [hs] at hS
      obtain ⟨hle, hsim⟩ := hS
      obtain ⟨hle', hd⟩ := ih s' m' b' h
      refine ⟨B.le_trans hle hle', fun regs hr => ?_⟩
      obtain ⟨regs', hc', hr'⟩ := hsim hle' regs hr
      simp only [drive, hc']
      exact hd regs' hr'
    · rename_i b' c' hs
      cases h
      rw [hs] at hS
      obtain ⟨hle, hhit⟩ := hS
      refine ⟨hle, fun regs hr => ?_⟩
      simp only [drive, hhit (B.le_refl _) hc regs hr]
    · cases h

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

theorem ofThread_th {t : Thread} (h : t.stack = []) : (SThread.ofThread t).th t.regs = t := by
  cases t
  simp_all [SThread.ofThread, SThread.th]

/-- **Soundness of the formula**: if it holds for every value of its inputs, the thread reaches
the claimed fault for every answer of the launch (`ans`) and every result of the approximate
instructions (`fa`). -/
theorem formula_sound (hI : IntOK ops) (hF : FltOK ops) {n : Nat} {t : Thread} {m : σ}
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
  have := (run_ok (fa := fa) hI hF G hc n _ m {} hrun).2 t.regs RegsOK.conc
  rwa [ofThread_th hst] at this

/-- With Lean's LRAT checker: a checked proof that the formula's negation is unsatisfiable. -/
theorem formula_sound_of_check (hI : IntOK ops) (hF : FltOK ops) {n : Nat} {t : Thread} {m : σ}
    {F : Symb.Prog} {vars : Array Nat} (h : formula ops p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hchk : Std.Tactic.BVDecide.LRAT.check proof F.cnfS = true) (ans fa : Nat → UInt64) :
    drive ops p E tgt ans fa n t m 0 = true :=
  formula_sound hI hF h hwf (holds_of_check_simp F hwf proof hchk) ans fa

/-- The same for the concrete primitives of the interpreter. -/
theorem concrete_sound_of_check (L : Layout) (ftz : Bool) {n : Nat} {t : Thread} {m : Concrete.Priv}
    {F : Symb.Prog} {vars : Array Nat} (h : formula (Concrete.ops L ftz) p E tgt n t m = .ok (F, vars))
    (hwf : F.wf = true) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hchk : Std.Tactic.BVDecide.LRAT.check proof F.cnfS = true) (ans fa : Nat → UInt64) :
    drive (Concrete.ops L ftz) p E tgt ans fa n t m 0 = true :=
  formula_sound_of_check (intOK_concrete L ftz) (fltOK_concrete L ftz) h hwf proof hchk ans fa

end Run

end AIRLean.Symb.SymEval
