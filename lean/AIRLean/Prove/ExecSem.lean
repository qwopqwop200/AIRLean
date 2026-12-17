import AIRLean.Prove.DagSem
import AIRLean.Prove.ExecSemAux
import AIRLean.Symb.SymEvalProof
import AIRLean.Prove.GroupLink
import AIRLean.Prove.Exec
import AIRLean.Prove.IntObl
import AIRLean.Sem.GroupEval

/-!
# Prove mode's symbolic step simulates the evaluator's

`ThOK V kfi s t`: the symbolic thread `s` stands for the concrete thread `t` of the kernel
(function `kfi`, empty call stack) under node values `V`: the same pc, registers that agree
(`SVOK`: an integer or float register is the node's value, a pointer the allocation and the
node read as a signed offset, `unset` any value), no more steps. `step_sim`: when one symbolic
step (`Prove.step`) succeeds, the final DAG's values are consistent and every obligation holds,
`Sem.Eval.step` with the interpreter's primitives (`Concrete.ops`) on the shared-memory
yielding program does what the symbolic step says (`StepSim`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

/-- A symbolic value and a concrete one under `V`. -/
def SVOK (V : Nat → PBV) : SV → Val → Prop
  | .int w a, x => x = .int w (u64 (a.val V w))
  | .flt k a, x => x = .flt k (u64 (a.val V 64))
  | .ptr as al off, x => x = .ptr as ⟨al, (off.val V 64).toInt⟩
  | .unset, _ => True

def RegsOK (V : Nat → PBV) (ss : Array SV) (vs : Array Val) : Prop :=
  ss.size = vs.size ∧ ∀ i (h1 : i < ss.size) (h2 : i < vs.size), SVOK V ss[i] vs[i]

/-- Symbolic thread `s` stands for the concrete thread `t` of function `kfi`. -/
structure ThOK (V : Nat → PBV) (kfi : Nat) (s : STh) (t : Thread) : Prop where
  pc : t.pc = s.pc
  fn : t.fn = kfi
  stack : t.stack = []
  regs : RegsOK V s.regs t.regs
  steps : t.steps ≤ s.steps

/-- The symbolic step's outcome and the concrete step's, under `V`. -/
def StepSim (V : Nat → PBV) (kfi : Nat) (pm : Concrete.Priv) :
    SOut → Out Concrete.Priv Unit → Prop
  | .next s', out => ∃ t', out = .next t' pm () ∧ ThOK V kfi s' t'
  | .branch x st sf, out => ∃ t', out = .next t' pm () ∧
      ThOK V kfi (bif (x.val V 1).getLsbD 0 then st else sf) t'
  | .load ty p dst s', out => ∃ t' ptr al line,
      out = .stop (.load ty ptr al line) t' pm () ∧ SVOK V p ptr ∧ ThOK V kfi s' t' ∧
      t'.pending = dst
  | .store ty v p s', out => ∃ t' x ptr al line,
      out = .stop (.store ty x ptr al line) t' pm () ∧ SVOK V v x ∧ SVOK V p ptr ∧
      ThOK V kfi s' t'
  | .barrier prio line s', out => ∃ t' args,
      out = .stop (.barrier false args prio line) t' pm () ∧ ThOK V kfi s' t'
  | .done, out => ∃ t' rv pm', out = .stop (.done rv) t' pm' ()
  | .fault _, _ => True

/-- The interpreter's program for a threadgroup run: shared accesses yield. -/
def yprog (p : Eval.Prog) : Eval.Prog := { p with yieldShared := true }

/-! ## Registers -/

/-- The symbolic values `ss` give the values `vs`, one by one. -/
def SVsOK (V : Nat → PBV) : List SV → List Val → Prop
  | [], [] => True
  | a :: as, b :: bs => SVOK V a b ∧ SVsOK V as bs
  | _, _ => False

theorem SVsOK.length {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    svs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (SVsOK.length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section Regs
variable {V : Nat → PBV}

theorem RegsOK.getD {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) (i : Nat) :
    SVOK V (ss.getD i .unset) (vs.getD i unset) := by
  unfold Array.getD
  split
  · rename_i hi
    have hi' : i < vs.size := h.1 ▸ hi
    simp only [hi', ↓reduceDIte]
    exact h.2 i hi hi'
  · trivial

theorem RegsOK.set {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) {sv : SV} {v : Val}
    (hv : SVOK V sv v) (d : Nat) : RegsOK V (ss.setIfInBounds d sv) (vs.setIfInBounds d v) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  have h1' : i < ss.size := by simpa using h1
  have h2' : i < vs.size := by simpa using h2
  rw [Array.getElem_setIfInBounds h1', Array.getElem_setIfInBounds h2']
  split
  · exact hv
  · exact h.2 i h1' h2'

theorem u64_ofNat_lt {w b : Nat} (hb : b < 2 ^ w) (_hw : w ≤ 64) :
    u64 (BitVec.ofNat w b) = UInt64.ofNat b := by
  apply UInt64.toNat_inj.mp
  simp only [Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem ofVal_ok {v : Val} {sv : SV} (h : SV.ofVal v = some sv) : SVOK V sv v := by
  cases v with
  | int w b =>
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hw
      show _ = _
      rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2.2]; simp
    · cases h
  | flt k b =>
    simp only [SV.ofVal] at h; cases h
    show _ = _
    rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt]; simp
  | ptr as q =>
    obtain ⟨al, off⟩ := q
    simp only [SV.ofVal, offImm] at h
    split at h
    · cases h
      rename_i ho
      show _ = _
      congr 2
      have : (Arg.imm (off % 2 ^ 64).toNat).val V 64 = BitVec.ofInt 64 off := by
        apply BitVec.eq_of_toNat_eq
        simp only [Arg.val, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        omega
      rw [this, BitVec.toInt_ofInt]
      exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
    · cases h
  | _ =>
    simp only [SV.ofVal] at h
    split at h
    · cases h; trivial
    · cases h

end Regs

/-! ## Concrete bitcasts -/

section Bitcast
open AIRLean.Prove.GroupLink

theorem anyEq_fillInit (n : Nat) (c : UInt8) (hc : c ≠ stInit) :
    anyEq (fill ⟨Array.replicate n stUndef⟩ 0 stInit n) 0 c n = false := by
  rw [anyEq_fill _ _ _ _ _ (by simp [ByteArray.size])]
  cases n <;> simp [Ne.symm hc]

theorem bitcast_fi (L : Layout) (k : FKind) (b : UInt64) :
    Concrete.bitcast L (.float k) (.int k.bits) (.flt k b) =
      .ok (.int k.bits (UInt64.ofNat (b.toNat % 2 ^ k.bits))) := by
  have h8 : (k.bits + 7) / 8 = k.bits / 8 := by cases k <;> rfl
  have hn8 : k.bits / 8 ≤ 8 := by cases k <;> decide
  have hb8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
  have hw : k.bits ≤ 64 := by cases k <;> decide
  simp only [Concrete.bitcast, Concrete.bitcastOk, Layout.resolve, Layout.info, layoutFuel, Layout.infoF, h8, bind, Except.bind,
    pure, Except.pure, beq_self_eq_true, Bool.and_self, ite_true]
  have he : L.encode (.float k) (.flt k b) (k.bits / 8) =
      .ok (putLE (zeros (k.bits / 8)) 0 b (k.bits / 8),
        fill ⟨Array.replicate (k.bits / 8) stUndef⟩ 0 stInit (k.bits / 8)) := by
    show L.writeF (255 + 1) _ _ _ _ 0 = _
    simp [Layout.writeF, Layout.resolve, leafBits]; rfl
  rw [he]
  show L.readF (255 + 1) _ _ _ 0 = _
  simp only [Layout.readF, Layout.resolve, leafSize, h8,
    anyEq_fillInit _ _ (by decide : stPoison ≠ stInit), anyEq_fillInit _ _ (by decide : stUndef ≠ stInit),
    Bool.false_eq_true, ite_false, readLeaf, hw, ite_true]
  congr 2
  apply UInt64.toNat_inj.mp
  rw [Sem.toNat_and_mask _ _ hw, Sem.getLE_putLE _ _ _ _ hn8 (by simp [zeros, ByteArray.size]), hb8,
    UInt64.toNat_ofNat', Nat.mod_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hw))]

theorem bitcast_if (L : Layout) (k : FKind) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    Concrete.bitcast L (.int k.bits) (.float k) (.int k.bits b) = .ok (.flt k b) := by
  have h8 : (k.bits + 7) / 8 = k.bits / 8 := by cases k <;> rfl
  have hn8 : k.bits / 8 ≤ 8 := by cases k <;> decide
  have hb8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
  have hw : k.bits ≤ 64 := by cases k <;> decide
  simp only [Concrete.bitcast, Concrete.bitcastOk, Layout.resolve, Layout.info, layoutFuel, Layout.infoF, h8, bind, Except.bind,
    pure, Except.pure, beq_self_eq_true, Bool.and_self, ite_true]
  have hm : b &&& mask k.bits = b :=
    UInt64.toNat_inj.mp (by rw [Sem.toNat_and_mask _ _ hw, Nat.mod_eq_of_lt hb])
  have he : L.encode (.int k.bits) (.int k.bits b) (k.bits / 8) =
      .ok (putLE (zeros (k.bits / 8)) 0 b (k.bits / 8),
        fill ⟨Array.replicate (k.bits / 8) stUndef⟩ 0 stInit (k.bits / 8)) := by
    show L.writeF (255 + 1) _ _ _ _ 0 = _
    simp [Layout.writeF, Layout.resolve, leafBits, hw, hm, h8]; rfl
  rw [he]
  show L.readF (255 + 1) _ _ _ 0 = _
  simp only [Layout.readF, Layout.resolve, leafSize,
    anyEq_fillInit _ _ (by decide : stPoison ≠ stInit), anyEq_fillInit _ _ (by decide : stUndef ≠ stInit),
    Bool.false_eq_true, ite_false, readLeaf]
  congr 2
  apply UInt64.toNat_inj.mp
  rw [Sem.getLE_putLE _ _ _ _ hn8 (by simp [zeros, ByteArray.size]), hb8, Nat.mod_eq_of_lt hb]

end Bitcast

/-! ## Operands -/

section Fetch
variable (e : SEnv)

theorem wp_fetchS {ss : Array SV} {vs : Array Val} (hr : RegsOK e.V ss vs) (o : Opnd) {s : SS}
    {Q : SV → SS → Prop} (k : ∀ sv, SVOK e.V sv (Eval.fetch vs o) → Q sv s) :
    Wp (fetchS ss o) s Q := by
  cases o with
  | reg i => exact wp_pure (k _ (hr.getD i))
  | const v =>
    simp only [fetchS]
    split
    · rename_i sv h; exact wp_pure (k _ (ofVal_ok h))
    · exact wp_unsup

theorem wp_fetch {ss : Array SV} {vs : Array Val} (hr : RegsOK e.V ss vs) (o : Opnd) {s : SS}
    {Q : SV → SS → Prop} (k : ∀ sv, sv ≠ .unset → SVOK e.V sv (Eval.fetch vs o) → Q sv s) :
    Wp (fetchS ss o >>= fun v => defined v) s Q :=
  wp_bind (wp_fetchS e hr o fun sv h => by
    unfold defined
    split
    · exact wp_unsup
    · rename_i hu; exact wp_pure (k sv hu h))

theorem wp_defined {sv : SV} {s : SS} {Q : SV → SS → Prop} (k : sv ≠ .unset → Q sv s) :
    Wp (defined sv) s Q := by
  unfold defined
  split
  · exact wp_unsup
  · rename_i hu; exact wp_pure (k hu)

theorem wp_mapM_fetch {ss : Array SV} {vs : Array Val} (hr : RegsOK e.V ss vs) :
    ∀ (l : List Opnd) {s : SS} {Q : List SV → SS → Prop},
    (∀ svs, SVsOK e.V svs (l.map (Eval.fetch vs)) → (∀ sv ∈ svs, sv ≠ .unset) → Q svs s) →
    Wp (l.mapM fun o => fetchS ss o >>= fun v => defined v) s Q := by
  intro l
  induction l with
  | nil => intro s Q k; exact wp_pure (k [] trivial (by simp))
  | cons o l ih =>
    intro s Q k
    simp only [List.mapM_cons]
    refine wp_bind (wp_fetch e hr o fun sv hu hsv => wp_bind (ih fun svs h1 h2 =>
      wp_pure (k (sv :: svs) ⟨hsv, h1⟩ ?_)))
    intro x hx
    cases hx with
    | head => exact hu
    | tail _ hx => exact h2 x hx

/-- The fetched phi sources `l` of the moves `ms`. -/
def MovesOK (V : Nat → PBV) (vs : Array Val) : List (Nat × SV) → List (Nat × Opnd) → Prop
  | [], [] => True
  | (d, sv) :: l, (d', o) :: ms => d = d' ∧ SVOK V sv (Eval.fetch vs o) ∧ MovesOK V vs l ms
  | _, _ => False

theorem moves_write {V : Nat → PBV} {vs : Array Val} : ∀ {l : List (Nat × SV)}
    {ms : List (Nat × Opnd)} {ss' : Array SV} {vs' : Array Val}, RegsOK V ss' vs' →
    MovesOK V vs l ms →
    RegsOK V (l.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) ss')
      (writeAll vs' (ms.map fun ds => (ds.1, Eval.fetch vs ds.2)))
  | [], [], _, _, h, _ => h
  | (d, sv) :: l, (d', o) :: ms, ss', vs', h, hm => by
    obtain ⟨rfl, h1, h2⟩ := hm
    have := moves_write (ss' := ss'.setIfInBounds d sv)
      (vs' := vs'.setIfInBounds d (Eval.fetch vs o)) (h.set h1 d) h2
    simpa only [List.foldl_cons, List.map_cons, writeAll] using this
  | [], _ :: _, _, _, _, hm => hm.elim
  | _ :: _, [], _, _, _, hm => hm.elim

theorem wp_movesS {ss : Array SV} {vs : Array Val} (hr : RegsOK e.V ss vs)
    (ms : List (Nat × Opnd)) {s : SS} {Q : Array SV → SS → Prop}
    (k : ∀ ss', RegsOK e.V ss' (applyMoves vs ms) → Q ss' s) : Wp (movesS ss ms) s Q := by
  have hm : ∀ (ms : List (Nat × Opnd)) {Q : List (Nat × SV) → SS → Prop},
      (∀ l, MovesOK e.V vs l ms → Q l s) →
      Wp (ms.mapM fun (d, o) => do pure (d, ← fetchS ss o)) s Q := by
    intro ms
    induction ms with
    | nil => intro Q k; exact wp_pure (k [] trivial)
    | cons m ms ih =>
      intro Q k
      obtain ⟨d, o⟩ := m
      simp only [List.mapM_cons]
      refine wp_bind (wp_bind (wp_fetchS e hr o fun sv hsv => wp_pure ?_))
      exact wp_bind (ih fun l hl => wp_pure (k ((d, sv) :: l) ⟨rfl, hsv, hl⟩))
  unfold movesS
  refine wp_bind (hm ms fun l hl => wp_pure (k _ ?_))
  rw [applyMoves_eq]
  exact moves_write hr hl

end Fetch

/-! ## The instructions -/

theorem svok_int {V : Nat → PBV} (w : Nat) (a : Arg) : SVOK V (.int w a) (.int w (u64 (a.val V w))) :=
  rfl
theorem svok_flt {V : Nat → PBV} (k : FKind) (a : Arg) :
    SVOK V (.flt k a) (.flt k (u64 (a.val V 64))) := rfl
theorem svok_ptr {V : Nat → PBV} (as al : Nat) (a : Arg) :
    SVOK V (.ptr as al a) (.ptr as ⟨al, (a.val V 64).toInt⟩) := rfl

theorem svok_clean {V : Nat → PBV} {sv : SV} {v : Val} (h : SVOK V sv v) (hu : sv ≠ .unset) :
    isUnset v = false ∧ hasUndef v = false ∧ hasPoison v = false ∧
      hasPoisonOrUndef v = false ∧ choose v = v := by
  cases sv with
  | unset => exact absurd rfl hu
  | int => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | flt => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ptr => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem svs_clean {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    (∀ sv ∈ svs, sv ≠ .unset) → vs.any isUnset = false ∧ vs.any hasPoison = false ∧
      vs.any hasUndef = false ∧ vs.map choose = vs
  | [], [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | sv :: svs, v :: vs, h, hu => by
    obtain ⟨a1, a2, a3, -, a5⟩ := svok_clean h.1 (hu sv (.head _))
    obtain ⟨b1, b2, b3, b4⟩ := svs_clean h.2 fun x hx => hu x (.tail _ hx)
    simp only [List.any_cons, a1, a2, a3, b1, b2, b3, Bool.or_false, List.map_cons, a5, b4,
      and_self]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- Not a pointer (`Prove.step`'s check before a no-op call). -/
def notPtr : SV → Bool
  | .ptr .. => false
  | _ => true

theorem svs_noShared {V : Nat → PBV} (q : Eval.Prog) : ∀ {svs : List SV} {vs : List Val},
    SVsOK V svs vs → (∀ sv ∈ svs, sv ≠ .unset) → svs.all notPtr = true → vs.any q.shared = false
  | [], [], _, _, _ => rfl
  | sv :: svs, v :: vs, h, hu, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    have h2 := svs_noShared q h.2 (fun x hx => hu x (.tail _ hx)) hn.2
    simp only [List.any_cons, h2, Bool.or_false]
    have h1 := h.1
    cases sv with
    | unset => exact absurd rfl (hu _ (.head _))
    | int => cases h1; rfl
    | flt => cases h1; rfl
    | ptr => exact absurd hn.1 (by simp [notPtr])
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- The value a defined symbolic value gives under `V`. -/
def SV.toVal (V : Nat → PBV) : SV → Val
  | .int w a => .int w (u64 (a.val V w))
  | .flt k a => .flt k (u64 (a.val V 64))
  | .ptr as al off => .ptr as ⟨al, (off.val V 64).toInt⟩
  | .unset => .int 0 0

theorem svs_vals {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    (∀ sv ∈ svs, sv ≠ .unset) → vs = svs.map (SV.toVal V)
  | [], [], _, _ => rfl
  | sv :: svs, v :: vs, h, hu => by
    rw [List.map_cons, svs_vals h.2 fun x hx => hu x (.tail _ hx)]
    have h1 := h.1
    cases sv with
    | unset => exact absurd rfl (hu _ (.head _))
    | int => cases h1; rfl
    | flt => cases h1; rfl
    | ptr => cases h1; rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem mapM_val_self (pm : Concrete.Priv) (V : Nat → PBV) : ∀ {svs : List SV},
    svs.all notPtr = true → (svs.map (SV.toVal V)).mapM pm.val = .ok (svs.map (SV.toVal V))
  | [], _ => rfl
  | sv :: svs, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    have ih := mapM_val_self pm V hn.2
    have h1 : pm.val (sv.toVal V) = .ok (sv.toVal V) := by
      cases sv with
      | int => rfl
      | flt => rfl
      | unset => rfl
      | ptr => exact absurd hn.1 (by simp [notPtr])
    simp only [List.map_cons, List.mapM_cons, h1, ih]
    rfl

theorem isFloatTy_eq {t : Ty} {k : FKind} (h : isFloatTy t k = true) : t = .float k := by
  unfold isFloatTy at h
  split at h
  · rename_i k'
    have : k' = k := by revert h; cases k' <;> cases k <;> decide
    rw [this]
  · cases h

theorem isIntTy_eq {t : Ty} {w : Nat} (h : isIntTy t w = true) : t = .int w := by
  unfold isIntTy at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

theorem fkind_beq {a b : FKind} (h : (a == b) = true) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem c_nop {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {vs : Array Val} {pm : Concrete.Priv} (h : isNop name = true)
    (hv : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm = .ok (none, pm) := by
  simp only [Concrete.ops, hv, bind, Except.bind]
  unfold isNop at h
  split at h
  · rename_i b rest heq
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    all_goals
      simp only [AIRLean.Sem.Concrete.call, heq]
      rfl
  · cases h

theorem funnel_split {name : String} {left : Bool} (h : funnelOf name = some left) :
    ∃ s, name.splitOn "." = ["llvm", if left then "fshl" else "fshr", s] := by
  unfold funnelOf at h
  split at h
  · rename_i s heq; cases h; exact ⟨s, heq⟩
  · rename_i s heq; cases h; exact ⟨s, heq⟩
  · cases h

theorem sim_put {V : Nat → PBV} {kfi : Nat} {pm : Concrete.Priv} {s : STh} {regs : Array Val}
    (hr : RegsOK V s.regs regs) {steps : Nat} (hsteps : steps ≤ s.steps) {sv : SV} {v : Val}
    (hv : SVOK V sv v) (d : Nat) (ctx : ThreadCtx) (allocs : List Val) (rdst depth : Nat)
    (n : UInt8) (pend : Nat) (u : Unit) :
    StepSim V kfi pm (.next ⟨s.pc + 1, s.regs.setIfInBounds d sv, s.steps + 1⟩)
      (.next ⟨ctx, kfi, s.pc + 1, regs.setIfInBounds d v, allocs, rdst, [], depth, steps + 1, n,
        pend⟩ pm u) :=
  ⟨_, rfl, ⟨rfl, rfl, rfl, hr.set hv d, by simp only; omega⟩⟩

theorem c_ibin {L : Layout} {ftz : Bool} {op : BinOp} {fl : Flags} {lane : Ty} {w : Nat}
    (h0 : 0 < w) (hw : w ≤ 64) (a b : UInt64) :
    (Concrete.ops L ftz).ibin op fl lane (.int w a) (.int w b) =
      Int.V.binS op (Concrete.intFlags fl) w a b := by
  change Concrete.ibin op fl (.int w a) (.int w b) = _
  simp only [Concrete.ibin, beq_self_eq_true, Concrete.okW, h0, hw, decide_true, Bool.and_self,
    ite_true]

/-! ## Getelementptr -/

section Gep

theorem sextIdx_u64 {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (X : BitVec w) :
    sextIdx w (u64 X) = X.toInt := by
  have hX := X.isLt
  have hp : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  have hn : (u64 X &&& mask w).toNat = X.toNat := by
    rw [AIRLean.Sem.toNat_and_mask _ _ hw]
    simp only [Int.u64, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  unfold sextIdx
  simp only [hn]
  rw [BitVec.toInt_eq_toNat_cond]
  have e : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have e' : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  split <;> split <;> push_cast at * <;> omega

theorem wrap64_eq (d : Int) : Concrete.wrap64 d = (BitVec.ofInt 64 d).toInt := by
  rw [BitVec.toInt_ofInt]
  unfold Concrete.wrap64 Int.bmod
  simp only
  split <;> split <;> omega

def gepIdx : Val → R (Nat × UInt64)
  | .int w x => if Concrete.okW w then pure (w, x) else Concrete.unsup s!"GEP index i{w}"
  | .wide w lo _ => if okWide w then pure (64, lo) else Concrete.unsup s!"GEP index i{w}"
  | _ => Concrete.unsup "vector or non-integer GEP index"

private theorem gepIdx_not_vec {v : Val} {p : Nat × UInt64} (h : gepIdx v = .ok p) :
    (match v with | .vec xs => some xs.size | .poison (.vec n _) => some n | _ => none) = none := by
  cases v <;> simp [gepIdx, Concrete.unsup] at h ⊢

private theorem hall_gepIdx_not_vec : ∀ {xs : List Val} {is : List (Nat × UInt64)},
    xs.mapM gepIdx = .ok is → ∀ v ∈ xs,
    (match v with | .vec ys => some ys.size | .poison (.vec n _) => some n | _ => none) = none
  | [], _, _, _, hv => nomatch hv
  | x :: xs, is, hm, v, hv => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hm
    split at hm
    · cases hm
    · next r hr =>
      split at hm
      · cases hm
      · next rs hrs =>
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact gepIdx_not_vec hr
        · exact hall_gepIdx_not_vec hrs v hv'

private theorem vecLen_none_of_gepIdx {as : Nat} {p : Ptr} {idx : Array Val} {is : List (Nat × UInt64)}
    (hm : idx.toList.mapM gepIdx = .ok is) :
    Int.V.vecLen (#[Val.ptr as p] ++ idx) = none := by
  unfold Int.V.vecLen
  rw [Array.findSome?_eq_none_iff]
  intro v hv
  have hv' : v = Val.ptr as p ∨ v ∈ idx.toList := by simpa using hv
  rcases hv' with rfl | hmem
  · rfl
  · exact hall_gepIdx_not_vec hm v hmem

theorem c_gep (L : Layout) (src : Ty) (as : Nat) (p : Ptr) (idx : Array Val)
    {is : List (Nat × UInt64)} (hm : idx.toList.mapM gepIdx = .ok is) :
    Concrete.gep L src (.ptr as p) idx = (do
      let is ← idx.toList.mapM gepIdx
      let d ← L.gepOffset src is
      pure (.ptr as ⟨p.alloc, p.off + Concrete.wrap64 d⟩)) := by
  unfold Concrete.gep Concrete.gepWith
  simp only [vecLen_none_of_gepIdx hm]
  rfl

theorem gepIdx_int {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) (b : UInt64) :
    gepIdx (.int w b) = .ok (w, b) := by
  simp only [gepIdx, Concrete.okW, h0, hw, decide_true, Bool.and_self, ite_true]; rfl

variable (e : SEnv)

theorem wp_gepRest (L : Layout) : ∀ (svs : List SV) (vs : List Val) (t : Ty) (fuel : Nat),
    SVsOK e.V svs vs → svs.length ≤ fuel → ∀ {s : SS} {Q : Arg → SS → Prop},
    (∀ r s', SLe s s' → (Good e s' → ∃ is D, vs.mapM gepIdx = .ok is ∧
      L.gepRest fuel t is = .ok D ∧ r.val e.V 64 = BitVec.ofInt 64 D) → Q r s') →
    Wp (gepRest L t svs) s Q := by
  intro svs
  induction svs with
  | nil =>
    intro vs t fuel h _ s Q k
    cases vs with
    | cons => exact h.elim
    | nil =>
    unfold gepRest
    exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨[], 0, rfl, by cases fuel <;> rfl, by
      simp [Arg.val]⟩)
  | cons sv svs ih =>
    intro vs t fuel h hl s Q k
    cases vs with
    | nil => exact h.elim
    | cons v vs' =>
    obtain ⟨hsv, hrest⟩ := h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
    unfold gepRest
    cases sv with
    | int w x =>
      simp only
      refine wp_if_unsup fun hw => ?_
      simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨h0, hw⟩ := hw
      have hv : v = _ := hsv
      subst hv
      have hb : ∀ is, (Val.int w (u64 (x.val e.V w)) :: vs').mapM gepIdx = .ok is ↔
          ∃ is', vs'.mapM gepIdx = .ok is' ∧ is = (w, u64 (x.val e.V w)) :: is' := by
        intro is
        simp only [List.mapM_cons, gepIdx_int h0 hw]
        constructor
        · intro h
          cases hm : vs'.mapM gepIdx with
          | error => rw [hm] at h; cases h
          | ok is' => rw [hm] at h; cases h; exact ⟨is', rfl, rfl⟩
        · rintro ⟨is', h1, rfl⟩; rw [h1]; rfl
      split
      · rename_i fs packed hres
        split
        · rename_i kk
          refine wp_if_unsupP fun hk => ?_
          split
          · rename_i fld hfld
            split
            · rename_i offs hoffs
              refine wp_bind (ih vs' fld f hrest hl fun r s1 h1 v1 => wp_bin e (by decide)
                fun r2 s2 h2 v2 => k r2 s2 (h1.trans h2) fun g => ?_)
              obtain ⟨is', D, hm, hD, hr⟩ := v1 (g.mono h2)
              refine ⟨_, ((offs.getD kk 0 : Nat) : Int) + D, (hb _).mpr ⟨is', hm, rfl⟩, ?_, ?_⟩
              · have hkk : (u64 ((Arg.imm kk).val e.V w) &&& mask w).toNat = kk := by
                  rw [AIRLean.Sem.toNat_and_mask _ _ hw]
                  simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
                  have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
                  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]
                  exact Nat.mod_eq_of_lt (by omega)
                simp only [Layout.gepRest, hres, hkk, hfld, hoffs, hD, bind, Except.bind, pure,
                  Except.pure]
              · rw [v2 g]
                show BitVec.ofNat 64 _ + r.val e.V 64 = _
                rw [hr, BitVec.ofInt_add, BitVec.ofInt_natCast]
            · exact wp_unsup
          · exact wp_unsup
        · exact wp_unsup
      · rename_i n el hres
        split
        · rename_i i hi
          simp only [hres, ite_true]
          refine wp_bind (wp_pure ?_)
          refine wp_bind (wp_sext e fun xi s1 h1 v1 => wp_bind (wp_bin e (by decide)
            fun d s2 h2 v2 => wp_bind (ih vs' el f hrest hl fun r s3 h3 v3 => wp_bin e (by decide)
            fun r4 s4 h4 v4 => k r4 s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))
          have g3 := g.mono h4
          have g2 := g3.mono h3
          have g1 := g2.mono h2
          obtain ⟨is', D, hm, hD, hr⟩ := v3 g3
          refine ⟨_, sextIdx w (u64 (x.val e.V w)) * ((i.alloc : Nat) : Int) + D,
            (hb _).mpr ⟨is', hm, rfl⟩, ?_, ?_⟩
          · simp only [Layout.gepRest, hres, hi, hD, bind, Except.bind, pure, Except.pure]
          · rw [v4 g]
            show d.val e.V 64 + r.val e.V 64 = _
            rw [hr, v2 g2]
            show xi.val e.V 64 * BitVec.ofNat 64 i.alloc + _ = _
            rw [v1 g1, sextIdx_u64 h0 hw, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast]
            rfl
        · exact wp_bind wp_unsup
      · rename_i n el hres
        split
        · rename_i i hi
          simp only [hres, Bool.false_eq_true, ite_false]
          refine wp_bind (wp_pure ?_)
          refine wp_bind (wp_sext e fun xi s1 h1 v1 => wp_bind (wp_bin e (by decide)
            fun d s2 h2 v2 => wp_bind (ih vs' el f hrest hl fun r s3 h3 v3 => wp_bin e (by decide)
            fun r4 s4 h4 v4 => k r4 s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))
          have g3 := g.mono h4
          have g2 := g3.mono h3
          have g1 := g2.mono h2
          obtain ⟨is', D, hm, hD, hr⟩ := v3 g3
          refine ⟨_, sextIdx w (u64 (x.val e.V w)) * ((i.size : Nat) : Int) + D,
            (hb _).mpr ⟨is', hm, rfl⟩, ?_, ?_⟩
          · simp only [Layout.gepRest, hres, hi, hD, bind, Except.bind, pure, Except.pure]
          · rw [v4 g]
            show d.val e.V 64 + r.val e.V 64 = _
            rw [hr, v2 g2]
            show xi.val e.V 64 * BitVec.ofNat 64 i.size + _ = _
            rw [v1 g1, sextIdx_u64 h0 hw, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast]
            rfl
        · exact wp_bind wp_unsup
      · exact wp_unsup
    | _ => exact wp_unsup

theorem wp_gepOff (L : Layout) (src : Ty) (svs : List SV) (vs : List Val)
    (h : SVsOK e.V svs vs) (hl : svs.length ≤ 257) {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → ∃ is D, vs.mapM gepIdx = .ok is ∧
      L.gepOffset src is = .ok D ∧ r.val e.V 64 = BitVec.ofInt 64 D) → Q r s') :
    Wp (gepOff L src svs) s Q := by
  cases svs with
  | nil =>
    cases vs with
    | cons => exact h.elim
    | nil =>
    unfold gepOff
    exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨[], 0, rfl, rfl, by simp [Arg.val]⟩)
  | cons sv svs =>
    cases vs with
    | nil => exact h.elim
    | cons v vs' =>
    obtain ⟨hsv, hrest⟩ := h
    simp only [List.length_cons] at hl
    unfold gepOff
    cases sv with
    | int w x =>
      simp only
      refine wp_if_unsup fun hw => ?_
      simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨h0, hw⟩ := hw
      have hv : v = _ := hsv
      subst hv
      split
      · rename_i i hi
        refine wp_bind (wp_pure ?_)
        refine wp_bind (wp_sext e fun xi s1 h1 v1 => wp_bind (wp_bin e (by decide)
          fun d s2 h2 v2 => wp_bind (wp_gepRest e L svs vs' src layoutFuel hrest
          (by simp only [layoutFuel]; omega) fun r s3 h3 v3 => wp_bin e (by decide)
          fun r4 s4 h4 v4 => k r4 s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))
        have g3 := g.mono h4
        have g2 := g3.mono h3
        have g1 := g2.mono h2
        obtain ⟨is', D, hm, hD, hr⟩ := v3 g3
        refine ⟨(w, u64 (x.val e.V w)) :: is', sextIdx w (u64 (x.val e.V w)) * ((i.alloc : Nat) : Int) + D,
          ?_, ?_, ?_⟩
        · simp only [List.mapM_cons, gepIdx_int h0 hw, hm]; rfl
        · simp only [Layout.gepOffset, hi, hD, bind, Except.bind, pure, Except.pure]
        · rw [v4 g]
          show d.val e.V 64 + r.val e.V 64 = _
          rw [hr, v2 g2]
          show xi.val e.V 64 * BitVec.ofNat 64 i.alloc + _ = _
          rw [v1 g1, sextIdx_u64 h0 hw, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast]
          rfl
      · exact wp_bind wp_unsup
    | _ => exact wp_unsup

end Gep

section Sim
variable {c : Code} {p : Eval.Prog} {kfi : Nat} (hc : c.code = (p.fns.getD kfi default).code)
  (e : SEnv) (pm : Concrete.Priv)

/-- What a step must satisfy. -/
def Post (t : Thread) (o : SOut) (s' : SS) : Prop :=
  Good e s' → StepSim e.V kfi pm o
    (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook t pm ())

include hc in
/-- The concrete thread's fields, from `ThOK`. -/
theorem sim_of {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {ins : PI}
    (hins : c.code.getD s.pc default = ins) {ss : SS}
    (H : ∀ ctx regs allocs rdst depth steps notes pend, RegsOK e.V s.regs regs → steps ≤ s.steps →
      ((yprog p).fns.getD kfi default).code.getD s.pc default = ins →
      Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm
        ⟨ctx, kfi, s.pc, regs, allocs, rdst, [], depth, steps, notes, pend⟩)) :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  obtain ⟨hpc, hfn, hst, hr, hsteps⟩ := ht
  simp only at hpc hfn hst hr hsteps
  subst hpc hfn hst
  exact H _ _ _ _ _ _ _ _ hr hsteps (by rw [show (yprog p).fns = p.fns from rfl, ← hc, hins])

theorem u64_opq {r : BitVec 64} {E : UInt64} (h : r.toNat = E.toNat % 2 ^ 64) : u64 r = E := by
  apply UInt64.toNat_inj.mp
  simp only [Int.u64, UInt64.toNat_ofNat', h, Nat.mod_eq_of_lt E.toNat_lt]

theorem u64_bool {r : BitVec 1} {b : Bool} (h : r.toNat = (if b then (1 : UInt64) else 0).toNat % 2 ^ 1) :
    u64 r = if b then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  cases b <;> simp_all [Int.u64]

include hc in
theorem sim_ibin {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {op : BinOp} {fl : Flags}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.ibin op fl lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  split
  · rename_i w x w' y
    split
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw
      refine wp_bind (wp_intBin e h0 hw fun r s1 h1 v1 => wp_pure fun g => ?_)
      unfold Eval.step
      have ha : fetch regs a = _ := ha
      have hb : fetch regs b = _ := hb
      simp only [hci, ha, hb, c_ibin h0 hw, v1 g]
      exact sim_put hr hsteps (svok_int _ _) _ _ _ _ _ _ _ _
    · exact wp_bind wp_unsup
  · exact wp_unsup

include hc in
theorem sim_icmp {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {pr : ICmp}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.icmp pr lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  split
  · rename_i w x w' y
    split
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw
      refine wp_bind (wp_icmpN e fun r s1 h1 v1 => wp_pure fun g => ?_)
      unfold Eval.step
      have ha : fetch regs a = _ := ha
      have hb : fetch regs b = _ := hb
      simp only [hci, ha, hb]
      rw [(Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane w _ _ h0 hw, ← v1 g]
      exact sim_put hr hsteps (svok_int _ _) _ _ _ _ _ _ _ _
    · exact wp_bind wp_unsup
  · exact wp_unsup

include hc in
theorem sim_fbin {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {op : BinOp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.fbin op fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  split
  · rename_i f hf
    refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
    refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
    split
    · rename_i k1 x k2 y
      split
      · rename_i hk
        refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
        unfold Eval.step
        have ha : fetch regs a = _ := ha
        have hb : fetch regs b = _ := hb
        have hfb : (Concrete.ops c.L c.ftz).fbin op fl k (fetch regs a) (fetch regs b) =
            .ok (.flt k (u64 (r.val e.V 64))) := by
          rw [ha, hb]
          change Concrete.fbin c.ftz op k _ _ = _
          simp only [Concrete.fbin, hf, hk, ite_true]
          have hu : u64 (r.val e.V 64) = Opq.evalA (.fbin f k c.ftz) e.V x y (.imm 0) :=
            u64_opq (v1 g)
          rw [hu]; rfl
        simp only [hci, ha, hb] at hfb ⊢
        simp only [hfb]
        exact sim_put hr hsteps (svok_flt _ _) _ _ _ _ _ _ _ _
      · exact wp_bind wp_unsup
    · exact wp_unsup
  · exact wp_unsup

include hc in
theorem sim_fneg {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {fl : Flags}
    {k : FKind} {a : Opnd} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.fneg fl k a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i k1 x
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hv : (Concrete.ops c.L c.ftz).fneg fl k (.flt k1 (u64 (x.val e.V 64))) =
        .ok (.flt k (u64 (r.val e.V 64))) := by
      have hu : u64 (r.val e.V 64) = Opq.evalA (.fneg k) e.V x (.imm 0) (.imm 0) :=
        u64_opq (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, isUnset, lift1, choose, Bool.false_eq_true, ite_false, hv]
    exact sim_put hr hsteps (svok_flt _ _) _ _ _ _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_fcmp {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {pr : FCmp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.fcmp pr fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  split
  · rename_i k1 x k2 y
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hb : fetch regs b = _ := hb
    have hv : (Concrete.ops c.L c.ftz).fcmp pr fl k (.flt k1 (u64 (x.val e.V 64)))
        (.flt k2 (u64 (y.val e.V 64))) = .ok (.int 1 (u64 (r.val e.V 1))) := by
      have hu : u64 (r.val e.V 1) = if Float.fcmp pr k c.ftz (u64 (x.val e.V 64))
          (u64 (y.val e.V 64)) then 1 else 0 := u64_bool (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, hb, isUnset, Bool.false_eq_true, ite_false, Bool.or_false, lift2,
      fcmpLane, choose, hv]
    exact sim_put hr hsteps (svok_int _ _) _ _ _ _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_freeze {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {a : Opnd} {dst line : Nat}
    {note : UInt8} (hins : c.code.getD s.pc default = ⟨.freeze a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_pure fun g => ?_)
  unfold Eval.step
  simp only [hci]
  revert ha
  generalize fetch regs a = v
  intro ha
  cases sa with
  | unset => exact absurd rfl hua
  | int w x =>
    cases ha; simp only [isUnset, freezeVal, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps (svok_int _ _) _ _ _ _ _ _ _ _
  | flt k x =>
    cases ha; simp only [isUnset, freezeVal, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps (svok_flt _ _) _ _ _ _ _ _ _ _
  | ptr as al x =>
    cases ha; simp only [isUnset, freezeVal, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps (svok_ptr _ _ _) _ _ _ _ _ _ _ _

theorem lsb_imm (V : Nat → PBV) (v : Nat) : ((Arg.imm v).val V 1).getLsbD 0 = decide (v % 2 = 1) := by
  show (BitVec.ofNat 1 v).getLsbD 0 = _
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

include hc in
theorem sim_select {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {cnd a b : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.select cnd a b pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  split
  case h_2 => exact wp_bind wp_unsup
  rename_i x
  refine wp_bind (wp_pure (wp_bind (wp_fetchS e hr a fun sa ha =>
    wp_bind (wp_fetchS e hr b fun sb hb => ?_))))
  have hcv : fetch regs cnd = _ := hcv
  -- the concrete step: the chosen operand
  have hconc : ∀ (sv : SV) (s' : SS),
      (Good e s' → SVOK e.V sv (bif (x.val e.V 1).getLsbD 0 then fetch regs a else fetch regs b)) →
      Post (c := c) (p := p) (kfi := kfi) e pm
        ⟨ctx, kfi, s.pc, regs, allocs, rdst, [], depth, steps, notes, pend⟩
        (.next ⟨s.pc + 1, s.regs.setIfInBounds dst sv, s.steps + 1⟩) s' := by
    intro sv s' hsv g
    unfold Eval.step
    have hsel : selectVal (fetch regs cnd) (fetch regs a) (fetch regs b) pz =
        .ok (bif (x.val e.V 1).getLsbD 0 then fetch regs a else fetch regs b) := by
      rw [hcv]; simp only [selectVal, Symb.SymEval.u64_bit]
      cases (x.val e.V 1).getLsbD 0 <;> rfl
    have hu : isUnset (fetch regs cnd) = false := by rw [hcv]; rfl
    simp only [hci, hu, hsel, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps (hsv g) _ _ _ _ _ _ _ _
  split
  · rename_i w y w' z
    refine wp_if_unsup fun hw => wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (hconc _ _ fun g => ?_))
    simp only [beq_iff_eq] at hw; subst hw
    have ha : fetch regs a = _ := ha
    have hb : fetch regs b = _ := hb
    rw [ha, hb]
    show _ = _
    rw [v1 g]
    cases (x.val e.V 1).getLsbD 0 <;> rfl
  · rename_i k y k' z
    refine wp_if_unsup fun hw => wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (hconc _ _ fun g => ?_))
    have hw : k = k' := by revert hw; cases k <;> cases k' <;> decide
    subst hw
    have ha : fetch regs a = _ := ha
    have hb : fetch regs b = _ := hb
    rw [ha, hb]
    show _ = _
    rw [v1 g]
    cases (x.val e.V 1).getLsbD 0 <;> rfl
  · rename_i as al y as' al' z
    split
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw; obtain ⟨rfl, rfl⟩ := hw
      refine wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (hconc _ _ fun g => ?_))
      have ha : fetch regs a = _ := ha
      have hb : fetch regs b = _ := hb
      rw [ha, hb]
      show _ = _
      rw [v1 g]
      cases (x.val e.V 1).getLsbD 0 <;> rfl
    · split
      · refine wp_pure (hconc _ _ fun g => ?_)
        rename_i v _
        rw [lsb_imm]
        by_cases hv : v % 2 = 1 <;> simp only [hv, decide_true, decide_false, ite_true,
          ite_false, Bool.cond_true, Bool.cond_false] <;> assumption
      · exact wp_unsup
  · exact wp_unsup

theorem wp_castS {cd : Code} {op : CastOp} {src dst : Ty} {x : SV} {v : Val} (hx : SVOK e.V x v)
    (hu : x ≠ .unset) (fl : Flags) (pz : Val) {put : SV → SOut} {s : SS}
    {Q : SOut → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' → ∃ v', castVal (Concrete.ops cd.L cd.ftz) op fl src dst pz v = .ok v' ∧
      SVOK e.V sv v') → Q (put sv) s') :
    Wp (castS cd op src dst x put) s Q := by
  unfold castS
  cases op
  all_goals simp only
  case bitcast =>
    split
    · rename_i hp
      exact wp_pure (k x s (SLe.refl s) fun _ => ⟨v, by simp [castVal, hp]; rfl, hx⟩)
    · rename_i hp
      split
      · rename_i k' y k0 w
        refine wp_if_unsup fun hw => wp_bind (wp_extract e fun r s1 h1 v1 => wp_pure
          (k _ s1 h1 fun g => ?_))
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨hk, rfl⟩ := hw
        have hk : k0 = k' := by revert hk; cases k0 <;> cases k' <;> decide
        subst hk
        have hx : v = _ := hx
        subst hx
        refine ⟨_, ?_, svok_int _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        rw [v1 g]
        change Concrete.bitcast _ _ _ _ = _
        rw [bitcast_fi]
        congr 2
        apply UInt64.toNat_inj.mp
        simp [Int.u64]
      · rename_i w y w0 k'
        refine wp_if_unsup fun hw => wp_bind (wp_zext e fun r s1 h1 v1 => wp_pure
          (k _ s1 h1 fun g => ?_))
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hx : v = _ := hx
        subst hx
        refine ⟨_, ?_, svok_flt _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        rw [v1 g]
        change Concrete.bitcast _ _ _ _ = _
        have hb : (u64 (y.val e.V k'.bits)).toNat < 2 ^ k'.bits := by
          simp only [Int.u64, UInt64.toNat_ofNat']
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
        rw [bitcast_if _ _ _ hb]
        congr 2
        apply UInt64.toNat_inj.mp
        simp [Int.u64]
      · exact wp_unsup
  case zext =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i w1
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, -⟩, -, hw1⟩ := hw
    refine wp_if_unsupP fun hlt => ?_
    refine wp_bind (wp_zext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_int _ _⟩))
    have hx : v = _ := hx
    subst hx
    simp only [castVal, laneOf, lift1, choose]
    rw [v1 g]
    exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).zext w0 w1 _ h0 hlt hw1
  case sext =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i w1
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, -⟩, -, hw1⟩ := hw
    refine wp_if_unsupP fun hlt => ?_
    refine wp_bind (wp_sext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_int _ _⟩))
    have hx : v = _ := hx
    subst hx
    simp only [castVal, laneOf, lift1, choose]
    rw [v1 g]
    exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).sext w0 w1 _ h0 hlt hw1
  case trunc =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i w1
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨rfl, h0, hw⟩, h1', hw1⟩ := hw
    refine wp_if_unsupP fun hlt => ?_
    refine wp_bind (wp_extract e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_int _ _⟩))
    have hx : v = _ := hx
    subst hx
    simp only [castVal, laneOf, lift1, choose]
    rw [v1 g, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt)]
    exact (Symb.SymEval.intOK_concrete cd.L cd.ftz).trunc w0 w1 _ h1' hlt hw
  case fpext =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i ko
    simp only [show (CastOp.fpext == CastOp.fpext) = true from rfl, ite_true]
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx
    subst hx
    have hu : u64 (r.val e.V 64) = Opq.evalA (.fpext kk ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq (v1 g)
    simp only [castVal, laneOf, lift1, choose]
    rw [hu]; rfl
  case fptrunc =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i ko
    simp only [show (CastOp.fptrunc == CastOp.fpext) = false from rfl, Bool.false_eq_true, ite_false]
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx
    subst hx
    have hu : u64 (r.val e.V 64) = Opq.evalA (.fptrunc kk ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq (v1 g)
    simp only [castVal, laneOf, lift1, choose]
    rw [hu]; rfl
  case sitofp =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i ko
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨rfl, h0, hw⟩ := hw
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx
    subst hx
    have hu : u64 (r.val e.V 64) = Opq.evalA (.itof (CastOp.sitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) := u64_opq (v1 g)
    simp only [castVal, laneOf, lift1, choose]
    rw [hu]
    simp only [Concrete.ops, AIRLean.Sem.Concrete.fcast, Concrete.okW, h0, hw, decide_true,
      Bool.and_self, ite_true]
    rfl
  case uitofp =>
    split
    case h_2 => exact wp_unsup
    rename_i w y
    split
    case h_2 => exact wp_unsup
    rename_i w0
    split
    case h_2 => exact wp_unsup
    rename_i ko
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨rfl, h0, hw⟩ := hw
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx
    subst hx
    have hu : u64 (r.val e.V 64) = Opq.evalA (.itof (CastOp.uitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) := u64_opq (v1 g)
    simp only [castVal, laneOf, lift1, choose]
    rw [hu]
    simp only [Concrete.ops, AIRLean.Sem.Concrete.fcast, Concrete.okW, h0, hw, decide_true,
      Bool.and_self, ite_true]
    rfl
  case addrspacecast =>
    split
    case h_2 => exact wp_unsup
    rename_i as al o
    split
    case h_2 => exact wp_unsup
    rename_i as' al'
    refine wp_pure (k _ s (SLe.refl s) fun g => ⟨_, ?_, svok_ptr _ _ _⟩)
    have hx : v = _ := hx
    subst hx
    rfl
  all_goals exact wp_unsup

include hc in
theorem sim_cast {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {op : CastOp} {fl : Flags}
    {src dt : Ty} {a : Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.cast op fl src dt a pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_castS e ha hua fl pz fun sv s1 h1 v1 g => ?_
  obtain ⟨v', hv, hsv⟩ := v1 g
  obtain ⟨hu, hud, -⟩ := svok_clean ha hua
  unfold Eval.step
  simp only [hci, hu, hud, hv, Bool.false_eq_true, ite_false]
  exact sim_put hr hsteps hsv _ _ _ _ _ _ _ _

theorem ptr_add_toInt {O D : BitVec 64} {Dz : Int} (hd : D = BitVec.ofInt 64 Dz)
    (h : O.signExtend 65 + D.signExtend 65 = (O + D).signExtend 65) :
    (O + D).toInt = O.toInt + Concrete.wrap64 Dz := by
  rw [sadd_exact O D h, wrap64_eq, hd]

include hc in
theorem sim_gep {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {src : Ty} {fl : Flags}
    {base : Opnd} {idx : Array Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.gep src fl base idx pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr base fun sb hub hb => ?_)
  split
  · rename_i as al o
    refine wp_if_unsupP fun hsz => ?_
    refine wp_bind (wp_mapM_fetch e hr idx.toList fun svs hsvs hun => ?_)
    have hlen : svs.length ≤ 257 := by
      rw [hsvs.length, List.length_map, Array.length_toList]; exact hsz
    refine wp_bind (wp_gepOff e c.L src svs _ hsvs hlen fun d s1 h1 v1 => ?_)
    refine wp_bind (wp_bin e (by decide) fun r s2 h2 v2 => ?_)
    refine wp_bind (wp_noOvf e (wp_sextE e) (by decide) (F := (· + ·)) (fun _ _ => rfl)
      fun cc s3 h3 v3 => wp_bind (wp_oblige e fun s4 h4 v4 => wp_pure fun g => ?_))
    have g3 := g.mono h4
    have g2 := g3.mono h3
    have g1 := g2.mono h2
    obtain ⟨is, D, hm, hD, hd⟩ := v1 g1
    have hr2 : r.val e.V 64 = o.val e.V 64 + d.val e.V 64 := v2 g2
    have hov := (v3 g3).mp (v4 g)
    rw [hr2] at hov
    have hoff := ptr_add_toInt hd hov
    rw [← hr2] at hoff
    obtain ⟨c1, c2, c3, c4⟩ := svs_clean hsvs hun
    unfold Eval.step
    have hb : fetch regs base = _ := hb
    have e1 : (idx.map (fetch regs)).any isUnset = false := by
      rw [← Array.any_toList, Array.toList_map]; exact c1
    have e2 : (idx.map (fetch regs)).any hasPoison = false := by
      rw [← Array.any_toList, Array.toList_map]; exact c2
    have e3 : (idx.map (fetch regs)).any hasUndef = false := by
      rw [← Array.any_toList, Array.toList_map]; exact c3
    have e4 : (idx.map (fetch regs)).map choose = idx.map (fetch regs) := by
      apply Array.toList_inj.mp
      rw [Array.toList_map, Array.toList_map]; exact c4
    have hg : (Concrete.ops c.L c.ftz).gep src fl (.ptr as ⟨al, (o.val e.V 64).toInt⟩)
        (idx.map (fetch regs)) = .ok (.ptr as ⟨al, (r.val e.V 64).toInt⟩) := by
      simp only [Concrete.ops]
      rw [c_gep (hm := by rw [Array.toList_map]; exact hm), Array.toList_map, hm]
      simp only [bind, Except.bind, hD, pure, Except.pure, hoff]
    simp only [hci, hb, e1, e2, e3, e4, hg, isUnset, hasPoison, Bool.false_eq_true, ite_false,
      Bool.or_false]
    exact sim_put hr hsteps (svok_ptr _ _ _) _ _ _ _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_load {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {ty : Ty} {a : Opnd}
    {al : Option Nat}
    {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.load ty a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i as al' o
    split
    · exact wp_unsup
    · rename_i has
      refine wp_pure fun g => ?_
      unfold Eval.step
      have ha : fetch regs a = _ := ha
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at has
      simp only [hci]
      have hs : ((as != 0) && (as != 4)) = true := by simp [has.1, has.2]
      simp only [ha, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, pure, Except.pure,
        ite_true]
      exact ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl, rfl, hr, by simp only; omega⟩, rfl⟩
  · exact wp_unsup

include hc in
theorem sim_store {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {ty : Ty} {v a : Opnd}
    {al : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.store ty v a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr v fun sv huv hv => ?_)
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i as al' o
    split
    · exact wp_unsup
    · rename_i has
      refine wp_pure fun g => ?_
      unfold Eval.step
      have ha : fetch regs a = _ := ha
      obtain ⟨hu, -⟩ := svok_clean hv huv
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at has
      simp only [hci]
      have hs : ((as != 0) && (as != 4)) = true := by simp [has.1, has.2]
      simp only [ha, hu, address, Prog.shared, yprog, hs, ite_self, Bool.true_and,
        Bool.false_eq_true, ite_false, pure, Except.pure, ite_true]
      exact ⟨_, _, _, _, _, rfl, hv, rfl, ⟨rfl, rfl, rfl, hr, by simp only; omega⟩⟩
  · exact wp_unsup

theorem pm_mem (pm : Concrete.Priv) : { pm with mem := pm.mem } = pm := rfl

include hc in
theorem sim_ext {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {name : String} {rty : Ty}
    {args : Array Opnd} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.ext name rty args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_)
  obtain ⟨c1, -, c3, -⟩ := svs_clean hsvs hun
  have e1 : (args.map (fetch regs)).any isUnset = false := by
    rw [← Array.any_toList, Array.toList_map]; exact c1
  have e3 : (args.map (fetch regs)).any hasUndef = false := by
    rw [← Array.any_toList, Array.toList_map]; exact c3
  -- the concrete step when no argument is a pointer
  have hconc : svs.all notPtr = true → Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
      ⟨ctx, kfi, s.pc, regs, allocs, rdst, [], depth, steps, notes, pend⟩ pm () =
      match (Concrete.ops c.L c.ftz).call ctx name rty (args.map (fetch regs)) pm with
      | .ok (some v, m') =>
        .next ⟨ctx, kfi, s.pc + 1, regs.setIfInBounds dst v, allocs, rdst, [], depth,
          steps + 1, notes ||| (note ||| undefNote false), pend⟩ m' ()
      | .ok (none, m') => .next ⟨ctx, kfi, s.pc + 1, regs, allocs, rdst, [], depth, steps + 1,
          notes ||| undefNote false, pend⟩ m' ()
      | .error f => .stop (.fault f line)
          ⟨ctx, kfi, s.pc, regs, allocs, rdst, [], depth, steps + 1, notes, pend⟩ pm () := by
    intro hn
    have e2 : (args.map (fetch regs)).any (yprog p).shared = false := by
      rw [← Array.any_toList, Array.toList_map]; exact svs_noShared _ hsvs hun hn
    unfold Eval.step
    simp only [hci]
    simp only [e1, e2, e3, Bool.and_false, Bool.false_eq_true, ite_false]
    generalize (Concrete.ops c.L c.ftz).call ctx name rty (args.map (fetch regs)) pm = r
    rcases r with f | ⟨_ | v, m'⟩ <;> rfl
  have hA : args.map (fetch regs) = (svs.map (SV.toVal e.V)).toArray :=
    Array.toList_inj.mp (by rw [Array.toList_map, svs_vals hsvs hun])
  split
  · -- fma
    rename_i hfma
    split
    · rename_i k x k' y k'' z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨hk1, hk2⟩, hres⟩ := hk
      cases fkind_beq hk1
      cases fkind_beq hk2
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
      have hu : u64 (r.val e.V 64) = Opq.evalA (.fma k c.ftz) e.V x y z := u64_opq (v1 g)
      rw [hconc rfl, hA]
      simp only [List.map, SV.toVal, List.toArray]
      rw [IntObl.call_fma hfma (isFloatTy_eq hres)]
      exact sim_put hr hsteps (by show Val.flt k _ = Val.flt k (u64 (r.val e.V 64)); rw [hu]; rfl)
        _ _ _ _ _ _ _ _
    · exact wp_unsup
  · split
    · -- a no-op call
      rename_i hfma hnop
      refine wp_if_unsup fun hn => ?_
      have hn' : svs.all notPtr = true := hn
      refine wp_pure fun g => ?_
      rw [hconc hn', hA, c_nop hnop (by
        rw [Array.mapM_eq_mapM_toList, mapM_val_self pm e.V hn']; rfl)]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, hr, by simp only; omega⟩⟩
    · split
      · -- a funnel shift
        rename_i left hleft
        split
        · rename_i w x w' y w'' z
          refine wp_if_unsup fun hk => ?_
          simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
          obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
          obtain ⟨sfx, hsp⟩ := funnel_split hleft
          refine wp_bind (wp_bin e (by decide) fun sm s1 h1 v1 => wp_bind (wp_bin e (by decide)
            fun tt s2 h2 v2 => ?_))
          cases left
          all_goals
            simp only [ite_true, Bool.false_eq_true, ite_false] at hsp ⊢
            refine wp_bind (wp_bin e (by decide) fun hi s3 h3 v3 => wp_bind (wp_bin e (by decide)
              fun lo s4 h4 v4 => wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
              wp_pure fun g => ?_)))
            have G4 := g.mono h5
            have G3 := G4.mono h4
            have G2 := G3.mono h3
            have G1 := G2.mono h2
            have e1 : sm.val e.V w = (z.val e.V w).umod (BitVec.ofNat w w) := v1 G1
            have e2 : tt.val e.V w = BitVec.ofNat w w - sm.val e.V w := v2 G2
            have e5 : r.val e.V w = hi.val e.V w ||| lo.val e.V w := v5 g
            rw [hconc rfl, hA]
            simp only [List.map, SV.toVal, List.toArray]
          · rw [IntObl.call_fshr h0 hw hsp (isIntTy_eq hres)]
            have e3 : hi.val e.V w = x.val e.V w <<< tt.val e.V w := v3 G3
            have e4 : lo.val e.V w = y.val e.V w >>> sm.val e.V w := v4 G4
            have hrv : r.val e.V w = IntSpec.fshr (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
              rw [e5, e3, e4, e2, e1]; exact IntObl.fshr_nodes h0 _ _ _
            exact sim_put hr hsteps (by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv])
              _ _ _ _ _ _ _ _
          · rw [IntObl.call_fshl h0 hw hsp (isIntTy_eq hres)]
            have e3 : hi.val e.V w = x.val e.V w <<< sm.val e.V w := v3 G3
            have e4 : lo.val e.V w = y.val e.V w >>> tt.val e.V w := v4 G4
            have hrv : r.val e.V w = IntSpec.fshl (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
              rw [e5, e3, e4, e2, e1]; exact IntObl.fshl_nodes h0 _ _ _
            exact sim_put hr hsteps (by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv])
              _ _ _ _ _ _ _ _
        · exact wp_unsup
      · split
        · -- llvm.expect
          rename_i hexp
          split
          · rename_i w x w' y
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
            obtain ⟨⟨rfl, _h0, _hw⟩, hres⟩ := hk
            refine wp_pure fun _ => ?_
            rw [hconc rfl, hA]
            simp only [List.map, SV.toVal, List.toArray]
            rw [IntObl.call_expect hexp (isIntTy_eq hres)]
            refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
            show Val.int w _ = Val.int w (u64 (x.val e.V w))
            rfl
          · exact wp_unsup
        · split
          · -- air.clamp
            rename_i sg hcl
            split
            · rename_i w x w1 lo w2 hi
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
              obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
              have hcall := IntObl.call_clamp (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hcl
                (isIntTy_eq hres) (x.val e.V w) (lo.val e.V w) (hi.val e.V w)
              have hcl_eq : IntSpec.clamp sg (x.val e.V w) (lo.val e.V w) (hi.val e.V w) =
                  IntObl.minmax sg false (IntObl.minmax sg true (x.val e.V w) (lo.val e.V w))
                    (hi.val e.V w) := rfl
              rw [hcl_eq, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
              cases sg
              all_goals
                simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
                refine wp_bind (wp_cmp e (by decide) fun lt1 s1 h1 v1 =>
                  wp_bind (wp_ite e fun m1 s2 h2 v2 =>
                    wp_bind (wp_cmp e (by decide) fun lt2 s3 h3 v3 =>
                      wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure fun g => ?_))))
                have e4 := v4 g
                have e3 := v3 (g.mono h4)
                have e2 := v2 ((g.mono h4).mono h3)
                have e1 := v1 (((g.mono h4).mono h3).mono h2)
                simp only [Node.sem, setWidth1] at e1 e3
                rw [hconc rfl, hA]
                simp only [List.map, SV.toVal, List.toArray]
                rw [hcall]
                refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
                show Val.int w _ = Val.int w (u64 (r.val e.V w))
                rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                simp only [decide_true, Bool.true_and]
            · exact wp_unsup
          · split
            · -- air.max3 / air.min3
              rename_i sg mx hmm3
              split
              · rename_i w x w1 y w2 z
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_minmax3 (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmm3
                  (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
                have hm3 : (if mx then IntSpec.max3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w)
                    else IntSpec.min3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w)) =
                    IntObl.minmax sg mx (IntObl.minmax sg mx (x.val e.V w) (y.val e.V w))
                      (z.val e.V w) := by cases mx <;> rfl
                rw [hm3, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
                cases sg <;> cases mx
                all_goals
                  simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
                  refine wp_bind (wp_cmp e (by decide) fun lt1 s1 h1 v1 =>
                    wp_bind (wp_ite e fun m1 s2 h2 v2 =>
                      wp_bind (wp_cmp e (by decide) fun lt2 s3 h3 v3 =>
                        wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure fun g => ?_))))
                  have e4 := v4 g
                  have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3)
                  have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e3
                  rw [hconc rfl, hA]
                  simp only [List.map, SV.toVal, List.toArray]
                  rw [hcall]
                  refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                  simp only [decide_true, Bool.true_and]
              · exact wp_unsup
            · split
              · -- air.abs
                rename_i sg habs
                split
                · rename_i w x
                  refine wp_if_unsup fun hk => ?_
                  simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
                  obtain ⟨⟨h0, hw⟩, hres⟩ := hk
                  have hcall := IntObl.call_air_abs (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw habs
                    (isIntTy_eq hres) (x.val e.V w)
                  cases sg
                  · simp only [Bool.false_eq_true, ite_false]
                    refine wp_pure fun _ => ?_
                    rw [hconc rfl, hA]
                    simp only [List.map, SV.toVal, List.toArray]
                    rw [hcall]
                    refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
                    show Val.int w _ = Val.int w (u64 (x.val e.V w))
                    rfl
                  · simp only [ite_true]
                    rw [IntObl.airAbs_ite] at hcall
                    refine wp_bind (wp_cmp e (by decide) fun neg s1 h1 v1 =>
                      wp_bind (wp_bin e (by decide) fun nx s2 h2 v2 =>
                        wp_bind (wp_ite e fun r s3 h3 v3 => wp_pure fun g => ?_)))
                    have e3 := v3 g
                    have e2 := v2 (g.mono h3)
                    have e1 := v1 ((g.mono h3).mono h2)
                    simp only [Node.sem, setWidth1] at e1 e2
                    have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                    rw [hz] at e1 e2
                    rw [hconc rfl, hA]
                    simp only [List.map, SV.toVal, List.toArray]
                    rw [hcall]
                    refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    rw [e3, e2, e1, BitVec.getLsbD_ofBool]
                    simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
                · exact wp_unsup
              · split
                · -- air.abs_diff
                  rename_i sg had
                  split
                  · rename_i w x w' y
                    refine wp_if_unsup fun hk => ?_
                    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                    obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
                    have hcall := IntObl.call_abs_diff (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw had
                      (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
                    rw [IntObl.absDiff_ite] at hcall
                    cases sg
                    all_goals
                      simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
                      refine wp_bind (wp_cmp e (by decide) fun lt s1 h1 v1 =>
                        wp_bind (wp_bin e (by decide) fun d1 s2 h2 v2 =>
                          wp_bind (wp_bin e (by decide) fun d2 s3 h3 v3 =>
                            wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure fun g => ?_))))
                      have e4 := v4 g
                      have e3 := v3 (g.mono h4)
                      have e2 := v2 ((g.mono h4).mono h3)
                      have e1 := v1 (((g.mono h4).mono h3).mono h2)
                      simp only [Node.sem, setWidth1] at e1 e2 e3
                      rw [hconc rfl, hA]
                      simp only [List.map, SV.toVal, List.toArray]
                      rw [hcall]
                      refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
                      show Val.int w _ = Val.int w (u64 (r.val e.V w))
                      rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool]
                      simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
                  · exact wp_unsup
                · -- min/max
                  split
                  · rename_i sg mx w x w' y hmm
                    refine wp_if_unsup fun hk => ?_
                    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                    obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
                    have hcall := IntObl.call_minmax (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmm
                      (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
                    rw [IntObl.minmax_ite] at hcall
                    cases sg <;> cases mx
                    all_goals
                      simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
                      refine wp_bind (wp_cmp e (by decide) fun lt s1 h1 v1 => wp_bind (wp_ite e
                        fun r s2 h2 v2 => wp_pure fun g => ?_))
                      have e1 := v1 (g.mono h2)
                      have e2 := v2 g
                      simp only [Node.sem, setWidth1] at e1
                      rw [hconc rfl, hA]
                      simp only [List.map, SV.toVal, List.toArray]
                      rw [hcall]
                      refine sim_put hr hsteps ?_ _ _ _ _ _ _ _ _
                      show Val.int w _ = Val.int w (u64 (r.val e.V w))
                      rw [e2, e1, BitVec.getLsbD_ofBool]
                      simp only [decide_true, Bool.true_and]
                  · exact wp_unsup

theorem tho_jump {V : Nat → PBV} {kfi : Nat} {s : STh} {ss' : Array SV} {regs : Array Val}
    {steps : Nat} (hsteps : steps ≤ s.steps) (pc : Nat) (h : RegsOK V ss' regs) (ctx : ThreadCtx)
    (allocs : List Val) (rdst depth : Nat) (n : UInt8) (pend : Nat) :
    ThOK V kfi ⟨pc, ss', s.steps + 1⟩
      ⟨ctx, kfi, pc, regs, allocs, rdst, [], depth, steps + 1, n, pend⟩ :=
  ⟨rfl, rfl, rfl, h, by simp only; omega⟩

include hc in
theorem sim_br {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {ed : Edge} {dst line : Nat}
    {note : UInt8} (hins : c.code.getD s.pc default = ⟨.br ed, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_bind (wp_movesS e hr ed.moves fun ss' h' => wp_pure (wp_pure fun g => ?_)))
  unfold Eval.step
  simp only [hci]
  exact ⟨_, rfl, tho_jump hsteps _ h' _ _ _ _ _ _⟩

theorem imm_bit {V : Nat → PBV} (b : Nat) : (u64 ((Arg.imm b).val V 1) &&& 1 != 0) = decide (b % 2 = 1) := by
  rw [Symb.SymEval.u64_bit, lsb_imm]

include hc in
theorem sim_condbr {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {cnd : Opnd} {te fe : Edge}
    {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.condbr cnd te fe, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  have hcv' : ∀ x, sc = .int 1 x → fetch regs cnd = .int 1 (u64 (x.val e.V 1)) := by
    intro x hx; subst hx; exact hcv
  split
  · rename_i b
    have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun ss' h' => wp_pure (wp_pure fun g => ?_)))
    unfold Eval.step
    simp only [hci, hcb, imm_bit]
    by_cases hb : b % 2 = 1
    · simp only [hb, decide_true, ite_true] at h' ⊢
      exact ⟨_, rfl, tho_jump hsteps _ h' _ _ _ _ _ _⟩
    · simp only [hb, decide_false, ite_false] at h' ⊢
      exact ⟨_, rfl, tho_jump hsteps _ h' _ _ _ _ _ _⟩
  · rename_i x _
    have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun st ht' => wp_pure (wp_bind (wp_bind
      (wp_movesS e hr _ fun sf hf => wp_pure (wp_pure fun g => ?_))))))
    unfold Eval.step
    simp only [hci, hcb, Symb.SymEval.u64_bit]
    simp only [StepSim]
    cases (x.val e.V 1).getLsbD 0
    · exact ⟨_, rfl, tho_jump hsteps _ hf _ _ _ _ _ _⟩
    · exact ⟨_, rfl, tho_jump hsteps _ ht' _ _ _ _ _ _⟩
  · exact wp_unsup

include hc in
theorem sim_switch {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {cnd : Opnd} {dflt : Edge}
    {cs : Array (UInt64 × Edge)} {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.switch cnd dflt cs, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  split
  · rename_i w b
    have hcb : fetch regs cnd = _ := hcv
    refine wp_if_unsup fun hb => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hb, hw⟩ := hb
    refine wp_bind (wp_bind (wp_movesS e hr _ fun ss' h' => wp_pure (wp_pure fun g => ?_)))
    have hB : (u64 ((Arg.imm b).val e.V w)).toNat = b := by
      have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)]
    have hf : (fun x : UInt64 × Edge => x.1 == u64 ((Arg.imm b).val e.V w)) =
        (fun x => x.1.toNat == b) := by
      funext x
      by_cases h : x.1 = u64 ((Arg.imm b).val e.V w)
      · rw [h, hB]; simp
      · have h' : x.1.toNat ≠ b := fun h' => h (UInt64.toNat_inj.mp (h'.trans hB.symm))
        rw [show (x.1 == u64 ((Arg.imm b).val e.V w)) = false from beq_false_of_ne h,
          show (x.1.toNat == b) = false by simp [h']]
    unfold Eval.step
    simp only [hci, hcb, hf]
    exact ⟨_, rfl, tho_jump hsteps _ h' _ _ _ _ _ _⟩
  · exact wp_unsup

include hc in
theorem sim_ret {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {v : Option Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.ret v, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  simp only [hins]
  cases v with
  | none =>
    refine wp_pure fun g => ?_
    unfold Eval.step
    simp only [hci, Option.map_none, Option.any_none, Bool.false_eq_true, ite_false]
    exact ⟨_, _, _, rfl⟩
  | some o =>
    refine wp_bind (wp_discard (wp_fetch e hr o fun sv hu hv => ?_))
    refine wp_pure fun g => ?_
    obtain ⟨hu', -⟩ := svok_clean hv hu
    unfold Eval.step
    simp only [hci, Option.map_some, Option.any_some, hu', Bool.false_eq_true, ite_false]
    exact ⟨_, _, _, rfl⟩

omit hc in
theorem sim_fault {s : STh} {t : Thread} {f : Fault}
    {dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.fault f, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  unfold step
  simp only [hins]
  split
  · exact wp_unsup
  · exact wp_pure fun _ => trivial

include hc in
theorem sim_sync {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio dst line : Nat} {note : UInt8}
    (hins : c.code.getD s.pc default = ⟨.sync k rty args prio, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs rdst depth steps notes pend hr hsteps hci => ?_
  unfold step
  cases k with
  | barrier simd =>
    cases simd with
    | true => simp only [hins]; exact wp_unsup
    | false =>
      simp only [hins]
      refine wp_bind (wp_discard (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_))
      refine wp_pure fun g => ?_
      obtain ⟨c1, -⟩ := svs_clean hsvs hun
      have e1 : (args.map (fetch regs)).any isUnset = false := by
        rw [← Array.any_toList, Array.toList_map]; exact c1
      unfold Eval.step
      simp only [hci, e1, Bool.false_eq_true, ite_false]
      exact ⟨_, _, rfl, ⟨rfl, rfl, rfl, hr, by simp only; omega⟩⟩
  | _ => simp only [hins]; exact wp_unsup

include hc in
/-- One step, instruction by instruction. -/
theorem step_wp {s : STh} {t : Thread} (ht : ThOK e.V kfi s t) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) (kfi := kfi) e pm t) := by
  generalize hins : c.code.getD s.pc default = ins
  obtain ⟨op, dst, line, note⟩ := ins
  cases op with
  | ibin => exact sim_ibin hc e pm ht hins
  | fbin => exact sim_fbin hc e pm ht hins
  | fneg => exact sim_fneg hc e pm ht hins
  | icmp => exact sim_icmp hc e pm ht hins
  | fcmp => exact sim_fcmp hc e pm ht hins
  | freeze => exact sim_freeze hc e pm ht hins
  | select => exact sim_select hc e pm ht hins
  | cast => exact sim_cast hc e pm ht hins
  | gep => exact sim_gep hc e pm ht hins
  | load => exact sim_load hc e pm ht hins
  | store => exact sim_store hc e pm ht hins
  | ext => exact sim_ext hc e pm ht hins
  | sync => exact sim_sync hc e pm ht hins
  | br => exact sim_br hc e pm ht hins
  | condbr => exact sim_condbr hc e pm ht hins
  | switch => exact sim_switch hc e pm ht hins
  | ret => exact sim_ret hc e pm ht hins
  | fault => exact sim_fault e pm hins
  | _ => unfold step; simp only [hins]; exact wp_unsup

end Sim

/-- **One step.** -/
theorem step_sim {c : Code} {p : Eval.Prog} {kfi : Nat}
    (hc : c.code = (p.fns.getD kfi default).code)
    {s : STh} {ss ss' : SS} {o : SOut} (h : (step c s).run ss = .ok (o, ss'))
    {V : Nat → PBV} {m0 mf : Loc → UInt8} (hV : ss'.dag.Cons V m0 mf)
    (hob : ∀ x ∈ ss'.obls, holds V x.1)
    {t : Thread} (ht : ThOK V kfi s t) (pm : Concrete.Priv) :
    ss.dag.Sub ss'.dag ∧ (∀ x ∈ ss.obls, x ∈ ss'.obls) ∧
    StepSim V kfi pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook t pm ()) := by
  obtain ⟨hle, hq⟩ := step_wp hc ⟨V, m0, mf⟩ pm ht o ss' h
  exact ⟨hle.sub, hle.obl, hq ⟨hV, hob⟩⟩

end AIRLean.Prove
