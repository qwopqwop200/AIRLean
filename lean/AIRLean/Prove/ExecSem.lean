import AIRLean.Prove.DagSem
import AIRLean.Prove.FloatBounds
import AIRLean.Prove.ExecSemAux
import AIRLean.Symb.SymEvalProof
import AIRLean.Prove.GroupLink
import AIRLean.Prove.Exec
import AIRLean.Prove.IntObl
import AIRLean.Prove.PrivSem
import AIRLean.Sem.GroupEval

/-!
# Prove mode's symbolic step simulates the evaluator's

`ThOK V s t pm`: the symbolic thread `s` stands for the concrete thread `t` and private memory
`pm` under node values `V`: the same function and pc, registers that agree (`SVOK`: an integer
or float register is the node's value, a pointer the allocation and the node read as a signed
offset, `unset` any value), matching call frames and frame alloc lists, matching private
allocations (`PrivOK`), and no more steps. `step_sim`: when one symbolic step (`Prove.step`)
succeeds, the final DAG's values are consistent and every obligation holds, `Sem.Eval.step` with
the interpreter's primitives (`Concrete.ops`) on the shared-memory yielding program does what
the symbolic step says (`StepSim`).
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64)
open AIRLean.Sem.Group (Loc)

/-- A symbolic value and a concrete one under `V`. -/
def SVOK (V : Nat → PBV) : SV → Val → Prop
  | .int w a, x => x = .int w (u64 (a.val V w))
  | .flt k a, x => x = .flt k (u64 (a.val V k.bits))
  | .ptr as al off, x => x = .ptr as ⟨al, (off.val V 64).toInt⟩
  | .unset, _ => True

def RegsOK (V : Nat → PBV) (ss : Array SV) (vs : Array Val) : Prop :=
  ss.size = vs.size ∧ ∀ i (h1 : i < ss.size) (h2 : i < vs.size), SVOK V ss[i] vs[i]

/-- A symbolic call frame stands for a concrete call frame under `V`. -/
structure FrameOK (V : Nat → PBV) (sf : SFrame) (f : Frame) : Prop where
  fn : f.fn = sf.fn
  pc : f.pc = sf.pc
  regs : RegsOK V sf.regs f.regs
  allocs : AllocsOK sf.allocs f.allocs
  rdst : f.dst = sf.rdst

/-- Call stacks match frame by frame. -/
def StackOK (V : Nat → PBV) : List SFrame → List Frame → Prop
  | [], [] => True
  | sf :: sfs, f :: fs => FrameOK V sf f ∧ StackOK V sfs fs
  | _, _ => False

/-- Symbolic thread `s` stands for the concrete thread `t` and private memory `pm`. -/
structure ThOK (V : Nat → PBV) (s : STh) (t : Thread) (pm : Concrete.Priv) : Prop where
  fn : t.fn = s.fn
  pc : t.pc = s.pc
  regs : RegsOK V s.regs t.regs
  allocs : AllocsOK s.allocs t.allocs
  rdst : t.dst = s.rdst
  stack : StackOK V s.stack t.stack
  depth : t.depth = s.depth
  steps : t.steps ≤ s.steps
  priv : PrivOK V s.priv pm

/-- Auxiliary frame/stack/private-memory invariants carried through a single step. -/
structure ThAux (V : Nat → PBV) (s : STh) (allocs : List Val) (stack : List Frame)
    (pm : Concrete.Priv) : Prop where
  allocs : AllocsOK s.allocs allocs
  stack : StackOK V s.stack stack
  priv : PrivOK V s.priv pm

/-- Call name is none of the other yielding intrinsics in `GroupEval.callY`. -/
def notOtherCall (name : String) : Prop :=
  name.startsWith "llvm.lifetime" = false ∧
  name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
  name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
  name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
  name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
  name.startsWith "air.precise_sincos." = false

theorem notOtherCall_of_bool {name : String} (h : notOtherCallY name = true) :
    notOtherCall name := by
  unfold notOtherCallY at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- First switch arm whose condition holds under `V`, or `dflt`. -/
def switchTarget (V : Nat → PBV) : List (Arg × STh) → STh → STh
  | [], dflt => dflt
  | (c, th) :: rest, dflt => if (c.val V 1).getLsbD 0 then th else switchTarget V rest dflt

/-- The symbolic step's outcome and the concrete step's, under `V`. -/
def StepSim (V : Nat → PBV) (c : Code) (pm : Concrete.Priv) :
    SOut → Out Concrete.Priv Unit → Prop
  | .next s', out => (∃ t' pm', out = .next t' pm' () ∧ ThOK V s' t' pm') ∨
      (∃ t' name rty vs line, out = .stop (.call name rty vs line) t' pm () ∧
        (name.startsWith "llvm.lifetime" = true ∨
          ((name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true ∨
            name.startsWith "llvm.memset" = true) ∧ notOtherCall name ∧
            ∃ w, vs[2]? = some (.int w 0))) ∧
        ThOK V s' t' pm)
  | .branch x st sf, out => ∃ t', out = .next t' pm () ∧
      ThOK V (bif (x.val V 1).getLsbD 0 then st else sf) t' pm
  | .switch cs dflt, out => ∃ t', out = .next t' pm () ∧
      ThOK V (switchTarget V cs.toList dflt) t' pm
  | .load ty p dst s', out => ∃ t' ptr al line,
      out = .stop (.load ty ptr al line) t' pm () ∧ SVOK V p ptr ∧ ThOK V s' t' pm ∧
      t'.pending = dst
  | .store ty v p s', out => ∃ t' x ptr al line,
      out = .stop (.store ty x ptr al line) t' pm () ∧ SVOK V v x ∧ SVOK V p ptr ∧
      ThOK V s' t' pm
  | .pload ty p dst s', out => ∃ ptr, SVOK V p ptr ∧ PrivOK V s'.priv pm ∧
      ∀ v sv, (Concrete.ops c.L c.ftz).load pm ty ptr none = .ok v → SVOK V sv v →
        ∃ t', out = .next t' pm () ∧
          ThOK V { s' with regs := s'.regs.setIfInBounds dst sv } t' pm
  | .pstore ty v p s', out => ∃ x ptr, SVOK V v x ∧ SVOK V p ptr ∧ PrivOK V s'.priv pm ∧
      ∀ pm' sp', (Concrete.ops c.L c.ftz).store pm ty x ptr none = .ok pm' →
        PrivOK V sp' pm' →
        ∃ t', out = .next t' pm' () ∧ ThOK V { s' with priv := sp' } t' pm'
  | .memset v p n s', out =>
      0 < n ∧ n < 2 ^ 64 ∧
      match p with
      | .ptr 0 al off =>
        PrivOK V s'.priv pm ∧
        ∀ pm' sp',
          (∃ q, pm.loc ⟨al, (off.val V 64).toInt⟩ = .ok q ∧
            ∃ m', Concrete.memset pm.mem q (u64 (v.val V 8)).toUInt8 n = .ok m' ∧
              pm' = { pm with mem := m' }) →
          PrivOK V sp' pm' →
          ∃ t', out = .next t' pm' () ∧ ThOK V { s' with priv := sp' } t' pm'
      | .ptr as al off =>
        0 < as ∧ as ≤ 3 ∧
        ∃ t' name rty vs line w, out = .stop (.call name rty vs line) t' pm () ∧
          name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
          vs[0]? = some (.ptr as ⟨al, (off.val V 64).toInt⟩) ∧
          vs[1]? = some (.int 8 (u64 (v.val V 8))) ∧
          vs[2]? = some (.int w (UInt64.ofNat n)) ∧
          ThOK V s' t' pm
      | _ => False
  | .memcpy dp sp n s', out =>
      0 < n ∧ n < 2 ^ 64 ∧
      match dp, sp with
      | .ptr 0 alD offD, .ptr 0 alS offS =>
        PrivOK V s'.priv pm ∧
        ∀ pm' sp',
          (∃ qD qS, pm.loc ⟨alD, (offD.val V 64).toInt⟩ = .ok qD ∧
            pm.loc ⟨alS, (offS.val V 64).toInt⟩ = .ok qS ∧
            ∃ m', Concrete.memcpy pm.mem qD qS n = .ok m' ∧
              pm' = { pm with mem := m' }) →
          PrivOK V sp' pm' →
          ∃ t', out = .next t' pm' () ∧ ThOK V { s' with priv := sp' } t' pm'
      | .ptr asD alD offD, .ptr asS alS offS =>
        asD ≤ 3 ∧ asS ≤ 3 ∧ (0 < asD ∨ 0 < asS) ∧
        ((asD == 0) != (asS == 0) → (c.L.info (.int 8)).toOption.map (·.alloc) = some 1) ∧
        ∃ t' name rty vs line w, out = .stop (.call name rty vs line) t' pm () ∧
          (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
          name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
          vs[0]? = some (.ptr asD ⟨alD, (offD.val V 64).toInt⟩) ∧
          vs[1]? = some (.ptr asS ⟨alS, (offS.val V 64).toInt⟩) ∧
          vs[2]? = some (.int w (UInt64.ofNat n)) ∧
          ThOK V s' t' pm
      | _, _ => False
  | .barrier prio line s', out => ∃ t' args,
      out = .stop (.barrier false args prio line) t' pm () ∧ ThOK V s' t' pm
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
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hb
      show _ = _
      rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; simp
    · cases h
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

theorem wp_mapM_fetchS {ss : Array SV} {vs : Array Val} (hr : RegsOK e.V ss vs) :
    ∀ (l : List Opnd) {s : SS} {Q : List SV → SS → Prop},
    (∀ svs, SVsOK e.V svs (l.map (Eval.fetch vs)) → Q svs s) →
    Wp (l.mapM (fetchS ss)) s Q := by
  intro l
  induction l with
  | nil => intro s Q k; exact wp_pure (k [] trivial)
  | cons o l ih =>
    intro s Q k
    simp only [List.mapM_cons]
    exact wp_bind (wp_fetchS e hr o fun sv hsv => wp_bind (ih fun svs h1 =>
      wp_pure (k (sv :: svs) ⟨hsv, h1⟩)))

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
    SVOK V (.flt k a) (.flt k (u64 (a.val V k.bits))) := rfl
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
  | .flt k a => .flt k (u64 (a.val V k.bits))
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

theorem sim_put {V : Nat → PBV} {c : Code} {pm : Concrete.Priv} {s : STh} {regs : Array Val}
    (hr : RegsOK V s.regs regs) {steps : Nat} (hsteps : steps ≤ s.steps)
    {allocs : List Val} {stack : List Frame} (haux : ThAux V s allocs stack pm)
    {sv : SV} {v : Val} (hv : SVOK V sv v) (d : Nat) (ctx : ThreadCtx) (n : UInt8)
    (pend : Nat) (u : Unit) :
    StepSim V c pm
      (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds d sv, steps := s.steps + 1 })
      (.next ⟨ctx, s.fn, s.pc + 1, regs.setIfInBounds d v, allocs, s.rdst, stack, s.depth,
        steps + 1, n, pend⟩ pm u) :=
  Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr.set hv d, haux.allocs, rfl, haux.stack, rfl,
    by simp only; omega, haux.priv⟩⟩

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
variable {c : Code} {p : Eval.Prog}
  (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
  (e : SEnv) (pm : Concrete.Priv)

/-- What a step must satisfy. -/
def Post (t : Thread) (o : SOut) (s' : SS) : Prop :=
  Good e s' → StepSim e.V c pm o
    (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook t pm ())

include hc in
/-- The concrete thread's fields, from `ThOK`. -/
theorem sim_of {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ins : PI}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ins) {ss : SS}
    (H : ∀ ctx regs allocs stack steps notes pend, RegsOK e.V s.regs regs → steps ≤ s.steps →
      ThAux e.V s allocs stack pm →
      ((yprog p).fns.getD s.fn default).code.getD s.pc default = ins →
      Wp (step c s) ss (Post (c := c) (p := p) e pm
        ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩)) :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  obtain ⟨hfn, hpc, hr, hall, hrd, hst, hdp, hsteps, hpr⟩ := ht
  simp only at hfn hpc hr hall hrd hst hdp hsteps hpr
  subst hfn hpc hrd hdp
  exact H _ _ _ _ _ _ _ hr hsteps ⟨hall, hst, hpr⟩
    (by rw [show (yprog p).fns = p.fns from rfl, ← hc.1, hins])

theorem wp_ptrAddr {al : Nat} {off : Arg} {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ a s', SLe s s' →
      (Good e s' → Ptr.toAddr? ⟨al, (off.val e.V 64).toInt⟩ = some (u64 (a.val e.V 64))) → Q a s') :
    Wp (ptrAddr al off) s Q := by
  intro a s' h
  obtain ⟨hsub, hobl, haddr⟩ := ptrAddr_ok (m0 := e.m0) h
  exact ⟨⟨hsub, hobl⟩, k a s' ⟨hsub, hobl⟩ fun g => haddr e.V e.mf g.1 g.2⟩

theorem fkind_bits_le (k : FKind) : k.bits ≤ 64 := by cases k <;> decide

theorem u64_opq {r : BitVec 64} {E : UInt64} (h : r.toNat = E.toNat % 2 ^ 64) : u64 r = E := by
  apply UInt64.toNat_inj.mp
  simp only [Int.u64, UInt64.toNat_ofNat', h, Nat.mod_eq_of_lt E.toNat_lt]

theorem u64_bool {r : BitVec 1} {b : Bool} (h : r.toNat = (if b then (1 : UInt64) else 0).toNat % 2 ^ 1) :
    u64 r = if b then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  cases b <;> simp_all [Int.u64]

include hc in
theorem sim_ibin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ibin op fl lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
      exact sim_put hr hsteps haux (svok_int _ _) _ _ _ _ _
    · exact wp_bind wp_unsup
  · exact wp_unsup

include hc in
theorem sim_icmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : ICmp}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.icmp pr lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
      exact sim_put hr hsteps haux (svok_int _ _) _ _ _ _ _
    · exact wp_bind wp_unsup
  · rename_i as1 al1 o1 as2 al2 o2
    refine wp_bind (wp_ptrAddr e fun a1 s1 h1 v1 => ?_)
    refine wp_bind (wp_ptrAddr e fun a2 s2 h2 v2 => ?_)
    refine wp_bind (wp_icmpN e fun r s3 h3 v3 => wp_pure fun g => ?_)
    have ha : fetch regs a = _ := ha
    have hb : fetch regs b = _ := hb
    have hpc : Concrete.pcmp pr (.ptr as1 ⟨al1, (o1.val e.V 64).toInt⟩)
        (.ptr as2 ⟨al2, (o2.val e.V 64).toInt⟩) = .ok (.int 1 (u64 (r.val e.V 1))) := by
      rw [pcmp_of_toAddr (v1 ((g.mono h3).mono h2)) (v2 (g.mono h3))]
      have hcmp := v3 g
      have hc64 := (Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane 64
        (a1.val e.V 64) (a2.val e.V 64) (by decide) (by decide)
      rw [← hcmp] at hc64
      have hval : Int.V.ofBool (Int.icmp pr 64 (u64 (a1.val e.V 64)) (u64 (a2.val e.V 64))) =
          Val.int 1 (u64 (r.val e.V 1)) := by
        simpa [Concrete.ops, Concrete.icmp, Concrete.okW, pure, Except.pure] using hc64
      rw [hval]
    unfold Eval.step
    simp only [hci, ha, hb, isUnset, hasUndef, undefNote, lift2, icmpLane, choose,
      Bool.false_eq_true, Bool.or_false, ite_false]
    change StepSim e.V c pm _ (match Concrete.pcmp pr (.ptr as1 ⟨al1, (o1.val e.V 64).toInt⟩)
        (.ptr as2 ⟨al2, (o2.val e.V 64).toInt⟩) with
      | .ok v => .next ⟨ctx, s.fn, s.pc + 1, regs.setIfInBounds dst v, allocs, s.rdst, stack,
          s.depth, steps + 1, notes ||| (0 ||| note), pend⟩ pm ()
      | .error f => .stop (.fault f line) ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack,
          s.depth, steps + 1, notes, pend⟩ pm ())
    rw [hpc]
    exact sim_put hr hsteps haux (svok_int _ _) _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_fbin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fbin op fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
            .ok (.flt k (u64 (r.val e.V k.bits))) := by
          rw [ha, hb]
          change Concrete.fbin c.ftz op k _ _ = _
          simp only [Concrete.fbin, hf, hk, ite_true]
          have hk' := Bool.and_eq_true _ _ |>.mp hk
          cases fkind_beq hk'.1
          cases fkind_beq hk'.2
          have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fbin f k c.ftz) e.V x y (.imm 0) :=
            u64_opq_eq (o := .fbin f k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
          rw [hu]; rfl
        simp only [hci, ha, hb] at hfb ⊢
        simp only [hfb]
        exact sim_put hr hsteps haux (svok_flt _ _) _ _ _ _ _
      · exact wp_bind wp_unsup
    · exact wp_unsup
  · exact wp_unsup

include hc in
theorem sim_fneg {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {fl : Flags}
    {k : FKind} {a : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fneg fl k a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i k1 x
    refine wp_if_unsup fun hk => ?_
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hv : (Concrete.ops c.L c.ftz).fneg fl k (.flt k (u64 (x.val e.V k.bits))) =
        .ok (.flt k (u64 (r.val e.V k.bits))) := by
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fneg k) e.V x (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fneg k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, isUnset, lift1, choose, Bool.false_eq_true, ite_false, hv]
    exact sim_put hr hsteps haux (svok_flt _ _) _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_fcmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : FCmp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fcmp pr fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  split
  · rename_i k1 x k2 y
    refine wp_if_unsup fun hk => ?_
    simp only [Bool.and_eq_true] at hk
    cases fkind_beq hk.1
    cases fkind_beq hk.2
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hb : fetch regs b = _ := hb
    have hv : (Concrete.ops c.L c.ftz).fcmp pr fl k (.flt k (u64 (x.val e.V k.bits)))
        (.flt k (u64 (y.val e.V k.bits))) = .ok (.int 1 (u64 (r.val e.V 1))) := by
      have hu : u64 (r.val e.V 1) = if Float.fcmp pr k c.ftz (u64 (x.val e.V k.bits))
          (u64 (y.val e.V k.bits)) then 1 else 0 := u64_bool (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, hb, isUnset, Bool.false_eq_true, ite_false, Bool.or_false, lift2,
      fcmpLane, choose, hv]
    exact sim_put hr hsteps haux (svok_int _ _) _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_freeze {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {dst line : Nat}
    {note : UInt8} (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.freeze a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
    exact sim_put hr hsteps haux (svok_int _ _) _ _ _ _ _
  | flt k x =>
    cases ha; simp only [isUnset, freezeVal, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps haux (svok_flt _ _) _ _ _ _ _
  | ptr as al x =>
    cases ha; simp only [isUnset, freezeVal, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps haux (svok_ptr _ _ _) _ _ _ _ _

theorem lsb_imm (V : Nat → PBV) (v : Nat) : ((Arg.imm v).val V 1).getLsbD 0 = decide (v % 2 = 1) := by
  show (BitVec.ofNat 1 v).getLsbD 0 = _
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

include hc in
theorem sim_select {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd a b : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.select cnd a b pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
      Post (c := c) (p := p) e pm
        ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩
        (.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst sv, steps := s.steps + 1 }) s' := by
    intro sv s' hsv g
    unfold Eval.step
    have hsel : selectVal (fetch regs cnd) (fetch regs a) (fetch regs b) pz =
        .ok (bif (x.val e.V 1).getLsbD 0 then fetch regs a else fetch regs b) := by
      rw [hcv]; simp only [selectVal, Symb.SymEval.u64_bit]
      cases (x.val e.V 1).getLsbD 0 <;> rfl
    have hu : isUnset (fetch regs cnd) = false := by rw [hcv]; rfl
    simp only [hci, hu, hsel, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps haux (hsv g) _ _ _ _ _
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
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun g => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨hk, rfl⟩ := hw
        have hk : k0 = k' := by revert hk; cases k0 <;> cases k' <;> decide
        subst hk
        have hx : v = _ := hx
        subst hx
        refine ⟨_, ?_, svok_int _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        rw [bitcast_fi]
        congr 2
        apply UInt64.toNat_inj.mp
        have hk64 : k0.bits ≤ 64 := by cases k0 <;> decide
        have hlt : (y.val e.V k0.bits).toNat < 2 ^ k0.bits := BitVec.isLt _
        have hlt64 : 2 ^ k0.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
        simp only [Int.u64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64)]
      · rename_i w y w0 k'
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun g => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hx : v = _ := hx
        subst hx
        refine ⟨_, ?_, svok_flt _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        have hb : (u64 (y.val e.V k'.bits)).toNat < 2 ^ k'.bits := by
          simp only [Int.u64, UInt64.toNat_ofNat']
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
        rw [bitcast_if _ _ _ hb]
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
    refine wp_if_unsup fun hk => ?_
    cases fkind_beq hk
    simp only [show (CastOp.fpext == CastOp.fpext) = true from rfl, ite_true]
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx
    subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fpext k1 ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fpext k1 ko cd.ftz) (fkind_bits_le ko) (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) (v1 g)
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
    refine wp_if_unsup fun hk => ?_
    cases fkind_beq hk
    simp only [show (CastOp.fptrunc == CastOp.fpext) = false from rfl, Bool.false_eq_true, ite_false]
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ⟨_, ?_, svok_flt _ _⟩))
    have hx : v = _ := hx
    subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fptrunc k1 ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fptrunc k1 ko cd.ftz) (fkind_bits_le ko) (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) (v1 g)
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
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.itof (CastOp.sitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .itof (CastOp.sitofp == CastOp.sitofp) w0 ko) (fkind_bits_le ko) hw hw hw (v1 g)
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
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.itof (CastOp.uitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .itof (CastOp.uitofp == CastOp.sitofp) w0 ko) (fkind_bits_le ko) hw hw hw (v1 g)
    simp only [castVal, laneOf, lift1, choose]
    rw [hu]
    simp only [Concrete.ops, AIRLean.Sem.Concrete.fcast, Concrete.okW, h0, hw, decide_true,
      Bool.and_self, ite_true]
    rfl
  case fptosi =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i w
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
    obtain ⟨hk, h0, hw⟩ := hw
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun ok s1 h1 v1 =>
      wp_bind (wp_oblige e fun s2 h2 v2 =>
        wp_bind (wp_opq e fun r s3 h3 v3 =>
          wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ⟨_, ?_, svok_int _ _⟩))))
    have hx : v = _ := hx
    subst hx
    have hok1 := v1 (g.mono (h2.trans h3))
    have hok2 : (ok.val e.V 1).getLsbD 0 = true := v2 (g.mono h3)
    have hok_nat : (ok.val e.V 1).toNat = 1 := by
      have hlt := (ok.val e.V 1).isLt
      cases hn : (ok.val e.V 1).toNat with
      | zero => simp [BitVec.getLsbD, hn] at hok2
      | succ m => omega
    simp only [Opq.width, show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hok1
    rw [hok_nat] at hok1
    have hisSome : (Float.fptoi true w k1 (u64 (y.val e.V k1.bits))).isSome = true := by
      cases hs : (Float.fptoi true w k1 (u64 (y.val e.V k1.bits))).isSome
      · simp only [Int.u64] at hs
        simp [Opq.evalA, Opq.eval, Opq.argWidth, hs] at hok1
      · rfl
    obtain ⟨res, hres⟩ : ∃ res, Float.fptoi true w k1 (u64 (y.val e.V k1.bits)) = some res :=
      Option.isSome_iff_exists.mp hisSome
    have hv3 := v3 g
    simp only [show (CastOp.fptosi == CastOp.fptosi) = true from rfl] at hv3
    have hu : u64 (r.val e.V w) = Opq.evalA (.ftoi true w k1) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .ftoi true w k1) hw (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) hv3
    simp only [castVal, laneOf, lift1, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
      h0, hw, decide_true, Bool.and_self, ite_true, hres, Option.elim]
    rw [hu]
    simp only [Opq.evalA, Opq.eval, Opq.argWidth]
    change pure (Val.int w res) = Except.ok (Val.int w ((Float.fptoi true w k1 (u64 (y.val e.V k1.bits))).getD 0))
    rw [hres]; rfl
  case fptoui =>
    split
    case h_2 => exact wp_unsup
    rename_i k1 y
    split
    case h_2 => exact wp_unsup
    rename_i kk
    split
    case h_2 => exact wp_unsup
    rename_i w
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
    obtain ⟨hk, h0, hw⟩ := hw
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun ok s1 h1 v1 =>
      wp_bind (wp_oblige e fun s2 h2 v2 =>
        wp_bind (wp_opq e fun r s3 h3 v3 =>
          wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ⟨_, ?_, svok_int _ _⟩))))
    have hx : v = _ := hx
    subst hx
    have hok1 := v1 (g.mono (h2.trans h3))
    have hok2 : (ok.val e.V 1).getLsbD 0 = true := v2 (g.mono h3)
    have hok_nat : (ok.val e.V 1).toNat = 1 := by
      have hlt := (ok.val e.V 1).isLt
      cases hn : (ok.val e.V 1).toNat with
      | zero => simp [BitVec.getLsbD, hn] at hok2
      | succ m => omega
    simp only [Opq.width, show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hok1
    rw [hok_nat] at hok1
    have hisSome : (Float.fptoi false w k1 (u64 (y.val e.V k1.bits))).isSome = true := by
      cases hs : (Float.fptoi false w k1 (u64 (y.val e.V k1.bits))).isSome
      · simp only [Int.u64] at hs
        simp [Opq.evalA, Opq.eval, Opq.argWidth, hs] at hok1
      · rfl
    obtain ⟨res, hres⟩ : ∃ res, Float.fptoi false w k1 (u64 (y.val e.V k1.bits)) = some res :=
      Option.isSome_iff_exists.mp hisSome
    have hv3 := v3 g
    simp only [show (CastOp.fptoui == CastOp.fptosi) = false from rfl] at hv3
    have hu : u64 (r.val e.V w) = Opq.evalA (.ftoi false w k1) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .ftoi false w k1) hw (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) hv3
    simp only [castVal, laneOf, lift1, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
      h0, hw, decide_true, Bool.and_self, ite_true, hres, Option.elim]
    rw [hu]
    simp only [Opq.evalA, Opq.eval, Opq.argWidth]
    change pure (Val.int w res) = Except.ok (Val.int w ((Float.fptoi false w k1 (u64 (y.val e.V k1.bits))).getD 0))
    rw [hres]; rfl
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
theorem sim_cast {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : CastOp} {fl : Flags}
    {src dt : Ty} {a : Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.cast op fl src dt a pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_castS e ha hua fl pz fun sv s1 h1 v1 g => ?_
  obtain ⟨v', hv, hsv⟩ := v1 g
  obtain ⟨hu, hud, -⟩ := svok_clean ha hua
  unfold Eval.step
  simp only [hci, hu, hud, hv, Bool.false_eq_true, ite_false]
  exact sim_put hr hsteps haux hsv _ _ _ _ _

theorem ptr_add_toInt {O D : BitVec 64} {Dz : Int} (hd : D = BitVec.ofInt 64 Dz)
    (h : O.signExtend 65 + D.signExtend 65 = (O + D).signExtend 65) :
    (O + D).toInt = O.toInt + Concrete.wrap64 Dz := by
  rw [sadd_exact O D h, wrap64_eq, hd]

include hc in
theorem sim_gep {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {src : Ty} {fl : Flags}
    {base : Opnd} {idx : Array Opnd} {pz : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.gep src fl base idx pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
    exact sim_put hr hsteps haux (svok_ptr _ _ _) _ _ _ _ _
  · exact wp_unsup

include hc in
theorem sim_load {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {a : Opnd}
    {al : Option Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.load ty a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i as al' o
    split
    · exact wp_unsup
    · rename_i has4
      split
      · rename_i has0
        have has0' : as = 0 := by simpa using has0
        subst has0'
        refine wp_if_unsup fun hnsa => ?_
        have hnsa' : p.sharedAlloc al' = false := by
          rw [← hc.2.2]; simpa using hnsa
        refine wp_pure fun g => ?_
        have ha : fetch regs a = _ := ha
        refine ⟨.ptr 0 ⟨al', (o.val e.V 64).toInt⟩, rfl, haux.priv, fun v sv hld hsv => ?_⟩
        unfold Eval.step
        have hld' : (Concrete.ops c.L c.ftz).load pm ty (.ptr 0 ⟨al', (o.val e.V 64).toInt⟩) al = .ok v := hld
        simp only [hci]
        simp only [ha, address, pure, Except.pure, Prog.shared, yprog, hnsa', bne_self_eq_false,
          Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hld']
        exact ⟨_, rfl, ⟨rfl, rfl, hr.set hsv dst, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, haux.priv⟩⟩
      · rename_i has0
        have has0' : as ≠ 0 := by simpa using has0
        have has4' : as ≠ 4 := by simpa using has4
        refine wp_pure fun g => ?_
        unfold Eval.step
        have ha : fetch regs a = _ := ha
        simp only [hci]
        have hs : ((as != 0) && (as != 4)) = true := by simp [has0', has4']
        simp only [ha, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, Bool.true_or,
          pure, Except.pure, ite_true]
        exact ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, haux.priv⟩, rfl⟩
  · exact wp_unsup

include hc in
theorem sim_store {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {v a : Opnd}
    {al : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.store ty v a al, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_fetch e hr v fun sv huv hv => ?_)
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  split
  · rename_i as al' o
    split
    · exact wp_unsup
    · rename_i has4
      split
      · rename_i has0
        have has0' : as = 0 := by simpa using has0
        subst has0'
        refine wp_if_unsup fun hnsa => ?_
        have hnsa' : p.sharedAlloc al' = false := by
          rw [← hc.2.2]; simpa using hnsa
        refine wp_pure fun g => ?_
        have ha : fetch regs a = _ := ha
        obtain ⟨hu, -⟩ := svok_clean hv huv
        refine ⟨fetch regs v, .ptr 0 ⟨al', (o.val e.V 64).toInt⟩, hv, rfl, haux.priv, fun pm' sp' hst hpr => ?_⟩
        unfold Eval.step
        have hst' : (Concrete.ops c.L c.ftz).store pm ty (fetch regs v) (.ptr 0 ⟨al', (o.val e.V 64).toInt⟩) al = .ok pm' := hst
        simp only [hci]
        simp only [ha, hu, address, pure, Except.pure, Prog.shared, yprog, hnsa', bne_self_eq_false,
          Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, hst']
        exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, hpr⟩⟩
      · rename_i has0
        have has0' : as ≠ 0 := by simpa using has0
        have has4' : as ≠ 4 := by simpa using has4
        refine wp_pure fun g => ?_
        unfold Eval.step
        have ha : fetch regs a = _ := ha
        obtain ⟨hu, -⟩ := svok_clean hv huv
        simp only [hci]
        have hs : ((as != 0) && (as != 4)) = true := by simp [has0', has4']
        simp only [ha, hu, address, Prog.shared, yprog, hs, ite_self, Bool.true_and, Bool.true_or,
          Bool.false_eq_true, ite_false, pure, Except.pure, ite_true]
        exact ⟨_, _, _, _, _, rfl, hv, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
          by simp only; omega, haux.priv⟩⟩
  · exact wp_unsup

include hc in
theorem sim_alloca {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ty : Ty} {cnt : Option Opnd}
    {algn : Option Nat} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.alloca ty cnt algn, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  have hfinish : ∀ (n : Nat) (hEval : Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
      ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm () =
      match (Concrete.ops c.L c.ftz).alloca pm ty n algn with
      | .ok (m', ptr) => .next ⟨ctx, s.fn, s.pc + 1, regs.setIfInBounds dst ptr,
          ptr :: allocs, s.rdst, stack, s.depth, steps + 1, notes, pend⟩ m' ()
      | .error f => .stop (.fault f line) ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack,
          s.depth, steps + 1, notes, pend⟩ pm ()) {ss1 : SS},
      Wp (match c.L.info ty with
          | .ok info => do
            unless s.priv.allocs.size < Concrete.privMax do unsup "too many allocas in a thread"
            let (priv', al) := s.priv.alloc (info.alloc * n)
            pure (.next { s with
              pc := s.pc + 1, regs := s.regs.setIfInBounds dst (.ptr 0 al (.imm 0)),
              allocs := al :: s.allocs, steps := s.steps + 1, priv := priv' })
          | _ => unsup "alloca layout") ss1
        (Post (c := c) (p := p) e pm
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
    intro n hEval ss1
    split
    · rename_i info hi
      refine wp_if_unsupP fun hmax => wp_pure fun _ => ?_
      obtain ⟨hall, hpr⟩ := priv_alloc_ok (ftz := c.ftz) (al := algn) haux.priv hi hmax
      rw [hEval, hall]
      have hsv : SVOK e.V (.ptr 0 (s.priv.alloc (info.alloc * n)).2 (.imm 0))
          (.ptr 0 ⟨(s.priv.alloc (info.alloc * n)).2, 0⟩) := by
        show Val.ptr 0 _ = Val.ptr 0 _; congr 2
      exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr.set hsv dst, ⟨rfl, haux.allocs⟩, rfl,
        haux.stack, rfl, by simp only; omega, hpr⟩⟩
    · exact wp_unsup
  cases cnt with
  | none =>
    refine wp_bind (wp_pure ?_)
    exact hfinish 1 (by
      unfold Eval.step
      simp only [hci, pure, Except.pure]
      generalize (Concrete.ops c.L c.ftz).alloca pm ty 1 algn = r
      rcases r with f | ⟨m', ptr⟩ <;> rfl)
  | some o =>
    refine wp_bind (wp_fetch e hr o fun sv hu hv => ?_)
    split
    · rename_i w k
      split
      · rename_i hk
        refine wp_bind (wp_pure ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        have hv : fetch regs o = .int w (u64 ((Arg.imm k).val e.V w)) := hv
        have hk64 : (u64 ((Arg.imm k).val e.V w)).toNat = k := by
          have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk.2
          simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt (by omega)]
        exact hfinish k (by
          unfold Eval.step
          simp only [hci, hv, hk64, pure, Except.pure]
          generalize (Concrete.ops c.L c.ftz).alloca pm ty k algn = r
          rcases r with f | ⟨m', ptr⟩ <;> rfl)
      · exact wp_bind wp_unsup
    · exact wp_bind wp_unsup

private theorem regsOK_replicate (V : Nat → PBV) (n : Nat) :
    RegsOK V (Array.replicate n .unset) (Array.replicate n unset) :=
  ⟨by simp, fun i h1 _ => by simp only [Array.getElem_replicate]; trivial⟩

private theorem svs_getD_ok {V : Nat → PBV} :
    ∀ {svs : List SV} {vs : List Val} (_ : SVsOK V svs vs) (i : Nat),
    i < vs.length → SVOK V (svs.getD i .unset) vs[i]!
  | [], [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | sv :: _, v :: _, h, 0, _ => h.1
  | _ :: _, _ :: _, h, i + 1, hi => svs_getD_ok h.2 i (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

private theorem call_fregs_ok {V : Nat → PBV} {regs : Array Val} {args : Array Opnd} {avs : List SV}
    (havs : SVsOK V avs (args.toList.map (Eval.fetch regs)))
    (l : List Nat) (hl : ∀ i ∈ l, i < args.size)
    {ss : Array SV} {vs : Array Val} (h0 : RegsOK V ss vs) :
    RegsOK V
      (l.foldl (fun r i => r.setIfInBounds (i + 1) (avs.getD i .unset)) ss)
      (l.foldl (fun r i => r.setIfInBounds (i + 1) (Eval.fetch regs args[i]!)) vs) := by
  induction l generalizing ss vs with
  | nil => exact h0
  | cons i l ih =>
    simp only [List.foldl_cons]
    refine ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (h0.set ?_ (i + 1))
    have hi : i < args.size := hl i (List.mem_cons_self ..)
    have h1 := svs_getD_ok havs i (by simp [hi])
    have h2 : (args.toList.map (Eval.fetch regs))[i]! = Eval.fetch regs args[i]! := by
      rw [getElem!_pos _ i (by simp [hi]), List.getElem_map, getElem!_pos _ i hi]
      rfl
    rwa [h2] at h1

include hc in
theorem sim_call {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {g : Nat} {args : Array Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.call g args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_if_unsupP fun hdep => ?_
  refine wp_bind (wp_mapM_fetchS e hr args.toList fun avs havs => wp_pure fun _ => ?_)
  have hlen : avs.length = args.size := by
    rw [havs.length, List.length_map, Array.length_toList]
  have hnotge : ¬ s.depth ≥ (yprog p).maxDepth := by
    show ¬ s.depth ≥ p.maxDepth; rw [← hc.2.1]; omega
  have hcallee : (c.fns.getD g default).nregs = ((yprog p).fns.getD g default).nregs := by
    show (c.fns.getD g default).nregs = (p.fns.getD g default).nregs; rw [hc.1]
  unfold Eval.step
  simp only [hci, hnotge, ↓reduceIte]
  refine Or.inl ⟨_, _, rfl, ⟨rfl, rfl, ?_, trivial, rfl, ⟨⟨rfl, rfl, hr, haux.allocs, rfl⟩, haux.stack⟩,
    rfl, by simp only; omega, haux.priv⟩⟩
  rw [hlen, hcallee]
  exact call_fregs_ok havs (List.range args.size) (fun i hi => List.mem_range.mp hi)
    (regsOK_replicate e.V _)

theorem wp_clampToWidth (e : SEnv) {vw w2 : Nat} (hw2 : 0 < w2) (hlt : w2 < vw) (ds : Bool)
    (v : Arg) {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' →
      r.val e.V w2 = BitVec.ofInt w2 (max (if ds then -(2 ^ (w2 - 1) : Int) else 0)
        (min (if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1) (v.val e.V vw).toInt))) → Q r s') :
    Wp (clampToWidth vw w2 ds v) s Q := by
  unfold clampToWidth
  refine wp_bind (wp_cmp e (by decide) fun ltLo s1 h1 v1 =>
    wp_bind (wp_ite e fun c1 s2 h2 v2 =>
      wp_bind (wp_cmp e (by decide) fun gtHi s3 h3 v3 =>
        wp_bind (wp_ite e fun c2 s4 h4 v4 =>
          wp_extract e fun r s5 h5 v5 => k r s5 (h1.trans (h2.trans (h3.trans (h4.trans h5)))) fun g => ?_))))
  have g4 := g.mono h5
  have g3 := g4.mono h4
  have g2 := g3.mono h3
  have g1 := g2.mono h2
  have e5 := v5 g
  have e4 := v4 g4
  have e3 := v3 g3
  have e2 := v2 g2
  have e1 := v1 g1
  simp only [Node.sem, setWidth1] at e1 e3
  rw [e5, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt), e4, e3, e2, e1,
    BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
  exact IntObl.clampBits_eq hw2 hlt ds (v.val e.V vw)

theorem isLifetime_split {name : String} (h : isLifetime name = true) :
    name.startsWith "llvm.lifetime" = true ∧ ∃ dir rest, name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest := by
  unfold isLifetime at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i dir rest heq; exact ⟨dir, rest, heq⟩
  · cases h2

theorem c_lifetime_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {w as : Nat} {sz : UInt64} {off : Int}
    (h : isLifetime name = true) (has : as = 0 ∨ as = 4) :
    (Concrete.ops L ftz).call ctx name rty #[.int w sz, .ptr as ⟨0, off⟩] pm = .ok (none, pm) := by
  obtain ⟨_, dir, rest, hsp⟩ := isLifetime_split h
  have hval : (#[Val.int w sz, Val.ptr as ⟨0, off⟩]).mapM pm.val =
      .ok #[.int w sz, Val.ptr 0 ⟨0, off⟩] := by
    have hp : pm.val (.ptr as ⟨0, off⟩) = .ok (.ptr 0 ⟨0, off⟩) := by
      rcases has with rfl | rfl <;> (simp [Concrete.Priv.val, Concrete.Priv.loc, firstId]; rfl)
    have h1 : pm.val (.int w sz) = .ok (.int w sz) := rfl
    rw [Array.mapM_eq_mapM_toList]
    change (List.mapM pm.val [.int w sz, .ptr as ⟨0, off⟩]).map List.toArray = _
    simp only [List.mapM_cons, List.mapM_nil, h1, hp]; rfl
  simp only [Concrete.ops, hval, bind, Except.bind]
  have hcall : Concrete.call L ftz ctx name rty #[.int w sz, .ptr 0 ⟨0, off⟩] pm.mem =
      .ok (none, pm.mem) := by
    unfold Concrete.call
    simp only [hsp]
    have hlife : Concrete.lifetime pm.mem (dir == "start") sz ⟨0, off⟩ = .ok pm.mem := by
      unfold Concrete.lifetime; simp only [Mem.get?, firstId]; rfl
    change (do let x ← Concrete.lifetime pm.mem (dir == "start") sz ⟨0, off⟩; pure (none, x)) = _
    rw [hlife]; rfl
  rw [hcall]; rfl

private theorem ext_res {sv : SV} {v' : Val} {c : Code} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {svs : List SV} {pm : Concrete.Priv} {V : Nat → PBV}
    (hn : svs.all notPtr = true)
    (hc : (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm = .ok (some v', pm))
    (hv : SVOK V sv v') :
    svs.all notPtr = true ∧ ∃ v',
      (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm = .ok (some v', pm) ∧
      SVOK V sv v' :=
  ⟨hn, v', hc, hv⟩

private theorem fltIntr1_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr1 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr1 at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · cases h
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · split at h
          · cases h; exact ⟨rfl, fun _ => rfl⟩
          · split at h
            · cases h; exact ⟨rfl, fun _ => rfl⟩
            · cases h
  · cases h

private theorem fltIntr2_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr2 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr2 at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · cases h
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · split at h
          · cases h; exact ⟨rfl, fun _ => rfl⟩
          · split at h
            · cases h; exact ⟨rfl, fun _ => rfl⟩
            · split at h
              · cases h; exact ⟨rfl, fun _ => rfl⟩
              · cases h
  · cases h

private theorem fltIntr3_widths {name : String} {k : FKind} {ftz : Bool} {o : Opq}
    (h : fltIntr3 name k ftz = some o) : o.width = k.bits ∧ ∀ i, o.argWidth i = k.bits := by
  unfold fltIntr3 at h
  split at h
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, fun _ => rfl⟩
    · split at h
      · cases h; exact ⟨rfl, fun _ => rfl⟩
      · split at h
        · cases h; exact ⟨rfl, fun _ => rfl⟩
        · split at h
          · cases h; exact ⟨rfl, fun _ => rfl⟩
          · cases h
  · cases h

theorem wp_extConvert {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {sat : Bool} {dk dt sk : String} {svs : List SV} {put : SV → SOut} {s : SS}
    {Q : SOut → SS → Prop} (hconv : convertOf name = some (sat, dk, dt, sk))
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q (put sv) s') :
    Wp (extConvert c rty name sat dk dt sk svs put) s Q := by
  unfold extConvert
  split
  · -- float -> float
    rename_i kf y
    split
    · rename_i ko hko
      refine wp_if_unsup fun _ => ?_
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V ko.bits) =
          Opq.evalA (.fconvert kf ko c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fconvert kf ko c.ftz) (fkind_bits_le ko) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (v1 g)
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_ff hconv hko _,
        by show Val.flt ko _ = Val.flt ko (u64 (r.val e.V ko.bits)); rw [hu]; rfl⟩
    · exact wp_unsup
  · -- int -> float
    rename_i sg w y
    split
    · rename_i ko hko
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨hsk, h0, hw⟩, _⟩ := hk
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V ko.bits) =
          Opq.evalA (.airItof (sk == "s") w ko c.ftz) e.V y (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .airItof (sk == "s") w ko c.ftz) (fkind_bits_le ko) hw hw hw (v1 g)
      exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_if hconv hko hsk h0 hw _,
        by show Val.flt ko _ = Val.flt ko (u64 (r.val e.V ko.bits)); rw [hu]; rfl⟩
    · exact wp_unsup
  · -- float -> int
    rename_i kf y _
    refine wp_if_unsup fun hk => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
    obtain ⟨⟨hdk, h0, hw⟩, _⟩ := hk
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
    have hu : u64 (r.val e.V (convWidth dt)) =
        Opq.evalA (.fsatI (dk == "s") (convWidth dt) kf c.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fsatI (dk == "s") (convWidth dt) kf c.ftz) hw (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (v1 g)
    exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_convert_fi hconv hdk h0 hw _,
      by show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt))); rw [hu]; rfl⟩
  · -- int -> int
    rename_i w1 y _
    refine wp_if_unsup fun hk => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨⟨hdk, hsk⟩, h01, hw1⟩, h02, hw2⟩, _⟩ := hk
    have hcall := IntObl.call_convert_ii (L := c.L) (ftz := c.ftz) (ctx := ctx)
      (rty := rty) (pm := pm) hconv hdk hsk h01 hw1 h02 hw2 (y.val e.V w1)
    cases sat
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq
        refine wp_pure (k _ s (SLe.refl s) fun _ => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
          show Val.int (convWidth dt) _ = Val.int (convWidth dt) (u64 (y.val e.V (convWidth dt)))
          subst heq
          congr 2
          cases sk == "s"
          · simp [IntSpec.ival, BitVec.ofInt_natCast]
          · simp [IntSpec.ival]⟩)
      · split
        · rename_i _ hlt
          cases hs : (sk == "s")
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine wp_bind (wp_zext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
            apply ext_res rfl
            · simp only [List.map, SV.toVal, List.toArray]; exact hcall
            · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
              rw [v1 g, hs]; simp [IntSpec.ival, BitVec.ofInt_natCast]
          · simp only [↓reduceIte]
            refine wp_bind (wp_sext e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
            apply ext_res rfl
            · simp only [List.map, SV.toVal, List.toArray]; exact hcall
            · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
              rw [v1 g, hs]; simp only [IntSpec.ival, ↓reduceIte]
              congr 2
              -- signExtend is ofInt of toInt when w1 ≤ convWidth dt
              try (apply BitVec.eq_of_toInt_eq
                   rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
                   have h1 := @BitVec.le_two_mul_toInt w1 (y.val e.V w1)
                   have h2 := @BitVec.two_mul_toInt_lt w1 (y.val e.V w1)
                   have hp : (2 : Int) ^ w1 ≤ (2 : Int) ^ (convWidth dt) :=
                     Int.pow_le_pow_right (by omega) (by omega)
                   have heven : (2 : Int) ^ (convWidth dt) = 2 * (2 : Int) ^ (convWidth dt - 1) := by
                     rw [← Int.pow_succ', show convWidth dt - 1 + 1 = convWidth dt by omega]
                   have heven1 : (2 : Int) ^ w1 = 2 * (2 : Int) ^ (w1 - 1) := by
                     rw [← Int.pow_succ', show w1 - 1 + 1 = w1 by omega]
                   have hcast : ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt := by simp
                   rw [Int.bmod_eq_of_le (by rw [hcast]; omega) (by rw [hcast]; omega)])
        · rename_i hne hlt
          simp only [beq_iff_eq] at hne
          have hge : convWidth dt ≤ w1 := by omega
          refine wp_bind (wp_extract e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
          apply ext_res rfl
          · simp only [List.map, SV.toVal, List.toArray]; exact hcall
          · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
            rw [v1 g, ← BitVec.setWidth_eq_extractLsb' hge]
            congr 2
            cases sk == "s"
            · simp [IntSpec.ival, BitVec.ofInt_natCast]
            · simp only [IntSpec.ival, ↓reduceIte]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
              split
              · rw [← Int.natCast_emod, Int.toNat_natCast]
              · have hpow : (2 : Int) ^ convWidth dt ∣ (2 : Int) ^ w1 := by
                  refine ⟨(2 : Int) ^ (w1 - convWidth dt), ?_⟩
                  rw [← Int.pow_add, show convWidth dt + (w1 - convWidth dt) = w1 by omega]
                have hmod : (((y.val e.V w1).toNat : Int) - (2 ^ w1 : Nat)) % (2 ^ convWidth dt : Int) =
                    ((y.val e.V w1).toNat : Int) % (2 ^ convWidth dt : Int) := by
                  rw [Int.sub_emod, show ((2 ^ w1 : Nat) : Int) = (2 : Int) ^ w1 by simp,
                    Int.emod_eq_zero_of_dvd hpow, Int.sub_zero, Int.emod_emod]
                rw [show ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt by simp,
                  hmod, ← show ((2 ^ convWidth dt : Nat) : Int) = (2 : Int) ^ convWidth dt by simp,
                  ← Int.natCast_emod, Int.toNat_natCast]
    · simp only [↓reduceIte] at hcall ⊢
      have hlt_vw : convWidth dt < max w1 (convWidth dt) + 1 := by omega
      cases hs : (sk == "s")
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wp_bind (wp_zext e fun yv s1 h1 v1 =>
          wp_bind (wp_clampToWidth e h02 hlt_vw (dk == "s") yv fun r s2 h2 v2 =>
            wp_pure (k _ s2 (h1.trans h2) fun g => ?_)))
        apply ext_res rfl
        · simp only [List.map, SV.toVal, List.toArray]; exact hcall
        · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
          rw [v2 g, v1 (g.mono h2), hs]
          have htoInt : ((y.val e.V w1).setWidth (max w1 (convWidth dt) + 1)).toInt =
              ((y.val e.V w1).toNat : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth_of_le (by omega)]
            have hylt := (y.val e.V w1).isLt
            have hp : 2 * 2 ^ w1 ≤ 2 ^ (max w1 (convWidth dt) + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm 2]
              exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_max_left ..))
            simp [show 2 * (y.val e.V w1).toNat < 2 ^ (max w1 (convWidth dt) + 1) by omega]
          rw [htoInt]; rfl
      · simp only [↓reduceIte]
        refine wp_bind (wp_sext e fun yv s1 h1 v1 =>
          wp_bind (wp_clampToWidth e h02 hlt_vw (dk == "s") yv fun r s2 h2 v2 =>
            wp_pure (k _ s2 (h1.trans h2) fun g => ?_)))
        apply ext_res rfl
        · simp only [List.map, SV.toVal, List.toArray]; exact hcall
        · show Val.int _ _ = Val.int _ (u64 (r.val e.V (convWidth dt)))
          rw [v2 g, v1 (g.mono h2), hs, BitVec.toInt_signExtend_of_le (by omega)]
          rfl
  · exact wp_unsup

theorem wp_extTail {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {put : SV → SOut} {s : SS} {Q : SOut → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q (put sv) s') :
    Wp (extTail c rty name svs put) s Q := by
  unfold extTail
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
        fun r s2 h2 v2 => wp_pure (k _ s2 (h1.trans h2) fun g =>
          ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
            have e1 := v1 (g.mono h2)
            have e2 := v2 g
            simp only [Node.sem, setWidth1] at e1
            show Val.int w _ = Val.int w (u64 (r.val e.V w))
            rw [e2, e1, BitVec.getLsbD_ofBool]
            simp only [decide_true, Bool.true_and]⟩)))
  · -- 1-op scalar float intrinsic
    rename_i _ kf x
    split
    · rename_i o ho
      refine wp_if_unsup fun hres => ?_
      obtain ⟨hw, haw⟩ := fltIntr1_widths ho
      have hw64 : o.width ≤ 64 := by rw [hw]; exact fkind_bits_le kf
      have haw64 : ∀ i, o.argWidth i ≤ 64 := fun i => by rw [haw i]; exact fkind_bits_le kf
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      apply ext_res rfl
      · simp only [List.map, SV.toVal, List.toArray]
        exact IntObl.call_fltIntr1 ho (isFloatTy_eq hres) _
      · have hu : u64 (r.val e.V kf.bits) = o.evalA e.V x (.imm 0) (.imm 0) := by
          rw [← hw]; exact u64_opq_eq hw64 (haw64 0) (haw64 1) (haw64 2) (v1 g)
        show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
        rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val]
    · exact wp_unsup
  · -- 2-op scalar float intrinsic
    rename_i _ kf x k' y
    split
    · rename_i o ho
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨hk1, hres⟩ := hk
      cases fkind_beq hk1
      obtain ⟨hw, haw⟩ := fltIntr2_widths ho
      have hw64 : o.width ≤ 64 := by rw [hw]; exact fkind_bits_le kf
      have haw64 : ∀ i, o.argWidth i ≤ 64 := fun i => by rw [haw i]; exact fkind_bits_le kf
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      apply ext_res rfl
      · simp only [List.map, SV.toVal, List.toArray]
        exact IntObl.call_fltIntr2 ho (isFloatTy_eq hres) _ _
      · have hu : u64 (r.val e.V kf.bits) = o.evalA e.V x y (.imm 0) := by
          rw [← hw]; exact u64_opq_eq hw64 (haw64 0) (haw64 1) (haw64 2) (v1 g)
        show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
        rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val]
    · exact wp_unsup
  · -- 3-op scalar float intrinsic
    rename_i _ kf x k1 y k2 z
    split
    · rename_i o ho
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨hk1, hk2⟩, hres⟩ := hk
      cases fkind_beq hk1
      cases fkind_beq hk2
      obtain ⟨hw, haw⟩ := fltIntr3_widths ho
      have hw64 : o.width ≤ 64 := by rw [hw]; exact fkind_bits_le kf
      have haw64 : ∀ i, o.argWidth i ≤ 64 := fun i => by rw [haw i]; exact fkind_bits_le kf
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      apply ext_res rfl
      · simp only [List.map, SV.toVal, List.toArray]
        exact IntObl.call_fltIntr3 ho (isFloatTy_eq hres) _ _ _
      · have hu : u64 (r.val e.V kf.bits) = o.evalA e.V x y z := by
          rw [← hw]; exact u64_opq_eq hw64 (haw64 0) (haw64 1) (haw64 2) (v1 g)
        show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
        rw [hu, Opq.evalA, haw 0, haw 1, haw 2]; simp [Int.u64, Arg.val]
    · exact wp_unsup
  · exact wp_unsup

theorem wp_extMore {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {put : SV → SOut} {s : SS} {Q : SOut → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q (put sv) s') :
    Wp (extMore c rty name svs put) s Q := by
  unfold extMore
  split
  · -- air.median3
    rename_i sg hm3
    split
    · rename_i w x w1 y w2 z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
      obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
      have hcall := IntObl.call_median3 (ftz := c.ftz) (ctx := ctx) (pm := pm)
        h0 hw hm3 (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
      have hmed : IntSpec.median3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w) =
          IntObl.minmax sg true (IntObl.minmax sg false (x.val e.V w) (y.val e.V w))
            (IntObl.minmax sg false (IntObl.minmax sg true (x.val e.V w) (y.val e.V w))
              (z.val e.V w)) := rfl
      rw [hmed, IntObl.minmax_ite, IntObl.minmax_ite, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
      cases sg
      all_goals
        simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
        refine wp_bind (wp_cmp e (by decide) fun c1 s1 h1 v1 =>
          wp_bind (wp_ite e fun mn s2 h2 v2 =>
            wp_bind (wp_ite e fun mx s3 h3 v3 =>
              wp_bind (wp_cmp e (by decide) fun c2 s4 h4 v4 =>
                wp_bind (wp_ite e fun m2 s5 h5 v5 =>
                  wp_bind (wp_cmp e (by decide) fun c3 s6 h6 v6 =>
                    wp_bind (wp_ite e fun r s7 h7 v7 =>
                      wp_pure (k _ s7 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))))
                        fun g => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall, by
                          have e7 := v7 g
                          have e6 := v6 (g.mono h7)
                          have e5 := v5 ((g.mono h7).mono h6)
                          have e4 := v4 (((g.mono h7).mono h6).mono h5)
                          have e3 := v3 ((((g.mono h7).mono h6).mono h5).mono h4)
                          have e2 := v2 (((((g.mono h7).mono h6).mono h5).mono h4).mono h3)
                          have e1 := v1 ((((((g.mono h7).mono h6).mono h5).mono h4).mono h3).mono h2)
                          simp only [Node.sem, setWidth1] at e1 e4 e6
                          show Val.int w _ = Val.int w (u64 (r.val e.V w))
                          rw [e7, e6, e5, e4, e3, e2, e1, BitVec.getLsbD_ofBool,
                            BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                          simp only [decide_true, Bool.true_and]⟩))))))))
    · exact wp_unsup
  · split
    · -- air.rotate
      rename_i hrot
      split
      · rename_i w x w' y
        refine wp_if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
        obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
        refine wp_bind (wp_bin e (by decide) fun sm s1 h1 v1 =>
          wp_bind (wp_bin e (by decide) fun tt s2 h2 v2 =>
            wp_bind (wp_bin e (by decide) fun hi s3 h3 v3 =>
              wp_bind (wp_bin e (by decide) fun lo s4 h4 v4 =>
                wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
                  wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                    fun g => ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact IntObl.call_rotate h0 hw hrot (isIntTy_eq hres) _ _, by
                      have G4 := g.mono h5
                      have G3 := G4.mono h4
                      have G2 := G3.mono h3
                      have G1 := G2.mono h2
                      have e1 : sm.val e.V w = (y.val e.V w).umod (BitVec.ofNat w w) := v1 G1
                      have e2 : tt.val e.V w = BitVec.ofNat w w - sm.val e.V w := v2 G2
                      have e3 : hi.val e.V w = x.val e.V w <<< sm.val e.V w := v3 G3
                      have e4 : lo.val e.V w = x.val e.V w >>> tt.val e.V w := v4 G4
                      have e5 : r.val e.V w = hi.val e.V w ||| lo.val e.V w := v5 g
                      have hrv : r.val e.V w = IntSpec.fshl (x.val e.V w) (x.val e.V w) (y.val e.V w) := by
                        rw [e5, e3, e4, e2, e1]; exact IntObl.fshl_nodes h0 _ _ _
                      show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv]⟩))))))
      · exact wp_unsup
    · split
      · -- llvm.abs
        rename_i habs
        split
        · rename_i w x pv
          refine wp_if_unsup fun hk => ?_
          simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
          obtain ⟨⟨h0, hw⟩, hres⟩ := hk
          have hpv : u64 ((Arg.imm pv).val e.V 1) = if (pv % 2 == 1) then 1 else 0 := by
            apply UInt64.toNat_inj.mp
            simp only [Arg.val, Int.u64, BitVec.toNat_ofNat]
            have hlt : pv % 2 < 2 := Nat.mod_lt pv (by omega)
            cases h : pv % 2 with
            | zero => simp
            | succ m =>
              have hm : m = 0 := by omega
              subst hm; simp
          by_cases hp : pv % 2 = 1
          · simp only [hp, beq_self_eq_true, ↓reduceIte]
            refine wp_bind (wp_eqN e fun eq0 s1 h1 v1 =>
              wp_bind (wp_not1 e fun neq s2 h2 v2 =>
                wp_bind (wp_oblige e fun s3 h3 v3 =>
                  wp_bind (wp_cmp e (by decide) fun neg s4 h4 v4 =>
                    wp_bind (wp_bin e (by decide) fun nx s5 h5 v5 =>
                      wp_bind (wp_ite e fun r s6 h6 v6 =>
                        wp_pure (k _ s6 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
                          fun g => ⟨rfl, _, by
                            have G3 := ((g.mono h6).mono h5).mono h4
                            have G2 := G3.mono h3
                            have G1 := G2.mono h2
                            have hne : x.val e.V w ≠ BitVec.intMin w := by
                              intro hmin
                              apply (v2 G2).mp (v3 G3)
                              rw [v1 G1]
                              show x.val e.V w = BitVec.ofNat w (2 ^ (w - 1))
                              rw [hmin, IntObl.intMin_eq_ofNat]
                            simp only [List.map, SV.toVal, List.toArray, hpv, hp, beq_self_eq_true, ↓reduceIte]
                            exact IntObl.call_llvm_abs h0 hw habs (isIntTy_eq hres) (x.val e.V w) true (fun _ => hne), by
                            have e6 := v6 g
                            have e5 := v5 (g.mono h6)
                            have e4 := v4 ((g.mono h6).mono h5)
                            simp only [Node.sem, setWidth1] at e4 e5
                            have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                            rw [hz] at e4 e5
                            show Val.int w _ = Val.int w (u64 (r.val e.V w))
                            rw [e6, e5, e4, BitVec.getLsbD_ofBool]
                            simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩)))))))
          · have hpb : (pv % 2 == 1) = false := by simp [hp]
            simp only [hpb, Bool.false_eq_true, ↓reduceIte]
            refine wp_bind (wp_cmp e (by decide) fun neg s1 h1 v1 =>
              wp_bind (wp_bin e (by decide) fun nx s2 h2 v2 =>
                wp_bind (wp_ite e fun r s3 h3 v3 =>
                  wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
            apply ext_res rfl
            · simp only [List.map, SV.toVal, List.toArray, hpv, hpb, Bool.false_eq_true, ↓reduceIte]
              exact IntObl.call_llvm_abs h0 hw habs (isIntTy_eq hres) (x.val e.V w) false (by simp)
            · have e3 := v3 g
              have e2 := v2 (g.mono h3)
              have e1 := v1 ((g.mono h3).mono h2)
              simp only [Node.sem, setWidth1] at e1 e2
              have hz : Arg.val e.V w (.imm 0) = 0 := rfl
              rw [hz] at e1 e2
              show Val.int w _ = Val.int w (u64 (r.val e.V w))
              rw [e3, e2, e1, BitVec.getLsbD_ofBool]
              simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
        · exact wp_unsup
      · split
        · -- saturating add/sub
          rename_i sg isAdd hsat
          split
          · rename_i w x w' y
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
            obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
            have hcall := IntObl.call_sat_arith (ftz := c.ftz) (ctx := ctx) (pm := pm)
              h0 hw hsat (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
            cases sg
            · cases isAdd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_cmp e (by decide) fun uf s1 h1 v1 =>
                  wp_bind (wp_bin e (by decide) fun rv s2 h2 v2 =>
                    wp_bind (wp_ite e fun r s3 h3 v3 =>
                      wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e3 := v3 g
                  have e2 := v2 (g.mono h3)
                  have e1 := v1 ((g.mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e2
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [IntObl.usubSat_ite h0, e3, e2, e1, BitVec.getLsbD_ofBool]
                  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]; rfl
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_bin e (by decide) fun rv s1 h1 v1 =>
                  wp_bind (wp_cmp e (by decide) fun ov s2 h2 v2 =>
                    wp_bind (wp_ite e fun r s3 h3 v3 =>
                      wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e3 := v3 g
                  have e2 := v2 (g.mono h3)
                  have e1 := v1 ((g.mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e2
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [IntObl.uaddSat_ite h0, e3, e2, e1, BitVec.getLsbD_ofBool]
                  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]; rfl
            · cases isAdd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun rv s3 h3 v3 =>
                      wp_bind (wp_clampToWidth e h0 (by omega) true rv fun r s4 h4 v4 =>
                        wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e4 := v4 g
                  have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3)
                  have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e4, e3, e1, e2, IntObl.ssubSat_toInt h0]; rfl
              · simp only [↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun rv s3 h3 v3 =>
                      wp_bind (wp_clampToWidth e h0 (by omega) true rv fun r s4 h4 v4 =>
                        wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e4 := v4 g
                  have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3)
                  have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e4, e3, e1, e2, IntObl.saddSat_toInt h0]; rfl
          · exact wp_unsup
        · split
          · -- air.hadd / air.rhadd
            rename_i sg rnd hhadd
            split
            · rename_i w x w' y
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
              obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
              have hcall := IntObl.call_hadd (ftz := c.ftz) (ctx := ctx) (pm := pm)
                h0 hw hhadd (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
              have hshift1 : (BitVec.ofNat (w + 1) 1).toNat = 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega)]
              cases sg <;> cases rnd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                  wp_bind (wp_zext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_pure (wp_bind (wp_bin e (by decide) fun sh s4 h4 v4 =>
                        wp_bind (wp_extract e fun r s5 h5 v5 =>
                          wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                            fun g => ?_))))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                  have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e5, ← BitVec.setWidth_eq_extractLsb' (by omega), e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 false false (x.val e.V w) (y.val e.V w)
                  simp only [Bool.false_eq_true, ↓reduceIte] at this
                  rw [← this]; congr 3; apply BitVec.eq_of_toNat_eq; simp [Arg.val, hshift1]
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                  wp_bind (wp_zext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_bin e (by decide) fun ss2 s4 h4 v4 =>
                        wp_bind (wp_bin e (by decide) fun sh s5 h5 v5 =>
                          wp_bind (wp_extract e fun r s6 h6 v6 =>
                            wp_pure (k _ s6 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
                              fun g => ?_)))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e6 := v6 g; have e5 := v5 (g.mono h6); have e4 := v4 ((g.mono h6).mono h5)
                  have e3 := v3 (((g.mono h6).mono h5).mono h4); have e2 := v2 ((((g.mono h6).mono h5).mono h4).mono h3)
                  have e1 := v1 (((((g.mono h6).mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4 e5
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e6, ← BitVec.setWidth_eq_extractLsb' (by omega), e5, e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 false true (x.val e.V w) (y.val e.V w)
                  simp only [Bool.false_eq_true, ↓reduceIte] at this
                  rw [← this]; congr 3; apply BitVec.eq_of_toNat_eq; simp [Arg.val, hshift1]
              · simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_pure (wp_bind (wp_bin e (by decide) fun sh s4 h4 v4 =>
                        wp_bind (wp_extract e fun r s5 h5 v5 =>
                          wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                            fun g => ?_))))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                  have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e5, ← BitVec.setWidth_eq_extractLsb' (by omega), e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 true false (x.val e.V w) (y.val e.V w)
                  simp only [Bool.false_eq_true, ↓reduceIte] at this
                  rw [← this]; congr 3
                  change _ = BitVec.sshiftRight _ (Arg.val e.V (w + 1) (Arg.imm 1)).toNat
                  rw [show (Arg.val e.V (w + 1) (Arg.imm 1)).toNat = 1 from hshift1]
              · simp only [↓reduceIte] at hcall ⊢
                refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                  wp_bind (wp_sext e fun yv s2 h2 v2 =>
                    wp_bind (wp_bin e (by decide) fun ss1 s3 h3 v3 =>
                      wp_bind (wp_bin e (by decide) fun ss2 s4 h4 v4 =>
                        wp_bind (wp_bin e (by decide) fun sh s5 h5 v5 =>
                          wp_bind (wp_extract e fun r s6 h6 v6 =>
                            wp_pure (k _ s6 (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))
                              fun g => ?_)))))))
                apply ext_res rfl
                · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                · have e6 := v6 g; have e5 := v5 (g.mono h6); have e4 := v4 ((g.mono h6).mono h5)
                  have e3 := v3 (((g.mono h6).mono h5).mono h4); have e2 := v2 ((((g.mono h6).mono h5).mono h4).mono h3)
                  have e1 := v1 (((((g.mono h6).mono h5).mono h4).mono h3).mono h2)
                  simp only [Node.sem] at e3 e4 e5
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e6, ← BitVec.setWidth_eq_extractLsb' (by omega), e5, e4, e3, e1, e2]
                  have := IntObl.hadd_nodes h0 true true (x.val e.V w) (y.val e.V w)
                  simp only [↓reduceIte] at this
                  rw [← this]; congr 3
                  change _ = BitVec.sshiftRight _ (Arg.val e.V (w + 1) (Arg.imm 1)).toNat
                  rw [show (Arg.val e.V (w + 1) (Arg.imm 1)).toNat = 1 from hshift1]; rfl
            · exact wp_unsup
          · split
            · -- air.mul_hi / air.mad_hi
              rename_i sg isMad hmh
              split
              · rename_i w x w' y
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨rfl, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_mul_hi (ftz := c.ftz) (ctx := ctx) (pm := pm)
                  h0 hw hmh (isIntTy_eq hres) (x.val e.V w) (y.val e.V w)
                cases sg
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                    wp_bind (wp_zext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun r s4 h4 v4 =>
                          wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e4 := v4 g; have e3 := v3 (g.mono h4)
                    have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 false (x.val e.V w) (y.val e.V w)
                    simp only [Bool.false_eq_true, ↓reduceIte] at hm
                    rw [e4, e3, e1, e2, hm]
                · simp only [↓reduceIte]
                  refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                    wp_bind (wp_sext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun r s4 h4 v4 =>
                          wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e4 := v4 g; have e3 := v3 (g.mono h4)
                    have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 true (x.val e.V w) (y.val e.V w)
                    simp only [↓reduceIte] at hm
                    rw [e4, e3, e1, e2, hm]
              · rename_i w x w1 y w2 z
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
                obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
                have hcall := IntObl.call_mad_hi (ftz := c.ftz) (ctx := ctx) (pm := pm)
                  h0 hw hmh (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
                cases sg
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  refine wp_bind (wp_zext e fun xv s1 h1 v1 =>
                    wp_bind (wp_zext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun hi s4 h4 v4 =>
                          wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
                            wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                              fun g => ?_))))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                    have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3 e5
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 false (x.val e.V w) (y.val e.V w)
                    simp only [Bool.false_eq_true, ↓reduceIte] at hm
                    rw [e5, e4, e3, e1, e2, hm]; rfl
                · simp only [↓reduceIte]
                  refine wp_bind (wp_sext e fun xv s1 h1 v1 =>
                    wp_bind (wp_sext e fun yv s2 h2 v2 =>
                      wp_bind (wp_bin e (by decide) fun pr s3 h3 v3 =>
                        wp_bind (wp_extract e fun hi s4 h4 v4 =>
                          wp_bind (wp_bin e (by decide) fun r s5 h5 v5 =>
                            wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5))))
                              fun g => ?_))))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]; exact hcall
                  · have e5 := v5 g; have e4 := v4 (g.mono h5); have e3 := v3 ((g.mono h5).mono h4)
                    have e2 := v2 (((g.mono h5).mono h4).mono h3); have e1 := v1 ((((g.mono h5).mono h4).mono h3).mono h2)
                    simp only [Node.sem] at e3 e5
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    have hm := IntObl.mulHi_nodes h0 true (x.val e.V w) (y.val e.V w)
                    simp only [↓reduceIte] at hm
                    rw [e5, e4, e3, e1, e2, hm]; rfl
              · exact wp_unsup
            · split
              · -- air.normalize_function_constant_predicate
                rename_i hnfc
                split
                · rename_i w x
                  refine wp_if_unsup fun hk => ?_
                  simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
                  obtain ⟨⟨h0, hw⟩, hres⟩ := hk
                  refine wp_bind (wp_eqN e fun eq0 s1 h1 v1 =>
                    wp_bind (wp_not1 e fun nz s2 h2 v2 =>
                      wp_bind (wp_ite e fun r s3 h3 v3 =>
                        wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                  apply ext_res rfl
                  · simp only [List.map, SV.toVal, List.toArray]
                    exact IntObl.call_norm_fc h0 hw hnfc (isIntTy_eq hres) _
                  · have e3 := v3 g; have e2 := v2 (g.mono h3); have e1 := v1 ((g.mono h3).mono h2)
                    show Val.int w _ = Val.int w (u64 (r.val e.V w))
                    rw [e3]
                    have hnz : (nz.val e.V 1).getLsbD 0 = true ↔ x.val e.V w ≠ 0 := by
                      show holds e.V nz ↔ _; rw [e2, e1]; rfl
                    by_cases hx0 : x.val e.V w = 0
                    · have h1 : (nz.val e.V 1).getLsbD 0 = false := by
                        cases hb : (nz.val e.V 1).getLsbD 0
                        · rfl
                        · exact absurd hx0 (hnz.mp hb)
                      simp only [ne_eq, hx0, not_true_eq_false, ↓reduceIte, h1, Bool.cond_false]
                      rfl
                    · have h1 : (nz.val e.V 1).getLsbD 0 = true := hnz.mpr hx0
                      simp only [ne_eq, hx0, not_false_eq_true, ↓reduceIte, h1, Bool.cond_true]
                      rfl
                · exact wp_unsup
              · exact wp_extTail e pm k

theorem isLifetimeStart_eq {name dir : String} {rest : List String}
    (hsp : name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest) :
    isLifetimeStart name = (dir == "start") := by
  unfold isLifetimeStart; rw [hsp]
  by_cases h : dir = "start"
  · subst h; rfl
  · simp [h]

theorem isMemset_split {name : String} (h : isMemset name = true) :
    name.startsWith "llvm.memset" = true ∧ notOtherCall name ∧
    ∃ rest, name.splitOn "." = "llvm" :: "memset" :: rest := by
  unfold isMemset at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1, notOtherCall_of_bool h.1.2, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i rest heq; exact ⟨rest, heq⟩
  · cases h2

theorem isMemcpy_split {name : String} (h : isMemcpy name = true) :
    (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
    name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
    ∃ b rest, (b = "memcpy" ∨ b = "memmove") ∧ name.splitOn "." = "llvm" :: b :: rest := by
  unfold isMemcpy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1, h.1.1.2, notOtherCall_of_bool h.1.2, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i rest heq; exact ⟨"memcpy", rest, Or.inl rfl, heq⟩
  · rename_i rest heq; exact ⟨"memmove", rest, Or.inr rfl, heq⟩
  · cases h2

theorem c_memset_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {V : Nat → PBV} {al w n : Nat} {off : Int} {bv : UInt64}
    {rest : List SV} {q : Ptr} {m' : Mem}
    (hms : isMemset name = true) (hrest : rest.all notPtr = true) (hn64 : n < 2 ^ 64)
    (hloc : pm.loc ⟨al, off⟩ = .ok q)
    (hm : Concrete.memset pm.mem q bv.toUInt8 n = .ok m') :
    (Concrete.ops L ftz).call ctx name rty
      ((Val.ptr 0 ⟨al, off⟩ :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) pm =
      .ok (none, { pm with mem := m' }) := by
  obtain ⟨_, _, restNm, hsp⟩ := isMemset_split hms
  have hp0 : pm.val (.ptr 0 ⟨al, off⟩) = .ok (.ptr 0 q) := by
    simp [Concrete.Priv.val, hloc]; rfl
  have hmap : ((Val.ptr 0 ⟨al, off⟩ :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray).mapM pm.val =
      .ok ((Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.toList_toArray, List.mapM_cons, hp0, mapM_val_self pm V hrest]
    rfl
  have hnt : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have h0 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[0]? = some (.ptr 0 q) := rfl
  have h1 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[1]? = some (.int 8 bv) := rfl
  have h2 : (Val.ptr 0 q :: .int 8 bv :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[2]? = some (.int w (UInt64.ofNat n)) := rfl
  simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
  cases restNm with
  | nil => simp [h0, h1, h2, hnt, hm, pure, Except.pure]; rfl
  | cons _ _ => simp [h0, h1, h2, hnt, hm, pure, Except.pure]; rfl

theorem c_memcpy_priv {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {V : Nat → PBV} {alD alS w n : Nat} {offD offS : Int}
    {rest : List SV} {qD qS : Ptr} {m' : Mem}
    (hmc : isMemcpy name = true) (hrest : rest.all notPtr = true) (hn64 : n < 2 ^ 64)
    (hlocD : pm.loc ⟨alD, offD⟩ = .ok qD) (hlocS : pm.loc ⟨alS, offS⟩ = .ok qS)
    (hm : Concrete.memcpy pm.mem qD qS n = .ok m') :
    (Concrete.ops L ftz).call ctx name rty
      ((Val.ptr 0 ⟨alD, offD⟩ :: Val.ptr 0 ⟨alS, offS⟩ :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) pm =
      .ok (none, { pm with mem := m' }) := by
  obtain ⟨_, _, _, b, restNm, hb, hsp⟩ := isMemcpy_split hmc
  have hpD : pm.val (.ptr 0 ⟨alD, offD⟩) = .ok (.ptr 0 qD) := by simp [Concrete.Priv.val, hlocD]; rfl
  have hpS : pm.val (.ptr 0 ⟨alS, offS⟩) = .ok (.ptr 0 qS) := by simp [Concrete.Priv.val, hlocS]; rfl
  have hmap : ((Val.ptr 0 ⟨alD, offD⟩ :: Val.ptr 0 ⟨alS, offS⟩ :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray).mapM pm.val =
      .ok ((Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.toList_toArray, List.mapM_cons, hpD, hpS, mapM_val_self pm V hrest]
    rfl
  have hnt : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have h0 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[0]? = some (.ptr 0 qD) := rfl
  have h1 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[1]? = some (.ptr 0 qS) := rfl
  have h2 : (Val.ptr 0 qD :: Val.ptr 0 qS :: .int w (UInt64.ofNat n) :: rest.map (SV.toVal V)).toArray[2]? = some (.int w (UInt64.ofNat n)) := rfl
  rcases hb with rfl | rfl <;>
    (simp only [Concrete.ops, hmap, bind, Except.bind, Concrete.call, hsp]
     cases restNm with
     | nil => simp [h0, h1, h2, hnt, hm, pure, Except.pure]; rfl
     | cons _ _ => simp [h0, h1, h2, hnt, hm, pure, Except.pure]; rfl)

private theorem wp_cond_unsup {cond p : Bool} {msg : String} {α : Type} {body : SM α} {s : SS}
    {Q : α → SS → Prop}
    (k : (cond = true → p = true) → Wp body s Q) :
    Wp (if cond = true then (if p = true then body else (unsup msg : SM Unit) >>= fun _ => body) else body) s Q := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact k fun h => nomatch h
  · simp only [↓reduceIte]
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact wp_bind wp_unsup
    · simp only [↓reduceIte]; exact k fun _ => rfl

theorem pm_mem (pm : Concrete.Priv) : { pm with mem := pm.mem } = pm := rfl

include hc in
theorem sim_ext {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {name : String} {rty : Ty}
    {args : Array Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ext name rty args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
      ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm () =
      match (Concrete.ops c.L c.ftz).call ctx name rty (args.map (fetch regs)) pm with
      | .ok (some v, m') =>
        .next ⟨ctx, s.fn, s.pc + 1, regs.setIfInBounds dst v, allocs, s.rdst, stack, s.depth,
          steps + 1, notes ||| (note ||| undefNote false), pend⟩ m' ()
      | .ok (none, m') => .next ⟨ctx, s.fn, s.pc + 1, regs, allocs, s.rdst, stack, s.depth, steps + 1,
          notes ||| undefNote false, pend⟩ m' ()
      | .error f => .stop (.fault f line)
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps + 1, notes, pend⟩ pm () := by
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
  by_cases hfma : isFma name = true
  · -- fma
    simp only [hfma, ↓reduceIte]
    split
    · rename_i k x k' y k'' z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨hk1, hk2⟩, hres⟩ := hk
      cases fkind_beq hk1
      cases fkind_beq hk2
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure fun g => ?_)
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fma k c.ftz) e.V x y z :=
        u64_opq_eq (o := .fma k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
      rw [hconc rfl, hA]
      simp only [List.map, SV.toVal, List.toArray]
      rw [IntObl.call_fma hfma (isFloatTy_eq hres)]
      exact sim_put hr hsteps haux (by show Val.flt k _ = Val.flt k (u64 (r.val e.V k.bits)); rw [hu]; rfl)
        _ _ _ _ _
    · exact wp_unsup
  have hfmaf : isFma name = false := Bool.eq_false_iff.mpr hfma
  simp only [hfmaf, Bool.false_eq_true, ↓reduceIte]
  by_cases hlife : isLifetime name = true
  · -- llvm.lifetime.start / end
    simp only [hlife, ↓reduceIte]
    split
    · rename_i w sz as al off
      split
      · rename_i hok
        refine wp_pure fun _ => ?_
        obtain ⟨hsw, _⟩ := isLifetime_split hlife
        by_cases e2 : (args.map (fetch regs)).any (yprog p).shared = true
        · show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2, Bool.false_eq_true, ite_false]
          have hys : (yprog p).yieldShared = true := rfl
          simp only [hys, Bool.true_and, ite_true]
          exact Or.inr ⟨_, _, _, _, _, rfl, Or.inl hsw, ⟨rfl, rfl, hr, haux.allocs, rfl,
            haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
        · have e2f : (args.map (fetch regs)).any (yprog p).shared = false := Bool.eq_false_iff.mpr e2
          have hsh : (as != 0 && as != 4) = false := by
            cases hcc : (as != 0 && as != 4)
            · rfl
            · exfalso; apply e2
              rw [hA, ← Array.any_toList]; simp [SV.toVal, Prog.shared, yprog, hcc]
          simp only [hsh, Bool.false_or, beq_iff_eq] at hok
          subst hok
          have has : as = 0 ∨ as = 4 := by
            by_cases h0 : as = 0
            · exact Or.inl h0
            · by_cases h4 : as = 4
              · exact Or.inr h4
              · exfalso; simp [h0, h4] at hsh
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map, SV.toVal, List.toArray]
          rw [c_lifetime_priv hlife has]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, haux.priv⟩⟩
      · split
        · rename_i _ hpriv
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hpriv
          obtain ⟨⟨⟨rfl, hlo⟩, hhi⟩, hnsa⟩ := hpriv
          refine wp_pure fun _ => ?_
          obtain ⟨_, dir, restNm, hsp⟩ := isLifetime_split hlife
          have hnsa' : p.sharedAlloc al = false := by rw [← hc.2.2]; exact hnsa
          have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
            rw [hA, ← Array.any_toList]
            simp [SV.toVal, Prog.shared, yprog, hnsa']
          have hloc := priv_loc_ok (off := (off.val e.V 64).toInt) haux.priv hlo hhi
          obtain ⟨m', hm', hpr'⟩ := priv_lifetime_ok (start := dir == "start")
            (sz := u64 (sz.val e.V w)) (off := (off.val e.V 64).toInt) haux.priv hlo hhi
          have hcall : (Concrete.ops c.L c.ftz).call ctx name rty
              #[.int w (u64 (sz.val e.V w)), .ptr 0 ⟨al, (off.val e.V 64).toInt⟩] pm =
              .ok (none, { pm with mem := m' }) := by
            have hval : (#[Val.int w (u64 (sz.val e.V w)), .ptr 0 ⟨al, (off.val e.V 64).toInt⟩]).mapM pm.val =
                .ok #[.int w (u64 (sz.val e.V w)), .ptr 0 ⟨al - s.priv.base + firstId, (off.val e.V 64).toInt⟩] := by
              rw [Array.mapM_eq_mapM_toList]
              simp [Concrete.Priv.val, hloc]; rfl
            simp only [Concrete.ops, hval, bind, Except.bind, Concrete.call, hsp]
            simp [hm', pure, Except.pure]; rfl
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map, SV.toVal, List.toArray]
          rw [hcall, isLifetimeStart_eq hsp]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, hpr'⟩⟩
        · exact wp_unsup
    · exact wp_unsup
  have hlifef : isLifetime name = false := Bool.eq_false_iff.mpr hlife
  simp only [hlifef, Bool.false_eq_true, ↓reduceIte]
  by_cases hms : isMemset name = true
  · -- llvm.memset
    simp only [hms, ↓reduceIte]
    split
    · rename_i as al off bv w n rest
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨h0, hw⟩, hnlt⟩, has3⟩, hrest⟩ := hok
      have hrest' : rest.all notPtr = true := hrest
      have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hnlt (Nat.pow_le_pow_right (by omega) hw)
      have hnu64 : u64 ((Arg.imm n).val e.V w) = UInt64.ofNat n := u64_ofNat_lt hnlt hw
      have hrest_nosh : (rest.map (SV.toVal e.V)).any (yprog p).shared = false := by
        have h1 : ∀ l : List SV, l.all notPtr = true → (l.map (SV.toVal e.V)).any (yprog p).shared = false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hl
            simp only [List.map_cons, List.any_cons, ih hl.2, Bool.or_false]
            cases x with
            | ptr => simp [notPtr] at hl
            | int => rfl
            | flt => rfl
            | unset => rfl
        exact h1 rest hrest'
      obtain ⟨hms_sw, hno, _⟩ := isMemset_split hms
      by_cases has0 : as = 0
      · subst has0
        simp only [beq_self_eq_true, ↓reduceIte]
        refine wp_if_unsup fun hnsa => ?_
        have hnsa' : p.sharedAlloc al = false := by rw [← hc.2.2]; simpa using hnsa
        have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
          rw [hA, ← Array.any_toList]
          simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, hrest_nosh, Bool.or_false]
          simp [Prog.shared, yprog, hnsa']
        split
        · rename_i hn0
          have hn0' : n = 0 := by simpa using hn0
          subst hn0'
          refine wp_if_unsup fun hlocOk => wp_pure fun _ => ?_
          have hloc : ∃ q, pm.loc ⟨al, (off.val e.V 64).toInt⟩ = .ok q := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlocOk
            rcases hlocOk with hlt | ⟨hlo, hhi⟩
            · exact ⟨_, priv_loc_lt_firstId hlt⟩
            · exact ⟨_, priv_loc_ok haux.priv hlo hhi⟩
          obtain ⟨q, hq⟩ := hloc
          have hcall := c_memset_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
            (V := e.V) (w := w) (bv := u64 (bv.val e.V 8)) (n := 0) (m' := pm.mem)
            hms hrest' hn64 hq (by simp [Concrete.memset, pure, Except.pure])
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map_cons, SV.toVal, hnu64]
          rw [hcall]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, haux.priv⟩⟩
        · rename_i hn0
          have hn_pos : 0 < n := Nat.pos_of_ne_zero (by simpa using hn0)
          refine wp_pure fun _ => ?_
          refine ⟨hn_pos, hn64, haux.priv, fun pm' sp' ⟨q, hq, m', hm', hpm'⟩ hpr' => ?_⟩
          subst hpm'
          have hcall := c_memset_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
            (V := e.V) (w := w) (bv := u64 (bv.val e.V 8)) (n := n) (m' := m')
            hms hrest' hn64 hq hm'
          unfold Eval.step
          simp only [hci, e1, e2f, e3, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map_cons, SV.toVal, hnu64]
          rw [hcall]
          exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, hpr'⟩⟩
      · have has0f : (as == 0) = false := beq_false_of_ne has0
        have has_pos : 0 < as := Nat.pos_of_ne_zero has0
        have e2t : (args.map (fetch regs)).any (yprog p).shared = true := by
          rw [hA, ← Array.any_toList]
          simp [SV.toVal, Prog.shared, yprog, has0, show as ≠ 4 by omega]
        simp only [has0f, Bool.false_eq_true, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0
          simp only [beq_self_eq_true, ↓reduceIte]
          refine wp_pure fun _ => ?_
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2t, Bool.false_eq_true, ite_false]
          have hys : (yprog p).yieldShared = true := rfl
          simp only [hys, Bool.true_and, ite_true]
          refine Or.inr ⟨_, _, _, _, _, rfl, Or.inr ⟨Or.inr (Or.inr hms_sw), hno, w, ?_⟩,
            ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
          rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
          refine wp_pure fun _ => ?_
          refine ⟨hn_pos, hn64, ?_⟩
          cases as with
          | zero => exact absurd rfl has0
          | succ as' =>
            refine ⟨has_pos, has3,
              ⟨ctx, s.fn, s.pc + 1, regs, allocs, s.rdst, stack, s.depth, steps + 1, notes, dst⟩,
              name, rty, args.map (fetch regs), line, w, ?_, hms_sw, hno,
              ?_, ?_, ?_, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
            · unfold Eval.step
              simp only [hci, e1, e2t, Bool.false_eq_true, ite_false]
              have hys : (yprog p).yieldShared = true := rfl
              simp only [hys, Bool.true_and, ite_true]
            · rw [hA]; simp [SV.toVal]
            · rw [hA]; simp [SV.toVal]
            · rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
    · exact wp_unsup
  have hmsf : isMemset name = false := Bool.eq_false_iff.mpr hms
  simp only [hmsf, Bool.false_eq_true, ↓reduceIte]
  by_cases hmc : isMemcpy name = true
  · -- llvm.memcpy / memmove
    simp only [hmc, ↓reduceIte]
    split
    · rename_i asD alD offD asS alS offS w n rest
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨h0, hw⟩, hnlt⟩, hasD3⟩, hasS3⟩, hrest⟩ := hok
      have hrest' : rest.all notPtr = true := hrest
      have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hnlt (Nat.pow_le_pow_right (by omega) hw)
      have hnu64 : u64 ((Arg.imm n).val e.V w) = UInt64.ofNat n := u64_ofNat_lt hnlt hw
      have hrest_nosh : (rest.map (SV.toVal e.V)).any (yprog p).shared = false := by
        have h1 : ∀ l : List SV, l.all notPtr = true → (l.map (SV.toVal e.V)).any (yprog p).shared = false := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hl
            simp only [List.map_cons, List.any_cons, ih hl.2, Bool.or_false]
            cases x with
            | ptr => simp [notPtr] at hl
            | int => rfl
            | flt => rfl
            | unset => rfl
        exact h1 rest hrest'
      obtain ⟨hmc_sw, hnms, hno, _⟩ := isMemcpy_split hmc
      refine wp_cond_unsup fun hD_nsa => ?_
      refine wp_cond_unsup fun hS_nsa => ?_
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte]
        refine wp_cond_unsup fun hD_loc => ?_
        refine wp_cond_unsup fun hS_loc => wp_pure fun _ => ?_
        by_cases hboth : asD = 0 ∧ asS = 0
        · obtain ⟨rfl, rfl⟩ := hboth
          have hnsaD : p.sharedAlloc alD = false := by
            rw [← hc.2.2]; simpa using hD_nsa rfl
          have hnsaS : p.sharedAlloc alS = false := by
            rw [← hc.2.2]; simpa using hS_nsa rfl
          have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
            rw [hA, ← Array.any_toList]
            simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, hrest_nosh, Bool.or_false]
            simp [Prog.shared, yprog, hnsaD, hnsaS]
          have hlocD : ∃ qD, pm.loc ⟨alD, (offD.val e.V 64).toInt⟩ = .ok qD := by
            have h := hD_loc rfl
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with hlt | ⟨hlo, hhi⟩
            · exact ⟨_, priv_loc_lt_firstId hlt⟩
            · exact ⟨_, priv_loc_ok haux.priv hlo hhi⟩
          have hlocS : ∃ qS, pm.loc ⟨alS, (offS.val e.V 64).toInt⟩ = .ok qS := by
            have h := hS_loc rfl
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            rcases h with hlt | ⟨hlo, hhi⟩
            · exact ⟨_, priv_loc_lt_firstId hlt⟩
            · exact ⟨_, priv_loc_ok haux.priv hlo hhi⟩
          obtain ⟨qD, hqD⟩ := hlocD
          obtain ⟨qS, hqS⟩ := hlocS
          have hcall := c_memcpy_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
            (V := e.V) (w := w) (n := 0) (m' := pm.mem)
            hmc hrest' hn64 hqD hqS (by simp [Concrete.memcpy, pure, Except.pure])
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2f, e3, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [hA]
          simp only [List.map_cons, SV.toVal, hnu64]
          rw [hcall]
          exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
            by simp only; omega, haux.priv⟩⟩
        · have e2t : (args.map (fetch regs)).any (yprog p).shared = true := by
            rw [hA, ← Array.any_toList]
            by_cases hD0 : asD = 0
            · have hS0 : asS ≠ 0 := fun h => hboth ⟨hD0, h⟩
              simp [SV.toVal, Prog.shared, yprog, hS0, show asS ≠ 4 by omega]
            · simp [SV.toVal, Prog.shared, yprog, hD0, show asD ≠ 4 by omega]
          show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
          unfold Eval.step
          simp only [hci, e1, e2t, Bool.false_eq_true, ite_false]
          have hys : (yprog p).yieldShared = true := rfl
          simp only [hys, Bool.true_and, ite_true]
          refine Or.inr ⟨_, _, _, _, _, rfl, Or.inr ⟨?_, hno, w, ?_⟩,
            ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
          · rcases hmc_sw with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
          · rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
        refine wp_cond_unsup fun hi8 => wp_pure fun _ => ?_
        refine ⟨hn_pos, hn64, ?_⟩
        have hshared : (0 < asD ∨ 0 < asS) →
            asD ≤ 3 ∧ asS ≤ 3 ∧ (0 < asD ∨ 0 < asS) ∧
            ((asD == 0) != (asS == 0) → (c.L.info (.int 8)).toOption.map (·.alloc) = some 1) ∧
            ∃ t' name rty vs line w,
              Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
                ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm () =
                .stop (.call name rty vs line) t' pm () ∧
              (name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true) ∧
              name.startsWith "llvm.memset" = false ∧ notOtherCall name ∧
              vs[0]? = some (.ptr asD ⟨alD, (offD.val e.V 64).toInt⟩) ∧
              vs[1]? = some (.ptr asS ⟨alS, (offS.val e.V 64).toInt⟩) ∧
              vs[2]? = some (.int w (UInt64.ofNat n)) ∧
              ThOK e.V { s with pc := s.pc + 1, steps := s.steps + 1 } t' pm := by
          intro hpos
          have e2t : (args.map (fetch regs)).any (yprog p).shared = true := by
            rw [hA, ← Array.any_toList]
            rcases hpos with hD | hS
            · simp [SV.toVal, Prog.shared, yprog, Nat.ne_of_gt hD, show asD ≠ 4 by omega]
            · simp [SV.toVal, Prog.shared, yprog, Nat.ne_of_gt hS, show asS ≠ 4 by omega]
          refine ⟨hasD3, hasS3, hpos, fun hdiff => by simpa using hi8 hdiff,
            ⟨ctx, s.fn, s.pc + 1, regs, allocs, s.rdst, stack, s.depth, steps + 1, notes, dst⟩,
            name, rty, args.map (fetch regs), line, w, ?_, hmc_sw, hnms, hno,
            ?_, ?_, ?_, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
          · unfold Eval.step
            simp only [hci, e1, e2t, Bool.false_eq_true, ite_false]
            have hys : (yprog p).yieldShared = true := rfl
            simp only [hys, Bool.true_and, ite_true]
          · rw [hA]; simp [SV.toVal]
          · rw [hA]; simp [SV.toVal]
          · rw [hA]; simp only [List.map_cons, SV.toVal, hnu64]; rfl
        cases asD with
        | zero =>
          cases asS with
          | zero =>
            have hnsaD : p.sharedAlloc alD = false := by
              rw [← hc.2.2]; simpa using hD_nsa rfl
            have hnsaS : p.sharedAlloc alS = false := by
              rw [← hc.2.2]; simpa using hS_nsa rfl
            have e2f : (args.map (fetch regs)).any (yprog p).shared = false := by
              rw [hA, ← Array.any_toList]
              simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, hrest_nosh, Bool.or_false]
              simp [Prog.shared, yprog, hnsaD, hnsaS]
            refine ⟨haux.priv, fun pm' sp' ⟨qD, qS, hqD, hqS, m', hm', hpm'⟩ hpr' => ?_⟩
            subst hpm'
            have hcall := c_memcpy_priv (L := c.L) (ftz := c.ftz) (ctx := ctx) (rty := rty)
              (V := e.V) (w := w) (n := n) (m' := m')
              hmc hrest' hn64 hqD hqS hm'
            unfold Eval.step
            simp only [hci, e1, e2f, e3, Bool.and_false, Bool.false_eq_true, ite_false]
            rw [hA]
            simp only [List.map_cons, SV.toVal, hnu64]
            rw [hcall]
            exact ⟨_, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
              by simp only; omega, hpr'⟩⟩
          | succ asS' => exact hshared (Or.inr (Nat.succ_pos _))
        | succ asD' => exact hshared (Or.inl (Nat.succ_pos _))
    · exact wp_unsup
  have hmcf : isMemcpy name = false := Bool.eq_false_iff.mpr hmc
  simp only [hmcf, Bool.false_eq_true, ↓reduceIte]
  by_cases hnop : isNop name = true
  · -- a no-op call
    simp only [hnop, ite_true]
    refine wp_if_unsup fun hn => ?_
    have hn' : svs.all notPtr = true := hn
    refine wp_pure fun g => ?_
    rw [hconc hn', hA, c_nop hnop (by
      rw [Array.mapM_eq_mapM_toList, mapM_val_self pm e.V hn']; rfl)]
    exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
      by simp only; omega, haux.priv⟩⟩
  have hnf : isNop name = false := Bool.eq_false_iff.mpr hnop
  simp only [hnf, Bool.false_eq_true, ite_false]
  split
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
        exact sim_put hr hsteps haux (by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv])
          _ _ _ _ _
      · rw [IntObl.call_fshl h0 hw hsp (isIntTy_eq hres)]
        have e3 : hi.val e.V w = x.val e.V w <<< sm.val e.V w := v3 G3
        have e4 : lo.val e.V w = y.val e.V w >>> tt.val e.V w := v4 G4
        have hrv : r.val e.V w = IntSpec.fshl (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
          rw [e5, e3, e4, e2, e1]; exact IntObl.fshl_nodes h0 _ _ _
        exact sim_put hr hsteps haux (by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv])
          _ _ _ _ _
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
        refine sim_put hr hsteps haux ?_ _ _ _ _ _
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
            refine sim_put hr hsteps haux ?_ _ _ _ _ _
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
              refine sim_put hr hsteps haux ?_ _ _ _ _ _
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
                refine sim_put hr hsteps haux ?_ _ _ _ _ _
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
                refine sim_put hr hsteps haux ?_ _ _ _ _ _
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
                  refine sim_put hr hsteps haux ?_ _ _ _ _ _
                  show Val.int w _ = Val.int w (u64 (r.val e.V w))
                  rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool]
                  simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]
              · exact wp_unsup
            · -- air.convert[.sat].* or extMore
              split
              · rename_i sat dk dt sk hconv
                refine wp_extConvert (ctx := ctx) e pm hconv fun sv s1 h1 v1 g => ?_
                obtain ⟨hn, v', hcall, hsv⟩ := v1 g
                rw [hconc hn, hA, hcall]
                exact sim_put hr hsteps haux hsv _ _ _ _ _
              · refine wp_extMore (ctx := ctx) e pm fun sv s1 h1 v1 g => ?_
                obtain ⟨hn, v', hcall, hsv⟩ := v1 g
                rw [hconc hn, hA, hcall]
                exact sim_put hr hsteps haux hsv _ _ _ _ _

theorem tho_jump {V : Nat → PBV} {pm : Concrete.Priv} {s : STh} {ss' : Array SV} {regs : Array Val}
    {steps : Nat} (hsteps : steps ≤ s.steps) {allocs : List Val} {stack : List Frame}
    (haux : ThAux V s allocs stack pm) (pc : Nat) (h : RegsOK V ss' regs) (ctx : ThreadCtx)
    (n : UInt8) (pend : Nat) :
    ThOK V { s with pc, regs := ss', steps := s.steps + 1 }
      ⟨ctx, s.fn, pc, regs, allocs, s.rdst, stack, s.depth, steps + 1, n, pend⟩ pm :=
  ⟨rfl, rfl, h, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩

include hc in
theorem sim_br {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ed : Edge} {dst line : Nat}
    {note : UInt8} (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.br ed, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  refine wp_bind (wp_bind (wp_movesS e hr ed.moves fun ss' h' => wp_pure (wp_pure fun g => ?_)))
  unfold Eval.step
  simp only [hci]
  exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩

theorem imm_bit {V : Nat → PBV} (b : Nat) : (u64 ((Arg.imm b).val V 1) &&& 1 != 0) = decide (b % 2 = 1) := by
  rw [Symb.SymEval.u64_bit, lsb_imm]

include hc in
theorem sim_condbr {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd : Opnd} {te fe : Edge}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.condbr cnd te fe, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
      exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
    · simp only [hb, decide_false, ite_false] at h' ⊢
      exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
  · rename_i x _
    have hcb := hcv' _ rfl
    refine wp_bind (wp_bind (wp_movesS e hr _ fun st ht' => wp_pure (wp_bind (wp_bind
      (wp_movesS e hr _ fun sf hf => wp_pure (wp_pure fun g => ?_))))))
    unfold Eval.step
    simp only [hci, hcb, Symb.SymEval.u64_bit]
    simp only [StepSim]
    cases (x.val e.V 1).getLsbD 0
    · exact ⟨_, rfl, tho_jump hsteps haux _ hf _ _ _⟩
    · exact ⟨_, rfl, tho_jump hsteps haux _ ht' _ _ _⟩
  · exact wp_unsup

private def SwitchCasesOK (V : Nat → PBV) (s : STh) (regs : Array Val) (x : Arg) (w : Nat) :
    List (UInt64 × Edge) → List (Arg × STh) → Prop
  | [], [] => True
  | (v, ed) :: cs, (cnd, th) :: scs =>
      (holds V cnd ↔ v = u64 (x.val V w)) ∧
      th.fn = s.fn ∧ th.pc = ed.pc ∧ RegsOK V th.regs (applyMoves regs ed.moves) ∧
      th.allocs = s.allocs ∧ th.rdst = s.rdst ∧ th.stack = s.stack ∧
      th.depth = s.depth ∧ th.steps = s.steps + 1 ∧ th.priv = s.priv ∧
      SwitchCasesOK V s regs x w cs scs
  | _, _ => False

private theorem switchTarget_ok {V : Nat → PBV} {s : STh} {regs : Array Val} {x : Arg} {w : Nat}
    {dflt : Edge} {dfltTh : STh}
    {steps : Nat} (hsteps : steps ≤ s.steps) {allocs : List Val} {stack : List Frame}
    {pm : Concrete.Priv} (haux : ThAux V s allocs stack pm) (ctx : ThreadCtx) (n : UInt8) (pend : Nat)
    (hdflt : ThOK V dfltTh ⟨ctx, s.fn, dflt.pc, applyMoves regs dflt.moves, allocs, s.rdst, stack,
      s.depth, steps + 1, n, pend⟩ pm) :
    ∀ {cs : List (UInt64 × Edge)} {scs : List (Arg × STh)},
    SwitchCasesOK V s regs x w cs scs →
    ThOK V (switchTarget V scs dfltTh)
      ⟨ctx, s.fn, ((cs.find? (·.1 == u64 (x.val V w))).elim dflt (·.2)).pc,
        applyMoves regs ((cs.find? (·.1 == u64 (x.val V w))).elim dflt (·.2)).moves,
        allocs, s.rdst, stack, s.depth, steps + 1, n, pend⟩ pm
  | [], [], _ => hdflt
  | (v, ed) :: cs, (cnd, th) :: scs, ⟨hiff, hfn, hpc, hrg, hall, hrd, hst, hdp, hstp, hpr, hrest⟩ => by
    simp only [switchTarget, List.find?_cons]
    by_cases hv : v = u64 (x.val V w)
    · have hc : (cnd.val V 1).getLsbD 0 = true := hiff.mpr hv
      simp only [hc, ↓reduceIte, hv, beq_self_eq_true, Option.elim_some]
      exact ⟨hfn.symm, hpc.symm, hrg, hall ▸ haux.allocs, hrd.symm, hst ▸ haux.stack,
        hdp.symm, by simp only [hstp]; omega, hpr ▸ haux.priv⟩
    · have hc : (cnd.val V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr fun h => hv (hiff.mp h)
      have hbf : (v == u64 (x.val V w)) = false := beq_false_of_ne hv
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hbf]
      exact switchTarget_ok hsteps haux ctx n pend hdflt hrest
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem wp_switchCases (e : SEnv) {s : STh} {regs : Array Val} (hr : RegsOK e.V s.regs regs)
    {x : Arg} {w : Nat} (hw : w ≤ 64) :
    ∀ (cs : List (UInt64 × Edge)) {ss : SS} {Q : List (Arg × STh) → SS → Prop},
    (∀ scs ss', SLe ss ss' → (Good e ss' → SwitchCasesOK e.V s regs x w cs scs) → Q scs ss') →
    Wp (cs.mapM fun (v, ed) => do
      let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
      pure (cond, ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh))) ss Q := by
  intro cs
  induction cs with
  | nil => intro ss Q k; exact wp_pure (k [] ss (SLe.refl ss) fun _ => trivial)
  | cons ve cs ih =>
    obtain ⟨v, ed⟩ := ve
    intro ss Q k
    simp only [List.mapM_cons]
    have hstep : ∀ (cond : Arg) (s1 : SS), SLe ss s1 →
        (Good e s1 → (holds e.V cond ↔ v = u64 (x.val e.V w))) →
        Wp (do
            let th ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh)
            pure (cond, th)) s1
          (fun a s1' => Wp (do
            let xs ← cs.mapM fun (v, ed) => do
              let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
              pure (cond, ← (do pure { s with pc := ed.pc, regs := ← movesS s.regs ed.moves, steps := s.steps + 1 } : SM STh))
            pure (a :: xs)) s1' Q) := by
      intro cond s1 h1 hc1
      refine wp_bind (wp_bind (wp_movesS e hr ed.moves fun ss' h' => wp_pure (wp_pure ?_)))
      refine wp_bind (ih fun scs s2 h2 hscs => wp_pure (k ((cond, { s with pc := ed.pc, regs := ss', steps := s.steps + 1 }) :: scs)
        s2 (h1.trans h2) fun g =>
          ⟨hc1 (g.mono h2), rfl, rfl, h', rfl, rfl, rfl, rfl, rfl, rfl, hscs g⟩))
    refine wp_bind ?_
    by_cases hv : v.toNat < 2 ^ w
    · simp only [hv, ↓reduceIte]
      refine wp_bind (wp_eqN e fun cond s1 h1 v1 => hstep cond s1 h1 fun g => ?_)
      rw [v1 g]
      have hxlt : (x.val e.V w).toNat < 2 ^ w := BitVec.isLt _
      have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      constructor
      · intro heq
        apply UInt64.toNat_inj.mp
        have h1 := congrArg BitVec.toNat heq
        simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h1
        simp only [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (x.val e.V w).toNat < 2 ^ 64)]
        exact h1.symm
      · intro heq
        apply BitVec.eq_of_toNat_eq
        have h1 := congrArg UInt64.toNat heq
        simp only [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (x.val e.V w).toNat < 2 ^ 64)] at h1
        simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
        exact h1.symm
    · simp only [hv, ↓reduceIte]
      refine wp_bind (wp_pure (hstep (.imm 0) ss (SLe.refl ss) fun _ => ?_))
      have hxlt : (x.val e.V w).toNat < 2 ^ w := BitVec.isLt _
      have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
      have hne : v ≠ u64 (x.val e.V w) := by
        intro heq
        have h1 := congrArg UInt64.toNat heq
        simp only [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (x.val e.V w).toNat < 2 ^ 64)] at h1
        omega
      exact ⟨fun h => by simp [holds, Arg.val] at h, fun h => absurd h hne⟩

private theorem array_find?_eq_toList {α : Type} (a : Array α) (f : α → Bool) :
    a.find? f = a.toList.find? f :=
  Array.find?_toList.symm

include hc in
theorem sim_switch {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd : Opnd} {dflt : Edge}
    {cs : Array (UInt64 × Edge)} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.switch cnd dflt cs, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
    exact Or.inl ⟨_, _, rfl, tho_jump hsteps haux _ h' _ _ _⟩
  · rename_i w x _
    have hcb : fetch regs cnd = _ := hcv
    refine wp_if_unsup fun hw => ?_
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
    refine wp_bind (wp_switchCases e hr hw.2 cs.toList fun scs s1 h1 hscs =>
      wp_bind (wp_bind (wp_movesS e hr dflt.moves fun dss' hd' => wp_pure (wp_pure fun g => ?_))))
    unfold Eval.step
    simp only [hci, hcb, StepSim, List.toList_toArray, array_find?_eq_toList]
    exact ⟨_, rfl, switchTarget_ok hsteps haux ctx notes pend
      (tho_jump hsteps haux dflt.pc hd' ctx notes pend) (hscs g)⟩
  · exact wp_unsup

include hc in
theorem sim_ret {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v : Option Opnd}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ret v, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step
  simp only [hins]
  have hpr' := priv_free_fold_ok c.L c.ftz haux.allocs haux.priv
  have hret : ∀ (rv : Option SV) (huns : (v.map (fetch regs)).any isUnset = false)
      (hrv : match rv, v.map (fetch regs) with
        | none, none => True
        | some x, some y => SVOK e.V x y
        | _, _ => False),
      StepSim e.V c pm
        (match s.stack with
          | [] => .done
          | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
            let cregs' := match rv with
              | some x => cregs.setIfInBounds s.rdst x
              | none => cregs
            .next ⟨cf, cpc, cregs', calloc, cdst, rest, s.depth - 1, s.steps + 1,
              s.allocs.foldl (fun sp al => sp.setLive al false) s.priv⟩)
        (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook
          ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩ pm ()) := by
    intro rv huns hrv
    unfold Eval.step
    simp only [hci, huns, Bool.false_eq_true, ite_false]
    have hstk := haux.stack
    cases hs : s.stack with
    | nil =>
      rw [hs] at hstk
      cases stack with
      | nil => exact ⟨_, _, _, rfl⟩
      | cons => exact hstk.elim
    | cons sf srest =>
      obtain ⟨cf, cpc, cregs, calloc, cdst⟩ := sf
      rw [hs] at hstk
      cases stack with
      | nil => exact hstk.elim
      | cons f frest =>
        obtain ⟨cf', cpc', cregs', calloc', cdst'⟩ := f
        obtain ⟨⟨hfn, hpc, hrg, hall, hrd⟩, hrest⟩ := hstk
        simp only at hfn hpc hrg hall hrd
        subst hfn hpc hrd
        cases v with
        | none =>
          cases rv with
          | none =>
            exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hrg, hall, rfl, hrest, rfl, by simp only; omega, hpr'⟩⟩
          | some _ => exact hrv.elim
        | some o =>
          cases rv with
          | none => exact hrv.elim
          | some x =>
            exact Or.inl ⟨_, _, rfl, ⟨rfl, rfl, hrg.set hrv s.rdst, hall, rfl, hrest, rfl,
              by simp only; omega, hpr'⟩⟩
  cases v with
  | none =>
    refine wp_bind (wp_pure ?_)
    cases hs : s.stack with
    | nil => exact wp_pure fun _ => by simpa [hs] using hret none rfl trivial
    | cons sf srest => exact wp_pure fun _ => by simpa [hs] using hret none rfl trivial
  | some o =>
    refine wp_bind (wp_bind (wp_fetch e hr o fun sv hu hv => wp_pure ?_))
    obtain ⟨hu', -⟩ := svok_clean hv hu
    cases hs : s.stack with
    | nil => exact wp_pure fun _ => by simpa [hs] using hret (some sv) (by simp [hu']) hv
    | cons sf srest => exact wp_pure fun _ => by simpa [hs] using hret (some sv) (by simp [hu']) hv

omit hc in
theorem sim_fault {s : STh} {t : Thread} {f : Fault}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fault f, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  unfold step
  simp only [hins]
  split
  · exact wp_unsup
  · exact wp_pure fun _ => trivial

include hc in
theorem sim_sync {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {k : Sync} {rty : Ty}
    {args : Array Opnd} {prio dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.sync k rty args prio, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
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
      exact ⟨_, _, rfl, ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl,
        by simp only; omega, haux.priv⟩⟩
  | _ => simp only [hins]; exact wp_unsup

include hc in
/-- One step, instruction by instruction. -/
theorem step_wp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  generalize hins : (c.fns.getD s.fn default).code.getD s.pc default = ins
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
  | alloca => exact sim_alloca hc e pm ht hins
  | call => exact sim_call hc e pm ht hins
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
theorem step_sim {c : Code} {p : Eval.Prog}
    (hc : c.fns = p.fns ∧ c.maxDepth = p.maxDepth ∧ c.sharedAlloc = p.sharedAlloc)
    {s : STh} {ss ss' : SS} {o : SOut} (h : (step c s).run ss = .ok (o, ss'))
    {V : Nat → PBV} {m0 mf : Loc → UInt8} (hV : ss'.dag.Cons V m0 mf)
    (hob : ∀ x ∈ ss'.obls, holds V x.1)
    {t : Thread} {pm : Concrete.Priv} (ht : ThOK V s t pm) :
    ss.dag.Sub ss'.dag ∧ (∀ x ∈ ss.obls, x ∈ ss'.obls) ∧
    StepSim V c pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook t pm ()) := by
  obtain ⟨hle, hq⟩ := step_wp hc ⟨V, m0, mf⟩ pm ht o ss' h
  exact ⟨hle.sub, hle.obl, hq ⟨hV, hob⟩⟩

end AIRLean.Prove
