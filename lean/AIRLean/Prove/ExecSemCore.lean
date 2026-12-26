import AIRLean.Prove.DagSem
import AIRLean.Prove.FloatBounds
import AIRLean.Prove.ExecSemAux
import AIRLean.Symb.SymEvalAux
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

mutual
/-- A symbolic value and a concrete one under `V` (mutually recursive with lists for vectors and
aggregates). -/
def SVOK (V : Nat → PBV) : SV → Val → Prop
  | .int w a, x => x = .int w (u64 (a.val V w))
  | .flt k a, x => x = .flt k (u64 (a.val V k.bits))
  | .ptr as al off, x => x = .ptr as ⟨al, (off.val V 64).toInt⟩
  | .vec es, .vec xs => SVsOK V es xs.toList
  | .agg fs, .agg xs => SVsOK V fs xs.toList
  | .unset, _ => True
  | _, _ => False

/-- The symbolic values `ss` give the values `vs`, one by one. -/
def SVsOK (V : Nat → PBV) : List SV → List Val → Prop
  | [], [] => True
  | a :: as, b :: bs => SVOK V a b ∧ SVsOK V as bs
  | _, _ => False
end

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
  | .barrier prio line s' _, out => ∃ t' args,
      out = .stop (.barrier false args prio line) t' pm () ∧ ThOK V s' t' pm
  | .coll site prio coll args dst s', out =>
      ∃ t' cargs,
        ((coll = { kind := .sync } ∧ args = #[] ∧ dst = none ∧
          ∃ bargs, out = .stop (.barrier true bargs prio site) t' pm ()) ∨
         (∃ name rty consts,
           out = .stop (.simd name rty cargs consts prio site) t' pm () ∧
           GroupEval.collOf name rty consts c.ftz = .ok coll ∧
           SVsOK V args.toList cargs.toList ∧
           ((rty == .void) = true → dst = none) ∧
           ((rty == .void) = false → dst = some t'.pending))) ∧
        ThOK V s' t' pm
  | .matLoad ety n p0 p1 dst s', out =>
      2 ≤ n ∧ (∃ k, ety = .float k ∧ k ≠ .double) ∧
      ∃ t' name rty vs line as al off0 off1 d0 d1,
        out = .stop (.call name rty vs line) t' pm () ∧
        name.startsWith "llvm.lifetime" = false ∧
        name.startsWith "air.simdgroup_matrix_8x8_load" = true ∧
        rty = .vec n ety ∧
        p0 = .ptr as al off0 ∧ p1 = .ptr as al off1 ∧
        0 < as ∧ as ≤ 3 ∧
        (Concrete.codec c.L c.ftz).size ety > 0 ∧
        (∃ po : Int, vs[0]? = some (.ptr as ⟨al, po⟩) ∧
          Group.matOffsets (t'.ctx.tidx % Group.SIMD) ((Concrete.codec c.L c.ftz).size ety) (vs.extract 1 vs.size) = .ok (d0, d1) ∧
          po + d0 = (off0.val V 64).toInt ∧ po + d1 = (off1.val V 64).toInt) ∧
        ThOK V s' t' pm ∧ t'.pending = dst
  | .matStore ety v0 v1 p0 p1 s', out =>
      (∃ k, ety = .float k ∧ k ≠ .double) ∧
      ∃ t' name rty vs line as al off0 off1 d0 d1 es,
        out = .stop (.call name rty vs line) t' pm () ∧
        name.startsWith "llvm.lifetime" = false ∧
        name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
        name.startsWith "air.simdgroup_matrix_8x8_store" = true ∧
        vs[0]? = some (.vec es) ∧
        es[0]? >>= Group.leafTy = some ety ∧
        SVOK V v0 (es.getD 0 default) ∧ SVOK V v1 (es.getD 1 default) ∧
        p0 = .ptr as al off0 ∧ p1 = .ptr as al off1 ∧
        0 < as ∧ as ≤ 3 ∧
        (Concrete.codec c.L c.ftz).size ety > 0 ∧
        (∃ po : Int, vs[1]? = some (.ptr as ⟨al, po⟩) ∧
          Group.matOffsets (t'.ctx.tidx % Group.SIMD) ((Concrete.codec c.L c.ftz).size ety) (vs.extract 2 vs.size) = .ok (d0, d1) ∧
          po + d0 = (off0.val V 64).toInt ∧ po + d1 = (off1.val V 64).toInt) ∧
        ThOK V s' t' pm
  | .done, out => ∃ t' rv pm', out = .stop (.done rv) t' pm' ()
  | .fault _, _ => True

/-- The interpreter's program for a threadgroup run: shared accesses yield. -/
def yprog (p : Eval.Prog) : Eval.Prog := { p with yieldShared := true }

/-! ## Registers -/

theorem SVsOK.length {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    svs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (SVsOK.length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem SVsOK.getElem {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    ∀ i (h1 : i < svs.length) (h2 : i < vs.length), SVOK V svs[i] vs[i]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | a :: as, b :: bs, h, 0, _, _ => h.1
  | _ :: as, _ :: bs, h, i + 1, h1, h2 =>
    SVsOK.getElem h.2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem svsOK_of_getElem {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val},
    svs.length = vs.length →
    (∀ i (h1 : i < svs.length) (h2 : i < vs.length), SVOK V svs[i] vs[i]) →
    SVsOK V svs vs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, hlen, hall =>
    ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),
     svsOK_of_getElem (Nat.succ.inj hlen) fun i h1 h2 =>
       hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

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

private theorem ofValList_ok_pred {P : Val → Prop}
    (h1 : ∀ v sv, P v → SV.ofVal v = some sv → SVOK V sv v) :
    ∀ {vs : List Val} {svs : List SV}, (∀ x ∈ vs, P x) →
      SV.ofVal.ofValList vs = some svs → SVsOK V svs vs
  | [], _, _, h => by simp only [SV.ofVal.ofValList, Option.some.injEq] at h; subst h; trivial
  | v :: vs, _, hp, h => by
    simp only [SV.ofVal.ofValList] at h
    obtain ⟨s, hv, h2⟩ := ProofUtil.option_bind_some h
    obtain ⟨ss, hl, h3⟩ := ProofUtil.option_bind_some h2
    cases h3
    exact ⟨h1 v s (hp v (.head _)) hv, ofValList_ok_pred h1 (fun y hy => hp y (.tail _ hy)) hl⟩

theorem ofVal_ok : ∀ {v : Val} {sv : SV}, SV.ofVal v = some sv → SVOK V sv v
  | .int w b, sv, h => by
    simp only [SV.ofVal] at h; split at h
    · cases h; rename_i hw; show _ = _
      rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2.2]; simp
    · cases h
  | .flt k b, sv, h => by
    simp only [SV.ofVal] at h; split at h
    · cases h; rename_i hb; show _ = _
      rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; simp
    · cases h
  | .ptr as ⟨al, off⟩, sv, h => by
    simp only [SV.ofVal, offImm] at h; split at h
    · cases h; rename_i ho; show _ = _; congr 2
      have : (Arg.imm (off % 2 ^ 64).toNat).val V 64 = BitVec.ofInt 64 off :=
        BitVec.eq_of_toNat_eq (by simp only [Arg.val, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega)
      rw [this, BitVec.toInt_ofInt]
      exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
    · cases h
  | .vec es, sv, h => by
    simp only [SV.ofVal, Option.map_eq_some_iff] at h; obtain ⟨svs, hlist, rfl⟩ := h
    exact ofValList_ok_pred (P := fun x => sizeOf x < sizeOf (Val.vec es))
      (fun _ _ hlt hx => ofVal_ok hx)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; cases es; simp_all; omega) hlist
  | .agg fs, sv, h => by
    simp only [SV.ofVal, Option.map_eq_some_iff] at h; obtain ⟨svs, hlist, rfl⟩ := h
    exact ofValList_ok_pred (P := fun x => sizeOf x < sizeOf (Val.agg fs))
      (fun _ _ hlt hx => ofVal_ok hx)
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; cases fs; simp_all; omega) hlist
  | .poison _, sv, h | .undef _, sv, h => by simp only [SV.ofVal, Option.some.injEq] at h; subst h; trivial
  | .wide .., _, h => by simp [SV.ofVal] at h
termination_by v => sizeOf v
decreasing_by all_goals exact hlt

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
  obtain ⟨h8, hn8, hb8, hw⟩ := ProofUtil.fkind_layout_facts k
  simp only [Concrete.bitcast, Concrete.bitcastOk, Layout.resolve, Layout.info, layoutFuel, Layout.infoF, h8,
    bind, Except.bind, pure, Except.pure, beq_self_eq_true, Bool.and_self, ite_true]
  have he : L.encode (.float k) (.flt k b) (k.bits / 8) =
      .ok (putLE (zeros (k.bits / 8)) 0 b (k.bits / 8),
        fill ⟨Array.replicate (k.bits / 8) stUndef⟩ 0 stInit (k.bits / 8)) := by
    show L.writeF (255 + 1) _ _ _ _ 0 = _; simp [Layout.writeF, Layout.resolve, leafBits]; rfl
  rw [he]; show L.readF (255 + 1) _ _ _ 0 = _
  simp only [Layout.readF, Layout.resolve, leafSize, h8,
    anyEq_fillInit _ _ (by decide : stPoison ≠ stInit), anyEq_fillInit _ _ (by decide : stUndef ≠ stInit),
    Bool.false_eq_true, ite_false, readLeaf, hw, ite_true]
  congr 2; apply UInt64.toNat_inj.mp
  rw [Sem.toNat_and_mask _ _ hw, Sem.getLE_putLE _ _ _ _ hn8 (by simp [zeros, ByteArray.size]), hb8,
    UInt64.toNat_ofNat', Nat.mod_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hw))]

theorem bitcast_if (L : Layout) (k : FKind) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    Concrete.bitcast L (.int k.bits) (.float k) (.int k.bits b) = .ok (.flt k b) := by
  obtain ⟨h8, hn8, hb8, hw⟩ := ProofUtil.fkind_layout_facts k
  simp only [Concrete.bitcast, Concrete.bitcastOk, Layout.resolve, Layout.info, layoutFuel, Layout.infoF, h8,
    bind, Except.bind, pure, Except.pure, beq_self_eq_true, Bool.and_self, ite_true]
  have hm : b &&& mask k.bits = b :=
    UInt64.toNat_inj.mp (by rw [Sem.toNat_and_mask _ _ hw, Nat.mod_eq_of_lt hb])
  have he : L.encode (.int k.bits) (.int k.bits b) (k.bits / 8) =
      .ok (putLE (zeros (k.bits / 8)) 0 b (k.bits / 8),
        fill ⟨Array.replicate (k.bits / 8) stUndef⟩ 0 stInit (k.bits / 8)) := by
    show L.writeF (255 + 1) _ _ _ _ 0 = _; simp [Layout.writeF, Layout.resolve, leafBits, hw, hm, h8]; rfl
  rw [he]; show L.readF (255 + 1) _ _ _ 0 = _
  simp only [Layout.readF, Layout.resolve, leafSize,
    anyEq_fillInit _ _ (by decide : stPoison ≠ stInit), anyEq_fillInit _ _ (by decide : stUndef ≠ stInit),
    Bool.false_eq_true, ite_false, readLeaf]
  congr 2; apply UInt64.toNat_inj.mp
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
    {Q : SV → SS → Prop} (k : ∀ sv, sv.hasUnset = false → SVOK e.V sv (Eval.fetch vs o) → Q sv s) :
    Wp (fetchS ss o >>= fun v => defined v) s Q :=
  wp_bind (wp_fetchS e hr o fun sv h => by
    unfold defined
    split
    · exact wp_unsup
    · rename_i hu; exact wp_pure (k sv (Bool.eq_false_iff.mpr hu) h))

theorem wp_defined {sv : SV} {s : SS} {Q : SV → SS → Prop} (k : sv.hasUnset = false → Q sv s) :
    Wp (defined sv) s Q := by
  unfold defined
  split
  · exact wp_unsup
  · rename_i hu; exact wp_pure (k (Bool.eq_false_iff.mpr hu))

theorem wp_mapM_fetch {ss : Array SV} {vs : Array Val} (hr : RegsOK e.V ss vs) :
    ∀ (l : List Opnd) {s : SS} {Q : List SV → SS → Prop},
    (∀ svs, SVsOK e.V svs (l.map (Eval.fetch vs)) → (∀ sv ∈ svs, sv.hasUnset = false) → Q svs s) →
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

/-! ## Vector, aggregate, and flat bitcast helpers -/

section VecHelpers
variable (e : SEnv)

theorem wp_mapM_sm {α β : Type} {f : α → SM β} {R : α → β → Prop}
    (hf : ∀ a s (Q : β → SS → Prop),
      (∀ b s', SLe s s' → (Good e s' → R a b) → Q b s') → Wp (f a) s Q) :
    ∀ (xs : List α) {s : SS} {Q : List β → SS → Prop},
    (∀ ys s', SLe s s' → (Good e s' → ys.length = xs.length ∧
      ∀ i (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i]) → Q ys s') →
    Wp (xs.mapM f) s Q
  | [], s, Q, k => wp_pure (k [] s (SLe.refl s) fun _ => ⟨rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩)
  | x :: xs, s, Q, k => by
    simp only [List.mapM_cons]
    refine wp_bind (hf x s _ fun y s1 h1 hy =>
      wp_bind (wp_mapM_sm hf xs fun ys s2 h2 hys =>
        wp_pure (k (y :: ys) s2 (h1.trans h2) fun g => ?_)))
    obtain ⟨hlen, hall⟩ := hys g
    refine ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    cases i with
    | zero => exact hy (g.mono h2)
    | succ i => exact hall i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

theorem lsb_imm (V : Nat → PBV) (v : Nat) : ((Arg.imm v).val V 1).getLsbD 0 = decide (v % 2 = 1) := by
  show (BitVec.ofNat 1 v).getLsbD 0 = _
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

private theorem wp_iteSV_list {P : SV → Prop} (c : Arg)
    (hrec : ∀ (sa sb : SV) {va vb : Val}, P sa → SVOK e.V sa va → SVOK e.V sb vb →
      ∀ {s : SS} {Q : SV → SS → Prop},
      (∀ r s', SLe s s' → (Good e s' → SVOK e.V r (bif (c.val e.V 1).getLsbD 0 then va else vb)) → Q r s') →
      Wp (iteSV c sa sb) s Q) :
    ∀ (l1 l2 : List SV) (v1 v2 : List Val), (∀ x ∈ l1, P x) →
      SVsOK e.V l1 v1 → SVsOK e.V l2 v2 →
      ∀ {s : SS} {Q : List SV → SS → Prop},
      (∀ rs s', SLe s s' → (Good e s' → SVsOK e.V rs (bif (c.val e.V 1).getLsbD 0 then v1 else v2)) → Q rs s') →
      Wp (iteSV.iteSVList c l1 l2) s Q
  | [], [], [], [], _, _, _, s, _, k =>
    wp_pure (k [] s (SLe.refl s) fun _ => by cases (c.val e.V 1).getLsbD 0 <;> trivial)
  | x1 :: r1, x2 :: r2, _ :: _, _ :: _, hp, h1, h2, _, _, k => by
    unfold iteSV.iteSVList
    refine wp_bind (hrec x1 x2 (hp x1 (.head _)) h1.1 h2.1 fun r s1 h1s hr =>
      wp_bind (wp_iteSV_list c hrec r1 r2 _ _ (fun y hy => hp y (.tail _ hy)) h1.2 h2.2
        fun rs s2 h2s hrs => wp_pure (k (r :: rs) s2 (h1s.trans h2s) fun g => ?_)))
    have hr1 := hr (g.mono h2s); have hr2 := hrs g
    cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at hr1 hr2 ⊢ <;> exact ⟨hr1, hr2⟩
  | [], _ :: _, _, _, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, _ => by
    unfold iteSV.iteSVList; exact wp_unsup
  | [], [], _ :: _, _, _, h1, _, _, _, _ | [], [], _, _ :: _, _, _, h2, _, _, _
  | _ :: _, _ :: _, [], _, _, h1, _, _, _, _ | _ :: _, _ :: _, _, [], _, _, h2, _, _, _ => by
    first | exact h1.elim | exact h2.elim

theorem wp_iteSV (c : Arg) (sa sb : SV) {va vb : Val} (ha : SVOK e.V sa va) (hb : SVOK e.V sb vb)
    {s : SS} {Q : SV → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → SVOK e.V r (bif (c.val e.V 1).getLsbD 0 then va else vb)) → Q r s') :
    Wp (iteSV c sa sb) s Q := by
  match sa, sb with
  | .int w y, .int w' z =>
    unfold iteSV
    refine wp_if_unsup fun hw => wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
    simp only [beq_iff_eq] at hw; subst hw
    have ha : va = _ := ha; have hb : vb = _ := hb; subst ha hb
    show _ = _; rw [v1 g]; cases (c.val e.V 1).getLsbD 0 <;> rfl
  | .flt kf y, .flt kf' z =>
    unfold iteSV
    refine wp_if_unsup fun hw => wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
    have hkeq : kf = kf' := by cases kf <;> cases kf' <;> simp at hw <;> rfl
    subst hkeq; have ha : va = _ := ha; have hb : vb = _ := hb; subst ha hb
    show _ = _; rw [v1 g]; cases (c.val e.V 1).getLsbD 0 <;> rfl
  | .ptr as al y, .ptr as' al' z =>
    unfold iteSV; split
    · rename_i hw; simp only [Bool.and_eq_true, beq_iff_eq] at hw; obtain ⟨rfl, rfl⟩ := hw
      refine wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have ha : va = _ := ha; have hb : vb = _ := hb; subst ha hb
      show _ = _; rw [v1 g]; cases (c.val e.V 1).getLsbD 0 <;> rfl
    · split
      · rename_i _ v; refine wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        rw [lsb_imm]; by_cases hvb : v % 2 = 1 <;> simp [hvb, ha, hb]
      · exact wp_unsup
  | .vec xs, .vec ys =>
    cases va <;> try exact ha.elim
    cases vb <;> try exact hb.elim
    rename_i vas vbs; unfold iteSV; refine wp_if_unsup fun _ => ?_
    refine wp_bind (wp_iteSV_list e (P := fun x => sizeOf x < sizeOf (SV.vec xs)) c
      (fun x1 x2 {va vb} hlt => wp_iteSV c x1 x2) xs ys vas.toList vbs.toList
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_all; omega) ha hb fun rs s1 h1s hrs =>
        wp_pure (k (.vec rs) s1 h1s fun g => ?_))
    have h := hrs g; cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at h ⊢ <;> exact h
  | .agg xs, .agg ys =>
    cases va <;> try exact ha.elim
    cases vb <;> try exact hb.elim
    rename_i vas vbs; unfold iteSV; refine wp_if_unsup fun _ => ?_
    refine wp_bind (wp_iteSV_list e (P := fun x => sizeOf x < sizeOf (SV.agg xs)) c
      (fun x1 x2 {va vb} hlt => wp_iteSV c x1 x2) xs ys vas.toList vbs.toList
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_all; omega) ha hb fun rs s1 h1s hrs =>
        wp_pure (k (.agg rs) s1 h1s fun g => ?_))
    have h := hrs g; cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at h ⊢ <;> exact h
  | .int .., .flt .. | .int .., .ptr .. | .int .., .vec .. | .int .., .agg .. | .int .., .unset
  | .flt .., .int .. | .flt .., .ptr .. | .flt .., .vec .. | .flt .., .agg .. | .flt .., .unset
  | .ptr .., .int .. | .ptr .., .flt .. | .ptr .., .vec .. | .ptr .., .agg .. | .ptr .., .unset
  | .vec .., .int .. | .vec .., .flt .. | .vec .., .ptr .. | .vec .., .agg .. | .vec .., .unset
  | .agg .., .int .. | .agg .., .flt .. | .agg .., .ptr .. | .agg .., .vec .. | .agg .., .unset
  | .unset, _ => unfold iteSV; exact wp_unsup
termination_by sizeOf sa
decreasing_by all_goals exact hlt

theorem wp_extractSV :
    ∀ (sv : SV) (idx : List Nat) {v : Val}, SVOK e.V sv v →
    ∀ {s : SS} {Q : SV → SS → Prop},
    (∀ r s', SLe s s' → (Good e s' → ∃ v', extractVal v idx = .ok v' ∧ SVOK e.V r v') → Q r s') →
    Wp (extractSV sv idx) s Q
  | sv, [], v, hv, s, Q, k =>
    wp_pure (k sv s (SLe.refl s) fun _ => ⟨v, rfl, hv⟩)
  | .agg fs, i :: is, v, hv, s, Q, k => by
    cases v <;> try exact hv.elim
    rename_i xs
    unfold extractSV
    cases hget : fs[i]? with
    | none => exact wp_unsup
    | some f =>
      have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hfeq : fs[i] = f := (List.getElem?_eq_some_iff.mp hget).2
      have hlen : fs.length = xs.size := by simpa using hv.length
      have hix : i < xs.size := by omega
      have hfv : SVOK e.V f xs[i] := by
        rw [← hfeq]; exact SVsOK.getElem hv i hi (by simpa using hix)
      refine wp_extractSV f is hfv fun r s1 h1s hr => k r s1 h1s fun g => ?_
      obtain ⟨v', hv', hrv⟩ := hr g
      exact ⟨v', by simp only [extractVal, hix, ↓reduceDIte]; exact hv', hrv⟩
  | .int .., _ :: _, _, _, _, _, _ | .flt .., _ :: _, _, _, _, _, _
  | .ptr .., _ :: _, _, _, _, _, _ | .vec .., _ :: _, _, _, _, _, _
  | .unset, _ :: _, _, _, _, _, _ => by unfold extractSV; exact wp_unsup

theorem svsOK_set {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val} (i : Nat) {sv : SV} {v : Val},
    SVsOK V svs vs → SVOK V sv v → SVsOK V (svs.set i sv) (vs.set i v)
  | [], [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, 0, _, _, h, hv => ⟨hv, h.2⟩
  | _ :: _, _ :: _, i + 1, _, _, h, hv => ⟨h.1, svsOK_set i h.2 hv⟩
  | [], _ :: _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, h, _ => h.elim

theorem svsOK_set_array {V : Nat → PBV} {svs : List SV} {xs : Array Val} {i : Nat}
    {sv : SV} {v : Val} (h : SVsOK V svs xs.toList) (hi : i < xs.size) (hv : SVOK V sv v) :
    SVsOK V (svs.set i sv) (xs.set i v).toList := by
  rw [Array.toList_set]
  exact svsOK_set i h hv

theorem wp_insertSV :
    ∀ (sv : SV) (idx : List Nat) (ev : SV) {v eVal : Val}, SVOK e.V sv v → SVOK e.V ev eVal →
    ∀ {s : SS} {Q : SV → SS → Prop},
    (∀ r s', SLe s s' → (Good e s' → ∃ v', insertVal v idx eVal = .ok v' ∧ SVOK e.V r v') → Q r s') →
    Wp (insertSV sv idx ev) s Q
  | _, [], ev, _, eVal, _, hev, s, Q, k =>
    wp_pure (k ev s (SLe.refl s) fun _ => ⟨eVal, rfl, hev⟩)
  | .agg fs, i :: is, ev, v, eVal, hv, hev, s, Q, k => by
    cases v <;> try exact hv.elim
    rename_i xs
    unfold insertSV
    split
    · rename_i hi
      have hlen : fs.length = xs.size := by simpa using hv.length
      have hix : i < xs.size := by omega
      have hfv : SVOK e.V fs[i] xs[i] := SVsOK.getElem hv i hi (by simpa using hix)
      refine wp_bind (wp_insertSV fs[i] is ev hfv hev fun r s1 h1s hr =>
        wp_pure (k (.agg (fs.set i r)) s1 h1s fun g => ?_))
      obtain ⟨v', hv', hrv⟩ := hr g
      refine ⟨.agg (xs.set i v'), ?_, svsOK_set_array hv hix hrv⟩
      simp only [insertVal, hix, ↓reduceDIte, bind, Except.bind, hv', pure, Except.pure]
    · exact wp_unsup
  | .int .., _ :: _, _, _, _, _, _, _, _, _ | .flt .., _ :: _, _, _, _, _, _, _, _, _
  | .ptr .., _ :: _, _, _, _, _, _, _, _, _ | .vec .., _ :: _, _, _, _, _, _, _, _, _
  | .unset, _ :: _, _, _, _, _, _, _, _, _ => by unfold insertSV; exact wp_unsup

private theorem svsOK_replicate_unset (V : Nat → PBV) (n : Nat) (ud : Val) :
    SVsOK V (List.replicate n .unset) (List.replicate n ud) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

private theorem svsOK_setIfInBounds {V : Nat → PBV} {a : Array SV} {b : Array Val}
    (h : SVsOK V a.toList b.toList) (i : Nat) {sv : SV} {v : Val} (hv : SVOK V sv v) :
    SVsOK V (a.set! i sv).toList (b.set! i v).toList := by
  have hlen : a.size = b.size := by simpa using h.length
  by_cases hi : i < a.size
  · have hi' : i < b.size := by omega
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte, Array.toList_set]
    exact svsOK_set i h hv
  · have hi' : ¬ i < b.size := by omega
    simp only [Array.set!, Array.setIfInBounds, hi, hi', ↓reduceDIte]
    exact h

private theorem shuffleFill_ok {V : Nat → PBV} (as : List SV) (bs : List SV)
    (asC bsC : Array Val) (has : SVsOK V as asC.toList) (hbs : SVsOK V bs bsC.toList)
    (mask : Array (Option Nat)) (ud : Val) (keep : Nat)
    (hkeep : (keep = 1 → mask.size = bsC.size) ∧ (keep = 2 → mask.size = asC.size)) :
    ∀ (i : Nat) (out : Array Val),
      out.size = mask.size →
      (∀ j < i, ∀ (hj : j < mask.size),
        match mask[j] with
        | some k =>
          (k < as.length ∧ SVOK V as[k]! out[j]!) ∨
          (as.length ≤ k ∧ k < as.length + bs.length ∧ SVOK V bs[k - as.length]! out[j]!)
        | none => True) →
      (keep = 1 → ∀ j, i ≤ j → j < mask.size → out[j]! = bsC[j]!) →
      (keep = 2 → ∀ j, i ≤ j → j < mask.size → out[j]! = asC[j]!) →
      (∀ j, i ≤ j → ∀ (hj : j < mask.size),
        match mask[j] with
        | some k => k < as.length + bs.length
        | none => True) →
      ∃ out', shuffleFill asC bsC mask ud keep i out = some out' ∧
        out'.size = mask.size ∧
        ∀ j (hj : j < mask.size),
          match mask[j] with
          | some k =>
            (k < as.length ∧ SVOK V as[k]! out'[j]!) ∨
            (as.length ≤ k ∧ k < as.length + bs.length ∧ SVOK V bs[k - as.length]! out'[j]!)
          | none => True := by
  intro i
  induction hrem : mask.size - i generalizing i with
  | zero =>
    intro out hsz hprev _ _ _
    have hge : ¬ i < mask.size := by omega
    unfold shuffleFill; simp only [hge, ↓reduceDIte]
    exact ⟨out, rfl, hsz, fun j hj => hprev j (by omega) hj⟩
  | succ rem ih =>
    intro out hsz hprev hk1 hk2 hok
    have hi : i < mask.size := by omega
    have hasLen : as.length = asC.size := by simpa using has.length
    have hbsLen : bs.length = bsC.size := by simpa using hbs.length
    have hstep : ∃ out1,
        shuffleFill asC bsC mask ud keep i out = shuffleFill asC bsC mask ud keep (i + 1) out1 ∧
        out1.size = mask.size ∧
        (match mask[i] with
          | some k =>
            (k < as.length ∧ SVOK V as[k]! out1[i]!) ∨
            (as.length ≤ k ∧ k < as.length + bs.length ∧ SVOK V bs[k - as.length]! out1[i]!)
          | none => True) ∧
        (∀ j < i, out1[j]! = out[j]!) ∧
        (∀ j, i + 1 ≤ j → j < mask.size → out1[j]! = out[j]!) := by
      have hsrc : ∀ (skip : Bool) (sv : SV) (v : Val) (P : Val → Prop),
          (skip = true → out[i]! = v) → P v →
          ∃ out1, (if skip then shuffleFill asC bsC mask ud keep (i + 1) out
            else shuffleFill asC bsC mask ud keep (i + 1) (out.set! i v)) =
            shuffleFill asC bsC mask ud keep (i + 1) out1 ∧
          out1.size = mask.size ∧ P out1[i]! ∧
          (∀ j < i, out1[j]! = out[j]!) ∧ (∀ j, i + 1 ≤ j → j < mask.size → out1[j]! = out[j]!) := by
        intro skip _ v P hsk hp
        cases skip
        · refine ⟨out.set! i v, rfl, by simp [hsz],
            by rw [ProofUtil.array_getElem!_set!_self (by omega)]; exact hp,
            fun j hj => ProofUtil.array_getElem!_set!_ne v (by omega),
            fun j hj _ => ProofUtil.array_getElem!_set!_ne v (by omega)⟩
        · exact ⟨out, rfl, hsz, by rw [hsk rfl]; exact hp, fun _ _ => rfl, fun _ _ _ => rfl⟩
      have hsf_unfold : shuffleFill asC bsC mask ud keep i out =
          match mask[i] with
          | some k =>
            if k < asC.size then
              if keep == 2 && k == i then shuffleFill asC bsC mask ud keep (i + 1) out
              else shuffleFill asC bsC mask ud keep (i + 1) (out.set! i asC[k]!)
            else if k < asC.size + bsC.size then
              if keep == 1 && k == asC.size + i then shuffleFill asC bsC mask ud keep (i + 1) out
              else shuffleFill asC bsC mask ud keep (i + 1) (out.set! i bsC[k - asC.size]!)
            else none
          | none => shuffleFill asC bsC mask ud keep (i + 1) (if keep != 0 then out.set! i ud else out) := by
        conv => lhs; rw [shuffleFill]; simp only [hi, ↓reduceDIte]
        rfl
      rw [hsf_unfold]
      have hmi := hok i (Nat.le_refl _) hi
      cases hm : mask[i] with
      | none =>
        simp only [hm] at hmi ⊢
        cases hkn : (keep != 0)
        · exact ⟨out, rfl, hsz, trivial, fun _ _ => rfl, fun _ _ _ => rfl⟩
        · exact ⟨out.set! i ud, rfl, by simp [hsz], trivial,
            fun j hj => ProofUtil.array_getElem!_set!_ne ud (by omega),
            fun j hj _ => ProofUtil.array_getElem!_set!_ne ud (by omega)⟩
      | some k =>
        simp only [hm] at hmi ⊢
        by_cases hka : k < asC.size
        · simp only [hka, ↓reduceIte]
          have hka' : k < as.length := by omega
          have hok_k : SVOK V as[k]! asC[k]! := by
            rw [getElem!_pos as k hka', getElem!_pos asC k hka]
            exact SVsOK.getElem has k hka' (by simpa using hka)
          exact hsrc (keep == 2 && k == i) as[k]! asC[k]!
            (fun w => (k < as.length ∧ SVOK V as[k]! w) ∨ (as.length ≤ k ∧ k < as.length + bs.length ∧ SVOK V bs[k - as.length]! w))
            (fun hs => by
              simp only [Bool.and_eq_true, beq_iff_eq] at hs
              rw [hk2 hs.1 i (Nat.le_refl _) hi, ← hs.2])
            (Or.inl ⟨hka', hok_k⟩)
        · have hkb : k < asC.size + bsC.size := by omega
          simp only [hka, hkb, ↓reduceIte]
          have hkb' : k - as.length < bs.length := by omega
          have hkbC : k - asC.size < bsC.size := by omega
          have hok_k : SVOK V bs[k - as.length]! bsC[k - asC.size]! := by
            rw [getElem!_pos bs _ hkb', getElem!_pos bsC _ hkbC]
            have hidx : k - as.length = k - asC.size := by omega
            simpa [hidx] using SVsOK.getElem hbs (k - as.length) hkb' (by simp; omega)
          exact hsrc (keep == 1 && k == asC.size + i) bs[k - as.length]! bsC[k - asC.size]!
            (fun w => (k < as.length ∧ SVOK V as[k]! w) ∨ (as.length ≤ k ∧ k < as.length + bs.length ∧ SVOK V bs[k - as.length]! w))
            (fun hs => by
              simp only [Bool.and_eq_true, beq_iff_eq] at hs
              rw [hk1 hs.1 i (Nat.le_refl _) hi, show i = k - asC.size by omega])
            (Or.inr ⟨by omega, by omega, hok_k⟩)
    obtain ⟨out1, heq, hsz1, hci, hlt, hgt⟩ := hstep
    rw [heq]
    refine ih (i + 1) (by omega) out1 hsz1 ?_
      (fun hk j hj1 hj2 => by rw [hgt j hj1 hj2]; exact hk1 hk j (by omega) hj2)
      (fun hk j hj1 hj2 => by rw [hgt j hj1 hj2]; exact hk2 hk j (by omega) hj2)
      (fun j hj1 hj2 => hok j (by omega) hj2)
    intro j hj hj2
    by_cases hji : j = i
    · subst hji; exact hci
    · have hjlt : j < i := by omega
      have hp := hprev j hjlt hj2
      rw [hlt j hjlt]; exact hp

theorem wp_shuffleSV {as bs : List SV} {asC bsC : Array Val}
    (has : SVsOK e.V as asC.toList) (hbs : SVsOK e.V bs bsC.toList) (sh : Shuf) (ud : Val)
    {s : SS} {Q : List SV → SS → Prop}
    (k : ∀ rs s', SLe s s' →
      (Good e s' → ∃ v', shuffleVal asC bsC sh ud = some v' ∧ SVOK e.V (.vec rs) v') → Q rs s') :
    Wp (shuffleSV as bs sh) s Q := by
  have hasLen : as.length = asC.size := by simpa using has.length
  have hbsLen : bs.length = bsC.size := by simpa using hbs.length
  unfold shuffleSV
  by_cases hfast : (sh.inRange && as.length == sh.n1 && bs.length == sh.n2) = true
  · simp only [hfast, ↓reduceIte]
    refine wp_if_unsup fun hsets => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
    have hfastC : (sh.inRange && asC.size == sh.n1 && bsC.size == sh.n2) = true := by
      simpa [hasLen, hbsLen] using hfast
    simp only [Bool.and_eq_true, beq_iff_eq] at hfast
    obtain ⟨⟨_, hn1⟩, hn2⟩ := hfast
    refine ⟨_, by simp only [shuffleVal, hfastC, ↓reduceIte]; rfl, ?_⟩
    show SVsOK e.V _ _
    have hbase : SVsOK e.V
        (if sh.keep == 1 then bs.toArray else if sh.keep == 2 then as.toArray else Array.replicate sh.mask.size .unset).toList
        (if sh.keep == 1 then bsC else if sh.keep == 2 then asC else Array.replicate sh.mask.size ud).toList := by
      split
      · simpa using hbs
      · split
        · simpa using has
        · simpa using svsOK_replicate_unset e.V sh.mask.size ud
    have hfold : ∀ (l : List (Nat × Option Nat)) (a : Array SV) (b : Array Val),
        (∀ x ∈ l, match x.2 with | some k => k < sh.n1 + sh.n2 | none => True) →
        SVsOK e.V a.toList b.toList →
        SVsOK e.V
          (l.foldl (fun out (i, m) => out.set! i (match m with
            | some k => if k < sh.n1 then as[k]! else bs[k - sh.n1]!
            | none => .unset)) a).toList
          (l.foldl (fun out (i, m) => out.set! i (match m with
            | some k => if k < sh.n1 then asC[k]! else bsC[k - sh.n1]!
            | none => ud)) b).toList := by
      intro l
      induction l with
      | nil => intro a b _ h; exact h
      | cons x l ih =>
        intro a b hall h
        obtain ⟨i, m⟩ := x
        simp only [List.foldl_cons]
        refine ih _ _ (fun y hy => hall y (.tail _ hy)) (svsOK_setIfInBounds h i ?_)
        have hm := hall (i, m) (.head _)
        cases m with
        | none => trivial
        | some k =>
          dsimp only at hm
          by_cases hk1 : k < sh.n1
          · simp only [hk1, ↓reduceIte]
            rw [getElem!_pos as k (by omega), getElem!_pos asC k (by omega)]
            exact SVsOK.getElem has k (by omega) (by simp; omega)
          · simp only [hk1, ↓reduceIte]
            rw [getElem!_pos bs (k - sh.n1) (by omega), getElem!_pos bsC (k - sh.n1) (by omega)]
            exact SVsOK.getElem hbs (k - sh.n1) (by omega) (by simp; omega)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    refine hfold sh.sets.toList _ _ ?_ hbase
    intro x hx
    have hmem := Array.all_eq_true.mp hsets
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < sh.sets.size := by simpa using hj
    have htj := hmem j hj'
    simp only [Array.getElem_toList] at htj ⊢
    cases hm : sh.sets[j].2 with
    | none => trivial
    | some k => rw [hm] at htj; simpa using htj
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    have hfastC : (sh.inRange && asC.size == sh.n1 && bsC.size == sh.n2) = false := by
      have : (sh.inRange && as.length == sh.n1 && bs.length == sh.n2) = false := Bool.eq_false_iff.mpr hfast
      simpa [hasLen, hbsLen] using this
    refine wp_mapM_sm e (R := fun m sv =>
      match m with
      | some k =>
        (k < as.length ∧ sv = as[k]!) ∨ (as.length ≤ k ∧ k < as.length + bs.length ∧ sv = bs[k - as.length]!)
      | none => sv = .unset) (fun m s Q k => by
        cases m with
        | none => exact wp_pure (k .unset s (SLe.refl s) fun _ => rfl)
        | some idx =>
          dsimp only
          split
          · rename_i h1; exact wp_pure (k as[idx]! s (SLe.refl s) fun _ => Or.inl ⟨h1, rfl⟩)
          · rename_i h1
            split
            · rename_i h2; exact wp_pure (k bs[idx - as.length]! s (SLe.refl s) fun _ => Or.inr ⟨by omega, h2, rfl⟩)
            · exact wp_unsup) sh.mask.toList fun rs s1 h1s hrs => k rs s1 h1s fun g => ?_
    obtain ⟨hlen, hall⟩ := hrs g
    have hok : ∀ j, 0 ≤ j → ∀ (hj : j < sh.mask.size),
        match sh.mask[j] with | some k => k < as.length + bs.length | none => True := by
      intro j _ hj
      have hj1 : j < sh.mask.toList.length := by simpa using hj
      have h := hall j hj1 (by omega)
      simp only [Array.getElem_toList] at h
      cases hm : sh.mask[j] with
      | none => trivial
      | some idx =>
        rw [hm] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega
    let keep := if sh.mask.size > 0 && sh.mask.size == bsC.size && sh.mask[sh.mask.size - 1]?.getD none == some (asC.size + sh.mask.size - 1) then 1
      else if sh.mask.size > 0 && sh.mask.size == asC.size && sh.mask[sh.mask.size - 1]?.getD none == some (sh.mask.size - 1) then 2 else 0
    let out0 : Array Val := if keep == 1 then bsC else if keep == 2 then asC else Array.replicate sh.mask.size ud
    have hk_sz : (keep = 1 → sh.mask.size = bsC.size) ∧ (keep = 2 → sh.mask.size = asC.size) := by
      constructor <;> (intro hk; dsimp only [keep] at hk; repeat split at hk <;> simp_all)
    have hout0_sz : out0.size = sh.mask.size := by
      dsimp only [out0]; repeat split <;> simp_all [hk_sz]
    obtain ⟨out', hfill, hsz', hlanes⟩ := shuffleFill_ok as bs asC bsC has hbs sh.mask ud keep hk_sz 0 out0
      hout0_sz (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun h1 _ _ _ => by dsimp only [out0]; simp [h1])
      (fun h2 _ _ _ => by dsimp only [out0]; simp [h2]) hok
    refine ⟨.vec out', ?_, ?_⟩
    · simp only [shuffleVal, hfastC, Bool.false_eq_true, ↓reduceIte, shuffleValGen]
      change (shuffleFill asC bsC sh.mask ud keep 0 out0).map Val.vec = some (.vec out')
      rw [hfill]; rfl
    · show SVsOK e.V rs out'.toList
      refine svsOK_of_getElem (by simp at hlen ⊢; omega) fun j hj1 _ => ?_
      have hj3 : j < sh.mask.size := by simp at hlen ⊢; omega
      have hl := hlanes j hj3
      have hr := hall j (by simpa using hj3) hj1
      simp only [Array.getElem_toList] at hr
      have hout : out'.toList[j] = out'[j]! := by
        rw [Array.getElem_toList, getElem!_pos out' j (by simpa [hsz'] using hj3)]
      rw [hout]
      cases hm : sh.mask[j] with
      | none => rw [hm] at hr; rw [hr]; trivial
      | some idx =>
        rw [hm] at hr hl
        rcases hr with ⟨_, heq⟩ | ⟨_, _, heq⟩ <;> rw [heq] <;>
          rcases hl with ⟨_, hok⟩ | ⟨_, _, hok⟩ <;> first | exact hok | omega

end VecHelpers

theorem svok_int {V : Nat → PBV} (w : Nat) (a : Arg) : SVOK V (.int w a) (.int w (u64 (a.val V w))) :=
  rfl
theorem svok_flt {V : Nat → PBV} (k : FKind) (a : Arg) :
    SVOK V (.flt k a) (.flt k (u64 (a.val V k.bits))) := rfl
theorem svok_ptr {V : Nat → PBV} (as al : Nat) (a : Arg) :
    SVOK V (.ptr as al a) (.ptr as ⟨al, (a.val V 64).toInt⟩) := rfl

theorem hasUnsetList_false : ∀ {es : List SV},
    SV.hasUnset.hasUnsetList es = false → ∀ x ∈ es, x.hasUnset = false
  | [], _, _, h => nomatch h
  | a :: as, h, x, hx => by
    simp only [SV.hasUnset.hasUnsetList, Bool.or_eq_false_iff] at h
    cases hx with
    | head => exact h.1
    | tail _ hx => exact hasUnsetList_false h.2 x hx

theorem any_attach_eq_false {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs.toList, p x = false) : (xs.attach.any fun ⟨e, _⟩ => p e) = false :=
  Array.any_eq_false.mpr fun i hi => by
    have hi' : i < xs.size := by simpa using hi
    simp only [Array.getElem_attach]; exact Bool.eq_false_iff.mp (h xs[i] (Array.getElem_mem_toList hi'))

private theorem any_eq_false_of {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs.toList, p x = false) : xs.any p = false :=
  Array.any_eq_false.mpr fun i hi => Bool.eq_false_iff.mp (h xs[i] (Array.getElem_mem_toList hi))

private theorem map_id_of {α : Type} (xs : Array α) (f : α → α)
    (h : ∀ x ∈ xs.toList, f x = x) : xs.map f = xs :=
  Array.ext (by simp) fun i _ hi2 => by simp only [Array.getElem_map]; exact h xs[i] (Array.getElem_mem_toList hi2)

private theorem map_attach_id {α : Type} (xs : Array α) (f : α → α)
    (h : ∀ x ∈ xs.toList, f x = x) : (xs.attach.map fun ⟨e, _⟩ => f e) = xs :=
  Array.ext (by simp) fun i _ hi2 => by
    simp only [Array.getElem_map, Array.getElem_attach]; exact h xs[i] (Array.getElem_mem_toList hi2)

private theorem svok_clean_rec {V : Nat → PBV} : ∀ {sv : SV} {v : Val}, SVOK V sv v → sv.hasUnset = false →
    isUnset v = false ∧ hasUndefRec v = false ∧ hasPoisonRec v = false ∧
      hasPoisonOrUndefRec v = false ∧ chooseRec v = v ∧
      ¬ (v matches .undef _) ∧ ¬ (v matches .poison _)
  | .unset, _, _, hu => by simp [SV.hasUnset] at hu
  | .int _ _, _, h, _ | .flt _ _, _, h, _ | .ptr _ _ _, _, h, _ => by
    cases h
    exact ⟨rfl, by unfold hasUndefRec; rfl, by unfold hasPoisonRec; rfl,
      by unfold hasPoisonOrUndefRec; rfl, by unfold chooseRec; rfl, by simp, by simp⟩
  | .vec es, .vec xs, h, hu | .agg es, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu
    have hall : ∀ x ∈ xs.toList,
        hasUndefRec x = false ∧ hasPoisonRec x = false ∧ hasPoisonOrUndefRec x = false ∧ chooseRec x = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hlen : es.length = xs.toList.length := h.length
      have hlt : sizeOf es[i] < sizeOf es + 1 := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length)); omega
      have := svok_clean_rec (SVsOK.getElem h i (by omega) hi)
        (hasUnsetList_false hu es[i] (List.getElem_mem (by omega)))
      exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · unfold hasUndefRec; exact any_attach_eq_false xs hasUndefRec fun x hx => (hall x hx).1
    · unfold hasPoisonRec; exact any_attach_eq_false xs hasPoisonRec fun x hx => (hall x hx).2.1
    · unfold hasPoisonOrUndefRec; exact any_attach_eq_false xs hasPoisonOrUndefRec fun x hx => (hall x hx).2.2.1
    · unfold chooseRec; rw [map_attach_id xs chooseRec fun x hx => (hall x hx).2.2.2]
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ => h.elim
termination_by sv => sizeOf sv
decreasing_by all_goals (simp; omega)

theorem svok_clean {V : Nat → PBV} {sv : SV} {v : Val} (h : SVOK V sv v) (hu : sv.hasUnset = false) :
    isUnset v = false ∧ hasUndef v = false ∧ hasPoison v = false ∧
      hasPoisonOrUndef v = false ∧ choose v = v := by
  have hr := svok_clean_rec h hu
  cases sv with
  | unset => simp [SV.hasUnset] at hu
  | int _ _ | flt _ _ | ptr _ _ _ => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | agg fs =>
    cases v <;> try exact h.elim
    exact ⟨rfl, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩
  | vec es =>
    cases v with
    | vec xs =>
      simp only [SV.hasUnset] at hu
      have hall : ∀ x ∈ xs.toList, ¬ (x matches .undef _) ∧ ¬ (x matches .poison _) := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hlen : es.length = xs.toList.length := h.length
        exact (svok_clean_rec (SVsOK.getElem h i (by omega) hi)
          (hasUnsetList_false hu es[i] (List.getElem_mem (by omega)))).2.2.2.2.2
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · unfold hasUndef; exact any_eq_false_of xs _ fun x hx => by
          cases x <;> first | rfl | exact ((hall _ hx).1 rfl).elim
      · unfold hasPoison; exact any_eq_false_of xs _ fun x hx => by
          cases x <;> first | rfl | exact ((hall _ hx).2 rfl).elim
      · unfold hasPoisonOrUndef; exact any_eq_false_of xs _ fun x hx => by
          cases x <;> first | rfl | exact ((hall _ hx).1 rfl).elim | exact ((hall _ hx).2 rfl).elim
      · unfold choose; show Val.vec (xs.map _) = Val.vec xs; congr 1
        exact map_id_of xs _ fun x hx => by
          cases x <;> first | rfl | exact ((hall _ hx).1 rfl).elim | exact ((hall _ hx).2 rfl).elim
    | _ => exact h.elim

theorem svs_clean {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    (∀ sv ∈ svs, sv.hasUnset = false) → vs.any isUnset = false ∧ vs.any hasPoison = false ∧
      vs.any hasUndef = false ∧ vs.map choose = vs
  | [], [], _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | sv :: svs, v :: vs, h, hu => by
    obtain ⟨a1, a2, a3, -, a5⟩ := svok_clean h.1 (hu sv (.head _))
    obtain ⟨b1, b2, b3, b4⟩ := svs_clean h.2 fun x hx => hu x (.tail _ hx)
    simp only [List.any_cons, a1, a2, a3, b1, b2, b3, Bool.or_false, List.map_cons, a5, b4,
      and_self]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- Not a pointer (nor a vector/aggregate containing one). -/
abbrev notPtr (sv : SV) : Bool := !sv.hasPtr

theorem svs_noShared {V : Nat → PBV} (q : Eval.Prog) : ∀ {svs : List SV} {vs : List Val},
    SVsOK V svs vs → (∀ sv ∈ svs, sv.hasUnset = false) → svs.all notPtr = true → vs.any q.shared = false
  | [], [], _, _, _ => rfl
  | sv :: svs, v :: vs, h, hu, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at hn
    have h2 := svs_noShared q h.2 (fun x hx => hu x (.tail _ hx)) hn.2
    simp only [List.any_cons, h2, Bool.or_false]
    have h1 := h.1
    cases sv with
    | unset => have := hu _ (.head _); simp [SV.hasUnset] at this
    | int => cases h1; rfl
    | flt => cases h1; rfl
    | ptr => exact absurd hn.1 (by simp [notPtr, SV.hasPtr])
    | vec es => cases v <;> simp [SVOK] at h1; rfl
    | agg fs => cases v <;> simp [SVOK] at h1; rfl
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- The value a defined symbolic value gives under `V`. -/
def SV.toVal (V : Nat → PBV) : SV → Val
  | .int w a => .int w (u64 (a.val V w))
  | .flt k a => .flt k (u64 (a.val V k.bits))
  | .ptr as al off => .ptr as ⟨al, (off.val V 64).toInt⟩
  | .vec es => .vec (toValList es).toArray
  | .agg fs => .agg (toValList fs).toArray
  | .unset => .int 0 0
where
  toValList : List SV → List Val
    | [] => []
    | x :: xs => SV.toVal V x :: toValList xs

theorem toValList_eq_map (V : Nat → PBV) : ∀ (es : List SV),
    SV.toVal.toValList V es = es.map (SV.toVal V)
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (toValList_eq_map V xs)

theorem svok_toVal {V : Nat → PBV} : ∀ {sv : SV} {v : Val},
    SVOK V sv v → sv.hasUnset = false → v = sv.toVal V
  | .unset, _, _, hu => by simp [SV.hasUnset] at hu
  | .int _ _, _, h, _ | .flt _ _, _, h, _ | .ptr _ _ _, _, h, _ => h
  | .vec es, .vec xs, h, hu | .agg es, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu
    simp only [SV.toVal, toValList_eq_map]; congr 1
    apply Array.toList_inj.mp; rw [List.toList_toArray]
    have hlen : xs.toList.length = es.length := h.length.symm
    apply List.ext_getElem (by simp [hlen])
    intro i h1 _
    simp only [List.getElem_map]
    have hlt : sizeOf es[i] < sizeOf es + 1 := by
      have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length)); omega
    exact svok_toVal (SVsOK.getElem h i (by omega) h1)
      (hasUnsetList_false hu es[i] (List.getElem_mem (by omega)))
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ => h.elim
termination_by sv => sizeOf sv
decreasing_by all_goals (simp; omega)

theorem svs_vals {V : Nat → PBV} : ∀ {svs : List SV} {vs : List Val}, SVsOK V svs vs →
    (∀ sv ∈ svs, sv.hasUnset = false) → vs = svs.map (SV.toVal V)
  | [], [], _, _ => rfl
  | sv :: svs, v :: vs, h, hu => by
    rw [List.map_cons, svs_vals h.2 fun x hx => hu x (.tail _ hx),
      svok_toVal h.1 (hu sv (.head _))]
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
      | vec => rfl
      | agg => rfl
      | ptr => exact absurd hn.1 (by simp [notPtr, SV.hasPtr])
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
  | _ :: _, _, hm, v, hv => by
    simp only [List.mapM_cons] at hm
    obtain ⟨_, hr, h2⟩ := ProofUtil.except_bind_ok hm
    obtain ⟨_, hrs, _⟩ := ProofUtil.except_bind_ok h2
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

private theorem wp_gepStep {w stride : Nat} {x : Arg} (h0 : 0 < w) (hw : w ≤ 64)
    {vs' : List Val} {restM : SM Arg} {G : List (Nat × UInt64) → R Int} {H : List (Nat × UInt64) → R Int}
    (hstep : ∀ is' D, G is' = .ok D → H ((w, u64 (x.val e.V w)) :: is') =
      .ok (sextIdx w (u64 (x.val e.V w)) * ((stride : Nat) : Int) + D))
    {s : SS} {Q : Arg → SS → Prop}
    (hrest : ∀ {s0 : SS} {Q0 : Arg → SS → Prop},
      (∀ r s', SLe s0 s' → (Good e s' → ∃ is' D, vs'.mapM gepIdx = .ok is' ∧
        G is' = .ok D ∧ r.val e.V 64 = BitVec.ofInt 64 D) → Q0 r s') → Wp restM s0 Q0)
    (k : ∀ r s', SLe s s' → (Good e s' → ∃ is D, (Val.int w (u64 (x.val e.V w)) :: vs').mapM gepIdx = .ok is ∧
      H is = .ok D ∧ r.val e.V 64 = BitVec.ofInt 64 D) → Q r s') :
    Wp (do
      let xi ← sext w 64 x
      let d ← bin .mul 64 xi (.imm stride)
      let r ← restM
      bin .add 64 d r) s Q :=
  wp_bind (wp_sext e fun xi _ h1 v1 => wp_bind (wp_bin e (by decide) fun d _ h2 v2 =>
    wp_bind (hrest fun r _ h3 v3 => wp_bin e (by decide) fun r4 s4 h4 v4 =>
      k r4 s4 (h1.trans (h2.trans (h3.trans h4))) fun g => by
        have g3 := g.mono h4; have g2 := g3.mono h3; have g1 := g2.mono h2
        obtain ⟨is', D, hm, hD, hr⟩ := v3 g3
        refine ⟨(w, u64 (x.val e.V w)) :: is', sextIdx w (u64 (x.val e.V w)) * ((stride : Nat) : Int) + D,
          by simp only [List.mapM_cons, gepIdx_int h0 hw, hm]; rfl, hstep is' D hD, ?_⟩
        rw [v4 g]; show d.val e.V 64 + r.val e.V 64 = _
        rw [hr, v2 g2]; show xi.val e.V 64 * BitVec.ofNat 64 stride + _ = _
        rw [v1 g1, sextIdx_u64 h0 hw, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast]; rfl)))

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
      exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨[], 0, rfl, by cases fuel <;> rfl, by simp [Arg.val]⟩)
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
        obtain ⟨h0, hw⟩ := hw; have hv : v = _ := hsv; subst hv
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
                refine ⟨_, ((offs.getD kk 0 : Nat) : Int) + D,
                  by simp only [List.mapM_cons, gepIdx_int h0 hw, hm]; rfl, ?_, ?_⟩
                · have hkk : (u64 ((Arg.imm kk).val e.V w) &&& mask w).toNat = kk := by
                    rw [AIRLean.Sem.toNat_and_mask _ _ hw]
                    simp only [Arg.val, Int.u64, UInt64.toNat_ofNat', BitVec.toNat_ofNat]
                    have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
                    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  simp only [Layout.gepRest, hres, hkk, hfld, hoffs, hD, bind, Except.bind, pure, Except.pure]
                · rw [v2 g]; show BitVec.ofNat 64 _ + r.val e.V 64 = _
                  rw [hr, BitVec.ofInt_add, BitVec.ofInt_natCast]
              · exact wp_unsup
            · exact wp_unsup
          · exact wp_unsup
        · rename_i n el hres
          split
          · rename_i i hi
            refine wp_bind (wp_pure ?_)
            exact wp_gepStep e h0 hw (G := L.gepRest f el) (H := L.gepRest (f + 1) t)
              (fun is' D hD => by simp only [Layout.gepRest, hres, hi, hD, bind, Except.bind, pure, Except.pure])
              (fun k0 => ih vs' el f hrest hl k0) k
          · exact wp_bind wp_unsup
        · rename_i n el hres
          split
          · simp only [↓reduceIte]; exact wp_unsup
          · rename_i hne; simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i i hi
              refine wp_bind (wp_pure ?_)
              exact wp_gepStep e h0 hw (G := L.gepRest f el) (H := L.gepRest (f + 1) t)
                (fun is' D hD => by simp [Layout.gepRest, hres, hne, hi, hD, bind, Except.bind, pure, Except.pure])
                (fun k0 => ih vs' el f hrest hl k0) k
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
      obtain ⟨hsv, hrest⟩ := h; simp only [List.length_cons] at hl; unfold gepOff
      cases sv with
      | int w x =>
        simp only
        refine wp_if_unsup fun hw => ?_
        simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨h0, hw⟩ := hw; have hv : v = _ := hsv; subst hv
        split
        · rename_i i hi
          refine wp_bind (wp_pure ?_)
          exact wp_gepStep e h0 hw (G := L.gepRest layoutFuel src) (H := L.gepOffset src)
            (fun is' D hD => by simp only [Layout.gepOffset, hi, hD, bind, Except.bind, pure, Except.pure])
            (fun k0 => wp_gepRest e L svs vs' src layoutFuel hrest (by simp only [layoutFuel]; omega) k0) k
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

theorem u64_bool {r : BitVec 1} {b : Bool} (h : r.toNat = (if b then (1 : UInt64) else 0).toNat % 2 ^ 1) :
    u64 r = if b then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  cases b <;> simp_all [Int.u64]

private theorem list_mapM_ok_of_getElem {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, r.length = l.length →
      (∀ i (h1 : i < l.length) (h2 : i < r.length), f l[i] = .ok r[i]) → l.mapM f = .ok r
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, hl, hall => by
    have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _); simp only [List.getElem_cons_zero] at h0
    simp only [List.mapM_cons, h0,
      list_mapM_ok_of_getElem (Nat.succ.inj hl) fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)]; rfl
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem lift1_vec_ok {f : Val → R Val} {as : Array Val} {rs : List Val}
    (hlen : rs.length = as.size)
    (h : ∀ i (h1 : i < as.size) (h2 : i < rs.length), f as[i] = .ok rs[i]) :
    lift1 f (.vec as) = .ok (.vec rs.toArray) := by
  simp only [lift1, Functor.map, Except.map, Array.mapM_eq_mapM_toList]
  rw [list_mapM_ok_of_getElem (r := rs) (by simpa using hlen) fun i h1 h2 => by simpa [Array.getElem_toList] using h i (by simpa using h1) h2]

theorem lift2_vec_ok {f : Val → Val → R Val} {as bs : Array Val} {rs : List Val}
    (hab : as.size = bs.size) (hlen : rs.length = as.size)
    (h : ∀ i (h1 : i < as.size) (h2 : i < bs.size) (h3 : i < rs.length), f as[i] bs[i] = .ok rs[i]) :
    lift2 f (.vec as) (.vec bs) = .ok (.vec rs.toArray) := by
  simp only [lift2, hab, beq_self_eq_true, ↓reduceIte, Functor.map, Except.map, Array.mapM_eq_mapM_toList]
  rw [list_mapM_ok_of_getElem (f := fun ab : Val × Val => f ab.1 ab.2) (r := rs)
    (by simp [Array.length_toList, Array.size_zip, hab, hlen]) fun i h1 h2 => by
      have hi : i < as.size := by rw [Array.length_toList] at h1; simp [Array.size_zip, hab] at h1; omega
      have hget : (as.zip bs).toList[i] = (as[i], bs[i]'(by omega)) := by rw [Array.getElem_toList, Array.getElem_zip]
      rw [hget]; exact h i hi (by omega) h2]

end Sim

/-! ## Flat bitcast codec (`encodeFlatSM` / `decodeFlatSM`) -/

private theorem toNat_extractLsb'_eq {w lo len : Nat} (x : BitVec w) :
    (x.extractLsb' lo len).toNat = (x.toNat / 2 ^ lo) % 2 ^ len := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem wp_bytesOfSM (e : SEnv) {aw n : Nat} (haw : aw = 8 * n) (hw64 : aw ≤ 64) (x : Arg)
    {s : SS} {Q : List Arg → SS → Prop}
    (k : ∀ bs s', SLe s s' → (Good e s' → bs.length = n ∧
      ∀ i (hi : i < n) (hi2 : i < bs.length),
        (bs[i].val e.V 8).toNat = ((x.val e.V aw).toNat / 2 ^ (8 * i)) % 256) → Q bs s') :
    Wp (bytesOfSM aw n x) s Q := by
  unfold bytesOfSM
  refine wp_mapM_sm e (R := fun i b => i < n →
    (b.val e.V 8).toNat = ((x.val e.V aw).toNat / 2 ^ (8 * i)) % 256)
    (fun i s Q k => by
      dsimp only
      by_cases hlt : 8 * i + 8 ≤ aw
      · simp only [hlt, ↓reduceIte]
        refine wp_extract e fun r s1 h1 v1 => k r s1 h1 fun g _ => ?_
        rw [v1 g, toNat_extractLsb'_eq]
      · simp only [hlt, ↓reduceIte]
        by_cases hlt2 : 8 * i < aw
        · omega
        · simp only [hlt2, ↓reduceIte]
          exact wp_pure (k (.imm 0) s (SLe.refl s) fun _ hi => by omega))
    (List.range n) fun bs s1 h1s hbs => k bs s1 h1s fun g => ?_
  obtain ⟨hlen, hall⟩ := hbs g
  refine ⟨by simpa using hlen, fun i hi hi2 => ?_⟩
  have := hall i (by simpa using hi) hi2
  simp only [List.getElem_range] at this
  exact this hi

private theorem foldl_shift_256 (f : Nat → Nat) (b0 : Nat) :
    ∀ (m acc : Nat),
      (List.range m).foldl (fun a i => a + f i * 2 ^ (8 * (i + 1))) (acc * 256 + b0) =
      ((List.range m).foldl (fun a i => a + f i * 2 ^ (8 * i)) acc) * 256 + b0
  | 0, _ => by simp
  | m + 1, acc => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldl_shift_256 f b0 m acc, show 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 by rw [Nat.mul_succ, Nat.pow_add],
      Nat.add_mul, Nat.mul_assoc]; omega

private theorem wp_concatBytesSM (e : SEnv) :
    ∀ (bs : List Arg) {s : SS} {Q : Arg → SS → Prop},
    (∀ r s', SLe s s' → (Good e s' → bs.length ≤ 8 →
      (r.val e.V (8 * bs.length)).toNat =
        ((List.range bs.length).foldl (fun acc i => acc + (bs[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0)) → Q r s') →
    Wp (concatBytesSM bs) s Q := by
  intro bs
  induction bs with
  | nil => intro s Q k; exact wp_pure (k (.imm 0) s (SLe.refl s) fun _ _ => rfl)
  | cons b rest ih =>
    intro s Q k
    cases rest with
    | nil => exact wp_pure (k b s (SLe.refl s) fun _ _ => by simp [List.range_succ])
    | cons b2 rest' =>
      unfold concatBytesSM
      refine wp_bind (ih fun hi s1 h1 v1 =>
        wp_dag e (fun _ _ h => let ⟨ha, hb⟩ := concat_val h; ⟨ha, hb e.V e.m0 e.mf⟩)
          fun r s2 h2 v2 => k r s2 (h1.trans h2) fun g hlen => ?_)
      have hrl : (b2 :: rest').length ≤ 8 := by simp at hlen ⊢; omega
      have e1 := v1 (g.mono h2) hrl; have e2 := v2 g
      have hsub : 8 * ((b2 :: rest').length + 1) - 8 * (b2 :: rest').length = 8 := by omega
      have htoNat : (r.val e.V (8 * ((b2 :: rest').length + 1))).toNat =
          (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + (b.val e.V 8).toNat := by
        have hcat := congrArg BitVec.toNat e2
        have hlt_b : (b.val e.V 8).toNat < 2 ^ 8 := BitVec.isLt _
        have hlt_hi : (hi.val e.V (8 * (b2 :: rest').length)).toNat < 2 ^ (8 * (b2 :: rest').length) := BitVec.isLt _
        have hsum_eq : (hi.val e.V (8 * (b2 :: rest').length)).toNat <<< 8 ||| (b.val e.V 8).toNat =
            (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + (b.val e.V 8).toNat := by
          rw [← Nat.shiftLeft_add_eq_or_of_lt hlt_b, Nat.shiftLeft_eq]
        have hlt_tot : (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + (b.val e.V 8).toNat <
            2 ^ (8 * ((b2 :: rest').length + 1)) := by
          have hpow : 2 ^ (8 * ((b2 :: rest').length + 1)) = 2 ^ (8 * (b2 :: rest').length) * 256 := by
            rw [Nat.mul_succ, Nat.pow_add]
          have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hlt_hi); rw [Nat.succ_mul] at this; omega
        have hb_eq : (b.val e.V (8 * ((b2 :: rest').length + 1) - 8 * (b2 :: rest').length)).toNat = (b.val e.V 8).toNat := by rw [hsub]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_append, hb_eq, hsub] at hcat
        rw [hsum_eq, Nat.mod_eq_of_lt hlt_tot] at hcat; exact hcat
      change (r.val e.V (8 * ((b2 :: rest').length + 1))).toNat = _
      rw [htoNat, e1]
      have hrange : (List.range ((b :: b2 :: rest').length)).foldl
          (fun acc i => acc + ((b :: b2 :: rest')[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0 =
          (List.range (b2 :: rest').length).foldl
          (fun a i => a + ((b2 :: rest')[i]!.val e.V 8).toNat * 2 ^ (8 * (i + 1))) (b.val e.V 8).toNat := by
        simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
          Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.succ_eq_add_one]; rfl
      rw [hrange]
      simpa [Nat.zero_mul, Nat.zero_add] using (foldl_shift_256 (fun i => ((b2 :: rest')[i]!.val e.V 8).toNat) (b.val e.V 8).toNat (b2 :: rest').length 0).symm

private theorem get!_putLE_in (d : ByteArray) (o : Nat) (x : UInt64) (n j : Nat)
    (hj : j < n) (hd : o + n ≤ d.size) :
    ((putLE d o x n).get! (o + j)).toNat = (x.toNat / 2 ^ (8 * j)) % 256 := by
  have := toNat_get!_putLE_in d o x n (o + j) (by omega) (by omega) (by omega)
  rwa [Nat.add_sub_cancel_left, show (256 : Nat) ^ j = 2 ^ (8 * j) by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]] at this

private theorem getLE_eq_enum (d : ByteArray) (o n : Nat) (hn : n ≤ 8) (hd : o + n ≤ d.size) :
    (getLE d o n).toNat =
      ((List.range n).foldl (fun acc i => acc + (d.get! (o + i)).toNat * 2 ^ (8 * i)) 0) := by
  induction n generalizing o with
  | zero => simp [getLE]
  | succ n ih =>
    simp only [getLE]
    have hih := ih (o + 1) (by omega) (by omega)
    have hbd : ∀ (k o' : Nat), (List.range k).foldl (fun acc i => acc + (d.get! (o' + i)).toNat * 2 ^ (8 * i)) 0 < 2 ^ (8 * k) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro o'; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 := ihk o'; have h2 := (d.get! (o' + k)).toNat_lt
        have h3 : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
        have h4 : (d.get! (o' + k)).toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (by omega)
        have h5 : 2 ^ (8 * k) * 256 = 255 * 2 ^ (8 * k) + 2 ^ (8 * k) := by rw [Nat.mul_comm]; omega
        omega
    have hlt_sub : (getLE d (o + 1) n).toNat < 2 ^ (8 * n) := hih ▸ hbd n (o + 1)
    have hp : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb0 := (d.get! o).toNat_lt
    have hle : (getLE d (o + 1) n).toNat * 256 + 256 ≤ 2 ^ 56 * 256 := by
      have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hlt_sub hp)); rwa [Nat.succ_mul] at this
    have hpow64 : (2 : Nat) ^ 64 = 2 ^ 56 * 256 := by decide
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, show (256 : UInt64).toNat = 256 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hih]
    rw [List.range_succ_eq_map, List.foldl_cons, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      Nat.zero_add, List.foldl_map]
    have hsh := (foldl_shift_256 (fun i => (d.get! (o + 1 + i)).toNat) (d.get! o).toNat n 0).symm
    simp only [Nat.zero_mul, Nat.zero_add] at hsh
    have hcongr := ProofUtil.list_foldl_range_congr n (d.get! o).toNat (f := fun a i => a + (d.get! (o + (i + 1))).toNat * 2 ^ (8 * (i + 1)))
      (g := fun a i => a + (d.get! (o + 1 + i)).toNat * 2 ^ (8 * (i + 1))) (fun i _ _ => by rw [show o + (i + 1) = o + 1 + i by omega])
    simpa [Nat.add_comm, Function.comp] using hsh.trans hcongr.symm

private theorem info_of_resolve (L : Layout) (ty t' : Ty) (ti : Info)
    (hres : L.resolve ty = t') (hnn : ∀ nm, t' ≠ .named nm)
    (hf : ∀ f, L.infoF (f + 2) t' = .ok ti) : L.info ty = .ok ti := by
  cases ty with
  | named nm =>
    simp only [Layout.resolve] at hres
    cases hlu : L.types.lookup nm with
    | none => rw [hlu] at hres; exact absurd hres.symm (hnn nm)
    | some t0 =>
      rw [hlu] at hres; simp only [Option.getD_some] at hres; subst hres
      unfold Layout.info; show L.infoF (255 + 1) (.named nm) = _
      unfold Layout.infoF; simp only [hlu]; exact hf 253
  | _ => simp only [Layout.resolve] at hres; subst hres; exact hf 254

private theorem info_int_flat (L : Layout) (ty : Ty) (w : Nat) (hres : L.resolve ty = .int w)
    (hdiv : w % 8 = 0) : ∃ ti, L.info ty = .ok ti ∧ ti.size = w / 8 :=
  ⟨⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩,
    info_of_resolve L ty (.int w) _ hres (fun _ h => by cases h) (fun _ => rfl),
    by simp only [show (w + 7) / 8 = w / 8 by omega]⟩

private theorem info_float_flat (L : Layout) (ty : Ty) (k : FKind) (hres : L.resolve ty = .float k) :
    ∃ ti, L.info ty = .ok ti ∧ ti.size = k.bits / 8 :=
  ⟨⟨k.bits / 8, k.bits / 8, k.bits / 8⟩,
    info_of_resolve L ty (.float k) _ hres (fun _ h => by cases h) (fun _ => rfl), rfl⟩

private theorem info_vec_scalar_flat (L : Layout) (ty eTy eRes : Ty) (n eb : Nat) (tiE : Info)
    (hres : L.resolve ty = .vec n eTy) (hresE : L.resolve eTy = eRes)
    (hni1 : eRes ≠ .int 1) (htiE : ∀ f, L.infoF (f + 1) eRes = .ok tiE) (hszE : tiE.size = eb) :
    ∃ ti, L.info ty = .ok ti ∧ ti.size = eb * n := by
  let sz := tiE.size * n
  let al := (L.vecAlign.lookup (sz * 8)).getD (pow2Ceil sz)
  refine ⟨⟨sz, al, roundUp sz al⟩,
    info_of_resolve L ty (.vec n eTy) _ hres (fun _ h => by cases h) (fun f => ?_), by simp [sz, hszE]⟩
  conv => lhs; unfold Layout.infoF
  simp only [hresE]
  cases eRes with
  | int w =>
    cases w with
    | zero => simp only [htiE f, sz, al]; rfl
    | succ m => cases m with
      | zero => exact absurd rfl hni1
      | succ _ => simp only [htiE f, sz, al]; rfl
  | _ => simp only [htiE f, sz, al]; rfl

private theorem list_flatten_getElem {α : Type} (eb : Nat) :
    ∀ (l : List (List α)) (m r : Nat) (_ : ∀ c ∈ l, c.length = eb)
      (hm : m < l.length) (_ : r < eb) (hidx : m * eb + r < l.flatten.length)
      (hr2 : r < l[m].length), l.flatten[m * eb + r] = l[m][r]
  | [], _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | c :: l, 0, r, hlen, _, hr, _, _ => by
    have hcl := hlen c (.head _)
    simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
    rw [List.getElem_append_left (by omega)]
  | c :: l, m + 1, r, hlen, hm, hr, hidx, hr2 => by
    have hcl := hlen c (.head _)
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [hcl, Nat.succ_mul]; omega)]
    have hsub : (m + 1) * eb + r - c.length = m * eb + r := by rw [hcl, Nat.succ_mul]; omega
    simp only [hsub]
    have hidx' : m * eb + r < l.flatten.length := by
      rw [List.flatten_cons, List.length_append, hcl, Nat.succ_mul] at hidx; omega
    exact list_flatten_getElem eb l m r (fun x hx => hlen x (.tail _ hx))
      (Nat.lt_of_succ_lt_succ hm) hr hidx' hr2

private theorem encode_scalar_bytes (e : SEnv) (L : Layout) (ty : Ty) (v : Val)
    {bits eb : Nat} {a : Arg} {bs : List Arg} {wval : UInt64} {ti : Info}
    (hinfo : L.info ty = .ok ti) (htis : ti.size = eb) (hlen : bs.length = eb)
    (hwval : wval.toNat = (a.val e.V bits).toNat)
    (hbytes : ∀ i (hi : i < eb) (hi2 : i < bs.length),
      (bs[i].val e.V 8).toNat = ((a.val e.V bits).toNat / 2 ^ (8 * i)) % 256)
    (henc : L.encode ty v eb = .ok (putLE (zeros eb) 0 wval eb, fill ⟨Array.replicate eb stUndef⟩ 0 stInit eb)) :
    ∃ ti' d st, L.info ty = .ok ti' ∧ ti'.size = bs.length ∧ L.encode ty v ti'.size = .ok (d, st) ∧
      d.size = bs.length ∧ st.size = bs.length ∧
      (∀ i (hi : i < bs.length), (d.get! i).toNat = (bs[i].val e.V 8).toNat ∧ st.get! i = stInit) := by
  refine ⟨ti, putLE (zeros eb) 0 wval eb, fill ⟨Array.replicate eb stUndef⟩ 0 stInit eb,
    hinfo, htis.trans hlen.symm, htis ▸ henc,
    by rw [size_putLE, zeros]; simp [ByteArray.size, hlen],
    by rw [size_fill]; simp [ByteArray.size, hlen], fun i hi => ?_⟩
  have hi' : i < eb := by omega
  have hd := get!_putLE_in (zeros eb) 0 wval eb i hi' (by simp [zeros, ByteArray.size])
  rw [Nat.zero_add, hwval] at hd
  rw [hd, hbytes i hi' hi, get!_fill, ite_eq_left (by simp [ByteArray.size]; omega)]; exact ⟨rfl, rfl⟩

private theorem encode_vec_flat (e : SEnv) (L : Layout) (ty eTy : Ty) {n eb bits : Nat}
    {es : List SV} {xs : Array Val} {chunks : List (List Arg)} {tiE tiV : Info}
    (hres : L.resolve ty = .vec n eTy) (hni1 : L.resolve eTy ≠ .int 1)
    (hesLen : es.length = n) (hxsLen : xs.size = n) (hclen : chunks.length = es.length)
    (hinfoE : L.info eTy = .ok tiE) (htiEs : tiE.size = eb)
    (hinfoV : L.info ty = .ok tiV) (htiVs : tiV.size = eb * n)
    (hcall : ∀ i (hi1 : i < es.length) (hi2 : i < chunks.length),
      ∃ (a : Arg) (wval : UInt64),
        wval.toNat = (a.val e.V bits).toNat ∧
        chunks[i].length = eb ∧
        (∀ j (hj : j < eb) (hj2 : j < chunks[i].length),
          (chunks[i][j].val e.V 8).toNat = ((a.val e.V bits).toNat / 2 ^ (8 * j)) % 256) ∧
        ∀ (d' s' : ByteArray),
          L.writeF 255 eTy (xs[i]'(by omega)) d' s' (0 + i * eb) =
            .ok (putLE d' (0 + i * eb) wval eb, fill s' (0 + i * eb) stInit eb)) :
    ∃ ti d st, L.info ty = .ok ti ∧ ti.size = chunks.flatten.length ∧
      L.encode ty (.vec xs) ti.size = .ok (d, st) ∧
      d.size = chunks.flatten.length ∧ st.size = chunks.flatten.length ∧
      (∀ i (hi : i < chunks.flatten.length), (d.get! i).toNat = (chunks.flatten[i].val e.V 8).toNat ∧ st.get! i = stInit) := by
  have hch_len_all : ∀ c ∈ chunks, c.length = eb := fun c hc => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_, _, _, hl, _, _⟩ := hcall j (by omega) hj; exact hl
  have hflatLen : chunks.flatten.length = n * eb := by
    rw [ProofUtil.list_flatten_length_of_const hch_len_all, hclen, hesLen]
  obtain ⟨⟨d', s'⟩, hfold, hd', hs', hbytes⟩ := nat_foldM_ok xs.size
    (fun i hi ds => L.writeF 255 eTy xs[i] ds.1 ds.2 (0 + i * eb))
    (fun k ds => ds.1.size = eb * n ∧ ds.2.size = eb * n ∧
      ∀ idx (hidx : idx < k * eb) (hfl : idx < chunks.flatten.length),
        (ds.1.get! idx).toNat = (chunks.flatten[idx].val e.V 8).toNat ∧ ds.2.get! idx = stInit)
    (fun k hk ds ⟨hd1, hs1, hprev⟩ => by
      obtain ⟨d1, s1⟩ := ds; dsimp only at hd1 hs1
      obtain ⟨a, wval, hwval, _, hchbytes, hwr⟩ := hcall k (by omega) (by omega)
      refine ⟨(putLE d1 (0 + k * eb) wval eb, fill s1 (0 + k * eb) stInit eb), hwr d1 s1,
        by simp [size_putLE, hd1], by simp [size_fill, hs1], fun idx hidx hfl => ?_⟩
      by_cases hlt : idx < k * eb
      · rw [get!_putLE_out d1 _ _ _ _ (Or.inl (by omega)), get!_fill, ite_eq_right (by omega)]
        exact hprev idx hlt hfl
      · have hrem : idx - k * eb < eb := by rw [Nat.succ_mul] at hidx; omega
        have hbound : 0 + k * eb + eb ≤ d1.size := by
          have : (k + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
          rw [Nat.succ_mul] at this; rw [Nat.mul_comm] at hd1; omega
        have hboundS : 0 + k * eb + eb ≤ s1.size := by rw [hs1, ← hd1]; exact hbound
        have hidx_eq : 0 + k * eb + (idx - k * eb) = idx := by omega
        have hd := get!_putLE_in d1 (0 + k * eb) wval eb (idx - k * eb) hrem hbound
        rw [hidx_eq, hwval] at hd
        have hflat_at : chunks.flatten[idx] = (chunks[k]'(by omega))[idx - k * eb]'(by omega) := by
          have heq_idx : k * eb + (idx - k * eb) = idx := by omega
          simpa [heq_idx] using list_flatten_getElem eb chunks k (idx - k * eb) hch_len_all
            (by omega) hrem (by rwa [heq_idx]) (by omega)
        rw [hd, hflat_at, hchbytes (idx - k * eb) hrem (by omega), get!_fill, ite_eq_left (by omega)]
        exact ⟨rfl, rfl⟩)
    (zeros (eb * n), ⟨Array.replicate (eb * n) stUndef⟩)
    ⟨by simp [zeros, ByteArray.size], by simp [ByteArray.size], fun _ h _ => by simp at h⟩
  have hcomm : eb * n = n * eb := Nat.mul_comm eb n
  refine ⟨tiV, d', s', hinfoV, by rw [htiVs, hcomm, hflatLen], ?_,
    by rw [hd', hcomm, hflatLen], by rw [hs', hcomm, hflatLen],
    fun i hi => hbytes i (by rw [hxsLen, ← hflatLen]; exact hi) hi⟩
  rw [htiVs]; show L.writeF (255 + 1) ty (.vec xs) (zeros (eb * n)) ⟨Array.replicate (eb * n) stUndef⟩ 0 = _
  conv => lhs; unfold Layout.writeF
  rw [hres]
  cases hre : L.resolve eTy with
  | int w =>
    cases w with
    | zero => simp only [hxsLen, ne_eq, not_true_eq_false, ↓reduceIte, hinfoE, htiEs, bind, Except.bind]; exact hfold
    | succ m => cases m with
      | zero => exact absurd hre hni1
      | succ _ => simp only [hxsLen, ne_eq, not_true_eq_false, ↓reduceIte, hinfoE, htiEs, bind, Except.bind]; exact hfold
  | _ => simp only [hxsLen, ne_eq, not_true_eq_false, ↓reduceIte, hinfoE, htiEs, bind, Except.bind]; exact hfold

private theorem toNat_u64_bv {w : Nat} (hw : w ≤ 64) (x : BitVec w) : (u64 x).toNat = x.toNat :=
  ProofUtil.u64_ofNat_toNat_of_lt hw x.isLt

theorem wp_encodeFlatSM (e : SEnv) (L : Layout) (ty : Ty) (x : SV) {v : Val} (hx : SVOK e.V x v)
    {s : SS} {Q : List Arg → SS → Prop}
    (k : ∀ bs s', SLe s s' → (Good e s' →
      ∃ ti d st, L.info ty = .ok ti ∧ ti.size = bs.length ∧
        L.encode ty v ti.size = .ok (d, st) ∧
        d.size = bs.length ∧ st.size = bs.length ∧
        (∀ i (hi : i < bs.length), (d.get! i).toNat = (bs[i].val e.V 8).toNat ∧ st.get! i = stInit)) → Q bs s') :
    Wp (encodeFlatSM L ty x) s Q := by
  unfold encodeFlatSM
  cases hres : L.resolve ty with
  | int w =>
    cases x with
    | int w' a =>
      simp only; refine wp_if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨⟨rfl, h0, hw64⟩, hdiv⟩ := hw
      have hv : v = .int w (u64 (a.val e.V w)) := hx; subst hv
      refine wp_bytesOfSM e (by omega) hw64 a fun bs s1 h1s hbs => k bs s1 h1s fun g => ?_
      obtain ⟨hlen, hbytes⟩ := hbs g
      obtain ⟨ti, hinfo, htis⟩ := info_int_flat L ty w hres hdiv
      refine encode_scalar_bytes e L ty _ hinfo htis hlen
        (by rw [Sem.toNat_and_mask _ _ hw64, toNat_u64_bv hw64, Nat.mod_eq_of_lt (a.val e.V w).isLt])
        hbytes (by
          show L.writeF (255 + 1) ty (.int w (u64 (a.val e.V w))) (zeros (w / 8)) ⟨Array.replicate (w / 8) stUndef⟩ 0 = _
          simp [Layout.writeF, hres, leafBits, hw64, show (w + 7) / 8 = w / 8 by omega]; rfl)
    | _ => exact wp_unsup
  | float kf =>
    cases x with
    | flt kf' a =>
      simp only; refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
      cases fkind_beq hk.1
      have hv : v = .flt kf (u64 (a.val e.V kf.bits)) := hx; subst hv
      obtain ⟨_, _, hk8, hk64⟩ := ProofUtil.fkind_layout_facts kf
      refine wp_bytesOfSM e hk8.symm hk64 a fun bs s1 h1s hbs => k bs s1 h1s fun g => ?_
      obtain ⟨hlen, hbytes⟩ := hbs g
      obtain ⟨ti, hinfo, htis⟩ := info_float_flat L ty kf hres
      refine encode_scalar_bytes e L ty _ hinfo htis hlen (toNat_u64_bv hk64 _) hbytes (by
        show L.writeF (255 + 1) ty (.flt kf (u64 (a.val e.V kf.bits))) (zeros (kf.bits / 8)) ⟨Array.replicate (kf.bits / 8) stUndef⟩ 0 = _
        simp [Layout.writeF, hres, leafBits]; rfl)
    | _ => exact wp_unsup
  | vec n eTy =>
    cases x with
    | vec es =>
      cases v <;> try exact hx.elim
      rename_i xs; simp only
      refine wp_if_unsup fun hlen0 => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen0
      obtain ⟨hesLen, hnPos⟩ := hlen0
      have hxsLen : xs.size = n := by have := hx.length; simp at this; omega
      cases hresE : L.resolve eTy with
      | int w =>
        simp only; refine wp_if_unsup fun hw => ?_
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
        obtain ⟨⟨h0, hw64⟩, hdiv⟩ := hw
        have hdiv' : w % 8 = 0 := by simpa using hdiv
        let eb := w / 8
        refine wp_bind (wp_mapM_sm e (R := fun sv (chunk : List Arg) =>
            ∃ a, sv = .int w a ∧ chunk.length = eb ∧
              ∀ j (hj : j < eb) (hj2 : j < chunk.length),
                (chunk[j].val e.V 8).toNat = ((a.val e.V w).toNat / 2 ^ (8 * j)) % 256)
          (fun sv _ _ k => by
            cases sv with
            | int w' a =>
              dsimp only; refine wp_if_unsup fun hweq => ?_
              simp only [beq_iff_eq] at hweq; subst hweq
              exact wp_bytesOfSM e (by omega : w = 8 * eb) hw64 a fun ch s1 h1s hch => k ch s1 h1s fun g => by
                obtain ⟨hl, hb⟩ := hch g; exact ⟨a, rfl, hl, hb⟩
            | _ => exact wp_unsup)
          es fun chunks s1 h1s hchunks => wp_pure (k chunks.flatten s1 h1s fun g => ?_))
        obtain ⟨hclen, hcall⟩ := hchunks g
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_int_flat L eTy w hresE hdiv'
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_scalar_flat L ty eTy (.int w) n eb
          ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩
          hres hresE (by intro h; cases h; omega) (fun _ => rfl) (by simp only [eb]; omega)
        refine encode_vec_flat e L ty eTy (bits := w) hres (by rw [hresE]; intro h; cases h; omega)
          hesLen hxsLen hclen hinfoE htiEs hinfoV htiVs fun i hi1 hi2 => ?_
        obtain ⟨a, haeq, hl, hb⟩ := hcall i hi1 hi2
        have hxi : xs[i]'(by omega) = .int w (u64 (a.val e.V w)) := by
          have := SVsOK.getElem hx i hi1 (by simp; omega); rw [haeq] at this; exact this
        refine ⟨a, u64 (a.val e.V w) &&& mask w,
          by rw [Sem.toNat_and_mask _ _ hw64, toNat_u64_bv hw64, Nat.mod_eq_of_lt (a.val e.V w).isLt],
          hl, hb, fun d' s' => ?_⟩
        show L.writeF (254 + 1) eTy (xs[i]'(by omega)) d' s' (0 + i * eb) = _
        rw [hxi]; simp [Layout.writeF, hresE, leafBits, hw64, show (w + 7) / 8 = eb by omega]; rfl
      | float kf =>
        simp only; refine wp_if_unsup fun _ => ?_
        let eb := kf.bits / 8
        obtain ⟨_, _, hk8, hk64⟩ := ProofUtil.fkind_layout_facts kf
        refine wp_bind (wp_mapM_sm e (R := fun sv (chunk : List Arg) =>
            ∃ a, sv = .flt kf a ∧ chunk.length = eb ∧
              ∀ j (hj : j < eb) (hj2 : j < chunk.length),
                (chunk[j].val e.V 8).toNat = ((a.val e.V kf.bits).toNat / 2 ^ (8 * j)) % 256)
          (fun sv _ _ k => by
            cases sv with
            | flt kf' a =>
              dsimp only; refine wp_if_unsup fun hkeq => ?_
              cases fkind_beq hkeq
              exact wp_bytesOfSM e hk8.symm hk64 a fun ch s1 h1s hch => k ch s1 h1s fun g => by
                obtain ⟨hl, hb⟩ := hch g; exact ⟨a, rfl, hl, hb⟩
            | _ => exact wp_unsup)
          es fun chunks s1 h1s hchunks => wp_pure (k chunks.flatten s1 h1s fun g => ?_))
        obtain ⟨hclen, hcall⟩ := hchunks g
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_float_flat L eTy kf hresE
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_scalar_flat L ty eTy (.float kf) n eb
          ⟨kf.bits / 8, kf.bits / 8, kf.bits / 8⟩ hres hresE (fun h => by cases h) (fun _ => rfl) rfl
        refine encode_vec_flat e L ty eTy (bits := kf.bits) hres (by rw [hresE]; intro h; cases h)
          hesLen hxsLen hclen hinfoE htiEs hinfoV htiVs fun i hi1 hi2 => ?_
        obtain ⟨a, haeq, hl, hb⟩ := hcall i hi1 hi2
        have hxi : xs[i]'(by omega) = .flt kf (u64 (a.val e.V kf.bits)) := by
          have := SVsOK.getElem hx i hi1 (by simp; omega); rw [haeq] at this; exact this
        refine ⟨a, u64 (a.val e.V kf.bits), toNat_u64_bv hk64 _, hl, hb, fun d' s' => ?_⟩
        show L.writeF (254 + 1) eTy (xs[i]'(by omega)) d' s' (0 + i * eb) = _
        rw [hxi]; simp [Layout.writeF, hresE, leafBits]; rfl
      | _ => exact wp_unsup
    | _ => exact wp_unsup
  | _ => exact wp_unsup

private theorem anyEq_allInit (st : ByteArray) (o n : Nat) (c : UInt8) (hc : c ≠ stInit)
    (h : ∀ j, j < n → st.get! (o + j) = stInit) : anyEq st o c n = false := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq]
    have h0 := h 0 (Nat.zero_lt_succ _); simp only [Nat.add_zero] at h0
    rw [h0, show (stInit == c) = false by simp [hc.symm]]
    exact ih (o + 1) fun j hj => by simpa [show o + (j + 1) = o + 1 + j by omega] using h (j + 1) (by omega)

private theorem getLE_eq_concat_u64 (e : SEnv) {d : ByteArray} {sl : List Arg} {r : Arg}
    {o eb bits : Nat} (heb : eb ≤ 8) (h8 : 8 * eb = bits) (hbits : bits ≤ 64)
    (hsllen : sl.length = eb) (hd : o + eb ≤ d.size)
    (hr : (r.val e.V (8 * sl.length)).toNat =
      (List.range sl.length).foldl (fun acc j => acc + (sl[j]!.val e.V 8).toNat * 2 ^ (8 * j)) 0)
    (hbytes : ∀ j (hj : j < eb), (d.get! (o + j)).toNat = ((sl[j]'(by omega)).val e.V 8).toNat) :
    getLE d o eb = u64 (r.val e.V bits) := by
  apply UInt64.toNat_inj.mp
  rw [getLE_eq_enum d o eb heb hd, toNat_u64_bv hbits]
  have hrv : (r.val e.V bits).toNat = (r.val e.V (8 * sl.length)).toNat := by rw [hsllen, h8]
  rw [hrv, hr, hsllen]
  exact ProofUtil.list_foldl_range_congr eb 0 fun j hj _ => by
    rw [getElem!_pos sl j (by omega), hbytes j hj]

private theorem decode_vec_flat (e : SEnv) (L : Layout) (ty eTy : Ty) {n eb : Nat}
    {bs : List Arg} {es : List SV} {d st : ByteArray} {tiE tiV : Info}
    (hres : L.resolve ty = .vec n eTy) (hni1 : L.resolve eTy ≠ .int 1)
    (hblen : bs.length = n * eb) (hlen : es.length = n)
    (hinfoE : L.info eTy = .ok tiE) (htiEs : tiE.size = eb)
    (hinfoV : L.info ty = .ok tiV) (htiVs : tiV.size = eb * n)
    (hall : ∀ i (hi : i < n), ∃ v', L.readF 255 eTy d st (0 + i * eb) = .ok v' ∧ SVOK e.V (es[i]'(by omega)) v') :
    ∃ ti v', L.info ty = .ok ti ∧ ti.size = bs.length ∧ L.decode ty d st 0 = .ok v' ∧ SVOK e.V (.vec es) v' := by
  obtain ⟨vs, hmap, hvlen, hvs⟩ := ProofUtil.list_mapM_range_except_ok
    (f := fun i => L.readF 255 eTy d st (0 + i * eb))
    (P := fun i v' => ∀ hi : i < es.length, SVOK e.V es[i] v')
    (fun i hi => let ⟨v', hr, hok⟩ := hall i hi; ⟨v', hr, fun _ => hok⟩)
  refine ⟨tiV, .vec vs.toArray, hinfoV, by rw [htiVs, Nat.mul_comm]; exact hblen.symm, ?_,
    by show SVsOK e.V es vs.toArray.toList; rw [List.toList_toArray]
       exact svsOK_of_getElem (by omega) fun i h1 h2 => hvs i h2 h1⟩
  show L.readF (255 + 1) ty d st 0 = _
  conv => lhs; unfold Layout.readF; rw [hres]
  cases hre : L.resolve eTy with
  | int w =>
    cases w with
    | zero => simp only [hinfoE, htiEs, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hmap]; rfl
    | succ m => cases m with
      | zero => exact absurd hre hni1
      | succ _ => simp only [hinfoE, htiEs, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hmap]; rfl
  | _ => simp only [hinfoE, htiEs, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range, hmap]; rfl

theorem wp_decodeFlatSM (e : SEnv) (L : Layout) (ty : Ty) (bs : List Arg)
    {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
        (∀ i (hi : i < bs.length), (d.get! i).toNat = (bs[i].val e.V 8).toNat ∧ st.get! i = stInit) →
      ∃ ti v', L.info ty = .ok ti ∧ ti.size = bs.length ∧
        L.decode ty d st 0 = .ok v' ∧ SVOK e.V sv v') → Q sv s') :
    Wp (decodeFlatSM L ty bs) s Q := by
  have hmask_u64 : ∀ {w : Nat} (hw : w ≤ 64) (x : BitVec w), u64 x &&& mask w = u64 x := fun hw x =>
    UInt64.toNat_inj.mp (by rw [Sem.toNat_and_mask _ _ hw, toNat_u64_bv hw, Nat.mod_eq_of_lt x.isLt])
  unfold decodeFlatSM
  cases hres : L.resolve ty with
  | int w =>
    simp only; refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨h0, hw64⟩, hdiv⟩, hblen⟩ := hw
    refine wp_bind (wp_concatBytesSM e bs fun r s1 h1s hr => wp_pure (k (.int w r) s1 h1s fun g d st hd hst hbytes => ?_))
    obtain ⟨ti, hinfo, htis⟩ := info_int_flat L ty w hres hdiv
    refine ⟨ti, .int w (getLE d 0 (w / 8) &&& mask w), hinfo, htis.trans hblen.symm, ?_, ?_⟩
    · show L.readF (255 + 1) ty d st 0 = _
      simp only [Layout.readF, hres, leafSize, show (w + 7) / 8 = w / 8 by omega,
        anyEq_allInit st 0 (w / 8) stPoison (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        anyEq_allInit st 0 (w / 8) stUndef (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        Bool.false_eq_true, ↓reduceIte, readLeaf, hw64, ↓reduceIte]; rfl
    · show Val.int w _ = Val.int w (u64 (r.val e.V w))
      rw [getLE_eq_concat_u64 e (by omega) (by omega) hw64 hblen (by omega) (hr g (by omega))
        (fun j hj => by simpa using (hbytes j (by omega)).1), hmask_u64 hw64]
  | float kf =>
    simp only; refine wp_if_unsup fun hk => ?_
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
    obtain ⟨_, hblen⟩ := hk
    obtain ⟨_, hkf8, hk8, hk64⟩ := ProofUtil.fkind_layout_facts kf
    refine wp_bind (wp_concatBytesSM e bs fun r s1 h1s hr => wp_pure (k (.flt kf r) s1 h1s fun g d st hd hst hbytes => ?_))
    obtain ⟨ti, hinfo, htis⟩ := info_float_flat L ty kf hres
    refine ⟨ti, .flt kf (getLE d 0 (kf.bits / 8)), hinfo, htis.trans hblen.symm, ?_, ?_⟩
    · show L.readF (255 + 1) ty d st 0 = _
      simp only [Layout.readF, hres, leafSize,
        anyEq_allInit st 0 (kf.bits / 8) stPoison (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        anyEq_allInit st 0 (kf.bits / 8) stUndef (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        Bool.false_eq_true, ↓reduceIte, readLeaf]; rfl
    · show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
      rw [getLE_eq_concat_u64 e hkf8 hk8 hk64 hblen (by omega) (hr g (by omega))
        (fun j hj => by simpa using (hbytes j (by omega)).1)]
  | vec n eTy =>
    simp only
    by_cases hnPos : n > 0
    · simp only [hnPos, ↓reduceIte]
      have hslice_get : ∀ {eb i j : Nat} (hbl : bs.length = n * eb) (hi : i < n) (hj : j < eb),
          ((bs.drop (i * eb)).take eb).length = eb ∧
          (((bs.drop (i * eb)).take eb)[j]'(by simp [List.length_take, List.length_drop]; have : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega); rw [Nat.succ_mul] at this; omega)) =
            bs[i * eb + j]'(by have : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega); rw [Nat.succ_mul] at this; omega) := fun {eb i j} hbl hi hj => by
        have hbd : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
        rw [Nat.succ_mul] at hbd
        exact ⟨by simp [List.length_take, List.length_drop]; omega, by simp [List.getElem_take, List.getElem_drop]⟩
      cases hresE : L.resolve eTy with
      | int w =>
        simp only; refine wp_if_unsup fun hw => ?_
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq, beq_iff_eq] at hw
        obtain ⟨⟨⟨h0, hw64⟩, hdiv⟩, hblen⟩ := hw
        let eb := w / 8
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_int_flat L eTy w hresE hdiv
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_scalar_flat L ty eTy (.int w) n eb
          ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩
          hres hresE (by intro h; cases h; omega) (fun _ => rfl) (by simp only [eb]; omega)
        refine wp_bind (wp_mapM_sm e (R := fun i sv => i < n →
          ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
            (∀ j (hj : j < bs.length), (d.get! j).toNat = (bs[j].val e.V 8).toNat ∧ st.get! j = stInit) →
            ∃ v', L.readF 255 eTy d st (0 + i * eb) = .ok v' ∧ SVOK e.V sv v')
          (fun i _ _ k => by
            let sl := (bs.drop (i * eb)).take eb
            refine wp_bind (wp_concatBytesSM e sl fun r s1 h1s hr => wp_pure (k (.int w r) s1 h1s fun g hi d st hd hst hbytes => ?_))
            have hbound : i * eb + eb ≤ bs.length := by
              have h1 : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
              rw [Nat.succ_mul] at h1; rw [hblen]; exact h1
            have heb_pos : 0 < eb := by omega
            have hsllen : sl.length = eb := (hslice_get hblen hi heb_pos).1
            refine ⟨.int w (getLE d (0 + i * eb) eb &&& mask w), ?_, ?_⟩
            · show L.readF (254 + 1) eTy d st (0 + i * eb) = _
              simp only [Layout.readF, hresE, leafSize, show (w + 7) / 8 = eb by omega,
                anyEq_allInit st (0 + i * eb) eb stPoison (by decide) (fun j hj => by simpa [Nat.zero_add] using (hbytes (i * eb + j) (by omega)).2),
                anyEq_allInit st (0 + i * eb) eb stUndef (by decide) (fun j hj => by simpa [Nat.zero_add] using (hbytes (i * eb + j) (by omega)).2),
                Bool.false_eq_true, ↓reduceIte, readLeaf, hw64, ↓reduceIte]; rfl
            · show Val.int w _ = Val.int w (u64 (r.val e.V w))
              have hd_bd : 0 + i * eb + eb ≤ d.size := by rw [Nat.zero_add, hd]; exact hbound
              have hsl8 : sl.length ≤ 8 := by rw [hsllen]; omega
              rw [getLE_eq_concat_u64 e (by omega) (by omega) hw64 hsllen hd_bd (hr g hsl8)
                (fun j hj => by rw [(hslice_get hblen hi hj).2, Nat.zero_add]; exact (hbytes (i * eb + j) (by omega)).1),
                hmask_u64 hw64])
          (List.range n) fun es s1 h1s hes => wp_pure (k (.vec es) s1 h1s fun g d st hd hst hbytes => ?_))
        obtain ⟨hlen, hall⟩ := hes g
        refine decode_vec_flat e L ty eTy hres (by rw [hresE]; intro h; cases h; omega) hblen (by simpa using hlen)
          hinfoE htiEs hinfoV htiVs fun i hi => by
            have := hall i (by simpa using hi) (by simp at hlen; omega); simp only [List.getElem_range] at this
            exact this hi d st hd hst hbytes
      | float kf =>
        simp only; refine wp_if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
        obtain ⟨_, hblen⟩ := hk
        let eb := kf.bits / 8
        obtain ⟨_, hkf8, hk8, hk64⟩ := ProofUtil.fkind_layout_facts kf
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_float_flat L eTy kf hresE
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_scalar_flat L ty eTy (.float kf) n eb
          ⟨kf.bits / 8, kf.bits / 8, kf.bits / 8⟩ hres hresE (fun h => by cases h) (fun _ => rfl) rfl
        refine wp_bind (wp_mapM_sm e (R := fun i sv => i < n →
          ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
            (∀ j (hj : j < bs.length), (d.get! j).toNat = (bs[j].val e.V 8).toNat ∧ st.get! j = stInit) →
            ∃ v', L.readF 255 eTy d st (0 + i * eb) = .ok v' ∧ SVOK e.V sv v')
          (fun i _ _ k => by
            let sl := (bs.drop (i * eb)).take eb
            refine wp_bind (wp_concatBytesSM e sl fun r s1 h1s hr => wp_pure (k (.flt kf r) s1 h1s fun g hi d st hd hst hbytes => ?_))
            have hbound : i * eb + eb ≤ bs.length := by
              have h1 : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
              rw [Nat.succ_mul] at h1; rw [hblen]; exact h1
            have heb_pos : 0 < eb := by cases kf <;> decide
            have hsllen : sl.length = eb := (hslice_get hblen hi heb_pos).1
            refine ⟨.flt kf (getLE d (0 + i * eb) eb), ?_, ?_⟩
            · show L.readF (254 + 1) eTy d st (0 + i * eb) = _
              conv => lhs; unfold Layout.readF
              simp only [hresE, leafSize, show kf.bits / 8 = eb from rfl,
                anyEq_allInit st (0 + i * eb) eb stPoison (by decide) (fun j hj => by simpa [Nat.zero_add] using (hbytes (i * eb + j) (by omega)).2),
                anyEq_allInit st (0 + i * eb) eb stUndef (by decide) (fun j hj => by simpa [Nat.zero_add] using (hbytes (i * eb + j) (by omega)).2),
                Bool.false_eq_true, ↓reduceIte, readLeaf]; rfl
            · show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
              have hd_bd : 0 + i * eb + eb ≤ d.size := by rw [Nat.zero_add, hd]; exact hbound
              have hsl8 : sl.length ≤ 8 := by rw [hsllen]; exact hkf8
              rw [getLE_eq_concat_u64 e hkf8 hk8 hk64 hsllen hd_bd (hr g hsl8)
                (fun j hj => by rw [(hslice_get hblen hi hj).2, Nat.zero_add]; exact (hbytes (i * eb + j) (by omega)).1)])
          (List.range n) fun es s1 h1s hes => wp_pure (k (.vec es) s1 h1s fun g d st hd hst hbytes => ?_))
        obtain ⟨hlen, hall⟩ := hes g
        refine decode_vec_flat e L ty eTy hres (by rw [hresE]; intro h; cases h) hblen (by simpa using hlen)
          hinfoE htiEs hinfoV htiVs fun i hi => by
            have := hall i (by simpa using hi) (by simp at hlen; omega); simp only [List.getElem_range] at this
            exact this hi d st hd hst hbytes
      | _ => exact wp_unsup
    · simp only [hnPos, ↓reduceIte]; exact wp_bind wp_unsup
  | _ => exact wp_unsup

theorem bitcastOk_no_i1 (L : Layout) (src dst : Ty)
    (h1 : ∀ n e, L.resolve src = .vec n e → L.resolve e ≠ .int 1)
    (h2 : ∀ n e, L.resolve dst = .vec n e → L.resolve e ≠ .int 1) :
    Concrete.bitcastOk L src dst = true := by
  have hne : ∀ e b, L.resolve e ≠ .int 1 →
      (match L.resolve e with | .int 1 => b | _ => true) = true := fun e b h => by
    cases he : L.resolve e with
    | int w => cases w with | zero => rfl | succ m => cases m with | zero => exact absurd he h | succ _ => rfl
    | _ => rfl
  unfold Concrete.bitcastOk
  split
  · rename_i n e _ hs _; exact hne e _ (h1 n e hs)
  · rename_i _ n e _ hd; exact hne e _ (h2 n e hd)
  · rfl

theorem ptr_add_toInt {O D : BitVec 64} {Dz : Int} (hd : D = BitVec.ofInt 64 Dz)
    (h : O.signExtend 65 + D.signExtend 65 = (O + D).signExtend 65) :
    (O + D).toInt = O.toInt + Concrete.wrap64 Dz := by
  rw [sadd_exact O D h, wrap64_eq, hd]

end AIRLean.Prove
