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
  | .barrier prio line s', out => ∃ t' args,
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

theorem ofValList_ok_aux (h1 : ∀ v sv, SV.ofVal v = some sv → SVOK V sv v) :
    ∀ {vs : List Val} {svs : List SV}, SV.ofVal.ofValList vs = some svs → SVsOK V svs vs
  | [], _, h => by simp only [SV.ofVal.ofValList, Option.some.injEq] at h; subst h; trivial
  | v :: vs, svs, h => by
    simp only [SV.ofVal.ofValList, bind, Option.bind] at h
    cases hv : SV.ofVal v with
    | none => rw [hv] at h; cases h
    | some s =>
      rw [hv] at h
      cases hl : SV.ofVal.ofValList vs with
      | none => rw [hl] at h; cases h
      | some ss =>
        rw [hl] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        exact ⟨h1 v s hv, ofValList_ok_aux h1 hl⟩

theorem ofVal_ok : ∀ {v : Val} {sv : SV}, SV.ofVal v = some sv → SVOK V sv v
  | .int w b, sv, h => by
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hw
      show _ = _
      rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2.2]; simp
    · cases h
  | .flt k b, sv, h => by
    simp only [SV.ofVal] at h
    split at h
    · cases h
      rename_i hb
      show _ = _
      rw [Arg.val, Int.u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; simp
    · cases h
  | .ptr as ⟨al, off⟩, sv, h => by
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
  | .vec es, sv, h => by
    simp only [SV.ofVal, Option.map_eq_some_iff] at h
    obtain ⟨svs, hlist, rfl⟩ := h
    have : ∀ (l : List Val) (ss : List SV), (∀ x ∈ l, sizeOf x < sizeOf (Val.vec es)) →
        SV.ofVal.ofValList l = some ss → SVsOK V ss l := by
      intro l
      induction l with
      | nil => intro ss _ hl; simp only [SV.ofVal.ofValList, Option.some.injEq] at hl; subst hl; trivial
      | cons x xs ih =>
        intro ss hsz hl
        simp only [SV.ofVal.ofValList, bind, Option.bind] at hl
        cases hx : SV.ofVal x with
        | none => rw [hx] at hl; cases hl
        | some s =>
          rw [hx] at hl
          cases hxs : SV.ofVal.ofValList xs with
          | none => rw [hxs] at hl; cases hl
          | some ss' =>
            rw [hxs] at hl; simp only [pure, Option.some.injEq] at hl; subst hl
            have hlt : sizeOf x < sizeOf (Val.vec es) := hsz x (.head _)
            exact ⟨ofVal_ok hx, ih ss' (fun y hy => hsz y (.tail _ hy)) hxs⟩
    exact this es.toList svs (fun x hx => by
      have h1 := List.sizeOf_lt_of_mem hx
      cases es; simp_all; omega) hlist
  | .agg fs, sv, h => by
    simp only [SV.ofVal, Option.map_eq_some_iff] at h
    obtain ⟨svs, hlist, rfl⟩ := h
    have : ∀ (l : List Val) (ss : List SV), (∀ x ∈ l, sizeOf x < sizeOf (Val.agg fs)) →
        SV.ofVal.ofValList l = some ss → SVsOK V ss l := by
      intro l
      induction l with
      | nil => intro ss _ hl; simp only [SV.ofVal.ofValList, Option.some.injEq] at hl; subst hl; trivial
      | cons x xs ih =>
        intro ss hsz hl
        simp only [SV.ofVal.ofValList, bind, Option.bind] at hl
        cases hx : SV.ofVal x with
        | none => rw [hx] at hl; cases hl
        | some s =>
          rw [hx] at hl
          cases hxs : SV.ofVal.ofValList xs with
          | none => rw [hxs] at hl; cases hl
          | some ss' =>
            rw [hxs] at hl; simp only [pure, Option.some.injEq] at hl; subst hl
            have hlt : sizeOf x < sizeOf (Val.agg fs) := hsz x (.head _)
            exact ⟨ofVal_ok hx, ih ss' (fun y hy => hsz y (.tail _ hy)) hxs⟩
    exact this fs.toList svs (fun x hx => by
      have h1 := List.sizeOf_lt_of_mem hx
      cases fs; simp_all; omega) hlist
  | .poison _, sv, h => by simp only [SV.ofVal, Option.some.injEq] at h; subst h; trivial
  | .undef _, sv, h => by simp only [SV.ofVal, Option.some.injEq] at h; subst h; trivial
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

theorem wp_zipWithM2 {α β γ : Type} {f : α → β → SM γ} {R : α → β → γ → Prop}
    (hf : ∀ a b s (Q : γ → SS → Prop),
      (∀ c s', SLe s s' → (Good e s' → R a b c) → Q c s') → Wp (f a b) s Q) :
    ∀ (xs : List α) (ys : List β) {s : SS} {Q : List γ → SS → Prop},
    (∀ zs s', SLe s s' → (Good e s' → xs.length = ys.length ∧ zs.length = xs.length ∧
      ∀ i (h1 : i < xs.length) (h2 : i < ys.length) (h3 : i < zs.length), R xs[i] ys[i] zs[i]) → Q zs s') →
    Wp (zipWithM2 f xs ys) s Q
  | [], [], s, Q, k =>
    wp_pure (k [] s (SLe.refl s) fun _ => ⟨rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩)
  | x :: xs, y :: ys, s, Q, k => by
    unfold zipWithM2
    refine wp_bind (hf x y s _ fun z s1 hs1 hz =>
      wp_bind (wp_zipWithM2 hf xs ys fun zs s2 hs2 hzs =>
        wp_pure (k (z :: zs) s2 (hs1.trans hs2) fun g => ?_)))
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    refine ⟨by simp [hxy], by simp [hlen], fun i h1 h2 h3 => ?_⟩
    cases i with
    | zero => simpa using hz (g.mono hs2)
    | succ i => exact hall i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) (Nat.lt_of_succ_lt_succ h3)
  | [], _ :: _, _, _, _ => by unfold zipWithM2; exact wp_unsup
  | _ :: _, [], _, _, _ => by unfold zipWithM2; exact wp_unsup

theorem wp_zipWithM3 {α β γ δ : Type} {f : α → β → γ → SM δ} {R : α → β → γ → δ → Prop}
    (hf : ∀ a b c s (Q : δ → SS → Prop),
      (∀ d s', SLe s s' → (Good e s' → R a b c d) → Q d s') → Wp (f a b c) s Q) :
    ∀ (xs : List α) (ys : List β) (zs : List γ) {s : SS} {Q : List δ → SS → Prop},
    (∀ ws s', SLe s s' → (Good e s' → xs.length = ys.length ∧ ys.length = zs.length ∧ ws.length = xs.length ∧
      ∀ i (h1 : i < xs.length) (h2 : i < ys.length) (h3 : i < zs.length) (h4 : i < ws.length),
        R xs[i] ys[i] zs[i] ws[i]) → Q ws s') →
    Wp (zipWithM3 f xs ys zs) s Q
  | [], [], [], s, Q, k =>
    wp_pure (k [] s (SLe.refl s) fun _ => ⟨rfl, rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩)
  | x :: xs, y :: ys, z :: zs, s, Q, k => by
    unfold zipWithM3
    refine wp_bind (hf x y z s _ fun w s1 hs1 hw =>
      wp_bind (wp_zipWithM3 hf xs ys zs fun ws s2 hs2 hws =>
        wp_pure (k (w :: ws) s2 (hs1.trans hs2) fun g => ?_)))
    obtain ⟨hxy, hyz, hlen, hall⟩ := hws g
    refine ⟨by simp [hxy], by simp [hyz], by simp [hlen], fun i h1 h2 h3 h4 => ?_⟩
    cases i with
    | zero => simpa using hw (g.mono hs2)
    | succ i =>
      exact hall i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        (Nat.lt_of_succ_lt_succ h3) (Nat.lt_of_succ_lt_succ h4)
  | [], [], _ :: _, _, _, _ | [], _ :: _, [], _, _, _ | [], _ :: _, _ :: _, _, _, _
  | _ :: _, [], [], _, _, _ | _ :: _, [], _ :: _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by
    unfold zipWithM3; exact wp_unsup

theorem lsb_imm (V : Nat → PBV) (v : Nat) : ((Arg.imm v).val V 1).getLsbD 0 = decide (v % 2 = 1) := by
  show (BitVec.ofNat 1 v).getLsbD 0 = _
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

theorem wp_iteSV (c : Arg) (sa sb : SV) {va vb : Val} (ha : SVOK e.V sa va) (hb : SVOK e.V sb vb)
    {s : SS} {Q : SV → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → SVOK e.V r (bif (c.val e.V 1).getLsbD 0 then va else vb)) → Q r s') :
    Wp (iteSV c sa sb) s Q := by
  match hsa : sa, hsb : sb with
  | .int w y, .int w' z =>
    unfold iteSV
    refine wp_if_unsup fun hw => wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
    simp only [beq_iff_eq] at hw; subst hw
    have ha : va = _ := ha; have hb : vb = _ := hb; subst ha hb
    show _ = _
    rw [v1 g]; cases (c.val e.V 1).getLsbD 0 <;> rfl
  | .flt kf y, .flt kf' z =>
    unfold iteSV
    refine wp_if_unsup fun hw => wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
    have hkeq : kf = kf' := by cases kf <;> cases kf' <;> simp at hw <;> rfl
    subst hkeq
    have ha : va = _ := ha; have hb : vb = _ := hb; subst ha hb
    show _ = _
    rw [v1 g]; cases (c.val e.V 1).getLsbD 0 <;> rfl
  | .ptr as al y, .ptr as' al' z =>
    unfold iteSV
    split
    · rename_i hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw; obtain ⟨rfl, rfl⟩ := hw
      refine wp_bind (wp_ite e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have ha : va = _ := ha; have hb : vb = _ := hb; subst ha hb
      show _ = _
      rw [v1 g]; cases (c.val e.V 1).getLsbD 0 <;> rfl
    · split
      · rename_i _ v
        refine wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        rw [lsb_imm]
        by_cases hvb : v % 2 = 1 <;> simp [hvb, ha, hb]
      · exact wp_unsup
  | .vec xs, .vec ys =>
    cases va <;> try exact ha.elim
    cases vb <;> try exact hb.elim
    rename_i vas vbs
    unfold iteSV
    refine wp_if_unsup fun hlen => ?_
    simp only [beq_iff_eq] at hlen
    have hlist : ∀ (l1 l2 : List SV) (v1 v2 : List Val),
        (∀ x ∈ l1, sizeOf x < sizeOf (SV.vec xs)) →
        SVsOK e.V l1 v1 → SVsOK e.V l2 v2 →
        ∀ {s : SS} {Q : List SV → SS → Prop},
        (∀ rs s', SLe s s' → (Good e s' → SVsOK e.V rs (bif (c.val e.V 1).getLsbD 0 then v1 else v2)) → Q rs s') →
        Wp (iteSV.iteSVList c l1 l2) s Q := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 v1 v2 _ h1 h2 s Q k
        cases l2 with
        | cons => unfold iteSV.iteSVList; exact wp_unsup
        | nil =>
          cases v1 <;> try exact h1.elim
          cases v2 <;> try exact h2.elim
          unfold iteSV.iteSVList
          exact wp_pure (k [] s (SLe.refl s) fun _ => by cases (c.val e.V 1).getLsbD 0 <;> trivial)
      | cons x1 r1 ih =>
        intro l2 v1 v2 hsz h1 h2 s Q k
        cases l2 with
        | nil => unfold iteSV.iteSVList; exact wp_unsup
        | cons x2 r2 =>
          cases v1 <;> try exact h1.elim
          cases v2 <;> try exact h2.elim
          unfold iteSV.iteSVList
          have hlt : sizeOf x1 < sizeOf (SV.vec xs) := hsz x1 (.head _)
          refine wp_bind (wp_iteSV c x1 x2 h1.1 h2.1 fun r s1 h1s hr =>
            wp_bind (ih r2 _ _ (fun y hy => hsz y (.tail _ hy)) h1.2 h2.2 fun rs s2 h2s hrs =>
              wp_pure (k (r :: rs) s2 (h1s.trans h2s) fun g => ?_)))
          have hr1 := hr (g.mono h2s)
          have hr2 := hrs g
          cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at hr1 hr2 ⊢
          · exact ⟨hr1, hr2⟩
          · exact ⟨hr1, hr2⟩
    refine wp_bind (hlist xs ys vas.toList vbs.toList (fun x hx => by
      have := List.sizeOf_lt_of_mem hx; simp_all; omega) ha hb fun rs s1 h1s hrs =>
        wp_pure (k (.vec rs) s1 h1s fun g => ?_))
    have h := hrs g
    cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at h ⊢ <;> exact h
  | .agg xs, .agg ys =>
    cases va <;> try exact ha.elim
    cases vb <;> try exact hb.elim
    rename_i vas vbs
    unfold iteSV
    refine wp_if_unsup fun hlen => ?_
    simp only [beq_iff_eq] at hlen
    have hlist : ∀ (l1 l2 : List SV) (v1 v2 : List Val),
        (∀ x ∈ l1, sizeOf x < sizeOf (SV.agg xs)) →
        SVsOK e.V l1 v1 → SVsOK e.V l2 v2 →
        ∀ {s : SS} {Q : List SV → SS → Prop},
        (∀ rs s', SLe s s' → (Good e s' → SVsOK e.V rs (bif (c.val e.V 1).getLsbD 0 then v1 else v2)) → Q rs s') →
        Wp (iteSV.iteSVList c l1 l2) s Q := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 v1 v2 _ h1 h2 s Q k
        cases l2 with
        | cons => unfold iteSV.iteSVList; exact wp_unsup
        | nil =>
          cases v1 <;> try exact h1.elim
          cases v2 <;> try exact h2.elim
          unfold iteSV.iteSVList
          exact wp_pure (k [] s (SLe.refl s) fun _ => by cases (c.val e.V 1).getLsbD 0 <;> trivial)
      | cons x1 r1 ih =>
        intro l2 v1 v2 hsz h1 h2 s Q k
        cases l2 with
        | nil => unfold iteSV.iteSVList; exact wp_unsup
        | cons x2 r2 =>
          cases v1 <;> try exact h1.elim
          cases v2 <;> try exact h2.elim
          unfold iteSV.iteSVList
          have hlt : sizeOf x1 < sizeOf (SV.agg xs) := hsz x1 (.head _)
          refine wp_bind (wp_iteSV c x1 x2 h1.1 h2.1 fun r s1 h1s hr =>
            wp_bind (ih r2 _ _ (fun y hy => hsz y (.tail _ hy)) h1.2 h2.2 fun rs s2 h2s hrs =>
              wp_pure (k (r :: rs) s2 (h1s.trans h2s) fun g => ?_)))
          have hr1 := hr (g.mono h2s)
          have hr2 := hrs g
          cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at hr1 hr2 ⊢
          · exact ⟨hr1, hr2⟩
          · exact ⟨hr1, hr2⟩
    refine wp_bind (hlist xs ys vas.toList vbs.toList (fun x hx => by
      have := List.sizeOf_lt_of_mem hx; simp_all; omega) ha hb fun rs s1 h1s hrs =>
        wp_pure (k (.agg rs) s1 h1s fun g => ?_))
    have h := hrs g
    cases hcb : (c.val e.V 1).getLsbD 0 <;> simp only [hcb, Bool.cond_true, Bool.cond_false] at h ⊢ <;> exact h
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
        conv => lhs; rw [shuffleFill]
        simp only [hi, ↓reduceDIte]
        rfl
      rw [hsf_unfold]
      have hmi := hok i (Nat.le_refl _) hi
      cases hm : mask[i] with
      | none =>
        simp only [hm] at hmi ⊢
        by_cases hkn : (keep != 0) = true
        · refine ⟨out.set! i ud, by simp only [hkn, ↓reduceIte], by simp [hsz], trivial,
            fun j hj => by simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i ≠ j by omega],
            fun j hj1 _ => by simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i ≠ j by omega]⟩
        · have hknf : (keep != 0) = false := Bool.eq_false_iff.mpr hkn
          refine ⟨out, by simp only [hknf, Bool.false_eq_true, ↓reduceIte], hsz, trivial, fun _ _ => rfl, fun _ _ _ => rfl⟩
      | some k =>
        simp only [hm] at hmi ⊢
        by_cases hka : k < asC.size
        · have hka' : k < as.length := by omega
          have hok_k : SVOK V as[k]! asC[k]! := by
            rw [getElem!_pos as k hka', getElem!_pos asC k hka]
            exact SVsOK.getElem has k hka' (by simpa using hka)
          by_cases hskip : (keep == 2 && k == i) = true
          · simp only [hka, ↓reduceIte, hskip]
            have hskip' := hskip
            simp only [Bool.and_eq_true, beq_iff_eq] at hskip'
            obtain ⟨hk2eq, hki⟩ := hskip'
            refine ⟨out, rfl, hsz, Or.inl ⟨hka', by rw [hk2 hk2eq i (Nat.le_refl _) hi, ← hki]; exact hok_k⟩,
              fun _ _ => rfl, fun _ _ _ => rfl⟩
          · have hskipf : (keep == 2 && k == i) = false := Bool.eq_false_iff.mpr hskip
            simp only [hka, ↓reduceIte, hskipf, Bool.false_eq_true]
            have hget : (out.set! i asC[k]!)[i]! = asC[k]! := by
              simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i < out.size by omega]
            refine ⟨out.set! i asC[k]!, rfl, by simp [hsz], Or.inl ⟨hka', by rw [hget]; exact hok_k⟩,
              fun j hj => by simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i ≠ j by omega],
              fun j hj1 _ => by simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i ≠ j by omega]⟩
        · have hkb : k < asC.size + bsC.size := by omega
          have hkb' : k - as.length < bs.length := by omega
          have hkbC : k - asC.size < bsC.size := by omega
          have hok_k : SVOK V bs[k - as.length]! bsC[k - asC.size]! := by
            rw [getElem!_pos bs _ hkb', getElem!_pos bsC _ hkbC]
            have hidx : k - as.length = k - asC.size := by omega
            have h1 := SVsOK.getElem hbs (k - as.length) hkb' (by simp; omega)
            simpa [hidx] using h1
          by_cases hskip : (keep == 1 && k == asC.size + i) = true
          · simp only [hka, hkb, ↓reduceIte, hskip]
            have hskip' := hskip
            simp only [Bool.and_eq_true, beq_iff_eq] at hskip'
            obtain ⟨hk1eq, hki⟩ := hskip'
            refine ⟨out, rfl, hsz, Or.inr ⟨by omega, by omega, by
              rw [hk1 hk1eq i (Nat.le_refl _) hi, show i = k - asC.size by omega]; exact hok_k⟩,
              fun _ _ => rfl, fun _ _ _ => rfl⟩
          · have hskipf : (keep == 1 && k == asC.size + i) = false := Bool.eq_false_iff.mpr hskip
            simp only [hka, hkb, ↓reduceIte, hskipf, Bool.false_eq_true]
            have hget : (out.set! i bsC[k - asC.size]!)[i]! = bsC[k - asC.size]! := by
              simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i < out.size by omega]
            refine ⟨out.set! i bsC[k - asC.size]!, rfl, by simp [hsz],
              Or.inr ⟨by omega, by omega, by rw [hget]; exact hok_k⟩,
              fun j hj => by simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i ≠ j by omega],
              fun j hj1 _ => by simp [Array.set!, getElem!_def, Array.getElem?_setIfInBounds, show i ≠ j by omega]⟩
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
      constructor
      · intro hk; dsimp only [keep] at hk
        split at hk
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
        · split at hk <;> cases hk
      · intro hk; dsimp only [keep] at hk
        split at hk
        · cases hk
        · split at hk
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
          · cases hk
    have hout0_sz : out0.size = sh.mask.size := by
      dsimp only [out0]
      split
      · rename_i h1; exact (hk_sz.1 (by simpa using h1)).symm
      · split
        · rename_i h2; exact (hk_sz.2 (by simpa using h2)).symm
        · simp
    obtain ⟨out', hfill, hsz', hlanes⟩ := shuffleFill_ok as bs asC bsC has hbs sh.mask ud keep hk_sz 0 out0
      hout0_sz (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun h1 j _ _ => by dsimp only [out0]; simp [h1])
      (fun h2 j _ _ => by dsimp only [out0]; simp [h2]) hok
    refine ⟨.vec out', ?_, ?_⟩
    · simp only [shuffleVal, hfastC, Bool.false_eq_true, ↓reduceIte, shuffleValGen]
      change (shuffleFill asC bsC sh.mask ud keep 0 out0).map Val.vec = some (.vec out')
      rw [hfill]; rfl
    · show SVsOK e.V rs out'.toList
      refine svsOK_of_getElem (by simp at hlen ⊢; omega) fun j hj1 hj2 => ?_
      have hj3 : j < sh.mask.size := by simp at hlen ⊢; omega
      have hl := hlanes j hj3
      have hr := hall j (by simpa using hj3) hj1
      simp only [Array.getElem_toList] at hr
      have hgeto : out'.toList[j] = out'[j]! := by
        rw [Array.getElem_toList, getElem!_pos out' j (by simpa [hsz'] using hj3)]
      rw [hgeto]
      cases hm : sh.mask[j] with
      | none => rw [hm] at hr; rw [hr]; trivial
      | some idx =>
        rw [hm] at hr hl
        rcases hr with ⟨h1, heq⟩ | ⟨h1, h2, heq⟩
        · rw [heq]
          rcases hl with ⟨_, hok⟩ | ⟨hge, _, _⟩
          · exact hok
          · omega
        · rw [heq]
          rcases hl with ⟨hlt, _⟩ | ⟨_, _, hok⟩
          · omega
          · exact hok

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

theorem hasPtrList_false : ∀ {es : List SV},
    SV.hasPtr.hasPtrList es = false → ∀ x ∈ es, x.hasPtr = false
  | [], _, _, h => nomatch h
  | a :: as, h, x, hx => by
    simp only [SV.hasPtr.hasPtrList, Bool.or_eq_false_iff] at h
    cases hx with
    | head => exact h.1
    | tail _ hx => exact hasPtrList_false h.2 x hx

private theorem any_attach_eq_false {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs.toList, p x = false) :
    (xs.attach.any fun ⟨e, _⟩ => p e) = false := by
  rw [← Array.any_toList, Bool.eq_false_iff]
  intro ha
  obtain ⟨⟨x, hx⟩, _, hpx⟩ := List.any_eq_true.mp ha
  dsimp only at hpx
  exact absurd hpx (by rw [h x (by simpa using hx)]; decide)

private theorem any_eq_false_of {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs.toList, p x = false) :
    xs.any p = false := by
  rw [← Array.any_toList, Bool.eq_false_iff]
  intro ha
  obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp ha
  exact absurd hpx (by rw [h x hx]; decide)

private theorem map_id_of {α : Type} (xs : Array α) (f : α → α)
    (h : ∀ x ∈ xs.toList, f x = x) :
    xs.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map]
    exact h xs[i] (Array.getElem_mem_toList hi2)

private theorem map_attach_id {α : Type} (xs : Array α) (f : α → α)
    (h : ∀ x ∈ xs.toList, f x = x) :
    (xs.attach.map fun ⟨e, _⟩ => f e) = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_attach]
    exact h xs[i] (Array.getElem_mem_toList hi2)

private theorem svok_clean_rec {V : Nat → PBV} : ∀ {sv : SV} {v : Val}, SVOK V sv v → sv.hasUnset = false →
    isUnset v = false ∧ hasUndefRec v = false ∧ hasPoisonRec v = false ∧
      hasPoisonOrUndefRec v = false ∧ chooseRec v = v ∧
      ¬ (v matches .undef _) ∧ ¬ (v matches .poison _)
  | .unset, _, _, hu => by simp [SV.hasUnset] at hu
  | .int _ _, _, h, _ => by
    cases h
    exact ⟨rfl, by unfold hasUndefRec; rfl, by unfold hasPoisonRec; rfl,
      by unfold hasPoisonOrUndefRec; rfl, by unfold chooseRec; rfl, by simp, by simp⟩
  | .flt _ _, _, h, _ => by
    cases h
    exact ⟨rfl, by unfold hasUndefRec; rfl, by unfold hasPoisonRec; rfl,
      by unfold hasPoisonOrUndefRec; rfl, by unfold chooseRec; rfl, by simp, by simp⟩
  | .ptr _ _ _, _, h, _ => by
    cases h
    exact ⟨rfl, by unfold hasUndefRec; rfl, by unfold hasPoisonRec; rfl,
      by unfold hasPoisonOrUndefRec; rfl, by unfold chooseRec; rfl, by simp, by simp⟩
  | .vec es, .vec xs, h, hu => by
    simp only [SV.hasUnset] at hu
    have hall : ∀ x ∈ xs.toList,
        hasUndefRec x = false ∧ hasPoisonRec x = false ∧ hasPoisonOrUndefRec x = false ∧ chooseRec x = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hlen : es.length = xs.toList.length := h.length
      have hsv : SVOK V es[i] xs.toList[i] := SVsOK.getElem h i (by omega) hi
      have hne : es[i].hasUnset = false := hasUnsetList_false hu es[i] (List.getElem_mem (by omega))
      have hlt : sizeOf es[i] < sizeOf (SV.vec es) := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length)); simp; omega
      have := svok_clean_rec hsv hne
      exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · unfold hasUndefRec; exact any_attach_eq_false xs hasUndefRec fun x hx => (hall x hx).1
    · unfold hasPoisonRec; exact any_attach_eq_false xs hasPoisonRec fun x hx => (hall x hx).2.1
    · unfold hasPoisonOrUndefRec; exact any_attach_eq_false xs hasPoisonOrUndefRec fun x hx => (hall x hx).2.2.1
    · unfold chooseRec; rw [map_attach_id xs chooseRec fun x hx => (hall x hx).2.2.2]
  | .agg fs, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu
    have hall : ∀ x ∈ xs.toList,
        hasUndefRec x = false ∧ hasPoisonRec x = false ∧ hasPoisonOrUndefRec x = false ∧ chooseRec x = x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hlen : fs.length = xs.toList.length := h.length
      have hsv : SVOK V fs[i] xs.toList[i] := SVsOK.getElem h i (by omega) hi
      have hne : fs[i].hasUnset = false := hasUnsetList_false hu fs[i] (List.getElem_mem (by omega))
      have hlt : sizeOf fs[i] < sizeOf (SV.agg fs) := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < fs.length)); simp; omega
      have := svok_clean_rec hsv hne
      exact ⟨this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · unfold hasUndefRec; exact any_attach_eq_false xs hasUndefRec fun x hx => (hall x hx).1
    · unfold hasPoisonRec; exact any_attach_eq_false xs hasPoisonRec fun x hx => (hall x hx).2.1
    · unfold hasPoisonOrUndefRec; exact any_attach_eq_false xs hasPoisonOrUndefRec fun x hx => (hall x hx).2.2.1
    · unfold chooseRec; rw [map_attach_id xs chooseRec fun x hx => (hall x hx).2.2.2]
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ =>
    h.elim
termination_by sv => sizeOf sv
decreasing_by all_goals exact hlt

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
      have hall : ∀ x ∈ xs.toList, ¬ (x matches .undef _) ∧ ¬ (x matches .poison _) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hlen : es.length = xs.toList.length := h.length
        have h1 := svok_clean_rec (SVsOK.getElem h i (by omega) hi)
          (hasUnsetList_false hu es[i] (List.getElem_mem (by omega)))
        exact h1.2.2.2.2.2
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · unfold hasUndef
        exact any_eq_false_of xs _ fun x hx => by
          cases x with | undef _ => exact absurd (by simp) (hall _ hx).1 | _ => rfl
      · unfold hasPoison
        exact any_eq_false_of xs _ fun x hx => by
          cases x with | poison _ => exact absurd (by simp) (hall _ hx).2 | _ => rfl
      · unfold hasPoisonOrUndef
        exact any_eq_false_of xs _ fun x hx => by
          cases x with
          | undef _ => exact absurd (by simp) (hall _ hx).1
          | poison _ => exact absurd (by simp) (hall _ hx).2
          | _ => rfl
      · unfold choose
        show Val.vec (xs.map _) = Val.vec xs
        congr 1
        exact map_id_of xs _ fun x hx => by
          cases x with
          | undef _ => exact absurd (by simp) (hall _ hx).1
          | int _ _ => rfl
          | wide _ _ _ => rfl
          | flt _ _ => rfl
          | ptr _ _ => rfl
          | vec _ => rfl
          | agg _ => rfl
          | poison _ => rfl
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
  | .int _ _, _, h, _ => h
  | .flt _ _, _, h, _ => h
  | .ptr _ _ _, _, h, _ => h
  | .vec es, .vec xs, h, hu => by
    simp only [SV.hasUnset] at hu
    simp only [SV.toVal, toValList_eq_map]
    congr 1
    apply Array.toList_inj.mp
    rw [List.toList_toArray]
    have hlen : xs.toList.length = es.length := h.length.symm
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    have hlt : sizeOf es[i] < sizeOf (SV.vec es) := by
      have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length)); simp; omega
    exact svok_toVal (SVsOK.getElem h i (by omega) h1)
      (hasUnsetList_false hu es[i] (List.getElem_mem (by omega)))
  | .agg fs, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu
    simp only [SV.toVal, toValList_eq_map]
    congr 1
    apply Array.toList_inj.mp
    rw [List.toList_toArray]
    have hlen : xs.toList.length = fs.length := h.length.symm
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    have hlt : sizeOf fs[i] < sizeOf (SV.agg fs) := by
      have := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < fs.length)); simp; omega
    exact svok_toVal (SVsOK.getElem h i (by omega) h1)
      (hasUnsetList_false hu fs[i] (List.getElem_mem (by omega)))
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ =>
    h.elim
termination_by sv => sizeOf sv
decreasing_by all_goals exact hlt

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

theorem lift1_vec_ok {f : Val → R Val} {as : Array Val} {rs : List Val}
    (hlen : rs.length = as.size)
    (h : ∀ i (h1 : i < as.size) (h2 : i < rs.length), f as[i] = .ok rs[i]) :
    lift1 f (.vec as) = .ok (.vec rs.toArray) := by
  simp only [lift1, Functor.map, Except.map]
  suffices as.mapM f = .ok rs.toArray by rw [this]
  rw [Array.mapM_eq_mapM_toList]
  suffices as.toList.mapM f = .ok rs by rw [this]; rfl
  have : ∀ (l : List Val) (r : List Val), r.length = l.length →
      (∀ i (h1 : i < l.length) (h2 : i < r.length), f l[i] = .ok r[i]) →
      l.mapM f = .ok r := by
    intro l
    induction l with
    | nil => intro r hl _; cases r with | nil => rfl | cons => simp at hl
    | cons x l ih =>
      intro r hl hall
      cases r with
      | nil => simp at hl
      | cons y r =>
        simp only [List.mapM_cons]
        have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        have hrest := ih r (Nat.succ.inj hl) fun i h1 h2 =>
          hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        rw [h0, hrest]; rfl
  exact this as.toList rs (by simpa using hlen) fun i h1 h2 => by
    simpa [Array.getElem_toList] using h i (by simpa using h1) h2

theorem lift2_vec_ok {f : Val → Val → R Val} {as bs : Array Val} {rs : List Val}
    (hab : as.size = bs.size) (hlen : rs.length = as.size)
    (h : ∀ i (h1 : i < as.size) (h2 : i < bs.size) (h3 : i < rs.length), f as[i] bs[i] = .ok rs[i]) :
    lift2 f (.vec as) (.vec bs) = .ok (.vec rs.toArray) := by
  simp only [lift2, hab, beq_self_eq_true, ↓reduceIte, Functor.map, Except.map]
  suffices (as.zip bs).mapM (fun ab => f ab.1 ab.2) = .ok rs.toArray by rw [this]
  rw [Array.mapM_eq_mapM_toList]
  suffices (as.zip bs).toList.mapM (fun ab => f ab.1 ab.2) = .ok rs by rw [this]; rfl
  have hsz : (as.zip bs).size = as.size := by simp [hab]
  have : ∀ (l : List (Val × Val)) (r : List Val), r.length = l.length →
      (∀ i (h1 : i < l.length) (h2 : i < r.length), f l[i].1 l[i].2 = .ok r[i]) →
      l.mapM (fun ab => f ab.1 ab.2) = .ok r := by
    intro l
    induction l with
    | nil => intro r hl _; cases r with | nil => rfl | cons => simp at hl
    | cons x l ih =>
      intro r hl hall
      cases r with
      | nil => simp at hl
      | cons y r =>
        simp only [List.mapM_cons]
        have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        have hrest := ih r (Nat.succ.inj hl) fun i h1 h2 =>
          hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        rw [h0, hrest]; rfl
  exact this (as.zip bs).toList rs (by simp [Array.length_toList, Array.size_zip, hab, hlen]) fun i h1 h2 => by
    have hi : i < as.size := by rw [Array.length_toList] at h1; omega
    have hi2 : i < bs.size := by omega
    have hget : (as.zip bs).toList[i] = (as[i], bs[i]) := by
      rw [Array.getElem_toList, Array.getElem_zip]
    rw [hget]; exact h i hi hi2 h2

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

private theorem wp_concatBytesSM (e : SEnv) :
    ∀ (bs : List Arg) {s : SS} {Q : Arg → SS → Prop},
    (∀ r s', SLe s s' → (Good e s' → bs.length ≤ 8 →
      (r.val e.V (8 * bs.length)).toNat =
        ((List.range bs.length).foldl (fun acc i => acc + (bs[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0)) → Q r s') →
    Wp (concatBytesSM bs) s Q := by
  intro bs
  induction bs with
  | nil =>
    intro s Q k
    exact wp_pure (k (.imm 0) s (SLe.refl s) fun _ _ => rfl)
  | cons b rest ih =>
    intro s Q k
    cases rest with
    | nil =>
      exact wp_pure (k b s (SLe.refl s) fun _ _ => by simp [List.range_succ])
    | cons b2 rest' =>
      unfold concatBytesSM
      refine wp_bind (ih fun hi s1 h1 v1 =>
        wp_dag e (fun _ _ h => let ⟨ha, hb⟩ := concat_val h; ⟨ha, hb e.V e.m0 e.mf⟩)
          fun r s2 h2 v2 =>
            k r s2 (h1.trans h2) fun g hlen => ?_)
      have hrl : (b2 :: rest').length ≤ 8 := by simp at hlen ⊢; omega
      have e1 := v1 (g.mono h2) hrl
      have e2 := v2 g
      have hsub : 8 * ((b2 :: rest').length + 1) - 8 * (b2 :: rest').length = 8 := by omega
      have htoNat : (r.val e.V (8 * ((b2 :: rest').length + 1))).toNat =
          (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + (b.val e.V 8).toNat := by
        have hcat := congrArg BitVec.toNat e2
        simp only [BitVec.toNat_setWidth, BitVec.toNat_append, hsub] at hcat
        have hlt_b : (b.val e.V 8).toNat < 256 := BitVec.isLt _
        have hlt_hi : (hi.val e.V (8 * (b2 :: rest').length)).toNat < 2 ^ (8 * (b2 :: rest').length) := BitVec.isLt _
        have hsum_eq : (hi.val e.V (8 * (b2 :: rest').length)).toNat <<< 8 ||| (b.val e.V 8).toNat =
            (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + (b.val e.V 8).toNat := by
          have hgen : ∀ (k a c : Nat), c < 2 ^ k → (a <<< k ||| c) = a * 2 ^ k + c := by
            intro k
            induction k with
            | zero =>
              intro a c hc
              have hc0 : c = 0 := by omega
              subst hc0; simp
            | succ k ih =>
              intro a c hc
              have hbit : ∀ n, ((a <<< (k + 1) ||| c).testBit n) = ((a * 2 ^ (k + 1) + c).testBit n) := by
                intro n
                simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
                by_cases hn : n < k + 1
                · have hge : ¬ (k + 1 ≤ n) := by omega
                  simp only [hge, decide_false, Bool.false_and, Bool.false_or]
                  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                  have hdvd : 2 ^ n ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
                  obtain ⟨q, hq⟩ := hdvd
                  rw [hq, show a * (2 ^ n * q) = 2 ^ n * (a * q) by rw [Nat.mul_left_comm],
                    Nat.mul_add_div (Nat.two_pow_pos n)]
                  have hqeven : 2 ∣ q := by
                    have : 2 ^ (n + 1) ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
                    rw [Nat.pow_succ, hq] at this
                    exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos n)).mp this
                  obtain ⟨q', rfl⟩ := hqeven
                  have hmul2 : a * (2 * q') = 2 * (a * q') := by rw [Nat.mul_left_comm]
                  have : (a * (2 * q') + c / 2 ^ n) % 2 = (c / 2 ^ n) % 2 := by rw [hmul2]; omega
                  simp [Nat.and_one_is_mod, this]
                · have hge : k + 1 ≤ n := by omega
                  have hcf : c.testBit n = false := by
                    rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hge))]
                    rfl
                  simp only [hge, decide_true, Bool.true_and, hcf, Bool.or_false]
                  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
                  have hpow_eq : 2 ^ n = 2 ^ (k + 1) * 2 ^ (n - (k + 1)) := by
                    rw [← Nat.pow_add, Nat.add_sub_of_le hge]
                  have hdiv_eq : (a * 2 ^ (k + 1) + c) / 2 ^ n = a / 2 ^ (n - (k + 1)) := by
                    rw [hpow_eq, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ (k + 1)),
                      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.add_zero]
                  rw [hdiv_eq]
              exact Nat.eq_of_testBit_eq hbit
          simpa using hgen 8 (hi.val e.V (8 * (b2 :: rest').length)).toNat (b.val e.V 8).toNat hlt_b
        have hlt_tot : (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + (b.val e.V 8).toNat <
            2 ^ (8 * ((b2 :: rest').length + 1)) := by
          have hpow : 2 ^ (8 * ((b2 :: rest').length + 1)) = 2 ^ (8 * (b2 :: rest').length) * 256 := by
            rw [Nat.mul_succ, Nat.pow_add]
          rw [hpow]
          have hle : (hi.val e.V (8 * (b2 :: rest').length)).toNat * 256 + 256 ≤ 2 ^ (8 * (b2 :: rest').length) * 256 := by
            have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hlt_hi)
            rwa [Nat.succ_mul] at this
          omega
        have hb_eq : (b.val e.V (8 * ((b2 :: rest').length + 1) - 8 * (b2 :: rest').length)).toNat = (b.val e.V 8).toNat := by
          rw [hsub]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_append, hb_eq, hsub] at hcat
        rw [hsum_eq, Nat.mod_eq_of_lt hlt_tot] at hcat
        exact hcat
      change (r.val e.V (8 * ((b2 :: rest').length + 1))).toNat = _
      rw [htoNat, e1]
      have hshift : ∀ (m acc : Nat),
          (List.range m).foldl (fun a i => a + ((b :: b2 :: rest')[i + 1]!.val e.V 8).toNat * 2 ^ (8 * (i + 1)))
            (acc * 256 + (b.val e.V 8).toNat) =
          ((List.range m).foldl (fun a i => a + ((b2 :: rest')[i]!.val e.V 8).toNat * 2 ^ (8 * i)) acc) * 256 +
            (b.val e.V 8).toNat := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro acc
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ihm acc]
          have hpow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
          have hget : (b :: b2 :: rest')[m + 1]! = (b2 :: rest')[m]! := rfl
          rw [hget, hpow, Nat.add_mul, Nat.mul_assoc]
          omega
      have hrange : (List.range ((b :: b2 :: rest').length)).foldl
          (fun acc i => acc + ((b :: b2 :: rest')[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0 =
          (List.range (b2 :: rest').length).foldl
          (fun a i => a + ((b :: b2 :: rest')[i + 1]!.val e.V 8).toNat * 2 ^ (8 * (i + 1))) (b.val e.V 8).toNat := by
        simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
          Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Function.comp, Nat.succ_eq_add_one]
        rfl
      have h1' := (hshift (b2 :: rest').length 0).symm
      simp only [Nat.zero_mul, Nat.zero_add] at h1'
      rw [hrange]
      exact h1'

private theorem get!_putLE_in (d : ByteArray) (o : Nat) (x : UInt64) (n j : Nat)
    (hj : j < n) (hd : o + n ≤ d.size) :
    ((putLE d o x n).get! (o + j)).toNat = (x.toNat / 2 ^ (8 * j)) % 256 := by
  induction n generalizing d o x j with
  | zero => omega
  | succ n ih =>
    simp only [putLE]
    cases j with
    | zero =>
      rw [Nat.add_zero, get!_putLE_out _ _ _ _ _ (by omega), get!_set!,
        ite_eq_left (by omega)]
      simp [UInt64.toNat_toUInt8]
    | succ j =>
      rw [show o + (j + 1) = (o + 1) + j by omega]
      rw [ih (d.set! o x.toUInt8) (o + 1) (x / 256) j (by omega) (by rw [size_set!]; omega)]
      rw [UInt64.toNat_div, show (256 : UInt64).toNat = 256 from rfl, Nat.div_div_eq_div_mul]
      congr 2; rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

private theorem getLE_eq_enum (d : ByteArray) (o n : Nat) (hn : n ≤ 8) (hd : o + n ≤ d.size) :
    (getLE d o n).toNat =
      ((List.range n).foldl (fun acc i => acc + (d.get! (o + i)).toNat * 2 ^ (8 * i)) 0) := by
  induction n generalizing o with
  | zero => simp [getLE]
  | succ n ih =>
    simp only [getLE]
    have hih := ih (o + 1) (by omega) (by omega)
    have hlt_sub : (getLE d (o + 1) n).toNat < 2 ^ (8 * n) := by
      rw [hih]
      have hbd : ∀ (k o' : Nat), (List.range k).foldl (fun acc i => acc + (d.get! (o' + i)).toNat * 2 ^ (8 * i)) 0 < 2 ^ (8 * k) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro o'
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 := ihk o'
          have h2 : (d.get! (o' + k)).toNat < 256 := (d.get! (o' + k)).toNat_lt
          have h3 : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
          have h4 : (d.get! (o' + k)).toNat * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (by omega)
          have h5 : 2 ^ (8 * k) * 256 = 255 * 2 ^ (8 * k) + 2 ^ (8 * k) := by rw [Nat.mul_comm]; omega
          omega
      exact hbd n (o + 1)
    have hp : 2 ^ (8 * n) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb0 : (d.get! o).toNat < 256 := (d.get! o).toNat_lt
    have h256 : (256 : UInt64).toNat = 256 := rfl
    have hpow64 : (2 : Nat) ^ 64 = 2 ^ 56 * 256 := by decide
    have hlt1 : (getLE d (o + 1) n).toNat * 256 < 2 ^ 64 := by
      have hle : (getLE d (o + 1) n).toNat * 256 < 2 ^ 56 * 256 := by
        have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hlt_sub hp))
        rw [Nat.succ_mul] at this; omega
      omega
    have hlt2 : (d.get! o).toNat + (getLE d (o + 1) n).toNat * 256 < 2 ^ 64 := by
      have hle : (getLE d (o + 1) n).toNat * 256 + 256 ≤ 2 ^ 56 * 256 := by
        have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hlt_sub hp))
        rwa [Nat.succ_mul] at this
      omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, h256,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, hih]
    have hshift : ∀ (k acc : Nat),
        (List.range k).foldl (fun a i => a + (d.get! (o + (i + 1))).toNat * 2 ^ (8 * (i + 1))) (acc * 256 + (d.get! o).toNat) =
        ((List.range k).foldl (fun a i => a + (d.get! (o + 1 + i)).toNat * 2 ^ (8 * i)) acc) * 256 + (d.get! o).toNat := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro acc
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ihk acc]
        have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
        have hidx : o + (k + 1) = o + 1 + k := by omega
        rw [hidx, hpow, Nat.add_mul, Nat.mul_assoc]; omega
    rw [List.range_succ_eq_map, List.foldl_cons, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
      Nat.zero_add, List.foldl_map]
    simpa [Nat.zero_mul, Nat.zero_add, Nat.add_comm] using (hshift n 0).symm

private theorem infoF_int_flat (L : Layout) (fuel : Nat) (ty : Ty) (w : Nat)
    (hres : L.resolve ty = .int w) (hdiv : w % 8 = 0) :
    ∃ ti, L.infoF (fuel + 2) ty = .ok ti ∧ ti.size = w / 8 := by
  cases ty with
  | int w' =>
    simp only [Layout.resolve, Ty.int.injEq] at hres; cases hres
    refine ⟨_, by unfold Layout.infoF; rfl, by simp only [show (w + 7) / 8 = w / 8 by omega]⟩
  | named nm =>
    simp only [Layout.resolve] at hres
    cases hlu : L.types.lookup nm with
    | none => rw [hlu] at hres; cases hres
    | some t' =>
      rw [hlu] at hres; simp only [Option.getD_some] at hres; subst hres
      refine ⟨_, by unfold Layout.infoF; simp only [hlu]; unfold Layout.infoF; rfl,
        by simp only [show (w + 7) / 8 = w / 8 by omega]⟩
  | _ => simp [Layout.resolve] at hres

private theorem info_int_flat (L : Layout) (ty : Ty) (w : Nat) (hres : L.resolve ty = .int w)
    (hdiv : w % 8 = 0) : ∃ ti, L.info ty = .ok ti ∧ ti.size = w / 8 :=
  infoF_int_flat L 254 ty w hres hdiv

private theorem infoF_float_flat (L : Layout) (fuel : Nat) (ty : Ty) (k : FKind)
    (hres : L.resolve ty = .float k) :
    ∃ ti, L.infoF (fuel + 2) ty = .ok ti ∧ ti.size = k.bits / 8 := by
  cases ty with
  | float k' =>
    simp only [Layout.resolve, Ty.float.injEq] at hres; cases hres
    exact ⟨_, by unfold Layout.infoF; rfl, rfl⟩
  | named nm =>
    simp only [Layout.resolve] at hres
    cases hlu : L.types.lookup nm with
    | none => rw [hlu] at hres; cases hres
    | some t' =>
      rw [hlu] at hres; simp only [Option.getD_some] at hres; subst hres
      exact ⟨_, by unfold Layout.infoF; simp only [hlu]; unfold Layout.infoF; rfl, rfl⟩
  | _ => simp [Layout.resolve] at hres

private theorem info_float_flat (L : Layout) (ty : Ty) (k : FKind) (hres : L.resolve ty = .float k) :
    ∃ ti, L.info ty = .ok ti ∧ ti.size = k.bits / 8 :=
  infoF_float_flat L 254 ty k hres

private theorem info_vec_int_flat (L : Layout) (ty eTy : Ty) (n w : Nat)
    (hres : L.resolve ty = .vec n eTy) (hresE : L.resolve eTy = .int w)
    (h0 : 0 < w) (hdiv : w % 8 = 0) :
    ∃ ti, L.info ty = .ok ti ∧ ti.size = (w / 8) * n := by
  have hvec : ∀ (f : Nat), ∃ ti, L.infoF (f + 2) (.vec n eTy) = .ok ti ∧ ti.size = (w / 8) * n := by
    intro f
    have hsub : L.infoF (f + 1) (.int w) = .ok ⟨(w + 7) / 8, alignFor L.intAlign w,
        roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩ := by
      unfold Layout.infoF; rfl
    cases hw1 : w with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ m' =>
        rw [hw1] at hsub hresE hdiv
        let sz := ((m' + 2 + 7) / 8) * n
        let al := (L.vecAlign.lookup (sz * 8)).getD (pow2Ceil sz)
        have heq : L.infoF (f + 2) (.vec n eTy) = .ok ⟨sz, al, roundUp sz al⟩ := by
          conv => lhs; unfold Layout.infoF
          simp only [hresE, hsub, sz, al]
          rfl
        refine ⟨_, heq, by simp only [sz, show (m' + 2 + 7) / 8 = (m' + 2) / 8 by omega]⟩
  cases ty with
  | vec n' eTy' =>
    simp only [Layout.resolve, Ty.vec.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact hvec 254
  | named nm =>
    simp only [Layout.resolve] at hres
    cases hlu : L.types.lookup nm with
    | none => rw [hlu] at hres; cases hres
    | some t' =>
      rw [hlu] at hres; simp only [Option.getD_some] at hres; subst hres
      obtain ⟨ti, hti, hsz⟩ := hvec 253
      refine ⟨ti, ?_, hsz⟩
      unfold Layout.info; show L.infoF (255 + 1) (.named nm) = _
      unfold Layout.infoF; simp only [hlu]; exact hti
  | _ => simp [Layout.resolve] at hres

private theorem info_vec_float_flat (L : Layout) (ty eTy : Ty) (n : Nat) (kf : FKind)
    (hres : L.resolve ty = .vec n eTy) (hresE : L.resolve eTy = .float kf) :
    ∃ ti, L.info ty = .ok ti ∧ ti.size = (kf.bits / 8) * n := by
  have hvec : ∀ (f : Nat), ∃ ti, L.infoF (f + 2) (.vec n eTy) = .ok ti ∧ ti.size = (kf.bits / 8) * n := by
    intro f
    have hsub : L.infoF (f + 1) (.float kf) = .ok ⟨kf.bits / 8, kf.bits / 8, kf.bits / 8⟩ := by
      unfold Layout.infoF; rfl
    let sz := (kf.bits / 8) * n
    let al := (L.vecAlign.lookup (sz * 8)).getD (pow2Ceil sz)
    have heq : L.infoF (f + 2) (.vec n eTy) = .ok ⟨sz, al, roundUp sz al⟩ := by
      conv => lhs; unfold Layout.infoF
      simp only [hresE, hsub, sz, al]
      rfl
    exact ⟨_, heq, rfl⟩
  cases ty with
  | vec n' eTy' =>
    simp only [Layout.resolve, Ty.vec.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact hvec 254
  | named nm =>
    simp only [Layout.resolve] at hres
    cases hlu : L.types.lookup nm with
    | none => rw [hlu] at hres; cases hres
    | some t' =>
      rw [hlu] at hres; simp only [Option.getD_some] at hres; subst hres
      obtain ⟨ti, hti, hsz⟩ := hvec 253
      refine ⟨ti, ?_, hsz⟩
      unfold Layout.info; show L.infoF (255 + 1) (.named nm) = _
      unfold Layout.infoF; simp only [hlu]; exact hti
  | _ => simp [Layout.resolve] at hres

private theorem list_flatten_getElem {α : Type} (eb : Nat) :
    ∀ (l : List (List α)) (m r : Nat) (hlen : ∀ c ∈ l, c.length = eb)
      (hm : m < l.length) (hr : r < eb) (hidx : m * eb + r < l.flatten.length)
      (hr2 : r < l[m].length),
      l.flatten[m * eb + r] = l[m][r]
  | [], _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | c :: l, 0, r, hlen, _, hr, hidx, hr2 => by
    have hcl : c.length = eb := hlen c (.head _)
    simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
    rw [List.getElem_append_left (by omega)]
  | c :: l, m + 1, r, hlen, hm, hr, hidx, hr2 => by
    have hcl : c.length = eb := hlen c (.head _)
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [hcl, Nat.succ_mul]; omega)]
    have hsub : (m + 1) * eb + r - c.length = m * eb + r := by rw [hcl, Nat.succ_mul]; omega
    simp only [hsub]
    have hidx' : m * eb + r < l.flatten.length := by
      rw [List.flatten_cons, List.length_append, hcl, Nat.succ_mul] at hidx; omega
    exact list_flatten_getElem eb l m r (fun x hx => hlen x (.tail _ hx))
      (Nat.lt_of_succ_lt_succ hm) hr hidx' hr2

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
      simp only
      refine wp_if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨⟨rfl, h0, hw64⟩, hdiv⟩ := hw
      have hv : v = .int w (u64 (a.val e.V w)) := hx
      subst hv
      refine wp_bytesOfSM e (by omega) hw64 a fun bs s1 h1s hbs => k bs s1 h1s fun g => ?_
      obtain ⟨hlen, hbytes⟩ := hbs g
      obtain ⟨ti, hinfo, htis⟩ := info_int_flat L ty w hres hdiv
      refine ⟨ti,
        putLE (zeros (w / 8)) 0 (u64 (a.val e.V w) &&& mask w) (w / 8),
        fill ⟨Array.replicate (w / 8) stUndef⟩ 0 stInit (w / 8), hinfo, htis.trans hlen.symm, ?_,
        by rw [size_putLE, zeros]; simp [ByteArray.size, hlen],
        by rw [size_fill]; simp [ByteArray.size, hlen], fun i hi => ?_⟩
      · rw [htis]
        show L.writeF (255 + 1) ty (.int w (u64 (a.val e.V w))) (zeros (w / 8)) ⟨Array.replicate (w / 8) stUndef⟩ 0 = _
        simp [Layout.writeF, hres, leafBits, hw64, show (w + 7) / 8 = w / 8 by omega]; rfl
      · have hi' : i < w / 8 := by omega
        have hm : (u64 (a.val e.V w) &&& mask w).toNat = (a.val e.V w).toNat := by
          rw [Sem.toNat_and_mask _ _ hw64, Int.u64, UInt64.toNat_ofNat']
          have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw64
          have hlt := (a.val e.V w).isLt
          rw [Nat.mod_eq_of_lt (by omega : (a.val e.V w).toNat < 2 ^ 64)]
          exact Nat.mod_eq_of_lt hlt
        have hd : ((putLE (zeros (w / 8)) 0 (u64 (a.val e.V w) &&& mask w) (w / 8)).get! i).toNat =
            ((a.val e.V w).toNat / 2 ^ (8 * i)) % 256 := by
          have := get!_putLE_in (zeros (w / 8)) 0 (u64 (a.val e.V w) &&& mask w) (w / 8) i hi'
            (by simp [zeros, ByteArray.size])
          simpa [hm] using this
        rw [hd, hbytes i hi' hi, get!_fill, ite_eq_left (by simp [ByteArray.size]; omega)]
        exact ⟨rfl, rfl⟩
    | _ => exact wp_unsup
  | float kf =>
    cases x with
    | flt kf' a =>
      simp only
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
      obtain ⟨hkeq, hnd⟩ := hk
      cases fkind_beq hkeq
      have hv : v = .flt kf (u64 (a.val e.V kf.bits)) := hx
      subst hv
      have hk64 : kf.bits ≤ 64 := fkind_bits_le kf
      have hk8 : kf.bits = 8 * (kf.bits / 8) := by cases kf <;> rfl
      refine wp_bytesOfSM e hk8 hk64 a fun bs s1 h1s hbs => k bs s1 h1s fun g => ?_
      obtain ⟨hlen, hbytes⟩ := hbs g
      obtain ⟨ti, hinfo, htis⟩ := info_float_flat L ty kf hres
      refine ⟨ti,
        putLE (zeros (kf.bits / 8)) 0 (u64 (a.val e.V kf.bits)) (kf.bits / 8),
        fill ⟨Array.replicate (kf.bits / 8) stUndef⟩ 0 stInit (kf.bits / 8), hinfo, htis.trans hlen.symm, ?_,
        by rw [size_putLE, zeros]; simp [ByteArray.size, hlen],
        by rw [size_fill]; simp [ByteArray.size, hlen], fun i hi => ?_⟩
      · rw [htis]
        show L.writeF (255 + 1) ty (.flt kf (u64 (a.val e.V kf.bits))) (zeros (kf.bits / 8)) ⟨Array.replicate (kf.bits / 8) stUndef⟩ 0 = _
        simp [Layout.writeF, hres, leafBits]; rfl
      · have hi' : i < kf.bits / 8 := by omega
        have hm : (u64 (a.val e.V kf.bits)).toNat = (a.val e.V kf.bits).toNat := by
          rw [Int.u64, UInt64.toNat_ofNat']
          have hpow : 2 ^ kf.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
          have hlt := (a.val e.V kf.bits).isLt
          exact Nat.mod_eq_of_lt (by omega)
        have hd : ((putLE (zeros (kf.bits / 8)) 0 (u64 (a.val e.V kf.bits)) (kf.bits / 8)).get! i).toNat =
            ((a.val e.V kf.bits).toNat / 2 ^ (8 * i)) % 256 := by
          have := get!_putLE_in (zeros (kf.bits / 8)) 0 (u64 (a.val e.V kf.bits)) (kf.bits / 8) i hi'
            (by simp [zeros, ByteArray.size])
          simpa [hm] using this
        rw [hd, hbytes i hi' hi, get!_fill, ite_eq_left (by simp [ByteArray.size]; omega)]
        exact ⟨rfl, rfl⟩
    | _ => exact wp_unsup
  | vec n eTy =>
    cases x with
    | vec es =>
      cases v <;> try exact hx.elim
      rename_i xs
      simp only
      refine wp_if_unsup fun hlen0 => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen0
      obtain ⟨hesLen, hnPos⟩ := hlen0
      have hxsLen : xs.size = n := by have := hx.length; simp at this; omega
      cases hresE : L.resolve eTy with
      | int w =>
        simp only
        refine wp_if_unsup fun hw => ?_
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hw
        obtain ⟨⟨h0, hw64⟩, hdiv⟩ := hw
        have hdiv' : w % 8 = 0 := by simpa using hdiv
        let eb := w / 8
        have hmap_i : ∀ (sv : SV) (s : SS) (Q : List Arg → SS → Prop),
            (∀ chunk s', SLe s s' → (Good e s' →
              ∃ a, sv = .int w a ∧ chunk.length = eb ∧
                ∀ j (hj : j < eb) (hj2 : j < chunk.length),
                  (chunk[j].val e.V 8).toNat = ((a.val e.V w).toNat / 2 ^ (8 * j)) % 256) → Q chunk s') →
            Wp ((match sv with
                | .int w' a => do
                    unless w == w' do unsup "bitcast vector element width"
                    bytesOfSM w (w / 8) a
                | _ => unsup "bitcast vector element") : SM (List Arg)) s Q := by
          intro sv s Q k
          cases sv with
          | int w' a =>
            dsimp only
            refine wp_if_unsup fun hweq => ?_
            simp only [beq_iff_eq] at hweq; subst hweq
            exact wp_bytesOfSM e (by omega : w = 8 * eb) hw64 a fun ch s1 h1s hch => k ch s1 h1s fun g =>
              let ⟨hl, hb⟩ := hch g; ⟨a, rfl, hl, hb⟩
          | _ => exact wp_unsup
        refine wp_bind (wp_mapM_sm e hmap_i es fun chunks s1 h1s hchunks => wp_pure (k chunks.flatten s1 h1s fun g => ?_))
        obtain ⟨hclen, hcall⟩ := hchunks g
        have hflatLen : chunks.flatten.length = n * eb := by
          have : ∀ (l : List (List Arg)), (∀ c ∈ l, c.length = eb) → l.flatten.length = l.length * eb := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons c l ih =>
              intro h
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                h c (.head _), ih fun x hx => h x (.tail _ hx), Nat.succ_mul, Nat.add_comm]
          rw [this chunks (fun c hc => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            obtain ⟨_, _, hl, _⟩ := hcall i (by omega) hi
            exact hl), hclen, hesLen]
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_int_flat L eTy w hresE hdiv'
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_int_flat L ty eTy n w hres hresE h0 hdiv'
        -- write each lane into (zeros (eb * n), replicate (eb * n) stUndef)
        have hlane : ∀ i (hi : i < xs.size) (d' s' : ByteArray), d'.size = eb * n → s'.size = eb * n →
            ∃ a d'' s'', es[i]'(by omega) = .int w a ∧
              L.writeF 255 eTy xs[i] d' s' (0 + i * eb) = .ok (d'', s'') ∧
              d''.size = d'.size ∧ s''.size = s'.size ∧
              (∀ j, (j < 0 + i * eb ∨ 0 + (i + 1) * eb ≤ j) → d''.get! j = d'.get! j ∧ s''.get! j = s'.get! j) ∧
              (∀ j, j < eb → 0 + i * eb + j < d'.size →
                (d''.get! (0 + i * eb + j)).toNat = ((a.val e.V w).toNat / 2 ^ (8 * j)) % 256 ∧
                s''.get! (0 + i * eb + j) = stInit) := by
          intro i hi d' s' hd' hs'
          obtain ⟨a, haeq, _, _⟩ := hcall i (by omega) (by omega)
          have hxi : xs[i] = .int w (u64 (a.val e.V w)) := by
            have := SVsOK.getElem hx i (by omega) (by simpa using hi)
            rw [haeq] at this; exact this
          have hm : (u64 (a.val e.V w) &&& mask w).toNat = (a.val e.V w).toNat := by
            rw [Sem.toNat_and_mask _ _ hw64, Int.u64, UInt64.toNat_ofNat']
            have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw64
            have hlt := (a.val e.V w).isLt
            rw [Nat.mod_eq_of_lt (by omega : (a.val e.V w).toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]
          refine ⟨a, putLE d' (0 + i * eb) (u64 (a.val e.V w) &&& mask w) eb,
            fill s' (0 + i * eb) stInit eb, haeq, ?_,
            by simp [size_putLE], by simp [size_fill], ?_, ?_⟩
          · show L.writeF (254 + 1) eTy xs[i] d' s' (0 + i * eb) = _
            have heb : (w + 7) / 8 = eb := by omega
            rw [hxi]; simp [Layout.writeF, hresE, leafBits, hw64, heb]; rfl
          · intro j hj
            have hj' : j < 0 + i * eb ∨ 0 + i * eb + eb ≤ j := by
              rcases hj with h | h
              · exact Or.inl h
              · exact Or.inr (by rw [Nat.succ_mul] at h; omega)
            refine ⟨get!_putLE_out d' _ _ _ _ hj', ?_⟩
            rw [get!_fill, ite_eq_right (by omega)]
          · intro j hj hlt
            have hbound : 0 + i * eb + eb ≤ d'.size := by
              have : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
              rw [Nat.succ_mul] at this; rw [Nat.mul_comm] at hd'; omega
            have hd := get!_putLE_in d' (0 + i * eb) (u64 (a.val e.V w) &&& mask w) eb j hj hbound
            rw [hm] at hd
            exact ⟨hd, by rw [get!_fill, ite_eq_left (by omega)]⟩
        -- now fold across all n lanes and track bytes
        have hch_len_all : ∀ c ∈ chunks, c.length = eb := fun c hc => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          obtain ⟨_, _, hl, _⟩ := hcall j (by omega) hj
          exact hl
        obtain ⟨⟨d', s'⟩, hfold, hd', hs', hbytes⟩ := nat_foldM_ok xs.size
          (fun i hi ds => L.writeF 255 eTy xs[i] ds.1 ds.2 (0 + i * eb))
          (fun k ds => ds.1.size = eb * n ∧ ds.2.size = eb * n ∧
            ∀ idx (hidx : idx < k * eb) (hfl : idx < chunks.flatten.length),
              (ds.1.get! idx).toNat = (chunks.flatten[idx].val e.V 8).toNat ∧
              ds.2.get! idx = stInit)
          (fun k hk ds hds => by
            rcases ds with ⟨d1, s1⟩
            rcases hds with ⟨hd1, hs1, hprev⟩
            dsimp only at hd1 hs1 hprev
            obtain ⟨a, d2, s2, haeq, hstep, hd2, hs2, hout, hin⟩ := hlane k hk d1 s1 hd1 hs1
            refine ⟨(d2, s2), hstep, hd2.trans hd1, hs2.trans hs1, fun idx hidx hfl => ?_⟩
            by_cases hlt : idx < k * eb
            · have := hout idx (Or.inl (by omega))
              rw [this.1, this.2]
              exact hprev idx hlt hfl
            · have hrem : idx - k * eb < eb := by rw [Nat.succ_mul] at hidx; omega
              have hidx_eq : 0 + k * eb + (idx - k * eb) = idx := by omega
              have h1 := hin (idx - k * eb) hrem (by
                rw [hd1, Nat.mul_comm eb n]
                have hle : (k + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
                rw [Nat.succ_mul] at hle
                have : 0 + k * eb + (idx - k * eb) < k * eb + eb := by omega
                exact Nat.lt_of_lt_of_le this hle)
              rw [hidx_eq] at h1
              obtain ⟨a', haeq', hchlen, hchbytes⟩ := hcall k (by omega) (by omega)
              rw [haeq] at haeq'; cases haeq'
              have hflat_at : chunks.flatten[idx] = (chunks[k]'(by omega))[idx - k * eb]'(by omega) := by
                have heq_idx : k * eb + (idx - k * eb) = idx := by omega
                simpa [heq_idx] using list_flatten_getElem eb chunks k (idx - k * eb) hch_len_all
                  (by omega) hrem (by rwa [heq_idx]) (by omega)
              rw [h1.1, h1.2, hflat_at, hchbytes (idx - k * eb) hrem (by omega)]
              exact ⟨rfl, rfl⟩)
          (zeros (eb * n), ⟨Array.replicate (eb * n) stUndef⟩)
          ⟨by simp [zeros, ByteArray.size], by simp [ByteArray.size], fun _ h _ => by simp at h⟩
        have hcomm : eb * n = n * eb := Nat.mul_comm eb n
        have htiV_eb : tiV.size = eb * n := htiVs
        refine ⟨tiV, d', s', hinfoV, by rw [htiV_eb, hcomm, hflatLen], ?_,
          by rw [hd', hcomm, hflatLen], by rw [hs', hcomm, hflatLen],
          fun i hi => hbytes i (by rw [hxsLen, ← hflatLen]; exact hi) hi⟩
        rw [htiV_eb]
        show L.writeF (255 + 1) ty (.vec xs) (zeros (eb * n)) ⟨Array.replicate (eb * n) stUndef⟩ 0 = _
        conv => lhs; unfold Layout.writeF
        simp only [hres, hresE]
        cases hw1 : w with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m' =>
            simp only [hxsLen, ne_eq, not_true_eq_false, ↓reduceIte, hinfoE, htiEs, bind, Except.bind]
            exact hfold
      | float kf =>
        simp only
        refine wp_if_unsup fun hnd => ?_
        let eb := kf.bits / 8
        have hk64 : kf.bits ≤ 64 := fkind_bits_le kf
        have hk8 : kf.bits = 8 * eb := by cases kf <;> rfl
        have hmap_f : ∀ (sv : SV) (s : SS) (Q : List Arg → SS → Prop),
            (∀ chunk s', SLe s s' → (Good e s' →
              ∃ a, sv = .flt kf a ∧ chunk.length = eb ∧
                ∀ j (hj : j < eb) (hj2 : j < chunk.length),
                  (chunk[j].val e.V 8).toNat = ((a.val e.V kf.bits).toNat / 2 ^ (8 * j)) % 256) → Q chunk s') →
            Wp ((match sv with
                | .flt kf' a => do
                    unless kf == kf' do unsup "bitcast vector element format"
                    bytesOfSM kf.bits (kf.bits / 8) a
                | _ => unsup "bitcast vector element") : SM (List Arg)) s Q := by
          intro sv s Q k
          cases sv with
          | flt kf' a =>
            dsimp only
            refine wp_if_unsup fun hkeq => ?_
            cases fkind_beq hkeq
            exact wp_bytesOfSM e hk8 hk64 a fun ch s1 h1s hch => k ch s1 h1s fun g =>
              let ⟨hl, hb⟩ := hch g; ⟨a, rfl, hl, hb⟩
          | _ => exact wp_unsup
        refine wp_bind (wp_mapM_sm e hmap_f es fun chunks s1 h1s hchunks => wp_pure (k chunks.flatten s1 h1s fun g => ?_))
        obtain ⟨hclen, hcall⟩ := hchunks g
        have hflatLen : chunks.flatten.length = n * eb := by
          have : ∀ (l : List (List Arg)), (∀ c ∈ l, c.length = eb) → l.flatten.length = l.length * eb := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons c l ih =>
              intro h
              simp only [List.flatten_cons, List.length_append, List.length_cons,
                h c (.head _), ih fun x hx => h x (.tail _ hx), Nat.succ_mul, Nat.add_comm]
          rw [this chunks (fun c hc => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            obtain ⟨_, _, hl, _⟩ := hcall i (by omega) hi
            exact hl), hclen, hesLen]
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_float_flat L eTy kf hresE
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_float_flat L ty eTy n kf hres hresE
        have hlane : ∀ i (hi : i < xs.size) (d' s' : ByteArray), d'.size = eb * n → s'.size = eb * n →
            ∃ a d'' s'', es[i]'(by omega) = .flt kf a ∧
              L.writeF 255 eTy xs[i] d' s' (0 + i * eb) = .ok (d'', s'') ∧
              d''.size = d'.size ∧ s''.size = s'.size ∧
              (∀ j, (j < 0 + i * eb ∨ 0 + (i + 1) * eb ≤ j) → d''.get! j = d'.get! j ∧ s''.get! j = s'.get! j) ∧
              (∀ j, j < eb → 0 + i * eb + j < d'.size →
                (d''.get! (0 + i * eb + j)).toNat = ((a.val e.V kf.bits).toNat / 2 ^ (8 * j)) % 256 ∧
                s''.get! (0 + i * eb + j) = stInit) := by
          intro i hi d' s' hd' hs'
          obtain ⟨a, haeq, _, _⟩ := hcall i (by omega) (by omega)
          have hxi : xs[i] = .flt kf (u64 (a.val e.V kf.bits)) := by
            have := SVsOK.getElem hx i (by omega) (by simpa using hi)
            rw [haeq] at this; exact this
          have hm : (u64 (a.val e.V kf.bits)).toNat = (a.val e.V kf.bits).toNat := by
            rw [Int.u64, UInt64.toNat_ofNat']
            have hpow : 2 ^ kf.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
            have hlt := (a.val e.V kf.bits).isLt
            exact Nat.mod_eq_of_lt (by omega)
          refine ⟨a, putLE d' (0 + i * eb) (u64 (a.val e.V kf.bits)) eb,
            fill s' (0 + i * eb) stInit eb, haeq, ?_,
            by simp [size_putLE], by simp [size_fill], ?_, ?_⟩
          · show L.writeF (254 + 1) eTy xs[i] d' s' (0 + i * eb) = _
            rw [hxi]; simp [Layout.writeF, hresE, leafBits]; rfl
          · intro j hj
            have hj' : j < 0 + i * eb ∨ 0 + i * eb + eb ≤ j := by
              rcases hj with h | h
              · exact Or.inl h
              · exact Or.inr (by rw [Nat.succ_mul] at h; omega)
            refine ⟨get!_putLE_out d' _ _ _ _ hj', ?_⟩
            rw [get!_fill, ite_eq_right (by omega)]
          · intro j hj hlt
            have hbound : 0 + i * eb + eb ≤ d'.size := by
              have : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
              rw [Nat.succ_mul] at this; rw [Nat.mul_comm] at hd'; omega
            have hd := get!_putLE_in d' (0 + i * eb) (u64 (a.val e.V kf.bits)) eb j hj hbound
            rw [hm] at hd
            exact ⟨hd, by rw [get!_fill, ite_eq_left (by omega)]⟩
        have hch_len_all : ∀ c ∈ chunks, c.length = eb := fun c hc => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          obtain ⟨_, _, hl, _⟩ := hcall j (by omega) hj
          exact hl
        obtain ⟨⟨d', s'⟩, hfold, hd', hs', hbytes⟩ := nat_foldM_ok xs.size
          (fun i hi ds => L.writeF 255 eTy xs[i] ds.1 ds.2 (0 + i * eb))
          (fun k ds => ds.1.size = eb * n ∧ ds.2.size = eb * n ∧
            ∀ idx (hidx : idx < k * eb) (hfl : idx < chunks.flatten.length),
              (ds.1.get! idx).toNat = (chunks.flatten[idx].val e.V 8).toNat ∧
              ds.2.get! idx = stInit)
          (fun k hk ds hds => by
            rcases ds with ⟨d1, s1⟩
            rcases hds with ⟨hd1, hs1, hprev⟩
            dsimp only at hd1 hs1 hprev
            obtain ⟨a, d2, s2, haeq, hstep, hd2, hs2, hout, hin⟩ := hlane k hk d1 s1 hd1 hs1
            refine ⟨(d2, s2), hstep, hd2.trans hd1, hs2.trans hs1, fun idx hidx hfl => ?_⟩
            by_cases hlt : idx < k * eb
            · have := hout idx (Or.inl (by omega))
              rw [this.1, this.2]
              exact hprev idx hlt hfl
            · have hrem : idx - k * eb < eb := by rw [Nat.succ_mul] at hidx; omega
              have hidx_eq : 0 + k * eb + (idx - k * eb) = idx := by omega
              have h1 := hin (idx - k * eb) hrem (by
                rw [hd1, Nat.mul_comm eb n]
                have hle : (k + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
                rw [Nat.succ_mul] at hle
                have : 0 + k * eb + (idx - k * eb) < k * eb + eb := by omega
                exact Nat.lt_of_lt_of_le this hle)
              rw [hidx_eq] at h1
              obtain ⟨a', haeq', _, hchbytes⟩ := hcall k (by omega) (by omega)
              rw [haeq] at haeq'; cases haeq'
              have hflat_at : chunks.flatten[idx] = (chunks[k]'(by omega))[idx - k * eb]'(by omega) := by
                have heq_idx : k * eb + (idx - k * eb) = idx := by omega
                simpa [heq_idx] using list_flatten_getElem eb chunks k (idx - k * eb) hch_len_all
                  (by omega) hrem (by rwa [heq_idx]) (by omega)
              rw [h1.1, h1.2, hflat_at, hchbytes (idx - k * eb) hrem (by omega)]
              exact ⟨rfl, rfl⟩)
          (zeros (eb * n), ⟨Array.replicate (eb * n) stUndef⟩)
          ⟨by simp [zeros, ByteArray.size], by simp [ByteArray.size], fun _ h _ => by simp at h⟩
        have hcomm : eb * n = n * eb := Nat.mul_comm eb n
        have htiV_eb : tiV.size = eb * n := htiVs
        refine ⟨tiV, d', s', hinfoV, by rw [htiV_eb, hcomm, hflatLen], ?_,
          by rw [hd', hcomm, hflatLen], by rw [hs', hcomm, hflatLen],
          fun i hi => hbytes i (by rw [hxsLen, ← hflatLen]; exact hi) hi⟩
        rw [htiV_eb]
        show L.writeF (255 + 1) ty (.vec xs) (zeros (eb * n)) ⟨Array.replicate (eb * n) stUndef⟩ 0 = _
        conv => lhs; unfold Layout.writeF
        simp only [hres, hresE, hxsLen, ne_eq, not_true_eq_false, ↓reduceIte,
          hinfoE, htiEs, bind, Except.bind]
        exact hfold
      | _ => exact wp_unsup
    | _ => exact wp_unsup
  | _ => exact wp_unsup

private theorem anyEq_allInit (st : ByteArray) (o n : Nat) (c : UInt8) (hc : c ≠ stInit)
    (h : ∀ j, j < n → st.get! (o + j) = stInit) : anyEq st o c n = false := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [anyEq]
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at h0
    rw [h0, show (stInit == c) = false by simp [hc.symm]]
    exact ih (o + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show o + (j + 1) = o + 1 + j by omega] at this

theorem wp_decodeFlatSM (e : SEnv) (L : Layout) (ty : Ty) (bs : List Arg)
    {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
        (∀ i (hi : i < bs.length), (d.get! i).toNat = (bs[i].val e.V 8).toNat ∧ st.get! i = stInit) →
      ∃ ti v', L.info ty = .ok ti ∧ ti.size = bs.length ∧
        L.decode ty d st 0 = .ok v' ∧ SVOK e.V sv v') → Q sv s') :
    Wp (decodeFlatSM L ty bs) s Q := by
  unfold decodeFlatSM
  cases hres : L.resolve ty with
  | int w =>
    simp only
    refine wp_if_unsup fun hw => ?_
    simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨h0, hw64⟩, hdiv⟩, hblen⟩ := hw
    refine wp_bind (wp_concatBytesSM e bs fun r s1 h1s hr => wp_pure (k (.int w r) s1 h1s fun g d st hd hst hbytes => ?_))
    have hr' := hr g (by omega)
    obtain ⟨ti, hinfo, htis⟩ := info_int_flat L ty w hres hdiv
    have h8w : 8 * bs.length = w := by omega
    refine ⟨ti,
      .int w (getLE d 0 (w / 8) &&& mask w), hinfo, htis.trans hblen.symm, ?_, ?_⟩
    · show L.readF (255 + 1) ty d st 0 = _
      simp only [Layout.readF, hres, leafSize, show (w + 7) / 8 = w / 8 by omega,
        anyEq_allInit st 0 (w / 8) stPoison (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        anyEq_allInit st 0 (w / 8) stUndef (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        Bool.false_eq_true, ↓reduceIte, readLeaf, hw64, ↓reduceIte]; rfl
    · show Val.int w _ = Val.int w (u64 (r.val e.V w))
      congr 1
      apply UInt64.toNat_inj.mp
      have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw64
      have hlt := (r.val e.V w).isLt
      rw [Sem.toNat_and_mask _ _ hw64, getLE_eq_enum d 0 (w / 8) (by omega) (by omega),
        Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (r.val e.V w).toNat < 2 ^ 64)]
      have hfold_eq : (List.range (w / 8)).foldl (fun acc i => acc + (d.get! (0 + i)).toNat * 2 ^ (8 * i)) 0 =
          (List.range (w / 8)).foldl (fun acc i => acc + (bs[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0 := by
        have : ∀ m, m ≤ w / 8 →
            (List.range m).foldl (fun acc i => acc + (d.get! (0 + i)).toNat * 2 ^ (8 * i)) 0 =
            (List.range m).foldl (fun acc i => acc + (bs[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [ihm (by omega), getElem!_pos bs m (by omega), Nat.zero_add, (hbytes m (by omega)).1]
        exact this (w / 8) (Nat.le_refl _)
      have hrv : (r.val e.V w).toNat = (r.val e.V (8 * bs.length)).toNat := by rw [h8w]
      rw [hfold_eq, ← hblen, ← hr', ← hrv, Nat.mod_eq_of_lt hlt]
  | float kf =>
    simp only
    refine wp_if_unsup fun hk => ?_
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
    obtain ⟨hnd, hblen⟩ := hk
    have hk64 : kf.bits ≤ 64 := fkind_bits_le kf
    have h8k : 8 * bs.length = kf.bits := by cases kf <;> simp_all [FKind.bits]
    refine wp_bind (wp_concatBytesSM e bs fun r s1 h1s hr => wp_pure (k (.flt kf r) s1 h1s fun g d st hd hst hbytes => ?_))
    have hr' := hr g (by cases kf <;> simp_all [FKind.bits])
    obtain ⟨ti, hinfo, htis⟩ := info_float_flat L ty kf hres
    refine ⟨ti,
      .flt kf (getLE d 0 (kf.bits / 8)), hinfo, htis.trans hblen.symm, ?_, ?_⟩
    · show L.readF (255 + 1) ty d st 0 = _
      simp only [Layout.readF, hres, leafSize,
        anyEq_allInit st 0 (kf.bits / 8) stPoison (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        anyEq_allInit st 0 (kf.bits / 8) stUndef (by decide) (fun j hj => by simpa using (hbytes j (by omega)).2),
        Bool.false_eq_true, ↓reduceIte, readLeaf]; rfl
    · show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
      congr 1
      apply UInt64.toNat_inj.mp
      have hpow : 2 ^ kf.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
      have hlt := (r.val e.V kf.bits).isLt
      rw [getLE_eq_enum d 0 (kf.bits / 8) (by cases kf <;> decide) (by omega),
        Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (r.val e.V kf.bits).toNat < 2 ^ 64)]
      have h8k' : (r.val e.V kf.bits).toNat = (r.val e.V (8 * bs.length)).toNat := by rw [h8k]
      rw [h8k', hr', hblen]
      have : ∀ m, m ≤ kf.bits / 8 →
          (List.range m).foldl (fun acc i => acc + (d.get! (0 + i)).toNat * 2 ^ (8 * i)) 0 =
          (List.range m).foldl (fun acc i => acc + (bs[i]!.val e.V 8).toNat * 2 ^ (8 * i)) 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ihm (by omega), getElem!_pos bs m (by omega), Nat.zero_add, (hbytes m (by omega)).1]
      exact this (kf.bits / 8) (Nat.le_refl _)
  | vec n eTy =>
    simp only
    by_cases hnPos : n > 0
    · simp only [hnPos, ↓reduceIte]
      cases hresE : L.resolve eTy with
      | int w =>
        simp only
        refine wp_if_unsup fun hw => ?_
        simp only [Bool.and_eq_true, okW, decide_eq_true_eq, beq_iff_eq] at hw
        obtain ⟨⟨⟨h0, hw64⟩, hdiv⟩, hblen⟩ := hw
        let eb := w / 8
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_int_flat L eTy w hresE hdiv
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_int_flat L ty eTy n w hres hresE h0 hdiv
        refine wp_bind (wp_mapM_sm e (R := fun i sv => i < n →
          ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
            (∀ j (hj : j < bs.length), (d.get! j).toNat = (bs[j].val e.V 8).toNat ∧ st.get! j = stInit) →
            ∃ v', L.readF 255 eTy d st (0 + i * eb) = .ok v' ∧ SVOK e.V sv v')
          (fun i s Q k => by
            let sl := (bs.drop (i * eb)).take eb
            refine wp_bind (wp_concatBytesSM e sl fun r s1 h1s hr => wp_pure (k (.int w r) s1 h1s fun g hi d st hd hst hbytes => ?_))
            have hbound : i * eb + eb ≤ bs.length := by
              have : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
              rw [Nat.succ_mul] at this
              have hblen' : bs.length = n * eb := hblen
              omega
            have hsllen : sl.length = eb := by
              simp only [sl, List.length_take, List.length_drop]
              exact Nat.min_eq_left (by omega)
            have hr' := hr g (by omega)
            have h8w : 8 * sl.length = w := by omega
            refine ⟨.int w (getLE d (0 + i * eb) eb &&& mask w), ?_, ?_⟩
            · show L.readF (254 + 1) eTy d st (0 + i * eb) = _
              simp only [Layout.readF, hresE, leafSize, show (w + 7) / 8 = eb by omega,
                anyEq_allInit st (0 + i * eb) eb stPoison (by decide) (fun j hj => by
                  have := (hbytes (i * eb + j) (by omega)).2; simpa [Nat.zero_add] using this),
                anyEq_allInit st (0 + i * eb) eb stUndef (by decide) (fun j hj => by
                  have := (hbytes (i * eb + j) (by omega)).2; simpa [Nat.zero_add] using this),
                Bool.false_eq_true, ↓reduceIte, readLeaf, hw64, ↓reduceIte]; rfl
            · show Val.int w _ = Val.int w (u64 (r.val e.V w))
              congr 1; apply UInt64.toNat_inj.mp
              have hpow : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw64
              have hlt := (r.val e.V w).isLt
              rw [Sem.toNat_and_mask _ _ hw64, getLE_eq_enum d (0 + i * eb) eb (by omega) (by omega),
                Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (r.val e.V w).toNat < 2 ^ 64)]
              have hfold_eq : ∀ m, m ≤ eb →
                  (List.range m).foldl (fun acc j => acc + (d.get! (0 + i * eb + j)).toNat * 2 ^ (8 * j)) 0 =
                  (List.range m).foldl (fun acc j => acc + (sl[j]!.val e.V 8).toNat * 2 ^ (8 * j)) 0 := by
                intro m
                induction m with
                | zero => intro _; rfl
                | succ m ihm =>
                  intro hm
                  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  rw [ihm (by omega), getElem!_pos sl m (by omega)]
                  have hslm : sl[m]'(by omega) = bs[i * eb + m]'(by omega) := by
                    simp [sl, List.getElem_take, List.getElem_drop]
                  rw [hslm, Nat.zero_add, (hbytes (i * eb + m) (by omega)).1]
              have hrv : (r.val e.V w).toNat = (r.val e.V (8 * sl.length)).toNat := by rw [h8w]
              rw [hfold_eq eb (Nat.le_refl _), ← hsllen, ← hr', ← hrv, Nat.mod_eq_of_lt hlt])
          (List.range n) fun es s1 h1s hes => wp_pure (k (.vec es) s1 h1s fun g d st hd hst hbytes => ?_))
        obtain ⟨hlen, hall⟩ := hes g
        have hvs : ∃ vs : List Val, vs.length = n ∧
            (List.range n).mapM (fun i => L.readF 255 eTy d st (0 + i * eb)) = .ok vs ∧
            SVsOK e.V es vs := by
          have hgen : ∀ (l : List Nat) (hin : ∀ i ∈ l, i < n),
              ∃ vs : List Val, vs.length = l.length ∧
                l.mapM (fun i => L.readF 255 eTy d st (0 + i * eb)) = .ok vs ∧
                ∀ k (h1 : k < l.length) (h2 : k < vs.length),
                  SVOK e.V (es[l[k]]'(by have := hin l[k] (List.getElem_mem h1); simp at hlen; omega)) vs[k] := by
            intro l
            induction l with
            | nil => intro _; exact ⟨[], rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
            | cons i l ihl =>
              intro hin
              have hi : i < n := hin i (.head _)
              have hi_r : i < (List.range n).length := by simpa using hi
              have hi_es : i < es.length := by simp at hlen; omega
              have hci := hall i hi_r hi_es
              simp only [List.getElem_range] at hci
              obtain ⟨vi, hread, hok⟩ := hci hi d st hd hst hbytes
              obtain ⟨vs, hvlen, hmap, hrest⟩ := ihl fun x hx => hin x (.tail _ hx)
              refine ⟨vi :: vs, by simp [hvlen], by simp only [List.mapM_cons, hread, hmap]; rfl, fun k h1 h2 => ?_⟩
              cases k with
              | zero => exact hok
              | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
          obtain ⟨vs, hvlen, hmap, hrest⟩ := hgen (List.range n) (fun i hi => List.mem_range.mp hi)
          refine ⟨vs, by simpa using hvlen, hmap, svsOK_of_getElem (by simp at hlen hvlen; omega) fun i h1 h2 => ?_⟩
          have h1' := hrest i (by simp at hlen; omega) h2
          simp only [List.getElem_range] at h1'; exact h1'
        obtain ⟨vs, hvlen, hmap, hvsok⟩ := hvs
        refine ⟨tiV, .vec vs.toArray, hinfoV,
          by rw [htiVs, Nat.mul_comm]; exact hblen.symm, ?_, by show SVsOK e.V es vs.toArray.toList; simpa using hvsok⟩
        show L.readF (255 + 1) ty d st 0 = _
        conv => lhs; unfold Layout.readF
        simp only [hres, hresE]
        cases hw1 : w with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m' =>
            simp only [hinfoE, htiEs, bind, Except.bind, Array.mapM_eq_mapM_toList, Array.toList_range]
            have hmap' : (List.range n).mapM (fun i => L.readF 255 eTy d st (0 + i * (w / 8))) = .ok vs := hmap
            rw [hmap']; rfl
      | float kf =>
        simp only
        refine wp_if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
        obtain ⟨hnd, hblen⟩ := hk
        let eb := kf.bits / 8
        have hk64 : kf.bits ≤ 64 := fkind_bits_le kf
        have hk8 : 8 * eb = kf.bits := by cases kf <;> rfl
        obtain ⟨tiE, hinfoE, htiEs⟩ := info_float_flat L eTy kf hresE
        obtain ⟨tiV, hinfoV, htiVs⟩ := info_vec_float_flat L ty eTy n kf hres hresE
        refine wp_bind (wp_mapM_sm e (R := fun i sv => i < n →
          ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
            (∀ j (hj : j < bs.length), (d.get! j).toNat = (bs[j].val e.V 8).toNat ∧ st.get! j = stInit) →
            ∃ v', L.readF 255 eTy d st (0 + i * eb) = .ok v' ∧ SVOK e.V sv v')
          (fun i s Q k => by
            let sl := (bs.drop (i * eb)).take eb
            refine wp_bind (wp_concatBytesSM e sl fun r s1 h1s hr => wp_pure (k (.flt kf r) s1 h1s fun g hi d st hd hst hbytes => ?_))
            have hbound : i * eb + eb ≤ bs.length := by
              have : (i + 1) * eb ≤ n * eb := Nat.mul_le_mul_right eb (by omega)
              rw [Nat.succ_mul] at this
              have hblen' : bs.length = n * eb := hblen
              omega
            have hsllen : sl.length = eb := by
              simp only [sl, List.length_take, List.length_drop]
              exact Nat.min_eq_left (by omega)
            have hr' := hr g (by cases kf <;> simp_all [FKind.bits, eb])
            have h8k : 8 * sl.length = kf.bits := by omega
            refine ⟨.flt kf (getLE d (0 + i * eb) eb), ?_, ?_⟩
            · show L.readF (254 + 1) eTy d st (0 + i * eb) = _
              conv => lhs; unfold Layout.readF
              simp only [hresE, leafSize, show kf.bits / 8 = eb from rfl,
                anyEq_allInit st (0 + i * eb) eb stPoison (by decide) (fun j hj => by
                  have := (hbytes (i * eb + j) (by omega)).2; simpa [Nat.zero_add] using this),
                anyEq_allInit st (0 + i * eb) eb stUndef (by decide) (fun j hj => by
                  have := (hbytes (i * eb + j) (by omega)).2; simpa [Nat.zero_add] using this),
                Bool.false_eq_true, ↓reduceIte, readLeaf]; rfl
            · show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits))
              congr 1; apply UInt64.toNat_inj.mp
              have hpow : 2 ^ kf.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
              have hlt := (r.val e.V kf.bits).isLt
              rw [getLE_eq_enum d (0 + i * eb) eb (by cases kf <;> decide) (by omega),
                Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : (r.val e.V kf.bits).toNat < 2 ^ 64)]
              have h8k' : (r.val e.V kf.bits).toNat = (r.val e.V (8 * sl.length)).toNat := by rw [h8k]
              rw [h8k', hr', hsllen]
              have hfold_eq : ∀ m, m ≤ eb →
                  (List.range m).foldl (fun acc j => acc + (d.get! (0 + i * eb + j)).toNat * 2 ^ (8 * j)) 0 =
                  (List.range m).foldl (fun acc j => acc + (sl[j]!.val e.V 8).toNat * 2 ^ (8 * j)) 0 := by
                intro m
                induction m with
                | zero => intro _; rfl
                | succ m ihm =>
                  intro hm
                  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                  rw [ihm (by omega), getElem!_pos sl m (by omega)]
                  have hslm : sl[m]'(by omega) = bs[i * eb + m]'(by omega) := by
                    simp [sl, List.getElem_take, List.getElem_drop]
                  rw [hslm, Nat.zero_add, (hbytes (i * eb + m) (by omega)).1]
              exact hfold_eq eb (Nat.le_refl _))
          (List.range n) fun es s1 h1s hes => wp_pure (k (.vec es) s1 h1s fun g d st hd hst hbytes => ?_))
        obtain ⟨hlen, hall⟩ := hes g
        have hvs : ∃ vs : List Val, vs.length = n ∧
            (List.range n).mapM (fun i => L.readF 255 eTy d st (0 + i * eb)) = .ok vs ∧
            SVsOK e.V es vs := by
          have hgen : ∀ (l : List Nat) (hin : ∀ i ∈ l, i < n),
              ∃ vs : List Val, vs.length = l.length ∧
                l.mapM (fun i => L.readF 255 eTy d st (0 + i * eb)) = .ok vs ∧
                ∀ k (h1 : k < l.length) (h2 : k < vs.length),
                  SVOK e.V (es[l[k]]'(by have := hin l[k] (List.getElem_mem h1); simp at hlen; omega)) vs[k] := by
            intro l
            induction l with
            | nil => intro _; exact ⟨[], rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
            | cons i l ihl =>
              intro hin
              have hi : i < n := hin i (.head _)
              have hi_r : i < (List.range n).length := by simpa using hi
              have hi_es : i < es.length := by simp at hlen; omega
              have hci := hall i hi_r hi_es
              simp only [List.getElem_range] at hci
              obtain ⟨vi, hread, hok⟩ := hci hi d st hd hst hbytes
              obtain ⟨vs, hvlen, hmap, hrest⟩ := ihl fun x hx => hin x (.tail _ hx)
              refine ⟨vi :: vs, by simp [hvlen], by simp only [List.mapM_cons, hread, hmap]; rfl, fun k h1 h2 => ?_⟩
              cases k with
              | zero => exact hok
              | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
          obtain ⟨vs, hvlen, hmap, hrest⟩ := hgen (List.range n) (fun i hi => List.mem_range.mp hi)
          refine ⟨vs, by simpa using hvlen, hmap, svsOK_of_getElem (by simp at hlen hvlen; omega) fun i h1 h2 => ?_⟩
          have h1' := hrest i (by simp at hlen; omega) h2
          simp only [List.getElem_range] at h1'; exact h1'
        obtain ⟨vs, hvlen, hmap, hvsok⟩ := hvs
        refine ⟨tiV, .vec vs.toArray, hinfoV,
          by rw [htiVs, Nat.mul_comm]; exact hblen.symm, ?_, by show SVsOK e.V es vs.toArray.toList; simpa using hvsok⟩
        show L.readF (255 + 1) ty d st 0 = _
        conv => lhs; unfold Layout.readF
        simp only [hres, hresE, hinfoE, htiEs, bind, Except.bind, Array.mapM_eq_mapM_toList,
          Array.toList_range]
        have hmap' : (List.range n).mapM (fun i => L.readF 255 eTy d st (0 + i * (kf.bits / 8))) = .ok vs := hmap
        rw [hmap']; rfl
      | _ => exact wp_unsup
    · simp only [hnPos, ↓reduceIte]; exact wp_bind wp_unsup
  | _ => exact wp_unsup

theorem bitcastOk_no_i1 (L : Layout) (src dst : Ty)
    (h1 : ∀ n e, L.resolve src = .vec n e → L.resolve e ≠ .int 1)
    (h2 : ∀ n e, L.resolve dst = .vec n e → L.resolve e ≠ .int 1) :
    Concrete.bitcastOk L src dst = true := by
  unfold Concrete.bitcastOk
  split
  · rename_i n e w hs _
    cases he : L.resolve e with
    | int w' =>
      cases w' with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => exact absurd he (h1 n e hs)
        | succ _ => rfl
    | _ => rfl
  · rename_i w n e _ hd
    cases he : L.resolve e with
    | int w' =>
      cases w' with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => exact absurd he (h2 n e hd)
        | succ _ => rfl
    | _ => rfl
  · rfl

/-! ## Scalar and vector arithmetic, select, and cast -/

theorem wp_ibinScalar {op : BinOp} {fl : Flags} {lane : Ty} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) {s : SS} {Q : SV → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → ∃ v',
      ibinLane (Concrete.ops c.L c.ftz) op fl lane vx vy = .ok v' ∧ SVOK e.V r v') → Q r s') :
    Wp (ibinScalar op fl sx sy) s Q := by
  cases sx with
  | int w x =>
    cases sy with
    | int w' y =>
      unfold ibinScalar
      refine wp_if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw
      refine wp_bind (wp_intBin e h0 hw fun r s1 h1 v1 => wp_pure (k (.int w r) s1 h1 fun g => ?_))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.int w (u64 (r.val e.V w)), ?_, svok_int _ _⟩
      simp only [ibinLane, choose, c_ibin h0 hw, v1 g]
    | _ => unfold ibinScalar; exact wp_unsup
  | _ => unfold ibinScalar; exact wp_unsup

include hc in
theorem sim_ibin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ibin op fl lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  obtain ⟨ca1, ca2, -⟩ := svok_clean ha hua
  obtain ⟨cb1, cb2, -⟩ := svok_clean hb hub
  match sa, sb with
  | .vec xs, .vec ys =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
    rename_i vas vbs
    simp only
    refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
      ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
        ∃ v', ibinLane (Concrete.ops c.L c.ftz) op fl lane vx vy = .ok v' ∧ SVOK e.V z v')
      (fun x y s Q k => by
        cases x with
        | int w ax =>
          cases y with
          | int w' ay =>
            unfold ibinScalar
            refine wp_if_unsup fun hw => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
            obtain ⟨rfl, h0, hw⟩ := hw
            refine wp_bind (wp_intBin e h0 hw fun r s1 h1 v1 => wp_pure (k (.int w r) s1 h1 fun g vx vy hvx hvy => ?_))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            exact ⟨_, by simp only [ibinLane, choose, c_ibin h0 hw, v1 g], svok_int _ _⟩
          | _ => unfold ibinScalar; exact wp_unsup
        | _ => unfold ibinScalar; exact wp_unsup)
      xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hvbsLen : ys.length = vbs.size := by simpa using hb.length
    have hres : ∃ rs : List Val, rs.length = vas.size ∧
        (∀ i (h1 : i < vas.size) (h2 : i < vbs.size) (h3 : i < rs.length),
          ibinLane (Concrete.ops c.L c.ftz) op fl lane vas[i] vbs[i] = .ok rs[i]) ∧
        SVsOK e.V zs rs := by
      have hok : ∀ i (hi : i < vas.size), ∃ v',
          ibinLane (Concrete.ops c.L c.ftz) op fl lane vas[i] (vbs[i]'(by omega)) = .ok v' ∧
          SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
        hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
          (SVsOK.getElem ha i (by omega) (by simpa using hi))
          (SVsOK.getElem hb i (by omega) (by simp; omega))
      let rs : List Val := (List.range vas.size).map fun i =>
        if hi : i < vas.size then Classical.choose (hok i hi) else default
      refine ⟨rs, by simp [rs], fun i h1 h2 h3 => ?_, svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => ?_⟩
      · simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1
      · have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2
    obtain ⟨rs, hrlen, hrstep, hrsok⟩ := hres
    unfold Eval.step
    simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [lift2_vec_ok (by omega : vas.size = vbs.size) hrlen hrstep]
    exact sim_put hr hsteps haux (by show SVsOK e.V zs rs.toArray.toList; simpa using hrsok) _ _ _ _ _
  | .int w x, .int w' y =>
    refine wp_bind (wp_ibinScalar (c := c) (lane := lane) e ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
    obtain ⟨v', hv', hrv⟩ := hr' g
    have ha' : fetch regs a = .int w (u64 (x.val e.V w)) := ha
    have hb' : fetch regs b = .int w' (u64 (y.val e.V w')) := hb
    rw [ha', hb'] at hv'
    simp only [ibinLane, choose] at hv'
    unfold Eval.step
    simp only [hci, ha', hb', hv']
    exact sim_put hr hsteps haux hrv _ _ _ _ _
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, .flt _ _ | .int _ _, .ptr _ _ _ | .int _ _, .vec _ | .int _ _, .agg _ | .int _ _, .unset
  | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ =>
    exact wp_bind (by unfold ibinScalar; exact wp_unsup)

theorem wp_icmpScalar {pr : ICmp} {lane : Ty} {sx sy : SV} {vx vy : Val}
    (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy) {s : SS} {Q : SV → SS → Prop}
    (k : ∀ r s', SLe s s' → (Good e s' → ∃ v',
      icmpLane (Concrete.ops c.L c.ftz) pr lane vx vy = .ok v' ∧ SVOK e.V r v') → Q r s') :
    Wp (icmpScalar pr sx sy) s Q := by
  cases sx with
  | int w x =>
    cases sy with
    | int w' y =>
      unfold icmpScalar
      refine wp_if_unsup fun hw => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
      obtain ⟨rfl, h0, hw⟩ := hw
      refine wp_bind (wp_icmpN e fun r s1 h1 v1 => wp_pure (k (.int 1 r) s1 h1 fun g => ?_))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.int 1 (u64 (r.val e.V 1)), ?_, svok_int _ _⟩
      simp only [icmpLane, choose]
      rw [(Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane w _ _ h0 hw, ← v1 g]
    | _ => unfold icmpScalar; exact wp_unsup
  | ptr as1 al1 o1 =>
    cases sy with
    | ptr as2 al2 o2 =>
      unfold icmpScalar
      refine wp_bind (wp_ptrAddr e fun a1 s1 h1 v1 =>
        wp_bind (wp_ptrAddr e fun a2 s2 h2 v2 =>
          wp_bind (wp_icmpN e fun r s3 h3 v3 => wp_pure (k (.int 1 r) s3 (h1.trans (h2.trans h3)) fun g => ?_))))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.int 1 (u64 (r.val e.V 1)), ?_, svok_int _ _⟩
      simp only [icmpLane, choose, Concrete.ops]
      rw [pcmp_of_toAddr (v1 ((g.mono h3).mono h2)) (v2 (g.mono h3))]
      have hcmp := v3 g
      have hc64 := (Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane 64
        (a1.val e.V 64) (a2.val e.V 64) (by decide) (by decide)
      rw [← hcmp] at hc64
      have hval : Int.V.ofBool (Int.icmp pr 64 (u64 (a1.val e.V 64)) (u64 (a2.val e.V 64))) =
          Val.int 1 (u64 (r.val e.V 1)) := by
        simpa [Concrete.ops, Concrete.icmp, Concrete.okW, pure, Except.pure] using hc64
      rw [hval]
    | _ => unfold icmpScalar; exact wp_unsup
  | _ => unfold icmpScalar; exact wp_unsup

include hc in
theorem sim_icmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : ICmp}
    {lane : Ty} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.icmp pr lane a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  match sa, sb with
  | .vec xs, .vec ys =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
    rename_i vas vbs
    simp only
    refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
      ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
        ∃ v', icmpLane (Concrete.ops c.L c.ftz) pr lane vx vy = .ok v' ∧ SVOK e.V z v')
      (fun x y s Q k => by
        cases x with
        | int w ax =>
          cases y with
          | int w' ay =>
            unfold icmpScalar
            refine wp_if_unsup fun hw => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hw
            obtain ⟨rfl, h0, hw⟩ := hw
            refine wp_bind (wp_icmpN e fun r s1 h1 v1 => wp_pure (k (.int 1 r) s1 h1 fun g vx vy hvx hvy => ?_))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            refine ⟨_, ?_, svok_int _ _⟩
            simp only [icmpLane, choose]
            rw [(Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane w _ _ h0 hw, ← v1 g]
          | _ => unfold icmpScalar; exact wp_unsup
        | ptr as1 al1 o1 =>
          cases y with
          | ptr as2 al2 o2 =>
            unfold icmpScalar
            refine wp_bind (wp_ptrAddr e fun a1 s1 h1 v1 =>
              wp_bind (wp_ptrAddr e fun a2 s2 h2 v2 =>
                wp_bind (wp_icmpN e fun r s3 h3 v3 => wp_pure (k (.int 1 r) s3 (h1.trans (h2.trans h3))
                  fun g vx vy hvx hvy => ?_))))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            refine ⟨_, ?_, svok_int _ _⟩
            simp only [icmpLane, choose, Concrete.ops]
            rw [pcmp_of_toAddr (v1 ((g.mono h3).mono h2)) (v2 (g.mono h3))]
            have hcmp := v3 g
            have hc64 := (Symb.SymEval.intOK_concrete c.L c.ftz).cmp pr lane 64
              (a1.val e.V 64) (a2.val e.V 64) (by decide) (by decide)
            rw [← hcmp] at hc64
            have hval : Int.V.ofBool (Int.icmp pr 64 (u64 (a1.val e.V 64)) (u64 (a2.val e.V 64))) =
                Val.int 1 (u64 (r.val e.V 1)) := by
              simpa [Concrete.ops, Concrete.icmp, Concrete.okW, pure, Except.pure] using hc64
            rw [hval]
          | _ => unfold icmpScalar; exact wp_unsup
        | _ => unfold icmpScalar; exact wp_unsup)
      xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hvbsLen : ys.length = vbs.size := by simpa using hb.length
    have hok : ∀ i (hi : i < vas.size), ∃ v',
        icmpLane (Concrete.ops c.L c.ftz) pr lane vas[i] (vbs[i]'(by omega)) = .ok v' ∧
        SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
      hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
        (SVsOK.getElem ha i (by omega) (by simpa using hi))
        (SVsOK.getElem hb i (by omega) (by simp; omega))
    let rs : List Val := (List.range vas.size).map fun i =>
      if hi : i < vas.size then Classical.choose (hok i hi) else default
    unfold Eval.step
    simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [lift2_vec_ok (rs := rs) (by omega : vas.size = vbs.size) (by simp only [rs, List.length_map, List.length_range])
      (fun i h1 h2 h3 => by
        simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1)]
    exact sim_put hr hsteps haux (by
      show SVsOK e.V zs rs.toArray.toList
      rw [List.toList_toArray]
      exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
        have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
  | .int w x, .int w' y =>
    refine wp_bind (wp_icmpScalar (c := c) (lane := lane) e ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
    obtain ⟨v', hv', hrv⟩ := hr' g
    have ha' : fetch regs a = .int w (u64 (x.val e.V w)) := ha
    have hb' : fetch regs b = .int w' (u64 (y.val e.V w')) := hb
    rw [ha', hb'] at hv'
    simp only [icmpLane, choose] at hv'
    unfold Eval.step
    simp only [hci, ha', hb', hv']
    exact sim_put hr hsteps haux hrv _ _ _ _ _
  | .ptr as1 al1 o1, .ptr as2 al2 o2 =>
    refine wp_bind (wp_icmpScalar (c := c) (lane := lane) e ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
    obtain ⟨v', hv', hrv⟩ := hr' g
    have ha' : fetch regs a = .ptr as1 ⟨al1, (o1.val e.V 64).toInt⟩ := ha
    have hb' : fetch regs b = .ptr as2 ⟨al2, (o2.val e.V 64).toInt⟩ := hb
    rw [ha', hb'] at hv'
    unfold Eval.step
    simp only [hci, ha', hb', isUnset, lift2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hv']
    exact sim_put hr hsteps haux hrv _ _ _ _ _
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, .flt _ _ | .int _ _, .ptr _ _ _ | .int _ _, .vec _ | .int _ _, .agg _ | .int _ _, .unset
  | .ptr _ _ _, .int _ _ | .ptr _ _ _, .flt _ _ | .ptr _ _ _, .vec _ | .ptr _ _ _, .agg _ | .ptr _ _ _, .unset
  | .flt _ _, _ | .agg _, _ | .unset, _ =>
    exact wp_bind (by unfold icmpScalar; exact wp_unsup)

theorem wp_fbinScalar {op : BinOp} {fl : Flags} {f : Float.FBin} (hf : Concrete.fbinOf op = some f)
    {k : FKind} {sx sy : SV} {vx vy : Val} (hx : SVOK e.V sx vx) (hy : SVOK e.V sy vy)
    {s : SS} {Q : SV → SS → Prop}
    (cont : ∀ r s', SLe s s' → (Good e s' → ∃ v',
      fbinLane (Concrete.ops c.L c.ftz) op fl k vx vy = .ok v' ∧ SVOK e.V r v') → Q r s') :
    Wp (fbinScalar c f k sx sy) s Q := by
  cases sx with
  | flt k1 x =>
    cases sy with
    | flt k2 y =>
      unfold fbinScalar
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      cases fkind_beq hk.1; cases fkind_beq hk.2
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.flt k r) s1 h1 fun g => ?_))
      have hx : vx = _ := hx; have hy : vy = _ := hy; subst hx hy
      refine ⟨.flt k (u64 (r.val e.V k.bits)), ?_, svok_flt _ _⟩
      simp only [fbinLane, choose]
      change Concrete.fbin c.ftz op k _ _ = _
      simp only [Concrete.fbin, hf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fbin f k c.ftz) e.V x y (.imm 0) :=
        u64_opq_eq (o := .fbin f k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
      rw [hu]; rfl
    | _ => unfold fbinScalar; exact wp_unsup
  | _ => unfold fbinScalar; exact wp_unsup

include hc in
theorem sim_fbin {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {op : BinOp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fbin op fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_unless fun _ => ?_
  split
  · rename_i f hf
    refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
    refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
    match sa, sb with
    | .vec xs, .vec ys =>
      cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
      cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
      rename_i vas vbs
      simp only
      refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
        ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
          ∃ v', fbinLane (Concrete.ops c.L c.ftz) op fl k vx vy = .ok v' ∧ SVOK e.V z v')
        (fun x y s Q cont => by
          cases x with
          | flt k1 ax =>
            cases y with
            | flt k2 ay =>
              unfold fbinScalar
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true] at hk
              cases fkind_beq hk.1; cases fkind_beq hk.2
              refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.flt k r) s1 h1 fun g vx vy hvx hvy => ?_))
              have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
              refine ⟨_, ?_, svok_flt _ _⟩
              simp only [fbinLane, choose]
              change Concrete.fbin c.ftz op k _ _ = _
              simp only [Concrete.fbin, hf, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fbin f k c.ftz) e.V ax ay (.imm 0) :=
                u64_opq_eq (o := .fbin f k c.ftz) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
              rw [hu]; rfl
            | _ => unfold fbinScalar; exact wp_unsup
          | _ => unfold fbinScalar; exact wp_unsup)
        xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
      obtain ⟨hxy, hlen, hall⟩ := hzs g
      have hvasLen : xs.length = vas.size := by simpa using ha.length
      have hvbsLen : ys.length = vbs.size := by simpa using hb.length
      have hok : ∀ i (hi : i < vas.size), ∃ v',
          fbinLane (Concrete.ops c.L c.ftz) op fl k vas[i] (vbs[i]'(by omega)) = .ok v' ∧
          SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
        hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
          (SVsOK.getElem ha i (by omega) (by simpa using hi))
          (SVsOK.getElem hb i (by omega) (by simp; omega))
      let rs : List Val := (List.range vas.size).map fun i =>
        if hi : i < vas.size then Classical.choose (hok i hi) else default
      unfold Eval.step
      simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [lift2_vec_ok (rs := rs) (by omega : vas.size = vbs.size) (by simp only [rs, List.length_map, List.length_range])
        (fun i h1 h2 h3 => by
          simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
          exact (Classical.choose_spec (hok i h1)).1)]
      exact sim_put hr hsteps haux (by
        show SVsOK e.V zs rs.toArray.toList
        rw [List.toList_toArray]
        exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
          have hi : i < vas.size := by omega
          simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
          exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
    | .flt k1 x, .flt k2 y =>
      refine wp_bind (wp_fbinScalar (c := c) (fl := fl) e hf ha hb fun r s1 h1s hr' => wp_pure fun g => ?_)
      obtain ⟨v', hv', hrv⟩ := hr' g
      have ha' : fetch regs a = .flt k1 (u64 (x.val e.V k1.bits)) := ha
      have hb' : fetch regs b = .flt k2 (u64 (y.val e.V k2.bits)) := hb
      rw [ha', hb'] at hv'
      simp only [fbinLane, choose] at hv'
      unfold Eval.step
      simp only [hci, ha', hb', hv']
      exact sim_put hr hsteps haux hrv _ _ _ _ _
    | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
    | .flt _ _, .int _ _ | .flt _ _, .ptr _ _ _ | .flt _ _, .vec _ | .flt _ _, .agg _ | .flt _ _, .unset
    | .int _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ =>
      exact wp_bind (by unfold fbinScalar; exact wp_unsup)
  · exact wp_unsup

include hc in
theorem sim_fneg {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {fl : Flags}
    {k : FKind} {a : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fneg fl k a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  match sa with
  | .vec xs =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    rename_i vas
    simp only
    refine wp_bind (wp_mapM_sm e (R := fun x z =>
      ∀ vx, SVOK e.V x vx → ∃ v', ((match vx with
        | .poison _ => pure (.poison (.float k))
        | _ => (Concrete.ops c.L c.ftz).fneg fl k (choose vx)) : R Val) = .ok v' ∧ SVOK e.V z v')
      (fun x s Q cont => by
        cases x with
        | flt k1 ax =>
          unfold fnegScalar
          refine wp_if_unsup fun hk => ?_
          cases fkind_beq hk
          refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.flt k r) s1 h1 fun g vx hvx => ?_))
          have hvx : vx = _ := hvx; subst hvx
          refine ⟨_, ?_, svok_flt _ _⟩
          have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fneg k) e.V ax (.imm 0) (.imm 0) :=
            u64_opq_eq (o := .fneg k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
          rw [hu]; rfl
        | _ => unfold fnegScalar; exact wp_unsup)
      xs fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hok : ∀ i (hi : i < vas.size), ∃ v',
        ((match vas[i] with
          | .poison _ => pure (.poison (.float k))
          | _ => (Concrete.ops c.L c.ftz).fneg fl k (choose vas[i])) : R Val) = .ok v' ∧
        SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
      hall i (by omega) (by omega) vas[i] (SVsOK.getElem ha i (by omega) (by simpa using hi))
    let rs : List Val := (List.range vas.size).map fun i =>
      if hi : i < vas.size then Classical.choose (hok i hi) else default
    unfold Eval.step
    simp only [hci, hva, isUnset, Bool.false_eq_true, ↓reduceIte]
    rw [lift1_vec_ok (rs := rs) (by simp only [rs, List.length_map, List.length_range]) (fun i h1 h2 => by
        simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1)]
    exact sim_put hr hsteps haux (by
      show SVsOK e.V zs rs.toArray.toList
      rw [List.toList_toArray]
      exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
        have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
  | .flt k1 x =>
    simp only [fnegScalar]
    refine wp_bind (wp_if_unsup fun hk => ?_)
    cases fkind_beq hk
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (wp_pure fun g => ?_))
    unfold Eval.step
    have ha : fetch regs a = _ := ha
    have hv : (Concrete.ops c.L c.ftz).fneg fl k (.flt k (u64 (x.val e.V k.bits))) =
        .ok (.flt k (u64 (r.val e.V k.bits))) := by
      have hu : u64 (r.val e.V k.bits) = Opq.evalA (.fneg k) e.V x (.imm 0) (.imm 0) :=
        u64_opq_eq (o := .fneg k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (fkind_bits_le k) (v1 g)
      rw [hu]; rfl
    simp only [hci, ha, isUnset, lift1, choose, Bool.false_eq_true, ite_false, hv]
    exact sim_put hr hsteps haux (svok_flt _ _) _ _ _ _ _
  | .int _ _ | .ptr _ _ _ | .agg _ | .unset =>
    exact wp_bind (by unfold fnegScalar; exact wp_unsup)

include hc in
theorem sim_fcmp {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {pr : FCmp} {fl : Flags}
    {k : FKind} {a b : Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.fcmp pr fl k a b, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_unless fun _ => ?_
  refine wp_bind (wp_fetch e hr a fun sa hua ha => ?_)
  refine wp_bind (wp_fetch e hr b fun sb hub hb => ?_)
  match sa, sb with
  | .vec xs, .vec ys =>
    cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
    cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
    rename_i vas vbs
    simp only
    refine wp_bind (wp_zipWithM2 e (R := fun x y z =>
      ∀ vx vy, SVOK e.V x vx → SVOK e.V y vy →
        ∃ v', fcmpLane (Concrete.ops c.L c.ftz) pr fl k vx vy = .ok v' ∧ SVOK e.V z v')
      (fun x y s Q cont => by
        cases x with
        | flt k1 ax =>
          cases y with
          | flt k2 ay =>
            unfold fcmpScalar
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true] at hk
            cases fkind_beq hk.1; cases fkind_beq hk.2
            refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (cont (.int 1 r) s1 h1 fun g vx vy hvx hvy => ?_))
            have hvx : vx = _ := hvx; have hvy : vy = _ := hvy; subst hvx hvy
            refine ⟨_, ?_, svok_int _ _⟩
            have hu : u64 (r.val e.V 1) = if Float.fcmp pr k c.ftz (u64 (ax.val e.V k.bits))
                (u64 (ay.val e.V k.bits)) then 1 else 0 := u64_bool (v1 g)
            simp only [fcmpLane, choose]; rw [hu]; rfl
          | _ => unfold fcmpScalar; exact wp_unsup
        | _ => unfold fcmpScalar; exact wp_unsup)
      xs ys fun zs s1 h1s hzs => wp_pure fun g => ?_)
    obtain ⟨hxy, hlen, hall⟩ := hzs g
    have hvasLen : xs.length = vas.size := by simpa using ha.length
    have hvbsLen : ys.length = vbs.size := by simpa using hb.length
    have hok : ∀ i (hi : i < vas.size), ∃ v',
        fcmpLane (Concrete.ops c.L c.ftz) pr fl k vas[i] (vbs[i]'(by omega)) = .ok v' ∧
        SVOK e.V (zs[i]'(by omega)) v' := fun i hi =>
      hall i (by omega) (by omega) (by omega) vas[i] (vbs[i]'(by omega))
        (SVsOK.getElem ha i (by omega) (by simpa using hi))
        (SVsOK.getElem hb i (by omega) (by simp; omega))
    let rs : List Val := (List.range vas.size).map fun i =>
      if hi : i < vas.size then Classical.choose (hok i hi) else default
    unfold Eval.step
    simp only [hci, hva, hvb, isUnset, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [lift2_vec_ok (rs := rs) (by omega : vas.size = vbs.size) (by simp only [rs, List.length_map, List.length_range])
      (fun i h1 h2 h3 => by
        simp only [rs, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
        exact (Classical.choose_spec (hok i h1)).1)]
    exact sim_put hr hsteps haux (by
      show SVsOK e.V zs rs.toArray.toList
      rw [List.toList_toArray]
      exact svsOK_of_getElem (by simp [rs]; omega) fun i h1 h2 => by
        have hi : i < vas.size := by omega
        simp only [rs, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hok i hi)).2) _ _ _ _ _
  | .flt k1 x, .flt k2 y =>
    simp only [fcmpScalar]
    refine wp_bind (wp_if_unsup fun hk => ?_)
    simp only [Bool.and_eq_true] at hk
    cases fkind_beq hk.1; cases fkind_beq hk.2
    refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (wp_pure fun g => ?_))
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
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .flt _ _, .int _ _ | .flt _ _, .ptr _ _ _ | .flt _ _, .vec _ | .flt _ _, .agg _ | .flt _ _, .unset
  | .int _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ =>
    exact wp_bind (by unfold fcmpScalar; exact wp_unsup)

private theorem freezeValRec_clean {V : Nat → PBV} : ∀ {sv : SV} {v : Val},
    SVOK V sv v → sv.hasUnset = false → freezeValRec v = .ok v
  | .unset, _, _, hu => by simp [SV.hasUnset] at hu
  | .int _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .flt _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .ptr _ _ _, _, h, _ => by cases h; unfold freezeValRec; rfl
  | .vec es, .vec xs, h, hu => by
    simp only [SV.hasUnset] at hu
    conv => lhs; unfold freezeValRec
    simp only [Functor.map, Except.map]
    suffices (xs.attach.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs by rw [this]
    rw [Array.mapM_eq_mapM_toList]
    have hmap : (xs.attach.toList.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs.toList := by
      have hgen : ∀ (l : List { x // x ∈ xs }),
          (∀ p ∈ l, freezeValRec p.1 = .ok p.1) →
          l.mapM (fun p => freezeValRec p.1) = .ok (l.map Subtype.val) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons p l ihl =>
          intro hp
          simp only [List.mapM_cons, hp p (.head _), ihl fun q hq => hp q (.tail _ hq)]; rfl
      rw [hgen xs.attach.toList fun p _ => by
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (by simpa using p.2 : p.1 ∈ xs.toList)
        have hlen := h.length
        have hsv : SVOK V (es[i]'(by omega)) p.1 := by rw [← heq]; exact SVsOK.getElem h i (by omega) hi
        have hne := hasUnsetList_false hu (es[i]'(by omega)) (List.getElem_mem (by omega))
        exact freezeValRec_clean hsv hne]
      simp [Array.toList_attach]
    rw [hmap]; simp only [Functor.map, Except.map]
  | .agg fs, .agg xs, h, hu => by
    simp only [SV.hasUnset] at hu
    conv => lhs; unfold freezeValRec
    simp only [Functor.map, Except.map]
    suffices (xs.attach.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs by rw [this]
    rw [Array.mapM_eq_mapM_toList]
    have hmap : (xs.attach.toList.mapM fun ⟨e, _⟩ => freezeValRec e) = .ok xs.toList := by
      have hgen : ∀ (l : List { x // x ∈ xs }),
          (∀ p ∈ l, freezeValRec p.1 = .ok p.1) →
          l.mapM (fun p => freezeValRec p.1) = .ok (l.map Subtype.val) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons p l ihl =>
          intro hp
          simp only [List.mapM_cons, hp p (.head _), ihl fun q hq => hp q (.tail _ hq)]; rfl
      rw [hgen xs.attach.toList fun p _ => by
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (by simpa using p.2 : p.1 ∈ xs.toList)
        have hlen := h.length
        have hsv : SVOK V (fs[i]'(by omega)) p.1 := by rw [← heq]; exact SVsOK.getElem h i (by omega) hi
        have hne := hasUnsetList_false hu (fs[i]'(by omega)) (List.getElem_mem (by omega))
        exact freezeValRec_clean hsv hne]
      simp [Array.toList_attach]
    rw [hmap]; simp only [Functor.map, Except.map]
  | .vec _, .int .., h, _ | .vec _, .wide .., h, _ | .vec _, .flt .., h, _
  | .vec _, .ptr .., h, _ | .vec _, .agg _, h, _ | .vec _, .poison _, h, _ | .vec _, .undef _, h, _
  | .agg _, .int .., h, _ | .agg _, .wide .., h, _ | .agg _, .flt .., h, _
  | .agg _, .ptr .., h, _ | .agg _, .vec _, h, _ | .agg _, .poison _, h, _ | .agg _, .undef _, h, _ =>
    h.elim
termination_by sv => sizeOf sv
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < es.length))
    simp; omega
  · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem (by omega : i < fs.length))
    simp; omega

private theorem freezeVal_clean {V : Nat → PBV} {sv : SV} {v : Val}
    (h : SVOK V sv v) (hu : sv.hasUnset = false) : freezeVal v = .ok v := by
  cases sv with
  | unset => simp [SV.hasUnset] at hu
  | int => cases h; rfl
  | flt => cases h; rfl
  | ptr => cases h; rfl
  | agg fs =>
    cases v <;> try exact h.elim
    exact freezeValRec_clean h hu
  | vec es =>
    cases v <;> try exact h.elim
    rename_i xs
    simp only [SV.hasUnset] at hu
    simp only [freezeVal, Functor.map, Except.map]
    let flane : Val → R Val := fun e => match e with
      | .poison t | .undef t => match zeroLeaf t with
        | some z => pure z | none => throw (.unsupported "freeze of a non-scalar poison")
      | e => pure e
    have hmap_xs : xs.mapM flane = .ok xs := by
      rw [Array.mapM_eq_mapM_toList]
      suffices xs.toList.mapM flane = .ok xs.toList by
        rw [this]; simp only [Functor.map, Except.map]
      have hgen : ∀ (l1 : List SV) (l2 : List Val), SVsOK V l1 l2 →
          (∀ x ∈ l1, x.hasUnset = false) → l2.mapM flane = .ok l2 := by
        intro l1
        induction l1 with
        | nil =>
          intro l2 h _
          cases l2 with
          | nil => rfl
          | cons _ _ => exact h.elim
        | cons s1 l1 ih =>
          intro l2 h hu1
          cases l2 with
          | nil => exact h.elim
          | cons v1 l2 =>
            obtain ⟨_, hu2, hp2, _, _⟩ := svok_clean h.1 (hu1 s1 (.head _))
            have hv1 : flane v1 = .ok v1 := by
              cases v1 <;> simp [flane, hasPoison, hasUndef] at hu2 hp2 ⊢ <;> rfl
            simp only [List.mapM_cons, hv1, ih l2 h.2 fun x hx => hu1 x (.tail _ hx)]; rfl
      exact hgen es xs.toList h (hasUnsetList_false hu)
    exact congrArg (Except.map Val.vec) hmap_xs

include hc in
theorem sim_freeze {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {dst line : Nat}
    {note : UInt8} (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.freeze a, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr a fun sa hua ha => wp_pure fun _ => ?_)
  obtain ⟨hnu, -⟩ := svok_clean ha hua
  unfold Eval.step
  simp only [hci, hnu, Bool.false_eq_true, ↓reduceIte, freezeVal_clean ha hua]
  exact sim_put hr hsteps haux ha _ _ _ _ _

private def selectLane (vcs vas vbs : Array Val) (pz : Val) (i : Nat) : R Val :=
  match vcs[i]!, pz with
  | .int _ b, _ => pure (if b &&& 1 != 0 then vas[i]! else vbs[i]!)
  | .undef _, _ => pure vbs[i]!
  | .poison _, .vec ps => pure ps[i]!
  | _, _ => throw (.unsupported "select condition lane")

private theorem selectVal_vec_ok (vcs vas vbs : Array Val) (pz : Val) (rs : List Val)
    (h1 : vcs.size = vas.size) (h2 : vas.size = vbs.size)
    (hm : (List.range vcs.size).mapM (selectLane vcs vas vbs pz) = .ok rs) :
    selectVal (.vec vcs) (.vec vas) (.vec vbs) pz = .ok (.vec rs.toArray) := by
  simp only [selectVal, h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    Array.mapM_eq_mapM_toList]
  have hres : Val.vec <$> (List.toArray <$> (List.range vcs.size).mapM (selectLane vcs vas vbs pz)) =
      .ok (.vec rs.toArray) := by rw [hm]; rfl
  rw [← hres]
  congr 1; congr 1; congr 1
  rw [h1, h2]

include hc in
theorem sim_select {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {cnd a b : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.select cnd a b pz, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetch e hr cnd fun sc huc hcv => ?_)
  match sc with
  | .int 1 x =>
    simp only
    refine wp_bind (wp_fetchS e hr a fun sa ha =>
      wp_bind (wp_fetchS e hr b fun sb hb =>
        wp_bind (wp_iteSV e x sa sb ha hb fun r s1 h1s hr1 => wp_pure fun g => ?_)))
    have hcv : fetch regs cnd = _ := hcv
    unfold Eval.step
    have hsel : selectVal (fetch regs cnd) (fetch regs a) (fetch regs b) pz =
        .ok (bif (x.val e.V 1).getLsbD 0 then fetch regs a else fetch regs b) := by
      rw [hcv]; simp only [selectVal, Symb.SymEval.u64_bit]
      cases (x.val e.V 1).getLsbD 0 <;> rfl
    have hu : isUnset (fetch regs cnd) = false := by rw [hcv]; rfl
    simp only [hci, hu, hsel, Bool.false_eq_true, ite_false]
    exact sim_put hr hsteps haux (hr1 g) _ _ _ _ _
  | .vec cs =>
    cases hvc : fetch regs cnd <;> rw [hvc] at hcv <;> try exact hcv.elim
    rename_i vcs
    simp only
    refine wp_bind (wp_fetchS e hr a fun sa ha =>
      wp_bind (wp_fetchS e hr b fun sb hb => ?_))
    match sa, sb with
    | .vec xs, .vec ys =>
      cases hva : fetch regs a <;> rw [hva] at ha <;> try exact ha.elim
      cases hvb : fetch regs b <;> rw [hvb] at hb <;> try exact hb.elim
      rename_i vas vbs
      simp only
      have hzip : ∀ (lc lx ly : List SV) (vc vx vy : List Val),
          SVsOK e.V lc vc → SVsOK e.V lx vx → SVsOK e.V ly vy →
          ∀ {s : SS} {Q : List SV → SS → Prop},
          (∀ rs s', SLe s s' → (Good e s' →
            lc.length = lx.length ∧ lx.length = ly.length ∧ rs.length = lc.length ∧
            ∀ i (h1 : i < vc.length) (h2 : i < vx.length) (h3 : i < vy.length) (h4 : i < rs.length),
              ∃ b : UInt64, vc[i] = .int 1 b ∧
                SVOK e.V rs[i] (if b &&& 1 != 0 then vx[i] else vy[i])) → Q rs s') →
          Wp (zipWithM3 (fun c1 x y => do
            let .int 1 cb := c1 | unsup "vector select condition lane"
            iteSV cb x y) lc lx ly) s Q := by
        intro lc
        induction lc with
        | nil =>
          intro lx ly vc vx vy hc hx hy s Q k
          cases lx with
          | cons => unfold zipWithM3; exact wp_unsup
          | nil =>
            cases ly with
            | cons => unfold zipWithM3; exact wp_unsup
            | nil =>
              cases vc <;> try exact hc.elim
              cases vx <;> try exact hx.elim
              cases vy <;> try exact hy.elim
              exact wp_pure (k [] s (SLe.refl s) fun _ => ⟨rfl, rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩)
        | cons c1 lc ih =>
          intro lx ly vc vx vy hc hx hy s Q k
          cases lx with
          | nil => unfold zipWithM3; exact wp_unsup
          | cons x1 lx =>
            cases ly with
            | nil => unfold zipWithM3; exact wp_unsup
            | cons y1 ly =>
              cases vc <;> try exact hc.elim
              cases vx <;> try exact hx.elim
              cases vy <;> try exact hy.elim
              rename_i vc1 vc' vx1 vx' vy1 vy'
              unfold zipWithM3
              cases c1 with
              | int w cb =>
                cases w with
                | zero => exact wp_bind wp_unsup
                | succ m =>
                  cases m with
                  | zero =>
                    have hvc1 : vc1 = .int 1 (u64 (cb.val e.V 1)) := hc.1
                    refine wp_bind (wp_iteSV e cb x1 y1 hx.1 hy.1 fun r1 s1 h1 hr1 =>
                      wp_bind (ih lx ly vc' vx' vy' hc.2 hx.2 hy.2 fun rs s2 h2 hrs =>
                        wp_pure (k (r1 :: rs) s2 (h1.trans h2) fun g => ?_)))
                    obtain ⟨hl1, hl2, hrl, hall⟩ := hrs g
                    refine ⟨by simp [hl1], by simp [hl2], by simp [hrl], fun i hi1 hi2 hi3 hi4 => ?_⟩
                    cases i with
                    | zero =>
                      refine ⟨u64 (cb.val e.V 1), hvc1, ?_⟩
                      have h := hr1 (g.mono h2)
                      rw [Symb.SymEval.u64_bit]
                      cases hb : (cb.val e.V 1).getLsbD 0
                      · rw [hb] at h; simpa using h
                      · rw [hb] at h; simpa using h
                    | succ i =>
                      exact hall i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
                        (Nat.lt_of_succ_lt_succ hi3) (Nat.lt_of_succ_lt_succ hi4)
                  | succ _ => exact wp_bind wp_unsup
              | _ => exact wp_bind wp_unsup
      refine wp_bind (hzip cs xs ys vcs.toList vas.toList vbs.toList hcv ha hb fun res s1 h1s hres =>
        wp_pure fun g => ?_)
      obtain ⟨hcx, hxy, hrl, hall⟩ := hres g
      have hvcsLen : cs.length = vcs.size := by simpa using hcv.length
      have hvasLen : xs.length = vas.size := by simpa using ha.length
      have hvbsLen : ys.length = vbs.size := by simpa using hb.length
      have hsel_lanes : ∃ rs : List Val, rs.length = vcs.size ∧
          (List.range vcs.size).mapM (selectLane vcs vas vbs pz) = .ok rs ∧
          SVsOK e.V res rs := by
        have hgen : ∀ (l : List Nat) (hin : ∀ i ∈ l, i < vcs.size),
            ∃ rs : List Val, rs.length = l.length ∧
              l.mapM (selectLane vcs vas vbs pz) = .ok rs ∧
              ∀ k (h1 : k < l.length) (h2 : k < rs.length),
                SVOK e.V (res[l[k]]'(by have := hin l[k] (List.getElem_mem h1); omega)) rs[k] := by
          intro l
          induction l with
          | nil => intro _; exact ⟨[], rfl, rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
          | cons i l ihl =>
            intro hin
            have hi : i < vcs.size := hin i (.head _)
            obtain ⟨b, hvb_eq, hok⟩ := hall i (by simpa using hi) (by simp; omega) (by simp; omega) (by omega)
            have hgetC : vcs[i]! = .int 1 b := by rw [getElem!_pos vcs i hi]; simpa using hvb_eq
            have hgetA : vas[i]! = vas.toList[i]'(by simp; omega) := by rw [getElem!_pos vas i (by omega)]; rfl
            have hgetB : vbs[i]! = vbs.toList[i]'(by simp; omega) := by rw [getElem!_pos vbs i (by omega)]; rfl
            obtain ⟨rs', hrlen, hmap, hrest⟩ := ihl fun x hx => hin x (.tail _ hx)
            refine ⟨(if b &&& 1 != 0 then vas[i]! else vbs[i]!) :: rs', by simp [hrlen],
              by simp only [List.mapM_cons, selectLane, hgetC, hmap]; rfl, fun k h1 h2 => ?_⟩
            cases k with
            | zero => simpa [hgetA, hgetB] using hok
            | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        obtain ⟨rs, hrlen, hmap, hrest⟩ := hgen (List.range vcs.size) (fun i hi => List.mem_range.mp hi)
        refine ⟨rs, by simpa using hrlen, hmap, svsOK_of_getElem (by simp at hrlen; omega) fun i h1 h2 => ?_⟩
        have h1' := hrest i (by simp; omega) h2
        simp only [List.getElem_range] at h1'; exact h1'
      obtain ⟨rs, hrlen, hmap, hrsok⟩ := hsel_lanes
      have hsel : selectVal (.vec vcs) (.vec vas) (.vec vbs) pz = .ok (.vec rs.toArray) :=
        selectVal_vec_ok vcs vas vbs pz rs (by omega) (by omega) hmap
      unfold Eval.step
      simp only [hci, hvc, hva, hvb, isUnset, Bool.false_eq_true, ↓reduceIte, hsel]
      have hrs_sv : SVOK e.V (.vec res) (.vec rs.toArray) := by
        show SVsOK e.V res rs.toArray.toList
        rwa [List.toList_toArray]
      exact sim_put hr hsteps haux hrs_sv _ _ _ _ _
    | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
    | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup
  | .int 0 _ | .int (_ + 2) _ | .flt _ _ | .ptr _ _ _ | .agg _ | .unset => exact wp_unsup

/-- One scalar lane of a non-bitcast `castVal` (`castScalar`). -/
def castLaneFn (cd : Code) (op : CastOp) (fl : Flags) (s d : Ty) : Val → R Val :=
  let f : Val → R Val := match op with
    | .zext | .sext | .trunc => (Concrete.ops cd.L cd.ftz).icast op s d
    | .ptrtoint | .inttoptr | .addrspacecast => (Concrete.ops cd.L cd.ftz).pcast op s d
    | _ => (Concrete.ops cd.L cd.ftz).fcast op fl s d
  fun v => match v with
    | .poison _ => pure (.poison d)
    | _ => f (choose v)

theorem wp_castScalar {cd : Code} {op : CastOp} {src dst : Ty} {x : SV} {v : Val} (hx : SVOK e.V x v)
    (fl : Flags) {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' → ∃ v', castLaneFn cd op fl src dst v = .ok v' ∧
      SVOK e.V sv v') → Q sv s') :
    Wp (castScalar cd op src dst x) s Q := by
  unfold castScalar
  cases op
  all_goals simp only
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
    have hx : v = _ := hx; subst hx
    simp only [castLaneFn, choose]; rw [v1 g]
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
    have hx : v = _ := hx; subst hx
    simp only [castLaneFn, choose]; rw [v1 g]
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
    have hx : v = _ := hx; subst hx
    simp only [castLaneFn, choose]; rw [v1 g, ← BitVec.setWidth_eq_extractLsb' (Nat.le_of_lt hlt)]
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
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fpext k1 ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fpext k1 ko cd.ftz) (fkind_bits_le ko) (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) (v1 g)
    simp only [castLaneFn, choose]; rw [hu]; rfl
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
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.fptrunc k1 ko cd.ftz) e.V y (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .fptrunc k1 ko cd.ftz) (fkind_bits_le ko) (fkind_bits_le k1) (fkind_bits_le k1) (fkind_bits_le k1) (v1 g)
    simp only [castLaneFn, choose]; rw [hu]; rfl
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
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.itof (CastOp.sitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .itof (CastOp.sitofp == CastOp.sitofp) w0 ko) (fkind_bits_le ko) hw hw hw (v1 g)
    simp only [castLaneFn, choose]; rw [hu]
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
    have hx : v = _ := hx; subst hx
    have hu : u64 (r.val e.V ko.bits) = Opq.evalA (.itof (CastOp.uitofp == CastOp.sitofp) w0 ko) e.V y
        (.imm 0) (.imm 0) :=
      u64_opq_eq (o := .itof (CastOp.uitofp == CastOp.sitofp) w0 ko) (fkind_bits_le ko) hw hw hw (v1 g)
    simp only [castLaneFn, choose]; rw [hu]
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
    have hx : v = _ := hx; subst hx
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
    simp only [castLaneFn, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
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
    have hx : v = _ := hx; subst hx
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
    simp only [castLaneFn, choose, Concrete.ops, Concrete.fcast, Concrete.okW,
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
    refine wp_pure (k _ s (SLe.refl s) fun _ => ⟨_, ?_, svok_ptr _ _ _⟩)
    have hx : v = _ := hx; subst hx; rfl
  all_goals exact wp_unsup

private theorem encodeFlatSM_no_i1 {L : Layout} {ty : Ty} {x : SV} {s s' : SS} {bs : List Arg}
    (h : (encodeFlatSM L ty x).run s = .ok (bs, s')) :
    ∀ n e, L.resolve ty = .vec n e → L.resolve e ≠ .int 1 := by
  intro n e hres he
  unfold encodeFlatSM at h
  rw [hres] at h
  cases x with
  | vec es =>
    simp only [he] at h
    cases h1 : (es.length == n && decide (n > 0)) with
    | false => simp [h1, unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      simp only [h1, ↓reduceIte, okW, decide_true, Bool.and_self] at h
      simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem decodeFlatSM_no_i1 {L : Layout} {ty : Ty} {bs : List Arg} {s s' : SS} {sv : SV}
    (h : (decodeFlatSM L ty bs).run s = .ok (sv, s')) :
    ∀ n e, L.resolve ty = .vec n e → L.resolve e ≠ .int 1 := by
  intro n e hres he
  unfold decodeFlatSM at h
  rw [hres] at h
  by_cases h1 : n > 0
  · simp only [h1, ↓reduceIte, he, okW, decide_true, Bool.and_self] at h
    simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp [h1, unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem castS_ne_bitcast (cd : Code) (m : CastOp) (src dst : Ty) (x : SV) (put : SV → SOut)
    (hm : m ≠ .bitcast) :
    castS cd m src dst x put = match x with
      | .vec es => (do
        let rs ← es.mapM (castScalar cd m (laneOf src) (laneOf dst))
        pure (put (.vec rs)))
      | _ => (do pure (put (← castScalar cd m (laneOf src) (laneOf dst) x))) := by
  cases m <;> first | exact absurd rfl hm | (cases x <;> rfl)

private theorem castVal_vec_ne_bitcast (cd : Code) (m : CastOp) (fl : Flags) (src dst : Ty) (pz : Val)
    (xs : Array Val) (hm : m ≠ .bitcast) :
    castVal (Concrete.ops cd.L cd.ftz) m fl src dst pz (.vec xs) =
      lift1 (castLaneFn cd m fl (laneOf src) (laneOf dst)) (.vec xs) := by
  cases m <;> first | exact absurd rfl hm | rfl

private theorem castVal_scalar_ne_bitcast (cd : Code) (m : CastOp) (fl : Flags) (src dst : Ty) (pz val : Val)
    (hm : m ≠ .bitcast) (hnv : ∀ xs, val ≠ .vec xs) (hnp : ∀ t, val ≠ .poison t) :
    castVal (Concrete.ops cd.L cd.ftz) m fl src dst pz val =
      castLaneFn cd m fl (laneOf src) (laneOf dst) val := by
  cases val with
  | vec xs => exact absurd rfl (hnv xs)
  | poison t => exact absurd rfl (hnp t)
  | int _ _ | wide _ _ | flt _ _ | ptr _ _ | agg _ | undef _ =>
    cases m <;> first | exact absurd rfl hm | simp only [castVal, lift1, castLaneFn]

theorem wp_castS {cd : Code} {op : CastOp} {src dst : Ty} {x : SV} {v : Val} (hx : SVOK e.V x v)
    (hu : x.hasUnset = false) (fl : Flags) (pz : Val) {put : SV → SOut} {s : SS}
    {Q : SOut → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' → ∃ v', castVal (Concrete.ops cd.L cd.ftz) op fl src dst pz v = .ok v' ∧
      SVOK e.V sv v') → Q (put sv) s') :
    Wp (castS cd op src dst x put) s Q := by
  by_cases hop : op = .bitcast
  · subst hop
    unfold castS
    simp only
    split
    · rename_i hp
      exact wp_pure (k x s (SLe.refl s) fun _ => ⟨v, by simp [castVal, hp]; rfl, hx⟩)
    · rename_i hp
      split
      · rename_i k' y k0 w
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨hk, rfl⟩ := hw
        have hk : k0 = k' := by revert hk; cases k0 <;> cases k' <;> decide
        subst hk
        have hx : v = _ := hx; subst hx
        refine ⟨_, ?_, svok_int _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        rw [bitcast_fi]
        congr 2; apply UInt64.toNat_inj.mp
        have hk64 : k0.bits ≤ 64 := by cases k0 <;> decide
        have hlt : (y.val e.V k0.bits).toNat < 2 ^ k0.bits := BitVec.isLt _
        have hlt64 : 2 ^ k0.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk64
        simp only [Int.u64, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (by omega : (y.val e.V k0.bits).toNat < 2 ^ 64)]
      · rename_i w y w0 k'
        refine wp_if_unsup fun hw => wp_pure (k _ s (SLe.refl s) fun _ => ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hx : v = _ := hx; subst hx
        refine ⟨_, ?_, svok_flt _ _⟩
        simp only [castVal, hp, Bool.false_eq_true, ite_false, choose]
        change Concrete.bitcast _ _ _ _ = _
        have hb : (u64 (y.val e.V k'.bits)).toNat < 2 ^ k'.bits := by
          simp only [Int.u64, UInt64.toNat_ofNat']
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
        rw [bitcast_if _ _ _ hb]
      · -- general flat bitcast (e.g. vector <-> vector, vector <-> scalar)
        intro res s2 hrun
        simp only [StateT.run_bind] at hrun
        cases h1 : (encodeFlatSM cd.L src x).run s with
        | error err => rw [h1] at hrun; cases hrun
        | ok p1 =>
          rw [h1] at hrun
          obtain ⟨bs, s1⟩ := p1
          simp only [bind, Except.bind, StateT.run_bind] at hrun
          cases h2 : (decodeFlatSM cd.L dst bs).run s1 with
          | error err => rw [h2] at hrun; cases hrun
          | ok p2 =>
            rw [h2] at hrun
            obtain ⟨sv, s2'⟩ := p2
            simp [StateT.run, pure, StateT.pure, Except.bind] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            have hni1 := encodeFlatSM_no_i1 h1
            have hni2 := decodeFlatSM_no_i1 h2
            obtain ⟨hs1, henc⟩ := wp_encodeFlatSM e cd.L src x hx
              (Q := fun bs' s' => SLe s s' ∧ (Good e s' →
                ∃ ti d st, cd.L.info src = .ok ti ∧ ti.size = bs'.length ∧
                  cd.L.encode src v ti.size = .ok (d, st) ∧ d.size = bs'.length ∧ st.size = bs'.length ∧
                  (∀ i (hi : i < bs'.length), (d.get! i).toNat = (bs'[i].val e.V 8).toNat ∧ st.get! i = stInit)))
              (fun _ _ hle h => ⟨hle, h⟩) bs s1 h1
            obtain ⟨hs2, hdec⟩ := wp_decodeFlatSM e cd.L dst bs
              (Q := fun sv' s' => SLe s1 s' ∧ (Good e s' →
                ∀ (d st : ByteArray), d.size = bs.length → st.size = bs.length →
                  (∀ i (hi : i < bs.length), (d.get! i).toNat = (bs[i].val e.V 8).toNat ∧ st.get! i = stInit) →
                  ∃ ti v', cd.L.info dst = .ok ti ∧ ti.size = bs.length ∧
                    cd.L.decode dst d st 0 = .ok v' ∧ SVOK e.V sv' v'))
              (fun _ _ hle h => ⟨hle, h⟩) sv s2 h2
            refine ⟨hs1.trans hs2, k sv s2 (hs1.trans hs2) fun g => ?_⟩
            obtain ⟨tiS, d, st, hinfoS, hszS, hencV, hdSz, hstSz, hbytes⟩ := henc.2 (g.mono hs2)
            obtain ⟨tiD, v', hinfoD, hszD, hdecV, hsv'⟩ := hdec.2 g d st hdSz hstSz hbytes
            obtain ⟨_, _, hpv, _, hch⟩ := svok_clean hx hu
            refine ⟨v', ?_, hsv'⟩
            have hnv : match v with | .poison _ => False | _ => True := by
              cases v <;> simp [hasPoison] at hpv ⊢
            cases v <;> try exact hnv.elim
            all_goals
              simp only [castVal, hp, Bool.false_eq_true, ↓reduceIte, hch]
              show Concrete.bitcast cd.L src dst _ = .ok v'
              simp only [Concrete.bitcast, hinfoS, hinfoD, hszS, hszD, beq_self_eq_true,
                bitcastOk_no_i1 cd.L src dst hni1 hni2, Bool.and_self, ↓reduceIte,
                bind, Except.bind]
              rw [← hszS, hencV]
              exact hdecV
  · rw [castS_ne_bitcast cd op src dst x put hop]
    cases x with
    | vec es =>
      cases v <;> try exact hx.elim
      rename_i xs
      have hxsLen : es.length = xs.size := by simpa using hx.length
      simp only [SV.hasUnset] at hu
      have hmap : ∀ (l : List SV) (vl : List Val), SVsOK e.V l vl →
          ∀ {s : SS} {Q : List SV → SS → Prop},
          (∀ rs s', SLe s s' → (Good e s' → ∃ vs : List Val, vs.length = vl.length ∧
            (∀ i (h1 : i < vl.length) (h2 : i < vs.length),
              castLaneFn cd op fl (laneOf src) (laneOf dst) vl[i] = .ok vs[i]) ∧
            SVsOK e.V rs vs) → Q rs s') →
          Wp (l.mapM (castScalar cd op (laneOf src) (laneOf dst))) s Q := by
        intro l
        induction l with
        | nil =>
          intro vl h s Q k
          cases vl <;> try exact h.elim
          exact wp_pure (k [] s (SLe.refl s) fun _ => ⟨[], rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _), trivial⟩)
        | cons x1 l ih =>
          intro vl h s Q k
          cases vl <;> try exact h.elim
          rename_i v1 vl
          simp only [List.mapM_cons]
          refine wp_bind (wp_castScalar e h.1 fl fun r1 s1 h1 hr1 =>
            wp_bind (ih vl h.2 fun rs s2 h2 hrs =>
              wp_pure (k (r1 :: rs) s2 (h1.trans h2) fun g => ?_)))
          obtain ⟨v1', hv1', hr1'⟩ := hr1 (g.mono h2)
          obtain ⟨vs, hvlen, hstep, hrs'⟩ := hrs g
          refine ⟨v1' :: vs, by simp [hvlen], fun i hi1 hi2 => ?_, ⟨hr1', hrs'⟩⟩
          cases i with
          | zero => exact hv1'
          | succ i => exact hstep i (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
      refine wp_bind (hmap es xs.toList hx fun rs s1 h1s hrs => wp_pure (k (.vec rs) s1 h1s fun g => ?_))
      obtain ⟨vs, hvlen, hstep, hrsok⟩ := hrs g
      refine ⟨.vec vs.toArray, ?_, by show SVsOK e.V rs vs.toArray.toList; rwa [List.toList_toArray]⟩
      rw [castVal_vec_ne_bitcast cd op fl src dst pz xs hop]
      exact lift1_vec_ok (by simpa using hvlen) fun i h1 h2 => hstep i (by simpa using h1) h2
    | _ =>
      refine wp_bind (wp_castScalar e hx fl fun sv s1 h1 hsv => wp_pure (k sv s1 h1 fun g => ?_))
      obtain ⟨v', hv', hsv'⟩ := hsv g
      refine ⟨v', ?_, hsv'⟩
      obtain ⟨_, _, hp, _, _⟩ := svok_clean hx hu
      have hnv : ∀ xs, v ≠ .vec xs := by
        intro xs hveq; subst hveq
        simp [SVOK, SV.hasUnset] at hx hu
      have hnp : ∀ t, v ≠ .poison t := by
        intro t hveq; subst hveq; simp [hasPoison] at hp
      rw [castVal_scalar_ne_bitcast cd op fl src dst pz v hop hnv hnp]
      exact hv'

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

theorem wp_extConvertVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {sat : Bool} {dk dt sk : String} {svs : List SV} {s : SS}
    {Q : SV → SS → Prop} (hconv : convertOf name = some (sat, dk, dt, sk))
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extConvertVal c rty name sat dk dt sk svs) s Q := by
  unfold extConvertVal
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

theorem wp_extTailVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extTailVal c rty name svs) s Q := by
  unfold extTailVal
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

theorem wp_extMoreVal {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extMoreVal c rty name svs) s Q := by
  unfold extMoreVal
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
              · exact wp_extTailVal e pm k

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

private theorem array_extract_full {α : Type} (a : Array α) : a.extract 0 a.size = a := by
  apply Array.ext <;> simp

private theorem array_singleton_eq {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    #[a[0]!] = a := by
  apply Array.ext
  · simp [h]
  · intro i hi1 hi2
    have : i = 0 := by simp at hi1; omega
    subst this; simp [getElem!_pos a 0 (by omega)]

private theorem svVecLen_none_toVal {V : Nat → PBV} : ∀ {svs : List SV},
    svVecLen svs = none → Int.V.vecLen (svs.map (SV.toVal V)).toArray = none := by
  intro svs h
  have hno : ∀ sv ∈ svs, ¬ (sv matches .vec _) := by
    induction svs with
    | nil => intro _ h1; cases h1
    | cons a l ih =>
      intro x hx
      cases a with
      | vec => simp [svVecLen] at h
      | _ =>
        simp only [svVecLen] at h
        cases hx with
        | head => simp
        | tail _ hx => exact ih h x hx
  unfold Int.V.vecLen
  suffices ∀ (l : List Val), (∀ v ∈ l, ¬ (v matches .vec _) ∧ ¬ (v matches .poison (.vec ..))) →
      (l.toArray.findSome? fun | .vec xs => some xs.size | .poison (.vec n _) => some n | _ => none) = none by
    apply this
    intro v hv
    obtain ⟨sv, hsv, rfl⟩ := List.mem_map.mp hv
    have h1 := hno sv hsv
    cases sv <;> simp [SV.toVal] at h1 ⊢
  intro l hl
  rw [Array.findSome?_eq_none_iff]
  intro v hv
  have h1 := hl v (by simpa using hv)
  cases v with
  | vec => exact absurd (by simp) h1.1
  | poison t => cases t <;> first | rfl | exact absurd (by simp) h1.2
  | _ => rfl

private theorem svVecLen_some_toVal {V : Nat → PBV} {svs : List SV} {n : Nat}
    (h : svVecLen svs = some n) : Int.V.vecLen (svs.map (SV.toVal V)).toArray = some n := by
  have hfind : ∀ (l : List SV), svVecLen l = some n →
      (l.map (SV.toVal V)).findSome? (fun | .vec xs => some xs.size | .poison (.vec m _) => some m | _ => none) = some n := by
    intro l
    induction l with
    | nil => intro h0; cases h0
    | cons a l ih =>
      intro h0
      cases a with
      | vec es =>
        simp only [svVecLen, Option.some.injEq] at h0
        simp [SV.toVal, toValList_eq_map, h0]
      | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
        simp only [svVecLen] at h0
        simp [SV.toVal, ih h0]
  unfold Int.V.vecLen
  rw [← Array.findSome?_toList, List.toList_toArray]
  exact hfind svs h

private theorem svLane_mapM_toVal {V : Nat → PBV} {n : Nat} : ∀ {svs : List SV} {cols : List (List SV)},
    svs.mapM (svLane n) = some cols →
    cols.length = svs.length ∧
    (∀ c ∈ cols, c.length = n) ∧
    (svs.map (SV.toVal V)).toArray.mapM (Int.V.lanes n) =
      some (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray := by
  intro svs cols h
  have hgen : ∀ (l : List SV) (cs : List (List SV)), l.mapM (svLane n) = some cs →
      cs.length = l.length ∧ (∀ c ∈ cs, c.length = n) ∧
      (l.map (SV.toVal V)).mapM (Int.V.lanes n) =
        some (cs.map fun c => (c.map (SV.toVal V)).toArray) := by
    intro l
    induction l with
    | nil =>
      intro cs hc; simp only [List.mapM_nil, pure, Option.some.injEq] at hc; subst hc
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
    | cons a l ih =>
      intro cs hc
      simp only [List.mapM_cons, bind, Option.bind] at hc
      cases ha : svLane n a with
      | none => rw [ha] at hc; cases hc
      | some ca =>
        rw [ha] at hc
        cases hl : l.mapM (svLane n) with
        | none => rw [hl] at hc; cases hc
        | some cl =>
          rw [hl] at hc; simp only [pure, Option.some.injEq] at hc; subst hc
          obtain ⟨hlen, hclen, hmap⟩ := ih cl hl
          have h1 : ca.length = n ∧ Int.V.lanes n (a.toVal V) = some (ca.map (SV.toVal V)).toArray := by
            cases a with
            | vec es =>
              simp only [svLane] at ha
              split at ha
              · rename_i heq; simp only [Option.some.injEq] at ha; subst ha
                have heq' : es.length = n := by simpa using heq
                refine ⟨heq', ?_⟩
                simp [SV.toVal, toValList_eq_map, Int.V.lanes, heq']
              · cases ha
            | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
              simp only [svLane, Option.some.injEq] at ha; subst ha
              refine ⟨by simp, ?_⟩
              simp [SV.toVal, Int.V.lanes, List.map_replicate]
          refine ⟨by simp [hlen], fun c hc => ?_, ?_⟩
          · cases hc with
            | head => exact h1.1
            | tail _ hc => exact hclen c hc
          · simp only [List.map_cons, List.mapM_cons, h1.2, hmap]; rfl
  obtain ⟨h1, h2, h3⟩ := hgen svs cols h
  refine ⟨h1, h2, ?_⟩
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray, h3]; rfl

private theorem perLane_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Concrete.perLane f args = .ok (.vec rs.toArray) := by
  simp only [Concrete.perLane, Concrete.lanesOf, hv, hl, Option.map_some, Functor.map, Except.map]
  suffices ((Array.range n).map fun i => ls.map (·[i]!)).mapM f = .ok rs.toArray by rw [this]
  rw [Array.mapM_eq_mapM_toList]
  suffices ((List.range n).map fun i => ls.map (·[i]!)).mapM f = .ok rs by
    rw [Array.toList_map, Array.toList_range, this]; rfl
  have hgen : ∀ (k : Nat) (hk : k ≤ n) (r : List Val), r.length = k →
      (∀ i (h1 : i < k) (h2 : i < r.length), f (ls.map (·[i]!)) = .ok r[i]) →
      ((List.range k).map fun i => ls.map (·[i]!)).mapM f = .ok r := by
    intro k
    induction k with
    | zero => intro _ r hr _; cases r with | nil => rfl | cons => simp at hr
    | succ k ih =>
      intro hk r hr hall
      have hlast : ∀ (l : List Val) (hne : l ≠ []),
          l = l.dropLast ++ [l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)] := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons x t iht =>
          intro _
          cases t with
          | nil => rfl
          | cons y t' =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y t'), List.cons_append, List.length_cons,
              Nat.add_sub_cancel]
            have h1 := iht (List.cons_ne_nil y t')
            simp only [List.length_cons, Nat.add_sub_cancel] at h1
            conv => lhs; rw [h1]
            rfl
      have hrne : r ≠ [] := by intro h0; subst h0; simp at hr
      have hr_eq : r = r.dropLast ++ [r[k]'(by omega)] := by
        have h1 := hlast r hrne
        simpa [hr] using h1
      rw [List.range_succ, List.map_append, List.mapM_append, hr_eq]
      rw [ih (by omega) r.dropLast (by simp [hr]) (fun i h1 h2 => by
        rw [List.getElem_dropLast]; exact hall i (by omega) (by omega))]
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
        hall k (Nat.lt_succ_self k) (by omega)]; rfl
  exact hgen n (Nat.le_refl n) rs hlen hstep

private theorem intV_lift_of_lanes {f : Array Val → R Val} {args : Array Val} {n : Nat}
    {ls : Array (Array Val)} {rs : List Val}
    (hv : Int.V.vecLen args = some n) (hl : args.mapM (Int.V.lanes n) = some ls)
    (hlen : rs.length = n)
    (hstep : ∀ i (h1 : i < n) (h2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i]) :
    Int.V.lift f args = .ok (.vec rs.toArray) := by
  simp only [Int.V.lift, hv, hl]
  have hforIn_push : ∀ (l : List Nat) (g : Nat → R Val) (acc : Array Val),
      forIn l acc (fun i out => do let v ← g i; pure (ForInStep.yield (out.push v))) =
        (fun vs => acc ++ vs.toArray) <$> l.mapM g := by
    intro l g
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.forIn_cons, List.mapM_cons, bind_assoc, pure_bind, ih, map_bind]
      congr 1; funext v; simp only [← bind_pure_comp]; congr 1; funext vs; simp
  have hforIn_range : forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v))) =
      (fun vs => vs.toArray) <$> (List.range n).mapM (fun i => f (ls.map fun l => l[i]!)) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', hforIn_push]
    simp
  have hmap : (List.range n).mapM (fun i => f (ls.map fun l => l[i]!)) = .ok rs := by
    have hgen : ∀ (k : Nat) (hk : k ≤ n) (r : List Val), r.length = k →
        (∀ i (h1 : i < k) (h2 : i < r.length), f (ls.map (·[i]!)) = .ok r[i]) →
        (List.range k).mapM (fun i => f (ls.map fun l => l[i]!)) = .ok r := by
      intro k
      induction k with
      | zero => intro _ r hr _; cases r with | nil => rfl | cons => simp at hr
      | succ k ih =>
        intro hk r hr hall
        have hlast : ∀ (l : List Val) (hne : l ≠ []),
            l = l.dropLast ++ [l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp)] := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x t iht =>
            intro _
            cases t with
            | nil => rfl
            | cons y t' =>
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y t'), List.cons_append, List.length_cons,
                Nat.add_sub_cancel]
              have h1 := iht (List.cons_ne_nil y t')
              simp only [List.length_cons, Nat.add_sub_cancel] at h1
              conv => lhs; rw [h1]
              rfl
        have hrne : r ≠ [] := by intro h0; subst h0; simp at hr
        have hr_eq : r = r.dropLast ++ [r[k]'(by omega)] := by simpa [hr] using hlast r hrne
        rw [List.range_succ, List.mapM_append, hr_eq,
          ih (by omega) r.dropLast (by simp [hr]) (fun i h1 h2 => by
            rw [List.getElem_dropLast]; exact hall i (by omega) (by omega))]
        simp only [List.mapM_cons, List.mapM_nil, hall k (Nat.lt_succ_self k) (by omega)]; rfl
    exact hgen n (Nat.le_refl n) rs hlen hstep
  have hforIn_eq : forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v))) =
      .ok rs.toArray := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', hforIn_push, hmap, Functor.map, Except.map, Array.empty_append]
  change (do
    let out ← forIn [:n] (#[] : Array Val)
      (fun i out => do let v ← f (ls.map fun l => l[i]!); pure (ForInStep.yield (out.push v)))
    pure (Val.vec out)) = Except.ok (Val.vec rs.toArray)
  rw [hforIn_eq]; rfl

/-- Lift a `Concrete.perLane` call across `n > 0` scalar lanes. -/
private theorem lift_perLane_call {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty ety : Ty} {n : Nat} {svs : List SV} {cols : List (List SV)} {rs : List Val}
    {pm : Concrete.Priv} {V : Nat → PBV} {f : Array Val → R Val}
    (hlen : rs.length = n)
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true)
    (hnovec : ∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none)
    (hcall_r : ∀ args, args.size = svs.length →
      Concrete.call L ftz ctx name rty args pm.mem = (Concrete.perLane f args).map (fun v => (some v, pm.mem)))
    (hcall_e : ∀ args, args.size = svs.length →
      Concrete.call L ftz ctx name ety args pm.mem = (Concrete.perLane f args).map (fun v => (some v, pm.mem)))
    (hlanes : ∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm) := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  have hvlC := svVecLen_some_toVal (V := V) hvl
  have hpm : (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
  let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
  have hlane_eq : ∀ i (hi : i < n),
      ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
    intro i hi
    apply Array.toList_inj.mp
    simp only [ls, Array.toList_map, List.toList_toArray, List.map_map]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Function.comp]
    have hj : j < cols.length := by simpa using hj1
    have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
    rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]
  have hf : ∀ i (hi : i < n) (hi2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i] := by
    intro i hi hi2
    have hc := hlanes i hi hi2
    rw [hcall_e _ (by simp [hclen]), Concrete.perLane, Concrete.lanesOf, hnovec i hi] at hc
    rw [hlane_eq i hi]
    cases hf0 : f ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray with
    | error err => rw [hf0] at hc; cases hc
    | ok v =>
      rw [hf0] at hc
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
      rw [hc.1]
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ (by simp), perLane_of_lanes hvlC hlanesM hlen hf]
  rfl

/-- Lift an `Int.V.lift` call across `n > 0` scalar lanes (restricting `hcall_e` to `SV`-backed lists). -/
private theorem lift_intV_call' {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty ety : Ty} {n : Nat} {svs : List SV} {cols : List (List SV)} {rs : List Val}
    {pm : Concrete.Priv} {V : Nat → PBV} {f : Array Val → R Val}
    (hlen : rs.length = n)
    (hvl : svVecLen svs = some n) (hcols : svs.mapM (svLane n) = some cols)
    (hnp : svs.all notPtr = true)
    (hnovec : ∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none)
    (hcall_r : ∀ args v, args.size = svs.length → Int.V.lift f args = .ok v →
      Concrete.call L ftz ctx name rty args pm.mem = .ok (some v, pm.mem))
    (hcall_e : ∀ (l : List SV) v, l.length = svs.length →
      Concrete.call L ftz ctx name ety (l.map (SV.toVal V)).toArray pm.mem = .ok (some v, pm.mem) →
      Int.V.lift f (l.map (SV.toVal V)).toArray = .ok v)
    (hlanes : ∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm) := by
  obtain ⟨hclen, hcsz, hlanesM⟩ := svLane_mapM_toVal (V := V) hcols
  have hvlC := svVecLen_some_toVal (V := V) hvl
  have hpm : (svs.map (SV.toVal V)).toArray.mapM pm.val = .ok (svs.map (SV.toVal V)).toArray := by
    rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
  let ls := (cols.map fun c => (c.map (SV.toVal V)).toArray).toArray
  have hlane_eq : ∀ i (hi : i < n),
      ls.map (·[i]!) = ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray := by
    intro i hi
    apply Array.toList_inj.mp
    simp only [ls, Array.toList_map, List.toList_toArray, List.map_map]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, Function.comp]
    have hj : j < cols.length := by simpa using hj1
    have hcj : cols[j].length = n := hcsz cols[j] (List.getElem_mem hj)
    rw [getElem!_pos (cols[j].map (SV.toVal V)).toArray i (by simp [hcj]; omega)]
    simp only [List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < cols[j].length), Option.getD_some]
  have hf : ∀ i (hi : i < n) (hi2 : i < rs.length), f (ls.map (·[i]!)) = .ok rs[i] := by
    intro i hi hi2
    have hl := hcall_e (cols.map (·.getD i .unset)) _ (by simp [hclen]) (hlanes i hi hi2)
    rw [Int.V.lift, hnovec i hi] at hl
    rw [hlane_eq i hi]; exact hl
  simp only [Concrete.ops, hpm, bind, Except.bind]
  rw [hcall_r _ _ (by simp) (intV_lift_of_lanes hvlC hlanesM hlen hf)]
  rfl

/-- Concrete `Concrete.call` lifting property for a pure scalar intrinsic on `n` lanes. -/
private def VecCallLift (L : Layout) (ftz : Bool) (ctx : ThreadCtx) (name : String) (ety : Ty)
    (svs0 : List SV) (pm : Concrete.Priv) : Prop :=
  (∀ x ∈ svs0, ¬ (x matches .vec _)) ∧
  ∀ (n : Nat) (rty : Ty) (svs : List SV) (cols : List (List SV)) (rs : List Val) (V : Nat → PBV),
    L.resolve rty = .vec n ety → 0 < n → rs.length = n → svs.length = svs0.length →
    svs.all notPtr = true → svVecLen svs = some n → svs.mapM (svLane n) = some cols →
    (isLlvmAbs name = true → ¬ (svs.getD 1 .unset matches .vec _)) →
    (isExpect name = true → svs.getD 0 .unset matches .vec _) →
    (∀ i (hi : i < n), Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray = none) →
    (∀ i (hi : i < n) (hi2 : i < rs.length),
      Concrete.call L ftz ctx name ety ((cols.map (·.getD i .unset)).map (SV.toVal V)).toArray pm.mem =
        .ok (some rs[i], pm.mem)) →
    (Concrete.ops L ftz).call ctx name rty (svs.map (SV.toVal V)).toArray pm =
      .ok (some (.vec rs.toArray), pm)

private theorem concrete_call_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce")) :
    Concrete.call L ftz ctx name ty args m =
      match Concrete.laneTy (L.resolve ty) with
      | .float k =>
        (Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args).map
          (fun v => (some v, m))
      | _ =>
        match Int.V.intrinsic name args with
        | .ok v => .ok (some v, m)
        | .error e => if Int.Wide.hasWide args then
            (Int.Wide.intrinsic name args).map (fun v => (some v, m)) else .error e := by
  have hnb2 : (b == "memcpy" || b == "memmove") = false := by simp [hb.2.1, hb.2.2.1]
  have hnb3 : (b == "memset") = false := by simp [hb.2.2.2.1]
  have hnb4 : (b == "assume" || b == "dbg") = false := by simp [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have hnb5 : (b == "powi") = false := by simp [hb.2.2.2.2.2.2.1]
  have hnb6 : (b == "vector" && rest.head? == some "reduce") = false := by
    cases h1 : (b == "vector") <;> cases h2 : (rest.head? == some "reduce") <;> simp_all
  unfold Concrete.call
  dsimp only
  generalize hparts : name.splitOn "." = parts
  rw [hsp] at hparts
  split
  · rename_i dir _
    simp only [List.cons.injEq] at hparts; exact absurd hparts.2.1 hb.1
  · rename_i b' rest' _
    simp only [List.cons.injEq] at hparts; obtain ⟨_, rfl, rfl⟩ := hparts
    simp only [hnb2, hnb3, hnb4, hnb5, hnb6, Bool.false_eq_true, ↓reduceIte]
    cases Concrete.laneTy (L.resolve ty) with
    | float k => cases Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args <;> rfl
    | _ =>
      cases Int.V.intrinsic name args with
      | ok v => rfl
      | error e =>
        cases Int.Wide.hasWide args with
        | false => rfl
        | true => cases Int.Wide.intrinsic name args <;> rfl
  · simp at hparts
  · rename_i _ h1 h2 _; exact absurd hparts.symm (h2 b rest)

private theorem llvm_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  exact lift_perLane_call hlen hvl hcols hnp hnovec
    (fun args _ => by rw [concrete_call_llvm hsp hb, hrty]; rfl)
    (fun args _ => by rw [concrete_call_llvm hsp hb]; rfl) hlanes

private theorem air_perLane_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {kf : FKind} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false))
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.float kf) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  have hcall_eq : ∀ ty args, Concrete.laneTy (L.resolve ty) = .float kf →
      Concrete.call L ftz ctx name ty args pm.mem =
        (Concrete.perLane (Concrete.floatLane kf (Float.airFloat fam kf ftz) name) args).map
          (fun v => (some v, pm.mem)) := by
    intro ty args hlt
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16⟩ := hfam
    unfold Concrete.call
    rw [hsp]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlt,
      Bool.false_eq_true, ↓reduceIte]
    cases Concrete.perLane (Concrete.floatLane kf (Float.airFloat fam kf ftz) name) args <;> rfl
  exact lift_perLane_call hlen hvl hcols hnp hnovec
    (fun args _ => hcall_eq rty args (by rw [hrty]; rfl))
    (fun args _ => hcall_eq (.float kf) args rfl) hlanes

private theorem air_convert_lift {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {ety : Ty} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "air" :: "convert" :: rest) (hsz0 : svs0.length = 1)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name ety svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  have hcall_eq : ∀ ty (args : Array Val), args.size = svs.length →
      Concrete.call L ftz ctx name ty args pm.mem =
        (Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) args).map
          (fun v => (some v, pm.mem)) := by
    intro ty args hasz
    have h1 : args.size = 1 := by omega
    have hex : args.extract 0 1 = args := by rw [← h1]; exact array_extract_full args
    unfold Concrete.call; rw [hsp]; simp only [hex]
    cases Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) args <;> rfl
  exact lift_perLane_call hlen hvl hcols hnp hnovec (hcall_eq rty) (hcall_eq ety) hlanes

private theorem int_call_of_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hlt : Concrete.laneTy (L.resolve ty) = .int w) :
    Concrete.call L ftz ctx name ty args m =
      match Int.V.llvmIntr b rest args with
      | .ok v => .ok (some v, m)
      | .error e => if Int.Wide.hasWide args then
          (Int.Wide.intrinsic name args).map (fun v => (some v, m)) else .error e := by
  rw [concrete_call_llvm hsp hb, hlt]
  simp only [Int.V.intrinsic, hsp]

private theorem int_call_of_air {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {ty : Ty} {args : Array Val} {m : Mem}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false))
    (hlt : Concrete.laneTy (L.resolve ty) = .int w) :
    Concrete.call L ftz ctx name ty args m =
      (Int.V.airIntr fam (rest.dropLast.contains "s") args).map (fun v => (some v, m)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14, h15, h16⟩ := hfam
  unfold Concrete.call; rw [hsp]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlt,
    Bool.false_eq_true, ↓reduceIte, Int.V.intrinsic, hsp]
  cases Int.V.airIntr fam (rest.dropLast.contains "s") args <;> rfl

private theorem isWide_toVal_false {V : Nat → PBV} : ∀ (sv : SV), Int.Wide.isWide (sv.toVal V) = false
  | .int _ _ | .flt _ _ | .ptr _ _ _ | .agg _ | .unset => by unfold Int.Wide.isWide; rfl
  | .vec es => by
    simp only [SV.toVal, toValList_eq_map]
    conv => lhs; unfold Int.Wide.isWide
    refine any_attach_eq_false (es.map (SV.toVal V)).toArray Int.Wide.isWide fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (by simpa using hv)
    exact isWide_toVal_false x
termination_by sv => sizeOf sv

private theorem no_wide_of_svs {V : Nat → PBV} : ∀ {svs : List SV},
    Int.Wide.hasWide (svs.map (SV.toVal V)).toArray = false := by
  intro svs
  unfold Int.Wide.hasWide
  rw [← Array.any_toList, List.toList_toArray, Bool.eq_false_iff]
  intro ha
  obtain ⟨v, hv, hw⟩ := List.any_eq_true.mp ha
  obtain ⟨sv, _, rfl⟩ := List.mem_map.mp hv
  rw [isWide_toVal_false sv] at hw; cases hw

private theorem vec_call_of_pure_air {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name fam : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "air" :: fam :: rest)
    (hfam : (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
            fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
            fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
            fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
            (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
            Concrete.isGeomOrPackFam fam = false))
    (hair : ∀ args : Array Val, args.size = svs0.length →
      Int.V.airIntr fam (rest.dropLast.contains "s") args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  refine lift_intV_call' hlen hvl hcols hnp hnovec
    (fun args v hasz h => by
      rw [int_call_of_air hsp hfam (by rw [hrty]; rfl), hair args (by omega)]
      change (Int.V.lift _ args).map _ = _; rw [h]; rfl)
    (fun l v hlsz h => by
      rw [int_call_of_air hsp hfam rfl, hair _ (by simp [hlsz, hsz])] at h
      cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
      | ok v' =>
        rw [hp] at h; simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]; exact hp
      | error e => rw [hp] at h; cases h) hlanes

private theorem vec_call_of_pure_llvm {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name b : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    {g : Nat → Array UInt64 → R Val}
    (hsp : name.splitOn "." = "llvm" :: b :: rest)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
          b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce"))
    (hllvm : ∀ args : Array Val, args.size = svs0.length →
      Int.V.llvmIntr b rest args = Int.V.pure1 g args)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ _ hnovec hlanes => ?_⟩
  refine lift_intV_call' hlen hvl hcols hnp hnovec
    (fun args v hasz h => by
      rw [int_call_of_llvm hsp hb (by rw [hrty]; rfl), hllvm args (by omega)]
      change (match Int.V.lift _ args with | .ok v => _ | .error e => _) = _; rw [h])
    (fun l v hlsz h => by
      rw [int_call_of_llvm hsp hb rfl, hllvm _ (by simp [hlsz, hsz])] at h
      cases hp : Int.V.pure1 g (l.map (SV.toVal V)).toArray with
      | ok v' => rw [hp] at h; cases h; exact hp
      | error e => rw [hp, no_wide_of_svs] at h; cases h) hlanes

private theorem vec_call_of_expect {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rest : List String} {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = "llvm" :: "expect" :: rest) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols _ hexp hnovec hlanes => ?_⟩
  have hexp_t : isExpect name = true := by unfold isExpect; rw [hsp]; rfl
  have hsv0_vec := hexp hexp_t
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind] at hcols
      have ha_lane : svLane n (.vec es) = if es.length == n then some es else none := rfl
      rw [ha_lane] at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some] at hcols
        cases hb' : svLane n b with
        | none => rw [hb'] at hcols; simp at hcols
        | some cb =>
          rw [hb'] at hcols; simp only [Option.bind_some, pure, Option.some.injEq] at hcols; subst hcols
          have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
              .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
            rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
          have hrs : rs = es.map (SV.toVal V) := by
            apply List.ext_getElem (by simp [hlen, hes])
            intro i hi1 hi2
            have hc := hlanes i (by omega) hi1
            have hb_ok : "expect" ≠ "lifetime" ∧ "expect" ≠ "memcpy" ∧ "expect" ≠ "memmove" ∧
                "expect" ≠ "memset" ∧ "expect" ≠ "assume" ∧ "expect" ≠ "dbg" ∧ "expect" ≠ "powi" ∧
                ¬ ("expect" = "vector" ∧ rest.head? = some "reduce") :=
              ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
            rw [int_call_of_llvm hsp hb_ok rfl] at hc
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length), Option.getD_some,
              Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
              List.getElem?_cons_zero, Option.getD_some, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hc
            simpa using hc.1.symm
          have hb_ok : "expect" ≠ "lifetime" ∧ "expect" ≠ "memcpy" ∧ "expect" ≠ "memmove" ∧
              "expect" ≠ "memset" ∧ "expect" ≠ "assume" ∧ "expect" ≠ "dbg" ∧ "expect" ≠ "powi" ∧
              ¬ ("expect" = "vector" ∧ rest.head? = some "reduce") :=
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, SV.toVal, toValList_eq_map,
            Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            List.getElem?_cons_zero, Option.getD_some, pure, Except.pure, hrs]
          rfl
      · simp [hes] at hcols
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => simp at hsv0_vec
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem vec_call_of_llvm_abs {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name sfx : String}
    {w : Nat} {svs0 : List SV} {pm : Concrete.Priv}
    (hsp : name.splitOn "." = ["llvm", "abs", sfx]) (hsz0 : svs0.length = 2)
    (hnv : ∀ x ∈ svs0, ¬ (x matches .vec _)) :
    VecCallLift L ftz ctx name (.int w) svs0 pm := by
  refine ⟨hnv, fun n rty svs cols rs V hrty hn hlen hsz hnp hvl hcols habs _ hnovec hlanes => ?_⟩
  have habs_t : isLlvmAbs name = true := by unfold isLlvmAbs; rw [hsp]; rfl
  have hnotvec1 := habs habs_t
  have hb_ok : "abs" ≠ "lifetime" ∧ "abs" ≠ "memcpy" ∧ "abs" ≠ "memmove" ∧
      "abs" ≠ "memset" ∧ "abs" ≠ "assume" ∧ "abs" ≠ "dbg" ∧ "abs" ≠ "powi" ∧
      ¬ ("abs" = "vector" ∧ ([sfx] : List String).head? = some "reduce") :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun h => absurd h.1 (by decide)⟩
  match svs with
  | [a, b] =>
    cases a with
    | vec es =>
      have hb_lane : svLane n b = some (List.replicate n b) := by
        cases b with
        | vec _ => exact absurd (by simp) hnotvec1
        | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => rfl
      simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, hb_lane] at hcols
      have ha_lane : svLane n (.vec es) = if es.length == n then some es else none := rfl
      rw [ha_lane] at hcols
      by_cases hes : es.length = n
      · simp only [hes, beq_self_eq_true, ↓reduceIte, Option.bind_some, pure, Option.some.injEq] at hcols
        subst hcols
        have hpm : ([SV.vec es, b].map (SV.toVal V)).toArray.mapM pm.val =
            .ok ([SV.vec es, b].map (SV.toVal V)).toArray := by
          rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm V hnp]; rfl
        have h0 := hlanes 0 hn (by omega)
        rw [int_call_of_llvm hsp hb_ok rfl] at h0
        simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < es.length),
          List.getElem?_replicate, hn, ↓reduceIte, Option.getD_some,
          Array.getElem?_eq_getElem (by simp : 1 < #[es[0].toVal V, b.toVal V].size),
          List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        cases hfl : Int.V.flag (some (b.toVal V)) with
        | error e =>
          rw [hfl] at h0
          have hnw : Int.Wide.hasWide #[es[0].toVal V, b.toVal V] = false := by
            simpa using (no_wide_of_svs (V := V) (svs := [es[0], b]))
          simp [bind, Except.bind, hnw] at h0
        | ok p =>
          have hlift : Int.V.pure1 (fun w xs => Int.abs p w xs[0]!) #[(SV.vec es).toVal V] =
              .ok (.vec rs.toArray) := by
            have hvl1 : Int.V.vecLen #[(SV.vec es).toVal V] = some n := by
              simp [SV.toVal, toValList_eq_map, Int.V.vecLen, hes]
            have hl1 : (#[(SV.vec es).toVal V]).mapM (Int.V.lanes n) =
                some #[(es.map (SV.toVal V)).toArray] := by
              rw [Array.mapM_eq_mapM_toList]; simp [SV.toVal, toValList_eq_map, Int.V.lanes, hes]
            refine intV_lift_of_lanes hvl1 hl1 hlen fun i hi hi2 => ?_
            have hci := hlanes i hi hi2
            rw [int_call_of_llvm hsp hb_ok rfl] at hci
            have hnovi : Int.V.vecLen #[es[i].toVal V] = none := by
              have hni := hnovec i hi
              simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : i < es.length),
                List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some] at hni
              unfold Int.V.vecLen at hni ⊢
              rw [Array.findSome?_eq_none_iff] at hni ⊢
              intro v hv; exact hni v (by simp at hv ⊢; exact Or.inl hv)
            have harg0i : (#[es[i].toVal V, b.toVal V] : Array Val)[0]! = es[i].toVal V := rfl
            simp only [Int.V.llvmIntr, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : i < es.length),
              List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some,
              Array.getElem?_eq_getElem (by simp : 1 < #[es[i].toVal V, b.toVal V].size),
              List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl, harg0i,
              bind, Except.bind, Int.V.pure1, Int.V.lift, hnovi] at hci
            have heqi : (#[(es.map (SV.toVal V)).toArray]).map (·[i]!) = #[es[i].toVal V] := by
              apply Array.toList_inj.mp
              have hget : (es.map (SV.toVal V)).toArray[i]! = es[i].toVal V := by
                rw [getElem!_pos _ i (by simp [hes]; omega)]; simp
              simp [hget]
            rw [heqi]
            have hnw : Int.Wide.hasWide #[es[i].toVal V, b.toVal V] = false := by
              simpa using (no_wide_of_svs (V := V) (svs := [es[i], b]))
            cases hi0 : Int.V.ints #[es[i].toVal V] with
            | error err =>
              rw [hi0, hnw] at hci; cases hci
            | ok opt =>
              rw [hi0] at hci
              cases opt with
              | some p' =>
                obtain ⟨w', xs'⟩ := p'
                dsimp only at hci
                simp only [bind, Except.bind, hi0]
                cases ha0 : Int.abs p w' xs'[0]! with
                | error err => rw [ha0, hnw] at hci; cases hci
                | ok v' =>
                  rw [ha0] at hci
                  simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci
                  rw [← hci.1]
              | none =>
                dsimp only at hci
                simp only [bind, Except.bind, hi0]
                cases hw0 : Int.V.width #[es[i].toVal V] with
                | error err => rw [hw0, hnw] at hci; cases hci
                | ok w0 =>
                  rw [hw0] at hci
                  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hci
                  rw [← hci.1]; rfl
          have harg0 : (#[(SV.vec es).toVal V, b.toVal V] : Array Val)[0]! = (SV.vec es).toVal V := rfl
          simp only [Concrete.ops, hpm, bind, Except.bind]
          rw [int_call_of_llvm hsp hb_ok (by rw [hrty]; rfl)]
          simp only [Int.V.llvmIntr, List.map_cons, List.map_nil,
            Array.getElem?_eq_getElem (by simp : 1 < #[(SV.vec es).toVal V, b.toVal V].size),
            List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, hfl, harg0,
            bind, Except.bind, hlift]
          rfl
      · simp [hes] at hcols
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
      cases b with
      | vec _ => exact absurd (by simp) hnotvec1
      | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => simp [svVecLen] at hvl
  | [] | [_] | _ :: _ :: _ :: _ => simp at hsz hsz0; omega

private theorem llvm_b_ok {b : String} {rest : List String}
    (h : b ∈ ["fma", "fmuladd", "fshl", "fshr", "sadd", "uadd", "ssub", "usub",
              "smin", "smax", "umin", "umax", "fabs", "floor", "ceil", "trunc",
              "round", "roundeven", "rint", "nearbyint", "sqrt", "minnum", "maxnum", "minimum", "maximum"]) :
    b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
      b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ rest.head? = some "reduce") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun hc => absurd hc.1 (by decide)⟩

private theorem stripPrec_eq_self {s : String}
    (hf : ¬ ("fast_".toList <+: s.toList)) (hp : ¬ ("precise_".toList <+: s.toList)) :
    Float.stripPrec s = s := by
  have hnone : ∀ (p : String), ¬ (p.toList <+: s.toList) → (s.dropPrefix? p) = none := by
    intro p hnp
    have hs : s.toSlice.startsWith p = false := by
      cases h : s.toSlice.startsWith p
      · rfl
      · exfalso
        have : p.toList <+: s.toList := by
          simpa [String.copy_toSlice] using String.Slice.startsWith_string_iff.mp h
        exact hnp this
    have hsk : s.toSlice.skipPrefix? p = none := by
      rw [String.Slice.skipPrefix?_eq_none_iff]; simp [hs]
    simp [String.dropPrefix?, String.Slice.dropPrefix?, hsk]
  simp [Float.stripPrec, hnone "fast_" hf, hnone "precise_" hp]

private theorem air_fam_plain {fam : String}
    (h : fam ∈ ["clamp", "max3", "min3", "abs", "abs_diff", "median3", "rotate",
                "add_sat", "sub_sat", "hadd", "rhadd", "mul_hi", "mad_hi", "max", "min", "fma"]) :
    (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
      fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
      fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
      fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
    (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
      Concrete.isGeomOrPackFam fam = false) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide, ?_⟩
    rw [Concrete.isGeomOrPackFam, stripPrec_eq_self (by decide) (by decide)]
    decide

private theorem extract_eq_self {α : Type} (a : Array α) {n : Nat} (h : a.size = n) :
    a.extract 0 n = a := by
  subst h; exact array_extract_full a

private theorem extPureScalar_vecCallLift {c : Code} {ctx : ThreadCtx} {ety : Ty} {name : String}
    {svs0 : List SV} {pm : Concrete.Priv} {s s' : SS} {sv : SV}
    (h : (extPureScalar c ety name svs0).run s = .ok (sv, s'))
    (hety : (∃ w, ety = .int w) ∨ (∃ kf, ety = .float kf))
    (hnorm : isNormFC name = false) :
    VecCallLift c.L c.ftz ctx name ety svs0 pm := by
  have hres : c.L.resolve ety = ety := by
    rcases hety with ⟨w, h1⟩ | ⟨kf, h1⟩ <;> rw [h1] <;> rfl
  clear hety
  have hfloat : ∀ {kf}, isFloatTy (c.L.resolve ety) kf = true → ety = .float kf := by
    intro kf h1; rw [hres] at h1; cases ety <;> simp [isFloatTy] at h1; exact congrArg Ty.float h1
  have hint : ∀ {w}, isIntTy (c.L.resolve ety) w = true → ety = .int w := by
    intro w h1; rw [hres] at h1; cases ety <;> simp [isIntTy] at h1; exact congrArg Ty.int h1
  have hif : ∀ {α : Type} {a : α} (b : Bool) (m : SM α) (msg : String),
      ((do (unless b do unsup msg); m) : SM α).run s = .ok (a, s') → b = true := by
    intro α a b m msg hu
    cases b with
    | true => rfl
    | false => simp [unsup, StateT.run, StateT.lift, StateT.bind, Except.bind, bind, throw, throwThe, MonadExceptOf.throw] at hu
  have hnv1 : ∀ {x : SV}, ¬ (x matches .vec _) → ∀ y ∈ [x], ¬ (y matches .vec _) := by
    intro x hx y hy; simp at hy; subst hy; exact hx
  have hnv2 : ∀ {x y : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ∀ z ∈ [x, y], ¬ (z matches .vec _) := by
    intro x y hx hy z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have hnv3 : ∀ {x y z : SV}, ¬ (x matches .vec _) → ¬ (y matches .vec _) → ¬ (z matches .vec _) →
      ∀ u ∈ [x, y, z], ¬ (u matches .vec _) := by
    intro x y z hx hy hz u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
  unfold extPureScalar at h
  split at h
  · rename_i hfma
    split at h
    · rename_i kf x k' y k'' z
      have hk : (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf) = true := by
        cases h0 : (kf == k' && kf == k'' && isFloatTy (c.L.resolve ety) kf)
        · rw [h0] at h; cases h
        · rfl
      simp only [Bool.and_eq_true] at hk
      have heq := hfloat hk.2; subst heq
      unfold isFma at hfma
      split at hfma
      · rename_i sfx hsp
        exact llvm_perLane_lift hsp (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · rename_i sfx hsp
        exact llvm_perLane_lift hsp (llvm_b_ok (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · rename_i sfx hsp
        exact air_perLane_lift hsp (air_fam_plain (by decide)) (hnv3 (by simp) (by simp) (by simp))
      · cases hfma
    · cases h
  · split at h
    · rename_i left hfun
      split at h
      · rename_i w x w' y w'' z
        have hk : (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w) = true := by
          cases h0 : (w == w' && w == w'' && okW w && isIntTy (c.L.resolve ety) w)
          · rw [h0] at h; cases h
          · rfl
        simp only [Bool.and_eq_true] at hk
        have heq := hint hk.2; subst heq
        obtain ⟨sfx, hsp⟩ := funnel_split hfun
        cases left
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsp
          exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
            (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
            (hnv3 (by simp) (by simp) (by simp))
        · simp only [↓reduceIte] at hsp
          exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
            (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
            (hnv3 (by simp) (by simp) (by simp))
      · cases h
    · split at h
      · rename_i hexp
        split at h
        · rename_i w x w' y
          have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
            cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
            · rw [h0] at h; cases h
            · rfl
          simp only [Bool.and_eq_true] at hk
          have heq := hint hk.2; subst heq
          unfold isExpect at hexp
          split at hexp
          · rename_i rest hsp
            exact vec_call_of_expect hsp rfl (hnv2 (by simp) (by simp))
          · cases hexp
        · cases h
      · split at h
        · rename_i sg hcl
          split at h
          · rename_i w x w1 lo w2 hi
            have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
              cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
              · rw [h0] at h; cases h
              · rfl
            simp only [Bool.and_eq_true] at hk
            have heq := hint hk.2; subst heq
            unfold clampOf at hcl; split at hcl
            · rename_i sfx1 sfx2 hsp
              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                (hnv3 (by simp) (by simp) (by simp))
            · cases hcl
          · cases h
        · split at h
          · rename_i sg mx hmm3
            split at h
            · rename_i w x w1 y w2 z
              have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                · rw [h0] at h; cases h
                · rfl
              simp only [Bool.and_eq_true] at hk
              have heq := hint hk.2; subst heq
              unfold minmax3Of at hmm3; split at hmm3
              · rename_i sfx1 sfx2 hsp
                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
              · rename_i sfx1 sfx2 hsp
                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                  (hnv3 (by simp) (by simp) (by simp))
              · cases hmm3
            · cases h
          · split at h
            · rename_i sg habs
              split at h
              · rename_i w x
                have hk : (okW w && isIntTy (c.L.resolve ety) w) = true := by
                  cases h0 : (okW w && isIntTy (c.L.resolve ety) w)
                  · rw [h0] at h; cases h
                  · rfl
                simp only [Bool.and_eq_true] at hk
                have heq := hint hk.2; subst heq
                unfold airAbsOf at habs; split at habs
                · rename_i sfx1 sfx2 hsp
                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                    (fun args hasz => by simp [Int.V.airIntr, array_singleton_eq (by simpa using hasz)]; rfl)
                    (hnv1 (by simp))
                · cases habs
              · cases h
            · split at h
              · rename_i sg had
                split at h
                · rename_i w x w' y
                  have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                    cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                    · rw [h0] at h; cases h
                    · rfl
                  simp only [Bool.and_eq_true] at hk
                  have heq := hint hk.2; subst heq
                  unfold absDiffOf at had; split at had
                  · rename_i sfx1 sfx2 hsp
                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                      (hnv2 (by simp) (by simp))
                  · cases had
                · cases h
              · split at h
                · rename_i sat dk dt sk hconv
                  obtain ⟨rest, st, hsp, _⟩ := IntObl.convertOf_split hconv
                  unfold extConvertVal at h
                  split at h
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · exact air_convert_lift hsp rfl (hnv1 (by simp))
                  · cases h
                · unfold extMoreVal at h
                  split at h
                  · rename_i sg hmed
                    split at h
                    · rename_i w x w1 y w2 z
                      have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                        cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                        · rw [h0] at h; cases h
                        · rfl
                      simp only [Bool.and_eq_true] at hk
                      have heq := hint hk.2; subst heq
                      unfold median3Of at hmed; split at hmed
                      · rename_i sfx1 sfx2 hsp
                        exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                          (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                          (hnv3 (by simp) (by simp) (by simp))
                      · cases hmed
                    · cases h
                  · split at h
                    · rename_i hrot
                      split at h
                      · rename_i w x w' y
                        have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                          cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                          · rw [h0] at h; cases h
                          · rfl
                        simp only [Bool.and_eq_true] at hk
                        have heq := hint hk.2; subst heq
                        unfold isRotate at hrot; split at hrot
                        · rename_i sfx hsp
                          exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                            (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                            (hnv2 (by simp) (by simp))
                        · cases hrot
                      · cases h
                    · split at h
                      · rename_i hlabs
                        split at h
                        · rename_i w x p
                          have hk : (okW w && isIntTy (c.L.resolve ety) w) = true := by
                            cases h0 : (okW w && isIntTy (c.L.resolve ety) w)
                            · rw [h0] at h; cases h
                            · rfl
                          simp only [Bool.and_eq_true] at hk
                          have heq := hint hk.2; subst heq
                          unfold isLlvmAbs at hlabs; split at hlabs
                          · rename_i sfx hsp
                            exact vec_call_of_llvm_abs hsp rfl (hnv2 (by simp) (by simp))
                          · cases hlabs
                        · cases h
                      · split at h
                        · rename_i sg isAdd hsat
                          split at h
                          · rename_i w x w' y
                            have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                              cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                              · rw [h0] at h; cases h
                              · rfl
                            simp only [Bool.and_eq_true] at hk
                            have heq := hint hk.2; subst heq
                            unfold satArithOf at hsat; split at hsat
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx hsp
                              exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx1 sfx2 hsp
                              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · rename_i sfx1 sfx2 hsp
                              exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                (hnv2 (by simp) (by simp))
                            · cases hsat
                          · cases h
                        · split at h
                          · rename_i sg rnd hha
                            split at h
                            · rename_i w x w' y
                              have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                · rw [h0] at h; cases h
                                · rfl
                              simp only [Bool.and_eq_true] at hk
                              have heq := hint hk.2; subst heq
                              unfold haddOf at hha; split at hha
                              · rename_i sfx1 sfx2 hsp
                                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                              · rename_i sfx1 sfx2 hsp
                                exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                  (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                  (hnv2 (by simp) (by simp))
                              · cases hha
                            · cases h
                          · split at h
                            · rename_i sg isMad hmh
                              split at h
                              · rename_i w x w' y
                                have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                  cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                  · rw [h0] at h; cases h
                                  · rfl
                                simp only [Bool.and_eq_true] at hk
                                have heq := hint hk.2; subst heq
                                unfold mulHiOf at hmh; split at hmh
                                · rename_i sfx1 sfx2 hsp
                                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv2 (by simp) (by simp))
                                · rename_i sfx1 sfx2 hsp; cases hmh
                                · cases hmh
                              · rename_i w x w1 y w2 z
                                have hk : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                  cases h0 : (w == w1 && w == w2 && okW w && isIntTy (c.L.resolve ety) w)
                                  · rw [h0] at h; cases h
                                  · rfl
                                simp only [Bool.and_eq_true] at hk
                                have heq := hint hk.2; subst heq
                                unfold mulHiOf at hmh; split at hmh
                                · rename_i sfx1 sfx2 hsp; cases hmh
                                · rename_i sfx1 sfx2 hsp
                                  exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                    (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                    (hnv3 (by simp) (by simp) (by simp))
                                · cases hmh
                              · cases h
                            · split at h
                              · rename_i hnf; rw [hnorm] at hnf; cases hnf
                              · unfold extTailVal at h
                                split at h
                                · rename_i sg mx w x w' y hmm
                                  have hk : (w == w' && okW w && isIntTy (c.L.resolve ety) w) = true := by
                                    cases h0 : (w == w' && okW w && isIntTy (c.L.resolve ety) w)
                                    · rw [h0] at h; cases h
                                    · rfl
                                  simp only [Bool.and_eq_true] at hk
                                  have heq := hint hk.2; subst heq
                                  unfold minmaxOf at hmm; split at hmm
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx hsp
                                    exact vec_call_of_pure_llvm hsp (llvm_b_ok (by decide))
                                      (fun args hasz => by simp [Int.V.llvmIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx1 sfx2 hsp
                                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · rename_i sfx1 sfx2 hsp
                                    exact vec_call_of_pure_air hsp (air_fam_plain (by decide))
                                      (fun args hasz => by simp [Int.V.airIntr, extract_eq_self args (by simpa using hasz)]; rfl)
                                      (hnv2 (by simp) (by simp))
                                  · cases hmm
                                · rename_i kf x
                                  cases ho : fltIntr1 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : isFloatTy (c.L.resolve ety) kf = true := by
                                      cases h0 : isFloatTy (c.L.resolve ety) kf
                                      · rw [h0] at h; cases h
                                      · rfl
                                    have heq := hfloat hk; subst heq
                                    unfold fltIntr1 at ho; split at ho
                                    · rename_i b sfx hsp
                                      have hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
                                          b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce") := by
                                        split at ho
                                        · rename_i hb1; have : b = "fabs" := beq_iff_eq.mp hb1; subst this; exact llvm_b_ok (by decide)
                                        · split at ho
                                          · rename_i hb2
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hb2
                                            rcases hb2 with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact llvm_b_ok (by decide)
                                          · split at ho
                                            · rename_i hb3
                                              simp only [Bool.or_eq_true, beq_iff_eq] at hb3
                                              rcases hb3 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                            · cases ho
                                      exact llvm_perLane_lift hsp hb (hnv1 (by simp))
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1
                                              simp only [Bool.or_eq_true, beq_iff_eq] at h1
                                              rcases h1 with ((h1 | h1) | h1) | h1 <;> (rw [h1]; decide)
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · split at ho
                                                · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv1 (by simp))
                                    · cases ho
                                · rename_i kf x k' y
                                  cases ho : fltIntr2 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : (kf == k' && isFloatTy (c.L.resolve ety) kf) = true := by
                                      cases h0 : (kf == k' && isFloatTy (c.L.resolve ety) kf)
                                      · rw [h0] at h; cases h
                                      · rfl
                                    simp only [Bool.and_eq_true] at hk
                                    have heq := hfloat hk.2; subst heq
                                    unfold fltIntr2 at ho; split at ho
                                    · rename_i b sfx hsp
                                      have hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧
                                          b ≠ "assume" ∧ b ≠ "dbg" ∧ b ≠ "powi" ∧ ¬ (b = "vector" ∧ ([sfx] : List String).head? = some "reduce") := by
                                        split at ho
                                        · rename_i hb1
                                          simp only [Bool.or_eq_true, beq_iff_eq] at hb1
                                          rcases hb1 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                        · split at ho
                                          · rename_i hb2
                                            simp only [Bool.or_eq_true, beq_iff_eq] at hb2
                                            rcases hb2 with rfl | rfl <;> exact llvm_b_ok (by decide)
                                          · cases ho
                                      exact llvm_perLane_lift hsp hb (hnv2 (by simp) (by simp))
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · split at ho
                                                · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                · split at ho
                                                  · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                                  · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv2 (by simp) (by simp))
                                    · cases ho
                                · rename_i kf x k1 y k2 z
                                  cases ho : fltIntr3 name kf c.ftz with
                                  | none => rw [ho] at h; cases h
                                  | some o =>
                                    rw [ho] at h
                                    have hk : (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf) = true := by
                                      cases h0 : (kf == k1 && kf == k2 && isFloatTy (c.L.resolve ety) kf)
                                      · rw [h0] at h; cases h
                                      · rfl
                                    simp only [Bool.and_eq_true] at hk
                                    have heq := hfloat hk.2; subst heq
                                    unfold fltIntr3 at ho; split at ho
                                    · rename_i fam sfx hsp
                                      dsimp only at ho
                                      have hmem : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint",
                                          "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3",
                                          "fmin3", "fmedian3", "clamp"] := by
                                        split at ho
                                        · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                        · split at ho
                                          · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                          · split at ho
                                            · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                            · split at ho
                                              · rename_i h1; rw [beq_iff_eq.mp h1]; decide
                                              · cases ho
                                      exact air_perLane_lift hsp (IntObl.stripPrec_not_special hmem) (hnv3 (by simp) (by simp) (by simp))
                                    · cases ho
                                · cases h

private theorem svVecLen_eq_none_of_noVec : ∀ {l : List SV},
    (∀ x ∈ l, ¬ (x matches .vec _)) → svVecLen l = none
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, ¬ (y matches .vec _) := fun y hy => h y (List.mem_cons_of_mem x hy)
    cases x with
    | vec _ => exact absurd (by simp) hx
    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset =>
      simp only [svVecLen]
      exact svVecLen_eq_none_of_noVec hrest

theorem wp_extPureScalar {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (k : ∀ sv s', SLe s s' → (Good e s' →
      svs.all notPtr = true ∧ ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extPureScalar c rty name svs) s Q := by
  unfold extPureScalar
  by_cases hfma : isFma name = true
  · simp only [hfma, ↓reduceIte]
    split
    · rename_i kf x k' y k'' z
      refine wp_if_unsup fun hk => ?_
      simp only [Bool.and_eq_true] at hk
      obtain ⟨⟨hk1, hk2⟩, hres⟩ := hk
      cases fkind_beq hk1; cases fkind_beq hk2
      refine wp_bind (wp_opq e fun r s1 h1 v1 => wp_pure (k _ s1 h1 fun g => ?_))
      have hu : u64 (r.val e.V kf.bits) = Opq.evalA (.fma kf c.ftz) e.V x y z :=
        u64_opq_eq (o := .fma kf c.ftz) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (fkind_bits_le kf) (v1 g)
      refine ⟨rfl, .flt kf (Float.fma kf c.ftz (u64 (x.val e.V kf.bits)) (u64 (y.val e.V kf.bits)) (u64 (z.val e.V kf.bits))).bits, ?_,
        by show Val.flt kf _ = Val.flt kf (u64 (r.val e.V kf.bits)); rw [hu]; rfl⟩
      simpa only [List.map, SV.toVal, List.toArray] using
        IntObl.call_fma (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) hfma (isFloatTy_eq hres)
          (u64 (x.val e.V kf.bits)) (u64 (y.val e.V kf.bits)) (u64 (z.val e.V kf.bits))
    · exact wp_unsup
  have hfmaf : isFma name = false := Bool.eq_false_iff.mpr hfma
  simp only [hfmaf, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i left hleft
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
          wp_pure (k _ s5 (h1.trans (h2.trans (h3.trans (h4.trans h5)))) fun g => ?_))))
        have G4 := g.mono h5; have G3 := G4.mono h4; have G2 := G3.mono h3; have G1 := G2.mono h2
        have e1 : sm.val e.V w = (z.val e.V w).umod (BitVec.ofNat w w) := v1 G1
        have e2 : tt.val e.V w = BitVec.ofNat w w - sm.val e.V w := v2 G2
        have e5 : r.val e.V w = hi.val e.V w ||| lo.val e.V w := v5 g
      · have e3 : hi.val e.V w = x.val e.V w <<< tt.val e.V w := v3 G3
        have e4 : lo.val e.V w = y.val e.V w >>> sm.val e.V w := v4 G4
        have hrv : r.val e.V w = IntSpec.fshr (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
          rw [e5, e3, e4, e2, e1]; exact IntObl.fshr_nodes h0 _ _ _
        exact ⟨rfl, _, by
          simpa only [List.map, SV.toVal, List.toArray] using
            IntObl.call_fshr (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hsp (isIntTy_eq hres)
              (x.val e.V w) (y.val e.V w) (z.val e.V w),
          by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv]⟩
      · have e3 : hi.val e.V w = x.val e.V w <<< sm.val e.V w := v3 G3
        have e4 : lo.val e.V w = y.val e.V w >>> tt.val e.V w := v4 G4
        have hrv : r.val e.V w = IntSpec.fshl (x.val e.V w) (y.val e.V w) (z.val e.V w) := by
          rw [e5, e3, e4, e2, e1]; exact IntObl.fshl_nodes h0 _ _ _
        exact ⟨rfl, _, by
          simpa only [List.map, SV.toVal, List.toArray] using
            IntObl.call_fshl (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hsp (isIntTy_eq hres)
              (x.val e.V w) (y.val e.V w) (z.val e.V w),
          by show Val.int w _ = Val.int w (u64 (r.val e.V w)); rw [hrv]⟩
    · exact wp_unsup
  · split
    · rename_i hexp
      split
      · rename_i w x w' y
        refine wp_if_unsup fun hk => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
        obtain ⟨⟨rfl, _h0, _hw⟩, hres⟩ := hk
        exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨rfl, _,
          by simpa only [List.map, SV.toVal, List.toArray] using
            IntObl.call_expect (L := c.L) (ftz := c.ftz) (ctx := ctx) (pm := pm) hexp (isIntTy_eq hres)
              (x.val e.V w) (y.val e.V w), rfl⟩)
      · exact wp_unsup
    · split
      · rename_i sg hcl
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
                  wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
            have e4 := v4 g; have e3 := v3 (g.mono h4)
            have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
            simp only [Node.sem, setWidth1] at e1 e3
            exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
              by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                 rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                 simp only [decide_true, Bool.true_and]⟩
        · exact wp_unsup
      · split
        · rename_i sg mx hmm3
          split
          · rename_i w x w1 y w2 z
            refine wp_if_unsup fun hk => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, okW, decide_eq_true_eq] at hk
            obtain ⟨⟨⟨rfl, rfl⟩, h0, hw⟩, hres⟩ := hk
            have hcall := IntObl.call_minmax3 (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw hmm3
              (isIntTy_eq hres) (x.val e.V w) (y.val e.V w) (z.val e.V w)
            have hm3 : (if mx then IntSpec.max3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w)
                else IntSpec.min3 sg (x.val e.V w) (y.val e.V w) (z.val e.V w)) =
                IntObl.minmax sg mx (IntObl.minmax sg mx (x.val e.V w) (y.val e.V w)) (z.val e.V w) := by
              cases mx <;> rfl
            rw [hm3, IntObl.minmax_ite, IntObl.minmax_ite] at hcall
            cases sg <;> cases mx
            all_goals
              simp only [ite_true, Bool.false_eq_true, ite_false] at hcall ⊢
              refine wp_bind (wp_cmp e (by decide) fun lt1 s1 h1 v1 =>
                wp_bind (wp_ite e fun m1 s2 h2 v2 =>
                  wp_bind (wp_cmp e (by decide) fun lt2 s3 h3 v3 =>
                    wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
              have e4 := v4 g; have e3 := v3 (g.mono h4)
              have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
              simp only [Node.sem, setWidth1] at e1 e3
              exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                   rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool, BitVec.getLsbD_ofBool]
                   simp only [decide_true, Bool.true_and]⟩
          · exact wp_unsup
        · split
          · rename_i sg habs
            split
            · rename_i w x
              refine wp_if_unsup fun hk => ?_
              simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hk
              obtain ⟨⟨h0, hw⟩, hres⟩ := hk
              have hcall := IntObl.call_air_abs (ftz := c.ftz) (ctx := ctx) (pm := pm) h0 hw habs
                (isIntTy_eq hres) (x.val e.V w)
              cases sg
              · simp only [Bool.false_eq_true, ite_false]
                exact wp_pure (k _ s (SLe.refl s) fun _ => ⟨rfl, _,
                  by simp only [List.map, SV.toVal, List.toArray]; exact hcall, rfl⟩)
              · simp only [ite_true]
                rw [IntObl.airAbs_ite] at hcall
                refine wp_bind (wp_cmp e (by decide) fun neg s1 h1 v1 =>
                  wp_bind (wp_bin e (by decide) fun nx s2 h2 v2 =>
                    wp_bind (wp_ite e fun r s3 h3 v3 => wp_pure (k _ s3 (h1.trans (h2.trans h3)) fun g => ?_))))
                have e3 := v3 g; have e2 := v2 (g.mono h3); have e1 := v1 ((g.mono h3).mono h2)
                simp only [Node.sem, setWidth1] at e1 e2
                have hz : Arg.val e.V w (.imm 0) = 0 := rfl
                rw [hz] at e1 e2
                exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                  by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                     rw [e3, e2, e1, BitVec.getLsbD_ofBool]
                     simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩
            · exact wp_unsup
          · split
            · rename_i sg had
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
                        wp_bind (wp_ite e fun r s4 h4 v4 => wp_pure (k _ s4 (h1.trans (h2.trans (h3.trans h4))) fun g => ?_)))))
                  have e4 := v4 g; have e3 := v3 (g.mono h4)
                  have e2 := v2 ((g.mono h4).mono h3); have e1 := v1 (((g.mono h4).mono h3).mono h2)
                  simp only [Node.sem, setWidth1] at e1 e2 e3
                  exact ⟨rfl, _, by simp only [List.map, SV.toVal, List.toArray]; exact hcall,
                    by show Val.int w _ = Val.int w (u64 (r.val e.V w))
                       rw [e4, e3, e2, e1, BitVec.getLsbD_ofBool]
                       simp only [decide_true, Bool.true_and, Bool.cond_eq_ite]⟩
              · exact wp_unsup
            · split
              · rename_i sat dk dt sk hconv
                exact wp_extConvertVal (ctx := ctx) e pm hconv k
              · exact wp_extMoreVal (ctx := ctx) e pm k

theorem wp_extPure {c : Code} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {svs : List SV} {s : SS} {Q : SV → SS → Prop}
    (hnp : svs.all notPtr = true)
    (k : ∀ sv s', SLe s s' → (Good e s' →
      ∃ v',
        (Concrete.ops c.L c.ftz).call ctx name rty (svs.map (SV.toVal e.V)).toArray pm = .ok (some v', pm) ∧
        SVOK e.V sv v') → Q sv s') :
    Wp (extPure c rty name svs) s Q := by
  unfold extPure
  cases hvl : svVecLen svs with
  | none =>
    exact wp_extPureScalar (ctx := ctx) e pm fun sv s' hle hg => k sv s' hle fun g => (hg g).2
  | some n =>
    simp only []
    by_cases hnorm : isNormFC name = true
    · simp only [hnorm, ↓reduceIte]; exact wp_unsup
    have hnormf : isNormFC name = false := Bool.eq_false_iff.mpr hnorm
    simp only [hnormf, Bool.false_eq_true, ↓reduceIte]
    have habsf_if : ∀ {α : Type} {s0 : SS} {Q0 : α → SS → Prop} (b : Bool) (m1 m2 : SM α),
        Wp m1 s0 Q0 → (b = false → Wp m2 s0 Q0) → Wp (if b then m1 else m2) s0 Q0 := by
      intro α s0 Q0 b m1 m2 h1 h2
      cases b with
      | false => exact h2 rfl
      | true => exact h1
    refine habsf_if _ _ _ wp_unsup fun habsf => ?_
    refine habsf_if _ _ _ wp_unsup fun hexpf => ?_
    cases hrty : c.L.resolve rty with
    | vec n' ety =>
      simp only []
      refine wp_if_unsup fun hetyB => ?_
      have hety : (∃ w, ety = .int w) ∨ (∃ kf, ety = .float kf) := by
        cases ety <;> simp at hetyB
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      refine wp_if_unsup fun hnB => ?_
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnB
      obtain ⟨hnEq, hn⟩ := hnB
      rw [hnEq] at hrty
      cases hcols : svs.mapM (svLane n) with
      | none => exact wp_unsup
      | some cols =>
        simp only []
        have hstep : ∀ i s0 (Q0 : SV → SS → Prop),
            (∀ b s1, SLe s0 s1 → (Good e s1 →
              VecCallLift c.L c.ftz ctx name ety (cols.map (·.getD i .unset)) pm ∧
              ∃ v', Concrete.call c.L c.ftz ctx name ety
                  ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some v', pm.mem) ∧
                SVOK e.V b v') → Q0 b s1) →
            Wp (extPureScalar c ety name (cols.map (·.getD i .unset))) s0 Q0 := by
          intro i s0 Q0 k0 sv1 s1 hrun
          have hvlift := extPureScalar_vecCallLift (ctx := ctx) (pm := pm) hrun hety hnormf
          exact wp_extPureScalar (ctx := ctx) e pm (fun b s' hle hgood =>
            k0 b s' hle fun g => by
              obtain ⟨hnpi, v', hcalli, hsvi⟩ := hgood g
              have hpmi : ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray.mapM pm.val =
                  .ok ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray := by
                rw [Array.mapM_eq_mapM_toList, List.toList_toArray, mapM_val_self pm e.V hnpi]; rfl
              simp only [Concrete.ops, hpmi, bind, Except.bind] at hcalli
              have hcalli' : Concrete.call c.L c.ftz ctx name ety
                  ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some v', pm.mem) := by
                cases hc0 : Concrete.call c.L c.ftz ctx name ety
                    ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem with
                | error err => rw [hc0] at hcalli; cases hcalli
                | ok p0 =>
                  rw [hc0] at hcalli
                  simp only [Except.mapError, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcalli
                  obtain ⟨h1, h2⟩ := hcalli
                  have hmem : p0.2 = pm.mem := congrArg Concrete.Priv.mem h2
                  rw [← h1, ← hmem]
              exact ⟨hvlift, v', hcalli', hsvi⟩) sv1 s1 hrun
        refine wp_bind (wp_mapM_sm (e := e) hstep (List.range n) fun lanes s' hle hlanes =>
          wp_pure (k (.vec lanes) s' hle fun g => ?_))
        obtain ⟨hlen, hall⟩ := hlanes g
        have hlen' : lanes.length = n := by simpa using hlen
        have hall' : ∀ i (hi : i < n),
            VecCallLift c.L c.ftz ctx name ety (cols.map (·.getD i .unset)) pm ∧
            ∃ v', Concrete.call c.L c.ftz ctx name ety
                ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some v', pm.mem) ∧
              SVOK e.V (lanes[i]'(by omega)) v' := by
          intro i hi
          have h1 := hall i (by simp [hi]) (by omega)
          simp only [List.getElem_range] at h1
          exact h1
        let rs : List Val := (List.range n).map fun i =>
          if h : i < n then Classical.choose (hall' i h).2 else default
        have hrs_len : rs.length = n := by simp [rs]
        have hrs_ok : ∀ i (h1 : i < n) (h2 : i < rs.length),
            Concrete.call c.L c.ftz ctx name ety
              ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray pm.mem = .ok (some rs[i], pm.mem) ∧
            SVOK e.V (lanes[i]'(by omega)) rs[i] := by
          intro i h1 h2
          have hspec := Classical.choose_spec (hall' i h1).2
          have hget : rs[i] = Classical.choose (hall' i h1).2 := by simp [rs, h1]
          rw [hget]; exact hspec
        have hsvs_ok : SVsOK e.V lanes rs :=
          svsOK_of_getElem (by omega) fun i hi1 hi2 => (hrs_ok i (by omega) hi2).2
        have hvl0 := (hall' 0 hn).1
        obtain ⟨hclen, -, -⟩ := svLane_mapM_toVal (V := e.V) hcols
        have habs_imp : isLlvmAbs name = true → ¬ (svs.getD 1 .unset matches .vec _) := by
          intro h1 h2
          cases hd1 : svs.getD 1 .unset <;> rw [hd1] at h2 habsf <;> simp [h1] at h2 habsf
        have hexp_imp : isExpect name = true → svs.getD 0 .unset matches .vec _ := by
          intro h1
          exact Classical.byContradiction fun h2 => by
            cases hd0 : svs.getD 0 .unset <;> rw [hd0] at h2 hexpf <;> simp [h1] at h2 hexpf
        have hnovec : ∀ i (hi : i < n),
            Int.V.vecLen ((cols.map (·.getD i .unset)).map (SV.toVal e.V)).toArray = none := by
          intro i hi
          exact svVecLen_none_toVal (svVecLen_eq_none_of_noVec (hall' i hi).1.1)
        refine ⟨.vec rs.toArray, ?_, ?_⟩
        · exact hvl0.2 n rty svs cols rs e.V hrty hn hrs_len (by simp [hclen]) hnp hvl hcols
            habs_imp hexp_imp hnovec (fun i hi hi2 => (hrs_ok i hi hi2).1)
        · show SVsOK e.V lanes rs.toArray.toList
          simpa using hsvs_ok
    | _ => exact wp_unsup

private theorem s64_ofNat_eq {w n : Nat} (hw : okW w = true) (hn : n < 2 ^ w) :
    (if (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) then ((UInt64.ofNat n).toNat : Int) - 2 ^ 64
     else ((UInt64.ofNat n).toNat : Int)) =
    (if n ≥ (0x8000000000000000 : Nat) then (n : Int) - 2 ^ 64 else (n : Int)) := by
  have hw64 : w ≤ 64 := by simp [okW] at hw; omega
  have hlt64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hw64)
  have ht : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
  have hge : (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) ↔ n ≥ (0x8000000000000000 : Nat) := by
    simp only [ge_iff_le, UInt64.le_iff_toNat_le, ht]; rfl
  by_cases h : n ≥ (0x8000000000000000 : Nat)
  · simp [hge.mpr h, h, ht]
  · simp [show ¬ (UInt64.ofNat n ≥ (0x8000000000000000 : UInt64)) from fun hc => h (hge.mp hc), h, ht]

private theorem u64_imm_eq {w n : Nat} (hw : okW w = true) (hn : n < 2 ^ w) (V : Nat → PBV) :
    u64 ((Arg.imm n).val V w) = UInt64.ofNat n := by
  have hw64 : w ≤ 64 := by simp [okW] at hw; omega
  have hlt64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hw64)
  apply UInt64.toNat_inj.mp
  unfold u64
  simp only [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]

private theorem matPairS_ok {V : Nat → PBV} {sv : SV} {vc : Val} {p : Int × Int} {ss ss' : SS}
    (hsv : SVOK V sv vc) (h : (matPairS sv).run ss = .ok (p, ss')) :
    ss' = ss ∧ ∃ w1 w2 a b, vc = .vec #[.int w1 a, .int w2 b] ∧
      ((if a ≥ (0x8000000000000000 : UInt64) then (a.toNat : Int) - 2 ^ 64 else (a.toNat : Int)),
       (if b ≥ (0x8000000000000000 : UInt64) then (b.toNat : Int) - 2 ^ 64 else (b.toNat : Int))) = p := by
  unfold matPairS at h
  cases sv with
  | vec es =>
    cases es with
    | nil => cases h
    | cons e0 es1 =>
      cases e0 with
      | int w1 a1 =>
        cases a1 with
        | node _ => cases h
        | imm a =>
          cases es1 with
          | nil => cases h
          | cons e1 es2 =>
            cases e1 with
            | int w2 a2 =>
              cases a2 with
              | node _ => cases h
              | imm b =>
                cases es2 with
                | cons _ _ => cases h
                | nil =>
                  dsimp only at h
                  split at h
                  · rename_i hcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    obtain ⟨⟨⟨hw1, ha⟩, hw2⟩, hb⟩ := hcond
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hvc_eq : ∃ v0 v1, vc = .vec #[v0, v1] ∧
                        SVOK V (.int w1 (.imm a)) v0 ∧ SVOK V (.int w2 (.imm b)) v1 := by
                      cases vc with
                      | vec vcs =>
                        simp only [SVOK] at hsv
                        have hlen := SVsOK.length hsv
                        cases hvl : vcs.toList with
                        | nil => simp [hvl] at hlen
                        | cons v0 rest1 =>
                          cases rest1 with
                          | nil => simp [hvl] at hlen
                          | cons v1 rest2 =>
                            cases rest2 with
                            | cons _ _ => simp [hvl] at hlen
                            | nil =>
                              rw [hvl] at hsv
                              obtain ⟨hv0, hv1, _⟩ := hsv
                              exact ⟨v0, v1, congrArg Val.vec (Array.toList_inj.mp hvl), hv0, hv1⟩
                      | _ => simp [SVOK] at hsv
                    obtain ⟨v0, v1, rfl, hv0, hv1⟩ := hvc_eq
                    simp only [SVOK] at hv0 hv1
                    refine ⟨rfl, w1, w2, UInt64.ofNat a, UInt64.ofNat b, ?_, ?_⟩
                    · rw [hv0, hv1, u64_imm_eq hw1 ha, u64_imm_eq hw2 hb]
                    · rw [s64_ofNat_eq hw1 ha, s64_ofNat_eq hw2 hb]
                  · cases h
            | _ => cases h
      | _ => cases h
  | _ => cases h

private theorem getD_of_toList {α : Type} [Inhabited α] {arr : Array α} {i : Nat} {x : α}
    (h : arr.toList[i]? = some x) : arr.getD i default = x := by
  by_cases hi : i < arr.size
  · simp only [Array.getD, hi, ↓reduceDIte]
    rw [List.getElem?_eq_getElem (by simpa using hi)] at h
    simp only [Option.some.injEq] at h
    exact h
  · have hge : arr.toList.length ≤ i := by simp; omega
    simp [List.getElem?_eq_none hge] at h

private theorem wp_matOffsetsS (e : SEnv) {lane esz : Nat} {rest : List SV} {restC : Array Val}
    (hrest : SVsOK e.V rest restC.toList) {s : SS} {Q : (Int × Int) → SS → Prop}
    (k : ∀ d0 d1 s', SLe s s' →
      Group.matOffsets lane esz restC = .ok (d0, d1) → Q (d0, d1) s') :
    Wp (matOffsetsS lane esz rest) s Q := by
  intro ⟨d0, d1⟩ s' h
  have hbind : ∀ {α β : Type} {m : SM α} {f : α → SM β} {s0 s2 : SS} {b : β},
      (m >>= f).run s0 = .ok (b, s2) → ∃ a s1, m.run s0 = .ok (a, s1) ∧ (f a).run s1 = .ok (b, s2) := by
    intro _ _ m f s0 s2 b hb
    simp only [StateT.run, bind, StateT.bind, Except.bind] at hb
    cases hm : m s0 with
    | error _ => rw [hm] at hb; cases hb
    | ok p => rw [hm] at hb; exact ⟨p.1, p.2, hm, hb⟩
  unfold matOffsetsS at h
  obtain ⟨⟨st, org⟩, s1, hstorg, hret⟩ := hbind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hret
  unfold matStOrgS at hstorg
  dsimp only at hstorg
  cases rest with
  | nil => cases hstorg
  | cons r0 rs1 =>
    cases hrc0 : restC.toList with
    | nil => rw [hrc0] at hrest; exact hrest.elim
    | cons vc0 vcs1 =>
      rw [hrc0] at hrest
      obtain ⟨h0, hrest1⟩ := hrest
      have hget0 : restC[0]? = some vc0 := by rw [← Array.getElem?_toList, hrc0]; rfl
      cases r0 with
      | int w a =>
        cases a with
        | node _ => cases hstorg
        | imm ev =>
          cases rs1 with
          | nil => cases hstorg
          | cons o rs2 =>
            cases rs2 with
            | nil => cases hstorg
            | cons rt rs3 =>
              cases rt with
              | int wt at0 =>
                cases at0 with
                | node _ => cases hstorg
                | imm tv =>
                  cases vcs1 with
                  | nil => exact hrest1.elim
                  | cons vc1 vcs2 =>
                    cases vcs2 with
                    | nil => exact hrest1.2.elim
                    | cons vc2 vcs3 =>
                      obtain ⟨h1, h2, _⟩ := hrest1
                      have hget1 : restC.getD 1 default = vc1 := getD_of_toList (by simp [hrc0])
                      have hget2 : restC[2]? = some vc2 := by rw [← Array.getElem?_toList, hrc0]; rfl
                      dsimp only at hstorg
                      split at hstorg
                      · rename_i hcond
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                        obtain ⟨⟨⟨hw, hev⟩, hwt⟩, htv⟩ := hcond
                        obtain ⟨org0, s1', hp1, htail⟩ := hbind hstorg
                        obtain ⟨rfl, ow1, ow2, oa, ob, hvc1, horg⟩ := matPairS_ok h1 hp1
                        simp only [SVOK] at h0 h2
                        have hlt64 : tv < 2 ^ 64 := Nat.lt_of_lt_of_le htv
                          (Nat.pow_le_pow_right (by omega) (by simp [okW] at hwt; omega))
                        split at htail
                        · rename_i ht0
                          have ht0' : tv = 0 := beq_iff_eq.mp ht0
                          subst ht0'
                          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htail
                          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htail
                          refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
                          unfold Group.matOffsets
                          rw [hget0, h0, u64_imm_eq hw hev, hget1, hvc1, hget2, h2, u64_imm_eq hwt htv]
                          dsimp only [bind, Except.bind, pure, Except.pure]
                          rw [← horg, s64_ofNat_eq hw hev]
                          rfl
                        · rename_i htn0
                          have htn0' : tv ≠ 0 := fun hz => htn0 (beq_iff_eq.mpr hz)
                          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htail
                          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htail
                          refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
                          unfold Group.matOffsets
                          have hne0 : UInt64.ofNat tv ≠ 0 := fun hz => by
                            have := congrArg UInt64.toNat hz
                            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64] at this
                            exact htn0' this
                          rw [hget0, h0, u64_imm_eq hw hev, hget1, hvc1, hget2, h2, u64_imm_eq hwt htv]
                          cases huv : UInt64.ofNat tv with
                          | ofBitVec bv =>
                            cases bv with
                            | ofFin fin =>
                              cases fin with
                              | mk n hn =>
                                cases n with
                                | zero =>
                                  exfalso; apply hne0; rw [huv]; rfl
                                | succ _ =>
                                  dsimp only [bind, Except.bind, pure, Except.pure]
                                  rw [← horg, s64_ofNat_eq hw hev]
                                  rfl
                      · cases hstorg
              | _ => cases hstorg
      | vec _ =>
        cases rs1 with
        | nil => cases hstorg
        | cons svS rs2 =>
          cases rs2 with
          | nil => cases hstorg
          | cons svO rs3 =>
            cases vcs1 with
            | nil => exact hrest1.elim
            | cons vc1 vcs2 =>
              cases vcs2 with
              | nil => exact hrest1.2.elim
              | cons vc2 vcs3 =>
                obtain ⟨h1, h2, _⟩ := hrest1
                have hget1 : restC.getD 1 default = vc1 := getD_of_toList (by simp [hrc0])
                have hget2 : restC.getD 2 default = vc2 := getD_of_toList (by simp [hrc0])
                cases vc0 with
                | vec _ =>
                  obtain ⟨st0, s1', hp1, htail1⟩ := hbind hstorg
                  obtain ⟨rfl, sw1, sw2, sa, sb, hvc1, hst⟩ := matPairS_ok h1 hp1
                  obtain ⟨org0, s2', hp2, htail2⟩ := hbind htail1
                  obtain ⟨rfl, ow1, ow2, oa, ob, hvc2, horg⟩ := matPairS_ok h2 hp2
                  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htail2
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htail2
                  refine ⟨SLe.refl _, k _ _ _ (SLe.refl _) ?_⟩
                  unfold Group.matOffsets
                  rw [hget0, hget1, hvc1, hget2, hvc2]
                  dsimp only [bind, Except.bind, pure, Except.pure]
                  rw [← hst, ← horg]
                  rfl
                | _ => simp [SVOK] at h0
      | _ => cases hstorg

private theorem wp_shiftOffS (e : SEnv) (off : Arg) (d : Int) {s : SS} {Q : Arg → SS → Prop}
    (k : ∀ r s', SLe s s' →
      (Good e s' → (off.val e.V 64).toInt + d = (r.val e.V 64).toInt) → Q r s') :
    Wp (shiftOffS off d) s Q := by
  unfold shiftOffS
  cases hdi : offImm d with
  | none => exact wp_unsup
  | some di =>
    simp only [offImm] at hdi
    split at hdi
    · rename_i hrange
      simp only [Option.some.injEq] at hdi
      subst hdi
      refine wp_bind (wp_bin e (by decide) fun r s1 h1 v1 => ?_)
      refine wp_bind (wp_noOvf e (wp_sextE e) (by decide) (F := (· + ·)) (fun _ _ => rfl)
        fun cc s2 h2 v2 => wp_bind (wp_oblige e fun s3 h3 v3 => wp_pure (k r s3 (h1.trans (h2.trans h3)) fun g => ?_)))
      have g2 := g.mono h3
      have g1 := g2.mono h2
      have hr : r.val e.V 64 = off.val e.V 64 + (Arg.imm (d % (2 ^ 64 : Int)).toNat).val e.V 64 := v1 g1
      have hov := (v2 g2).mp (v3 g)
      rw [hr] at hov
      have hd : (Arg.imm (d % (2 ^ 64 : Int)).toNat).val e.V 64 = BitVec.ofInt 64 d := by
        apply BitVec.eq_of_toNat_eq
        simp only [Arg.val, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        omega
      have htoInt := ptr_add_toInt hd hov
      rw [← hr] at htoInt
      have hwrap : Concrete.wrap64 d = d := by
        unfold Concrete.wrap64
        dsimp only
        split <;> omega
      rw [hwrap] at htoInt
      exact htoInt.symm
    · cases hdi

private theorem c_matInit_filled {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {n : Nat} {e : Ty} {v : Val} {rest : List Val} {vs : Array Val} {pm : Concrete.Priv}
    (hname : matInitOf name = some true) (hrty : L.resolve rty = .vec n e)
    (hvs : vs.toList = v :: rest) (hm : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm =
      .ok (some (.vec (Array.replicate n v)), pm) := by
  simp only [Concrete.ops, hm, bind, Except.bind]
  unfold matInitOf at hname
  split at hname
  · rename_i fam r heq
    split at hname
    · rename_i hsw
      dsimp only at hname
      split at hname
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hop⟩ := hcond
        have hget0 : vs[0]? = some v := by rw [← Array.getElem?_toList, hvs]; rfl
        simp only [AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte, hop, Concrete.matrix, hrty, hget0,
          bind, Except.bind, pure, Except.pure]
        rfl
      · split at hname <;> cases hname
    · cases hname
  · cases hname

private theorem c_matInit_diag {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {n : Nat} {e : Ty} {k : FKind} {v : Val} {rest : List Val} {vs : Array Val} {pm : Concrete.Priv}
    (hname : matInitOf name = some false)
    (hrty : L.resolve rty = .vec n e) (he : L.resolve e = .float k)
    (hvs : vs.toList = v :: rest) (hm : vs.mapM pm.val = .ok vs) :
    (Concrete.ops L ftz).call ctx name rty vs pm =
      .ok (some (.vec (#[if (Group.fragCoords (ctx.tidx % ctx.simdWidth)).1 == (Group.fragCoords (ctx.tidx % ctx.simdWidth)).2 then v else .flt k 0,
          if (Group.fragCoords (ctx.tidx % ctx.simdWidth)).1 == (Group.fragCoords (ctx.tidx % ctx.simdWidth)).2 + 1 then v else .flt k 0] ++
        Array.replicate (n - 2) (.flt k 0))), pm) := by
  simp only [Concrete.ops, hm, bind, Except.bind]
  unfold matInitOf at hname
  split at hname
  · rename_i fam r heq
    split at hname
    · rename_i hsw
      dsimp only at hname
      split at hname
      · cases hname
      · split at hname
        · rename_i hcond
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          have hget0 : vs[0]? = some v := by rw [← Array.getElem?_toList, hvs]; rfl
          rcases hcond with ⟨rfl, hop⟩ | ⟨rfl, hop⟩
          · simp only [AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte, hop, Concrete.matrix, hrty, he, hget0,
              bind, Except.bind, pure, Except.pure]
            rfl
          · simp only [AIRLean.Sem.Concrete.call, heq, hsw, ↓reduceIte, hop, Concrete.matrix, hrty, he, hget0,
              bind, Except.bind, pure, Except.pure]
            rfl
        · cases hname
    · cases hname
  · cases hname

include hc in
theorem sim_ext {s : STh} {t : Thread} (ht : ThOK e.V s t pm)
    (hlane : t.ctx.tidx % Group.SIMD = s.lane ∧ t.ctx.simdWidth = Group.SIMD)
    {name : String} {rty : Ty}
    {args : Array Opnd} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.ext name rty args, dst, line, note⟩) {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  obtain ⟨hfn, hpc, hr, hall, hrd, hst, hdp, hsteps, hpr⟩ := ht
  simp only at hfn hpc hr hall hrd hst hdp hsteps hpr hlane
  subst hfn hpc hrd hdp
  have haux : ThAux e.V s allocs stack pm := ⟨hall, hst, hpr⟩
  have hci : ((yprog p).fns.getD s.fn default).code.getD s.pc default = ⟨.ext name rty args, dst, line, note⟩ := by
    rw [show (yprog p).fns = p.fns from rfl, ← hc.1, hins]
  unfold step
  simp only [hins]
  refine wp_unless fun _ => ?_
  by_cases hms : isMatStore name = true
  · -- air.simdgroup_matrix_8x8_store
    simp only [hms, ↓reduceIte]
    cases hargs : args.toList with
    | nil => exact wp_unsup
    | cons vOp restOps =>
      refine wp_bind (wp_fetchS e hr vOp fun vFrag hvFrag => ?_)
      cases vFrag with
      | vec ves =>
        cases ves with
        | nil => exact wp_unsup
        | cons e0 ves1 =>
          cases ves1 with
          | nil => exact wp_unsup
          | cons e1 ves2 =>
            refine wp_bind (wp_discard (wp_defined fun he0d => ?_))
            refine wp_bind (wp_discard (wp_defined fun he1d => ?_))
            cases e0 with
            | flt k0 a0 =>
              cases e1 with
              | flt k1 a1 =>
                dsimp only
                refine wp_if_unsup fun hk => ?_
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hk
                obtain ⟨hk_eq, hk_nd⟩ := hk
                subst hk_eq
                refine wp_bind (wp_mapM_fetch e hr restOps fun restVs hrestVs hrestUn => ?_)
                cases restVs with
                | nil => exact wp_unsup
                | cons pSv rest =>
                  cases pSv with
                  | ptr as al off =>
                    dsimp only
                    refine wp_if_unsup fun hptr => ?_
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hptr
                    obtain ⟨⟨has0, has3⟩, hrestNoPtr⟩ := hptr
                    cases hinfo : c.L.info (.float k0) with
                    | error _ => exact wp_unsup
                    | ok ti =>
                      dsimp only
                      refine wp_if_unsup fun htsz => ?_
                      have hti_sz : ti.size = k0.bits / 8 := beq_iff_eq.mp htsz
                      have hcsz : (Concrete.codec c.L c.ftz).size (.float k0) = ti.size := by
                        simp only [Concrete.codec, Concrete.size, hinfo]; rfl
                      have hpos_sz : 0 < ti.size := by rw [hti_sz]; cases k0 <;> simp_all [FKind.bits]
                      have hrest_svs : SVsOK e.V rest ((args.map (fetch regs)).extract 2 (args.map (fetch regs)).size).toList := by
                        have hmap : (args.map (fetch regs)).toList = fetch regs vOp :: restOps.map (fetch regs) := by
                          rw [Array.toList_map, hargs, List.map_cons]
                        have hrestC : restOps.map (fetch regs) =
                            (Val.ptr as ⟨al, (off.val e.V 64).toInt⟩) :: (rest.map (SV.toVal e.V)) := by
                          simpa [List.map_cons, SV.toVal] using svs_vals hrestVs hrestUn
                        have hlen_args : args.size = rest.length + 2 := by
                          have h1 : args.size = restOps.length + 1 := by
                            simpa [Array.length_toList] using congrArg List.length hargs
                          have h2 : restOps.length = rest.length + 1 := by
                            have := congrArg List.length hrestC; simp at this; exact this
                          omega
                        have hex : ((args.map (fetch regs)).extract 2 (args.map (fetch regs)).size).toList =
                            rest.map (SV.toVal e.V) := by
                          rw [Array.toList_extract, hmap, hrestC]
                          simp only [List.extract_eq_drop_take, List.drop_succ_cons, List.drop_zero,
                            Array.size_map, hlen_args, Nat.add_sub_cancel]
                          exact List.take_of_length_le (by simp)
                        rw [hex]
                        rw [hrestC] at hrestVs
                        exact hrestVs.2
                      refine wp_bind (wp_matOffsetsS e hrest_svs fun d0 d1 s1 hle1 hmat => ?_)
                      refine wp_bind (wp_shiftOffS e off d0 fun off0 s2 hle2 hoff0 => ?_)
                      refine wp_bind (wp_shiftOffS e off d1 fun off1 s3 hle3 hoff1 => ?_)
                      refine wp_pure fun g => ?_
                      have hv_vec : ∃ es, fetch regs vOp = .vec es ∧ SVsOK e.V (.flt k0 a0 :: .flt k0 a1 :: ves2) es.toList := by
                        cases hfv : fetch regs vOp with
                        | vec es => rw [hfv] at hvFrag; exact ⟨es, rfl, hvFrag⟩
                        | _ => rw [hfv] at hvFrag; exact hvFrag.elim
                      obtain ⟨es, hfv, hesOK⟩ := hv_vec
                      have e1_ok : (args.map (fetch regs)).any isUnset = false := by
                        rw [← Array.any_toList, Array.toList_map, hargs, List.map_cons, List.any_cons, hfv]
                        obtain ⟨cr1, -, -, -⟩ := svs_clean hrestVs hrestUn
                        simp [isUnset, cr1]
                      have hrest_head : ∃ pC restC, restOps.map (fetch regs) = pC :: restC ∧
                          pC = .ptr as ⟨al, (off.val e.V 64).toInt⟩ := by
                        have hv := svs_vals hrestVs hrestUn
                        simp only [List.map_cons, SV.toVal] at hv
                        exact ⟨_, _, hv, rfl⟩
                      obtain ⟨pC, restC, hrestMap, hpC⟩ := hrest_head
                      have e2_ok : (args.map (fetch regs)).any (yprog p).shared = true := by
                        rw [← Array.any_toList, Array.toList_map, hargs, List.map_cons, hrestMap]
                        simp only [List.any_cons, hpC, Prog.shared, yprog, Bool.true_and]
                        have hne0 : (as != 0) = true := by simp; omega
                        have hne4 : (as != 4) = true := by simp; omega
                        cases c.sharedAlloc al <;> simp [hne0, hne4]
                      have hms_parts : name.startsWith "air.simdgroup_matrix_8x8_store" = true ∧
                          name.startsWith "llvm.lifetime" = false ∧
                          name.startsWith "air.simdgroup_matrix_8x8_load" = false := by
                        unfold isMatStore at hms
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hms
                        exact ⟨hms.1.1, hms.1.2, hms.2⟩
                      have hvs0 : (args.map (fetch regs))[0]? = some (.vec es) := by
                        rw [← Array.getElem?_toList, Array.toList_map, hargs, List.map_cons, hfv]; rfl
                      have hvs1 : (args.map (fetch regs))[1]? = some (.ptr as ⟨al, (off.val e.V 64).toInt⟩) := by
                        rw [← Array.getElem?_toList, Array.toList_map, hargs, List.map_cons, hrestMap, hpC]; rfl
                      have hes_len : 2 ≤ es.size := by
                        have := SVsOK.length hesOK; simp at this; omega
                      have hes0_ok : SVOK e.V (.flt k0 a0) (es.getD 0 default) := by
                        have h0 := SVsOK.getElem hesOK 0 (by simp) (by simp; omega)
                        simp only [Array.getD, show 0 < es.size by omega, ↓reduceDIte]
                        exact h0
                      have hes1_ok : SVOK e.V (.flt k0 a1) (es.getD 1 default) := by
                        have h1 := SVsOK.getElem hesOK 1 (by simp) (by simp; omega)
                        simp only [Array.getD, show 1 < es.size by omega, ↓reduceDIte]
                        exact h1
                      have hleaf : es[0]? >>= Group.leafTy = some (.float k0) := by
                        have h0 := SVsOK.getElem hesOK 0 (by simp) (by simp; omega)
                        simp only [List.getElem_cons_zero, Array.getElem_toList, SVOK] at h0
                        rw [Array.getElem?_eq_getElem (by omega : 0 < es.size), h0]
                        rfl
                      show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
                      unfold Eval.step
                      simp only [hci, e1_ok, e2_ok, Bool.false_eq_true, ite_false]
                      have hys : (yprog p).yieldShared = true := rfl
                      simp only [hys, Bool.true_and, ite_true]
                      refine ⟨⟨k0, rfl, hk_nd⟩, _, name, rty, args.map (fetch regs), line, as, al,
                        off0, off1, d0, d1, es, rfl, hms_parts.2.1, hms_parts.2.2, hms_parts.1,
                        hvs0, hleaf, hes0_ok, hes1_ok, rfl, rfl, has0, has3, by omega,
                        ⟨(off.val e.V 64).toInt, hvs1, by rw [hlane.1, hcsz]; exact hmat,
                          hoff0 (g.mono hle3), hoff1 g⟩,
                        ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
                  | _ => exact wp_unsup
              | _ => exact wp_unsup
            | _ => exact wp_unsup
      | _ => exact wp_unsup
  have hmsf : isMatStore name = false := Bool.eq_false_iff.mpr hms
  simp only [hmsf, Bool.false_eq_true, ↓reduceIte]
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
  by_cases hml : isMatLoad name = true
  · -- air.simdgroup_matrix_8x8_load
    simp only [hml, ↓reduceIte]
    cases rty with
    | vec n ety =>
      cases ety with
      | float k =>
        cases svs with
        | nil => exact wp_unsup
        | cons pSv rest =>
          cases pSv with
          | ptr as al off =>
            dsimp only
            refine wp_if_unsup fun hcond => ?_
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
            obtain ⟨⟨⟨⟨hn2, hk_nd⟩, has0⟩, has3⟩, hrestNoPtr⟩ := hcond
            cases hinfo : c.L.info (.float k) with
            | error _ => exact wp_unsup
            | ok ti =>
              dsimp only
              refine wp_if_unsup fun htsz => ?_
              have hti_sz : ti.size = k.bits / 8 := beq_iff_eq.mp htsz
              have hcsz : (Concrete.codec c.L c.ftz).size (.float k) = ti.size := by
                simp only [Concrete.codec, Concrete.size, hinfo]; rfl
              have hpos_sz : 0 < ti.size := by rw [hti_sz]; cases k <;> simp_all [FKind.bits]
              have hrest_svs : SVsOK e.V rest ((args.map (fetch regs)).extract 1 (args.map (fetch regs)).size).toList := by
                have hA_list : args.toList.map (fetch regs) =
                    (Val.ptr as ⟨al, (off.val e.V 64).toInt⟩) :: rest.map (SV.toVal e.V) := by
                  simpa [List.map_cons, SV.toVal] using svs_vals hsvs hun
                rw [hA, Array.toList_extract]
                simp only [List.toList_toArray, List.map_cons, List.extract_eq_drop_take, List.drop_succ_cons,
                  List.drop_zero, List.size_toArray, List.length_cons,
                  Nat.sub_add_cancel (by omega : 1 ≤ rest.length + 1)]
                rw [List.take_of_length_le (by simp)]
                rw [hA_list] at hsvs
                exact hsvs.2
              refine wp_bind (wp_matOffsetsS e hrest_svs fun d0 d1 s1 hle1 hmat => ?_)
              refine wp_bind (wp_shiftOffS e off d0 fun off0 s2 hle2 hoff0 => ?_)
              refine wp_bind (wp_shiftOffS e off d1 fun off1 s3 hle3 hoff1 => ?_)
              refine wp_pure fun g => ?_
              have e2_ok : (args.map (fetch regs)).any (yprog p).shared = true := by
                rw [hA, ← Array.any_toList]
                simp only [List.toList_toArray, List.map_cons, List.any_cons, SV.toVal, Prog.shared, yprog, Bool.true_and]
                have hne0 : (as != 0) = true := by simp; omega
                have hne4 : (as != 4) = true := by simp; omega
                cases c.sharedAlloc al <;> simp [hne0, hne4]
              have hml_parts : name.startsWith "air.simdgroup_matrix_8x8_load" = true ∧
                  name.startsWith "llvm.lifetime" = false := by
                unfold isMatLoad at hml
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hml
                exact hml
              have hvs0 : (args.map (fetch regs))[0]? = some (.ptr as ⟨al, (off.val e.V 64).toInt⟩) := by
                rw [hA, ← Array.getElem?_toList]; simp [SV.toVal]
              show StepSim e.V c pm _ (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook _ pm ())
              unfold Eval.step
              simp only [hci, e1, e2_ok, Bool.false_eq_true, ite_false]
              have hys : (yprog p).yieldShared = true := rfl
              simp only [hys, Bool.true_and, ite_true]
              refine ⟨hn2, ⟨k, rfl, hk_nd⟩, _, name, .vec n (.float k), args.map (fetch regs), line,
                as, al, off0, off1, d0, d1, rfl, hml_parts.2, hml_parts.1, rfl, rfl, rfl,
                has0, has3, by omega,
                ⟨(off.val e.V 64).toInt, hvs0, by rw [hlane.1, hcsz]; exact hmat,
                  hoff0 (g.mono hle3), hoff1 g⟩,
                ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩, rfl⟩
          | _ => exact wp_unsup
      | _ => exact wp_unsup
    | _ => exact wp_unsup
  have hmlf : isMatLoad name = false := Bool.eq_false_iff.mpr hml
  simp only [hmlf, Bool.false_eq_true, ↓reduceIte]
  cases hmi : matInitOf name with
  | some isFilled =>
    dsimp only
    refine wp_if_unsup fun hn => ?_
    have hn' : svs.all notPtr = true := hn
    have hpm : (args.map (fetch regs)).mapM pm.val = .ok (args.map (fetch regs)) := by
      rw [hA, Array.mapM_eq_mapM_toList, mapM_val_self pm e.V hn']; rfl
    cases isFilled with
    | true =>
      cases hrty : c.L.resolve rty with
      | vec n ety =>
        cases svs with
        | nil => exact wp_unsup
        | cons sv0 rest =>
          have hvs_cons : (args.map (fetch regs)).toList = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
            rw [hA]; rfl
          have hsv0 : SVOK e.V sv0 (SV.toVal e.V sv0) := by
            have h1 : args.toList.map (fetch regs) = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
              simpa [Array.toList_map] using hvs_cons
            rw [h1] at hsvs
            exact hsvs.1
          refine wp_pure fun _ => ?_
          rw [hconc hn', c_matInit_filled hmi hrty hvs_cons hpm]
          have hvecOK : SVOK e.V (.vec (List.replicate n sv0)) (.vec (Array.replicate n (SV.toVal e.V sv0))) := by
            simp only [SVOK, Array.toList_replicate]
            clear hconc hpm hvs_cons hmi hrty hn'
            induction n with
            | zero => trivial
            | succ k ih => exact ⟨hsv0, ih⟩
          exact sim_put hr hsteps haux hvecOK _ _ _ _ _
      | _ => exact wp_unsup
    | false =>
      cases hrty : c.L.resolve rty with
      | vec n ety =>
        cases svs with
        | nil => exact wp_unsup
        | cons sv0 rest =>
          have hvs_cons : (args.map (fetch regs)).toList = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
            rw [hA]; rfl
          have hsv0 : SVOK e.V sv0 (SV.toVal e.V sv0) := by
            have h1 : args.toList.map (fetch regs) = SV.toVal e.V sv0 :: rest.map (SV.toVal e.V) := by
              simpa [Array.toList_map] using hvs_cons
            rw [h1] at hsvs
            exact hsvs.1
          dsimp only
          cases he : c.L.resolve ety with
          | float k =>
            refine wp_pure fun _ => ?_
            rw [hconc hn', c_matInit_diag hmi hrty he hvs_cons hpm]
            have hlane_eq : ctx.tidx % ctx.simdWidth = s.lane := by rw [hlane.2, hlane.1]
            rw [hlane_eq]
            have hzOK : SVOK e.V (.flt k (.imm 0)) (.flt k 0) := by simp [SVOK, Int.u64, Arg.val]
            have hrepOK : SVsOK e.V (List.replicate (n - 2) (.flt k (.imm 0)))
                (List.replicate (n - 2) (.flt k 0)) := by
              clear hconc hpm hvs_cons hmi hrty he hlane_eq hn'
              induction (n - 2) with
              | zero => trivial
              | succ m ih => exact ⟨hzOK, ih⟩
            have hvecOK : SVOK e.V
                (.vec ([if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 then sv0 else .flt k (.imm 0),
                        if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 + 1 then sv0 else .flt k (.imm 0)] ++
                       List.replicate (n - 2) (.flt k (.imm 0))))
                (.vec (#[if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 then SV.toVal e.V sv0 else .flt k 0,
                         if (Group.fragCoords s.lane).1 == (Group.fragCoords s.lane).2 + 1 then SV.toVal e.V sv0 else .flt k 0] ++
                       Array.replicate (n - 2) (.flt k 0))) := by
              simp only [SVOK, Array.toList_append, Array.toList_replicate, List.cons_append, List.nil_append]
              refine ⟨?_, ?_, hrepOK⟩
              · split
                · exact hsv0
                · exact hzOK
              · split
                · exact hsv0
                · exact hzOK
            exact sim_put hr hsteps haux hvecOK _ _ _ _ _
          | _ => exact wp_unsup
      | _ => exact wp_unsup
  | none =>
  dsimp only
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
            | ptr => simp [notPtr, SV.hasPtr] at hl
            | int => rfl
            | flt => rfl
            | vec => rfl
            | agg => rfl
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
            | ptr => simp [notPtr, SV.hasPtr] at hl
            | int => rfl
            | flt => rfl
            | vec => rfl
            | agg => rfl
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
  refine wp_if_unsup fun hn => ?_
  have hn' : svs.all notPtr = true := hn
  refine wp_bind (wp_extPure (ctx := ctx) e pm hn' fun sv s1 h1 v1 => wp_pure fun g => ?_)
  obtain ⟨v', hcall, hsv⟩ := v1 g
  rw [hconc hn', hA, hcall]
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
              s.allocs.foldl (fun sp al => sp.setLive al false) s.priv, s.lane⟩)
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

private theorem iteSV_sle (e : SEnv) (c : Arg) :
    ∀ (sa sb : SV) {s : SS}, Wp (iteSV c sa sb) s (fun _ s' => SLe s s')
  | .int w y, .int w' z, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => wp_bind (wp_ite e fun _ _ h1 _ => wp_pure h1)
  | .flt kf y, .flt kf' z, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => wp_bind (wp_ite e fun _ _ h1 _ => wp_pure h1)
  | .ptr as al y, .ptr as' al' z, s => by
    unfold iteSV
    split
    · exact wp_bind (wp_ite e fun _ _ h1 _ => wp_pure h1)
    · split
      · exact wp_pure (SLe.refl s)
      · exact wp_unsup
  | .vec xs, .vec ys, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => ?_
    have hlist : ∀ (l1 l2 : List SV) (_ : sizeOf l1 ≤ sizeOf xs) {s0 : SS} {Q0 : List SV → SS → Prop},
        (∀ rs s1, SLe s0 s1 → Q0 rs s1) →
        Wp (iteSV.iteSVList c l1 l2) s0 Q0 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 _ s0 Q0 k0
        cases l2 with
        | nil => exact wp_pure (k0 [] s0 (SLe.refl s0))
        | cons _ _ => exact wp_unsup
      | cons a l1 ih =>
        intro l2 hle s0 Q0 k0
        cases l2 with
        | nil => exact wp_unsup
        | cons b l2 =>
          simp only [iteSV.iteSVList]
          exact wp_bind (wp_mono (iteSV_sle e c a b) fun x s1 hs1 _ =>
            wp_bind (ih l2 (by simp at hle ⊢; omega) fun xs' s2 hs2 => wp_pure (k0 (x :: xs') s2 (hs1.trans hs2))))
    exact wp_bind (hlist xs ys (Nat.le_refl _) fun _ s1 h1 => wp_pure h1)
  | .agg xs, .agg ys, s => by
    unfold iteSV
    refine wp_if_unsup fun _ => ?_
    have hlist : ∀ (l1 l2 : List SV) (_ : sizeOf l1 ≤ sizeOf xs) {s0 : SS} {Q0 : List SV → SS → Prop},
        (∀ rs s1, SLe s0 s1 → Q0 rs s1) →
        Wp (iteSV.iteSVList c l1 l2) s0 Q0 := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 _ s0 Q0 k0
        cases l2 with
        | nil => exact wp_pure (k0 [] s0 (SLe.refl s0))
        | cons _ _ => exact wp_unsup
      | cons a l1 ih =>
        intro l2 hle s0 Q0 k0
        cases l2 with
        | nil => exact wp_unsup
        | cons b l2 =>
          simp only [iteSV.iteSVList]
          exact wp_bind (wp_mono (iteSV_sle e c a b) fun x s1 hs1 _ =>
            wp_bind (ih l2 (by simp at hle ⊢; omega) fun xs' s2 hs2 => wp_pure (k0 (x :: xs') s2 (hs1.trans hs2))))
    exact wp_bind (hlist xs ys (Nat.le_refl _) fun _ s1 h1 => wp_pure h1)
  | .int _ _, .flt _ _, _ | .int _ _, .ptr _ _ _, _ | .int _ _, .vec _, _ | .int _ _, .agg _, _ | .int _ _, .unset, _
  | .flt _ _, .int _ _, _ | .flt _ _, .ptr _ _ _, _ | .flt _ _, .vec _, _ | .flt _ _, .agg _, _ | .flt _ _, .unset, _
  | .ptr _ _ _, .int _ _, _ | .ptr _ _ _, .flt _ _, _ | .ptr _ _ _, .vec _, _ | .ptr _ _ _, .agg _, _ | .ptr _ _ _, .unset, _
  | .vec _, .int _ _, _ | .vec _, .flt _ _, _ | .vec _, .ptr _ _ _, _ | .vec _, .agg _, _ | .vec _, .unset, _
  | .agg _, .int _ _, _ | .agg _, .flt _ _, _ | .agg _, .ptr _ _ _, _ | .agg _, .vec _, _ | .agg _, .unset, _
  | .unset, _, _ => by unfold iteSV; exact wp_unsup
termination_by sa _ => sizeOf sa
decreasing_by
  all_goals simp at hle ⊢; omega

private theorem wp_iteSV_g (c : Arg) (sa sb : SV) {va vb : Val} {s : SS} {Q : SV → SS → Prop}
    (ha : Good e s → SVOK e.V sa va) (hb : Good e s → SVOK e.V sb vb)
    (k : ∀ r s', SLe s s' → (Good e s' → SVOK e.V r (bif (c.val e.V 1).getLsbD 0 then va else vb)) → Q r s') :
    Wp (iteSV c sa sb) s Q := by
  by_cases hg : Good e s
  · exact wp_iteSV e c sa sb (ha hg) (hb hg) k
  · intro r s' hrun
    have hle : SLe s s' := (iteSV_sle e c sa sb r s' hrun).1
    exact ⟨hle, k r s' hle fun g' => absurd (g'.mono hle) hg⟩

private theorem u64_toNat_val {V : Nat → PBV} {w : Nat} (hw : w ≤ 64) (a : Arg) :
    (u64 (a.val V w)).toNat = (a.val V w).toNat := by
  have hlt : (a.val V w).toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hw)
  simp [Int.u64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

include hc in
theorem sim_extractelement {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v idx : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.extractelement v idx pz, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr v fun sv hvv => ?_)
  refine wp_bind (wp_fetch e hr idx fun si hui hiv => ?_)
  match sv, si with
  | .vec es, .int w ia =>
    cases hcv : fetch regs v with
    | vec ces =>
      rw [hcv] at hvv
      have hces_len : es.length = ces.size := by simpa using hvv.length
      have hci' : fetch regs idx = .int w (u64 (ia.val e.V w)) := hiv
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨h0, hw⟩, hpos⟩ := hok
      have hidx_nat : Eval.indexOf (.int w (u64 (ia.val e.V w))) = some (ia.val e.V w).toNat := by
        simp [Eval.indexOf, u64_toNat_val hw]
      have hud : hasUndef (.int w (u64 (ia.val e.V w))) = false := rfl
      cases hia : ia with
      | imm k =>
        rw [hia] at hci' hidx_nat hud
        by_cases hk : k < es.length ∧ k < 2 ^ w
        · simp only [hk.1, hk.2, decide_true, Bool.and_self, ↓reduceIte]
          refine wp_pure fun _ => ?_
          have hval : ((Arg.imm k).val e.V w).toNat = k := by
            simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
          unfold Eval.step
          simp only [hci, hcv, hci', hidx_nat, hval, hud]
          have hget : ces.getD k pz = ces[k]'(by omega) := by
            simp [Array.getD, show k < ces.size by omega]
          rw [hget]
          have hok_k : SVOK e.V es[k]! (ces[k]'(by omega)) := by
            rw [getElem!_pos es k hk.1]
            have h1 := SVsOK.getElem hvv k hk.1 (by simp [hces_len]; omega)
            simpa using h1
          exact sim_put hr hsteps haux hok_k _ _ _ _ _
        · have hkf : (decide (k < es.length) && decide (k < 2 ^ w)) = false := by
            by_cases h1 : k < es.length
            · by_cases h2 : k < 2 ^ w
              · exact absurd ⟨h1, h2⟩ hk
              · simp [h1, h2]
            · simp [h1]
          simp only [hkf, Bool.false_eq_true, ↓reduceIte]
          refine wp_bind (wp_oblige e fun s1 h1 ho1 => wp_pure fun g => ?_)
          have hbot := ho1 g; simp [holds, Arg.val] at hbot
      | node id =>
        simp only []
        rw [← hia]
        refine wp_bind (wp_discard (wp_defined fun _ => ?_))
        let n := min es.length (2 ^ w)
        have hn_pos : 0 < n := Nat.lt_min.mpr ⟨hpos, Nat.two_pow_pos w⟩
        have hn_es : n ≤ es.length := Nat.min_le_left _ _
        have hn_pow : n ≤ 2 ^ w := Nat.min_le_right _ _
        have hfold_aux : ∀ (m : Nat) (hm : m ≤ n - 1) (acc : SV) {s0 : SS} {Q0 : SV → SS → Prop},
            (Good e s0 → (ia.val e.V w).toNat < n ∧
              SVOK e.V acc ces[n - 1]!) →
            (∀ r s', SLe s0 s' → (Good e s' →
              SVOK e.V r (if n - 1 - m ≤ (ia.val e.V w).toNat then ces[(ia.val e.V w).toNat]! else ces[n - 1]!)) → Q0 r s') →
            Wp ((List.range m).foldlM (fun acc j => do
              let k := n - 2 - j
              iteSV (← eqN w ia (.imm k)) es[k]! acc) acc) s0 Q0 := by
          intro m
          induction m with
          | zero =>
            intro hm acc s0 Q0 hacc k0
            simp only [List.range_zero, List.foldlM_nil]
            refine wp_pure (k0 acc s0 (SLe.refl s0) fun g => ?_)
            obtain ⟨hlt, hok0⟩ := hacc g
            by_cases hge : n - 1 - 0 ≤ (ia.val e.V w).toNat
            · have heq : (ia.val e.V w).toNat = n - 1 := by omega
              simp only [hge, ↓reduceIte]; rw [heq]; exact hok0
            · simp only [hge, ↓reduceIte]; exact hok0
          | succ m ih =>
            intro hm acc s0 Q0 hacc k0
            rw [List.range_succ, List.foldlM_append]
            refine wp_bind (ih (by omega) acc hacc fun r1 s1 h1 hr1 => ?_)
            simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
            let kv := n - 2 - m
            have hkv_lt : kv < es.length := by omega
            have hkv_pow : kv < 2 ^ w := by omega
            have hkv_ok : SVOK e.V es[kv]! ces[kv]! := by
              rw [getElem!_pos es kv hkv_lt, getElem!_pos ces kv (by omega)]
              have h1' := SVsOK.getElem hvv kv hkv_lt (by simp [hces_len]; omega)
              simpa using h1'
            refine wp_bind (wp_eqN e fun eqc s2 h2 veq => ?_)
            refine wp_iteSV_g e eqc es[kv]! r1
              (va := ces[kv]!)
              (vb := if n - 1 - m ≤ (ia.val e.V w).toNat then ces[(ia.val e.V w).toNat]! else ces[n - 1]!)
              (fun _ => hkv_ok) (fun g2 => hr1 (g2.mono h2)) fun r2 s3 h3 hr2 =>
              k0 r2 s3 (h1.trans (h2.trans h3)) fun g => ?_
            have hr2' := hr2 g
            have veq' := veq (g.mono h3)
            unfold holds at veq'
            have himm : ((Arg.imm kv).val e.V w).toNat = kv := by
              simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkv_pow]
            have heq_iff : (eqc.val e.V 1).getLsbD 0 = true ↔ (ia.val e.V w).toNat = kv := by
              rw [veq']
              constructor
              · intro he
                have := congrArg BitVec.toNat he
                rwa [himm] at this
              · intro he
                apply BitVec.eq_of_toNat_eq
                rw [himm, he]
            by_cases hkeq : (ia.val e.V w).toNat = kv
            · have hct : (eqc.val e.V 1).getLsbD 0 = true := heq_iff.mpr hkeq
              have hge : n - 1 - (m + 1) ≤ (ia.val e.V w).toNat := by omega
              rw [hct] at hr2'
              simp only [cond_true] at hr2'
              simp only [hge, ↓reduceIte]; rw [hkeq]; exact hr2'
            · have hcf : (eqc.val e.V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr (mt heq_iff.mp hkeq)
              rw [hcf] at hr2'
              simp only [cond_false] at hr2'
              by_cases hge : n - 1 - (m + 1) ≤ (ia.val e.V w).toNat
              · have hge' : n - 1 - m ≤ (ia.val e.V w).toNat := by omega
                simp only [hge', ↓reduceIte] at hr2'
                simp only [hge, ↓reduceIte]; exact hr2'
              · have hge' : ¬ (n - 1 - m ≤ (ia.val e.V w).toNat) := by omega
                simp only [hge', ↓reduceIte] at hr2'
                simp only [hge, ↓reduceIte]; exact hr2'
        have hfinish : ∀ {s0 : SS} (hlt : Good e s0 → (ia.val e.V w).toNat < n),
            Wp (do
              let r ← (List.range (n - 1)).foldlM (fun acc j => do
                let k := n - 2 - j
                iteSV (← eqN w ia (.imm k)) es[k]! acc) es[n - 1]!
              pure (SOut.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst r, steps := s.steps + 1 }))
              s0 (Post (c := c) (p := p) e pm ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
          intro s0 hlt
          have hlast_ok : SVOK e.V es[n - 1]! ces[n - 1]! := by
            rw [getElem!_pos es (n - 1) (by omega), getElem!_pos ces (n - 1) (by omega)]
            have h1' := SVsOK.getElem hvv (n - 1) (by omega) (by simp [hces_len]; omega)
            simpa using h1'
          refine wp_bind (hfold_aux (n - 1) (Nat.le_refl _) es[n - 1]! (fun g0 => ⟨hlt g0, hlast_ok⟩)
            fun r s' hle hr' => wp_pure fun g => ?_)
          have hlt' : (ia.val e.V w).toNat < n := hlt (g.mono hle)
          have hok_r : SVOK e.V r ces[(ia.val e.V w).toNat]! := by
            have := hr' g
            simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at this
            exact this
          unfold Eval.step
          simp only [hci, hcv, hci', hidx_nat, hud]
          have hget : ces.getD (ia.val e.V w).toNat pz = ces[(ia.val e.V w).toNat]! := by
            rw [getElem!_pos ces (ia.val e.V w).toNat (by omega)]
            simp [Array.getD, show (ia.val e.V w).toNat < ces.size by omega]
          rw [hget]
          exact sim_put hr hsteps haux hok_r _ _ _ _ _
        by_cases hlt_pow : es.length < 2 ^ w
        · simp only [hlt_pow, ↓reduceIte, bind_assoc]
          refine wp_bind (wp_cmp e (by decide) fun c1 s1 h1 vc1 =>
            wp_bind (wp_oblige e fun s2 h2 ho2 => hfinish fun g2 => ?_))
          have hc1 := vc1 (g2.mono h2)
          have hob := ho2 g2
          unfold holds at hob; rw [hc1] at hob
          simp only [Node.sem, setWidth1, BitVec.getLsbD_ofBool, decide_true,
            Bool.true_and, BitVec.ult_eq_decide, Arg.val, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt_pow, decide_eq_true_eq] at hob
          have : n = es.length := Nat.min_eq_left (Nat.le_of_lt hlt_pow)
          rw [this]; exact hob
        · simp only [hlt_pow, ↓reduceIte, pure_bind]
          refine hfinish fun _ => ?_
          have : n = 2 ^ w := Nat.min_eq_right (Nat.le_of_not_lt hlt_pow)
          rw [this]; exact BitVec.isLt _
    | _ => rw [hcv] at hvv; simp [SVOK] at hvv
  | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .vec _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_insertelement {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {v ev idx : Opnd} {pz : Val}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.insertelement v ev idx pz, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr v fun sv hvv => ?_)
  refine wp_bind (wp_fetchS e hr ev fun sev hevv => ?_)
  refine wp_bind (wp_fetch e hr idx fun si hui hiv => ?_)
  match sv, si with
  | .vec es, .int w ia =>
    cases hcv : fetch regs v with
    | vec ces =>
      rw [hcv] at hvv
      have hces_len : es.length = ces.size := by simpa using hvv.length
      have hci' : fetch regs idx = .int w (u64 (ia.val e.V w)) := hiv
      refine wp_if_unsup fun hok => ?_
      simp only [Bool.and_eq_true, okW, decide_eq_true_eq] at hok
      obtain ⟨⟨h0, hw⟩, hpos⟩ := hok
      have hidx_nat : Eval.indexOf (.int w (u64 (ia.val e.V w))) = some (ia.val e.V w).toNat := by
        simp [Eval.indexOf, u64_toNat_val hw]
      have hud : hasUndef (.int w (u64 (ia.val e.V w))) = false := rfl
      cases hia : ia with
      | imm k =>
        rw [hia] at hci' hidx_nat hud
        by_cases hk : k < es.length ∧ k < 2 ^ w
        · simp only [hk.1, hk.2, decide_true, Bool.and_self, ↓reduceIte]
          refine wp_pure fun _ => ?_
          have hval : ((Arg.imm k).val e.V w).toNat = k := by
            simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk.2]
          unfold Eval.step
          simp only [hci, hcv, hci', hidx_nat, hval, hud, show k < ces.size by omega, ↓reduceIte]
          have hvv' : SVsOK e.V es ces.toList := hvv
          have hset : SVOK e.V (.vec (es.set k sev)) (.vec (ces.set! k (fetch regs ev))) := by
            show SVsOK e.V (es.set k sev) (ces.set! k (fetch regs ev)).toList
            have hset_eq : (ces.set! k (fetch regs ev)).toList = ces.toList.set k (fetch regs ev) := by
              simp [Array.set!, Array.toList_setIfInBounds]
            rw [hset_eq]
            exact svsOK_set k hvv' hevv
          exact sim_put hr hsteps haux hset _ _ _ _ _
        · have hkf : (decide (k < es.length) && decide (k < 2 ^ w)) = false := by
            by_cases h1 : k < es.length
            · by_cases h2 : k < 2 ^ w
              · exact absurd ⟨h1, h2⟩ hk
              · simp [h1, h2]
            · simp [h1]
          simp only [hkf, Bool.false_eq_true, ↓reduceIte]
          refine wp_bind (wp_oblige e fun s1 h1 ho1 => wp_pure fun g => ?_)
          have hbot := ho1 g; simp [holds, Arg.val] at hbot
      | node id =>
        simp only []
        rw [← hia]
        refine wp_bind (wp_discard (wp_defined fun _ => ?_))
        refine wp_bind (wp_discard (wp_defined fun _ => ?_))
        have hfinish : ∀ {s0 : SS} (hlt : Good e s0 → (ia.val e.V w).toNat < es.length),
            Wp (do
              let es' ← (List.range es.length).mapM fun j =>
                if j < 2 ^ w then do iteSV (← eqN w ia (.imm j)) sev es[j]!
                else pure es[j]!
              pure (SOut.next { s with pc := s.pc + 1, regs := s.regs.setIfInBounds dst (.vec es'), steps := s.steps + 1 }))
              s0 (Post (c := c) (p := p) e pm ⟨ctx, s.fn, s.pc, regs, allocs, s.rdst, stack, s.depth, steps, notes, pend⟩) := by
          intro s0 hlt
          have hstep : ∀ j s1 (Q1 : SV → SS → Prop),
              (∀ b s2, SLe s1 s2 → (Good e s2 → j < es.length →
                SVOK e.V b (if (ia.val e.V w).toNat = j then fetch regs ev else ces[j]!)) → Q1 b s2) →
              Wp (if j < 2 ^ w then do iteSV (← eqN w ia (.imm j)) sev es[j]! else pure es[j]!) s1 Q1 := by
            intro j s1 Q1 k1
            by_cases hjpow : j < 2 ^ w
            · simp only [hjpow, ↓reduceIte]
              refine wp_bind (wp_eqN e fun eqc s2 h2 veq => ?_)
              by_cases hjlt : j < es.length
              · have hj_ok : SVOK e.V es[j]! ces[j]! := by
                  rw [getElem!_pos es j hjlt, getElem!_pos ces j (by omega)]
                  have h1' := SVsOK.getElem hvv j hjlt (by simp [hces_len]; omega)
                  simpa using h1'
                refine wp_iteSV e eqc sev es[j]! hevv hj_ok fun r s3 h3 hr3 =>
                  k1 r s3 (h2.trans h3) fun g _ => ?_
                have hr3' := hr3 g
                have veq' := veq (g.mono h3)
                unfold holds at veq'
                have himm : ((Arg.imm j).val e.V w).toNat = j := by
                  simp [Arg.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjpow]
                have heq_iff : (eqc.val e.V 1).getLsbD 0 = true ↔ (ia.val e.V w).toNat = j := by
                  rw [veq']
                  constructor
                  · intro he
                    have := congrArg BitVec.toNat he
                    rwa [himm] at this
                  · intro he
                    apply BitVec.eq_of_toNat_eq
                    rw [himm, he]
                by_cases hjeq : (ia.val e.V w).toNat = j
                · rw [heq_iff.mpr hjeq] at hr3'
                  simp only [cond_true] at hr3'
                  simp only [hjeq, ↓reduceIte]; exact hr3'
                · have hcf : (eqc.val e.V 1).getLsbD 0 = false := Bool.eq_false_iff.mpr (mt heq_iff.mp hjeq)
                  rw [hcf] at hr3'
                  simp only [cond_false] at hr3'
                  simp only [hjeq, ↓reduceIte]; exact hr3'
              · intro r s3 hrun
                have hle : SLe s2 s3 := (iteSV_sle e eqc sev es[j]! r s3 hrun).1
                exact ⟨hle, k1 r s3 (h2.trans hle) fun _ hj => absurd hj hjlt⟩
            · simp only [hjpow, ↓reduceIte]
              refine wp_pure (k1 es[j]! s1 (SLe.refl s1) fun _ hjlt => ?_)
              have hne : (ia.val e.V w).toNat ≠ j := by have := BitVec.isLt (ia.val e.V w); omega
              simp only [hne, ↓reduceIte]
              rw [getElem!_pos es j hjlt, getElem!_pos ces j (by omega)]
              have h1' := SVsOK.getElem hvv j hjlt (by simp [hces_len]; omega)
              simpa using h1'
          refine wp_bind (wp_mapM_sm (e := e) hstep (List.range es.length) fun es' s' hle hes' =>
            wp_pure fun g => ?_)
          have hlt' : (ia.val e.V w).toNat < es.length := hlt (g.mono hle)
          obtain ⟨hlen, hall⟩ := hes' g
          have hlen' : es'.length = es.length := by simpa using hlen
          unfold Eval.step
          simp only [hci, hcv, hci', hidx_nat, hud, show (ia.val e.V w).toNat < ces.size by omega, ↓reduceIte]
          have hsv_res : SVOK e.V (.vec es') (.vec (ces.set! (ia.val e.V w).toNat (fetch regs ev))) := by
            show SVsOK e.V es' (ces.set! (ia.val e.V w).toNat (fetch regs ev)).toList
            refine svsOK_of_getElem (by simp [Array.set!, hlen', hces_len]) fun j hj1 hj2 => ?_
            have hjlt : j < es.length := by omega
            have h1 := hall j (by simp [hjlt]) hj1
            simp only [List.getElem_range] at h1
            have h1' := h1 hjlt
            have hget : (ces.set! (ia.val e.V w).toNat (fetch regs ev)).toList[j] =
                if (ia.val e.V w).toNat = j then fetch regs ev else ces[j]! := by
              simp only [Array.set!, Array.toList_setIfInBounds, List.getElem_set]
              by_cases hjeq : (ia.val e.V w).toNat = j
              · simp [hjeq]
              · simp [hjeq, getElem!_pos ces j (by omega)]
            rw [hget]; exact h1'
          exact sim_put hr hsteps haux hsv_res _ _ _ _ _
        by_cases hlt_pow : es.length < 2 ^ w
        · simp only [hlt_pow, ↓reduceIte, bind_assoc]
          refine wp_bind (wp_cmp e (by decide) fun c1 s1 h1 vc1 =>
            wp_bind (wp_oblige e fun s2 h2 ho2 => hfinish fun g2 => ?_))
          have hc1 := vc1 (g2.mono h2)
          have hob := ho2 g2
          unfold holds at hob; rw [hc1] at hob
          simp only [Node.sem, setWidth1, BitVec.getLsbD_ofBool, decide_true,
            Bool.true_and, BitVec.ult_eq_decide, Arg.val, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt_pow, decide_eq_true_eq] at hob
          exact hob
        · simp only [hlt_pow, ↓reduceIte, pure_bind]
          exact hfinish fun _ => by have := BitVec.isLt (ia.val e.V w); omega
    | _ => rw [hcv] at hvv; simp [SVOK] at hvv
  | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .vec _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_shufflevector {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a b : Opnd} {sh : Shuf}
    {ud : Val} {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.shufflevector a b sh ud, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => ?_)
  refine wp_bind (wp_fetchS e hr b fun sb hsb => ?_)
  match sa, sb with
  | .vec as, .vec bs =>
    cases hca : fetch regs a with
    | vec cas =>
      cases hcb : fetch regs b with
      | vec cbs =>
        rw [hca] at hsa; rw [hcb] at hsb
        refine wp_bind (wp_shuffleSV e hsa hsb sh ud fun rs s1 h1 hrs => wp_pure fun g => ?_)
        obtain ⟨v', hsh, hsv⟩ := hrs g
        unfold Eval.step; simp only [hci, hca, hcb, hsh]
        exact sim_put hr hsteps haux hsv _ _ _ _ _
      | _ => rw [hcb] at hsb; simp [SVOK] at hsb
    | _ => rw [hca] at hsa; simp [SVOK] at hsa
  | .vec _, .int _ _ | .vec _, .flt _ _ | .vec _, .ptr _ _ _ | .vec _, .agg _ | .vec _, .unset
  | .int _ _, _ | .flt _ _, _ | .ptr _ _ _, _ | .agg _, _ | .unset, _ => exact wp_unsup

include hc in
theorem sim_extractvalue {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a : Opnd} {idx : List Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.extractvalue a idx, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => ?_)
  refine wp_bind (wp_extractSV e sa idx hsa fun r s1 h1 hr1 => wp_pure fun g => ?_)
  obtain ⟨v', hex, hsv⟩ := hr1 g
  unfold Eval.step; simp only [hci, hex]
  exact sim_put hr hsteps haux hsv _ _ _ _ _

include hc in
theorem sim_insertvalue {s : STh} {t : Thread} (ht : ThOK e.V s t pm) {a ev : Opnd} {idx : List Nat}
    {dst line : Nat} {note : UInt8}
    (hins : (c.fns.getD s.fn default).code.getD s.pc default = ⟨.insertvalue a ev idx, dst, line, note⟩)
    {ss : SS} :
    Wp (step c s) ss (Post (c := c) (p := p) e pm t) := by
  refine sim_of hc e pm ht hins fun ctx regs allocs stack steps notes pend hr hsteps haux hci => ?_
  unfold step; simp only [hins]
  refine wp_bind (wp_fetchS e hr a fun sa hsa => ?_)
  refine wp_bind (wp_fetchS e hr ev fun sev hsev => ?_)
  refine wp_bind (wp_insertSV e sa idx sev hsa hsev fun r s1 h1 hr1 => wp_pure fun g => ?_)
  obtain ⟨v', hinsv, hsv⟩ := hr1 g
  unfold Eval.step; simp only [hci, hinsv]
  exact sim_put hr hsteps haux hsv _ _ _ _ _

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
    | true =>
      simp only [hins]
      refine wp_bind (wp_discard (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_))
      refine wp_pure fun g => ?_
      obtain ⟨c1, -⟩ := svs_clean hsvs hun
      have e1 : (args.map (fetch regs)).any isUnset = false := by
        rw [← Array.any_toList, Array.toList_map]; exact c1
      unfold Eval.step
      simp only [hci, e1, Bool.false_eq_true, ite_false]
      exact ⟨_, #[], Or.inl ⟨rfl, rfl, rfl, _, rfl⟩,
        ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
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
  | simd name consts =>
    simp only [hins]
    cases hco : GroupEval.collOf name rty consts c.ftz with
    | error _ => exact wp_unsup
    | ok coll =>
      dsimp only
      cases hk : coll.kind with
      | mma rk =>
        dsimp only
        have hmap_mma2 : ∀ (os : List Opnd) (ss0 : SS) (Q : List SV → SS → Prop),
            (∀ svs s1, SLe ss0 s1 → SVsOK e.V svs (os.map (fetch regs)) →
              (os.map (fetch regs)).any isUnset = false → Q svs s1) →
            Wp (os.mapM fun o => do
              let v ← fetchS s.regs o
              match v with
              | .vec (e0 :: e1 :: rest) =>
                discard (defined e0); discard (defined e1)
                pure (.vec (e0 :: e1 :: rest))
              | _ => unsup "simdgroup_matrix operand") ss0 Q := by
          intro os
          induction os with
          | nil =>
            intro ss0 Q hq
            exact wp_pure (hq [] ss0 (SLe.refl _) trivial rfl)
          | cons o rest ih =>
            intro ss0 Q hq
            simp only [List.mapM_cons]
            have hone : ∀ (s0 : SS) (Q1 : SV → SS → Prop),
                (∀ sv s1, SLe s0 s1 → SVOK e.V sv (fetch regs o) → isUnset (fetch regs o) = false → Q1 sv s1) →
                Wp (do
                  let v ← fetchS s.regs o
                  match v with
                  | .vec (e0 :: e1 :: rest) =>
                    discard (defined e0); discard (defined e1)
                    pure (.vec (e0 :: e1 :: rest))
                  | _ => unsup "simdgroup_matrix operand") s0 Q1 := by
              intro s0 Q1 hq1
              refine wp_bind (wp_fetchS e hr o fun v hv => ?_)
              cases v with
              | vec es =>
                cases es with
                | nil => exact wp_unsup
                | cons e0 es1 =>
                  cases es1 with
                  | nil => exact wp_unsup
                  | cons e1 es2 =>
                    refine wp_bind (wp_discard (wp_defined fun _ => ?_))
                    refine wp_bind (wp_discard (wp_defined fun _ => ?_))
                    refine wp_pure (hq1 (.vec (e0 :: e1 :: es2)) _ (SLe.refl _) hv ?_)
                    cases hfo : fetch regs o with
                    | vec _ => rfl
                    | _ => rw [hfo] at hv; exact hv.elim
              | _ => exact wp_unsup
            refine wp_bind (hone ss0 _ fun sv1 s1 hle1 hsv1 hun1 => ?_)
            refine wp_bind (ih s1 _ fun svs s2 hle2 hsvs huns => ?_)
            refine wp_pure (hq (sv1 :: svs) s2 (hle1.trans hle2) ⟨hsv1, hsvs⟩ ?_)
            simp [List.map_cons, List.any_cons, hun1, huns]
        refine wp_bind (hmap_mma2 args.toList ss _ fun svs s1 hle1 hsvs huns => ?_)
        refine wp_pure fun _ => ?_
        have e1 : (args.map (fetch regs)).any isUnset = false := by
          rw [← Array.any_toList, Array.toList_map]; exact huns
        unfold Eval.step
        simp only [hci, e1, Bool.false_eq_true, ite_false]
        refine ⟨_, args.map (fetch regs), Or.inr ⟨name, rty, consts, rfl, hco, ?_, ?_, ?_⟩,
          ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
        · simpa [Array.toList_map] using hsvs
        · intro hv; simp [hv]
        · intro hv; simp [hv]
      | _ =>
        dsimp only
        refine wp_bind (wp_mapM_fetch e hr args.toList fun svs hsvs hun => ?_)
        refine wp_pure fun g => ?_
        obtain ⟨c1, -⟩ := svs_clean hsvs hun
        have e1 : (args.map (fetch regs)).any isUnset = false := by
          rw [← Array.any_toList, Array.toList_map]; exact c1
        unfold Eval.step
        simp only [hci, e1, Bool.false_eq_true, ite_false]
        refine ⟨_, args.map (fetch regs), Or.inr ⟨name, rty, consts, rfl, hco, ?_, ?_, ?_⟩,
          ⟨rfl, rfl, hr, haux.allocs, rfl, haux.stack, rfl, by simp only; omega, haux.priv⟩⟩
        · simpa [Array.toList_map] using hsvs
        · intro hv; simp [hv]
        · intro hv; simp [hv]
  | _ => simp only [hins]; exact wp_unsup

include hc in
/-- One step, instruction by instruction. -/
theorem step_wp {s : STh} {t : Thread} (ht : ThOK e.V s t pm)
    (hlane : t.ctx.tidx % Group.SIMD = s.lane ∧ t.ctx.simdWidth = Group.SIMD) {ss : SS} :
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
  | ext => exact sim_ext hc e pm ht hlane hins
  | sync => exact sim_sync hc e pm ht hins
  | extractelement => exact sim_extractelement hc e pm ht hins
  | insertelement => exact sim_insertelement hc e pm ht hins
  | shufflevector => exact sim_shufflevector hc e pm ht hins
  | extractvalue => exact sim_extractvalue hc e pm ht hins
  | insertvalue => exact sim_insertvalue hc e pm ht hins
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
    {t : Thread} {pm : Concrete.Priv} (ht : ThOK V s t pm)
    (hlane : t.ctx.tidx % Group.SIMD = s.lane ∧ t.ctx.simdWidth = Group.SIMD) :
    ss.dag.Sub ss'.dag ∧ (∀ x ∈ ss.obls, x ∈ ss'.obls) ∧
    StepSim V c pm o (Eval.step (Concrete.ops c.L c.ftz) (yprog p) GroupEval.noHook t pm ()) := by
  obtain ⟨hle, hq⟩ := step_wp hc ⟨V, m0, mf⟩ pm ht hlane o ss' h
  exact ⟨hle.sub, hle.obl, hq ⟨hV, hob⟩⟩

end AIRLean.Prove
