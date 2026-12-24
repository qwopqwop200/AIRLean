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

theorem any_attach_eq_false {α : Type} (xs : Array α) (p : α → Bool)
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
        · simp only [↓reduceIte]; exact wp_unsup
        · rename_i hne
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i i hi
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
            · simp [Layout.gepRest, hres, hne, hi, hD, bind, Except.bind, pure, Except.pure]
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


theorem ptr_add_toInt {O D : BitVec 64} {Dz : Int} (hd : D = BitVec.ofInt 64 Dz)
    (h : O.signExtend 65 + D.signExtend 65 = (O + D).signExtend 65) :
    (O + D).toInt = O.toInt + Concrete.wrap64 Dz := by
  rw [sadd_exact O D h, wrap64_eq, hd]


end Sim

end AIRLean.Prove
