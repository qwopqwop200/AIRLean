import AIRLean.Symb.SymEval
import AIRLean.Symb.Simp
import AIRLean.Symb.ProofUtil
import AIRLean.Sem.IntVProof
import AIRLean.Sem.Int
import AIRLean.Sem.Mem

/-!
# Auxiliary soundness lemmas for `SymEval`

Register and call-stack simulation (`RegOK`, `RegsOK`, `FrameOK`, `StackOK`), formula extension
and `Good` invariants, bit-vector overflow and bounds-check proofs (`uaddOvf_ok`..`smulOvf_ok`,
`oob66_ok`), symbolic GEP soundness (`GepOK`, `gepOK_concrete`, `sgepDelta_ok`), and private-memory
symbolic overlay soundness (`PrivOK`, `privOK_concrete`).
-/

namespace AIRLean.Symb.SymEval
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Int (u64 ofW)

/-! ## Registers and call stack -/

/-- A 1-bit operand that is true under the node values `V`. -/
def holds (V : Nat → PBV) (c : Arg) : Prop := (c.val V 1).getLsbD 0 = true

/-- A symbolic register and the concrete one, under the node values `V`. -/
def RegOK (V : Nat → PBV) : SV → Val → Prop
  | .conc v, x => x = v
  | .int w a, x => x = .int w (u64 (a.val V w))
  | .flt k, x => ∃ bits, x = .flt k bits
  | .ptr as alloc baseOff off, x => x = .ptr as ⟨alloc, baseOff + (off.val V 64).toInt⟩
  | .vec es, x => ∃ vs : Array Val, x = .vec vs ∧ es.size = vs.size ∧
      ∀ i (h1 : i < es.size) (h2 : i < vs.size), RegOK V es[i] vs[i]
  | .agg es, x => ∃ vs : Array Val, x = .agg vs ∧ es.size = vs.size ∧
      ∀ i (h1 : i < es.size) (h2 : i < vs.size), RegOK V es[i] vs[i]
termination_by sv => sizeOf sv

def RegsOK (V : Nat → PBV) (ss : Array SV) (vs : Array Val) : Prop :=
  ss.size = vs.size ∧ ∀ i (h1 : i < ss.size) (h2 : i < vs.size), RegOK V ss[i] vs[i]

def FrameOK (V : Nat → PBV) (sf : SFrame) (cf : Frame) : Prop :=
  sf.fn = cf.fn ∧ sf.pc = cf.pc ∧ RegsOK V sf.regs cf.regs ∧ sf.allocs = cf.allocs ∧ sf.dst = cf.dst

def StackOK (V : Nat → PBV) : List SFrame → List Frame → Prop
  | [], [] => True
  | sf :: sfs, cf :: cfs => FrameOK V sf cf ∧ StackOK V sfs cfs
  | _, _ => False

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
    simp [RegOK]

theorem RegsOK.fetch {ss : Array SV} {vs : Array Val} (h : RegsOK V ss vs) (o : Opnd) :
    RegOK V (sfetch ss o) (Eval.fetch vs o) := by
  cases o with
  | reg i => exact h.getD i
  | const v => simp [sfetch, Eval.fetch, RegOK]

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
  | flt k => simp only [RegOK] at h; obtain ⟨_, rfl⟩ := h; simp [SV.unset, isUnset]
  | ptr as alloc baseOff off => simp [RegOK] at h; simp [h, SV.unset, isUnset]
  | vec es => simp only [RegOK] at h; obtain ⟨vs, rfl, _, _⟩ := h; simp [SV.unset, isUnset]
  | agg es => simp only [RegOK] at h; obtain ⟨vs, rfl, _, _⟩ := h; simp [SV.unset, isUnset]

private theorem attach_any_iff {α : Type} (xs : Array α) (p : α → Bool) :
    (xs.attach.any fun ⟨e, _⟩ => p e) = true ↔ ∃ i, ∃ h : i < xs.size, p xs[i] = true := by
  rw [Array.any_eq_true]
  simp only [Array.size_attach, Array.getElem_attach]

private theorem attach_any_congr {α β : Type} {xs : Array α} {ys : Array β}
    {p : α → Bool} {q : β → Bool} (hsz : xs.size = ys.size)
    (h : ∀ i (h1 : i < xs.size) (h2 : i < ys.size), p xs[i] = q ys[i]) :
    (xs.attach.any fun ⟨e, _⟩ => p e) = (ys.attach.any fun ⟨e, _⟩ => q e) := by
  rw [Bool.eq_iff_iff, attach_any_iff, attach_any_iff]
  exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, hsz ▸ hi, h i hi (hsz ▸ hi) ▸ hp⟩,
         fun ⟨i, hi, hq⟩ => ⟨i, hsz.symm ▸ hi, (h i (hsz.symm ▸ hi) hi).symm ▸ hq⟩⟩

theorem RegOK.poisoned {sv : SV} {v : Val} (h : RegOK V sv v) : sv.poisoned = poisoned v := by
  match sv with
  | .conc _ | .int _ _ | .ptr _ _ _ _ => simp [RegOK] at h; simp [h, SV.poisoned, SymEval.poisoned]
  | .flt _ => simp only [RegOK] at h; obtain ⟨_, rfl⟩ := h; simp [SV.poisoned, SymEval.poisoned]
  | .vec es =>
    simp only [RegOK] at h; obtain ⟨vs, rfl, hsz, hall⟩ := h
    simp only [SV.poisoned, SymEval.poisoned]
    exact attach_any_congr hsz fun i h1 h2 => RegOK.poisoned (hall i h1 h2)
  | .agg es =>
    simp only [RegOK] at h; obtain ⟨vs, rfl, hsz, hall⟩ := h
    simp only [SV.poisoned, SymEval.poisoned]
    exact attach_any_congr hsz fun i h1 h2 => RegOK.poisoned (hall i h1 h2)
termination_by sizeOf sv

theorem RegOK.valHasUndef {sv : SV} {v : Val} (h : RegOK V sv v) : sv.hasUndef = valHasUndef v := by
  match sv with
  | .conc _ | .int _ _ | .ptr _ _ _ _ => simp [RegOK] at h; simp [h, SV.hasUndef, SymEval.valHasUndef]
  | .flt _ => simp only [RegOK] at h; obtain ⟨_, rfl⟩ := h; simp [SV.hasUndef, SymEval.valHasUndef]
  | .vec es =>
    simp only [RegOK] at h; obtain ⟨vs, rfl, hsz, hall⟩ := h
    simp only [SV.hasUndef, SymEval.valHasUndef]
    exact attach_any_congr hsz fun i h1 h2 => RegOK.valHasUndef (hall i h1 h2)
  | .agg es =>
    simp only [RegOK] at h; obtain ⟨vs, rfl, hsz, hall⟩ := h
    simp only [SV.hasUndef, SymEval.valHasUndef]
    exact attach_any_congr hsz fun i h1 h2 => RegOK.valHasUndef (hall i h1 h2)
termination_by sizeOf sv

private theorem elem_false_of_attach_any {α : Type} {es : Array α} {p : α → Bool}
    (h : (es.attach.any fun ⟨e, _⟩ => p e) = false) {i : Nat} (hi : i < es.size) :
    p es[i] = false := by
  cases hp : p es[i]
  · rfl
  · exfalso; rw [(attach_any_iff es p).mpr ⟨i, hi, hp⟩] at h; cases h

private theorem attach_any_false {α : Type} {es : Array α} {p : α → Bool}
    (h : ∀ i (hi : i < es.size), p es[i] = false) :
    (es.attach.any fun ⟨e, _⟩ => p e) = false := by
  rw [Bool.eq_false_iff]; intro ha; rw [attach_any_iff] at ha
  obtain ⟨i, hi, hp⟩ := ha; rw [h i hi] at hp; cases hp

theorem valHasUndef_eq_eval_rec : ∀ v : Val, Eval.hasUndefRec v = valHasUndef v := by
  intro v; match v with
  | .vec es =>
    simp only [Eval.hasUndefRec, valHasUndef]
    exact attach_any_congr rfl fun i hi _ => valHasUndef_eq_eval_rec es[i]
  | .agg es =>
    simp only [Eval.hasUndefRec, valHasUndef]
    exact attach_any_congr rfl fun i hi _ => valHasUndef_eq_eval_rec es[i]
  | .undef _ | .int .. | .wide .. | .flt .. | .ptr .. | .poison .. =>
    simp [Eval.hasUndefRec, valHasUndef]
termination_by v => sizeOf v

theorem hasUndef_false_of_valHasUndef {v : Val} (h : valHasUndef v = false) :
    Eval.hasUndef v = false := by
  cases v with
  | undef _ => simp [valHasUndef] at h
  | vec es =>
    simp only [valHasUndef] at h
    rw [Eval.hasUndef, Bool.eq_false_iff]; intro ha; rw [Array.any_eq_true] at ha
    obtain ⟨i, hi, hui⟩ := ha
    have h0 := elem_false_of_attach_any h hi
    generalize es[i] = w at hui h0; cases w <;> simp [valHasUndef] at hui h0
  | agg es => simp only [Eval.hasUndef, valHasUndef_eq_eval_rec, h]
  | int _ _ | wide _ _ _ | flt _ _ | ptr _ _ | poison _ => rfl

theorem RegOK.hasUndef_false {sv : SV} {v : Val} (h : RegOK V sv v) (hu : sv.hasUndef = false) :
    Eval.hasUndef v = false :=
  hasUndef_false_of_valHasUndef (h.valHasUndef ▸ hu)

theorem hasPoisonOrUndefRec_false {v : Val} (hu : valHasUndef v = false) (hp : poisoned v = false) :
    Eval.hasPoisonOrUndefRec v = false := by
  match v with
  | .undef _ => simp [valHasUndef] at hu
  | .poison _ => simp [poisoned] at hp
  | .vec es | .agg es =>
    simp only [valHasUndef] at hu; simp only [poisoned] at hp; simp only [Eval.hasPoisonOrUndefRec]
    exact attach_any_false fun i hi =>
      hasPoisonOrUndefRec_false (elem_false_of_attach_any hu hi) (elem_false_of_attach_any hp hi)
  | .int .. | .wide .. | .flt .. | .ptr .. => simp [Eval.hasPoisonOrUndefRec]
termination_by sizeOf v

theorem hasPoisonOrUndef_false {v : Val} (hu : valHasUndef v = false) (hp : poisoned v = false) :
    Eval.hasPoisonOrUndef v = false := by
  cases v with
  | undef _ => simp [valHasUndef] at hu
  | poison _ => simp [poisoned] at hp
  | vec es =>
    simp only [valHasUndef] at hu; simp only [poisoned] at hp
    rw [Eval.hasPoisonOrUndef, Bool.eq_false_iff]; intro ha; rw [Array.any_eq_true] at ha
    obtain ⟨i, hi, hri⟩ := ha
    have hu' := elem_false_of_attach_any hu hi; have hp' := elem_false_of_attach_any hp hi
    generalize es[i] = w at hri hu' hp'; cases w <;> simp [valHasUndef, poisoned] at hri hu' hp'
  | agg es => exact hasPoisonOrUndefRec_false hu hp
  | int _ _ | wide _ _ _ | flt _ _ | ptr _ _ => rfl

private theorem mapM_id_pure {α : Type} (xs : Array α) (f : α → R α)
    (h : ∀ x ∈ xs, f x = pure x) : xs.mapM f = pure xs := by
  have : ∀ l : List α, (∀ x ∈ l, f x = pure x) → l.mapM f = pure l := by
    intro l hl; induction l with
    | nil => rfl
    | cons x l ih => simp only [List.mapM_cons, hl x (by simp), ih (fun y hy => hl y (by simp [hy]))]; rfl
  cases xs with | mk l => rw [List.mapM_toArray, this l (fun x hx => h x (by simpa using hx))]; rfl

private theorem mapM_attach_pure {α : Type} (xs : Array α) (f : { x // x ∈ xs } → R α)
    (h : ∀ p : { x // x ∈ xs }, f p = pure p.1) : xs.attach.mapM f = pure xs := by
  have : ∀ l : List { x // x ∈ xs }, l.mapM f = pure (l.map Subtype.val) := by
    intro l; induction l with | nil => rfl | cons p l ih => simp only [List.mapM_cons, h p, ih, List.map_cons]; rfl
  rw [← xs.attach.toArray_toList, List.mapM_toArray, this]
  simp [Functor.map, Except.map, pure, Except.pure]

theorem freezeValRec_clean {v : Val} (hu : valHasUndef v = false) (hp : poisoned v = false) :
    Eval.freezeValRec v = .ok v := by
  match v with
  | .undef _ => simp [valHasUndef] at hu
  | .poison _ => simp [poisoned] at hp
  | .vec es | .agg es =>
    simp only [valHasUndef] at hu; simp only [poisoned] at hp; simp only [Eval.freezeValRec]
    have hmap : es.attach.mapM (fun ⟨e, _⟩ => Eval.freezeValRec e) = pure es :=
      mapM_attach_pure es _ fun ⟨_, hx⟩ => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
        exact freezeValRec_clean (elem_false_of_attach_any hu hi) (elem_false_of_attach_any hp hi)
    simp [hmap, Functor.map, Except.map, pure, Except.pure]
  | .int .. | .wide .. | .flt .. | .ptr .. => simp [Eval.freezeValRec, pure, Except.pure]
termination_by sizeOf v

theorem freezeVal_clean {v : Val} (hu : valHasUndef v = false) (hp : poisoned v = false) :
    Eval.freezeVal v = .ok v := by
  cases v with
  | undef _ => simp [valHasUndef] at hu
  | poison _ => simp [poisoned] at hp
  | vec es =>
    simp only [valHasUndef] at hu; simp only [poisoned] at hp; simp only [Eval.freezeVal]
    have hmap : ∀ (f : Val → R Val), (∀ x ∈ es, f x = pure x) → (Val.vec <$> es.mapM f) = .ok (.vec es) := by
      intro f hf; rw [mapM_id_pure es f hf]; rfl
    apply hmap
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    have hu' := elem_false_of_attach_any hu hi
    have hp' := elem_false_of_attach_any hp hi
    cases h : es[i] <;> simp [h] at hu' hp' ⊢
    · simp [poisoned] at hp'
    · simp [valHasUndef] at hu'
  | agg es => exact freezeValRec_clean hu hp
  | int _ _ | wide _ _ _ | flt _ _ | ptr _ _ => rfl

theorem u64_ofNat {w : Nat} (x : UInt64) (h : x.toNat < 2 ^ w) :
    u64 (BitVec.ofNat w x.toNat) = x := by
  apply UInt64.toNat_inj.mp
  simp only [u64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt x.toNat_lt]

theorem u64_bit (C : BitVec 1) : (u64 C &&& 1 != 0) = C.getLsbD 0 := by
  have : C.toNat = 0 ∨ C.toNat = 1 := by have := C.isLt; omega
  rcases this with h | h
  · rw [show C = 0#1 from BitVec.eq_of_toNat_eq h]; rfl
  · rw [show C = 1#1 from BitVec.eq_of_toNat_eq h]; rfl

theorem intArg_ok {w : Nat} {sv : SV} {a : Arg} {v : Val} (h : intArg w sv = some a)
    (hv : RegOK V sv v) : v = .int w (u64 (a.val V w)) := by
  cases sv with
  | int w' a' =>
    simp only [intArg] at h
    split at h
    · rename_i hw'
      cases h; cases hw'; simp only [RegOK] at hv; exact hv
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
  | flt _ | ptr _ _ _ _ | vec _ | agg _ => simp [intArg] at h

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
  | flt k' =>
    simp only [RegOK] at hv
    obtain ⟨bits, rfl⟩ := hv
    exact ⟨bits, by rw [hk k' h]⟩
  | int _ _ | ptr _ _ _ _ | vec _ | agg _ => simp [SV.isFlt] at h

theorem asVec_some {sv : SV} {es : Array SV} {v : Val} (h : sv.asVec = some es)
    (hv : RegOK V sv v) :
    ∃ vs : Array Val, v = .vec vs ∧ es.size = vs.size ∧
      ∀ i (h1 : i < es.size) (h2 : i < vs.size), RegOK V es[i] vs[i] := by
  cases sv with
  | vec es' => simp [SV.asVec] at h; subst h; simpa [RegOK] using hv
  | conc u =>
    simp [RegOK] at hv; subst hv; cases v <;> simp [SV.asVec] at h; subst h
    exact ⟨_, rfl, by simp, fun _ _ _ => by simp [RegOK]⟩
  | _ => simp [SV.asVec] at h

theorem asVec_none {sv : SV} {v : Val} (h : sv.asVec = none) (hv : RegOK V sv v) :
    ∀ vs, v ≠ .vec vs := by
  cases sv with
  | vec _ => simp [SV.asVec] at h
  | conc _ => simp [RegOK] at hv; subst hv; cases v <;> simp [SV.asVec] at h ⊢
  | int _ _ | ptr _ _ _ _ => simp [RegOK] at hv; simp [hv]
  | flt _ => simp only [RegOK] at hv; obtain ⟨_, rfl⟩ := hv; simp
  | agg _ => simp only [RegOK] at hv; obtain ⟨_, rfl, _, _⟩ := hv; simp

theorem asAgg_some {sv : SV} {es : Array SV} {v : Val} (h : sv.asAgg = some es)
    (hv : RegOK V sv v) :
    ∃ vs : Array Val, v = .agg vs ∧ es.size = vs.size ∧
      ∀ i (h1 : i < es.size) (h2 : i < vs.size), RegOK V es[i] vs[i] := by
  cases sv with
  | agg es' => simp [SV.asAgg] at h; subst h; simpa [RegOK] using hv
  | conc u =>
    simp [RegOK] at hv; subst hv; cases v <;> simp [SV.asAgg] at h; subst h
    exact ⟨_, rfl, by simp, fun _ _ _ => by simp [RegOK]⟩
  | _ => simp [SV.asAgg] at h

theorem asAgg_none {sv : SV} {v : Val} (h : sv.asAgg = none) (hv : RegOK V sv v) :
    ∀ vs, v ≠ .agg vs := by
  cases sv with
  | agg _ => simp [SV.asAgg] at h
  | conc _ => simp [RegOK] at hv; subst hv; cases v <;> simp [SV.asAgg] at h ⊢
  | int _ _ | ptr _ _ _ _ => simp [RegOK] at hv; simp [hv]
  | flt _ => simp only [RegOK] at hv; obtain ⟨_, rfl⟩ := hv; simp
  | vec _ => simp only [RegOK] at hv; obtain ⟨_, rfl, _, _⟩ := hv; simp

end Regs

/-! ## The formula so far (`B.le` and `Good`) -/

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

/-! ## Overflow and bounds-check predicate proofs -/

section OvfProofs
variable {env : Nat → Nat} {V : Nat → PBV} {bF : B} {ans : Nat → UInt64}

private theorem ofBool_lsb (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> rfl

private theorem not_ofBool_lsb (b : Bool) : (~~~(BitVec.ofBool b)).getLsbD 0 = !b := by
  cases b <;> rfl

theorem uaddOvf_bv {w : Nat} (x y : BitVec w) : (x + y).ult x = x.uaddOverflow y := by
  unfold BitVec.uaddOverflow BitVec.ult
  have hx := x.isLt
  have hy := y.isLt
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := BitVec.toNat_add x y
  rw [hadd]
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; simp; omega
  · have h2 : x.toNat + y.toNat - 2 ^ w < 2 ^ w := by omega
    rw [show (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat - 2 ^ w by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]]
    simp; omega

theorem usubOvf_bv {w : Nat} (x y : BitVec w) : x.ult y = x.usubOverflow y := by
  rfl

private theorem toInt_bounds {w : Nat} (x : BitVec w) :
    -(2 ^ (w - 1) : Int) ≤ x.toInt ∧ x.toInt < 2 ^ (w - 1) :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

private theorem pow2_succ_sub {w : Nat} (hw : 0 < w) : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ k => simp [Nat.pow_succ, Nat.mul_comm]

private theorem ipow2_succ_sub {w : Nat} (hw : 0 < w) : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ k => simp [Int.pow_succ, Int.mul_comm]

private theorem bmod_pow2_eq {w : Nat} (hw : 0 < w) {n : Int}
    (h1 : -(2 ^ (w - 1) : Int) ≤ n) (h2 : n < 2 ^ (w - 1)) : n.bmod (2 ^ w) = n := by
  have hp : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := pow2_succ_sub hw
  have hd1 : ((2 ^ w : Nat) : Int) / 2 = (2 : Int) ^ (w - 1) := by
    have : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by rw [hp]; simp
    have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
    omega
  have hd2 : (((2 ^ w : Nat) : Int) + 1) / 2 = (2 : Int) ^ (w - 1) := by
    have : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by rw [hp]; simp
    have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
    omega
  exact Int.bmod_eq_of_le (by rw [hd1]; exact h1) (by rw [hd2]; exact h2)

private theorem signedBinOvf_bv {w w' : Nat} (hw : 0 < w) (hww' : w ≤ w')
    (f : Int → Int → Int) (bv : ∀ {k}, BitVec k → BitVec k → BitVec k)
    (x y : BitVec w)
    (hsem : ∀ {k} (a b : BitVec k), (bv a b).toInt = (f a.toInt b.toInt).bmod (2 ^ k))
    (hfitW' : -(2 ^ (w' - 1) : Int) ≤ f x.toInt y.toInt ∧ f x.toInt y.toInt < 2 ^ (w' - 1)) :
    (!(bv (x.signExtend w') (y.signExtend w') == (bv x y).signExtend w')) =
      !decide (-(2 ^ (w - 1) : Int) ≤ f x.toInt y.toInt ∧ f x.toInt y.toInt < 2 ^ (w - 1)) := by
  have hwide : (bv (x.signExtend w') (y.signExtend w')).toInt = f x.toInt y.toInt := by
    rw [hsem, BitVec.toInt_signExtend_of_le hww', BitVec.toInt_signExtend_of_le hww']
    exact bmod_pow2_eq (by omega) hfitW'.1 hfitW'.2
  have hse : ((bv x y).signExtend w').toInt = (bv x y).toInt := BitVec.toInt_signExtend_of_le hww'
  have heq : (bv (x.signExtend w') (y.signExtend w') = (bv x y).signExtend w') ↔
      (-(2 ^ (w - 1) : Int) ≤ f x.toInt y.toInt ∧ f x.toInt y.toInt < 2 ^ (w - 1)) := by
    constructor
    · intro h; rw [show f x.toInt y.toInt = (bv x y).toInt by rw [← hwide, ← hse, h]]; exact toInt_bounds _
    · intro ⟨h1, h2⟩; apply BitVec.eq_of_toInt_eq; rw [hwide, hse, hsem, bmod_pow2_eq hw h1 h2]
  by_cases hc : bv (x.signExtend w') (y.signExtend w') = (bv x y).signExtend w'
  · rw [beq_iff_eq.mpr hc, decide_eq_true (heq.mp hc)]
  · rw [beq_false_of_ne hc, decide_eq_false (mt heq.mpr hc)]

theorem saddOvf_bv {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (!(x.signExtend (w + 1) + y.signExtend (w + 1) == (x + y).signExtend (w + 1))) =
      x.saddOverflow y := by
  have hpow := ipow2_succ_sub hw; have hx := toInt_bounds x; have hy := toInt_bounds y
  rw [signedBinOvf_bv (w' := w + 1) hw (by omega) (· + ·) (· + ·) x y
    (fun a b => BitVec.toInt_add a b) ⟨by simp; omega, by simp; omega⟩]
  unfold BitVec.saddOverflow; by_cases h : -(2 ^ (w - 1) : Int) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ (w - 1) <;>
    simp [h] <;> omega

theorem ssubOvf_bv {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (!(x.signExtend (w + 1) - y.signExtend (w + 1) == (x - y).signExtend (w + 1))) =
      x.ssubOverflow y := by
  have hpow := ipow2_succ_sub hw; have hx := toInt_bounds x; have hy := toInt_bounds y
  rw [signedBinOvf_bv (w' := w + 1) hw (by omega) (· - ·) (· - ·) x y
    (fun a b => @BitVec.toInt_sub _ a b) ⟨by simp; omega, by simp; omega⟩]
  unfold BitVec.ssubOverflow; by_cases h : -(2 ^ (w - 1) : Int) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ (w - 1) <;>
    simp [h] <;> omega

theorem umulOvf_bv {w : Nat} (x y : BitVec w) :
    (!((x.setWidth (2 * w) * y.setWidth (2 * w)).extractLsb' w w == 0#w)) = x.umulOverflow y := by
  unfold BitVec.umulOverflow
  have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [Nat.two_mul, Nat.pow_add]
  have hprod : x.toNat * y.toNat < 2 ^ (2 * w) := by
    rw [h2w]; exact Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  have hm : (x.setWidth (2 * w) * y.setWidth (2 * w)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul, ProofUtil.bv_toNat_setWidth_of_le x (by omega),
      ProofUtil.bv_toNat_setWidth_of_le y (by omega), Nat.mod_eq_of_lt hprod]
  have hdivlt : x.toNat * y.toNat / 2 ^ w < 2 ^ w :=
    Nat.div_lt_of_lt_mul (by rw [← h2w]; exact hprod)
  have hex : ((x.setWidth (2 * w) * y.setWidth (2 * w)).extractLsb' w w).toNat =
      x.toNat * y.toNat / 2 ^ w := by
    rw [BitVec.extractLsb'_toNat, hm, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdivlt]
  have hzero : ((x.setWidth (2 * w) * y.setWidth (2 * w)).extractLsb' w w = 0#w) ↔
      x.toNat * y.toNat < 2 ^ w :=
    ⟨fun h => (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w)).mp (by rw [← hex, h]; rfl),
     fun h => BitVec.eq_of_toNat_eq (by rw [hex, BitVec.toNat_ofNat, Nat.zero_mod, Nat.div_eq_of_lt h])⟩
  by_cases hc : (x.setWidth (2 * w) * y.setWidth (2 * w)).extractLsb' w w = 0#w
  · have hlt := hzero.mp hc; simp [hc]; omega
  · have hge : 2 ^ w ≤ x.toNat * y.toNat := Nat.le_of_not_lt (mt hzero.mpr hc); simp [hc, hge]

private theorem int_mul_abs_le {a b m : Int} (hm : 0 ≤ m) (ha1 : -m ≤ a) (ha2 : a ≤ m)
    (hb1 : -m ≤ b) (hb2 : b ≤ m) : -(m * m) ≤ a * b ∧ a * b ≤ m * m := by
  have hprod : (a * b).natAbs ≤ m.natAbs * m.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hmm : (m * m : Int) = ((m.natAbs * m.natAbs : Nat) : Int) := by
    rw [show m = (m.natAbs : Int) by omega]; simp
  omega

theorem smulOvf_bv {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (!(x.signExtend (2 * w) * y.signExtend (2 * w) == (x * y).signExtend (2 * w))) =
      x.smulOverflow y := by
  by_cases hw1 : w = 1
  · subst hw1; revert x y; decide
  · have hx := toInt_bounds x; have hy := toInt_bounds y
    have hpow2 : (2 : Int) ^ (2 * w - 1) = 2 * ((2 : Int) ^ (w - 1) * (2 : Int) ^ (w - 1)) := by
      rw [show 2 * w - 1 = 1 + ((w - 1) + (w - 1)) by omega, Int.pow_add, Int.pow_add]; simp
    have hpos_m : (0 : Int) < (2 : Int) ^ (w - 1) := by
      have : (0 : Nat) < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
      have : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
      omega
    have hbd := int_mul_abs_le (Int.le_of_lt hpos_m) hx.1 (by omega) hy.1 (by omega)
    have hpos_sq : (0 : Int) < (2 : Int) ^ (w - 1) * (2 : Int) ^ (w - 1) := Int.mul_pos hpos_m hpos_m
    rw [signedBinOvf_bv (w' := 2 * w) hw (by omega) (· * ·) (· * ·) x y
      (fun a b => BitVec.toInt_mul a b) ⟨by omega, by omega⟩]
    unfold BitVec.smulOverflow; by_cases h : -(2 ^ (w - 1) : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ (w - 1) <;>
      simp [h] <;> omega

theorem B.le_node_eq {b b' : B} {n : Node} {a : Arg} (h : b.node n = (b', a)) :
    b.le b' ∧ b'.vars = b.vars := by
  have h1 : b' = (b.node n).1 := congrArg Prod.fst h.symm
  subst h1; exact ⟨B.le_node b n, B.node_vars b n⟩

theorem Good.val_node (G : Good env V bF ans) {b b' : B} {n : Node} {a : Arg}
    (h : b.node n = (b', a)) (hle : b'.le bF) (w : Nat) :
    a.val V w = (n.sem b.nodes.size env V).setWidth w := by
  have h1 : b' = (b.node n).1 := congrArg Prod.fst h.symm
  have h2 : a = (b.node n).2 := congrArg Prod.snd h.symm
  subst h1; subst h2; exact G.val_at hle w

theorem B.uaddOvf_ok (G : Good env V bF ans) (b : B) (w : Nat) (xa ya : Arg) :
    b.le (b.uaddOvf w xa ya).1 ∧ (b.uaddOvf w xa ya).1.vars = b.vars ∧
      ((b.uaddOvf w xa ya).1.le bF →
        ((b.uaddOvf w xa ya).2.val V 1).getLsbD 0 = (xa.val V w).uaddOverflow (ya.val V w)) := by
  unfold B.uaddOvf
  cases h1 : b.node { op := .add, w, a := xa, b := ya } with | mk b1 s =>
  cases h2 : b1.node { op := .ult, w := 1, aw := w, a := s, b := xa } with | mk b2 ov =>
  simp only [h2]
  obtain ⟨hl1, hv1⟩ := B.le_node_eq h1
  obtain ⟨hl2, hv2⟩ := B.le_node_eq h2
  refine ⟨B.le_trans hl1 hl2, hv2.trans hv1, fun hle => ?_⟩
  rw [G.val_node h2 hle 1]
  simp only [Node.sem, G.val_node h1 (B.le_trans hl2 hle) w, BitVec.setWidth_eq, ofBool_lsb, uaddOvf_bv]

theorem B.usubOvf_ok (G : Good env V bF ans) (b : B) (w : Nat) (xa ya : Arg) :
    b.le (b.usubOvf w xa ya).1 ∧ (b.usubOvf w xa ya).1.vars = b.vars ∧
      ((b.usubOvf w xa ya).1.le bF →
        ((b.usubOvf w xa ya).2.val V 1).getLsbD 0 = (xa.val V w).usubOverflow (ya.val V w)) := by
  unfold B.usubOvf
  refine ⟨B.le_node _ _, rfl, fun hle => ?_⟩
  rw [G.val_at hle 1]; simp only [Node.sem, BitVec.setWidth_eq, ofBool_lsb, usubOvf_bv]

private theorem B.sExtOvf_ok (G : Good env V bF ans) (b : B) (op : Op) (w w' : Nat) (xa ya : Arg)
    (bv : ∀ {k}, BitVec k → BitVec k → BitVec k)
    (hop : ∀ k i a b, ({ op, w := k, a, b } : Node).sem i env V = bv (a.val V k) (b.val V k)) :
    let (b1, sx) := b.node { op := .sext, w := w', aw := w, a := xa }
    let (b2, sy) := b1.node { op := .sext, w := w', aw := w, a := ya }
    let (b3, s1) := b2.node { op, w := w', a := sx, b := sy }
    let (b4, s0) := b3.node { op, w, a := xa, b := ya }
    let (b5, se) := b4.node { op := .sext, w := w', aw := w, a := s0 }
    let (b6, eq) := b5.node { op := .eq, w := 1, aw := w', a := s1, b := se }
    let r := b6.node { op := .not, w := 1, a := eq }
    b.le r.1 ∧ r.1.vars = b.vars ∧
      (r.1.le bF → (r.2.val V 1).getLsbD 0 =
        !(bv ((xa.val V w).signExtend w') ((ya.val V w).signExtend w') ==
          (bv (xa.val V w) (ya.val V w)).signExtend w')) := by
  dsimp only
  refine ⟨B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _)
    (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_node _ _)))))),
    rfl, fun hle => ?_⟩
  have lf6 := B.le_of_node hle; have lf5 := B.le_of_node lf6; have lf4 := B.le_of_node lf5
  have lf3 := B.le_of_node lf4; have lf2 := B.le_of_node lf3; have lf1 := B.le_of_node lf2
  rw [G.val_at hle 1]; simp only [Node.sem, BitVec.setWidth_eq]
  rw [G.val_at lf6 1]; simp only [Node.sem, BitVec.setWidth_eq, not_ofBool_lsb]
  rw [G.val_at lf5 w', G.val_at lf3 w', hop]; simp only [Node.sem, BitVec.setWidth_eq]
  rw [G.val_at lf4 w, hop, G.val_at lf2 w', G.val_at lf1 w']; simp only [Node.sem, BitVec.setWidth_eq]

theorem B.saddOvf_ok (G : Good env V bF ans) (b : B) {w : Nat} (hw : 0 < w) (xa ya : Arg) :
    b.le (b.saddOvf w xa ya).1 ∧ (b.saddOvf w xa ya).1.vars = b.vars ∧
      ((b.saddOvf w xa ya).1.le bF →
        ((b.saddOvf w xa ya).2.val V 1).getLsbD 0 = (xa.val V w).saddOverflow (ya.val V w)) := by
  obtain ⟨h1, h2, h3⟩ := B.sExtOvf_ok G b .add w (w + 1) xa ya (· + ·) (fun _ _ _ _ => rfl)
  exact ⟨h1, h2, fun hle => (h3 hle).trans (saddOvf_bv hw _ _)⟩

theorem B.ssubOvf_ok (G : Good env V bF ans) (b : B) {w : Nat} (hw : 0 < w) (xa ya : Arg) :
    b.le (b.ssubOvf w xa ya).1 ∧ (b.ssubOvf w xa ya).1.vars = b.vars ∧
      ((b.ssubOvf w xa ya).1.le bF →
        ((b.ssubOvf w xa ya).2.val V 1).getLsbD 0 = (xa.val V w).ssubOverflow (ya.val V w)) := by
  obtain ⟨h1, h2, h3⟩ := B.sExtOvf_ok G b .sub w (w + 1) xa ya (· - ·) (fun _ _ _ _ => rfl)
  exact ⟨h1, h2, fun hle => (h3 hle).trans (ssubOvf_bv hw _ _)⟩

theorem B.umulOvf_ok (G : Good env V bF ans) (b : B) (w : Nat) (xa ya : Arg) :
    b.le (b.umulOvf w xa ya).1 ∧ (b.umulOvf w xa ya).1.vars = b.vars ∧
      ((b.umulOvf w xa ya).1.le bF →
        ((b.umulOvf w xa ya).2.val V 1).getLsbD 0 = (xa.val V w).umulOverflow (ya.val V w)) := by
  unfold B.umulOvf; dsimp only
  refine ⟨B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _)
    (B.le_trans (B.le_node _ _) (B.le_trans (B.le_node _ _) (B.le_node _ _))))), rfl, fun hle => ?_⟩
  have lf5 := B.le_of_node hle; have lf4 := B.le_of_node lf5; have lf3 := B.le_of_node lf4
  have lf2 := B.le_of_node lf3; have lf1 := B.le_of_node lf2
  rw [G.val_at hle 1]
  simp only [Node.sem, G.val_at lf5 1, G.val_at lf4 w, G.val_at lf3 (2 * w),
    G.val_at lf2 (2 * w), G.val_at lf1 (2 * w), BitVec.setWidth_eq, Arg.val_imm, not_ofBool_lsb]
  exact umulOvf_bv _ _

theorem B.smulOvf_ok (G : Good env V bF ans) (b : B) {w : Nat} (hw : 0 < w) (xa ya : Arg) :
    b.le (b.smulOvf w xa ya).1 ∧ (b.smulOvf w xa ya).1.vars = b.vars ∧
      ((b.smulOvf w xa ya).1.le bF →
        ((b.smulOvf w xa ya).2.val V 1).getLsbD 0 = (xa.val V w).smulOverflow (ya.val V w)) := by
  obtain ⟨h1, h2, h3⟩ := B.sExtOvf_ok G b .mul w (2 * w) xa ya (· * ·) (fun _ _ _ _ => rfl)
  exact ⟨h1, h2, fun hle => (h3 hle).trans (smulOvf_bv hw _ _)⟩

theorem B.flagOvf_ok (G : Good env V bF ans) (b : B) (nsw nuw : Bool) (ps pu : Bool)
    (mkS mkU : B → B × Arg)
    (hS : ∀ b0, b0.le (mkS b0).1 ∧ (mkS b0).1.vars = b0.vars ∧
      ((mkS b0).1.le bF → ((mkS b0).2.val V 1).getLsbD 0 = ps))
    (hU : ∀ b0, b0.le (mkU b0).1 ∧ (mkU b0).1.vars = b0.vars ∧
      ((mkU b0).1.le bF → ((mkU b0).2.val V 1).getLsbD 0 = pu)) :
    match b.flagOvf nsw nuw mkS mkU with
    | none => nsw = false ∧ nuw = false
    | some (b', ov) => b.le b' ∧ b'.vars = b.vars ∧
        (b'.le bF → (ov.val V 1).getLsbD 0 = (nsw && ps || nuw && pu)) := by
  cases nsw <;> cases nuw <;> simp only [B.flagOvf]
  · exact ⟨trivial, trivial⟩
  · obtain ⟨h1, h2, h3⟩ := hU b
    exact ⟨h1, h2, fun hle => by simpa using h3 hle⟩
  · obtain ⟨h1, h2, h3⟩ := hS b
    exact ⟨h1, h2, fun hle => by simpa using h3 hle⟩
  · obtain ⟨h1s, h2s, h3s⟩ := hS b
    obtain ⟨h1u, h2u, h3u⟩ := hU (mkS b).1
    refine ⟨B.le_trans h1s (B.le_trans h1u (B.le_node _ _)), by rw [B.node_vars, h2u, h2s], fun hle => ?_⟩
    have hleU := B.le_of_node hle
    have hleS := B.le_trans h1u hleU
    rw [G.val_at hle 1]
    simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_or, h3s hleS, h3u hleU, Bool.true_and]

theorem B.oob66_ok (G : Good env V bF ans) (b : B) (baseOff : Int) (off : Arg) (n sz : Nat)
    {b' : B} {oob : Arg} (h : b.oob66 baseOff off n sz = some (b', oob)) :
    b.le b' ∧ b'.vars = b.vars ∧
      (b'.le bF → (oob.val V 1).getLsbD 0 =
        (decide (baseOff + (off.val V 64).toInt < 0) ||
         decide ((n : Int) < baseOff + (off.val V 64).toInt + sz))) := by
  unfold B.oob66 at h
  split at h
  · rename_i hbd; obtain ⟨hlo, hhi, hn, hsz⟩ := hbd
    cases h1 : b.node { op := .sext, w := 66, aw := 64, a := off } with | mk b1 off66 =>
    cases h2 : b1.node { op := .add, w := 66, a := .imm (BitVec.ofInt 66 baseOff).toNat, b := off66 } with | mk b2 pos =>
    cases h3 : b2.node { op := .add, w := 66, a := pos, b := .imm sz } with | mk b3 posEnd =>
    cases h4 : b3.node { op := .slt, w := 1, aw := 66, a := pos, b := .imm 0 } with | mk b4 neg =>
    cases h5 : b4.node { op := .slt, w := 1, aw := 66, a := .imm n, b := posEnd } with | mk b5 hi =>
    cases h6 : b5.node { op := .or, w := 1, a := neg, b := hi } with | mk b6 res =>
    simp only [h1, h2, h3, h4, h5, h6, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl1, hv1⟩ := B.le_node_eq h1; obtain ⟨hl2, hv2⟩ := B.le_node_eq h2
    obtain ⟨hl3, hv3⟩ := B.le_node_eq h3; obtain ⟨hl4, hv4⟩ := B.le_node_eq h4
    obtain ⟨hl5, hv5⟩ := B.le_node_eq h5; obtain ⟨hl6, hv6⟩ := B.le_node_eq h6
    refine ⟨B.le_trans hl1 (B.le_trans hl2 (B.le_trans hl3 (B.le_trans hl4 (B.le_trans hl5 hl6)))),
      by rw [hv6, hv5, hv4, hv3, hv2, hv1], fun hle => ?_⟩
    have lf5 := B.le_trans hl6 hle; have lf4 := B.le_trans hl5 lf5; have lf3 := B.le_trans hl4 lf4
    have lf2 := B.le_trans hl3 lf3; have lf1 := B.le_trans hl2 lf2
    rw [G.val_node h6 hle 1]
    simp only [Node.sem, G.val_node h5 lf5 1, G.val_node h4 lf4 1, G.val_node h3 lf3 66,
      G.val_node h2 lf2 66, G.val_node h1 lf1 66,
      BitVec.setWidth_eq, Arg.val_imm, BitVec.getLsbD_or, ofBool_lsb]
    let X := off.val V 64
    have hX := toInt_bounds X
    have hse : (X.signExtend 66).toInt = X.toInt := BitVec.toInt_signExtend_of_le (by omega)
    have hnat : ∀ m : Nat, m < 2 ^ 65 → (BitVec.ofNat 66 m).toInt = (m : Int) := fun m hm => by
      rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
    have hbi : (BitVec.ofNat 66 (BitVec.ofInt 66 baseOff).toNat).toInt = baseOff := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have hpos : (BitVec.ofNat 66 (BitVec.ofInt 66 baseOff).toNat + X.signExtend 66).toInt = baseOff + X.toInt := by
      rw [BitVec.toInt_add, hbi, hse]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have hposEnd : (BitVec.ofNat 66 (BitVec.ofInt 66 baseOff).toNat + X.signExtend 66 +
        BitVec.ofNat 66 sz).toInt = baseOff + X.toInt + sz := by
      rw [BitVec.toInt_add, hpos, hnat sz (by omega)]; exact Int.bmod_eq_of_le (by omega) (by omega)
    dsimp only [X] at hpos hposEnd
    simp only [BitVec.slt, hpos, hposEnd, hnat 0 (by omega), hnat n (by omega)]; rfl
  · cases h

/-! ## Symbolic GEP lemmas -/

theorem wrap64_eq_ofInt_toInt (d : Int) : Concrete.wrap64 d = (BitVec.ofInt 64 d).toInt := by
  unfold Concrete.wrap64; rw [BitVec.toInt_ofInt]; unfold Int.bmod; dsimp only
  have hm := Int.emod_nonneg d (by decide : (2 ^ 64 : Int) ≠ 0)
  have hmlt := Int.emod_lt_of_pos d (by decide : (0 : Int) < 2 ^ 64)
  by_cases h1 : d % (2 ^ 64 : Int) ≥ (2 ^ 63 : Int) <;> simp [h1] <;> omega

theorem sextIdx_eq_toInt {w : Nat} (hw : 0 < w ∧ w ≤ 64) (X : BitVec w) :
    sextIdx w (u64 X) = X.toInt := by
  unfold sextIdx
  have hm : (u64 X &&& mask w).toNat = X.toNat := by
    rw [toNat_and_mask _ _ hw.2]
    simp only [u64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le X.isLt (Nat.pow_le_pow_right (by omega) hw.2)),
      Nat.mod_eq_of_lt X.isLt]
  rw [hm, BitVec.toInt_eq_toNat_cond]
  have hpow := pow2_succ_sub hw.1
  have hne : w ≠ 0 := by omega
  by_cases hc : X.toNat ≥ 2 ^ (w - 1)
  · have h2 : ¬ 2 * X.toNat < 2 ^ w := by omega
    simp [hne, hc, h2]
  · have h2 : 2 * X.toNat < 2 ^ w := by omega
    simp [hne, hc, h2]

theorem ofInt_sextIdx {w : Nat} (hw : 0 < w ∧ w ≤ 64) (X : BitVec w) :
    BitVec.ofInt 64 (sextIdx w (u64 X)) = X.signExtend 64 := by
  rw [sextIdx_eq_toInt hw X]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hw.2, BitVec.toInt_ofInt]
  have hx := toInt_bounds X
  have hpowN : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (2 : Int) ^ (w - 1) ≤ 2 ^ 63 := by
    have h1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
    omega
  exact bmod_pow2_eq (by omega) (by omega) (by omega)

theorem ofInt_add (a b : Int) :
    BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b :=
  BitVec.ofInt_add a b

theorem ofInt_mul (a b : Int) :
    BitVec.ofInt 64 (a * b) = BitVec.ofInt 64 a * BitVec.ofInt 64 b :=
  BitVec.ofInt_mul a b

theorem ofInt_ofNat (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 (n % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]

theorem sgepIdx64_ok (G : Good env V bF ans) {b b' : B} {sv : SV} {v : Val} {iv : Arg}
    (h : sgepIdx64 b sv = some (b', iv)) (hv : RegOK V sv v) :
    b.le b' ∧ b'.vars = b.vars ∧
      ∃ w x, v = .int w x ∧ 0 < w ∧ w ≤ 64 ∧
        (b'.le bF → iv.val V 64 = BitVec.ofInt 64 (sextIdx w x)) := by
  cases sv with
  | int w a =>
    simp only [sgepIdx64] at h
    split at h
    · rename_i hw
      simp only [RegOK] at hv
      split at h
      · rename_i h64
        cases h
        have hw64 : w = 64 := by simpa using h64
        subst hw64
        refine ⟨B.le_refl _, rfl, 64, u64 (iv.val V 64), hv, by omega, by omega, fun _ => ?_⟩
        rw [ofInt_sextIdx ⟨by omega, by omega⟩, BitVec.signExtend_eq]
      · cases hn : b.node { op := .sext, w := 64, aw := w, a } with | mk b1 iv1 =>
        rw [hn] at h; cases h
        obtain ⟨hl1, hv1⟩ := B.le_node_eq hn
        refine ⟨hl1, hv1, w, u64 (a.val V w), hv, hw.1, hw.2, fun hle => ?_⟩
        rw [G.val_node hn hle 64, ofInt_sextIdx hw]; rfl
    · cases h
  | conc u =>
    simp only [RegOK] at hv; subst hv
    cases v with
    | int w x =>
      simp only [sgepIdx64] at h
      split at h
      · rename_i hw
        cases h
        refine ⟨B.le_refl _, rfl, w, x, rfl, hw.1, hw.2, fun _ => ?_⟩
        simp only [Arg.val_imm, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases h
    | _ => simp [sgepIdx64] at h
  | _ => simp [sgepIdx64] at h

private theorem sgepScale_ok (G : Good env V bF ans) (b : B) (iv : Arg) (stride : Nat) :
    b.le (sgepScale b iv stride).1 ∧ (sgepScale b iv stride).1.vars = b.vars ∧
      ((sgepScale b iv stride).1.le bF →
        (sgepScale b iv stride).2.val V 64 = iv.val V 64 * BitVec.ofInt 64 stride) := by
  unfold sgepScale
  refine ⟨B.le_node _ _, B.node_vars _ _, fun hle => ?_⟩
  rw [G.val_at hle 64]
  simp only [Node.sem, BitVec.setWidth_eq, Arg.val_imm, ofInt_ofNat]

private def gepIdxFn : Val → R (Nat × UInt64)
  | .int w x => if Concrete.okW w then pure (w, x) else Concrete.unsup s!"GEP index i{w}"
  | .wide w lo _ => if okWide w then pure (64, lo) else Concrete.unsup s!"GEP index i{w}"
  | _ => Concrete.unsup "vector or non-integer GEP index"

private theorem mapM_gepIdx_cons {w : Nat} {x : UInt64} {vrest : List Val} {is : List (Nat × UInt64)}
    (hw1 : 0 < w) (hw2 : w ≤ 64) (his : vrest.mapM gepIdxFn = .ok is) :
    (Val.int w x :: vrest).mapM gepIdxFn = .ok ((w, x) :: is) := by
  have hokw : Concrete.okW w = true := by unfold Concrete.okW; simp [hw1, hw2]
  rw [List.mapM_cons, his]; simp only [gepIdxFn, hokw, ↓reduceIte, bind, Except.bind, pure, Except.pure]

private theorem sgepRest_spec (G : Good env V bF ans) (L : Layout) :
    ∀ fuel b t (svs : List SV) (vs : List Val) acc b' out,
      svs.length = vs.length →
      (∀ i (h1 : i < svs.length) (h2 : i < vs.length), RegOK V svs[i] vs[i]) →
      sgepRest L fuel b t svs acc = some (b', out) →
      b.le b' ∧ b'.vars = b.vars ∧
        (∀ v ∈ vs, ∃ w x, v = .int w x) ∧
        ∃ is : List (Nat × UInt64),
          vs.mapM gepIdxFn = .ok is ∧
          ∃ d : Int, L.gepRest fuel t is = .ok d ∧
            (b'.le bF → out.val V 64 = acc.val V 64 + BitVec.ofInt 64 d) := by
  intro fuel; induction fuel with
  | zero =>
    intro b t svs vs acc b' out hlen _ h
    cases svs with
    | nil =>
      cases vs with
      | nil =>
        simp [sgepRest] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨B.le_refl _, rfl, fun _ hm => absurd hm (List.not_mem_nil), [], rfl, 0, rfl, fun _ => by simp⟩
      | cons _ _ => simp at hlen
    | cons _ _ => simp [sgepRest] at h
  | succ fuel ih =>
    intro b t svs vs acc b' out hlen hall h
    cases svs with
    | nil =>
      cases vs with
      | nil =>
        simp [sgepRest] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨B.le_refl _, rfl, fun _ hm => absurd hm (List.not_mem_nil), [], rfl, 0, rfl, fun _ => by simp⟩
      | cons _ _ => simp at hlen
    | cons sv rest =>
      cases vs with
      | nil => simp at hlen
      | cons v vrest =>
        have hv0 : RegOK V sv v := hall 0 (by simp) (by simp)
        have hrestLen : rest.length = vrest.length := by simpa using hlen
        have hrestAll : ∀ i (h1 : i < rest.length) (h2 : i < vrest.length), RegOK V rest[i] vrest[i] :=
          fun i h1 h2 => hall (i + 1) (by simpa using h1) (by simpa using h2)
        have hscaled : ∀ (e : Ty) (stride : Nat),
            (sgepIdx64 b sv).bind (fun bi =>
              let (b2, sc) := sgepScale bi.1 bi.2 stride
              let (b3, acc') := b2.node { op := .add, w := 64, a := acc, b := sc }
              sgepRest L fuel b3 e rest acc') = some (b', out) →
            b.le b' ∧ b'.vars = b.vars ∧
              (∀ u ∈ v :: vrest, ∃ w x, u = .int w x) ∧
              ∃ w x is, v = .int w x ∧ (v :: vrest).mapM gepIdxFn = .ok ((w, x) :: is) ∧
                ∃ d : Int, L.gepRest fuel e is = .ok d ∧
                  (b'.le bF → out.val V 64 = acc.val V 64 + BitVec.ofInt 64 (sextIdx w x * (stride : Int) + d)) := by
          intro e stride hsc
          obtain ⟨⟨b1, iv⟩, hidx, hsc⟩ := Option.bind_eq_some_iff.mp hsc
          obtain ⟨hle1, hv1, w, x, rfl, hw1, hw2, hiv⟩ := sgepIdx64_ok G hidx hv0
          obtain ⟨hlsc, hvsc, hscVal⟩ := sgepScale_ok G b1 iv stride
          cases hba : (sgepScale b1 iv stride).1.node { op := .add, w := 64, a := acc, b := (sgepScale b1 iv stride).2 } with | mk ba1 ba2 =>
          simp only [hba] at hsc
          obtain ⟨hlba, hvba⟩ := B.le_node_eq hba
          obtain ⟨hle2, hv2, hallInt, is, his, d, hd, hval⟩ :=
            ih ba1 e rest vrest ba2 b' out hrestLen hrestAll hsc
          refine ⟨B.le_trans hle1 (B.le_trans hlsc (B.le_trans hlba hle2)),
            by rw [hv2, hvba, hvsc, hv1],
            fun u hu => (List.mem_cons.mp hu).elim (fun hu' => ⟨w, x, hu'⟩) (hallInt u),
            w, x, is, rfl, mapM_gepIdx_cons hw1 hw2 his, d, hd, fun hleF => ?_⟩
          have hbaF := B.le_trans hle2 hleF
          have hbscF := B.le_trans hlba hbaF
          rw [hval hleF, G.val_node hba hbaF 64]
          simp only [Node.sem, BitVec.setWidth_eq, hscVal hbscF, hiv (B.le_trans hlsc hbscF),
            ofInt_add, ofInt_mul, BitVec.add_assoc]
        unfold sgepRest at h
        cases hres : L.resolve t <;> simp only [hres] at h
        case struct fs packed =>
          cases sv with
          | conc u =>
            simp only [RegOK] at hv0; subst hv0
            cases v with
            | int w x =>
              simp only at h
              split at h
              · rename_i hw
                cases hfk : fs[(x &&& mask w).toNat]? with
                | none => simp only [hfk] at h; cases h
                | some f =>
                  cases hoff : L.fieldOffsets fs packed with
                  | error _ => simp only [hfk, hoff] at h; cases h
                  | ok offs =>
                    simp only [hfk, hoff] at h
                    let o := offs.getD (x &&& mask w).toNat 0
                    cases hba : b.node { op := .add, w := 64, a := acc, b := .imm (o % 2 ^ 64) } with | mk ba1 ba2 =>
                    rw [show b.node { op := .add, w := 64, a := acc, b := .imm (offs.getD (x &&& mask w).toNat 0 % 2 ^ 64) } = (ba1, ba2) from hba] at h
                    obtain ⟨hl0, hv0'⟩ := B.le_node_eq hba
                    obtain ⟨hle, hvars, hallInt, is, his, d, hd, hval⟩ :=
                      ih ba1 f rest vrest ba2 b' out hrestLen hrestAll h
                    refine ⟨B.le_trans hl0 hle, hvars.trans hv0',
                      fun u hu => (List.mem_cons.mp hu).elim (fun hu' => ⟨w, x, hu'⟩) (hallInt u),
                      (w, x) :: is, mapM_gepIdx_cons hw.1 hw.2 his, (o : Int) + d,
                      by simp only [Layout.gepRest, hres, hfk, hoff, hd, o, pure, Except.pure, bind, Except.bind],
                      fun hleF => ?_⟩
                    rw [hval hleF, G.val_node hba (B.le_trans hle hleF) 64]
                    simp only [Node.sem, BitVec.setWidth_eq, Arg.val_imm, ofInt_add, ofInt_ofNat, BitVec.add_assoc]
              · cases h
            | _ => simp at h
          | _ => simp at h
        case arr n e =>
          cases hie : L.info e with
          | error _ => simp [hie] at h
          | ok ie =>
            simp only [hie] at h
            obtain ⟨hl, hv, hai, w, x, is, rfl, his, d, hd, hval⟩ :=
              hscaled e ie.alloc (by cases hi' : sgepIdx64 b sv <;> simp_all)
            exact ⟨hl, hv, hai, (w, x) :: is, his, sextIdx w x * (ie.alloc : Int) + d,
              by simp [Layout.gepRest, hres, hie, hd, pure, Except.pure, bind, Except.bind], hval⟩
        case vec n e =>
          split at h; · cases h
          rename_i he1
          cases hie : L.info e with
          | error _ => simp [hie] at h
          | ok ie =>
            simp only [hie] at h
            obtain ⟨hl, hv, hai, w, x, is, rfl, his, d, hd, hval⟩ :=
              hscaled e ie.size (by cases hi' : sgepIdx64 b sv <;> simp_all)
            have hne : L.resolve e ≠ .int 1 := fun h1 => he1 (by rw [h1])
            exact ⟨hl, hv, hai, (w, x) :: is, his, sextIdx w x * (ie.size : Int) + d,
              by simp [Layout.gepRest, hres, hne, hie, hd, pure, Except.pure, bind, Except.bind], hval⟩
        all_goals cases h

private theorem sgepDelta_spec (G : Good env V bF ans) (L : Layout) {b b' : B} {srcTy : Ty}
    {svs : List SV} {vs : List Val} {out : Arg}
    (hlen : svs.length = vs.length)
    (hall : ∀ i (h1 : i < svs.length) (h2 : i < vs.length), RegOK V svs[i] vs[i])
    (h : sgepDelta L b srcTy svs = some (b', out)) :
    b.le b' ∧ b'.vars = b.vars ∧
      (∀ v ∈ vs, ∃ w x, v = .int w x) ∧
      (b'.le bF → ∀ as p, Concrete.gep L srcTy (.ptr as p) vs.toArray =
        .ok (.ptr as ⟨p.alloc, p.off + (out.val V 64).toInt⟩)) := by
  have hgep : ∀ (is : List (Nat × UInt64)) (d : Int),
      (∀ v ∈ vs, ∃ w x, v = .int w x) → vs.mapM gepIdxFn = .ok is → L.gepOffset srcTy is = .ok d →
      ∀ as p, Concrete.gep L srcTy (.ptr as p) vs.toArray = .ok (.ptr as ⟨p.alloc, p.off + Concrete.wrap64 d⟩) := by
    intro is d hallInt his hd as p
    have hvl : Int.V.vecLen (#[.ptr as p] ++ vs.toArray) = none := by
      unfold Int.V.vecLen; rw [Array.findSome?_eq_none_iff]; intro x hx
      simp only [Array.mem_append, Array.mem_singleton] at hx
      rcases hx with rfl | hx
      · rfl
      · obtain ⟨_, _, rfl⟩ := hallInt x (by simpa using hx); rfl
    unfold Concrete.gep Concrete.gepWith; rw [hvl]; unfold Concrete.gep1; dsimp only
    change (vs.mapM gepIdxFn >>= fun is => L.gepOffset srcTy is >>= fun d =>
      pure (Val.ptr as ⟨p.alloc, p.off + Concrete.wrap64 d⟩)) = _
    simp only [his, hd, bind, Except.bind, pure, Except.pure]
  cases svs with
  | nil =>
    cases vs with
    | nil =>
      simp [sgepDelta] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨B.le_refl _, rfl, fun _ hm => absurd hm (List.not_mem_nil),
        fun _ as p => by rw [hgep [] 0 (fun _ hm => absurd hm (List.not_mem_nil)) rfl rfl]; rfl⟩
    | cons _ _ => simp at hlen
  | cons sv rest =>
    cases vs with
    | nil => simp at hlen
    | cons v vrest =>
      have hv0 : RegOK V sv v := hall 0 (by simp) (by simp)
      have hrestLen : rest.length = vrest.length := by simpa using hlen
      have hrestAll : ∀ i (h1 : i < rest.length) (h2 : i < vrest.length), RegOK V rest[i] vrest[i] :=
        fun i h1 h2 => hall (i + 1) (by simpa using h1) (by simpa using h2)
      unfold sgepDelta at h
      cases hi0 : L.info srcTy with
      | error _ => simp [hi0] at h
      | ok i0 =>
        cases hidx : sgepIdx64 b sv with
        | none => simp [hi0, hidx] at h
        | some bi =>
          obtain ⟨b1, iv⟩ := bi; simp only [hi0, hidx] at h
          obtain ⟨hle1, hv1, w, x, rfl, hw1, hw2, hiv⟩ := sgepIdx64_ok G hidx hv0
          obtain ⟨hlsc, hvsc, hscVal⟩ := sgepScale_ok G b1 iv i0.alloc
          obtain ⟨hle2, hv2, hallInt, is, his, d, hd, hval⟩ :=
            sgepRest_spec G L layoutFuel (sgepScale b1 iv i0.alloc).1 srcTy rest vrest (sgepScale b1 iv i0.alloc).2 b' out hrestLen hrestAll h
          have hallInt' : ∀ u ∈ Val.int w x :: vrest, ∃ w' x', u = .int w' x' :=
            fun u hu => (List.mem_cons.mp hu).elim (fun hu' => ⟨w, x, hu'⟩) (hallInt u)
          refine ⟨B.le_trans hle1 (B.le_trans hlsc hle2), by rw [hv2, hvsc, hv1], hallInt', fun hleF as p => ?_⟩
          have hd' : L.gepOffset srcTy ((w, x) :: is) = .ok (sextIdx w x * (i0.alloc : Int) + d) := by
            simp [Layout.gepOffset, hi0, hd, pure, Except.pure, bind, Except.bind]
          rw [hgep _ _ hallInt' (mapM_gepIdx_cons hw1 hw2 his) hd', wrap64_eq_ofInt_toInt]
          have hbscF := B.le_trans hle2 hleF
          rw [hval hleF, hscVal hbscF, hiv (B.le_trans hlsc hbscF), ofInt_add, ofInt_mul]

theorem sgepDelta_allInt (G : Good env V bF ans) (L : Layout) {b b' : B} {srcTy : Ty}
    {svs : List SV} {vs : List Val} {out : Arg}
    (hlen : svs.length = vs.length)
    (hall : ∀ i (h1 : i < svs.length) (h2 : i < vs.length), RegOK V svs[i] vs[i])
    (h : sgepDelta L b srcTy svs = some (b', out)) :
    ∀ v ∈ vs, ∃ w x, v = .int w x :=
  (sgepDelta_spec G L hlen hall h).2.2.1

theorem sgepDelta_ok (G : Good env V bF ans) (L : Layout) {b b' : B} {srcTy : Ty}
    {svs : List SV} {vs : List Val} {out : Arg}
    (hlen : svs.length = vs.length)
    (hall : ∀ i (h1 : i < svs.length) (h2 : i < vs.length), RegOK V svs[i] vs[i])
    (h : sgepDelta L b srcTy svs = some (b', out)) :
    b.le b' ∧ b'.vars = b.vars ∧
      (b'.le bF → ∀ as p, Concrete.gep L srcTy (.ptr as p) vs.toArray =
        .ok (.ptr as ⟨p.alloc, p.off + (out.val V 64).toInt⟩)) :=
  let s := sgepDelta_spec G L hlen hall h; ⟨s.1, s.2.1, s.2.2.2⟩

end OvfProofs

/-! ## The primitives (`IntOK`, `FltOK`, `GepOK`, `PrivOK`) -/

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
  fpext : ∀ fl k ko a, ∃ c, ops.fcast .fpext fl (.float k) (.float ko) (.flt k a) = .ok (.flt ko c)
  fptrunc : ∀ fl k ko a, ∃ c, ops.fcast .fptrunc fl (.float k) (.float ko) (.flt k a) = .ok (.flt ko c)
  sitofp : ∀ fl w ko a, 0 < w → w ≤ 64 →
    ∃ c, ops.fcast .sitofp fl (.int w) (.float ko) (.int w a) = .ok (.flt ko c)
  uitofp : ∀ fl w ko a, 0 < w → w ≤ 64 →
    ∃ c, ops.fcast .uitofp fl (.int w) (.float ko) (.int w a) = .ok (.flt ko c)

/-- The GEP and pointer-cast primitives match `Concrete.gep` and `Concrete.pcast`. -/
structure GepOK {σ : Type} (ops : Ops σ) (L : Layout) : Prop where
  gep : ∀ src fl b idx, ops.gep src fl b idx = Concrete.gep L src b idx
  addrspacecast : ∀ src pt as as0 p,
    ops.pcast .addrspacecast src (.ptr pt as) (.ptr as0 p) =
      .ok (.ptr (if p.alloc == 0 then as else as0) p)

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
  fpext fl k ko a := ⟨_, rfl⟩
  fptrunc fl k ko a := ⟨_, rfl⟩
  sitofp fl w ko a h0 hw := ⟨_, by simp [Concrete.ops, Concrete.fcast, Concrete.okW, h0, hw]; rfl⟩
  uitofp fl w ko a h0 hw := ⟨_, by simp [Concrete.ops, Concrete.fcast, Concrete.okW, h0, hw]; rfl⟩

theorem gepOK_concrete (L : Layout) (ftz : Bool) : GepOK (Concrete.ops L ftz) L where
  gep _ _ _ _ := rfl
  addrspacecast _ _ _ _ _ := rfl

/-! ## Private-memory symbolic overlay (`PrivOK` and `privOK_concrete`) -/

/-- Specification of thread-private memory (`alloca`, `free`, `load`, `store`, `call`) with a
symbolic overlay `sm : List SSlot`. -/
structure PrivOK {σ : Type} (ops : Ops σ) (L : Layout) where
  rel : (Nat → PBV) → σ → List SSlot → σ → Prop
  refl : ∀ V m, rel V m [] m
  empty_eq : ∀ V m cm, rel V m [] cm → cm = m
  alloca_ok : ∀ V m sm cm ty n al m' ptr, rel V m sm cm → ops.alloca m ty n al = .ok (m', ptr) →
    ∃ cm', ops.alloca cm ty n al = .ok (cm', ptr) ∧ rel V m' sm cm'
  alloca_err : ∀ V m sm cm ty n al f, rel V m sm cm → ops.alloca m ty n al = .error f →
    ops.alloca cm ty n al = .error f
  free_ok : ∀ V m sm cm ptr, rel V m sm cm →
    rel V (ops.free m ptr) sm (ops.free cm ptr)
  load_slot : ∀ V m sm cm ty as q al sl sv, rel V m sm cm → sl ∈ sm →
    sl.alloc = q.alloc → sl.off = q.off → sl.ty = ty → sl.val = some sv →
    (ops.load m ty (.ptr as q) al).isOk = true →
    ∃ v, ops.load cm ty (.ptr as q) al = .ok v ∧ RegOK V sv v
  load_slot_err : ∀ V m sm cm ty as q al sl f, rel V m sm cm → sl ∈ sm →
    slotTyEq sl.ty ty = true → ops.load m ty (.ptr as q) al = .error f →
    ops.load cm ty (.ptr as q) al = .error f
  load_alloc_clean : ∀ V m sm cm ty as q al, rel V m sm cm →
    sm.all (·.alloc != q.alloc) = true →
    ops.load cm ty (.ptr as q) al = ops.load m ty (.ptr as q) al
  load_leaf_disjoint : ∀ V m sm cm ty as q al, rel V m sm cm →
    isScalarLeaf ty = true → sm.all (!SSlot.overlaps q.alloc q.off (leafSize ty) ·) = true →
    ops.load cm ty (.ptr as q) al = ops.load m ty (.ptr as q) al
  store_conc_ok : ∀ V m sm cm ty xv as q al info m', rel V m sm cm →
    L.info ty = .ok info → ops.store m ty xv (.ptr as q) al = .ok m' →
    ∃ cm', ops.store cm ty xv (.ptr as q) al = .ok cm' ∧
      rel V m' (updateSlots q.alloc q.off info.size sm) cm'
  store_conc_err : ∀ V m sm cm ty xv as q al f, rel V m sm cm →
    ops.store m ty xv (.ptr as q) al = .error f →
    ops.store cm ty xv (.ptr as q) al = .error f
  store_sym_int_ok : ∀ V m sm cm w a as q al m', rel V m sm cm → 0 < w → w ≤ 64 →
    ops.store m (.int w) (.int w 0) (.ptr as q) al = .ok m' →
    ∃ cm', ops.store cm (.int w) (.int w (u64 (a.val V w))) (.ptr as q) al = .ok cm' ∧
      rel V m' (⟨q.alloc, q.off, (w + 7) / 8, .int w, some (.int w a)⟩ ::
        updateSlots q.alloc q.off ((w + 7) / 8) sm) cm'
  store_sym_int_err : ∀ V m sm cm w (a : Arg) as q al f, rel V m sm cm → 0 < w → w ≤ 64 →
    ops.store m (.int w) (.int w 0) (.ptr as q) al = .error f →
    ops.store cm (.int w) (.int w (u64 (a.val V w))) (.ptr as q) al = .error f
  store_sym_flt_ok : ∀ V m sm cm k bits as q al m', rel V m sm cm →
    ops.store m (.float k) (.flt k 0) (.ptr as q) al = .ok m' →
    ∃ cm', ops.store cm (.float k) (.flt k bits) (.ptr as q) al = .ok cm' ∧
      rel V m' (⟨q.alloc, q.off, k.bits / 8, .float k, some (.flt k)⟩ ::
        updateSlots q.alloc q.off (k.bits / 8) sm) cm'
  store_sym_flt_err : ∀ V m sm cm k bits as q al f, rel V m sm cm →
    ops.store m (.float k) (.flt k 0) (.ptr as q) al = .error f →
    ops.store cm (.float k) (.flt k bits) (.ptr as q) al = .error f
  call_noop : ∀ V m sm cm ctx name rty vs, rel V m sm cm → isNoopExt name = true →
    (∀ r m', ops.call ctx name rty vs m = .ok (r, m') → m' = m ∧ ops.call ctx name rty vs cm = .ok (r, cm)) ∧
    (∀ f, ops.call ctx name rty vs m = .error f → ops.call ctx name rty vs cm = .error f)
  call_lifetime_end : ∀ V m sm cm ctx name rty vs as q, rel V m sm cm →
    lifetimeDir name = some false → vs[1]? = some (.ptr as q) →
    (∀ m', ops.call ctx name rty vs m = .ok (none, m') →
      ∃ cm', ops.call ctx name rty vs cm = .ok (none, cm') ∧ rel V m' sm cm') ∧
    (∀ f, ops.call ctx name rty vs m = .error f → ops.call ctx name rty vs cm = .error f)
  call_lifetime_start : ∀ V m sm cm ctx name rty vs q, rel V m sm cm →
    lifetimeDir name = some true → vs[1]? = some (.ptr 0 q) →
    sm.all (·.alloc != q.alloc) = true →
    (∀ m', ops.call ctx name rty vs m = .ok (none, m') →
      ∃ cm', ops.call ctx name rty vs cm = .ok (none, cm') ∧ rel V m' sm cm') ∧
    (∀ f, ops.call ctx name rty vs m = .error f → ops.call ctx name rty vs cm = .error f)

section PrivConcrete

/-- Simulation invariant between shadow private memory `m` with symbolic overlay `sm` and concrete
private memory `cm`. -/
structure PrivRel (L : Layout) (V : Nat → PBV) (m : Concrete.Priv) (sm : List SSlot)
    (cm : Concrete.Priv) : Prop where
  base : cm.base = m.base
  size : cm.mem.allocs.size = m.mem.allocs.size
  meta_ : ∀ i (h1 : i < m.mem.allocs.size) (h2 : i < cm.mem.allocs.size),
    cm.mem.allocs[i].kind = m.mem.allocs[i].kind ∧
    cm.mem.allocs[i].as = m.mem.allocs[i].as ∧
    cm.mem.allocs[i].size = m.mem.allocs[i].size ∧
    cm.mem.allocs[i].live = m.mem.allocs[i].live ∧
    cm.mem.allocs[i].name = m.mem.allocs[i].name
  bytes : ∀ i (h1 : i < m.mem.allocs.size) (h2 : i < cm.mem.allocs.size) (j : Nat),
    (∀ sl ∈ sm, sl.alloc ≠ m.base + i ∨ (j : Int) < sl.off ∨ sl.off + sl.size ≤ j) →
      cm.mem.allocs[i].data.get! j = m.mem.allocs[i].data.get! j ∧
      cm.mem.allocs[i].state.get! j = m.mem.allocs[i].state.get! j
  slots : ∀ sl ∈ sm,
    isScalarLeaf sl.ty = true ∧ sl.size = leafSize sl.ty ∧
    m.base ≤ sl.alloc ∧ sl.alloc < m.base + m.mem.allocs.size ∧
    (∀ sv, sl.val = some sv →
      ∀ a, cm.mem.get? (sl.alloc - cm.base + firstId) = some a → a.live = true →
        ∃ v, cm.mem.load L sl.ty ⟨sl.alloc - cm.base + firstId, sl.off⟩ = .ok (v, false) ∧
          RegOK V sv v)

private theorem byteArray_ext {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ j, j < a.size → a.get! j = b.get! j) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have h1 := h i hi1
    simp only [ByteArray.get!, ByteArray.size] at h1
    simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hi1, hi2] using h1

private theorem alloc_ext {a b : Alloc}
    (hk : a.kind = b.kind) (has : a.as = b.as) (hsz : a.size = b.size)
    (hl : a.live = b.live) (hn : a.name = b.name)
    (hb : ∀ j, a.data.get! j = b.data.get! j ∧ a.state.get! j = b.state.get! j) : a = b := by
  cases a with | mk k1 s1 d1 st1 l1 n1 wf1 =>
  cases b with | mk k2 s2 d2 st2 l2 n2 wf2 =>
  simp only [Alloc.size] at hk has hsz hl hn hb
  subst hk; subst has; subst hl; subst hn
  have hd : d1 = d2 := byteArray_ext hsz (fun j _ => (hb j).1)
  have hst : st1 = st2 := byteArray_ext (by rw [wf1, wf2, hsz]) (fun j _ => (hb j).2)
  subst hd; subst hst; rfl

private theorem PrivRel.loc_eq {L V m sm cm} (h : PrivRel L V m sm cm) (p : Ptr) :
    cm.loc p = m.loc p := by
  unfold Concrete.Priv.loc
  rw [h.base, h.size]

private theorem PrivRel.val_eq {L V m sm cm} (h : PrivRel L V m sm cm) (v : Val) :
    cm.val v = m.val v := by
  cases v with
  | ptr as p =>
    unfold Concrete.Priv.val
    split <;> simp [h.loc_eq]
  | _ => rfl

private theorem PrivRel.mapM_val_eq {L V m sm cm} (h : PrivRel L V m sm cm) (vs : Array Val) :
    vs.mapM cm.val = vs.mapM m.val := by
  have : ∀ l : List Val, l.mapM cm.val = l.mapM m.val := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, h.val_eq, ih]
  cases vs with | mk l =>
  rw [List.mapM_toArray, List.mapM_toArray, this]

private theorem PrivRel.fault_eq {L V m sm cm} (h : PrivRel L V m sm cm) (f : Fault) :
    cm.fault f = m.fault f := by
  cases f <;> simp [Concrete.Priv.fault, h.base]

private theorem PrivRel.access_eq {L V m sm cm} (h : PrivRel L V m sm cm) (p : Ptr) (n : Nat)
    (w : Bool) : cm.mem.access p n w = m.mem.access p n w := by
  unfold Mem.access Mem.get?
  by_cases h0 : p.alloc = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hlt : p.alloc < firstId
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hi : p.alloc - firstId < m.mem.allocs.size
      · have hi' : p.alloc - firstId < cm.mem.allocs.size := h.size ▸ hi
        simp only [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi']
        have hm := h.meta_ (p.alloc - firstId) hi hi'
        rw [hm.2.2.1, hm.2.2.2.1]
      · have hi' : ¬ p.alloc - firstId < cm.mem.allocs.size := h.size ▸ hi
        simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hi),
          Array.getElem?_eq_none (Nat.le_of_not_lt hi')]

private theorem leaf_info_size (L : Layout) {t : Ty} (ht : isScalarLeaf t = true) :
    ∃ i, L.info t = .ok i ∧ i.size = leafSize t := by
  cases t with
  | int w =>
    exact ⟨⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩,
      by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure], rfl⟩
  | float k =>
    exact ⟨⟨k.bits / 8, k.bits / 8, k.bits / 8⟩,
      by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure], rfl⟩
  | ptr pt sp =>
    exact ⟨⟨8, 8, 8⟩,
      by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure], rfl⟩
  | _ => simp [isScalarLeaf] at ht

private theorem readLeaf_isOk {t : Ty} (ht : isScalarLeaf t = true) (d : ByteArray) (o : Nat) :
    ∃ v, readLeaf t d o = .ok v := by
  cases t with
  | int w =>
    simp [isScalarLeaf] at ht
    exact ⟨.int w (getLE d o ((w + 7) / 8) &&& mask w), by simp [readLeaf, ht, pure, Except.pure]⟩
  | float k => exact ⟨_, rfl⟩
  | ptr pt sp => exact ⟨_, rfl⟩
  | _ => simp [isScalarLeaf] at ht

private theorem anyPtrFrag_congr (s s' : ByteArray) (o o' n : Nat)
    (h : ∀ j, j < n → s.get! (o + j) = s'.get! (o' + j)) :
    anyPtrFrag s o n = anyPtrFrag s' o' n := by
  induction n generalizing o o' with
  | zero => rfl
  | succ n ih =>
    simp only [anyPtrFrag]
    have h0 := h 0 (by omega); simp at h0
    rw [h0, ih (o + 1) (o' + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show o + (j + 1) = o + 1 + j by omega,
        show o' + (j + 1) = o' + 1 + j by omega] at this]

private theorem decode_leaf_isOk (L : Layout) {t : Ty} (ht : isScalarLeaf t = true)
    (hnp : (∃ w, t = .int w) ∨ (∃ k, t = .float k))
    (d s : ByteArray) (o : Nat) : ∃ v, L.decode t d s o = .ok v := by
  rw [decode_leaf L t d s o hnp]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact readLeaf_isOk ht d o

private theorem readLeaf_congr {t : Ty} (ht : isScalarLeaf t = true) (d1 d2 : ByteArray) (o : Nat)
    (h : ∀ j, j < leafSize t → d1.get! (o + j) = d2.get! (o + j)) :
    readLeaf t d1 o = readLeaf t d2 o := by
  cases t with
  | int w =>
    simp only [readLeaf, leafSize] at h ⊢
    split
    · rw [getLE_congr d1 d2 o o _ h]
    · split
      · rw [getLE_congr d1 d2 o o 8 (fun j hj => h j (by omega)),
          getLE_congr d1 d2 (o + 8) (o + 8) _ (fun j hj => by simpa [Nat.add_assoc] using h (8 + j) (by omega))]
      · rfl
  | float k => cases k <;> (simp only [readLeaf, leafSize] at h ⊢; rw [getLE_congr d1 d2 o o _ h])
  | ptr _ _ => simp only [readLeaf, leafSize] at h ⊢; rw [getLE_congr d1 d2 o o _ h]
  | _ => simp [isScalarLeaf] at ht

private theorem decode_leaf_congr (L : Layout) {t : Ty} (ht : isScalarLeaf t = true)
    (d1 d2 s1 s2 : ByteArray) (o : Nat)
    (hd : ∀ j, j < leafSize t → d1.get! (o + j) = d2.get! (o + j))
    (hs : ∀ j, j < leafSize t → s1.get! (o + j) = s2.get! (o + j)) :
    L.decode t d1 s1 o = L.decode t d2 s2 o := by
  have hscalar : ∀ (hnp : (∃ w, t = .int w) ∨ (∃ k, t = .float k)),
      L.decode t d1 s1 o = L.decode t d2 s2 o := fun hnp => by
    rw [decode_leaf L _ d1 s1 o hnp, decode_leaf L _ d2 s2 o hnp,
      anyEq_congr s1 s2 o o stPoison (leafSize t) hs,
      anyEq_congr s1 s2 o o stUndef (leafSize t) hs, readLeaf_congr ht d1 d2 o hd]
  cases t with
  | int w => exact hscalar (.inl ⟨w, rfl⟩)
  | float k => exact hscalar (.inr ⟨k, rfl⟩)
  | ptr pt sp =>
    rw [decode_ptr L pt sp d1 s1 o, decode_ptr L pt sp d2 s2 o]
    have hd8 : ∀ j < 8, d1.get! (o + j) = d2.get! (o + j) := by simpa [leafSize] using hd
    have hs8 : ∀ j < 8, s1.get! (o + j) = s2.get! (o + j) := by simpa [leafSize] using hs
    have hpf : ptrFragOk d1 s1 o = ptrFragOk d2 s2 o := by
      unfold ptrFragOk
      rw [anyPtrFrag_congr s1 s2 o o 8 hs8, getLE_congr d1 d2 o o 8 hd8,
          allPtrFrag_congr s1 s2 o o _ 8 hs8]
    rw [anyEq_congr s1 s2 o o stPoison 8 hs8, anyEq_congr s1 s2 o o stUndef 8 hs8,
        hpf, readLeaf_congr ht d1 d2 o hd]
  | _ => simp [isScalarLeaf] at ht

private theorem get?_firstId_add {m : Mem} {i : Nat} (hi : i < m.allocs.size) :
    m.get? (firstId + i) = some m.allocs[i] := by
  simp [Mem.get?, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hi]

private theorem loc_ok_cases {m : Concrete.Priv} {q q' : Ptr} (hloc : m.loc q = .ok q') :
    (q.alloc < firstId ∧ q' = q) ∨
    (m.base ≤ q.alloc ∧ q.alloc < m.base + m.mem.allocs.size ∧ q' = ⟨q.alloc - m.base + firstId, q.off⟩) := by
  unfold Concrete.Priv.loc at hloc
  split at hloc
  · simp only [pure, Except.pure, Except.ok.injEq] at hloc; exact .inl ⟨by assumption, hloc.symm⟩
  · split at hloc
    · rename_i hrg; simp only [pure, Except.pure, Except.ok.injEq] at hloc
      exact .inr ⟨hrg.1, hrg.2, hloc.symm⟩
    · simp [Concrete.unsup] at hloc

private theorem loc_in_range_of_ge {m : Concrete.Priv} {q q' : Ptr}
    (hloc : m.loc q = .ok q') (hge : firstId ≤ q'.alloc) :
    m.base ≤ q.alloc ∧ q.alloc < m.base + m.mem.allocs.size ∧ q' = ⟨q.alloc - m.base + firstId, q.off⟩ := by
  rcases loc_ok_cases hloc with ⟨hlt, rfl⟩ | hrg
  · omega
  · exact hrg

private theorem load_store_flt_any (L : Layout) (m m' : Mem) (p : Ptr) (k : FKind) (b : UInt64)
    (h : m.store L (.float k) (.flt k b) p = .ok m') :
    ∃ bits', m'.load L (.float k) p = .ok (.flt k bits', false) := by
  obtain ⟨d, _, hl⟩ := load_store_leaf (x := b) (n := k.bits / 8)
    (i := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩) (by cases k <;> decide) h
    (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl
    (by simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, bind,
      Except.bind, pure, Except.pure])
    (decode_leaf L _ · · · (.inr ⟨k, rfl⟩))
  exact ⟨getLE d p.off.toNat (k.bits / 8), by rw [hl]; rfl⟩

private theorem PrivRel.load_leaf_eq {L : Layout} {m1 m2 : Mem} {t : Ty} {p : Ptr}
    (ht : isScalarLeaf t = true)
    (hacc : m2.access p (leafSize t) false = m1.access p (leafSize t) false)
    (hbytes : ∀ k o, m1.access p (leafSize t) false = .ok (k, o) →
      ∀ j, j < leafSize t →
        m2.allocs[k]!.data.get! (o + j) = m1.allocs[k]!.data.get! (o + j) ∧
        m2.allocs[k]!.state.get! (o + j) = m1.allocs[k]!.state.get! (o + j)) :
    m2.load L t p = m1.load L t p := by
  obtain ⟨i, hi, his⟩ := leaf_info_size L ht
  unfold Mem.load
  simp only [hi, his, hacc, bind, Except.bind]
  cases ha : m1.access p (leafSize t) false with
  | error e => rfl
  | ok ko =>
    obtain ⟨k, o⟩ := ko
    simp only [ha]
    have hb := hbytes k o ha
    rw [decode_leaf_congr L ht _ _ _ _ o (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2),
        anyEq_congr _ _ o o stUninit (leafSize t) (fun j hj => (hb j hj).2)]

private theorem PrivRel.store_preserves_slot {L V} {cm cm' : Concrete.Priv} {t : Ty} {v : Val}
    {q q' : Ptr} {info : Info} {sl : SSlot} {sv : SV}
    (hi : L.info t = .ok info)
    (hloc : cm.loc q = .ok q')
    (hst : cm.mem.store L t v q' = .ok cm'.mem)
    (hbase : cm'.base = cm.base)
    (hdisj : SSlot.overlaps q.alloc q.off info.size sl = false)
    (hleaf : isScalarLeaf sl.ty = true)
    (hsz : sl.size = leafSize sl.ty)
    (hslBase : cm.base ≤ sl.alloc)
    (hold : ∀ a, cm.mem.get? (sl.alloc - cm.base + firstId) = some a → a.live = true →
      ∃ v, cm.mem.load L sl.ty ⟨sl.alloc - cm.base + firstId, sl.off⟩ = .ok (v, false) ∧
        RegOK V sv v) :
    ∀ a, cm'.mem.get? (sl.alloc - cm'.base + firstId) = some a → a.live = true →
      ∃ v, cm'.mem.load L sl.ty ⟨sl.alloc - cm'.base + firstId, sl.off⟩ = .ok (v, false) ∧
        RegOK V sv v := by
  rw [hbase]
  intro a ha hlive
  have hsh := store_shape hst (sl.alloc - cm.base + firstId)
  rw [ha] at hsh
  cases ha0 : cm.mem.get? (sl.alloc - cm.base + firstId) with
  | none => simp [ha0] at hsh
  | some a0 =>
    simp only [ha0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsh
    have hlive0 : a0.live = true := hsh.2.symm ▸ hlive
    obtain ⟨v0, hld0, hrok⟩ := hold a0 ha0 hlive0
    refine ⟨v0, ?_, hrok⟩
    rw [← hld0]
    apply PrivRel.load_leaf_eq hleaf
    · have hacc1 := access_live cm'.mem ⟨sl.alloc - cm.base + firstId, sl.off⟩ (leafSize sl.ty) false a ha hlive
      have hacc2 := access_live cm.mem ⟨sl.alloc - cm.base + firstId, sl.off⟩ (leafSize sl.ty) false a0 ha0 hlive0
      rw [hacc1, hacc2, hsh.1]
    · intro k o hacc j hj
      obtain ⟨a1, ha1, _, h1, _, hk, ho⟩ := access_ok hacc
      have ha1' : a1 = a0 := by rw [ha0] at ha1; exact Option.some.inj ha1.symm
      rw [ha1'] at *
      have hdisj' : sl.alloc - cm.base + firstId ≠ q'.alloc ∨
          ((o + j : Nat) : Int) < q'.off ∨ q'.off + info.size ≤ (o + j : Nat) := by
        unfold SSlot.overlaps at hdisj
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq,
          beq_eq_false_iff_ne] at hdisj
        rcases loc_ok_cases hloc with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · left; omega
        · simp only at h1 ho ⊢
          rcases hdisj with hne | hlt | hge
          · left; omega
          · right; right; omega
          · right; left; omega
      have hfr := store_frame hst hi (sl.alloc - cm.base + firstId) (o + j) hdisj'
      rw [ha, ha0] at hfr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfr
      have hg1 : cm.mem.allocs[k]! = a0 := getElem!_of_getElem? (by rw [hk]; exact (get?_some ha0).2)
      have hg2 : cm'.mem.allocs[k]! = a := getElem!_of_getElem? (by rw [hk]; exact (get?_some ha).2)
      rw [hg1, hg2]
      exact hfr

private theorem updateSlots_mem {alloc : Nat} {off : Int} {sz : Nat} {sm : List SSlot} {sl' : SSlot}
    (h : sl' ∈ updateSlots alloc off sz sm) :
    ∃ sl ∈ sm,
      sl'.alloc = sl.alloc ∧ sl'.off = sl.off ∧ sl'.size = sl.size ∧ sl'.ty = sl.ty ∧
      SSlot.coveredBy alloc off sz sl = false ∧
      (∀ sv, sl'.val = some sv → sl.val = some sv ∧ SSlot.overlaps alloc off sz sl = false) := by
  unfold updateSlots at h
  rw [List.mem_filterMap] at h
  obtain ⟨sl, hsl, hmap⟩ := h
  split at hmap
  · cases hmap
  · rename_i hnc
    split at hmap
    · cases hmap
      exact ⟨sl, hsl, rfl, rfl, rfl, rfl, by simpa using hnc, fun sv hsv => by cases hsv⟩
    · rename_i hno
      cases hmap
      exact ⟨sl', hsl, rfl, rfl, rfl, rfl, by simpa using hnc, fun sv hsv => ⟨hsv, by simpa using hno⟩⟩

private theorem updateSlots_covers {alloc : Nat} {off : Int} {sz : Nat} {sm : List SSlot}
    {id : Nat} {j : Nat}
    (hout : id ≠ alloc ∨ (j : Int) < off ∨ off + sz ≤ j)
    (hnot : ∀ sl' ∈ updateSlots alloc off sz sm, sl'.alloc ≠ id ∨ (j : Int) < sl'.off ∨ sl'.off + sl'.size ≤ j) :
    ∀ sl ∈ sm, sl.alloc ≠ id ∨ (j : Int) < sl.off ∨ sl.off + sl.size ≤ j := by
  intro sl hsl
  by_cases hc : SSlot.coveredBy alloc off sz sl = true
  · unfold SSlot.coveredBy at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hout with hne | hlt | hge
    · left; omega
    · right; left; omega
    · right; right; omega
  · have hmem : (if SSlot.overlaps alloc off sz sl then { sl with val := none } else sl) ∈
        updateSlots alloc off sz sm := by
      unfold updateSlots
      rw [List.mem_filterMap]
      refine ⟨sl, hsl, ?_⟩
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    have h1 := hnot _ hmem
    split at h1 <;> exact h1

private theorem store_size_eq {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') : m'.allocs.size = m.allocs.size := by
  unfold Mem.store at h
  cases hi : L.info t with
  | error _ => simp [hi, bind, Except.bind] at h
  | ok info =>
    simp only [hi, bind, Except.bind] at h
    cases hac : m.access p info.size true with
    | error _ => simp [hac] at h
    | ok ko =>
      simp only [hac] at h
      cases he : L.encode t v info.size with
      | error _ => simp [he] at h
      | ok cs =>
        simp only [he, pure, Except.pure, Except.ok.injEq] at h
        subst h; simp

private theorem store_meta_eq {L : Layout} {m m' : Mem} {t : Ty} {v : Val} {p : Ptr}
    (h : m.store L t v p = .ok m') (i : Nat) (h1 : i < m.allocs.size) (h2 : i < m'.allocs.size) :
    m'.allocs[i].kind = m.allocs[i].kind ∧ m'.allocs[i].as = m.allocs[i].as ∧
    m'.allocs[i].size = m.allocs[i].size ∧ m'.allocs[i].live = m.allocs[i].live ∧
    m'.allocs[i].name = m.allocs[i].name := by
  obtain ⟨_, _, _, a, _, _, ha, _, _, _, hm⟩ := store_ok h
  have h1' := get?_firstId_add h1; have h2' := get?_firstId_add h2
  have hm' := hm (firstId + i); rw [h2'] at hm'
  split at hm'
  · rename_i heq; rw [← heq, h1'] at ha
    rw [Option.some.inj hm', Option.some.inj ha]; simp [Alloc.put, Alloc.size, size_copyIn]
  · rw [h1'] at hm'; rw [Option.some.inj hm']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem store_bytes_inside_eq {L : Layout} {m m' cm cm' : Mem} {t : Ty} {v : Val} {p : Ptr}
    {info : Info}
    (hi : L.info t = .ok info)
    (hst1 : m.store L t v p = .ok m') (hst2 : cm.store L t v p = .ok cm')
    (i : Nat) (h1 : i < m'.allocs.size) (h2 : i < cm'.allocs.size) (j : Nat)
    (hp : p.alloc = firstId + i) (hlo : p.off ≤ j) (hhi : (j : Int) < p.off + info.size) :
    cm'.allocs[i].data.get! j = m'.allocs[i].data.get! j ∧
    cm'.allocs[i].state.get! j = m'.allocs[i].state.get! j := by
  obtain ⟨i1, dc1, sc1, a1, hi1, he1, _, _, h1p, h2p, hm1⟩ := store_ok hst1
  obtain ⟨i2, dc2, sc2, a2, hi2, he2, _, _, _, h2q, hm2⟩ := store_ok hst2
  rw [hi] at hi1 hi2; cases hi1; cases hi2; rw [he1] at he2; cases he2
  have hm1' := hm1 (firstId + i); simp only [get?_firstId_add h1, hp, ↓reduceIte] at hm1'
  have hm2' := hm2 (firstId + i); simp only [get?_firstId_add h2, hp, ↓reduceIte] at hm2'
  have ha1sz : p.off.toNat + info.size ≤ a1.data.size := by simp [Alloc.size] at h2p; omega
  have ha2sz : p.off.toNat + info.size ≤ a2.data.size := by simp [Alloc.size] at h2q; omega
  rw [Option.some.inj hm1', Option.some.inj hm2']
  simp only [Alloc.put, get!_copyIn, a1.wf, a2.wf]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  exact ⟨rfl, rfl⟩

private theorem PrivRel.store_pair {L V} {m m' cm cm' : Concrete.Priv} {sm sm' : List SSlot}
    {t : Ty} {v1 v2 : Val} {q q' : Ptr} {info : Info}
    (h : PrivRel L V m sm cm)
    (hi : L.info t = .ok info)
    (hloc : m.loc q = .ok q')
    (hst1 : m.mem.store L t v1 q' = .ok m'.mem)
    (hst2 : cm.mem.store L t v2 q' = .ok cm'.mem)
    (hmbase : m'.base = m.base) (hcmbase : cm'.base = cm.base)
    (hsm'_sub : ∀ sl' ∈ updateSlots q.alloc q.off info.size sm, sl' ∈ sm')
    (hinside : ∀ i (h1 : i < m'.mem.allocs.size) (h2 : i < cm'.mem.allocs.size) (j : Nat),
      q'.alloc = firstId + i → q'.off ≤ j → (j : Int) < q'.off + info.size →
      (∀ sl ∈ sm', sl.alloc ≠ m'.base + i ∨ (j : Int) < sl.off ∨ sl.off + sl.size ≤ j) →
      cm'.mem.allocs[i].data.get! j = m'.mem.allocs[i].data.get! j ∧
      cm'.mem.allocs[i].state.get! j = m'.mem.allocs[i].state.get! j)
    (hslots : ∀ sl ∈ sm',
      isScalarLeaf sl.ty = true ∧ sl.size = leafSize sl.ty ∧
      m'.base ≤ sl.alloc ∧ sl.alloc < m'.base + m'.mem.allocs.size ∧
      (∀ sv, sl.val = some sv →
        ∀ a, cm'.mem.get? (sl.alloc - cm'.base + firstId) = some a → a.live = true →
          ∃ v, cm'.mem.load L sl.ty ⟨sl.alloc - cm'.base + firstId, sl.off⟩ = .ok (v, false) ∧
            RegOK V sv v)) :
    PrivRel L V m' sm' cm' := by
  have hsz1 := store_size_eq hst1
  have hsz2 := store_size_eq hst2
  refine ⟨by rw [hcmbase, hmbase, h.base], by rw [hsz2, hsz1, h.size], ?_, ?_, hslots⟩
  · intro i h1 h2
    have h1' : i < m.mem.allocs.size := hsz1 ▸ h1
    have h2' : i < cm.mem.allocs.size := hsz2 ▸ h2
    have hm1 := store_meta_eq hst1 i h1' h1
    have hm2 := store_meta_eq hst2 i h2' h2
    have hm0 := h.meta_ i h1' h2'
    exact ⟨by rw [hm2.1, hm1.1, hm0.1], by rw [hm2.2.1, hm1.2.1, hm0.2.1],
      by rw [hm2.2.2.1, hm1.2.2.1, hm0.2.2.1], by rw [hm2.2.2.2.1, hm1.2.2.2.1, hm0.2.2.2.1],
      by rw [hm2.2.2.2.2, hm1.2.2.2.2, hm0.2.2.2.2]⟩
  · intro i h1 h2 j hnot
    by_cases hin : q'.alloc = firstId + i ∧ q'.off ≤ j ∧ (j : Int) < q'.off + info.size
    · exact hinside i h1 h2 j hin.1 hin.2.1 hin.2.2 hnot
    · have hd : firstId + i ≠ q'.alloc ∨ (j : Int) < q'.off ∨ q'.off + info.size ≤ j := by omega
      have hfr1 := store_frame hst1 hi (firstId + i) j hd
      have hfr2 := store_frame hst2 hi (firstId + i) j hd
      have h1' : i < m.mem.allocs.size := hsz1 ▸ h1
      have h2' : i < cm.mem.allocs.size := hsz2 ▸ h2
      rw [get?_firstId_add h1, get?_firstId_add h1'] at hfr1
      rw [get?_firstId_add h2, get?_firstId_add h2'] at hfr2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfr1 hfr2
      rw [hfr1.1, hfr1.2, hfr2.1, hfr2.2]
      apply h.bytes i h1' h2' j
      obtain ⟨_, _, _, _, _, _, ha1, _, _, _, _⟩ := store_ok hst1
      obtain ⟨_, _, rfl⟩ := loc_in_range_of_ge hloc (get?_some ha1).1
      have hout : m.base + i ≠ q.alloc ∨ (j : Int) < q.off ∨ q.off + info.size ≤ j := by
        simp only at hd; rcases hd with hne | hlt | hge
        · left; omega
        · right; left; exact hlt
        · right; right; exact hge
      exact updateSlots_covers hout (fun sl' hsl' => hmbase ▸ hnot sl' (hsm'_sub sl' hsl'))

private theorem PrivRel.store_ok_of_same_encode {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    {t : Ty} {v1 v2 : Val} {q' : Ptr} {info : Info} {m' : Mem}
    (h : PrivRel L V m sm cm) (hi : L.info t = .ok info)
    (hst1 : m.mem.store L t v1 q' = .ok m')
    (henc : (L.encode t v2 info.size).isOk = true) :
    ∃ cm', cm.mem.store L t v2 q' = .ok cm' := by
  obtain ⟨i1, _, _, _, hi1, _, _, _, _, _, _⟩ := store_ok hst1
  rw [hi] at hi1; cases hi1
  unfold Mem.store at hst1 ⊢
  simp only [hi, bind, Except.bind] at hst1 ⊢
  rw [h.access_eq]
  cases hac : m.mem.access q' info.size true with
  | error e => simp [hac] at hst1
  | ok ko =>
    cases he2 : L.encode t v2 info.size with
    | error e => simp [he2, Except.isOk, Except.toBool] at henc
    | ok cs => exact ⟨_, rfl⟩

private theorem encode_int_ok (L : Layout) {w : Nat} (hw : w ≤ 64) (x : UInt64) :
    (L.encode (.int w) (.int w x) ((w + 7) / 8)).isOk = true := by
  simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits, hw,
    bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

private theorem encode_flt_ok (L : Layout) (k : FKind) (x : UInt64) :
    (L.encode (.float k) (.flt k x) (k.bits / 8)).isOk = true := by
  simp [Layout.encode, layoutFuel, Layout.writeF, Layout.resolve, leafBits,
    bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

private theorem loc_in_range_of_store {m : Concrete.Priv} {L : Layout} {t : Ty} {v : Val}
    {q q' : Ptr} {m' : Mem}
    (hloc : m.loc q = .ok q') (hst : m.mem.store L t v q' = .ok m') :
    m.base ≤ q.alloc ∧ q.alloc < m.base + m.mem.allocs.size ∧ q' = ⟨q.alloc - m.base + firstId, q.off⟩ :=
  let ⟨_, _, _, _, _, _, ha, _, _, _, _⟩ := store_ok hst; loc_in_range_of_ge hloc (get?_some ha).1

private theorem PrivRel.old_slots_ok {L V} {m m' cm cm' : Concrete.Priv} {sm : List SSlot}
    {t : Ty} {v : Val} {q q' : Ptr} {info : Info}
    (h : PrivRel L V m sm cm) (hi : L.info t = .ok info)
    (hloc : m.loc q = .ok q') (hst2 : cm.mem.store L t v q' = .ok cm'.mem)
    (hcmbase : cm'.base = cm.base) (hmbase : m'.base = m.base) (hsz1 : m'.mem.allocs.size = m.mem.allocs.size) :
    ∀ sl' ∈ updateSlots q.alloc q.off info.size sm,
      isScalarLeaf sl'.ty = true ∧ sl'.size = leafSize sl'.ty ∧
      m'.base ≤ sl'.alloc ∧ sl'.alloc < m'.base + m'.mem.allocs.size ∧
      (∀ sv, sl'.val = some sv →
        ∀ a, cm'.mem.get? (sl'.alloc - cm'.base + firstId) = some a → a.live = true →
          ∃ v, cm'.mem.load L sl'.ty ⟨sl'.alloc - cm'.base + firstId, sl'.off⟩ = .ok (v, false) ∧
            RegOK V sv v) := by
  intro sl' hsl'
  obtain ⟨sl, hsl, ha, ho, hsz, hty, _, hval⟩ := updateSlots_mem hsl'
  obtain ⟨hlf, hssz, hb1, hb2, hld⟩ := h.slots sl hsl
  refine ⟨hty ▸ hlf, by rw [hsz, hty]; exact hssz, by rw [hmbase, ha]; exact hb1,
    by rw [hmbase, hsz1, ha]; exact hb2, fun sv hsv => ?_⟩
  obtain ⟨hsv0, hdisj⟩ := hval sv hsv
  rw [ha, ho, hty]
  exact PrivRel.store_preserves_slot hi (h.loc_eq q ▸ hloc) hst2 hcmbase hdisj hlf hssz
    (h.base ▸ hb1) (hld sv hsv0)

private theorem PrivRel.slots_of_eq {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    {mm' cmm' : Mem} (h : PrivRel L V m sm cm) (hsz : m.mem.allocs.size ≤ mm'.allocs.size)
    (hget : ∀ sl ∈ sm, ∀ a, cmm'.get? (sl.alloc - cm.base + firstId) = some a → a.live = true →
      cm.mem.get? (sl.alloc - cm.base + firstId) = some a ∧
        cmm'.allocs[sl.alloc - cm.base]! = cm.mem.allocs[sl.alloc - cm.base]!) :
    ∀ sl ∈ sm,
      isScalarLeaf sl.ty = true ∧ sl.size = leafSize sl.ty ∧
      m.base ≤ sl.alloc ∧ sl.alloc < m.base + mm'.allocs.size ∧
      (∀ sv, sl.val = some sv →
        ∀ a, cmm'.get? (sl.alloc - cm.base + firstId) = some a → a.live = true →
          ∃ v, cmm'.load L sl.ty ⟨sl.alloc - cm.base + firstId, sl.off⟩ = .ok (v, false) ∧
            RegOK V sv v) := by
  intro sl hsl
  obtain ⟨hlf, hssz, hb1, hb2, hld⟩ := h.slots sl hsl
  refine ⟨hlf, hssz, hb1, by omega, fun sv hsv a ha' hlive => ?_⟩
  obtain ⟨ha0, halloc⟩ := hget sl hsl a ha' hlive
  obtain ⟨v, hv, hrok⟩ := hld sv hsv a ha0 hlive
  refine ⟨v, ?_, hrok⟩; rw [← hv]
  apply PrivRel.load_leaf_eq hlf
  · have hacc1 := access_live cmm' ⟨sl.alloc - cm.base + firstId, sl.off⟩ (leafSize sl.ty) false a ha' hlive
    have hacc2 := access_live cm.mem ⟨sl.alloc - cm.base + firstId, sl.off⟩ (leafSize sl.ty) false a ha0 hlive
    rw [hacc1, hacc2]
  · intro idx o hacc j _
    obtain ⟨_, _, _, _, _, hidx, _⟩ := access_ok hacc
    dsimp only at hidx
    have hidx' : idx = sl.alloc - cm.base := by omega
    rw [hidx', halloc]; exact ⟨rfl, rfl⟩

private theorem PrivRel.modify_ok {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    {k : Nat} {fm fc : Alloc → Alloc} (h : PrivRel L V m sm cm)
    (hmeta : ∀ (h1 : k < m.mem.allocs.size) (h2 : k < cm.mem.allocs.size),
      (fc cm.mem.allocs[k]).kind = (fm m.mem.allocs[k]).kind ∧
      (fc cm.mem.allocs[k]).as = (fm m.mem.allocs[k]).as ∧
      (fc cm.mem.allocs[k]).size = (fm m.mem.allocs[k]).size ∧
      (fc cm.mem.allocs[k]).live = (fm m.mem.allocs[k]).live ∧
      (fc cm.mem.allocs[k]).name = (fm m.mem.allocs[k]).name)
    (hbytes : ∀ (h1 : k < m.mem.allocs.size) (h2 : k < cm.mem.allocs.size) (j : Nat),
      (∀ sl ∈ sm, sl.alloc ≠ m.base + k ∨ (j : Int) < sl.off ∨ sl.off + sl.size ≤ j) →
        (fc cm.mem.allocs[k]).data.get! j = (fm m.mem.allocs[k]).data.get! j ∧
        (fc cm.mem.allocs[k]).state.get! j = (fm m.mem.allocs[k]).state.get! j)
    (hslot_ne : ∀ sl ∈ sm, ∀ (hlt : k < cm.mem.allocs.size),
      sl.alloc - cm.base = k → (fc cm.mem.allocs[k]).live = false) :
    PrivRel L V { m with mem := { allocs := m.mem.allocs.modify k fm } }
      sm { cm with mem := { allocs := cm.mem.allocs.modify k fc } } := by
  have hszm : (m.mem.allocs.modify k fm).size = m.mem.allocs.size := Array.size_modify
  have hszc : (cm.mem.allocs.modify k fc).size = cm.mem.allocs.size := Array.size_modify
  refine ⟨h.base, by rw [hszc, hszm, h.size], ?_, ?_, ?_⟩
  · intro i h1 h2
    have hi1 : i < m.mem.allocs.size := hszm ▸ h1; have hi2 : i < cm.mem.allocs.size := hszc ▸ h2
    simp only [Array.getElem_modify]; split
    · rename_i heq; subst heq; exact hmeta hi1 hi2
    · exact h.meta_ i hi1 hi2
  · intro i h1 h2 j hnot
    have hi1 : i < m.mem.allocs.size := hszm ▸ h1; have hi2 : i < cm.mem.allocs.size := hszc ▸ h2
    simp only [Array.getElem_modify]; split
    · rename_i heq; subst heq; exact hbytes hi1 hi2 j hnot
    · exact h.bytes i hi1 hi2 j hnot
  · refine PrivRel.slots_of_eq (m := m) (cm := cm) (mm' := { allocs := m.mem.allocs.modify k fm })
      (cmm' := { allocs := cm.mem.allocs.modify k fc }) h (by rw [hszm]; exact Nat.le_refl _) fun sl hsl a ha hlive => ?_
    obtain ⟨_, _, hb1, hb2, _⟩ := h.slots sl hsl
    have hlt : sl.alloc - cm.base < cm.mem.allocs.size := by rw [h.base, h.size]; omega
    have hne : k ≠ sl.alloc - cm.base := fun heq => by
      have ha' := ha; rw [Nat.add_comm, get?_firstId_add (by rw [hszc]; exact hlt)] at ha'
      simp only [Array.getElem_modify, heq, ↓reduceIte, Option.some.injEq] at ha'
      have hfl := hslot_ne sl hsl (heq ▸ hlt) heq.symm
      rw [← ha'] at hlive; simp only [← heq] at hlive; rw [hfl] at hlive; cases hlive
    rw [Nat.add_comm, get?_firstId_add (by rw [hszc]; exact hlt)] at ha
    simp only [Array.getElem_modify, hne, ↓reduceIte, Option.some.injEq] at ha
    refine ⟨by rw [Nat.add_comm, get?_firstId_add hlt]; simp [ha], ?_⟩
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [hszc]; exact hlt), Array.getElem?_eq_getElem hlt,
      Array.getElem_modify, hne, ↓reduceIte]

private theorem PrivRel.kill_ok {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    (h : PrivRel L V m sm cm) (k : Nat) :
    PrivRel L V { m with mem := { allocs := m.mem.allocs.modify k fun a => { a with live := false } } }
      sm { cm with mem := { allocs := cm.mem.allocs.modify k fun a => { a with live := false } } } :=
  PrivRel.modify_ok h
    (fun h1 h2 => let hm := h.meta_ k h1 h2; ⟨hm.1, hm.2.1, hm.2.2.1, rfl, hm.2.2.2.2⟩)
    (fun h1 h2 j hnot => h.bytes k h1 h2 j hnot) (fun _ _ _ _ => rfl)

private theorem isNoopExt_split {name : String} (h : isNoopExt name = true) :
    ∃ b rest, name.splitOn "." = "llvm" :: b :: rest ∧ (b == "assume" || b == "dbg") = true := by
  unfold isNoopExt at h; split at h
  · rename_i b rest hsp; exact ⟨b, rest, hsp, h⟩
  · cases h

private theorem lifetimeDir_split {name : String} {d : Bool} (h : lifetimeDir name = some d) :
    ∃ dir rest, name.splitOn "." = "llvm" :: "lifetime" :: dir :: rest ∧ (dir == "start") = d := by
  unfold lifetimeDir at h; split at h
  · rename_i dir rest hsp; cases h; exact ⟨dir, rest, hsp, rfl⟩
  · cases h

private theorem set_set_eq_modify {α : Type} [Inhabited α] (xs : Array α) (k : Nat) (x : α)
    (hk : k < xs.size) : (xs.set! k default).set! k x = xs.modify k (fun _ => x) := by
  apply Array.ext (by simp)
  intro i hi1 hi2
  have hi : i < xs.size := by simpa using hi2
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_modify]
  rw [Array.getElem_setIfInBounds (by simp; exact hi)]
  split
  · rfl
  · rename_i hne; rw [Array.getElem_setIfInBounds hi, ite_eq_right hne]

private theorem PrivRel.setBytes_same_alloc {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    {k : Nat} {f g : ByteArray → ByteArray} {live : Option Bool}
    (h : PrivRel L V m sm cm) (hk1 : k < m.mem.allocs.size) (hk2 : k < cm.mem.allocs.size)
    (heq : cm.mem.allocs[k] = m.mem.allocs[k])
    (hclean : ∀ sl ∈ sm, sl.alloc ≠ m.base + k) :
    (∀ m1, Concrete.setBytes m.mem k f g live = .ok m1 →
      ∃ cm1, Concrete.setBytes cm.mem k f g live = .ok cm1 ∧
        PrivRel L V { m with mem := m1 } sm { cm with mem := cm1 }) ∧
    (∀ e, Concrete.setBytes m.mem k f g live = .error e →
      Concrete.setBytes cm.mem k f g live = .error e) := by
  have hget1 : m.mem.allocs[k]! = m.mem.allocs[k] := getElem!_of_getElem? (Array.getElem?_eq_getElem hk1)
  have hget2 : cm.mem.allocs[k]! = m.mem.allocs[k] := by
    rw [getElem!_of_getElem? (Array.getElem?_eq_getElem hk2), heq]
  unfold Concrete.setBytes; rw [hget1, hget2]
  cases ha : m.mem.allocs[k] with | mk kind sp data state lv name wf =>
  simp only; split
  · rename_i hwf
    refine ⟨fun m1 hm1 => ?_, fun e he => by simp [pure, Except.pure] at he⟩
    simp only [pure, Except.pure, Except.ok.injEq] at hm1; subst hm1
    let a' : Alloc := ⟨kind, sp, f data, g state, live.getD lv, name, hwf⟩
    refine ⟨{ allocs := (cm.mem.allocs.set! k default).set! k a' }, rfl, ?_⟩
    rw [set_set_eq_modify m.mem.allocs k a' hk1, set_set_eq_modify cm.mem.allocs k a' hk2]
    exact PrivRel.modify_ok h (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun sl hsl _ heq' => absurd (by rw [h.base] at heq'; have := (h.slots sl hsl).2.2.1; omega) (hclean sl hsl))
  · exact ⟨fun _ hm1 => by simp [Concrete.unsup] at hm1, fun _ he => he⟩

private theorem PrivRel.store_sym_ok {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    {ty : Ty} {info : Info} {v1 v2 : Val} {as : Nat} {q : Ptr} {sv : SV} {m' : Concrete.Priv}
    (h : PrivRel L V m sm cm)
    (hi : L.info ty = .ok info) (hleaf : isScalarLeaf ty = true) (hsz : info.size = leafSize ty)
    (henc : (L.encode ty v2 info.size).isOk = true)
    (hld_new : ∀ cmm' q', cm.mem.store L ty v2 q' = .ok cmm' →
      ∃ v, cmm'.load L ty q' = .ok (v, false) ∧ RegOK V sv v)
    (hst : (do pure { m with mem := ← (Mem.store L m.mem ty v1 (← m.loc q)).mapError m.fault }) = .ok m') :
    ∃ cm', (do pure { cm with mem := ← (Mem.store L cm.mem ty v2 (← cm.loc q)).mapError cm.fault }) = .ok cm' ∧
      PrivRel L V m' (⟨q.alloc, q.off, info.size, ty, some sv⟩ :: updateSlots q.alloc q.off info.size sm) cm' := by
  cases hloc : m.loc q with
  | error e => simp [hloc, bind, Except.bind] at hst
  | ok q' =>
    simp only [hloc, bind, Except.bind] at hst
    cases hms : m.mem.store L ty v1 q' with
    | error e => simp [hms, Except.mapError] at hst
    | ok mm' =>
      simp only [hms, Except.mapError, pure, Except.pure, Except.ok.injEq] at hst; subst hst
      obtain ⟨cmm', hcms⟩ := PrivRel.store_ok_of_same_encode (v2 := v2) h hi hms henc
      obtain ⟨hqb1, hqb2, hqeq⟩ := loc_in_range_of_store hloc hms
      refine ⟨{ cm with mem := cmm' },
        by simp [h.loc_eq, hloc, hcms, Except.mapError, bind, Except.bind, pure, Except.pure], ?_⟩
      refine PrivRel.store_pair h hi hloc hms hcms rfl rfl (fun _ hs => List.mem_cons_of_mem _ hs)
        (fun i _ _ j hp hlo hhi hnot => by
          have h0 := hnot ⟨q.alloc, q.off, info.size, ty, some sv⟩ (by simp)
          simp only [hqeq] at hp hlo hhi h0; omega) ?_
      intro sl' hsl'
      rcases List.mem_cons.mp hsl' with rfl | hsl'
      · refine ⟨hleaf, hsz, hqb1, by rw [store_size_eq hms]; exact hqb2, fun sv' hsv _ _ _ => ?_⟩
        cases hsv; obtain ⟨v, hld, hrok⟩ := hld_new cmm' q' hcms
        rw [hqeq, ← h.base] at hld; exact ⟨v, hld, hrok⟩
      · exact PrivRel.old_slots_ok (m' := { m with mem := mm' }) (cm' := { cm with mem := cmm' })
          h hi hloc hcms rfl rfl (store_size_eq hms) sl' hsl'

private theorem PrivRel.store_sym_err {L V} {m cm : Concrete.Priv} {sm : List SSlot}
    {ty : Ty} {info : Info} {v1 v2 : Val} {q : Ptr} {f : Fault}
    (h : PrivRel L V m sm cm)
    (hi : L.info ty = .ok info) (henc : (L.encode ty v1 info.size).isOk = true)
    (hst : (do pure { m with mem := ← (Mem.store L m.mem ty v1 (← m.loc q)).mapError m.fault }) = .error f) :
    (do pure { cm with mem := ← (Mem.store L cm.mem ty v2 (← cm.loc q)).mapError cm.fault }) = .error f := by
  have hfe : cm.fault = m.fault := funext h.fault_eq
  rw [h.loc_eq, hfe]
  cases hloc : m.loc q with
  | error e => simp [hloc, bind, Except.bind] at hst ⊢; exact hst
  | ok q' =>
    simp only [hloc, bind, Except.bind] at hst ⊢; unfold Mem.store at hst ⊢
    simp only [hi, bind, Except.bind, h.access_eq] at hst ⊢
    cases hac : m.mem.access q' info.size true with
    | error e => simp [hac, Except.mapError] at hst ⊢; exact hst
    | ok ko =>
      cases he1 : L.encode ty v1 info.size with
      | error e => simp [he1, Except.isOk, Except.toBool] at henc
      | ok cs => simp [hac, he1, Except.mapError, pure, Except.pure] at hst

private theorem PrivRel.call_lifetime_pair {L ftz V} {m cm : Concrete.Priv} {sm : List SSlot}
    {ctx} {name : String} {rty : Ty} {vs : Array Val} {d : Bool}
    (h : PrivRel L V m sm cm) (hdir : lifetimeDir name = some d)
    (hstep : ∀ (xs : Array Val) (sz : UInt64) (p : Ptr),
      vs.mapM m.val = .ok xs →
      (match (xs[1]? : Option Val) with | some (.ptr _ p') => (pure p' : R Ptr) | _ => Concrete.unsup s!"{name}: pointer operand") = .ok p →
      ¬ p.alloc < firstId →
      ∀ (hi : p.alloc - firstId < m.mem.allocs.size) (hi' : p.alloc - firstId < cm.mem.allocs.size),
      (m.mem.allocs[p.alloc - firstId].kind != .alloca) = false →
      (∀ m', (do let m0 ← (Concrete.lifetime m.mem d sz p >>= fun m' => pure ((none : Option Val), m')).mapError m.fault; pure (m0.1, { m with mem := m0.2 })) = .ok (none, m') →
        ∃ cm', (do let m0 ← (Concrete.lifetime cm.mem d sz p >>= fun m' => pure ((none : Option Val), m')).mapError m.fault; pure (m0.1, { cm with mem := m0.2 })) = .ok (none, cm') ∧ PrivRel L V m' sm cm') ∧
      (∀ f, (do let m0 ← (Concrete.lifetime m.mem d sz p >>= fun m' => pure ((none : Option Val), m')).mapError m.fault; pure (m0.1, { m with mem := m0.2 })) = .error f →
        (do let m0 ← (Concrete.lifetime cm.mem d sz p >>= fun m' => pure ((none : Option Val), m')).mapError m.fault; pure (m0.1, { cm with mem := m0.2 })) = .error f)) :
    (∀ m', (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM m.val) m.mem).mapError m.fault; pure (r0, { m with mem := m0 })) = .ok (none, m') →
      ∃ cm', (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM cm.val) cm.mem).mapError cm.fault; pure (r0, { cm with mem := m0 })) = .ok (none, cm') ∧ PrivRel L V m' sm cm') ∧
    (∀ f, (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM m.val) m.mem).mapError m.fault; pure (r0, { m with mem := m0 })) = .error f →
      (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM cm.val) cm.mem).mapError cm.fault; pure (r0, { cm with mem := m0 })) = .error f) := by
  obtain ⟨dir, rest, hsp, hd⟩ := lifetimeDir_split hdir
  have hfe : cm.fault = m.fault := funext h.fault_eq
  rw [h.mapM_val_eq, hfe]
  cases hv : vs.mapM m.val with
  | error _ => exact ⟨fun _ hm => by simp [bind, Except.bind] at hm, fun _ hf => by simp [bind, Except.bind] at hf ⊢; exact hf⟩
  | ok xs =>
    simp only [bind, Except.bind]
    have hcc : ∀ (mm : Mem), Concrete.call L ftz ctx name rty xs mm =
        ((match (xs[0]? : Option Val) with | some (.int _ x) => pure x | _ => Concrete.unsup s!"{name}: integer operand") >>= fun sz =>
         (match (xs[1]? : Option Val) with | some (.ptr _ p) => pure p | _ => Concrete.unsup s!"{name}: pointer operand") >>= fun p =>
         Concrete.lifetime mm d sz p >>= fun m' => pure (none, m')) := by
      intro mm; simp only [Concrete.call, hsp, hd]; rfl
    rw [hcc m.mem, hcc cm.mem]
    cases hsz : (match (xs[0]? : Option Val) with | some (.int _ x) => pure x | _ => Concrete.unsup s!"{name}: integer operand" : R UInt64) with
    | error _ => exact ⟨fun _ hm => by simp [bind, Except.bind, Except.mapError] at hm, fun _ hf => by simp [bind, Except.bind, Except.mapError] at hf ⊢; exact hf⟩
    | ok sz =>
      cases hp : (match (xs[1]? : Option Val) with | some (.ptr _ p) => pure p | _ => Concrete.unsup s!"{name}: pointer operand" : R Ptr) with
      | error _ => exact ⟨fun _ hm => by simp [bind, Except.bind, Except.mapError] at hm, fun _ hf => by simp [bind, Except.bind, Except.mapError] at hf ⊢; exact hf⟩
      | ok p =>
        simp only [bind, Except.bind]
        by_cases hlt : p.alloc < firstId
        · simp [Concrete.lifetime, Mem.get?, hlt, pure, Except.pure, Except.mapError]; exact h
        · by_cases hi : p.alloc - firstId < m.mem.allocs.size
          · have hi' : p.alloc - firstId < cm.mem.allocs.size := h.size ▸ hi
            by_cases halloc : (m.mem.allocs[p.alloc - firstId].kind != .alloca) = true
            · simp [Concrete.lifetime, Mem.get?, hlt, Array.getElem?_eq_getElem hi,
                Array.getElem?_eq_getElem hi', (h.meta_ _ hi hi').1, halloc, pure, Except.pure, Except.mapError]
              exact h
            · exact hstep xs sz p hv hp hlt hi hi' (Bool.eq_false_iff.mpr halloc)
          · have hi' : ¬ p.alloc - firstId < cm.mem.allocs.size := h.size ▸ hi
            simp [Concrete.lifetime, Mem.get?, hlt, Array.getElem?_eq_none (Nat.le_of_not_lt hi),
              Array.getElem?_eq_none (Nat.le_of_not_lt hi'), pure, Except.pure, Except.mapError]
            exact h

/-- The concrete private-memory primitives satisfy `PrivOK`. -/
def privOK_concrete (L : Layout) (ftz : Bool) : PrivOK (Concrete.ops L ftz) L where
  rel := PrivRel L
  refl V m := ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ h => by cases h⟩
  empty_eq V m cm h := by
    cases m with | mk bm mm =>
    cases cm with | mk bcm mcm =>
    have hb : bcm = bm := h.base
    subst hb
    congr 1
    cases mm with | mk am =>
    cases mcm with | mk acm =>
    congr 1
    apply Array.ext h.size
    intro i hi2 hi1
    have hm := h.meta_ i hi1 hi2
    exact alloc_ext hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
      (fun j => h.bytes i hi1 hi2 j (fun _ hmem => by cases hmem))
  alloca_ok V m sm cm ty n al m' ptr h ha := by
    change (L.info ty >>= fun info =>
      if m.mem.allocs.size ≥ Concrete.privMax then Concrete.unsup s!"more than {Concrete.privMax} allocas in a thread"
      else let (m1, p) := m.mem.alloc .alloca 0 (info.alloc * n)
           pure ({ m with mem := m1 }, .ptr 0 ⟨p.alloc - firstId + m.base, 0⟩)) = .ok (m', ptr) at ha
    cases hi : L.info ty with
    | error e => simp [hi, bind, Except.bind] at ha
    | ok info =>
      simp only [hi, bind, Except.bind] at ha
      split at ha
      · simp [Concrete.unsup] at ha
      · rename_i hlt
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        refine ⟨{ cm with mem := (cm.mem.alloc .alloca 0 (info.alloc * n)).1 }, ?_, ?_⟩
        · change (L.info ty >>= fun info =>
            if cm.mem.allocs.size ≥ Concrete.privMax then Concrete.unsup s!"more than {Concrete.privMax} allocas in a thread"
            else let (m1, p) := cm.mem.alloc .alloca 0 (info.alloc * n)
                 pure ({ cm with mem := m1 }, Val.ptr 0 ⟨p.alloc - firstId + cm.base, 0⟩)) = _
          simp only [hi, h.size, h.base, hlt, ↓reduceIte, bind, Except.bind, pure, Except.pure, Mem.alloc]
        · let aNew : Alloc :=
            { kind := .alloca, as := 0, data := zeros (info.alloc * n),
              state := zeros (info.alloc * n), wf := by simp [zeros] }
          refine ⟨h.base, by simp [Mem.alloc, h.size], ?_, ?_, ?_⟩
          · intro i h1 h2
            simp only [Mem.alloc, Array.size_push] at h1 h2 ⊢
            by_cases hlast : i = m.mem.allocs.size
            · subst hlast
              have hc : (cm.mem.allocs.push aNew)[m.mem.allocs.size]'(by simp [h.size]) = aNew := by
                simp only [← h.size]; exact Array.getElem_push_eq
              have hm' : (m.mem.allocs.push aNew)[m.mem.allocs.size]'(by simp) = aNew := Array.getElem_push_eq
              exact ⟨by rw [hc, hm'], by rw [hc, hm'], by rw [hc, hm'], by rw [hc, hm'], by rw [hc, hm']⟩
            · have hi1 : i < m.mem.allocs.size := by omega
              have hi2 : i < cm.mem.allocs.size := h.size ▸ hi1
              simp only [Array.getElem_push_lt hi1, Array.getElem_push_lt hi2]; exact h.meta_ i hi1 hi2
          · intro i h1 h2 j hnot
            simp only [Mem.alloc, Array.size_push] at h1 h2 ⊢
            by_cases hlast : i = m.mem.allocs.size
            · subst hlast
              have hc : (cm.mem.allocs.push aNew)[m.mem.allocs.size]'(by simp [h.size]) = aNew := by
                simp only [← h.size]; exact Array.getElem_push_eq
              have hm' : (m.mem.allocs.push aNew)[m.mem.allocs.size]'(by simp) = aNew := Array.getElem_push_eq
              exact ⟨by rw [hc, hm'], by rw [hc, hm']⟩
            · have hi1 : i < m.mem.allocs.size := by omega
              have hi2 : i < cm.mem.allocs.size := h.size ▸ hi1
              simp only [Array.getElem_push_lt hi1, Array.getElem_push_lt hi2]; exact h.bytes i hi1 hi2 j hnot
          · refine PrivRel.slots_of_eq (m := m) (cm := cm) (mm' := (m.mem.alloc .alloca 0 (info.alloc * n)).1)
              (cmm' := (cm.mem.alloc .alloca 0 (info.alloc * n)).1) h (by simp [Mem.alloc]) fun sl hsl a ha' _ => ?_
            obtain ⟨_, _, hb1, hb2, _⟩ := h.slots sl hsl
            have hlt' : sl.alloc - cm.base < cm.mem.allocs.size := by rw [h.base, h.size]; omega
            rw [Nat.add_comm, get?_firstId_add (by simp [Mem.alloc]; omega)] at ha'
            simp only [Mem.alloc, Array.getElem_push_lt hlt', Option.some.injEq] at ha'
            refine ⟨by rw [Nat.add_comm, get?_firstId_add hlt']; simp [ha'], ?_⟩
            simp only [Mem.alloc, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
              Array.getElem?_push_lt hlt', Array.getElem?_eq_getElem hlt']
  alloca_err V m sm cm ty n al f h ha := by
    change (L.info ty >>= fun info =>
      if m.mem.allocs.size ≥ Concrete.privMax then Concrete.unsup s!"more than {Concrete.privMax} allocas in a thread"
      else let (m1, p) := m.mem.alloc .alloca 0 (info.alloc * n)
           pure ({ m with mem := m1 }, Val.ptr 0 ⟨p.alloc - firstId + m.base, 0⟩)) = .error f at ha
    change (L.info ty >>= fun info =>
      if cm.mem.allocs.size ≥ Concrete.privMax then Concrete.unsup s!"more than {Concrete.privMax} allocas in a thread"
      else let (m1, p) := cm.mem.alloc .alloca 0 (info.alloc * n)
           pure ({ cm with mem := m1 }, Val.ptr 0 ⟨p.alloc - firstId + cm.base, 0⟩)) = .error f
    rw [h.size, h.base]
    cases hi : L.info ty with
    | error e => simp [hi, bind, Except.bind] at ha ⊢; exact ha
    | ok info =>
      simp only [hi, bind, Except.bind] at ha ⊢
      split at ha <;> simp_all [Concrete.unsup, pure, Except.pure]
  free_ok V m sm cm ptr h := by
    cases ptr with
    | ptr as p =>
      change PrivRel L V (match m.loc p with | .ok q => { m with mem := m.mem.kill q.alloc } | .error _ => m)
        sm (match cm.loc p with | .ok q => { cm with mem := cm.mem.kill q.alloc } | .error _ => cm)
      rw [h.loc_eq p]
      cases hloc : m.loc p with
      | error _ => exact h
      | ok q =>
        simp only [Mem.kill]
        by_cases hge : q.alloc < firstId
        · simp [hge]; exact h
        · simp only [hge, ↓reduceIte]
          exact PrivRel.kill_ok h (q.alloc - firstId)
    | _ => exact h
  load_slot V m sm cm ty as q al sl sv h hsl ha ho ht hsv hok := by
    obtain ⟨hlf, _, hb1, hb2, hld⟩ := h.slots sl hsl
    cases q with | mk qa qo =>
    dsimp only at ha ho
    subst ha; subst ho; subst ht
    change (do pure (← (Mem.load L m.mem sl.ty (← m.loc ⟨sl.alloc, sl.off⟩)).mapError m.fault).1).isOk = true at hok
    change ∃ v, (do pure (← (Mem.load L cm.mem sl.ty (← cm.loc ⟨sl.alloc, sl.off⟩)).mapError cm.fault).1) = .ok v ∧ RegOK V sv v
    rw [h.loc_eq]
    have hloc : m.loc ⟨sl.alloc, sl.off⟩ = .ok ⟨sl.alloc - cm.base + firstId, sl.off⟩ := by
      unfold Concrete.Priv.loc
      have hge : ¬ sl.alloc < firstId := by
        intro hlt
        unfold Concrete.Priv.loc at hok
        simp only [hlt, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hok
        cases hml : m.mem.load L sl.ty ⟨sl.alloc, sl.off⟩ with
        | error e => simp [hml, Except.mapError, bind, Except.bind, Except.isOk, Except.toBool] at hok
        | ok vb =>
          unfold Mem.load at hml
          cases hi : L.info sl.ty with
          | error _ => simp [hi, bind, Except.bind] at hml
          | ok info =>
            simp only [hi, bind, Except.bind] at hml
            cases hac : m.mem.access ⟨sl.alloc, sl.off⟩ info.size false with
            | error _ => simp [hac] at hml
            | ok ko =>
              obtain ⟨_, ha0, _, _, _, _, _⟩ := access_ok hac
              have hge0 := (get?_some ha0).1; simp only at hge0; omega
      simp only [hge, ↓reduceIte, hb1, hb2, and_self, h.base]; rfl
    rw [hloc] at hok ⊢
    simp only [bind, Except.bind] at hok ⊢
    cases hml : m.mem.load L sl.ty ⟨sl.alloc - cm.base + firstId, sl.off⟩ with
    | error e => simp [hml, Except.mapError, Except.isOk, Except.toBool] at hok
    | ok vb =>
      unfold Mem.load at hml
      cases hi : L.info sl.ty with
      | error _ => simp [hi, bind, Except.bind] at hml
      | ok info =>
        simp only [hi, bind, Except.bind] at hml
        cases hac : m.mem.access ⟨sl.alloc - cm.base + firstId, sl.off⟩ info.size false with
        | error _ => simp [hac] at hml
        | ok ko =>
          obtain ⟨a0, ha0, hlive0, _, _, _, _⟩ := access_ok hac
          have hlt : sl.alloc - cm.base < m.mem.allocs.size := by rw [h.base]; omega
          have hlt' : sl.alloc - cm.base < cm.mem.allocs.size := h.size ▸ hlt
          have ha_cm : cm.mem.get? (sl.alloc - cm.base + firstId) = some cm.mem.allocs[sl.alloc - cm.base] := by
            simp [Mem.get?, Nat.add_sub_cancel, Array.getElem?_eq_getElem hlt']
          have ha_m : m.mem.get? (sl.alloc - cm.base + firstId) = some m.mem.allocs[sl.alloc - cm.base] := by
            simp [Mem.get?, Nat.add_sub_cancel, Array.getElem?_eq_getElem hlt]
          rw [ha_m] at ha0; cases ha0
          have hlive_cm : cm.mem.allocs[sl.alloc - cm.base].live = true :=
            (h.meta_ _ hlt hlt').2.2.2.1.trans hlive0
          obtain ⟨v, hcl, hrok⟩ := hld sv hsv _ ha_cm hlive_cm
          exact ⟨v, by simp [hcl, Except.mapError, pure, Except.pure], hrok⟩
  load_slot_err V m sm cm ty as q al sl f h hsl hteq herr := by
    have ⟨ht, hnp⟩ : sl.ty = ty ∧ ((∃ w, ty = .int w) ∨ (∃ k, ty = .float k)) := by
      cases hslt : sl.ty <;> cases hty : ty <;> simp [slotTyEq, hslt, hty] at hteq
      · exact ⟨by subst hteq; rfl, .inl ⟨_, rfl⟩⟩
      · rename_i k1 k2; cases k1 <;> cases k2 <;> first | exact ⟨rfl, .inr ⟨_, rfl⟩⟩ | cases hteq
    have hlf : isScalarLeaf ty = true := ht ▸ (h.slots sl hsl).1
    obtain ⟨info, hi, his⟩ := leaf_info_size L hlf
    change (do pure (← (Mem.load L m.mem ty (← m.loc q)).mapError m.fault).1) = .error f at herr
    change (do pure (← (Mem.load L cm.mem ty (← cm.loc q)).mapError cm.fault).1) = .error f
    have hfe : cm.fault = m.fault := funext h.fault_eq
    rw [h.loc_eq, hfe]
    cases hloc : m.loc q with
    | error e => simp [hloc, bind, Except.bind] at herr ⊢; exact herr
    | ok q' =>
      simp only [hloc, bind, Except.bind] at herr ⊢
      unfold Mem.load at herr ⊢
      simp only [hi, his, bind, Except.bind, h.access_eq] at herr ⊢
      cases hac : m.mem.access q' (leafSize ty) false with
      | error e => simp [hac, Except.mapError] at herr ⊢; exact herr
      | ok ko =>
        obtain ⟨v, hv⟩ := decode_leaf_isOk L hlf hnp (m.mem.allocs[ko.1]!).data (m.mem.allocs[ko.1]!).state ko.2
        simp [hac, hv, Except.mapError, pure, Except.pure] at herr
  load_alloc_clean V m sm cm ty as q al h hall := by
    change (do pure (← (Mem.load L cm.mem ty (← cm.loc q)).mapError cm.fault).1) =
      (do pure (← (Mem.load L m.mem ty (← m.loc q)).mapError m.fault).1)
    have hfe : cm.fault = m.fault := funext h.fault_eq
    rw [h.loc_eq, hfe]
    cases hloc : m.loc q with
    | error _ => rfl
    | ok q' =>
      simp only [bind, Except.bind]
      suffices cm.mem.load L ty q' = m.mem.load L ty q' by rw [this]
      unfold Mem.load
      cases hi : L.info ty with
      | error _ => rfl
      | ok info =>
        simp only [bind, Except.bind, h.access_eq]
        cases hac : m.mem.access q' info.size false with
        | error _ => rfl
        | ok ko =>
          obtain ⟨k, o⟩ := ko
          obtain ⟨a0, ha0, _, _, _, hk, _⟩ := access_ok hac
          have hq := loc_in_range_of_ge hloc (get?_some ha0).1
          have hk' : k = q.alloc - m.base := by rw [hk, hq.2.2]; exact Nat.add_sub_cancel _ _
          have hk1 : k < m.mem.allocs.size := by omega
          have hk2 : k < cm.mem.allocs.size := h.size ▸ hk1
          have ha_eq : cm.mem.allocs[k]! = m.mem.allocs[k]! := by
            rw [getElem!_of_getElem? (Array.getElem?_eq_getElem hk2),
                getElem!_of_getElem? (Array.getElem?_eq_getElem hk1)]
            have hm := h.meta_ k hk1 hk2
            exact alloc_ext hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 (fun j =>
              h.bytes k hk1 hk2 j (fun sl hsl => by
                left; have hne := List.all_eq_true.mp hall sl hsl; simp only [bne_iff_ne] at hne; omega))
          simp only [hac]; rw [ha_eq]
  load_leaf_disjoint V m sm cm ty as q al h hlf hdisj := by
    change (do pure (← (Mem.load L cm.mem ty (← cm.loc q)).mapError cm.fault).1) =
      (do pure (← (Mem.load L m.mem ty (← m.loc q)).mapError m.fault).1)
    have hfe : cm.fault = m.fault := funext h.fault_eq
    rw [h.loc_eq, hfe]
    cases hloc : m.loc q with
    | error _ => rfl
    | ok q' =>
      simp only [bind, Except.bind]
      suffices cm.mem.load L ty q' = m.mem.load L ty q' by rw [this]
      apply PrivRel.load_leaf_eq hlf (h.access_eq _ _ _)
      intro k o hacc j hj
      obtain ⟨a0, ha0, _, h1, _, hk, ho⟩ := access_ok hacc
      have hq := loc_in_range_of_ge hloc (get?_some ha0).1
      have hk' : k = q.alloc - m.base := by rw [hk, hq.2.2]; exact Nat.add_sub_cancel _ _
      have hk1 : k < m.mem.allocs.size := by omega
      have hk2 : k < cm.mem.allocs.size := h.size ▸ hk1
      rw [getElem!_of_getElem? (Array.getElem?_eq_getElem hk2),
          getElem!_of_getElem? (Array.getElem?_eq_getElem hk1)]
      apply h.bytes k hk1 hk2 (o + j)
      intro sl hsl
      have hd := List.all_eq_true.mp hdisj sl hsl
      simp only [Bool.not_eq_true', SSlot.overlaps, Bool.and_eq_false_iff, Bool.not_eq_false',
        Bool.or_eq_true, decide_eq_true_eq, beq_eq_false_iff_ne] at hd
      rw [hq.2.2] at h1; rw [ho, hq.2.2]; simp only at h1 ⊢
      rcases hd with hne | hlt | hge'
      · left; omega
      · right; left; omega
      · right; right; omega
  store_conc_ok V m sm cm ty xv as q al info m' h hi hst := by
    change (do pure { m with mem := ← (Mem.store L m.mem ty xv (← m.loc q)).mapError m.fault }) = .ok m' at hst
    cases hloc : m.loc q with
    | error e => simp [hloc, bind, Except.bind] at hst
    | ok q' =>
      simp only [hloc, bind, Except.bind] at hst
      cases hms : m.mem.store L ty xv q' with
      | error e => simp [hms, Except.mapError] at hst
      | ok mm' =>
        simp only [hms, Except.mapError, pure, Except.pure, Except.ok.injEq] at hst
        subst hst
        obtain ⟨i1, _, _, _, hi1, he1, _, _, _, _, _⟩ := store_ok hms
        rw [hi] at hi1; cases hi1
        obtain ⟨cmm', hcms⟩ := PrivRel.store_ok_of_same_encode (v2 := xv) h hi hms (by simp [he1, Except.isOk, Except.toBool])
        refine ⟨{ cm with mem := cmm' }, ?_, ?_⟩
        · change (do pure { cm with mem := ← (Mem.store L cm.mem ty xv (← cm.loc q)).mapError cm.fault }) =
            .ok { cm with mem := cmm' }
          simp [h.loc_eq, hloc, hcms, Except.mapError, bind, Except.bind, pure, Except.pure]
        · exact PrivRel.store_pair h hi hloc hms hcms rfl rfl (fun _ hs => hs)
            (fun i h1 h2 j hp hlo hhi _ => store_bytes_inside_eq hi hms hcms i h1 h2 j hp hlo hhi)
            (PrivRel.old_slots_ok h hi hloc hcms rfl rfl (store_size_eq hms))
  store_conc_err V m sm cm ty xv as q al f h hst := by
    change (do pure { m with mem := ← (Mem.store L m.mem ty xv (← m.loc q)).mapError m.fault }) = .error f at hst
    change (do pure { cm with mem := ← (Mem.store L cm.mem ty xv (← cm.loc q)).mapError cm.fault }) = .error f
    have hfe : cm.fault = m.fault := funext h.fault_eq
    rw [h.loc_eq, hfe]
    cases hloc : m.loc q with
    | error e => simp [hloc, bind, Except.bind] at hst ⊢; exact hst
    | ok q' =>
      simp only [hloc, bind, Except.bind] at hst ⊢
      unfold Mem.store at hst ⊢
      cases hi : L.info ty <;> simp [hi, bind, Except.bind] at hst ⊢
      · exact hst
      · rw [h.access_eq]
        cases hac : m.mem.access q' _ true <;> simp [hac] at hst ⊢
        · exact hst
        · cases he : L.encode ty xv _ <;> simp [he, Except.mapError, pure, Except.pure] at hst ⊢
          exact hst
  store_sym_int_ok V m sm cm w a as q al m' h hw1 hw2 hst :=
    PrivRel.store_sym_ok (info := ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩)
      (as := as) h (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure])
      (by simp [isScalarLeaf, hw2]) rfl (encode_int_ok L hw2 _)
      (fun cmm' q' hcms => by
        have hlt : (u64 (a.val V w)).toNat < 2 ^ w := by
          simp only [u64, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hw2))]
          exact BitVec.isLt _
        exact ⟨_, load_store_int L cm.mem cmm' q' w (u64 (a.val V w)) hw2 hlt hcms, by simp [RegOK]⟩)
      hst
  store_sym_int_err V m sm cm w a as q al f h hw1 hw2 hst :=
    PrivRel.store_sym_err (info := ⟨(w + 7) / 8, alignFor L.intAlign w, roundUp ((w + 7) / 8) (alignFor L.intAlign w)⟩)
      h (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) (encode_int_ok L hw2 0) hst
  store_sym_flt_ok V m sm cm k bits as q al m' h hst :=
    PrivRel.store_sym_ok (info := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩) (as := as)
      h (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) rfl rfl (encode_flt_ok L k _)
      (fun cmm' q' hcms => let ⟨bits', hld⟩ := load_store_flt_any L cm.mem cmm' q' k bits hcms
        ⟨.flt k bits', hld, by simp [RegOK]⟩)
      hst
  store_sym_flt_err V m sm cm k bits as q al f h hst :=
    PrivRel.store_sym_err (info := ⟨k.bits / 8, k.bits / 8, k.bits / 8⟩)
      h (by simp [Layout.info, layoutFuel, Layout.infoF, pure, Except.pure]) (encode_flt_ok L k 0) hst
  call_noop V m sm cm ctx name rty vs h hnoop := by
    obtain ⟨b, rest, hsp, hb⟩ := isNoopExt_split hnoop
    have hcall : ∀ (pm : Concrete.Priv) (xs : Array Val),
        Concrete.call L ftz ctx name rty xs pm.mem = .ok (none, pm.mem) := by
      intro pm xs; unfold Concrete.call; rw [hsp]
      simp only [Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with rfl | rfl <;> cases rest <;> rfl
    change (∀ r m', (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM m.val) m.mem).mapError m.fault; pure (r0, { m with mem := m0 })) = .ok (r, m') →
        m' = m ∧ (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM cm.val) cm.mem).mapError cm.fault; pure (r0, { cm with mem := m0 })) = .ok (r, cm)) ∧
      (∀ f, (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM m.val) m.mem).mapError m.fault; pure (r0, { m with mem := m0 })) = .error f →
        (do let (r0, m0) ← (Concrete.call L ftz ctx name rty (← vs.mapM cm.val) cm.mem).mapError cm.fault; pure (r0, { cm with mem := m0 })) = .error f)
    rw [h.mapM_val_eq]
    cases hv : vs.mapM m.val with
    | error _ => exact ⟨fun _ _ hm => by simp [hv, bind, Except.bind] at hm, fun _ hf => by simp [hv, bind, Except.bind] at hf ⊢; exact hf⟩
    | ok xs =>
      simp only [hv, bind, Except.bind, hcall m xs, hcall cm xs, Except.mapError, pure, Except.pure]
      exact ⟨fun _ _ hm => by cases hm; exact ⟨rfl, rfl⟩, fun _ hf => by cases hf⟩
  call_lifetime_end V m sm cm ctx name rty vs as q h hdir _ :=
    PrivRel.call_lifetime_pair h hdir fun _ _ p _ _ hlt hi hi' halloc => by
      simp [Concrete.lifetime, Mem.get?, hlt, Array.getElem?_eq_getElem hi,
        Array.getElem?_eq_getElem hi', (h.meta_ _ hi hi').1, halloc, bind, Except.bind,
        pure, Except.pure, Except.mapError]
      exact PrivRel.kill_ok h (p.alloc - firstId)
  call_lifetime_start V m sm cm ctx name rty vs q h hdir hv1 hclean :=
    PrivRel.call_lifetime_pair h hdir fun xs sz p hv hp hlt hi hi' halloc => by
      have hxs1 : xs[1]? = (m.val (.ptr 0 q)).toOption := by
        cases vs with | mk l =>
        rw [List.mapM_toArray] at hv
        cases hlr : l.mapM m.val <;> simp [hlr, Functor.map, Except.map] at hv
        cases hv; rename_i r
        obtain ⟨hlen, hget⟩ := AIRLean.Sem.Int.V.list_mapM_get hlr
        obtain ⟨h1, hv1'⟩ := Array.getElem?_eq_some_iff.mp hv1
        have h1' : 1 < l.length := by simpa using h1
        have hmv := hget 1 h1'
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h1',
          List.getElem?_eq_getElem (hlen.symm ▸ h1'), Option.getD_some] at hmv
        rw [show l[1] = .ptr 0 q by simpa using hv1'] at hmv
        rw [Array.getElem?_eq_getElem (by simpa using hlen.symm ▸ h1')]
        simp [hmv, Except.toOption]
      have hpq : q.alloc = m.base + (p.alloc - firstId) := by
        rw [hxs1] at hp; simp only [Concrete.Priv.val] at hp
        cases hloc : m.loc q with
        | error _ => simp [hloc, Functor.map, Except.map, Except.toOption, Concrete.unsup] at hp
        | ok q' =>
          simp only [hloc, Functor.map, Except.map, Except.toOption, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          obtain ⟨_, _, hqeq⟩ := loc_in_range_of_ge hloc (by omega)
          have := congrArg Ptr.alloc hqeq; simp only at this; omega
      have hclean' : ∀ sl ∈ sm, sl.alloc ≠ m.base + (p.alloc - firstId) := fun sl hsl => by
        have hne := List.all_eq_true.mp hclean sl hsl; simp only [bne_iff_ne] at hne; omega
      have hmeta := h.meta_ (p.alloc - firstId) hi hi'
      have halloc_eq : cm.mem.allocs[p.alloc - firstId] = m.mem.allocs[p.alloc - firstId] :=
        alloc_ext hmeta.1 hmeta.2.1 hmeta.2.2.1 hmeta.2.2.2.1 hmeta.2.2.2.2
          (fun j => h.bytes (p.alloc - firstId) hi hi' j (fun sl hsl => .inl (hclean' sl hsl)))
      simp only [Concrete.lifetime, Mem.get?, hlt, ↓reduceIte, Array.getElem?_eq_getElem hi,
        Array.getElem?_eq_getElem hi', hmeta.1, hmeta.2.2.1, halloc, Bool.false_eq_true]
      let g : ByteArray → ByteArray :=
        if 0 ≤ p.off ∧
            p.off + (if sz ≥ 0x8000000000000000 then (m.mem.allocs[p.alloc - firstId].size : Int) - p.off else ↑sz.toNat) ≤
            m.mem.allocs[p.alloc - firstId].size
        then fun s => fill s p.off.toNat stUninit
          (if sz ≥ 0x8000000000000000 then (m.mem.allocs[p.alloc - firstId].size : Int) - p.off else ↑sz.toNat).toNat
        else id
      have hite : ∀ (mm : Mem),
          (if 0 ≤ p.off ∧
              p.off + (if sz ≥ 0x8000000000000000 then (m.mem.allocs[p.alloc - firstId].size : Int) - p.off else ↑sz.toNat) ≤
              m.mem.allocs[p.alloc - firstId].size
           then Concrete.setBytes mm (p.alloc - firstId) id
             (fun s => fill s p.off.toNat stUninit
               (if sz ≥ 0x8000000000000000 then (m.mem.allocs[p.alloc - firstId].size : Int) - p.off else ↑sz.toNat).toNat)
             (some true)
           else Concrete.setBytes mm (p.alloc - firstId) id id (some true)) =
          Concrete.setBytes mm (p.alloc - firstId) id g (some true) := fun mm => by
        by_cases hc : 0 ≤ p.off ∧
            p.off + (if sz ≥ 0x8000000000000000 then (m.mem.allocs[p.alloc - firstId].size : Int) - p.off else ↑sz.toNat) ≤
            m.mem.allocs[p.alloc - firstId].size
        · simp only [g, ite_eq_left_of_eq_true _ _ (eq_true hc)]
        · simp only [g, ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rw [hite m.mem, hite cm.mem]
      obtain ⟨hsok, hserr⟩ := PrivRel.setBytes_same_alloc h hi hi' halloc_eq hclean' (f := id) (g := g) (live := some true)
      cases hs1 : Concrete.setBytes m.mem (p.alloc - firstId) id g (some true) with
      | error e => rw [hserr e hs1]; simp [bind, Except.bind, Except.mapError]
      | ok m1 =>
        obtain ⟨cm1, hcm1, hrel⟩ := hsok m1 hs1
        simp [hcm1, bind, Except.bind, Except.mapError, pure, Except.pure]; exact hrel

end PrivConcrete

end AIRLean.Symb.SymEval

