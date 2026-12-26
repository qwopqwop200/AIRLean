import AIRLean.Prove.ChainEquivDefs

/-! Soundness & transitivity proofs for sequential multi-dispatch fusion equivalence (`ChainEquivDefs`). -/

namespace AIRLean.Prove.ChainEquiv

def obsEq {V : Type} (obs : List BufId) (m1 m2 : BufMem V) : Prop := ∀ b ∈ obs, ∀ off : Nat, m1 b off = m2 b off

def ChainEquiv {V : Type} (obs : List BufId) (c1 c2 : List (DispatchStep V)) : Prop :=
  ∀ m : BufMem V, (runChain c1 ⟨m, true⟩).safe = true ∧ (runChain c2 ⟨m, true⟩).safe = true ∧
    obsEq obs (runChain c1 ⟨m, true⟩).mem (runChain c2 ⟨m, true⟩).mem

theorem runChain_nil {V : Type} (st : ChainState V) : runChain [] st = st := rfl
theorem runChain_cons {V : Type} (d : DispatchStep V) (ds : List (DispatchStep V)) (st : ChainState V) :
    runChain (d :: ds) st = runChain ds (runStep st d) := rfl

theorem runChain_append {V : Type} (c1 c2 : List (DispatchStep V)) (st : ChainState V) :
    runChain (c1 ++ c2) st = runChain c2 (runChain c1 st) := by
  induction c1 generalizing st with
  | nil => rfl
  | cons d ds ih => exact ih (runStep st d)

theorem runChain_safe_false {V : Type} (ds : List (DispatchStep V)) (st : ChainState V) (hf : st.safe = false) :
    (runChain ds st).safe = false := by
  induction ds generalizing st with
  | nil => exact hf
  | cons d _ ih => exact ih (runStep st d) (by simp [runStep, hf])

theorem runChain_safe_of_all {V : Type} (ds : List (DispatchStep V)) (st : ChainState V)
    (hs : st.safe = true) (hall : ∀ d ∈ ds, ∀ m, d.isSafe m = true) : (runChain ds st).safe = true := by
  induction ds generalizing st with
  | nil => exact hs
  | cons d rest ih =>
    exact ih (runStep st d) (by simp only [runStep, hs, hall d (.head rest) st.mem, Bool.and_self])
      fun d' hd' => hall d' (.tail d hd')

theorem runChain_unsafe_step_fails {V : Type} (pre post : List (DispatchStep V)) (d : DispatchStep V)
    (st : ChainState V) (hunsafe : d.isSafe (runChain pre st).mem = false) :
    (runChain (pre ++ d :: post) st).safe = false := by
  rw [runChain_append, runChain_cons]; exact runChain_safe_false post _ (by simp [runStep, hunsafe])

theorem obsEq_refl {V : Type} (obs : List BufId) (m : BufMem V) : obsEq obs m m := fun _ _ _ => rfl
theorem obsEq_symm {V : Type} {obs : List BufId} {m1 m2 : BufMem V} (h : obsEq obs m1 m2) : obsEq obs m2 m1 :=
  fun b hb off => (h b hb off).symm
theorem obsEq_trans {V : Type} {obs : List BufId} {m1 m2 m3 : BufMem V} (h12 : obsEq obs m1 m2) (h23 : obsEq obs m2 m3) :
    obsEq obs m1 m3 := fun b hb off => (h12 b hb off).trans (h23 b hb off)

theorem chainEquiv_refl {V : Type} (obs : List BufId) (c : List (DispatchStep V))
    (hsafe : ∀ m, (runChain c ⟨m, true⟩).safe = true) : ChainEquiv obs c c := fun m => ⟨hsafe m, hsafe m, obsEq_refl obs _⟩

theorem chainEquiv_symm {V : Type} {obs : List BufId} {c1 c2 : List (DispatchStep V)} (h : ChainEquiv obs c1 c2) :
    ChainEquiv obs c2 c1 := fun m => let ⟨hs1, hs2, heq⟩ := h m; ⟨hs2, hs1, obsEq_symm heq⟩

theorem chainEquiv_trans {V : Type} {obs : List BufId} {c1 c2 c3 : List (DispatchStep V)}
    (h12 : ChainEquiv obs c1 c2) (h23 : ChainEquiv obs c2 c3) : ChainEquiv obs c1 c3 := fun m =>
  let ⟨hs1, _, heq12⟩ := h12 m; let ⟨_, hs3, heq23⟩ := h23 m; ⟨hs1, hs3, obsEq_trans heq12 heq23⟩

structure ChainFusionWitness (V : Type) (cert : ChainFusionCert) where
  baseChain : List (DispatchStep V)
  fusedChain : List (DispatchStep V)
  baseSafeSound : allStepsSafe cert.baseSteps = true → ∀ d ∈ baseChain, ∀ m, d.isSafe m = true
  fusedSafeSound : allStepsSafe cert.fusedSteps = true → ∀ d ∈ fusedChain, ∀ m, d.isSafe m = true
  equivSound : cert.equivVerified = true → ∀ m : BufMem V,
    obsEq cert.obsOutBufs (runChain baseChain ⟨m, true⟩).mem (runChain fusedChain ⟨m, true⟩).mem

theorem scratchElim_obsEq {V : Type} {obs scratch : List BufId} (hdisj : disjointBufs obs scratch = true)
    (m : BufMem V) (s : BufId) (hs : s ∈ scratch) (f : Nat → V) :
    obsEq obs m (fun b off => if b = s then f off else m b off) := fun b hb _ => by
  have hnot := (List.all_eq_true.mp hdisj) b hb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
  simp [show b ≠ s from fun heq => hnot (heq ▸ hs)]

private theorem checkChainFusionCert_components {cert : ChainFusionCert} (h : checkChainFusionCert cert = true) :
    allStepsSafe cert.baseSteps = true ∧ allStepsSafe cert.fusedSteps = true ∧ cert.equivVerified = true := by
  simp only [checkChainFusionCert, Bool.and_eq_true] at h; exact ⟨h.1.1.2, h.1.2, h.2⟩

theorem chainEquiv_sound {V : Type} {cert : ChainFusionCert} (hchk : checkChainFusionCert cert = true)
    (w : ChainFusionWitness V cert) : ChainEquiv cert.obsOutBufs w.baseChain w.fusedChain :=
  let ⟨hb, hf, he⟩ := checkChainFusionCert_components hchk
  fun m => ⟨runChain_safe_of_all w.baseChain ⟨m, true⟩ rfl (w.baseSafeSound hb),
    runChain_safe_of_all w.fusedChain ⟨m, true⟩ rfl (w.fusedSafeSound hf), w.equivSound he m⟩

theorem chainSafety_conjoined (cert : ChainFusionCert)
    (hbad : (∃ s ∈ cert.baseSteps, s.safetyOk = false) ∨ (∃ s ∈ cert.fusedSteps, s.safetyOk = false)) :
    checkChainFusionCert cert = false := Bool.eq_false_iff.mpr fun h => by
  obtain ⟨hbase, hfused, _⟩ := checkChainFusionCert_components h
  simp only [allStepsSafe, List.all_eq_true] at hbase hfused
  rcases hbad with ⟨s, hs, hsf⟩ | ⟨s, hs, hsf⟩ <;> grind

end AIRLean.Prove.ChainEquiv
