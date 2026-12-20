import AIRLean.Prove.SoundAux

/-!
# Threadgroups with barriers, one after another

A launch of several threadgroups whose kernel waits at barriers or uses threadgroup memory is
evaluated threadgroup by threadgroup (`Ctx.groupsFrom`): each one is a `runFrom` of its own on
the device bytes the earlier ones left, its threadgroup memory unwritten (`dropTg`).
`groupsFrom_runs`: when the obligations hold, each threadgroup has the sequential run of
`runFrom_sim` from the memory the one before it left, every thread returning, and the last one
leaves the memory the symbolic final bytes describe: the threadgroups of `prove_sound`, in order.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Phases
open AIRLean.Sem.Group (Loc MTh kernel)

/-- The scheduler thread of thread `j` of threadgroup `g` (`concreteRun`'s). -/
def Ctx.cthread (c : Ctx) (g j : Nat) : CTh :=
  match c.startThread c.groups[g]! j with
  | .ok t => mkThread t j
  | .error _ => default

/-- The model of threadgroup `g`: its threads are the interpreter's evaluator threads. -/
def Ctx.kernelOf (c : Ctx) (M : Type) [Inhabited M] (g : Nat) :=
  kernel (nxOf M c.code c.prog c.cap) (groupSize c.groups[g]!)

/-- The model's start state of threadgroup `g` (`Group.start`). -/
def Ctx.start (c : Ctx) (M : Type) [Inhabited M] (g j : Nat) : MTh CTh M :=
  ⟨nxOf M c.code c.prog c.cap (c.cthread g j), 0, #[]⟩

/-- Each symbolic start of threadgroup `g` stands for its scheduler thread. -/
theorem groupThreads_ok {c : Ctx} {g : Nat} {ths : Array STh} (h : c.groupThreads g = .ok ths) :
    ths.size = groupSize c.groups[g]! ∧
      ∀ V j (hj : j < ths.size), GThOK V ths[j] (c.cthread g j) := by
  simp only [Ctx.groupThreads, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := mapM_ok hr
    refine ⟨by simp [hlen], fun V j hj => ?_⟩
    simp only [List.size_toArray] at hj
    have hf := hall j (by simp at hlen ⊢; omega) hj
    simp only [List.getElem_range] at hf
    simp only [List.getElem_toArray]
    unfold Ctx.cthread
    split at hf
    · cases hf
    · rename_i t ht
      rw [ht]
      obtain ⟨-, hst, hpc, hsteps, hallocs, hdst, hdepth⟩ := startThread_ok ht
      exact ⟨symStart_ok hf V hst hpc hsteps hallocs hdst hdepth (by simp [firstId]; omega), rfl, rfl, rfl,
        (symStart_lane hf).symm, startThread_simdWidth ht⟩

/-- Dropping the bytes of threadgroup memory keeps a description of memory, even when
threadgroup locations are replaced arbitrarily. -/
theorem memOK_dropTg_any {V : Nat → PBV} {m0 : Loc → UInt8} {tg : Loc → Bool}
    {m : Std.HashMap Loc Arg} {Mm Mm' : Loc → UInt8} (h : MemOK V m0 tg m.get? Mm)
    (hdev : ∀ l, tg l = false → Mm' l = Mm l) :
    MemOK V m0 tg (dropTg tg m).get? Mm' := by
  intro l
  have hl := h l
  simp only [dropTg, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter'] at hl ⊢
  cases ht : tg l with
  | true => cases m[l]? <;> simp [Option.filter]
  | false =>
    rw [hdev l ht]
    cases hm : m[l]? <;> simp_all [Option.filter]

/-- Dropping the bytes of threadgroup memory keeps a description of memory. -/
theorem memOK_dropTg {V : Nat → PBV} {m0 : Loc → UInt8} {tg : Loc → Bool}
    {m : Std.HashMap Loc Arg} {Mm : Loc → UInt8} (h : MemOK V m0 tg m.get? Mm) :
    MemOK V m0 tg (dropTg tg m).get? Mm :=
  memOK_dropTg_any h (fun _ _ => rfl)

/-- Two memories satisfying `MemOK` for the same symbolic map agree on every device byte. -/
theorem memOK_dev_eq {V : Nat → PBV} {m0 : Loc → UInt8} {tg : Loc → Bool}
    {m : Std.HashMap Loc Arg} {M1 M2 : Loc → UInt8}
    (h1 : MemOK V m0 tg m.get? M1) (h2 : MemOK V m0 tg m.get? M2)
    {a : Loc} (hnt : tg a = false) : M1 a = M2 a := by
  have ha1 := h1 a
  have ha2 := h2 a
  cases hm : m.get? a with
  | some x =>
    rw [hm] at ha1 ha2
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (ha1.trans ha2.symm))
  | none =>
    rw [hm] at ha1 ha2
    rw [ha1 hnt, ha2 hnt]

/-- **Threadgroups one after another**: threadgroups `g ..< g + n`, each from the memory the one
before it left, with footprints tracked in `fps'` and arbitrary initial threadgroup memory `tm`. -/
theorem groupsFrom_runs_fp (M : Type) [Inhabited M] {c : Ctx} (hcap : 0 < c.cap)
    (hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) {m0 : Loc → UInt8}
    (hinit : InitOK c.initByte c.isTg m0) :
    ∀ (n g : Nat) (r : GRes) (fps : Array Fp) (d : Dag) (res : GRes) (fps' : Array Fp) (d' : Dag),
    (c.groupsFrom { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } n g r fps).run d = .ok ((res, fps'), d') →
    d.Sub d' ∧ (∀ o ∈ r.obls, o ∈ res.obls) ∧ fps'.size = fps.size + n ∧
    (∀ i, i < fps.size → fps'[i]! = fps[i]!) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ Mm, MemOK V m0 c.isTg r.mem.get? Mm →
    ∃ ms : Nat → Loc → UInt8, ms g = Mm ∧ MemOK V m0 c.isTg res.mem.get? (ms (g + n)) ∧
      (∀ k, g ≤ k → k < g + n → ∃ fin, fin.2 = ms (k + 1) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap })
          (FpR V fps'[fps.size + (k - g)]!) (FpW V fps'[fps.size + (k - g)]!)
          (c.kernelOf M k) (c.start M k) (ms k) fin ∧
        ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩) ∧
      (∀ k, g ≤ k → k < g + n → ∀ tm : Loc → UInt8,
        ∃ fin, (∀ a, c.isTg a = false → fin.2 a = ms (k + 1) a) ∧
        RunFp (InB { sizes := c.sizes, cap := c.cap })
          (FpR V fps'[fps.size + (k - g)]!) (FpW V fps'[fps.size + (k - g)]!)
          (c.kernelOf M k) (c.start M k) (fun l => if c.isTg l then tm l else ms k l) fin ∧
        ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩)
  | 0, g, r, fps, d, res, fps', d', h => by
    simp only [Ctx.groupsFrom] at h
    obtain ⟨he, rfl⟩ := pure_ok h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨Dag.Sub.refl _, fun _ h => h, by simp, fun _ _ => rfl,
      fun V mf _ _ Mm hm => ⟨fun _ => Mm, rfl, hm, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩⟩
  | n + 1, g, r, fps, d, res, fps', d', h => by
    rw [Ctx.groupsFrom] at h
    split at h
    rotate_left
    · obtain ⟨_, _, h0, -⟩ := dm_bind_ok h; exact (throw_ok h0).elim
    rename_i ths hg
    obtain ⟨_, _, h0, h⟩ := dm_bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h0
    obtain ⟨r', d2, h2, h3⟩ := dm_bind_ok h
    obtain ⟨hsz, hthok⟩ := groupThreads_ok hg
    obtain ⟨hsub2, hob2, hsem2⟩ := runFrom_sim (M := M) (p := c.prog) ⟨rfl, rfl, rfl⟩ hcap hS
      hinit _ _ _ _ _ _ _ _ _ _ h2
    obtain ⟨hsub3, hob3, hfsz3, hfpre3, hsem3⟩ :=
      groupsFrom_runs_fp M hcap hS hinit n _ _ _ _ _ _ _ h3
    have hfsz : fps'.size = fps.size + (n + 1) := by
      simp only [Array.size_push] at hfsz3; omega
    have hfpre : ∀ i, i < fps.size → fps'[i]! = fps[i]! := by
      intro i hi
      have h1 := hfpre3 i (by simp; omega)
      rw [h1, getElem!_pos (fps.push r'.fp) i (by simp; omega), Array.getElem_push_lt hi,
        getElem!_pos fps i hi]
    have hfg : fps'[fps.size]! = r'.fp := by
      have h1 := hfpre3 fps.size (by simp)
      rw [h1, getElem!_pos (fps.push r'.fp) fps.size (by simp), Array.getElem_push_eq]
    refine ⟨hsub2.trans hsub3, fun o ho => hob3 o (hob2 o ho), hfsz, hfpre,
      fun V mf hV hobl Mm hm => ?_⟩
    obtain ⟨fin, hfin, hdone, hmem⟩ := (hsem2 V mf (hV.mono hsub3)).2 (fun o ho => hobl o (hob3 o ho))
      (c.cthread g) Mm (fun j hj => hthok V j hj) (memOK_dropTg hm)
    obtain ⟨ms, hms, hmsl, hgr, hgrTm⟩ := hsem3 V mf hV hobl fin.2 hmem
    refine ⟨fun k => if k = g then Mm else ms k, by simp, ?_, fun k hk1 hk2 => ?_, fun k hk1 hk2 tm => ?_⟩
    · have : ¬ g + (n + 1) = g := by omega
      simp only [this, ite_false]
      rw [show g + (n + 1) = g + 1 + n by omega]
      exact hmsl
    · by_cases hkg : k = g
      · subst hkg
        refine ⟨fin, by simp [hms], ?_, ?_⟩
        · simp only [ite_true, Nat.sub_self, Nat.add_zero, hfg]
          rw [hsz] at hfin
          exact hfin
        · intro j hj
          exact hdone j (by omega)
      · obtain ⟨fin', h1', h2', h3'⟩ := hgr k (by omega) (by omega)
        have : ¬ k + 1 = g := by omega
        have hidx : (fps.push r'.fp).size + (k - (g + 1)) = fps.size + (k - g) := by
          simp only [Array.size_push]; omega
        rw [hidx] at h2'
        simp only [hkg, this, ite_false]
        exact ⟨fin', h1', h2', h3'⟩
    · by_cases hkg : k = g
      · subst hkg
        obtain ⟨fin_tm, hfin_tm, hdone_tm, hmem_tm⟩ :=
          (hsem2 V mf (hV.mono hsub3)).2 (fun o ho => hobl o (hob3 o ho))
            (c.cthread k) (fun l => if c.isTg l then tm l else Mm l)
            (fun j hj => hthok V j hj) (memOK_dropTg_any hm (fun l hnt => by simp [hnt]))
        refine ⟨fin_tm, fun a hnt => ?_, ?_, fun j hj => hdone_tm j (by omega)⟩
        · have : ¬ k + 1 = k := by omega
          simp only [this, ite_false, hms]
          exact memOK_dev_eq hmem_tm hmem hnt
        · simp only [ite_true, Nat.sub_self, Nat.add_zero, hfg]
          rw [hsz] at hfin_tm
          exact hfin_tm
      · obtain ⟨fin', h1', h2', h3'⟩ := hgrTm k (by omega) (by omega) tm
        have : ¬ k + 1 = g := by omega
        have hidx : (fps.push r'.fp).size + (k - (g + 1)) = fps.size + (k - g) := by
          simp only [Array.size_push]; omega
        rw [hidx] at h2'
        simp only [hkg, this, ite_false]
        exact ⟨fin', h1', h2', h3'⟩

/-- **Threadgroups one after another**: threadgroups `g ..< g + n`, each from the memory the one
before it left. -/
theorem groupsFrom_runs (M : Type) [Inhabited M] {c : Ctx} (hcap : 0 < c.cap)
    (hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) {m0 : Loc → UInt8}
    (hinit : InitOK c.initByte c.isTg m0) :
    ∀ (n g : Nat) (r : GRes) (fps : Array Fp) (d : Dag) (res : GRes) (fps' : Array Fp) (d' : Dag),
    (c.groupsFrom { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll } n g r fps).run d = .ok ((res, fps'), d') →
    d.Sub d' ∧ (∀ o ∈ r.obls, o ∈ res.obls) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ Mm, MemOK V m0 c.isTg r.mem.get? Mm →
    ∃ ms : Nat → Loc → UInt8, ms g = Mm ∧ MemOK V m0 c.isTg res.mem.get? (ms (g + n)) ∧
      ∀ k, g ≤ k → k < g + n → ∃ fin, fin.2 = ms (k + 1) ∧
        RunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M k) (c.start M k) (ms k)
          fin ∧ ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩ := by
  intro n g r fps d res fps' d' h
  obtain ⟨hsub, hob, -, -, hsem⟩ := groupsFrom_runs_fp M hcap hS hinit n g r fps d res fps' d' h
  refine ⟨hsub, hob, fun V mf hV hobl Mm hm => ?_⟩
  obtain ⟨ms, h0, hmem, hgr, -⟩ := hsem V mf hV hobl Mm hm
  exact ⟨ms, h0, hmem, fun k h1 h2 =>
    let ⟨fin, hf1, hf2, hf3⟩ := hgr k h1 h2
    ⟨fin, hf1, hf2.toRunIn, hf3⟩⟩

end AIRLean.Prove
