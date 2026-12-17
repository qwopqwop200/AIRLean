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
      exact ⟨symStart_ok hf V hst hpc hsteps hallocs hdst hdepth (by simp [firstId]; omega), rfl, rfl, rfl⟩

/-- Dropping the bytes of threadgroup memory keeps a description of memory. -/
theorem memOK_dropTg {V : Nat → PBV} {m0 : Loc → UInt8} {tg : Loc → Bool}
    {m : Std.HashMap Loc Arg} {Mm : Loc → UInt8} (h : MemOK V m0 tg m.get? Mm) :
    MemOK V m0 tg (dropTg tg m).get? Mm := by
  intro l
  have hl := h l
  simp only [dropTg, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter'] at hl ⊢
  cases ht : tg l <;> cases hm : m[l]? <;> simp_all [Option.filter]

/-- **Threadgroups one after another**: threadgroups `g ..< g + n`, each from the memory the one
before it left. -/
theorem groupsFrom_runs (M : Type) [Inhabited M] {c : Ctx} (hcap : 0 < c.cap)
    (hS : ∀ k S, c.sizes.get? k = some S → S ≤ 2 ^ 63) {m0 : Loc → UInt8}
    (hinit : InitOK c.initByte c.isTg m0) :
    ∀ (n g : Nat) (r : GRes) (fps : Array Fp) (d : Dag) (res : GRes) (fps' : Array Fp) (d' : Dag),
    (c.groupsFrom { sizes := c.sizes, cap := c.cap } n g r fps).run d = .ok ((res, fps'), d') →
    d.Sub d' ∧ (∀ o ∈ r.obls, o ∈ res.obls) ∧
    ∀ V mf, d'.Cons V m0 mf → (∀ o ∈ res.obls, holds V o.1) →
    ∀ Mm, MemOK V m0 c.isTg r.mem.get? Mm →
    ∃ ms : Nat → Loc → UInt8, ms g = Mm ∧ MemOK V m0 c.isTg res.mem.get? (ms (g + n)) ∧
      ∀ k, g ≤ k → k < g + n → ∃ fin, fin.2 = ms (k + 1) ∧
        SeqRunIn (InB { sizes := c.sizes, cap := c.cap }) (c.kernelOf M k) (c.start M k) (ms k)
          fin ∧ ∀ j < groupSize c.groups[k]!, ∃ th', fin.1 j = ⟨.done th', 0, #[]⟩
  | 0, g, r, fps, d, res, fps', d', h => by
    simp only [Ctx.groupsFrom] at h
    obtain ⟨he, rfl⟩ := pure_ok h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨Dag.Sub.refl _, fun _ h => h, fun V mf _ _ Mm hm => ⟨fun _ => Mm, rfl, hm, ?_⟩⟩
    intro k h1 h2; omega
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
      hinit _ _ _ _ _ _ _ _ _ h2
    obtain ⟨hsub3, hob3, hsem3⟩ := groupsFrom_runs M hcap hS hinit n _ _ _ _ _ _ _ h3
    refine ⟨hsub2.trans hsub3, fun o ho => hob3 o (hob2 o ho), fun V mf hV hobl Mm hm => ?_⟩
    obtain ⟨fin, hfin, hdone, hmem⟩ := hsem2 V mf (hV.mono hsub3) (fun o ho => hobl o (hob3 o ho))
      (c.cthread g) Mm (fun j hj => hthok V j hj) (memOK_dropTg hm)
    obtain ⟨ms, hms, hmsl, hgr⟩ := hsem3 V mf hV hobl fin.2 hmem
    refine ⟨fun k => if k = g then Mm else ms k, by simp, ?_, fun k hk1 hk2 => ?_⟩
    · have : ¬ g + (n + 1) = g := by omega
      simp only [this, ite_false]
      rw [show g + (n + 1) = g + 1 + n by omega]
      exact hmsl
    by_cases hkg : k = g
    · subst hkg
      refine ⟨fin, by simp [hms], ?_, ?_⟩
      · simp only [ite_true]
        rw [hsz] at hfin
        exact hfin
      · intro j hj
        exact hdone j (by omega)
    · obtain ⟨fin', h1', h2', h3'⟩ := hgr k (by omega) (by omega)
      have : ¬ k + 1 = g := by omega
      simp only [hkg, this, ite_false]
      exact ⟨fin', h1', h2', h3'⟩

end AIRLean.Prove
