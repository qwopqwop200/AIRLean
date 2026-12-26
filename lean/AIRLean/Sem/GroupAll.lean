import AIRLean.Sem.GroupTable

/-!
# No race under any schedule

Proves that a run whose access table passes `TableExcl` has no race in any execution of any
barrier interval under any schedule (`exec_raceFree`, `loop_raceFree_all`), and that `tableExclB`
decides `TableExcl` (`tableExclB_iff`).
-/

namespace AIRLean.Phases
open AIRLean.Epoch

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

section All
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

inductive IStart (S0 : ι → σ) (m0 : α → V) : Config σ α V ι → Prop
  | start : IStart S0 m0 (S0, m0)
  | next {x y : Config σ α V ι} {t : T} : IStart S0 m0 x → Star (WStep K) x y →
      (∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n) → IStart S0 m0 (barFire K y.1, y.2)

theorem star_istart {S0 : ι → σ} {m0 : α → V} {d : Config σ α V ι}
    (h : Star (PStep K) (S0, m0) d) : ∃ x, IStart K S0 m0 x ∧ Star (WStep K) x d := by
  induction h with
  | refl => exact ⟨_, .start, Star.refl _⟩
  | tail _ hs ih =>
    obtain ⟨x, hx, hxd⟩ := ih
    cases hs with
    | within hw => exact ⟨x, hx, Star.tail hxd hw⟩
    | bar hbar => exact ⟨_, .next hx hxd hbar, Star.refl _⟩

theorem raceFree_suffix {S0 : ι → σ} {m0 : α → V} {H H' : ι → List (Ev V T C ι)}
    (hrf : RaceFree K S0 m0 H) (hs : ∀ i ∈ K.ids, H' i <:+ H i) : RaceFree K S0 m0 H' := by
  have hw : ∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (H' i) a → HWrites K S0 m0 i (H i) a :=
    fun i hi _ ⟨q, e, p, s, mi, v, n, hq, hr, hst⟩ =>
      let ⟨r, hr'⟩ := hs i hi
      ⟨r ++ q, e, p, s, mi, v, n, by rw [← hr', hq, List.append_assoc], hr, hst⟩
  have hrd : ∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (H' i) a → HReads K S0 m0 i (H i) a :=
    fun i hi _ ⟨q, e, p, s, mi, k, hq, hr, hst⟩ =>
      let ⟨r, hr'⟩ := hs i hi
      ⟨r ++ q, e, p, s, mi, k, by rw [← hr', hq, List.append_assoc], hr, hst⟩
  intro i hi j hj hij a hwa
  have := hrf i hi j hj hij a (hw i hi a hwa)
  exact ⟨fun h => this.1 (hrd j hj a h), fun h => this.2 (hw j hj a h)⟩

theorem run_first {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (h : Run K S0 m0 fin) :
    ∃ c, XStar K (XCfg.start S0 m0) c ∧ Stopped K c.S ∧ RaceFree K S0 m0 c.H := by
  cases h with
  | last c hc hh hrf => exact ⟨c, hc, fun i hi => .inl (hh i hi), hrf⟩
  | next c t hc hb hrf _ => exact ⟨c, hc, fun i hi => .inr (let ⟨n, h⟩ := hb i hi; ⟨t, n, h⟩), hrf⟩

theorem run_istart (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (h : Run K S0 m0 fin) {x : Config σ α V ι} (hx : IStart K S0 m0 x) :
    ∃ fin', Run K x.1 x.2 fin' := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hx with
  | start => exact ⟨fin, h⟩
  | @next _ y t _ hxy _ ih =>
    obtain ⟨fin', hr⟩ := ih
    have hys : ∀ i ∈ K.ids, K.step (y.1 i) = .halt ∨ ∃ t n, K.step (y.1 i) = .bar t n :=
      fun i hi => .inr ⟨t, ‹∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n› i hi⟩
    cases hr with
    | last c hc hh hrf =>
      have := epoch_det K hc (fun i hi => .inl (hh i hi)) hrf hxy hys
      obtain ⟨_, hn⟩ := ‹∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n› i0 hi0
      rw [this, hh i0 hi0] at hn; cases hn
    | next c t' hc hb hrf hrest =>
      have := epoch_det K hc (fun i hi => .inr (let ⟨n, h⟩ := hb i hi; ⟨t', n, h⟩)) hrf hxy hys
      subst this; exact ⟨_, hrest⟩

theorem exec_raceFree (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V}
    {fin : Config σ α V ι} (h : Run K S0 m0 fin) {x : Config σ α V ι} (hx : IStart K S0 m0 x)
    {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start x.1 x.2) y) :
    RaceFree K x.1 x.2 y.H :=
  let ⟨_, hr⟩ := run_istart K hne h hx
  let ⟨_, hc, hcs, hrf⟩ := run_first K hr
  raceFree_suffix K hrf (track K hc hcs hrf hy).1

end All
end AIRLean.Phases

namespace AIRLean.Sem.Group
open AIRLean.Phases
open AIRLean.Epoch (Config)
open AIRLean.AccessSets (exclB exclB_iff bad ivTable mem_bad accsOf)

section Sim
variable {σ M : Type} [Inhabited σ] [Inhabited M] (next : σ → Yield σ M) (mem : Mem M)
  (get : M → Loc → UInt8)

theorem loop_raceFree_all {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ}
    {tg : Nat} {m : M} {log : Array Row} {notes : Array Note} {syncs fuel : Nat}
    {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList)
    {x : Config (MTh σ M) Loc UInt8 Nat}
    (hx : IStart (kernel next n) (toS (start next init n tg m log notes syncs).ths) (get m) x)
    {y : Cfg σ M} (hy : XStar (kernel next n) (XCfg.start x.1 x.2) y) :
    RaceFree (kernel next n) x.1 x.2 y.H :=
  exec_raceFree (kernel next n) (by simp [kernel]; omega)
    (loop_run next mem get hL h hsy hno hT) hx hy

end Sim

theorem tableExclB_iff (log : Array Row) : tableExclB log = true ↔ TableExcl log.toList := by
  have hk : ∀ k, k ∈ bad exclB (ivTable (log.toList.map Row.toLine)) ↔
      exclB (accsOf (log.toList.map Row.toLine) k) = false := fun k => by
    rw [mem_bad (by decide), ivTable, AccessSets.getD_addAll]; simp [accsOf, Std.HashMap.getD_empty]
  simp only [tableExclB, List.isEmpty_iff, tableExcl_iff]
  constructor
  · intro h tg e a; rw [← accsOf_toLine]
    cases hb : exclB (accsOf (log.toList.map Row.toLine) (tg, e, a.space, a.alloc, a.off))
    · have := (hk _).mpr hb; rw [h] at this; cases this
    · rfl
  · intro h; apply List.eq_nil_iff_forall_not_mem.mpr; intro ⟨tg, e, s, al, off⟩ hm
    have := h tg e ⟨s, al, off⟩; rw [← accsOf_toLine, (hk _).mp hm] at this; cases this

end AIRLean.Sem.Group
